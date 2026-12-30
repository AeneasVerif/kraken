/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core1Phase1

/-!
# Core 1 Full End-to-End Driver (`P256.Verify4Bio.Core1Driver`)

Complete `CoreIoExec 1` verification of `p256_verify_mega_c1.S` from reset (`pc = 0x0000`) through
Phase 0 helper loop, `u1`/`u2` sparse wNAF encoding, Shamir MSB-to-LSB merge loop (`.Lc1_sh_lp`),
tail doublings, Phase 2 helper loop, and clean halt (`pc = megaHaltPc 1 = 0x07a0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length readWords_getElem imemAgreeOutside readWords_eq_of_agreeOutside)
open Kraken.RISCV

@[expose] public section

/-! ## 1. Core 1 Merge-Loop Specification & Full Input Bundle -/

inductive C1MergeStep where
  | load
  | madd (dbls : List C1DblData) (m : C1MaddData)

def c1PickEntry (r1 r2 : List WnafRec) : Nat → Nat → Option (BitVec 16 × Nat × Nat)
  | 0, 0 => none
  | 0, m2 + 1 => some (wnafRecHw 16 (r2.getD m2 ⟨0, false, 0⟩), 0, m2)
  | m1 + 1, 0 => some (wnafRecHw 0 (r1.getD m1 ⟨0, false, 0⟩), m1, 0)
  | m1 + 1, m2 + 1 =>
    let a := r1.getD m1 ⟨0, false, 0⟩
    let b := r2.getD m2 ⟨0, false, 0⟩
    if a.bitPos < b.bitPos then some (wnafRecHw 16 b, m1 + 1, m2)
    else some (wnafRecHw 0 a, m1, m2 + 1)

def c1IdxOfHw (hw : BitVec 16) : Nat := ((hw.zeroExtend 32) &&& 31#32).toNat

def c1BitOfHw (hw : BitVec 16) : Nat := ((hw.zeroExtend 32).ushiftRight 7).toNat

def c1ShamirValid (r1 r2 : List WnafRec) :
    Nat → Nat → Nat → Bool → Nat → List C1MergeStep → List C1DblData → Prop
  | 0, _, _, isInf, curPos, steps, tailDbls =>
    steps = [] ∧ tailDbls.length = (if isInf then 0 else curPos) ∧
    ∀ d ∈ tailDbls, d.valid
  | f + 1, n1, n2, isInf, curPos, steps, tailDbls =>
    match c1PickEntry r1 r2 n1 n2 with
    | none => False
    | some (hw, n1', n2') =>
      let tgtBit := c1BitOfHw hw
      match isInf, steps with
      | true, .load :: rest =>
        c1ShamirValid r1 r2 f n1' n2' false tgtBit rest tailDbls
      | false, .madd dbls m :: rest =>
        tgtBit ≤ curPos ∧ dbls.length = curPos - tgtBit ∧
        (∀ d ∈ dbls, d.valid) ∧ m.valid ∧
        let isInf' := match m.resp with | .inf => true | _ => false
        c1ShamirValid r1 r2 f n1' n2' isInf' tgtBit rest tailDbls
      | _, _ => False

noncomputable def c1ShamirComm (tblXQ : Fin 4 → L32) (r1 r2 : List WnafRec) :
    Nat → Nat → Nat → Bool → L32 → List C1MergeStep → List C1DblData → List BioIoOp
  | 0, _, _, isInf, accX, _, tailDbls =>
    if isInf then [] else (c1DblSeqComm accX tailDbls).1
  | f + 1, n1, n2, isInf, accX, steps, tailDbls =>
    match c1PickEntry r1 r2 n1 n2 with
    | none => []
    | some (hw, n1', n2') =>
      let entry := hw.zeroExtend 32
      let idx := c1IdxOfHw hw
      let x2 := if h : idx < 20 then c1XTableWord tblXQ idx h else []
      match isInf, steps with
      | true, .load :: rest =>
        c1LoadBodyComm entry x2 ++ c1ShamirComm tblXQ r1 r2 f n1' n2' false x2 rest tailDbls
      | false, .madd dbls m :: rest =>
        let dRes := c1DblSeqComm accX dbls
        let mRes := c1MaddBodySpec entry x2 dRes.2 m
        dRes.1 ++ mRes.1 ++ c1ShamirComm tblXQ r1 r2 f n1' n2' mRes.2.2 mRes.2.1 rest tailDbls
      | _, _ => []

structure C1RunData where
  okBasic : W32
  p0Ops : List C1HelperOp
  okCurve : W32
  u1 : L32
  u2 : L32
  steps : List C1MergeStep
  tailDbls : List C1DblData
  p2Ops : List C1HelperOp

def C1RunData.valid (d : C1RunData) (st0 : C1HelperState) : Prop :=
  (d.okBasic = 0#32 ∨ d.okBasic = 1#32) ∧
  (d.okBasic ≠ 0#32 →
    (∀ op ∈ d.p0Ops, op.valid) ∧
    (d.okCurve = 0#32 ∨ d.okCurve = 1#32) ∧
    (d.okCurve ≠ 0#32 →
      let stP0 := (c1HelperLoopSpec st0 d.p0Ops).2
      let r1 := wnafEnc 6 (words32Nat d.u1)
      let r2 := wnafEnc 4 (words32Nat d.u2)
      d.u1.length = 8 ∧ d.u2.length = 8 ∧
      (∀ j : Fin 4, words32Nat (stP0.tblXQ j) < p256) ∧
      c1ShamirValid r1 r2 (r1.length + r2.length) r1.length r2.length
        true 0 d.steps d.tailDbls ∧
      (∀ op ∈ d.p2Ops, op.valid)))

noncomputable def c1MainComm (d : C1RunData) (st0 stP2 : C1HelperState) : List BioIoOp :=
  let hdr := [.evWait 2#32, .fifoPop 0 d.okBasic]
  if d.okBasic = 0#32 then
    hdr ++ [.evSet 8#24, .halt]
  else
    let (p0Comm, stP0) := c1HelperLoopSpec st0 d.p0Ops
    let mid := hdr ++ p0Comm ++ [.fifoPop 0 d.okCurve]
    if d.okCurve = 0#32 then
      mid ++ [.evSet 8#24, .halt]
    else
      let r1 := wnafEnc 6 (words32Nat d.u1)
      let r2 := wnafEnc 4 (words32Nat d.u2)
      let p1Comm :=
        d.u1.map (.fifoPop 0) ++ d.u2.map (.fifoPop 0) ++ [.evSet 0x80#24] ++
        c1ShamirComm stP0.tblXQ r1 r2 (r1.length + r2.length) r1.length r2.length
          true [] d.steps d.tailDbls ++
        [.fifoPush 0 0#32] ++ c1WaitComm ++ (c1HelperLoopSpec stP2 d.p2Ops).1 ++
        [.evSet 8#24, .halt]
      mid ++ p1Comm

/-! ## 2. Pure Halfword & Ordering Helpers -/

private theorem c1_getSReg_x0_d (c : CSt) : getSReg c .x0 = 0#32 := rfl

private theorem c1_setSReg_x13_ow (c : CSt) (v1 v2 : W32) :
    setSReg (setSReg c .x13 v1) .x13 v2 = setSReg c .x13 v2 := by
  cases c; rfl

private theorem c1_tblXQ_read_of_words {im0 im1 : Imem} {tblXQ : Fin 4 → L32}
    (hpres : ∀ w : BitVec 10, 920 ≤ w.toNat ∧ w.toNat < 1016 → im1.readWord w = im0.readWord w)
    (htbl : ∀ j : Fin 4, readWords im0 (c1Slot (5 + j.val)) 8 = tblXQ j)
    (j : Fin 4) : readWords im1 (c1Slot (5 + j.val)) 8 = tblXQ j := by
  rw [← htbl j]
  have hS := c1Slot_toNat (k := 5 + j.val) (by omega)
  apply List.ext_getElem (by simp [readWords_length])
  intro i hi _
  rw [readWords_length] at hi
  rw [readWords_getElem im1 _ 8 i hi (by omega), readWords_getElem im0 _ 8 i hi (by omega)]
  have hwi : ((c1Slot (5 + j.val) + w32 (4 * i)).extractLsb' 2 10).toNat =
      (c1Slot (5 + j.val)).toNat / 4 + i := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
      Nat.shiftRight_eq_div_pow]; omega
  exact hpres _ (by omega)

private theorem nat_testBit_lt_pow {a k i : Nat} (ha : a < 2 ^ k) (hi : k ≤ i) :
    a.testBit i = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
    Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hi))]
  rfl

private theorem list_getD_eq {α : Type} {l : List α} {i : Nat} {d : α} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD, List.getElem?_eq_getElem hi]

private theorem nat_shiftLeft_or_add {a b k : Nat} (hb : b < 2 ^ k) :
    (a <<< k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < k
  · have hge : ¬ (k ≤ i) := by omega
    rw [decide_eq_false hge, Bool.false_and, Bool.false_or]
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hdvd : 2 ^ i ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
    rcases hdvd with ⟨q, hq⟩
    have hq2 : 2 ∣ q := by
      have hd2 : 2 ^ (i + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
      rw [Nat.pow_succ] at hd2
      rcases hd2 with ⟨q2, hq2⟩
      exact ⟨q2, Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2))
        (by rw [← hq, hq2]; grind)⟩
    rcases hq2 with ⟨q', rfl⟩
    have hmul : a * 2 ^ k + b = b + (a * (2 * q')) * 2 ^ i := by rw [hq]; grind
    rw [hmul, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
    simp only [Nat.one_and_eq_mod_two]
    rw [Nat.mul_left_comm a 2 q', Nat.add_mul_mod_self_left]
  · have hge : k ≤ i := by omega
    rw [decide_eq_true hge, Bool.true_and, nat_testBit_lt_pow hb hge, Bool.or_false]
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hdiv : (a * 2 ^ k + b) / 2 ^ i = a / 2 ^ (i - k) := by
      rw [show i = k + (i - k) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul,
        Nat.mul_comm a (2 ^ k), Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)),
        Nat.div_eq_of_lt hb, Nat.add_zero]
      simp [Nat.add_sub_cancel_left]
    rw [hdiv]

private theorem wnafRecHw_fields (baseIdx : Nat) (r : WnafRec)
    (hbp : r.bitPos ≤ 256) (habs : r.absVal < 32)
    (hbase : (baseIdx = 0 ∧ r.absVal < 32) ∨ (baseIdx = 16 ∧ r.absVal < 8)) :
    let hw := wnafRecHw baseIdx r
    (hw.zeroExtend 32).ushiftRight 7 = w32 r.bitPos ∧
    c1BitOfHw hw = r.bitPos ∧
    c1IdxOfHw hw < 20 := by
  let idx := (r.absVal >>> 1) + baseIdx
  have hidxLt : idx < 20 := by
    dsimp only [idx]
    have : r.absVal >>> 1 = r.absVal / 2 := Nat.shiftRight_eq_div_pow ..
    rcases hbase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  let sgn : Nat := if r.isNeg then 1 else 0
  have hsgnLe : sgn ≤ 1 := by dsimp only [sgn]; cases r.isNeg <;> decide
  have hlow : (if r.isNeg then 1 <<< 5 else 0) ||| idx = sgn * 32 + idx := by
    dsimp only [sgn]
    cases r.isNeg
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add, Nat.zero_or]
    · simp only [↓reduceIte, Nat.one_mul]
      exact nat_shiftLeft_or_add (a := 1) (b := idx) (k := 5) (by omega)
  have hpack : ((r.bitPos <<< 7) ||| (if r.isNeg then 1 <<< 5 else 0) ||| idx) =
      r.bitPos * 128 + (sgn * 32 + idx) := by
    rw [Nat.or_assoc, hlow]
    have hlt128 : sgn * 32 + idx < 2 ^ 7 := by omega
    exact nat_shiftLeft_or_add (a := r.bitPos) (b := sgn * 32 + idx) (k := 7) hlt128
  have hlt16 : r.bitPos * 128 + (sgn * 32 + idx) < 2 ^ 16 := by omega
  have hhwN : (wnafRecHw baseIdx r).toNat = r.bitPos * 128 + (sgn * 32 + idx) := by
    simp only [wnafRecHw, BitVec.toNat_ofNat]
    rw [hpack, Nat.mod_eq_of_lt hlt16]
  have hzN : ((wnafRecHw baseIdx r).zeroExtend 32).toNat = (wnafRecHw baseIdx r).toNat := by
    change ((wnafRecHw baseIdx r).setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hlt128 : sgn * 32 + idx < 128 := by omega
  have hsh : ((wnafRecHw baseIdx r).zeroExtend 32).ushiftRight 7 = w32 r.bitPos := by
    apply BitVec.eq_of_toNat_eq
    rw [show ((wnafRecHw baseIdx r).zeroExtend 32).ushiftRight 7 =
      ((wnafRecHw baseIdx r).zeroExtend 32) >>> 7 from rfl, BitVec.toNat_ushiftRight,
      hzN, hhwN, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 7 = 128 from rfl,
      Nat.mul_comm r.bitPos 128, Nat.mul_add_div (by decide : 0 < 128),
      Nat.div_eq_of_lt hlt128, Nat.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hidxEq : c1IdxOfHw (wnafRecHw baseIdx r) = idx := by
    dsimp only [c1IdxOfHw]
    rw [BitVec.toNat_and, hzN, hhwN, show (31#32 : W32).toNat = 2 ^ 5 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (2 : Nat) ^ 5 = 32 from rfl]
    have hmul : r.bitPos * 128 + (sgn * 32 + idx) = idx + (r.bitPos * 4 + sgn) * 32 := by omega
    rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hsh, by simp only [c1BitOfHw, hsh, BitVec.toNat_ofNat]; omega, by rw [hidxEq]; omega⟩

private theorem wnafOrdered_getElem_le {w minB : Nat} {rs : List WnafRec}
    (ho : WnafOrdered w minB rs) :
    ∀ i j (hi : i < rs.length) (hj : j < rs.length), i ≤ j → rs[i].bitPos ≤ rs[j].bitPos := by
  induction rs generalizing minB with
  | nil => intro _ _ hi; simp at hi
  | cons r tl ih =>
    intro i j hi hj hij
    have hmin : ∀ k (hk : k < tl.length), r.bitPos + w ≤ tl[k].bitPos := by
      have hgo : ∀ m (ls : List WnafRec), WnafOrdered w m ls →
          ∀ k (hk : k < ls.length), m ≤ ls[k].bitPos := by
        intro m ls
        induction ls generalizing m with
        | nil => intro _ _ hk; simp at hk
        | cons x xs ihx =>
          intro hox k hk
          cases k with
          | zero => exact hox.1
          | succ k' =>
            exact Nat.le_trans (by have := hox.1; omega) (ihx _ hox.2.2.2 k' (by simpa using hk))
      exact hgo _ _ ho.2.2.2
    cases i with
    | zero =>
      cases j with
      | zero => exact Nat.le_refl _
      | succ j' =>
        have := hmin j' (by simpa using hj)
        dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
        omega
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        exact ih ho.2.2.2 i' j' (by simpa using hi) (by simpa using hj) (by omega)

private theorem wnafOrdered_absVal {w minB : Nat} {rs : List WnafRec}
    (ho : WnafOrdered w minB rs) : ∀ r ∈ rs, r.absVal < 2 ^ (w - 1) := by
  induction rs generalizing minB with
  | nil => intro _ h; simp at h
  | cons x xs ih =>
    intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr'
    · exact ho.2.2.1
    · exact ih ho.2.2.2 r hr'

private theorem slt_idx_zero (n : Nat) (hn : n ≤ 65) :
    branchCond 2 (w32 n + 0xffffffff#32) 0#32 = decide (n = 0) := by
  cases n with
  | zero => decide
  | succ m =>
    have hEq : w32 (m + 1) + 0xffffffff#32 = w32 m := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [hEq]
    have hi : (w32 m).toInt = (m : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat]; omega
    simp only [branchCond, BitVec.slt, hi, show (0#32 : W32).toInt = 0 from rfl]
    simp [show ¬ ((m : Int) < 0) by omega]

private theorem w32_idx_pred (m : Nat) (_hm : m < 65) :
    w32 (m + 1) + 0xffffffff#32 = w32 m ∧
    w32 m + (-1 : Int64).toBitVec.setWidth 32 = w32 m + 0xffffffff#32 := by
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  refine ⟨?_, by rw [hm1]⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-! ## 3. Merge-Pick Step (`0x652..0x6be`) & Inductive Shamir Loop (`0x652..0x7a0`) -/

private noncomputable def c1ShLdIdxOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x652, .lw .x13 .x2 552, 4), (0x656, .lw .x14 .x2 556, 4)]
private noncomputable def c1ShLd1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x65e, .imm .slli .x15 .x13 1, 4), (0x662, .imm .addi .x5 .x2 288, 4),
   (0x666, .bin .add .x5 .x5 .x15, 2), (0x668, .lhu .x11 .x5 0, 4)]
private noncomputable def c1ShLd2CmpOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x670, .imm .slli .x15 .x14 1, 4), (0x674, .imm .addi .x5 .x2 376, 4),
   (0x678, .bin .add .x5 .x5 .x15, 2), (0x67a, .lhu .x12 .x5 0, 4),
   (0x67e, .imm .srli .x5 .x11 7, 4), (0x682, .imm .srli .x6 .x12 7, 4)]
private noncomputable def c1ShTake1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x68a, .bin .add .x9 .x0 .x11, 2), (0x68c, .imm .addi .x13 .x13 (-1), 2),
   (0x68e, .sw .x13 .x2 552, 4)]
private noncomputable def c1ShLd2OnlyOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x698, .imm .slli .x15 .x14 1, 4), (0x69c, .imm .addi .x5 .x2 376, 4),
   (0x6a0, .bin .add .x5 .x5 .x15, 2), (0x6a2, .lhu .x12 .x5 0, 4)]
private noncomputable def c1ShTake2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x6a6, .bin .add .x9 .x0 .x12, 2), (0x6a8, .imm .addi .x14 .x14 (-1), 2),
   (0x6aa, .sw .x14 .x2 556, 4)]
private noncomputable def c1ShDispOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x6ae, .sw .x9 .x2 572, 4), (0x6b2, .imm .srli .x13 .x9 7, 4),
   (0x6b6, .lw .x14 .x2 568, 4)]

private theorem cert_shLdIdx : decodeMegaBlock 1 0x652 2 = some c1ShLdIdxOps := by decide
private theorem cert_shBrI1 : checkBranchAt 1 0x65a 2 .x13 .x0 58 4 = true := by decide
private theorem cert_shLd1 : decodeMegaBlock 1 0x65e 4 = some c1ShLd1Ops := by decide
private theorem cert_shBrI2a : checkBranchAt 1 0x66c 2 .x14 .x0 30 4 = true := by decide
private theorem cert_shLd2C : decodeMegaBlock 1 0x670 6 = some c1ShLd2CmpOps := by decide
private theorem cert_shBrCmp : checkBranchAt 1 0x686 4 .x5 .x6 32 4 = true := by decide
private theorem cert_shTk1 : decodeMegaBlock 1 0x68a 3 = some c1ShTake1Ops := by decide
private theorem cert_shJTk1 : checkJalAt 1 0x692 .x0 28 2 = true := by decide
private theorem cert_shBrI2b : checkBranchAt 1 0x694 2 .x14 .x0 226 4 = true := by decide
private theorem cert_shLd2O : decodeMegaBlock 1 0x698 4 = some c1ShLd2OnlyOps := by decide
private theorem cert_shTk2 : decodeMegaBlock 1 0x6a6 3 = some c1ShTake2Ops := by decide
private theorem cert_shDisp : decodeMegaBlock 1 0x6ae 3 = some c1ShDispOps := by decide
private theorem cert_shBrInf : checkBranchAt 1 0x6ba 1 .x14 .x0 32 2 = true := by decide

private theorem c1_sh_dispatch_exec (c0 : CSt) (im0 : Imem) (entry : W32) (tgtBit : Nat)
    (isInf : Bool) (hent : entry.ushiftRight 7 = w32 tgtBit)
    (hinfRd : im0.readWord ((c1Sp + 568#32).extractLsb' 2 10) = if isInf then 1#32 else 0#32)
    (hpc : c0.pc = 0x6ae#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp) (h9 : getSReg c0 .x9 = entry) :
    let im1 := im0.writeWord ((c1Sp + 572#32).extractLsb' 2 10) entry
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = (if isInf then 0x6da#32 else 0x6bc#32) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      getSReg c1 .x2 = c1Sp ∧ getSReg c1 .x13 = w32 tgtBit ∧
      imemAgreeOutside im0 im1 1023 1024 := by
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have h572S : isMegaStackWordAddr 1 (c1Sp + 572#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have h568L : isLocalWordAddr (c1Sp + 568#32) := by refine ⟨?_, ?_⟩ <;> decide
  let im1 := im0.writeWord ((c1Sp + 572#32).extractLsb' 2 10) entry
  have hld1 : MegaImemLoaded 1 im1 := megaImemLoaded_writeWord_stack hld h572S
  have hag1 : imemAgreeOutside im0 im1 1023 1024 :=
    imemAgreeOutside_writeWord_addr (a := c1Sp + 572#32) (by decide) (by decide) (by decide)
  let r0 := evalMegaBlock c1ShDispOps c0 im0 []
  have hblk := coreIoExec_of_megaBlock 1 3 0x6ae c1ShDispOps cert_shDisp c0 im0 [] hpc hnt hnp hld
    (by simp only [c1ShDispOps, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hsp,
      i64w (572 : Int64) 572#32, i64w (568 : Int64) 568#32, h572S, h568L, and_self])
  dsimp only at hblk
  have him0 : r0.2.1 = im1 := by
    simp only [r0, c1ShDispOps, evalMegaBlock, execMegaMini, getSReg_with_pc, hsp, h9,
      i64w (572 : Int64) 572#32, im1]
  have hpc0 : r0.1.pc = 0x6ba#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hnt0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hinf1 : im1.readWord ((c1Sp + 568#32).extractLsb' 2 10) = if isInf then 1#32 else 0#32 := by
    rw [hag1 _ (Or.inl (by decide)), hinfRd]
  have hreg0 : getSReg r0.1 .x2 = c1Sp ∧ getSReg r0.1 .x13 = w32 tgtBit ∧
      getSReg r0.1 .x14 = (if isInf then 1#32 else 0#32) := by
    simp only [r0, c1ShDispOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
      hsp, h9, i64w (572 : Int64) 572#32, i64n (7 : Int64) 7, i64w (568 : Int64) 568#32, hent]
    exact ⟨trivial, trivial, hinf1⟩
  have hbr := coreIoExec_branch_tgt 1 0x6ba 1 .x14 .x0 32 2 0x6da#32 0x6bc#32 cert_shBrInf
    (by decide) (by decide) (by decide) r0.1 im1 hpc0 hnt0 hnp0 hld1
  have hcond : branchCond 1 (getSReg r0.1 .x14) (getSReg r0.1 .x0) = isInf := by
    rw [hreg0.2.2, c1_getSReg_x0_d]; cases isInf <;> rfl
  have hbr' : CoreIoExec 1 [(0x6ba#32, .pure)] (fun c im => c = r0.1 ∧ im = im1)
      (fun c im => c = { r0.1 with pc := if isInf then 0x6da#32 else 0x6bc#32 } ∧ im = im1 ∧
        c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
    simpa [hcond] using hbr
  have hblk' : CoreIoExec 1 (evalMegaBlock c1ShDispOps c0 im0 []).2.2.2
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = r0.1 ∧ im = im1) :=
    hblk.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, him0 ▸ h.2.1⟩)
  refine ⟨_, { r0.1 with pc := if isInf then 0x6da#32 else 0x6bc#32 }, ?_, hblk'.trans hbr',
    rfl, hnt0, hnp0, hld1, by rw [getSReg_with_pc]; exact hreg0.1,
    by rw [getSReg_with_pc]; exact hreg0.2.1, hag1⟩
  simp only [commProj_append, show commProj (evalMegaBlock c1ShDispOps c0 im0 []).2.2.2 =
    [] from rfl, show commProj [(0x6ba#32, .pure)] = [] from rfl, List.nil_append]

private theorem c1_sh_pick_exec (c0 : CSt) (im0 : Imem) (r1 r2 : List WnafRec)
    (n1 n2 : Nat) (hn1 : n1 ≤ r1.length) (hn2 : n2 ≤ r2.length)
    (hr1L : r1.length ≤ 43) (hr2L : r2.length ≤ 65)
    (hr1B : ∀ r ∈ r1, r.bitPos ≤ 256 ∧ r.absVal < 32)
    (hr2B : ∀ r ∈ r2, r.bitPos ≤ 256 ∧ r.absVal < 8)
    (hhw1 : readWnafHws im0 (c1Sp + 288#32) r1.length = r1.map (wnafRecHw 0))
    (hhw2 : readWnafHws im0 (c1Sp + 376#32) r2.length = r2.map (wnafRecHw 16))
    (hi1 : im0.readWord ((c1Sp + 552#32).extractLsb' 2 10) = w32 n1 + 0xffffffff#32)
    (hi2 : im0.readWord ((c1Sp + 556#32).extractLsb' 2 10) = w32 n2 + 0xffffffff#32)
    (hpc : c0.pc = 0x652#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp) :
    match c1PickEntry r1 r2 n1 n2 with
    | none =>
      ∃ tr c1,
        commProj tr = [] ∧
        CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 1 im) ∧
        c1.pc = 0x776#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ getSReg c1 .x2 = c1Sp
    | some (hw, n1', n2') =>
      ∃ tr c1 im1,
        commProj tr = [] ∧
        CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 1 im) ∧
        c1.pc = 0x6ae#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
        getSReg c1 .x2 = c1Sp ∧ getSReg c1 .x9 = hw.zeroExtend 32 ∧
        im1.readWord ((c1Sp + 552#32).extractLsb' 2 10) = w32 n1' + 0xffffffff#32 ∧
        im1.readWord ((c1Sp + 556#32).extractLsb' 2 10) = w32 n2' + 0xffffffff#32 ∧
        imemAgreeOutside im0 im1 1018 1020 := by
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw9 : isWritableSReg .x9 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  have h552S : isMegaStackWordAddr 1 (c1Sp + 552#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have h556S : isMegaStackWordAddr 1 (c1Sp + 556#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have h552L : isLocalWordAddr (c1Sp + 552#32) := isMegaStackWordAddr_local h552S
  have h556L : isLocalWordAddr (c1Sp + 556#32) := isMegaStackWordAddr_local h556S
  -- Common header: load i1, i2 and branch on i1 < 0
  let r0 := evalMegaBlock c1ShLdIdxOps c0 im0 []
  have hblk0 := coreIoExec_of_megaBlock 1 2 0x652 c1ShLdIdxOps cert_shLdIdx c0 im0 []
    hpc hnt hnp hld (by simp only [c1ShLdIdxOps, MegaBlockPre, MegaMiniPre, execMegaMini,
      getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hsp,
      i64w (552 : Int64) 552#32, i64w (556 : Int64) 556#32, h552L, h556L, and_self])
  dsimp only at hblk0
  have hpc0 : r0.1.pc = 0x65a#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hnt0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hreg0 : getSReg r0.1 .x2 = c1Sp ∧ getSReg r0.1 .x13 = w32 n1 + 0xffffffff#32 ∧
      getSReg r0.1 .x14 = w32 n2 + 0xffffffff#32 := by
    simp only [r0, c1ShLdIdxOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
      hsp, i64w (552 : Int64) 552#32, i64w (556 : Int64) 556#32, hi1, hi2, and_self]
  have hbr1 := coreIoExec_branch_tgt 1 0x65a 2 .x13 .x0 58 4 0x694#32 0x65e#32 cert_shBrI1
    (by decide) (by decide) (by decide) r0.1 im0 hpc0 hnt0 hnp0 hld
  have hhalf1 : ∀ (m : Nat) (hm : m < r1.length),
      let addr := c1Sp + 288#32 + (w32 m <<< 1)
      isLocalHalfAddr (addr + 0#32) ∧ imemReadHalf im0 (addr + 0#32) = wnafRecHw 0 r1[m] := by
    intro m hm
    have hsh : (w32 m <<< 1) = w32 (2 * m) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    have hbase : (c1Sp + 288#32).toNat = 3808 := by decide
    have hadd : (c1Sp + 288#32 + w32 (2 * m)).toNat = 3808 + 2 * m := by
      rw [w32_add_nat_eq _ _ (by omega), hbase]
    have hrd : imemReadHalf im0 (c1Sp + 288#32 + w32 (2 * m)) = wnafRecHw 0 r1[m] := by
      have h1 := readWnafHws_getElem im0 (c1Sp + 288#32) r1.length m hm
      rw [← h1]
      have h2 := congrArg (fun l => l[m]?) hhw1
      rw [List.getElem?_eq_getElem (by rw [readWnafHws_length]; exact hm),
        List.getElem?_eq_getElem (by rw [List.length_map]; exact hm), List.getElem_map] at h2
      exact Option.some.inj h2
    refine ⟨?_, ?_⟩
    · simp only [hsh, BitVec.add_zero, isLocalHalfAddr]; omega
    · simp only [hsh, BitVec.add_zero, hrd]
  have hhalf2 : ∀ (m : Nat) (hm : m < r2.length),
      let addr := c1Sp + 376#32 + (w32 m <<< 1)
      isLocalHalfAddr (addr + 0#32) ∧ imemReadHalf im0 (addr + 0#32) = wnafRecHw 16 r2[m] := by
    intro m hm
    have hsh : (w32 m <<< 1) = w32 (2 * m) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    have hbase : (c1Sp + 376#32).toNat = 3896 := by decide
    have hadd : (c1Sp + 376#32 + w32 (2 * m)).toNat = 3896 + 2 * m := by
      rw [w32_add_nat_eq _ _ (by omega), hbase]
    have hrd : imemReadHalf im0 (c1Sp + 376#32 + w32 (2 * m)) = wnafRecHw 16 r2[m] := by
      have h1 := readWnafHws_getElem im0 (c1Sp + 376#32) r2.length m hm
      rw [← h1]
      have h2 := congrArg (fun l => l[m]?) hhw2
      rw [List.getElem?_eq_getElem (by rw [readWnafHws_length]; exact hm),
        List.getElem?_eq_getElem (by rw [List.length_map]; exact hm), List.getElem_map] at h2
      exact Option.some.inj h2
    refine ⟨?_, ?_⟩
    · simp only [hsh, BitVec.add_zero, isLocalHalfAddr]; omega
    · simp only [hsh, BitVec.add_zero, hrd]
  -- Helper for take2 block at 0x6a6
  have hTake2 : ∀ (cT : CSt) (m2 : Nat) (hw : BitVec 16), m2 < 65 →
      cT.pc = 0x6a6#32 → cT.trapped = false → cT.pendingWb = none →
      getSReg cT .x2 = c1Sp → getSReg cT .x12 = hw.zeroExtend 32 →
      getSReg cT .x14 = w32 m2 →
      ∃ tr c1 im1,
        commProj tr = [] ∧
        CoreIoExec 1 tr (fun c im => c = cT ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 1 im) ∧
        c1.pc = 0x6ae#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
        getSReg c1 .x2 = c1Sp ∧ getSReg c1 .x9 = hw.zeroExtend 32 ∧
        im1.readWord ((c1Sp + 552#32).extractLsb' 2 10) = w32 n1 + 0xffffffff#32 ∧
        im1.readWord ((c1Sp + 556#32).extractLsb' 2 10) = w32 m2 + 0xffffffff#32 ∧
        imemAgreeOutside im0 im1 1018 1020 := by
    intro cT m2 hw hm2 hpcT hntT hnpT hspT h12T h14T
    let rT := evalMegaBlock c1ShTake2Ops cT im0 []
    have hblkT := coreIoExec_of_megaBlock 1 3 0x6a6 c1ShTake2Ops cert_shTk2 cT im0 []
      hpcT hntT hnpT hld (by simp only [c1ShTake2Ops, MegaBlockPre, MegaMiniPre, execMegaMini,
        getSReg_with_pc, getSReg_setSReg_ite _ hw9, getSReg_setSReg_ite _ hw14, reduceCtorEq,
        ↓reduceIte, hspT, i64w (556 : Int64) 556#32, h556S, and_self])
    dsimp only at hblkT
    let im1 := im0.writeWord ((c1Sp + 556#32).extractLsb' 2 10) (w32 m2 + 0xffffffff#32)
    have him1 : rT.2.1 = im1 := by
      simp only [rT, c1ShTake2Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw9, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
        hspT, h14T, (w32_idx_pred m2 hm2).2, i64w (556 : Int64) 556#32, im1]
    have hld1 : MegaImemLoaded 1 im1 := megaImemLoaded_writeWord_stack hld h556S
    have hag1 : imemAgreeOutside im0 im1 1019 1020 :=
      imemAgreeOutside_writeWord_addr (a := c1Sp + 556#32) (by decide) (by decide) (by decide)
    have hpc1 : rT.1.pc = 0x6ae#32 := by rw [evalMegaBlock_pc, hpcT]; decide
    have hreg1 : getSReg rT.1 .x2 = c1Sp ∧ getSReg rT.1 .x9 = hw.zeroExtend 32 := by
      simp only [rT, c1ShTake2Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw9, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
        c1_getSReg_x0_d, BitVec.zero_add, hspT, h12T, and_self]
    refine ⟨_, rT.1, im1, rfl,
      hblkT.conseq (fun _ _ h => h) (fun c im h => ⟨h.1, him1 ▸ h.2.1, h.2.2⟩),
      hpc1, (evalMegaBlock_trapped ..).trans hntT, (evalMegaBlock_pendingWb ..).trans hnpT,
      hld1, hreg1.1, hreg1.2, by rw [hag1 _ (Or.inl (by decide)), hi1],
      WordMem.readWord_writeWord_same .., imemAgreeOutside_mono hag1 (by decide) (Nat.le_refl _)⟩
  -- Helper for take1 block at 0x68a + j 0x6ae
  have hTake1 : ∀ (cT : CSt) (m1 : Nat) (hw : BitVec 16), m1 < 43 →
      cT.pc = 0x68a#32 → cT.trapped = false → cT.pendingWb = none →
      getSReg cT .x2 = c1Sp → getSReg cT .x11 = hw.zeroExtend 32 →
      getSReg cT .x13 = w32 m1 →
      ∃ tr c1 im1,
        commProj tr = [] ∧
        CoreIoExec 1 tr (fun c im => c = cT ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 1 im) ∧
        c1.pc = 0x6ae#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
        getSReg c1 .x2 = c1Sp ∧ getSReg c1 .x9 = hw.zeroExtend 32 ∧
        im1.readWord ((c1Sp + 552#32).extractLsb' 2 10) = w32 m1 + 0xffffffff#32 ∧
        im1.readWord ((c1Sp + 556#32).extractLsb' 2 10) = w32 n2 + 0xffffffff#32 ∧
        imemAgreeOutside im0 im1 1018 1020 := by
    intro cT m1 hw hm1 hpcT hntT hnpT hspT h11T h13T
    let rT := evalMegaBlock c1ShTake1Ops cT im0 []
    have hblkT := coreIoExec_of_megaBlock 1 3 0x68a c1ShTake1Ops cert_shTk1 cT im0 []
      hpcT hntT hnpT hld (by simp only [c1ShTake1Ops, MegaBlockPre, MegaMiniPre, execMegaMini,
        getSReg_with_pc, getSReg_setSReg_ite _ hw9, getSReg_setSReg_ite _ hw13, reduceCtorEq,
        ↓reduceIte, hspT, i64w (552 : Int64) 552#32, h552S, and_self])
    dsimp only at hblkT
    let im1 := im0.writeWord ((c1Sp + 552#32).extractLsb' 2 10) (w32 m1 + 0xffffffff#32)
    have him1 : rT.2.1 = im1 := by
      simp only [rT, c1ShTake1Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw9, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
        hspT, h13T, (w32_idx_pred m1 (by omega)).2, i64w (552 : Int64) 552#32, im1]
    have hld1 : MegaImemLoaded 1 im1 := megaImemLoaded_writeWord_stack hld h552S
    have hag1 : imemAgreeOutside im0 im1 1018 1019 :=
      imemAgreeOutside_writeWord_addr (a := c1Sp + 552#32) (by decide) (by decide) (by decide)
    have hpc1 : rT.1.pc = 0x692#32 := by rw [evalMegaBlock_pc, hpcT]; decide
    have hnt1 : rT.1.trapped = false := (evalMegaBlock_trapped ..).trans hntT
    have hnp1 : rT.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpT
    have hreg1 : getSReg rT.1 .x2 = c1Sp ∧ getSReg rT.1 .x9 = hw.zeroExtend 32 := by
      simp only [rT, c1ShTake1Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw9, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
        c1_getSReg_x0_d, BitVec.zero_add, hspT, h11T, and_self]
    have hj := coreIoExec_jal_tgt 1 0x692 .x0 28 2 0x6ae#32 0x694#32 cert_shJTk1
      (by decide) (by decide) (by decide) rT.1 im1 hpc1 hnt1 hnp1 hld1
    have hblkT' : CoreIoExec 1 (evalMegaBlock c1ShTake1Ops cT im0 []).2.2.2
        (fun c im => c = cT ∧ im = im0) (fun c im => c = rT.1 ∧ im = im1) :=
      hblkT.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, him1 ▸ h.2.1⟩)
    refine ⟨_, { setSReg rT.1 .x0 0x694#32 with pc := 0x6ae#32 }, im1, ?_, hblkT'.trans hj,
      rfl, by simp only [setSReg_trapped, hnt1], by simp only [setSReg_pendingWb, hnp1], hld1,
      by rw [getSReg_with_pc]; exact hreg1.1, by rw [getSReg_with_pc]; exact hreg1.2,
      WordMem.readWord_writeWord_same .., by rw [hag1 _ (Or.inr (by decide)), hi2],
      imemAgreeOutside_mono hag1 (Nat.le_refl _) (by decide)⟩
    simp only [commProj_append, show commProj (evalMegaBlock c1ShTake1Ops cT im0 []).2.2.2 =
      [] from rfl, show commProj [(0x692#32, .pure)] = [] from rfl, List.nil_append]
  cases n1 with
  | zero =>
    have hc1T : branchCond 2 (getSReg r0.1 .x13) (getSReg r0.1 .x0) = true := by
      rw [hreg0.2.1, c1_getSReg_x0_d, slt_idx_zero 0 (by decide)]; rfl
    let c94 := { r0.1 with pc := 0x694#32 }
    have hbr1' : CoreIoExec 1 [(0x65a#32, .pure)] (fun c im => c = r0.1 ∧ im = im0)
        (fun c im => c = c94 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) := by simpa [hc1T, c94] using hbr1
    have hbr2 := coreIoExec_branch_tgt 1 0x694 2 .x14 .x0 226 4 0x776#32 0x698#32 cert_shBrI2b
      (by decide) (by decide) (by decide) c94 im0 rfl hnt0 hnp0 hld
    cases n2 with
    | zero =>
      dsimp only [c1PickEntry]
      have hc2T : branchCond 2 (getSReg c94 .x14) (getSReg c94 .x0) = true := by
        rw [getSReg_with_pc, hreg0.2.2, c1_getSReg_x0_d, slt_idx_zero 0 (by decide)]; rfl
      have hbr2' : CoreIoExec 1 [(0x694#32, .pure)] (fun c im => c = c94 ∧ im = im0)
          (fun c im => c = { c94 with pc := 0x776#32 } ∧ im = im0 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 1 im) := by simpa [hc2T] using hbr2
      refine ⟨_, { c94 with pc := 0x776#32 }, ?_,
        (hblk0.trans (hbr1'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
          (hbr2'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
        rfl, hnt0, hnp0, by simp only [c94, getSReg_with_pc, hreg0.1]⟩
      simp only [commProj_append, show commProj (evalMegaBlock c1ShLdIdxOps c0 im0 []).2.2.2 =
        [] from rfl, show commProj [(0x65a#32, .pure)] = [] from rfl,
        show commProj [(0x694#32, .pure)] = [] from rfl, List.nil_append]
    | succ m2 =>
      dsimp only [c1PickEntry]
      have hm2 : m2 < r2.length := by omega
      rw [list_getD_eq hm2]
      have hc2F : branchCond 2 (getSReg c94 .x14) (getSReg c94 .x0) = false := by
        rw [getSReg_with_pc, hreg0.2.2, c1_getSReg_x0_d, slt_idx_zero (m2 + 1) (by omega)]; rfl
      let c98 := { c94 with pc := 0x698#32 }
      have hbr2' : CoreIoExec 1 [(0x694#32, .pure)] (fun c im => c = c94 ∧ im = im0)
          (fun c im => c = c98 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 1 im) := by simpa [hc2F, c98] using hbr2
      have ⟨hloc2, hrd2⟩ := hhalf2 m2 hm2
      have h14_98 : getSReg c98 .x14 = w32 m2 := by
        rw [getSReg_with_pc, getSReg_with_pc, hreg0.2.2, (w32_idx_pred m2 (by omega)).1]
      let r2o := evalMegaBlock c1ShLd2OnlyOps c98 im0 []
      have hblk2 := coreIoExec_of_megaBlock 1 4 0x698 c1ShLd2OnlyOps cert_shLd2O c98 im0 []
        rfl hnt0 hnp0 hld (by simp only [c1ShLd2OnlyOps, MegaBlockPre, MegaMiniPre, execMegaMini,
          evalMegaImmOp, evalMegaBinOp, getSReg_with_pc, getSReg_setSReg_ite _ hw5,
          getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, c98, c94, hreg0.1,
          h14_98, i64n (1 : Int64) 1, i64w (376 : Int64) 376#32, i64w (0 : Int64) 0#32, hloc2,
          and_self])
      dsimp only at hblk2
      have hpc2 : r2o.1.pc = 0x6a6#32 := by rw [evalMegaBlock_pc]; dsimp [c98]; decide
      have hreg2 : getSReg r2o.1 .x2 = c1Sp ∧
        getSReg r2o.1 .x12 = (wnafRecHw 16 r2[m2]).zeroExtend 32 ∧
          getSReg r2o.1 .x14 = w32 m2 := by
        simp only [r2o, c1ShLd2OnlyOps, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
          getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw12,
          getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, c98, c94, hreg0.1, h14_98,
          i64n (1 : Int64) 1, i64w (376 : Int64) 376#32, i64w (0 : Int64) 0#32, hrd2, and_self]
      obtain ⟨trT, cEnd, im1, hcmT, hexT, hrest⟩ :=
        hTake2 r2o.1 m2 (wnafRecHw 16 r2[m2]) (by omega) hpc2
          ((evalMegaBlock_trapped ..).trans hnt0)
          ((evalMegaBlock_pendingWb ..).trans hnp0) hreg2.1 hreg2.2.1 hreg2.2.2
      refine ⟨_, cEnd, im1, ?_,
        (((hblk0.trans (hbr1'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
          (hbr2'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
          (hblk2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
          (hexT.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)), hrest⟩
      simp only [commProj_append, show commProj (evalMegaBlock c1ShLdIdxOps c0 im0 []).2.2.2 =
        [] from rfl, show commProj [(0x65a#32, .pure)] = [] from rfl,
        show commProj [(0x694#32, .pure)] = [] from rfl,
        show commProj (evalMegaBlock c1ShLd2OnlyOps c98 im0 []).2.2.2 = [] from rfl, hcmT,
        List.nil_append]
  | succ m1 =>
    have hm1 : m1 < r1.length := by omega
    have hc1F : branchCond 2 (getSReg r0.1 .x13) (getSReg r0.1 .x0) = false := by
      rw [hreg0.2.1, c1_getSReg_x0_d, slt_idx_zero (m1 + 1) (by omega)]; rfl
    let c5e := { r0.1 with pc := 0x65e#32 }
    have hbr1' : CoreIoExec 1 [(0x65a#32, .pure)] (fun c im => c = r0.1 ∧ im = im0)
        (fun c im => c = c5e ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) := by simpa [hc1F, c5e] using hbr1
    have ⟨hloc1, hrd1⟩ := hhalf1 m1 hm1
    have h13_5e : getSReg c5e .x13 = w32 m1 := by
      rw [getSReg_with_pc, hreg0.2.1, (w32_idx_pred m1 (by omega)).1]
    let r1l := evalMegaBlock c1ShLd1Ops c5e im0 []
    have hblk1 := coreIoExec_of_megaBlock 1 4 0x65e c1ShLd1Ops cert_shLd1 c5e im0 []
      rfl hnt0 hnp0 hld (by simp only [c1ShLd1Ops, MegaBlockPre, MegaMiniPre, execMegaMini,
        evalMegaImmOp, evalMegaBinOp, getSReg_with_pc, getSReg_setSReg_ite _ hw5,
        getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, c5e, hreg0.1, h13_5e,
        i64n (1 : Int64) 1, i64w (288 : Int64) 288#32, i64w (0 : Int64) 0#32, hloc1, and_self])
    dsimp only at hblk1
    have hpc1 : r1l.1.pc = 0x66c#32 := by rw [evalMegaBlock_pc]; dsimp [c5e]; decide
    have hnt1 : r1l.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt0
    have hnp1 : r1l.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp0
    have hreg1 : getSReg r1l.1 .x2 = c1Sp ∧
      getSReg r1l.1 .x11 = (wnafRecHw 0 r1[m1]).zeroExtend 32 ∧
        getSReg r1l.1 .x13 = w32 m1 ∧ getSReg r1l.1 .x14 = w32 n2 + 0xffffffff#32 := by
      simp only [r1l, c1ShLd1Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw11,
        getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, c5e, hreg0.1, hreg0.2.2, h13_5e,
        i64n (1 : Int64) 1, i64w (288 : Int64) 288#32, i64w (0 : Int64) 0#32, hrd1, and_self]
    have hbr2 := coreIoExec_branch_tgt 1 0x66c 2 .x14 .x0 30 4 0x68a#32 0x670#32 cert_shBrI2a
      (by decide) (by decide) (by decide) r1l.1 im0 hpc1 hnt1 hnp1 hld
    cases n2 with
    | zero =>
      dsimp only [c1PickEntry]
      rw [list_getD_eq hm1]
      have hc2T : branchCond 2 (getSReg r1l.1 .x14) (getSReg r1l.1 .x0) = true := by
        rw [hreg1.2.2.2, c1_getSReg_x0_d, slt_idx_zero 0 (by decide)]; rfl
      let c8a := { r1l.1 with pc := 0x68a#32 }
      have hbr2' : CoreIoExec 1 [(0x66c#32, .pure)] (fun c im => c = r1l.1 ∧ im = im0)
          (fun c im => c = c8a ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 1 im) := by simpa [hc2T, c8a] using hbr2
      obtain ⟨trT, cEnd, im1, hcmT, hexT, hrest⟩ :=
        hTake1 c8a m1 (wnafRecHw 0 r1[m1]) (by omega) rfl hnt1 hnp1
          (by rw [getSReg_with_pc]; exact hreg1.1) (by rw [getSReg_with_pc]; exact hreg1.2.1)
          (by rw [getSReg_with_pc]; exact hreg1.2.2.1)
      refine ⟨_, cEnd, im1, ?_,
        (((hblk0.trans (hbr1'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
          (hblk1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
          (hbr2'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
          (hexT.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)), hrest⟩
      simp only [commProj_append, show commProj (evalMegaBlock c1ShLdIdxOps c0 im0 []).2.2.2 =
        [] from rfl, show commProj [(0x65a#32, .pure)] = [] from rfl,
        show commProj (evalMegaBlock c1ShLd1Ops c5e im0 []).2.2.2 = [] from rfl,
        show commProj [(0x66c#32, .pure)] = [] from rfl, hcmT, List.nil_append]
    | succ m2 =>
      dsimp only [c1PickEntry]
      have hm2 : m2 < r2.length := by omega
      rw [list_getD_eq hm1, list_getD_eq hm2]
      have hc2F : branchCond 2 (getSReg r1l.1 .x14) (getSReg r1l.1 .x0) = false := by
        rw [hreg1.2.2.2, c1_getSReg_x0_d, slt_idx_zero (m2 + 1) (by omega)]; rfl
      let c70 := { r1l.1 with pc := 0x670#32 }
      have hbr2' : CoreIoExec 1 [(0x66c#32, .pure)] (fun c im => c = r1l.1 ∧ im = im0)
          (fun c im => c = c70 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 1 im) := by simpa [hc2F, c70] using hbr2
      have ⟨hloc2, hrd2⟩ := hhalf2 m2 hm2
      have h14_70 : getSReg c70 .x14 = w32 m2 := by
        rw [getSReg_with_pc, hreg1.2.2.2, (w32_idx_pred m2 (by omega)).1]
      have hb1 := hr1B r1[m1] (List.getElem_mem hm1)
      have hb2 := hr2B r2[m2] (List.getElem_mem hm2)
      have hsh1 := (wnafRecHw_fields 0 r1[m1] hb1.1 hb1.2 (Or.inl ⟨rfl, hb1.2⟩)).1
      have hsh2 := (wnafRecHw_fields 16 r2[m2] hb2.1 (by omega) (Or.inr ⟨rfl, hb2.2⟩)).1
      let r2c := evalMegaBlock c1ShLd2CmpOps c70 im0 []
      have hblk2 := coreIoExec_of_megaBlock 1 6 0x670 c1ShLd2CmpOps cert_shLd2C c70 im0 []
        rfl hnt1 hnp1 hld (by simp only [c1ShLd2CmpOps, MegaBlockPre, MegaMiniPre, execMegaMini,
          evalMegaImmOp, evalMegaBinOp, getSReg_with_pc, getSReg_setSReg_ite _ hw5,
          getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, c70, hreg1.1, h14_70,
          i64n (1 : Int64) 1, i64w (376 : Int64) 376#32, i64w (0 : Int64) 0#32, hloc2, and_self])
      dsimp only at hblk2
      have hpc2 : r2c.1.pc = 0x686#32 := by rw [evalMegaBlock_pc]; dsimp [c70]; decide
      have hnt2 : r2c.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt1
      have hnp2 : r2c.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp1
      have hreg2 : getSReg r2c.1 .x2 = c1Sp ∧
          getSReg r2c.1 .x11 = (wnafRecHw 0 r1[m1]).zeroExtend 32 ∧
          getSReg r2c.1 .x12 = (wnafRecHw 16 r2[m2]).zeroExtend 32 ∧
          getSReg r2c.1 .x13 = w32 m1 ∧ getSReg r2c.1 .x14 = w32 m2 ∧
          getSReg r2c.1 .x5 = w32 r1[m1].bitPos ∧ getSReg r2c.1 .x6 = w32 r2[m2].bitPos := by
        simp only [r2c, c1ShLd2CmpOps, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
          getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6,
          getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte,
          c70, hreg1.1, hreg1.2.1, hreg1.2.2.1, h14_70, i64n (1 : Int64) 1,
          i64w (376 : Int64) 376#32, i64w (0 : Int64) 0#32, i64n (7 : Int64) 7,
          hrd2, hsh1, hsh2, and_self]
      have hbr3 := coreIoExec_branch_tgt 1 0x686 4 .x5 .x6 32 4 0x6a6#32 0x68a#32 cert_shBrCmp
        (by decide) (by decide) (by decide) r2c.1 im0 hpc2 hnt2 hnp2 hld
      have hult : branchCond 4 (w32 r1[m1].bitPos) (w32 r2[m2].bitPos) =
          decide (r1[m1].bitPos < r2[m2].bitPos) := by
        simp only [branchCond, BitVec.ult, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : r1[m1].bitPos < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : r2[m2].bitPos < 2 ^ 32)]
      have hpreC := (((hblk0.trans (hbr1'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h =>
        h))).trans
        (hblk1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hbr2'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hblk2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
      by_cases hlt : r1[m1].bitPos < r2[m2].bitPos
      · rw [ite_eq_left hlt]
        have hc3T : branchCond 4 (getSReg r2c.1 .x5) (getSReg r2c.1 .x6) = true := by
          rw [hreg2.2.2.2.2.2.1, hreg2.2.2.2.2.2.2, hult, decide_eq_true hlt]
        let ca6 := { r2c.1 with pc := 0x6a6#32 }
        have hbr3' : CoreIoExec 1 [(0x686#32, .pure)] (fun c im => c = r2c.1 ∧ im = im0)
            (fun c im => c = ca6 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
              MegaImemLoaded 1 im) := by simpa [hc3T, ca6] using hbr3
        obtain ⟨trT, cEnd, im1, hcmT, hexT, hrest⟩ :=
          hTake2 ca6 m2 (wnafRecHw 16 r2[m2]) (by omega) rfl hnt2 hnp2
            (by rw [getSReg_with_pc]; exact hreg2.1) (by rw [getSReg_with_pc]; exact hreg2.2.2.1)
            (by rw [getSReg_with_pc]; exact hreg2.2.2.2.2.1)
        refine ⟨_, cEnd, im1, ?_,
          (hpreC.trans (hbr3'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
            (hexT.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)), hrest⟩
        simp only [commProj_append, show commProj (evalMegaBlock c1ShLdIdxOps c0 im0 []).2.2.2 =
          [] from rfl, show commProj [(0x65a#32, .pure)] = [] from rfl,
          show commProj (evalMegaBlock c1ShLd1Ops c5e im0 []).2.2.2 = [] from rfl,
          show commProj [(0x66c#32, .pure)] = [] from rfl,
          show commProj (evalMegaBlock c1ShLd2CmpOps c70 im0 []).2.2.2 = [] from rfl,
          show commProj [(0x686#32, .pure)] = [] from rfl, hcmT, List.nil_append]
      · rw [ite_eq_right hlt]
        have hc3F : branchCond 4 (getSReg r2c.1 .x5) (getSReg r2c.1 .x6) = false := by
          rw [hreg2.2.2.2.2.2.1, hreg2.2.2.2.2.2.2, hult, decide_eq_false hlt]
        let c8a := { r2c.1 with pc := 0x68a#32 }
        have hbr3' : CoreIoExec 1 [(0x686#32, .pure)] (fun c im => c = r2c.1 ∧ im = im0)
            (fun c im => c = c8a ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
              MegaImemLoaded 1 im) := by simpa [hc3F, c8a] using hbr3
        obtain ⟨trT, cEnd, im1, hcmT, hexT, hrest⟩ :=
          hTake1 c8a m1 (wnafRecHw 0 r1[m1]) (by omega) rfl hnt2 hnp2
            (by rw [getSReg_with_pc]; exact hreg2.1) (by rw [getSReg_with_pc]; exact hreg2.2.1)
            (by rw [getSReg_with_pc]; exact hreg2.2.2.2.1)
        refine ⟨_, cEnd, im1, ?_,
          (hpreC.trans (hbr3'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
            (hexT.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)), hrest⟩
        simp only [commProj_append, show commProj (evalMegaBlock c1ShLdIdxOps c0 im0 []).2.2.2 =
          [] from rfl, show commProj [(0x65a#32, .pure)] = [] from rfl,
          show commProj (evalMegaBlock c1ShLd1Ops c5e im0 []).2.2.2 = [] from rfl,
          show commProj [(0x66c#32, .pure)] = [] from rfl,
          show commProj (evalMegaBlock c1ShLd2CmpOps c70 im0 []).2.2.2 = [] from rfl,
          show commProj [(0x686#32, .pure)] = [] from rfl, hcmT, List.nil_append]

theorem c1_sh_lp_exec (tblXQ : Fin 4 → L32) (r1 r2 : List WnafRec)
    (htblLt : ∀ j : Fin 4, words32Nat (tblXQ j) < p256)
    (hr1L : r1.length ≤ 43) (hr2L : r2.length ≤ 65)
    (hr1B : ∀ r ∈ r1, r.bitPos ≤ 256 ∧ r.absVal < 32)
    (hr2B : ∀ r ∈ r2, r.bitPos ≤ 256 ∧ r.absVal < 8)
    (stP2 : C1HelperState) (p2Ops : List C1HelperOp) (hp2 : ∀ op ∈ p2Ops, op.valid)
    (fuel : Nat) :
    ∀ (n1 n2 : Nat), n1 + n2 = fuel → n1 ≤ r1.length → n2 ≤ r2.length →
      ∀ (isInf : Bool) (curPos : Nat), curPos ≤ 256 →
      ∀ (accX : L32) (steps : List C1MergeStep) (tailDbls : List C1DblData)
      (c0 : CSt) (im0 : Imem),
      (isInf = false → accX.length = 8 ∧ words32Nat accX < p256) →
      c1ShamirValid r1 r2 fuel n1 n2 isInf curPos steps tailDbls →
      (∀ j : Fin 4, readWords im0 (c1Slot (5 + j.val)) 8 = tblXQ j) →
      readWnafHws im0 (c1Sp + 288#32) r1.length = r1.map (wnafRecHw 0) →
      readWnafHws im0 (c1Sp + 376#32) r2.length = r2.map (wnafRecHw 16) →
      (isInf = false → readWords im0 (c1Slot 0) 8 = accX) →
      im0.readWord ((c1Sp + 552#32).extractLsb' 2 10) = w32 n1 + 0xffffffff#32 →
      im0.readWord ((c1Sp + 556#32).extractLsb' 2 10) = w32 n2 + 0xffffffff#32 →
      im0.readWord ((c1Sp + 560#32).extractLsb' 2 10) = w32 curPos →
      im0.readWord ((c1Sp + 568#32).extractLsb' 2 10) = (if isInf then 1#32 else 0#32) →
      (∀ im' : Imem, (∀ w : BitVec 10, 920 ≤ w.toNat ∧ w.toNat < 1016 →
        im'.readWord w = im0.readWord w) → C1HelperMem im' stP2) →
      c0.pc = 0x652#32 → c0.trapped = false → c0.pendingWb = none →
      MegaImemLoaded 1 im0 → getSReg c0 .x2 = c1Sp →
      ∃ tr c1 im1,
        commProj tr =
          c1ShamirComm tblXQ r1 r2 fuel n1 n2 isInf accX steps tailDbls ++
          [.fifoPush 0 0#32] ++ c1WaitComm ++ (c1HelperLoopSpec stP2 p2Ops).1 ++
          [.evSet 8#24, .halt] ∧
        CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.pc = megaHaltPc 1 ∧ c.trapped = true ∧
            c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
  induction fuel with
  | zero =>
    intro n1 n2 hfuel hn1 hn2 isInf curPos hcur accX steps tailDbls c0 im0 haccV hval
      htbl hhw1 hhw2 haccRd hi1 hi2 hpos hinf hstP2 hpc hnt hnp hld hsp
    have hn10 : n1 = 0 := by omega
    have hn20 : n2 = 0 := by omega
    subst hn10; subst hn20
    dsimp only [c1ShamirValid] at hval
    obtain ⟨_, htlL, htlV⟩ := hval
    obtain ⟨trP, cP, hcmP, hexP, hpcP, hntP, hnpP, hspP⟩ :=
      c1_sh_pick_exec c0 im0 r1 r2 0 0 hn1 hn2 hr1L hr2L hr1B hr2B hhw1 hhw2 hi1 hi2 hpc hnt hnp hld
        hsp
    obtain ⟨trT, cT, imT, hcmT, hexT, hpcT, hntT, hnpT, hldT, hspT, hpresT⟩ :=
      c1_tail_exec cP im0 isInf curPos hcur accX tailDbls haccV htlL htlV haccRd hinf hpos
        hpcP hntP hnpP hld hspP
    obtain ⟨trE, cE, imE, hcmE, hexE⟩ :=
      c1_sh_end_exec cT imT stP2 p2Ops hp2 (hstP2 imT (fun w hw' => hpresT w (Or.inl hw')))
        hpcT hntT hnpT hldT hspT
    have hrun := (hexP.trans (hexT.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexE.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
    refine ⟨_, cE, imE, ?_, hrun⟩
    simp only [commProj_append, hcmP, hcmT, hcmE, List.nil_append, List.append_assoc, c1ShamirComm]
  | succ f ih =>
    intro n1 n2 hfuel hn1 hn2 isInf curPos hcur accX steps tailDbls c0 im0 haccV hval
      htbl hhw1 hhw2 haccRd hi1 hi2 hpos hinf hstP2 hpc hnt hnp hld hsp
    have hne00 : ¬ (n1 = 0 ∧ n2 = 0) := by omega
    have hpickSpec : ∃ hw n1' n2',
        c1PickEntry r1 r2 n1 n2 = some (hw, n1', n2') ∧
        n1' + n2' = f ∧ n1' ≤ r1.length ∧ n2' ≤ r2.length ∧
        (hw.zeroExtend 32).ushiftRight 7 = w32 (c1BitOfHw hw) ∧
        c1BitOfHw hw ≤ 256 ∧ c1IdxOfHw hw < 20 := by
      cases n1 with
      | zero =>
        cases n2 with
        | zero => exact absurd ⟨rfl, rfl⟩ hne00
        | succ m2 =>
          have hm2 : m2 < r2.length := by omega
          have hb := hr2B r2[m2] (List.getElem_mem hm2)
          have hf := wnafRecHw_fields 16 r2[m2] hb.1 (by omega) (Or.inr ⟨rfl, hb.2⟩)
          exact ⟨wnafRecHw 16 r2[m2], 0, m2, by simp only [c1PickEntry, list_getD_eq hm2],
            by omega, by omega, by omega,
            by rw [hf.2.1]; exact hf.1, by rw [hf.2.1]; exact hb.1, hf.2.2⟩
      | succ m1 =>
        have hm1 : m1 < r1.length := by omega
        cases n2 with
        | zero =>
          have hb := hr1B r1[m1] (List.getElem_mem hm1)
          have hf := wnafRecHw_fields 0 r1[m1] hb.1 hb.2 (Or.inl ⟨rfl, hb.2⟩)
          exact ⟨wnafRecHw 0 r1[m1], m1, 0, by simp only [c1PickEntry, list_getD_eq hm1],
            by omega, by omega, by omega,
            by rw [hf.2.1]; exact hf.1, by rw [hf.2.1]; exact hb.1, hf.2.2⟩
        | succ m2 =>
          have hm2 : m2 < r2.length := by omega
          dsimp only [c1PickEntry]
          rw [list_getD_eq hm1, list_getD_eq hm2]
          by_cases hlt : r1[m1].bitPos < r2[m2].bitPos
          · rw [ite_eq_left hlt]
            have hb := hr2B r2[m2] (List.getElem_mem hm2)
            have hf := wnafRecHw_fields 16 r2[m2] hb.1 (by omega) (Or.inr ⟨rfl, hb.2⟩)
            exact ⟨wnafRecHw 16 r2[m2], m1 + 1, m2, rfl, by omega, by omega, by omega,
              by rw [hf.2.1]; exact hf.1, by rw [hf.2.1]; exact hb.1, hf.2.2⟩
          · rw [ite_eq_right hlt]
            have hb := hr1B r1[m1] (List.getElem_mem hm1)
            have hf := wnafRecHw_fields 0 r1[m1] hb.1 hb.2 (Or.inl ⟨rfl, hb.2⟩)
            exact ⟨wnafRecHw 0 r1[m1], m1, m2 + 1, rfl, by omega, by omega, by omega,
              by rw [hf.2.1]; exact hf.1, by rw [hf.2.1]; exact hb.1, hf.2.2⟩
    obtain ⟨hw, n1', n2', hpick, hf', hn1', hn2', hshHw, hbitLe, hidxLt⟩ := hpickSpec
    let entry := hw.zeroExtend 32
    let tgtBit := c1BitOfHw hw
    have hpk := c1_sh_pick_exec c0 im0 r1 r2 n1 n2 hn1 hn2 hr1L hr2L hr1B hr2B hhw1 hhw2 hi1 hi2
      hpc hnt hnp hld hsp
    rw [hpick] at hpk
    obtain ⟨trP, cP, imP, hcmP, hexP, hpcP, hntP, hnpP, hldP, hspP, h9P, hi1P, hi2P, hagP⟩ := hpk
    have hinfP : imP.readWord ((c1Sp + 568#32).extractLsb' 2 10) = if isInf then 1#32 else 0#32 :=
      by
      rw [hagP _ (Or.inr (by decide)), hinf]
    obtain ⟨trD, cD, hcmD, hexD, hpcD, hntD, hnpD, hldD, hspD, h13D, hagD⟩ :=
      c1_sh_dispatch_exec cP imP entry tgtBit isInf hshHw hinfP hpcP hntP hnpP hldP hspP h9P
    let imD := imP.writeWord ((c1Sp + 572#32).extractLsb' 2 10) entry
    have hpresD : ∀ w : BitVec 10, (920 ≤ w.toNat ∧ w.toNat < 1016) →
      imD.readWord w = im0.readWord w :=
      fun w hw' => by rw [hagD w (Or.inl (by omega)), hagP w (Or.inl (by omega))]
    have htblD : ∀ j : Fin 4, readWords imD (c1Slot (5 + j.val)) 8 = tblXQ j :=
      c1_tblXQ_read_of_words hpresD htbl
    have hentD : imD.readWord ((c1Sp + 572#32).extractLsb' 2 10) = entry :=
      WordMem.readWord_writeWord_same ..
    have hi1D : imD.readWord ((c1Sp + 552#32).extractLsb' 2 10) = w32 n1' + 0xffffffff#32 := by
      rw [hagD _ (Or.inl (by decide)), hi1P]
    have hi2D : imD.readWord ((c1Sp + 556#32).extractLsb' 2 10) = w32 n2' + 0xffffffff#32 := by
      rw [hagD _ (Or.inl (by decide)), hi2P]
    have hposD : imD.readWord ((c1Sp + 560#32).extractLsb' 2 10) = w32 curPos := by
      rw [hagD _ (Or.inl (by decide)), hagP _ (Or.inr (by decide)), hpos]
    have hinfD : imD.readWord ((c1Sp + 568#32).extractLsb' 2 10) = if isInf then 1#32 else 0#32 :=
      by
      rw [hagD _ (Or.inl (by decide)), hinfP]
    have hpresBoth : ∀ {imX : Imem}, c1P1TablePreserves imD imX →
        (∀ j : Fin 4, readWords imX (c1Slot (5 + j.val)) 8 = tblXQ j) ∧
        readWnafHws imX (c1Sp + 288#32) r1.length = r1.map (wnafRecHw 0) ∧
        readWnafHws imX (c1Sp + 376#32) r2.length = r2.map (wnafRecHw 16) ∧
        imX.readWord ((c1Sp + 552#32).extractLsb' 2 10) = w32 n1' + 0xffffffff#32 ∧
        imX.readWord ((c1Sp + 556#32).extractLsb' 2 10) = w32 n2' + 0xffffffff#32 ∧
        (∀ im', (∀ w : BitVec 10, 920 ≤ w.toNat ∧ w.toNat < 1016 →
          im'.readWord w = imX.readWord w) → C1HelperMem im' stP2) := by
      intro imX hpx
      have hhwEq : ∀ (base : W32) (n : Nat), base.toNat % 2 = 0 →
          920 * 4 ≤ base.toNat → base.toNat + 2 * n ≤ 1016 * 4 →
          readWnafHws imX base n = readWnafHws im0 base n := by
        intro base n hb2 hlo hhi
        apply List.ext_getElem (by simp [readWnafHws_length])
        intro i hi _
        have hin : i < n := by simpa [readWnafHws_length] using hi
        rw [readWnafHws_getElem _ _ _ _ hin, readWnafHws_getElem _ _ _ _ hin]
        unfold imemReadHalf
        have haN := w32_add_nat_eq base (2 * i) (by omega)
        have hex : ((base + w32 (2 * i)).extractLsb' 2 10).toNat = (base.toNat + 2 * i) / 4 := by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, haN, Nat.shiftRight_eq_div_pow]; omega
        rw [hpx _ (Or.inl (by omega)), hpresD _ (by omega)]
      refine ⟨c1_tblXQ_read_of_words (fun w hw' => hpx w (Or.inl hw')) htblD,
        (hhwEq (c1Sp + 288#32) r1.length (by decide) (by decide) (by
          have h1 : (c1Sp + 288#32).toNat = 3808 := by decide
          omega)).trans hhw1,
        (hhwEq (c1Sp + 376#32) r2.length (by decide) (by decide) (by
          have h1 : (c1Sp + 376#32).toNat = 3896 := by decide
          omega)).trans hhw2,
        (hpx _ (Or.inr (Or.inl (by decide)))).trans hi1D,
        (hpx _ (Or.inr (Or.inr (Or.inl (by decide))))).trans hi2D,
        fun im' hp' => hstP2 im' (fun w hw' =>
          (hp' w hw').trans ((hpx w (Or.inl hw')).trans (hpresD w hw')))⟩
    cases isInf with
    | true =>
      cases steps with
      | nil =>
        dsimp only [c1ShamirValid] at hval; rw [hpick] at hval; exact False.elim hval
      | cons st0 rest =>
        cases st0 with
        | madd _ _ =>
          dsimp only [c1ShamirValid] at hval; rw [hpick] at hval; exact False.elim hval
        | load =>
          dsimp only [c1ShamirValid] at hval; rw [hpick] at hval
          have hval' : c1ShamirValid r1 r2 f n1' n2' false tgtBit rest tailDbls := hval
          have hcommEq : c1ShamirComm tblXQ r1 r2 (f + 1) n1 n2 true accX (.load :: rest) tailDbls =
              c1LoadBodyComm entry (c1XTableWord tblXQ (c1IdxOfHw hw) hidxLt) ++
                c1ShamirComm tblXQ r1 r2 f n1' n2' false
                  (c1XTableWord tblXQ (c1IdxOfHw hw) hidxLt) rest tailDbls := by
            dsimp only [c1ShamirComm]; rw [hpick]
            simp only [dite_eq_left hidxLt, entry]
          obtain ⟨trL, cL, imL, hcmL, hexL, hpcL, hntL, hnpL, hldL, hspL, haccL, hposL, hinfL,
              hpresL⟩ :=
            c1_do_load_exec cD imD tblXQ entry tgtBit htblD hidxLt hentD hpcD hntD hnpD hldD hspD
              h13D
          let x2 := c1XTableWord tblXQ (c1IdxOfHw hw) hidxLt
          have hx2V : x2.length = 8 ∧ words32Nat x2 < p256 := by
            dsimp only [x2, c1XTableWord]
            split
            · rename_i hlt
              exact ⟨by rw [← c1_rodata_tbl_x_G hldL ⟨_, hlt⟩, readWords_length],
                tblXG_lt_p256 ⟨_, hlt⟩⟩
            · exact ⟨by rw [← htblD ⟨_, by omega⟩, readWords_length], htblLt _⟩
          have ⟨htblL, hhw1L, hhw2L, hi1L, hi2L, hstP2L⟩ := hpresBoth hpresL
          obtain ⟨trR, cE, imE, hcmR, hexR⟩ :=
            ih n1' n2' hf' hn1' hn2' false tgtBit hbitLe x2 rest tailDbls cL imL
              (fun _ => hx2V) hval' htblL hhw1L hhw2L (fun _ => haccL) hi1L hi2L hposL hinfL
              hstP2L hpcL hntL hnpL hldL hspL
          have hrun := ((hexP.trans (hexD.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h =>
            h))).trans
            (hexL.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
            (hexR.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
          refine ⟨_, cE, imE, ?_, hrun⟩
          rw [hcommEq]
          have hcmL' : commProj trL = c1LoadBodyComm entry x2 := hcmL
          simp only [commProj_append, hcmP, hcmD, hcmL', hcmR, List.nil_append, List.append_assoc,
            x2, entry]
    | false =>
      cases steps with
      | nil =>
        dsimp only [c1ShamirValid] at hval; rw [hpick] at hval; exact False.elim hval
      | cons st0 rest =>
        cases st0 with
        | load =>
          dsimp only [c1ShamirValid] at hval; rw [hpick] at hval; exact False.elim hval
        | madd dbls m =>
          dsimp only [c1ShamirValid] at hval; rw [hpick] at hval
          have hval' : tgtBit ≤ curPos ∧ dbls.length = curPos - tgtBit ∧
              (∀ d ∈ dbls, d.valid) ∧ m.valid ∧
              let isInf' := match m.resp with | .inf => true | _ => false
              c1ShamirValid r1 r2 f n1' n2' isInf' tgtBit rest tailDbls := hval
          have hcommEq :
              c1ShamirComm tblXQ r1 r2 (f + 1) n1 n2 false accX (.madd dbls m :: rest) tailDbls =
              (c1DblSeqComm accX dbls).1 ++
                (c1MaddBodySpec entry (c1XTableWord tblXQ (c1IdxOfHw hw) hidxLt)
                  (c1DblSeqComm accX dbls).2 m).1 ++
                c1ShamirComm tblXQ r1 r2 f n1' n2'
                  (c1MaddBodySpec entry (c1XTableWord tblXQ (c1IdxOfHw hw) hidxLt)
                    (c1DblSeqComm accX dbls).2 m).2.2
                  (c1MaddBodySpec entry (c1XTableWord tblXQ (c1IdxOfHw hw) hidxLt)
                    (c1DblSeqComm accX dbls).2 m).2.1 rest tailDbls := by
            dsimp only [c1ShamirComm]; rw [hpick]
            simp only [dite_eq_left hidxLt, entry]
          obtain ⟨htgtLe, hdL, hdV, hmV, hrestV⟩ := hval'
          have ⟨haccLen, haccLt⟩ := haccV rfl
          have haccD : readWords imD (c1Slot 0) 8 = accX := by
            rw [readWords_eq_of_agreeOutside hagD (by decide) (by decide) (Or.inl (by decide)),
              readWords_eq_of_agreeOutside hagP (by decide) (by decide) (Or.inl (by decide)),
              haccRd rfl]
          obtain ⟨trU, cU, imU, hcmU, hexU, hpcU, hntU, hnpU, hldU, hspU, haccU, hposU, hinfU,
              hpresU⟩ :=
            c1_dbl_until_exec (curPos - tgtBit) tgtBit hbitLe (by omega) cD imD entry accX dbls
              hshHw haccLen haccLt hdL hdV haccD
              (by rw [show tgtBit + (curPos - tgtBit) = curPos by omega]; exact hposD)
              hentD hpcD hntD hnpD hldD hspD
          let accMid := (c1DblSeqComm accX dbls).2
          have haccMidV : accMid.length = 8 ∧ words32Nat accMid < p256 := by
            have hgo : ∀ (a : L32) (ds : List C1DblData),
                a.length = 8 → words32Nat a < p256 → (∀ d ∈ ds, d.valid) →
                (c1DblSeqComm a ds).2.length = 8 ∧ words32Nat (c1DblSeqComm a ds).2 < p256 := by
              intro a ds
              induction ds generalizing a with
              | nil => intro hl hlt _; exact ⟨hl, hlt⟩
              | cons d tl ihd =>
                intro _ _ hds
                have hd0 := hds d List.mem_cons_self
                exact ihd d.x3New hd0.2.2.2.2.2.2.2.2.2.2.2.2.1 hd0.2.2.2.2.2.2.2.2.2.2.2.2.2
                  (fun x hx => hds x (List.mem_cons_of_mem _ hx))
            exact hgo accX dbls haccLen haccLt hdV
          have htblU : ∀ j : Fin 4, readWords imU (c1Slot (5 + j.val)) 8 = tblXQ j :=
            c1_tblXQ_read_of_words (fun w hw' => hpresU w (Or.inl hw')) htblD
          have hentU : imU.readWord ((c1Sp + 572#32).extractLsb' 2 10) = entry :=
            (hpresU _ (Or.inr (Or.inr (Or.inr (by decide))))).trans hentD
          let x2 := c1XTableWord tblXQ (c1IdxOfHw hw) hidxLt
          obtain ⟨trM, cM, imM, hcmM, hexM, hpcM, hntM, hnpM, hldM, hspM, haccM, hposM, hinfM,
              hpresM⟩ :=
            c1_do_madd_exec cU imU tblXQ entry accMid m htblU hidxLt haccMidV.1 haccMidV.2
              hmV haccU (hinfU.trans hinfD) hentU hpcU hntU hnpU hldU hspU
          let mRes := c1MaddBodySpec entry x2 accMid m
          have hisInf1Eq : mRes.2.2 = match m.resp with | .inf => true | _ => false := by
            cases hr : m.resp <;>
              simp only [mRes, c1MaddBodySpec, c1MaddRespSpec, hr]
          have hacc1V : mRes.2.2 = false → mRes.2.1.length = 8 ∧ words32Nat mRes.2.1 < p256 := by
            intro hf1
            cases hr : m.resp with
            | cont w4a w4b w5a w5b w5f w6a w6b w6f x3n =>
              simp only [mRes, c1MaddBodySpec, c1MaddRespSpec, hr]
              have := hmV.2.2.2.2.2; rw [hr] at this
              exact ⟨this.2.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2⟩
            | dbl d =>
              simp only [mRes, c1MaddBodySpec, c1MaddRespSpec, hr]
              have := hmV.2.2.2.2.2; rw [hr] at this
              exact ⟨this.2.2.2.2.2.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
            | inf =>
              rw [hisInf1Eq, hr] at hf1; exact absurd hf1 (by decide)
          have ⟨htblM, hhw1M, hhw2M, hi1M, hi2M, hstP2M⟩ :=
            hpresBoth (c1P1TablePreserves_trans hpresU hpresM)
          obtain ⟨trR, cE, imE, hcmR, hexR⟩ :=
            ih n1' n2' hf' hn1' hn2' mRes.2.2 tgtBit hbitLe mRes.2.1 rest tailDbls cM imM
              hacc1V (hisInf1Eq ▸ hrestV) htblM hhw1M hhw2M (fun _ => haccM)
              hi1M hi2M (hposM.trans hposU) hinfM hstP2M hpcM hntM hnpM hldM hspM
          have hrun := (((hexP.trans (hexD.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h =>
            h))).trans
            (hexU.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
            (hexM.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
            (hexR.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
          refine ⟨_, cE, imE, ?_, hrun⟩
          rw [hcommEq]
          have hcmM' : commProj trM = mRes.1 := hcmM
          simp only [commProj_append, hcmP, hcmD, hcmU, hcmM', hcmR, List.nil_append,
            List.append_assoc, mRes, accMid, x2, entry]

/-! ## 4. Top-Level Core 1 Reset-to-Halt Driver (`c1_full_exec`) -/

private theorem cert_c1StartLui :
    decodeMegaBlock 1 0x000 1 = some [(0x000, .imm .lui .x2 .x0 1, 4)] := by decide
private theorem cert_c1StartJmp : checkJalAt 1 0x004 .x0 (relI64 0x608 0x004) 2 = true := by decide
private noncomputable def c1ProOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x608, .imm .addi .x2 .x2 (-576), 4), (0x60c, .imm .addi .x27 .x0 2, 2)]
private theorem cert_c1Pro : decodeMegaBlock 1 0x608 2 = some c1ProOps := by decide
private theorem cert_c1WakeWait : checkEvWaitAt 1 0x60e .x13 2 = true := by decide
private theorem cert_c1PopOkB :
    decodeMegaBlock 1 0x610 1 = some [(0x610, .fifoPop .x13 0, 2)] := by decide
private theorem cert_c1BrOkB : checkBranchAt 1 0x612 0 .x13 .x0 (relI64 0x798 0x612) 4 = true :=
    by decide
private theorem cert_c1P0Help : checkJalAt 1 0x616 .x1 (relI64 0x4f0 0x616) 2 = true := by decide
private theorem cert_c1PopOkC :
    decodeMegaBlock 1 0x618 1 = some [(0x618, .fifoPop .x13 0, 2)] := by decide
private theorem cert_c1BrOkC : checkBranchAt 1 0x61a 0 .x13 .x0 (relI64 0x798 0x61a) 4 = true :=
    by decide
private theorem cert_c1PopU1A :
    decodeMegaBlock 1 0x61e 1 = some [(0x61e, .bin .add .x10 .x0 .x2, 2)] := by decide
private theorem cert_c1PopU1J : checkJalAt 1 0x620 .x1 (relI64 0x470 0x620) 2 = true := by decide
private theorem cert_c1PopU2A :
    decodeMegaBlock 1 0x622 1 = some [(0x622, .imm .addi .x10 .x2 32, 2)] := by decide
private theorem cert_c1PopU2J : checkJalAt 1 0x624 .x1 (relI64 0x470 0x624) 2 = true := by decide
private theorem cert_c1AckU : checkJalAt 1 0x626 .x1 (relI64 0x444 0x626) 2 = true := by decide
private noncomputable def c1Wnaf1ArgOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x628, .imm .addi .x10 .x2 288, 2), (0x62a, .bin .add .x11 .x0 .x2, 2),
   (0x62c, .imm .addi .x12 .x0 6, 2), (0x62e, .imm .addi .x13 .x0 0, 2)]
private theorem cert_c1W1A : decodeMegaBlock 1 0x628 4 = some c1Wnaf1ArgOps := by decide
private theorem cert_c1W1J : checkJalAt 1 0x630 .x1 (relI64 0x54c 0x630) 2 = true := by decide
private noncomputable def c1Wnaf1StA : List (Nat × MegaMiniOp × Nat) :=
  [(0x632, .imm .addi .x10 .x10 (-1), 2), (0x634, .sw .x10 .x2 552, 4)]
private noncomputable def c1Wnaf1StB : List (Nat × MegaMiniOp × Nat) :=
  [(0x638, .imm .addi .x10 .x2 376, 2), (0x63a, .imm .addi .x11 .x2 32, 2),
   (0x63c, .imm .addi .x12 .x0 4, 2), (0x63e, .imm .addi .x13 .x0 16, 2)]
private theorem cert_c1W1SA : decodeMegaBlock 1 0x632 2 = some c1Wnaf1StA := by decide
private theorem cert_c1W1SB : decodeMegaBlock 1 0x638 4 = some c1Wnaf1StB := by decide
private theorem cert_c1W2J : checkJalAt 1 0x640 .x1 (relI64 0x54c 0x640) 2 = true := by decide
private noncomputable def c1ShInitA : List (Nat × MegaMiniOp × Nat) :=
  [(0x642, .imm .addi .x10 .x10 (-1), 2), (0x644, .sw .x10 .x2 556, 4)]
private noncomputable def c1ShInitB : List (Nat × MegaMiniOp × Nat) :=
  [(0x648, .imm .addi .x13 .x0 1, 2), (0x64a, .sw .x13 .x2 568, 4),
   (0x64e, .sw .x0 .x2 560, 4)]
private theorem cert_c1ShInitA : decodeMegaBlock 1 0x642 2 = some c1ShInitA := by decide
private theorem cert_c1ShInitB : decodeMegaBlock 1 0x648 3 = some c1ShInitB := by decide

private theorem c1_stage_hdr_exec (c0 : CSt) (im0 : Imem) (okBasic : W32)
    (hpc : c0.pc = 0#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) :
    ∃ tr c1,
      commProj tr = [.evWait 2#32, .fifoPop 0 okBasic] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = 0x612#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x2 = c1Sp ∧ getSReg c1 .x13 = okBasic := by
  have hw2 : isWritableSReg .x2 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw27 : isWritableSReg .x27 = true := by decide
  let luiOps : List (Nat × MegaMiniOp × Nat) := [(0x000, .imm .lui .x2 .x0 1, 4)]
  let rLui := evalMegaBlock luiOps c0 im0 []
  have hblkLui := coreIoExec_of_megaBlock 1 1 0x000 luiOps cert_c1StartLui c0 im0 []
    hpc hnt hnp hld (by simp only [luiOps, MegaBlockPre, MegaMiniPre, and_self])
  dsimp only at hblkLui
  have hpcLui : rLui.1.pc = 0x004#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntLui : rLui.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpLui : rLui.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hspLui : getSReg rLui.1 .x2 = 0x1000#32 := by
    simp only [rLui, luiOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_same _ hw2]; decide
  have hjMain := coreIoExec_jal_tgt 1 0x004 .x0 (relI64 0x608 0x004) 2 0x608#32 0x006#32
    cert_c1StartJmp (by decide) (by decide) (by decide) rLui.1 im0 hpcLui hntLui hnpLui hld
  let cMain := { setSReg rLui.1 .x0 0x006#32 with pc := 0x608#32 }
  have hcMain : cMain = { rLui.1 with pc := 0x608#32 } := rfl
  let rPro := evalMegaBlock c1ProOps cMain im0 []
  have hblkPro := coreIoExec_of_megaBlock 1 2 0x608 c1ProOps cert_c1Pro cMain im0 []
    rfl (by simp only [cMain, setSReg_trapped, hntLui])
    (by simp only [cMain, setSReg_pendingWb, hnpLui]) hld
    (by simp only [c1ProOps, MegaBlockPre, MegaMiniPre, and_self])
  dsimp only at hblkPro
  have hpcPro : rPro.1.pc = 0x60e#32 := by rw [evalMegaBlock_pc]; dsimp [cMain]; decide
  have hntPro : rPro.1.trapped = false := (evalMegaBlock_trapped ..).trans hntLui
  have hnpPro : rPro.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpLui
  have hspPro : getSReg rPro.1 .x2 = c1Sp := by
    simp only [rPro, c1ProOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw2, getSReg_setSReg_ite _ hw27, reduceCtorEq, ↓reduceIte,
      hcMain, hspLui]; decide
  have hmaskPro : rPro.1.eventMask = 2#32 := by
    simp only [rPro, c1ProOps, evalMegaBlock, execMegaMini, evalMegaImmOp, c1_getSReg_x0_d,
      BitVec.zero_add, setSReg]; decide
  have hwait := coreIoExec_evWait 1 0x60e .x13 2 0x610#32 cert_c1WakeWait (by decide)
    rPro.1 im0 hpcPro hntPro hnpPro hld (by rw [hmaskPro]; decide)
  rw [hmaskPro] at hwait
  let cOkB := { setSReg rPro.1 .x13 okBasic with pc := 0x612#32 }
  have hpopOkB : CoreIoExec 1 [(0x610#32, .fifoPop 0 okBasic)]
      (fun c im => ∃ v, c = { setSReg rPro.1 .x13 v with pc := 0x610#32 } ∧ im = im0 ∧
        c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 1 im)
      (fun c im => c = cOkB ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 1 im) := by
    apply CoreIoExec.exists_elim
    intro v
    have h1 := coreIoExec_of_megaBlock 1 1 0x610 [(0x610, .fifoPop .x13 0, 2)] cert_c1PopOkB
      { setSReg rPro.1 .x13 v with pc := 0x610#32 } im0 [okBasic] rfl
      (by simp only [setSReg_trapped, hntPro]) (by simp only [setSReg_pendingWb, hnpPro]) hld
      (by simp only [MegaBlockPre, MegaMiniPre, ne_eq, List.cons_ne_nil, not_false_eq_true,
        and_self])
    dsimp only [evalMegaBlock, execMegaMini, List.headD_cons] at h1
    have heq : { setSReg { setSReg rPro.1 .x13 v with pc := 0x610#32 } .x13 okBasic with
        pc := 0x610#32 + 2#32 } = cOkB := by
      rw [← setSReg_with_pc, c1_setSReg_x13_ow]; rfl
    rw [heq] at h1
    exact h1.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)
  have hrun := (((hblkLui.trans (hjMain.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hblkPro.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hwait.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans hpopOkB
  refine ⟨_, cOkB, ?_, hrun, rfl, by simp only [cOkB, setSReg_trapped, hntPro],
    by simp only [cOkB, setSReg_pendingWb, hnpPro],
    by simp only [cOkB, getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
      hspPro],
    by simp only [cOkB, getSReg_with_pc, getSReg_setSReg_same _ hw13]⟩
  simp only [commProj_append,
    show commProj (evalMegaBlock luiOps c0 im0 []).2.2.2 = [] from rfl,
    show commProj [(0x004#32, .pure)] = [] from rfl,
    show commProj (evalMegaBlock c1ProOps cMain im0 []).2.2.2 = [] from rfl,
    show commProj [(0x60e#32, .evWait 2#32)] = [.evWait 2#32] from rfl,
    show commProj [(0x610#32, .fifoPop 0 okBasic)] = [.fifoPop 0 okBasic] from rfl,
    List.nil_append, List.append_assoc]
  rfl

private theorem c1_stage_pop_u_exec (c61e : CSt) (imH0 : Imem) (u1 u2 : L32)
    (hu1L : u1.length = 8) (hu2L : u2.length = 8)
    (hpc : c61e.pc = 0x61e#32) (hnt : c61e.trapped = false) (hnp : c61e.pendingWb = none)
    (hld : MegaImemLoaded 1 imH0) (hsp : getSReg c61e .x2 = c1Sp) :
    ∃ tr cU2 imU2,
      commProj tr = u1.map (.fifoPop 0) ++ u2.map (.fifoPop 0) ++ [.evSet 0x80#24] ∧
      CoreIoExec 1 tr (fun c im => c = c61e ∧ im = imH0)
        (fun c im => c = cU2 ∧ im = imU2 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      cU2.pc = 0x628#32 ∧ cU2.trapped = false ∧ cU2.pendingWb = none ∧ MegaImemLoaded 1 imU2 ∧
      getSReg cU2 .x2 = c1Sp ∧
      readWords imU2 (c1Slot 0) 8 = u1 ∧ readWords imU2 (c1Slot 1) 8 = u2 ∧
      imemAgreeOutside imH0 imU2 880 896 := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  let u1AOps : List (Nat × MegaMiniOp × Nat) := [(0x61e, .bin .add .x10 .x0 .x2, 2)]
  let rU1A := evalMegaBlock u1AOps c61e imH0 []
  have hblkU1A := coreIoExec_of_megaBlock 1 1 0x61e u1AOps cert_c1PopU1A c61e imH0 []
    hpc hnt hnp hld (by simp only [u1AOps, MegaBlockPre, MegaMiniPre, and_self])
  dsimp only at hblkU1A
  have hpcU1A : rU1A.1.pc = 0x620#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hjU1 := coreIoExec_jal_tgt 1 0x620 .x1 (relI64 0x470 0x620) 2 0x470#32 0x622#32
    cert_c1PopU1J (by decide) (by decide) (by decide) rU1A.1 imH0 hpcU1A
    ((evalMegaBlock_trapped ..).trans hnt) ((evalMegaBlock_pendingWb ..).trans hnp) hld
  let cJU1 := { setSReg rU1A.1 .x1 0x622#32 with pc := 0x470#32 }
  obtain ⟨trU1, cU1, imU1, hcmU1, hexU1, hpcU1, hntU1, hnpU1, hldU1, hagU1, hu1Rd, hfrU1⟩ :=
    c1_pop8_x16_exec cJU1 imH0 (c1Slot 0) 0x622#32 u1 hu1L rfl
      (by simp only [cJU1, setSReg_trapped]; exact (evalMegaBlock_trapped ..).trans hnt)
      (by simp only [cJU1, setSReg_pendingWb]; exact (evalMegaBlock_pendingWb ..).trans hnp) hld
      (by simp only [cJU1, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJU1, rU1A, u1AOps, evalMegaBlock, execMegaMini, evalMegaBinOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw10,
        reduceCtorEq, ↓reduceIte, c1_getSReg_x0_d, hsp]; decide)
      (by decide) (by decide) (by decide)
  have hspU1 : getSReg cU1 .x2 = c1Sp := by
    rw [hfrU1 .x2]; simp only [cJU1, rU1A, u1AOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte, hsp]
  obtain ⟨trU2, cU2, imU2, hcmU2, hexU2, hpcU2, hntU2, hnpU2, hldU2, hspU2, hagU2, hu2Rd⟩ :=
    c1_call_pop16_ack_x13_exec 0x622 1 (by decide) (.imm .addi .x10 .x2 32)
      cert_c1PopU2A cert_c1PopU2J (by decide) (by decide) cert_c1AckU (by decide) (by decide)
      (fun c hpc' hsp' im => by
        have hoff : c1Sp + (32 : Int64).toBitVec.setWidth 32 = c1Slot 1 := by decide
        have hpc2 : w32 0x622 + 2#32 = w32 (0x622 + 2) := by decide
        simp only [MegaBlockPre, MegaMiniPre, evalMegaBlock, execMegaMini, evalMegaImmOp,
          hpc', hsp', hoff, hpc2, and_self])
      cU1 imU1 u2 hu2L hpcU1 hntU1 hnpU1 hldU1 hspU1
  have hu1Rd2 : readWords imU2 (c1Slot 0) 8 = u1 :=
    (c1Slot_agree_ne (by decide) (by decide) (by decide) hagU2).trans hu1Rd
  have hag12 : imemAgreeOutside imH0 imU2 880 896 :=
    imemAgreeOutside_trans
      (imemAgreeOutside_mono hagU1 (by decide) (by decide))
      (imemAgreeOutside_mono hagU2 (by decide) (by decide))
  refine ⟨_, cU2, imU2, ?_,
    (((hblkU1A.trans (hjU1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexU1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexU2.conseq (fun c im h => ⟨⟨_, h.1.trans (c1_setSReg_x13_self _).symm⟩, h.2.1⟩)
        (fun _ _ h => h))),
    hpcU2, hntU2, hnpU2, hldU2, hspU2, hu1Rd2, hu2Rd, hag12⟩
  simp only [commProj_append, hcmU1, hcmU2,
    show commProj (evalMegaBlock u1AOps c61e imH0 []).2.2.2 = [] from rfl,
    show commProj [(0x620#32, .pure)] = [] from rfl, List.nil_append, List.append_assoc]

private theorem c1_stage_wnaf1_exec (cU2 : CSt) (imU2 : Imem) (u1 : L32) (hu1L : u1.length = 8)
    (hu1Rd : readWords imU2 (c1Slot 0) 8 = u1)
    (hpc : cU2.pc = 0x628#32) (hnt : cU2.trapped = false) (hnp : cU2.pendingWb = none)
    (hld : MegaImemLoaded 1 imU2) (hsp : getSReg cU2 .x2 = c1Sp) :
    let r1 := wnafEnc 6 (words32Nat u1)
    ∃ tr cW1S imW1S,
      commProj tr = [] ∧
      CoreIoExec 1 tr (fun c im => c = cU2 ∧ im = imU2)
        (fun c im => c = cW1S ∧ im = imW1S ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      cW1S.pc = 0x640#32 ∧ cW1S.trapped = false ∧ cW1S.pendingWb = none ∧ MegaImemLoaded 1 imW1S ∧
      getSReg cW1S .x2 = c1Sp ∧ getSReg cW1S .x10 = c1Sp + 376#32 ∧
      getSReg cW1S .x11 = c1Slot 1 ∧ getSReg cW1S .x12 = w32 4 ∧ getSReg cW1S .x13 = w32 16 ∧
      r1.length ≤ 43 ∧
      readWnafHws imW1S (c1Sp + 288#32) r1.length = r1.map (wnafRecHw 0) ∧
      imW1S.readWord ((c1Sp + 552#32).extractLsb' 2 10) = w32 r1.length + 0xffffffff#32 ∧
      (∀ w : BitVec 10, ¬ (896 ≤ w.toNat ∧ w.toNat < 905) → w.toNat ≠ 1017 → w.toNat ≠ 1018 →
        (w.toNat < 952 ∨ 974 ≤ w.toNat) → imW1S.readWord w = imU2.readWord w) := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  let rW1A := evalMegaBlock c1Wnaf1ArgOps cU2 imU2 []
  have hblkW1A := coreIoExec_of_megaBlock 1 4 0x628 c1Wnaf1ArgOps cert_c1W1A cU2 imU2 []
    hpc hnt hnp hld (by simp only [c1Wnaf1ArgOps, MegaBlockPre, MegaMiniPre, and_self])
  dsimp only at hblkW1A
  have hpcW1A : rW1A.1.pc = 0x630#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntW1A : rW1A.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpW1A : rW1A.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hregW1A : getSReg rW1A.1 .x2 = c1Sp ∧ getSReg rW1A.1 .x10 = c1Sp + 288#32 ∧
      getSReg rW1A.1 .x11 = c1Slot 0 ∧ getSReg rW1A.1 .x12 = w32 6 ∧
      getSReg rW1A.1 .x13 = w32 0 := by
    simp only [rW1A, c1Wnaf1ArgOps, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
      getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
      c1_getSReg_x0_d, hsp]
    refine ⟨trivial, by decide, by decide, by decide, by decide⟩
  have hjW1 := coreIoExec_jal_tgt 1 0x630 .x1 (relI64 0x54c 0x630) 2 0x54c#32 0x632#32
    cert_c1W1J (by decide) (by decide) (by decide) rW1A.1 imU2 hpcW1A hntW1A hnpW1A hld
  let cJW1 := { setSReg rW1A.1 .x1 0x632#32 with pc := 0x54c#32 }
  obtain ⟨trW1, cW1, imW1, hcmW1, hexW1, hpcW1, hntW1, hnpW1, hldW1, hspW1, h10W1, hr1Len,
      hhw1W1, hpresW1⟩ :=
    c1_wnaf_enc_exec 6 0 (Or.inr rfl) (Or.inl ⟨rfl, rfl⟩) cJW1 imU2 (c1Sp + 288#32) (c1Slot 0)
      0x632#32 u1 hu1L (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inl (by decide)) hu1Rd (Or.inl (by decide)) rfl
      (by simp only [cJW1, setSReg_trapped, hntW1A])
      (by simp only [cJW1, setSReg_pendingWb, hnpW1A]) hld
      (by simp only [cJW1, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
        ↓reduceIte, hregW1A.1])
      (by simp only [cJW1, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJW1, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
        ↓reduceIte, hregW1A.2.1])
      (by simp only [cJW1, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
        ↓reduceIte, hregW1A.2.2.1])
      (by simp only [cJW1, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
        ↓reduceIte, hregW1A.2.2.2.1])
      (by simp only [cJW1, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
        ↓reduceIte, hregW1A.2.2.2.2])
  have h552S : isMegaStackWordAddr 1 (c1Sp + 552#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  let rW1SA := evalMegaBlock c1Wnaf1StA cW1 imW1 []
  have hblkW1SA := coreIoExec_of_megaBlock 1 2 0x632 c1Wnaf1StA cert_c1W1SA cW1 imW1 []
    hpcW1 hntW1 hnpW1 hldW1 (by simp only [c1Wnaf1StA, MegaBlockPre, MegaMiniPre,
      execMegaMini, getSReg_with_pc, getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte,
      hspW1, i64w (552 : Int64) 552#32, h552S, and_self])
  dsimp only at hblkW1SA
  have hm1Eq : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  let imW1S := imW1.writeWord ((c1Sp + 552#32).extractLsb' 2 10)
    (w32 (wnafEnc 6 (words32Nat u1)).length + 0xffffffff#32)
  have himW1S : rW1SA.2.1 = imW1S := by
    dsimp only [rW1SA, c1Wnaf1StA, evalMegaBlock, execMegaMini, evalMegaImmOp, imW1S]
    rw [h10W1, hm1Eq]
    generalize (w32 (wnafEnc 6 (words32Nat u1)).length + 0xffffffff#32) = v1
    simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte, hspW1,
      i64w (552 : Int64) 552#32]
  have hldW1S : MegaImemLoaded 1 imW1S := megaImemLoaded_writeWord_stack hldW1 h552S
  have hagW1S : imemAgreeOutside imW1 imW1S 1018 1019 :=
    imemAgreeOutside_writeWord_addr (a := c1Sp + 552#32) (by decide) (by decide) (by decide)
  have hpcW1SA : rW1SA.1.pc = 0x638#32 := by rw [evalMegaBlock_pc, hpcW1]; decide
  have hntW1SA : rW1SA.1.trapped = false := (evalMegaBlock_trapped ..).trans hntW1
  have hnpW1SA : rW1SA.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpW1
  have hspW1SA : getSReg rW1SA.1 .x2 = c1Sp := by
    have hr1 : rW1SA.1 =
        { { setSReg cW1 .x10 (evalMegaImmOp cW1.pc .addi (getSReg cW1 .x10) (-1)) with
            pc := cW1.pc + w32 2 } with
          pc := ({ setSReg cW1 .x10 (evalMegaImmOp cW1.pc .addi (getSReg cW1 .x10) (-1)) with
            pc := cW1.pc + w32 2 }).pc + w32 4 } := rfl
    rw [hr1, getSReg_with_pc, getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hspW1]
  let rW1S := evalMegaBlock c1Wnaf1StB rW1SA.1 imW1S []
  have hblkW1SB := coreIoExec_of_megaBlock 1 4 0x638 c1Wnaf1StB cert_c1W1SB rW1SA.1 imW1S []
    hpcW1SA hntW1SA hnpW1SA hldW1S (by simp only [c1Wnaf1StB, MegaBlockPre, MegaMiniPre, and_self])
  dsimp only at hblkW1SB
  have hpcW1S : rW1S.1.pc = 0x640#32 := by rw [evalMegaBlock_pc, hpcW1SA]; decide
  have hntW1S : rW1S.1.trapped = false := (evalMegaBlock_trapped ..).trans hntW1SA
  have hnpW1S : rW1S.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpW1SA
  have hregW1S : getSReg rW1S.1 .x2 = c1Sp ∧ getSReg rW1S.1 .x10 = c1Sp + 376#32 ∧
      getSReg rW1S.1 .x11 = c1Slot 1 ∧ getSReg rW1S.1 .x12 = w32 4 ∧
      getSReg rW1S.1 .x13 = w32 16 := by
    simp only [rW1S, c1Wnaf1StB, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, c1_getSReg_x0_d, hspW1SA]
    exact ⟨trivial, by decide, by decide, by decide, by decide⟩
  have hhw1S : readWnafHws imW1S (c1Sp + 288#32) (wnafEnc 6 (words32Nat u1)).length =
      (wnafEnc 6 (words32Nat u1)).map (wnafRecHw 0) := by
    rw [← hhw1W1]
    have h952 : (c1Sp + 288#32).toNat = 3808 := by decide
    apply List.ext_getElem (by simp [readWnafHws_length])
    intro i hi _
    have hin : i < (wnafEnc 6 (words32Nat u1)).length := by simpa [readWnafHws_length] using hi
    rw [readWnafHws_getElem _ _ _ _ hin, readWnafHws_getElem _ _ _ _ hin]
    unfold imemReadHalf
    have haN := w32_add_nat_eq (c1Sp + 288#32) (2 * i) (by omega)
    have hex : (((c1Sp + 288#32) + w32 (2 * i)).extractLsb' 2 10).toNat = (3808 + 2 * i) / 4 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, haN, h952,
        Nat.shiftRight_eq_div_pow]; omega
    rw [hagW1S _ (Or.inl (by omega))]
  have hblkW1SA' : CoreIoExec 1 (evalMegaBlock c1Wnaf1StA cW1 imW1 []).2.2.2
      (fun c im => c = cW1 ∧ im = imW1) (fun c im => c = rW1SA.1 ∧ im = imW1S) :=
    hblkW1SA.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himW1S ▸ h.2.1⟩)
  refine ⟨_, rW1S.1, imW1S, ?_,
    (((hblkW1A.trans (hjW1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexW1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkW1SA'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans hblkW1SB,
    hpcW1S, hntW1S, hnpW1S, hldW1S, hregW1S.1, hregW1S.2.1, hregW1S.2.2.1, hregW1S.2.2.2.1,
    hregW1S.2.2.2.2, hr1Len, hhw1S, WordMem.readWord_writeWord_same .., fun w hlo h17 h18 hout =>
      ?_⟩
  · simp only [commProj_append, hcmW1,
      show commProj (evalMegaBlock c1Wnaf1ArgOps cU2 imU2 []).2.2.2 = [] from rfl,
      show commProj [(0x630#32, .pure)] = [] from rfl,
      show commProj (evalMegaBlock c1Wnaf1StA cW1 imW1 []).2.2.2 = [] from rfl,
      show commProj (evalMegaBlock c1Wnaf1StB rW1SA.1 imW1S []).2.2.2 = [] from rfl,
      List.nil_append]
  · have h952 : (c1Sp + 288#32).toNat = 3808 := by decide
    rw [hagW1S w (by omega)]
    exact hpresW1 w hlo h17 (by omega)

private theorem c1_stage_wnaf2_exec (cW1S : CSt) (imW1S : Imem) (u2 : L32) (hu2L : u2.length = 8)
    (hu2Rd : readWords imW1S (c1Slot 1) 8 = u2)
    (hpc : cW1S.pc = 0x640#32) (hnt : cW1S.trapped = false) (hnp : cW1S.pendingWb = none)
    (hld : MegaImemLoaded 1 imW1S) (hsp : getSReg cW1S .x2 = c1Sp)
    (h10 : getSReg cW1S .x10 = c1Sp + 376#32) (h11 : getSReg cW1S .x11 = c1Slot 1)
    (h12 : getSReg cW1S .x12 = w32 4) (h13 : getSReg cW1S .x13 = w32 16) :
    let r2 := wnafEnc 4 (words32Nat u2)
    ∃ tr cSh imSh,
      commProj tr = [] ∧
      CoreIoExec 1 tr (fun c im => c = cW1S ∧ im = imW1S)
        (fun c im => c = cSh ∧ im = imSh ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      cSh.pc = 0x652#32 ∧ cSh.trapped = false ∧ cSh.pendingWb = none ∧ MegaImemLoaded 1 imSh ∧
      getSReg cSh .x2 = c1Sp ∧
      r2.length ≤ 65 ∧
      readWnafHws imSh (c1Sp + 376#32) r2.length = r2.map (wnafRecHw 16) ∧
      imSh.readWord ((c1Sp + 556#32).extractLsb' 2 10) = w32 r2.length + 0xffffffff#32 ∧
      imSh.readWord ((c1Sp + 560#32).extractLsb' 2 10) = w32 0 ∧
      imSh.readWord ((c1Sp + 568#32).extractLsb' 2 10) = 1#32 ∧
      (∀ w : BitVec 10, ¬ (896 ≤ w.toNat ∧ w.toNat < 905) → w.toNat ≠ 1017 → w.toNat ≠ 1019 →
        w.toNat ≠ 1020 → w.toNat ≠ 1022 → (w.toNat < 974 ∨ 1016 ≤ w.toNat) →
        imSh.readWord w = imW1S.readWord w) := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have h556S : isMegaStackWordAddr 1 (c1Sp + 556#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have h560S : isMegaStackWordAddr 1 (c1Sp + 560#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have h568S : isMegaStackWordAddr 1 (c1Sp + 568#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have hm1Eq : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  have hjW2 := coreIoExec_jal_tgt 1 0x640 .x1 (relI64 0x54c 0x640) 2 0x54c#32 0x642#32
    cert_c1W2J (by decide) (by decide) (by decide) cW1S imW1S hpc hnt hnp hld
  let cJW2 := { setSReg cW1S .x1 0x642#32 with pc := 0x54c#32 }
  obtain ⟨trW2, cW2, imW2, hcmW2, hexW2, hpcW2, hntW2, hnpW2, hldW2, hspW2, h10W2, hr2Len,
      hhw2W2, hpresW2⟩ :=
    c1_wnaf_enc_exec 4 16 (Or.inl rfl) (Or.inr ⟨rfl, rfl⟩) cJW2 imW1S (c1Sp + 376#32) (c1Slot 1)
      0x642#32 u2 hu2L (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inl (by decide)) hu2Rd (Or.inl (by decide)) rfl
      (by simp only [cJW2, setSReg_trapped, hnt])
      (by simp only [cJW2, setSReg_pendingWb, hnp]) hld
      (by simp only [cJW2, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hsp])
      (by simp only [cJW2, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJW2, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        h10])
      (by simp only [cJW2, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        h11])
      (by simp only [cJW2, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        h12])
      (by simp only [cJW2, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        h13])
  let rShA := evalMegaBlock c1ShInitA cW2 imW2 []
  have hblkShA := coreIoExec_of_megaBlock 1 2 0x642 c1ShInitA cert_c1ShInitA cW2 imW2 []
    hpcW2 hntW2 hnpW2 hldW2 (by simp only [c1ShInitA, MegaBlockPre, MegaMiniPre,
      execMegaMini, getSReg_with_pc, getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte,
      hspW2, i64w (556 : Int64) 556#32, h556S, and_self])
  dsimp only at hblkShA
  let imS1 := imW2.writeWord ((c1Sp + 556#32).extractLsb' 2 10)
    (w32 (wnafEnc 4 (words32Nat u2)).length + 0xffffffff#32)
  have himS1 : rShA.2.1 = imS1 := by
    dsimp only [rShA, c1ShInitA, evalMegaBlock, execMegaMini, evalMegaImmOp, imS1]
    rw [h10W2, hm1Eq]
    generalize (w32 (wnafEnc 4 (words32Nat u2)).length + 0xffffffff#32) = v2
    simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte, hspW2,
      i64w (556 : Int64) 556#32]
  have hldS1 : MegaImemLoaded 1 imS1 := megaImemLoaded_writeWord_stack hldW2 h556S
  have hpcShA : rShA.1.pc = 0x648#32 := by rw [evalMegaBlock_pc, hpcW2]; decide
  have hntShA : rShA.1.trapped = false := (evalMegaBlock_trapped ..).trans hntW2
  have hnpShA : rShA.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpW2
  have hspShA : getSReg rShA.1 .x2 = c1Sp := by
    have hr1 : rShA.1 =
        { { setSReg cW2 .x10 (evalMegaImmOp cW2.pc .addi (getSReg cW2 .x10) (-1)) with
            pc := cW2.pc + w32 2 } with
          pc := ({ setSReg cW2 .x10 (evalMegaImmOp cW2.pc .addi (getSReg cW2 .x10) (-1)) with
            pc := cW2.pc + w32 2 }).pc + w32 4 } := rfl
    rw [hr1, getSReg_with_pc, getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hspW2]
  obtain ⟨cShA, hcShA⟩ : ∃ c, rShA.1 = c := ⟨_, rfl⟩
  rw [hcShA] at hpcShA hntShA hnpShA hspShA
  let rShI := evalMegaBlock c1ShInitB cShA imS1 []
  have hblkShB := coreIoExec_of_megaBlock 1 3 0x648 c1ShInitB cert_c1ShInitB cShA imS1 []
    hpcShA hntShA hnpShA hldS1 (by
      generalize imS1 = imA
      simp only [c1ShInitB, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hspShA,
        i64w (568 : Int64) 568#32, i64w (560 : Int64) 560#32, h568S, h560S, and_self])
  dsimp only at hblkShB
  let imS2 := imS1.writeWord ((c1Sp + 568#32).extractLsb' 2 10) 1#32
  let imSh := imS2.writeWord ((c1Sp + 560#32).extractLsb' 2 10) 0#32
  have himSh : rShI.2.1 = imSh := by
    have h1x : evalMegaImmOp cShA.pc .addi (getSReg cShA .x0) 1 = 1#32 := by
      dsimp only [evalMegaImmOp]; rw [c1_getSReg_x0_d, BitVec.zero_add, i64w (1 : Int64) 1#32]
    dsimp only [rShI, c1ShInitB, evalMegaBlock, execMegaMini, imSh, imS2]
    rw [h1x]
    generalize imS1 = imA
    simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
      c1_getSReg_x0_d, hspShA, i64w (568 : Int64) 568#32, i64w (560 : Int64) 560#32]
  have hldSh : MegaImemLoaded 1 imSh :=
    megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack hldS1 h568S) h560S
  have hagS1 : imemAgreeOutside imW2 imS1 1019 1020 :=
    imemAgreeOutside_writeWord_addr (a := c1Sp + 556#32) (by decide) (by decide) (by decide)
  have hagS2 : imemAgreeOutside imS1 imS2 1022 1023 :=
    imemAgreeOutside_writeWord_addr (a := c1Sp + 568#32) (by decide) (by decide) (by decide)
  have hagS3 : imemAgreeOutside imS2 imSh 1020 1021 :=
    imemAgreeOutside_writeWord_addr (a := c1Sp + 560#32) (by decide) (by decide) (by decide)
  have hpcSh : rShI.1.pc = 0x652#32 := by rw [evalMegaBlock_pc, hpcShA]; decide
  have hntSh : rShI.1.trapped = false := (evalMegaBlock_trapped ..).trans hntShA
  have hnpSh : rShI.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpShA
  have hspSh : getSReg rShI.1 .x2 = c1Sp := by
    simp only [rShI, c1ShInitB, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hspShA]
  have hhw2Sh : readWnafHws imSh (c1Sp + 376#32) (wnafEnc 4 (words32Nat u2)).length =
      (wnafEnc 4 (words32Nat u2)).map (wnafRecHw 16) := by
    rw [← hhw2W2]
    have h974 : (c1Sp + 376#32).toNat = 3896 := by decide
    apply List.ext_getElem (by simp [readWnafHws_length])
    intro i hi _
    have hin : i < (wnafEnc 4 (words32Nat u2)).length := by simpa [readWnafHws_length] using hi
    rw [readWnafHws_getElem _ _ _ _ hin, readWnafHws_getElem _ _ _ _ hin]
    unfold imemReadHalf
    have haN := w32_add_nat_eq (c1Sp + 376#32) (2 * i) (by omega)
    have hex : (((c1Sp + 376#32) + w32 (2 * i)).extractLsb' 2 10).toNat = (3896 + 2 * i) / 4 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, haN, h974,
        Nat.shiftRight_eq_div_pow]; omega
    rw [hagS3 _ (Or.inl (by omega)), hagS2 _ (Or.inl (by omega)), hagS1 _ (Or.inl (by omega))]
  have hblkShA' : CoreIoExec 1 (evalMegaBlock c1ShInitA cW2 imW2 []).2.2.2
      (fun c im => c = cW2 ∧ im = imW2) (fun c im => c = cShA ∧ im = imS1) :=
    hblkShA.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcShA ▸ h.1, himS1 ▸ h.2.1⟩)
  have hblkShB' : CoreIoExec 1 (evalMegaBlock c1ShInitB cShA imS1 []).2.2.2
      (fun c im => c = cShA ∧ im = imS1)
      (fun c im => c = rShI.1 ∧ im = imSh ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 1 im) :=
    hblkShB.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himSh ▸ h.2.1, h.2.2⟩)
  refine ⟨_, rShI.1, imSh, ?_,
    ((hjW2.trans (hexW2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkShA'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans hblkShB',
    hpcSh, hntSh, hnpSh, hldSh, hspSh, hr2Len, hhw2Sh,
    by rw [hagS3 _ (Or.inl (by decide)),
      hagS2 _ (Or.inl (by decide))]; exact WordMem.readWord_writeWord_same ..,
    WordMem.readWord_writeWord_same ..,
    by rw [hagS3 _ (Or.inr (by decide))]; exact WordMem.readWord_writeWord_same ..,
    fun w hlo h17 h19 h20 h22 hout => ?_⟩
  · simp only [commProj_append, hcmW2, show commProj [(0x640#32, .pure)] = [] from rfl,
      show commProj (evalMegaBlock c1ShInitA cW2 imW2 []).2.2.2 = [] from rfl,
      show commProj (evalMegaBlock c1ShInitB cShA imS1 []).2.2.2 = [] from rfl,
      List.nil_append]
  · have h974 : (c1Sp + 376#32).toNat = 3896 := by decide
    rw [hagS3 w (by omega), hagS2 w (by omega), hagS1 w (by omega)]
    exact hpresW2 w hlo h17 (by omega)

private theorem c1_stage_wnaf_init_exec (c61e : CSt) (imH0 : Imem) (stP0 : C1HelperState)
    (u1 u2 : L32) (hu1L : u1.length = 8) (hu2L : u2.length = 8)
    (hmemP0 : C1HelperMem imH0 stP0)
    (hpc : c61e.pc = 0x61e#32) (hnt : c61e.trapped = false) (hnp : c61e.pendingWb = none)
    (hld : MegaImemLoaded 1 imH0) (hsp : getSReg c61e .x2 = c1Sp) :
    let r1 := wnafEnc 6 (words32Nat u1)
    let r2 := wnafEnc 4 (words32Nat u2)
    ∃ tr cSh imSh stP2,
      (∀ j : Fin 4, stP2.tblXQ j = stP0.tblXQ j) ∧
      commProj tr = u1.map (.fifoPop 0) ++ u2.map (.fifoPop 0) ++ [.evSet 0x80#24] ∧
      CoreIoExec 1 tr (fun c im => c = c61e ∧ im = imH0)
        (fun c im => c = cSh ∧ im = imSh ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      cSh.pc = 0x652#32 ∧ cSh.trapped = false ∧ cSh.pendingWb = none ∧ MegaImemLoaded 1 imSh ∧
      getSReg cSh .x2 = c1Sp ∧
      r1.length ≤ 43 ∧ r2.length ≤ 65 ∧
      (∀ j : Fin 4, readWords imSh (c1Slot (5 + j.val)) 8 = stP0.tblXQ j) ∧
      readWnafHws imSh (c1Sp + 288#32) r1.length = r1.map (wnafRecHw 0) ∧
      readWnafHws imSh (c1Sp + 376#32) r2.length = r2.map (wnafRecHw 16) ∧
      imSh.readWord ((c1Sp + 552#32).extractLsb' 2 10) = w32 r1.length + 0xffffffff#32 ∧
      imSh.readWord ((c1Sp + 556#32).extractLsb' 2 10) = w32 r2.length + 0xffffffff#32 ∧
      imSh.readWord ((c1Sp + 560#32).extractLsb' 2 10) = w32 0 ∧
      imSh.readWord ((c1Sp + 568#32).extractLsb' 2 10) = 1#32 ∧
      (∀ im' : Imem, (∀ w : BitVec 10, 920 ≤ w.toNat ∧ w.toNat < 1016 →
        im'.readWord w = imSh.readWord w) → C1HelperMem im' stP2) := by
  obtain ⟨trU, cU2, imU2, hcmU, hexU, hpcU, hntU, hnpU, hldU, hspU, hu1Rd, hu2Rd, hagU⟩ :=
    c1_stage_pop_u_exec c61e imH0 u1 u2 hu1L hu2L hpc hnt hnp hld hsp
  obtain ⟨trW1, cW1S, imW1S, hcmW1, hexW1, hpcW1, hntW1, hnpW1, hldW1, hspW1, h10W1, h11W1,
      h12W1, h13W1, hr1L, hhw1, hi1, hpres1⟩ :=
    c1_stage_wnaf1_exec cU2 imU2 u1 hu1L hu1Rd hpcU hntU hnpU hldU hspU
  have hu2Rd1 : readWords imW1S (c1Slot 1) 8 = u2 := by
    rw [← hu2Rd]
    apply List.ext_getElem (by simp [readWords_length])
    intro i hi _
    rw [readWords_length] at hi
    rw [readWords_getElem imW1S _ 8 i hi (by decide), readWords_getElem imU2 _ 8 i hi (by decide)]
    have hidx : ((c1Slot 1 + w32 (4 * i)).extractLsb' 2 10).toNat = 888 + i := by
      have h1 : (c1Slot 1).toNat = 3552 := by decide
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, h1,
        Nat.shiftRight_eq_div_pow]; omega
    exact hpres1 _ (by omega) (by omega) (by omega) (Or.inl (by omega))
  obtain ⟨trW2, cSh, imSh, hcmW2, hexW2, hpcSh, hntSh, hnpSh, hldSh, hspSh, hr2L, hhw2,
      hi2, hpos, hinf, hpres2⟩ :=
    c1_stage_wnaf2_exec cW1S imW1S u2 hu2L hu2Rd1 hpcW1 hntW1 hnpW1 hldW1 hspW1
      h10W1 h11W1 h12W1 h13W1
  have htblSh : ∀ j : Fin 4, readWords imSh (c1Slot (5 + j.val)) 8 = stP0.tblXQ j := fun j => by
    rw [← (hmemP0.1 j).1]
    have hS := c1Slot_toNat (k := 5 + j.val) (by omega)
    apply List.ext_getElem (by simp [readWords_length])
    intro i hi _
    rw [readWords_length] at hi
    rw [readWords_getElem imSh _ 8 i hi (by omega), readWords_getElem imH0 _ 8 i hi (by omega)]
    have hwi : ((c1Slot (5 + j.val) + w32 (4 * i)).extractLsb' 2 10).toNat =
        (c1Slot (5 + j.val)).toNat / 4 + i := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
        Nat.shiftRight_eq_div_pow]; omega
    rw [hpres2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)),
      hpres1 _ (by omega) (by omega) (by omega) (Or.inl (by omega)), hagU _ (Or.inr (by omega))]
  have hhw1Sh : readWnafHws imSh (c1Sp + 288#32) (wnafEnc 6 (words32Nat u1)).length =
      (wnafEnc 6 (words32Nat u1)).map (wnafRecHw 0) := by
    rw [← hhw1]
    have h952 : (c1Sp + 288#32).toNat = 3808 := by decide
    apply List.ext_getElem (by simp [readWnafHws_length])
    intro i hi _
    have hin : i < (wnafEnc 6 (words32Nat u1)).length := by simpa [readWnafHws_length] using hi
    rw [readWnafHws_getElem _ _ _ _ hin, readWnafHws_getElem _ _ _ _ hin]
    unfold imemReadHalf
    have haN := w32_add_nat_eq (c1Sp + 288#32) (2 * i) (by omega)
    have hex : (((c1Sp + 288#32) + w32 (2 * i)).extractLsb' 2 10).toNat = (3808 + 2 * i) / 4 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, haN, h952,
        Nat.shiftRight_eq_div_pow]; omega
    rw [hpres2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))]
  have hi1Sh : imSh.readWord ((c1Sp + 552#32).extractLsb' 2 10) =
      w32 (wnafEnc 6 (words32Nat u1)).length + 0xffffffff#32 := by
    have h1018 : ((c1Sp + 552#32).extractLsb' 2 10).toNat = 1018 := by decide
    rw [hpres2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)), hi1]
  let stP2 : C1HelperState :=
    { tblXQ := stP0.tblXQ, ovl := fun j => readWords imSh (c1Slot (9 + j.val)) 8 }
  have hstP2Mem : ∀ im' : Imem, (∀ w : BitVec 10, 920 ≤ w.toNat ∧ w.toNat < 1016 →
      im'.readWord w = imSh.readWord w) → C1HelperMem im' stP2 :=
    fun im' hp' => ⟨fun j => ⟨c1_tblXQ_read_of_words hp' htblSh j, (hmemP0.1 j).2⟩,
      fun j => by
        refine ⟨?_, readWords_length ..⟩
        have hS := c1Slot_toNat (k := 9 + j.val) (by omega)
        apply List.ext_getElem (by simp [stP2, readWords_length])
        intro i hi _
        rw [readWords_length] at hi
        rw [readWords_getElem im' _ 8 i hi (by omega), readWords_getElem imSh _ 8 i hi (by omega)]
        have hwi : ((c1Slot (9 + j.val) + w32 (4 * i)).extractLsb' 2 10).toNat =
            (c1Slot (9 + j.val)).toNat / 4 + i := by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
            Nat.shiftRight_eq_div_pow]; omega
        exact hp' _ (by omega)⟩
  refine ⟨_, cSh, imSh, stP2, fun _ => rfl, ?_,
    (hexU.trans (hexW1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexW2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpcSh, hntSh, hnpSh, hldSh, hspSh, hr1L, hr2L, htblSh, hhw1Sh, hhw2, hi1Sh, hi2, hpos, hinf,
    hstP2Mem⟩
  simp only [commProj_append, hcmU, hcmW1, hcmW2, List.append_nil]

theorem c1_full_exec (c0 : CSt) (im0 : Imem) (d : C1RunData)
    (hpc : c0.pc = 0#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0)
    (st0 : C1HelperState) (hmem0 : C1HelperMem im0 st0) (hv : d.valid st0)
    (hp2Ovl : ∀ op ∈ d.p2Ops, ∀ slot, op ≠ .ldOvl slot) :
    ∃ tr c1 im1 stP2,
      (∀ j : Fin 4, stP2.tblXQ j = (c1HelperLoopSpec st0 d.p0Ops).2.tblXQ j) ∧
      commProj tr = c1MainComm d st0 stP2 ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.pc = megaHaltPc 1 ∧ c.trapped = true ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  obtain ⟨trH, cOkB, hcmH, hexH, hpcOkB, hntOkB, hnpOkB, hspOkB, h13OkB⟩ :=
    c1_stage_hdr_exec c0 im0 d.okBasic hpc hnt hnp hld
  have hbrOkB := coreIoExec_branch_tgt 1 0x612 0 .x13 .x0 (relI64 0x798 0x612) 4 0x798#32 0x616#32
    cert_c1BrOkB (by decide) (by decide) (by decide) cOkB im0 hpcOkB hntOkB hnpOkB hld
  by_cases hokB : d.okBasic = 0#32
  · have hcT : branchCond 0 (getSReg cOkB .x13) (getSReg cOkB .x0) = true := by
      rw [h13OkB, hokB, c1_getSReg_x0_d]; rfl
    have hbr' : CoreIoExec 1 [(0x612#32, .pure)] (fun c im => c = cOkB ∧ im = im0)
        (fun c im => c = { cOkB with pc := 0x798#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by simpa [hcT] using hbrOkB
    obtain ⟨trD, cD, hcmD, hexD⟩ :=
      c1_done_exec { cOkB with pc := 0x798#32 } im0 rfl hntOkB hnpOkB hld
    refine ⟨_, cD, im0, (c1HelperLoopSpec st0 d.p0Ops).2, fun _ => rfl, ?_,
      (hexH.trans (hbr'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hexD.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))⟩
    simp only [c1MainComm, hokB, ↓reduceIte, commProj_append, hcmH, hcmD,
      show commProj [(0x612#32, .pure)] = [] from rfl, List.nil_append,
      List.append_assoc]
  · obtain ⟨hp0V, _, hcurImpl⟩ := hv.2 hokB
    have hcF : branchCond 0 (getSReg cOkB .x13) (getSReg cOkB .x0) = false := by
      rw [h13OkB, c1_getSReg_x0_d]; exact beq_false_of_ne hokB
    let c616 := { cOkB with pc := 0x616#32 }
    have hbr' : CoreIoExec 1 [(0x612#32, .pure)] (fun c im => c = cOkB ∧ im = im0)
        (fun c im => c = c616 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) := by simpa [hcF, c616] using hbrOkB
    have hjH0 := coreIoExec_jal_tgt 1 0x616 .x1 (relI64 0x4f0 0x616) 2 0x4f0#32 0x618#32
      cert_c1P0Help (by decide) (by decide) (by decide) c616 im0 rfl hntOkB hnpOkB hld
    let cJH0 := { setSReg c616 .x1 0x618#32 with pc := 0x4f0#32 }
    rcases hp0Spec : c1HelperLoopSpec st0 d.p0Ops with ⟨p0Comm, stP0⟩
    obtain ⟨trH0, cH0, imH0, hcmH0, hexH0, hpcH0, hntH0, hnpH0, hldH0, hspH0, hmemP0⟩ := by
      have h := c1_helper_lp_exec cJH0 im0 st0 0x618#32 d.p0Ops hp0V hmem0 rfl
        (by simp only [cJH0, c616, setSReg_trapped, hntOkB])
        (by simp only [cJH0, c616, setSReg_pendingWb, hnpOkB]) hld
        (by simp only [cJH0, c616, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
          ↓reduceIte, hspOkB])
        (by simp only [cJH0, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      rw [hp0Spec] at h; exact h
    let popCOps : List (Nat × MegaMiniOp × Nat) := [(0x618, .fifoPop .x13 0, 2)]
    let rOkC := evalMegaBlock popCOps cH0 imH0 [d.okCurve]
    have hblkOkC := coreIoExec_of_megaBlock 1 1 0x618 popCOps cert_c1PopOkC cH0 imH0 [d.okCurve]
      hpcH0 hntH0 hnpH0 hldH0
      (by simp only [popCOps, MegaBlockPre, MegaMiniPre, ne_eq, List.cons_ne_nil,
        not_false_eq_true, and_self])
    dsimp only at hblkOkC
    have hpcOkC : rOkC.1.pc = 0x61a#32 := by rw [evalMegaBlock_pc, hpcH0]; decide
    have hntOkC : rOkC.1.trapped = false := (evalMegaBlock_trapped ..).trans hntH0
    have hnpOkC : rOkC.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpH0
    have h13OkC : getSReg rOkC.1 .x13 = d.okCurve := by
      simp only [rOkC, popCOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_same _ hw13, List.headD_cons]
    have hspOkC : getSReg rOkC.1 .x2 = c1Sp := by
      simp only [rOkC, popCOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hspH0]
    have hbrOkC := coreIoExec_branch_tgt 1 0x61a 0 .x13 .x0 (relI64 0x798 0x61a) 4 0x798#32 0x61e#32
      cert_c1BrOkC (by decide) (by decide) (by decide) rOkC.1 imH0 hpcOkC hntOkC hnpOkC hldH0
    have hpreOkC := (((hexH.trans (hbr'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hjH0.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexH0.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkOkC.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
    by_cases hokC : d.okCurve = 0#32
    · have hcT : branchCond 0 (getSReg rOkC.1 .x13) (getSReg rOkC.1 .x0) = true := by
        rw [h13OkC, hokC, c1_getSReg_x0_d]; rfl
      have hbrC' : CoreIoExec 1 [(0x61a#32, .pure)] (fun c im => c = rOkC.1 ∧ im = imH0)
          (fun c im => c = { rOkC.1 with pc := 0x798#32 } ∧ im = imH0 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 1 im) := by simpa [hcT] using hbrOkC
      obtain ⟨trD, cD, hcmD, hexD⟩ :=
        c1_done_exec { rOkC.1 with pc := 0x798#32 } imH0 rfl hntOkC hnpOkC hldH0
      refine ⟨_, cD, imH0, stP0, fun _ => rfl, ?_,
        (hpreOkC.trans (hbrC'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
          (hexD.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))⟩
      simp only [c1MainComm, hokB, hokC, ↓reduceIte, hp0Spec, commProj_append, hcmH, hcmH0, hcmD,
        show commProj [(0x612#32, .pure)] = [] from rfl,
        show commProj [(0x616#32, .pure)] = [] from rfl,
        show commProj (evalMegaBlock popCOps cH0 imH0 [0#32]).2.2.2 = [.fifoPop 0 0#32] from rfl,
        show commProj [(0x61a#32, .pure)] = [] from rfl, List.nil_append,
        List.append_assoc]
    · have hcurV := hcurImpl hokC
      rw [hp0Spec] at hcurV
      obtain ⟨hu1L, hu2L, htblLt, hshVal, hp2V⟩ := hcurV
      have hcF : branchCond 0 (getSReg rOkC.1 .x13) (getSReg rOkC.1 .x0) = false := by
        rw [h13OkC, c1_getSReg_x0_d]; exact beq_false_of_ne hokC
      let c61e := { rOkC.1 with pc := 0x61e#32 }
      have hbrC' : CoreIoExec 1 [(0x61a#32, .pure)] (fun c im => c = rOkC.1 ∧ im = imH0)
          (fun c im => c = c61e ∧ im = imH0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 1 im) := by simpa [hcF, c61e] using hbrOkC
      obtain ⟨trW, cSh, imSh, stP2, hstEq, hcmW, hexW, hpcSh, hntSh, hnpSh, hldSh, hspSh,
          hr1L, hr2L, htblSh, hhw1Sh, hhw2Sh, hi1Sh, hi2Sh, hposSh, hinfSh, hstP2Mem⟩ :=
        c1_stage_wnaf_init_exec c61e imH0 stP0 d.u1 d.u2 hu1L hu2L hmemP0 rfl hntOkC hnpOkC hldH0
          (by rw [getSReg_with_pc]; exact hspOkC)
      let r1 := wnafEnc 6 (words32Nat d.u1)
      let r2 := wnafEnc 4 (words32Nat d.u2)
      have hb1 := wnafEnc_eval_and_bounds (w := 6) (by decide) (words32Nat_lt_pow256 hu1L)
      have hb2 := wnafEnc_eval_and_bounds (w := 4) (by decide) (words32Nat_lt_pow256 hu2L)
      have hr1B : ∀ r ∈ r1, r.bitPos ≤ 256 ∧ r.absVal < 32 := fun r hr =>
        ⟨hb1.2.2.1 r hr, wnafOrdered_absVal hb1.2.1 r hr⟩
      have hr2B : ∀ r ∈ r2, r.bitPos ≤ 256 ∧ r.absVal < 8 := fun r hr =>
        ⟨hb2.2.2.1 r hr, wnafOrdered_absVal hb2.2.1 r hr⟩
      obtain ⟨trSh, cEnd, imEnd, hcmSh, hexSh⟩ :=
        c1_sh_lp_exec stP0.tblXQ r1 r2 htblLt hr1L hr2L hr1B hr2B stP2 d.p2Ops hp2V
          (r1.length + r2.length) r1.length r2.length rfl (Nat.le_refl _) (Nat.le_refl _)
          true 0 (by decide) [] d.steps d.tailDbls cSh imSh
          (fun h => absurd h (by decide)) hshVal htblSh hhw1Sh hhw2Sh
          (fun h => absurd h (by decide)) hi1Sh hi2Sh hposSh hinfSh hstP2Mem
          hpcSh hntSh hnpSh hldSh hspSh
      have hrun := ((hpreOkC.trans (hbrC'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h =>
        h))).trans
        (hexW.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hexSh.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
      have _ := hp2Ovl
      refine ⟨_, cEnd, imEnd, stP2, hstEq, ?_, hrun⟩
      simp only [c1MainComm, hokB, hokC, ↓reduceIte, hp0Spec, commProj_append, hcmH, hcmH0,
        hcmW, hcmSh, show commProj [(0x612#32, .pure)] = [] from rfl,
        show commProj [(0x616#32, .pure)] = [] from rfl,
        show commProj (evalMegaBlock popCOps cH0 imH0 [d.okCurve]).2.2.2 =
          [.fifoPop 0 d.okCurve] from rfl,
        show commProj [(0x61a#32, .pure)] = [] from rfl, List.nil_append, List.append_assoc, r1, r2]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
