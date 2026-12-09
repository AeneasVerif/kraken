/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Witness.Src.Check
public import LeanQbe.T.Examples.Cec.Witness.Spec.Stages
public import LeanQbe.T.Examples.Cec.Witness.Proofs.Common
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Header
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proofs for Witness Checking & Simulation (`Cec/Witness/Proofs/Check.lean`)

Proves `wc_wit_head_wp`, `wc_parse_bits_wp`, `wc_init_state_wp`, `wc_eval_frame_wp`,
`wc_check_cons_wp`, `wc_step_state_wp`, and `wc_drain_frames_wp`
(`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.Witness.Proofs

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs
open LeanQbe.T.Examples.Cec.FrontDoor19.Proofs
open LeanQbe.T.Examples.Cec.Witness.Src.Check
open LeanQbe.T.Examples.Cec.Witness.Spec

/-! ## 1. Pure Helpers for Byte-Array Parsing & Frame Evaluation -/

private theorem bv32_add1_lt {j n : BitVec 32} (h : j.toNat < n.toNat) :
    (j + 1).toNat = j.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) n.isLt)

private theorem bv64_add1_lt {p n : BitVec 64} (h : p.toNat < n.toNat) :
    (p + 1).toNat = p.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) n.isLt)

private theorem bv32_two_mul_le_m {j : BitVec 32} (h : j.toNat ≤ 0x03FFFFFE) :
    (2 * j).toNat = 2 * j.toNat := by
  rw [BitVec.toNat_mul, show (2 : BitVec 32).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]

private theorem bv32_two_mul_add1_le_m {j : BitVec 32} (h : j.toNat ≤ 0x03FFFFFE) :
    (2 * j + 1).toNat = 2 * j.toNat + 1 := by
  rw [BitVec.toNat_add, bv32_two_mul_le_m h, show (1 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega)]

private theorem bv32_add1_add_lt {a j : BitVec 32} (h : a.toNat + 1 + j.toNat < 2 ^ 32) :
    (a + 1 + j).toNat = a.toNat + 1 + j.toNat := by
  have h1 : (1 : BitVec 32).toNat = 1 := rfl
  have ha : (a + 1).toNat = a.toNat + 1 := by
    rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, ha, Nat.mod_eq_of_lt h]

private theorem bv32_add2_add1_add_lt {a b j : BitVec 32}
    (h : a.toNat + b.toNat + 1 + j.toNat < 2 ^ 32) :
    (a + b + 1 + j).toNat = a.toNat + b.toNat + 1 + j.toNat := by
  have h1 : (1 : BitVec 32).toNat = 1 := rfl
  have ha : (a + b).toNat = a.toNat + b.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hb : (a + b + 1).toNat = a.toNat + b.toNat + 1 := by
    rw [BitVec.toNat_add, ha, h1, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, hb, Nat.mod_eq_of_lt h]

private theorem nat_sub_eq_succ {a b : Nat} (h : b < a) : a - b = (a - (b + 1)) + 1 := by omega

private theorem nat_div2_lt_succ {a m : Nat} (h : a ≤ 2 * m + 1) : a / 2 < m + 1 := by omega

private theorem nat_le_u64_of_bv32 {n : Nat} {x : BitVec 32} (h : n = x.toNat) : n ≤ 2 ^ 64 :=
  h ▸ Nat.le_trans (Nat.le_of_lt x.isLt) (by decide)

private theorem nat_le_u64_of_bv64 {n : Nat} {x : BitVec 64} (h : n = x.toNat) : n ≤ 2 ^ 64 :=
  h ▸ Nat.le_of_lt x.isLt

private theorem nat_le_u64_of_le_m {n : Nat} (h : n ≤ 0x03FFFFFE + 1) : n ≤ 2 ^ 64 :=
  Nat.le_trans h (by decide)

private theorem nat_lt_of_lt_succ_ne {k j : Nat} (h1 : k < j + 1) (h2 : k ≠ j) : k < j :=
  Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) h2

private theorem eval_latch_idx_lt {I L A M j : Nat} (hM : M = I + L + A) (hj : j < L) :
    I + 1 + j < M + 1 := by omega

private theorem eval_latch_idx_u32 {I L A M j : Nat} (hMBd : M ≤ 0x03FFFFFE)
    (hM : M = I + L + A) (hj : j < L) : I + 1 + j < 2 ^ 32 := by omega

private theorem eval_and_idx_lt {I L A M j : Nat} (hM : M = I + L + A) (hj : j < A) :
    I + L + 1 + j < M + 1 := by omega

private theorem eval_and_idx_u32 {I L A M j : Nat} (hMBd : M ≤ 0x03FFFFFE)
    (hM : M = I + L + A) (hj : j < A) : I + L + 1 + j < 2 ^ 32 := by omega

private theorem eval_and_j_le_m {I L A M j : Nat} (hMBd : M ≤ 0x03FFFFFE)
    (hM : M = I + L + A) (hj : j < A) : j ≤ 0x03FFFFFE := by omega

private theorem eval_and_2j_lt {j A : Nat} (hj : j < A) : 2 * j < 2 * A := by omega

private theorem eval_and_2j1_lt {j A : Nat} (hj : j < A) : 2 * j + 1 < 2 * A := by omega

private theorem eval_and_r_lt {r I L A M j : Nat} (hM : M = I + L + A) (hj : j < A)
    (hr : r < I + L + 1 + j) : r < M + 1 := by omega

private theorem eval_l2_pref_idx {k I L : Nat} (hk : k < I + L + 1 + 0) : k < I + 1 + L := by omega

private theorem eval_final_idx {k I L A M : Nat} (hM : M = I + L + A) (hk : k < M + 1) :
    k < I + L + 1 + A := by omega

private theorem list_eq_of_len_pref {α : Type} {xs ys : List α} {n : Nat}
    (hx : xs.length = n) (hy : ys.length = n) (hPref : ∀ k < n, xs[k]? = ys[k]?) :
    xs = ys := by
  apply List.ext_getElem (hx.trans hy.symm)
  intro k h1 h2
  have hP := hPref k (hx ▸ h1)
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.some.injEq] at hP
  exact hP

private theorem parseCh_bv_some_chk {bs : List UInt8} (c : UInt8) {p : BitVec 64} {ok : Bool}
    {p' : BitVec 64} {cb : BitVec 8}
    (h : ok = true → parseCh bs p.toNat ⟨cb⟩ = some p'.toNat)
    (hok : ok = true) (hc : cb = c.toBitVec := by decide) :
    parseCh bs p.toNat c = some p'.toNat := by
  simpa [hc] using h hok

private theorem parseCh0_bv_some_chk {bs : List UInt8} (c : UInt8) {ok : Bool} {p' : BitVec 64}
    {cb : BitVec 8}
    (h : ok = true → parseCh bs (0#64).toNat ⟨cb⟩ = some p'.toNat)
    (hok : ok = true) (hc : cb = c.toBitVec := by decide) :
    parseCh bs 0 c = some p'.toNat := by
  simpa [hc] using h hok

public theorem u8_eq_of_zext_chk {b : UInt8} {k : Nat} (hk : k < 256)
    (h : BitVec.setWidth 32 b.toBitVec = BitVec.ofNat 32 k) : b = UInt8.ofNat k :=
  fd19_u8_eq_of_zext_nat hk h

private theorem bv8_zext32_xor_and (a b c d : BitVec 8) :
    BitVec.setWidth 8
      (BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.setWidth 32 a ^^^ BitVec.setWidth 32 b)) &&&
       BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.setWidth 32 c ^^^ BitVec.setWidth 32 d))) =
    ((a ^^^ b) &&& (c ^^^ d)) := by
  ext i hi
  simp

private theorem bv8_trunc_zext32 (x : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 32 x) = x := by
  ext i hi
  simp

public theorem bv32_zext_xor_eq_zero {a b : BitVec 8} (h : (a ^^^ b) = 0#8) :
    BitVec.setWidth 32 a ^^^ BitVec.setWidth 32 b = 0#32 := by
  rw [← BitVec.setWidth_xor, h]; rfl

private theorem int_toBytes1_bv8_chk (x : BitVec 8) :
    Int.toBytes 1 x.toInt = [UInt8.ofBitVec x] := by
  simp only [Int.toBytes, Int.take]
  congr 1
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  have hlt := x.isLt
  have heq : (x.toInt % (2 ^ 8 : Int)).toNat = x.toNat := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  rw [UInt8.toNat_toBitVec, UInt8.toNat_ofNat', heq, Nat.mod_eq_of_lt hlt]

private theorem list_take_set_drop_u8 {xs : List UInt8} {idx : Nat} {v : UInt8}
    (hidx : idx < xs.length) :
    xs.take idx ++ Int.toBytes 1 v.toBitVec.toInt ++ xs.drop (idx + 1) = xs.set idx v := by
  rw [int_toBytes1_bv8_chk]
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.length_set] at h2
    by_cases hi1 : i < idx
    · rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega),
        List.getElem_take, List.getElem_set_ne (by omega)]
    · by_cases hi2 : i = idx
      · subst hi2
        rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega)]
        simp [show i ≤ xs.length by omega]
      · rw [List.getElem_append_right (by simp; omega),
          List.getElem_drop, List.getElem_set_ne (by omega)]
        congr 1; simp; omega

private theorem list_getElem?_set_chk {α : Type} {xs : List α} {idx k : Nat} {v : α}
    (hidx : idx < xs.length) :
    (xs.set idx v)[k]? = if k = idx then some v else xs[k]? := by
  by_cases hEq : k = idx
  · subst hEq
    simp only [↓reduceIte]
    rw [List.getElem?_eq_getElem (by simp [hidx]), List.getElem_set_self]
  · simp only [hEq, ↓reduceIte]
    exact List.getElem?_set_ne (Ne.symm hEq)

private theorem u32_shr1_toNat (l : UInt32) :
    (l.toBitVec >>> 1#32).toNat = (l >>> 1).toNat := rfl

private def wcBitByte (ob : Option Bool) : UInt8 :=
  match ob with
  | some true => 1
  | _ => 0

private def wcGroundInitByte (r : LatchReset) (ob : Option Bool) : UInt8 :=
  wcBoolByte (match ob with
    | some b => b
    | none => match r with | .one => true | _ => false)

private def wcInitCompatBit (r : LatchReset) (ob : Option Bool) : Prop :=
  match r, ob with
  | .zero, some true => False
  | .one, some false => False
  | _, _ => True

private theorem wcRstByte_eq_one_iff (r : LatchReset) : wcRstByte r = 1 ↔ r = .one := by
  cases r <;> decide

private theorem array_getElem?_push_eq {α : Type} (a : Array α) (x : α) :
    (a.push x)[a.size]? = some x := by
  rw [Array.getElem?_eq_getElem (by simp), Array.getElem_push_eq]

private theorem array_getElem?_push_lt {α : Type} {a : Array α} {x : α} {k : Nat}
    (hk : k < a.size) : (a.push x)[k]? = a[k]? := by
  rw [Array.getElem?_eq_getElem (by simp; omega), Array.getElem_push_lt hk,
    Array.getElem?_eq_getElem hk]

private theorem chk_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

public theorem bytesMem_split3_val {p : BitVec 64} {xs : List UInt8} {I : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hLen : 1 + I ≤ xs.length) (hm : (bytesMem p xs ⋆ R) m) :
    (bytesMem p (xs.take 1) ⋆
      bytesMem (p + 1#64) ((xs.drop 1).take I) ⋆
      bytesMem (p + 1#64 + BitVec.ofNat 64 I) (xs.drop (1 + I)) ⋆ R) m := by
  have hEq1 : xs = xs.take 1 ++ xs.drop 1 := (List.take_append_drop 1 xs).symm
  have hEq2 : xs.drop 1 = (xs.drop 1).take I ++ (xs.drop 1).drop I :=
    (List.take_append_drop I (xs.drop 1)).symm
  have hDrop : (xs.drop 1).drop I = xs.drop (1 + I) := by rw [List.drop_drop, Nat.add_comm]
  have hL1 : (xs.take 1).length = 1 := by simp; omega
  have hL2 : ((xs.drop 1).take I).length = I := by simp; omega
  rw [hEq1, bytesMem_append, hL1] at hm
  rw [hEq2, hDrop, bytesMem_append, hL2] at hm
  rw [show BitVec.ofNat 64 1 = 1#64 from rfl] at hm
  exact chk_sep_of_eq hm (by ac_rfl)

public theorem bytesMem_join3_val {p : BitVec 64} {a b c : List UInt8} {I : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hA : a.length = 1) (hB : b.length = I)
    (hm : (bytesMem p a ⋆ bytesMem (p + 1#64) b ⋆
      bytesMem (p + 1#64 + BitVec.ofNat 64 I) c ⋆ R) m) :
    (bytesMem p (a ++ b ++ c) ⋆ R) m := by
  have hm1 : (bytesMem p a ⋆ (bytesMem (p + 1#64) b ⋆
      bytesMem (p + 1#64 + BitVec.ofNat 64 I) c) ⋆ R) m := chk_sep_of_eq hm (by ac_rfl)
  rw [← hB, ← bytesMem_append] at hm1
  have hm2 : ((bytesMem p a ⋆ bytesMem (p + BitVec.ofNat 64 a.length) (b ++ c)) ⋆ R) m := by
    rw [hA, show BitVec.ofNat 64 1 = 1#64 from rfl]; exact chk_sep_of_eq hm1 (by ac_rfl)
  rw [← bytesMem_append, ← List.append_assoc] at hm2
  exact hm2

private theorem parse_bits_pref_step {curDst : List UInt8} {acc : Array (Option Bool)}
    {j : Nat} {bit : Option Bool} (hj : j < curDst.length) (hAcc : acc.size = j)
    (hPref : ∀ k < j, curDst[k]? = some (wcBitByte (acc[k]?.getD none))) :
    ∀ k < j + 1, (curDst.set j (wcBitByte bit))[k]? =
      some (wcBitByte ((acc.push bit)[k]?.getD none)) := by
  intro k hk
  rw [list_getElem?_set_chk hj]
  by_cases hkEq : k = j
  · subst hkEq; rw [← hAcc, array_getElem?_push_eq]; simp
  · have hkLt := nat_lt_of_lt_succ_ne hk hkEq
    rw [array_getElem?_push_lt (hAcc ▸ hkLt)]
    simp only [hkEq, ↓reduceIte]; exact hPref k hkLt

private theorem init_state_compat_step {lrst : Array LatchReset} {acc : Array (Option Bool)}
    {j : Nat} {bit : Option Bool} (hAcc : acc.size = j)
    (hCBit : wcInitCompatBit (lrst.getD j .undef) bit)
    (hCompat : ∀ k < j,
      match lrst.getD k .undef, acc[k]?.getD none with
      | .zero, some true => False | .one, some false => False | _, _ => True) :
    ∀ k < j + 1,
      match lrst.getD k .undef, (acc.push bit)[k]?.getD none with
      | .zero, some true => False | .one, some false => False | _, _ => True := by
  intro k hk
  by_cases hkEq : k = j
  · subst hkEq
    have hGet : (acc.push bit)[k]? = some bit := hAcc ▸ array_getElem?_push_eq acc bit
    rw [hGet]; exact hCBit
  · have hkLt := nat_lt_of_lt_succ_ne hk hkEq
    rw [array_getElem?_push_lt (hAcc ▸ hkLt)]
    exact hCompat k hkLt

private theorem init_state_pref_step {lrst : Array LatchReset} {curSt : List UInt8}
    {acc : Array (Option Bool)} {j : Nat} {bit : Option Bool}
    (hj : j < curSt.length) (hAcc : acc.size = j)
    (hPref : ∀ k < j,
      curSt[k]? = some (wcGroundInitByte (lrst.getD k .undef) (acc[k]?.getD none))) :
    ∀ k < j + 1,
      (curSt.set j (wcGroundInitByte (lrst.getD j .undef) bit))[k]? =
        some (wcGroundInitByte (lrst.getD k .undef) ((acc.push bit)[k]?.getD none)) := by
  intro k hk
  rw [list_getElem?_set_chk hj]
  by_cases hkEq : k = j
  · subst hkEq
    have hGet : (acc.push bit)[k]? = some bit := hAcc ▸ array_getElem?_push_eq acc bit
    simp only [↓reduceIte, hGet, Option.getD_some]
  · have hkLt := nat_lt_of_lt_succ_ne hk hkEq
    rw [array_getElem?_push_lt (hAcc ▸ hkLt)]
    simp only [hkEq, ↓reduceIte]; exact hPref k hkLt

private theorem eval_frame_init_pref {g : AigerSeq} {inp : Fin g.I → Bool} {st : Fin g.L → Bool}
    {val0 : List UInt8} (hVal0 : val0.length = g.M + 1)
    (hInp : ∀ i : Fin g.I, val0[1 + i.val]? = some (wcBoolByte (inp i))) :
    ∀ k < g.I + 1 + 0, (val0.set 0 0)[k]? = (wcEvalVals g inp st)[k]? := by
  have hM : g.M = g.I + g.L + g.A := rfl
  intro k hk
  have hk1 : k < g.I + 1 := by simpa using hk
  rw [list_getElem?_set_chk (by omega)]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte]
    rw [List.getElem?_eq_getElem (by rw [wcEvalVals_length]; omega), wcEvalVals_zero]
  · simp only [hk0, ↓reduceIte]
    have hi : k - 1 < g.I := by omega
    have hKeq : 1 + (k - 1) = k := by omega
    rw [← hKeq, hInp ⟨k - 1, hi⟩,
      List.getElem?_eq_getElem (by rw [wcEvalVals_length]; omega),
      wcEvalVals_pi g inp st hi]

private theorem eval_frame_latch_pref_step {g : AigerSeq} {inp : Fin g.I → Bool}
    {st : Fin g.L → Bool} {curVal : List UInt8} {j : Nat}
    (hJLt : j < g.L) (hIdxLt : g.I + 1 + j < curVal.length) (hVLen : curVal.length = g.M + 1)
    (hPref : ∀ k < g.I + 1 + j, curVal[k]? = (wcEvalVals g inp st)[k]?) :
    ∀ k < g.I + 1 + (j + 1),
      (curVal.set (g.I + 1 + j) (wcBoolByte (st ⟨j, hJLt⟩)))[k]? = (wcEvalVals g inp st)[k]? := by
  intro k hk
  rw [list_getElem?_set_chk hIdxLt]
  by_cases hkEq : k = g.I + 1 + j
  · subst hkEq
    simp only [↓reduceIte]
    rw [List.getElem?_eq_getElem (by rw [wcEvalVals_length, ← hVLen]; exact hIdxLt),
      wcEvalVals_latch g inp st hJLt]
  · simp only [hkEq, ↓reduceIte]
    exact hPref k (by omega)

private theorem eval_frame_lookup_eq {xs ys : List UInt8} {r b : Nat}
    (hr : r < b) (h1 : r < xs.length) (h2 : r < ys.length)
    (hPref : ∀ k < b, xs[k]? = ys[k]?) :
    xs[r]'h1 = ys[r]'h2 := by
  have hP := hPref r hr
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.some.injEq] at hP
  exact hP

private theorem eval_frame_and_pref_step {g : AigerSeq} {inp : Fin g.I → Bool}
    {st : Fin g.L → Bool} {curVal2 : List UInt8} {j2 : Nat}
    (hDstLt : g.I + g.L + 1 + j2 < curVal2.length) (hVLen2 : curVal2.length = g.M + 1)
    (hPref2 : ∀ k < g.I + g.L + 1 + j2, curVal2[k]? = (wcEvalVals g inp st)[k]?) :
    ∀ k < g.I + g.L + 1 + (j2 + 1),
      (curVal2.set (g.I + g.L + 1 + j2)
        ((wcEvalVals g inp st)[g.I + g.L + 1 + j2]'(by
          rw [wcEvalVals_length, ← hVLen2]; exact hDstLt)))[k]? =
      (wcEvalVals g inp st)[k]? := by
  intro k hk
  rw [list_getElem?_set_chk hDstLt]
  by_cases hkEq : k = g.I + g.L + 1 + j2
  · subst hkEq
    simp only [↓reduceIte]
    rw [List.getElem?_eq_getElem (by rw [wcEvalVals_length, ← hVLen2]; exact hDstLt)]
  · simp only [hkEq, ↓reduceIte]
    exact hPref2 k (by omega)

private theorem check_cons_all_step {g : Aiger19} {inp : Fin g.base.I → Bool}
    {st : Fin g.base.L → Bool} {j : Nat} (hj : j < g.cons.size)
    (hTrue : g.base.evalLit inp st (g.cons[j]'hj) = true)
    (hAll : ∀ k < j, g.base.evalLit inp st (g.cons.getD k 0) = true) :
    ∀ k < j + 1, g.base.evalLit inp st (g.cons.getD k 0) = true := by
  intro k hk
  by_cases hkEq : k = j
  · subst hkEq; simpa [Array.getD, hj] using hTrue
  · exact hAll k (nat_lt_of_lt_succ_ne hk hkEq)

private theorem step_state_pref_step {g : AigerSeq} {inp : Fin g.I → Bool} {st : Fin g.L → Bool}
    {curSt : List UInt8} {j : Nat} (hJLt : j < g.L) (hjSt : j < curSt.length)
    (hPref : ∀ k < j, curSt[k]? = (wcBitsVecBytes (g.toSeqCircuit.nextState inp st))[k]?) :
    ∀ k < j + 1,
      (curSt.set j (wcBoolByte (g.toSeqCircuit.nextState inp st ⟨j, hJLt⟩)))[k]? =
        (wcBitsVecBytes (g.toSeqCircuit.nextState inp st))[k]? := by
  intro k hk
  rw [list_getElem?_set_chk hjSt]
  by_cases hkEq : k = j
  · subst hkEq
    simp only [↓reduceIte]
    rw [List.getElem?_eq_getElem (by rw [wcBitsVecBytes_length]; exact hJLt)]
    simp [wcBitsVecBytes]
  · simp only [hkEq, ↓reduceIte]
    exact hPref k (nat_lt_of_lt_succ_ne hk hkEq)

private theorem drain_frames_vlen {curVal dst1 : List UInt8} {I M : Nat}
    (hVLen : curVal.length = M + 1) (hDst1 : dst1.length = I) (hIM : I ≤ M) :
    (curVal.take 1 ++ dst1 ++ curVal.drop (1 + I)).length = M + 1 := by
  simp [hVLen, hDst1]; omega

private theorem drain_frames_step_push {witBs : List UInt8} {I p0 pCur pNext : Nat}
    {bits : Array (Option Bool)}
    (hpLt : pCur < witBs.length) (hNDot : witBs[pCur]'hpLt ≠ 46)
    (hLine : parseWitBitsLine witBs I pCur = some (bits, pNext))
    (hStep : ∀ acc : Array (Array (Option Bool)), 0 < acc.size →
      ∃ acc' : Array (Array (Option Bool)),
        parseWitnessFramesAux witBs I p0 acc = parseWitnessFramesAux witBs I pCur acc' ∧
        acc.size ≤ acc'.size ∧ ∀ u < acc.size, acc'[u]? = acc[u]?) :
    ∀ acc : Array (Array (Option Bool)), 0 < acc.size →
      ∃ acc' : Array (Array (Option Bool)),
        parseWitnessFramesAux witBs I p0 acc = parseWitnessFramesAux witBs I pNext acc' ∧
        acc.size ≤ acc'.size ∧ ∀ u < acc.size, acc'[u]? = acc[u]? := by
  intro acc hPos
  obtain ⟨acc', hEq, hLe, hPfx⟩ := hStep acc hPos
  refine ⟨acc'.push bits, ?_, by simp; omega, fun u hu => ?_⟩
  · rw [hEq]; exact parseWitnessFramesAux_step hpLt hNDot hLine
  · rw [array_getElem?_push_lt (Nat.lt_of_lt_of_le hu hLe)]
    exact hPfx u hu

/-! ## 2. `wc_wit_head_wp` -/

/-- FrameCalc V2 WP soundness for `wc_wit_head`. -/
public theorem wc_wit_head_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec) :
    ∀ xs m Q X, wcWitHeadSpec xs m Q X → Func.wp Γ wc_wit_head_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X ⟨s, witBs, R, hLen, hNw, hm, hQ⟩
  have hTake : witBs.take s.wit_len.toNat = witBs := by rw [hLen]; exact List.take_length
  have hLenLe : s.wit_len.toNat ≤ witBs.length := Nat.le_of_eq hLen
  simp only [wcCtxMem_eq_At] at hm hQ
  let R' : Mem 64 → Prop := Eq ((toWcCtx s).At cx) ⋆ R
  have hmB : (bytesMem s.wit_ptr witBs ⋆ R') m := chk_sep_of_eq hm (by dsimp only [R']; ac_rfl)
  have hFailM : Q (false, ()) m := hQ false s m (fun h => by cases h) (fun _ => rfl) hm
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hPch; dsimp only [vals, Arg.val]
      refine ⟨witBs, R', hLenLe, hNw, hmB, fun ok1 p1 h1T h1F => ?_⟩
      cases ok1
    · fsteps_nogrp; ftactic => exact hFailM
    ftactic => have hc1 := parseCh0_bv_some_chk 49 h1T rfl; clear h1T h1F
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hPch; dsimp only [vals, Arg.val]
      refine ⟨witBs, R', hLenLe, hNw, hmB, fun ok2 p2 h2T h2F => ?_⟩
      cases ok2
    · fsteps_nogrp; ftactic => exact hFailM
    ftactic => have hc2 := parseCh_bv_some_chk 10 h2T rfl; clear h2T h2F
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hPch; dsimp only [vals, Arg.val]
      refine ⟨witBs, R', hLenLe, hNw, hmB, fun ok3 p3 h3T h3F => ?_⟩
      cases ok3
    · fsteps_nogrp; ftactic => exact hFailM
    ftactic => have hc3 := parseCh_bv_some_chk 98 h3T rfl; clear h3T h3F
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hPnum; dsimp only [vals, Arg.val]
      refine ⟨witBs, R', hLenLe, hNw, hmB, fun ok4 p4 propV h4T h4F => ?_⟩
      cases ok4
    · fsteps_nogrp; ftactic => exact hFailM
    ftactic => have hd4 := h4T rfl; clear h4T h4F
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hPch; dsimp only [vals, Arg.val]
      refine ⟨witBs, R', hLenLe, hNw, hmB, fun ok5 p5 h5T h5F => ?_⟩
      cases ok5
    · fsteps_nogrp; ftactic => exact hFailM
    ftactic => have hc5 := parseCh_bv_some_chk 10 h5T rfl; clear h5T h5F
    fsteps_nogrp
    · ftactic => exact hFailM
    · ftactic =>
        rw [hTake] at hc1 hc2 hc3 hd4 hc5
        have hPropLt : (UInt32.ofBitVec propV).toNat < s.n_bad.toNat :=
          Nat.lt_of_not_le ‹¬ s.n_bad.toNat ≤ propV.toNat›
        apply hQ true { s with prop := propV, wit_pos := p5 } _
          (fun _ => ⟨p1.toNat, p2.toNat, p3.toNat, p4.toNat, p5.toNat,
            UInt32.ofBitVec propV, hc1, hc2, hc3, hd4, hc5, hPropLt,
            by simp [BitVec.ofNat_toNat], rfl⟩)
          (fun h => by cases h)
        have hCtx : toWcCtx { s with prop := propV, wit_pos := p5 } =
            ((toWcCtx s).set_prop propV).set_wit_pos p5 := rfl
        rw [hCtx]; exact chk_sep_of_eq ‹_› (by ac_rfl)

/-! ## 3. `wc_parse_bits_wp` -/

private theorem list_eq_wcBitsToBytes_of_prefix {xs : List UInt8} {acc : Array (Option Bool)}
    {n : Nat} (hLen : xs.length = n) (hAcc : acc.size = n)
    (hPref : ∀ k < n, xs[k]? = some (wcBitByte (acc[k]?.getD none))) :
    xs = wcBitsToBytes acc := by
  apply List.ext_getElem
  · simp [wcBitsToBytes, hLen, hAcc]
  · intro i h1 h2
    have hi : i < n := by omega
    have hP := hPref i hi
    rw [List.getElem?_eq_getElem h1, Array.getElem?_eq_getElem (by omega),
      Option.getD_some, Option.some.injEq] at hP
    rw [hP]
    simp only [wcBitsToBytes, List.getElem_map, Array.getElem_toList, wcBitByte]
    cases acc[i]'(by omega) with
    | none => rfl
    | some b => cases b <;> rfl

/-- FrameCalc V2 WP soundness for `wc_parse_bits`. -/
public theorem wc_parse_bits_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) :
    ∀ xs m Q X, wcParseBitsSpec xs m Q X → Func.wp Γ wc_parse_bits_body xs m Q X := by
  rintro ⟨cx, dstPtr, cnt, ⟨⟩⟩ m Q X ⟨s, witBs, dst0, R, hLen, hNw, hDst0, hm, hQ⟩
  have hTake : witBs.take s.wit_len.toNat = witBs := by rw [hLen]; exact List.take_length
  have hLenLe : s.wit_len.toNat ≤ witBs.length := Nat.le_of_eq hLen
  have hWitFit : witBs.length ≤ 2 ^ 64 := nat_le_u64_of_bv64 hLen.symm
  simp only [wcCtxMem_eq_At] at hm hQ
  sym =>
    fsteps_nogrp
    floop (pCur : BitVec 64) (j : BitVec 32)
      ghost (curDst : List UInt8) (acc : Array (Option Bool))
      inv
        (hJ : j.toNat ≤ cnt.toNat)
        (hDstLen : curDst.length = cnt.toNat)
        (hAcc : acc.size = j.toNat)
        (hPref : ∀ k < j.toNat, curDst[k]? = some (wcBitByte (acc[k]?.getD none)))
        (hParse : parseWitBitsAux witBs cnt.toNat s.wit_pos.toNat #[] =
          parseWitBitsAux witBs (cnt.toNat - j.toNat) pCur.toNat acc)
      mem (Eq ((toWcCtx s).At cx) ⋆ bytesMem s.wit_ptr witBs ⋆ bytesMem dstPtr curDst ⋆ R)
      decreasing (cnt.toNat - j.toNat)
    · fsteps_nogrp
      ftactic =>
        exact ⟨(dst0, #[]), Nat.zero_le _, hDst0, rfl,
          fun _ hk => absurd hk (Nat.not_lt_zero _), by simp, hm⟩
    · fsteps_nogrp
      · ftactic =>
          exact hQ false s curDst _ hDstLen (fun h => by cases h) (fun _ => rfl) hm
      · tactic =>
          have hJLt : j.toNat < cnt.toNat := ‹j.toNat < cnt.toNat›
          have hpW : pCur.toNat < s.wit_len.toNat :=
            Nat.lt_of_not_le ‹¬ s.wit_len.toNat ≤ pCur.toNat›
          have hpLt : pCur.toNat < witBs.length := by rw [← hLen]; exact hpW
          have hpAdd : (pCur + 1).toNat = pCur.toNat + 1 := bv64_add1_lt hpW
          have hJAdd : (j + 1).toNat = j.toNat + 1 := bv32_add1_lt hJLt
          have hByteC :
              BitVec.ofInt 8 (Int.ofBytes ((witBs.drop pCur.toNat).take 1)) =
                (witBs[pCur.toNat]'hpLt).toBitVec :=
            FC.ofInt_ofBytes_take1 witBs pCur.toNat hpLt
          have hCurFit : curDst.length ≤ 2 ^ 64 := nat_le_u64_of_bv32 hDstLen
          rw [bytesMem_eq_bytes s.wit_ptr witBs hWitFit,
            bytesMem_eq_bytes dstPtr curDst hCurFit] at hm
          sym =>
            fsteps_nogrp
            tactic =>
              refine wp_join_group (ts := [])
                (fun () mJ =>
                  ∃ bit : Option Bool,
                    parseWitBit (witBs[pCur.toNat]'hpLt) = some bit ∧
                    (Eq ((toWcCtx s).At cx) ⋆ bytes s.wit_ptr witBs ⋆
                      bytes dstPtr (curDst.set j.toNat (wcBitByte bit)) ⋆ R) mJ)
                ?_ ?_
              · rintro _ ⟨⟩ mJ ⟨bit, hBit, hmJ⟩
                rw [← bytesMem_eq_bytes s.wit_ptr witBs hWitFit,
                  ← bytesMem_eq_bytes dstPtr _ (by simp [hCurFit])] at hmJ
                have hRem : cnt.toNat - j.toNat = (cnt.toNat - (j.toNat + 1)) + 1 :=
                  nat_sub_eq_succ hJLt
                have hPNext : parseWitBitsAux witBs cnt.toNat s.wit_pos.toNat #[] =
                    parseWitBitsAux witBs (cnt.toNat - (j.toNat + 1)) (pCur.toNat + 1)
                      (acc.push bit) := by
                  rw [hParse, hRem]; exact parseWitBitsAux_step hpLt hBit
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine ⟨(curDst.set j.toNat (wcBitByte bit), acc.push bit),
                      ⟨by rw [hJAdd]; exact Nat.succ_le_of_lt hJLt,
                       by simp [hDstLen],
                       by rw [hJAdd]; simp [hAcc],
                       fun k hk => by
                         rw [hJAdd] at hk
                         exact parse_bits_pref_step (hDstLen ▸ hJLt) hAcc hPref k hk,
                       by rw [hJAdd, hpAdd]; exact hPNext,
                       hmJ⟩,
                      by rw [hJAdd]; exact Nat.sub_succ_lt_self cnt.toNat j.toNat hJLt⟩
              · intro J hJ
                sym =>
                  fsteps
                  · ftactic =>
                      have hC48 : witBs[pCur.toNat] = 48 :=
                        u8_eq_of_zext_chk (by decide) (by simpa +zetaDelta [hByteC] using hc)
                      refine ⟨some false, by simp [parseWitBit, hC48], ?_⟩
                      have hS := list_take_set_drop_u8 (v := 0) (hDstLen ▸ hJLt)
                      change (Eq ((toWcCtx s).At cx) ⋆ bytes s.wit_ptr witBs ⋆
                        bytes dstPtr (curDst.set j.toNat 0) ⋆ R) _
                      rw [← hS]; framecalc
                  · ftactic =>
                      have hC120 : witBs[pCur.toNat] = 120 :=
                        u8_eq_of_zext_chk (by decide) (by simpa +zetaDelta [hByteC] using hc)
                      refine ⟨none, by simp [parseWitBit, hC120], ?_⟩
                      have hS := list_take_set_drop_u8 (v := 0) (hDstLen ▸ hJLt)
                      change (Eq ((toWcCtx s).At cx) ⋆ bytes s.wit_ptr witBs ⋆
                        bytes dstPtr (curDst.set j.toNat 0) ⋆ R) _
                      rw [← hS]; framecalc
                  · ftactic =>
                      have hC49 : witBs[pCur.toNat] = 49 :=
                        u8_eq_of_zext_chk (by decide) (by simpa +zetaDelta [hByteC] using hc)
                      refine ⟨some true, by simp [parseWitBit, hC49], ?_⟩
                      have hS := list_take_set_drop_u8 (v := 1) (hDstLen ▸ hJLt)
                      change (Eq ((toWcCtx s).At cx) ⋆ bytes s.wit_ptr witBs ⋆
                        bytes dstPtr (curDst.set j.toNat 1) ⋆ R) _
                      rw [← hS]; framecalc
                  · ftactic =>
                      rw [← bytesMem_eq_bytes s.wit_ptr witBs hWitFit,
                        ← bytesMem_eq_bytes dstPtr curDst hCurFit] at hm
                      exact hQ false s curDst _ hDstLen (fun h => by cases h) (fun _ => rfl) hm
      · ftactic =>
          let RP : Mem 64 → Prop := Eq ((toWcCtx s).At cx) ⋆ bytesMem dstPtr curDst ⋆ R
          apply wp_call_of_spec; apply hPch; dsimp only [vals, Arg.val]
          refine ⟨witBs, RP, hLenLe, hNw, chk_sep_of_eq hm (by dsimp only [RP]; ac_rfl),
            fun okNl pEnd hNlT hNlF => ?_⟩
          cases okNl
        · fsteps_nogrp
          ftactic => exact hQ false s curDst _ hDstLen (fun h => by cases h) (fun _ => rfl) hm
        ftactic =>
          have hCh : parseCh witBs pCur.toNat 10 = some pEnd.toNat := by
            have h0 := parseCh_bv_some_chk 10 hNlT rfl
            rwa [hTake] at h0
          clear hNlT hNlF
        fsteps_nogrp
        ftactic =>
          have hJEq : j.toNat = cnt.toNat :=
            Nat.le_antisymm hJ (Nat.le_of_not_lt ‹¬ j.toNat < cnt.toNat›)
          have hAux : parseWitBitsAux witBs cnt.toNat s.wit_pos.toNat #[] =
              some (acc, pCur.toNat) := by
            rw [hParse, hJEq, Nat.sub_self]; rfl
          have hLine : parseWitBitsLine witBs cnt.toNat s.wit_pos.toNat =
              some (acc, pEnd.toNat) := by
            unfold parseWitBitsLine; simp [hAux, hCh]
          have hLt : s.wit_pos.toNat < pEnd.toNat := (parseWitBitsLine_props hLine).2.2.1
          have hArr := list_eq_wcBitsToBytes_of_prefix hDstLen (hAcc.trans hJEq)
            (by simpa [hJEq] using hPref)
          apply hQ true { s with wit_pos := pEnd } curDst _ hDstLen
            (fun _ => ⟨acc, pEnd.toNat, hLine, by simp [BitVec.ofNat_toNat], rfl, hLt, hArr⟩)
            (fun h => by cases h)
          have hCtx : toWcCtx { s with wit_pos := pEnd } = (toWcCtx s).set_wit_pos pEnd := rfl
          rw [hCtx]; exact chk_sep_of_eq ‹_› (by ac_rfl)

/-! ## 4. `wc_init_state_wp` -/

private theorem wcInitCompat_of_loop {g : Aiger19} {init : Array (Option Bool)}
    (hSz : init.size = g.base.L)
    (hAll : ∀ k < g.base.L,
      match g.base.latchReset.getD k .undef, init[k]?.getD none with
      | .zero, some true => False
      | .one, some false => False
      | _, _ => True) :
    Witness19.initCompat g { prop := 0, init := init, frames := #[] } := by
  refine ⟨hSz, fun j => ?_⟩
  have h := hAll j.val j.isLt
  have hj : j.val < init.size := by omega
  have hEq : init.getD j.val none = init[j.val]?.getD none := by
    simp [Array.getD, hj]
  rw [hEq]
  exact h

private theorem list_eq_wcGroundInit_of_prefix {g : Aiger19} {st : List UInt8}
    {init : Array (Option Bool)} (hL : st.length = g.base.L) (hSz : init.size = g.base.L)
    (hPref : ∀ k < g.base.L,
      st[k]? = some (wcGroundInitByte (g.base.latchReset.getD k .undef) (init[k]?.getD none))) :
    st = wcBitsVecBytes (Witness19.groundInit g { prop := 0, init := init, frames := #[] }) := by
  apply List.ext_getElem
  · simp [wcBitsVecBytes, hL]
  · intro i h1 h2
    have hi : i < g.base.L := by omega
    have hP := hPref i hi
    have hj : i < init.size := by omega
    rw [List.getElem?_eq_getElem h1, Array.getElem?_eq_getElem hj, Option.getD_some,
      Option.some.injEq] at hP
    rw [hP]
    simp only [wcBitsVecBytes, List.getElem_ofFn, Witness19.groundInit, wcGroundInitByte]
    rw [show init.getD i none = init[i]'hj by simp [Array.getD, hj]]
    cases init[i]'hj with
    | some b => rfl
    | none => cases g.base.latchReset.getD i .undef <;> rfl

/-- FrameCalc V2 WP soundness for `wc_init_state`. -/
public theorem wc_init_state_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) :
    ∀ xs m Q X, wcInitStateSpec xs m Q X → Func.wp Γ wc_init_state_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X ⟨s, g, witBs, st0, R, hLen, hNw, hGL, hRstSz, hSt0, hm, hQ⟩
  have hTake : witBs.take s.wit_len.toNat = witBs := by rw [hLen]; exact List.take_length
  have hLenLe : s.wit_len.toNat ≤ witBs.length := Nat.le_of_eq hLen
  have hWitFit : witBs.length ≤ 2 ^ 64 := nat_le_u64_of_bv64 hLen.symm
  have hRstLen : (wcRstBytes g.base.latchReset).length = s.L.toNat := by
    rw [wcRstBytes_length, hRstSz, hGL]
  have hRstFit : (wcRstBytes g.base.latchReset).length ≤ 2 ^ 64 := nat_le_u64_of_bv32 hRstLen
  simp only [wcCtxMem_eq_At] at hm hQ
  sym =>
    fsteps_nogrp
    floop (pCur : BitVec 64) (j : BitVec 32)
      ghost (curSt : List UInt8) (acc : Array (Option Bool))
      inv
        (hJ : j.toNat ≤ s.L.toNat)
        (hStLen : curSt.length = s.L.toNat)
        (hAcc : acc.size = j.toNat)
        (hCompat : ∀ k < j.toNat,
          match g.base.latchReset.getD k .undef, acc[k]?.getD none with
          | .zero, some true => False
          | .one, some false => False
          | _, _ => True)
        (hPref : ∀ k < j.toNat,
          curSt[k]? = some (wcGroundInitByte (g.base.latchReset.getD k .undef)
            (acc[k]?.getD none)))
        (hParse : parseWitBitsAux witBs s.L.toNat s.wit_pos.toNat #[] =
          parseWitBitsAux witBs (s.L.toNat - j.toNat) pCur.toNat acc)
      mem (Eq ((toWcCtx s).At cx) ⋆ bytesMem s.wit_ptr witBs ⋆
        bytesMem s.lrst (wcRstBytes g.base.latchReset) ⋆ bytesMem s.state curSt ⋆ R)
      decreasing (s.L.toNat - j.toNat)
    · fsteps_nogrp
      ftactic =>
        exact ⟨(st0, #[]), Nat.zero_le _, hSt0, rfl,
          fun _ hk => absurd hk (Nat.not_lt_zero _),
          fun _ hk => absurd hk (Nat.not_lt_zero _), by simp, hm⟩
    · fsteps_nogrp
      · ftactic =>
          exact hQ false s curSt _ hStLen (fun h => by cases h) (fun _ => rfl) hm
      · tactic =>
          have hJLt : j.toNat < s.L.toNat := ‹j.toNat < s.L.toNat›
          have hpW : pCur.toNat < s.wit_len.toNat :=
            Nat.lt_of_not_le ‹¬ s.wit_len.toNat ≤ pCur.toNat›
          have hpLt : pCur.toNat < witBs.length := by rw [← hLen]; exact hpW
          have hpAdd : (pCur + 1).toNat = pCur.toNat + 1 := bv64_add1_lt hpW
          have hJAdd : (j + 1).toNat = j.toNat + 1 := bv32_add1_lt hJLt
          have hRstLt : j.toNat < (wcRstBytes g.base.latchReset).length := hRstLen ▸ hJLt
          have hRstIdx : j.toNat < g.base.latchReset.size := (hRstSz.trans hGL) ▸ hJLt
          let rj : LatchReset := g.base.latchReset[j.toNat]'hRstIdx
          have hRstGetD : g.base.latchReset.getD j.toNat .undef = rj := by
            simp [Array.getD, hRstIdx, rj]
          have hRstAt : (wcRstBytes g.base.latchReset)[j.toNat]'hRstLt = wcRstByte rj := by
            simp [wcRstBytes, Array.getElem_toList, rj]
          have hByteC :
              BitVec.ofInt 8 (Int.ofBytes ((witBs.drop pCur.toNat).take 1)) =
                (witBs[pCur.toNat]'hpLt).toBitVec :=
            FC.ofInt_ofBytes_take1 witBs pCur.toNat hpLt
          have hByteR :
              BitVec.ofInt 8
                  (Int.ofBytes (((wcRstBytes g.base.latchReset).drop j.toNat).take 1)) =
                (wcRstByte rj).toBitVec := by
            rw [FC.ofInt_ofBytes_take1 _ j.toNat hRstLt, hRstAt]
          have hStFit : curSt.length ≤ 2 ^ 64 := nat_le_u64_of_bv32 hStLen
          rw [bytesMem_eq_bytes s.wit_ptr witBs hWitFit,
            bytesMem_eq_bytes s.lrst _ hRstFit,
            bytesMem_eq_bytes s.state curSt hStFit] at hm
          sym =>
            fsteps_nogrp
            tactic =>
              rename_i ldC ldR
              have hLdC : ldC = (witBs[pCur.toNat]'hpLt).toBitVec := hByteC
              have hLdR : ldR = (wcRstByte rj).toBitVec := hByteR
              let invJ : PUnit → Mem 64 → Prop := fun () mJ =>
                ∃ bit : Option Bool,
                  parseWitBit (witBs[pCur.toNat]'hpLt) = some bit ∧
                  wcInitCompatBit rj bit ∧
                  (Eq ((toWcCtx s).At cx) ⋆ bytes s.wit_ptr witBs ⋆
                    bytes s.lrst (wcRstBytes g.base.latchReset) ⋆
                    bytes s.state (curSt.set j.toNat (wcGroundInitByte rj bit)) ⋆ R) mJ
              refine wp_join_group (ts := []) invJ ?_ ?_
              · rintro _ ⟨⟩ mJ ⟨bit, hBit, hCBit, hmJ⟩
                rw [← bytesMem_eq_bytes s.wit_ptr witBs hWitFit,
                  ← bytesMem_eq_bytes s.lrst _ hRstFit,
                  ← bytesMem_eq_bytes s.state _ (by simp [hStFit])] at hmJ
                have hRem : s.L.toNat - j.toNat = (s.L.toNat - (j.toNat + 1)) + 1 :=
                  nat_sub_eq_succ hJLt
                have hPNext : parseWitBitsAux witBs s.L.toNat s.wit_pos.toNat #[] =
                    parseWitBitsAux witBs (s.L.toNat - (j.toNat + 1)) (pCur.toNat + 1)
                      (acc.push bit) := by
                  rw [hParse, hRem]; exact parseWitBitsAux_step hpLt hBit
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine ⟨(curSt.set j.toNat (wcGroundInitByte rj bit), acc.push bit),
                      ⟨by rw [hJAdd]; exact Nat.succ_le_of_lt hJLt,
                       by simp [hStLen],
                       by rw [hJAdd]; simp [hAcc],
                       fun k hk => by
                         rw [hJAdd] at hk
                         exact init_state_compat_step hAcc
                           (by simp only [Array.getD]; rw [hRstGetD]; exact hCBit) hCompat k hk,
                       fun k hk => by
                         rw [hJAdd] at hk
                         simpa only [hRstGetD] using
                           init_state_pref_step (hStLen ▸ hJLt) hAcc hPref k hk,
                       by rw [hJAdd, hpAdd]; exact hPNext,
                       hmJ⟩,
                      by rw [hJAdd]; exact Nat.sub_succ_lt_self s.L.toNat j.toNat hJLt⟩
              · intro J hJ
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rw [← bytesMem_eq_bytes s.wit_ptr witBs hWitFit,
                        ← bytesMem_eq_bytes s.lrst _ hRstFit,
                        ← bytesMem_eq_bytes s.state curSt hStFit] at hm
                      exact hQ false s curSt _ hStLen (fun h => by cases h) (fun _ => rfl) hm
                  · ftactic =>
                      have hC48 : witBs[pCur.toNat] = 48 :=
                        u8_eq_of_zext_chk (by decide)
                          (by rw [← hLdC]; exact ‹BitVec.setWidth 32 ldC = BitVec.ofNat 32 48›)
                      have hRNe1 : rj ≠ .one := by
                        intro h1; apply hc; rw [hLdR, h1]; decide
                      refine ⟨some false, by simp [parseWitBit, hC48],
                        by cases hr : rj with | one => exact absurd hr hRNe1 | _ => trivial, ?_⟩
                      have hS := list_take_set_drop_u8 (v := 0) (hStLen ▸ hJLt)
                      change (Eq ((toWcCtx s).At cx) ⋆ bytes s.wit_ptr witBs ⋆
                        bytes s.lrst (wcRstBytes g.base.latchReset) ⋆
                        bytes s.state (curSt.set j.toNat 0) ⋆ R) _
                      rw [← hS]; framecalc
                  · tactic =>
                      refine wp_join_group (ts := []) invJ
                        (fun _ ⟨⟩ _ h => by sym => fsteps_nogrp) ?_
                      intro J1 hJ1
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            rw [← bytesMem_eq_bytes s.wit_ptr witBs hWitFit,
                              ← bytesMem_eq_bytes s.lrst _ hRstFit,
                              ← bytesMem_eq_bytes s.state curSt hStFit] at hm
                            exact hQ false s curSt _ hStLen (fun h => by cases h) (fun _ => rfl) hm
                        · ftactic =>
                            have hC49 : witBs[pCur.toNat] = 49 :=
                              u8_eq_of_zext_chk (by decide)
                                (by rw [← hLdC]
                                    exact ‹BitVec.setWidth 32 ldC = BitVec.ofNat 32 49›)
                            have hRNe0 : rj ≠ .zero := by
                              intro h0; apply hc; rw [hLdR, h0]; decide
                            refine ⟨some true, by simp [parseWitBit, hC49],
                              by cases hr : rj with
                                 | zero => exact absurd hr hRNe0 | _ => trivial, ?_⟩
                            have hS := list_take_set_drop_u8 (v := 1) (hStLen ▸ hJLt)
                            change (Eq ((toWcCtx s).At cx) ⋆ bytes s.wit_ptr witBs ⋆
                              bytes s.lrst (wcRstBytes g.base.latchReset) ⋆
                              bytes s.state (curSt.set j.toNat 1) ⋆ R) _
                            rw [← hS]; framecalc
                        · tactic =>
                            have hC120 : witBs[pCur.toNat] = 120 :=
                              u8_eq_of_zext_chk (by decide)
                                (by rw [← hLdC]
                                    exact ‹BitVec.setWidth 32 ldC = BitVec.ofNat 32 120›)
                            refine wp_join_group (ts := [i32])
                              (fun (v, ()) mT =>
                                mT = mL ∧
                                v = BitVec.setWidth 32 (wcGroundInitByte rj none).toBitVec)
                              ?_ ?_
                            · rintro _ ⟨v, ⟨⟩⟩ mT ⟨rfl, rfl⟩
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine ⟨none, by simp [parseWitBit, hC120],
                                    by cases rj <;> trivial, ?_⟩
                                  have hS := list_take_set_drop_u8
                                    (v := wcGroundInitByte rj none) (hStLen ▸ hJLt)
                                  change (Eq ((toWcCtx s).At cx) ⋆ bytes s.wit_ptr witBs ⋆
                                    bytes s.lrst (wcRstBytes g.base.latchReset) ⋆
                                    bytes s.state (curSt.set j.toNat _) ⋆ R) _
                                  rw [← hS, ← bv8_trunc_zext32 (wcGroundInitByte rj none).toBitVec]
                                  framecalc
                            · intro JT hJT
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hREq1 : rj = .one :=
                                      (wcRstByte_eq_one_iff _).mp
                                        (u8_eq_of_zext_chk (by decide)
                                          (by rw [← hLdR]
                                              exact ‹BitVec.setWidth 32 ldR = BitVec.ofNat 32 1›))
                                    exact ⟨rfl, by rw [hREq1]; rfl⟩
                                · ftactic =>
                                    have hRNe1 : rj ≠ .one := by
                                      intro h1; apply hc; rw [hLdR, h1]; decide
                                    refine ⟨rfl, ?_⟩
                                    cases hr : rj with
                                    | one => exact absurd hr hRNe1
                                    | zero => rfl
                                    | undef => rfl
                        · ftactic =>
                            rw [← bytesMem_eq_bytes s.wit_ptr witBs hWitFit,
                              ← bytesMem_eq_bytes s.lrst _ hRstFit,
                              ← bytesMem_eq_bytes s.state curSt hStFit] at hm
                            exact hQ false s curSt _ hStLen (fun h => by cases h) (fun _ => rfl) hm
      · ftactic =>
          let RI : Mem 64 → Prop :=
            Eq ((toWcCtx s).At cx) ⋆ bytesMem s.lrst (wcRstBytes g.base.latchReset) ⋆
              bytesMem s.state curSt ⋆ R
          apply wp_call_of_spec; apply hPch; dsimp only [vals, Arg.val]
          refine ⟨witBs, RI, hLenLe, hNw, chk_sep_of_eq hm (by dsimp only [RI]; ac_rfl),
            fun okNl pEnd hNlT hNlF => ?_⟩
          cases okNl
        · fsteps_nogrp
          ftactic => exact hQ false s curSt _ hStLen (fun h => by cases h) (fun _ => rfl) hm
        ftactic =>
          have hCh : parseCh witBs pCur.toNat 10 = some pEnd.toNat := by
            have h0 := parseCh_bv_some_chk 10 hNlT rfl
            rwa [hTake] at h0
          clear hNlT hNlF
        fsteps_nogrp
        ftactic =>
          have hJEq : j.toNat = s.L.toNat :=
            Nat.le_antisymm hJ (Nat.le_of_not_lt ‹¬ j.toNat < s.L.toNat›)
          have hAux : parseWitBitsAux witBs g.base.L s.wit_pos.toNat #[] =
              some (acc, pCur.toNat) := by
            rw [hGL, hParse, hJEq, Nat.sub_self]; rfl
          have hLine : parseWitBitsLine witBs g.base.L s.wit_pos.toNat =
              some (acc, pEnd.toNat) := by
            unfold parseWitBitsLine; simp [hAux, hCh]
          have hCompat' := wcInitCompat_of_loop (by rw [hAcc, hJEq, hGL])
            (by simpa [hGL, hJEq] using hCompat)
          have hStEq := list_eq_wcGroundInit_of_prefix (by rw [hStLen, hGL])
            (by rw [hAcc, hJEq, hGL]) (by simpa [hGL, hJEq] using hPref)
          apply hQ true { s with wit_pos := pEnd } curSt _ hStLen
            (fun _ => ⟨acc, pEnd.toNat, hLine, by simp [BitVec.ofNat_toNat], rfl,
              hCompat', hStEq⟩)
            (fun h => by cases h)
          have hCtx : toWcCtx { s with wit_pos := pEnd } = (toWcCtx s).set_wit_pos pEnd := rfl
          rw [hCtx]; exact chk_sep_of_eq ‹_› (by ac_rfl)

/-! ## 5. `wc_eval_frame_wp` -/

/-- FrameCalc V2 WP soundness for `wc_eval_frame`. -/
public theorem wc_eval_frame_wp (Γ : Env) :
    ∀ xs m Q X, wcEvalFrameSpec xs m Q X → Func.wp Γ wc_eval_frame_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X ⟨s, g, inp, st, val0, R, hwf, hGI, hGL, hGA, hGM, hVal0, hInp, hm, hQ⟩
  have hMBd : g.M ≤ 0x03FFFFFE := hwf.m_le
  have hMDef : g.M = g.I + g.L + g.A := rfl
  have hValFit : val0.length ≤ 2 ^ 64 :=
    nat_le_u64_of_le_m (hVal0 ▸ Nat.add_le_add_right hMBd 1)
  have hStLen : (wcBitsVecBytes st).length = g.L := wcBitsVecBytes_length st
  have hStFit : (wcBitsVecBytes st).length ≤ 2 ^ 64 := nat_le_u64_of_bv32 (hStLen.trans hGL)
  have hAndsLen : (wcAndsFlat g.ands).length = 2 * g.A := by rw [wcAndsFlat_length, hwf.ands_sz]
  simp only [wcCtxMem_eq_At] at hm hQ
  rw [bytesMem_eq_bytes s.val val0 hValFit, bytesMem_eq_bytes s.state _ hStFit] at hm
  sym =>
    fsteps_nogrp
    floop (j : BitVec 32)
      ghost (curVal : List UInt8)
      inv
        (hJ : j.toNat ≤ g.L)
        (hVLen : curVal.length = g.M + 1)
        (hPref : ∀ k < g.I + 1 + j.toNat, curVal[k]? = (wcEvalVals g inp st)[k]?)
      mem (Eq ((toWcCtx s).At cx) ⋆ array (t := i32) s.ands (wcAndsFlat g.ands) ⋆
        bytes s.val curVal ⋆ bytes s.state (wcBitsVecBytes st) ⋆ R)
      decreasing (g.L - j.toNat)
    · fsteps_nogrp
      ftactic =>
        refine ⟨val0.set 0 0, Nat.zero_le _, by simp [hVal0], eval_frame_init_pref hVal0 hInp, ?_⟩
        have hS := list_take_set_drop_u8 (v := 0) (by rw [hVal0]; exact Nat.zero_lt_succ _)
        simp only [List.take_zero, List.nil_append] at hS
        rw [← hS]; framecalc
    · fsteps_nogrp
      · tactic =>
          have hJLt : j.toNat < g.L := by rw [hGL]; exact ‹j.toNat < s.L.toNat›
          have hJAdd : (j + 1).toNat = j.toNat + 1 := bv32_add1_lt ‹j.toNat < s.L.toNat›
          have hIdxNat : (s.I + 1 + j).toNat = g.I + 1 + j.toNat := by
            rw [hGI]
            exact bv32_add1_add_lt (hGI ▸ eval_latch_idx_u32 hMBd hMDef hJLt)
          have hIdxLt : g.I + 1 + j.toNat < curVal.length :=
            hVLen ▸ eval_latch_idx_lt hMDef hJLt
          have hByteSt :
              BitVec.ofInt 8 (Int.ofBytes (((wcBitsVecBytes st).drop j.toNat).take 1)) =
                (wcBoolByte (st ⟨j.toNat, hJLt⟩)).toBitVec := by
            rw [FC.ofInt_ofBytes_take1 _ j.toNat (hStLen.symm ▸ hJLt)]
            simp [wcBitsVecBytes]
          sym =>
            fsteps_nogrp
            ftactic =>
              refine ⟨curVal.set (g.I + 1 + j.toNat) (wcBoolByte (st ⟨j.toNat, hJLt⟩)),
                ⟨by rw [hJAdd]; exact Nat.succ_le_of_lt hJLt,
                 by simp [hVLen],
                 fun k hk => by
                   rw [hJAdd] at hk
                   exact eval_frame_latch_pref_step hJLt hIdxLt hVLen hPref k hk,
                 by
                   have hS := list_take_set_drop_u8 (v := wcBoolByte (st ⟨j.toNat, hJLt⟩)) hIdxLt
                   rw [← hByteSt] at hS
                   rw [← hS, ← hIdxNat]; framecalc⟩,
                by rw [hJAdd]; exact Nat.sub_succ_lt_self g.L j.toNat hJLt⟩
      · floop (j2 : BitVec 32)
          ghost (curVal2 : List UInt8)
          inv
            (hJ2 : j2.toNat ≤ g.A)
            (hVLen2 : curVal2.length = g.M + 1)
            (hPref2 : ∀ k < g.I + g.L + 1 + j2.toNat,
              curVal2[k]? = (wcEvalVals g inp st)[k]?)
          mem (Eq ((toWcCtx s).At cx) ⋆ array (t := i32) s.ands (wcAndsFlat g.ands) ⋆
            bytes s.val curVal2 ⋆ bytes s.state (wcBitsVecBytes st) ⋆ R)
          decreasing (g.A - j2.toNat)
        · fsteps_nogrp
          ftactic =>
            have hJEq : j.toNat = g.L :=
              Nat.le_antisymm ‹j.toNat ≤ g.L› (Nat.le_of_not_lt (hGL ▸ ‹¬ j.toNat < s.L.toNat›))
            exact ⟨curVal, Nat.zero_le _, hVLen,
              fun k hk => hPref k (hJEq ▸ eval_l2_pref_idx hk), hm⟩
        · fsteps_nogrp
          · tactic =>
              have hJ2Lt : j2.toNat < g.A := by rw [hGA]; exact ‹j2.toNat < s.A.toNat›
              have hJ2Add : (j2 + 1).toNat = j2.toNat + 1 := bv32_add1_lt ‹j2.toNat < s.A.toNat›
              have hJ2LeM : j2.toNat ≤ 0x03FFFFFE := eval_and_j_le_m hMBd hMDef hJ2Lt
              have h2j : (2 * j2).toNat = 2 * j2.toNat := bv32_two_mul_le_m hJ2LeM
              have h2j1 : (2 * j2 + 1).toNat = 2 * j2.toNat + 1 := bv32_two_mul_add1_le_m hJ2LeM
              have hjAnd : j2.toNat < g.ands.size := by rw [hwf.ands_sz]; exact hJ2Lt
              have hl1Eq : (wcAndsFlat g.ands)[(2 * j2).toNat]'(by
                  rw [h2j, hAndsLen]; exact eval_and_2j_lt hJ2Lt) =
                  g.ands[j2.toNat].1.toBitVec := by
                simp only [h2j]; exact wcAndsFlat_get_even hjAnd
              have hl0Eq :
                  (wcAndsFlat g.ands)[(2 * j2 + 1).toNat]'(by
                    rw [h2j1, hAndsLen]; exact eval_and_2j1_lt hJ2Lt) =
                    g.ands[j2.toNat].2.toBitVec := by
                simp only [h2j1]; exact wcAndsFlat_get_odd hjAnd
              let r1 := (g.ands[j2.toNat]'hjAnd).1
              let r0 := (g.ands[j2.toNat]'hjAnd).2
              have hr1Lt : (r1 >>> 1).toNat < g.I + g.L + 1 + j2.toNat := (hwf.ands_wf _ hjAnd).1
              have hr0Lt : (r0 >>> 1).toNat < g.I + g.L + 1 + j2.toNat := (hwf.ands_wf _ hjAnd).2.1
              have hr1M : (r1 >>> 1).toNat < g.M + 1 := eval_and_r_lt hMDef hJ2Lt hr1Lt
              have hr0M : (r0 >>> 1).toNat < g.M + 1 := eval_and_r_lt hMDef hJ2Lt hr0Lt
              have hr1Cur : (r1.toBitVec >>> 1#32).toNat < curVal2.length := by
                rw [u32_shr1_toNat, hVLen2]; exact hr1M
              have hr0Cur : (r0.toBitVec >>> 1#32).toNat < curVal2.length := by
                rw [u32_shr1_toNat, hVLen2]; exact hr0M
              have hDstNat : (s.I + s.L + 1 + j2).toNat = g.I + g.L + 1 + j2.toNat := by
                rw [hGI, hGL]
                exact bv32_add2_add1_add_lt (hGI ▸ hGL ▸ eval_and_idx_u32 hMBd hMDef hJ2Lt)
              have hDstM : g.I + g.L + 1 + j2.toNat < g.M + 1 := eval_and_idx_lt hMDef hJ2Lt
              have hDstLt : g.I + g.L + 1 + j2.toNat < curVal2.length := hVLen2 ▸ hDstM
              have hV1Eq : curVal2[(r1 >>> 1).toNat]'(hVLen2 ▸ hr1M) =
                  (wcEvalVals g inp st)[(r1 >>> 1).toNat]'((wcEvalVals_length g inp st) ▸ hr1M) :=
                eval_frame_lookup_eq hr1Lt (hVLen2 ▸ hr1M) ((wcEvalVals_length g inp st) ▸ hr1M)
                  hPref2
              have hV0Eq : curVal2[(r0 >>> 1).toNat]'(hVLen2 ▸ hr0M) =
                  (wcEvalVals g inp st)[(r0 >>> 1).toNat]'((wcEvalVals_length g inp st) ▸ hr0M) :=
                eval_frame_lookup_eq hr0Lt (hVLen2 ▸ hr0M) ((wcEvalVals_length g inp st) ▸ hr0M)
                  hPref2
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hB1 : BitVec.ofInt 8
                      (Int.ofBytes ((curVal2.drop (r1.toBitVec >>> 1#32).toNat).take 1)) =
                      ((wcEvalVals g inp st)[(r1 >>> 1).toNat]'(
                        (wcEvalVals_length g inp st) ▸ hr1M)).toBitVec := by
                    rw [FC.ofInt_ofBytes_take1 _ _ hr1Cur]
                    simp only [u32_shr1_toNat, hV1Eq]
                  have hB0 : BitVec.ofInt 8
                      (Int.ofBytes ((curVal2.drop (r0.toBitVec >>> 1#32).toNat).take 1)) =
                      ((wcEvalVals g inp st)[(r0 >>> 1).toNat]'(
                        (wcEvalVals_length g inp st) ▸ hr0M)).toBitVec := by
                    rw [FC.ofInt_ofBytes_take1 _ _ hr0Cur]
                    simp only [u32_shr1_toNat, hV0Eq]
                  have hResBv :
                      ((wcEvalVals g inp st)[g.I + g.L + 1 + j2.toNat]'(
                        (wcEvalVals_length g inp st) ▸ hDstM)).toBitVec =
                      ((BitVec.ofInt 8
                          (Int.ofBytes ((curVal2.drop (r1.toBitVec >>> 1#32).toNat).take 1)) ^^^
                        (r1.toBitVec &&& 1#32).setWidth 8) &&&
                       (BitVec.ofInt 8
                          (Int.ofBytes ((curVal2.drop (r0.toBitVec >>> 1#32).toNat).take 1)) ^^^
                        (r0.toBitVec &&& 1#32).setWidth 8)) := by
                    rw [hB1, hB0]
                    have hA' := congrArg UInt8.toBitVec (wcEvalVals_and hwf inp st hJ2Lt)
                    simpa [UInt8.toBitVec_and, UInt8.toBitVec_xor, r1, r0] using hA'
                  refine ⟨curVal2.set (g.I + g.L + 1 + j2.toNat)
                      ((wcEvalVals g inp st)[g.I + g.L + 1 + j2.toNat]'(
                        (wcEvalVals_length g inp st) ▸ hDstM)),
                    ⟨by rw [hJ2Add]; exact Nat.succ_le_of_lt hJ2Lt,
                     by simp [hVLen2],
                     fun k hk => by
                       rw [hJ2Add] at hk
                       exact eval_frame_and_pref_step hDstLt hVLen2 hPref2 k hk,
                     by
                       have hS := list_take_set_drop_u8
                         (v := (wcEvalVals g inp st)[g.I + g.L + 1 + j2.toNat]'(
                           (wcEvalVals_length g inp st) ▸ hDstM)) hDstLt
                       rw [hResBv, ← bv8_zext32_xor_and] at hS
                       dsimp only [r1, r0] at hS
                       rw [← hS, ← hDstNat, ← hl1Eq, ← hl0Eq]
                       framecalc⟩,
                    by rw [hJ2Add]; exact Nat.sub_succ_lt_self g.A j2.toNat hJ2Lt⟩
          · ftactic =>
              have hJ2Eq : j2.toNat = g.A :=
                Nat.le_antisymm hJ2 (Nat.le_of_not_lt (hGA ▸ ‹¬ j2.toNat < s.A.toNat›))
              have hEqVal : curVal2 = wcEvalVals g inp st :=
                list_eq_of_len_pref hVLen2 (wcEvalVals_length g inp st)
                  (fun k hk => hPref2 k (hJ2Eq ▸ eval_final_idx hMDef hk))
              rw [hEqVal, ← bytesMem_eq_bytes s.val _
                  (nat_le_u64_of_le_m ((wcEvalVals_length g inp st) ▸ Nat.add_le_add_right hMBd 1)),
                ← bytesMem_eq_bytes s.state _ hStFit] at hm
              exact chk_sep_of_eq hm (by ac_rfl)

/-! ## 6. `wc_check_cons_wp` -/

/-- FrameCalc V2 WP soundness for `wc_check_cons`. -/
public theorem wc_check_cons_wp (Γ : Env) :
    ∀ xs m Q X, wcCheckConsSpec xs m Q X → Func.wp Γ wc_check_cons_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X ⟨s, g, inp, st, R, hwf, hC, hm, hQ⟩
  have hValLen : (wcEvalVals g.base inp st).length = g.base.M + 1 := wcEvalVals_length _ _ _
  have hValFit : (wcEvalVals g.base inp st).length ≤ 2 ^ 64 :=
    nat_le_u64_of_le_m (hValLen ▸ Nat.add_le_add_right hwf.base_wf.m_le 1)
  have hConsLen : (wcU32List g.cons).length = s.C.toNat := by rw [wcU32List_length, hC]
  simp only [wcCtxMem_eq_At] at hm
  rw [bytesMem_eq_bytes s.val _ hValFit] at hm
  sym =>
    fsteps_nogrp
    floop (j : BitVec 32)
      at mL
      inv
        (hMeq : mL = m)
        (hJ : j.toNat ≤ g.cons.size)
        (hAll : ∀ k < j.toNat, g.base.evalLit inp st (g.cons.getD k 0) = true)
      mem (Eq ((toWcCtx s).At cx) ⋆ array (t := i32) s.cons (wcU32List g.cons) ⋆
        bytes s.val (wcEvalVals g.base inp st) ⋆ R)
      decreasing (g.cons.size - j.toNat)
    · fsteps_nogrp
      ftactic => exact ⟨(), rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _), hm⟩
    · fsteps_nogrp
      · tactic =>
          have hJLt : j.toNat < g.cons.size := by rw [hC]; exact ‹j.toNat < s.C.toNat›
          have hJAdd : (j + 1).toNat = j.toNat + 1 := bv32_add1_lt ‹j.toNat < s.C.toNat›
          let cl := g.cons[j.toNat]'hJLt
          have hClAt : (wcU32List g.cons)[j.toNat]'(by rw [wcU32List_length]; exact hJLt) =
              cl.toBitVec := by simp [wcU32List, cl, Array.getElem_toList]
          have hClBd : cl.toNat ≤ 2 * g.base.M + 1 := hwf.cons_bd j.toNat hJLt
          have hShrLt : (cl >>> 1).toNat < g.base.M + 1 := nat_div2_lt_succ hClBd
          have hShrBvLt : (cl.toBitVec >>> 1#32).toNat < (wcEvalVals g.base inp st).length := by
            rw [u32_shr1_toNat, hValLen]; exact hShrLt
          sym =>
            fsteps_nogrp
            · ftactic =>
                rw [hMeq]; exact hQ false (fun h => by cases h)
            · ftactic =>
                have hByteV :
                    BitVec.ofInt 8
                        (Int.ofBytes (((wcEvalVals g.base inp st).drop
                          (cl.toBitVec >>> 1#32).toNat).take 1)) =
                      ((wcEvalVals g.base inp st)[(cl >>> 1).toNat]'(by
                        rw [hValLen]; exact hShrLt)).toBitVec := by
                  rw [FC.ofInt_ofBytes_take1 _ _ hShrBvLt]
                  simp only [u32_shr1_toNat]
                have hEv : wcBoolByte (g.base.evalLit inp st cl) ≠ 0 := by
                  rw [← wcEvalVals_lit g.base inp st hShrLt]
                  intro h0
                  apply hc
                  have hEq0 :
                      (((wcEvalVals g.base inp st)[(cl >>> 1).toNat]'(by
                          rw [hValLen]; exact hShrLt)).toBitVec ^^^
                        (cl.toBitVec &&& 1#32).setWidth 8) = 0#8 := by
                    have hU := congrArg UInt8.toBitVec h0
                    simpa [UInt8.toBitVec_xor] using hU
                  have hEq32 := bv32_zext_xor_eq_zero hEq0
                  dsimp only [cl] at hClAt hByteV hEq32
                  simp +zetaDelta only [hClAt]
                  exact (congrArg (fun x => BitVec.setWidth 32 x ^^^
                    BitVec.setWidth 32 (BitVec.setWidth 8 (g.cons[j.toNat].toBitVec &&& 1#32)))
                    hByteV).trans hEq32
                have hTrue : g.base.evalLit inp st cl = true := by
                  cases hb : g.base.evalLit inp st cl
                  · simp [hb] at hEv
                  · rfl
                refine ⟨(), ⟨hMeq, by rw [hJAdd]; exact Nat.succ_le_of_lt hJLt,
                  fun k hk => by
                    rw [hJAdd] at hk
                    exact check_cons_all_step hJLt hTrue hAll k hk,
                  hm⟩, by rw [hJAdd]; exact Nat.sub_succ_lt_self g.cons.size j.toNat hJLt⟩
      · ftactic =>
          have hJEq : j.toNat = g.cons.size :=
            Nat.le_antisymm hJ (Nat.le_of_not_lt (hC ▸ ‹¬ j.toNat < s.C.toNat›))
          rw [hMeq]
          refine hQ true (fun _ c hc => ?_)
          rw [Array.mem_toList_iff] at hc
          obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hc
          simpa [Array.getD, hk] using hAll k (hJEq ▸ hk)

/-! ## 7. `wc_step_state_wp` -/

/-- FrameCalc V2 WP soundness for `wc_step_state`. -/
public theorem wc_step_state_wp (Γ : Env) :
    ∀ xs m Q X, wcStepStateSpec xs m Q X → Func.wp Γ wc_step_state_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X ⟨s, g, inp, st, st0, R, hwf, hGL, hSt0, hm, hQ⟩
  have hValLen : (wcEvalVals g inp st).length = g.M + 1 := wcEvalVals_length _ _ _
  have hValFit : (wcEvalVals g inp st).length ≤ 2 ^ 64 :=
    nat_le_u64_of_le_m (hValLen ▸ Nat.add_le_add_right hwf.m_le 1)
  have hStFit : st0.length ≤ 2 ^ 64 := nat_le_u64_of_bv32 (hSt0.trans hGL)
  have hLnLen : (wcU32List g.latchNext).length = s.L.toNat := by
    rw [wcU32List_length, hwf.latchNext_sz, hGL]
  simp only [wcCtxMem_eq_At] at hm hQ
  rw [bytesMem_eq_bytes s.val _ hValFit, bytesMem_eq_bytes s.state st0 hStFit] at hm
  sym =>
    fsteps_nogrp
    floop (j : BitVec 32)
      ghost (curSt : List UInt8)
      inv
        (hJ : j.toNat ≤ g.L)
        (hStLen : curSt.length = g.L)
        (hPref : ∀ k < j.toNat,
          curSt[k]? = (wcBitsVecBytes (g.toSeqCircuit.nextState inp st))[k]?)
      mem (Eq ((toWcCtx s).At cx) ⋆ array (t := i32) s.lnxt (wcU32List g.latchNext) ⋆
        bytes s.val (wcEvalVals g inp st) ⋆ bytes s.state curSt ⋆ R)
      decreasing (g.L - j.toNat)
    · fsteps_nogrp
      ftactic => exact ⟨st0, Nat.zero_le _, hSt0, fun _ hk => absurd hk (Nat.not_lt_zero _), hm⟩
    · fsteps_nogrp
      · tactic =>
          have hJLt : j.toNat < g.L := by rw [hGL]; exact ‹j.toNat < s.L.toNat›
          have hJAdd : (j + 1).toNat = j.toNat + 1 := bv32_add1_lt ‹j.toNat < s.L.toNat›
          have hjLn : j.toNat < g.latchNext.size := by rw [hwf.latchNext_sz]; exact hJLt
          let nl := g.latchNext[j.toNat]'hjLn
          have hNlAt : (wcU32List g.latchNext)[j.toNat]'(by rw [wcU32List_length]; exact hjLn) =
              nl.toBitVec := by simp [wcU32List, nl, Array.getElem_toList]
          have hNlBd : nl.toNat ≤ 2 * g.M + 1 := hwf.latchNext_bd j.toNat hjLn
          have hShrLt : (nl >>> 1).toNat < g.M + 1 := nat_div2_lt_succ hNlBd
          have hShrBvLt : (nl.toBitVec >>> 1#32).toNat < (wcEvalVals g inp st).length := by
            rw [u32_shr1_toNat, hValLen]; exact hShrLt
          sym =>
            fsteps_nogrp
            ftactic =>
              have hByteV :
                  BitVec.ofInt 8
                      (Int.ofBytes (((wcEvalVals g inp st).drop
                        (nl.toBitVec >>> 1#32).toNat).take 1)) =
                    ((wcEvalVals g inp st)[(nl >>> 1).toNat]'(by
                      rw [hValLen]; exact hShrLt)).toBitVec := by
                rw [FC.ofInt_ofBytes_take1 _ _ hShrBvLt]
                simp only [u32_shr1_toNat]
              have hResBv :
                  (wcBoolByte (g.toSeqCircuit.nextState inp st ⟨j.toNat, hJLt⟩)).toBitVec =
                    (BitVec.ofInt 8 (Int.ofBytes (((wcEvalVals g inp st).drop
                        (nl.toBitVec >>> 1#32).toNat).take 1)) ^^^
                      (nl.toBitVec &&& 1#32).setWidth 8) := by
                rw [hByteV]
                have hLit := congrArg UInt8.toBitVec (wcEvalVals_lit g inp st hShrLt)
                have hGetD : g.latchNext.getD j.toNat 0 = nl := by simp [Array.getD, hjLn, nl]
                simpa [AigerSeq.toSeqCircuit, hGetD, UInt8.toBitVec_xor] using hLit.symm
              refine ⟨curSt.set j.toNat
                  (wcBoolByte (g.toSeqCircuit.nextState inp st ⟨j.toNat, hJLt⟩)),
                ⟨by rw [hJAdd]; exact Nat.succ_le_of_lt hJLt,
                 by simp [hStLen],
                 fun k hk => by
                   rw [hJAdd] at hk
                   exact step_state_pref_step hJLt (hStLen ▸ hJLt) hPref k hk,
                 by
                   have hS := list_take_set_drop_u8
                     (v := wcBoolByte (g.toSeqCircuit.nextState inp st ⟨j.toNat, hJLt⟩))
                     (hStLen ▸ hJLt)
                   rw [hResBv] at hS
                   rw [← hS, ← hNlAt]; framecalc⟩,
                by rw [hJAdd]; exact Nat.sub_succ_lt_self g.L j.toNat hJLt⟩
      · ftactic =>
          have hJEq : j.toNat = g.L :=
            Nat.le_antisymm hJ (Nat.le_of_not_lt (hGL ▸ ‹¬ j.toNat < s.L.toNat›))
          have hEqSt : curSt = wcBitsVecBytes (g.toSeqCircuit.nextState inp st) :=
            list_eq_of_len_pref hStLen (wcBitsVecBytes_length _)
              (fun k hk => hPref k (hJEq ▸ hk))
          have hNextFit : (wcBitsVecBytes (g.toSeqCircuit.nextState inp st)).length ≤ 2 ^ 64 :=
            nat_le_u64_of_bv32 ((wcBitsVecBytes_length _).trans hGL)
          rw [hEqSt, ← bytesMem_eq_bytes s.val _ hValFit,
            ← bytesMem_eq_bytes s.state _ hNextFit] at hm
          exact chk_sep_of_eq hm (by ac_rfl)

/-! ## 8. `wc_drain_frames_wp` -/

/-- FrameCalc V2 WP soundness for `wc_drain_frames`. -/
public theorem wc_drain_frames_wp (Γ : Env)
    (hParseBits : Γ.Has "wc_parse_bits" wcParseBitsSpec) :
    ∀ xs m Q X, wcDrainFramesSpec xs m Q X → Func.wp Γ wc_drain_frames_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X ⟨s, witBs, val0, R, hLen, hNw, hIM, hVal0, hm, hQ⟩
  have hWitFit : witBs.length ≤ 2 ^ 64 := nat_le_u64_of_bv64 hLen.symm
  rw [wcCtxMem_eq_At] at hm
  sym =>
    fsteps_nogrp
    tactic =>
      rw [← wcCtxMem_eq_At] at hm
      sym =>
        floop at mL
          ghost (sCur : WcCtxState) (pCur : BitVec 64) (curVal : List UInt8)
          inv
            (hsCur : sCur = { s with wit_pos := pCur })
            (hVLen : curVal.length = s.M.toNat + 1)
            (hStep : ∀ acc : Array (Array (Option Bool)), 0 < acc.size →
              ∃ acc' : Array (Array (Option Bool)),
                parseWitnessFramesAux witBs s.I.toNat s.wit_pos.toNat acc =
                  parseWitnessFramesAux witBs s.I.toNat sCur.wit_pos.toNat acc' ∧
                acc.size ≤ acc'.size ∧
                ∀ u < acc.size, acc'[u]? = acc[u]?)
          mem (wcCtxMem cx sCur ⋆ bytesMem s.wit_ptr witBs ⋆ bytesMem s.val curVal ⋆ R)
          decreasing (s.wit_len.toNat - sCur.wit_pos.toNat)
        · fsteps_nogrp
          ftactic =>
            exact ⟨(s, s.wit_pos, val0), rfl, hVal0,
              fun acc _ => ⟨acc, rfl, Nat.le_refl _, fun _ _ => rfl⟩, hm⟩
        · tactic =>
            subst hsCur
            rw [wcCtxMem_eq_At] at hm
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hpW : pCur.toNat < s.wit_len.toNat := ‹pCur.toNat < s.wit_len.toNat›
                  have hpLt : pCur.toNat < witBs.length := by rw [← hLen]; exact hpW
                  have hByteW :
                      BitVec.ofInt 8 (Int.ofBytes ((witBs.drop pCur.toNat).take 1)) =
                        (witBs[pCur.toNat]'hpLt).toBitVec :=
                    FC.ofInt_ofBytes_take1 witBs pCur.toNat hpLt
                  rw [bytesMem_eq_bytes s.wit_ptr witBs hWitFit] at hm
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hDot : witBs[pCur.toNat] = 46 :=
                          u8_eq_of_zext_chk (by decide) (by simpa +zetaDelta [hByteW] using hc)
                        rw [← wcCtxMem_eq_At, ← bytesMem_eq_bytes s.wit_ptr witBs hWitFit] at hm
                        refine hQ true { s with wit_pos := pCur } curVal _ hVLen ⟨pCur, rfl⟩
                          (fun _ acc hPos => ?_) (chk_sep_of_eq hm (by ac_rfl))
                        obtain ⟨acc', hEq, hLe, hPfx⟩ := hStep acc hPos
                        refine ⟨acc', ?_, hLe, hPfx⟩
                        rw [hEq]
                        exact parseWitnessFramesAux_dot hpLt hDot (Nat.lt_of_lt_of_le hPos hLe)
                    · tactic =>
                        have hNDot : witBs[pCur.toNat] ≠ 46 := by
                          intro h46
                          apply hc
                          simp +zetaDelta [hByteW, h46]
                        rw [← wcCtxMem_eq_At, ← bytesMem_eq_bytes s.wit_ptr witBs hWitFit] at hm
                        have h1ILe : 1 + s.I.toNat ≤ curVal.length := by
                          rw [hVLen, Nat.add_comm]; exact Nat.add_le_add_right hIM 1
                        have hmSplit := bytesMem_split3_val (I := s.I.toNat) h1ILe
                          (chk_sep_of_eq hm (by ac_rfl) :
                            (bytesMem s.val curVal ⋆
                              (wcCtxMem cx { s with wit_pos := pCur } ⋆
                                bytesMem s.wit_ptr witBs ⋆ R)) mL)
                        sym =>
                          fcall hParseBits using hmSplit
                          rename_i okB sNext dst1 mB hDst1 hBT hBF
                          fsteps_nogrp
                          · ftactic =>
                              obtain ⟨bits, pNext, hLine, hsNextEq, hsNextPos, hGt, _⟩ :=
                                hBT ‹okB = true›
                              have hsNextS :
                                  sNext = { s with wit_pos := BitVec.ofNat 64 pNext } := hsNextEq
                              have hV1 :
                                  (curVal.take 1 ++ dst1 ++ curVal.drop (1 + s.I.toNat)).length =
                                    s.M.toNat + 1 := drain_frames_vlen hVLen hDst1 hIM
                              have hmJoin := bytesMem_join3_val (I := s.I.toNat)
                                (by simp [hVLen]) hDst1
                                (chk_sep_of_eq hm (by ac_rfl) :
                                  (bytesMem s.val (curVal.take 1) ⋆
                                    bytesMem (s.val + 1#64) dst1 ⋆
                                    bytesMem (s.val + 1#64 + BitVec.ofNat 64 s.I.toNat)
                                      (curVal.drop (1 + s.I.toNat)) ⋆
                                    (wcCtxMem cx sNext ⋆ bytesMem s.wit_ptr witBs ⋆ R)) mB)
                              have hStep' :=
                                drain_frames_step_push hpLt hNDot hLine hStep
                              rw [← hsNextPos] at hStep'
                              refine ⟨(sNext, BitVec.ofNat 64 pNext,
                                curVal.take 1 ++ dst1 ++ curVal.drop (1 + s.I.toNat)),
                                ⟨hsNextS, hV1, hStep', chk_sep_of_eq hmJoin (by ac_rfl)⟩,
                                Nat.sub_lt_sub_left hpW (hsNextPos.symm ▸ hGt)⟩
                          · ftactic =>
                              have hsNextEq := hBF ‹okB = false›
                              have hV1 :
                                  (curVal.take 1 ++ dst1 ++ curVal.drop (1 + s.I.toNat)).length =
                                    s.M.toNat + 1 := drain_frames_vlen hVLen hDst1 hIM
                              have hmJoin := bytesMem_join3_val (I := s.I.toNat)
                                (by simp [hVLen]) hDst1
                                (chk_sep_of_eq hm (by ac_rfl) :
                                  (bytesMem s.val (curVal.take 1) ⋆
                                    bytesMem (s.val + 1#64) dst1 ⋆
                                    bytesMem (s.val + 1#64 + BitVec.ofNat 64 s.I.toNat)
                                      (curVal.drop (1 + s.I.toNat)) ⋆
                                    (wcCtxMem cx sNext ⋆ bytesMem s.wit_ptr witBs ⋆ R)) mB)
                              exact hQ false sNext _ mB hV1 ⟨pCur, hsNextEq⟩
                                (fun h => by cases h) (chk_sep_of_eq hmJoin (by ac_rfl))
              · ftactic =>
                  rw [← wcCtxMem_eq_At] at hm
                  exact hQ false { s with wit_pos := pCur } curVal _ hVLen ⟨pCur, rfl⟩
                    (fun h => by cases h) (chk_sep_of_eq hm (by ac_rfl))

end LeanQbe.T.Examples.Cec.Witness.Proofs
