/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_trim
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_zero
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_copy
public import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Mem
import Kraken.Separation

/-!
# Shared Multi-Limb Helpers for `L2b` (`Runtime.Proofs.BigNum.L2bHelpers`)

Pure `BitVec 64` / `List` / `limbsVal` / `array64` lemmas, separation-logic rearrange helpers,
`Γ`-parametric indexed loop combinators, and callee WP wrappers (`bn_trim_tail_wp`,
`bn_zero_call_wp`, `bn_copy_call_wp`) shared across the `L2b` arithmetic leaves (`bn_add`,
`bn_add_one`, `bn_sub`, `bn_sub_one`, `bn_mul`, `bn_bitwise`, `bn_shl`, `bn_shr`, `bn_divmod`).

Zero legacy `LcnfC0*Proof/Spec` imports, zero hub imports, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC

local macro "sep_ac" : tactic =>
  `(tactic| exact sep_cast_ac (by assumption) (by ac_rfl))

/-! ## 1. BitVec, Length-Bound, and Separation Helpers -/

public theorem nat_lt_1_64 : (1#64 : BitVec 64).toNat < 64 := by decide

public theorem nat_lt_64_pow64 : 64 < 2 ^ 64 := by decide

public theorem bv64_1_ne_0 : (1#64 : BitVec 64) ≠ 0#64 := by decide

public theorem bv64_2_ne_0 : (2#64 : BitVec 64) ≠ 0#64 := by decide

public theorem bv64_2_ne_1 : (2#64 : BitVec 64) ≠ 1#64 := by decide

public theorem bool_toNat_le_one (b : Bool) : b.toNat ≤ 1 := by
  cases b <;> simp

public theorem bool_toNat_lt_pow64 (b : Bool) : b.toNat < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (bool_toNat_le_one b) (Nat.one_lt_two_pow (by omega))

public theorem bv64_bool_toNat (b : Bool) : (BitVec.ofNat 64 b.toNat).toNat = b.toNat := by
  cases b <;> rfl

public theorem bv64_ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq
  simp

public theorem bv64_mul8_eq (x : BitVec 64) :
    (8 : BitVec 64) * x = BitVec.ofNat 64 (8 * x.toNat) := by
  have h : BitVec.ofNat 64 8 * BitVec.ofNat 64 x.toNat = BitVec.ofNat 64 (8 * x.toNat) :=
    (BitVec.ofNat_mul 8 x.toNat).symm
  rw [bv64_ofNat_toNat x] at h
  exact h

public theorem bv64_mul8_eq_r (x : BitVec 64) :
    x * (8#64 : BitVec 64) = BitVec.ofNat 64 (8 * x.toNat) := by
  rw [BitVec.mul_comm]
  exact bv64_mul8_eq x

public theorem bv64_mul8_toNat (x : BitVec 64) :
    (x * 8#64).toNat = (8 * x.toNat) % 2 ^ 64 := by
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mul_comm]

public theorem bv64_8mul_toNat (x : BitVec 64) :
    (8#64 * x).toNat = (8 * x.toNat) % 2 ^ 64 := by
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl]

public theorem bv64_mul_ofNat8_toNat (x : BitVec 64) :
    (x * BitVec.ofNat 64 8).toNat = (8 * x.toNat) % 2 ^ 64 :=
  bv64_mul8_toNat x

public theorem bv64_ofNat8_mul_toNat (x : BitVec 64) :
    (BitVec.ofNat 64 8 * x).toNat = (8 * x.toNat) % 2 ^ 64 :=
  bv64_8mul_toNat x

public theorem bv64_shl_ofNat3_toNat (x : BitVec 64) :
    (x <<< BitVec.ofNat 64 3).toNat = (8 * x.toNat) % 2 ^ 64 := by
  rw [show BitVec.ofNat 64 3 = 3#64 from rfl]
  exact LeanQbe.T.FC.bv64_shl3_toNat x

attribute [scoped grind hom]
  bv64_mul8_toNat bv64_8mul_toNat bv64_mul_ofNat8_toNat bv64_ofNat8_mul_toNat
  bv64_shl_ofNat3_toNat

/-- Any live `array64 a xs` in finite `Mem 64` fits in address space (`xs.length ≤ 2 ^ 61`). -/
public theorem array64_length_le_pow61 {a : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m) :
    xs.length ≤ 2 ^ 61 := by
  by_cases hle : xs.length ≤ 2 ^ 61
  · exact hle
  have hlt : 2 ^ 61 < xs.length := by omega
  have hsp1 := array64_focus a xs hlt
  have heqAddr : BitVec.ofNat 64 (8 * 2 ^ 61) = 0#64 := by decide
  rw [heqAddr, BitVec.add_zero] at hsp1
  have hsp0 := array64_focus a (xs.take (2 ^ 61)) (i := 0) (by simp; omega)
  simp only [Nat.mul_zero, BitVec.add_zero, List.take_zero, array64_nil, emp_sep] at hsp0
  rw [hsp1, hsp0] at h
  let Rest := array64 (a + 8) ((xs.take (2 ^ 61)).drop 1) ⋆
    array64 (a + 8) (xs.drop (2 ^ 61 + 1)) ⋆ R
  let v1 := xs[2 ^ 61]
  let v2 := (xs.take (2 ^ 61))[0]'(by simp; omega)
  have h1 : (cell64 a v1 ⋆ (cell64 a v2 ⋆ Rest)) m :=
    sep_cast h (by dsimp only [v1, v2, Rest]; ac_rfl)
  have h2 : (cell64 a v2 ⋆ (cell64 a v1 ⋆ Rest)) m := sep_cast h1 (by ac_rfl)
  have heqv : v1 = v2 := Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))
  have hst := (store_cell64 (v1 + 1#64) h1).2
  have hst' : (cell64 a v2 ⋆ (cell64 a (v1 + 1#64) ⋆ Rest)) (storeMem m i64 a (v1 + 1#64)) :=
    sep_cast hst (by ac_rfl)
  have hne : v1 + 1#64 = v2 :=
    Option.some.inj ((loadVal_cell64 hst).symm.trans (loadVal_cell64 hst'))
  rw [← heqv] at hne
  have hbad := congrArg BitVec.toNat hne
  rw [BitVec.toNat_add] at hbad
  have := v1.isLt
  rw [show (1#64 : BitVec 64).toNat = 1 from rfl] at hbad
  omega

public theorem sep_pick2_3 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m := sep_ac h

public theorem sep_unpick2_3 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C)) m) : (A ⋆ B ⋆ C) m := sep_ac h

public theorem sep_swap23 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C)) m) : (B ⋆ (A ⋆ C)) m := sep_ac h

public theorem sep_pick2_3_r4 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C ⋆ D)) m) : (B ⋆ (A ⋆ C ⋆ D)) m := sep_ac h

public theorem sep_pick3_of3r {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C ⋆ D)) m) : (C ⋆ (A ⋆ B ⋆ D)) m := sep_ac h

public theorem sep_pick3_4 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (C ⋆ (A ⋆ B ⋆ D)) m := sep_ac h

public theorem sep_unpick3_4 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ B ⋆ D)) m) : (A ⋆ B ⋆ C ⋆ D) m := sep_ac h

public theorem sep_pick3_5 {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) : (C ⋆ (A ⋆ B ⋆ D ⋆ E)) m := sep_ac h

public theorem sep_unpick3_5 {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ B ⋆ D ⋆ E)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E) m := sep_ac h

public theorem sep_pick4_5 {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) : (D ⋆ (A ⋆ B ⋆ C ⋆ E)) m := sep_ac h

public theorem sep_unpick4_5 {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ (A ⋆ B ⋆ C ⋆ E)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E) m := sep_ac h

public theorem array64_append (a : BitVec 64) (xs ys : List (BitVec 64)) :
    array64 a (xs ++ ys) =
      (array64 a xs ⋆ array64 (a + BitVec.ofNat 64 (8 * xs.length)) ys) :=
  LeanQbe.T.array64_append a xs ys

public theorem array64_split2 (a : BitVec 64) (xs : List (BitVec 64)) (k : Nat)
    (hk : k ≤ xs.length) :
    array64 a xs =
      (array64 a (xs.take k) ⋆ array64 (a + BitVec.ofNat 64 (8 * k)) (xs.drop k)) := by
  conv => lhs; rw [← List.take_append_drop k xs]
  rw [array64_append, List.length_take_of_le hk]

/-! ## 2. List, `limbsVal`, Carry/Borrow, and Shift Arithmetic Helpers -/

public theorem list_take_set_eq_of_le {α : Type _} (xs : List α) {i k : Nat} (v : α)
    (hki : k ≤ i) : (xs.set i v).take k = xs.take k := by
  induction xs generalizing i k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k' =>
      cases i with
      | zero => omega
      | succ i' =>
        simp only [List.set_cons_succ, List.take_succ_cons]
        congr 1
        exact ih (by omega)

public theorem list_take_succ_set {α : Type _} (xs : List α) {i : Nat} (v : α)
    (hi : i < xs.length) : (xs.set i v).take (i + 1) = xs.take i ++ [v] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.length_cons] at hi
      simp only [List.set_cons_succ, List.take_succ_cons, List.cons_append]
      congr 1
      exact ih (by omega)

public theorem limbsVal_take_set_succ (xs : List (BitVec 64)) {i : Nat} (v : BitVec 64)
    (hi : i < xs.length) :
    limbsVal ((xs.set i v).take (i + 1)) = limbsVal (xs.take i) + 2 ^ (64 * i) * v.toNat := by
  rw [list_take_succ_set xs v hi, limbsVal_snoc, List.length_take_of_le (Nat.le_of_lt hi)]

public theorem limbsVal_take_min_succ (xs : List (BitVec 64)) {n i : Nat} (hn : n ≤ xs.length) :
    limbsVal (xs.take (min (i + 1) n)) =
      limbsVal (xs.take (min i n)) +
        2 ^ (64 * i) * (if h : i < n then xs[i]'(Nat.lt_of_lt_of_le h hn) else 0#64).toNat := by
  by_cases hi : i < n
  · simp only [hi, ↓reduceDIte]
    rw [Nat.min_eq_left (by omega), Nat.min_eq_left (Nat.le_of_lt hi)]
    exact limbsVal_take_succ (Nat.lt_of_lt_of_le hi hn)
  · simp only [hi, ↓reduceDIte, show min (i + 1) n = n by omega, show min i n = n by omega]
    simp

public theorem limbsVal_take_eq_of_lt_pow {xs : List (BitVec 64)} {n k : Nat}
    (hk : k ≤ n) (hn : n ≤ xs.length) (hlt : limbsVal (xs.take n) < 2 ^ (64 * k)) :
    limbsVal (xs.take k) = limbsVal (xs.take n) := by
  have hnk : k + (n - k) = n := by omega
  have hsplit : xs.take n = xs.take k ++ (xs.drop k).take (n - k) := by
    have h := List.take_add (l := xs) (i := k) (j := n - k)
    rwa [hnk] at h
  rw [hsplit, limbsVal_append, List.length_take_of_le (Nat.le_trans hk hn)] at hlt ⊢
  have hzero : limbsVal ((xs.drop k).take (n - k)) = 0 := by
    by_cases hz : limbsVal ((xs.drop k).take (n - k)) = 0
    · exact hz
    · have h1 : 1 ≤ limbsVal ((xs.drop k).take (n - k)) := Nat.pos_of_ne_zero hz
      have h2 : 2 ^ (64 * k) ≤ 2 ^ (64 * k) * limbsVal ((xs.drop k).take (n - k)) :=
        Nat.le_mul_of_pos_right _ h1
      omega
  rw [hzero, Nat.mul_zero, Nat.add_zero]

public theorem limbsVal_take_set_of_lt (xs : List (BitVec 64)) {p M : Nat} (v : BitVec 64)
    (hp : p < M) (hM : M ≤ xs.length) :
    limbsVal ((xs.set p v).take M) + 2 ^ (64 * p) * xs[p].toNat =
      limbsVal (xs.take M) + 2 ^ (64 * p) * v.toNat := by
  induction M generalizing p with
  | zero => omega
  | succ M ih =>
    by_cases hEq : p = M
    · subst hEq
      have hlen : p < xs.length := by omega
      rw [limbsVal_take_set_succ xs v hlen, limbsVal_take_succ hlen]
      ac_rfl
    · have hpM : p < M := by omega
      have hMle : M ≤ xs.length := by omega
      have hMlt : M < xs.length := by omega
      have hMltSet : M < (xs.set p v).length := by simpa using hMlt
      rw [limbsVal_take_succ hMltSet, limbsVal_take_succ hMlt,
          List.getElem_set_ne (by omega)]
      have hih := ih hpM hMle
      omega

public theorem addc_limbs_step {outP aP bP : Nat} {va vb s : BitVec 64} {carry co : Bool} {i : Nat}
    (hInv : outP + (if carry then 1 else 0) * 2 ^ (64 * i) = aP + bP)
    (haddc : co.toNat * 2 ^ 64 + s.toNat = va.toNat + vb.toNat + Bool.toNat carry) :
    (outP + 2 ^ (64 * i) * s.toNat) + (if co then 1 else 0) * 2 ^ (64 * (i + 1)) =
      (aP + 2 ^ (64 * i) * va.toNat) + (bP + 2 ^ (64 * i) * vb.toNat) := by
  have hcNat : Bool.toNat carry = if carry then 1 else 0 := by cases carry <;> rfl
  have hcoNat : co.toNat = if co then 1 else 0 := by cases co <;> rfl
  rw [hcNat, hcoNat] at haddc
  have hmul := congrArg (fun x => 2 ^ (64 * i) * x) haddc
  simp only [Nat.mul_add, ← Nat.mul_assoc] at hmul
  rw [show 2 ^ (64 * i) * (if co then 1 else 0) * 2 ^ 64 =
      (if co then 1 else 0) * 2 ^ (64 * (i + 1)) by
    rw [Nat.mul_add, Nat.pow_add]; ac_rfl] at hmul
  rw [show 2 ^ (64 * i) * (if carry then 1 else 0) =
      (if carry then 1 else 0) * 2 ^ (64 * i) from Nat.mul_comm _ _] at hmul
  omega

public theorem subb_limbs_step {outP bP aP : Nat} {va vb d : BitVec 64} {borrow bo : Bool} {i : Nat}
    (hInv : outP + bP = aP + (if borrow then 1 else 0) * 2 ^ (64 * i))
    (hsubb : d.toNat + vb.toNat + Bool.toNat borrow = va.toNat + bo.toNat * 2 ^ 64) :
    (outP + 2 ^ (64 * i) * d.toNat) + (bP + 2 ^ (64 * i) * vb.toNat) =
      (aP + 2 ^ (64 * i) * va.toNat) + (if bo then 1 else 0) * 2 ^ (64 * (i + 1)) := by
  have hbrNat : Bool.toNat borrow = if borrow then 1 else 0 := by cases borrow <;> rfl
  have hboNat : bo.toNat = if bo then 1 else 0 := by cases bo <;> rfl
  rw [hbrNat, hboNat] at hsubb
  have hmul := congrArg (fun x => 2 ^ (64 * i) * x) hsubb
  simp only [Nat.mul_add, ← Nat.mul_assoc] at hmul
  rw [show 2 ^ (64 * i) * (if bo then 1 else 0) * 2 ^ 64 =
      (if bo then 1 else 0) * 2 ^ (64 * (i + 1)) by
    rw [Nat.mul_add, Nat.pow_add]; ac_rfl] at hmul
  rw [show 2 ^ (64 * i) * (if borrow then 1 else 0) =
      (if borrow then 1 else 0) * 2 ^ (64 * i) from Nat.mul_comm _ _] at hmul
  omega

public theorem bv64_addc_eq (x y : BitVec 64) (cin : Bool) :
    (decide (2 ^ 64 ≤ x.toNat + y.toNat + Bool.toNat cin)).toNat * 2 ^ 64 +
        (x + y + BitVec.ofNat 64 (Bool.toNat cin)).toNat =
      x.toNat + y.toNat + Bool.toNat cin := by
  have heq : x + y + BitVec.ofNat 64 (Bool.toNat cin) =
      BitVec.ofNat 64 (x.toNat + y.toNat + if cin = true then 1 else 0) := by
    apply BitVec.eq_of_toNat_eq
    have hc : (if cin = true then 1 else 0) = Bool.toNat cin := by cases cin <;> rfl
    rw [hc, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hx := x.isLt; have hy := y.isLt
    have hci : Bool.toNat cin < 2 ^ 64 := bool_toNat_lt_pow64 cin
    omega
  rw [heq]
  have hc : (if cin = true then 1 else 0) = Bool.toNat cin := by cases cin <;> rfl
  have hnat := addc64_nat x y cin
  dsimp only at hnat
  have hco : (decide (2 ^ 64 ≤ x.toNat + y.toNat + Bool.toNat cin)).toNat * 2 ^ 64 =
      if decide (2 ^ 64 ≤ x.toNat + y.toNat + if cin = true then 1 else 0) =
        true then 2 ^ 64 else 0 := by
    by_cases h : 2 ^ 64 ≤ x.toNat + y.toNat + Bool.toNat cin <;> simp [hc, h]
  rw [hco, ← hc, Nat.add_comm]
  exact hnat

public theorem bv64_subb_eq (x y : BitVec 64) (bin : Bool) :
    (x - y - BitVec.ofNat 64 (Bool.toNat bin)).toNat + y.toNat + Bool.toNat bin =
      x.toNat + (decide (x.toNat < y.toNat + Bool.toNat bin)).toNat * 2 ^ 64 := by
  have heq : x - y - BitVec.ofNat 64 (Bool.toNat bin) =
      BitVec.ofNat 64 (2 ^ 64 + x.toNat - y.toNat - if bin = true then 1 else 0) := by
    apply BitVec.eq_of_toNat_eq
    have hx := x.isLt; have hy := y.isLt
    cases bin <;> simp [BitVec.toNat_sub, BitVec.toNat_ofNat] <;> omega
  rw [heq]
  have hb : (if bin = true then 1 else 0) = Bool.toNat bin := by cases bin <;> rfl
  have hnat := subb64_nat x y bin
  dsimp only at hnat
  have hbo : (decide (x.toNat < y.toNat + Bool.toNat bin)).toNat * 2 ^ 64 =
      if decide (x.toNat < y.toNat + if bin = true then 1 else 0) = true then 2 ^ 64 else 0 := by
    by_cases h : x.toNat < y.toNat + Bool.toNat bin <;> simp [hb, h]
  rw [hbo, ← hb]
  exact hnat

public theorem limbsVal_take_testBit (xs : List (BitVec 64)) {n : Nat} (hn : n ≤ xs.length)
    (k : Nat) :
    (limbsVal (xs.take n)).testBit k =
      if h : k / 64 <
        n then (xs[k / 64]'(Nat.lt_of_lt_of_le h hn)).toNat.testBit (k % 64) else false := by
  rw [limbsVal_testBit]
  have hlen : (xs.take n).length = n := List.length_take_of_le hn
  by_cases hk : k / 64 < n
  · have hlt : k / 64 < (xs.take n).length := by omega
    simp only [hlt, ↓reduceDIte, hk, List.getElem_take]
  · have hge : ¬ k / 64 < (xs.take n).length := by omega
    simp only [hge, ↓reduceDIte, hk]

public theorem nat_testBit_mul_pow2_add (k : Nat) :
    ∀ (q v i : Nat), v < 2 ^ k →
      (2 ^ k * q + v).testBit i = if i < k then v.testBit i else q.testBit (i - k) := by
  induction k with
  | zero =>
    intro q v i hv
    have hv0 : v = 0 := by omega
    subst hv0
    simp
  | succ k ih =>
    intro q v i hv
    have hdiv : (2 ^ (k + 1) * q + v) / 2 = 2 ^ k * q + v / 2 := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
      omega
    have hmod : (2 ^ (k + 1) * q + v) % 2 = v % 2 := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
      omega
    cases i with
    | zero =>
      simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.testBit_zero, hmod]
    | succ i =>
      rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, ih q (v / 2) i (by omega)]
      by_cases hik : i < k
      · have h1 : i + 1 < k + 1 := by omega
        simp only [hik, h1, ↓reduceIte]
      · have h1 : ¬ i + 1 < k + 1 := by omega
        have hsub : i + 1 - (k + 1) = i - k := by omega
        simp only [hik, h1, ↓reduceIte, hsub]

public theorem nat_testBit_false_of_lt {v i : Nat} (hv : v < 2 ^ i) : v.testBit i = false := by
  have h0 : v >>> i = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hv
  rw [← Nat.zero_add i, Nat.add_comm 0 i, ← Nat.testBit_shiftRight, h0, Nat.zero_testBit]

public theorem nat_or_eq_add_of_pow_dvd {k q v : Nat} (hv : v < 2 ^ k) :
    (2 ^ k * q) ||| v = 2 ^ k * q + v := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, nat_testBit_mul_pow2_add k q v i hv]
  have h1 := nat_testBit_mul_pow2_add k q 0 i (Nat.two_pow_pos k)
  rw [Nat.add_zero] at h1
  rw [h1]
  by_cases hi : i < k
  · simp [hi, Nat.zero_testBit]
  · simp only [hi, ↓reduceIte]
    have hvbit : v.testBit i = false :=
      nat_testBit_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hvbit]

public theorem shl_step_nat (ld b carry : BitVec 64) (hbLt : b.toNat < 64)
    (hcarry : carry.toNat < 2 ^ b.toNat) :
    ((ld <<< b) ||| carry).toNat + 2 ^ 64 * (ld >>> (64#64 - b)).toNat =
        ld.toNat * 2 ^ b.toNat + carry.toNat ∧
      (ld >>> (64#64 - b)).toNat < 2 ^ b.toNat := by
  have hsubNat : (64#64 - b).toNat = 64 - b.toNat := by
    rw [BitVec.toNat_sub_of_le]
    · rfl
    · change b.toNat ≤ 64; omega
  have hinvNat : (ld >>> (64#64 - b)).toNat = ld.toNat / 2 ^ (64 - b.toNat) := by
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, hsubNat, Nat.shiftRight_eq_div_pow]
  have hpow64 : 2 ^ 64 = 2 ^ b.toNat * 2 ^ (64 - b.toNat) := by
    rw [← Nat.pow_add, show b.toNat + (64 - b.toNat) = 64 by omega]
  have hcarryBound : (ld >>> (64#64 - b)).toNat < 2 ^ b.toNat := by
    rw [hinvNat]
    apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_comm, ← hpow64]
    exact ld.isLt
  have hshlNat : (ld <<< b).toNat = 2 ^ b.toNat * (ld.toNat % 2 ^ (64 - b.toNat)) := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        Nat.mul_comm ld.toNat (2 ^ b.toNat), hpow64, Nat.mul_mod_mul_left]
  have horNat : ((ld <<< b) ||| carry).toNat = (ld <<< b).toNat + carry.toNat := by
    rw [BitVec.toNat_or, hshlNat]
    exact nat_or_eq_add_of_pow_dvd hcarry
  refine ⟨?_, hcarryBound⟩
  rw [horNat, hshlNat, hinvNat]
  calc
    2 ^ b.toNat * (ld.toNat % 2 ^ (64 - b.toNat)) + carry.toNat +
        2 ^ 64 * (ld.toNat / 2 ^ (64 - b.toNat))
      = 2 ^ b.toNat * (ld.toNat % 2 ^ (64 - b.toNat) +
          2 ^ (64 - b.toNat) * (ld.toNat / 2 ^ (64 - b.toNat))) + carry.toNat := by
        rw [hpow64, Nat.mul_add]; ac_rfl
    _ = 2 ^ b.toNat * ld.toNat + carry.toNat := by
        rw [Nat.mod_add_div]
    _ = ld.toNat * 2 ^ b.toNat + carry.toNat := by
        rw [Nat.mul_comm]

/-! ## 3. `Γ`-Parametric Loop & Callee WP Combinators -/

public theorem wp_join_tup {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (body : Tup Val ts → Expr Val Cont rs) (entry : Tup Cont [ts] → Expr Val Cont rs)
    (P : Tup Val ts → Mem 64 → Prop)
    (hbody : ∀ (xs : Tup Val ts) (m : Mem 64), P xs m → wp Γ Q X (body xs) m)
    (hentry : ∀ (Js : Tup Cont [ts]), (∀ (xs : Tup Val ts) (m : Mem 64), P xs m → Js.fst xs m) →
      wp Γ Q X (entry Js) m) :
    wp Γ Q X (Expr.group (fun _ => Blocks.cons body Blocks.nil) entry) m :=
  wp_join body (fun J => entry (J, ())) P hbody (fun J h => hentry (J, ()) h)

public theorem wp_cursor_up_loop {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [[i64]] → Blocks Val Cont rs [[i64]]}
    {entry : Tup Cont [[i64]] → Expr Val Cont rs}
    (lo hi : Nat) (hhi : hi < 2 ^ 64) {α : Type _} (Inv : Nat → α → Mem 64 → Prop)
    (hentry : ∀ J : Cont [i64],
      (∀ a m', lo ≤ hi → Inv lo a m' → J (BitVec.ofNat 64 lo, ()) m') →
      wp Γ Q X (entry (J, ())) m)
    (hstep : ∀ (J : Cont [i64]) i a mL, i ≤ hi → i < 2 ^ 64 →
      (BitVec.ofNat 64 i).toNat = i → Inv i a mL →
      (∀ a' m', i + 1 ≤ hi → Inv (i + 1) a' m' → J (BitVec.ofNat 64 i + 1, ()) m') →
      wp Γ Q X ((bodies (J, ())).get Member.here (BitVec.ofNat 64 i, ())) mL) :
    wp Γ Q X (Expr.group (fun Js => bodies Js) entry) m := by
  refine wp_loop_inv
    (fun (xs : Tup Val [i64]) mL =>
      ∃ (i : Nat) (a : α), i ≤ hi ∧ xs.1 = BitVec.ofNat 64 i ∧ Inv i a mL)
    (fun (xs : Tup Val [i64]) _ => hi - xs.1.toNat)
    (fun J hJ => hentry J fun a m' hle hinv =>
      hJ (BitVec.ofNat 64 lo, ()) m' ⟨lo, a, hle, rfl, hinv⟩)
    ?_
  intro J ⟨iBv, ⟨⟩⟩ mL ⟨i, a, hiLe, hiEq, hinv⟩ hRec
  dsimp only at hiEq; subst hiEq
  have hiLt64 : i < 2 ^ 64 := Nat.lt_of_le_of_lt hiLe hhi
  have hiToNat : (BitVec.ofNat 64 i).toNat = i := ArrayCursorInv.toNat_ofNat_lt hiLt64
  refine hstep J i a mL hiLe hiLt64 hiToNat hinv fun a' m' hi1 hinv' => ?_
  rw [ArrayCursorInv.ofNat_add_one]
  refine hRec (BitVec.ofNat 64 (i + 1), ()) m' ?_ ⟨i + 1, a', hi1, rfl, hinv'⟩
  show hi - (BitVec.ofNat 64 (i + 1)).toNat < hi - (BitVec.ofNat 64 i).toNat
  rw [hiToNat, ArrayCursorInv.toNat_ofNat_lt (by omega)]; omega

public theorem wp_pair_up_loop {Γ : Env} {rs : List Ty} {t0 : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64}
    {bodies : Tup Cont [[t0, i64]] → Blocks Val Cont rs [[t0, i64]]}
    {entry : Tup Cont [[t0, i64]] → Expr Val Cont rs}
    (lo hi : Nat) (hhi : hi < 2 ^ 64) {α : Type _} (Inv : Nat → Val t0 → α → Mem 64 → Prop)
    (hentry : ∀ J : Cont [t0, i64],
      (∀ v a m', lo ≤ hi → Inv lo v a m' → J (v, BitVec.ofNat 64 lo, ()) m') →
      wp Γ Q X (entry (J, ())) m)
    (hstep : ∀ (J : Cont [t0, i64]) i v a mL, i ≤ hi → i < 2 ^ 64 →
      (BitVec.ofNat 64 i).toNat = i → Inv i v a mL →
      (∀ v' a' m', i + 1 ≤ hi → Inv (i + 1) v' a' m' →
        J (v', BitVec.ofNat 64 i + 1, ()) m') →
      wp Γ Q X ((bodies (J, ())).get Member.here (v, BitVec.ofNat 64 i, ())) mL) :
    wp Γ Q X (Expr.group (fun Js => bodies Js) entry) m := by
  refine wp_loop_inv
    (fun (xs : Tup Val [t0, i64]) mL =>
      ∃ (i : Nat) (v : Val t0) (a : α),
        i ≤ hi ∧ xs.1 = v ∧ xs.2.1 = BitVec.ofNat 64 i ∧ Inv i v a mL)
    (fun (xs : Tup Val [t0, i64]) _ => hi - xs.2.1.toNat)
    (fun J hJ => hentry J fun v a m' hle hinv =>
      hJ (v, BitVec.ofNat 64 lo, ()) m' ⟨lo, v, a, hle, rfl, rfl, hinv⟩)
    ?_
  intro J ⟨v, iBv, ⟨⟩⟩ mL ⟨i, v', a, hiLe, hvEq, hiEq, hinv⟩ hRec
  dsimp only at hvEq hiEq; subst hvEq; subst hiEq
  have hiLt64 : i < 2 ^ 64 := Nat.lt_of_le_of_lt hiLe hhi
  have hiToNat : (BitVec.ofNat 64 i).toNat = i := ArrayCursorInv.toNat_ofNat_lt hiLt64
  refine hstep J i v a mL hiLe hiLt64 hiToNat hinv fun v' a' m' hi1 hinv' => ?_
  rw [ArrayCursorInv.ofNat_add_one]
  refine hRec (v', BitVec.ofNat 64 (i + 1), ()) m' ?_ ⟨i + 1, v', a', hi1, rfl, rfl, hinv'⟩
  show hi - (BitVec.ofNat 64 (i + 1)).toNat < hi - (BitVec.ofNat 64 i).toNat
  rw [hiToNat, ArrayCursorInv.toNat_ofNat_lt (by omega)]; omega

public theorem wp_cursor_down_loop {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64}
    {bodies : Tup Cont [[i64]] → Blocks Val Cont rs [[i64]]}
    {entry : Tup Cont [[i64]] → Expr Val Cont rs}
    (hi : Nat) (hhi : hi < 2 ^ 64) {α : Type _} (Inv : Nat → α → Mem 64 → Prop)
    (hentry : ∀ J : Cont [i64],
      (∀ a m', Inv hi a m' → J (BitVec.ofNat 64 hi, ()) m') →
      wp Γ Q X (entry (J, ())) m)
    (hstep : ∀ (J : Cont [i64]) i a mL, i ≤ hi → i < 2 ^ 64 →
      (BitVec.ofNat 64 i).toNat = i → Inv i a mL →
      (∀ i' a' m', i = i' + 1 → Inv i' a' m' → J (BitVec.ofNat 64 i - 1, ()) m') →
      wp Γ Q X ((bodies (J, ())).get Member.here (BitVec.ofNat 64 i, ())) mL) :
    wp Γ Q X (Expr.group (fun Js => bodies Js) entry) m := by
  refine wp_loop_inv
    (fun (xs : Tup Val [i64]) mL =>
      ∃ (i : Nat) (a : α), i ≤ hi ∧ xs.1 = BitVec.ofNat 64 i ∧ Inv i a mL)
    (fun (xs : Tup Val [i64]) _ => xs.1.toNat)
    (fun J hJ => hentry J fun a m' hinv =>
      hJ (BitVec.ofNat 64 hi, ()) m' ⟨hi, a, le_refl _, rfl, hinv⟩)
    ?_
  intro J ⟨iBv, ⟨⟩⟩ mL ⟨i, a, hiLe, hiEq, hinv⟩ hRec
  dsimp only at hiEq; subst hiEq
  have hiLt64 : i < 2 ^ 64 := Nat.lt_of_le_of_lt hiLe hhi
  have hiToNat : (BitVec.ofNat 64 i).toNat = i := ArrayCursorInv.toNat_ofNat_lt hiLt64
  refine hstep J i a mL hiLe hiLt64 hiToNat hinv fun i' a' m' hpred hinv' => ?_
  subst hpred
  have hsub : BitVec.ofNat 64 (i' + 1) - (1 : BitVec 64) = BitVec.ofNat 64 i' := by
    apply BitVec.eq_of_toNat_eq; c0_bv_omega
  rw [hsub]
  refine hRec (BitVec.ofNat 64 i', ()) m' ?_ ⟨i', a', by omega, rfl, hinv'⟩
  show (BitVec.ofNat 64 i').toNat < (BitVec.ofNat 64 (i' + 1)).toNat
  rw [hiToNat, ArrayCursorInv.toNat_ofNat_lt (by omega)]; omega

public theorem wp_pair_down_loop {Γ : Env} {rs : List Ty} {t0 : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64}
    {bodies : Tup Cont [[t0, i64]] → Blocks Val Cont rs [[t0, i64]]}
    {entry : Tup Cont [[t0, i64]] → Expr Val Cont rs}
    (hi : Nat) (hhi : hi < 2 ^ 64) {α : Type _} (Inv : Nat → Val t0 → α → Mem 64 → Prop)
    (hentry : ∀ J : Cont [t0, i64],
      (∀ v a m', Inv hi v a m' → J (v, BitVec.ofNat 64 hi, ()) m') →
      wp Γ Q X (entry (J, ())) m)
    (hstep : ∀ (J : Cont [t0, i64]) i v a mL, i ≤ hi → i < 2 ^ 64 →
      (BitVec.ofNat 64 i).toNat = i → Inv i v a mL →
      (∀ i' v' a' m', i = i' + 1 → Inv i' v' a' m' → J (v', BitVec.ofNat 64 i - 1, ()) m') →
      wp Γ Q X ((bodies (J, ())).get Member.here (v, BitVec.ofNat 64 i, ())) mL) :
    wp Γ Q X (Expr.group (fun Js => bodies Js) entry) m := by
  refine wp_loop_inv
    (fun (xs : Tup Val [t0, i64]) mL =>
      ∃ (i : Nat) (v : Val t0) (a : α),
        i ≤ hi ∧ xs.1 = v ∧ xs.2.1 = BitVec.ofNat 64 i ∧ Inv i v a mL)
    (fun (xs : Tup Val [t0, i64]) _ => xs.2.1.toNat)
    (fun J hJ => hentry J fun v a m' hinv =>
      hJ (v, BitVec.ofNat 64 hi, ()) m' ⟨hi, v, a, le_refl _, rfl, rfl, hinv⟩)
    ?_
  intro J ⟨v, iBv, ⟨⟩⟩ mL ⟨i, v', a, hiLe, hvEq, hiEq, hinv⟩ hRec
  dsimp only at hvEq hiEq; subst hvEq; subst hiEq
  have hiLt64 : i < 2 ^ 64 := Nat.lt_of_le_of_lt hiLe hhi
  have hiToNat : (BitVec.ofNat 64 i).toNat = i := ArrayCursorInv.toNat_ofNat_lt hiLt64
  refine hstep J i v a mL hiLe hiLt64 hiToNat hinv fun i' v' a' m' hpred hinv' => ?_
  subst hpred
  have hsub : BitVec.ofNat 64 (i' + 1) - (1 : BitVec 64) = BitVec.ofNat 64 i' := by
    apply BitVec.eq_of_toNat_eq; c0_bv_omega
  rw [hsub]
  refine hRec (v', BitVec.ofNat 64 i', ()) m' ?_ ⟨i', v', a', by omega, rfl, rfl, hinv'⟩
  show (BitVec.ofNat 64 i').toNat < (BitVec.ofNat 64 (i' + 1)).toNat
  rw [hiToNat, ArrayCursorInv.toNat_ofNat_lt (by omega)]; omega

public theorem bn_trim_tail_wp {Γ : Env} (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    {Q : Post [i64]} {X : XPost}
    {out : BitVec 64} {nMax : Nat} (hnMax64 : nMax < 2 ^ 64)
    {outXs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hnLe : nMax ≤ outXs.length) (hm : (array64 out outXs ⋆ R) m)
    {targetVal : Nat} (hVal : limbsVal (outXs.take nMax) = targetVal)
    (hQ : limbLenNat targetVal ≤ outXs.length →
      limbsVal (outXs.take (limbLenNat targetVal)) = targetVal →
      Q (BitVec.ofNat 64 (limbLenNat targetVal), ()) m) :
    wp Γ Q X
      (Expr.call (V := Val) (L := Cont) (rs := [i64]) (as := [i64, i64]) (bs := [i64]) "bn_trim"
        (Arg.var out, Arg.var (BitVec.ofNat 64 nMax), ())
        fun p => Expr.ret (Arg.var p.fst, ()))
      m := by
  apply wp_call_of_spec
  apply hTrim
  dsimp only [bnTrimSpec, vals, Tup.map, Arg.val]
  refine ⟨outXs, R, ?_, hm, ?_⟩
  · rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnMax64]
  · change wp Γ Q X (Expr.ret (Arg.var (BitVec.ofNat 64 (trimLenLoop outXs
      (BitVec.ofNat 64 nMax).toNat)), ())) m
    rw [wp_ret]
    dsimp only [vals, Tup.map, Arg.val]
    have hnToNat : (BitVec.ofNat 64 nMax).toNat = nMax := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnMax64]
    have hTrimEq : trimLenLoop outXs (BitVec.ofNat 64 nMax).toNat = limbLenNat targetVal := by
      rw [hnToNat, ← hVal, limbLenNat_trimLenLoop hnLe]
    have hLenLe : limbLenNat targetVal ≤ outXs.length := by
      rw [← hTrimEq, hnToNat]
      exact Nat.le_trans (trimLenLoop_le outXs nMax) hnLe
    have hTakeEq : limbsVal (outXs.take (limbLenNat targetVal)) = targetVal := by
      rw [← hVal, limbLenNat_trimLenLoop hnLe, limbsVal_trimLenLoop outXs nMax hnLe]
    rw [hTrimEq]
    exact hQ hLenLe hTakeEq

public theorem bn_zero_call_wp {Γ : Env} (hZero : Γ.Has "bn_zero" bnZeroSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {dst n : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hn : n.toNat ≤ xs.length) (hm : (array64 dst xs ⋆ R) m)
    (hk : ∀ m', (array64 dst (List.replicate n.toNat 0#64 ++ xs.drop n.toNat) ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "bn_zero" (Arg.var dst, Arg.var n, ()) k)
      m := by
  apply wp_call_of_spec
  apply hZero
  exact ⟨xs, R, hn, hm, fun m' hm' => hk m' hm'⟩

public theorem bn_copy_call_wp {Γ : Env} (hCopy : Γ.Has "bn_copy" bnCopySpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {dst src n : BitVec 64} {dstXs srcXs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hdst : n.toNat ≤ dstXs.length) (hsrc : n.toNat ≤ srcXs.length)
    (hm : (array64 dst dstXs ⋆ array64 src srcXs ⋆ R) m)
    (hk : ∀ m', (array64 dst (srcXs.take n.toNat ++ dstXs.drop n.toNat) ⋆ array64 src srcXs ⋆
      R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
      (Arg.var dst, Arg.var src, Arg.var n, ()) k) m := by
  apply wp_call_of_spec
  apply hCopy
  exact ⟨dstXs, srcXs, R, hdst, hsrc, hm, fun m' hm' => hk m' hm'⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
