/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsCommon
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# Mode 1 Signed-BigNum Primitive WP Proofs (`GrindCheckers.Cutsat.ProofsBnPrim`)

Complete FrameCalc WP soundness proofs (`<= std3`, zero `sorry`, `set_option framecalc.check true`)
for all `6` signed-magnitude BigNum helper functions in `ProgramBn`:
- `sbn_read_wp`
- `sbn_from_i64_wp`
- `sbn_add_signed_wp`
- `sbn_mul_acc_wp`
- `sbn_finish_wp`
- `sbn_finish_mod_wp`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC

/-! ## 1. Shared Signed-BigNum Slot & Accumulator Lemmas -/

public theorem sbnSlot_split2 (p : BitVec 64) (xs : List (BitVec 64)) (h2 : 2 ≤ xs.length) :
    array64 p xs = (array64 p (xs.take 2) ⋆ array64 (p + 16#64) (xs.drop 2)) :=
  array64_split_at p xs 2 h2

public theorem sbnSlot_join2 (p : BitVec 64) (h0 h1 : BitVec 64) (body : List (BitVec 64)) :
    (array64 p [h0, h1] ⋆ array64 (p + 16#64) body) = array64 p (h0 :: h1 :: body) :=
  (array64_append p [h0, h1] body).symm

public theorem decodeSbnAt_cons2 (h0 h1 : BitVec 64) (body : List (BitVec 64)) :
    decodeSbnAt (h0 :: h1 :: body) 0 =
      if h0.toNat = 0 then Int.ofNat (limbsVal (body.take h1.toNat))
      else -Int.ofNat (limbsVal (body.take h1.toNat)) := by
  dsimp only [decodeSbnAt]; rfl

public theorem decodeSbnAt_eq_of_wf (xs : List (BitVec 64)) (maxLimbs : Nat)
    (hwf : sbnSlotWf xs 0 maxLimbs) :
    let neg := (xs.getD 0 0#64).toNat
    let len := (xs.getD 1 0#64).toNat
    (neg = 0 ∨ neg = 1) ∧ len ≤ maxLimbs ∧ 2 + maxLimbs ≤ xs.length ∧
    (len = 0 → neg = 0) ∧
    (0 < len → xs.getD (2 + len - 1) 0#64 ≠ 0#64) ∧
    decodeSbnAt xs 0 =
      if neg = 0 then Int.ofNat (limbsVal ((xs.drop 2).take len))
      else -Int.ofNat (limbsVal ((xs.drop 2).take len)) := by
  rcases hwf with ⟨hblen, hneg, hlen, hzero, hnz⟩
  exact ⟨hneg, hlen, hblen, hzero, hnz, rfl⟩

private theorem bv64_1_ne_0 : (1#64 : BitVec 64) ≠ 0#64 := by decide
private theorem ite_true_of {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := ite_eq_left_of_eq_true a b (eq_true h)
private theorem ite_false_of {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := ite_eq_right_of_eq_false a b (eq_false h)
private theorem lt64_of_le132 {n : Nat} (h : n ≤ 132) : n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h (by decide)
private theorem lt64_of_lt59 {n : Nat} (h : n < 2 ^ 59) : n < 2 ^ 64 := Nat.lt_trans h (by decide)
private theorem lt64_of_le64 {n : Nat} (h : n ≤ 64) : n < 2 ^ 64 := Nat.lt_of_le_of_lt h (by decide)
private theorem lt59_of_le64 {n : Nat} (h : n ≤ 64) : n < 2 ^ 59 := Nat.lt_of_le_of_lt h (by decide)

private theorem list_take1_drop2_set012 {α : Type _} (xs : List α) (a b c : α)
    (h : 3 ≤ xs.length) : ((((xs.set 0 a).set 1 b).set 2 c).drop 2).take 1 = [c] := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
  · exact absurd h (Nat.not_le_of_lt (Nat.zero_lt_succ 2))
  · exact absurd h (Nat.not_le_of_lt (Nat.succ_lt_succ Nat.zero_lt_two))
  · exact absurd h (Nat.not_le_of_lt (Nat.lt_succ_self 2))
  · rfl

private theorem list_take2_set01 {α : Type _} (xs : List α) (a b : α) (h : 2 ≤ xs.length) :
    ((xs.take 2).set 0 a).set 1 b = [a, b] := by
  rcases xs with _ | ⟨_, _ | ⟨_, _⟩⟩
  · exact absurd h (Nat.not_le_of_lt Nat.zero_lt_two)
  · exact absurd h (Nat.not_le_of_lt (Nat.lt_succ_self 1))
  · rfl

private theorem nat_2_add_sub1 {n : Nat} (h : 0 < n) : 2 + n - 1 = n - 1 + 2 := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h) with ⟨k, rfl⟩
  rw [Nat.add_succ, Nat.succ_sub_one, Nat.succ_sub_one, Nat.add_comm]

private theorem nat_2_add_sub1' {n : Nat} (h : 0 < n) : 2 + (n - 1) = 2 + n - 1 := by
  rw [nat_2_add_sub1 h, Nat.add_comm]

private theorem sbn_cap_le130 {ml c : Nat} (hml : ml ≤ 64) (hc : c = 2 * ml + 2) : c ≤ 130 :=
  hc.symm ▸ Nat.add_le_add_right (Nat.mul_le_mul_left 2 hml) 2

private theorem acc_idx0_lt {xs : List (BitVec 64)} {c : Nat} (h : 2 * (c + 1) ≤ xs.length) :
    0 < xs.length :=
  Nat.lt_of_lt_of_le (Nat.mul_pos Nat.zero_lt_two (Nat.succ_pos c)) h

private theorem acc_idxc1_lt {xs : List (BitVec 64)} {c : Nat} (h : 2 * (c + 1) ≤ xs.length) :
    c + 1 < xs.length :=
  Nat.lt_of_lt_of_le (Nat.two_mul (c + 1) ▸ Nat.lt_add_of_pos_right (Nat.succ_pos c)) h

private theorem acc_idx0_lt0 {xs : List (BitVec 64)} {c : Nat} (h : 0 + 2 * (c + 1) ≤ xs.length) :
    0 < xs.length := acc_idx0_lt (Nat.zero_add (2 * (c + 1)) ▸ h)

private theorem acc_idxc1_lt0 {xs : List (BitVec 64)} {c : Nat} (h : 0 + 2 * (c + 1) ≤ xs.length) :
    c + 1 < xs.length := acc_idxc1_lt (Nat.zero_add (2 * (c + 1)) ▸ h)

private theorem acc_body_lens {xs : List (BitVec 64)} {c : Nat} (h : 2 * (c + 1) ≤ xs.length) :
    ((xs.drop 1).take c).length = c ∧ ((xs.drop (c + 2)).take c).length = c := by
  have h1 : c ≤ xs.length - 1 := by
    have : 1 + c ≤ 2 * (c + 1) := by
      rw [Nat.two_mul, Nat.add_comm 1 c]; exact Nat.le_add_right (c + 1) (c + 1)
    exact Nat.le_sub_of_add_le' (Nat.le_trans this h)
  have h2 : c ≤ xs.length - (c + 2) := by
    have : c + 2 + c = 2 * (c + 1) := by
      rw [Nat.two_mul, show c + 2 = c + 1 + 1 from rfl, Nat.add_assoc, Nat.add_comm 1 c]
    exact Nat.le_sub_of_add_le' (this.symm ▸ h)
  exact ⟨List.length_take_of_le (List.length_drop .. ▸ h1),
    List.length_take_of_le (List.length_drop .. ▸ h2)⟩

private theorem acc_addr_n2 (acc cap : BitVec 64) (hcap : cap.toNat ≤ 130) :
    acc + (cap + 1) * 8 + (1 : BitVec 64) * 8 = acc + BitVec.ofNat 64 (8 * (cap.toNat + 2)) := by
  have hc1 : (cap + 1).toNat = cap.toNat + 1 :=
    bv64_add1_toNat cap (lt64_of_le132 (Nat.le_trans (Nat.add_le_add_right hcap 1) (by decide)))
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, hc1, show (8 : BitVec 64).toNat = 8 from rfl,
    show ((1 : BitVec 64) * 8).toNat = 8 from rfl, BitVec.toNat_ofNat]
  have h1 : (cap.toNat + 1) * 8 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 (Nat.add_le_add_right hcap 1)) (by decide)
  rw [Nat.mod_eq_of_lt h1, Nat.mul_comm _ 8, Nat.mul_add, Nat.mul_add]

private theorem int_ofNat_sub_eq {a b : Nat} (h : b ≤ a) :
    Int.ofNat (a - b) = Int.ofNat a - Int.ofNat b := by
  simp only [Int.ofNat_eq_natCast]; exact Int.ofNat_sub h

private theorem int_neg_ofNat_sub_eq {a b : Nat} (h : b ≤ a) :
    -Int.ofNat (a - b) = Int.ofNat b - Int.ofNat a := by
  rw [int_ofNat_sub_eq h, Int.neg_sub]

private theorem limb_last_nz {xs : List (BitVec 64)} {n : Nat}
    (hle : n ≤ xs.length) (hpos : 0 < n) (hlen : limbLenNat (limbsVal (xs.take n)) = n) :
    xs[n - 1]! ≠ 0#64 := by
  have htl := limbLenNat_trimLenLoop (xs := xs) (n := n) hle
  rw [hlen] at htl
  have hnz := trimLenLoop_nonzero xs n (by rw [← htl]; exact hpos)
  rwa [← htl] at hnz

private theorem limbLenNat_trimmed_of_wf {xs : List (BitVec 64)} {maxLimbs : Nat}
    (hwf : sbnSlotWf xs 0 maxLimbs) :
    let n := xs.getD 1 0#64
    limbLenNat (limbsVal ((xs.drop 2).take n.toNat)) = n.toNat := by
  rcases hwf with ⟨hblen, _, hlen, _, hnz⟩
  rw [Nat.zero_add] at hblen hlen hnz; dsimp only
  by_cases h0 : (xs.getD 1 0#64).toNat = 0
  · rw [h0]; rfl
  · have hpos : 0 < (xs.getD 1 0#64).toNat := Nat.pos_of_ne_zero h0
    have hlt : (xs.getD 1 0#64).toNat ≤ (xs.drop 2).length :=
      List.length_drop .. ▸ Nat.le_trans hlen (Nat.le_sub_of_add_le' hblen)
    have hne : (xs.drop 2).take (xs.getD 1 0#64).toNat ≠ [] := fun he => by
      have hlen' := congrArg List.length he
      rw [List.length_take_of_le hlt, List.length_nil] at hlen'; exact h0 hlen'
    have hlast : ((xs.drop 2).take (xs.getD 1 0#64).toNat).getLast! ≠ 0#64 := by
      rw [list_getLast!_eq_getLast _ hne, List.getLast_eq_getElem hne]
      simp only [List.length_take_of_le hlt, List.getElem_take, List.getElem_drop]
      have hnz' := hnz hpos
      have hltB : 2 + ((xs.getD 1 0#64).toNat - 1) < xs.length :=
        Nat.lt_of_lt_of_le
          (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.sub_lt hpos Nat.zero_lt_one) hlen) 2) hblen
      have hltA : 2 + (xs.getD 1 0#64).toNat - 1 < xs.length := nat_2_add_sub1' hpos ▸ hltB
      rw [getD0_eq_getElem xs _ hltA] at hnz'
      rw [← getElem!_pos xs (2 + ((xs.getD 1 0#64).toNat - 1)) hltB, nat_2_add_sub1' hpos,
        getElem!_pos xs (2 + (xs.getD 1 0#64).toNat - 1) hltA]
      exact hnz'
    have htm := limbLenNat_eq_length_of_trimmed hne hlast
    rwa [List.length_take_of_le hlt] at htm

public theorem limbLenNat_le_of_lt_pow_lia {n k : Nat} (h : n < 2 ^ (64 * k)) :
    limbLenNat n ≤ k := by
  by_cases h0 : n = 0
  · subst h0; exact Nat.zero_le k
  · unfold limbLenNat; simp only [h0, ↓reduceIte]
    have hlog : n.log2 < 64 * k := (Nat.log2_lt h0).mpr h
    exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (by decide : 0 < 64)).mpr
      (Nat.mul_comm 64 k ▸ hlog))

public theorem sbnSlotWf_of_trimmed_copy (h0 : BitVec 64) (src dst : List (BitVec 64))
    (maxLimbs len : Nat)
    (hmax : maxLimbs ≤ 64) (hlen : len ≤ maxLimbs) (hsrc : len ≤ src.length)
    (hdst : maxLimbs ≤ dst.length)
    (h01 : h0 = 0#64 ∨ h0 = 1#64)
    (h0z : len = 0 → h0 = 0#64)
    (hval : limbLenNat (limbsVal (src.take len)) = len) :
    sbnSlotWf (h0 :: BitVec.ofNat 64 len :: (src.take len ++ dst.drop len)) 0 maxLimbs ∧
    decodeSbnAt (h0 :: BitVec.ofNat 64 len :: (src.take len ++ dst.drop len)) 0 =
      if h0 = 0#64 then Int.ofNat (limbsVal (src.take len))
      else -Int.ofNat (limbsVal (src.take len)) := by
  have hlenNat : (BitVec.ofNat 64 len).toNat = len :=
    Common.toNat_ofNat_lt64 (lt64_of_le64 (Nat.le_trans hlen hmax))
  have htake : (src.take len ++ dst.drop len).take len = src.take len := by
    rw [List.take_append_of_le_length (by rw [List.length_take_of_le hsrc]; exact Nat.le_refl _),
      List.take_take, Nat.min_self]
  have hbodyLen : (src.take len ++ dst.drop len).length = dst.length := by
    rw [List.length_append, List.length_take_of_le hsrc, List.length_drop,
      Nat.add_sub_of_le (Nat.le_trans hlen hdst)]
  constructor
  · refine ⟨by rw [Nat.zero_add, List.length_cons, List.length_cons, hbodyLen, Nat.add_comm 2]
               exact Nat.add_le_add_right hdst 2, ?_, ?_, ?_, ?_⟩
    · rcases h01 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · change (BitVec.ofNat 64 len).toNat ≤ maxLimbs; rwa [hlenNat]
    · intro hz; change (BitVec.ofNat 64 len).toNat = 0 at hz; rw [hlenNat] at hz
      change h0.toNat = 0; rw [h0z hz]; rfl
    · intro hpos; change 0 < (BitVec.ofNat 64 len).toNat at hpos; rw [hlenNat] at hpos
      have hnz := limb_last_nz hsrc hpos hval
      change (h0 :: BitVec.ofNat 64 len :: (src.take len ++ dst.drop len)).getD
        (2 + (BitVec.ofNat 64 len).toNat - 1) 0#64 ≠ 0#64
      rw [hlenNat, nat_2_add_sub1 hpos, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ, List.getElem?_cons_succ]
      have hltLen : len - 1 < len := Nat.sub_lt hpos Nat.zero_lt_one
      have hlt : len - 1 < (src.take len ++ dst.drop len).length :=
        hbodyLen.symm ▸ Nat.lt_of_lt_of_le hltLen (Nat.le_trans hlen hdst)
      rw [List.getElem?_eq_getElem hlt, Option.getD_some,
        List.getElem_append_left (by rw [List.length_take_of_le hsrc]; exact hltLen),
        List.getElem_take]
      rwa [← getElem!_pos src (len - 1) (Nat.lt_of_lt_of_le hltLen hsrc)]
  · rw [decodeSbnAt_cons2, hlenNat, htake]
    rcases h01 with rfl | rfl
    · rfl
    · change (if (1 : Nat) = 0 then _ else _) = if (1#64 : BitVec 64) = 0#64 then _ else _
      rw [ite_false_of Nat.one_ne_zero, ite_false_of bv64_1_ne_0]

public theorem sbnSlotWf_zero_write (os : List (BitVec 64)) (maxLimbs : Nat)
    (hlen : 2 + maxLimbs ≤ os.length) :
    sbnSlotWf ((os.set 0 0#64).set 1 0#64) 0 maxLimbs ∧
    decodeSbnAt ((os.set 0 0#64).set 1 0#64) 0 = 0 := by
  have h2 : 2 ≤ os.length := Nat.le_trans (Nat.le_add_right 2 _) hlen
  have h0lt : 0 < os.length := Nat.lt_of_lt_of_le Nat.zero_lt_two h2
  have h1lt : 1 < os.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) h2
  have hg0 : ((os.set 0 0#64).set 1 0#64).getD 0 0#64 = 0#64 := by
    rw [getD0_set_ne _ _ _ _ Nat.zero_ne_one, getD0_set_self _ _ _ h0lt]
  have hg1 : ((os.set 0 0#64).set 1 0#64).getD 1 0#64 = 0#64 := getD0_set_self _ _ _ (set_lt h1lt)
  constructor
  · refine ⟨by rw [List.length_set, List.length_set, Nat.zero_add]; exact hlen,
      Or.inl (by rw [hg0]; rfl), by rw [Nat.zero_add, hg1]; exact Nat.zero_le _,
      fun _ => by rw [hg0]; rfl,
      fun h => by rw [Nat.zero_add, hg1] at h; exact absurd h (Nat.lt_irrefl 0)⟩
  · unfold decodeSbnAt; rw [Nat.zero_add, hg0, hg1]; rfl

private theorem cmpResult64_gt0_iff (x y : Nat) :
    (0#64 : BitVec 64).slt (cmpResult64 x y) = true ↔ y < x := by
  dsimp only [cmpResult64]
  by_cases h1 : x < y
  · rw [ite_true_of h1]
    exact ⟨fun h => absurd h (by decide), fun h2 => absurd (Nat.lt_trans h1 h2) (Nat.lt_irrefl _)⟩
  · rw [ite_false_of h1]
    by_cases h2 : y < x
    · exact ⟨fun _ => h2, fun _ => by rw [ite_true_of h2]; rfl⟩
    · exact ⟨fun h => by rw [ite_false_of h2] at h; exact absurd h (by decide),
        fun h => absurd h h2⟩

private theorem cmpResult64_eq0_eq (x y : Nat) : cmpResult64 x y = 0#64 ↔ x = y := by
  dsimp only [cmpResult64]
  by_cases h1 : x < y
  · rw [ite_true_of h1]
    exact ⟨fun h => absurd h (by decide), fun he => absurd (he ▸ h1) (Nat.lt_irrefl _)⟩
  · rw [ite_false_of h1]
    by_cases h2 : x > y
    · rw [ite_true_of h2]
      exact ⟨fun h => absurd h bv64_1_ne_0, fun he => absurd (he ▸ h2) (Nat.lt_irrefl _)⟩
    · rw [ite_false_of h2]
      exact ⟨fun _ => Nat.le_antisymm (Nat.not_lt.mp h2) (Nat.not_lt.mp h1), fun _ => rfl⟩

private theorem lt_of_cmp_not_eq0_not_gt0 {a b : Nat}
    (hne : cmpResult64 a b ≠ 0#64)
    (hng : (0#64 : BitVec 64).slt (cmpResult64 a b) = false) : a < b := by
  have h1 : a ≠ b := fun he => hne ((cmpResult64_eq0_eq a b).mpr he)
  have h2 : ¬ b < a := fun hg => by
    have ht := (cmpResult64_gt0_iff a b).mpr hg
    rw [hng] at ht; exact Bool.false_ne_true ht
  exact Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2) h1

private theorem acc_ptr_add (acc : BitVec 64) (a b : Nat) :
    acc + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 (8 * b) =
      acc + BitVec.ofNat 64 (8 * (a + b)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    ← Nat.add_mod, Nat.mul_add]

private theorem accBn_split (acc : BitVec 64) (as : List (BitVec 64)) (cap : Nat)
    (hlen : 2 * (cap + 1) ≤ as.length) :
    array64 acc as =
      (cell64 acc (as[0]'(acc_idx0_lt hlen)) ⋆
        array64 (acc + 8#64) ((as.drop 1).take cap) ⋆
        cell64 (acc + BitVec.ofNat 64 (8 * (cap + 1))) (as[cap + 1]'(acc_idxc1_lt hlen)) ⋆
        array64 (acc + BitVec.ofNat 64 (8 * (cap + 2))) ((as.drop (cap + 2)).take cap) ⋆
        array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap + 1)))) (as.drop (2 * (cap + 1)))) := by
  have h1le : 1 ≤ as.length := acc_idx0_lt hlen
  have h2c : cap + 1 + (cap + 1) = 2 * (cap + 1) := (Nat.two_mul (cap + 1)).symm
  have hc2c : cap + 2 + cap = 2 * (cap + 1) := by
    rw [show cap + 2 = cap + 1 + 1 from rfl, Nat.add_assoc, Nat.add_comm 1 cap, h2c]
  rw [array64_split_at acc as 1 h1le]
  have ht0 : as.take 1 = [as[0]'(acc_idx0_lt hlen)] := by
    rcases as with _ | ⟨_, _⟩
    · exact absurd h1le (Nat.not_le_of_lt Nat.zero_lt_one)
    · rfl
  rw [ht0, show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl]
  have hd1 : cap ≤ (as.drop 1).length := List.length_drop .. ▸
    Nat.le_sub_of_add_le' (Nat.add_comm cap 1 ▸ Nat.le_trans (Nat.le_add_right _ (cap + 1))
      (h2c.symm ▸ hlen))
  rw [array64_split_at (acc + 8#64) (as.drop 1) cap hd1, List.drop_drop, Nat.add_comm 1 cap]
  have ha1 : acc + 8#64 + BitVec.ofNat 64 (8 * cap) = acc + BitVec.ofNat 64 (8 * (cap + 1)) := by
    have h := acc_ptr_add acc 1 cap; rwa [Nat.add_comm 1 cap] at h
  rw [ha1]
  have hc1lt : cap + 1 < as.length := acc_idxc1_lt hlen
  have hd2 : 1 ≤ (as.drop (cap + 1)).length := List.length_drop .. ▸ Nat.sub_pos_of_lt hc1lt
  rw [array64_split_at (acc + BitVec.ofNat 64 (8 * (cap + 1))) (as.drop (cap + 1)) 1 hd2,
    show (as.drop (cap + 1)).take 1 = [as[cap + 1]'hc1lt] by
      rw [List.drop_eq_getElem_cons hc1lt]; rfl,
    List.drop_drop, show cap + 1 + 1 = cap + 2 from rfl, acc_ptr_add acc (cap + 1) 1,
    show cap + 1 + 1 = cap + 2 from rfl]
  have hd3 : cap ≤ (as.drop (cap + 2)).length :=
    List.length_drop .. ▸ Nat.le_sub_of_add_le' (hc2c.symm ▸ hlen)
  rw [array64_split_at (acc + BitVec.ofNat 64 (8 * (cap + 2))) (as.drop (cap + 2)) cap hd3,
    List.drop_drop, acc_ptr_add acc (cap + 2) cap, hc2c]
  simp only [array64, Std.ExtHashMap.sep_emp, Std.ExtHashMap.sep_assoc]

private theorem accBn_join (acc : BitVec 64) (pLen nLen : BitVec 64)
    (pBody nBody tail : List (BitVec 64)) (cap : Nat)
    (hp : pBody.length = cap) (hn : nBody.length = cap) :
    (cell64 acc pLen ⋆
      array64 (acc + 8#64) pBody ⋆
      cell64 (acc + BitVec.ofNat 64 (8 * (cap + 1))) nLen ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (cap + 2))) nBody ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap + 1)))) tail) =
      array64 acc (pLen :: pBody ++ nLen :: nBody ++ tail) := by
  have h1 : pLen :: pBody ++ nLen :: nBody ++ tail = (pLen :: pBody) ++ ((nLen :: nBody) ++ tail) :=
    by simp only [List.cons_append, List.append_assoc]
  rw [h1, array64_append, array64_append]
  simp only [List.length_cons, hp, hn, array64]
  have h3 : acc + BitVec.ofNat 64 (8 * (cap + 1)) + (8 : BitVec 64) =
      acc + BitVec.ofNat 64 (8 * (cap + 2)) := acc_ptr_add acc (cap + 1) 1
  have h4 : acc + BitVec.ofNat 64 (8 * (cap + 1)) + BitVec.ofNat 64 (8 * (cap + 1)) =
      acc + BitVec.ofNat 64 (8 * (2 * (cap + 1))) :=
    Nat.two_mul (cap + 1) ▸ acc_ptr_add acc (cap + 1) (cap + 1)
  rw [show acc + (8 : BitVec 64) = acc + 8#64 from rfl, h3, h4]
  simp only [Std.ExtHashMap.sep_assoc]

private theorem accBnVal_of_parts (pLen nLen : BitVec 64) (pBody nBody tail : List (BitVec 64))
    (cap : Nat) (hp : pBody.length = cap) (hn : nBody.length = cap)
    (hpl : pLen.toNat ≤ cap) (hnl : nLen.toNat ≤ cap) :
    accBnVal (pLen :: pBody ++ nLen :: nBody ++ tail) 0 cap =
      Int.ofNat (limbsVal (pBody.take pLen.toNat)) -
        Int.ofNat (limbsVal (nBody.take nLen.toNat)) := by
  unfold accBnVal
  have h1 : (pLen :: pBody ++ nLen :: nBody ++ tail).getD (0 + cap + 1) 0#64 = nLen := by
    rw [Nat.zero_add, List.getD_eq_getElem?_getD,
      show pLen :: pBody ++ nLen :: nBody ++ tail = (pLen :: pBody) ++ (nLen :: (nBody ++ tail))
        by simp only [List.cons_append, List.append_assoc],
      show cap + 1 = (pLen :: pBody).length by rw [List.length_cons, hp],
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have hd1 : ((pLen :: pBody ++ nLen :: nBody ++ tail).drop (0 + 1)).take pLen.toNat =
      pBody.take pLen.toNat := by
    rw [show pLen :: pBody ++ nLen :: nBody ++ tail = pLen :: (pBody ++ (nLen :: nBody ++ tail))
        by simp only [List.cons_append, List.append_assoc],
      Nat.zero_add, List.drop_succ_cons, List.drop_zero,
      List.take_append_of_le_length (hp.symm ▸ hpl)]
  have hd2 : ((pLen :: pBody ++ nLen :: nBody ++ tail).drop (0 + cap + 2)).take nLen.toNat =
      nBody.take nLen.toNat := by
    have hlen : (pLen :: pBody ++ [nLen]).length = 0 + cap + 2 := by
      rw [List.length_append, List.length_cons, List.length_singleton, hp, Nat.zero_add]
    rw [show pLen :: pBody ++ nLen :: nBody ++ tail = (pLen :: pBody ++ [nLen]) ++ (nBody ++ tail)
        by simp only [List.cons_append, List.append_assoc, List.nil_append],
      ← hlen, List.drop_left, List.take_append_of_le_length (hn.symm ▸ hnl)]
  dsimp only
  rw [show (pLen :: pBody ++ nLen :: nBody ++ tail).getD 0 0#64 = pLen from rfl, h1, hd1, hd2]

private theorem accBnWf_of_parts (pLen nLen : BitVec 64) (pBody nBody tail : List (BitVec 64))
    (cap : Nat) (hp : pBody.length = cap) (hn : nBody.length = cap)
    (hpl : pLen.toNat ≤ cap) (hnl : nLen.toNat ≤ cap) :
    accBnWf (pLen :: pBody ++ nLen :: nBody ++ tail) 0 cap := by
  have hlen : 0 + 2 * (cap + 1) ≤ (pLen :: pBody ++ nLen :: nBody ++ tail).length := by
    rw [Nat.zero_add, List.length_append, List.length_append, List.length_cons, List.length_cons,
      hp, hn, Nat.two_mul,
      show cap + 1 + (cap + 1) = cap + (cap + 1) + 1 by
        rw [Nat.add_assoc cap 1 (cap + 1), Nat.add_comm 1 (cap + 1), ← Nat.add_assoc]]
    exact Nat.le_add_right _ tail.length
  refine ⟨hlen, hpl, ?_⟩
  rw [show (pLen :: pBody ++ nLen :: nBody ++ tail).getD (0 + cap + 1) 0#64 = nLen by
    rw [show pLen :: pBody ++ nLen :: nBody ++ tail = (pLen :: pBody) ++ (nLen :: (nBody ++ tail))
        by simp only [List.cons_append, List.append_assoc], Nat.zero_add,
        List.getD_eq_getElem?_getD,
      show cap + 1 = (pLen :: pBody).length by rw [List.length_cons, hp],
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl]
  exact hnl

/-! ## 2. Spec Destructors, Tiny `sep_assoc`/`sep_comm` Pullers & Compound WP Steppers -/

private theorem ex1 {α : Type _} {P : α → Prop} {G : Prop}
    (h : ∃ a, P a) (k : ∀ a, P a → G) : G := h.elim k
private theorem ex3 {α β γ : Type _} {P : α → β → γ → Prop} {G : Prop}
    (h : ∃ a b c, P a b c) (k : ∀ a b c, P a b c → G) : G :=
  h.elim fun a h => h.elim fun b h => h.elim fun c hp => k a b c hp
private theorem ex4 {α β γ δ : Type _} {P : α → β → γ → δ → Prop} {G : Prop}
    (h : ∃ a b c d, P a b c d) (k : ∀ a b c d, P a b c d → G) : G :=
  h.elim fun a h => h.elim fun b h => h.elim fun c h => h.elim fun d hp => k a b c d hp
private theorem ex5 {α β γ δ ε : Type _} {P : α → β → γ → δ → ε → Prop} {G : Prop}
    (h : ∃ a b c d e, P a b c d e) (k : ∀ a b c d e, P a b c d e → G) : G :=
  h.elim fun a h => h.elim fun b h => h.elim fun c h => h.elim fun d h =>
    h.elim fun e hp => k a b c d e hp
private theorem ex7 {α β γ δ ε ζ η : Type _} {P : α → β → γ → δ → ε → ζ → η → Prop} {G : Prop}
    (h : ∃ a b c d e f g, P a b c d e f g) (k : ∀ a b c d e f g, P a b c d e f g → G) : G :=
  h.elim fun a h => h.elim fun b h => h.elim fun c h => h.elim fun d h =>
    h.elim fun e h => h.elim fun f h => h.elim fun g hp => k a b c d e f g hp

private theorem and3 {A1 A2 A3 G : Prop} (h : A1 ∧ A2 ∧ A3) (k : A1 → A2 → A3 → G) : G :=
  k h.1 h.2.1 h.2.2
private theorem and4 {A1 A2 A3 A4 G : Prop} (h : A1 ∧ A2 ∧ A3 ∧ A4)
    (k : A1 → A2 → A3 → A4 → G) : G := k h.1 h.2.1 h.2.2.1 h.2.2.2
private theorem and6 {A1 A2 A3 A4 A5 A6 G : Prop}
    (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6) (k : A1 → A2 → A3 → A4 → A5 → A6 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
private theorem and7 {A1 A2 A3 A4 A5 A6 A7 G : Prop}
    (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7) (k : A1 → A2 → A3 → A4 → A5 → A6 → A7 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2
private theorem and10 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 G : Prop}
    (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10)
    (k : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2
private theorem and11 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 G : Prop}
    (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10 ∧ A11)
    (k : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → A11 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2
private theorem and12 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 G : Prop}
    (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10 ∧ A11 ∧ A12)
    (k : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → A11 → A12 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2
private theorem and15 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 G : Prop}
    (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10 ∧ A11 ∧ A12 ∧ A13 ∧ A14 ∧ A15)
    (k : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → A11 → A12 → A13 → A14 → A15 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem pull3_3_to_2 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ B ⋆ R)) m) : (B ⋆ (C ⋆ A ⋆ R)) m := by fperm h
private theorem pull3_2_to_123 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (C ⋆ A ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ R) m := by fperm h
private theorem pull4_out_tmp {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (C ⋆ D ⋆ (A ⋆ B ⋆ R)) m := by fperm h
private theorem pull4_out_tmp_back {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ D ⋆ (A ⋆ B ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m := by fperm h
private theorem pull_cmp_sub {A B X O T R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ (X ⋆ (O ⋆ T ⋆ R))) m) : (A ⋆ B ⋆ T ⋆ (X ⋆ O ⋆ R)) m := by fperm h
private theorem pull_cmp_sub_swap {A B X O T R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ (X ⋆ (O ⋆ T ⋆ R))) m) : (B ⋆ A ⋆ T ⋆ (X ⋆ O ⋆ R)) m := by fperm h
private theorem pull_cmp_out {A B X O T R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ (X ⋆ (O ⋆ T ⋆ R))) m) : (O ⋆ (A ⋆ B ⋆ X ⋆ T ⋆ R)) m := by fperm h
private theorem pull_out_back_cmp {A B X O T R : Mem 64 → Prop} {m : Mem 64}
    (h : (O ⋆ (A ⋆ B ⋆ X ⋆ T ⋆ R)) m) : (A ⋆ B ⋆ (X ⋆ (O ⋆ T ⋆ R))) m := by fperm h
private theorem pull_sub_to_acc {A B X O T R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ T ⋆ (X ⋆ O ⋆ R)) m) : (A ⋆ B ⋆ (X ⋆ (O ⋆ T ⋆ R))) m := by fperm h
private theorem pull_sub_swap_to_acc {A B X O T R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ A ⋆ T ⋆ (X ⋆ O ⋆ R)) m) : (A ⋆ B ⋆ (X ⋆ (O ⋆ T ⋆ R))) m := by fperm h
private theorem pull_acc3_out_tmp {A O T R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (O ⋆ T ⋆ R)) m) : (O ⋆ T ⋆ (A ⋆ R)) m := by fperm h
private theorem pull_acc3_back {A O T R : Mem 64 → Prop} {m : Mem 64}
    (h : (O ⋆ T ⋆ (A ⋆ R)) m) : (A ⋆ O ⋆ T ⋆ R) m := by fperm h
private theorem pull_acc3_re {A O T R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (O ⋆ T ⋆ R)) m) : (A ⋆ O ⋆ T ⋆ R) m := by simp only [sep_assoc] at h ⊢; exact h
private theorem pull_mod_out {A B X D O T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ (X ⋆ (D ⋆ O ⋆ T0 ⋆ T1 ⋆ R))) m) :
    (O ⋆ (A ⋆ B ⋆ X ⋆ D ⋆ T0 ⋆ T1 ⋆ R)) m := by fperm h
private theorem pull_mod_out_back {A B X D O T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (O ⋆ (A ⋆ B ⋆ X ⋆ D ⋆ T0 ⋆ T1 ⋆ R)) m) :
    (A ⋆ B ⋆ (X ⋆ (D ⋆ O ⋆ T0 ⋆ T1 ⋆ R))) m := by fperm h
private theorem pull_mod_sub {A B X D O T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ (X ⋆ (D ⋆ O ⋆ T0 ⋆ T1 ⋆ R))) m) :
    (A ⋆ B ⋆ T0 ⋆ (X ⋆ D ⋆ O ⋆ T1 ⋆ R)) m := by fperm h
private theorem pull_mod_sub_swap {A B X D O T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ (X ⋆ (D ⋆ O ⋆ T0 ⋆ T1 ⋆ R))) m) :
    (B ⋆ A ⋆ T0 ⋆ (X ⋆ D ⋆ O ⋆ T1 ⋆ R)) m := by fperm h
private theorem pull_mod_sub_back {A B X D O T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ T0 ⋆ (X ⋆ D ⋆ O ⋆ T1 ⋆ R)) m) :
    (A ⋆ B ⋆ (X ⋆ (D ⋆ O ⋆ T0 ⋆ T1 ⋆ R))) m := by fperm h
private theorem pull_mod_sub_swap_back {A B X D O T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ A ⋆ T0 ⋆ (X ⋆ D ⋆ O ⋆ T1 ⋆ R)) m) :
    (A ⋆ B ⋆ (X ⋆ (D ⋆ O ⋆ T0 ⋆ T1 ⋆ R))) m := by fperm h
private theorem pull_5_re {A D O T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (D ⋆ O ⋆ T0 ⋆ T1 ⋆ R)) m) : (A ⋆ D ⋆ O ⋆ T0 ⋆ T1 ⋆ R) m := by
  simp only [sep_assoc] at h ⊢; exact h
private theorem sep5_3_back {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m := by fperm h
private theorem pull_div_trim {T0 D2 T1 O2 F : Mem 64 → Prop} {m : Mem 64}
    (h : (T0 ⋆ D2 ⋆ T1 ⋆ O2 ⋆ F) m) : (O2 ⋆ (T0 ⋆ D2 ⋆ T1 ⋆ F)) m := by fperm h
private theorem pull_div_sub {T0 D2 T1 O2 D0 O0 A R : Mem 64 → Prop} {m : Mem 64}
    (h : (T0 ⋆ D2 ⋆ T1 ⋆ O2 ⋆ (D0 ⋆ O0 ⋆ A ⋆ R)) m) :
    (D2 ⋆ O2 ⋆ T0 ⋆ (D0 ⋆ O0 ⋆ T1 ⋆ A ⋆ R)) m := by fperm h
private theorem pull_div_copy {D2 O2 T0 D0 O0 T1 A R : Mem 64 → Prop} {m : Mem 64}
    (h : (D2 ⋆ O2 ⋆ T0 ⋆ (D0 ⋆ O0 ⋆ T1 ⋆ A ⋆ R)) m) :
    (O2 ⋆ T0 ⋆ (D2 ⋆ D0 ⋆ O0 ⋆ T1 ⋆ A ⋆ R)) m := by fperm h
private theorem pull_div_hdr {T0 D2 T1 O2 D0 O0 A R : Mem 64 → Prop} {m : Mem 64}
    (h : (T0 ⋆ D2 ⋆ T1 ⋆ O2 ⋆ (D0 ⋆ O0 ⋆ A ⋆ R)) m) :
    (O0 ⋆ (T0 ⋆ D2 ⋆ T1 ⋆ O2 ⋆ D0 ⋆ A ⋆ R)) m := by fperm h
private theorem pull_div_rejoin {O0 T0 D2 T1 O2 D0 A R : Mem 64 → Prop} {m : Mem 64}
    (h : (O0 ⋆ (T0 ⋆ D2 ⋆ T1 ⋆ O2 ⋆ D0 ⋆ A ⋆ R)) m) :
    (A ⋆ (D0 ⋆ D2) ⋆ (O0 ⋆ O2) ⋆ T0 ⋆ T1 ⋆ R) m := by fperm h
private theorem pull_mul_add_in {SB F W A T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (SB ⋆ (F ⋆ (W ⋆ A ⋆ T0 ⋆ T1 ⋆ R))) m) : (SB ⋆ T0 ⋆ T1 ⋆ (F ⋆ W ⋆ A ⋆ R)) m := by fperm h
private theorem pull_mul_add_back {SB T0 T1 F W A R : Mem 64 → Prop} {m : Mem 64}
    (h : (SB ⋆ T0 ⋆ T1 ⋆ (F ⋆ W ⋆ A ⋆ R)) m) : (SB ⋆ (F ⋆ (W ⋆ A ⋆ T0 ⋆ T1 ⋆ R))) m := by fperm h
private theorem pull_mul_copy_in {SB T0 T1 F W A R : Mem 64 → Prop} {m : Mem 64}
    (h : (SB ⋆ T0 ⋆ T1 ⋆ (F ⋆ W ⋆ A ⋆ R)) m) : (SB ⋆ T1 ⋆ (F ⋆ W ⋆ A ⋆ T0 ⋆ R)) m := by fperm h
private theorem pull_mul_cell_in {SB T1 C F W A T0 R : Mem 64 → Prop} {m : Mem 64}
    (h : (SB ⋆ T1 ⋆ ((C ⋆ F) ⋆ W ⋆ A ⋆ T0 ⋆ R)) m) :
    (C ⋆ (SB ⋆ F ⋆ W ⋆ A ⋆ T0 ⋆ T1 ⋆ R)) m := by fperm h
private theorem pull_mul_cell_out {C SB F W A T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (SB ⋆ F ⋆ W ⋆ A ⋆ T0 ⋆ T1 ⋆ R)) m) :
    (C ⋆ SB ⋆ F ⋆ (W ⋆ A ⋆ T0 ⋆ T1 ⋆ R)) m := by simp only [sep_assoc] at h ⊢; exact h
private theorem pull_slot_copy_split {O0 O2 S0 S2 F : Mem 64 → Prop} {m : Mem 64}
    (h : ((O0 ⋆ O2) ⋆ ((S0 ⋆ S2) ⋆ F)) m) : (O2 ⋆ S2 ⋆ (O0 ⋆ S0 ⋆ F)) m := by fperm h
private theorem pull_slot_copy_rejoin {O2 S2 O0 S0 F : Mem 64 → Prop} {m : Mem 64}
    (h : (O2 ⋆ S2 ⋆ (O0 ⋆ S0 ⋆ F)) m) : ((S0 ⋆ S2) ⋆ (O0 ⋆ O2) ⋆ F) m := by fperm h
private theorem pull_add_b_copy {A B O T R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ O ⋆ T ⋆ R) m) : (O ⋆ (B ⋆ (A ⋆ T ⋆ R))) m := by fperm h
private theorem pull_add_b_back {A B O T R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ O ⋆ (A ⋆ T ⋆ R)) m) : (A ⋆ B ⋆ O ⋆ T ⋆ R) m := by fperm h
private theorem pull_add_a_copy {A B O T R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ O ⋆ T ⋆ R) m) : (O ⋆ (A ⋆ (B ⋆ T ⋆ R))) m := by fperm h
private theorem pull_add_a_back {A B O T R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ O ⋆ (B ⋆ T ⋆ R)) m) : (A ⋆ B ⋆ O ⋆ T ⋆ R) m := by fperm h
private theorem pull_write_res_split {O0 O2 T R : Mem 64 → Prop} {m : Mem 64}
    (h : ((O0 ⋆ O2) ⋆ (T ⋆ R)) m) : (O2 ⋆ T ⋆ (O0 ⋆ R)) m := by fperm h
private theorem pull_write_res_back {O2 T O0 R : Mem 64 → Prop} {m : Mem 64}
    (h : (O2 ⋆ T ⋆ (O0 ⋆ R)) m) : ((O0 ⋆ O2) ⋆ T ⋆ R) m := by fperm h
private theorem pull_read_trim {C M O0 O2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ (O0 ⋆ O2) ⋆ R) m) : (O2 ⋆ (O0 ⋆ C ⋆ M ⋆ R)) m := by fperm h

private theorem wp_ld_elem_p {m : Mem 64} {a b : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {R : Mem 64 → Prop} {P : BitVec 64 → Prop}
    (h : a = b + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hm : (array64 b xs ⋆ R) m) (hk : P (xs[i]'hi)) :
    ∃ v, loadVal m i64 a = some v ∧ P v :=
  ⟨xs[i]'hi, h ▸ loadVal_array64 hi hm, hk⟩

private theorem wp_ld_p {m : Mem 64} {a b : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {R : Mem 64 → Prop} {P : BitVec 64 → Prop}
    (h : a = b + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hm : (array64 b xs ⋆ R) m) (hk : P (xs.getD i 0#64)) :
    ∃ v, loadVal m i64 a = some v ∧ P v :=
  ⟨xs[i]'hi, h ▸ loadVal_array64 hi hm, getD0_eq_getElem xs i hi ▸ hk⟩

private theorem wp_st_p {m : Mem 64} {a b v : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {R : Mem 64 → Prop} {P : Mem 64 → Prop}
    (h : a = b + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hm : (array64 b xs ⋆ R) m)
    (hk : ∀ m', (array64 b (xs.set i v) ⋆ R) m' → P m') :
    storeOk m i64 a ∧ P (storeMem m i64 a v) :=
  have hs := h ▸ store_array64 v hi hm; ⟨hs.1, hk _ hs.2⟩

private theorem wp_call_p {Γ : Env} {as bs : List Ty} {f : Sym} {S : Spec as bs}
    (hHas : Γ.Has f S) {xs : Tup Val as} {m : Mem 64} {P : Post bs} {X : XPost}
    (hS : S xs m P X) :
    ∃ (P' : Post bs) (E : XPost), Γ f as bs xs m P' E ∧
      (∀ r m', P' r m' → P r m') ∧ (∀ g cs xs m', E g cs xs m' → X g cs xs m') :=
  ⟨P, X, hHas xs m P X hS, fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_call_p_vs {Γ : Env} {as bs : List Ty} {f : Sym} {S : Spec as bs}
    (hHas : Γ.Has f S) (vs : Tup Val as) {xs : Tup Val as} {m : Mem 64} {P : Post bs} {X : XPost}
    (hS : S vs m P X) (hv : xs = vs) :
    ∃ (P' : Post bs) (E : XPost), Γ f as bs xs m P' E ∧
      (∀ r m', P' r m' → P r m') ∧ (∀ g cs xs m', E g cs xs m' → X g cs xs m') :=
  ⟨P, X, hHas xs m P X (hv ▸ hS), fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_join_p {ts : List Ty} {B : Tup Val ts → Mem 64 → Prop}
    {E : Tup Cont [ts] → Prop} (P : Tup Val ts → Mem 64 → Prop)
    (hb : ∀ xs m, P xs m → B xs m)
    (he : ∀ Js : Tup Cont [ts], (∀ xs m, P xs m → Js.1 xs m) → E Js) :
    ∀ Js : Tup Cont [ts], ((∀ xs m, B xs m → Js.1 xs m) ∧ True) → E Js :=
  fun Js h => he Js fun xs m hp => h.1 xs m (hb xs m hp)

private theorem wp_eq_p {a b : BitVec 64} {Pt Pf : Prop}
    (ht : a = b → Pt) (hf : a ≠ b → Pf) :
    ((a == b) = true → Pt) ∧ ((a == b) = false → Pf) :=
  ⟨fun h => ht (beq_iff_eq.mp h), fun h => hf (beq_eq_false_iff_ne.mp h)⟩

private theorem wp_ne_p {a b : BitVec 64} {Pt Pf : Prop}
    (ht : a ≠ b → Pt) (hf : a = b → Pf) :
    ((a != b) = true → Pt) ∧ ((a != b) = false → Pf) :=
  ⟨fun h => ht (bne_iff_ne.mp h), fun h => hf (bne_eq_false_iff_eq.mp h)⟩

private theorem wp_ugt_p {a b : BitVec 64} {Pt Pf : Prop}
    (ht : b.toNat < a.toNat → Pt) (hf : a.toNat ≤ b.toNat → Pf) :
    (b.ult a = true → Pt) ∧ (b.ult a = false → Pf) :=
  ⟨fun h => ht (of_decide_eq_true (by exact h)),
   fun h => hf (Nat.le_of_not_lt (of_decide_eq_false (by exact h)))⟩

private theorem wp_uge_p {a b : BitVec 64} {Pt Pf : Prop}
    (ht : b.toNat ≤ a.toNat → Pt) (hf : a.toNat < b.toNat → Pf) :
    (b.ule a = true → Pt) ∧ (b.ule a = false → Pf) :=
  ⟨fun h => ht (of_decide_eq_true (by exact h)),
   fun h => hf (Nat.lt_of_not_le (of_decide_eq_false (by exact h)))⟩

private theorem wp_ult_p {a b : BitVec 64} {Pt Pf : Prop}
    (ht : a.toNat < b.toNat → Pt) (hf : b.toNat ≤ a.toNat → Pf) :
    (a.ult b = true → Pt) ∧ (a.ult b = false → Pf) :=
  ⟨fun h => ht (of_decide_eq_true (by exact h)),
   fun h => hf (Nat.le_of_not_lt (of_decide_eq_false (by exact h)))⟩

private theorem wp_st_pair_p {m : Mem 64} {a0 a1 b v0 v1 : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {P : Mem 64 → Prop}
    (ha0 : a0 = b + BitVec.ofNat 64 (8 * 0)) (ha1 : a1 = b + BitVec.ofNat 64 (8 * 1))
    (h2 : 2 ≤ xs.length) (hm : (array64 b xs ⋆ R) m)
    (hk : ∀ m', (array64 b ((xs.set 0 v0).set 1 v1) ⋆ R) m' → P m') :
    storeOk m i64 a0 ∧ storeOk (storeMem m i64 a0 v0) i64 a1 ∧
      P (storeMem (storeMem m i64 a0 v0) i64 a1 v1) :=
  have h0 := ha0 ▸ store_array64 v0 (Nat.lt_of_lt_of_le Nat.zero_lt_two h2) hm
  have h1 := ha1 ▸ store_array64 v1 (set_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) h2)) h0.2
  ⟨h0.1, h1.1, hk _ h1.2⟩

private theorem wp_st_cell_p {m : Mem 64} {a v0 v : BitVec 64} {R : Mem 64 → Prop}
    {P : Mem 64 → Prop} (hm : (cell64 a v0 ⋆ R) m) (hk : ∀ m', (cell64 a v ⋆ R) m' → P m') :
    storeOk m i64 a ∧ P (storeMem m i64 a v) :=
  have hs := store_cell64 v hm; ⟨hs.1, hk _ hs.2⟩

private theorem wp_ld_pair_p {m : Mem 64} {a0 a1 b : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {P : BitVec 64 → BitVec 64 → Prop}
    (ha0 : a0 = b + BitVec.ofNat 64 (8 * 0)) (ha1 : a1 = b + BitVec.ofNat 64 (8 * 1))
    (h2 : 2 ≤ xs.length) (hm : (array64 b xs ⋆ R) m) (hk : P (xs.getD 0 0#64) (xs.getD 1 0#64)) :
    ∃ v0, loadVal m i64 a0 = some v0 ∧ ∃ v1, loadVal m i64 a1 = some v1 ∧ P v0 v1 :=
  have h0 := Nat.lt_of_lt_of_le Nat.zero_lt_two h2
  have h1 := Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) h2
  ⟨xs[0]'h0, ha0 ▸ loadVal_array64 h0 hm, xs[1]'h1, ha1 ▸ loadVal_array64 h1 hm,
    getD0_eq_getElem xs 0 h0 ▸ getD0_eq_getElem xs 1 h1 ▸ hk⟩

private theorem wp_sgt_p {a b : BitVec 64} {Pt Pf : Prop}
    (ht : b.slt a = true → Pt) (hf : b.slt a = false → Pf) :
    (b.slt a = true → Pt) ∧ (b.slt a = false → Pf) := ⟨ht, hf⟩

private theorem mk_bn_trim {buf n : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost} (hn : n.toNat ≤ xs.length)
    (hm : (array64 buf xs ⋆ R) m) (hk : Q (BitVec.ofNat 64 (trimLenLoop xs n.toNat), ()) m) :
    bnTrimSpec (buf, n, ()) m Q X := ⟨xs, R, hn, hm, hk⟩

private theorem mk_bn_copy {dst src n : BitVec 64} {dXs sXs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hd : n.toNat ≤ dXs.length) (hs : n.toNat ≤ sXs.length)
    (hm : (array64 dst dXs ⋆ array64 src sXs ⋆ R) m)
    (hk : ∀ m', (array64 dst (sXs.take n.toNat ++ dXs.drop n.toNat) ⋆ array64 src sXs ⋆ R) m' →
      Q () m') :
    bnCopySpec (dst, src, n, ()) m Q X := ⟨dXs, sXs, R, hd, hs, hm, hk⟩

private theorem mk_bn_cmp {a na b nb : BitVec 64} {aXs bXs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (ha : na.toNat ≤ aXs.length) (hb : nb.toNat ≤ bXs.length)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ R) m)
    (hk : Q (cmpResult64 (limbsVal (aXs.take na.toNat)) (limbsVal (bXs.take nb.toNat)), ()) m) :
    bnCmpSpec (a, na, b, nb, ()) m Q X := ⟨aXs, bXs, R, ha, hb, hm, hk⟩

private theorem mk_bn_add {a na b nb out : BitVec 64} {aXs bXs oXs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (ha : na.toNat ≤ aXs.length) (hb : nb.toNat ≤ bXs.length)
    (ho : max na.toNat nb.toNat + 1 ≤ oXs.length) (h64 : max na.toNat nb.toNat + 1 < 2 ^ 64)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 out oXs ⋆ R) m)
    (hk : ∀ oXs' m', oXs'.length = oXs.length →
      limbLenNat (limbsVal (aXs.take na.toNat) + limbsVal (bXs.take nb.toNat)) ≤ oXs.length →
      limbsVal (oXs'.take (limbLenNat (limbsVal (aXs.take na.toNat) +
        limbsVal (bXs.take nb.toNat)))) =
        limbsVal (aXs.take na.toNat) + limbsVal (bXs.take nb.toNat) →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 out oXs' ⋆ R) m' →
      Q (BitVec.ofNat 64 (limbLenNat (limbsVal (aXs.take na.toNat) +
        limbsVal (bXs.take nb.toNat))), ()) m') :
    bnAddSpec (a, na, b, nb, out, ()) m Q X := ⟨aXs, bXs, oXs, R, ha, hb, ho, h64, hm, hk⟩

private theorem mk_bn_sub {a na b nb out : BitVec 64} {aXs bXs oXs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (ha : na.toNat ≤ aXs.length) (hb : nb.toNat ≤ bXs.length) (ho : na.toNat ≤ oXs.length)
    (hle : limbsVal (bXs.take nb.toNat) ≤ limbsVal (aXs.take na.toNat))
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 out oXs ⋆ R) m)
    (hk : ∀ oXs' m', oXs'.length = oXs.length →
      limbLenNat (limbsVal (aXs.take na.toNat) - limbsVal (bXs.take nb.toNat)) ≤ oXs.length →
      limbsVal (oXs'.take (limbLenNat (limbsVal (aXs.take na.toNat) -
        limbsVal (bXs.take nb.toNat)))) =
        limbsVal (aXs.take na.toNat) - limbsVal (bXs.take nb.toNat) →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 out oXs' ⋆ R) m' →
      Q (BitVec.ofNat 64 (limbLenNat (limbsVal (aXs.take na.toNat) -
        limbsVal (bXs.take nb.toNat))), ()) m') :
    bnSubSpec (a, na, b, nb, out, ()) m Q X := ⟨aXs, bXs, oXs, R, ha, hb, ho, hle, hm, hk⟩

private theorem mk_bn_mul {a na b nb out : BitVec 64} {aXs bXs oXs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (ha : na.toNat ≤ aXs.length) (hb : nb.toNat ≤ bXs.length)
    (ho : na.toNat + nb.toNat ≤ oXs.length) (h64 : na.toNat + nb.toNat < 2 ^ 64)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 out oXs ⋆ R) m)
    (hk : ∀ oXs' m', oXs'.length = oXs.length →
      limbLenNat (limbsVal (aXs.take na.toNat) * limbsVal (bXs.take nb.toNat)) ≤ oXs.length →
      limbsVal (oXs'.take (limbLenNat (limbsVal (aXs.take na.toNat) *
        limbsVal (bXs.take nb.toNat)))) =
        limbsVal (aXs.take na.toNat) * limbsVal (bXs.take nb.toNat) →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 out oXs' ⋆ R) m' →
      Q (BitVec.ofNat 64 (limbLenNat (limbsVal (aXs.take na.toNat) *
        limbsVal (bXs.take nb.toNat))), ()) m') :
    bnMulSpec (a, na, b, nb, out, ()) m Q X := ⟨aXs, bXs, oXs, R, ha, hb, ho, h64, hm, hk⟩

private theorem mk_bn_divmod {a na b nb q r : BitVec 64} {aXs bXs qXs rXs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (haP : 0 < na.toNat) (hbP : 0 < nb.toNat)
    (ha : na.toNat ≤ aXs.length) (hb : nb.toNat ≤ bXs.length)
    (hq : na.toNat ≤ qXs.length) (hr : nb.toNat ≤ rXs.length) (hmsb : bXs[nb.toNat - 1]! ≠ 0#64)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rXs ⋆ R) m)
    (hk : ∀ qXs' rXs' m', qXs'.length = qXs.length → rXs'.length = rXs.length →
      limbsVal (qXs'.take na.toNat) = limbsVal (aXs.take na.toNat) / limbsVal (bXs.take nb.toNat) →
      limbsVal (rXs'.take nb.toNat) = limbsVal (aXs.take na.toNat) % limbsVal (bXs.take nb.toNat) →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rXs' ⋆ R) m' → Q () m') :
    bnDivModSpec (a, na, b, nb, q, r, ()) m Q X :=
  ⟨aXs, bXs, qXs, rXs, R, haP, hbP, ha, hb, hq, hr, hmsb, hm, hk⟩

private theorem bv64_and1_01 (hdr : BitVec 64) : hdr &&& 1#64 = 0#64 ∨ hdr &&& 1#64 = 1#64 := by
  have hm' : (hdr &&& 1#64).toNat = hdr.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hlt2 : (hdr &&& 1#64).toNat < 2 := hm' ▸ Nat.mod_lt _ Nat.zero_lt_two
  rcases h : (hdr &&& 1#64).toNat with _ | n
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · rcases n with _ | k
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
    · rw [h] at hlt2; exact absurd hlt2 (Nat.not_lt.mpr (Nat.le_add_left 2 k))

private theorem sbn_mul_zero_eq {wneg aneg : BitVec 64} {wMag aMag : Nat}
    (hw : wneg = 0#64 ∨ wneg = 1#64) (ha : aneg = 0#64 ∨ aneg = 1#64) (hm : wMag * aMag = 0) :
    (if wneg.toNat = 0 then Int.ofNat wMag else -Int.ofNat wMag) *
      (if aneg.toNat = 0 then Int.ofNat aMag else -Int.ofNat aMag) = 0 := by
  have hzm : Int.ofNat wMag * Int.ofNat aMag = 0 := by
    change Int.ofNat (wMag * aMag) = 0; rw [hm]; rfl
  rcases hw with rfl | rfl <;> rcases ha with rfl | rfl <;>
    simp only [show (0#64 : BitVec 64).toNat = 0 from rfl,
      show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte,
      Int.neg_mul, Int.mul_neg, hzm, Int.neg_zero]

private theorem sbn_mul_sign_eq {wneg aneg : BitVec 64} {wMag aMag : Nat}
    (hw : wneg = 0#64 ∨ wneg = 1#64) (ha : aneg = 0#64 ∨ aneg = 1#64) :
    (if wneg.toNat = 0 then Int.ofNat wMag else -Int.ofNat wMag) *
      (if aneg.toNat = 0 then Int.ofNat aMag else -Int.ofNat aMag) =
      if decide ((wneg ^^^ aneg) = 0#64) then Int.ofNat (wMag * aMag)
      else -Int.ofNat (wMag * aMag) := by
  rcases hw with rfl | rfl <;> rcases ha with rfl | rfl <;>
    simp only [show (0#64 : BitVec 64).toNat = 0 from rfl,
      show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.one_ne_zero,
      show (0#64 ^^^ 0#64 : BitVec 64) = 0#64 from rfl,
      show (0#64 ^^^ 1#64 : BitVec 64) = 1#64 from rfl,
      show (1#64 ^^^ 0#64 : BitVec 64) = 1#64 from rfl,
      show (1#64 ^^^ 1#64 : BitVec 64) = 0#64 from rfl,
      bv64_1_ne_0, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
      Int.mul_neg, Int.neg_mul, Int.neg_neg] <;> rfl

private theorem addr_mul8_0 (p : BitVec 64) :
    p + (0 : BitVec 64) * 8 = p + BitVec.ofNat 64 (8 * 0) := Common.addr_mul8_imm p 0
private theorem addr_mul8_1 (p : BitVec 64) :
    p + (1 : BitVec 64) * 8 = p + BitVec.ofNat 64 (8 * 1) := Common.addr_mul8_imm p 1
private theorem addr_mul8_2 (p : BitVec 64) :
    p + (2 : BitVec 64) * 8 = p + BitVec.ofNat 64 (8 * 2) := Common.addr_mul8_imm p 2
private theorem addr_mul8_10 (p : BitVec 64) :
    p + (10 : BitVec 64) * 8 = p + BitVec.ofNat 64 (8 * 10) := Common.addr_mul8_imm p 10

private theorem int_add_signed_eq {a b : Nat} {s1 s2 : BitVec 64}
    (hs1 : s1 = 0#64 ∨ s1 = 1#64) (hs2 : s2 = 0#64 ∨ s2 = 1#64) :
    (s1 = s2 → (if s1 = 0#64 then Int.ofNat (a + b) else -Int.ofNat (a + b)) =
      (if s1 = 0#64 then Int.ofNat a else -Int.ofNat a) +
      (if s2 = 0#64 then Int.ofNat b else -Int.ofNat b)) ∧
    (s1 ≠ s2 → b ≤ a → (if s1 = 0#64 then Int.ofNat (a - b) else -Int.ofNat (a - b)) =
      (if s1 = 0#64 then Int.ofNat a else -Int.ofNat a) +
      (if s2 = 0#64 then Int.ofNat b else -Int.ofNat b)) ∧
    (s1 ≠ s2 → a ≤ b → (if s2 = 0#64 then Int.ofNat (b - a) else -Int.ofNat (b - a)) =
      (if s1 = 0#64 then Int.ofNat a else -Int.ofNat a) +
      (if s2 = 0#64 then Int.ofNat b else -Int.ofNat b)) := by
  refine ⟨fun he => ?_, fun hne hle => ?_, fun hne hle => ?_⟩
  · subst he; rcases hs1 with rfl | rfl
    · rfl
    · simp only [bv64_1_ne_0, ↓reduceIte]
      change -(Int.ofNat a + Int.ofNat b) = _; rw [Int.neg_add]
  · rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
    · exact absurd rfl hne
    · simp only [bv64_1_ne_0, ↓reduceIte]; rw [int_ofNat_sub_eq hle, Int.sub_eq_add_neg]
    · simp only [bv64_1_ne_0, ↓reduceIte]
      rw [int_neg_ofNat_sub_eq hle, Int.sub_eq_add_neg, Int.add_comm]
    · exact absurd rfl hne
  · rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
    · exact absurd rfl hne
    · simp only [bv64_1_ne_0, ↓reduceIte]; rw [int_neg_ofNat_sub_eq hle, Int.sub_eq_add_neg]
    · simp only [bv64_1_ne_0, ↓reduceIte]
      rw [int_ofNat_sub_eq hle, Int.sub_eq_add_neg, Int.add_comm]
    · exact absurd rfl hne

private theorem sbn_split_2slots_eq (a b : BitVec 64) (aXs bXs : List (BitVec 64))
    (ha : 2 ≤ aXs.length) (hb : 2 ≤ bXs.length) :
    (array64 a aXs ⋆ array64 b bXs) =
    (array64 (a + 16#64) (aXs.drop 2) ⋆ array64 (b + 16#64) (bXs.drop 2) ⋆
      (array64 a (aXs.take 2) ⋆ array64 b (bXs.take 2))) := by
  rw [sbnSlot_split2 a aXs ha, sbnSlot_split2 b bXs hb]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem sbn_split_2slots_4 (a b out tmp0 : BitVec 64)
    (aXs bXs oXs tXs : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (ha : 2 ≤ aXs.length) (hb : 2 ≤ bXs.length)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 out oXs ⋆ array64 tmp0 tXs ⋆ R) m) :
    (array64 (a + 16#64) (aXs.drop 2) ⋆ array64 (b + 16#64) (bXs.drop 2) ⋆
      ((array64 a (aXs.take 2) ⋆ array64 b (bXs.take 2)) ⋆
        (array64 out oXs ⋆ array64 tmp0 tXs ⋆ R))) m := by
  rw [sep_assoc, sep_assoc, sbn_split_2slots_eq a b aXs bXs ha hb] at hm
  simp only [sep_assoc] at hm ⊢; exact hm

private theorem sbn_rejoin_2slots_4 (a b out tmp0 : BitVec 64)
    (aXs bXs oXs tXs : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (ha : 2 ≤ aXs.length) (hb : 2 ≤ bXs.length)
    (hm : (array64 (a + 16#64) (aXs.drop 2) ⋆ array64 (b + 16#64) (bXs.drop 2) ⋆
      ((array64 a (aXs.take 2) ⋆ array64 b (bXs.take 2)) ⋆
        (array64 out oXs ⋆ array64 tmp0 tXs ⋆ R))) m) :
    (array64 a aXs ⋆ array64 b bXs ⋆ array64 out oXs ⋆ array64 tmp0 tXs ⋆ R) m := by
  rw [sep_assoc, sep_assoc, sbn_split_2slots_eq a b aXs bXs ha hb]
  simp only [sep_assoc] at hm ⊢; exact hm

/-! ## 3. `sbn_read_wp` & `sbn_from_i64_wp` -/

/-- WP soundness of `sbn_read(cert, cwords, meta, out, max_limbs)`. -/
public theorem sbn_read_wp (Γ : Env) (hTrim : Γ.Has "bn_trim" bnTrimSpec) :
    ∀ xs m Q X, sbnReadSpec xs m Q X → Func.wp Γ sbn_read_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, out, maxLimbs, ⟨⟩⟩ m Q X hPre
  refine ex4 hPre fun cs ms os R hC =>
    and10 hC fun hcw hcsLt hmsLen _ _ hmlLe hosLen hosLt hm hQ => ?_
  let off0 := (ms.getD 10 0#64).toNat
  have hFail0 : ∀ (os' : List (BitVec 64)) (m' : Mem 64), os'.length = os.length →
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 out os' ⋆ R) m' → Q (0#64, ()) m' :=
    fun os' m' hol hm' =>
      hQ 0#64 ms os' m' (Or.inl rfl) hmsLen hol hm' (fun h => absurd h bv64_1_ne_0.symm)
  have hm10Lt : 10 < ms.length := hmsLen ▸ (by decide : 10 < 16)
  dsimp only [Func.wp, sbn_read_body]
  refine wp_ld_p (addr_mul8_10 mPtr) hm10Lt (sep3_2 hm) <|
    wp_uge_p (fun _ => hFail0 os m rfl hm) fun hcOff => ?_
  have hoffLt : off0 < cs.length := hcw ▸ hcOff
  have hoffLt58 : off0 < 2 ^ 58 := Nat.lt_trans hoffLt hcsLt
  refine wp_ld_elem_p (Common.addr_mul8 cert _ off0 rfl) hoffLt (sep3_1 hm) <|
    wp_ugt_p (fun _ => hFail0 os m rfl hm) fun hlenLe0 => ?_
  let hdr := cs[off0]'hoffLt
  let negBv := hdr &&& 1#64
  let lenBv := hdr >>> 1
  have hlenLe : lenBv.toNat ≤ maxLimbs.toNat := hlenLe0
  have hneg01 : negBv = 0#64 ∨ negBv = 1#64 := bv64_and1_01 hdr
  have hoff1Eq : (ms.getD 10 0#64 + 1).toNat = off0 + 1 :=
    bv64_add1_toNat _ (lt64_of_lt59 (Nat.lt_trans (Nat.succ_lt_succ hoffLt58) (by decide)))
  have hoff1LenEq : (ms.getD 10 0#64 + 1 + lenBv).toNat = off0 + 1 + lenBv.toNat := by
    have h1 : off0 + 1 < 2 ^ 59 := Nat.lt_trans (Nat.succ_lt_succ hoffLt58) (by decide)
    have h2 : lenBv.toNat < 2 ^ 59 := lt59_of_le64 (Nat.le_trans hlenLe hmlLe)
    rw [BitVec.toNat_add, hoff1Eq,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add h1 h2) (by decide))]
  refine wp_ugt_p (fun _ => hFail0 os m rfl hm) fun hoffEnd0 => ?_
  have hoffEnd : off0 + 1 + lenBv.toNat ≤ cs.length := hcw ▸ hoff1LenEq ▸ hoffEnd0
  refine wp_while_record_mem id (fun p => lenBv.toNat - p.1.toNat)
    (fun p mI => ∃ osI : List (BitVec 64), osI.length = os.length ∧
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 out osI ⋆ R) mI ∧ p.1.toNat ≤ lenBv.toNat)
    (fun Ji hJi => hJi (0#64, ()) m ⟨os, rfl, hm, Nat.zero_le _⟩) ?_
  rintro Ji ⟨i, ⟨⟩⟩ mI hInv hIRec
  refine ex1 hInv fun osI hC => and3 hC fun hosILen hmI _ => ?_
  dsimp only [Blocks.get, id_eq]
  refine wp_ult_p (fun hiLt => ?_) (fun _ => ?_)
  · have hciLt : off0 + 1 + i.toNat < cs.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hiLt _) hoffEnd
    have hciEq : (ms.getD 10 0#64 + 1 + i).toNat = off0 + 1 + i.toNat := by
      rw [BitVec.toNat_add, hoff1Eq,
        Nat.mod_eq_of_lt (lt64_of_lt59 (Nat.lt_trans (Nat.lt_trans hciLt hcsLt) (by decide)))]
    have hoiLt : 2 + i.toNat < osI.length :=
      hosILen.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hiLt hlenLe) 2)
        (Nat.add_comm maxLimbs.toNat 2 ▸ hosLen)
    have hoiEq : (2 + i).toNat = 2 + i.toNat := by
      rw [BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (lt64_of_lt59 (Nat.lt_trans (Nat.lt_trans (hosILen ▸ hoiLt) hosLt)
          (by decide)))]
    have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i
      (lt64_of_le132 (Nat.le_trans (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hiLt
        (Nat.le_trans hlenLe hmlLe))) (by decide)))
    exact wp_ld_elem_p (Common.addr_mul8 cert _ _ hciEq) hciLt (sep3_1 hmI) <|
      wp_st_p (Common.addr_mul8 out _ _ hoiEq) hoiLt (sep3_3 hmI) fun m' hm' =>
      hIRec (i + 1, ()) m' (Nat.sub_lt_sub_left hiLt (hi1 ▸ Nat.lt_succ_self _))
        ⟨_, len_set hosILen, sep3_3_back hm', hi1 ▸ hiLt⟩
  · have h2osI : 2 ≤ osI.length := hosILen.symm ▸ Nat.le_trans (Nat.le_add_left 2 _) hosLen
    have hmSplit : (array64 (out + 16#64) (osI.drop 2) ⋆
        (array64 out (osI.take 2) ⋆ array64 cert cs ⋆ array64 mPtr ms ⋆ R)) mI :=
      pull_read_trim (sbnSlot_split2 out osI h2osI ▸ hmI)
    refine wp_call_p hTrim (mk_bn_trim
      (List.length_drop .. ▸ hosILen.symm ▸ Nat.le_trans hlenLe (Nat.le_sub_of_add_le hosLen))
      hmSplit ?_)
    clear hmSplit
    let tn := trimLenLoop (osI.drop 2) lenBv.toNat
    have htnBnd : tn ≤ maxLimbs.toNat := Nat.le_trans (trimLenLoop_le _ _) hlenLe
    have htnNat : (BitVec.ofNat 64 tn).toNat = tn :=
      Common.toNat_ofNat_lt64 (lt64_of_le64 (Nat.le_trans htnBnd hmlLe))
    refine wp_join_p (fun p mJ => mI = mJ ∧ p.1 = if tn = 0 then 0#64 else negBv) ?_
      (fun Jng hJng => wp_eq_p
        (fun h0 =>
          have ht0 : tn = 0 := htnNat ▸ congrArg BitVec.toNat h0
          hJng (0#64, ()) mI ⟨rfl, (ite_true_of ht0).symm⟩)
        (fun hne =>
          have htne : tn ≠ 0 := fun h0 => hne (by change BitVec.ofNat 64 tn = 0#64; rw [h0])
          hJng (negBv, ()) mI ⟨rfl, (ite_false_of htne).symm⟩))
    rintro ⟨ng, ⟨⟩⟩ mJ ⟨rfl, hng⟩; change ng = _ at hng
    refine wp_st_pair_p (addr_mul8_0 out) (addr_mul8_1 out) h2osI (sep3_3 hmI) fun _ hm2 =>
      wp_st_p (addr_mul8_10 mPtr) hm10Lt (pull3_3_to_2 hm2) fun m3 hm3 => ?_
    let o2 := ng :: BitVec.ofNat 64 tn :: osI.drop 2
    have ho2Eq : (osI.set 0 ng).set 1 (BitVec.ofNat 64 tn) = o2 := list_set01_eq osI ng _ h2osI
    have ho2L : o2.length = os.length := ho2Eq ▸ len_set (len_set hosILen)
    have hm310 : (ms.set 10 (ms.getD 10 0#64 + 1 + lenBv)).getD 10 0#64 =
        ms.getD 10 0#64 + 1 + lenBv := getD0_set_self _ _ _ hm10Lt
    refine hQ 1#64 _ o2 m3 (Or.inr rfl) (len_set hmsLen) ho2L (ho2Eq ▸ pull3_2_to_123 hm3)
      (fun _ => ⟨fun k _ hne => getD0_set_ne _ _ _ _ hne,
        by change off0 < ((ms.set 10 (ms.getD 10 0#64 + 1 + lenBv)).getD 10 0#64).toNat
           rw [hm310, hoff1LenEq]
           exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _),
        by change ((ms.set 10 (ms.getD 10 0#64 + 1 + lenBv)).getD 10 0#64).toNat ≤ cs.length
           rw [hm310, hoff1LenEq]; exact hoffEnd, ?_⟩)
    refine ⟨by change 2 + maxLimbs.toNat ≤ o2.length; rw [ho2L, Nat.add_comm]; exact hosLen,
      ?_, by change (BitVec.ofNat 64 tn).toNat ≤ maxLimbs.toNat; rwa [htnNat],
      fun hz => by
        change (BitVec.ofNat 64 tn).toNat = 0 at hz; rw [htnNat] at hz
        change ng.toNat = 0; rw [hng, ite_true_of hz]; rfl,
      fun hpos => ?_⟩
    · change ng.toNat = 0 ∨ ng.toNat = 1; rw [hng]
      by_cases ht : tn = 0
      · rw [ite_true_of ht]; exact Or.inl rfl
      · rw [ite_false_of ht]; rcases hneg01 with h | h <;> rw [h]
        · exact Or.inl rfl
        · exact Or.inr rfl
    · change 0 < (BitVec.ofNat 64 tn).toNat at hpos; rw [htnNat] at hpos
      have hnz := trimLenLoop_nonzero (osI.drop 2) lenBv.toNat hpos
      have hlt : tn - 1 < (osI.drop 2).length :=
        List.length_drop .. ▸ hosILen.symm ▸ Nat.lt_of_lt_of_le (Nat.sub_lt hpos Nat.zero_lt_one)
          (Nat.le_trans htnBnd (Nat.le_sub_of_add_le hosLen))
      change o2.getD (2 + (BitVec.ofNat 64 tn).toNat - 1) 0#64 ≠ 0#64
      rw [htnNat, nat_2_add_sub1 hpos, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_eq_getElem hlt,
        Option.getD_some]
      rwa [← getElem!_pos (osI.drop 2) (tn - 1) hlt]

/-- WP soundness of `sbn_from_i64(out, x)`. -/
public theorem sbn_from_i64_wp (Γ : Env) :
    ∀ xs m Q X, sbnFromI64Spec xs m Q X → Func.wp Γ sbn_from_i64_body xs m Q X := by
  rintro ⟨out, x, ⟨⟩⟩ m Q X hPre
  refine ex3 hPre fun os maxLimbs R hC => and6 hC fun hmlPos _ hosLen _ hm hQ => ?_
  have h3os : 3 ≤ os.length := Nat.le_trans (Nat.add_le_add_right hmlPos 2) hosLen
  have h2os : 2 ≤ os.length := Nat.le_trans (Nat.le_succ 2) h3os
  have h2lt : 2 < os.length := h3os
  dsimp only [Func.wp, sbn_from_i64_body]
  refine wp_eq_p (fun _ => hQ 0#64 os m (Or.inl rfl) rfl hm fun h => absurd h bv64_1_ne_0.symm)
    fun hxNe => wp_eq_p
    (fun hx0 => wp_st_pair_p (addr_mul8_0 out) (addr_mul8_1 out) h2os hm fun m2 hm2 =>
      hQ 1#64 _ m2 (Or.inr rfl) (len_set (len_set rfl)) hm2 fun _ => by
        change x = 0#64 at hx0; rw [hx0]
        exact sbnSlotWf_zero_write os maxLimbs (Nat.add_comm maxLimbs 2 ▸ hosLen))
    fun hxNe0 => ?_
  rcases bv64_signed_mag x hxNe with ⟨h01, _, hxInt⟩
  refine wp_join_p
    (fun p m1 => m = m1 ∧ p.1 = if (x >>> 63#64) ≠ 0#64 then 0#64 - x else x) ?_
    (fun Jm hJm => wp_ne_p
      (fun hne => hJm (0#64 - x, ()) m ⟨rfl, (ite_true_of hne).symm⟩)
      (fun heq => hJm (x, ()) m ⟨rfl, (ite_false_of (fun h => h heq)).symm⟩))
  rintro ⟨mag, ⟨⟩⟩ m1 ⟨rfl, hmag⟩; change mag = _ at hmag
  have hmagNe0 : mag ≠ 0#64 := by
    rw [hmag]; rcases h01 with h0 | h1
    · rw [ite_false_of (fun h => h h0)]; exact hxNe0
    · rw [ite_true_of (h1 ▸ bv64_1_ne_0)]
      intro hz; exact hxNe0 (by have h := congrArg (· + x) hz; simpa using h.symm)
  refine wp_st_pair_p (addr_mul8_0 out) (addr_mul8_1 out) h2os hm fun _ hm2 =>
    wp_st_p (addr_mul8_2 out) (set_lt (set_lt h2lt)) hm2 fun m3 hm3 => ?_
  let o3 := ((os.set 0 (x >>> 63#64)).set 1 1#64).set 2 mag
  have h0os : 0 < os.length := Nat.lt_of_lt_of_le Nat.zero_lt_two h2os
  have h1os : 1 < os.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) h2os
  have hget0 : o3.getD 0 0#64 = x >>> 63#64 := by
    rw [getD0_set_ne _ _ _ _ (by decide), getD0_set_ne _ _ _ _ Nat.zero_ne_one,
      getD0_set_self _ _ _ h0os]
  have hget1 : o3.getD 1 0#64 = 1#64 := by
    rw [getD0_set_ne _ _ _ _ (by decide), getD0_set_self _ _ _ (set_lt h1os)]
  have hget2 : o3.getD 2 0#64 = mag := getD0_set_self _ _ _ (set_lt (set_lt h2lt))
  refine hQ 1#64 o3 m3 (Or.inr rfl) (len_set (len_set (len_set rfl))) hm3
    (fun _ => ⟨⟨by rw [len_set (len_set (len_set rfl)), Nat.zero_add, Nat.add_comm]; exact hosLen,
      ?_, by rw [Nat.zero_add, hget1]; exact hmlPos,
      fun h => by rw [Nat.zero_add, hget1] at h; exact absurd h Nat.one_ne_zero,
      fun _ => by
        change o3.getD (0 + 2 + (o3.getD (0 + 1) 0#64).toNat - 1) 0#64 ≠ 0#64
        rw [Nat.zero_add, Nat.zero_add, hget1, show 2 + (1#64 : BitVec 64).toNat - 1 = 2 from rfl,
          hget2]
        exact hmagNe0⟩, ?_⟩)
  · rw [hget0]; rcases h01 with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr rfl
  · unfold decodeSbnAt
    have hd := list_take1_drop2_set012 os (x >>> 63#64) 1#64 mag h3os
    dsimp only [o3] at hget0 hget1 ⊢
    rw [Nat.zero_add, hget0, hget1, show (1#64 : BitVec 64).toNat = 1 from rfl, hd, hxInt, hmag]
    simp only [limbsVal, Nat.mul_zero, Nat.add_zero]
    rcases h01 with h | h <;> rw [h]
    · rfl
    · simp only [show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.one_ne_zero, bv64_1_ne_0,
        ↓reduceIte]

/-! ## 4. `sbn_add_signed_wp` -/

private theorem sbn_write_body_p {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    {out tmp0 : BitVec 64} {oXs tXs' : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {maxLimbs ng : BitVec 64} {val : Nat}
    (hmlLe : maxLimbs.toNat ≤ 64) (hosLen : maxLimbs.toNat + 2 ≤ oXs.length)
    (htLen : limbLenNat val ≤ tXs'.length) (hrnLe : limbLenNat val ≤ maxLimbs.toNat)
    (hrnNat : (BitVec.ofNat 64 (limbLenNat val)).toNat = limbLenNat val)
    (hval : limbsVal (tXs'.take (limbLenNat val)) = val)
    (hng01 : ng = 0#64 ∨ ng = 1#64) (hngZ : limbLenNat val = 0 → ng = 0#64)
    (hm : (array64 out oXs ⋆ array64 tmp0 tXs' ⋆ R) m)
    (hOk : ∀ (oXs' : List (BitVec 64)) (m' : Mem 64), oXs'.length = oXs.length →
      (array64 out oXs' ⋆ array64 tmp0 tXs' ⋆ R) m' → sbnSlotWf oXs' 0 maxLimbs.toNat →
      decodeSbnAt oXs' 0 = (if ng = 0#64 then Int.ofNat val else -Int.ofNat val) →
      Q (1#64, ()) m')
    {a0 a1 a2 : BitVec 64} (ha0 : a0 = out + BitVec.ofNat 64 (8 * 0))
    (ha1 : a1 = out + BitVec.ofNat 64 (8 * 1)) (ha2 : a2 = out + 16#64) :
    let rn := BitVec.ofNat 64 (limbLenNat val)
    storeOk m i64 a0 ∧
    let m1 := storeMem m i64 a0 ng
    storeOk m1 i64 a1 ∧
    let m2 := storeMem m1 i64 a1 rn
    ∃ (P' : Post []) (E : XPost), Γ "bn_copy" [i64, i64, i64] [] (a2, tmp0, rn, ()) m2 P' E ∧
      (∀ r m', P' r m' → Q (1#64, ()) m') ∧ (∀ g cs xs m', E g cs xs m' → X g cs xs m') := by
  intro rn; dsimp only
  have h2os : 2 ≤ oXs.length := Nat.le_trans (Nat.le_add_left 2 _) hosLen
  have ⟨hs0, hs1, hm2⟩ := wp_st_pair_p (v0 := ng) (v1 := rn)
    (P := array64 out ((oXs.set 0 ng).set 1 rn) ⋆ (array64 tmp0 tXs' ⋆ R))
    ha0 ha1 h2os (sep2_1 hm) fun _ h => h
  refine ⟨hs0, hs1, ?_⟩
  have hm2Split : (array64 (out + 16#64) (oXs.drop 2) ⋆ array64 tmp0 tXs' ⋆
      (array64 out [ng, rn] ⋆ R)) _ :=
    pull_write_res_split (sbnSlot_join2 out ng rn (oXs.drop 2) ▸ list_set01_eq oXs ng rn h2os ▸ hm2)
  have hdropL : maxLimbs.toNat ≤ (oXs.drop 2).length :=
    List.length_drop .. ▸ Nat.le_sub_of_add_le hosLen
  refine wp_call_p_vs hCopy (out + 16#64, tmp0, rn, ())
    (mk_bn_copy (hrnNat.symm ▸ Nat.le_trans hrnLe hdropL) (hrnNat.symm ▸ htLen) hm2Split
      fun m3 hm3 => ?_) (by rw [ha2])
  let body' := tXs'.take (limbLenNat val) ++ (oXs.drop 2).drop (limbLenNat val)
  let oXs' := ng :: rn :: body'
  have hm3Re : (array64 out oXs' ⋆ array64 tmp0 tXs' ⋆ R) m3 := by
    rw [hrnNat] at hm3; exact sbnSlot_join2 out ng rn body' ▸ pull_write_res_back hm3
  have htc := sbnSlotWf_of_trimmed_copy ng tXs' (oXs.drop 2) maxLimbs.toNat (limbLenNat val)
    hmlLe hrnLe htLen hdropL hng01 hngZ (by rw [hval])
  have hoXs'L : oXs'.length = oXs.length := by
    have hbL : body'.length = oXs.length - 2 := by
      rw [List.length_append, List.length_take_of_le htLen, List.length_drop, List.length_drop,
        Nat.add_sub_of_le (Nat.le_trans hrnLe (Nat.le_sub_of_add_le hosLen))]
    rw [List.length_cons, List.length_cons, hbL, Nat.add_comm (oXs.length - 2) 1, Nat.add_assoc,
      Nat.add_comm 1, Nat.sub_add_cancel h2os]
  exact hOk oXs' m3 hoXs'L hm3Re htc.1 (by rw [htc.2, hval])

private theorem sbn_write_res_p {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    {out tmp0 : BitVec 64} {oXs tXs' : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {maxLimbs signBv : BitVec 64} {val : Nat}
    (hmlLe : maxLimbs.toNat ≤ 64) (hosLen : maxLimbs.toNat + 2 ≤ oXs.length)
    (htLen : limbLenNat val ≤ tXs'.length) (htLt : tXs'.length < 2 ^ 58)
    (hval : limbsVal (tXs'.take (limbLenNat val)) = val)
    (hs01 : signBv = 0#64 ∨ signBv = 1#64) (hm : (array64 out oXs ⋆ array64 tmp0 tXs' ⋆ R) m)
    (hFail : Q (0#64, ()) m)
    (hOk : ∀ (oXs' : List (BitVec 64)) (m' : Mem 64), oXs'.length = oXs.length →
      (array64 out oXs' ⋆ array64 tmp0 tXs' ⋆ R) m' → sbnSlotWf oXs' 0 maxLimbs.toNat →
      decodeSbnAt oXs' 0 = (if signBv = 0#64 then Int.ofNat val else -Int.ofNat val) →
      Q (1#64, ()) m')
    {a0 a1 a2 : BitVec 64} (ha0 : a0 = out + BitVec.ofNat 64 (8 * 0))
    (ha1 : a1 = out + BitVec.ofNat 64 (8 * 1)) (ha2 : a2 = out + 16#64) :
    let rn := BitVec.ofNat 64 (limbLenNat val)
    (maxLimbs.ult rn = true → Q (0#64, ()) m) ∧
    (maxLimbs.ult rn = false →
      ∀ Js : Tup Cont [[i64]],
        ((∀ p m1,
            (storeOk m1 i64 a0 ∧
             let m2 := storeMem m1 i64 a0 p.1
             storeOk m2 i64 a1 ∧
             let m3 := storeMem m2 i64 a1 rn
             ∃ (P' : Post []) (E : XPost), Γ "bn_copy" [i64, i64, i64] [] (a2, tmp0, rn, ()) m3
               P' E ∧ (∀ r m', P' r m' → Q (1#64, ()) m') ∧
               (∀ g cs xs m', E g cs xs m' → X g cs xs m')) → Js.1 p m1) ∧ True) →
        ((rn == 0#64) = true → Js.1 (0#64, ()) m) ∧
        ((rn == 0#64) = false → Js.1 (signBv, ()) m)) := by
  intro rn
  have hrnNat : rn.toNat = limbLenNat val :=
    Common.toNat_ofNat_lt64
      (lt64_of_lt59 (Nat.lt_trans (Nat.lt_of_le_of_lt htLen htLt) (by decide)))
  refine wp_ugt_p (fun _ => hFail) fun hrnLe0 =>
    wp_join_p (fun p m1 => m = m1 ∧ p.1 = if limbLenNat val = 0 then 0#64 else signBv) ?_
    (fun Jng hJng => wp_eq_p
      (fun h0 => hJng (0#64, ()) m ⟨rfl, (ite_true_of (hrnNat ▸ congrArg BitVec.toNat h0)).symm⟩)
      (fun hne => hJng (signBv, ()) m ⟨rfl, (ite_false_of fun h0 =>
        hne (by dsimp only [rn]; rw [h0])).symm⟩))
  rintro ⟨ng, ⟨⟩⟩ m1 ⟨rfl, hng⟩; change ng = _ at hng
  have hng01 : ng = 0#64 ∨ ng = 1#64 := by
    rw [hng]; by_cases h : limbLenNat val = 0
    · rw [ite_true_of h]; exact Or.inl rfl
    · rw [ite_false_of h]; exact hs01
  refine sbn_write_body_p hCopy hmlLe hosLen htLen (hrnNat ▸ hrnLe0) hrnNat hval hng01
    (fun hz => by rw [hng, ite_true_of hz]) hm (fun oXs' m' hoL hm' hwf hdec =>
      hOk oXs' m' hoL hm' hwf ?_) ha0 ha1 ha2
  rw [hdec]; by_cases hz : limbLenNat val = 0
  · have hv0 : val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt fun hp =>
      Nat.ne_of_gt (limbLenNat_pos_iff.mpr hp) hz)
    subst hv0; rw [hng, ite_true_of hz, ite_true_of rfl]; exact (ite_self (0 : Int)).symm
  · rw [hng, ite_false_of hz]

private theorem sbn_copy_slot_post (out src : BitVec 64)
    (oXs srcXs : List (BitVec 64)) (R : Mem 64 → Prop) (m3 : Mem 64)
    (ng : BitVec 64) (maxLimbs : Nat)
    (hsLen : 2 + maxLimbs ≤ srcXs.length) (hoLen : maxLimbs + 2 ≤ oXs.length)
    (hmlLe : maxLimbs ≤ 64) (hsnLe : (srcXs.getD 1 0#64).toNat ≤ maxLimbs)
    (hng01 : ng = 0#64 ∨ ng = 1#64) (hngZ : (srcXs.getD 1 0#64).toNat = 0 → ng = 0#64)
    (hsTrim : limbLenNat (limbsVal ((srcXs.drop 2).take (srcXs.getD 1 0#64).toNat)) =
      (srcXs.getD 1 0#64).toNat)
    (hm3 : (array64 (out + 16#64) ((srcXs.drop 2).take (srcXs.getD 1 0#64).toNat ++
        (oXs.drop 2).drop (srcXs.getD 1 0#64).toNat) ⋆ array64 (src + 16#64) (srcXs.drop 2) ⋆
      (array64 out [ng, srcXs.getD 1 0#64] ⋆ array64 src (srcXs.take 2) ⋆ R)) m3) :
    let oXs' := ng :: srcXs.getD 1 0#64 ::
      ((srcXs.drop 2).take (srcXs.getD 1 0#64).toNat ++
        (oXs.drop 2).drop (srcXs.getD 1 0#64).toNat)
    oXs'.length = oXs.length ∧ (array64 src srcXs ⋆ array64 out oXs' ⋆ R) m3 ∧
    sbnSlotWf oXs' 0 maxLimbs ∧ decodeSbnAt oXs' 0 =
      if ng = 0#64 then Int.ofNat (limbsVal ((srcXs.drop 2).take (srcXs.getD 1 0#64).toNat))
      else -Int.ofNat (limbsVal ((srcXs.drop 2).take (srcXs.getD 1 0#64).toNat)) := by
  intro oXs'
  let sn := srcXs.getD 1 0#64
  let body' := (srcXs.drop 2).take sn.toNat ++ (oXs.drop 2).drop sn.toNat
  have h2s : 2 ≤ srcXs.length := Nat.le_trans (Nat.le_add_right 2 _) hsLen
  have h2o : 2 ≤ oXs.length := Nat.le_trans (Nat.le_add_left 2 _) hoLen
  have hm3Re : (array64 src srcXs ⋆ array64 out oXs' ⋆ R) m3 :=
    sbnSlot_split2 src srcXs h2s ▸ sbnSlot_join2 out ng sn body' ▸ pull_slot_copy_rejoin hm3
  have hsnBv : sn = BitVec.ofNat 64 sn.toNat := (Common.bv64_ofNat_toNat sn).symm
  have hsLen' : sn.toNat ≤ (srcXs.drop 2).length :=
    List.length_drop .. ▸ Nat.le_trans hsnLe (Nat.le_sub_of_add_le' hsLen)
  have hoLen' : maxLimbs ≤ (oXs.drop 2).length :=
    List.length_drop .. ▸ Nat.le_sub_of_add_le hoLen
  rcases sbnSlotWf_of_trimmed_copy ng (srcXs.drop 2) (oXs.drop 2) maxLimbs
    sn.toNat hmlLe hsnLe hsLen' hoLen' hng01 hngZ hsTrim with ⟨hwf, hdec⟩
  have hoL' : oXs'.length = oXs.length := by
    have hbL : body'.length = oXs.length - 2 := by
      rw [List.length_append, List.length_take_of_le hsLen', List.length_drop, List.length_drop,
        Nat.add_sub_of_le (Nat.le_trans hsnLe (Nat.le_sub_of_add_le hoLen))]
    change body'.length + 2 = oXs.length; rw [hbL]; exact Nat.sub_add_cancel h2o
  refine ⟨hoL', hm3Re, by dsimp only [oXs', sn, body']; rwa [← hsnBv] at hwf,
    by dsimp only [oXs', sn, body']; rwa [← hsnBv] at hdec⟩

private theorem sbn_decode_ite_of_01 {xs : List (BitVec 64)}
    (h01 : (xs.getD 0 0#64).toNat = 0 ∨ (xs.getD 0 0#64).toNat = 1)
    (hdec : decodeSbnAt xs 0 = if (xs.getD 0 0#64).toNat = 0
      then Int.ofNat (limbsVal ((xs.drop 2).take (xs.getD 1 0#64).toNat))
      else -Int.ofNat (limbsVal ((xs.drop 2).take (xs.getD 1 0#64).toNat))) :
    decodeSbnAt xs 0 = if xs.getD 0 0#64 = 0#64
      then Int.ofNat (limbsVal ((xs.drop 2).take (xs.getD 1 0#64).toNat))
      else -Int.ofNat (limbsVal ((xs.drop 2).take (xs.getD 1 0#64).toNat)) := by
  rw [hdec]; rcases h01 with h0 | h1
  · have h0' : xs.getD 0 0#64 = 0#64 := BitVec.eq_of_toNat_eq h0
    rw [h0, h0']; rfl
  · have h1' : xs.getD 0 0#64 = 1#64 := BitVec.eq_of_toNat_eq h1
    rw [h1, h1']; rw [ite_false_of Nat.one_ne_zero, ite_false_of bv64_1_ne_0]

/-- WP soundness of `sbn_add_signed(a, b, out, tmp0, max_limbs)`. -/
public theorem sbn_add_signed_wp (Γ : Env)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hAdd : Γ.Has "bn_add" bnAddSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec) :
    ∀ xs m Q X, sbnAddSignedSpec xs m Q X → Func.wp Γ sbn_add_signed_body xs m Q X := by
  rintro ⟨a, b, out, tmp0, maxLimbs, ⟨⟩⟩ m Q X hPre
  refine ex5 hPre fun aXs bXs oXs tXs R hC =>
    and12 hC fun _ hmlLe hAWf hBWf hosLen htLen _ _ _ htLt hm hQ => ?_
  rcases decodeSbnAt_eq_of_wf aXs maxLimbs.toNat hAWf with ⟨haNeg01, haLenLe, _, haZ, _, haDec⟩
  rcases decodeSbnAt_eq_of_wf bXs maxLimbs.toNat hBWf with ⟨hbNeg01, hbLenLe, _, hbZ, _, hbDec⟩
  have haLen : 2 + maxLimbs.toNat ≤ aXs.length := Nat.zero_add (2 + maxLimbs.toNat) ▸ hAWf.1
  have hbLen : 2 + maxLimbs.toNat ≤ bXs.length := Nat.zero_add (2 + maxLimbs.toNat) ▸ hBWf.1
  have h2a : 2 ≤ aXs.length := Nat.le_trans (Nat.le_add_right 2 _) haLen
  have h2b : 2 ≤ bXs.length := Nat.le_trans (Nat.le_add_right 2 _) hbLen
  have h2o : 2 ≤ oXs.length := Nat.le_trans (Nat.le_add_left 2 _) hosLen
  let aneg := aXs.getD 0 0#64; let an := aXs.getD 1 0#64
  let bneg := bXs.getD 0 0#64; let bn := bXs.getD 1 0#64
  let aMag := limbsVal ((aXs.drop 2).take an.toNat)
  let bMag := limbsVal ((bXs.drop 2).take bn.toNat)
  have haNegBv : aneg = 0#64 ∨ aneg = 1#64 := bv01_of_toNat haNeg01
  have hbNegBv : bneg = 0#64 ∨ bneg = 1#64 := bv01_of_toNat hbNeg01
  have haDec' : decodeSbnAt aXs 0 = if aneg = 0#64 then Int.ofNat aMag else -Int.ofNat aMag :=
    sbn_decode_ite_of_01 haNeg01 haDec
  have hbDec' : decodeSbnAt bXs 0 = if bneg = 0#64 then Int.ofNat bMag else -Int.ofNat bMag :=
    sbn_decode_ite_of_01 hbNeg01 hbDec
  have haTrim : limbLenNat aMag = an.toNat := limbLenNat_trimmed_of_wf hAWf
  have hbTrim : limbLenNat bMag = bn.toNat := limbLenNat_trimmed_of_wf hBWf
  have haDrop : an.toNat ≤ (aXs.drop 2).length :=
    List.length_drop .. ▸ Nat.le_trans haLenLe (Nat.le_sub_of_add_le' haLen)
  have hbDrop : bn.toNat ≤ (bXs.drop 2).length :=
    List.length_drop .. ▸ Nat.le_trans hbLenLe (Nat.le_sub_of_add_le' hbLen)
  have hoDrop : maxLimbs.toNat ≤ (oXs.drop 2).length :=
    List.length_drop .. ▸ Nat.le_sub_of_add_le hosLen
  have hFail0 : ∀ (oXs' tXs' : List (BitVec 64)) (m' : Mem 64),
      oXs'.length = oXs.length → tXs'.length = tXs.length →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 out oXs' ⋆ array64 tmp0 tXs' ⋆ R) m' →
      Q (0#64, ()) m' :=
    fun o' t' m' hol htl hm' =>
      hQ 0#64 o' t' m' (Or.inl rfl) hol htl hm' (fun h => absurd h bv64_1_ne_0.symm)
  dsimp only [Func.wp, sbn_add_signed_body]
  refine wp_ld_pair_p (addr_mul8_0 a) (addr_mul8_1 a) h2a (sep4_1 hm) <|
    wp_ld_pair_p (addr_mul8_0 b) (addr_mul8_1 b) h2b (sep4_2 hm) <|
    wp_eq_p (fun han0 => ?_) (fun hanNe0 => ?_)
  · refine wp_ugt_p (fun _ => hFail0 oXs tXs m rfl rfl hm) fun _ =>
      wp_join_p (fun p m1 => m = m1 ∧ p.1 = if bn = 0#64 then 0#64 else bneg) ?_
      (fun Jng hJng => wp_eq_p
        (fun hbz => hJng (0#64, ()) m ⟨rfl, (ite_true_of hbz).symm⟩)
        (fun hbnz => hJng (bneg, ()) m ⟨rfl, (ite_false_of hbnz).symm⟩))
    have haVal0 : decodeSbnAt aXs 0 = 0 := by
      change an = 0#64 at han0
      rw [haDec]; change (if aneg.toNat = 0 then Int.ofNat aMag else -Int.ofNat aMag) = 0
      dsimp only [aMag]; rw [han0]; exact ite_self (0 : Int)
    rintro ⟨ng, ⟨⟩⟩ m1 ⟨rfl, hng⟩; change ng = _ at hng
    refine wp_st_pair_p (addr_mul8_0 out) (addr_mul8_1 out) h2o (pull_add_b_copy hm) fun _ hm2 => ?_
    have hm2Sp : (array64 (out + 16#64) (oXs.drop 2) ⋆ array64 (b + 16#64) (bXs.drop 2) ⋆
        (array64 out [ng, bn] ⋆ array64 b (bXs.take 2) ⋆ (array64 a aXs ⋆ array64 tmp0 tXs ⋆ R)))
        _ :=
      pull_slot_copy_split (sbnSlot_join2 out ng bn (oXs.drop 2) ▸ list_set01_eq oXs ng bn h2o ▸
        sbnSlot_split2 b bXs h2b ▸ hm2)
    refine wp_call_p hCopy (mk_bn_copy (Nat.le_trans hbLenLe hoDrop) hbDrop hm2Sp
      fun m3 hm3 => ?_)
    have hng01 : ng = 0#64 ∨ ng = 1#64 := by
      rw [hng]; by_cases h : bn = 0#64
      · rw [ite_true_of h]; exact Or.inl rfl
      · rw [ite_false_of h]; exact hbNegBv
    rcases sbn_copy_slot_post out b oXs bXs (array64 a aXs ⋆ array64 tmp0 tXs ⋆ R) m3 ng
      maxLimbs.toNat hbLen hosLen hmlLe hbLenLe hng01
      (fun hz => by rw [hng, ite_true_of (BitVec.eq_of_toNat_eq hz)]) hbTrim hm3 with
      ⟨hoL, hm3Re, hwf', hdec'⟩
    refine hQ 1#64 _ tXs m3 (Or.inr rfl) hoL rfl (pull_add_b_back hm3Re) (fun _ => ⟨hwf', ?_⟩)
    rw [hdec', haVal0, Int.zero_add, hbDec', hng]; dsimp only [bn, bneg, bMag]
    by_cases hbz : bXs.getD 1 0#64 = 0#64
    · have h0' : bXs.getD 0 0#64 = 0#64 := BitVec.eq_of_toNat_eq (hbZ (by rw [hbz]; rfl))
      rw [ite_true_of hbz, ite_true_of rfl, ite_true_of h0']
    · rw [ite_false_of hbz]
  · refine wp_eq_p (fun hbn0 => ?_) (fun _ => ?_)
    · refine wp_ugt_p (fun _ => hFail0 oXs tXs m rfl rfl hm) fun _ =>
        wp_st_pair_p (addr_mul8_0 out) (addr_mul8_1 out) h2o (pull_add_a_copy hm) fun _ hm2 => ?_
      have hbVal0 : decodeSbnAt bXs 0 = 0 := by
        change bn = 0#64 at hbn0
        rw [hbDec]; change (if bneg.toNat = 0 then Int.ofNat bMag else -Int.ofNat bMag) = 0
        dsimp only [bMag]; rw [hbn0]; exact ite_self (0 : Int)
      have hm2Sp : (array64 (out + 16#64) (oXs.drop 2) ⋆ array64 (a + 16#64) (aXs.drop 2) ⋆
          (array64 out [aneg, an] ⋆ array64 a (aXs.take 2) ⋆
            (array64 b bXs ⋆ array64 tmp0 tXs ⋆ R))) _ :=
        pull_slot_copy_split (sbnSlot_join2 out aneg an (oXs.drop 2) ▸
          list_set01_eq oXs aneg an h2o ▸ sbnSlot_split2 a aXs h2a ▸ hm2)
      refine wp_call_p hCopy (mk_bn_copy (Nat.le_trans haLenLe hoDrop) haDrop hm2Sp
        fun m3 hm3 => ?_)
      rcases sbn_copy_slot_post out a oXs aXs (array64 b bXs ⋆ array64 tmp0 tXs ⋆ R) m3 aneg
        maxLimbs.toNat haLen hosLen hmlLe haLenLe haNegBv
        (fun hz => absurd (BitVec.eq_of_toNat_eq hz) hanNe0) haTrim hm3 with
        ⟨hoL, hm3Re, hwf', hdec'⟩
      exact hQ 1#64 _ tXs m3 (Or.inr rfl) hoL rfl (pull_add_a_back hm3Re)
        (fun _ => ⟨hwf', by rw [hdec', hbVal0, Int.add_zero, haDec']⟩)
    · have hmSplit := sbn_split_2slots_4 a b out tmp0 aXs bXs oXs tXs R m h2a h2b hm
      clear hm
      refine wp_eq_p (fun hsame => ?_) (fun hdiff => ?_)
      · have hmaxLe := Nat.max_le.mpr ⟨haLenLe, hbLenLe⟩
        refine wp_call_p hAdd (mk_bn_add haDrop hbDrop
          (Nat.le_trans (Nat.add_le_add_right hmaxLe 1) htLen)
          (lt64_of_le132 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hmaxLe hmlLe) 1)
            (by decide))) (pull_cmp_sub hmSplit) fun tXs' m1 ht1Len htn1Le hsumVal hm1 => ?_)
        have hm1Full := sbn_rejoin_2slots_4 a b out tmp0 aXs bXs oXs tXs' R m1 h2a h2b
          (pull_sub_to_acc hm1)
        exact sbn_write_res_p hCopy (val := aMag + bMag) hmlLe hosLen (ht1Len ▸ htn1Le)
          (ht1Len ▸ htLt) hsumVal haNegBv (pull4_out_tmp hm1Full)
          (hFail0 oXs tXs' m1 rfl ht1Len hm1Full)
          (fun oXs' m2 ho2Len hm2 hwf hdec => hQ 1#64 oXs' tXs' m2 (Or.inr rfl) ho2Len ht1Len
            (pull4_out_tmp_back hm2) fun _ => ⟨hwf, by
              rw [hdec, haDec', hbDec']; exact (int_add_signed_eq haNegBv hbNegBv).1 hsame⟩)
          (addr_mul8_0 out) (addr_mul8_1 out) rfl
      · refine wp_call_p hCmp (mk_bn_cmp haDrop hbDrop hmSplit
            (wp_eq_p (fun hcmp0 => ?_) (fun hcmpNe0 => ?_)))
        · have heqMag : aMag = bMag := (cmpResult64_eq0_eq aMag bMag).mp hcmp0
          refine wp_st_pair_p (addr_mul8_0 out) (addr_mul8_1 out) h2o (pull_cmp_out hmSplit)
            fun m2 hm2 => ?_
          have hm2Re := sbn_rejoin_2slots_4 a b out tmp0 aXs bXs ((oXs.set 0 0#64).set 1 0#64)
            tXs R m2 h2a h2b (pull_out_back_cmp hm2)
          have hzw := sbnSlotWf_zero_write oXs maxLimbs.toNat (Nat.add_comm _ 2 ▸ hosLen)
          refine hQ 1#64 _ tXs m2 (Or.inr rfl) (len_set (len_set rfl)) rfl hm2Re
            (fun _ => ⟨hzw.1, ?_⟩)
          rw [hzw.2, haDec', hbDec', heqMag]
          have h := (int_add_signed_eq haNegBv hbNegBv).2.1 hdiff (Nat.le_refl bMag)
          rw [Nat.sub_self] at h
          change (if aneg = 0#64 then (0 : Int) else -(0 : Int)) = _ at h
          rw [Int.neg_zero, ite_self (0 : Int)] at h; exact h
        · refine wp_sgt_p (fun hcmpGt => ?_) (fun hcmpLe => ?_)
          · have hgtMag : bMag < aMag := (cmpResult64_gt0_iff aMag bMag).mp hcmpGt
            refine wp_call_p hSub (mk_bn_sub haDrop hbDrop
              (Nat.le_trans haLenLe (Nat.le_trans (Nat.le_succ _) htLen)) (Nat.le_of_lt hgtMag)
              (pull_cmp_sub hmSplit) fun tXs' m1 ht1Len htn1Le hdiffVal hm1 => ?_)
            have hm1Full := sbn_rejoin_2slots_4 a b out tmp0 aXs bXs oXs tXs' R m1 h2a h2b
              (pull_sub_to_acc hm1)
            exact sbn_write_res_p hCopy (val := aMag - bMag) hmlLe hosLen (ht1Len ▸ htn1Le)
              (ht1Len ▸ htLt) hdiffVal haNegBv (pull4_out_tmp hm1Full)
              (hFail0 oXs tXs' m1 rfl ht1Len hm1Full)
              (fun oXs' m2 ho2Len hm2 hwf hdec => hQ 1#64 oXs' tXs' m2 (Or.inr rfl) ho2Len ht1Len
                (pull4_out_tmp_back hm2) fun _ => ⟨hwf, by
                  rw [hdec, haDec', hbDec']
                  exact (int_add_signed_eq haNegBv hbNegBv).2.1 hdiff (Nat.le_of_lt hgtMag)⟩)
              (addr_mul8_0 out) (addr_mul8_1 out) rfl
          · have hltMag : aMag < bMag := lt_of_cmp_not_eq0_not_gt0 hcmpNe0 hcmpLe
            refine wp_call_p hSub (mk_bn_sub hbDrop haDrop
              (Nat.le_trans hbLenLe (Nat.le_trans (Nat.le_succ _) htLen)) (Nat.le_of_lt hltMag)
              (pull_cmp_sub_swap hmSplit) fun tXs' m1 ht1Len htn1Le hdiffVal hm1 => ?_)
            have hm1Full := sbn_rejoin_2slots_4 a b out tmp0 aXs bXs oXs tXs' R m1 h2a h2b
              (pull_sub_swap_to_acc hm1)
            exact sbn_write_res_p hCopy (val := bMag - aMag) hmlLe hosLen (ht1Len ▸ htn1Le)
              (ht1Len ▸ htLt) hdiffVal hbNegBv (pull4_out_tmp hm1Full)
              (hFail0 oXs tXs' m1 rfl ht1Len hm1Full)
              (fun oXs' m2 ho2Len hm2 hwf hdec => hQ 1#64 oXs' tXs' m2 (Or.inr rfl) ho2Len ht1Len
                (pull4_out_tmp_back hm2) fun _ => ⟨hwf, by
                  rw [hdec, haDec', hbDec']
                  exact (int_add_signed_eq haNegBv hbNegBv).2.2 hdiff (Nat.le_of_lt hltMag)⟩)
              (addr_mul8_0 out) (addr_mul8_1 out) rfl

/-! ## 5. `sbn_mul_acc_wp`, `sbn_finish_wp`, `sbn_finish_mod_wp` -/

private theorem sbn_mul_acc_split_wa {acc wSlot aSlot tmp0 tmp1 : BitVec 64}
    {accXs wXs aXs t0Xs t1Xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hwLen : 2 ≤ wXs.length) (haLen : 2 ≤ aXs.length)
    (hm : (array64 acc accXs ⋆ array64 wSlot wXs ⋆ array64 aSlot aXs ⋆
      array64 tmp0 t0Xs ⋆ array64 tmp1 t1Xs ⋆ R) m) :
    (array64 (wSlot + 16#64) (wXs.drop 2) ⋆ array64 (aSlot + 16#64) (aXs.drop 2) ⋆
      array64 tmp0 t0Xs ⋆
      (array64 wSlot (wXs.take 2) ⋆ array64 aSlot (aXs.take 2) ⋆ array64 acc accXs ⋆
        array64 tmp1 t1Xs ⋆ R)) m := by
  rw [sbnSlot_split2 wSlot wXs hwLen, sbnSlot_split2 aSlot aXs haLen] at hm; fperm hm

private theorem sbn_mul_acc_rejoin_wa {acc wSlot aSlot tmp0 tmp1 : BitVec 64}
    {accXs wXs aXs t0Xs' t1Xs : List (BitVec 64)} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hwLen : 2 ≤ wXs.length) (haLen : 2 ≤ aXs.length)
    (hm1 : (array64 (wSlot + 16#64) (wXs.drop 2) ⋆ array64 (aSlot + 16#64) (aXs.drop 2) ⋆
      array64 tmp0 t0Xs' ⋆
      (array64 wSlot (wXs.take 2) ⋆ array64 aSlot (aXs.take 2) ⋆ array64 acc accXs ⋆
        array64 tmp1 t1Xs ⋆ R)) m1) :
    (array64 acc accXs ⋆ array64 wSlot wXs ⋆ array64 aSlot aXs ⋆
      array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs ⋆ R) m1 := by
  rw [sbnSlot_split2 wSlot wXs hwLen, sbnSlot_split2 aSlot aXs haLen]; fperm hm1

private theorem accBn_split_side_eq (isPos : Bool) (acc : BitVec 64) (accXs : List (BitVec 64))
    (cap : Nat) (hacc : 2 * (cap + 1) ≤ accXs.length) (F : Mem 64 → Prop) :
    let pLen0 := accXs[0]'(acc_idx0_lt hacc)
    let pBody0 := (accXs.drop 1).take cap
    let nLen0 := accXs[cap + 1]'(acc_idxc1_lt hacc)
    let nBody0 := (accXs.drop (cap + 2)).take cap
    let tail0 := accXs.drop (2 * (cap + 1))
    let sideIdx := if isPos then 0 else cap + 1
    let otherIdx := if isPos then cap + 1 else 0
    (array64 acc accXs ⋆ F) =
    (array64 (acc + BitVec.ofNat 64 (8 * (sideIdx + 1))) (if isPos then pBody0 else nBody0) ⋆
      ((cell64 (acc + BitVec.ofNat 64 (8 * sideIdx)) (if isPos then pLen0 else nLen0) ⋆
        (cell64 (acc + BitVec.ofNat 64 (8 * otherIdx)) (if isPos then nLen0 else pLen0) ⋆
        array64 (acc + BitVec.ofNat 64 (8 * (otherIdx + 1))) (if isPos then nBody0 else pBody0) ⋆
        array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap + 1)))) tail0)) ⋆ F)) := by
  rw [accBn_split acc accXs cap hacc]
  cases isPos
  · simp only [Bool.false_eq_true, ↓reduceIte, show (0 : Nat) + 1 = 1 by rfl,
      show 8 * 0 = 0 from rfl, BitVec.add_zero, show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  · simp only [↓reduceIte, show (0 : Nat) + 1 = 1 by rfl, show 8 * 0 = 0 from rfl, BitVec.add_zero,
      show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem accBn_rejoin_side_upd (isPos : Bool) (acc pLen0 nLen0 newLen : BitVec 64)
    (pBody0 nBody0 body' tail0 : List (BitVec 64)) (cap : Nat) (F : Mem 64 → Prop) (m : Mem 64)
    (hpB : pBody0.length = cap) (hnB : nBody0.length = cap) (hb' : body'.length = cap)
    (hm : (cell64 (acc + BitVec.ofNat 64 (8 * (if isPos then 0 else cap + 1))) newLen ⋆
      array64 (acc + BitVec.ofNat 64 (8 * ((if isPos then 0 else cap + 1) + 1))) body' ⋆
      (cell64 (acc + BitVec.ofNat 64 (8 * (if isPos then cap + 1 else 0)))
        (if isPos then nLen0 else pLen0) ⋆
      array64 (acc + BitVec.ofNat 64 (8 * ((if isPos then cap + 1 else 0) + 1)))
        (if isPos then nBody0 else pBody0) ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap + 1)))) tail0) ⋆ F) m) :
    (array64 acc (if isPos then newLen :: body' ++ nLen0 :: nBody0 ++ tail0
      else pLen0 :: pBody0 ++ newLen :: body' ++ tail0) ⋆ F) m := by
  cases isPos
  · simp only [Bool.false_eq_true, ↓reduceIte, show (0 : Nat) + 1 = 1 by rfl,
      show 8 * 0 = 0 from rfl, BitVec.add_zero, show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl]
      at hm ⊢
    rw [← accBn_join acc pLen0 newLen pBody0 body' tail0 cap hpB hb']; fperm hm
  · simp only [↓reduceIte, show (0 : Nat) + 1 = 1 by rfl, show 8 * 0 = 0 from rfl,
      BitVec.add_zero, show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl] at hm ⊢
    rw [← accBn_join acc newLen nLen0 body' nBody0 tail0 cap hb' hnB]; fperm hm

private theorem accBn_upd_wf_val (isPos : Bool) (pLen0 nLen0 newLen : BitVec 64)
    (pBody0 nBody0 src tail0 : List (BitVec 64)) (cap accLen : Nat)
    (hpB : pBody0.length = cap) (hnB : nBody0.length = cap)
    (hpLe : pLen0.toNat ≤ cap) (hnLe : nLen0.toNat ≤ cap)
    (hnewLen : newLen.toNat ≤ cap) (hsrc : newLen.toNat ≤ src.length)
    (htail : tail0.length = accLen - 2 * (cap + 1)) (haccBnd : 2 * (cap + 1) ≤ accLen) :
    let sideBody := if isPos then pBody0 else nBody0
    let body' := src.take newLen.toNat ++ sideBody.drop newLen.toNat
    let accXs' := if isPos then newLen :: body' ++ nLen0 :: nBody0 ++ tail0
      else pLen0 :: pBody0 ++ newLen :: body' ++ tail0
    body'.length = cap ∧ accXs'.length = accLen ∧ accBnWf accXs' 0 cap ∧
    accBnVal accXs' 0 cap =
      (if isPos then
        Int.ofNat (limbsVal (src.take newLen.toNat)) -
          Int.ofNat (limbsVal (nBody0.take nLen0.toNat))
      else
        Int.ofNat (limbsVal (pBody0.take pLen0.toNat)) -
          Int.ofNat (limbsVal (src.take newLen.toNat))) := by
  intro sideBody body' accXs'
  have hb' : body'.length = cap := by
    have hsb : sideBody.length = cap := by
      cases isPos
      · exact hnB
      · exact hpB
    rw [show body'.length = newLen.toNat + (cap - newLen.toNat) by
      rw [List.length_append, List.length_take_of_le hsrc, List.length_drop, hsb]]
    exact Nat.add_sub_of_le hnewLen
  have hlen' : accXs'.length = accLen := by
    have hsum : ∀ l1 l2 : List (BitVec 64), l1.length = cap → l2.length = cap →
        ∀ a b : BitVec 64, (a :: l1 ++ b :: l2 ++ tail0).length = accLen :=
        fun l1 l2 hl1 hl2 _ _ => by
      rw [List.length_append, List.length_append, List.length_cons, List.length_cons, hl1, hl2,
        htail, show cap + 1 + (cap + 1) = 2 * (cap + 1) from (Nat.two_mul (cap + 1)).symm]
      exact Nat.add_sub_of_le haccBnd
    cases isPos
    · exact hsum pBody0 body' hpB hb' pLen0 newLen
    · exact hsum body' nBody0 hb' hnB newLen nLen0
  have htake : body'.take newLen.toNat = src.take newLen.toNat := by
    dsimp only [body']
    rw [List.take_append_of_le_length (by rw [List.length_take_of_le hsrc]; exact Nat.le_refl _),
      List.take_take, Nat.min_self]
  cases isPos
  · refine ⟨hb', hlen', accBnWf_of_parts pLen0 newLen pBody0 body' tail0 cap hpB hb' hpLe hnewLen,
      ?_⟩
    change accBnVal (pLen0 :: pBody0 ++ newLen :: body' ++ tail0) 0 cap = _
    rw [accBnVal_of_parts pLen0 newLen pBody0 body' tail0 cap hpB hb' hpLe hnewLen, htake]; rfl
  · refine ⟨hb', hlen', accBnWf_of_parts newLen nLen0 body' nBody0 tail0 cap hb' hnB hnewLen hnLe,
      ?_⟩
    change accBnVal (newLen :: body' ++ nLen0 :: nBody0 ++ tail0) 0 cap = _
    rw [accBnVal_of_parts newLen nLen0 body' nBody0 tail0 cap hb' hnB hnewLen hnLe, htake]; rfl

private theorem sbn_finish_mod_acc_val0 (accXs : List (BitVec 64)) (cap : BitVec 64)
    (hAccLen : 0 + 2 * (cap.toNat + 1) ≤ accXs.length)
    (hpLenLe : (accXs[0]'(acc_idx0_lt0 hAccLen)).toNat ≤ cap.toNat)
    (hnLenLe : (accXs[cap.toNat + 1]'(acc_idxc1_lt0 hAccLen)).toNat ≤ cap.toNat) :
    accBnVal accXs 0 cap.toNat =
      Int.ofNat (limbsVal (((accXs.drop 1).take cap.toNat).take
        (accXs[0]'(acc_idx0_lt0 hAccLen)).toNat)) -
      Int.ofNat (limbsVal (((accXs.drop (cap.toNat + 2)).take cap.toNat).take
        (accXs[cap.toNat + 1]'(acc_idxc1_lt0 hAccLen)).toNat)) := by
  unfold accBnVal
  have h0 : accXs.getD 0 0#64 = accXs[0]'(acc_idx0_lt0 hAccLen) :=
    getD0_eq_getElem accXs 0 (acc_idx0_lt0 hAccLen)
  have h1 : accXs.getD (0 + cap.toNat + 1) 0#64 = accXs[cap.toNat + 1]'(acc_idxc1_lt0 hAccLen) := by
    rw [Nat.zero_add]; exact getD0_eq_getElem accXs (cap.toNat + 1) (acc_idxc1_lt0 hAccLen)
  rw [h0, h1]
  simp only [Nat.zero_add, List.take_take, Nat.min_eq_left hpLenLe, Nat.min_eq_left hnLenLe]

/-- WP soundness of `sbn_mul_acc(acc_slot, w_slot, a_slot, tmp0, tmp1, cap)`. -/
public theorem sbn_mul_acc_wp (Γ : Env)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hAdd : Γ.Has "bn_add" bnAddSpec)
    (hMul : Γ.Has "bn_mul" bnMulSpec) :
    ∀ xs m Q X, sbnMulAccSpec xs m Q X → Func.wp Γ sbn_mul_acc_body xs m Q X := by
  rintro ⟨acc, wSlot, aSlot, tmp0, tmp1, cap, ⟨⟩⟩ m Q X hPre
  refine ex7 hPre fun accXs wXs aXs t0Xs t1Xs maxLimbs R hC =>
    and15 hC fun _ hmlLe hcapEq hAccWf hWWf hAWf ht0Len ht1Len _ _ _ _ ht1Lt hm hQ => ?_
  rcases decodeSbnAt_eq_of_wf wXs maxLimbs hWWf with ⟨hwNeg01, hwLenLe, hwBlen, _, _, hwDec⟩
  rcases decodeSbnAt_eq_of_wf aXs maxLimbs hAWf with ⟨haNeg01, haLenLe, haBlen, _, _, haDec⟩
  rcases hAccWf with ⟨hAccLen, hpnLe, hnnLe⟩
  have h2w : 2 ≤ wXs.length := Nat.le_trans (Nat.le_add_right 2 _) hwBlen
  have h2a : 2 ≤ aXs.length := Nat.le_trans (Nat.le_add_right 2 _) haBlen
  have hcap130 : cap.toNat ≤ 130 := sbn_cap_le130 hmlLe hcapEq
  have hacc2c : 2 * (cap.toNat + 1) ≤ accXs.length := Nat.zero_add (2 * (cap.toNat + 1)) ▸ hAccLen
  let wneg := wXs.getD 0 0#64; let wn := wXs.getD 1 0#64
  let aneg := aXs.getD 0 0#64; let an := aXs.getD 1 0#64
  let wMag := limbsVal ((wXs.drop 2).take wn.toNat)
  let aMag := limbsVal ((aXs.drop 2).take an.toNat)
  have hwNegBv : wneg = 0#64 ∨ wneg = 1#64 := bv01_of_toNat hwNeg01
  have haNegBv : aneg = 0#64 ∨ aneg = 1#64 := bv01_of_toNat haNeg01
  have hFail0 : ∀ (acc' t0' t1' : List (BitVec 64)) (m' : Mem 64),
      acc'.length = accXs.length → t0'.length = t0Xs.length → t1'.length = t1Xs.length →
      (array64 acc acc' ⋆ array64 wSlot wXs ⋆ array64 aSlot aXs ⋆
        array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ R) m' → Q (0#64, ()) m' :=
    fun a' t0' t1' m' hal ht0l ht1l hm' =>
      hQ 0#64 a' t0' t1' m' (Or.inl rfl) hal ht0l ht1l hm' (fun h => absurd h bv64_1_ne_0.symm)
  dsimp only [Func.wp, sbn_mul_acc_body]
  refine wp_ld_p (addr_mul8_1 wSlot) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) h2w) (sep5_2 hm) <|
    wp_ld_p (addr_mul8_1 aSlot) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) h2a) (sep5_3 hm) <|
    wp_eq_p (fun hwn0 => ?_) (fun _ => wp_eq_p (fun han0 => ?_) (fun _ => ?_))
  · have hwv0 : decodeSbnAt wXs 0 = 0 := by
      change wn = 0#64 at hwn0
      rw [hwDec]; change (if wneg.toNat = 0 then Int.ofNat wMag else -Int.ofNat wMag) = 0
      dsimp only [wMag]; rw [hwn0]; exact ite_self (0 : Int)
    exact hQ 1#64 accXs t0Xs t1Xs m (Or.inr rfl) rfl rfl rfl hm
      (fun _ => ⟨⟨hAccLen, hpnLe, hnnLe⟩, by rw [hwv0, Int.zero_mul, Int.add_zero]⟩)
  · have hav0 : decodeSbnAt aXs 0 = 0 := by
      change an = 0#64 at han0
      rw [haDec]; change (if aneg.toNat = 0 then Int.ofNat aMag else -Int.ofNat aMag) = 0
      dsimp only [aMag]; rw [han0]; exact ite_self (0 : Int)
    exact hQ 1#64 accXs t0Xs t1Xs m (Or.inr rfl) rfl rfl rfl hm
      (fun _ => ⟨⟨hAccLen, hpnLe, hnnLe⟩, by rw [hav0, Int.mul_zero, Int.add_zero]⟩)
  · refine wp_ugt_p (fun _ => hFail0 accXs t0Xs t1Xs m rfl rfl rfl hm) fun _ => ?_
    have hwaLe : wn.toNat + an.toNat ≤ cap.toNat :=
      hcapEq.symm ▸ Nat.le_trans (Nat.add_le_add hwLenLe haLenLe)
        (Nat.two_mul maxLimbs ▸ Nat.le_add_right _ 2)
    have hwDrop : wn.toNat ≤ (wXs.drop 2).length :=
      List.length_drop .. ▸ Nat.le_trans hwLenLe (Nat.le_sub_of_add_le' hwBlen)
    have haDrop : an.toNat ≤ (aXs.drop 2).length :=
      List.length_drop .. ▸ Nat.le_trans haLenLe (Nat.le_sub_of_add_le' haBlen)
    refine wp_call_p hMul (mk_bn_mul hwDrop haDrop
      (Nat.le_trans hwaLe (Nat.le_trans (Nat.le_add_right _ 2) ht0Len))
      (lt64_of_le132 (Nat.le_trans hwaLe (Nat.le_trans hcap130 (by decide))))
      (sbn_mul_acc_split_wa h2w h2a hm) fun t0Xs' m1 ht0'Len hpnLeT0 hprodVal hm1 => ?_)
    have hm1Re := sbn_mul_acc_rejoin_wa h2w h2a hm1
    clear hm hm1; let pn := limbLenNat (wMag * aMag)
    have hpnLeCap : pn ≤ cap.toNat := by
      have h1 : wMag < 2 ^ (64 * wn.toNat) :=
        List.length_take_of_le hwDrop ▸ limbsVal_lt_pow ((wXs.drop 2).take wn.toNat)
      have h2 : aMag < 2 ^ (64 * an.toNat) :=
        List.length_take_of_le haDrop ▸ limbsVal_lt_pow ((aXs.drop 2).take an.toNat)
      exact Nat.le_trans (limbLenNat_le_of_lt_pow_lia
        (Nat.mul_add 64 wn.toNat an.toNat ▸ Nat.pow_add 2 _ _ ▸ Nat.mul_lt_mul'' h1 h2)) hwaLe
    have hpnNat : (BitVec.ofNat 64 pn).toNat = pn :=
      Common.toNat_ofNat_lt64
        (lt64_of_le132 (Nat.le_trans hpnLeCap (Nat.le_trans hcap130 (by decide))))
    refine wp_eq_p (fun hpnBv0 => ?_) (fun _ => ?_)
    · have hpn0 : pn = 0 := hpnNat ▸ congrArg BitVec.toNat hpnBv0
      have hmul0 : wMag * aMag = 0 := by
        cases h : wMag * aMag with
        | zero => rfl
        | succ k =>
          exact absurd (by dsimp only [pn] at hpn0; rw [h] at hpn0; exact hpn0)
            (Nat.ne_of_gt (limbLenNat_pos_iff.mpr (Nat.zero_lt_succ k)))
      have hprodInt : decodeSbnAt wXs 0 * decodeSbnAt aXs 0 = 0 := by
        rw [hwDec, haDec]; exact sbn_mul_zero_eq hwNegBv haNegBv hmul0
      exact hQ 1#64 accXs t0Xs' t1Xs m1 (Or.inr rfl) rfl ht0'Len rfl hm1Re
        (fun _ => ⟨⟨hAccLen, hpnLe, hnnLe⟩, by rw [hprodInt, Int.add_zero]⟩)
    · have h0acc : 0 < accXs.length := acc_idx0_lt hacc2c
      have hc1acc : cap.toNat + 1 < accXs.length := acc_idxc1_lt hacc2c
      let pLen0 := accXs[0]'h0acc; let pBody0 := (accXs.drop 1).take cap.toNat
      let nLen0 := accXs[cap.toNat + 1]'hc1acc
      let nBody0 := (accXs.drop (cap.toNat + 2)).take cap.toNat
      let tail0 := accXs.drop (2 * (cap.toNat + 1))
      obtain ⟨hpBLen, hnBLen⟩ := acc_body_lens hacc2c
      have hp0Le : pLen0.toNat ≤ cap.toNat := by rwa [getD0_eq_getElem accXs 0 h0acc] at hpnLe
      have hn0Le : nLen0.toNat ≤ cap.toNat := by
        rw [Nat.zero_add] at hnnLe; rwa [getD0_eq_getElem accXs (cap.toNat + 1) hc1acc] at hnnLe
      have hAccVal0 : accBnVal accXs 0 cap.toNat =
          Int.ofNat (limbsVal (pBody0.take pLen0.toNat)) -
            Int.ofNat (limbsVal (nBody0.take nLen0.toNat)) :=
        sbn_finish_mod_acc_val0 accXs cap hAccLen hp0Le hn0Le
      refine wp_ld_p (addr_mul8_0 wSlot) (Nat.lt_of_lt_of_le Nat.zero_lt_two h2w) (sep5_2 hm1Re) <|
        wp_ld_p (addr_mul8_0 aSlot) (Nat.lt_of_lt_of_le Nat.zero_lt_two h2a) (sep5_3 hm1Re) <|
        wp_join_p
        (fun p m2 => m1 = m2 ∧ p.1 = if (wneg ^^^ aneg) = 0#64 then 0#64 else cap + 1#64) ?_
        (fun Jd hJd => wp_eq_p
          (fun h0 => hJd (0#64, ()) m1 ⟨rfl, (ite_true_of h0).symm⟩)
          (fun hne => hJd (cap + 1#64, ()) m1 ⟨rfl, (ite_false_of hne).symm⟩))
      rintro ⟨doff, ⟨⟩⟩ m2 ⟨rfl, hdoff⟩; change doff = _ at hdoff
      let isPos := decide ((wneg ^^^ aneg) = 0#64)
      let sideIdx := if isPos then 0 else cap.toNat + 1
      let sideLen := if isPos then pLen0 else nLen0
      let sideBody := if isPos then pBody0 else nBody0
      rcases (show doff.toNat = sideIdx ∧
          acc + doff * 8 = acc + BitVec.ofNat 64 (8 * sideIdx) ∧
          acc + doff * 8 + (1 : BitVec 64) * 8 = acc + BitVec.ofNat 64 (8 * (sideIdx + 1)) by
        by_cases hsign : wneg ^^^ aneg = 0#64
        · simp only [isPos, sideIdx, hdoff, hsign, decide_true, ↓reduceIte]
          exact ⟨rfl, by rw [BitVec.zero_mul, BitVec.add_zero],
            by rw [BitVec.zero_mul, BitVec.add_zero]; rfl⟩
        · simp only [isPos, sideIdx, hdoff, hsign, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hc1 : (cap + 1#64).toNat = cap.toNat + 1 :=
            bv64_add1_toNat cap (lt64_of_le132 (Nat.le_trans (Nat.add_le_add_right hcap130 1)
              (by decide)))
          exact ⟨hc1, Common.addr_mul8 acc (cap + 1#64) (cap.toNat + 1) hc1,
            acc_addr_n2 acc cap hcap130⟩) with ⟨hdoffNat, hcellPtr, hbodyPtr⟩
      have hprodSide : decodeSbnAt wXs 0 * decodeSbnAt aXs 0 =
          if isPos then Int.ofNat (wMag * aMag) else -Int.ofNat (wMag * aMag) := by
        rw [hwDec, haDec]; exact sbn_mul_sign_eq hwNegBv haNegBv
      have hsideBLen : sideBody.length = cap.toNat := by
        cases hps : isPos <;> simp only [sideBody, hps, Bool.false_eq_true, ↓reduceIte]
        · exact hnBLen
        · exact hpBLen
      have hsideLe : sideLen.toNat ≤ cap.toNat := by
        cases hps : isPos <;> simp only [sideLen, hps, Bool.false_eq_true, ↓reduceIte]
        · exact hn0Le
        · exact hp0Le
      have hSideBnd : sideIdx < accXs.length := by
        cases hps : isPos <;> simp only [sideIdx, hps, Bool.false_eq_true, ↓reduceIte]
        · exact hc1acc
        · exact h0acc
      have hSideElem : accXs[sideIdx]'hSideBnd = sideLen := by
        cases hps : isPos <;>
          simp only [sideIdx, sideLen, hps, Bool.false_eq_true, ↓reduceIte] <;> rfl
      have hAccSplit := accBn_split_side_eq isPos acc accXs cap.toNat hacc2c
        (array64 wSlot wXs ⋆ array64 aSlot aXs ⋆ array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs ⋆ R) ▸
        sep5_1 hm1Re
      refine wp_ld_elem_p (Common.addr_mul8 acc doff sideIdx hdoffNat) hSideBnd (sep5_1 hm1Re) ?_
      rw [hSideElem]; clear hm1Re
      have hmaxLe := Nat.max_le.mpr ⟨hsideLe, hpnLeCap⟩
      refine wp_call_p_vs hAdd
        (acc + BitVec.ofNat 64 (8 * (sideIdx + 1)), sideLen, tmp0, BitVec.ofNat 64 pn, tmp1, ())
        (mk_bn_add (hsideBLen.symm ▸ hsideLe) (hpnNat.symm ▸ ht0'Len ▸ hpnLeT0)
          (hpnNat.symm ▸ Nat.le_trans (Nat.add_le_add_right hmaxLe 1)
            (Nat.le_trans (Nat.add_le_add_left (Nat.le_succ 1) _) ht1Len))
          (hpnNat.symm ▸ lt64_of_le132 (Nat.le_trans (Nat.add_le_add_right
            (Nat.le_trans hmaxLe hcap130) 1) (by decide)))
          (pull_mul_add_in hAccSplit) fun t1Xs' m2 ht1'Len hrnLeT1 hsumS hm2 => ?_)
        (by dsimp only [vals, Tup.map, lift2, i64, Arg.val]; rw [hbodyPtr])
      clear hAccSplit
      change limbsVal (t0Xs'.take pn) = wMag * aMag at hprodVal
      let sSum := limbsVal (sideBody.take sideLen.toNat) + wMag * aMag
      have hsSumEq : limbsVal (sideBody.take sideLen.toNat) +
          limbsVal (t0Xs'.take (BitVec.ofNat 64 pn).toNat) = sSum := by rw [hpnNat, hprodVal]
      rw [hsSumEq] at hrnLeT1 hsumS ⊢
      refine wp_ugt_p
        (fun _ => hFail0 accXs t0Xs' t1Xs' m2 rfl ht0'Len ht1'Len
          (pull_5_re ((accBn_split_side_eq isPos acc accXs cap.toNat hacc2c _).symm ▸
            pull_mul_add_back hm2)))
        fun hrnLe0 => ?_
      have hrnNat : (BitVec.ofNat 64 (limbLenNat sSum)).toNat = limbLenNat sSum :=
        Common.toNat_ofNat_lt64 (lt64_of_lt59 (Nat.lt_trans (Nat.lt_of_le_of_lt hrnLeT1 ht1Lt)
          (by decide)))
      have hrnLeCap : limbLenNat sSum ≤ cap.toNat := hrnNat ▸ hrnLe0
      refine wp_call_p_vs hCopy
        (acc + BitVec.ofNat 64 (8 * (sideIdx + 1)), tmp1, BitVec.ofNat 64 (limbLenNat sSum), ())
        (mk_bn_copy (hsideBLen.symm ▸ hrnNat.symm ▸ hrnLeCap)
          (hrnNat.symm ▸ ht1'Len ▸ hrnLeT1) (pull_mul_copy_in hm2) fun m3 hm3 => ?_)
        (by dsimp only [vals, Tup.map, lift2, i64, Arg.val]; rw [hbodyPtr])
      clear hm2
      refine wp_st_cell_p (v0 := sideLen) (hcellPtr ▸ pull_mul_cell_in hm3) fun m4 hm4 => ?_
      let newLen := BitVec.ofNat 64 (limbLenNat sSum)
      let body' := t1Xs'.take newLen.toNat ++ sideBody.drop newLen.toNat
      let accXs' := if isPos then newLen :: body' ++ nLen0 :: nBody0 ++ tail0
        else pLen0 :: pBody0 ++ newLen :: body' ++ tail0
      have hupd := accBn_upd_wf_val isPos pLen0 nLen0 newLen pBody0 nBody0 t1Xs' tail0 cap.toNat
        accXs.length hpBLen hnBLen hp0Le hn0Le (hrnNat.symm ▸ hrnLeCap)
        (hrnNat.symm ▸ ht1'Len ▸ hrnLeT1) (List.length_drop ..) hacc2c
      have hm4Re : (array64 acc accXs' ⋆ array64 wSlot wXs ⋆ array64 aSlot aXs ⋆
          array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs' ⋆ R) m4 :=
        pull_5_re (accBn_rejoin_side_upd isPos acc pLen0 nLen0 newLen pBody0 nBody0 body' tail0
          cap.toNat _ m4 hpBLen hnBLen hupd.1 (pull_mul_cell_out (hcellPtr ▸ hm4)))
      refine hQ 1#64 accXs' t0Xs' t1Xs' m4 (Or.inr rfl) hupd.2.1 ht0'Len ht1'Len hm4Re
        (fun _ => ⟨hupd.2.2.1, ?_⟩)
      rw [hupd.2.2.2, hAccVal0, hprodSide, show limbsVal (t1Xs'.take newLen.toNat) = sSum by
        dsimp only [newLen]; rw [hrnNat, hsumS]]
      dsimp only [sSum, sideBody, sideLen]
      cases isPos
      · simp only [Bool.false_eq_true, ↓reduceIte]
        change Int.ofNat _ - (Int.ofNat _ + Int.ofNat _) = _
        rw [Int.sub_eq_add_neg, Int.neg_add, Int.sub_eq_add_neg, Int.add_assoc]
      · simp only [↓reduceIte]
        change (Int.ofNat _ + Int.ofNat _) - Int.ofNat _ = _
        rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_right_comm]

private theorem sbn_acc_split_eq {acc cap : BitVec 64} {accXs : List (BitVec 64)}
    (hAccLen : 0 + 2 * (cap.toNat + 1) ≤ accXs.length) :
    array64 acc accXs =
      (array64 (acc + 8#64) ((accXs.drop 1).take cap.toNat) ⋆
        array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2)))
          ((accXs.drop (cap.toNat + 2)).take cap.toNat) ⋆
        (cell64 acc (accXs[0]'(acc_idx0_lt0 hAccLen)) ⋆
          cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1)))
            (accXs[cap.toNat + 1]'(acc_idxc1_lt0 hAccLen)) ⋆
          array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1))))
            (accXs.drop (2 * (cap.toNat + 1))))) := by
  rw [accBn_split acc accXs cap.toNat (Nat.zero_add (2 * (cap.toNat + 1)) ▸ hAccLen)]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem sbn_acc_rejoin_frame {acc cap : BitVec 64} {accXs : List (BitVec 64)}
    {F : Mem 64 → Prop} {m : Mem 64} (hAccLen : 0 + 2 * (cap.toNat + 1) ≤ accXs.length)
    (hm : (array64 (acc + 8#64) ((accXs.drop 1).take cap.toNat) ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2)))
        ((accXs.drop (cap.toNat + 2)).take cap.toNat) ⋆
      ((cell64 acc (accXs[0]'(acc_idx0_lt0 hAccLen)) ⋆
        cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1)))
          (accXs[cap.toNat + 1]'(acc_idxc1_lt0 hAccLen)) ⋆
        array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1))))
          (accXs.drop (2 * (cap.toNat + 1)))) ⋆ F)) m) :
    (array64 acc accXs ⋆ F) m := by
  rw [sbn_acc_split_eq hAccLen]; simp only [sep_assoc] at hm ⊢; exact hm

private theorem sbn_acc_split_frame {acc cap : BitVec 64} {accXs : List (BitVec 64)}
    {F : Mem 64 → Prop} {m : Mem 64} (hAccLen : 0 + 2 * (cap.toNat + 1) ≤ accXs.length)
    (hm : (array64 acc accXs ⋆ F) m) :
    (array64 (acc + 8#64) ((accXs.drop 1).take cap.toNat) ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2)))
        ((accXs.drop (cap.toNat + 2)).take cap.toNat) ⋆
      ((cell64 acc (accXs[0]'(acc_idx0_lt0 hAccLen)) ⋆
        cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1)))
          (accXs[cap.toNat + 1]'(acc_idxc1_lt0 hAccLen)) ⋆
        array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1))))
          (accXs.drop (2 * (cap.toNat + 1)))) ⋆ F)) m := by
  rw [sbn_acc_split_eq hAccLen] at hm; simp only [sep_assoc] at hm ⊢; exact hm

private theorem sbn_write_nz_p {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    {out tmp0 : BitVec 64} {oXs t0Xs' : List (BitVec 64)} {F : Mem 64 → Prop} {m1 : Mem 64}
    {maxLimbs : BitVec 64} (signBv : BitVec 64) (diffVal : Nat)
    (hmlLe : maxLimbs.toNat ≤ 64) (hosLen : maxLimbs.toNat + 2 ≤ oXs.length)
    (ht0Len' : limbLenNat diffVal ≤ t0Xs'.length) (ht0Lt : t0Xs'.length < 2 ^ 58)
    (hdiffVal : limbsVal (t0Xs'.take (limbLenNat diffVal)) = diffVal)
    (hs01 : signBv = 0#64 ∨ signBv = 1#64) (hdiffPos : 0 < diffVal)
    (hm1 : (array64 out oXs ⋆ array64 tmp0 t0Xs' ⋆ F) m1)
    (hFail : Q (0#64, ()) m1)
    (hOk : ∀ (oXs' : List (BitVec 64)) (m4 : Mem 64), oXs'.length = oXs.length →
      (array64 out oXs' ⋆ array64 tmp0 t0Xs' ⋆ F) m4 →
      sbnSlotWf oXs' 0 maxLimbs.toNat →
      decodeSbnAt oXs' 0 =
        (if signBv = 0#64 then Int.ofNat diffVal else -Int.ofNat diffVal) →
      Q (1#64, ()) m4)
    {a0 a1 a2 : BitVec 64} (ha0 : a0 = out + BitVec.ofNat 64 (8 * 0))
    (ha1 : a1 = out + BitVec.ofNat 64 (8 * 1)) (ha2 : a2 = out + 16#64) :
    let rn := BitVec.ofNat 64 (limbLenNat diffVal)
    (maxLimbs.ult rn = true → Q (0#64, ()) m1) ∧
    (maxLimbs.ult rn = false →
      storeOk m1 i64 a0 ∧
      let m2 := storeMem m1 i64 a0 signBv
      storeOk m2 i64 a1 ∧
      let m3 := storeMem m2 i64 a1 rn
      ∃ (P' : Post []) (E : XPost), Γ "bn_copy" [i64, i64, i64] [] (a2, tmp0, rn, ()) m3 P' E ∧
        (∀ r m', P' r m' → Q (1#64, ()) m') ∧ (∀ g cs xs m', E g cs xs m' → X g cs xs m')) := by
  intro rn
  have hrnNat : rn.toNat = limbLenNat diffVal := Common.toNat_ofNat_lt64
    (lt64_of_lt59 (Nat.lt_trans (Nat.lt_of_le_of_lt ht0Len' ht0Lt) (by decide)))
  exact wp_ugt_p (fun _ => hFail) fun hrnLe0 =>
    sbn_write_body_p hCopy hmlLe hosLen ht0Len' (hrnNat ▸ hrnLe0) hrnNat hdiffVal hs01
      (fun hz => absurd hz (Nat.ne_of_gt (limbLenNat_pos_iff.mpr hdiffPos))) hm1 hOk ha0 ha1 ha2

/-- WP soundness of `sbn_finish(acc_slot, out_slot, tmp0, cap, max_limbs)`. -/
public theorem sbn_finish_wp (Γ : Env)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec) :
    ∀ xs m Q X, sbnFinishSpec xs m Q X → Func.wp Γ sbn_finish_body xs m Q X := by
  rintro ⟨acc, out, tmp0, cap, maxLimbs, ⟨⟩⟩ m Q X hPre
  refine ex4 hPre fun accXs oXs t0Xs R hC =>
    and11 hC fun _ hmlLe hcapEq hAccWf hosLen ht0Len _ _ ht0Lt hm hQ => ?_
  rcases hAccWf with ⟨hAccLen, hpnLe, hnnLe⟩
  have hcap130 : cap.toNat ≤ 130 := sbn_cap_le130 hmlLe hcapEq
  have hacc2c : 2 * (cap.toNat + 1) ≤ accXs.length := Nat.zero_add (2 * (cap.toNat + 1)) ▸ hAccLen
  have h0acc : 0 < accXs.length := acc_idx0_lt hacc2c
  have hc1acc : cap.toNat + 1 < accXs.length := acc_idxc1_lt hacc2c
  have h2os : 2 ≤ oXs.length := Nat.le_trans (Nat.le_add_left 2 _) hosLen
  let pLen := accXs[0]'h0acc; let pBody := (accXs.drop 1).take cap.toNat
  let nLen := accXs[cap.toNat + 1]'hc1acc
  let nBody := (accXs.drop (cap.toNat + 2)).take cap.toNat
  let pVal := limbsVal (pBody.take pLen.toNat); let nVal := limbsVal (nBody.take nLen.toNat)
  obtain ⟨hpBLen, hnBLen⟩ := acc_body_lens hacc2c
  have hpLenLe : pLen.toNat ≤ cap.toNat := by rwa [getD0_eq_getElem accXs 0 h0acc] at hpnLe
  have hnLenLe : nLen.toNat ≤ cap.toNat := by
    rw [Nat.zero_add] at hnnLe; rwa [getD0_eq_getElem accXs (cap.toNat + 1) hc1acc] at hnnLe
  have hAccVal0 : accBnVal accXs 0 cap.toNat = Int.ofNat pVal - Int.ofNat nVal :=
    sbn_finish_mod_acc_val0 accXs cap hAccLen hpLenLe hnLenLe
  have hc1Eq : (cap + 1).toNat = cap.toNat + 1 :=
    bv64_add1_toNat cap (lt64_of_le132 (Nat.le_trans (Nat.add_le_add_right hcap130 1) (by decide)))
  have haddrN2 := acc_addr_n2 acc cap hcap130
  have hFail0 : ∀ (o' t0' : List (BitVec 64)) (m' : Mem 64),
      o'.length = oXs.length → t0'.length = t0Xs.length →
      (array64 acc accXs ⋆ array64 out o' ⋆ array64 tmp0 t0' ⋆ R) m' → Q (0#64, ()) m' :=
    fun o' t0' m' hol ht0l hm' =>
      hQ 0#64 o' t0' m' (Or.inl rfl) hol ht0l hm' (fun h => absurd h bv64_1_ne_0.symm)
  dsimp only [Func.wp, sbn_finish_body]
  have hAccSplit := sbn_acc_split_frame (acc := acc) hAccLen (m := m)
    (F := array64 out oXs ⋆ array64 tmp0 t0Xs ⋆ R) (sep3_1 hm)
  refine wp_ld_elem_p (addr_mul8_0 acc) h0acc (sep3_1 hm) <|
    wp_ld_elem_p (Common.addr_mul8 acc (cap + 1) (cap.toNat + 1) hc1Eq) hc1acc (sep3_1 hm) <|
    wp_call_p_vs hCmp (acc + 8#64, pLen, acc + BitVec.ofNat 64 (8 * (cap.toNat + 2)), nLen, ())
      (mk_bn_cmp (hpBLen.symm ▸ hpLenLe) (hnBLen.symm ▸ hnLenLe) hAccSplit ?_)
      (by dsimp only [vals, Tup.map, lift2, i64, Arg.val]; rw [haddrN2]; rfl)
  refine wp_eq_p (fun hcmp0 => ?_) (fun hcmpNe0 => wp_sgt_p (fun hcmpGt => ?_) (fun hcmpLe => ?_))
  · have heq : pVal = nVal := (cmpResult64_eq0_eq pVal nVal).mp hcmp0
    refine wp_st_pair_p (addr_mul8_0 out) (addr_mul8_1 out) h2os (pull_cmp_out hAccSplit)
      fun m2 hm2 => ?_
    have hm2Re := sbn_acc_rejoin_frame (acc := acc) hAccLen (m := m2)
      (F := array64 out ((oXs.set 0 0#64).set 1 0#64) ⋆ array64 tmp0 t0Xs ⋆ R)
      (pull_out_back_cmp hm2)
    have hzw := sbnSlotWf_zero_write oXs maxLimbs.toNat (Nat.add_comm _ 2 ▸ hosLen)
    exact hQ 1#64 _ t0Xs m2 (Or.inr rfl) (len_set (len_set rfl)) rfl (pull_acc3_re hm2Re)
      (fun _ => ⟨hzw.1, by rw [hzw.2, hAccVal0, heq, Int.sub_self]⟩)
  · have hgt : nVal < pVal := (cmpResult64_gt0_iff pVal nVal).mp hcmpGt
    refine wp_call_p_vs hSub
      (acc + 8#64, pLen, acc + BitVec.ofNat 64 (8 * (cap.toNat + 2)), nLen, tmp0, ())
      (mk_bn_sub (hpBLen.symm ▸ hpLenLe) (hnBLen.symm ▸ hnLenLe)
        (Nat.le_trans hpLenLe (Nat.le_trans (Nat.le_add_right _ 2) ht0Len)) (Nat.le_of_lt hgt)
        (pull_cmp_sub hAccSplit) fun t0Xs' m1 ht0'Len htnLe hdiffVal hm1 => ?_)
      (by dsimp only [vals, Tup.map, lift2, i64, Arg.val]; rw [haddrN2]; rfl)
    have hm1Re := sbn_acc_rejoin_frame (acc := acc) hAccLen (m := m1)
      (F := array64 out oXs ⋆ array64 tmp0 t0Xs' ⋆ R) (pull_sub_to_acc hm1)
    exact sbn_write_nz_p hCopy (F := array64 acc accXs ⋆ R) 0#64 (pVal - nVal)
      hmlLe (Nat.add_comm 2 _ ▸ hosLen) (ht0'Len ▸ htnLe) (ht0'Len ▸ ht0Lt) hdiffVal (Or.inl rfl)
      (Nat.sub_pos_of_lt hgt) (pull_acc3_out_tmp hm1Re)
      (hFail0 oXs t0Xs' m1 rfl ht0'Len (pull_acc3_re hm1Re))
      (fun oXs' m4 ho4L hm4 hwf hdec => hQ 1#64 oXs' t0Xs' m4 (Or.inr rfl) ho4L ht0'Len
        (pull_acc3_back hm4) fun _ => ⟨hwf, by
          rw [hdec, hAccVal0, ite_true_of rfl]; exact int_ofNat_sub_eq (Nat.le_of_lt hgt)⟩)
      (addr_mul8_0 out) (addr_mul8_1 out) rfl
  · have hlt : pVal < nVal := lt_of_cmp_not_eq0_not_gt0 hcmpNe0 hcmpLe
    refine wp_call_p_vs hSub
      (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2)), nLen, acc + 8#64, pLen, tmp0, ())
      (mk_bn_sub (hnBLen.symm ▸ hnLenLe) (hpBLen.symm ▸ hpLenLe)
        (Nat.le_trans hnLenLe (Nat.le_trans (Nat.le_add_right _ 2) ht0Len)) (Nat.le_of_lt hlt)
        (pull_cmp_sub_swap hAccSplit) fun t0Xs' m1 ht0'Len htnLe hdiffVal hm1 => ?_)
      (by dsimp only [vals, Tup.map, lift2, i64, Arg.val]; rw [haddrN2]; rfl)
    have hm1Re := sbn_acc_rejoin_frame (acc := acc) hAccLen (m := m1)
      (F := array64 out oXs ⋆ array64 tmp0 t0Xs' ⋆ R) (pull_sub_swap_to_acc hm1)
    exact sbn_write_nz_p hCopy (F := array64 acc accXs ⋆ R) 1#64 (nVal - pVal)
      hmlLe (Nat.add_comm 2 _ ▸ hosLen) (ht0'Len ▸ htnLe) (ht0'Len ▸ ht0Lt) hdiffVal (Or.inr rfl)
      (Nat.sub_pos_of_lt hlt) (pull_acc3_out_tmp hm1Re)
      (hFail0 oXs t0Xs' m1 rfl ht0'Len (pull_acc3_re hm1Re))
      (fun oXs' m4 ho4L hm4 hwf hdec => hQ 1#64 oXs' t0Xs' m4 (Or.inr rfl) ho4L ht0'Len
        (pull_acc3_back hm4) fun _ => ⟨hwf, by
          rw [hdec, hAccVal0, ite_false_of bv64_1_ne_0]
          exact int_neg_ofNat_sub_eq (Nat.le_of_lt hlt)⟩)
      (addr_mul8_0 out) (addr_mul8_1 out) rfl

private theorem sbn_finish_mod_d_props (dXs : List (BitVec 64)) (maxLimbs : Nat)
    (hDWf : sbnSlotWf dXs 0 maxLimbs)
    (hdneg0 : dXs.getD 0 0#64 = 0#64) (hdnPos : 0 < (dXs.getD 1 0#64).toNat) :
    (dXs.drop 2)[(dXs.getD 1 0#64).toNat - 1]! ≠ 0#64 ∧
    0 < limbsVal ((dXs.drop 2).take (dXs.getD 1 0#64).toNat) ∧
    decodeSbnAt dXs 0 = Int.ofNat (limbsVal ((dXs.drop 2).take (dXs.getD 1 0#64).toNat)) := by
  rcases decodeSbnAt_eq_of_wf dXs maxLimbs hDWf with ⟨_, hdLenLe, hdBlen, _, hdNz, hdDec⟩
  let dn := dXs.getD 1 0#64
  have hsubLt : dn.toNat - 1 < dn.toNat := Nat.sub_lt hdnPos Nat.zero_lt_one
  have hdDrop : dn.toNat ≤ (dXs.drop 2).length :=
    List.length_drop .. ▸ Nat.le_trans hdLenLe (Nat.le_sub_of_add_le' hdBlen)
  have hdMsbNz : (dXs.drop 2)[dn.toNat - 1]! ≠ 0#64 := by
    have hnz := hdNz hdnPos
    have hlt2 : dn.toNat - 1 < (dXs.drop 2).length := Nat.lt_of_lt_of_le hsubLt hdDrop
    have hltB : 2 + (dn.toNat - 1) < dXs.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hsubLt hdLenLe) 2) hdBlen
    have hltD : 2 + dn.toNat - 1 < dXs.length := nat_2_add_sub1' hdnPos ▸ hltB
    rw [getD0_eq_getElem dXs _ hltD] at hnz
    rw [getElem!_pos (dXs.drop 2) (dn.toNat - 1) hlt2, List.getElem_drop,
      ← getElem!_pos dXs _ hltB, nat_2_add_sub1' hdnPos, getElem!_pos dXs _ hltD]
    exact hnz
  have hdValPos : 0 < limbsVal ((dXs.drop 2).take dn.toNat) :=
    limbLenNat_pos_iff.mp ((limbLenNat_trimmed_of_wf hDWf).symm ▸ hdnPos)
  have hdDecPos : decodeSbnAt dXs 0 = Int.ofNat (limbsVal ((dXs.drop 2).take dn.toNat)) := by
    rw [hdDec, show (dXs.getD 0 0#64).toNat = 0 by rw [hdneg0]; rfl]; rfl
  exact ⟨hdMsbNz, hdValPos, hdDecPos⟩

private theorem sbn_finish_mod_out_wf (oBody' : List (BitVec 64)) (dn : BitVec 64)
    (maxLimbs : Nat) (hmlLe : maxLimbs ≤ 64) (hdnLe : dn.toNat ≤ maxLimbs)
    (hoBodyLen : maxLimbs ≤ oBody'.length) :
    let rlen := trimLenLoop oBody' dn.toNat
    sbnSlotWf (0#64 :: BitVec.ofNat 64 rlen :: oBody') 0 maxLimbs := by
  intro rlen
  have hrlenMl : rlen ≤ maxLimbs := Nat.le_trans (trimLenLoop_le oBody' dn.toNat) hdnLe
  have hrlenNat : (BitVec.ofNat 64 rlen).toNat = rlen :=
    Common.toNat_ofNat_lt64 (lt64_of_le64 (Nat.le_trans hrlenMl hmlLe))
  refine ⟨by rw [Nat.zero_add, List.length_cons, List.length_cons, Nat.add_comm 2]
             exact Nat.add_le_add_right hoBodyLen 2,
    Or.inl rfl, by change (BitVec.ofNat 64 rlen).toNat ≤ maxLimbs; rwa [hrlenNat],
    fun _ => rfl, fun hpos => ?_⟩
  change 0 < (BitVec.ofNat 64 rlen).toNat at hpos; rw [hrlenNat] at hpos
  have hnz : oBody'[rlen - 1]! ≠ 0#64 := trimLenLoop_nonzero oBody' dn.toNat hpos
  have hlt : rlen - 1 < oBody'.length :=
    Nat.lt_of_lt_of_le (Nat.sub_lt hpos Nat.zero_lt_one) (Nat.le_trans hrlenMl hoBodyLen)
  change (0#64 :: BitVec.ofNat 64 rlen :: oBody').getD
    (2 + (BitVec.ofNat 64 rlen).toNat - 1) 0#64 ≠ 0#64
  rw [hrlenNat, nat_2_add_sub1 hpos, List.getD_eq_getElem?_getD,
    List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_eq_getElem hlt,
    Option.getD_some]
  rwa [← getElem!_pos oBody' (rlen - 1) hlt]

private theorem sbn_finish_mod_rejoin4 {acc dSlot out tmp0 tmp1 : BitVec 64}
    {accXs dXs oXs t0Xs'' t1Xs' oBody' : List (BitVec 64)} {R : Mem 64 → Prop} {m4 : Mem 64}
    {fnVal : Nat} (hdLen : 2 ≤ dXs.length) (hoLen : 2 ≤ oXs.length)
    (hfnNat : (BitVec.ofNat 64 (limbLenNat fnVal)).toNat = limbLenNat fnVal)
    (hm4 : (array64 (out + 16#64)
        (t0Xs''.take (BitVec.ofNat 64 (limbLenNat fnVal)).toNat ++
          oBody'.drop (BitVec.ofNat 64 (limbLenNat fnVal)).toNat) ⋆
      array64 tmp0 t0Xs'' ⋆
      (array64 (dSlot + 16#64) (dXs.drop 2) ⋆ array64 dSlot (dXs.take 2) ⋆
        array64 out (oXs.take 2) ⋆ array64 tmp1 t1Xs' ⋆ array64 acc accXs ⋆ R)) m4) :
    let body2 := t0Xs''.take (limbLenNat fnVal) ++ oBody'.drop (limbLenNat fnVal)
    (array64 acc accXs ⋆ array64 dSlot dXs ⋆ array64 out (oXs.take 2 ++ body2) ⋆
      array64 tmp0 t0Xs'' ⋆ array64 tmp1 t1Xs' ⋆ R) m4 := by
  intro body2
  rw [hfnNat] at hm4
  rw [sbnSlot_split2 dSlot dXs hdLen, array64_append, List.length_take_of_le hoLen]
  fperm hm4

private theorem sbn_finish_mod_set01_eq (oXs body2 : List (BitVec 64)) (v : BitVec 64)
    (h2 : 2 ≤ oXs.length) :
    ((oXs.take 2 ++ body2).set 0 0#64).set 1 v = 0#64 :: v :: body2 := by
  rcases oXs with _ | ⟨_, _ | ⟨_, _⟩⟩
  · exact absurd h2 (Nat.not_le_of_lt Nat.zero_lt_two)
  · exact absurd h2 (Nat.not_le_of_lt (Nat.lt_succ_self 1))
  · rfl

private theorem sbn_finish_mod_fn_le_max (dXs : List (BitVec 64)) (dn : BitVec 64)
    (maxLimbs fnVal : Nat) (hdBlen : 2 + maxLimbs ≤ dXs.length) (hdLenLe : dn.toNat ≤ maxLimbs)
    (hle : fnVal ≤ limbsVal ((dXs.drop 2).take dn.toNat)) :
    limbLenNat fnVal ≤ maxLimbs := by
  have h2 : limbLenNat (limbsVal ((dXs.drop 2).take dn.toNat)) ≤ dn.toNat := by
    have hlt := limbsVal_lt_pow ((dXs.drop 2).take dn.toNat)
    rw [List.length_take_of_le (List.length_drop .. ▸
      Nat.le_trans hdLenLe (Nat.le_sub_of_add_le' hdBlen))] at hlt
    exact limbLenNat_le_of_lt_pow_lia hlt
  exact Nat.le_trans (limbLenNat_mono hle) (Nat.le_trans h2 hdLenLe)

private theorem sbn_sub_diff_le_cap (body : List (BitVec 64)) (len cap other : Nat)
    (hbl : body.length = cap) (hle : len ≤ cap) :
    limbLenNat (limbsVal (body.take len) - other) ≤ cap := by
  have h2 := limbsVal_lt_pow (body.take len)
  rw [List.length_take_of_le (hbl.symm ▸ hle)] at h2
  have h3 : 2 ^ (64 * len) ≤ 2 ^ (64 * cap) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left 64 hle)
  exact limbLenNat_le_of_lt_pow_lia
    (Nat.lt_of_le_of_lt (Nat.sub_le _ other) (Nat.lt_of_lt_of_le h2 h3))

private theorem sbn_finish_mod_split_div {acc dSlot out tmp0 tmp1 : BitVec 64}
    {accXs dXs oXs t0Xs' t1Xs : List (BitVec 64)} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hd : 2 ≤ dXs.length) (ho : 2 ≤ oXs.length)
    (hm1 : (array64 acc accXs ⋆ array64 dSlot dXs ⋆ array64 out oXs ⋆ array64 tmp0 t0Xs' ⋆
      array64 tmp1 t1Xs ⋆ R) m1) :
    (array64 tmp0 t0Xs' ⋆ array64 (dSlot + 16#64) (dXs.drop 2) ⋆ array64 tmp1 t1Xs ⋆
      array64 (out + 16#64) (oXs.drop 2) ⋆
      (array64 dSlot (dXs.take 2) ⋆ array64 out (oXs.take 2) ⋆ array64 acc accXs ⋆ R)) m1 := by
  rw [sbnSlot_split2 dSlot dXs hd, sbnSlot_split2 out oXs ho] at hm1; fperm hm1

private theorem sbn_finish_mod_sub_cont {acc dSlot out tmp0 tmp1 cap : BitVec 64}
    {accXs dXs oXs t0Xs t0Xs' t1Xs : List (BitVec 64)} {R : Mem 64 → Prop} (m1 : Mem 64)
    {Jsub : Cont [i64, i64]} (isNeg : Bool) {bigVal smallVal : Nat}
    (hAccLen : 0 + 2 * (cap.toNat + 1) ≤ accXs.length) (ht0'Len : t0Xs'.length = t0Xs.length)
    (hm1Re : (array64 acc accXs ⋆ (array64 dSlot dXs ⋆ array64 out oXs ⋆ array64 tmp0 t0Xs' ⋆
      array64 tmp1 t1Xs ⋆ R)) m1)
    (htnLe : limbLenNat (bigVal - smallVal) ≤ t0Xs'.length)
    (hdiffVal : limbsVal (t0Xs'.take (limbLenNat (bigVal - smallVal))) = bigVal - smallVal)
    (hcapBnd : limbLenNat (bigVal - smallVal) ≤ cap.toNat) (hAccRel : accBnVal accXs 0 cap.toNat =
      if isNeg then -(Int.ofNat bigVal - Int.ofNat smallVal)
      else Int.ofNat bigVal - Int.ofNat smallVal) (hSmallLe : smallVal ≤ bigVal)
    (hJsub : ∀ p m, (∃ t0Xs' : List (BitVec 64), t0Xs'.length = t0Xs.length ∧
        (array64 acc accXs ⋆ array64 dSlot dXs ⋆ array64 out oXs ⋆ array64 tmp0 t0Xs' ⋆
          array64 tmp1 t1Xs ⋆ R) m ∧ (p.1 = 0#64 ∨ p.1 = 1#64) ∧ p.2.1.toNat ≤ cap.toNat ∧
        p.2.1.toNat ≤ t0Xs'.length ∧
    (p.1 = 0#64 → accBnVal accXs 0 cap.toNat = Int.ofNat (limbsVal (t0Xs'.take p.2.1.toNat))) ∧
    (p.1 = 1#64 → accBnVal accXs 0 cap.toNat = -Int.ofNat (limbsVal (t0Xs'.take p.2.1.toNat)))) →
      Jsub p m) :
    Jsub ((if isNeg then 1#64 else 0#64), BitVec.ofNat 64 (limbLenNat (bigVal - smallVal)), ())
      m1 := by
  have _ := hAccLen
  have hrnNat : (BitVec.ofNat 64 (limbLenNat (bigVal - smallVal))).toNat =
      limbLenNat (bigVal - smallVal) :=
    Common.toNat_ofNat_lt64 (Nat.lt_of_le_of_lt hcapBnd cap.isLt)
  cases isNeg
  · refine hJsub _ m1 ⟨t0Xs', ht0'Len, pull_5_re hm1Re, Or.inl rfl,
      by dsimp only; rw [hrnNat]; exact hcapBnd, by dsimp only; rw [hrnNat]; exact htnLe,
      fun _ => by
        simp only [Bool.false_eq_true, ↓reduceIte] at hAccRel
        dsimp only; rw [hrnNat, hdiffVal, hAccRel, int_ofNat_sub_eq hSmallLe],
      fun h => absurd h bv64_1_ne_0.symm⟩
  · refine hJsub _ m1 ⟨t0Xs', ht0'Len, pull_5_re hm1Re, Or.inr rfl,
      by dsimp only; rw [hrnNat]; exact hcapBnd, by dsimp only; rw [hrnNat]; exact htnLe,
      fun h => absurd h bv64_1_ne_0,
      fun _ => by
        simp only [↓reduceIte] at hAccRel
        dsimp only; rw [hrnNat, hdiffVal, hAccRel, int_ofNat_sub_eq hSmallLe]⟩

/-- WP soundness of `sbn_finish_mod(acc_slot, d_slot, out_slot, tmp0, tmp1, cap)`. -/
public theorem sbn_finish_mod_wp (Γ : Env)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec) :
    ∀ xs m Q X, sbnFinishModSpec xs m Q X → Func.wp Γ sbn_finish_mod_body xs m Q X := by
  rintro ⟨acc, dSlot, out, tmp0, tmp1, cap, ⟨⟩⟩ m Q X hPre
  refine ex7 hPre fun accXs dXs oXs t0Xs t1Xs maxLimbs R hC =>
    and15 hC fun _ hmlLe hcapEq hAccWf hDWf hosLen ht0Len ht1Len _ _ _ _ _ hm hQ => ?_
  rcases decodeSbnAt_eq_of_wf dXs maxLimbs hDWf with ⟨_, hdLenLe, hdBlen, _, _, _⟩
  rcases hAccWf with ⟨hAccLen, hpnLe, hnnLe⟩
  have hcap130 : cap.toNat ≤ 130 := sbn_cap_le130 hmlLe hcapEq
  have hacc2c : 2 * (cap.toNat + 1) ≤ accXs.length := Nat.zero_add (2 * (cap.toNat + 1)) ▸ hAccLen
  have h0acc : 0 < accXs.length := acc_idx0_lt hacc2c
  have hc1acc : cap.toNat + 1 < accXs.length := acc_idxc1_lt hacc2c
  have h2d : 2 ≤ dXs.length := Nat.le_trans (Nat.le_add_right 2 _) hdBlen
  have h2o : 2 ≤ oXs.length := Nat.le_trans (Nat.le_add_left 2 _) hosLen
  let dn := dXs.getD 1 0#64
  let dVal := limbsVal ((dXs.drop 2).take dn.toNat)
  let pLen := accXs[0]'h0acc; let pBody := (accXs.drop 1).take cap.toNat
  let nLen := accXs[cap.toNat + 1]'hc1acc
  let nBody := (accXs.drop (cap.toNat + 2)).take cap.toNat
  let pVal := limbsVal (pBody.take pLen.toNat); let nVal := limbsVal (nBody.take nLen.toNat)
  obtain ⟨hpBLen, hnBLen⟩ := acc_body_lens hacc2c
  have hpLenLe : pLen.toNat ≤ cap.toNat := by rwa [getD0_eq_getElem accXs 0 h0acc] at hpnLe
  have hnLenLe : nLen.toNat ≤ cap.toNat := by
    rw [Nat.zero_add] at hnnLe; rwa [getD0_eq_getElem accXs (cap.toNat + 1) hc1acc] at hnnLe
  have hAccVal0 : accBnVal accXs 0 cap.toNat = Int.ofNat pVal - Int.ofNat nVal :=
    sbn_finish_mod_acc_val0 accXs cap hAccLen hpLenLe hnLenLe
  have hc1Eq : (cap + 1).toNat = cap.toNat + 1 :=
    bv64_add1_toNat cap (lt64_of_le132 (Nat.le_trans (Nat.add_le_add_right hcap130 1) (by decide)))
  have haddrN2 := acc_addr_n2 acc cap hcap130
  have hdDrop : dn.toNat ≤ (dXs.drop 2).length :=
    List.length_drop .. ▸ Nat.le_trans hdLenLe (Nat.le_sub_of_add_le' hdBlen)
  have hoDrop : maxLimbs ≤ (oXs.drop 2).length :=
    List.length_drop .. ▸ Nat.le_sub_of_add_le hosLen
  have hFail0 : Q (0#64, ()) m :=
    hQ 0#64 oXs t0Xs t1Xs m (Or.inl rfl) rfl rfl rfl hm (fun h => absurd h bv64_1_ne_0.symm)
  dsimp only [Func.wp, sbn_finish_mod_body]
  refine wp_ld_p (addr_mul8_1 dSlot) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) h2d) (sep5_2 hm) <|
    wp_eq_p (fun _ => hFail0) fun hdnNe0 =>
    wp_ld_p (addr_mul8_0 dSlot) (Nat.lt_of_lt_of_le Nat.zero_lt_two h2d) (sep5_2 hm) <|
    wp_ne_p (fun _ => hFail0) fun hdneg0 => ?_
  have hdnPos : 0 < dn.toNat := bv64_pos_of_ne0 hdnNe0
  rcases sbn_finish_mod_d_props dXs maxLimbs hDWf hdneg0 hdnPos with ⟨hdMsbNz, hdValPos, hdDecPos⟩
  have hAccSplit := sbn_acc_split_frame (acc := acc) hAccLen (m := m)
    (F := array64 dSlot dXs ⋆ array64 out oXs ⋆ array64 tmp0 t0Xs ⋆ array64 tmp1 t1Xs ⋆ R)
    (sep5_1 hm)
  refine wp_ld_elem_p (addr_mul8_0 acc) h0acc (sep5_1 hm) <|
    wp_ld_elem_p (Common.addr_mul8 acc (cap + 1) (cap.toNat + 1) hc1Eq) hc1acc (sep5_1 hm) <|
    wp_call_p_vs hCmp (acc + 8#64, pLen, acc + BitVec.ofNat 64 (8 * (cap.toNat + 2)), nLen, ())
      (mk_bn_cmp (hpBLen.symm ▸ hpLenLe) (hnBLen.symm ▸ hnLenLe) hAccSplit ?_)
      (by dsimp only [vals, Tup.map, lift2, i64, Arg.val]; rw [haddrN2]; rfl)
  refine wp_eq_p (fun hcmp0 => ?_) (fun hcmpNe0 => ?_)
  · have heq : pVal = nVal := (cmpResult64_eq0_eq pVal nVal).mp hcmp0
    refine wp_st_pair_p (addr_mul8_0 out) (addr_mul8_1 out) h2o (pull_mod_out hAccSplit)
      fun m2 hm2 => ?_
    have hm2Re := sbn_acc_rejoin_frame (acc := acc) hAccLen (m := m2)
      (F := array64 dSlot dXs ⋆ array64 out ((oXs.set 0 0#64).set 1 0#64) ⋆
        array64 tmp0 t0Xs ⋆ array64 tmp1 t1Xs ⋆ R) (pull_mod_out_back hm2)
    have hzw := sbnSlotWf_zero_write oXs maxLimbs (Nat.add_comm _ 2 ▸ hosLen)
    exact hQ 1#64 _ t0Xs t1Xs m2 (Or.inr rfl) (len_set (len_set rfl)) rfl rfl (pull_5_re hm2Re)
      (fun _ => ⟨hdDecPos ▸ Int.ofNat_lt.mpr hdValPos, hzw.1,
        by rw [hzw.2, hAccVal0, heq, hdDecPos, Int.sub_self]; rfl⟩)
  · clear hm
    refine wp_join_p (fun p m1 => ∃ t0Xs' : List (BitVec 64),
      t0Xs'.length = t0Xs.length ∧ (array64 acc accXs ⋆ array64 dSlot dXs ⋆
        array64 out oXs ⋆ array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs ⋆ R) m1 ∧
      (p.1 = 0#64 ∨ p.1 = 1#64) ∧ p.2.1.toNat ≤ cap.toNat ∧ p.2.1.toNat ≤ t0Xs'.length ∧
      (p.1 = 0#64 → accBnVal accXs 0 cap.toNat = Int.ofNat (limbsVal (t0Xs'.take p.2.1.toNat))) ∧
      (p.1 = 1#64 → accBnVal accXs 0 cap.toNat = -Int.ofNat (limbsVal (t0Xs'.take p.2.1.toNat))))
      ?_ fun Jsub hJsub => wp_sgt_p (fun hcmpGt => ?_) (fun hcmpLe => ?_)
    · rintro ⟨isNeg, rn, ⟨⟩⟩ m1 hJoin
      refine ex1 hJoin fun t0Xs' hC =>
        and7 hC fun ht0'Len hm1 his01 hrnCap hrnT0 hPosV hNegV =>
        wp_eq_p (fun hrn0 => ?_) (fun hrnNe0 => ?_)
      · change rn = 0#64 at hrn0
        have hacc0 : accBnVal accXs 0 cap.toNat = 0 := by
          rcases his01 with rfl | rfl
          · rw [hPosV rfl, hrn0]; rfl
          · rw [hNegV rfl, hrn0]; rfl
        refine wp_st_pair_p (addr_mul8_0 out) (addr_mul8_1 out) h2o (sep5_3 hm1) fun m3 hm3 => ?_
        have hzw := sbnSlotWf_zero_write oXs maxLimbs (Nat.add_comm _ 2 ▸ hosLen)
        exact hQ 1#64 _ t0Xs' t1Xs m3 (Or.inr rfl) (len_set (len_set rfl)) ht0'Len rfl
          (sep5_3_back hm3) (fun _ => ⟨hdDecPos ▸ Int.ofNat_lt.mpr hdValPos, hzw.1, by
            change decodeSbnAt ((oXs.set 0 0#64).set 1 0#64) 0 = _
            rw [hzw.2, hacc0, hdDecPos]; rfl⟩)
      · have hrnPos : 0 < rn.toNat := bv64_pos_of_ne0 hrnNe0
        refine wp_call_p hDivMod (mk_bn_divmod hrnPos hdnPos hrnT0
          hdDrop (Nat.le_trans hrnCap (Nat.le_trans (Nat.le_add_right _ 2) ht1Len))
          (Nat.le_trans hdLenLe hoDrop) hdMsbNz (sbn_finish_mod_split_div h2d h2o hm1)
          fun t1Xs' oBody' m2 ht1'Len hoBodyLen _ hremVal hm2 => ?_)
        clear hm1
        refine wp_call_p hTrim (mk_bn_trim
          (hoBodyLen.symm ▸ Nat.le_trans hdLenLe hoDrop) (pull_div_trim hm2) ?_)
        let rlen := trimLenLoop oBody' dn.toNat
        have hrlenLe : rlen ≤ dn.toNat := trimLenLoop_le oBody' dn.toNat
        have hdnBody : dn.toNat ≤ oBody'.length := hoBodyLen.symm ▸ Nat.le_trans hdLenLe hoDrop
        have hrlenVal : limbsVal (oBody'.take rlen) = limbsVal (t0Xs'.take rn.toNat) % dVal :=
          hremVal ▸ limbsVal_trimLenLoop oBody' dn.toNat hdnBody
        have hrlenTrim : limbLenNat (limbsVal (oBody'.take rlen)) = rlen := by
          rw [limbsVal_trimLenLoop oBody' dn.toNat hdnBody]; exact limbLenNat_trimLenLoop hdnBody
        have hrlenNat : (BitVec.ofNat 64 rlen).toNat = rlen :=
          Common.toNat_ofNat_lt64 (lt64_of_le64 (Nat.le_trans (Nat.le_trans hrlenLe hdLenLe) hmlLe))
        refine wp_join_p (fun _ mJ => m2 = mJ ∧ (isNeg = 0#64 ∨ rlen = 0)) ?_
          (fun Jz hJz => wp_eq_p (fun his0 => hJz () m2 ⟨rfl, Or.inl his0⟩) fun hisNe0 =>
            wp_eq_p
              (fun hr0 => hJz () m2 ⟨rfl, Or.inr (hrlenNat ▸ congrArg BitVec.toNat hr0)⟩)
              fun hrNe0 => ?_)
        · rintro ⟨⟩ mJ ⟨rfl, hOr⟩
          refine wp_st_pair_p (addr_mul8_0 out) (addr_mul8_1 out)
            (by rw [List.length_take_of_le h2o]; exact Nat.le_refl 2) (pull_div_hdr hm2)
            fun m4 hm4 => ?_
          have ho2Eq : ((oXs.take 2).set 0 0#64).set 1 (BitVec.ofNat 64 rlen) =
              [0#64, BitVec.ofNat 64 rlen] := list_take2_set01 oXs 0#64 _ h2o
          let outFin := 0#64 :: BitVec.ofNat 64 rlen :: oBody'
          have hm4Re : (array64 acc accXs ⋆ array64 dSlot dXs ⋆ array64 out outFin ⋆
              array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs' ⋆ R) m4 :=
            sbnSlot_split2 dSlot dXs h2d ▸ sbnSlot_join2 out 0#64 _ oBody' ▸
              pull_div_rejoin (ho2Eq ▸ hm4)
          have houtFinL : outFin.length = oXs.length := by
            rw [List.length_cons, List.length_cons, hoBodyLen, List.length_drop,
              Nat.add_comm (oXs.length - 2) 1, Nat.add_assoc, Nat.add_comm 1,
              Nat.sub_add_cancel h2o]
          refine hQ 1#64 outFin t0Xs' t1Xs' m4 (Or.inr rfl) houtFinL ht0'Len ht1'Len hm4Re
            (fun _ => ⟨hdDecPos ▸ Int.ofNat_lt.mpr hdValPos,
              sbn_finish_mod_out_wf oBody' dn maxLimbs hmlLe hdLenLe (hoBodyLen.symm ▸ hoDrop), ?_⟩)
          dsimp only [outFin]
          rw [decodeSbnAt_cons2, hrlenNat, hrlenVal, hdDecPos,
            show (0#64 : BitVec 64).toNat = 0 from rfl, ite_true_of rfl]
          rcases hOr with his0 | hrl0
          · rw [hPosV his0]; rfl
          · have hrem0 : limbsVal (t0Xs'.take rn.toNat) % dVal = 0 := by rw [← hrlenVal, hrl0]; rfl
            rw [hrem0]; rcases his01 with his0 | his1
            · rw [hPosV his0]
              change Int.ofNat 0 = Int.ofNat (limbsVal (t0Xs'.take rn.toNat) % dVal); rw [hrem0]
            · rw [hNegV his1, neg_emod_eq _ dVal hdValPos, hrem0]; rfl
        · have his1 : isNeg = 1#64 := his01.resolve_left hisNe0
          have hrlPos : 0 < rlen :=
            Nat.pos_of_ne_zero fun h0 => hrNe0 (by change BitVec.ofNat 64 rlen = 0#64; rw [h0])
          have hremLtD : limbsVal (oBody'.take rlen) < dVal := hrlenVal ▸ Nat.mod_lt _ hdValPos
          have hremNe0 : limbsVal (t0Xs'.take rn.toNat) % dVal ≠ 0 := by
            rw [← hrlenVal]; intro h0; rw [h0, limbLenNat_zero] at hrlenTrim
            exact Nat.ne_of_gt hrlPos hrlenTrim.symm
          refine wp_call_p hSub (mk_bn_sub hdDrop
            (hrlenNat.symm ▸ Nat.le_trans hrlenLe hdnBody)
            (ht0'Len.symm ▸ Nat.le_trans hdLenLe
              (Nat.le_trans (Nat.le_mul_of_pos_left maxLimbs Nat.zero_lt_two)
                (Nat.le_trans (Nat.le_add_right _ 2) (hcapEq ▸ Nat.le_trans
                  (Nat.le_add_right _ 2) ht0Len))))
            (hrlenNat.symm ▸ Nat.le_of_lt hremLtD) (pull_div_sub hm2)
            fun t0Xs'' m3 ht0''Len hfnLeT0 hfnVal hm3 => ?_)
          clear hm2
          let fnVal := dVal - limbsVal (t0Xs'.take rn.toNat) % dVal
          have hfnEq : limbsVal ((dXs.drop 2).take dn.toNat) -
              limbsVal (oBody'.take (BitVec.ofNat 64 rlen).toNat) = fnVal := by
            rw [hrlenNat, hrlenVal]
          dsimp only [Arg.val] at hfnLeT0 hfnVal ⊢; rw [hfnEq] at hfnLeT0 hfnVal ⊢
          have hfnLeT0' : limbLenNat fnVal ≤ t0Xs''.length := ht0''Len ▸ hfnLeT0
          have hfnLeMax : limbLenNat fnVal ≤ maxLimbs :=
            sbn_finish_mod_fn_le_max dXs dn maxLimbs fnVal hdBlen hdLenLe (Nat.sub_le _ _)
          have hfnNat : (BitVec.ofNat 64 (limbLenNat fnVal)).toNat = limbLenNat fnVal :=
            Common.toNat_ofNat_lt64 (lt64_of_le64 (Nat.le_trans hfnLeMax hmlLe))
          refine wp_call_p hCopy (mk_bn_copy
            (hfnNat.symm ▸ hoBodyLen.symm ▸ Nat.le_trans hfnLeMax hoDrop)
            (hfnNat.symm ▸ hfnLeT0') (pull_div_copy hm3) fun m4 hm4 => ?_)
          let body2 := t0Xs''.take (limbLenNat fnVal) ++ oBody'.drop (limbLenNat fnVal)
          have hm4Re := sbn_finish_mod_rejoin4 h2d h2o hfnNat hm4
          clear hm3 hm4
          have h2out2 : 2 ≤ (oXs.take 2 ++ body2).length := by
            rw [List.length_append, List.length_take_of_le h2o]; exact Nat.le_add_right 2 _
          refine wp_st_pair_p (addr_mul8_0 out) (addr_mul8_1 out) h2out2 (sep5_3 hm4Re)
            fun m6 hm6 => ?_
          let o2 := 0#64 :: BitVec.ofNat 64 (limbLenNat fnVal) :: body2
          have ho2Eq : ((oXs.take 2 ++ body2).set 0 0#64).set 1
              (BitVec.ofNat 64 (limbLenNat fnVal)) = o2 := sbn_finish_mod_set01_eq oXs body2 _ h2o
          have htc := sbnSlotWf_of_trimmed_copy 0#64 t0Xs'' oBody' maxLimbs (limbLenNat fnVal)
            hmlLe hfnLeMax hfnLeT0' (hoBodyLen.symm ▸ hoDrop) (Or.inl rfl) (fun _ => rfl)
            (by rw [hfnVal])
          have ho2L : o2.length = oXs.length := by
            have hb2L : body2.length = oXs.length - 2 := by
              rw [List.length_append, List.length_take_of_le hfnLeT0', List.length_drop,
                hoBodyLen, List.length_drop,
                Nat.add_sub_of_le (Nat.le_trans hfnLeMax (Nat.le_sub_of_add_le hosLen))]
            rw [List.length_cons, List.length_cons, hb2L, Nat.add_comm (oXs.length - 2) 1,
              Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel h2o]
          refine hQ 1#64 o2 t0Xs'' t1Xs' m6 (Or.inr rfl) ho2L (ht0''Len.trans ht0'Len) ht1'Len
            (ho2Eq ▸ sep5_3_back hm6) (fun _ => ⟨hdDecPos ▸ Int.ofNat_lt.mpr hdValPos, htc.1, ?_⟩)
          rw [htc.2, hfnVal, hNegV his1, hdDecPos, neg_emod_eq _ dVal hdValPos,
            ite_false_of hremNe0]; rfl
    · have hgt : nVal < pVal := (cmpResult64_gt0_iff pVal nVal).mp hcmpGt
      refine wp_call_p_vs hSub
        (acc + 8#64, pLen, acc + BitVec.ofNat 64 (8 * (cap.toNat + 2)), nLen, tmp0, ())
        (mk_bn_sub (hpBLen.symm ▸ hpLenLe) (hnBLen.symm ▸ hnLenLe)
          (Nat.le_trans hpLenLe (Nat.le_trans (Nat.le_add_right _ 2) ht0Len)) (Nat.le_of_lt hgt)
          (pull_mod_sub hAccSplit) fun t0Xs' m1 ht0'Len htnLe hdiffVal hm1 =>
          sbn_finish_mod_sub_cont m1 false (bigVal := pVal) (smallVal := nVal) hAccLen ht0'Len
            (sbn_acc_rejoin_frame hAccLen (pull_mod_sub_back hm1)) (ht0'Len ▸ htnLe) hdiffVal
            (sbn_sub_diff_le_cap pBody pLen.toNat cap.toNat nVal hpBLen hpLenLe)
            hAccVal0 (Nat.le_of_lt hgt) hJsub)
        (by dsimp only [vals, Tup.map, lift2, i64, Arg.val]; rw [haddrN2]; rfl)
    · have hlt : pVal < nVal := lt_of_cmp_not_eq0_not_gt0 hcmpNe0 hcmpLe
      refine wp_call_p_vs hSub
        (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2)), nLen, acc + 8#64, pLen, tmp0, ())
        (mk_bn_sub (hnBLen.symm ▸ hnLenLe) (hpBLen.symm ▸ hpLenLe)
          (Nat.le_trans hnLenLe (Nat.le_trans (Nat.le_add_right _ 2) ht0Len)) (Nat.le_of_lt hlt)
          (pull_mod_sub_swap hAccSplit) fun t0Xs' m1 ht0'Len htnLe hdiffVal hm1 =>
          sbn_finish_mod_sub_cont m1 true (bigVal := nVal) (smallVal := pVal) hAccLen ht0'Len
            (sbn_acc_rejoin_frame hAccLen (pull_mod_sub_swap_back hm1)) (ht0'Len ▸ htnLe) hdiffVal
            (sbn_sub_diff_le_cap nBody nLen.toNat cap.toNat pVal hnBLen hnLenLe)
            (by rw [hAccVal0, Int.neg_sub]; rfl) (Nat.le_of_lt hlt) hJsub)
        (by dsimp only [vals, Tup.map, lift2, i64, Arg.val]; rw [haddrN2]; rfl)

end LeanQbe.T.Examples.GrindCheckers.Cutsat
