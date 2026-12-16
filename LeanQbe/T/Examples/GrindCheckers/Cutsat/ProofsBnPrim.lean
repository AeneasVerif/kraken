/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsCommon
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2cHelpers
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
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC

/-! ## 1. Shared Signed-BigNum Slot & Accumulator Lemmas -/

public theorem sbnSlot_split2 (p : BitVec 64) (xs : List (BitVec 64)) (h2 : 2 ≤ xs.length) :
    array64 p xs = (array64 p (xs.take 2) ⋆ array64 (p + 16#64) (xs.drop 2)) := by
  simpa only [show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl] using array64_split_at p xs 2 h2

public theorem sbnSlot_join2 (p : BitVec 64) (h0 h1 : BitVec 64) (body : List (BitVec 64)) :
    (array64 p [h0, h1] ⋆ array64 (p + 16#64) body) = array64 p (h0 :: h1 :: body) := by
  have h := array64_append p [h0, h1] body
  simpa only [List.cons_append, List.nil_append, List.length_cons, List.length_nil,
    show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl] using h.symm

public theorem decodeSbnAt_cons2 (h0 h1 : BitVec 64) (body : List (BitVec 64)) :
    decodeSbnAt (h0 :: h1 :: body) 0 =
      if h0.toNat = 0 then Int.ofNat (limbsVal (body.take h1.toNat))
      else -Int.ofNat (limbsVal (body.take h1.toNat)) := by
  unfold decodeSbnAt; rfl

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

private theorem limbsVal_eq_zero_of_take_zero (xs : List (BitVec 64)) :
    limbsVal (xs.take 0) = 0 := rfl

private theorem list_take1_drop2_set012 {α : Type _} (xs : List α) (a b c : α)
    (h : 3 ≤ xs.length) :
    ((((xs.set 0 a).set 1 b).set 2 c).drop 2).take 1 = [c] := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
  all_goals first | rfl | (simp at h)

private theorem nat_2_add_sub1 {n : Nat} (h : 0 < n) : 2 + n - 1 = n - 1 + 2 := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h) with ⟨k, rfl⟩
  rw [Nat.add_succ, Nat.succ_sub_one, Nat.succ_sub_one, Nat.add_comm]

private theorem nat_2_add_sub1' {n : Nat} (h : 0 < n) : 2 + (n - 1) = 2 + n - 1 := by
  rw [nat_2_add_sub1 h, Nat.add_comm]

private theorem sbn_cap_le130 {ml c : Nat} (hml : ml ≤ 64) (hc : c = 2 * ml + 2) : c ≤ 130 :=
  hc.symm ▸ Nat.add_le_add_right (Nat.mul_le_mul_left 2 hml) 2

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h

private theorem acc_idx0_lt {xs : List (BitVec 64)} {c : Nat} (h : 2 * (c + 1) ≤ xs.length) :
    0 < xs.length :=
  Nat.lt_of_lt_of_le (Nat.mul_pos (d_true rfl) (Nat.succ_pos c)) h

private theorem acc_idxc1_lt {xs : List (BitVec 64)} {c : Nat} (h : 2 * (c + 1) ≤ xs.length) :
    c + 1 < xs.length :=
  Nat.lt_of_lt_of_le (by rw [Nat.two_mul]; exact Nat.lt_add_of_pos_right (Nat.succ_pos c)) h

private theorem acc_idx0_lt0 {xs : List (BitVec 64)} {c : Nat} (h : 0 + 2 * (c + 1) ≤ xs.length) :
    0 < xs.length := acc_idx0_lt (Nat.zero_add (2 * (c + 1)) ▸ h)

private theorem acc_idxc1_lt0 {xs : List (BitVec 64)} {c : Nat} (h : 0 + 2 * (c + 1) ≤ xs.length) :
    c + 1 < xs.length := acc_idxc1_lt (Nat.zero_add (2 * (c + 1)) ▸ h)

private theorem acc_body_lens {xs : List (BitVec 64)} {c : Nat} (h : 2 * (c + 1) ≤ xs.length) :
    ((xs.drop 1).take c).length = c ∧ ((xs.drop (c + 2)).take c).length = c := by
  have h1 : c ≤ xs.length - 1 := by
    have : 1 + c ≤ 2 * (c + 1) := by
      rw [Nat.two_mul]
      exact Nat.le_trans (Nat.le_add_right _ _)
        (Nat.add_le_add_right (Nat.add_comm c 1 ▸ Nat.le_refl _) _)
    exact Nat.le_sub_of_add_le' (Nat.le_trans this h)
  have h2 : c ≤ xs.length - (c + 2) := by
    have : c + 2 + c = 2 * (c + 1) := by
      rw [Nat.two_mul, show c + 2 = c + 1 + 1 from rfl, Nat.add_assoc, Nat.add_comm 1 c]
    exact Nat.le_sub_of_add_le' (this.symm ▸ h)
  exact ⟨by rw [List.length_take, List.length_drop, Nat.min_eq_left h1],
    by rw [List.length_take, List.length_drop, Nat.min_eq_left h2]⟩

private theorem acc_addr_n2 (acc cap : BitVec 64) (hcap : cap.toNat ≤ 130) :
    acc + (cap + 1) * 8 + (1 : BitVec 64) * 8 = acc + BitVec.ofNat 64 (8 * (cap.toNat + 2)) := by
  have hc1 : (cap + 1).toNat = cap.toNat + 1 :=
    bv64_add1_toNat cap (Nat.lt_of_le_of_lt (Nat.succ_le_succ hcap) (by decide))
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, hc1, show (8 : BitVec 64).toNat = 8 from rfl,
    show ((1 : BitVec 64) * 8).toNat = 8 from rfl, BitVec.toNat_ofNat]
  have h1 : (cap.toNat + 1) * 8 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 (Nat.add_le_add_right hcap 1)) (by decide)
  have h2 : (cap.toNat + 1) * 8 + 8 = 8 * (cap.toNat + 2) := by
    rw [Nat.mul_comm _ 8, Nat.mul_add, Nat.mul_add]
  rw [Nat.mod_eq_of_lt h1, h2]

private theorem int_ofNat_sub_eq {a b : Nat} (h : b ≤ a) :
    Int.ofNat (a - b) = Int.ofNat a - Int.ofNat b := by
  simp only [Int.ofNat_eq_natCast]; exact Int.ofNat_sub h

private theorem int_neg_ofNat_sub_eq {a b : Nat} (h : b ≤ a) :
    -Int.ofNat (a - b) = Int.ofNat b - Int.ofNat a := by
  rw [int_ofNat_sub_eq h, Int.neg_sub]

private theorem limbLenNat_trimmed_of_wf {xs : List (BitVec 64)} {maxLimbs : Nat}
    (hwf : sbnSlotWf xs 0 maxLimbs) :
    let n := xs.getD 1 0#64
    limbLenNat (limbsVal ((xs.drop 2).take n.toNat)) = n.toNat := by
  rcases hwf with ⟨hblen, _, hlen, _, hnz⟩
  simp only [Nat.zero_add] at hblen hlen hnz
  dsimp only
  by_cases h0 : (xs.getD 1 0#64).toNat = 0
  · rw [h0, limbsVal_eq_zero_of_take_zero, limbLenNat_zero]
  · have hpos : 0 < (xs.getD 1 0#64).toNat := Nat.pos_of_ne_zero h0
    have hlt : (xs.getD 1 0#64).toNat ≤ (xs.drop 2).length := by
      rw [List.length_drop]; exact Nat.le_trans hlen (Nat.le_sub_of_add_le' hblen)
    have hne : (xs.drop 2).take (xs.getD 1 0#64).toNat ≠ [] := by
      intro he; have hlen' := congrArg List.length he
      rw [List.length_take_of_le hlt, List.length_nil] at hlen'; exact h0 hlen'
    have hlast : ((xs.drop 2).take (xs.getD 1 0#64).toNat).getLast! ≠ 0#64 := by
      rw [list_getLast!_eq_getLast _ hne, List.getLast_eq_getElem hne]
      simp only [List.length_take_of_le hlt, List.getElem_take, List.getElem_drop]
      have hnz' := hnz hpos
      have hltB : 2 + ((xs.getD 1 0#64).toNat - 1) < xs.length :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.sub_lt hpos (by decide))
          hlen) 2) hblen
      have hltA : 2 + (xs.getD 1 0#64).toNat - 1 < xs.length :=
        nat_2_add_sub1' hpos ▸ hltB
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltA, Option.getD_some] at hnz'
      rw [← getElem!_pos xs (2 + ((xs.getD 1 0#64).toNat - 1)) hltB, nat_2_add_sub1' hpos,
        getElem!_pos xs (2 + (xs.getD 1 0#64).toNat - 1) hltA]
      exact hnz'
    have htm := limbLenNat_eq_length_of_trimmed hne hlast
    rwa [List.length_take_of_le hlt] at htm

public theorem limbLenNat_le_of_lt_pow_lia {n k : Nat} (h : n < 2 ^ (64 * k)) :
    limbLenNat n ≤ k := by
  by_cases h0 : n = 0
  · subst h0; simp [limbLenNat]
  · unfold limbLenNat; simp only [h0, ↓reduceIte]
    have hlog : n.log2 < 64 * k := (Nat.log2_lt h0).mpr h
    exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (d_true rfl : 0 < 64)).mpr
      (Nat.mul_comm 64 k ▸ hlog))

private theorem sbn_array64_len2 {a b : BitVec 64} {xs ys : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ array64 b ys ⋆ R) m) :
    ys.length ≤ 2 ^ 61 :=
  array64_length_le_pow61 (by fperm h : (array64 b ys ⋆ (array64 a xs ⋆ R)) m)

private theorem sbn_split_2slots (a b : BitVec 64) (aXs bXs : List (BitVec 64))
    (F : Mem 64 → Prop) (m : Mem 64) (ha : 2 ≤ aXs.length) (hb : 2 ≤ bXs.length)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ F) m) :
    (array64 (a + 16#64) (aXs.drop 2) ⋆ array64 (b + 16#64) (bXs.drop 2) ⋆
      (array64 a (aXs.take 2) ⋆ array64 b (bXs.take 2) ⋆ F)) m := by
  rw [sbnSlot_split2 a aXs ha, sbnSlot_split2 b bXs hb] at hm
  fperm hm

private theorem sbn_rejoin_2slots (a b : BitVec 64) (aXs bXs : List (BitVec 64))
    (F : Mem 64 → Prop) (m : Mem 64) (ha : 2 ≤ aXs.length) (hb : 2 ≤ bXs.length)
    (hm : (array64 (a + 16#64) (aXs.drop 2) ⋆ array64 (b + 16#64) (bXs.drop 2) ⋆
      (array64 a (aXs.take 2) ⋆ array64 b (bXs.take 2) ⋆ F)) m) :
    (array64 a aXs ⋆ array64 b bXs ⋆ F) m := by
  rw [sbnSlot_split2 a aXs ha, sbnSlot_split2 b bXs hb]
  fperm hm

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
    Common.toNat_ofNat_lt64 (Nat.lt_of_le_of_lt (Nat.le_trans hlen hmax) (by decide))
  have htake : (src.take len ++ dst.drop len).take len = src.take len := by
    rw [List.take_append_of_le_length (by rw [List.length_take_of_le hsrc]; exact Nat.le_refl _),
      List.take_take, Nat.min_self]
  have hbodyLen : (src.take len ++ dst.drop len).length = dst.length := by
    rw [List.length_append, List.length_take_of_le hsrc, List.length_drop,
      Nat.add_sub_of_le (Nat.le_trans hlen hdst)]
  constructor
  · refine ⟨by simp only [Nat.zero_add, List.length_cons, hbodyLen]
               exact Nat.add_comm maxLimbs 2 ▸ Nat.add_le_add_right hdst 2, ?_, ?_, ?_, ?_⟩
    · rcases h01 with rfl | rfl <;> simp
    · simpa [hlenNat] using hlen
    · intro hz
      simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, hlenNat] at hz ⊢
      rw [h0z hz]; rfl
    · intro hpos
      simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, hlenNat] at hpos ⊢
      have hnz := limb_last_nonzero_of_limbLenNat hsrc hpos hval
      rw [nat_2_add_sub1 hpos]
      simp only [List.getElem?_cons_succ]
      have hltLen : len - 1 < len := Nat.sub_lt hpos (by decide)
      have hlt : len - 1 < (src.take len ++ dst.drop len).length :=
        hbodyLen.symm ▸ Nat.lt_of_lt_of_le hltLen (Nat.le_trans hlen hdst)
      rw [List.getElem?_eq_getElem hlt, Option.getD_some,
        List.getElem_append_left (by rw [List.length_take_of_le hsrc]; exact hltLen),
        List.getElem_take]
      simpa [getElem!_pos src (len - 1) (Nat.lt_of_lt_of_le hltLen hsrc)] using hnz
  · rw [decodeSbnAt_cons2, hlenNat, htake]
    rcases h01 with rfl | rfl <;> simp

public theorem sbnSlotWf_zero_write (os : List (BitVec 64)) (maxLimbs : Nat)
    (hlen : 2 + maxLimbs ≤ os.length) :
    sbnSlotWf ((os.set 0 0#64).set 1 0#64) 0 maxLimbs ∧
    decodeSbnAt ((os.set 0 0#64).set 1 0#64) 0 = 0 := by
  have h2 : 2 ≤ os.length := Nat.le_trans (Nat.le_add_right 2 _) hlen
  have h0lt : 0 < os.length := Nat.lt_of_lt_of_le (by decide) h2
  have h1lt : 1 < os.length := Nat.lt_of_lt_of_le (by decide) h2
  have hg0 : ((os.set 0 0#64).set 1 0#64).getD 0 0#64 = 0#64 := by
    rw [getD0_set_ne _ _ _ _ (by decide), getD0_set_self _ _ _ h0lt]
  have hg1 : ((os.set 0 0#64).set 1 0#64).getD 1 0#64 = 0#64 := getD0_set_self _ _ _ (set_lt h1lt)
  constructor
  · refine ⟨by rw [List.length_set, List.length_set, Nat.zero_add]; exact hlen,
      Or.inl (by rw [hg0]; rfl), by rw [Nat.zero_add, hg1]; exact Nat.zero_le _,
      fun _ => by rw [hg0]; rfl,
      fun h => by rw [Nat.zero_add, hg1] at h; exact absurd h (by decide)⟩
  · unfold decodeSbnAt; simp only [Nat.zero_add, hg0, hg1]; rfl

private theorem cmpResult64_gt0_iff (x y : Nat) :
    (0#64 : BitVec 64).slt (cmpResult64 x y) = true ↔ y < x := by
  dsimp only [cmpResult64]
  by_cases h1 : x < y
  · simp only [h1, ↓reduceIte]
    exact ⟨fun h => absurd h (d_true rfl), fun h2 => absurd (Nat.lt_trans h1 h2) (Nat.lt_irrefl _)⟩
  · by_cases h2 : y < x
    · have hgt : x > y := h2
      exact ⟨fun _ => h2, fun _ => by simp only [h1, hgt, ↓reduceIte]; rfl⟩
    · have hngt : ¬ x > y := h2
      exact ⟨fun h => by simp only [h1, hngt, ↓reduceIte] at h; exact absurd h (d_true rfl),
        fun h => absurd h h2⟩

private theorem cmpResult64_eq0_eq (x y : Nat) : cmpResult64 x y = 0#64 ↔ x = y := by
  have := cmpResult64_eq0_iff x y
  simpa using this

private theorem lt_of_cmp_not_eq0_not_gt0 {a b : Nat}
    (hne : cmpResult64 a b ≠ 0#64)
    (hng : (0#64 : BitVec 64).slt (cmpResult64 a b) = false) :
    a < b := by
  have h1 : a ≠ b := fun he => hne ((cmpResult64_eq0_eq a b).mpr he)
  have h2 : ¬ b < a := fun hg => by
    have ht := (cmpResult64_gt0_iff a b).mpr hg
    rw [hng] at ht; exact Bool.false_ne_true ht
  exact Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2) h1

private theorem accBn_split (acc : BitVec 64) (as : List (BitVec 64)) (cap : Nat)
    (hlen : 2 * (cap + 1) ≤ as.length) :
    array64 acc as =
      (cell64 acc (as[0]'(acc_idx0_lt hlen)) ⋆
        array64 (acc + 8#64) ((as.drop 1).take cap) ⋆
        cell64 (acc + BitVec.ofNat 64 (8 * (cap + 1))) (as[cap + 1]'(acc_idxc1_lt hlen)) ⋆
        array64 (acc + BitVec.ofNat 64 (8 * (cap + 2))) ((as.drop (cap + 2)).take cap) ⋆
        array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap + 1)))) (as.drop (2 * (cap + 1)))) := by
  have ha : ∀ a b : Nat,
      acc + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 (8 * b) =
        acc + BitVec.ofNat 64 (8 * (a + b)) := by
    intro a b; rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [← Nat.add_mod, Nat.mul_add]
  have h1le : 1 ≤ as.length := acc_idx0_lt hlen
  have h2c : cap + 1 + (cap + 1) = 2 * (cap + 1) := (Nat.two_mul (cap + 1)).symm
  have hc2c : cap + 2 + cap = 2 * (cap + 1) := by
    rw [show cap + 2 = cap + 1 + 1 from rfl, Nat.add_assoc, Nat.add_comm 1 cap, h2c]
  rw [array64_split_at acc as 1 h1le]
  have ht0 : as.take 1 = [as[0]'(acc_idx0_lt hlen)] := by
    cases as with
    | nil => exact absurd h1le (d_true rfl)
    | cons _ _ => rfl
  rw [ht0, show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl]
  have hd1 : cap ≤ (as.drop 1).length := by
    rw [List.length_drop]
    exact Nat.le_sub_of_add_le' (Nat.le_trans (Nat.add_comm cap 1 ▸
      Nat.le_trans (Nat.le_add_right _ (cap + 1)) (h2c.symm ▸ hlen)) (Nat.le_refl _))
  rw [array64_split_at (acc + 8#64) (as.drop 1) cap hd1]
  rw [List.drop_drop, Nat.add_comm 1 cap]
  have ha1 : acc + 8#64 + BitVec.ofNat 64 (8 * cap) = acc + BitVec.ofNat 64 (8 * (cap + 1)) := by
    simpa only [show 8#64 = BitVec.ofNat 64 (8 * 1) from rfl, Nat.add_comm 1 cap] using ha 1 cap
  rw [ha1]
  have hc1lt : cap + 1 < as.length := acc_idxc1_lt hlen
  have hd2 : 1 ≤ (as.drop (cap + 1)).length := by
    rw [List.length_drop]; exact Nat.sub_pos_of_lt hc1lt
  rw [array64_split_at (acc + BitVec.ofNat 64 (8 * (cap + 1))) (as.drop (cap + 1)) 1 hd2]
  have ht1 : (as.drop (cap + 1)).take 1 = [as[cap + 1]'hc1lt] := by
    rw [List.drop_eq_getElem_cons hc1lt]; rfl
  rw [ht1, List.drop_drop, show cap + 1 + 1 = cap + 2 from rfl]
  rw [ha (cap + 1) 1, show cap + 1 + 1 = cap + 2 from rfl]
  have hd3 : cap ≤ (as.drop (cap + 2)).length := by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le' (hc2c.symm ▸ hlen)
  rw [array64_split_at (acc + BitVec.ofNat 64 (8 * (cap + 2))) (as.drop (cap + 2)) cap hd3]
  rw [List.drop_drop, ha (cap + 2) cap, hc2c]
  simp only [array64, Std.ExtHashMap.sep_emp]; sep_perm

private theorem accBn_join (acc : BitVec 64) (pLen nLen : BitVec 64)
    (pBody nBody tail : List (BitVec 64)) (cap : Nat)
    (hp : pBody.length = cap) (hn : nBody.length = cap) :
    (cell64 acc pLen ⋆
      array64 (acc + 8#64) pBody ⋆
      cell64 (acc + BitVec.ofNat 64 (8 * (cap + 1))) nLen ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (cap + 2))) nBody ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap + 1)))) tail) =
      array64 acc (pLen :: pBody ++ nLen :: nBody ++ tail) := by
  have ha : ∀ a b : Nat,
      acc + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 (8 * b) =
        acc + BitVec.ofNat 64 (8 * (a + b)) := by
    intro a b; rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [← Nat.add_mod, Nat.mul_add]
  have h1 : array64 acc (pLen :: pBody ++ nLen :: nBody ++ tail) =
      array64 acc ((pLen :: pBody) ++ ((nLen :: nBody) ++ tail)) := by
    simp [List.append_assoc]
  rw [h1, array64_append, array64_append]
  simp only [List.length_cons, hp, hn, array64]
  have h2 : acc + (8 : BitVec 64) = acc + 8#64 := rfl
  have h3 : acc + BitVec.ofNat 64 (8 * (cap + 1)) + (8 : BitVec 64) =
      acc + BitVec.ofNat 64 (8 * (cap + 2)) := by
    simpa only [show (8 : BitVec 64) = BitVec.ofNat 64 (8 * 1) from rfl,
      show cap + 1 + 1 = cap + 2 from rfl] using ha (cap + 1) 1
  have h4 : acc + BitVec.ofNat 64 (8 * (cap + 1)) + BitVec.ofNat 64 (8 * (cap + 1)) =
      acc + BitVec.ofNat 64 (8 * (2 * (cap + 1))) := by
    simpa only [← Nat.two_mul] using ha (cap + 1) (cap + 1)
  rw [h2, h3, h4]; sep_perm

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
        by simp [List.append_assoc],
      show cap + 1 = (pLen :: pBody).length by simp [hp],
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have hd1 : ((pLen :: pBody ++ nLen :: nBody ++ tail).drop (0 + 1)).take pLen.toNat =
      pBody.take pLen.toNat := by
    rw [show pLen :: pBody ++ nLen :: nBody ++ tail = pLen :: (pBody ++ (nLen :: nBody ++ tail))
        by simp [List.append_assoc],
      Nat.zero_add, List.drop_succ_cons, List.drop_zero,
      List.take_append_of_le_length (hp.symm ▸ hpl)]
  have hd2 : ((pLen :: pBody ++ nLen :: nBody ++ tail).drop (0 + cap + 2)).take nLen.toNat =
      nBody.take nLen.toNat := by
    have hlen : (pLen :: pBody ++ [nLen]).length = 0 + cap + 2 := by simp [hp]
    rw [show pLen :: pBody ++ nLen :: nBody ++ tail = (pLen :: pBody ++ [nLen]) ++ (nBody ++ tail)
        by simp [List.append_assoc], ← hlen, List.drop_left,
      List.take_append_of_le_length (hn.symm ▸ hnl)]
  dsimp only; rw [show (pLen :: pBody ++ nLen :: nBody ++ tail).getD 0 0#64 = pLen from rfl, h1,
    hd1, hd2]

private theorem accBnWf_of_parts (pLen nLen : BitVec 64) (pBody nBody tail : List (BitVec 64))
    (cap : Nat) (hp : pBody.length = cap) (hn : nBody.length = cap)
    (hpl : pLen.toNat ≤ cap) (hnl : nLen.toNat ≤ cap) :
    accBnWf (pLen :: pBody ++ nLen :: nBody ++ tail) 0 cap := by
  have hlen : 0 + 2 * (cap + 1) ≤ (pLen :: pBody ++ nLen :: nBody ++ tail).length := by
    simp only [Nat.zero_add, List.length_append, List.length_cons, hp, hn]
    rw [Nat.two_mul, show cap + 1 + (cap + 1) = cap + (cap + 1) + 1 by
      rw [Nat.add_assoc cap 1 (cap + 1), Nat.add_comm 1 (cap + 1), ← Nat.add_assoc]]
    exact Nat.le_add_right _ tail.length
  refine ⟨hlen, hpl, ?_⟩
  rw [show (pLen :: pBody ++ nLen :: nBody ++ tail).getD (0 + cap + 1) 0#64 = nLen by
    rw [show pLen :: pBody ++ nLen :: nBody ++ tail = (pLen :: pBody) ++ (nLen :: (nBody ++ tail))
        by simp [List.append_assoc], Nat.zero_add, List.getD_eq_getElem?_getD,
      show cap + 1 = (pLen :: pBody).length by simp [hp],
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl]
  exact hnl

/-! ## 2. Direct `O(1)` Load/Store Helpers, `sbn_read_wp`, & `sbn_from_i64_wp` -/

private theorem wp_load64_getD {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat} {a : Arg Val i64}
    {R : Mem 64 → Prop} {m : Mem 64} {k : BitVec 64 → Expr Val Cont rs}
    (heq : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hm : (array64 base xs ⋆ R) m) (hk : wp Γ Q X (k (xs.getD i 0#64)) m) :
    wp Γ Q X (.load i64 a k) m := by
  refine wp_load_array64 heq hi hm ?_
  rwa [getD0_eq_getElem xs i hi] at hk

private theorem addr_mul8_0 (p : BitVec 64) :
    p + (0 : BitVec 64) * 8 = p + BitVec.ofNat 64 (8 * 0) :=
  Common.addr_mul8_imm p 0

private theorem addr_mul8_1 (p : BitVec 64) :
    p + (1 : BitVec 64) * 8 = p + BitVec.ofNat 64 (8 * 1) :=
  Common.addr_mul8_imm p 1

private theorem addr_mul8_2 (p : BitVec 64) :
    p + (2 : BitVec 64) * 8 = p + BitVec.ofNat 64 (8 * 2) :=
  Common.addr_mul8_imm p 2

private theorem addr_mul8_10 (p : BitVec 64) :
    p + (10 : BitVec 64) * 8 = p + BitVec.ofNat 64 (8 * 10) :=
  Common.addr_mul8_imm p 10

private theorem wp_st_imm_pair {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {v0 v1 : Arg Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} {k : Expr Val Cont rs} (h2 : 2 ≤ xs.length) (hm : (array64 base xs ⋆ R) m)
    (hk : ∀ m', (array64 base ((xs.set 0 v0.val).set 1 v1.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (.mul i64) (Arg.imm 0, Arg.imm 8, ())) fun a0 =>
        Expr.let_ (Op.mk (.add i64) (Arg.var base, Arg.var a0.fst, ())) fun p0 =>
        Expr.store v0 (Arg.var p0.fst)
          (Expr.let_ (Op.mk (.mul i64) (Arg.imm 1, Arg.imm 8, ())) fun a1 =>
            Expr.let_ (Op.mk (.add i64) (Arg.var base, Arg.var a1.fst, ())) fun p1 =>
            Expr.store v1 (Arg.var p1.fst) k)) m :=
  Common.wp_step_mul_i64 <| Common.wp_step_add_i64 <|
  wp_store_array64 (addr_mul8_0 base) (Nat.lt_of_lt_of_le (d_true rfl : 0 < 2) h2) hm fun _ hm1 =>
  Common.wp_step_mul_i64 <| Common.wp_step_add_i64 <|
  wp_store_array64 (addr_mul8_1 base) (set_lt (Nat.lt_of_lt_of_le (d_true rfl : 1 < 2) h2)) hm1 hk

private theorem wp_ld_slot01 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Val i64 → Val i64 → Expr Val Cont rs} (h2 : 2 ≤ xs.length) (hm : (array64 base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs.getD 0 0#64) (xs.getD 1 0#64)) m) :
    wp Γ Q X
      (Expr.let_ (Op.mk (.mul i64) (Arg.imm 0, Arg.imm 8, ())) fun a0 =>
        Expr.let_ (Op.mk (.add i64) (Arg.var base, Arg.var a0.fst, ())) fun p0 =>
        Expr.load i64 (Arg.var p0.fst) fun v0 =>
          Expr.let_ (Op.mk (.mul i64) (Arg.imm 1, Arg.imm 8, ())) fun a1 =>
            Expr.let_ (Op.mk (.add i64) (Arg.var base, Arg.var a1.fst, ())) fun p1 =>
            Expr.load i64 (Arg.var p1.fst) fun v1 => k v0 v1) m :=
  Common.wp_step_mul_i64 <| Common.wp_step_add_i64 <|
  wp_load64_getD (addr_mul8_0 base) (Nat.lt_of_lt_of_le (d_true rfl : 0 < 2) h2) hm <|
  Common.wp_step_mul_i64 <| Common.wp_step_add_i64 <|
  wp_load64_getD (addr_mul8_1 base) (Nat.lt_of_lt_of_le (d_true rfl : 1 < 2) h2) hm hk

private theorem wp_ld_acc01 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {acc cap : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Val i64 → Val i64 → Expr Val Cont rs} (hc1 : (cap + 1).toNat = cap.toNat + 1)
    (h0 : 0 < xs.length) (h1 : cap.toNat + 1 < xs.length) (hm : (array64 acc xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[0]'h0) (xs[cap.toNat + 1]'h1)) m) :
    wp Γ Q X
      (Expr.let_ (Op.mk (.mul i64) (Arg.imm 0, Arg.imm 8, ())) fun a0 =>
        Expr.let_ (Op.mk (.add i64) (Arg.var acc, Arg.var a0.fst, ())) fun p0 =>
        Expr.load i64 (Arg.var p0.fst) fun v0 =>
          Expr.let_ (Op.mk (.add i64) (Arg.var cap, Arg.imm 1, ())) fun c1 =>
            Expr.let_ (Op.mk (.mul i64) (Arg.var c1.fst, Arg.imm 8, ())) fun a1 =>
            Expr.let_ (Op.mk (.add i64) (Arg.var acc, Arg.var a1.fst, ())) fun p1 =>
            Expr.load i64 (Arg.var p1.fst) fun v1 => k v0 v1) m :=
  Common.wp_step_mul_i64 <| Common.wp_step_add_i64 <|
  wp_load_array64 (addr_mul8_0 acc) h0 hm <|
  Common.wp_step_add_i64 <| Common.wp_step_mul_i64 <| Common.wp_step_add_i64 <|
  wp_load_array64 (Common.addr_mul8 acc (cap + 1) (cap.toNat + 1) hc1) h1 hm hk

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
  have h10 : (1#64 : BitVec 64) ≠ 0#64 := d_true rfl
  refine ⟨fun he => ?_, fun hne hle => ?_, fun hne hle => ?_⟩
  · subst he; rcases hs1 with rfl | rfl
    · simp only [↓reduceIte]; rfl
    · simp only [h10, ↓reduceIte]
      change -(Int.ofNat a + Int.ofNat b) = _; rw [Int.neg_add]
  · rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
    · exact absurd rfl hne
    · simp only [h10, ↓reduceIte]; rw [int_ofNat_sub_eq hle, Int.sub_eq_add_neg]
    · simp only [h10, ↓reduceIte]; rw [int_neg_ofNat_sub_eq hle, Int.sub_eq_add_neg, Int.add_comm]
    · exact absurd rfl hne
  · rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
    · exact absurd rfl hne
    · simp only [h10, ↓reduceIte]; rw [int_neg_ofNat_sub_eq hle, Int.sub_eq_add_neg]
    · simp only [h10, ↓reduceIte]; rw [int_ofNat_sub_eq hle, Int.sub_eq_add_neg, Int.add_comm]
    · exact absurd rfl hne

private def sbnReadLoopInv (cert mPtr out : BitVec 64) (cs ms os : List (BitVec 64))
    (R : Mem 64 → Prop) (lenBv : BitVec 64) (i : BitVec 64) (mI : Mem 64) : Prop :=
  ∃ osI : List (BitVec 64), osI.length = os.length ∧
    (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 out osI ⋆ R) mI ∧ i.toNat ≤ lenBv.toNat

/-- WP soundness of `sbn_read(cert, cwords, meta, out, max_limbs)`. -/
public theorem sbn_read_wp (Γ : Env) (hTrim : Γ.Has "bn_trim" bnTrimSpec) :
    ∀ xs m Q X, sbnReadSpec xs m Q X → Func.wp Γ sbn_read_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, out, maxLimbs, ⟨⟩⟩ m Q X
    ⟨cs, ms, os, R, hcw, hcsLt, hmsLen, hoffLe, hmlPos, hmlLe, hosLen, hosLt, hm, hQ⟩
  let off0 := (ms.getD 10 0#64).toNat
  have hFail0 : ∀ (os' : List (BitVec 64)) (m' : Mem 64), os'.length = os.length →
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 out os' ⋆ R) m' → Q (0#64, ()) m' :=
    fun os' m' hol hm' =>
      hQ 0#64 ms os' m' (Or.inl rfl) hmsLen hol hm' (fun h => absurd h (by decide))
  have hm10Lt : 10 < ms.length := hmsLen ▸ (by decide : 10 < 16)
  unfold Func.wp sbn_read_body
  fsteps_straight
  refine wp_load64_getD (addr_mul8_10 mPtr) hm10Lt (sep3_2 hm) ?_
  fguard_ok (hFail0 os m rfl hm) => hcOff
  have hoffLt : off0 < cs.length := hcw ▸ hcOff
  have hoffLt58 : off0 < 2 ^ 58 := Nat.lt_trans hoffLt hcsLt
  fsteps_straight
  refine wp_load_array64 (Common.addr_mul8 cert _ off0 rfl) hoffLt (sep3_1 hm) ?_
  let hdr := cs[off0]'hoffLt
  let negBv := hdr &&& 1#64
  let lenBv := hdr >>> 1#64
  have hneg01 : negBv = 0#64 ∨ negBv = 1#64 := by
    have hm' : (hdr &&& 1#64).toNat = hdr.toNat % 2 := by
      rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    have hlt2 : negBv.toNat < 2 := by dsimp only [negBv]; rw [hm']; exact Nat.mod_lt _ (by decide)
    match h : negBv.toNat with
    | 0 => exact Or.inl (BitVec.eq_of_toNat_eq h)
    | 1 => exact Or.inr (BitVec.eq_of_toNat_eq h)
    | _ + 2 => rw [h] at hlt2; exact absurd hlt2 (Nat.not_lt.mpr (Nat.le_add_left 2 _))
  fguard_ok (hFail0 os m rfl hm) => hlenLe0
  have hlenLe : lenBv.toNat ≤ maxLimbs.toNat := hlenLe0
  have hoff1Eq : (ms.getD 10 0#64 + 1).toNat = off0 + 1 :=
    bv64_add1_toNat _ (Nat.lt_trans (Nat.succ_lt_succ hoffLt58) (by decide))
  have hoff1LenEq : (ms.getD 10 0#64 + 1 + lenBv).toNat = off0 + 1 + lenBv.toNat := by
    have h1 : off0 + 1 < 2 ^ 59 := Nat.lt_trans (Nat.succ_lt_succ hoffLt58) (by decide)
    have h2 : lenBv.toNat < 2 ^ 59 :=
      Nat.lt_of_le_of_lt (Nat.le_trans hlenLe hmlLe) (by decide)
    rw [BitVec.toNat_add, hoff1Eq,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add h1 h2) (by decide))]
  fguard_ok (hFail0 os m rfl hm) => hoffEnd0
  have hoffEnd : off0 + 1 + lenBv.toNat ≤ cs.length := hcw ▸ hoff1LenEq ▸ hoffEnd0
  fsteps_straight
  refine wp_while_record_mem id (fun p => lenBv.toNat - p.1.toNat)
    (fun p mI => sbnReadLoopInv cert mPtr out cs ms os R lenBv p.1 mI)
    (fun Ji hJi => by fsteps_straight; exact hJi (0#64, ()) m ⟨os, rfl, hm, Nat.zero_le _⟩) ?_
  rintro Ji ⟨i, ⟨⟩⟩ mI ⟨osI, hosILen, hmI, hiLe⟩ hIRec
  dsimp only [Blocks.get, id_eq]
  fguard_split hiLt hiGe
  · have hciLt : off0 + 1 + i.toNat < cs.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hiLt _) hoffEnd
    have hciEq : (ms.getD 10 0#64 + 1 + i).toNat = off0 + 1 + i.toNat := by
      rw [BitVec.toNat_add, hoff1Eq, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_trans hciLt hcsLt)
        (by decide))]
    have hoiLt : 2 + i.toNat < osI.length :=
      hosILen.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hiLt hlenLe) 2)
        (Nat.add_comm maxLimbs.toNat 2 ▸ hosLen)
    have hoiEq : (2 + i).toNat = 2 + i.toNat := by
      rw [BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_trans (hosILen ▸ hoiLt) hosLt) (by decide))]
    have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i
      (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le hiLt (Nat.le_trans hlenLe hmlLe)))
        (by decide))
    fsteps_straight
    refine wp_load_array64 (Common.addr_mul8 cert _ _ hciEq) hciLt (sep3_1 hmI) ?_
    refine wp_store_array64 (Common.addr_mul8 out _ _ hoiEq) hoiLt (sep3_3 hmI) fun m' hm' => ?_
    fsteps_straight
    exact hIRec (i + 1, ()) m' (Nat.sub_lt_sub_left hiLt (hi1 ▸ Nat.lt_succ_self _))
      ⟨_, len_set hosILen, sep3_3_back hm', hi1 ▸ hiLt⟩
  · have h2osI : 2 ≤ osI.length := hosILen.symm ▸ Nat.le_trans (Nat.le_add_left 2 _) hosLen
    have hmSplit : (array64 (out + (2 : BitVec 64) * 8) (osI.drop 2) ⋆
        (array64 out (osI.take 2) ⋆ array64 cert cs ⋆ array64 mPtr ms ⋆ R)) mI := by
      have h1 := hmI; rw [sbnSlot_split2 out osI h2osI] at h1
      rw [show (2 : BitVec 64) * 8 = 16#64 from rfl]; fperm h1
    fsteps_straight
    apply wp_call_of_spec; apply hTrim
    dsimp only [bnTrimSpec, vals, Tup.map]; simp only [arg_val_var]
    refine ⟨osI.drop 2, _, by
      rw [List.length_drop, hosILen]
      exact Nat.le_trans hlenLe (Nat.le_sub_of_add_le hosLen), hmSplit, ?_⟩
    clear hmSplit
    let tn := trimLenLoop (osI.drop 2) lenBv.toNat
    have htnLe : tn ≤ lenBv.toNat := trimLenLoop_le (osI.drop 2) lenBv.toNat
    have htnBnd : tn ≤ maxLimbs.toNat := Nat.le_trans htnLe hlenLe
    have htnNat : (BitVec.ofNat 64 tn).toNat = tn :=
      Common.toNat_ofNat_lt64 (Nat.lt_of_le_of_lt (Nat.le_trans htnBnd hmlLe) (by decide))
    fsteps_straight
    refine wp_join_tup _ _ (fun p mJ => mI = mJ ∧
      p.1 = if tn = 0 then 0#64 else negBv) ?_ ?_
    · rintro ⟨ng, ⟨⟩⟩ mJ ⟨rfl, hng⟩; change ng = _ at hng
      refine wp_st_imm_pair h2osI (sep3_3 hmI) fun m2 hm2 => ?_
      fsteps_straight
      refine wp_store_array64 (addr_mul8_10 mPtr) hm10Lt (by fperm hm2) fun m3 hm3 => ?_
      fsteps_straight
      let o2 := ng :: BitVec.ofNat 64 tn :: osI.drop 2
      have ho2Eq : (osI.set 0 ng).set 1 (BitVec.ofNat 64 tn) = o2 :=
        list_set01_eq osI ng _ h2osI
      dsimp only [Arg.val] at hm3
      change (array64 mPtr (ms.set 10 (ms.getD 10 0#64 + 1 + lenBv)) ⋆
        (array64 out ((osI.set 0 ng).set 1 (BitVec.ofNat 64 tn)) ⋆ _)) m3 at hm3
      rw [ho2Eq] at hm3
      have hm310 : (ms.set 10 (ms.getD 10 0#64 + 1 + lenBv)).getD 10 0#64 =
          ms.getD 10 0#64 + 1 + lenBv := getD0_set_self _ _ _ hm10Lt
      refine hQ 1#64 _ o2 m3 (Or.inr rfl) (len_set hmsLen)
        (by rw [← ho2Eq]; exact len_set (len_set hosILen)) (by fperm hm3)
        (fun _ => ⟨fun k _ hne => getD0_set_ne _ _ _ _ hne,
          by rw [hm310, hoff1LenEq]
             exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _),
          by rw [hm310, hoff1LenEq]; exact hoffEnd, ?_⟩)
      have ho2L : o2.length = os.length := by rw [← ho2Eq]; exact len_set (len_set hosILen)
      dsimp only [o2]
      refine ⟨by change 2 + maxLimbs.toNat ≤ o2.length; rw [ho2L, Nat.add_comm]; exact hosLen,
        ?_, by simp [htnNat]; exact htnBnd, fun hz => by simp [htnNat] at hz; simp [hng, hz],
        fun hpos => ?_⟩
      · rw [hng]; by_cases ht : tn = 0
        · simp only [ht, ↓reduceIte]; left; rfl
        · simp only [ht, ↓reduceIte]; rcases hneg01 with h | h <;> simp [h]
      · simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, htnNat] at hpos ⊢
        have hnz := trimLenLoop_nonzero (osI.drop 2) lenBv.toNat hpos
        have hlt : tn - 1 < (osI.drop 2).length := by
          rw [List.length_drop, hosILen]
          exact Nat.lt_of_lt_of_le (Nat.sub_lt hpos (by decide))
            (Nat.le_trans htnBnd (Nat.le_sub_of_add_le hosLen))
        rw [nat_2_add_sub1 hpos]
        simp only [List.getElem?_cons_succ, List.getElem?_eq_getElem hlt, Option.getD_some]
        rwa [← getElem!_pos (osI.drop 2) (tn - 1) hlt]
    · intro Jng hJng
      fguard_split h0 hne
      · fsteps_straight
        change BitVec.ofNat 64 tn = 0#64 at h0
        have ht0 : tn = 0 := by have h := congrArg BitVec.toNat h0; rw [htnNat] at h; exact h
        exact hJng (0#64, ()) mI ⟨rfl, by simp [ht0]⟩
      · fsteps_straight
        change BitVec.ofNat 64 tn ≠ 0#64 at hne
        have htne : tn ≠ 0 := fun h0 => hne (by rw [h0])
        exact hJng (negBv, ()) mI ⟨rfl, by simp [htne]⟩

/-- WP soundness of `sbn_from_i64(out, x)`. -/
public theorem sbn_from_i64_wp (Γ : Env) :
    ∀ xs m Q X, sbnFromI64Spec xs m Q X → Func.wp Γ sbn_from_i64_body xs m Q X := by
  rintro ⟨out, x, ⟨⟩⟩ m Q X ⟨os, maxLimbs, R, hmlPos, hmlLe, hosLen, hosLt, hm, hQ⟩
  have h3os : 3 ≤ os.length := Nat.le_trans (Nat.add_le_add_right hmlPos 2) hosLen
  have h0os : 0 < os.length := Nat.lt_of_lt_of_le (by decide) h3os
  have h1os : 1 < os.length := Nat.lt_of_lt_of_le (by decide) h3os
  have h2os : 2 < os.length := Nat.lt_of_lt_of_le (by decide) h3os
  unfold Func.wp sbn_from_i64_body
  fguard_ok (hQ 0#64 os m (Or.inl rfl) rfl hm fun h => absurd h (by decide)) => hxNe
  fguard_split hx0 hxNe0
  · fsteps_straight
    refine wp_store_array64 (addr_mul8_0 out) h0os hm fun m1 hm1 => ?_
    fsteps_straight
    refine wp_store_array64 (addr_mul8_1 out) (set_lt h1os) hm1 fun m2 hm2 => ?_
    fsteps_straight
    refine hQ 1#64 _ m2 (Or.inr rfl) (len_set (len_set rfl)) hm2 (fun _ => ?_)
    rw [hx0]; exact sbnSlotWf_zero_write os maxLimbs (Nat.add_comm maxLimbs 2 ▸ hosLen)
  · rcases bv64_signed_mag x hxNe with ⟨h01, hmagLt, hxInt⟩
    fsteps_straight
    refine wp_join_tup _ _ (fun p m1 => m = m1 ∧
      p.1 = if (x >>> 63#64) ≠ 0#64 then 0#64 - x else x) ?_ ?_
    · rintro ⟨mag, ⟨⟩⟩ m1 ⟨rfl, hmag⟩; change mag = _ at hmag
      have hmagNe0 : mag ≠ 0#64 := by
        rw [hmag]; rcases h01 with h0 | h1
        · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte]; exact hxNe0
        · rw [h1]; change 0#64 - x ≠ 0#64
          intro hz; exact hxNe0 (by have h := congrArg (· + x) hz; simpa using h.symm)
      fsteps_straight
      refine wp_store_array64 (addr_mul8_0 out) h0os hm fun m1 hm1 => ?_
      fsteps_straight
      refine wp_store_array64 (addr_mul8_1 out) (set_lt h1os) hm1 fun m2 hm2 => ?_
      fsteps_straight
      refine wp_store_array64 (addr_mul8_2 out) (set_lt (set_lt h2os)) hm2 fun m3 hm3 => ?_
      fsteps_straight
      let o3 := ((os.set 0 (x >>> 63#64)).set 1 1#64).set 2 mag
      have hget0 : o3.getD 0 0#64 = x >>> 63#64 := by
        rw [getD0_set_ne _ _ _ _ (by decide), getD0_set_ne _ _ _ _ (by decide),
          getD0_set_self _ _ _ h0os]
      have hget1 : o3.getD 1 0#64 = 1#64 := by
        rw [getD0_set_ne _ _ _ _ (by decide), getD0_set_self _ _ _ (set_lt h1os)]
      have hget2 : o3.getD 2 0#64 = mag := getD0_set_self _ _ _ (set_lt (set_lt h2os))
      refine hQ 1#64 o3 m3 (Or.inr rfl) (len_set (len_set (len_set rfl))) hm3
        (fun _ => ⟨⟨by rw [len_set (len_set (len_set rfl)), Nat.add_comm]; exact hosLen,
          ?_, ?_, ?_, ?_⟩, ?_⟩)
      · rw [hget0]; rcases h01 with h | h <;> simp [h]
      · rw [hget1]; exact hmlPos
      · rw [hget1]; intro h; exact absurd h (by decide)
      · intro _; simp only [Nat.zero_add, hget1, show (1#64 : BitVec 64).toNat = 1 from rfl,
          show 2 + 1 - 1 = 2 by rfl]; rw [hget2]; exact hmagNe0
      · unfold decodeSbnAt
        have hd := list_take1_drop2_set012 os (x >>> 63#64) 1#64 mag h3os
        simp only [Nat.zero_add]
        rw [hget0, hget1, show (1#64 : BitVec 64).toNat = 1 from rfl, hd, hxInt, hmag]
        simp only [limbsVal, Nat.mul_zero, Nat.add_zero]
        rcases h01 with h | h <;> simp [h]
    · intro Jm hJm
      fguard_split hne heq
      · fsteps_straight
        exact hJm (0#64 - x, ()) m ⟨rfl, (ite_eq_left (fun h => absurd h hne)).symm⟩
      · fsteps_straight
        exact hJm (x, ()) m ⟨rfl, (ite_eq_right (fun h => absurd heq h)).symm⟩

/-! ## 3. `sbn_add_signed_wp` -/

/-- Helper for writing a `bn_add` / `bn_sub` result `(rn, tmp0)` into `out` via `bn_copy`. -/
private theorem sbn_write_res_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    {out tmp0 : BitVec 64} {oXs tXs' : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {maxLimbs signBv : BitVec 64} {val : Nat}
    (hmlLe : maxLimbs.toNat ≤ 64) (hosLen : maxLimbs.toNat + 2 ≤ oXs.length)
    (htLen : limbLenNat val ≤ tXs'.length) (hval : limbsVal (tXs'.take (limbLenNat val)) = val)
    (hs01 : signBv = 0#64 ∨ signBv = 1#64) (hm : (array64 out oXs ⋆ array64 tmp0 tXs' ⋆ R) m)
    (hFail : Q (0#64, ()) m)
    (hOk : ∀ (oXs' : List (BitVec 64)) (m' : Mem 64), oXs'.length = oXs.length →
      (array64 out oXs' ⋆ array64 tmp0 tXs' ⋆ R) m' → sbnSlotWf oXs' 0 maxLimbs.toNat →
      decodeSbnAt oXs' 0 = (if signBv = 0#64 then Int.ofNat val else -Int.ofNat val) →
      Q (1#64, ()) m') :
    let rn := BitVec.ofNat 64 (limbLenNat val)
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl, args :=
        (Arg.var rn, Arg.var maxLimbs, ()) } fun pgt =>
      Expr.jnz (Arg.var pgt.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 0, Arg.imm 8, ()) } fun o0a =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var out, Arg.var o0a.fst, ()) } fun o0 =>
      Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun png =>
        Expr.store (t := i64) (Arg.var png.fst) (Arg.var o0.fst)
        (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
          (Arg.imm 1, Arg.imm 8, ()) } fun o1a =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var out, Arg.var o1a.fst, ()) } fun o1 =>
              Expr.store (t := i64) (Arg.var rn) (Arg.var o1.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                (Arg.imm 2, Arg.imm 8, ()) } fun o2a =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                (Arg.var out, Arg.var o2a.fst, ()) } fun o2 =>
              Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                (Arg.var o2.fst, Arg.var tmp0, Arg.var rn, ()) fun _ =>
              Expr.ret (Arg.imm (t := i64) 1, ()))))
            Blocks.nil)
        fun Jng =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
            (Arg.var rn, Arg.imm 0, ()) } fun rz =>
          Expr.jnz (Arg.var rz.fst) (Expr.jump Jng.fst (Arg.imm 0, ()))
            (Expr.jump Jng.fst (Arg.var signBv, ())))) m := by
  intro rn
  have hrnLt64 : limbLenNat val < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans htLen (sbn_array64_len2 hm)) (by decide)
  have hrnNat : rn.toNat = limbLenNat val := Common.toNat_ofNat_lt64 hrnLt64
  have h2os : 2 ≤ oXs.length := Nat.le_trans (Nat.le_add_left 2 _) hosLen
  fguard_ok hFail => hrnLe0
  have hrnLe : limbLenNat val ≤ maxLimbs.toNat := hrnNat ▸ hrnLe0
  fsteps_straight
  refine wp_join_tup _ _ (fun p m1 => m = m1 ∧
    p.1 = if limbLenNat val = 0 then 0#64 else signBv) ?_ ?_
  · rintro ⟨ng, ⟨⟩⟩ m1 ⟨rfl, hng⟩; change ng = _ at hng
    have h0os : 0 < oXs.length := Nat.lt_of_lt_of_le (by decide) h2os
    have h1os : 1 < oXs.length := Nat.lt_of_lt_of_le (by decide) h2os
    fsteps_straight
    refine wp_store_array64 (addr_mul8_0 out) h0os (sep2_1 hm) fun m1 hm1 => ?_
    fsteps_straight
    refine wp_store_array64 (addr_mul8_1 out) (set_lt h1os) hm1 fun m2 hm2 => ?_
    fsteps_straight
    dsimp only [Arg.val] at hm2; rw [list_set01_eq oXs ng rn h2os] at hm2
    have h16 : (2 : BitVec 64) * 8 = 16#64 := rfl
    have hm2Split : (array64 (out + (2 : BitVec 64) * 8) (oXs.drop 2) ⋆
        array64 tmp0 tXs' ⋆ (array64 out [ng, rn] ⋆ R)) m2 := by
      rw [← sbnSlot_join2 out ng rn (oXs.drop 2)] at hm2; rw [h16]; fperm hm2
    apply wp_call_of_spec; apply hCopy
    dsimp only [bnCopySpec, vals, Tup.map]; simp only [arg_val_var]
    have hdropL : maxLimbs.toNat ≤ (oXs.drop 2).length := by
      rw [List.length_drop]; exact Nat.le_sub_of_add_le hosLen
    refine ⟨oXs.drop 2, tXs', array64 out [ng, rn] ⋆ R,
      hrnNat.symm ▸ Nat.le_trans hrnLe hdropL, hrnNat.symm ▸ htLen, hm2Split, ?_⟩
    intro m3 hm3; fsteps_straight
    let body' := tXs'.take (limbLenNat val) ++ (oXs.drop 2).drop (limbLenNat val)
    let oXs' := ng :: rn :: body'
    have hm3Re : (array64 out oXs' ⋆ array64 tmp0 tXs' ⋆ R) m3 := by
      rw [h16, hrnNat] at hm3; rw [← sbnSlot_join2 out ng rn body']; fperm hm3
    have hng01 : ng = 0#64 ∨ ng = 1#64 := by
      rw [hng]; by_cases h : limbLenNat val = 0 <;> simp [h, hs01]
    rcases sbnSlotWf_of_trimmed_copy ng tXs' (oXs.drop 2) maxLimbs.toNat
      (limbLenNat val) hmlLe hrnLe htLen hdropL hng01 (fun hz => by simp [hng, hz]) (by rw [hval])
      with ⟨hwf, hdec⟩
    have hdec' : decodeSbnAt oXs' 0 =
        if signBv = 0#64 then Int.ofNat val else -Int.ofNat val := by
      change decodeSbnAt (ng :: BitVec.ofNat 64 (limbLenNat val) :: body') 0 = _
      rw [hdec, hval]
      by_cases hz : limbLenNat val = 0
      · have hv0 : val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt fun hp =>
          Nat.ne_of_gt (limbLenNat_pos_iff.mpr hp) hz)
        subst hv0; simp [hng, hz]
      · simp [hng, hz]
    have hoXs'L : oXs'.length = oXs.length := by
      have hbL : body'.length = oXs.length - 2 := by
        rw [List.length_append, List.length_take_of_le htLen, List.length_drop, List.length_drop,
          Nat.add_sub_of_le (Nat.le_trans hrnLe (Nat.le_sub_of_add_le hosLen))]
      simp only [oXs', List.length_cons, hbL]; exact Nat.sub_add_cancel h2os
    exact hOk oXs' m3 hoXs'L hm3Re hwf hdec'
  · intro Jng hJng
    fguard_split h0 hne
    · fsteps_straight
      have ht0 : limbLenNat val = 0 := by
        have := congrArg BitVec.toNat h0; simpa [hrnNat] using this
      exact hJng (0#64, ()) m ⟨rfl, by simp [ht0]⟩
    · fsteps_straight
      have htne : limbLenNat val ≠ 0 := fun h0 => hne (by dsimp only [rn]; simp [h0])
      exact hJng (signBv, ()) m ⟨rfl, by simp [htne]⟩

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
  have hm3Re : (array64 src srcXs ⋆ array64 out oXs' ⋆ R) m3 := by
    rw [← sbnSlot_join2 out ng sn body', sbnSlot_split2 src srcXs h2s]; fperm hm3
  have hsnBv : sn = BitVec.ofNat 64 sn.toNat := (Common.bv64_ofNat_toNat sn).symm
  have hsLen' : sn.toNat ≤ (srcXs.drop 2).length := by
    rw [List.length_drop]; exact Nat.le_trans hsnLe (Nat.le_sub_of_add_le' hsLen)
  have hoLen' : maxLimbs ≤ (oXs.drop 2).length := by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le hoLen
  rcases sbnSlotWf_of_trimmed_copy ng (srcXs.drop 2) (oXs.drop 2) maxLimbs
    sn.toNat hmlLe hsnLe hsLen' hoLen' hng01 hngZ hsTrim with ⟨hwf, hdec⟩
  have hoL' : oXs'.length = oXs.length := by
    have hbL : body'.length = oXs.length - 2 := by
      rw [List.length_append, List.length_take_of_le hsLen', List.length_drop, List.length_drop,
        Nat.add_sub_of_le (Nat.le_trans hsnLe (Nat.le_sub_of_add_le hoLen))]
    change body'.length + 2 = oXs.length; rw [hbL]; exact Nat.sub_add_cancel h2o
  refine ⟨hoL', hm3Re, by dsimp only [oXs', sn, body']; rwa [← hsnBv] at hwf,
    by dsimp only [oXs', sn, body']; rwa [← hsnBv] at hdec⟩

private theorem sbn_add_signed_sub_cont {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (a b out tmp0 : BitVec 64) (aXs bXs oXs tXs' : List (BitVec 64))
    (R : Mem 64 → Prop) (m1 : Mem 64) (maxLimbs signBv : BitVec 64) (bigVal smallVal : Nat)
    (hmlLe : maxLimbs.toNat ≤ 64) (hosLen : maxLimbs.toNat + 2 ≤ oXs.length)
    (haLen : 2 ≤ aXs.length) (hbLen : 2 ≤ bXs.length) (hs01 : signBv = 0#64 ∨ signBv = 1#64)
    (hm1 : (array64 (a + 16#64) (aXs.drop 2) ⋆ array64 (b + 16#64) (bXs.drop 2) ⋆
      array64 tmp0 tXs' ⋆ (array64 a (aXs.take 2) ⋆ array64 b (bXs.take 2) ⋆
      array64 out oXs ⋆ R)) m1)
    (htnLe : limbLenNat (bigVal - smallVal) ≤ tXs'.length)
    (hdiffVal : limbsVal (tXs'.take (limbLenNat (bigVal - smallVal))) = bigVal - smallVal)
    (hFail : Q (0#64, ()) m1)
    (hDone : ∀ (oXs' : List (BitVec 64)) (m2 : Mem 64), oXs'.length = oXs.length →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 out oXs' ⋆ array64 tmp0 tXs' ⋆ R) m2 →
      sbnSlotWf oXs' 0 maxLimbs.toNat → decodeSbnAt oXs' 0 =
        (if signBv = 0#64 then Int.ofNat (bigVal - smallVal) else -Int.ofNat (bigVal - smallVal)) →
      Q (1#64, ()) m2) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl, args :=
        (Arg.var (BitVec.ofNat 64 (limbLenNat (bigVal - smallVal))),
          Arg.var maxLimbs, ()) } fun pgt =>
      Expr.jnz (Arg.var pgt.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.imm 0, Arg.imm 8, ()) } fun o0a =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var out, Arg.var o0a.fst, ()) } fun o0 =>
      Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun png =>
        Expr.store (t := i64) (Arg.var png.fst) (Arg.var o0.fst)
        (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
          (Arg.imm 1, Arg.imm 8, ()) } fun o1a =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var out, Arg.var o1a.fst, ()) } fun o1 =>
        Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 (limbLenNat (bigVal - smallVal))))
          (Arg.var o1.fst)
        (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
          (Arg.imm 2, Arg.imm 8, ()) } fun o2a =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var out, Arg.var o2a.fst, ()) } fun o2 =>
        Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy" (Arg.var o2.fst, Arg.var tmp0,
          Arg.var (BitVec.ofNat 64 (limbLenNat (bigVal - smallVal))), ()) fun _ =>
        Expr.ret (Arg.imm (t := i64) 1, ())))) Blocks.nil)
        fun Jng =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
            (Arg.var (BitVec.ofNat 64 (limbLenNat (bigVal - smallVal))),
              Arg.imm 0, ()) } fun rz =>
          Expr.jnz (Arg.var rz.fst) (Expr.jump Jng.fst (Arg.imm 0, ()))
            (Expr.jump Jng.fst (Arg.var signBv, ())))) m1 := by
  have hm1Re : (array64 out oXs ⋆ array64 tmp0 tXs' ⋆ (array64 a aXs ⋆ array64 b bXs ⋆ R)) m1 := by
    have h1 := sbn_rejoin_2slots a b aXs bXs (array64 tmp0 tXs' ⋆ array64 out oXs ⋆ R) m1
      haLen hbLen (by fperm hm1)
    fperm h1
  refine sbn_write_res_wp hCopy (val := bigVal - smallVal) hmlLe hosLen htnLe hdiffVal hs01 hm1Re
    hFail fun oXs' m2 ho2Len hm2 hwf hdec =>
      hDone oXs' m2 ho2Len (by fperm hm2) hwf hdec

private theorem sbn_decode_ite_of_01 {xs : List (BitVec 64)}
    (h01 : (xs.getD 0 0#64).toNat = 0 ∨ (xs.getD 0 0#64).toNat = 1)
    (hdec : decodeSbnAt xs 0 = if (xs.getD 0 0#64).toNat = 0
      then Int.ofNat (limbsVal ((xs.drop 2).take (xs.getD 1 0#64).toNat))
      else -Int.ofNat (limbsVal ((xs.drop 2).take (xs.getD 1 0#64).toNat))) :
    decodeSbnAt xs 0 = if xs.getD 0 0#64 = 0#64
      then Int.ofNat (limbsVal ((xs.drop 2).take (xs.getD 1 0#64).toNat))
      else -Int.ofNat (limbsVal ((xs.drop 2).take (xs.getD 1 0#64).toNat)) := by
  rw [hdec]; rcases h01 with h0 | h1
  · have h0' : xs.getD 0 0#64 = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0)
    rw [h0, h0']; rfl
  · have h1' : xs.getD 0 0#64 = 1#64 := BitVec.eq_of_toNat_eq (by simpa using h1)
    rw [h1, h1']; simp [show (1#64 : BitVec 64) ≠ 0#64 by decide]

/-- WP soundness of `sbn_add_signed(a, b, out, tmp0, max_limbs)`. -/
public theorem sbn_add_signed_wp (Γ : Env)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hAdd : Γ.Has "bn_add" bnAddSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec) :
    ∀ xs m Q X, sbnAddSignedSpec xs m Q X → Func.wp Γ sbn_add_signed_body xs m Q X := by
  rintro ⟨a, b, out, tmp0, maxLimbs, ⟨⟩⟩ m Q X
    ⟨aXs, bXs, oXs, tXs, R, hmlPos, hmlLe, hAWf, hBWf, hosLen, htLen,
      haLt, hbLt, hoLt, htLt, hm, hQ⟩
  rcases decodeSbnAt_eq_of_wf aXs maxLimbs.toNat hAWf with ⟨haNeg01, haLenLe, _, haZ, _, haDec⟩
  rcases decodeSbnAt_eq_of_wf bXs maxLimbs.toNat hBWf with ⟨hbNeg01, hbLenLe, _, hbZ, _, hbDec⟩
  have haLen : 2 + maxLimbs.toNat ≤ aXs.length := by simpa only [Nat.zero_add] using hAWf.1
  have hbLen : 2 + maxLimbs.toNat ≤ bXs.length := by simpa only [Nat.zero_add] using hBWf.1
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
  have haDrop : an.toNat ≤ (aXs.drop 2).length := by
    rw [List.length_drop]; exact Nat.le_trans haLenLe (Nat.le_sub_of_add_le' haLen)
  have hbDrop : bn.toNat ≤ (bXs.drop 2).length := by
    rw [List.length_drop]; exact Nat.le_trans hbLenLe (Nat.le_sub_of_add_le' hbLen)
  have hoDrop : maxLimbs.toNat ≤ (oXs.drop 2).length := by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le hosLen
  have hFail0 : ∀ (oXs' tXs' : List (BitVec 64)) (m' : Mem 64),
      oXs'.length = oXs.length → tXs'.length = tXs.length →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 out oXs' ⋆ array64 tmp0 tXs' ⋆ R) m' →
      Q (0#64, ()) m' :=
    fun o' t' m' hol htl hm' =>
      hQ 0#64 o' t' m' (Or.inl rfl) hol htl hm' (fun h => absurd h (by decide))
  have h16 : (2 : BitVec 64) * 8 = 16#64 := rfl
  unfold Func.wp sbn_add_signed_body
  refine wp_ld_slot01 h2a (sep4_1 hm) ?_
  refine wp_ld_slot01 h2b (sep4_2 hm) ?_
  fguard_split han0 hanNe0
  · fguard_ok (hFail0 oXs tXs m rfl rfl hm) => _
    have haVal0 : decodeSbnAt aXs 0 = 0 := by
      rw [haDec]; change (if aneg.toNat = 0 then Int.ofNat aMag else -Int.ofNat aMag) = 0
      dsimp only [aMag, an]; rw [han0]; simp
    fsteps_straight
    refine wp_join_tup _ _ (fun p m1 => m = m1 ∧ p.1 = if bn = 0#64 then 0#64 else bneg) ?_ ?_
    · rintro ⟨ng, ⟨⟩⟩ m1 ⟨rfl, hng⟩; change ng = _ at hng
      refine wp_st_imm_pair h2o (sep4_3 hm) fun m2 hm2 => ?_
      fsteps_straight
      dsimp only [Arg.val] at hm2; rw [list_set01_eq oXs ng bn h2o] at hm2
      have hm2Split : (array64 (out + (2 : BitVec 64) * 8) (oXs.drop 2) ⋆
          array64 (b + (2 : BitVec 64) * 8) (bXs.drop 2) ⋆ (array64 out [ng, bn] ⋆
            array64 b (bXs.take 2) ⋆ array64 a aXs ⋆ array64 tmp0 tXs ⋆ R)) m2 := by
        rw [← sbnSlot_join2 out ng bn (oXs.drop 2), sbnSlot_split2 b bXs h2b] at hm2
        rw [h16]; fperm hm2
      apply wp_call_of_spec; apply hCopy
      dsimp only [bnCopySpec, vals, Tup.map]; simp only [arg_val_var]
      refine ⟨oXs.drop 2, bXs.drop 2, array64 out [ng, bn] ⋆ array64 b (bXs.take 2) ⋆
          array64 a aXs ⋆ array64 tmp0 tXs ⋆ R, Nat.le_trans hbLenLe hoDrop, hbDrop, hm2Split, ?_⟩
      intro m3 hm3; fsteps_straight; rw [h16] at hm3
      have hng01 : ng = 0#64 ∨ ng = 1#64 := by
        rw [hng]; by_cases h : bn = 0#64 <;> simp [h, hbNegBv]
      rcases sbn_copy_slot_post out b oXs bXs (array64 a aXs ⋆ array64 tmp0 tXs ⋆ R) m3 ng
        maxLimbs.toNat hbLen hosLen hmlLe hbLenLe hng01
        (fun hz => by simp only [hng, show bn = 0#64 from BitVec.eq_of_toNat_eq hz, ↓reduceIte])
        hbTrim (by dsimp only [bn] at hm3; fperm hm3) with ⟨hoL, hm3Re, hwf', hdec'⟩
      refine hQ 1#64 _ tXs m3 (Or.inr rfl) hoL rfl (by fperm hm3Re) (fun _ => ⟨hwf', ?_⟩)
      rw [hdec', haVal0, Int.zero_add, hbDec', hng]
      dsimp only [bn, bneg, bMag]
      by_cases hbz : bXs.getD 1 0#64 = 0#64
      · have h0' : bXs.getD 0 0#64 = 0#64 := BitVec.eq_of_toNat_eq (hbZ (by rw [hbz]; rfl))
        simp only [hbz, h0', ↓reduceIte]
      · simp only [hbz, ↓reduceIte]
    · intro Jng hJng
      fguard_split hbz hbnz
      · fsteps_straight
        exact hJng (0#64, ()) m
          ⟨rfl, by dsimp only [bn]; rw [ite_eq_left_of_eq_true _ _ (eq_true hbz)]⟩
      · fsteps_straight
        exact hJng (bneg, ()) m
          ⟨rfl, by dsimp only [bn]; rw [ite_eq_right_of_eq_false _ _ (eq_false hbnz)]⟩
  · fguard_split hbn0 hbnNe0
    · fguard_ok (hFail0 oXs tXs m rfl rfl hm) => _
      have hbVal0 : decodeSbnAt bXs 0 = 0 := by
        rw [hbDec]; change (if bneg.toNat = 0 then Int.ofNat bMag else -Int.ofNat bMag) = 0
        dsimp only [bMag, bn]; rw [hbn0]; simp
      refine wp_st_imm_pair h2o (sep4_3 hm) fun m2 hm2 => ?_
      fsteps_straight
      dsimp only [Arg.val] at hm2; rw [list_set01_eq oXs aneg an h2o] at hm2
      have hm2Split : (array64 (out + (2 : BitVec 64) * 8) (oXs.drop 2) ⋆
          array64 (a + (2 : BitVec 64) * 8) (aXs.drop 2) ⋆ (array64 out [aneg, an] ⋆
            array64 a (aXs.take 2) ⋆ array64 b bXs ⋆ array64 tmp0 tXs ⋆ R)) m2 := by
        rw [← sbnSlot_join2 out aneg an (oXs.drop 2), sbnSlot_split2 a aXs h2a] at hm2
        rw [h16]; fperm hm2
      apply wp_call_of_spec; apply hCopy
      dsimp only [bnCopySpec, vals, Tup.map]; simp only [arg_val_var]
      refine ⟨oXs.drop 2, aXs.drop 2, array64 out [aneg, an] ⋆ array64 a (aXs.take 2) ⋆
          array64 b bXs ⋆ array64 tmp0 tXs ⋆ R, Nat.le_trans haLenLe hoDrop, haDrop, hm2Split, ?_⟩
      intro m3 hm3; fsteps_straight; rw [h16] at hm3
      rcases sbn_copy_slot_post out a oXs aXs (array64 b bXs ⋆ array64 tmp0 tXs ⋆ R) m3 aneg
        maxLimbs.toNat haLen hosLen hmlLe haLenLe haNegBv
        (fun hz => absurd (BitVec.eq_of_toNat_eq hz) hanNe0) haTrim
        (by dsimp only [an] at hm3; fperm hm3) with ⟨hoL, hm3Re, hwf', hdec'⟩
      refine hQ 1#64 _ tXs m3 (Or.inr rfl) hoL rfl (by fperm hm3Re)
        (fun _ => ⟨hwf', by rw [hdec', hbVal0, Int.add_zero, haDec']⟩)
    · fguard_split hsame hdiff
      · fsteps_straight
        have hmSplit : (array64 (a + (2 : BitVec 64) * 8) (aXs.drop 2) ⋆
            array64 (b + (2 : BitVec 64) * 8) (bXs.drop 2) ⋆ array64 tmp0 tXs ⋆
            (array64 a (aXs.take 2) ⋆ array64 b (bXs.take 2) ⋆ array64 out oXs ⋆ R)) m := by
          rw [h16]
          fperm (sbn_split_2slots a b aXs bXs (array64 out oXs ⋆ array64 tmp0 tXs ⋆ R) m h2a h2b
            (by fperm hm))
        apply wp_call_of_spec; apply hAdd
        dsimp only [bnAddSpec, vals, Tup.map]; simp only [arg_val_var]
        have hmaxLe := Nat.max_le.mpr ⟨haLenLe, hbLenLe⟩
        refine ⟨aXs.drop 2, bXs.drop 2, tXs,
          array64 a (aXs.take 2) ⋆ array64 b (bXs.take 2) ⋆ array64 out oXs ⋆ R,
          haDrop, hbDrop, Nat.le_trans (Nat.add_le_add_right hmaxLe 1) htLen,
          Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hmaxLe hmlLe) 1) (by decide),
          hmSplit, ?_⟩
        intro tXs' m1 ht1Len htn1Le hsumVal hm1; rw [h16] at hm1
        have hm1Re : (array64 out oXs ⋆ array64 tmp0 tXs' ⋆
            (array64 a aXs ⋆ array64 b bXs ⋆ R)) m1 := by
          have h1 := sbn_rejoin_2slots a b aXs bXs (array64 tmp0 tXs' ⋆ array64 out oXs ⋆ R) m1
            h2a h2b (by fperm hm1)
          fperm h1
        refine sbn_write_res_wp hCopy (val := aMag + bMag) hmlLe hosLen (ht1Len ▸ htn1Le)
          hsumVal haNegBv hm1Re (hFail0 oXs tXs' m1 rfl ht1Len (by fperm hm1Re))
          fun oXs' m2 ho2Len hm2 hwf hdec => hQ 1#64 oXs' tXs' m2 (Or.inr rfl) ho2Len ht1Len
            (by fperm hm2) fun _ => ⟨hwf, by
              rw [hdec, haDec', hbDec']; exact (int_add_signed_eq haNegBv hbNegBv).1 hsame⟩
      · fsteps_straight
        have hmCmp : (array64 (a + (2 : BitVec 64) * 8) (aXs.drop 2) ⋆
            array64 (b + (2 : BitVec 64) * 8) (bXs.drop 2) ⋆
            (array64 a (aXs.take 2) ⋆ array64 b (bXs.take 2) ⋆ array64 out oXs ⋆
              array64 tmp0 tXs ⋆ R)) m := by
          rw [h16]
          fperm (sbn_split_2slots a b aXs bXs (array64 out oXs ⋆ array64 tmp0 tXs ⋆ R) m h2a h2b
            (by fperm hm))
        clear hm
        apply wp_call_of_spec; apply hCmp
        dsimp only [bnCmpSpec, vals, Tup.map]; simp only [arg_val_var]
        refine ⟨aXs.drop 2, bXs.drop 2,
          array64 a (aXs.take 2) ⋆ array64 b (bXs.take 2) ⋆ array64 out oXs ⋆ array64 tmp0 tXs ⋆ R,
          haDrop, hbDrop, hmCmp, ?_⟩
        fguard_split hcmp0 hcmpNe0
        · have heqMag : aMag = bMag := (cmpResult64_eq0_eq aMag bMag).mp hcmp0
          fsteps_straight
          refine wp_store_array64 (addr_mul8_0 out) (Nat.lt_of_lt_of_le (by decide) h2o)
            (by fperm hmCmp) fun m1 hm1 => ?_
          fsteps_straight
          refine wp_store_array64 (addr_mul8_1 out) (set_lt (Nat.lt_of_lt_of_le (by decide) h2o))
            hm1 fun m2 hm2 => ?_
          fsteps_straight; rw [h16] at hm2
          have hm2Re : (array64 a aXs ⋆ array64 b bXs ⋆ array64 out ((oXs.set 0 0#64).set 1 0#64) ⋆
              array64 tmp0 tXs ⋆ R) m2 := by
            have h1 := sbn_rejoin_2slots a b aXs bXs
              (array64 out ((oXs.set 0 0#64).set 1 0#64) ⋆ array64 tmp0 tXs ⋆ R) m2 h2a h2b
              (by fperm hm2)
            fperm h1
          rcases sbnSlotWf_zero_write oXs maxLimbs.toNat (Nat.add_comm _ 2 ▸ hosLen) with
            ⟨hwf, hdec⟩
          refine hQ 1#64 _ tXs m2 (Or.inr rfl) (len_set (len_set rfl)) rfl hm2Re
            (fun _ => ⟨hwf, ?_⟩)
          rw [hdec, haDec', hbDec', heqMag]
          have h := (int_add_signed_eq haNegBv hbNegBv).2.1 hdiff (Nat.le_refl bMag)
          rw [Nat.sub_self] at h
          rcases haNegBv with ha0 | ha1
          · rw [ha0] at h ⊢; exact h
          · rw [ha1] at h ⊢; exact h
        · fguard_split hcmpGt hcmpLe
          · have hgtMag : bMag < aMag := (cmpResult64_gt0_iff aMag bMag).mp hcmpGt
            fsteps_straight; apply wp_call_of_spec; apply hSub
            dsimp only [bnSubSpec, vals, Tup.map]; simp only [arg_val_var]
            refine ⟨aXs.drop 2, bXs.drop 2, tXs,
              array64 a (aXs.take 2) ⋆ array64 b (bXs.take 2) ⋆ array64 out oXs ⋆ R,
              haDrop, hbDrop, Nat.le_trans haLenLe (Nat.le_trans (Nat.le_succ _) htLen),
              Nat.le_of_lt hgtMag, by fperm hmCmp, fun tXs' m1 ht1Len htn1Le hdiffVal hm1 => ?_⟩
            rw [h16] at hm1
            refine sbn_add_signed_sub_cont hCopy a b out tmp0 aXs bXs oXs tXs' R m1 maxLimbs
              aneg aMag bMag hmlLe hosLen h2a h2b haNegBv hm1 (ht1Len ▸ htn1Le) hdiffVal
              (hFail0 oXs tXs' m1 rfl ht1Len (by
                have h1 := sbn_rejoin_2slots a b aXs bXs (array64 tmp0 tXs' ⋆ array64 out oXs ⋆ R)
                  m1 h2a h2b (by fperm hm1)
                fperm h1)) fun oXs' m2 ho2Len hm2 hwf hdec =>
              hQ 1#64 oXs' tXs' m2 (Or.inr rfl) ho2Len ht1Len hm2 fun _ => ⟨hwf, by
                rw [hdec, haDec', hbDec']
                exact (int_add_signed_eq haNegBv hbNegBv).2.1 hdiff (Nat.le_of_lt hgtMag)⟩
          · have hltMag : aMag < bMag := lt_of_cmp_not_eq0_not_gt0 hcmpNe0 hcmpLe
            fsteps_straight; apply wp_call_of_spec; apply hSub
            dsimp only [bnSubSpec, vals, Tup.map]; simp only [arg_val_var]
            refine ⟨bXs.drop 2, aXs.drop 2, tXs,
              array64 a (aXs.take 2) ⋆ array64 b (bXs.take 2) ⋆ array64 out oXs ⋆ R,
              hbDrop, haDrop, Nat.le_trans hbLenLe (Nat.le_trans (Nat.le_succ _) htLen),
              Nat.le_of_lt hltMag, by fperm hmCmp, fun tXs' m1 ht1Len htn1Le hdiffVal hm1 => ?_⟩
            rw [h16] at hm1
            refine sbn_add_signed_sub_cont hCopy a b out tmp0 aXs bXs oXs tXs' R m1 maxLimbs
              bneg bMag aMag hmlLe hosLen h2a h2b hbNegBv (by fperm hm1) (ht1Len ▸ htn1Le) hdiffVal
              (hFail0 oXs tXs' m1 rfl ht1Len (by
                have h1 := sbn_rejoin_2slots a b aXs bXs (array64 tmp0 tXs' ⋆ array64 out oXs ⋆ R)
                  m1 h2a h2b (by fperm hm1)
                fperm h1)) fun oXs' m2 ho2Len hm2 hwf hdec =>
              hQ 1#64 oXs' tXs' m2 (Or.inr rfl) ho2Len ht1Len hm2 fun _ => ⟨hwf, by
                rw [hdec, haDec', hbDec']
                exact (int_add_signed_eq haNegBv hbNegBv).2.2 hdiff (Nat.le_of_lt hltMag)⟩

/-! ## 4. `sbn_mul_acc_wp`, `sbn_finish_wp`, `sbn_finish_mod_wp` -/

private theorem sbn_mul_acc_split_wa {acc wSlot aSlot tmp0 tmp1 : BitVec 64}
    {accXs wXs aXs t0Xs t1Xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hwLen : 2 ≤ wXs.length) (haLen : 2 ≤ aXs.length)
    (hm : (array64 acc accXs ⋆ array64 wSlot wXs ⋆ array64 aSlot aXs ⋆
      array64 tmp0 t0Xs ⋆ array64 tmp1 t1Xs ⋆ R) m) :
    (array64 (wSlot + (2 : BitVec 64) * (8 : BitVec 64)) (wXs.drop 2) ⋆
      array64 (aSlot + (2 : BitVec 64) * (8 : BitVec 64)) (aXs.drop 2) ⋆
      array64 tmp0 t0Xs ⋆
      (array64 wSlot (wXs.take 2) ⋆ array64 aSlot (aXs.take 2) ⋆ array64 acc accXs ⋆
        array64 tmp1 t1Xs ⋆ R)) m := by
  have h1 := hm
  rw [sbnSlot_split2 wSlot wXs hwLen, sbnSlot_split2 aSlot aXs haLen] at h1
  rw [show (2 : BitVec 64) * (8 : BitVec 64) = 16#64 from rfl]
  fperm h1

private theorem sbn_mul_acc_rejoin_wa {acc wSlot aSlot tmp0 tmp1 : BitVec 64}
    {accXs wXs aXs t0Xs' t1Xs : List (BitVec 64)} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hwLen : 2 ≤ wXs.length) (haLen : 2 ≤ aXs.length)
    (hm1 : (array64 (wSlot + (2 : BitVec 64) * (8 : BitVec 64)) (wXs.drop 2) ⋆
      array64 (aSlot + (2 : BitVec 64) * (8 : BitVec 64)) (aXs.drop 2) ⋆
      array64 tmp0 t0Xs' ⋆
      (array64 wSlot (wXs.take 2) ⋆ array64 aSlot (aXs.take 2) ⋆ array64 acc accXs ⋆
        array64 tmp1 t1Xs ⋆ R)) m1) :
    (array64 acc accXs ⋆ array64 wSlot wXs ⋆ array64 aSlot aXs ⋆
      array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs ⋆ R) m1 := by
  rw [show (2 : BitVec 64) * (8 : BitVec 64) = 16#64 from rfl] at hm1
  rw [sbnSlot_split2 wSlot wXs hwLen, sbnSlot_split2 aSlot aXs haLen]
  fperm hm1

private theorem accBn_split_side (isPos : Bool) (acc pLen0 nLen0 : BitVec 64)
    (pBody0 nBody0 tail0 : List (BitVec 64)) (cap : Nat) (F : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell64 acc pLen0 ⋆ array64 (acc + 8#64) pBody0 ⋆
      cell64 (acc + BitVec.ofNat 64 (8 * (cap + 1))) nLen0 ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (cap + 2))) nBody0 ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap + 1)))) tail0 ⋆ F) m) :
    let sideIdx := if isPos then 0 else cap + 1
    let otherIdx := if isPos then cap + 1 else 0
    (cell64 (acc + BitVec.ofNat 64 (8 * sideIdx)) (if isPos then pLen0 else nLen0) ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (sideIdx + 1))) (if isPos then pBody0 else nBody0) ⋆
      cell64 (acc + BitVec.ofNat 64 (8 * otherIdx)) (if isPos then nLen0 else pLen0) ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (otherIdx + 1))) (if isPos then nBody0 else pBody0) ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap + 1)))) tail0 ⋆ F) m := by
  cases isPos
  · simp only [Bool.false_eq_true, ↓reduceIte, show (0 : Nat) + 1 = 1 by rfl,
      show 8 * 0 = 0 from rfl, BitVec.add_zero, show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl]
    fperm hm
  · simp only [↓reduceIte, show (0 : Nat) + 1 = 1 by rfl, show 8 * 0 = 0 from rfl, BitVec.add_zero,
      show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl]
    exact hm

private theorem accBn_rejoin_side_upd (isPos : Bool) (acc pLen0 nLen0 newLen : BitVec 64)
    (pBody0 nBody0 body' tail0 : List (BitVec 64)) (cap : Nat) (F : Mem 64 → Prop) (m : Mem 64)
    (hpB : pBody0.length = cap) (hnB : nBody0.length = cap) (hb' : body'.length = cap)
    (hm : (cell64 (acc + BitVec.ofNat 64 (8 * (if isPos then 0 else cap + 1))) newLen ⋆
      array64 (acc + BitVec.ofNat 64 (8 * ((if isPos then 0 else cap + 1) + 1))) body' ⋆
      cell64 (acc + BitVec.ofNat 64 (8 * (if isPos then cap + 1 else 0)))
        (if isPos then nLen0 else pLen0) ⋆
      array64 (acc + BitVec.ofNat 64 (8 * ((if isPos then cap + 1 else 0) + 1)))
        (if isPos then nBody0 else pBody0) ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap + 1)))) tail0 ⋆ F) m) :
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
    have hsb : sideBody.length = cap := by cases isPos <;> simp [sideBody, hpB, hnB]
    rw [show body'.length = newLen.toNat + (cap - newLen.toNat) by
      simp only [body', List.length_append, List.length_take_of_le hsrc, List.length_drop, hsb]]
    exact Nat.add_sub_of_le hnewLen
  have hlen' : accXs'.length = accLen := by
    have hsum : ∀ l1 l2 : List (BitVec 64), l1.length = cap → l2.length = cap →
        ∀ a b : BitVec 64, (a :: l1 ++ b :: l2 ++ tail0).length = accLen :=
        fun l1 l2 hl1 hl2 _ _ => by
      simp only [List.length_append, List.length_cons, hl1, hl2, htail]
      rw [show cap + 1 + (cap + 1) = 2 * (cap + 1) from (Nat.two_mul (cap + 1)).symm]
      exact Nat.add_sub_of_le haccBnd
    cases isPos
    · simp only [accXs', Bool.false_eq_true, ↓reduceIte]
      exact hsum pBody0 body' hpB hb' pLen0 newLen
    · simp only [accXs', ↓reduceIte]; exact hsum body' nBody0 hb' hnB newLen nLen0
  have htake : body'.take newLen.toNat = src.take newLen.toNat := by
    dsimp only [body']
    rw [List.take_append_of_le_length (by rw [List.length_take_of_le hsrc]; exact Nat.le_refl _),
      List.take_take, Nat.min_self]
  cases isPos
  · simp only [Bool.false_eq_true, ↓reduceIte, accXs'] at hlen' ⊢
    refine ⟨hb', hlen', accBnWf_of_parts pLen0 newLen pBody0 body' tail0 cap hpB hb' hpLe hnewLen,
      ?_⟩
    rw [accBnVal_of_parts pLen0 newLen pBody0 body' tail0 cap hpB hb' hpLe hnewLen, htake]
  · simp only [↓reduceIte, accXs'] at hlen' ⊢
    refine ⟨hb', hlen', accBnWf_of_parts newLen nLen0 body' nBody0 tail0 cap hb' hnB hnewLen hnLe,
      ?_⟩
    rw [accBnVal_of_parts newLen nLen0 body' nBody0 tail0 cap hb' hnB hnewLen hnLe, htake]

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
  rintro ⟨acc, wSlot, aSlot, tmp0, tmp1, cap, ⟨⟩⟩ m Q X
    ⟨accXs, wXs, aXs, t0Xs, t1Xs, maxLimbs, R, hmlPos, hmlLe, hcapEq,
      hAccWf, hWWf, hAWf, ht0Len, ht1Len, haccLt, hwLt, haLt, ht0Lt, ht1Lt, hm, hQ⟩
  rcases decodeSbnAt_eq_of_wf wXs maxLimbs hWWf with ⟨hwNeg01, hwLenLe, hwBlen, hwZ, _, hwDec⟩
  rcases decodeSbnAt_eq_of_wf aXs maxLimbs hAWf with ⟨haNeg01, haLenLe, haBlen, haZ, _, haDec⟩
  rcases hAccWf with ⟨hAccLen, hpnLe, hnnLe⟩
  have h2w : 2 ≤ wXs.length := Nat.le_trans (Nat.le_add_right 2 _) hwBlen
  have h2a : 2 ≤ aXs.length := Nat.le_trans (Nat.le_add_right 2 _) haBlen
  have hcap130 : cap.toNat ≤ 130 := sbn_cap_le130 hmlLe hcapEq
  have hacc2c : 2 * (cap.toNat + 1) ≤ accXs.length := by simpa only [Nat.zero_add] using hAccLen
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
      hQ 0#64 a' t0' t1' m' (Or.inl rfl) hal ht0l ht1l hm' (fun h => absurd h (by decide))
  unfold Func.wp sbn_mul_acc_body
  fsteps_straight
  refine wp_load64_getD (addr_mul8_1 wSlot) (Nat.lt_of_lt_of_le (by decide) h2w) (by fperm hm) ?_
  fsteps_straight
  refine wp_load64_getD (addr_mul8_1 aSlot) (Nat.lt_of_lt_of_le (by decide) h2a) (by fperm hm) ?_
  fguard_split hwn0 hwnNe0
  · fsteps_straight
    have hwv0 : decodeSbnAt wXs 0 = 0 := by
      rw [hwDec]; change (if wneg.toNat = 0 then Int.ofNat wMag else -Int.ofNat wMag) = 0
      dsimp only [wMag, wn]; rw [hwn0]; simp
    refine hQ 1#64 accXs t0Xs t1Xs m (Or.inr rfl) rfl rfl rfl hm (fun _ => ?_)
    rw [hwv0, Int.zero_mul, Int.add_zero]; exact ⟨⟨hAccLen, hpnLe, hnnLe⟩, rfl⟩
  · fguard_split han0 hanNe0
    · fsteps_straight
      have hav0 : decodeSbnAt aXs 0 = 0 := by
        rw [haDec]; change (if aneg.toNat = 0 then Int.ofNat aMag else -Int.ofNat aMag) = 0
        dsimp only [aMag, an]; rw [han0]; simp
      refine hQ 1#64 accXs t0Xs t1Xs m (Or.inr rfl) rfl rfl rfl hm (fun _ => ?_)
      rw [hav0, Int.mul_zero, Int.add_zero]; exact ⟨⟨hAccLen, hpnLe, hnnLe⟩, rfl⟩
    · fguard_ok (hFail0 accXs t0Xs t1Xs m rfl rfl rfl hm) => _
      have hwaLe : wn.toNat + an.toNat ≤ cap.toNat :=
        hcapEq.symm ▸ Nat.le_trans (Nat.add_le_add hwLenLe haLenLe)
          (Nat.two_mul maxLimbs ▸ Nat.le_add_right _ 2)
      have hmMul := sbn_mul_acc_split_wa h2w h2a hm
      fsteps_straight
      apply wp_call_of_spec; apply hMul
      dsimp only [bnMulSpec, vals, Tup.map]; simp only [arg_val_var]
      have hwDrop : wn.toNat ≤ (wXs.drop 2).length := by
        rw [List.length_drop]; exact Nat.le_trans hwLenLe (Nat.le_sub_of_add_le' hwBlen)
      have haDrop : an.toNat ≤ (aXs.drop 2).length := by
        rw [List.length_drop]; exact Nat.le_trans haLenLe (Nat.le_sub_of_add_le' haBlen)
      refine ⟨wXs.drop 2, aXs.drop 2, t0Xs, array64 wSlot (wXs.take 2) ⋆ array64 aSlot
          (aXs.take 2) ⋆ array64 acc accXs ⋆ array64 tmp1 t1Xs ⋆ R,
        hwDrop, haDrop, Nat.le_trans hwaLe (Nat.le_trans (Nat.le_add_right _ 2) ht0Len),
        Nat.lt_of_le_of_lt (Nat.le_trans hwaLe hcap130) (by decide), hmMul, ?_⟩
      intro t0Xs' m1 ht0'Len hpnLeT0 hprodVal hm1
      have hm1Re := sbn_mul_acc_rejoin_wa h2w h2a hm1
      clear hm1; let pn := limbLenNat (wMag * aMag)
      have hpnLeCap : pn ≤ cap.toNat := by
        have h1 : wMag < 2 ^ (64 * wn.toNat) := by
          simpa [List.length_take_of_le hwDrop] using limbsVal_lt_pow ((wXs.drop 2).take wn.toNat)
        have h2 : aMag < 2 ^ (64 * an.toNat) := by
          simpa [List.length_take_of_le haDrop] using limbsVal_lt_pow ((aXs.drop 2).take an.toNat)
        exact Nat.le_trans (limbLenNat_le_of_lt_pow_lia (by
          rw [Nat.mul_add, Nat.pow_add]; exact Nat.mul_lt_mul'' h1 h2)) hwaLe
      have hpnNat : (BitVec.ofNat 64 pn).toNat = pn :=
        Common.toNat_ofNat_lt64 (Nat.lt_of_le_of_lt (Nat.le_trans hpnLeCap hcap130) (by decide))
      fguard_split hpnBv0 hpnBvNe0
      · fsteps_straight
        have hpn0 : pn = 0 := by
          have h := congrArg BitVec.toNat hpnBv0; rw [hpnNat] at h; exact h
        have hmul0 : wMag * aMag = 0 := by
          cases h : wMag * aMag with
          | zero => rfl
          | succ k =>
            have hpn0' : limbLenNat (k + 1) = 0 := by simpa [pn, h] using hpn0
            exact absurd hpn0' (Nat.ne_of_gt (limbLenNat_pos_iff.mpr (Nat.zero_lt_succ k)))
        have hprodInt : decodeSbnAt wXs 0 * decodeSbnAt aXs 0 = 0 := by
          rw [hwDec, haDec]
          change (if wneg.toNat = 0 then Int.ofNat wMag else -Int.ofNat wMag) *
            (if aneg.toNat = 0 then Int.ofNat aMag else -Int.ofNat aMag) = 0
          have hzm : Int.ofNat wMag * Int.ofNat aMag = 0 := by
            change Int.ofNat (wMag * aMag) = 0; rw [hmul0]; rfl
          rcases hwNegBv with h | h <;> rcases haNegBv with h' | h' <;>
            simp only [h, h', show (0#64 : BitVec 64).toNat = 0 from rfl,
              show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.one_ne_zero, ↓reduceIte,
              Int.neg_mul, Int.mul_neg, hzm, Int.neg_zero]
        refine hQ 1#64 accXs t0Xs' t1Xs m1 (Or.inr rfl) rfl ht0'Len rfl hm1Re (fun _ =>
          ⟨⟨hAccLen, hpnLe, hnnLe⟩, by rw [hprodInt, Int.add_zero]⟩)
      · have h0acc : 0 < accXs.length := acc_idx0_lt hacc2c
        have hc1acc : cap.toNat + 1 < accXs.length := acc_idxc1_lt hacc2c
        let pLen0 := accXs[0]'h0acc; let pBody0 := (accXs.drop 1).take cap.toNat
        let nLen0 := accXs[cap.toNat + 1]'hc1acc
        let nBody0 := (accXs.drop (cap.toNat + 2)).take cap.toNat
        let tail0 := accXs.drop (2 * (cap.toNat + 1))
        obtain ⟨hpBLen, hnBLen⟩ := acc_body_lens hacc2c
        have hpLenEq : pLen0 = accXs.getD 0 0#64 := (getD0_eq_getElem accXs 0 h0acc).symm
        have hnLenEq : nLen0 = accXs.getD (cap.toNat + 1) 0#64 :=
          (getD0_eq_getElem accXs (cap.toNat + 1) hc1acc).symm
        have hp0Le : pLen0.toNat ≤ cap.toNat := hpLenEq.symm ▸ hpnLe
        have hn0Le : nLen0.toNat ≤ cap.toNat := by
          rw [hnLenEq]; simpa only [Nat.zero_add] using hnnLe
        have hAccVal0 : accBnVal accXs 0 cap.toNat =
            Int.ofNat (limbsVal (pBody0.take pLen0.toNat)) -
              Int.ofNat (limbsVal (nBody0.take nLen0.toNat)) :=
          sbn_finish_mod_acc_val0 accXs cap hAccLen hp0Le hn0Le
        fsteps_straight
        refine wp_load64_getD (addr_mul8_0 wSlot) (Nat.lt_of_lt_of_le (by decide) h2w)
          (by fperm hm1Re) ?_
        fsteps_straight
        refine wp_load64_getD (addr_mul8_0 aSlot) (Nat.lt_of_lt_of_le (by decide) h2a)
          (by fperm hm1Re) ?_
        fsteps_straight
        refine wp_join_tup _ _ (fun p m2 => m1 = m2 ∧
          p.1 = if (wneg ^^^ aneg) = 0#64 then 0#64 else cap + 1#64) ?_ ?_
        · rintro ⟨doff, ⟨⟩⟩ m2 ⟨rfl, hdoff⟩; change doff = _ at hdoff
          let isPos := decide ((wneg ^^^ aneg) = 0#64)
          let sideIdx := if isPos then 0 else cap.toNat + 1
          let otherIdx := if isPos then cap.toNat + 1 else 0
          let sideLen := if isPos then pLen0 else nLen0
          let otherLen := if isPos then nLen0 else pLen0
          let sideBody := if isPos then pBody0 else nBody0
          let otherBody := if isPos then nBody0 else pBody0
          rcases (show doff.toNat = sideIdx ∧
              acc + doff * 8 = acc + BitVec.ofNat 64 (8 * sideIdx) ∧
              acc + doff * 8 + (1 : BitVec 64) * 8 = acc + BitVec.ofNat 64 (8 * (sideIdx + 1)) by
            by_cases hsign : wneg ^^^ aneg = 0#64
            · simp [isPos, sideIdx, hdoff, hsign]
            · simp only [isPos, sideIdx, hdoff, hsign, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hc1 : (cap + 1#64).toNat = cap.toNat + 1 :=
                bv64_add1_toNat cap (Nat.lt_of_le_of_lt (Nat.succ_le_succ hcap130) (by decide))
              exact ⟨hc1, Common.addr_mul8 acc (cap + 1#64) (cap.toNat + 1) hc1,
                acc_addr_n2 acc cap hcap130⟩) with ⟨hdoffNat, hcellPtr, hbodyPtr⟩
          have hprodSide : decodeSbnAt wXs 0 * decodeSbnAt aXs 0 =
              if isPos then Int.ofNat (wMag * aMag) else -Int.ofNat (wMag * aMag) := by
            rw [hwDec, haDec]
            change (if wneg.toNat = 0 then Int.ofNat wMag else -Int.ofNat wMag) *
              (if aneg.toNat = 0 then Int.ofNat aMag else -Int.ofNat aMag) = _
            rcases hwNegBv with hwv | hwv <;> rcases haNegBv with hav | hav <;>
              simp [isPos, hwv, hav, show (0#64 : BitVec 64).toNat = 0 from rfl,
                show (1#64 : BitVec 64).toNat = 1 from rfl, Int.mul_neg, Int.neg_mul, Int.neg_neg,
                show (0#64 ^^^ 0#64 : BitVec 64) = 0#64 from rfl,
                show (0#64 ^^^ 1#64 : BitVec 64) = 1#64 from rfl,
                show (1#64 ^^^ 0#64 : BitVec 64) = 1#64 from rfl,
                show (1#64 ^^^ 1#64 : BitVec 64) = 0#64 from rfl] <;> rfl
          have hsideBLen : sideBody.length = cap.toNat := by
            cases hps : isPos <;> simp only [hps, sideBody, Bool.false_eq_true, ↓reduceIte]
            · exact hnBLen
            · exact hpBLen
          have hsideLe : sideLen.toNat ≤ cap.toNat := by
            cases hps : isPos <;> simp [hps, sideLen, hp0Le, hn0Le]
          have hSideBnd : sideIdx < accXs.length := by
            cases hps : isPos <;> simp [hps, sideIdx, h0acc, hc1acc]
          have hSideElem : accXs[sideIdx]'hSideBnd = sideLen := by
            cases hps : isPos <;> simp [hps, sideIdx, sideLen, pLen0, nLen0]
          let Fother := cell64 (acc + BitVec.ofNat 64 (8 * sideIdx)) sideLen ⋆
            cell64 (acc + BitVec.ofNat 64 (8 * otherIdx)) otherLen ⋆
            array64 (acc + BitVec.ofNat 64 (8 * (otherIdx + 1))) otherBody ⋆
            array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail0
          fsteps_straight
          refine wp_load_array64 (Common.addr_mul8 acc doff sideIdx hdoffNat) hSideBnd
            (by fperm hm1Re) ?_
          rw [hSideElem]
          have hAccSplit0 : (cell64 acc pLen0 ⋆ array64 (acc + 8#64) pBody0 ⋆
              cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) nLen0 ⋆
              array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2))) nBody0 ⋆
              array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail0 ⋆
              (array64 wSlot wXs ⋆ array64 aSlot aXs ⋆ array64 tmp0 t0Xs' ⋆
                array64 tmp1 t1Xs ⋆ R)) m1 := by
            rw [accBn_split acc accXs cap.toNat hacc2c] at hm1Re; fperm hm1Re
          have hAccSplit := accBn_split_side isPos acc pLen0 nLen0 pBody0 nBody0 tail0 cap.toNat
            (array64 wSlot wXs ⋆ array64 aSlot aXs ⋆ array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs ⋆ R)
            m1 hAccSplit0
          dsimp only at hAccSplit; clear hm1Re
          fsteps_straight
          apply wp_call_of_spec; apply hAdd
          dsimp only [bnAddSpec, vals, Tup.map, Prod.fst]; simp only [arg_val_var]
          rw [hbodyPtr]
          have hmaxLe := Nat.max_le.mpr ⟨hsideLe, hpnLeCap⟩
          refine ⟨sideBody, t0Xs', t1Xs, Fother ⋆ array64 wSlot wXs ⋆ array64 aSlot aXs ⋆ R,
            hsideBLen.symm ▸ hsideLe, hpnNat.symm ▸ ht0'Len ▸ hpnLeT0,
            hpnNat.symm ▸ Nat.le_trans (Nat.add_le_add_right hmaxLe 1)
              (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) _) ht1Len),
            hpnNat.symm ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_right
              (Nat.le_trans hmaxLe hcap130) 1) (by decide),
            by dsimp only [Fother, otherIdx, otherLen, otherBody]; fperm hAccSplit, ?_⟩
          intro t1Xs' m2 ht1'Len hrnLeT1 hsumS hm2
          let sSum := limbsVal (sideBody.take sideLen.toNat) + wMag * aMag
          have hsSumEq : limbsVal (sideBody.take sideLen.toNat) +
              limbsVal (t0Xs'.take (BitVec.ofNat 64 pn).toNat) = sSum := by
            rw [hpnNat, hprodVal]
          rw [hsSumEq] at hrnLeT1 hsumS ⊢
          have hm2Re : (array64 acc accXs ⋆ array64 wSlot wXs ⋆ array64 aSlot aXs ⋆
              array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs' ⋆ R) m2 := by
            have h1 : ((cell64 acc pLen0 ⋆ array64 (acc + 8#64) pBody0 ⋆
                cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) nLen0 ⋆
                array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2))) nBody0 ⋆
                array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail0) ⋆
                (array64 wSlot wXs ⋆ array64 aSlot aXs ⋆ array64 tmp0 t0Xs' ⋆
                  array64 tmp1 t1Xs' ⋆ R)) m2 := by
              cases hps : isPos <;>
                simp only [hps, Bool.false_eq_true, ↓reduceIte, sideIdx, sideLen, sideBody, Fother,
                  otherIdx, otherLen, otherBody, show (0 : Nat) + 1 = 1 by rfl,
                  show 8 * 0 = 0 from rfl, BitVec.add_zero,
                  show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl] at hm2 ⊢
              · fperm hm2
              · fperm hm2
            rw [← accBn_split acc accXs cap.toNat hacc2c] at h1; fperm h1
          fguard_ok (hFail0 accXs t0Xs' t1Xs' m2 rfl ht0'Len ht1'Len hm2Re) => hrnLe0
          have hrnLt64 : limbLenNat sSum < 2 ^ 64 :=
            Nat.lt_of_le_of_lt hrnLeT1 (Nat.lt_trans ht1Lt (by decide))
          have hrnNat : (BitVec.ofNat 64 (limbLenNat sSum)).toNat = limbLenNat sSum :=
            Common.toNat_ofNat_lt64 hrnLt64
          have hrnLeCap : limbLenNat sSum ≤ cap.toNat := hrnNat ▸ hrnLe0
          have hCopySp : (array64 (acc + BitVec.ofNat 64 (8 * (sideIdx + 1))) sideBody ⋆
              array64 tmp1 t1Xs' ⋆ (Fother ⋆ array64 wSlot wXs ⋆ array64 aSlot aXs ⋆
                array64 tmp0 t0Xs' ⋆ R)) m2 := by clear hm2Re; fperm hm2
          fsteps_straight
          apply wp_call_of_spec; apply hCopy
          dsimp only [bnCopySpec, vals, Tup.map]; simp only [arg_val_var]
          rw [hbodyPtr]
          refine ⟨sideBody, t1Xs', Fother ⋆ array64 wSlot wXs ⋆ array64 aSlot aXs ⋆
              array64 tmp0 t0Xs' ⋆ R, hsideBLen.symm ▸ hrnNat.symm ▸ hrnLeCap,
            hrnNat.symm ▸ ht1'Len ▸ hrnLeT1, hCopySp, ?_⟩
          intro m3 hm3
          clear hm2 hm2Re; dsimp only [Fother] at hm3; rw [← hcellPtr] at hm3
          fsteps_straight
          refine wp_store_cell64 (v0 := sideLen) (by
            change (cell64 (acc + doff * 8) sideLen ⋆ _) m3; fperm hm3) fun m4 hm4 => ?_
          fsteps_straight
          let newLen := BitVec.ofNat 64 (limbLenNat sSum)
          let body' := t1Xs'.take newLen.toNat ++ sideBody.drop newLen.toNat
          let accXs' := if isPos then newLen :: body' ++ nLen0 :: nBody0 ++ tail0
            else pLen0 :: pBody0 ++ newLen :: body' ++ tail0
          rcases accBn_upd_wf_val isPos pLen0 nLen0 newLen pBody0 nBody0 t1Xs' tail0 cap.toNat
            accXs.length hpBLen hnBLen hp0Le hn0Le (hrnNat.symm ▸ hrnLeCap)
            (hrnNat.symm ▸ ht1'Len ▸ hrnLeT1) (by simp [tail0, List.length_drop]) hacc2c with
            ⟨hb'Len, haccLen', hwf', hval'⟩
          have hm4Re : (array64 acc accXs' ⋆ array64 wSlot wXs ⋆ array64 aSlot aXs ⋆
              array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs' ⋆ R) m4 := by
            dsimp only [Arg.val] at hm4; rw [hcellPtr] at hm4
            dsimp only [otherIdx, otherLen, otherBody] at hm4
            have hR := accBn_rejoin_side_upd isPos acc pLen0 nLen0 newLen pBody0 nBody0 body' tail0
              cap.toNat (array64 wSlot wXs ⋆ array64 aSlot aXs ⋆ array64 tmp0 t0Xs' ⋆
                array64 tmp1 t1Xs' ⋆ R) m4 hpBLen hnBLen hb'Len (by fperm hm4)
            fperm hR
          refine hQ 1#64 accXs' t0Xs' t1Xs' m4 (Or.inr rfl) haccLen' ht0'Len ht1'Len hm4Re
            (fun _ => ⟨hwf', ?_⟩)
          rw [hval', hAccVal0, hprodSide]
          have hsum' : limbsVal (t1Xs'.take newLen.toNat) = sSum := by
            dsimp only [newLen]; rw [hrnNat, hsumS]
          rw [hsum']; dsimp only [sSum, sideBody, sideLen]
          cases hps : isPos
          · simp only [Bool.false_eq_true, ↓reduceIte]
            change Int.ofNat _ - (Int.ofNat _ + Int.ofNat _) = _
            rw [Int.sub_eq_add_neg, Int.neg_add, Int.sub_eq_add_neg, Int.add_assoc]
          · simp only [↓reduceIte]
            change (Int.ofNat _ + Int.ofNat _) - Int.ofNat _ = _
            rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_right_comm]
        · intro Jd hJd
          fguard_split h0 hne
          · fsteps_straight
            exact hJd (0#64, ()) m1
              ⟨rfl, by dsimp only [wneg, aneg]; rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]⟩
          · fsteps_straight
            exact hJd (cap + 1#64, ()) m1
              ⟨rfl, by dsimp only [wneg, aneg]; rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]⟩

private theorem sbn_acc_rejoin_frame {acc cap : BitVec 64} {accXs : List (BitVec 64)}
    {F : Mem 64 → Prop} {m : Mem 64} (hAccLen : 0 + 2 * (cap.toNat + 1) ≤ accXs.length)
    (hm : (array64 (acc + 8#64) ((accXs.drop 1).take cap.toNat) ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2)))
        ((accXs.drop (cap.toNat + 2)).take cap.toNat) ⋆
      (cell64 acc (accXs[0]'(acc_idx0_lt0 hAccLen)) ⋆
        cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1)))
          (accXs[cap.toNat + 1]'(acc_idxc1_lt0 hAccLen)) ⋆
        array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1))))
          (accXs.drop (2 * (cap.toNat + 1))) ⋆ F)) m) :
    (array64 acc accXs ⋆ F) m := by
  rw [accBn_split acc accXs cap.toNat (Nat.zero_add (2 * (cap.toNat + 1)) ▸ hAccLen)]; fperm hm

private theorem sbn_acc_split_frame {acc cap : BitVec 64} {accXs : List (BitVec 64)}
    {F : Mem 64 → Prop} {m : Mem 64} (hAccLen : 0 + 2 * (cap.toNat + 1) ≤ accXs.length)
    (hm : (array64 acc accXs ⋆ F) m) :
    (array64 (acc + (1 : BitVec 64) * (8 : BitVec 64)) ((accXs.drop 1).take cap.toNat) ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2)))
        ((accXs.drop (cap.toNat + 2)).take cap.toNat) ⋆
      (cell64 acc (accXs[0]'(acc_idx0_lt0 hAccLen)) ⋆
        cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1)))
          (accXs[cap.toNat + 1]'(acc_idxc1_lt0 hAccLen)) ⋆
        array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1))))
          (accXs.drop (2 * (cap.toNat + 1))) ⋆ F)) m := by
  rw [accBn_split acc accXs cap.toNat (Nat.zero_add (2 * (cap.toNat + 1)) ▸ hAccLen)] at hm
  rw [show (1 : BitVec 64) * (8 : BitVec 64) = 8#64 from rfl]
  fperm hm

private theorem sbn_finish_write_nz_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    {out tmp0 : BitVec 64} {oXs t0Xs' : List (BitVec 64)} {F : Mem 64 → Prop} {m1 : Mem 64}
    {maxLimbs : BitVec 64} (signBv : BitVec 64) (diffVal : Nat)
    (hmlLe : maxLimbs.toNat ≤ 64) (hosLen : maxLimbs.toNat + 2 ≤ oXs.length)
    (ht0Len' : limbLenNat diffVal ≤ t0Xs'.length)
    (hdiffVal : limbsVal (t0Xs'.take (limbLenNat diffVal)) = diffVal)
    (hs01 : signBv = 0#64 ∨ signBv = 1#64) (hdiffPos : 0 < diffVal)
    (hm1 : (array64 out oXs ⋆ array64 tmp0 t0Xs' ⋆ F) m1)
    (hFail : Q (0#64, ()) m1)
    (hOk : ∀ (oXs' : List (BitVec 64)) (m4 : Mem 64), oXs'.length = oXs.length →
      (array64 out oXs' ⋆ array64 tmp0 t0Xs' ⋆ F) m4 →
      sbnSlotWf oXs' 0 maxLimbs.toNat →
      decodeSbnAt oXs' 0 =
        (if signBv = 0#64 then Int.ofNat diffVal else -Int.ofNat diffVal) →
      Q (1#64, ()) m4) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl, args :=
        (Arg.var (BitVec.ofNat 64 (limbLenNat diffVal)), Arg.var maxLimbs, ()) } fun pgt =>
      Expr.jnz (Arg.var pgt.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 8, ()) }
          fun o0a =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var out, Arg.var o0a.fst, ()) } fun o0 =>
      Expr.store (t := i64) (Arg.imm (t := i64) signBv) (Arg.var o0.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 1, Arg.imm 8, ()) }
          fun o1a =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var out, Arg.var o1a.fst, ()) } fun o1 =>
      Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 (limbLenNat diffVal))) (Arg.var o1.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 2, Arg.imm 8, ()) }
          fun o2a =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var out, Arg.var o2a.fst, ()) } fun o2 =>
      Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
        (Arg.var o2.fst, Arg.var tmp0, Arg.var (BitVec.ofNat 64 (limbLenNat diffVal)), ())
        fun _ => Expr.ret (Arg.imm (t := i64) 1, ()))))) m1 := by
  have hrnLt64 : limbLenNat diffVal < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans ht0Len' (sbn_array64_len2 hm1)) (by decide)
  have hrnPos : 0 < limbLenNat diffVal := limbLenNat_pos_iff.mpr hdiffPos
  have h2os : 2 ≤ oXs.length := Nat.le_trans (Nat.le_add_left 2 _) hosLen
  have hrnNat : (BitVec.ofNat 64 (limbLenNat diffVal)).toNat = limbLenNat diffVal :=
    Common.toNat_ofNat_lt64 hrnLt64
  fguard_ok hFail => hrnLe0
  have hrnLe : limbLenNat diffVal ≤ maxLimbs.toNat := hrnNat ▸ hrnLe0
  fsteps_straight
  refine wp_store_array64 (addr_mul8_0 out) (Nat.lt_of_lt_of_le (by decide) h2os) (sep2_1 hm1)
    fun m2 hm2 => ?_
  fsteps_straight
  refine wp_store_array64 (addr_mul8_1 out) (set_lt (Nat.lt_of_lt_of_le (by decide) h2os)) hm2
    fun m3 hm3 => ?_
  fsteps_straight
  dsimp only [Arg.val] at hm3; rw [list_set01_eq oXs signBv _ h2os] at hm3
  have h16 : (2 : BitVec 64) * 8 = 16#64 := rfl
  have hm3Split : (array64 (out + (2 : BitVec 64) * 8) (oXs.drop 2) ⋆ array64 tmp0 t0Xs' ⋆
      (array64 out [signBv, BitVec.ofNat 64 (limbLenNat diffVal)] ⋆ F)) m3 := by
    rw [← sbnSlot_join2 out signBv _ (oXs.drop 2)] at hm3; rw [h16]; fperm hm3
  have hoDrop : maxLimbs.toNat ≤ (oXs.drop 2).length := by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le hosLen
  apply wp_call_of_spec; apply hCopy
  dsimp only [bnCopySpec, vals, Tup.map]; simp only [arg_val_var]
  refine ⟨oXs.drop 2, t0Xs', array64 out [signBv, BitVec.ofNat 64 (limbLenNat diffVal)] ⋆ F,
    hrnNat.symm ▸ Nat.le_trans hrnLe hoDrop, hrnNat.symm ▸ ht0Len', hm3Split, ?_⟩
  intro m4 hm4; fsteps_straight
  let body' := t0Xs'.take (limbLenNat diffVal) ++ (oXs.drop 2).drop (limbLenNat diffVal)
  let oXs' := signBv :: BitVec.ofNat 64 (limbLenNat diffVal) :: body'
  have hm4Re : (array64 out oXs' ⋆ array64 tmp0 t0Xs' ⋆ F) m4 := by
    rw [h16, hrnNat] at hm4; rw [← sbnSlot_join2 out signBv _ body']; fperm hm4
  rcases sbnSlotWf_of_trimmed_copy signBv t0Xs' (oXs.drop 2) maxLimbs.toNat
    (limbLenNat diffVal) hmlLe hrnLe ht0Len' hoDrop hs01 (fun hz => absurd hz (Nat.ne_of_gt hrnPos))
    (by rw [hdiffVal]) with ⟨hwf, hdec⟩
  have hoXs'L : oXs'.length = oXs.length := by
    have hbL : body'.length = oXs.length - 2 := by
      rw [List.length_append, List.length_take_of_le ht0Len', List.length_drop, List.length_drop,
        Nat.add_sub_of_le (Nat.le_trans hrnLe (Nat.le_sub_of_add_le hosLen))]
    simp only [oXs', List.length_cons, hbL]; exact Nat.sub_add_cancel h2os
  exact hOk oXs' m4 hoXs'L hm4Re hwf (by rw [hdec, hdiffVal])

/-- WP soundness of `sbn_finish(acc_slot, out_slot, tmp0, cap, max_limbs)`. -/
public theorem sbn_finish_wp (Γ : Env)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec) :
    ∀ xs m Q X, sbnFinishSpec xs m Q X → Func.wp Γ sbn_finish_body xs m Q X := by
  rintro ⟨acc, out, tmp0, cap, maxLimbs, ⟨⟩⟩ m Q X
    ⟨accXs, oXs, t0Xs, R, hmlPos, hmlLe, hcapEq, hAccWf, hosLen, ht0Len,
      haccLt, hoLt, ht0Lt, hm, hQ⟩
  rcases hAccWf with ⟨hAccLen, hpnLe, hnnLe⟩
  have hcap130 : cap.toNat ≤ 130 := sbn_cap_le130 hmlLe hcapEq
  have hacc2c : 2 * (cap.toNat + 1) ≤ accXs.length := by simpa only [Nat.zero_add] using hAccLen
  have h0acc : 0 < accXs.length := acc_idx0_lt hacc2c
  have hc1acc : cap.toNat + 1 < accXs.length := acc_idxc1_lt hacc2c
  have h2os : 2 ≤ oXs.length := Nat.le_trans (Nat.le_add_left 2 _) hosLen
  let pLen := accXs[0]'h0acc; let pBody := (accXs.drop 1).take cap.toNat
  let nLen := accXs[cap.toNat + 1]'hc1acc
  let nBody := (accXs.drop (cap.toNat + 2)).take cap.toNat
  let tail := accXs.drop (2 * (cap.toNat + 1))
  let pVal := limbsVal (pBody.take pLen.toNat); let nVal := limbsVal (nBody.take nLen.toNat)
  obtain ⟨hpBLen, hnBLen⟩ := acc_body_lens hacc2c
  have hpLenLe : pLen.toNat ≤ cap.toNat := by
    rwa [getD0_eq_getElem accXs 0 h0acc] at hpnLe
  have hnLenLe : nLen.toNat ≤ cap.toNat := by
    simp only [Nat.zero_add] at hnnLe; rwa [getD0_eq_getElem accXs (cap.toNat + 1) hc1acc] at hnnLe
  have hAccVal0 : accBnVal accXs 0 cap.toNat = Int.ofNat pVal - Int.ofNat nVal :=
    sbn_finish_mod_acc_val0 accXs cap hAccLen hpLenLe hnLenLe
  have hc1Eq : (cap + 1).toNat = cap.toNat + 1 :=
    bv64_add1_toNat cap (Nat.lt_of_le_of_lt (Nat.succ_le_succ hcap130) (by decide))
  have haddrN2 := acc_addr_n2 acc cap hcap130
  have hFail0 : ∀ (o' t0' : List (BitVec 64)) (m' : Mem 64),
      o'.length = oXs.length → t0'.length = t0Xs.length →
      (array64 acc accXs ⋆ array64 out o' ⋆ array64 tmp0 t0' ⋆ R) m' → Q (0#64, ()) m' :=
    fun o' t0' m' hol ht0l hm' =>
      hQ 0#64 o' t0' m' (Or.inl rfl) hol ht0l hm' (fun h => absurd h (by decide))
  unfold Func.wp sbn_finish_body
  refine wp_ld_acc01 hc1Eq h0acc hc1acc (sep3_1 hm) ?_
  have hAccSplit := sbn_acc_split_frame (acc := acc) hAccLen (m := m)
    (F := array64 out oXs ⋆ array64 tmp0 t0Xs ⋆ R) (by fperm hm)
  fsteps_straight
  apply wp_call_of_spec; apply hCmp
  dsimp only [bnCmpSpec, vals, Tup.map, lift2, Arg.val]; rw [haddrN2]
  refine ⟨pBody, nBody, cell64 acc pLen ⋆ cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1)))
      nLen ⋆ array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail ⋆
      array64 out oXs ⋆ array64 tmp0 t0Xs ⋆ R,
    hpBLen.symm ▸ hpLenLe, hnBLen.symm ▸ hnLenLe,
    by dsimp only [pLen, pBody, nLen, nBody, tail] at hAccSplit ⊢; fperm hAccSplit, ?_⟩
  clear hm
  fguard_split hcmp0 hcmpNe0
  · have heq : pVal = nVal := (cmpResult64_eq0_eq pVal nVal).mp hcmp0
    refine wp_st_imm_pair h2os (by fperm hAccSplit) fun m2 hm2 => ?_
    fsteps_straight
    have hm2Re := sbn_acc_rejoin_frame (acc := acc) hAccLen (m := m2)
      (F := array64 out ((oXs.set 0 0#64).set 1 0#64) ⋆ array64 tmp0 t0Xs ⋆ R)
      (by rw [show (1 : BitVec 64) * 8 = 8#64 from rfl] at hm2; fperm hm2)
    rcases sbnSlotWf_zero_write oXs maxLimbs.toNat (Nat.add_comm _ 2 ▸ hosLen) with ⟨hwf, hdec⟩
    refine hQ 1#64 _ t0Xs m2 (Or.inr rfl) (len_set (len_set rfl)) rfl (by fperm hm2Re)
      (fun _ => ⟨hwf, by rw [hdec, hAccVal0, heq, Int.sub_self]⟩)
  · fguard_split hcmpGt hcmpLe
    · have hgt : nVal < pVal := (cmpResult64_gt0_iff pVal nVal).mp hcmpGt
      fsteps_straight; apply wp_call_of_spec; apply hSub
      dsimp only [bnSubSpec, vals, Tup.map]; simp only [arg_val_var]; rw [haddrN2]
      refine ⟨pBody, nBody, t0Xs, cell64 acc pLen ⋆
          cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) nLen ⋆
          array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail ⋆ array64 out oXs ⋆ R,
        hpBLen.symm ▸ hpLenLe, hnBLen.symm ▸ hnLenLe,
        Nat.le_trans hpLenLe (Nat.le_trans (Nat.le_add_right _ 2) ht0Len),
        Nat.le_of_lt hgt, by fperm hAccSplit, ?_⟩
      intro t0Xs' m1 ht0'Len htnLe hdiffVal hm1
      have hm1Re := sbn_acc_rejoin_frame (acc := acc) hAccLen (m := m1)
        (F := array64 out oXs ⋆ array64 tmp0 t0Xs' ⋆ R)
        (by rw [show (1 : BitVec 64) * 8 = 8#64 from rfl] at hm1
            dsimp only [pLen, pBody, nLen, nBody, tail] at hm1; fperm hm1)
      refine sbn_finish_write_nz_wp hCopy (F := array64 acc accXs ⋆ R) 0#64 (pVal - nVal)
        hmlLe (Nat.add_comm 2 _ ▸ hosLen) (ht0'Len ▸ htnLe) hdiffVal (Or.inl rfl)
        (Nat.sub_pos_of_lt hgt) (by fperm hm1Re) (hFail0 oXs t0Xs' m1 rfl ht0'Len (by fperm hm1Re))
        fun oXs' m4 ho4L hm4 hwf hdec => hQ 1#64 oXs' t0Xs' m4 (Or.inr rfl) ho4L ht0'Len
          (by fperm hm4) fun _ => ⟨hwf, by
            rw [hdec, hAccVal0]; simp only [↓reduceIte]; exact int_ofNat_sub_eq (Nat.le_of_lt hgt)⟩
    · have hlt : pVal < nVal := lt_of_cmp_not_eq0_not_gt0 hcmpNe0 hcmpLe
      fsteps_straight; apply wp_call_of_spec; apply hSub
      dsimp only [bnSubSpec, vals, Tup.map]; simp only [arg_val_var]; rw [haddrN2]
      refine ⟨nBody, pBody, t0Xs, cell64 acc pLen ⋆
          cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) nLen ⋆
          array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail ⋆ array64 out oXs ⋆ R,
        hnBLen.symm ▸ hnLenLe, hpBLen.symm ▸ hpLenLe,
        Nat.le_trans hnLenLe (Nat.le_trans (Nat.le_add_right _ 2) ht0Len),
        Nat.le_of_lt hlt, by fperm hAccSplit, ?_⟩
      intro t0Xs' m1 ht0'Len htnLe hdiffVal hm1
      have hm1Re := sbn_acc_rejoin_frame (acc := acc) hAccLen (m := m1)
        (F := array64 out oXs ⋆ array64 tmp0 t0Xs' ⋆ R)
        (by rw [show (1 : BitVec 64) * 8 = 8#64 from rfl] at hm1
            dsimp only [pLen, pBody, nLen, nBody, tail] at hm1; fperm hm1)
      refine sbn_finish_write_nz_wp hCopy (F := array64 acc accXs ⋆ R) 1#64 (nVal - pVal)
        hmlLe (Nat.add_comm 2 _ ▸ hosLen) (ht0'Len ▸ htnLe) hdiffVal (Or.inr rfl)
        (Nat.sub_pos_of_lt hlt) (by fperm hm1Re) (hFail0 oXs t0Xs' m1 rfl ht0'Len (by fperm hm1Re))
        fun oXs' m4 ho4L hm4 hwf hdec => hQ 1#64 oXs' t0Xs' m4 (Or.inr rfl) ho4L ht0'Len
          (by fperm hm4) fun _ => ⟨hwf, by
            rw [hdec, hAccVal0]; simp only [show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
            exact int_neg_ofNat_sub_eq (Nat.le_of_lt hlt)⟩

private theorem sbn_finish_mod_d_props (dXs : List (BitVec 64)) (maxLimbs : Nat)
    (hDWf : sbnSlotWf dXs 0 maxLimbs)
    (hdneg0 : dXs.getD 0 0#64 = 0#64) (hdnPos : 0 < (dXs.getD 1 0#64).toNat) :
    (dXs.drop 2)[(dXs.getD 1 0#64).toNat - 1]! ≠ 0#64 ∧
    0 < limbsVal ((dXs.drop 2).take (dXs.getD 1 0#64).toNat) ∧
    decodeSbnAt dXs 0 = Int.ofNat (limbsVal ((dXs.drop 2).take (dXs.getD 1 0#64).toNat)) := by
  rcases decodeSbnAt_eq_of_wf dXs maxLimbs hDWf with ⟨_, hdLenLe, hdBlen, _, hdNz, hdDec⟩
  let dn := dXs.getD 1 0#64
  have hdLenLe' : dn.toNat ≤ maxLimbs := hdLenLe
  have hdnPos' : 0 < dn.toNat := hdnPos
  have hdMsbNz : (dXs.drop 2)[dn.toNat - 1]! ≠ 0#64 := by
    have hnz := hdNz hdnPos
    have hlt2 : dn.toNat - 1 < (dXs.drop 2).length := by
      rw [List.length_drop]
      exact Nat.lt_of_lt_of_le (Nat.sub_lt hdnPos (by decide))
        (Nat.le_trans hdLenLe (Nat.le_sub_of_add_le' hdBlen))
    have hltB : 2 + (dn.toNat - 1) < dXs.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.sub_lt hdnPos (by decide))
        hdLenLe) 2) hdBlen
    have hltD : 2 + dn.toNat - 1 < dXs.length := nat_2_add_sub1' hdnPos ▸ hltB
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltD, Option.getD_some] at hnz
    rw [getElem!_pos (dXs.drop 2) (dn.toNat - 1) hlt2, List.getElem_drop,
      ← getElem!_pos dXs _ hltB, nat_2_add_sub1' hdnPos, getElem!_pos dXs _ hltD]
    exact hnz
  have hdValPos : 0 < limbsVal ((dXs.drop 2).take dn.toNat) := by
    have hlt : dn.toNat ≤ (dXs.drop 2).length := by
      rw [List.length_drop]; exact Nat.le_trans hdLenLe (Nat.le_sub_of_add_le' hdBlen)
    have hne : (dXs.drop 2).take dn.toNat ≠ [] := by
      intro he; have h := congrArg List.length he
      rw [List.length_take_of_le hlt, List.length_nil] at h; exact Nat.ne_of_gt hdnPos h
    have hlast : ((dXs.drop 2).take dn.toNat).getLast! ≠ 0#64 := by
      rw [list_getLast!_eq_getLast _ hne, List.getLast_eq_getElem hne]
      simp only [List.length_take_of_le hlt, List.getElem_take]
      simpa [getElem!_pos (dXs.drop 2) (dn.toNat - 1)
        (Nat.lt_of_lt_of_le (Nat.sub_lt hdnPos (by decide)) hlt)] using hdMsbNz
    have hlen := limbLenNat_eq_length_of_trimmed hne hlast
    rw [List.length_take_of_le hlt] at hlen
    exact limbLenNat_pos_iff.mp (hlen.symm ▸ hdnPos)
  have hdDecPos : decodeSbnAt dXs 0 = Int.ofNat (limbsVal ((dXs.drop 2).take dn.toNat)) := by
    rw [hdDec]
    have h0 : (dXs.getD 0 0#64).toNat = 0 := by rw [hdneg0]; rfl
    simp only [h0, ↓reduceIte, dn]
  exact ⟨hdMsbNz, hdValPos, hdDecPos⟩

private theorem sbn_finish_mod_out_wf (oBody' : List (BitVec 64)) (dn : BitVec 64)
    (maxLimbs : Nat) (hmlLe : maxLimbs ≤ 64) (hdnLe : dn.toNat ≤ maxLimbs)
    (hoBodyLen : maxLimbs ≤ oBody'.length) :
    let rlen := trimLenLoop oBody' dn.toNat
    sbnSlotWf (0#64 :: BitVec.ofNat 64 rlen :: oBody') 0 maxLimbs := by
  intro rlen
  have hrlenLe : rlen ≤ dn.toNat := trimLenLoop_le oBody' dn.toNat
  have hrlenMl : rlen ≤ maxLimbs := Nat.le_trans hrlenLe hdnLe
  have hrlenNat : (BitVec.ofNat 64 rlen).toNat = rlen :=
    Common.toNat_ofNat_lt64 (Nat.lt_of_le_of_lt (Nat.le_trans hrlenMl hmlLe) (by decide))
  refine ⟨by simp only [Nat.zero_add, List.length_cons]
             exact Nat.add_comm maxLimbs 2 ▸ Nat.add_le_add_right hoBodyLen 2,
    Or.inl rfl, by simp [hrlenNat]; exact hrlenMl, fun _ => rfl, fun hpos => ?_⟩
  simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, hrlenNat] at hpos ⊢
  have hnz : oBody'[rlen - 1]! ≠ 0#64 := trimLenLoop_nonzero oBody' dn.toNat hpos
  rw [nat_2_add_sub1 hpos]; simp only [List.getElem?_cons_succ]
  have hlt : rlen - 1 < oBody'.length :=
    Nat.lt_of_lt_of_le (Nat.sub_lt hpos (by decide)) (Nat.le_trans hrlenMl hoBodyLen)
  rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  rwa [getElem!_pos oBody' (rlen - 1) hlt] at hnz

private theorem sbn_finish_mod_rejoin4 {acc dSlot out tmp0 tmp1 : BitVec 64}
    {accXs dXs oXs t0Xs'' t1Xs' oBody' : List (BitVec 64)} {R : Mem 64 → Prop} {m4 : Mem 64}
    {fnVal : Nat} (hdLen : 2 ≤ dXs.length) (hoLen : 2 ≤ oXs.length)
    (hfnNat : (BitVec.ofNat 64 (limbLenNat fnVal)).toNat = limbLenNat fnVal)
    (hm4 : (array64 (out + (2 : BitVec 64) * (8 : BitVec 64))
        (t0Xs''.take (BitVec.ofNat 64 (limbLenNat fnVal)).toNat ++
          oBody'.drop (BitVec.ofNat 64 (limbLenNat fnVal)).toNat) ⋆
      array64 tmp0 t0Xs'' ⋆
      (array64 (dSlot + (2 : BitVec 64) * (8 : BitVec 64)) (dXs.drop 2) ⋆
        array64 dSlot (dXs.take 2) ⋆ array64 out (oXs.take 2) ⋆
        array64 tmp1 t1Xs' ⋆ array64 acc accXs ⋆ R)) m4) :
    let body2 := t0Xs''.take (limbLenNat fnVal) ++ oBody'.drop (limbLenNat fnVal)
    (array64 acc accXs ⋆ array64 dSlot dXs ⋆ array64 out (oXs.take 2 ++ body2) ⋆
      array64 tmp0 t0Xs'' ⋆ array64 tmp1 t1Xs' ⋆ R) m4 := by
  intro body2
  rw [show (2 : BitVec 64) * (8 : BitVec 64) = 16#64 from rfl, hfnNat] at hm4
  rw [sbnSlot_split2 dSlot dXs hdLen, array64_append, List.length_take_of_le hoLen]
  fperm hm4

private theorem sbn_finish_mod_set01_eq (oXs body2 : List (BitVec 64)) (v : BitVec 64)
    (h2 : 2 ≤ oXs.length) :
    ((oXs.take 2 ++ body2).set 0 0#64).set 1 v = 0#64 :: v :: body2 := by
  cases oXs with
  | nil => simp at h2
  | cons a r => cases r with | nil => simp at h2 | cons b t => rfl

private theorem sbn_finish_mod_fn_le_max (dXs : List (BitVec 64)) (dn : BitVec 64)
    (maxLimbs fnVal : Nat) (hdBlen : 2 + maxLimbs ≤ dXs.length) (hdLenLe : dn.toNat ≤ maxLimbs)
    (hle : fnVal ≤ limbsVal ((dXs.drop 2).take dn.toNat)) :
    limbLenNat fnVal ≤ maxLimbs := by
  have h2 : limbLenNat (limbsVal ((dXs.drop 2).take dn.toNat)) ≤ dn.toNat := by
    have hlt := limbsVal_lt_pow ((dXs.drop 2).take dn.toNat)
    rw [List.length_take_of_le ((List.length_drop ..).symm ▸
      Nat.le_trans hdLenLe (Nat.le_sub_of_add_le' hdBlen))] at hlt
    exact limbLenNat_le_of_lt_pow_lia hlt
  exact Nat.le_trans (limbLenNat_mono hle) (Nat.le_trans h2 hdLenLe)

private theorem sbn_sub_diff_le_cap (body : List (BitVec 64)) (len cap other : Nat)
    (hbl : body.length = cap) (hle : len ≤ cap) :
    limbLenNat (limbsVal (body.take len) - other) ≤ cap := by
  have h2 := limbsVal_lt_pow (body.take len)
  rw [List.length_take_of_le (hbl.symm ▸ hle)] at h2
  have h3 : 2 ^ (64 * len) ≤ 2 ^ (64 * cap) :=
    Nat.pow_le_pow_right (d_true rfl : 0 < 2) (Nat.mul_le_mul_left 64 hle)
  exact limbLenNat_le_of_lt_pow_lia
    (Nat.lt_of_le_of_lt (Nat.sub_le _ other) (Nat.lt_of_lt_of_le h2 h3))

private theorem sbn_finish_mod_sub_cont {acc dSlot out tmp0 tmp1 cap : BitVec 64}
    {accXs dXs oXs t0Xs t0Xs' t1Xs : List (BitVec 64)} {R : Mem 64 → Prop} (m1 : Mem 64)
    {Jsub : Cont [i64, i64]} (isNeg : Bool) {bigVal smallVal : Nat}
    (hAccLen : 0 + 2 * (cap.toNat + 1) ≤ accXs.length) (ht0'Len : t0Xs'.length = t0Xs.length)
    (hm1 : (array64 (acc + (1 : BitVec 64) * (8 : BitVec 64)) ((accXs.drop 1).take cap.toNat) ⋆
      array64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 2)))
        ((accXs.drop (cap.toNat + 2)).take cap.toNat) ⋆ array64 tmp0 t0Xs' ⋆
      (cell64 acc (accXs[0]'(acc_idx0_lt0 hAccLen)) ⋆
        cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1)))
          (accXs[cap.toNat + 1]'(acc_idxc1_lt0 hAccLen)) ⋆
        array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1))))
          (accXs.drop (2 * (cap.toNat + 1))) ⋆ array64 dSlot dXs ⋆ array64 out oXs ⋆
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
  have hm1Re := sbn_acc_rejoin_frame (acc := acc) hAccLen (m := m1)
    (F := array64 dSlot dXs ⋆ array64 out oXs ⋆ array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs ⋆ R)
    (by rw [show (1 : BitVec 64) * (8 : BitVec 64) = 8#64 from rfl] at hm1
        fperm hm1)
  have hlt64 : limbLenNat (bigVal - smallVal) < 2 ^ 64 := Nat.lt_of_le_of_lt hcapBnd cap.isLt
  have hrnNat : (BitVec.ofNat 64 (limbLenNat (bigVal - smallVal))).toNat =
      limbLenNat (bigVal - smallVal) := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  cases isNeg
  · simp only [Bool.false_eq_true, ↓reduceIte] at hAccRel ⊢
    refine hJsub _ m1 ⟨t0Xs', ht0'Len, (by fperm hm1Re), Or.inl rfl,
      by rw [hrnNat]; exact hcapBnd, by rw [hrnNat]; exact htnLe, fun _ => ?_,
      fun h => by dsimp only at h; exact absurd h (d_true rfl)⟩
    rw [hrnNat, hdiffVal, hAccRel, int_ofNat_sub_eq hSmallLe]
  · simp only [↓reduceIte] at hAccRel ⊢
    refine hJsub _ m1 ⟨t0Xs', ht0'Len, (by fperm hm1Re), Or.inr rfl,
      by rw [hrnNat]; exact hcapBnd, by rw [hrnNat]; exact htnLe,
      fun h => by dsimp only at h; exact absurd h (d_true rfl), fun _ => ?_⟩
    rw [hrnNat, hdiffVal, hAccRel, int_ofNat_sub_eq hSmallLe]

/-- WP soundness of `sbn_finish_mod(acc_slot, d_slot, out_slot, tmp0, tmp1, cap)`. -/
public theorem sbn_finish_mod_wp (Γ : Env)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec) :
    ∀ xs m Q X, sbnFinishModSpec xs m Q X → Func.wp Γ sbn_finish_mod_body xs m Q X := by
  rintro ⟨acc, dSlot, out, tmp0, tmp1, cap, ⟨⟩⟩ m Q X
    ⟨accXs, dXs, oXs, t0Xs, t1Xs, maxLimbs, R, hmlPos, hmlLe, hcapEq,
      hAccWf, hDWf, hosLen, ht0Len, ht1Len, haccLt, hdLt, hoLt, ht0Lt, ht1Lt, hm, hQ⟩
  rcases decodeSbnAt_eq_of_wf dXs maxLimbs hDWf with ⟨_, hdLenLe, hdBlen, _, _, _⟩
  rcases hAccWf with ⟨hAccLen, hpnLe, hnnLe⟩
  have hcap130 : cap.toNat ≤ 130 := sbn_cap_le130 hmlLe hcapEq
  have hacc2c : 2 * (cap.toNat + 1) ≤ accXs.length := by simpa only [Nat.zero_add] using hAccLen
  have h0acc : 0 < accXs.length := acc_idx0_lt hacc2c
  have hc1acc : cap.toNat + 1 < accXs.length := acc_idxc1_lt hacc2c
  have h2d : 2 ≤ dXs.length := Nat.le_trans (Nat.le_add_right 2 _) hdBlen
  have h2o : 2 ≤ oXs.length := Nat.le_trans (Nat.le_add_left 2 _) hosLen
  let dneg := dXs.getD 0 0#64; let dn := dXs.getD 1 0#64
  let dVal := limbsVal ((dXs.drop 2).take dn.toNat)
  let pLen := accXs[0]'h0acc; let pBody := (accXs.drop 1).take cap.toNat
  let nLen := accXs[cap.toNat + 1]'hc1acc
  let nBody := (accXs.drop (cap.toNat + 2)).take cap.toNat
  let tail := accXs.drop (2 * (cap.toNat + 1))
  let pVal := limbsVal (pBody.take pLen.toNat); let nVal := limbsVal (nBody.take nLen.toNat)
  obtain ⟨hpBLen, hnBLen⟩ := acc_body_lens hacc2c
  have hpLenLe : pLen.toNat ≤ cap.toNat := by rwa [getD0_eq_getElem accXs 0 h0acc] at hpnLe
  have hnLenLe : nLen.toNat ≤ cap.toNat := by
    simp only [Nat.zero_add] at hnnLe; rwa [getD0_eq_getElem accXs (cap.toNat + 1) hc1acc] at hnnLe
  have hAccVal0 : accBnVal accXs 0 cap.toNat = Int.ofNat pVal - Int.ofNat nVal :=
    sbn_finish_mod_acc_val0 accXs cap hAccLen hpLenLe hnLenLe
  have hc1Eq : (cap + 1).toNat = cap.toNat + 1 :=
    bv64_add1_toNat cap (Nat.lt_of_le_of_lt (Nat.succ_le_succ hcap130) (by decide))
  have haddrN2 := acc_addr_n2 acc cap hcap130
  have hdDrop : dn.toNat ≤ (dXs.drop 2).length := by
    rw [List.length_drop]; exact Nat.le_trans hdLenLe (Nat.le_sub_of_add_le' hdBlen)
  have hoDrop : maxLimbs ≤ (oXs.drop 2).length := by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le hosLen
  have hFail0 : ∀ (o' t0' t1' : List (BitVec 64)) (m' : Mem 64),
      o'.length = oXs.length → t0'.length = t0Xs.length → t1'.length = t1Xs.length →
      (array64 acc accXs ⋆ array64 dSlot dXs ⋆ array64 out o' ⋆ array64 tmp0 t0' ⋆
        array64 tmp1 t1' ⋆ R) m' → Q (0#64, ()) m' := fun o' t0' t1' m' hol ht0l ht1l hm' =>
    hQ 0#64 o' t0' t1' m' (Or.inl rfl) hol ht0l ht1l hm' (fun h => absurd h (by decide))
  have h16 : (2 : BitVec 64) * 8 = 16#64 := rfl
  unfold Func.wp sbn_finish_mod_body
  fsteps_straight
  refine wp_load64_getD (addr_mul8_1 dSlot) (Nat.lt_of_lt_of_le (by decide) h2d) (sep5_2 hm) ?_
  fguard_ok (hFail0 oXs t0Xs t1Xs m rfl rfl rfl hm) => hdnNe0
  fsteps_straight
  refine wp_load64_getD (addr_mul8_0 dSlot) (Nat.lt_of_lt_of_le (by decide) h2d) (sep5_2 hm) ?_
  fguard_ok (hFail0 oXs t0Xs t1Xs m rfl rfl rfl hm) => hdneg0
  have hdnPos : 0 < dn.toNat := Nat.pos_of_ne_zero fun h0 => hdnNe0 (BitVec.eq_of_toNat_eq h0)
  rcases sbn_finish_mod_d_props dXs maxLimbs hDWf hdneg0 hdnPos with ⟨hdMsbNz, hdValPos, hdDecPos⟩
  refine wp_ld_acc01 hc1Eq h0acc hc1acc (sep5_1 hm) ?_
  have hAccSplit := sbn_acc_split_frame (acc := acc) hAccLen (m := m)
    (F := array64 dSlot dXs ⋆ array64 out oXs ⋆ array64 tmp0 t0Xs ⋆ array64 tmp1 t1Xs ⋆ R)
    (by fperm hm)
  fsteps_straight
  apply wp_call_of_spec; apply hCmp
  dsimp only [bnCmpSpec, vals, Tup.map, lift2, Arg.val]; rw [haddrN2]
  refine ⟨pBody, nBody, cell64 acc pLen ⋆ cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1)))
      nLen ⋆ array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail ⋆
      array64 dSlot dXs ⋆ array64 out oXs ⋆ array64 tmp0 t0Xs ⋆ array64 tmp1 t1Xs ⋆ R,
    hpBLen.symm ▸ hpLenLe, hnBLen.symm ▸ hnLenLe,
    by dsimp only [pLen, pBody, nLen, nBody, tail] at hAccSplit ⊢; fperm hAccSplit, ?_⟩
  clear hm
  fguard_split hcmp0 hcmpNe0
  · have heq : pVal = nVal := (cmpResult64_eq0_eq pVal nVal).mp hcmp0
    refine wp_st_imm_pair h2o (by fperm hAccSplit) fun m2 hm2 => ?_
    fsteps_straight
    have hm2Re := sbn_acc_rejoin_frame (acc := acc) hAccLen (m := m2)
      (F := array64 dSlot dXs ⋆ array64 out ((oXs.set 0 0#64).set 1 0#64) ⋆
        array64 tmp0 t0Xs ⋆ array64 tmp1 t1Xs ⋆ R)
      (by rw [show (1 : BitVec 64) * 8 = 8#64 from rfl] at hm2; fperm hm2)
    rcases sbnSlotWf_zero_write oXs maxLimbs (Nat.add_comm _ 2 ▸ hosLen) with ⟨hwf, hdec⟩
    refine hQ 1#64 _ t0Xs t1Xs m2 (Or.inr rfl) (len_set (len_set rfl)) rfl rfl (by fperm hm2Re)
      (fun _ => ⟨by rw [hdDecPos]; exact Int.ofNat_lt.mpr hdValPos, hwf,
        by rw [hdec, hAccVal0, heq, hdDecPos, Int.sub_self]; rfl⟩)
  · fsteps_straight
    refine wp_join_tup _ _ (fun p m1 => ∃ t0Xs' : List (BitVec 64),
      t0Xs'.length = t0Xs.length ∧ (array64 acc accXs ⋆ array64 dSlot dXs ⋆
        array64 out oXs ⋆ array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs ⋆ R) m1 ∧
      (p.1 = 0#64 ∨ p.1 = 1#64) ∧ p.2.1.toNat ≤ cap.toNat ∧ p.2.1.toNat ≤ t0Xs'.length ∧
      (p.1 = 0#64 → accBnVal accXs 0 cap.toNat = Int.ofNat (limbsVal (t0Xs'.take p.2.1.toNat))) ∧
      (p.1 = 1#64 → accBnVal accXs 0 cap.toNat = -Int.ofNat (limbsVal (t0Xs'.take p.2.1.toNat))))
      ?_ ?_
    · rintro ⟨isNeg, rn, ⟨⟩⟩ m1 ⟨t0Xs', ht0'Len, hm1, his01, hrnCap, hrnT0, hPosV, hNegV⟩
      fguard_split hrn0 hrnNe0
      · have hacc0 : accBnVal accXs 0 cap.toNat = 0 := by
          rcases his01 with rfl | rfl
          · rw [hPosV rfl, hrn0]; rfl
          · rw [hNegV rfl, hrn0]; rfl
        refine wp_st_imm_pair h2o (sep5_3 hm1) fun m3 hm3 => ?_
        fsteps_straight
        rcases sbnSlotWf_zero_write oXs maxLimbs (Nat.add_comm _ 2 ▸ hosLen) with ⟨hwf, hdec⟩
        refine hQ 1#64 _ t0Xs' t1Xs m3 (Or.inr rfl) (len_set (len_set rfl)) ht0'Len rfl
          (by fperm hm3) (fun _ => ⟨by rw [hdDecPos]; exact Int.ofNat_lt.mpr hdValPos,
            hwf, by rw [hdec, hacc0, hdDecPos]; rfl⟩)
      · have hrnPos : 0 < rn.toNat := Nat.pos_of_ne_zero fun h => hrnNe0 (BitVec.eq_of_toNat_eq h)
        have hmDiv : (array64 tmp0 t0Xs' ⋆ array64 (dSlot + (2 : BitVec 64) * 8) (dXs.drop 2) ⋆
            array64 tmp1 t1Xs ⋆ array64 (out + (2 : BitVec 64) * 8) (oXs.drop 2) ⋆
            (array64 dSlot (dXs.take 2) ⋆ array64 out (oXs.take 2) ⋆ array64 acc accXs ⋆ R))
            m1 := by
          have h1 := hm1
          rw [sbnSlot_split2 dSlot dXs h2d, sbnSlot_split2 out oXs h2o] at h1
          rw [h16]; fperm h1
        fsteps_straight
        apply wp_call_of_spec; apply hDivMod
        dsimp only [bnDivModSpec, vals, Tup.map]; simp only [arg_val_var]
        refine ⟨t0Xs', dXs.drop 2, t1Xs, oXs.drop 2, array64 dSlot (dXs.take 2) ⋆
            array64 out (oXs.take 2) ⋆ array64 acc accXs ⋆ R,
          hrnPos, hdnPos, hrnT0, hdDrop,
          Nat.le_trans hrnCap (Nat.le_trans (Nat.le_add_right _ 2) ht1Len),
          Nat.le_trans hdLenLe hoDrop, hdMsbNz, hmDiv, ?_⟩
        intro t1Xs' oBody' m2 ht1'Len hoBodyLen _ hremVal hm2
        fsteps_straight
        apply wp_call_of_spec; apply hTrim
        dsimp only [bnTrimSpec, vals, Tup.map]; simp only [arg_val_var]
        refine ⟨oBody', array64 tmp0 t0Xs' ⋆ array64 (dSlot + (2 : BitVec 64) * 8) (dXs.drop 2) ⋆
            array64 tmp1 t1Xs' ⋆ array64 dSlot (dXs.take 2) ⋆ array64 out (oXs.take 2) ⋆
            array64 acc accXs ⋆ R, hoBodyLen.symm ▸ Nat.le_trans hdLenLe hoDrop, by fperm hm2, ?_⟩
        let rlen := trimLenLoop oBody' dn.toNat
        have hrlenLe : rlen ≤ dn.toNat := trimLenLoop_le oBody' dn.toNat
        have hdnBody : dn.toNat ≤ oBody'.length := hoBodyLen.symm ▸ Nat.le_trans hdLenLe hoDrop
        have hrlenVal : limbsVal (oBody'.take rlen) = limbsVal (t0Xs'.take rn.toNat) % dVal := by
          rw [← hremVal]; exact limbsVal_trimLenLoop oBody' dn.toNat hdnBody
        have hrlenTrim : limbLenNat (limbsVal (oBody'.take rlen)) = rlen := by
          rw [limbsVal_trimLenLoop oBody' dn.toNat hdnBody]
          exact limbLenNat_trimLenLoop hdnBody
        have hrlenNat : (BitVec.ofNat 64 rlen).toNat = rlen := Common.toNat_ofNat_lt64
          (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_trans hrlenLe hdLenLe) hmlLe) (by decide))
        fsteps_straight
        refine wp_join_tup _ _ (fun _ mJ => m2 = mJ ∧ (isNeg = 0#64 ∨ rlen = 0)) ?_ ?_
        · rintro ⟨⟩ mJ ⟨rfl, hOr⟩
          refine wp_st_imm_pair (by rw [List.length_take_of_le h2o]; exact Nat.le_refl 2)
            (by fperm hm2) fun m4 hm4 => ?_
          fsteps_straight
          have ho2Eq : ((oXs.take 2).set 0 0#64).set 1 (BitVec.ofNat 64 rlen) =
              [0#64, BitVec.ofNat 64 rlen] := by
            cases oXs with
            | nil => simp at h2o
            | cons _ r => cases r with | nil => simp at h2o | cons _ _ => rfl
          let outFin := 0#64 :: BitVec.ofNat 64 rlen :: oBody'
          have hm4Re : (array64 acc accXs ⋆ array64 dSlot dXs ⋆ array64 out outFin ⋆
              array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs' ⋆ R) m4 := by
            dsimp only [Arg.val] at hm4
            change (array64 out (((oXs.take 2).set 0 0#64).set 1 (BitVec.ofNat 64 rlen)) ⋆ _) m4
              at hm4
            rw [h16, ho2Eq] at hm4
            rw [sbnSlot_split2 dSlot dXs h2d, ← sbnSlot_join2 out 0#64 _ oBody']; fperm hm4
          have houtFinL : outFin.length = oXs.length := by
            simp only [outFin, List.length_cons, hoBodyLen, List.length_drop]
            exact Nat.sub_add_cancel h2o
          refine hQ 1#64 outFin t0Xs' t1Xs' m4 (Or.inr rfl) houtFinL ht0'Len ht1'Len hm4Re
            (fun _ => ⟨by rw [hdDecPos]; exact Int.ofNat_lt.mpr hdValPos,
              sbn_finish_mod_out_wf oBody' dn maxLimbs hmlLe hdLenLe (hoBodyLen.symm ▸ hoDrop), ?_⟩)
          dsimp only [outFin]; rw [decodeSbnAt_cons2, hrlenNat, hrlenVal, hdDecPos]
          simp only [BitVec.toNat_ofNat, ↓reduceIte]
          rcases hOr with his0 | hrl0
          · rw [hPosV his0]; rfl
          · have hrem0 : limbsVal (t0Xs'.take rn.toNat) % dVal = 0 := by rw [← hrlenVal, hrl0]; rfl
            rw [hrem0]; rcases his01 with his0 | his1
            · rw [hPosV his0]
              change Int.ofNat 0 = Int.ofNat (limbsVal (t0Xs'.take rn.toNat) % dVal)
              rw [hrem0]
            · rw [hNegV his1, neg_emod_eq _ dVal hdValPos, hrem0]; rfl
        · intro Jz hJz
          fguard_split his0 hisNe0
          · fsteps_straight; exact hJz () m2 ⟨rfl, Or.inl his0⟩
          · fguard_split hr0 hrNe0
            · fsteps_straight
              have hrl0 : rlen = 0 := by
                have h := congrArg BitVec.toNat hr0; rw [hrlenNat] at h; exact h
              exact hJz () m2 ⟨rfl, Or.inr hrl0⟩
            · have his1 : isNeg = 1#64 := his01.resolve_left hisNe0
              have hrlPos : 0 < rlen :=
                Nat.pos_of_ne_zero fun h0 => hrNe0 (by dsimp only [rlen] at h0; rw [h0])
              have hremLtD : limbsVal (oBody'.take rlen) < dVal := by
                rw [hrlenVal]; exact Nat.mod_lt _ hdValPos
              have hremNe0 : limbsVal (t0Xs'.take rn.toNat) % dVal ≠ 0 := by
                rw [← hrlenVal]; intro h0; rw [h0, limbLenNat_zero] at hrlenTrim
                exact Nat.ne_of_gt hrlPos hrlenTrim.symm
              fsteps_straight
              apply wp_call_of_spec; apply hSub
              dsimp only [bnSubSpec, vals, Tup.map]; simp only [arg_val_var]
              refine ⟨dXs.drop 2, oBody', t0Xs', array64 dSlot (dXs.take 2) ⋆
                  array64 out (oXs.take 2) ⋆ array64 tmp1 t1Xs' ⋆ array64 acc accXs ⋆ R,
                hdDrop, hrlenNat.symm ▸ Nat.le_trans hrlenLe hdnBody,
                ht0'Len.symm ▸ Nat.le_trans hdLenLe
                  (Nat.le_trans (Nat.le_mul_of_pos_left maxLimbs (by decide : 0 < 2))
                    (Nat.le_trans (Nat.le_add_right _ 2) (hcapEq ▸ Nat.le_trans
                      (Nat.le_add_right _ 2) ht0Len))),
                hrlenNat.symm ▸ Nat.le_of_lt hremLtD, by fperm hm2, ?_⟩
              intro t0Xs'' m3 ht0''Len hfnLeT0 hfnVal hm3
              let fnVal := dVal - limbsVal (t0Xs'.take rn.toNat) % dVal
              have hfnEq : limbsVal ((dXs.drop 2).take dn.toNat) -
                  limbsVal (oBody'.take (BitVec.ofNat 64 rlen).toNat) = fnVal := by
                rw [hrlenNat, hrlenVal]
              rw [hfnEq] at hfnLeT0 hfnVal ⊢
              have hfnLeT0' : limbLenNat fnVal ≤ t0Xs''.length := ht0''Len ▸ hfnLeT0
              have hfnLeMax : limbLenNat fnVal ≤ maxLimbs :=
                sbn_finish_mod_fn_le_max dXs dn maxLimbs fnVal hdBlen hdLenLe (Nat.sub_le _ _)
              have hfnNat : (BitVec.ofNat 64 (limbLenNat fnVal)).toNat = limbLenNat fnVal :=
                Common.toNat_ofNat_lt64
                  (Nat.lt_of_le_of_lt (Nat.le_trans hfnLeMax hmlLe) (by decide))
              fsteps_straight
              apply wp_call_of_spec; apply hCopy
              dsimp only [bnCopySpec, vals, Tup.map]; simp only [arg_val_var]
              refine ⟨oBody', t0Xs'', array64 (dSlot + (2 : BitVec 64) * 8) (dXs.drop 2) ⋆
                  array64 dSlot (dXs.take 2) ⋆ array64 out (oXs.take 2) ⋆ array64 tmp1 t1Xs' ⋆
                  array64 acc accXs ⋆ R,
                hfnNat.symm ▸ hoBodyLen.symm ▸ Nat.le_trans hfnLeMax hoDrop,
                hfnNat.symm ▸ hfnLeT0', by fperm hm3, ?_⟩
              intro m4 hm4
              let body2 := t0Xs''.take (limbLenNat fnVal) ++ oBody'.drop (limbLenNat fnVal)
              have hm4Re : (array64 acc accXs ⋆ array64 dSlot dXs ⋆
                  array64 out (oXs.take 2 ++ body2) ⋆ array64 tmp0 t0Xs'' ⋆
                  array64 tmp1 t1Xs' ⋆ R) m4 :=
                sbn_finish_mod_rejoin4 h2d h2o hfnNat hm4
              clear hm4
              have h2out2 : 2 ≤ (oXs.take 2 ++ body2).length := by
                rw [List.length_append, List.length_take_of_le h2o]; exact Nat.le_add_right 2 _
              refine wp_st_imm_pair h2out2 (sep5_3 hm4Re) fun m6 hm6 => ?_
              fsteps_straight
              let o2 := 0#64 :: BitVec.ofNat 64 (limbLenNat fnVal) :: body2
              have ho2Eq : ((oXs.take 2 ++ body2).set 0 0#64).set 1
                  (BitVec.ofNat 64 (limbLenNat fnVal)) = o2 :=
                sbn_finish_mod_set01_eq oXs body2 _ h2o
              dsimp only [Arg.val] at hm6
              change (array64 out (((oXs.take 2 ++ body2).set 0 0#64).set 1
                (BitVec.ofNat 64 (limbLenNat fnVal))) ⋆ _) m6 at hm6
              rw [ho2Eq] at hm6
              rcases sbnSlotWf_of_trimmed_copy 0#64 t0Xs'' oBody' maxLimbs (limbLenNat fnVal)
                hmlLe hfnLeMax hfnLeT0' (hoBodyLen.symm ▸ hoDrop) (Or.inl rfl) (fun _ => rfl)
                (by rw [hfnVal]) with ⟨hwf, hdec⟩
              have ho2L : o2.length = oXs.length := by
                have hb2L : body2.length = oXs.length - 2 := by
                  rw [List.length_append, List.length_take_of_le hfnLeT0', List.length_drop,
                    hoBodyLen, List.length_drop,
                    Nat.add_sub_of_le (Nat.le_trans hfnLeMax (Nat.le_sub_of_add_le hosLen))]
                simp only [o2, List.length_cons, hb2L]; exact Nat.sub_add_cancel h2o
              refine hQ 1#64 o2 t0Xs'' t1Xs' m6 (Or.inr rfl) ho2L (ht0''Len.trans ht0'Len) ht1'Len
                (by fperm hm6)
                (fun _ => ⟨by rw [hdDecPos]; exact Int.ofNat_lt.mpr hdValPos, hwf, ?_⟩)
              rw [hdec, hfnVal, hNegV his1, hdDecPos, neg_emod_eq _ dVal hdValPos]
              simp only [hremNe0, ↓reduceIte]; rfl
    · intro Jsub hJsub
      fguard_split hcmpGt hcmpLe
      · have hgt : nVal < pVal := (cmpResult64_gt0_iff pVal nVal).mp hcmpGt
        fsteps_straight; apply wp_call_of_spec; apply hSub
        dsimp only [bnSubSpec, vals, Tup.map]; simp only [arg_val_var]; rw [haddrN2]
        refine ⟨pBody, nBody, t0Xs, cell64 acc pLen ⋆
            cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) nLen ⋆
            array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail ⋆
            array64 dSlot dXs ⋆ array64 out oXs ⋆ array64 tmp1 t1Xs ⋆ R,
          hpBLen.symm ▸ hpLenLe, hnBLen.symm ▸ hnLenLe,
          Nat.le_trans hpLenLe (Nat.le_trans (Nat.le_add_right _ 2) ht0Len),
          Nat.le_of_lt hgt, by
            rw [show (1 : BitVec 64) * 8 = 8#64 from rfl] at hAccSplit; fperm hAccSplit, ?_⟩
        intro t0Xs' m1 ht0'Len htnLe hdiffVal hm1; fsteps_straight
        rw [show (1 : BitVec 64) * 8 = 8#64 from rfl] at hm1
        exact sbn_finish_mod_sub_cont (accXs := accXs) (dXs := dXs) (oXs := oXs)
          (t0Xs := t0Xs) (t1Xs := t1Xs) (R := R) m1 false (bigVal := pVal) (smallVal := nVal)
          hAccLen ht0'Len hm1 (ht0'Len ▸ htnLe) hdiffVal
          (sbn_sub_diff_le_cap pBody pLen.toNat cap.toNat nVal hpBLen hpLenLe)
          hAccVal0 (Nat.le_of_lt hgt) hJsub
      · have hlt : pVal < nVal := lt_of_cmp_not_eq0_not_gt0 hcmpNe0 hcmpLe
        fsteps_straight; apply wp_call_of_spec; apply hSub
        dsimp only [bnSubSpec, vals, Tup.map]; simp only [arg_val_var]; rw [haddrN2]
        refine ⟨nBody, pBody, t0Xs, cell64 acc pLen ⋆
            cell64 (acc + BitVec.ofNat 64 (8 * (cap.toNat + 1))) nLen ⋆
            array64 (acc + BitVec.ofNat 64 (8 * (2 * (cap.toNat + 1)))) tail ⋆
            array64 dSlot dXs ⋆ array64 out oXs ⋆ array64 tmp1 t1Xs ⋆ R,
          hnBLen.symm ▸ hnLenLe, hpBLen.symm ▸ hpLenLe,
          Nat.le_trans hnLenLe (Nat.le_trans (Nat.le_add_right _ 2) ht0Len),
          Nat.le_of_lt hlt, by
            rw [show (1 : BitVec 64) * 8 = 8#64 from rfl] at hAccSplit; fperm hAccSplit, ?_⟩
        intro t0Xs' m1 ht0'Len htnLe hdiffVal hm1; fsteps_straight
        rw [show (1 : BitVec 64) * 8 = 8#64 from rfl] at hm1
        exact sbn_finish_mod_sub_cont (accXs := accXs) (dXs := dXs) (oXs := oXs)
          (t0Xs := t0Xs) (t1Xs := t1Xs) (R := R) m1 true (bigVal := nVal) (smallVal := pVal)
          hAccLen ht0'Len (by fperm hm1) (ht0'Len ▸ htnLe) hdiffVal
          (sbn_sub_diff_le_cap nBody nLen.toNat cap.toNat pVal hnBLen hnLenLe)
          (by rw [hAccVal0, Int.neg_sub]; rfl) (Nat.le_of_lt hlt) hJsub

end LeanQbe.T.Examples.GrindCheckers.Cutsat
