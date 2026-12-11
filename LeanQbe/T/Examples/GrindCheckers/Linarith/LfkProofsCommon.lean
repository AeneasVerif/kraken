/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Linarith.LfkProgram
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# `GrindCheckers.Linarith.LfkProofsCommon`: Coefficient-Parametric Farkas Proof Kit for `LFK1`

Consolidates pure BitVec/stream decoding helpers, workspace `array64` slicing, sign-magnitude
multiplication identities, and coefficient-parametric Farkas loop-invariant / witness lemmas shared
across:
* `GrindCheckers.Linarith.LfkProofsI128` (`i64`/`i128` fast path)
* `GrindCheckers.Linarith.LfkProofsBn` (`LcnfC0BigNum` arbitrary-precision term accumulator)
* `GrindCheckers.Linarith.LfkProofs` (`lfk_accum_bn` outer loop and top-level dispatcher)

Arch-free, `<= std3`, zero `public import` of tactic modules.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Linarith

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers.Common

public section

export Common (bv_shr63_eq addr_mul8 addr_mul8_add)

theorem lfk_getElem_getD0 (ws : List (BitVec 64)) (i : Nat) (h : i < ws.length) :
    ws[i] = ws.getD i 0#64 :=
  Common.getElem_eq_getD ws 0#64 h rfl

/-! ## 1. Shared `BitVec 64` Arithmetic & Comparison Helpers -/

theorem bv64_shr_toNat (x y : BitVec 64) :
    (x >>> y).toNat = x.toNat / 2 ^ y.toNat := by
  change (x >>> y.toNat).toNat = x.toNat / 2 ^ y.toNat
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem lt_of_ult_true {a b : BitVec 64} (h : a.ult b = true) : a.toNat < b.toNat := by
  unfold BitVec.ult at h; exact decide_eq_true_eq.mp h

theorem le_of_ult_false {a b : BitVec 64} (h : a.ult b = false) : b.toNat ≤ a.toNat := by
  unfold BitVec.ult at h; exact Nat.not_lt.mp (decide_eq_false_iff_not.mp h)

theorem lt_of_ule_false {a b : BitVec 64} (h : a.ule b = false) : b.toNat < a.toNat := by
  unfold BitVec.ule at h; exact Nat.not_le.mp (decide_eq_false_iff_not.mp h)

theorem bv64_sub_toNat (a b : BitVec 64) (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

theorem bv64_mul_toNat (a b : BitVec 64) (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

theorem bv64_mul2_toNat (x : BitVec 64) (h : 2 * x.toNat < 2 ^ 64) :
    (2 * x).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt h]

theorem bv64_mul4_toNat (x : BitVec 64) (h : 4 * x.toNat < 2 ^ 64) :
    (4 * x).toNat = 4 * x.toNat := by
  rw [BitVec.toNat_mul, show (4 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt h]

theorem mul4_lt_2p64 {n : Nat} (hn : n < 2 ^ 32) : 4 * n < 2 ^ 64 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hn (by decide)) (by decide : 4 * 2 ^ 32 < 2 ^ 64)

theorem mul8_le_2p64 {n : Nat} (h : n < 2 ^ 58) : 8 * n ≤ 2 ^ 64 :=
  Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.le_of_lt h)) (by decide : 8 * 2 ^ 58 ≤ 2 ^ 64)

theorem bv64_add_nat_toNat (b : BitVec 64) {n k : Nat}
    (hb : b.toNat = n) (hk : k < 2 ^ 64) (hsum : n + k < 2 ^ 64) :
    (b + BitVec.ofNat 64 k).toNat = n + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hb, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hsum]

theorem take_drop_length (xs : List (BitVec 64)) (k len : Nat)
    (hle : k + len ≤ xs.length) : ((xs.drop k).take len).length = len := by
  rw [List.length_take_of_le (by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le (Nat.add_comm k len ▸ hle))]

/-! ## 2. Sign-Magnitude & `LFK1` Wire Decoding Lemmas -/

theorem signedMag_of_raw (x : BitVec 64) :
    let neg := x >>> (63 : BitVec 64)
    let mag := if neg ≠ 0#64 then 0#64 - x else x
    signedMag mag.toNat neg = x.toInt := by
  dsimp only
  have hsh : (x >>> (63 : BitVec 64)).toNat = x.toNat / 2 ^ 63 := bv64_shr_toNat x 63
  have hlt := x.isLt
  have htoInt := BitVec.toInt_eq_toNat_cond x
  rcases bv_shr63_eq x with h0 | h1
  · change x >>> (63 : BitVec 64) = 0#64 at h0
    rw [h0] at hsh ⊢
    have hlt63 : x.toNat < 2 ^ 63 :=
      (Nat.div_eq_zero_iff_lt (by decide : 0 < 2 ^ 63)).mp hsh.symm
    have h2 : 2 * x.toNat < 2 ^ 64 :=
      Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left hlt63 (by decide))
        (by decide : 2 * 2 ^ 63 = 2 ^ 64)
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, signedMag]
    rw [htoInt]; simp only [h2, ↓reduceIte]
  · change x >>> (63 : BitVec 64) = 1#64 at h1
    rw [h1] at hsh ⊢
    have hdiv1 : 1 ≤ x.toNat / 2 ^ 63 := Nat.le_of_eq hsh
    have hge : 2 ^ 63 ≤ x.toNat := by
      simpa only [Nat.one_mul] using (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 63)).mp hdiv1
    have h2' : 2 ^ 64 ≤ 2 * x.toNat := by
      simpa only [show 2 * 2 ^ 63 = 2 ^ 64 from rfl] using Nat.mul_le_mul_left 2 hge
    have h2 : ¬ 2 * x.toNat < 2 ^ 64 := Nat.not_lt_of_ge h2'
    have hpos : 0 < x.toNat := Nat.lt_of_lt_of_le (by decide) hge
    have hsub : (0#64 - x).toNat = 2 ^ 64 - x.toNat := by
      rw [BitVec.zero_sub, BitVec.toNat_neg]
      exact Nat.mod_eq_of_lt (Nat.sub_lt (by decide) hpos)
    have hne : (1#64 : BitVec 64) ≠ 0#64 := by decide
    have hif : (if (1#64 : BitVec 64) ≠ 0#64 then 0#64 - x else x) = 0#64 - x := by
      simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
    simp only [signedMag, hne, ↓reduceIte]
    rw [hif, hsub, htoInt]; simp only [h2, ↓reduceIte]
    rw [Int.ofNat_sub (Nat.le_of_lt hlt), Int.neg_sub]

theorem signedMag_limbsVal_mul (val : Nat) (wneg cneg cmag cW : BitVec 64)
    (hw : wneg = 0#64 ∨ wneg = 1#64) (hc : cneg = 0#64 ∨ cneg = 1#64)
    (hcRaw : signedMag cmag.toNat cneg = cW.toInt) :
    signedMag val wneg * cW.toInt =
      if wneg = cneg then ((val * cmag.toNat : Nat) : Int)
      else -((val * cmag.toNat : Nat) : Int) := by
  rw [← hcRaw]
  rcases hw with rfl | rfl <;> rcases hc with rfl | rfl
  · simp only [↓reduceIte, signedMag, Int.natCast_mul]
  · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte, signedMag,
      show (1#64 : BitVec 64) ≠ 0#64 by decide, Int.mul_neg, Int.natCast_mul]
  · simp only [show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte, signedMag,
      Int.neg_mul, Int.natCast_mul]
  · simp only [↓reduceIte, signedMag, show (1#64 : BitVec 64) ≠ 0#64 by decide,
      Int.neg_mul_neg, Int.natCast_mul]

theorem decodeTerms_length (ws : List (BitVec 64)) :
    ∀ (off nt : Nat), (decodeTerms ws off nt).length = nt
  | _, 0 => rfl
  | off, nt + 1 => by
    simp only [decodeTerms, List.length_cons, decodeTerms_length ws (off + 2) nt]

theorem decodeTerms_getElem (ws : List (BitVec 64)) :
    ∀ (off nt i : Nat) (hi : i < nt),
      (decodeTerms ws off nt)[i]'(by rw [decodeTerms_length]; exact hi) =
        ⟨(ws.getD (off + 2 * i) 0#64).toNat, (ws.getD (off + 2 * i + 1) 0#64).toInt⟩
  | _, 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | off, nt + 1, 0, _ => by
    simp only [decodeTerms, List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero]
  | off, nt + 1, i + 1, hi => by
    simp only [decodeTerms, List.getElem_cons_succ]
    rw [decodeTerms_getElem ws (off + 2) nt i (Nat.lt_of_succ_lt_succ hi)]
    have h1 : off + 2 + 2 * i = off + 2 * (i + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm 2 (2 * i)]
    rw [h1]

theorem decodeTerms_drop (ws : List (BitVec 64)) (d : Nat) :
    ∀ (off nt : Nat), decodeTerms (ws.drop d) off nt = decodeTerms ws (d + off) nt
  | _, 0 => rfl
  | off, nt + 1 => by
    simp only [decodeTerms, List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [decodeTerms_drop ws d (off + 2) nt, ← Nat.add_assoc d off 1, ← Nat.add_assoc d off 2]

theorem decodeTerms_take (ws : List (BitVec 64)) (m : Nat) :
    ∀ (off nt : Nat), off + 2 * nt ≤ m →
      decodeTerms (ws.take m) off nt = decodeTerms ws off nt
  | _, 0, _ => rfl
  | off, nt + 1, hle => by
    have hle' : off + 2 + 2 * nt ≤ m := by
      simpa only [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm (2 * nt) 2] using hle
    have h2m : off + 2 ≤ m := Nat.le_trans (Nat.le_add_right _ (2 * nt)) hle'
    have h0 : off < m := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) h2m
    have h1 : off + 1 < m := Nat.lt_of_lt_of_le (Nat.lt_succ_self (off + 1)) h2m
    simp only [decodeTerms, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt h0, List.getElem?_take_of_lt h1]
    rw [decodeTerms_take ws m (off + 2) nt hle']

theorem termsCoeff_append (ts1 ts2 : List LinTerm) (v : Nat) :
    termsCoeff (ts1 ++ ts2) v = termsCoeff ts1 v + termsCoeff ts2 v := by
  induction ts1 with
  | nil => simp only [List.nil_append, termsCoeff, Int.zero_add]
  | cons t rest ih => simp only [List.cons_append, termsCoeff, ih, Int.add_assoc]

theorem termsCoeff_take_succ (ts : List LinTerm) {i : Nat} (hi : i < ts.length) (v : Nat) :
    termsCoeff (ts.take (i + 1)) v =
      termsCoeff (ts.take i) v + (if (ts[i]'hi).var = v then (ts[i]'hi).coeff else 0) := by
  rw [List.take_succ_eq_append_getElem hi, termsCoeff_append]
  simp only [termsCoeff, Int.add_zero]

theorem weightedCoeff_append (hs1 hs2 : List LinHyp) (ws1 ws2 : List Int)
    (hlen : hs1.length = ws1.length) (v : Nat) :
    weightedCoeff (hs1 ++ hs2) (ws1 ++ ws2) v =
      weightedCoeff hs1 ws1 v + weightedCoeff hs2 ws2 v := by
  induction hs1 generalizing ws1 with
  | nil =>
    cases ws1 with
    | nil => simp only [List.nil_append, weightedCoeff, Int.zero_add]
    | cons _ _ => exact absurd hlen (Nat.zero_ne_add_one _)
  | cons h hs ih =>
    cases ws1 with
    | nil => exact absurd hlen (Nat.add_one_ne_zero _)
    | cons w ws =>
      have hlen' : hs.length = ws.length := by
        simpa only [List.length_cons, Nat.succ.injEq] using hlen
      simp only [List.cons_append, weightedCoeff, ih ws hlen', Int.add_assoc]

theorem decodeHyps_append_one (pws : List (BitVec 64))
    (h : Nat) (off : Nat) (hs : List LinHyp) (endOff : Nat)
    (hprev : decodeHyps pws h off = some (hs, endOff))
    (hend : endOff < pws.length)
    {k : HypKind}
    (hk : decodeKind ((pws.getD endOff 0#64).toNat % 256) = some k)
    (hfit : endOff + 1 + 2 * (((pws.getD endOff 0#64).toNat / 256) % 2 ^ 24) ≤ pws.length) :
    let nt := ((pws.getD endOff 0#64).toNat / 256) % 2 ^ 24
    decodeHyps pws (h + 1) off =
      some (hs ++ [⟨k, decodeTerms pws (endOff + 1) nt⟩], endOff + 1 + 2 * nt) := by
  induction h generalizing off hs with
  | zero =>
    simp only [decodeHyps, Option.some.injEq, Prod.mk.injEq] at hprev
    rcases hprev with ⟨rfl, rfl⟩
    simp only [decodeHyps, hend, ↓reduceIte, hk, hfit, List.nil_append]
  | succ h' ih =>
    unfold decodeHyps at hprev ⊢; dsimp only at hprev ⊢
    split at hprev
    · rename_i hoff
      split at hprev
      · cases hprev
      · rename_i k0 hk0
        split at hprev
        · rename_i hlen0
          split at hprev
          · cases hprev
          · rename_i rest endOff' hrest
            injection hprev with hpair
            injection hpair with hhs hendEq
            subst hhs; subst hendEq
            simp only [hoff, ↓reduceIte, hlen0, ih _ rest hrest]; rfl
        · cases hprev
    · cases hprev

theorem decodeKind_of_le2 (tag : Nat) (h : tag ≤ 2) :
    ∃ k, decodeKind tag = some k ∧
      (k = .le ↔ tag = 0) ∧ (k = .lt ↔ tag = 1) ∧ (k = .eq ↔ tag = 2) := by
  by_cases h0 : tag = 0
  · subst h0
    exact ⟨.le, rfl, ⟨fun _ => rfl, fun _ => rfl⟩,
      ⟨HypKind.noConfusion, fun h => absurd h (by decide)⟩,
      ⟨HypKind.noConfusion, fun h => absurd h (by decide)⟩⟩
  · by_cases h1 : tag = 1
    · subst h1
      exact ⟨.lt, rfl, ⟨HypKind.noConfusion, fun h => absurd h (by decide)⟩,
        ⟨fun _ => rfl, fun _ => rfl⟩, ⟨HypKind.noConfusion, fun h => absurd h (by decide)⟩⟩
    · have h2 : tag = 2 :=
        Nat.le_antisymm h (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero h0)
          (Ne.symm h1)))
      subst h2
      exact ⟨.eq, rfl, ⟨HypKind.noConfusion, fun h => absurd h (by decide)⟩,
        ⟨HypKind.noConfusion, fun h => absurd h (by decide)⟩, ⟨fun _ => rfl, fun _ => rfl⟩⟩

/-! ## 3. `array64` Slice / Unslice Helpers -/

theorem array64_slice (p : BitVec 64) (ws : List (BitVec 64)) (k len : Nat)
    (hk : k + len ≤ ws.length) (hfit : 8 * ws.length ≤ 2 ^ 64) :
    array64 p ws =
      (array64 p (ws.take k) ⋆
       array64 (p + BitVec.ofNat 64 (8 * k)) ((ws.drop k).take len) ⋆
       array64 (p + BitVec.ofNat 64 (8 * (k + len))) (ws.drop (k + len))) := by
  have hk_le : k ≤ ws.length := Nat.le_trans (Nat.le_add_right k len) hk
  have h1 := array64_split p ws k hk_le hfit
  have hlen_le : len ≤ (ws.drop k).length := by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le (Nat.add_comm k len ▸ hk)
  have hfit' : 8 * (ws.drop k).length ≤ 2 ^ 64 := by
    rw [List.length_drop]; exact Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.sub_le _ _)) hfit
  have h2 := array64_split (p + BitVec.ofNat 64 (8 * k)) (ws.drop k) len hlen_le hfit'
  have haddr : p + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 (8 * len) =
      p + BitVec.ofNat 64 (8 * (k + len)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ← Nat.add_mod, Nat.mul_add]
  rw [h1, h2, List.drop_drop, haddr, ← sep_assoc]

theorem array64_unslice (p : BitVec 64) (pre mid post : List (BitVec 64))
    (hfit : 8 * (pre.length + mid.length + post.length) ≤ 2 ^ 64) :
    (array64 p pre ⋆
     array64 (p + BitVec.ofNat 64 (8 * pre.length)) mid ⋆
     array64 (p + BitVec.ofNat 64 (8 * (pre.length + mid.length))) post) =
      array64 p (pre ++ mid ++ post) := by
  have hlen : (pre ++ mid ++ post).length = pre.length + mid.length + post.length := by
    simp only [List.length_append]
  have hs := array64_slice p (pre ++ mid ++ post) pre.length mid.length
    (by rw [hlen]; exact Nat.le_add_right _ _) (by rw [hlen]; exact hfit)
  have ht1 : (pre ++ mid ++ post).take pre.length = pre := by
    rw [List.append_assoc, List.take_left]
  have ht2 : ((pre ++ mid ++ post).drop pre.length).take mid.length = mid := by
    rw [List.append_assoc, List.drop_left, List.take_left]
  have ht3 : (pre ++ mid ++ post).drop (pre.length + mid.length) = post := by
    rw [← List.length_append (as := pre) (bs := mid), List.drop_left]
  rw [ht1, ht2, ht3] at hs; exact hs.symm

/-! ## 4. Coefficient-Parametric Farkas Loop, Header & Witness Combinators -/

/-- Shared inner term-header bounds, loads (`v = ts[2*t]`, `c = ts[2*t + 1]`), and
`decodeTerms` element equation used by both `lfk_accum_hyp_i128` and `lfk_accum_hyp_bn`. -/
theorem lfk_term_hdr_loads {termsPtr nt t : BitVec 64} {ts : List (BitVec 64)}
    {RF : Mem 64 → Prop} {ml : Mem 64}
    (htsl : ts.length = 2 * nt.toNat) (htfit : ts.length < 2 ^ 58)
    (hlt : t.ult nt = true)
    (hml_t : (array64 termsPtr ts ⋆ RF) ml) :
    let ht_lt_nt := lt_of_ult_true hlt
    have h2tle : 2 * t.toNat + 2 ≤ ts.length := by
      rw [htsl]
      have h := Nat.mul_le_mul_left 2 ht_lt_nt
      rwa [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at h
    let h2t_lt : 2 * t.toNat < ts.length :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) h2tle
    let h2t1_lt : 2 * t.toNat + 1 < ts.length := h2tle
    t.toNat < nt.toNat ∧
    (t + 1).toNat = t.toNat + 1 ∧
    loadVal ml i64 (termsPtr + 2 * t * 8) = some (ts[2 * t.toNat]'h2t_lt) ∧
    loadVal ml i64 (termsPtr + (2 * t + 1) * 8) = some (ts[2 * t.toNat + 1]'h2t1_lt) ∧
    (decodeTerms ts 0 nt.toNat)[t.toNat]'(by rw [decodeTerms_length]; exact ht_lt_nt) =
      ⟨(ts[2 * t.toNat]'h2t_lt).toNat, (ts[2 * t.toNat + 1]'h2t1_lt).toInt⟩ := by
  have ht_lt_nt : t.toNat < nt.toNat := lt_of_ult_true hlt
  have hnt64 : nt.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
      (Nat.lt_trans (htsl ▸ htfit) (by decide : 2 ^ 58 < 2 ^ 64))
  have ht1 : (t + 1).toNat = t.toNat + 1 :=
    bv64_add1_toNat t (Nat.lt_of_le_of_lt ht_lt_nt hnt64)
  have h2tle : 2 * t.toNat + 2 ≤ ts.length := by
    rw [htsl]
    have h := Nat.mul_le_mul_left 2 ht_lt_nt
    rwa [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at h
  have h2t_lt : 2 * t.toNat < ts.length :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) h2tle
  have h2t1_lt : 2 * t.toNat + 1 < ts.length := h2tle
  have h2t64 : 2 * t.toNat < 2 ^ 64 := Nat.lt_trans h2t_lt (Nat.lt_trans htfit (by decide))
  have h2t164 : 2 * t.toNat + 1 < 2 ^ 64 := Nat.lt_trans h2t1_lt (Nat.lt_trans htfit (by decide))
  have h2t_eq : (2 * t).toNat = 2 * t.toNat := bv64_mul2_toNat t h2t64
  have h2t1_eq : (2 * t + 1).toNat = 2 * t.toNat + 1 :=
    bv64_add_nat_toNat (2 * t) h2t_eq (by decide) h2t164
  refine ⟨ht_lt_nt, ht1,
    by rw [addr_mul8 termsPtr (2 * t) (2 * t.toNat) h2t_eq]; exact loadVal_array64 h2t_lt hml_t,
    by rw [addr_mul8 termsPtr (2 * t + 1) (2 * t.toNat + 1) h2t1_eq]
       exact loadVal_array64 h2t1_lt hml_t,
    ?_⟩
  rw [lfk_getElem_getD0 ts _ h2t_lt, lfk_getElem_getD0 ts _ h2t1_lt]
  simpa only [Nat.zero_add] using decodeTerms_getElem ts 0 nt.toNat t.toNat ht_lt_nt

/-- Shared outer hypothesis-header decoding and slice bounds used by both `lfk_accum_i128`
and `lfk_accum_bn`. -/
theorem lfk_hyp_hdr_bounds {pws : List (BitVec 64)} {plenW pIdx : BitVec 64}
    (hpl : plenW.toNat = pws.length) (hpfit : pws.length < 2 ^ 58)
    (hp_lt : pIdx.toNat < pws.length)
    (hkind_ok : BitVec.ult 2 ((pws[pIdx.toNat]'hp_lt) &&& 255#64) = false)
    (hnt_ok : BitVec.ult (plenW - (pIdx + 1))
      (2 * (((pws[pIdx.toNat]'hp_lt) >>> (8 : BitVec 64)) &&& 16777215#64)) = false) :
    let hw := pws[pIdx.toNat]'hp_lt
    let kindBv := hw &&& 255#64
    let ntBv := (hw >>> (8 : BitVec 64)) &&& 16777215#64
    let termsSlice := (pws.drop (pIdx.toNat + 1)).take (2 * ntBv.toNat)
    kindBv.toNat = (pws.getD pIdx.toNat 0#64).toNat % 256 ∧
    ntBv.toNat = ((pws.getD pIdx.toNat 0#64).toNat / 256) % 2 ^ 24 ∧
    kindBv.toNat ≤ 2 ∧ ntBv.toNat < 2 ^ 24 ∧
    (pIdx + 1).toNat = pIdx.toNat + 1 ∧
    (2 * ntBv).toNat = 2 * ntBv.toNat ∧
    pIdx.toNat + 1 + 2 * ntBv.toNat ≤ pws.length ∧
    (pIdx + 1 + 2 * ntBv).toNat = pIdx.toNat + 1 + 2 * ntBv.toNat ∧
    termsSlice.length = 2 * ntBv.toNat ∧
    termsSlice.length < 2 ^ 58 ∧
    decodeTerms termsSlice 0 ntBv.toNat = decodeTerms pws (pIdx.toNat + 1) ntBv.toNat := by
  intro hw kindBv ntBv termsSlice
  have hkind_nat : kindBv.toNat = (pws.getD pIdx.toNat 0#64).toNat % 256 := by
    simp only [kindBv, hw, lfk_getElem_getD0, BitVec.toNat_and,
      show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod _ 8
  have hnt_nat : ntBv.toNat = ((pws.getD pIdx.toNat 0#64).toNat / 256) % 2 ^ 24 := by
    have hsh : (hw >>> (8 : BitVec 64)).toNat = (pws.getD pIdx.toNat 0#64).toNat / 256 := by
      rw [bv64_shr_toNat hw 8]; dsimp only [hw]; rw [lfk_getElem_getD0]; rfl
    simp only [ntBv, BitVec.toNat_and, hsh,
      show (16777215#64 : BitVec 64).toNat = 2 ^ 24 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod _ 24
  have hkind_le2 : kindBv.toNat ≤ 2 := le_of_ult_false hkind_ok
  have hnt_lt24 : ntBv.toNat < 2 ^ 24 := hnt_nat ▸ Nat.mod_lt _ (by decide)
  have hpfit64 : pws.length < 2 ^ 64 := Nat.lt_trans hpfit (by decide)
  have hp1_nat : (pIdx + 1).toNat = pIdx.toNat + 1 :=
    bv64_add1_toNat pIdx (Nat.lt_of_le_of_lt hp_lt hpfit64)
  have h2nt_nat : (2 * ntBv).toNat = 2 * ntBv.toNat :=
    bv64_mul2_toNat ntBv (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hnt_lt24 (by decide))
      (by decide : 2 * 2 ^ 24 < 2 ^ 64))
  have hnt_fit : pIdx.toNat + 1 + 2 * ntBv.toNat ≤ pws.length := by
    have h1 := le_of_ult_false hnt_ok
    rw [h2nt_nat, bv64_sub_toNat plenW (pIdx + 1) (hp1_nat ▸ hpl ▸ hp_lt), hp1_nat, hpl] at h1
    rw [Nat.add_comm]; exact Nat.add_le_of_le_sub (Nat.succ_le_of_lt hp_lt) h1
  have hp_next : (pIdx + 1 + 2 * ntBv).toNat = pIdx.toNat + 1 + 2 * ntBv.toNat := by
    rw [BitVec.toNat_add, hp1_nat, h2nt_nat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hnt_fit hpfit64)]
  have hts_len : termsSlice.length = 2 * ntBv.toNat :=
    take_drop_length pws (pIdx.toNat + 1) (2 * ntBv.toNat) hnt_fit
  have hts58 : termsSlice.length < 2 ^ 58 := by
    rw [hts_len]
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hnt_lt24 (by decide))
      (by decide : 2 * 2 ^ 24 < 2 ^ 58)
  have hts_dec : decodeTerms termsSlice 0 ntBv.toNat =
      decodeTerms pws (pIdx.toNat + 1) ntBv.toNat := by
    dsimp only [termsSlice]
    rw [decodeTerms_take _ _ 0 ntBv.toNat (by rw [Nat.zero_add]; exact Nat.le_refl _),
      decodeTerms_drop]
  exact ⟨hkind_nat, hnt_nat, hkind_le2, hnt_lt24, hp1_nat, h2nt_nat, hnt_fit, hp_next,
    hts_len, hts58, hts_dec⟩

/-- Coefficient-parametric inner term-accumulation step invariant shared by `lfk_accum_hyp_i128`
and `lfk_accum_hyp_bn`. -/
theorem lfk_hyp_step_inv (terms : List LinTerm) (acc0 accCur accNext : Nat → Int)
    (wVal : Int) (t v nVars : Nat) (cW : BitVec 64)
    (ht_lt : t < terms.length) (htm_eq : terms[t]'ht_lt = ⟨v, cW.toInt⟩)
    (hv_lt : v < nVars)
    (hvars : ∀ x ∈ terms.take t, x.var < nVars)
    (hacc : ∀ u < nVars, accCur u = acc0 u + wVal * termsCoeff (terms.take t) u)
    (hupd : ∀ u < nVars, accNext u = accCur u + (if v = u then wVal * cW.toInt else 0)) :
    (∀ x ∈ terms.take (t + 1), x.var < nVars) ∧
    (∀ u < nVars, accNext u = acc0 u + wVal * termsCoeff (terms.take (t + 1)) u) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [List.take_succ_eq_append_getElem ht_lt, List.mem_append, List.mem_singleton] at hx
    rcases hx with hprev | rfl
    · exact hvars x hprev
    · rw [htm_eq]; exact hv_lt
  · intro u hu
    rw [termsCoeff_take_succ terms ht_lt u, htm_eq, Int.mul_add, ← Int.add_assoc,
      ← hacc u hu, hupd u hu]
    by_cases huv : v = u <;> simp only [huv, ↓reduceIte, Int.mul_zero, Int.add_zero]

/-- Coefficient-parametric outer Farkas hypothesis-accumulation step invariant shared by
`lfk_accum_i128` (`accVal128`) and `lfk_accum_bn` (`accValBn`). -/
theorem lfk_farkas_inv_step {pws : List (BitVec 64)} {hs : List LinHyp} {ws : List Int}
    {accCur accNext : Nat → Int} {nVars pIdx nt wMag : Nat}
    {kindBv wneg hasStrict hasStrict' : BitVec 64} {k : HypKind} {wInt : Int}
    (hhsl : hs.length = ws.length)
    (hkind_nat : kindBv.toNat = (pws.getD pIdx 0#64).toNat % 256)
    (hklt : k = .lt ↔ (pws.getD pIdx 0#64).toNat % 256 = 1)
    (hkeq : k = .eq ↔ (pws.getD pIdx 0#64).toNat % 256 = 2)
    (hwVal : signedMag wMag wneg = wInt)
    (hvars : ∀ hyp ∈ hs, ∀ t ∈ hyp.terms, t.var < nVars)
    (hnn : ∀ i (hi : i < hs.length), (hs[i]'hi).kind ≠ .eq → 0 ≤ ws.getD i 0)
    (hst1 : hasStrict = 1#64 → ∃ i, ∃ (hi : i < hs.length),
      (hs[i]'hi).kind = .lt ∧ 0 < ws.getD i 0)
    (hacc : ∀ v < nVars, accCur v = weightedCoeff hs ws v)
    (hnn_cur : kindBv ≠ 2#64 → wneg = 0#64)
    (hst'1 : hasStrict' = 1#64 → hasStrict = 1#64 ∨ (kindBv = 1#64 ∧ 0 < wMag))
    (hv_cur : ∀ t ∈ decodeTerms pws (pIdx + 1) nt, t.var < nVars)
    (ha_cur : ∀ v < nVars,
      accNext v = accCur v + wInt * termsCoeff (decodeTerms pws (pIdx + 1) nt) v) :
    let newHyp : LinHyp := ⟨k, decodeTerms pws (pIdx + 1) nt⟩
    (∀ hyp ∈ hs ++ [newHyp], ∀ t ∈ hyp.terms, t.var < nVars) ∧
    (∀ i (hi : i < (hs ++ [newHyp]).length),
      ((hs ++ [newHyp])[i]'hi).kind ≠ .eq → 0 ≤ (ws ++ [wInt]).getD i 0) ∧
    (hasStrict' = 1#64 → ∃ i, ∃ (hi : i < (hs ++ [newHyp]).length),
      ((hs ++ [newHyp])[i]'hi).kind = .lt ∧ 0 < (ws ++ [wInt]).getD i 0) ∧
    (∀ v < nVars, accNext v = weightedCoeff (hs ++ [newHyp]) (ws ++ [wInt]) v) := by
  intro newHyp
  have hlen_hs : (hs ++ [newHyp]).length = hs.length + 1 := by
    rw [List.length_append, List.length_singleton]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hyp hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hvars hyp h1
    · rw [List.mem_singleton.mp h2]; exact hv_cur
  · intro i hi hne_eq
    by_cases hi_lt : i < hs.length
    · rw [List.getElem_append_left hi_lt] at hne_eq
      rw [show (ws ++ [wInt]).getD i 0 = ws.getD i 0 by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hhsl ▸ hi_lt)]]
      exact hnn i hi_lt hne_eq
    · have hi_eq : i = hs.length := by omega
      subst hi_eq
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero] at hne_eq
      rw [show (ws ++ [wInt]).getD hs.length 0 = wInt by
        simp only [List.getD_eq_getElem?_getD, hhsl,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]]
      have hkb_ne2 : kindBv ≠ 2#64 := fun h2 => hne_eq (hkeq.mpr (by rw [← hkind_nat, h2]; rfl))
      rw [← hwVal, hnn_cur hkb_ne2]; simp only [signedMag, ↓reduceIte, Int.natCast_nonneg]
  · intro hs1
    rcases hst'1 hs1 with hprev | ⟨hk1, hmag_pos⟩
    · obtain ⟨i, hi, hk_lt, hw_pos⟩ := hst1 hprev
      refine ⟨i, hlen_hs ▸ Nat.lt_succ_of_lt hi, ?_, ?_⟩
      · rw [List.getElem_append_left hi]; exact hk_lt
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hhsl ▸ hi)]; exact hw_pos
    · refine ⟨hs.length, hlen_hs ▸ Nat.lt_succ_self hs.length, ?_, ?_⟩
      · simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_cons_zero]
        exact hklt.mpr (by rw [← hkind_nat, hk1]; rfl)
      · simp only [List.getD_eq_getElem?_getD, hhsl,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
        rw [← hwVal, hnn_cur (by rw [hk1]; decide)]
        simp only [signedMag, ↓reduceIte, Int.natCast_pos]; exact hmag_pos
  · intro v hv
    rw [ha_cur v hv, hacc v hv, weightedCoeff_append hs [newHyp] ws [wInt] hhsl v]
    dsimp only [newHyp]
    simp only [weightedCoeff, Int.add_zero]

/-- Coefficient-parametric `LfkUnsatWitness` constructor at hypothesis-loop exit (`h == n_hyps`,
`hasStrict == 1`, `∀ v < nVars, accCur v = 0`). -/
theorem lfk_unsat_fin {pws : List (BitVec 64)} {hs : List LinHyp} {ws : List Int}
    {accCur : Nat → Int} {nVars pIdx : Nat} {h hasStrict : BitVec 64}
    (hp2 : 2 ≤ pws.length) (hdec : decodeHyps pws h.toNat 2 = some (hs, pIdx))
    (hnh : h.toNat = (pws.getD 1 0#64).toNat % 2 ^ 32)
    (hhsl : hs.length = h.toNat) (hwsl : ws.length = h.toNat)
    (hvars : ∀ hyp ∈ hs, ∀ t ∈ hyp.terms, t.var < nVars)
    (hnn : ∀ i (hi : i < hs.length), (hs[i]'hi).kind ≠ .eq → 0 ≤ ws.getD i 0)
    (hst_eq1 : hasStrict = 1#64)
    (hst1 : hasStrict = 1#64 → ∃ i, ∃ (hi : i < hs.length),
      (hs[i]'hi).kind = .lt ∧ 0 < ws.getD i 0)
    (hacc : ∀ v < nVars, accCur v = weightedCoeff hs ws v)
    (hz : ∀ v < nVars, accCur v = 0) :
    LfkUnsatWitness pws :=
  ⟨nVars, hs, ws, pIdx, hp2, by rw [← hnh]; exact hdec, hhsl.trans hwsl.symm, hvars, hnn,
    hst1 hst_eq1, fun v hv => by rw [← hacc v hv]; exact hz v hv⟩

end

end LeanQbe.T.Examples.GrindCheckers.Linarith
