/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Linarith.LfkProgram
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `GrindCheckers.Linarith.LfkProofsI128`: Fast-Path `i64`/`i128` WP Proofs for `LFK1`

Proves:
- Shared helper lemmas for `decodeTerms`, `decodeHyps`, `termsCoeff`, `weightedCoeff`, `signedMag`
- `lfk_add128_pair_wp`
- `lfk_accum_hyp_i128_wp`
- `lfk_check_eq_i128_wp`
- `lfk_accum_i128_wp`
(`<= std3`, zero `sorry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Linarith

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open scoped LeanQbe.T.FC

/-! ## 1. Pure Helpers Shared with `LfkProofs` -/

public theorem lfk_getElem_getD0 (ws : List (BitVec 64)) (i : Nat) (h : i < ws.length) :
    ws[i] = ws.getD i 0#64 := by
  simp [List.getD_eq_getElem?_getD, h]

public theorem bv_shr63_eq (x : BitVec 64) :
    x >>> (63 : BitVec 64) = 0#64 ∨ x >>> (63 : BitVec 64) = 1#64 := by
  have h : (x >>> (63 : BitVec 64)).toNat = x.toNat / 2 ^ 63 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hlt := x.isLt
  have hle : (x >>> (63 : BitVec 64)).toNat ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (BitVec.eq_of_toNat_eq h1)

public theorem signedMag_of_raw (x : BitVec 64) :
    let neg := x >>> (63 : BitVec 64)
    let mag := if neg ≠ 0#64 then 0#64 - x else x
    signedMag mag.toNat neg = x.toInt := by
  dsimp only
  have hsh : (x >>> (63 : BitVec 64)).toNat = x.toNat / 2 ^ 63 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hlt := x.isLt
  have htoInt := BitVec.toInt_eq_toNat_cond x
  rcases bv_shr63_eq x with h0 | h1
  · rw [h0] at hsh ⊢
    have hsh0 : x.toNat / 2 ^ 63 = 0 := by simpa using hsh.symm
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, signedMag]
    have h2 : 2 * x.toNat < 2 ^ 64 := by omega
    simp [htoInt, h2]
  · rw [h1] at hsh ⊢
    have hsh1 : x.toNat / 2 ^ 63 = 1 := by simpa using hsh.symm
    have hne : (1#64 : BitVec 64) ≠ 0#64 := by decide
    have hite : (if (1#64 : BitVec 64) ≠ 0#64 then 0#64 - x else x) = 0#64 - x := by
      simp [hne]
    rw [hite]
    simp only [signedMag, hne, ↓reduceIte]
    have hge : 2 ^ 63 ≤ x.toNat := by omega
    have h2 : ¬ 2 * x.toNat < 2 ^ 64 := by omega
    have hsub : (0#64 - x).toNat = 2 ^ 64 - x.toNat := by bv_omega
    rw [hsub, htoInt]
    simp only [h2, ↓reduceIte]
    omega

public theorem decodeTerms_length (ws : List (BitVec 64)) :
    ∀ (off nt : Nat), (decodeTerms ws off nt).length = nt
  | _, 0 => rfl
  | off, nt + 1 => by simp [decodeTerms, decodeTerms_length ws (off + 2) nt]

public theorem decodeTerms_getElem (ws : List (BitVec 64)) :
    ∀ (off nt i : Nat) (hi : i < nt),
      (decodeTerms ws off nt)[i]'(by rw [decodeTerms_length]; exact hi) =
        ⟨(ws.getD (off + 2 * i) 0#64).toNat, (ws.getD (off + 2 * i + 1) 0#64).toInt⟩
  | _, 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | off, nt + 1, 0, _ => by simp [decodeTerms]
  | off, nt + 1, i + 1, hi => by
    simp only [decodeTerms, List.getElem_cons_succ]
    rw [decodeTerms_getElem ws (off + 2) nt i (Nat.lt_of_succ_lt_succ hi)]
    have h1 : off + 2 + 2 * i = off + 2 * (i + 1) := by omega
    rw [h1]

public theorem decodeTerms_drop (ws : List (BitVec 64)) (d : Nat) :
    ∀ (off nt : Nat), decodeTerms (ws.drop d) off nt = decodeTerms ws (d + off) nt
  | _, 0 => rfl
  | off, nt + 1 => by
    simp only [decodeTerms, List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [decodeTerms_drop ws d (off + 2) nt]
    have h1 : d + (off + 1) = d + off + 1 := by omega
    have h2 : d + (off + 2) = d + off + 2 := by omega
    rw [h1, h2]

public theorem decodeTerms_take (ws : List (BitVec 64)) (m : Nat) :
    ∀ (off nt : Nat), off + 2 * nt ≤ m →
      decodeTerms (ws.take m) off nt = decodeTerms ws off nt
  | _, 0, _ => rfl
  | off, nt + 1, hle => by
    simp only [decodeTerms, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (show off < m by omega),
      List.getElem?_take_of_lt (show off + 1 < m by omega)]
    rw [decodeTerms_take ws m (off + 2) nt (by omega)]

public theorem termsCoeff_append (ts1 ts2 : List LinTerm) (v : Nat) :
    termsCoeff (ts1 ++ ts2) v = termsCoeff ts1 v + termsCoeff ts2 v := by
  induction ts1 with
  | nil => simp [termsCoeff]
  | cons t rest ih => simp [termsCoeff, ih, Int.add_assoc]

public theorem termsCoeff_take_succ (ts : List LinTerm) {i : Nat} (hi : i < ts.length) (v : Nat) :
    termsCoeff (ts.take (i + 1)) v =
      termsCoeff (ts.take i) v + (if (ts[i]'hi).var = v then (ts[i]'hi).coeff else 0) := by
  rw [List.take_succ_eq_append_getElem hi, termsCoeff_append]
  simp [termsCoeff]

public theorem weightedCoeff_append (hs1 hs2 : List LinHyp) (ws1 ws2 : List Int)
    (hlen : hs1.length = ws1.length) (v : Nat) :
    weightedCoeff (hs1 ++ hs2) (ws1 ++ ws2) v =
      weightedCoeff hs1 ws1 v + weightedCoeff hs2 ws2 v := by
  induction hs1 generalizing ws1 with
  | nil =>
    cases ws1 with
    | nil => simp [weightedCoeff]
    | cons _ _ => simp at hlen
  | cons h hs ih =>
    cases ws1 with
    | nil => simp at hlen
    | cons w ws =>
      simp only [List.cons_append, weightedCoeff, ih ws (by simpa using hlen), Int.add_assoc]

public theorem decodeHyps_append_one (pws : List (BitVec 64))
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
    unfold decodeHyps at hprev ⊢
    dsimp only at hprev ⊢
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
            simp only [hoff, ↓reduceIte, hlen0, ih _ rest hrest]
            rfl
        · cases hprev
    · cases hprev

/-- Split an `array64` into `[0..k) ⋆ [k..k+len) ⋆ [k+len..)` (shared by `LfkProofs`). -/
public theorem array64_slice (p : BitVec 64) (ws : List (BitVec 64)) (k len : Nat)
    (hk : k + len ≤ ws.length) (hfit : 8 * ws.length ≤ 2 ^ 64) :
    array64 p ws =
      (array64 p (ws.take k) ⋆
       array64 (p + BitVec.ofNat 64 (8 * k)) ((ws.drop k).take len) ⋆
       array64 (p + BitVec.ofNat 64 (8 * (k + len))) (ws.drop (k + len))) := by
  have h1 := array64_split p ws k (by omega) hfit
  have h2 := array64_split (p + BitVec.ofNat 64 (8 * k)) (ws.drop k) len
    (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
  have haddr : p + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 (8 * len) =
      p + BitVec.ofNat 64 (8 * (k + len)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add]
  rw [h1, h2, List.drop_drop, haddr, ← sep_assoc]

/-- Reassemble `array64 p (pre ++ mid ++ post)` from its three adjacent `array64` slices. -/
public theorem array64_unslice (p : BitVec 64) (pre mid post : List (BitVec 64))
    (hfit : 8 * (pre.length + mid.length + post.length) ≤ 2 ^ 64) :
    (array64 p pre ⋆
     array64 (p + BitVec.ofNat 64 (8 * pre.length)) mid ⋆
     array64 (p + BitVec.ofNat 64 (8 * (pre.length + mid.length))) post) =
      array64 p (pre ++ mid ++ post) := by
  have hlen : (pre ++ mid ++ post).length = pre.length + mid.length + post.length := by
    simp; omega
  have hs := array64_slice p (pre ++ mid ++ post) pre.length mid.length (by omega) (by omega)
  have ht1 : (pre ++ mid ++ post).take pre.length = pre := by
    rw [List.append_assoc, List.take_left]
  have ht2 : ((pre ++ mid ++ post).drop pre.length).take mid.length = mid := by
    rw [List.append_assoc, List.drop_left, List.take_left]
  have ht3 : (pre ++ mid ++ post).drop (pre.length + mid.length) = post := by
    rw [← List.length_append (as := pre) (bs := mid), List.drop_left]
  rw [ht1, ht2, ht3] at hs
  exact hs.symm

private theorem addc128_eq (alo ahi plo phi : BitVec 64) :
    let nlo := alo + plo + BitVec.ofNat 64 false.toNat
    let c1 := decide (2 ^ 64 ≤ alo.toNat + plo.toNat + false.toNat)
    let nhi := ahi + phi + BitVec.ofNat 64 c1.toNat
    let c2 := decide (2 ^ 64 ≤ ahi.toNat + phi.toNat + c1.toNat)
    c2 = false →
    nlo.toNat + 2 ^ 64 * nhi.toNat =
      (alo.toNat + 2 ^ 64 * ahi.toNat) + (plo.toNat + 2 ^ 64 * phi.toNat) := by
  dsimp only
  intro hc2
  have h0 : BitVec.ofNat 64 false.toNat = 0#64 := rfl
  have hf : false.toNat = 0 := rfl
  rw [hf, Nat.add_zero] at hc2
  rw [h0, hf, BitVec.add_zero, Nat.add_zero]
  have halo := alo.isLt; have hahi := ahi.isLt; have hplo := plo.isLt; have hphi := phi.isLt
  have h1 : (alo + plo).toNat = (alo.toNat + plo.toNat) % 2 ^ 64 := BitVec.toNat_add alo plo
  cases hc1 : decide (2 ^ 64 ≤ alo.toNat + plo.toNat)
  · rw [hc1] at hc2
    have hlt1 : alo.toNat + plo.toNat < 2 ^ 64 := by simpa using hc1
    have hlt2 : ahi.toNat + phi.toNat < 2 ^ 64 := by
      simp only [Bool.toNat_false, Nat.add_zero, decide_eq_false_iff_not] at hc2; omega
    have hhi : (ahi + phi + BitVec.ofNat 64 false.toNat).toNat = ahi.toNat + phi.toNat := by
      rw [h0, BitVec.add_zero, BitVec.toNat_add, Nat.mod_eq_of_lt hlt2]
    rw [hhi, h1, Nat.mod_eq_of_lt hlt1]; omega
  · rw [hc1] at hc2
    have hge1 : 2 ^ 64 ≤ alo.toNat + plo.toNat := by simpa using hc1
    have hlt2 : ahi.toNat + phi.toNat + 1 < 2 ^ 64 := by
      simp only [Bool.toNat_true, decide_eq_false_iff_not] at hc2; omega
    have hhi : (ahi + phi + BitVec.ofNat 64 true.toNat).toNat = ahi.toNat + phi.toNat + 1 := by
      rw [show BitVec.ofNat 64 true.toNat = 1#64 from rfl, BitVec.toNat_add, BitVec.toNat_add,
        show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have hlo' : (alo + plo).toNat = alo.toNat + plo.toNat - 2 ^ 64 := by
      rw [h1]; omega
    rw [hhi, hlo']; omega

private theorem umul128_eq (a b : BitVec 64) :
    (a * b).toNat + 2 ^ 64 * (BitVec.ofNat 64 ((a.toNat * b.toNat) >>> 64)).toNat =
      a.toNat * b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  have hmul : (a * b).toNat = (a.toNat * b.toNat) % 2 ^ 64 := BitVec.toNat_mul a b
  have hhi_lt : (a.toNat * b.toNat) / 2 ^ 64 < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha hb)
  have hhi : (BitVec.ofNat 64 ((a.toNat * b.toNat) >>> 64)).toNat =
      (a.toNat * b.toNat) / 2 ^ 64 := by
    rw [Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhi_lt]
  rw [hmul, hhi, Nat.add_comm]
  exact Nat.div_add_mod (a.toNat * b.toNat) (2 ^ 64)

private theorem take2_drop_eq (ws : List (BitVec 64)) (k : Nat) (hk : k + 2 ≤ ws.length) :
    (ws.drop k).take 2 = [ws.getD k 0#64, ws.getD (k + 1) 0#64] := by
  have h0 : k < ws.length := by omega
  have h1 : k + 1 < ws.length := by omega
  have hd0 : ws.drop k = ws[k] :: ws.drop (k + 1) := List.drop_eq_getElem_cons h0
  have hd1 : ws.drop (k + 1) = ws[k + 1] :: ws.drop (k + 2) := List.drop_eq_getElem_cons h1
  rw [hd0, List.take_succ_cons, hd1, List.take_succ_cons, List.take_zero]
  simp [List.getD_eq_getElem?_getD, h0, h1]

private theorem getD_splice2 (ws : List (BitVec 64)) (k : Nat) (lo' hi' : BitVec 64)
    (hk : k + 2 ≤ ws.length) (i : Nat) :
    (ws.take k ++ [lo', hi'] ++ ws.drop (k + 2)).getD i 0#64 =
      if i = k then lo' else if i = k + 1 then hi' else ws.getD i 0#64 := by
  have htk : (ws.take k).length = k := List.length_take_of_le (by omega)
  simp only [List.getD_eq_getElem?_getD, List.append_assoc]
  by_cases hi0 : i < k
  · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hi0]
    simp [show i ≠ k by omega, show i ≠ k + 1 by omega]
  · rw [List.getElem?_append_right (by omega), htk]
    by_cases heq0 : i = k
    · subst heq0; simp
    · by_cases heq1 : i = k + 1
      · subst heq1; simp [show k + 1 - k = 1 by omega]
      · rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_cons, List.length_nil, List.getElem?_drop, heq0, heq1, ↓reduceIte]
        congr 2; omega

public theorem decodeKind_of_le2 (tag : Nat) (h : tag ≤ 2) :
    ∃ k, decodeKind tag = some k ∧
      (k = .le ↔ tag = 0) ∧ (k = .lt ↔ tag = 1) ∧ (k = .eq ↔ tag = 2) := by
  by_cases h0 : tag = 0
  · subst h0; exact ⟨.le, rfl, by simp, by simp, by simp⟩
  · by_cases h1 : tag = 1
    · subst h1; exact ⟨.lt, rfl, by simp, by simp, by simp⟩
    · have h2 : tag = 2 := by omega
      subst h2; exact ⟨.eq, rfl, by simp, by simp, by simp⟩

/-! ## 2. WP Proofs for Fast-Path `i64`/`i128` Functions -/

/-- `lfk_add128_pair` satisfies `lfkAdd128PairSpec`. -/
public theorem lfk_add128_pair_wp (Γ : Env) :
    ∀ xs m Q X, lfkAdd128PairSpec xs m Q X → Func.wp Γ lfk_add128_pair_body xs m Q X := by
  rintro ⟨pairPtr, plo, phi, ⟨⟩⟩ mem Q X ⟨lo, hi, R, hm, hQ⟩
  unfold Func.wp lfk_add128_pair_body
  sym =>
    fsteps
    · tactic => exact hQ 2#64 lo hi mem hm (fun h => absurd h (by decide))
    · tactic =>
        refine hQ 1#64 _ _ _ (by framecalc) fun _ => ?_
        have hc2 : decide (2 ^ 64 ≤ hi.toNat + phi.toNat +
            (decide (2 ^ 64 ≤ lo.toNat + plo.toNat + false.toNat)).toNat) = false := by
          simpa using hc
        exact addc128_eq lo hi plo phi hc2

/-- `lfk_check_eq_i128` satisfies `lfkCheckEqI128Spec`. -/
public theorem lfk_check_eq_i128_wp (Γ : Env) :
    ∀ xs m Q X, lfkCheckEqI128Spec xs m Q X → Func.wp Γ lfk_check_eq_i128_body xs m Q X := by
  rintro ⟨workPtr, nVars, ⟨⟩⟩ mem Q X ⟨ws, R, hm, hnv, hwfit, hnv32, hQ⟩
  unfold Func.wp lfk_check_eq_i128_body
  wp_unfold
  refine wp_loop_inv (ts := [i64, i64])
    (fun (v, b, ()) ml => ml = mem ∧ v.toNat ≤ nVars.toNat ∧ b.toNat = 4 * v.toNat ∧
      (∀ u < v.toNat, accVal128 ws u = 0))
    (fun (v, _, ()) _ => nVars.toNat - v.toNat) (fun J hJ => ?_)
    (fun J (v, b, ()) ml hi ih => ?_)
  · wp_unfold
    exact hJ (0#64, 0#64, ()) mem ⟨rfl, Nat.zero_le _, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · rcases hi with ⟨rfl, hvl, hbv, hzero⟩
    dsimp only [Blocks.get_here]
    wp_unfold
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · have hv_lt : v.toNat < nVars.toNat := by simpa [BitVec.ult] using hlt
      have ha0 : workPtr + b * 8 = workPtr + BitVec.ofNat 64 (8 * (4 * v.toNat)) := by
        congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, hbv]; omega
      have ha1 : workPtr + (b + 1) * 8 = workPtr + BitVec.ofNat 64 (8 * (4 * v.toNat + 1)) := by
        congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_add, hbv]; omega
      have ha2 : workPtr + (b + 2) * 8 = workPtr + BitVec.ofNat 64 (8 * (4 * v.toNat + 2)) := by
        congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_add, hbv]; omega
      have ha3 : workPtr + (b + 3) * 8 = workPtr + BitVec.ofNat 64 (8 * (4 * v.toNat + 3)) := by
        congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_add, hbv]; omega
      refine ⟨ws[4 * v.toNat]'(by omega), by rw [ha0]; exact loadVal_array64 (by omega) hm,
        ws[4 * v.toNat + 2]'(by omega), by rw [ha2]; exact loadVal_array64 (by omega) hm,
        fun _ => hQ 0#64 (fun h => absurd h (by decide)), fun h02 => ?_⟩
      refine ⟨ws[4 * v.toNat + 1]'(by omega), by rw [ha1]; exact loadVal_array64 (by omega) hm,
        ws[4 * v.toNat + 3]'(by omega), by rw [ha3]; exact loadVal_array64 (by omega) hm,
        fun _ => hQ 0#64 (fun h => absurd h (by decide)), fun h13 => ?_⟩
      have hv1 : (v + 1).toNat = v.toNat + 1 := by bv_omega
      have hb4 : (b + 4).toNat = 4 * (v.toNat + 1) := by bv_omega
      refine ih (v + 1, b + 4, ()) ml (by dsimp only; omega)
        ⟨rfl, by omega, by rw [hb4, hv1], fun u hu => ?_⟩
      rw [hv1] at hu
      by_cases heq : u = v.toNat
      · subst heq
        simp only [lfk_getElem_getD0] at h02 h13
        unfold accVal128; rw [h02, h13]; omega
      · exact hzero u (by omega)
    · have hv_ge : nVars.toNat ≤ v.toNat := by simp [BitVec.ult] at hge; omega
      exact hQ 1#64 (fun _ u hu => hzero u (by omega))

/-- `lfk_accum_hyp_i128` satisfies `lfkAccumHypI128Spec`. -/
public theorem lfk_accum_hyp_i128_wp (Γ : Env)
    (hAddPair : Γ.Has "lfk_add128_pair" lfkAdd128PairSpec) :
    ∀ xs m Q X, lfkAccumHypI128Spec xs m Q X → Func.wp Γ lfk_accum_hyp_i128_body xs m Q X := by
  rintro ⟨termsPtr, nt, wmag, wneg, workPtr, nVars, ⟨⟩⟩ mem Q X
    ⟨ts, ws, R, hm, htsl, hnv, htfit, hwfit, hnv32, hwneg, hQ⟩
  let terms := decodeTerms ts 0 nt.toNat
  have htmLen : terms.length = nt.toNat := decodeTerms_length ts 0 nt.toNat
  unfold Func.wp lfk_accum_hyp_i128_body
  wp_unfold
  refine wp_loop_inv (ts := [i64])
    (fun (t, ()) ml => ∃ ws' : List (BitVec 64),
      ws'.length = ws.length ∧ t.toNat ≤ nt.toNat ∧
      (array64 termsPtr ts ⋆ array64 workPtr ws' ⋆ R) ml ∧
      (∀ tm ∈ terms.take t.toNat, tm.var < nVars.toNat) ∧
      (∀ v < nVars.toNat,
        accVal128 ws' v =
          accVal128 ws v + signedMag wmag.toNat wneg * termsCoeff (terms.take t.toNat) v))
    (fun (t, ()) _ => nt.toNat - t.toNat) (fun J hJ => ?_) (fun J (t, ()) ml hi ih => ?_)
  · wp_unfold
    exact hJ (0#64, ()) mem ⟨ws, rfl, Nat.zero_le _, hm, fun _ h => by simp at h,
      fun v _ => by simp [termsCoeff]⟩
  · rcases hi with ⟨ws', hwl, htl, hml, hvars, hacc⟩
    dsimp only [Blocks.get_here]
    wp_unfold
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · have ht_lt_nt : t.toNat < nt.toNat := by simpa [BitVec.ult] using hlt
      have ht_lt : t.toNat < terms.length := by rw [htmLen]; exact ht_lt_nt
      have ht1 : (t + 1).toNat = t.toNat + 1 := by bv_omega
      have ha_v : termsPtr + 2 * t * 8 = termsPtr + BitVec.ofNat 64 (8 * (2 * t.toNat)) := by
        congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega
      have ha_c : termsPtr + (2 * t + 1) * 8 =
          termsPtr + BitVec.ofNat 64 (8 * (2 * t.toNat + 1)) := by
        congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_mul, BitVec.toNat_add]; omega
      let vW := ts[2 * t.toNat]'(by omega)
      let cW := ts[2 * t.toNat + 1]'(by omega)
      have hvW_gd : vW = ts.getD (2 * t.toNat) 0#64 := lfk_getElem_getD0 ts _ (by omega)
      have hcW_gd : cW = ts.getD (2 * t.toNat + 1) 0#64 := lfk_getElem_getD0 ts _ (by omega)
      have htm_eq : terms[t.toNat]'ht_lt = ⟨vW.toNat, cW.toInt⟩ := by
        rw [hvW_gd, hcW_gd]; simpa [terms] using decodeTerms_getElem ts 0 nt.toNat t.toNat ht_lt_nt
      have hld_v : loadVal ml i64 (termsPtr + 2 * t * 8) = some vW := by
        rw [ha_v]; exact loadVal_array64 (by omega) (by rw [sep_assoc] at hml; exact hml)
      have hld_c : loadVal ml i64 (termsPtr + (2 * t + 1) * 8) = some cW := by
        rw [ha_c]; exact loadVal_array64 (by omega) (by rw [sep_assoc] at hml; exact hml)
      refine ⟨vW, hld_v, cW, hld_c, fun _ => hQ 0#64 ws' ml hwl hml (fun h => absurd h (by decide)),
        fun hv_ok => ?_⟩
      have hv_lt : vW.toNat < nVars.toNat := by simp [BitVec.ule] at hv_ok; omega
      -- Outer `if (wmag != 0 && craw != 0)` join continuation
      refine wp_join_group (fun _ m' => ∃ ws1 : List (BitVec 64),
        ws1.length = ws.length ∧
        (array64 termsPtr ts ⋆ array64 workPtr ws1 ⋆ R) m' ∧
        (∀ u < nVars.toNat,
          accVal128 ws1 u =
            accVal128 ws' u + (if vW.toNat = u then signedMag wmag.toNat wneg * cW.toInt else 0)))
        ?_ ?_
      · intro _ _ m' ⟨ws1, hwl1, hm1, hupd⟩
        dsimp only [Blocks.get_here]; wp_unfold
        refine ih (t + 1, ()) m' (by dsimp only; omega) ⟨ws1, hwl1, by omega, hm1, ?_, ?_⟩
        · intro tm htm
          rw [ht1, List.take_succ_eq_append_getElem ht_lt, List.mem_append,
            List.mem_singleton] at htm
          rcases htm with hprev | rfl
          · exact hvars tm hprev
          · rw [htm_eq]; exact hv_lt
        · intro u hu
          rw [ht1, termsCoeff_take_succ terms ht_lt u, htm_eq, Int.mul_add, ← Int.add_assoc,
            ← hacc u hu, hupd u hu]
          split <;> simp
      · intro Jskip hJskip
        have hskip : ∀ (hz : signedMag wmag.toNat wneg * cW.toInt = 0), Jskip () ml := by
          intro hz
          exact hJskip () ml ⟨ws', hwl, hml, fun u _ => by split <;> simp [hz]⟩
        -- `if (wmag != 0 && craw != 0)` directly lowers to nested `jnz`
        wp_unfold
        refine ⟨fun hwnz => ⟨fun hcnz => ?_, fun hcz => hskip (by rw [hcz]; simp)⟩,
          fun hwz => hskip (by rw [hwz]; simp [signedMag])⟩
        let cneg := cW >>> (63 : BitVec 64)
        have hcneg : cneg = 0#64 ∨ cneg = 1#64 := bv_shr63_eq cW
        -- Inner `cmag = (cneg != 0) ? (0 - cW) : cW` join point
        refine wp_join_group (ts := [i64]) (fun cm m' => m' = ml ∧
            cm.1 = (if cneg ≠ 0#64 then 0#64 - cW else cW)) ?_ ?_
        · rintro _ ⟨cmag, ⟨⟩⟩ m1 ⟨hm1_eq, hcmag⟩
          subst m1
          dsimp only [Blocks.get_here] at hcmag ⊢
          have hcRaw : signedMag cmag.toNat cneg = cW.toInt := by
            rw [hcmag]; exact signedMag_of_raw cW
          rw [wp]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals]
          let plo := wmag * cmag
          let phi := BitVec.ofNat 64 (wmag.toNat * cmag.toNat / 2 ^ 64)
          have hmul : plo.toNat + 2 ^ 64 * phi.toNat = wmag.toNat * cmag.toNat := by
            simpa [plo, phi, Nat.shiftRight_eq_div_pow] using umul128_eq wmag cmag
          -- Branch `if (wneg == cneg)` join point
          refine wp_join_group (ts := [i64]) (fun st m' => ∃ ws1 : List (BitVec 64),
              ws1.length = ws.length ∧
              (array64 termsPtr ts ⋆ array64 workPtr ws1 ⋆ R) m' ∧
              (st.1 = 1#64 → ∀ u < nVars.toNat,
                accVal128 ws1 u = accVal128 ws' u +
                  (if vW.toNat = u then signedMag wmag.toNat wneg * cW.toInt else 0))) ?_ ?_
          · rintro _ ⟨st, ⟨⟩⟩ m1 ⟨ws1, hwl1, hm1, hupd⟩
            dsimp only [Blocks.get_here]; wp_unfold
            refine ⟨fun hne => hQ st ws1 m1 hwl1 hm1 (fun h1 => absurd h1 hne),
              fun heq => hJskip () m1 ⟨ws1, hwl1, hm1, hupd heq⟩⟩
          · intro Jst hJst
            wp_unfold
            refine ⟨fun heqSign => ?_, fun hneSign => ?_⟩
            · -- Positive accumulator `work + 4 * vW`
              have hslice := array64_slice workPtr ws' (4 * vW.toNat) 2 (by omega) (by omega)
              rw [take2_drop_eq ws' (4 * vW.toNat) (by omega)] at hslice
              have hptr : workPtr + 4 * vW * 8 =
                  workPtr + BitVec.ofNat 64 (8 * (4 * vW.toNat)) := by
                congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega
              have hml_sl : (array64 (workPtr + 4 * vW * 8)
                  [ws'.getD (4 * vW.toNat) 0#64, ws'.getD (4 * vW.toNat + 1) 0#64] ⋆
                  (array64 termsPtr ts ⋆ array64 workPtr (ws'.take (4 * vW.toNat)) ⋆
                   array64 (workPtr + BitVec.ofNat 64 (8 * (4 * vW.toNat + 2)))
                     (ws'.drop (4 * vW.toNat + 2)) ⋆ R)) ml := by
                rw [hptr]; rw [hslice] at hml; framecalc
              refine ⟨fun r m1 => ∃ lo' hi',
                  (array64 (workPtr + 4 * vW * 8) [lo', hi'] ⋆
                    (array64 termsPtr ts ⋆ array64 workPtr (ws'.take (4 * vW.toNat)) ⋆
                     array64 (workPtr + BitVec.ofNat 64 (8 * (4 * vW.toNat + 2)))
                       (ws'.drop (4 * vW.toNat + 2)) ⋆ R)) m1 ∧
                  (r.1 = 1#64 → lo'.toNat + 2 ^ 64 * hi'.toNat =
                    ((ws'.getD (4 * vW.toNat) 0#64).toNat +
                      2 ^ 64 * (ws'.getD (4 * vW.toNat + 1) 0#64).toNat) +
                    (plo.toNat + 2 ^ 64 * phi.toNat)),
                X, ?_, ?_, fun _ _ _ _ h => h⟩
              · exact hAddPair _ ml _ X ⟨_, _, _, hml_sl, fun rc lo' hi' m1 hm1 hrc =>
                  ⟨lo', hi', hm1, hrc⟩⟩
              · rintro ⟨st, ⟨⟩⟩ m1 ⟨lo', hi', hm1_sl, hst⟩
                dsimp only [Blocks.get_here]; wp_unfold
                let ws1 := ws'.take (4 * vW.toNat) ++ [lo', hi'] ++ ws'.drop (4 * vW.toNat + 2)
                have hws1_len : ws1.length = ws.length := by
                  simp [ws1, List.length_take_of_le (show 4 * vW.toNat ≤ ws'.length by omega)]
                  omega
                have hm1 : (array64 termsPtr ts ⋆ array64 workPtr ws1 ⋆ R) m1 := by
                  have ha := array64_unslice workPtr (ws'.take (4 * vW.toNat)) [lo', hi']
                    (ws'.drop (4 * vW.toNat + 2)) (by simp [List.length_take_of_le
                      (show 4 * vW.toNat ≤ ws'.length by omega)]; omega)
                  have htkl : (ws'.take (4 * vW.toNat)).length = 4 * vW.toNat :=
                    List.length_take_of_le (by omega)
                  rw [htkl, show ([lo', hi'] : List (BitVec 64)).length = 2 from rfl,
                    ← hptr] at ha
                  have hgrp : (array64 termsPtr ts ⋆
                      (array64 workPtr (ws'.take (4 * vW.toNat)) ⋆
                       array64 (workPtr + 4 * vW * 8) [lo', hi'] ⋆
                       array64 (workPtr + BitVec.ofNat 64 (8 * (4 * vW.toNat + 2)))
                         (ws'.drop (4 * vW.toNat + 2))) ⋆ R) m1 := by framecalc
                  rw [ha] at hgrp; exact hgrp
                refine hJst (st, ()) m1 ⟨ws1, hws1_len, hm1, fun h1 u hu => ?_⟩
                have hsum := hst h1
                rw [hmul] at hsum
                have hsumI : (lo'.toNat : Int) + 2 ^ 64 * (hi'.toNat : Int) =
                    ((ws'.getD (4 * vW.toNat) 0#64).toNat : Int) +
                    2 ^ 64 * ((ws'.getD (4 * vW.toNat + 1) 0#64).toNat : Int) +
                    (wmag.toNat : Int) * (cmag.toNat : Int) := by
                  have h1' : ((lo'.toNat + 2 ^ 64 * hi'.toNat : Nat) : Int) =
                      ((((ws'.getD (4 * vW.toNat) 0#64).toNat +
                        2 ^ 64 * (ws'.getD (4 * vW.toNat + 1) 0#64).toNat) +
                        wmag.toNat * cmag.toNat : Nat) : Int) := congrArg Nat.cast hsum
                  simpa only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
                    show ((2 : Nat) : Int) = 2 from rfl] using h1'
                have heq' : wneg = cneg := heqSign
                have hprod_eq : signedMag wmag.toNat wneg * cW.toInt =
                    (wmag.toNat : Int) * (cmag.toNat : Int) := by
                  rw [← hcRaw, ← heq']
                  rcases hwneg with rfl | rfl <;> simp [signedMag, Int.neg_mul_neg]
                have hgd := getD_splice2 ws' (4 * vW.toNat) lo' hi' (by omega)
                unfold accVal128
                dsimp only [ws1]
                by_cases huv : u = vW.toNat
                · subst huv
                  simp only [↓reduceIte, hgd,
                    show 4 * vW.toNat + 1 ≠ 4 * vW.toNat by omega,
                    show 4 * vW.toNat + 2 ≠ 4 * vW.toNat by omega,
                    show 4 * vW.toNat + 2 ≠ 4 * vW.toNat + 1 by omega,
                    show 4 * vW.toNat + 3 ≠ 4 * vW.toNat by omega,
                    show 4 * vW.toNat + 3 ≠ 4 * vW.toNat + 1 by omega]
                  rw [hprod_eq]; omega
                · simp only [show vW.toNat ≠ u by omega, ↓reduceIte, Int.add_zero, hgd,
                    show 4 * u ≠ 4 * vW.toNat by omega,
                    show 4 * u ≠ 4 * vW.toNat + 1 by omega,
                    show 4 * u + 1 ≠ 4 * vW.toNat by omega,
                    show 4 * u + 1 ≠ 4 * vW.toNat + 1 by omega,
                    show 4 * u + 2 ≠ 4 * vW.toNat by omega,
                    show 4 * u + 2 ≠ 4 * vW.toNat + 1 by omega,
                    show 4 * u + 3 ≠ 4 * vW.toNat by omega,
                    show 4 * u + 3 ≠ 4 * vW.toNat + 1 by omega]
            · -- Negative accumulator `work + 4 * vW + 2`
              have hslice := array64_slice workPtr ws' (4 * vW.toNat + 2) 2 (by omega) (by omega)
              rw [take2_drop_eq ws' (4 * vW.toNat + 2) (by omega)] at hslice
              have hptr : workPtr + 4 * vW * 8 + 2 * 8 =
                  workPtr + BitVec.ofNat 64 (8 * (4 * vW.toNat + 2)) := by bv_omega
              have hml_sl : (array64 (workPtr + 4 * vW * 8 + 2 * 8)
                  [ws'.getD (4 * vW.toNat + 2) 0#64, ws'.getD (4 * vW.toNat + 3) 0#64] ⋆
                  (array64 termsPtr ts ⋆ array64 workPtr (ws'.take (4 * vW.toNat + 2)) ⋆
                   array64 (workPtr + BitVec.ofNat 64 (8 * (4 * vW.toNat + 4)))
                     (ws'.drop (4 * vW.toNat + 4)) ⋆ R)) ml := by
                rw [hptr]; rw [hslice] at hml; framecalc
              refine ⟨fun r m1 => ∃ lo' hi',
                  (array64 (workPtr + 4 * vW * 8 + 2 * 8) [lo', hi'] ⋆
                    (array64 termsPtr ts ⋆ array64 workPtr (ws'.take (4 * vW.toNat + 2)) ⋆
                     array64 (workPtr + BitVec.ofNat 64 (8 * (4 * vW.toNat + 4)))
                       (ws'.drop (4 * vW.toNat + 4)) ⋆ R)) m1 ∧
                  (r.1 = 1#64 → lo'.toNat + 2 ^ 64 * hi'.toNat =
                    ((ws'.getD (4 * vW.toNat + 2) 0#64).toNat +
                      2 ^ 64 * (ws'.getD (4 * vW.toNat + 3) 0#64).toNat) +
                    (plo.toNat + 2 ^ 64 * phi.toNat)),
                X, ?_, ?_, fun _ _ _ _ h => h⟩
              · exact hAddPair _ ml _ X ⟨_, _, _, hml_sl, fun rc lo' hi' m1 hm1 hrc =>
                  ⟨lo', hi', hm1, hrc⟩⟩
              · rintro ⟨st, ⟨⟩⟩ m1 ⟨lo', hi', hm1_sl, hst⟩
                dsimp only [Blocks.get_here]; wp_unfold
                let ws1 := ws'.take (4 * vW.toNat + 2) ++ [lo', hi'] ++
                  ws'.drop (4 * vW.toNat + 4)
                have hws1_len : ws1.length = ws.length := by
                  simp [ws1, List.length_take_of_le (show 4 * vW.toNat + 2 ≤ ws'.length by omega)]
                  omega
                have hm1 : (array64 termsPtr ts ⋆ array64 workPtr ws1 ⋆ R) m1 := by
                  have ha := array64_unslice workPtr (ws'.take (4 * vW.toNat + 2)) [lo', hi']
                    (ws'.drop (4 * vW.toNat + 4)) (by simp [List.length_take_of_le
                      (show 4 * vW.toNat + 2 ≤ ws'.length by omega)]; omega)
                  have htkl : (ws'.take (4 * vW.toNat + 2)).length = 4 * vW.toNat + 2 :=
                    List.length_take_of_le (by omega)
                  rw [htkl, show ([lo', hi'] : List (BitVec 64)).length = 2 from rfl,
                    ← hptr] at ha
                  have hgrp : (array64 termsPtr ts ⋆
                      (array64 workPtr (ws'.take (4 * vW.toNat + 2)) ⋆
                       array64 (workPtr + 4 * vW * 8 + 2 * 8) [lo', hi'] ⋆
                       array64 (workPtr + BitVec.ofNat 64 (8 * (4 * vW.toNat + 4)))
                         (ws'.drop (4 * vW.toNat + 4))) ⋆ R) m1 := by framecalc
                  rw [ha] at hgrp; exact hgrp
                refine hJst (st, ()) m1 ⟨ws1, hws1_len, hm1, fun h1 u hu => ?_⟩
                have hsum := hst h1
                rw [hmul] at hsum
                have hsumI : (lo'.toNat : Int) + 2 ^ 64 * (hi'.toNat : Int) =
                    ((ws'.getD (4 * vW.toNat + 2) 0#64).toNat : Int) +
                    2 ^ 64 * ((ws'.getD (4 * vW.toNat + 3) 0#64).toNat : Int) +
                    (wmag.toNat : Int) * (cmag.toNat : Int) := by
                  have h1' : ((lo'.toNat + 2 ^ 64 * hi'.toNat : Nat) : Int) =
                      ((((ws'.getD (4 * vW.toNat + 2) 0#64).toNat +
                        2 ^ 64 * (ws'.getD (4 * vW.toNat + 3) 0#64).toNat) +
                        wmag.toNat * cmag.toNat : Nat) : Int) := congrArg Nat.cast hsum
                  simpa only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
                    show ((2 : Nat) : Int) = 2 from rfl] using h1'
                have hne' : wneg ≠ cneg := hneSign
                have hprod_eq : signedMag wmag.toNat wneg * cW.toInt =
                    -((wmag.toNat : Int) * (cmag.toNat : Int)) := by
                  rw [← hcRaw]
                  rcases hwneg with rfl | rfl <;> rcases hcneg with hcn | hcn <;>
                    rw [hcn] at hne' ⊢
                  · exact absurd rfl hne'
                  · simp [signedMag, show (1#64 : BitVec 64) ≠ 0#64 by decide, Int.mul_neg]
                  · simp [signedMag, show (1#64 : BitVec 64) ≠ 0#64 by decide, Int.neg_mul]
                  · exact absurd rfl hne'
                have hgd := getD_splice2 ws' (4 * vW.toNat + 2) lo' hi' (by omega)
                unfold accVal128
                dsimp only [ws1]
                by_cases huv : u = vW.toNat
                · subst huv
                  simp only [↓reduceIte, hgd,
                    show 4 * vW.toNat ≠ 4 * vW.toNat + 2 by omega,
                    show 4 * vW.toNat ≠ 4 * vW.toNat + 2 + 1 by omega,
                    show 4 * vW.toNat + 1 ≠ 4 * vW.toNat + 2 by omega,
                    show 4 * vW.toNat + 1 ≠ 4 * vW.toNat + 2 + 1 by omega,
                    show 4 * vW.toNat + 3 = 4 * vW.toNat + 2 + 1 by omega,
                    show 4 * vW.toNat + 2 + 1 ≠ 4 * vW.toNat + 2 by omega]
                  rw [hprod_eq, show 4 * vW.toNat + 2 + 1 = 4 * vW.toNat + 3 by omega]
                  omega
                · simp only [show vW.toNat ≠ u by omega, ↓reduceIte, Int.add_zero, hgd,
                    show 4 * u ≠ 4 * vW.toNat + 2 by omega,
                    show 4 * u ≠ 4 * vW.toNat + 2 + 1 by omega,
                    show 4 * u + 1 ≠ 4 * vW.toNat + 2 by omega,
                    show 4 * u + 1 ≠ 4 * vW.toNat + 2 + 1 by omega,
                    show 4 * u + 2 ≠ 4 * vW.toNat + 2 by omega,
                    show 4 * u + 2 ≠ 4 * vW.toNat + 2 + 1 by omega,
                    show 4 * u + 3 ≠ 4 * vW.toNat + 2 by omega,
                    show 4 * u + 3 ≠ 4 * vW.toNat + 2 + 1 by omega]
        · intro Jcm hJcm
          wp_unfold
          refine ⟨fun hne => hJcm (0 - cW, ()) ml ⟨rfl, ?_⟩,
            fun heq => hJcm (cW, ()) ml ⟨rfl, ?_⟩⟩
          · change 0 - cW = if cneg ≠ 0#64 then 0#64 - cW else cW
            have hne' : cneg ≠ 0#64 := hne
            simp only [hne', ne_eq, not_false_eq_true, ↓reduceIte]; rfl
          · change cW = if cneg ≠ 0#64 then 0#64 - cW else cW
            have heq' : cneg = 0#64 := heq
            simp only [heq', ne_eq, not_true_eq_false, ↓reduceIte]
    · have ht_ge : nt.toNat ≤ t.toNat := by simp [BitVec.ult] at hge; omega
      have htake : terms.take t.toNat = terms := by
        rw [show t.toNat = nt.toNat by omega, ← htmLen, List.take_length]
      rw [htake] at hvars hacc
      exact hQ 1#64 ws' ml hwl hml fun _ => ⟨hvars, hacc⟩

/-- `lfk_accum_i128` satisfies `lfkAccumI128Spec`. -/
public theorem lfk_accum_i128_wp (Γ : Env)
    (hZero : Γ.Has "bn_zero" bnZeroSpec)
    (hHyp : Γ.Has "lfk_accum_hyp_i128" lfkAccumHypI128Spec)
    (hEq : Γ.Has "lfk_check_eq_i128" lfkCheckEqI128Spec) :
    ∀ xs m Q X, lfkAccumI128Spec xs m Q X → Func.wp Γ lfk_accum_i128_body xs m Q X := by
  rintro ⟨probPtr, plenW, certPtr, clenW, workPtr, wlenW, ⟨⟩⟩ mem Q X
    ⟨pws, cws, wws, R, hm, hpl, hcl, hwl, hp2, hc2, hpfit, hcfit, hwfit, hnv_pos, hnv_le, hnh_le,
     hcl_eq, hQ⟩
  unfold Func.wp lfk_accum_i128_body
  wp_unfold
  have hm_prob : (array64 probPtr pws ⋆ (array64 certPtr cws ⋆ array64 workPtr wws ⋆ R)) mem := by
    framecalc
  have hld0 : loadVal mem i64 (probPtr + 0 * 8) = some (pws[0]'(by omega)) := by
    have ha : probPtr + 0 * 8 = probPtr + BitVec.ofNat 64 (8 * 0) := by bv_omega
    rw [ha]; exact loadVal_array64 (by omega) hm_prob
  have hld1 : loadVal mem i64 (probPtr + 1 * 8) = some (pws[1]'(by omega)) := by
    have ha : probPtr + 1 * 8 = probPtr + BitVec.ofNat 64 (8 * 1) := by bv_omega
    rw [ha]; exact loadVal_array64 (by omega) hm_prob
  let nVarsBv := (pws[0]'(by omega)) >>> (32 : BitVec 64)
  let nHypsBv := (pws[1]'(by omega)) &&& 4294967295#64
  have hnv_nat : nVarsBv.toNat = (pws.getD 0 0#64).toNat / 2 ^ 32 := by
    simp [nVarsBv, lfk_getElem_getD0, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hnh_nat : nHypsBv.toNat = (pws.getD 1 0#64).toNat % 2 ^ 32 := by
    simp only [nHypsBv, lfk_getElem_getD0, BitVec.toNat_and,
      show (4294967295#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod _ 32
  refine ⟨pws[0]'(by omega), hld0, pws[1]'(by omega), hld1,
    fun _ => hQ 0#64 wws mem rfl hm (fun h => absurd h (by decide)), fun hw_ok => ?_⟩
  have h4nv : 4 * nVarsBv.toNat ≤ wws.length := by
    have h1 : ¬ wlenW.toNat < (4 * nVarsBv).toNat := by
      simpa [BitVec.ult, nVarsBv] using hw_ok
    have h4 : (4 * nVarsBv).toNat = 4 * nVarsBv.toNat := by
      rw [BitVec.toNat_mul, show (4 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  -- Call `bn_zero(workPtr, 4 * nVarsBv)`
  refine ⟨fun _ m0 => (array64 probPtr pws ⋆ array64 certPtr cws ⋆
      array64 workPtr (List.replicate (4 * nVarsBv).toNat 0#64 ++
        wws.drop (4 * nVarsBv).toNat) ⋆ R) m0,
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · have hm_z : (array64 workPtr wws ⋆ (array64 probPtr pws ⋆ array64 certPtr cws ⋆ R)) mem := by
      framecalc using hm
    have h4 : (4 * nVarsBv).toNat ≤ wws.length := by
      rw [BitVec.toNat_mul, show (4 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
      exact h4nv
    exact hZero _ mem _ X ⟨wws, _, h4, hm_z, fun m0 hm0 => by
      dsimp only [Arg.val, nVarsBv] at hm0 ⊢; framecalc using hm0⟩
  · rintro ⟨⟩ m0 hm0
    let wws0 := List.replicate (4 * nVarsBv).toNat 0#64 ++ wws.drop (4 * nVarsBv).toNat
    have h4eq : (4 * nVarsBv).toNat = 4 * nVarsBv.toNat := by
      rw [BitVec.toNat_mul, show (4 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hwws0_len : wws0.length = wws.length := by simp [wws0]; omega
    have hwws0_zero : ∀ v < nVarsBv.toNat, accVal128 wws0 v = 0 := by
      intro v hv
      have hg : ∀ k < 4, wws0.getD (4 * v + k) 0#64 = 0#64 := by
        intro k hk
        simp only [wws0, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (show 4 * v + k <
              (List.replicate (4 * nVarsBv).toNat 0#64).length by
            simp; omega),
          List.getElem?_replicate, show 4 * v + k < (4 * nVarsBv).toNat by omega, ↓reduceIte,
          Option.getD_some]
      unfold accVal128
      have hg0 : wws0.getD (4 * v) 0#64 = 0#64 := by simpa using hg 0 (by omega)
      rw [hg0, hg 1 (by omega), hg 2 (by omega), hg 3 (by omega)]; rfl
    wp_unfold
    -- Loop over hypotheses `h = 0 .. nHypsBv`
    refine wp_loop_inv (ts := [i64, i64, i64])
      (fun (h, pIdx, hasStrict, ()) ml =>
        ∃ (wws' : List (BitVec 64)) (hs : List LinHyp) (ws : List Int),
        wws'.length = wws.length ∧ h.toNat ≤ nHypsBv.toNat ∧ pIdx.toNat ≤ pws.length ∧
        (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws' ⋆ R) ml ∧
        decodeHyps pws h.toNat 2 = some (hs, pIdx.toNat) ∧
        hs.length = h.toNat ∧ ws.length = h.toNat ∧
        (∀ hyp ∈ hs, ∀ t ∈ hyp.terms, t.var < nVarsBv.toNat) ∧
        (∀ i (hi : i < hs.length), (hs[i]'hi).kind ≠ .eq → 0 ≤ ws.getD i 0) ∧
        (hasStrict = 0#64 ∨ hasStrict = 1#64) ∧
        (hasStrict = 1#64 → ∃ i, ∃ (hi : i < hs.length), (hs[i]'hi).kind = .lt ∧ 0 < ws.getD i 0) ∧
        (∀ v < nVarsBv.toNat, accVal128 wws' v = weightedCoeff hs ws v))
      (fun (h, _, _, ()) _ => nHypsBv.toNat - h.toNat) (fun J hJ => ?_)
      (fun J (h, pIdx, hasStrict, ()) ml hi ih => ?_)
    · wp_unfold
      refine hJ (0#64, 2#64, 0#64, ()) m0 ⟨wws0, [], [], hwws0_len, Nat.zero_le _, hp2, hm0,
        rfl, rfl, rfl, fun _ hmem => by simp at hmem,
        fun _ hlt0 _ => absurd hlt0 (Nat.not_lt_zero _),
        Or.inl rfl, fun h1 => absurd h1 (by decide), fun v hv => hwws0_zero v hv⟩
    · rcases hi with ⟨wws', hs, ws, hwl', hhl, hpl', hml, hdec, hhsl, hwsl, hvars, hnn, hst01,
        hst1, hacc⟩
      dsimp only [Blocks.get_here]; wp_unfold
      refine ⟨fun hh_lt => ?_, fun hh_ge => ?_⟩
      · have hh_lt' : h.toNat < nHypsBv.toNat := by simpa [BitVec.ult, nHypsBv] using hh_lt
        refine ⟨fun _ => hQ 0#64 wws' ml hwl' hml (fun h => absurd h (by decide)), fun hp_ok => ?_⟩
        have hp_lt : pIdx.toNat < pws.length := by
          have : ¬ plenW.toNat ≤ pIdx.toNat := by simpa [BitVec.ule] using hp_ok
          omega
        have ha_hw : probPtr + pIdx * 8 = probPtr + BitVec.ofNat 64 (8 * pIdx.toNat) := by
          congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega
        let hw := pws[pIdx.toNat]'hp_lt
        have hml_p : (array64 probPtr pws ⋆
            (array64 certPtr cws ⋆ array64 workPtr wws' ⋆ R)) ml := by framecalc using hml
        have hld_hw : loadVal ml i64 (probPtr + pIdx * 8) = some hw := by
          rw [ha_hw]; exact loadVal_array64 hp_lt hml_p
        refine ⟨hw, hld_hw, fun _ => hQ 0#64 wws' ml hwl' hml (fun h => absurd h (by decide)),
          fun hkind_ok => ?_⟩
        let kindBv := hw &&& 255#64
        let ntBv := (hw >>> (8 : BitVec 64)) &&& 16777215#64
        have hkind_nat : kindBv.toNat = (pws.getD pIdx.toNat 0#64).toNat % 256 := by
          simp only [kindBv, hw, lfk_getElem_getD0, BitVec.toNat_and,
            show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 by decide]
          exact Nat.and_two_pow_sub_one_eq_mod _ 8
        have hnt_nat : ntBv.toNat = ((pws.getD pIdx.toNat 0#64).toNat / 256) % 2 ^ 24 := by
          have hsh : (hw >>> (8 : BitVec 64)).toNat = (pws.getD pIdx.toNat 0#64).toNat / 256 := by
            simp [hw, lfk_getElem_getD0, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          simp only [ntBv, BitVec.toNat_and, hsh,
            show (16777215#64 : BitVec 64).toNat = 2 ^ 24 - 1 by decide]
          exact Nat.and_two_pow_sub_one_eq_mod _ 24
        have hkind_le2 : kindBv.toNat ≤ 2 := by
          have : ¬ (2 : BitVec 64).toNat < kindBv.toNat := by
            simpa [BitVec.ult, kindBv] using hkind_ok
          have : (2 : BitVec 64).toNat = 2 := rfl; omega
        refine ⟨fun _ => hQ 0#64 wws' ml hwl' hml (fun h => absurd h (by decide)), fun hnt_ok => ?_⟩
        have hnt_lt24 : ntBv.toNat < 2 ^ 24 := by rw [hnt_nat]; exact Nat.mod_lt _ (by decide)
        have hpterms : (pIdx + 1).toNat = pIdx.toNat + 1 := by bv_omega
        have hnt_fit : pIdx.toNat + 1 + 2 * ntBv.toNat ≤ pws.length := by
          have h1 : ¬ (plenW - (pIdx + 1)).toNat < (2 * ntBv).toNat := by
            simpa [BitVec.ult, ntBv] using hnt_ok
          have hsub : (plenW - (pIdx + 1)).toNat = pws.length - (pIdx.toNat + 1) := by bv_omega
          have h2nt : (2 * ntBv).toNat = 2 * ntBv.toNat := by bv_omega
          omega
        have ha_w : certPtr + (2 + h) * 8 = certPtr + BitVec.ofNat 64 (8 * (2 + h.toNat)) := by
          congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_add]; omega
        let wraw := cws[2 + h.toNat]'(by omega)
        have hld_w : loadVal ml i64 (certPtr + (2 + h) * 8) = some wraw := by
          rw [ha_w]
          exact loadVal_array64 (by omega) (by
            have h' :
                (array64 certPtr cws ⋆ (array64 probPtr pws ⋆ array64 workPtr wws' ⋆ R)) ml := by
              framecalc using hml
            exact h')
        refine ⟨wraw, hld_w, ?_⟩
        let wneg := wraw >>> (63 : BitVec 64)
        have hwneg : wneg = 0#64 ∨ wneg = 1#64 := bv_shr63_eq wraw
        -- Join for `wmag = (wneg != 0) ? (0 - wraw) : wraw`
        refine wp_join_group (ts := [i64]) (fun wm m' => m' = ml ∧
            wm.1 = (if wneg ≠ 0#64 then 0#64 - wraw else wraw)) ?_ ?_
        · rintro _ ⟨wmag, ⟨⟩⟩ m_wm ⟨hm_wm, hwmag⟩
          subst m_wm
          dsimp only [Blocks.get_here] at hwmag ⊢
          have hwVal : signedMag wmag.toNat wneg = wraw.toInt := by
            rw [hwmag]; exact signedMag_of_raw wraw
          -- Join for `if (kind != 2 && wneg != 0) return 0;`
          refine wp_join_group (ts := []) (fun _ m' => m' = ml ∧
              (kindBv ≠ 2#64 → wneg = 0#64)) ?_ ?_
          · rintro _ ⟨⟩ m_nn ⟨hm_nn, hnn_cur⟩
            subst m_nn
            dsimp only [Blocks.get_here]
            -- Join for `if (kind == 1 && wmag != 0) has_strict = 1`
            refine wp_join_group (ts := [i64]) (fun hs' m' => m' = ml ∧
                (hs'.1 = 0#64 ∨ hs'.1 = 1#64) ∧
                (hs'.1 = 1#64 → hasStrict = 1#64 ∨ (kindBv = 1#64 ∧ wmag ≠ 0#64))) ?_ ?_
            · rintro _ ⟨hasStrict', ⟨⟩⟩ m_hs ⟨hm_hs, hst'01, hst'1⟩
              subst m_hs
              dsimp only [Blocks.get_here] at hst'01 hst'1 ⊢; wp_unfold
              -- Slice `prob` at `[pIdx + 1 .. pIdx + 1 + 2 * ntBv)` for `lfk_accum_hyp_i128`
              have hpsl := array64_slice probPtr pws (pIdx.toNat + 1) (2 * ntBv.toNat)
                (by omega) (by omega)
              have hptr_t : probPtr + (pIdx + 1) * 8 =
                  probPtr + BitVec.ofNat 64 (8 * (pIdx.toNat + 1)) := by
                congr 1; apply BitVec.eq_of_toNat_eq
                simp [BitVec.toNat_mul, BitVec.toNat_add]; omega
              let termsSlice := (pws.drop (pIdx.toNat + 1)).take (2 * ntBv.toNat)
              have hts_len : termsSlice.length = 2 * ntBv.toNat := by
                simp [termsSlice, List.length_take_of_le
                  (show 2 * ntBv.toNat ≤ (pws.drop (pIdx.toNat + 1)).length by
                  rw [List.length_drop]; omega)]
              have hts_dec : decodeTerms termsSlice 0 ntBv.toNat =
                  decodeTerms pws (pIdx.toNat + 1) ntBv.toNat := by
                dsimp only [termsSlice]
                rw [decodeTerms_take _ _ 0 ntBv.toNat (by omega), decodeTerms_drop]
              have hm_call : (array64 (probPtr + (pIdx + 1) * 8) termsSlice ⋆
                  array64 workPtr wws' ⋆
                  (array64 probPtr (pws.take (pIdx.toNat + 1)) ⋆
                   array64 (probPtr + BitVec.ofNat 64 (8 * (pIdx.toNat + 1 + 2 * ntBv.toNat)))
                     (pws.drop (pIdx.toNat + 1 + 2 * ntBv.toNat)) ⋆
                   array64 certPtr cws ⋆ R)) ml := by
                rw [hptr_t]; rw [hpsl] at hml; framecalc using hml
              refine ⟨fun r m1 => ∃ wws1 : List (BitVec 64),
                  wws1.length = wws.length ∧
                  (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws1 ⋆ R) m1 ∧
                  (r.1 = 1#64 →
                    (∀ t ∈ decodeTerms pws (pIdx.toNat + 1) ntBv.toNat, t.var < nVarsBv.toNat) ∧
                    (∀ v < nVarsBv.toNat,
                      accVal128 wws1 v = accVal128 wws' v +
                        wraw.toInt * termsCoeff (decodeTerms pws (pIdx.toNat + 1) ntBv.toNat) v)),
                X, ?_, ?_, fun _ _ _ _ h => h⟩
              · exact hHyp _ ml _ X ⟨termsSlice, wws', _, hm_call,
                  by change termsSlice.length = 2 * ntBv.toNat; exact hts_len,
                  by change 4 * nVarsBv.toNat ≤ wws'.length; omega, by omega, by omega,
                  by change nVarsBv.toNat < 2 ^ 32; omega, hwneg,
                  fun st wws1 m1 hwl1 hm1_sl hst => by
                    change (array64 (probPtr + (pIdx + 1) * 8) termsSlice ⋆
                      array64 workPtr wws1 ⋆ _) m1 at hm1_sl
                    change st = 1#64 →
                      (∀ t ∈ decodeTerms termsSlice 0 ntBv.toNat, t.var < nVarsBv.toNat) ∧
                      (∀ v < nVarsBv.toNat, accVal128 wws1 v = accVal128 wws' v +
                        signedMag wmag.toNat wneg *
                          termsCoeff (decodeTerms termsSlice 0 ntBv.toNat) v) at hst
                    have hm1 : (array64 probPtr pws ⋆ array64 certPtr cws ⋆
                        array64 workPtr wws1 ⋆ R) m1 := by
                      have hgrp : ((array64 probPtr (pws.take (pIdx.toNat + 1)) ⋆
                          array64 (probPtr + BitVec.ofNat 64 (8 * (pIdx.toNat + 1))) termsSlice ⋆
                          array64
                            (probPtr + BitVec.ofNat 64 (8 * (pIdx.toNat + 1 + 2 * ntBv.toNat)))
                            (pws.drop (pIdx.toNat + 1 + 2 * ntBv.toNat))) ⋆
                          (array64 certPtr cws ⋆ array64 workPtr wws1 ⋆ R)) m1 := by
                        rw [← hptr_t]; framecalc using hm1_sl
                      rw [← hpsl] at hgrp; framecalc using hgrp
                    exact ⟨wws1, hwl1.trans hwl', hm1, fun h1 => by
                      obtain ⟨hv1, ha1⟩ := hst h1
                      rw [hts_dec] at hv1 ha1
                      rw [hwVal] at ha1
                      exact ⟨hv1, ha1⟩⟩⟩
              · rintro ⟨st, ⟨⟩⟩ m1 ⟨wws1, hwl1, hm1, hst⟩
                dsimp only [Blocks.get_here]; wp_unfold
                refine ⟨fun hne => hQ st wws1 m1 hwl1 hm1 (fun h1 => absurd h1 hne),
                  fun heq => ?_⟩
                obtain ⟨hv_cur, ha_cur⟩ := hst heq
                obtain ⟨k, hk_dec, hkle, hklt, hkeq⟩ :=
                  decodeKind_of_le2 ((pws.getD pIdx.toNat 0#64).toNat % 256) (by omega)
                have hdec' := decodeHyps_append_one pws h.toNat 2 hs pIdx.toNat hdec hp_lt hk_dec
                  (by rw [← hnt_nat]; exact hnt_fit)
                dsimp only at hdec'
                rw [← hnt_nat] at hdec'
                let newHyp : LinHyp := ⟨k, decodeTerms pws (pIdx.toNat + 1) ntBv.toNat⟩
                have hh1 : (h + 1).toNat = h.toNat + 1 := by bv_omega
                have hp_next : (pIdx + 1 + 2 * ntBv).toNat = pIdx.toNat + 1 + 2 * ntBv.toNat := by
                  bv_omega
                refine ih (h + 1, pIdx + 1 + 2 * ntBv, hasStrict', ()) m1
                  (by dsimp only; omega)
                  ⟨wws1, hs ++ [newHyp], ws ++ [wraw.toInt], hwl1,
                    by rw [hh1]; omega, by rw [hp_next]; omega, hm1,
                    by rw [hh1, hp_next]; exact hdec', by rw [hh1]; simp [hhsl],
                    by rw [hh1]; simp [hwsl], ?_, ?_, hst'01, ?_, ?_⟩
                · intro hyp hmem
                  rcases List.mem_append.mp hmem with h1 | h2
                  · exact hvars hyp h1
                  · simp only [List.mem_singleton] at h2; subst h2; exact hv_cur
                · intro i hi hne_eq
                  have hlen_app : (hs ++ [newHyp]).length = hs.length + 1 := by simp
                  by_cases hi_lt : i < hs.length
                  · have hge : (hs ++ [newHyp])[i]'hi = hs[i]'hi_lt :=
                      List.getElem_append_left hi_lt
                    rw [hge] at hne_eq
                    have hgd : (ws ++ [wraw.toInt]).getD i 0 = ws.getD i 0 := by
                      simp [List.getD_eq_getElem?_getD,
                        List.getElem?_append_left (show i < ws.length by omega)]
                    rw [hgd]; exact hnn i hi_lt hne_eq
                  · have hi_eq : i = hs.length := by omega
                    subst hi_eq
                    have hge : (hs ++ [newHyp])[hs.length]'hi = newHyp := by simp
                    rw [hge] at hne_eq
                    have hgd : (ws ++ [wraw.toInt]).getD hs.length 0 = wraw.toInt := by
                      simp [List.getD_eq_getElem?_getD, ← hwsl, hhsl]
                    rw [hgd]
                    have hkb_ne2 : kindBv ≠ 2#64 := by
                      intro h2; apply hne_eq; apply hkeq.mpr
                      rw [← hkind_nat, h2]; rfl
                    have hwn0 := hnn_cur hkb_ne2
                    rw [← hwVal, hwn0]; simp [signedMag]
                · intro hs1
                  rcases hst'1 hs1 with hprev | ⟨hk1, hwm_nz⟩
                  · obtain ⟨i, hi, hk_lt, hw_pos⟩ := hst1 hprev
                    refine ⟨i, by simp; omega, ?_, ?_⟩
                    · rw [List.getElem_append_left hi]; exact hk_lt
                    · simp [List.getD_eq_getElem?_getD,
                        List.getElem?_append_left (show i < ws.length by omega)]
                      exact hw_pos
                  · refine ⟨hs.length, by simp, ?_, ?_⟩
                    · simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
                        List.getElem_cons_zero]
                      exact hklt.mpr (by rw [← hkind_nat, hk1]; rfl)
                    · simp only [List.getD_eq_getElem?_getD, ← hwsl, hhsl,
                        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                        List.getElem?_cons_zero, Option.getD_some]
                      have hwn0 : wneg = 0#64 := hnn_cur (by rw [hk1]; decide)
                      rw [← hwVal, hwn0]
                      have hpos : 0 < wmag.toNat :=
                        Nat.pos_of_ne_zero (fun hz => hwm_nz (BitVec.eq_of_toNat_eq hz))
                      simp [signedMag]; omega
                · intro v hv
                  rw [ha_cur v hv, hacc v hv, weightedCoeff_append hs [newHyp] ws [wraw.toInt]
                    (by omega) v]
                  simp [weightedCoeff, newHyp]
            · intro Jst' hJst'
              wp_unfold
              exact ⟨fun hk1 => ⟨fun hwm =>
                  hJst' (1#64, ()) ml ⟨rfl, Or.inr rfl, fun _ => Or.inr ⟨hk1, hwm⟩⟩,
                  fun _ => hJst' (hasStrict, ()) ml ⟨rfl, hst01, fun h1 => Or.inl h1⟩⟩,
                fun _ => hJst' (hasStrict, ()) ml ⟨rfl, hst01, fun h1 => Or.inl h1⟩⟩
          · intro Jbad hJbad
            wp_unfold
            exact ⟨fun hne2 => ⟨fun _ => hQ 0#64 wws' ml hwl' hml (fun h => absurd h (by decide)),
                fun hw0 => hJbad () ml ⟨rfl, fun _ => hw0⟩⟩,
              fun heq2 => hJbad () ml ⟨rfl, fun hne => absurd heq2 hne⟩⟩
        · intro Jwm hJwm
          wp_unfold
          refine ⟨fun hne => hJwm (0 - wraw, ()) ml ⟨rfl, ?_⟩,
            fun heq => hJwm (wraw, ()) ml ⟨rfl, ?_⟩⟩
          · change 0 - wraw = if wneg ≠ 0#64 then 0#64 - wraw else wraw
            have hne' : wneg ≠ 0#64 := hne
            simp only [hne', ne_eq, not_false_eq_true, ↓reduceIte]; rfl
          · change wraw = if wneg ≠ 0#64 then 0#64 - wraw else wraw
            have heq' : wneg = 0#64 := heq
            simp only [heq', ne_eq, not_true_eq_false, ↓reduceIte]
      · have hh_eq : h.toNat = nHypsBv.toNat := by
          have : ¬ h.toNat < nHypsBv.toNat := by simpa [BitVec.ult, nHypsBv] using hh_ge
          omega
        refine ⟨fun _ => hQ 0#64 wws' ml hwl' hml (fun h => absurd h (by decide)), fun _ => ?_⟩
        refine ⟨fun _ => hQ 0#64 wws' ml hwl' hml (fun h => absurd h (by decide)), fun hst_nz => ?_⟩
        have hst_eq1 : hasStrict = 1#64 := by
          rcases hst01 with rfl | rfl
          · exact absurd rfl hst_nz
          · rfl
        -- Call `lfk_check_eq_i128(workPtr, nVarsBv)`
        have hm_eq : (array64 workPtr wws' ⋆
            (array64 probPtr pws ⋆ array64 certPtr cws ⋆ R)) ml := by framecalc using hml
        refine ⟨fun r m' => m' = ml ∧ (r.1 = 1#64 → ∀ v < nVarsBv.toNat, accVal128 wws' v = 0),
          X, ?_, ?_, fun _ _ _ _ h => h⟩
        · exact hEq _ ml _ X ⟨wws', _, hm_eq, by change 4 * nVarsBv.toNat ≤ _; omega, by omega,
            by change nVarsBv.toNat < 2 ^ 32; omega, fun rc hrc => ⟨rfl, hrc⟩⟩
        · rintro ⟨rc, ⟨⟩⟩ m' ⟨rfl, hrc⟩
          wp_unfold
          refine hQ rc wws' m' hwl' hml fun h1 => ?_
          have hz := hrc h1
          refine ⟨nVarsBv.toNat, hs, ws, pIdx.toNat, hp2, ?_, by omega, hvars, hnn, hst1 hst_eq1,
            fun v hv => by rw [← hacc v hv]; exact hz v hv⟩
          rw [← hnh_nat, ← hh_eq]; exact hdec

end LeanQbe.T.Examples.GrindCheckers.Linarith
