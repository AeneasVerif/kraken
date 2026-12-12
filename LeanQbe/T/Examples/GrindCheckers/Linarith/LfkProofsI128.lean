/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Linarith.LfkProgram
import LeanQbe.T.Examples.GrindCheckers.Linarith.LfkProofsCommon
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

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
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.Linarith

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf

/-! ## 1. Fast-Path `i64`/`i128` Arithmetic & Splice Helpers -/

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
    have hlt1 : alo.toNat + plo.toNat < 2 ^ 64 :=
      Nat.lt_of_not_ge (decide_eq_false_iff_not.mp hc1)
    simp only [Bool.toNat_false, Nat.add_zero, decide_eq_false_iff_not] at hc2
    have hlt2 : ahi.toNat + phi.toNat < 2 ^ 64 := Nat.lt_of_not_ge hc2
    have hhi : (ahi + phi + BitVec.ofNat 64 false.toNat).toNat = ahi.toNat + phi.toNat := by
      rw [h0, BitVec.add_zero, BitVec.toNat_add, Nat.mod_eq_of_lt hlt2]
    rw [hhi, h1, Nat.mod_eq_of_lt hlt1, Nat.mul_add]
    exact Nat.add_add_add_comm alo.toNat plo.toNat (2 ^ 64 * ahi.toNat) (2 ^ 64 * phi.toNat)
  · rw [hc1] at hc2
    have hge1 : 2 ^ 64 ≤ alo.toNat + plo.toNat := decide_eq_true_iff.mp hc1
    have hsum1 : alo.toNat + plo.toNat < 2 * 2 ^ 64 := by
      simpa only [Nat.two_mul] using Nat.add_lt_add halo hplo
    simp only [Bool.toNat_true, decide_eq_false_iff_not] at hc2
    have hlt2 : ahi.toNat + phi.toNat + 1 < 2 ^ 64 := Nat.lt_of_not_ge hc2
    have hlt2a : ahi.toNat + phi.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_of_lt hlt2)
    have hhi : (ahi + phi + BitVec.ofNat 64 true.toNat).toNat = ahi.toNat + phi.toNat + 1 := by
      rw [show BitVec.ofNat 64 true.toNat = 1#64 from rfl, BitVec.toNat_add, BitVec.toNat_add,
        show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hlt2a, Nat.mod_eq_of_lt hlt2]
    have hlo' : (alo + plo).toNat = alo.toNat + plo.toNat - 2 ^ 64 := by
      rw [h1, Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt (Nat.sub_lt_left_of_lt_add hge1 hsum1)]
    rw [hhi, hlo', Nat.mul_add, Nat.mul_one, ← Nat.add_assoc,
      Nat.add_right_comm (alo.toNat + plo.toNat - 2 ^ 64), Nat.sub_add_cancel hge1, Nat.mul_add]
    exact Nat.add_add_add_comm alo.toNat plo.toNat (2 ^ 64 * ahi.toNat) (2 ^ 64 * phi.toNat)

private theorem take2_drop_eq (ws : List (BitVec 64)) (k : Nat) (hk : k + 2 ≤ ws.length) :
    (ws.drop k).take 2 = [ws.getD k 0#64, ws.getD (k + 1) 0#64] := by
  have h1 : k + 1 < ws.length := hk
  have h0 : k < ws.length :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hk
  have hd0 : ws.drop k = ws[k] :: ws.drop (k + 1) := List.drop_eq_getElem_cons h0
  have hd1 : ws.drop (k + 1) = ws[k + 1] :: ws.drop (k + 2) := List.drop_eq_getElem_cons h1
  rw [hd0, List.take_succ_cons, hd1, List.take_succ_cons, List.take_zero]
  simp only [List.getD_eq_getElem?_getD, h0, h1, List.getElem?_eq_getElem, Option.getD_some]

private theorem getD_splice2 (ws : List (BitVec 64)) (k : Nat) (lo' hi' : BitVec 64)
    (hk : k + 2 ≤ ws.length) (i : Nat) :
    (ws.take k ++ [lo', hi'] ++ ws.drop (k + 2)).getD i 0#64 =
      if i = k then lo' else if i = k + 1 then hi' else ws.getD i 0#64 := by
  have htk : (ws.take k).length = k :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right k 2) hk)
  simp only [List.getD_eq_getElem?_getD, List.append_assoc]
  by_cases hi0 : i < k
  · rw [List.getElem?_append_left (by rw [htk]; exact hi0), List.getElem?_take_of_lt hi0]
    simp only [Nat.ne_of_lt hi0, Nat.ne_of_lt (Nat.lt_succ_of_lt hi0), ↓reduceIte]
  · have hle : k ≤ i := Nat.le_of_not_gt hi0
    rw [List.getElem?_append_right (by rw [htk]; exact hle), htk]
    by_cases heq0 : i = k
    · subst heq0
      simp only [Nat.sub_self, List.cons_append, List.getElem?_cons_zero,
        Option.getD_some, ↓reduceIte]
    · by_cases heq1 : i = k + 1
      · subst heq1
        simp only [Nat.add_sub_cancel_left, List.cons_append, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.getD_some, heq0, ↓reduceIte]
      · have hgt : k + 1 < i := Nat.lt_of_le_of_ne (Nat.lt_of_le_of_ne hle (Ne.symm heq0))
          (Ne.symm heq1)
        have h2le : 2 ≤ i - k := Nat.le_sub_of_add_le (Nat.add_comm k 2 ▸ hgt)
        rw [List.getElem?_append_right
          (by simp only [List.length_cons, List.length_nil]; exact h2le)]
        simp only [List.length_cons, List.length_nil, List.getElem?_drop, heq0, heq1, ↓reduceIte]
        rw [Nat.add_assoc, Nat.add_sub_cancel' h2le, Nat.add_sub_cancel' hle]

/-! ## 2. WP Proofs for Fast-Path `i64`/`i128` Functions -/

private theorem mul4_ne_add {k v : Nat} (hk : 0 < k) : 4 * v ≠ 4 * v + k :=
  Nat.ne_of_lt (Nat.lt_add_of_pos_right hk)

private theorem mul4_add_ne_left {a b v : Nat} (hab : a ≠ b) : 4 * v + a ≠ 4 * v + b :=
  fun h => hab (Nat.add_left_cancel h)

private theorem mod4_ne_of_ne {u v a b : Nat} (ha : a < 4) (hb : b < 4) (huv : u ≠ v) :
    4 * u + a ≠ 4 * v + b := by
  intro heq
  have hq : (4 * u + a) / 4 = (4 * v + b) / 4 := congrArg (· / 4) heq
  rw [Nat.mul_add_div (by decide : 0 < 4), Nat.mul_add_div (by decide : 0 < 4),
    Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, Nat.add_zero, Nat.add_zero] at hq
  exact huv hq

private theorem mod4_ne0 {u v a : Nat} (ha : a < 4) (huv : u ≠ v) : 4 * u + a ≠ 4 * v :=
  Nat.add_zero (4 * v) ▸ mod4_ne_of_ne ha (by decide : 0 < 4) huv

private theorem mod4_0ne {u v b : Nat} (hb : b < 4) (huv : u ≠ v) : 4 * u ≠ 4 * v + b :=
  Nat.add_zero (4 * u) ▸ mod4_ne_of_ne (by decide : 0 < 4) hb huv

private theorem mod4_00 {u v : Nat} (huv : u ≠ v) : 4 * u ≠ 4 * v :=
  Nat.add_zero (4 * u) ▸ Nat.add_zero (4 * v) ▸ mod4_ne_of_ne (by decide : 0 < 4) (by decide) huv

private theorem accVal128_splice_side (ws : List (BitVec 64)) (v u : Nat)
    (lo' hi' : BitVec 64) (isPos : Bool) (delta : Int)
    (hb : 4 * v + (if isPos then 0 else 2) + 2 ≤ ws.length)
    (hsum : (lo'.toNat : Int) + 2 ^ 64 * (hi'.toNat : Int) =
      ((ws.getD (4 * v + (if isPos then 0 else 2)) 0#64).toNat : Int) +
        2 ^ 64 * ((ws.getD (4 * v + (if isPos then 0 else 2) + 1) 0#64).toNat : Int) + delta) :
    let off := if isPos then 0 else 2
    accVal128 (ws.take (4 * v + off) ++ [lo', hi'] ++ ws.drop (4 * v + off + 2)) u =
      accVal128 ws u + if v = u then (if isPos then delta else -delta) else 0 := by
  intro off
  dsimp only [off]
  cases isPos
  · simp only [Bool.false_eq_true, ↓reduceIte] at hb hsum ⊢
    have hgd := getD_splice2 ws (4 * v + 2) lo' hi' hb
    unfold accVal128
    by_cases huv : v = u
    · subst huv
      rw [hgd (4 * v), hgd (4 * v + 1), hgd (4 * v + 2), hgd (4 * v + 3)]
      simp only [↓reduceIte, mul4_ne_add (by decide : 0 < 2), mul4_ne_add (by decide : 0 < 3),
        mul4_add_ne_left (by decide : 1 ≠ 2), mul4_add_ne_left (by decide : 1 ≠ 3),
        mul4_add_ne_left (by decide : 3 ≠ 2),
        show 4 * v + 2 + 1 = 4 * v + 3 from Nat.add_assoc _ _ _] at hsum ⊢
      rw [hsum]
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc]
    · have hne : u ≠ v := Ne.symm huv
      rw [hgd (4 * u), hgd (4 * u + 1), hgd (4 * u + 2), hgd (4 * u + 3)]
      simp only [huv, ↓reduceIte, Int.add_zero,
        mod4_0ne (by decide : 2 < 4) hne,
        Nat.add_assoc (4 * v) 2 1 ▸ mod4_0ne (by decide : 3 < 4) hne,
        mod4_ne_of_ne (by decide : 1 < 4) (by decide : 2 < 4) hne,
        Nat.add_assoc (4 * v) 2 1 ▸ mod4_ne_of_ne (by decide : 1 < 4) (by decide : 3 < 4) hne,
        mod4_ne_of_ne (by decide : 2 < 4) (by decide : 2 < 4) hne,
        Nat.add_assoc (4 * v) 2 1 ▸ mod4_ne_of_ne (by decide : 2 < 4) (by decide : 3 < 4) hne,
        mod4_ne_of_ne (by decide : 3 < 4) (by decide : 2 < 4) hne,
        Nat.add_assoc (4 * v) 2 1 ▸ mod4_ne_of_ne (by decide : 3 < 4) (by decide : 3 < 4) hne]
  · simp only [↓reduceIte] at hb hsum ⊢
    rw [Nat.add_zero] at hb hsum ⊢
    have hgd := getD_splice2 ws (4 * v) lo' hi' hb
    unfold accVal128
    by_cases huv : v = u
    · subst huv
      rw [hgd (4 * v), hgd (4 * v + 1), hgd (4 * v + 2), hgd (4 * v + 3)]
      simp only [↓reduceIte,
        mul4_ne_add (by decide : 0 < 1) |>.symm,
        mul4_ne_add (by decide : 0 < 2) |>.symm,
        mul4_ne_add (by decide : 0 < 3) |>.symm,
        mul4_add_ne_left (by decide : 2 ≠ 1),
        mul4_add_ne_left (by decide : 3 ≠ 1)] at hsum ⊢
      rw [hsum]
      simp only [Int.sub_eq_add_neg]
      exact Int.add_right_comm _ _ _
    · have hne : u ≠ v := Ne.symm huv
      rw [hgd (4 * u), hgd (4 * u + 1), hgd (4 * u + 2), hgd (4 * u + 3)]
      simp only [huv, ↓reduceIte, Int.add_zero,
        mod4_00 hne,
        mod4_0ne (by decide : 1 < 4) hne,
        mod4_ne0 (by decide : 1 < 4) hne,
        mod4_ne_of_ne (by decide : 1 < 4) (by decide : 1 < 4) hne,
        mod4_ne0 (by decide : 2 < 4) hne,
        mod4_ne_of_ne (by decide : 2 < 4) (by decide : 1 < 4) hne,
        mod4_ne0 (by decide : 3 < 4) hne,
        mod4_ne_of_ne (by decide : 3 < 4) (by decide : 1 < 4) hne]

private def lfkI128SidePost (pairPtr termsPtr workPtr : BitVec 64)
    (ts ws' : List (BitVec 64)) (R : Mem 64 → Prop) (v off : Nat)
    (plo phi : BitVec 64) : Post [i64] :=
  fun r m1 => ∃ lo' hi',
    (array64 pairPtr [lo', hi'] ⋆
      (array64 termsPtr ts ⋆ array64 workPtr (ws'.take (4 * v + off)) ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (4 * v + off + 2)))
         (ws'.drop (4 * v + off + 2)) ⋆ R)) m1 ∧
    (r.1 = 1#64 → lo'.toNat + 2 ^ 64 * hi'.toNat =
      ((ws'.getD (4 * v + off) 0#64).toNat +
        2 ^ 64 * (ws'.getD (4 * v + off + 1) 0#64).toNat) +
      (plo.toNat + 2 ^ 64 * phi.toNat))

private theorem lfk_i128_side_pre (termsPtr workPtr : BitVec 64) (ts ws' : List (BitVec 64))
    (R : Mem 64 → Prop) (ml : Mem 64) (v off : Nat)
    (hb : 4 * v + off + 2 ≤ ws'.length) (hfit : 8 * ws'.length ≤ 2 ^ 64)
    (hml : (array64 termsPtr ts ⋆ array64 workPtr ws' ⋆ R) ml) :
    (array64 (workPtr + BitVec.ofNat 64 (8 * (4 * v + off)))
        [ws'.getD (4 * v + off) 0#64, ws'.getD (4 * v + off + 1) 0#64] ⋆
      (array64 termsPtr ts ⋆ array64 workPtr (ws'.take (4 * v + off)) ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (4 * v + off + 2)))
         (ws'.drop (4 * v + off + 2)) ⋆ R)) ml := by
  have hslice := array64_slice workPtr ws' (4 * v + off) 2 hb hfit
  rw [take2_drop_eq ws' (4 * v + off) hb] at hslice
  rw [hslice] at hml
  exact sep_cast hml (by ac_rfl)

private theorem lfk_i128_side_post (termsPtr workPtr : BitVec 64) (ts ws ws' : List (BitVec 64))
    (R : Mem 64 → Prop) (m1 : Mem 64) (st lo' hi' wmag cmag cW : BitVec 64)
    (v nVars : Nat) (isPos : Bool) (plo phi : BitVec 64)
    (hwl : ws'.length = ws.length)
    (hb : 4 * v + (if isPos then 0 else 2) + 2 ≤ ws'.length)
    (hfit : 8 * ws.length ≤ 2 ^ 64)
    (hm1_sl : (array64 (workPtr + BitVec.ofNat 64 (8 * (4 * v + (if isPos then 0 else 2))))
        [lo', hi'] ⋆
      (array64 termsPtr ts ⋆
       array64 workPtr (ws'.take (4 * v + (if isPos then 0 else 2))) ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (4 * v + (if isPos then 0 else 2) + 2)))
         (ws'.drop (4 * v + (if isPos then 0 else 2) + 2)) ⋆ R)) m1)
    (hst : st = 1#64 → lo'.toNat + 2 ^ 64 * hi'.toNat =
      ((ws'.getD (4 * v + (if isPos then 0 else 2)) 0#64).toNat +
        2 ^ 64 * (ws'.getD (4 * v + (if isPos then 0 else 2) + 1) 0#64).toNat) +
      (plo.toNat + 2 ^ 64 * phi.toNat))
    (hmul : plo.toNat + 2 ^ 64 * phi.toNat = wmag.toNat * cmag.toNat)
    (wneg : BitVec 64)
    (hprod : signedMag wmag.toNat wneg * cW.toInt =
      if isPos then (wmag.toNat : Int) * (cmag.toNat : Int)
      else -((wmag.toNat : Int) * (cmag.toNat : Int))) :
    ∃ ws1 : List (BitVec 64), ws1.length = ws.length ∧
      (array64 termsPtr ts ⋆ array64 workPtr ws1 ⋆ R) m1 ∧
      (st = 1#64 → ∀ u < nVars, accVal128 ws1 u = accVal128 ws' u +
        (if v = u then signedMag wmag.toNat wneg * cW.toInt else 0)) := by
  let off := if isPos then 0 else 2
  let ws1 := ws'.take (4 * v + off) ++ [lo', hi'] ++ ws'.drop (4 * v + off + 2)
  have hle_take : 4 * v + off ≤ ws'.length := Nat.le_trans (Nat.le_add_right _ 2) hb
  have htkl : (ws'.take (4 * v + off)).length = 4 * v + off := List.length_take_of_le hle_take
  have hsum_len : (ws'.take (4 * v + off)).length + ([lo', hi'] : List (BitVec 64)).length +
      (ws'.drop (4 * v + off + 2)).length = ws.length := by
    rw [htkl, List.length_drop, show ([lo', hi'] : List (BitVec 64)).length = 2 from rfl,
      Nat.add_sub_cancel' hb, hwl]
  have hws1_len : ws1.length = ws.length := by
    simpa only [ws1, List.length_append] using hsum_len
  have ha := array64_unslice workPtr (ws'.take (4 * v + off)) [lo', hi']
    (ws'.drop (4 * v + off + 2)) (hsum_len ▸ hfit)
  rw [htkl, show ([lo', hi'] : List (BitVec 64)).length = 2 from rfl] at ha
  have hgrp : (array64 termsPtr ts ⋆ array64 workPtr ws1 ⋆ R) m1 := by
    dsimp only [ws1, off] at ha ⊢; rw [← ha]; exact sep_cast hm1_sl (by ac_rfl)
  refine ⟨ws1, hws1_len, hgrp, fun h1 u _ => ?_⟩
  have hsum := hst h1
  rw [hmul] at hsum
  have hsumI : (lo'.toNat : Int) + 2 ^ 64 * (hi'.toNat : Int) =
      ((ws'.getD (4 * v + off) 0#64).toNat : Int) +
      2 ^ 64 * ((ws'.getD (4 * v + off + 1) 0#64).toNat : Int) +
      (wmag.toNat : Int) * (cmag.toNat : Int) := by
    have h1' : ((lo'.toNat + 2 ^ 64 * hi'.toNat : Nat) : Int) =
        ((((ws'.getD (4 * v + off) 0#64).toNat +
          2 ^ 64 * (ws'.getD (4 * v + off + 1) 0#64).toNat) +
          wmag.toNat * cmag.toNat : Nat) : Int) := congrArg Nat.cast hsum
    simpa only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
      show ((2 : Nat) : Int) = 2 from rfl] using h1'
  have hacc := accVal128_splice_side ws' v u lo' hi' isPos
    ((wmag.toNat : Int) * (cmag.toNat : Int)) hb hsumI
  rw [← hprod] at hacc
  exact hacc

/-- `lfk_add128_pair` satisfies `lfkAdd128PairSpec`. -/
public theorem lfk_add128_pair_wp (Γ : Env) :
    ∀ xs m Q X, lfkAdd128PairSpec xs m Q X → Func.wp Γ lfk_add128_pair_body xs m Q X := by
  rintro ⟨pairPtr, plo, phi, ⟨⟩⟩ mem Q X ⟨lo, hi, R, hm, hQ⟩
  unfold Func.wp lfk_add128_pair_body
  sym =>
    fsteps
    · tactic => exact hQ 2#64 lo hi mem hm (fun h => absurd h (by decide))
    · tactic =>
        rename_i hm1
        exact hQ 1#64 _ _ _ hm1 fun _ => addc128_eq lo hi plo phi (decide_eq_false hc)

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
  · rcases hi with ⟨rfl, _, hbv, hzero⟩
    dsimp only [Blocks.get_here]
    wp_unfold
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · have hv_lt : v.toNat < nVars.toNat := lt_of_ult_true hlt
      have hnv64 : nVars.toNat < 2 ^ 64 := Nat.lt_trans hnv32 (by decide)
      have hv1_lt : v.toNat + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hv_lt hnv64
      have hv1 : (v + 1).toNat = v.toNat + 1 := bv64_add1_toNat v hv1_lt
      have h4le : 4 * v.toNat + 4 ≤ 4 * nVars.toNat := by
        have h := Nat.mul_le_mul_left 4 hv_lt
        rwa [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at h
      have h4v : 4 * v.toNat + 4 ≤ ws.length := Nat.le_trans h4le hnv
      have h4v64 : 4 * v.toNat + 4 < 2 ^ 64 := Nat.lt_of_le_of_lt h4le (mul4_lt_2p64 hnv32)
      have h4v1 : 4 * v.toNat + 1 < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add_left (by decide) _) h4v64
      have h4v2 : 4 * v.toNat + 2 < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add_left (by decide) _) h4v64
      have h4v3 : 4 * v.toNat + 3 < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add_left (by decide) _) h4v64
      have hb1 : (b + 1).toNat = 4 * v.toNat + 1 := bv64_add_nat_toNat b hbv (by decide) h4v1
      have hb2 : (b + 2).toNat = 4 * v.toNat + 2 := bv64_add_nat_toNat b hbv (by decide) h4v2
      have hb3 : (b + 3).toNat = 4 * v.toNat + 3 := bv64_add_nat_toNat b hbv (by decide) h4v3
      have hb4 : (b + 4).toNat = 4 * (v.toNat + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; exact bv64_add_nat_toNat b hbv (by decide) h4v64
      have ha0 := addr_mul8 workPtr b (4 * v.toNat) hbv
      have ha1 := addr_mul8 workPtr (b + 1) (4 * v.toNat + 1) hb1
      have ha2 := addr_mul8 workPtr (b + 2) (4 * v.toNat + 2) hb2
      have ha3 := addr_mul8 workPtr (b + 3) (4 * v.toNat + 3) hb3
      have hws0 : 4 * v.toNat < ws.length :=
        Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4)) h4v
      have hws1 : 4 * v.toNat + 1 < ws.length :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 4) _) h4v
      have hws2 : 4 * v.toNat + 2 < ws.length :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 4) _) h4v
      have hws3 : 4 * v.toNat + 3 < ws.length := h4v
      refine ⟨ws[4 * v.toNat]'hws0, by rw [ha0]; exact loadVal_array64 hws0 hm,
        ws[4 * v.toNat + 2]'hws2, by rw [ha2]; exact loadVal_array64 hws2 hm,
        fun _ => hQ 0#64 (fun h => absurd h (by decide)), fun h02 => ?_⟩
      refine ⟨ws[4 * v.toNat + 1]'hws1, by rw [ha1]; exact loadVal_array64 hws1 hm,
        ws[4 * v.toNat + 3]'hws3, by rw [ha3]; exact loadVal_array64 hws3 hm,
        fun _ => hQ 0#64 (fun h => absurd h (by decide)), fun h13 => ?_⟩
      refine ih (v + 1, b + 4, ()) ml
        (by dsimp only; rw [hv1]; exact Nat.sub_succ_lt_self nVars.toNat v.toNat hv_lt)
        ⟨rfl, hv1 ▸ hv_lt, by rw [hb4, hv1], fun u hu => ?_⟩
      rw [hv1] at hu
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt' | rfl
      · exact hzero u hlt'
      · simp only [lfk_getElem_getD0] at h02 h13
        unfold accVal128
        rw [h02, h13, Int.sub_self]
    · have hv_ge : nVars.toNat ≤ v.toNat := le_of_ult_false hge
      exact hQ 1#64 (fun _ u hu => hzero u (Nat.lt_of_lt_of_le hu hv_ge))

/-- `lfk_accum_hyp_i128` satisfies `lfkAccumHypI128Spec`. -/
public theorem lfk_accum_hyp_i128_wp (Γ : Env)
    (hAddPair : Γ.Has "lfk_add128_pair" lfkAdd128PairSpec) :
    ∀ xs m Q X, lfkAccumHypI128Spec xs m Q X → Func.wp Γ lfk_accum_hyp_i128_body xs m Q X := by
  rintro ⟨termsPtr, nt, wmag, wneg, workPtr, nVars, ⟨⟩⟩ mem Q X
    ⟨ts, ws, R, hm, htsl, hnv, htfit, hwfit, hnv32, hwneg, hQ⟩
  let terms := decodeTerms ts 0 nt.toNat
  have htmLen : terms.length = nt.toNat := decodeTerms_length ts 0 nt.toNat
  have hw8fit : 8 * ws.length ≤ 2 ^ 64 := mul8_le_2p64 hwfit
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
    exact hJ (0#64, ()) mem ⟨ws, rfl, Nat.zero_le _, hm, (fun _ h => by
        rw [BitVec.toNat_zero, List.take_zero] at h; exact False.elim (List.not_mem_nil h)),
      fun v _ => by simp only [BitVec.toNat_zero, List.take_zero, termsCoeff, Int.mul_zero,
        Int.add_zero]⟩
  · rcases hi with ⟨ws', hwl, htl, hml, hvars, hacc⟩
    dsimp only [Blocks.get_here]
    wp_unfold
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · obtain ⟨ht_lt_nt, ht1, hld_v, hld_c, htm_eq⟩ :=
        lfk_term_hdr_loads htsl htfit hlt (by rw [sep_assoc] at hml; exact hml)
      have ht_lt : t.toNat < terms.length := htmLen ▸ ht_lt_nt
      refine ⟨_, hld_v, _, hld_c, fun _ => hQ 0#64 ws' ml hwl hml (fun h => absurd h (by decide)),
        fun hv_ok => ?_⟩
      let vWBv := ts[2 * t.toNat]'(by omega)
      let cW := ts[2 * t.toNat + 1]'(by omega)
      have hv_lt : vWBv.toNat < nVars.toNat := lt_of_ule_false hv_ok
      refine wp_join_group (fun _ m' => ∃ ws1 : List (BitVec 64),
        ws1.length = ws.length ∧
        (array64 termsPtr ts ⋆ array64 workPtr ws1 ⋆ R) m' ∧
        (∀ u < nVars.toNat,
          accVal128 ws1 u =
            accVal128 ws' u + (if vWBv.toNat = u then signedMag wmag.toNat wneg * cW.toInt else 0)))
        ?_ ?_
      · intro _ _ m' ⟨ws1, hwl1, hm1, hupd⟩
        dsimp only [Blocks.get_here]; wp_unfold
        obtain ⟨hvars', hacc'⟩ := lfk_hyp_step_inv terms (accVal128 ws) (accVal128 ws')
          (accVal128 ws1) (signedMag wmag.toNat wneg) t.toNat vWBv.toNat nVars.toNat cW
          ht_lt htm_eq hv_lt hvars hacc hupd
        exact ih (t + 1, ()) m'
          (by dsimp only; rw [ht1]; exact Nat.sub_succ_lt_self nt.toNat t.toNat ht_lt_nt)
          ⟨ws1, hwl1, ht1 ▸ ht_lt_nt, hm1, ht1 ▸ hvars', ht1 ▸ hacc'⟩
      · intro Jskip hJskip
        have hskip : ∀ (hz : signedMag wmag.toNat wneg * cW.toInt = 0), Jskip () ml := by
          intro hz
          exact hJskip () ml ⟨ws', hwl, hml, fun u _ => by simp only [hz, ite_self, Int.add_zero]⟩
        wp_unfold
        refine ⟨fun hwnz => ⟨fun hcnz => ?_, fun hcz => hskip (by
            have hcz' : cW = 0#64 := hcz
            simp only [hcz', BitVec.toInt_zero, Int.mul_zero])⟩,
          fun hwz => hskip (by
            have hwz' : wmag = 0#64 := hwz
            simp only [hwz', BitVec.toNat_zero, signedMag, Int.ofNat_zero, Int.neg_zero, ite_self,
              Int.zero_mul])⟩
        let cneg := cW >>> (63 : BitVec 64)
        have hcneg : cneg = 0#64 ∨ cneg = 1#64 := bv_shr63_eq cW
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
            have hhi : phi.toNat = wmag.toNat * cmag.toNat / 2 ^ 64 := by
              dsimp only [phi]; rw [BitVec.toNat_ofNat]
              exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' wmag.isLt cmag.isLt))
            dsimp only [plo]; rw [BitVec.toNat_mul, hhi, Nat.add_comm]; exact Nat.div_add_mod _ _
          refine wp_join_group (ts := [i64]) (fun st m' => ∃ ws1 : List (BitVec 64),
              ws1.length = ws.length ∧
              (array64 termsPtr ts ⋆ array64 workPtr ws1 ⋆ R) m' ∧
              (st.1 = 1#64 → ∀ u < nVars.toNat,
                accVal128 ws1 u = accVal128 ws' u +
                  (if vWBv.toNat = u then signedMag wmag.toNat wneg * cW.toInt else 0))) ?_ ?_
          · rintro _ ⟨st, ⟨⟩⟩ m1 ⟨ws1, hwl1, hm1, hupd⟩
            dsimp only [Blocks.get_here]; wp_unfold
            refine ⟨fun hne => hQ st ws1 m1 hwl1 hm1 (fun h1 => absurd h1 hne),
              fun heq => hJskip () m1 ⟨ws1, hwl1, hm1, hupd heq⟩⟩
          · intro Jst hJst
            have h4nv : 4 * vWBv.toNat + 4 ≤ ws'.length := by
              have h := Nat.mul_le_mul_left 4 hv_lt
              rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at h
              exact Nat.le_trans h (hwl ▸ hnv)
            have h4vw2 : 4 * vWBv.toNat + 2 ≤ ws'.length :=
              Nat.le_trans (Nat.add_le_add_left (by decide : 2 ≤ 4) _) h4nv
            have hv32 : vWBv.toNat < 2 ^ 32 := Nat.lt_trans hv_lt hnv32
            have h4vw64 := mul4_lt_2p64 hv32
            have h4vw_58 : 4 * vWBv.toNat < 2 ^ 58 :=
              Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hv32 (by decide))
                (by decide : 4 * 2 ^ 32 < 2 ^ 58)
            have hptr0 : workPtr + 4 * vWBv * 8 =
                workPtr + BitVec.ofNat 64 (8 * (4 * vWBv.toNat)) :=
              addr_mul8 workPtr (4 * vWBv) (4 * vWBv.toNat) (bv64_mul4_toNat vWBv h4vw64)
            have hptr2 : workPtr + 4 * vWBv * 8 + 2 * 8 =
                workPtr + BitVec.ofNat 64 (8 * (4 * vWBv.toNat + 2)) := by
              rw [hptr0]
              exact addr_mul8_add workPtr (4 * vWBv.toNat) 2#64 2 h4vw_58 rfl (by decide)
            have hw'fit : 8 * ws'.length ≤ 2 ^ 64 := hwl ▸ hw8fit
            have hsign_all := signedMag_limbsVal_mul wmag.toNat wneg cneg cmag cW hwneg hcneg hcRaw
            wp_unfold
            refine ⟨fun heqSign => ?_, fun hneSign => ?_⟩
            · have hml_sl := lfk_i128_side_pre termsPtr workPtr ts ws' R ml vWBv.toNat 0 h4vw2
                hw'fit hml
              rw [Nat.add_zero, ← hptr0] at hml_sl
              refine ⟨lfkI128SidePost (workPtr + 4 * vWBv * 8) termsPtr workPtr ts ws' R
                  vWBv.toNat 0 plo phi, X,
                hAddPair _ ml _ X ⟨_, _, _, hml_sl, fun _ lo' hi' m1 hm1 hrc =>
                  ⟨lo', hi', hm1, hrc⟩⟩, ?_, fun _ _ _ _ h => h⟩
              rintro ⟨st, ⟨⟩⟩ m1 ⟨lo', hi', hm1_sl, hst⟩
              dsimp only [Blocks.get_here]; wp_unfold
              rw [hptr0, ← Nat.add_zero (4 * vWBv.toNat)] at hm1_sl
              have hprod : signedMag wmag.toNat wneg * cW.toInt =
                  if true then (wmag.toNat : Int) * (cmag.toNat : Int)
                  else -((wmag.toNat : Int) * (cmag.toNat : Int)) := by
                have heq' : wneg = cneg := heqSign
                rw [hsign_all]; simp only [eq_true heq', ↓reduceIte, Int.natCast_mul]
              exact hJst (st, ()) m1 (lfk_i128_side_post termsPtr workPtr ts ws ws' R m1 st lo' hi'
                wmag cmag cW vWBv.toNat nVars.toNat true plo phi hwl h4vw2 hw8fit hm1_sl hst hmul
                wneg hprod)
            · have hml_sl := lfk_i128_side_pre termsPtr workPtr ts ws' R ml vWBv.toNat 2 h4nv
                hw'fit hml
              rw [← hptr2] at hml_sl
              refine ⟨lfkI128SidePost (workPtr + 4 * vWBv * 8 + 2 * 8) termsPtr workPtr ts ws' R
                  vWBv.toNat 2 plo phi, X,
                hAddPair _ ml _ X ⟨_, _, _, hml_sl, fun _ lo' hi' m1 hm1 hrc =>
                  ⟨lo', hi', hm1, hrc⟩⟩, ?_, fun _ _ _ _ h => h⟩
              rintro ⟨st, ⟨⟩⟩ m1 ⟨lo', hi', hm1_sl, hst⟩
              dsimp only [Blocks.get_here]; wp_unfold
              rw [hptr2] at hm1_sl
              have hprod : signedMag wmag.toNat wneg * cW.toInt =
                  if false then (wmag.toNat : Int) * (cmag.toNat : Int)
                  else -((wmag.toNat : Int) * (cmag.toNat : Int)) := by
                have hne' : wneg ≠ cneg := hneSign
                rw [hsign_all]; simp only [eq_false hne', ↓reduceIte, Int.natCast_mul]; rfl
              exact hJst (st, ()) m1 (lfk_i128_side_post termsPtr workPtr ts ws ws' R m1 st lo' hi'
                wmag cmag cW vWBv.toNat nVars.toNat false plo phi hwl h4nv hw8fit hm1_sl hst hmul
                wneg hprod)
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
    · have ht_ge : nt.toNat ≤ t.toNat := le_of_ult_false hge
      have ht_eq : t.toNat = nt.toNat := Nat.le_antisymm htl ht_ge
      have htake : terms.take t.toNat = terms := by
        rw [ht_eq, ← htmLen, List.take_length]
      rw [htake] at hvars hacc
      exact hQ 1#64 ws' ml hwl hml fun _ => ⟨hvars, hacc⟩

private theorem lfk_i128_zero_post (wws : List (BitVec 64)) (n : Nat) (hle : 4 * n ≤ wws.length) :
    let wws0 := List.replicate (4 * n) 0#64 ++ wws.drop (4 * n)
    wws0.length = wws.length ∧ ∀ v < n, accVal128 wws0 v = 0 := by
  intro wws0
  have hlen : wws0.length = wws.length := by
    simp only [wws0, List.length_append, List.length_replicate, List.length_drop]
    exact Nat.add_sub_of_le hle
  refine ⟨hlen, fun v hv => ?_⟩
  have h4v : 4 * v + 4 ≤ 4 * n := by
    have h := Nat.mul_le_mul_left 4 hv
    rwa [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at h
  have h4n : ∀ k < 4, 4 * v + k < 4 * n := fun k hk =>
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (4 * v)) h4v
  have hg : ∀ k < 4, wws0.getD (4 * v + k) 0#64 = 0#64 := by
    intro k hk
    have hlt := h4n k hk
    have hl_rep : 4 * v + k < (List.replicate (4 * n) 0#64).length := by
      rw [List.length_replicate]; exact hlt
    rw [List.getD_eq_getElem?_getD]
    dsimp only [wws0]
    rw [List.getElem?_append_left hl_rep, List.getElem?_replicate]
    simp only [hlt, ↓reduceIte, Option.getD_some]
  unfold accVal128
  have hg0 : wws0.getD (4 * v) 0#64 = 0#64 := Nat.add_zero (4 * v) ▸ hg 0 (by decide)
  rw [hg0, hg 1 (by decide), hg 2 (by decide), hg 3 (by decide)]
  rfl

private theorem lfk_i128_hyp_slice (probPtr certPtr workPtr : BitVec 64)
    (pws cws wws' : List (BitVec 64)) (R : Mem 64 → Prop) (ml : Mem 64) (p nt : Nat)
    (hfit : p + 2 * nt ≤ pws.length) (hp8 : 8 * pws.length ≤ 2 ^ 64)
    (hml : (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws' ⋆ R) ml) :
    (array64 (probPtr + BitVec.ofNat 64 (8 * p)) ((pws.drop p).take (2 * nt)) ⋆
      array64 workPtr wws' ⋆
      (array64 probPtr (pws.take p) ⋆
       array64 (probPtr + BitVec.ofNat 64 (8 * (p + 2 * nt))) (pws.drop (p + 2 * nt)) ⋆
       array64 certPtr cws ⋆ R)) ml := by
  rw [array64_slice probPtr pws p (2 * nt) hfit hp8] at hml
  exact sep_cast hml (by ac_rfl)

private theorem lfk_i128_hyp_unslice (probPtr certPtr workPtr : BitVec 64)
    (pws cws wws1 : List (BitVec 64)) (R : Mem 64 → Prop) (m1 : Mem 64) (p nt : Nat)
    (hfit : p + 2 * nt ≤ pws.length) (hp8 : 8 * pws.length ≤ 2 ^ 64)
    (hm1 : (array64 (probPtr + BitVec.ofNat 64 (8 * p)) ((pws.drop p).take (2 * nt)) ⋆
      array64 workPtr wws1 ⋆
      (array64 probPtr (pws.take p) ⋆
       array64 (probPtr + BitVec.ofNat 64 (8 * (p + 2 * nt))) (pws.drop (p + 2 * nt)) ⋆
       array64 certPtr cws ⋆ R)) m1) :
    (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws1 ⋆ R) m1 := by
  rw [array64_slice probPtr pws p (2 * nt) hfit hp8]
  exact sep_cast hm1 (by ac_rfl)

/-- `lfk_accum_i128` satisfies `lfkAccumI128Spec`. -/
public theorem lfk_accum_i128_wp (Γ : Env)
    (hZero : Γ.Has "bn_zero" bnZeroSpec)
    (hHyp : Γ.Has "lfk_accum_hyp_i128" lfkAccumHypI128Spec)
    (hEq : Γ.Has "lfk_check_eq_i128" lfkCheckEqI128Spec) :
    ∀ xs m Q X, lfkAccumI128Spec xs m Q X → Func.wp Γ lfk_accum_i128_body xs m Q X := by
  rintro ⟨probPtr, plenW, certPtr, clenW, workPtr, wlenW, ⟨⟩⟩ mem Q X
    ⟨pws, cws, wws, R, hm, hpl, hcl, hwl, hp2, hc2, hpfit, hcfit, hwfit, hnv_pos, hnv_le, hnh_le,
     hcl_eq, hQ⟩
  have hp8 : 8 * pws.length ≤ 2 ^ 64 := mul8_le_2p64 hpfit
  have hp0 : 0 < pws.length := Nat.lt_of_lt_of_le (by decide) hp2
  have hp1 : 1 < pws.length := hp2
  unfold Func.wp lfk_accum_i128_body
  wp_unfold
  have hm_prob : (array64 probPtr pws ⋆ (array64 certPtr cws ⋆ array64 workPtr wws ⋆ R)) mem := by
    have hm' := hm
    rw [sep_assoc (array64 probPtr pws), sep_assoc (array64 probPtr pws)] at hm'
    exact hm'
  have hld0 : loadVal mem i64 (probPtr + 0 * 8) = some (pws[0]'hp0) := by
    rw [addr_mul8 probPtr 0 0 rfl]; exact loadVal_array64 hp0 hm_prob
  have hld1 : loadVal mem i64 (probPtr + 1 * 8) = some (pws[1]'hp1) := by
    rw [addr_mul8 probPtr 1 1 rfl]; exact loadVal_array64 hp1 hm_prob
  let nVarsBv := (pws[0]'hp0) >>> (32 : BitVec 64)
  let nHypsBv := (pws[1]'hp1) &&& 4294967295#64
  have hnv_nat : nVarsBv.toNat = (pws.getD 0 0#64).toNat / 2 ^ 32 := by
    rw [← lfk_getElem_getD0 pws 0 hp0]; exact bv64_shr_toNat (pws[0]'hp0) 32
  have hnv32 : nVarsBv.toNat < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (hnv_nat ▸ hnv_le) (by decide : 0x100000 < 2 ^ 32)
  have hnh_nat : nHypsBv.toNat = (pws.getD 1 0#64).toNat % 2 ^ 32 := by
    simp only [nHypsBv, lfk_getElem_getD0, BitVec.toNat_and,
      show (4294967295#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod _ 32
  have hnh32 : nHypsBv.toNat < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (hnh_nat ▸ hnh_le) (by decide : 0x100000 < 2 ^ 32)
  refine ⟨pws[0]'hp0, hld0, pws[1]'hp1, hld1,
    fun _ => hQ 0#64 wws mem rfl hm (fun h => absurd h (by decide)), fun hw_ok => ?_⟩
  have h4eq : (4 * nVarsBv).toNat = 4 * nVarsBv.toNat :=
    bv64_mul4_toNat nVarsBv (mul4_lt_2p64 hnv32)
  have h4nv : 4 * nVarsBv.toNat ≤ wws.length := by
    have h1 := le_of_ult_false hw_ok
    change (4 * nVarsBv).toNat ≤ wlenW.toNat at h1
    rw [h4eq, hwl] at h1; exact h1
  -- Call `bn_zero(workPtr, 4 * nVarsBv)`
  refine ⟨fun _ m0 => (array64 probPtr pws ⋆ array64 certPtr cws ⋆
      array64 workPtr (List.replicate (4 * nVarsBv).toNat 0#64 ++
        wws.drop (4 * nVarsBv).toNat) ⋆ R) m0,
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · have hm_z : (array64 workPtr wws ⋆ (array64 probPtr pws ⋆ array64 certPtr cws ⋆ R)) mem := by
      have hm' := hm
      rw [sep_comm (array64 probPtr pws ⋆ array64 certPtr cws) (array64 workPtr wws),
        sep_assoc (array64 workPtr wws)] at hm'
      exact hm'
    exact hZero _ mem _ X ⟨wws, _, h4eq ▸ h4nv, hm_z, fun m0 hm0 => by
      dsimp only [Arg.val, nVarsBv] at hm0 ⊢
      rw [← sep_assoc (array64 workPtr _),
        sep_comm (array64 workPtr _) (array64 probPtr pws ⋆ array64 certPtr cws)] at hm0
      exact hm0⟩
  · rintro ⟨⟩ m0 hm0
    let wws0 := List.replicate (4 * nVarsBv).toNat 0#64 ++ wws.drop (4 * nVarsBv).toNat
    have hz := lfk_i128_zero_post wws nVarsBv.toNat h4nv
    rw [← h4eq] at hz
    rcases hz with ⟨hwws0_len, hwws0_zero⟩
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
        rfl, rfl, rfl, (fun _ hmem => False.elim (List.not_mem_nil hmem)),
        fun _ hlt0 _ => absurd hlt0 (Nat.not_lt_zero _),
        Or.inl rfl, fun h1 => absurd h1 (by decide), fun v hv => hwws0_zero v hv⟩
    · rcases hi with ⟨wws', hs, ws, hwl', hhl, hpl', hml, hdec, hhsl, hwsl, hvars, hnn, hst01,
        hst1, hacc⟩
      dsimp only [Blocks.get_here]; wp_unfold
      refine ⟨fun hh_lt => ?_, fun hh_ge => ?_⟩
      · have hh_lt' : h.toNat < nHypsBv.toNat := lt_of_ult_true hh_lt
        refine ⟨fun _ => hQ 0#64 wws' ml hwl' hml (fun h => absurd h (by decide)), fun hp_ok => ?_⟩
        have hp_lt : pIdx.toNat < pws.length := hpl ▸ lt_of_ule_false hp_ok
        have ha_hw := addr_mul8 probPtr pIdx pIdx.toNat rfl
        let hw := pws[pIdx.toNat]'hp_lt
        have hml_p : (array64 probPtr pws ⋆
            (array64 certPtr cws ⋆ array64 workPtr wws' ⋆ R)) ml := by
          have hm' := hml
          rw [sep_assoc (array64 probPtr pws), sep_assoc (array64 probPtr pws)] at hm'
          exact hm'
        have hld_hw : loadVal ml i64 (probPtr + pIdx * 8) = some hw := by
          rw [ha_hw]; exact loadVal_array64 hp_lt hml_p
        refine ⟨hw, hld_hw, fun _ => hQ 0#64 wws' ml hwl' hml (fun h => absurd h (by decide)),
          fun hkind_ok => ?_⟩
        let kindBv := hw &&& 255#64
        let ntBv := (hw >>> (8 : BitVec 64)) &&& 16777215#64
        refine ⟨fun _ => hQ 0#64 wws' ml hwl' hml (fun h => absurd h (by decide)), fun hnt_ok => ?_⟩
        obtain ⟨hkind_nat, hnt_nat, hkind_le2, hnt_lt24, hpterms, h2nt, hnt_fit, hp_next,
          hts_len, hts58, hts_dec⟩ := lfk_hyp_hdr_bounds hpl hpfit hp_lt hkind_ok hnt_ok
        let termsSlice := (pws.drop (pIdx.toNat + 1)).take (2 * ntBv.toNat)
        have h2h_lt : 2 + h.toNat < cws.length := by
          rw [hcl_eq, ← hnh_nat]
          exact Nat.add_lt_add_left hh_lt' 2
        have h2h64 : 2 + h.toNat < 2 ^ 64 :=
          Nat.lt_trans h2h_lt (Nat.lt_trans hcfit (by decide))
        have h2h_eq : (2 + h).toNat = 2 + h.toNat := by
          rw [BitVec.add_comm, Nat.add_comm 2 h.toNat]
          exact bv64_add_nat_toNat h rfl (by decide) (Nat.add_comm 2 h.toNat ▸ h2h64)
        have ha_w := addr_mul8 certPtr (2 + h) (2 + h.toNat) h2h_eq
        let wraw := cws[2 + h.toNat]'h2h_lt
        have hml_c : (array64 certPtr cws ⋆
            (array64 probPtr pws ⋆ array64 workPtr wws' ⋆ R)) ml := by
          have hm' := hml
          rw [sep_comm (array64 probPtr pws) (array64 certPtr cws),
            sep_assoc (array64 certPtr cws), sep_assoc (array64 certPtr cws)] at hm'
          exact hm'
        have hld_w : loadVal ml i64 (certPtr + (2 + h) * 8) = some wraw := by
          rw [ha_w]; exact loadVal_array64 h2h_lt hml_c
        refine ⟨wraw, hld_w, ?_⟩
        let wneg := wraw >>> (63 : BitVec 64)
        have hwneg : wneg = 0#64 ∨ wneg = 1#64 := bv_shr63_eq wraw
        refine wp_join_group (ts := [i64]) (fun wm m' => m' = ml ∧
            wm.1 = (if wneg ≠ 0#64 then 0#64 - wraw else wraw)) ?_ ?_
        · rintro _ ⟨wmag, ⟨⟩⟩ m_wm ⟨hm_wm, hwmag⟩
          subst m_wm
          dsimp only [Blocks.get_here] at hwmag ⊢
          have hwVal : signedMag wmag.toNat wneg = wraw.toInt := hwmag ▸ signedMag_of_raw wraw
          refine wp_join_group (ts := []) (fun _ m' => m' = ml ∧
              (kindBv ≠ 2#64 → wneg = 0#64)) ?_ ?_
          · rintro _ ⟨⟩ m_nn ⟨hm_nn, hnn_cur⟩
            subst m_nn
            dsimp only [Blocks.get_here]
            refine wp_join_group (ts := [i64]) (fun hs' m' => m' = ml ∧
                (hs'.1 = 0#64 ∨ hs'.1 = 1#64) ∧
                (hs'.1 = 1#64 → hasStrict = 1#64 ∨ (kindBv = 1#64 ∧ wmag ≠ 0#64))) ?_ ?_
            · rintro _ ⟨hasStrict', ⟨⟩⟩ m_hs ⟨hm_hs, hst'01, hst'1⟩
              subst m_hs
              dsimp only [Blocks.get_here] at hst'01 hst'1 ⊢; wp_unfold
              have hptr_t := addr_mul8 probPtr (pIdx + 1) (pIdx.toNat + 1) hpterms
              have hm_call : (array64 (probPtr + (pIdx + 1) * 8) termsSlice ⋆
                  array64 workPtr wws' ⋆
                  (array64 probPtr (pws.take (pIdx.toNat + 1)) ⋆
                   array64 (probPtr + BitVec.ofNat 64 (8 * (pIdx.toNat + 1 + 2 * ntBv.toNat)))
                     (pws.drop (pIdx.toNat + 1 + 2 * ntBv.toNat)) ⋆
                   array64 certPtr cws ⋆ R)) ml := by
                rw [hptr_t]
                exact lfk_i128_hyp_slice probPtr certPtr workPtr pws cws wws' R ml
                  (pIdx.toNat + 1) ntBv.toNat hnt_fit hp8 hml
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
                  hts_len, hwl' ▸ h4nv, hts58, hwl' ▸ hwfit, hnv32, hwneg,
                  fun st wws1 m1 hwl1 hm1_sl hst => by
                    rw [hptr_t] at hm1_sl
                    have hm1 := lfk_i128_hyp_unslice probPtr certPtr workPtr pws cws wws1 R m1
                      (pIdx.toNat + 1) ntBv.toNat hnt_fit hp8 hm1_sl
                    exact ⟨wws1, hwl1.trans hwl', hm1, fun h1 => by
                      obtain ⟨hv1, ha1⟩ := hst h1
                      change (∀ t ∈ decodeTerms termsSlice 0 ntBv.toNat,
                        t.var < nVarsBv.toNat) at hv1
                      change (∀ v < nVarsBv.toNat,
                        accVal128 wws1 v = accVal128 wws' v + signedMag wmag.toNat wneg *
                          termsCoeff (decodeTerms termsSlice 0 ntBv.toNat) v) at ha1
                      rw [hts_dec] at hv1 ha1
                      rw [hwVal] at ha1
                      exact ⟨hv1, ha1⟩⟩⟩
              · rintro ⟨st, ⟨⟩⟩ m1 ⟨wws1, hwl1, hm1, hst⟩
                dsimp only [Blocks.get_here]; wp_unfold
                refine ⟨fun hne => hQ st wws1 m1 hwl1 hm1 (fun h1 => absurd h1 hne),
                  fun heq => ?_⟩
                obtain ⟨hv_cur, ha_cur⟩ := hst heq
                obtain ⟨k, hk_dec, _, hklt, hkeq⟩ :=
                  decodeKind_of_le2 ((pws.getD pIdx.toNat 0#64).toNat % 256) (hkind_nat ▸ hkind_le2)
                have hdec' := decodeHyps_append_one pws h.toNat 2 hs pIdx.toNat hdec hp_lt hk_dec
                  (hnt_nat ▸ hnt_fit)
                dsimp only at hdec'
                rw [← hnt_nat] at hdec'
                let newHyp : LinHyp := ⟨k, decodeTerms pws (pIdx.toNat + 1) ntBv.toNat⟩
                have hh64 : h.toNat + 1 < 2 ^ 64 :=
                  Nat.lt_of_le_of_lt hh_lt' (Nat.lt_trans hnh32 (by decide))
                have hh1 : (h + 1).toNat = h.toNat + 1 := bv64_add1_toNat h hh64
                obtain ⟨hvars', hnn', hst1', hacc'⟩ := lfk_farkas_inv_step
                  (hhsl.trans hwsl.symm) hkind_nat hklt hkeq hwVal hvars hnn hst1 hacc hnn_cur
                  (fun hs1 => (hst'1 hs1).imp_right fun ⟨hk1, hnz⟩ =>
                    ⟨hk1, Nat.pos_of_ne_zero fun hz => hnz (BitVec.eq_of_toNat_eq hz)⟩)
                  hv_cur ha_cur
                exact ih (h + 1, pIdx + 1 + 2 * ntBv, hasStrict', ()) m1
                  (by dsimp only; rw [hh1]; exact Nat.sub_succ_lt_self _ _ hh_lt')
                  ⟨wws1, hs ++ [newHyp], ws ++ [wraw.toInt], hwl1,
                    hh1 ▸ hh_lt', hp_next ▸ hnt_fit, hm1,
                    hh1 ▸ hp_next ▸ hdec',
                    by rw [hh1, List.length_append, List.length_singleton, hhsl],
                    by rw [hh1, List.length_append, List.length_singleton, hwsl],
                    hvars', hnn', hst'01, hst1', hacc'⟩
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
      · have hh_eq : h.toNat = nHypsBv.toNat := Nat.le_antisymm hhl (le_of_ult_false hh_ge)
        refine ⟨fun _ => hQ 0#64 wws' ml hwl' hml (fun h => absurd h (by decide)), fun _ => ?_⟩
        refine ⟨fun _ => hQ 0#64 wws' ml hwl' hml (fun h => absurd h (by decide)), fun hst_nz => ?_⟩
        have hst_eq1 : hasStrict = 1#64 := by
          rcases hst01 with rfl | rfl
          · exact absurd rfl hst_nz
          · rfl
        have hm_eq : (array64 workPtr wws' ⋆
            (array64 probPtr pws ⋆ array64 certPtr cws ⋆ R)) ml := by
          have hm' := hml
          rw [sep_comm (array64 probPtr pws ⋆ array64 certPtr cws) (array64 workPtr wws'),
            sep_assoc (array64 workPtr wws')] at hm'
          exact hm'
        refine ⟨fun r m' => m' = ml ∧ (r.1 = 1#64 → ∀ v < nVarsBv.toNat, accVal128 wws' v = 0),
          X, ?_, ?_, fun _ _ _ _ h => h⟩
        · exact hEq _ ml _ X ⟨wws', _, hm_eq, hwl' ▸ h4nv, hwl' ▸ hwfit, hnv32,
            fun rc hrc => ⟨rfl, hrc⟩⟩
        · rintro ⟨rc, ⟨⟩⟩ m' ⟨rfl, hrc⟩
          wp_unfold
          refine hQ rc wws' m' hwl' hml fun h1 =>
            lfk_unsat_fin hp2 hdec (hh_eq.trans hnh_nat) hhsl hwsl hvars hnn hst_eq1 hst1 hacc
              (hrc h1)

end LeanQbe.T.Examples.GrindCheckers.Linarith
