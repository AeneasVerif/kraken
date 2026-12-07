/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.Bv64EvalProofs
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `GrindCheckers.CommRing.Bv64CheckProofs`: Profile A Top-Level Checker WP & `ModuleOk`

Proves (`<= std3`, `0` sorry):
* `crp_bv64_eval_diff_wp`, `crp_bv64_check_cert_eq_wp`, `crp_bv64_check_cert_unsat_wp`.
* `crp_bv64_check_words_wp`, `crp_bv64_check_wp`.
* `crpBv64Env` and `crpBv64_moduleOk : ModuleOk crpBv64Env crpBv64Module`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

/-! ## 1. Workspace Slice / Rejoin / Init Helpers -/

private theorem bv64_eq_of_sub_eq_zero {a b : BitVec 64} (h : a - b = 0#64) : a = b := by
  rw [← BitVec.sub_add_cancel a b, h, BitVec.zero_add]

private theorem bv64_hdr_set_noop (l : List (BitVec 64)) (k : Nat) (hk : k < l.length) :
    l.set k (l.getD k 0#64) = l := by
  apply List.ext_getElem (by simp); intro j _ _
  by_cases he : j = k
  · subst he; rw [List.getElem_set_self, bv64_getElem_getD0 l hk rfl]
  · rw [List.getElem_set_ne (Ne.symm he)]

private theorem bv64_pk4_full {hdr1 hdr0 : List (BitVec 64)} (hh1L : hdr1.length = 2048) :
    (((hdr1.set 65 (hdr0.getD 64 0#64)).set 129 (hdr0.getD 128 0#64)).set 193 0#64).set 2 2#64 =
    ((((((hdr1.set 65 (hdr0.getD 64 0#64)).set 129 (hdr0.getD 128 0#64)).set 193 0#64).set
      64 (hdr1.getD 64 0#64)).set 128 (hdr1.getD 128 0#64)).set 192 (hdr1.getD 192 0#64)).set
      2 2#64 := by
  let base := ((hdr1.set 65 (hdr0.getD 64 0#64)).set 129 (hdr0.getD 128 0#64)).set 193 0#64
  have h1 : base.set 64 (hdr1.getD 64 0#64) = base := by
    have hg : base.getD 64 0#64 = hdr1.getD 64 0#64 := by
      dsimp only [base]; rw [bv64_getD_set_ne _ _ _ _ (by omega),
        bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega)]
    rw [← hg, bv64_hdr_set_noop base 64 (by simp [base, hh1L])]
  have h2 : base.set 128 (hdr1.getD 128 0#64) = base := by
    have hg : base.getD 128 0#64 = hdr1.getD 128 0#64 := by
      dsimp only [base]; rw [bv64_getD_set_ne _ _ _ _ (by omega),
        bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega)]
    rw [← hg, bv64_hdr_set_noop base 128 (by simp [base, hh1L])]
  have h3 : base.set 192 (hdr1.getD 192 0#64) = base := by
    have hg : base.getD 192 0#64 = hdr1.getD 192 0#64 := by
      dsimp only [base]; rw [bv64_getD_set_ne _ _ _ _ (by omega),
        bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega)]
    rw [← hg, bv64_hdr_set_noop base 192 (by simp [base, hh1L])]
  change base.set 2 2#64 = (((base.set 64 _).set 128 _).set 192 _).set 2 2#64
  rw [h1, h2, h3]

private theorem bv64_array64_split_add (p : BitVec 64) (ws : List (BitVec 64)) (a k : Nat)
    (hk : k ≤ ws.length) (h : 8 * (a + ws.length) < 2 ^ 64) :
    array64 (p + BitVec.ofNat 64 (8 * a)) ws =
      (array64 (p + BitVec.ofNat 64 (8 * a)) (ws.take k) ⋆
       array64 (p + BitVec.ofNat 64 (8 * (a + k))) (ws.drop k)) := by
  have h1 := array64_split (p + BitVec.ofNat 64 (8 * a)) ws k hk (by omega)
  have haddr : p + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 (8 * k) =
      p + BitVec.ofNat 64 (8 * (a + k)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  rwa [haddr] at h1

private theorem bv64_work_init_split {work : BitVec 64} {ws pk6 : List (BitVec 64)} {unit : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hu64 : 64 ≤ unit) (hfit : 2048 + 8 * unit ≤ ws.length) (hws58 : ws.length < 2 ^ 58)
    (hpk6 : pk6 = (((((ws.set 0 1#64).set 1 0#64).set 2 0#64).set 3 0#64).set 4 0#64).set
      2048 0#64)
    (hm : (array64 work pk6 ⋆ R) m) :
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 tail : List (BitVec 64)),
      tail.length = ws.length - (2048 + 8 * unit) ∧
      (Bv64WorkMem work unit hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆
        (array64 (work + BitVec.ofNat 64 (8 * (2048 + 8 * unit))) tail ⋆ R)) m ∧
      Bv64StateWf unit hdr pool tmon tcoef ∧
      Bv64IdealSound hdr pool tmon tcoef ∧
      hdr.getD 2 0#64 = 0#64 ∧ hdr.getD 3 0#64 = 0#64 ∧ hdr.getD 4 0#64 = 0#64 := by
  have hpkL : pk6.length = ws.length := by rw [hpk6]; simp
  have h0 := array64_split work pk6 2048 (by omega) (by omega)
  have h1 := bv64_array64_split_add work (pk6.drop 2048) 2048 (2 * unit)
    (by simp; omega) (by simp; omega)
  have h2 := bv64_array64_split_add work (pk6.drop (2048 + 2 * unit)) (2048 + 2 * unit) unit
    (by simp; omega) (by simp; omega)
  have h3 := bv64_array64_split_add work (pk6.drop (2048 + 3 * unit)) (2048 + 3 * unit) unit
    (by simp; omega) (by simp; omega)
  have h4 := bv64_array64_split_add work (pk6.drop (2048 + 4 * unit)) (2048 + 4 * unit) unit
    (by simp; omega) (by simp; omega)
  have h5 := bv64_array64_split_add work (pk6.drop (2048 + 5 * unit)) (2048 + 5 * unit) unit
    (by simp; omega) (by simp; omega)
  have h6 := bv64_array64_split_add work (pk6.drop (2048 + 6 * unit)) (2048 + 6 * unit) unit
    (by simp; omega) (by simp; omega)
  have h7 := bv64_array64_split_add work (pk6.drop (2048 + 7 * unit)) (2048 + 7 * unit) unit
    (by simp; omega) (by simp; omega)
  have hd : ∀ a b, (pk6.drop a).drop b = pk6.drop (a + b) := fun a b => by rw [List.drop_drop]
  let hdr := pk6.take 2048
  let pool := (pk6.drop 2048).take (2 * unit)
  let tmon := (pk6.drop (2048 + 2 * unit)).take unit
  let tcoef := (pk6.drop (2048 + 3 * unit)).take unit
  let tmpMon := (pk6.drop (2048 + 4 * unit)).take unit
  let tmpCoef := (pk6.drop (2048 + 5 * unit)).take unit
  let ix := (pk6.drop (2048 + 6 * unit)).take unit
  let ix2 := (pk6.drop (2048 + 7 * unit)).take unit
  let tail := pk6.drop (2048 + 8 * unit)
  have hm1 := hm
  rw [h0, h1, hd, h2, hd, show 2048 + 2 * unit + unit = 2048 + 3 * unit by omega,
    h3, hd, show 2048 + 3 * unit + unit = 2048 + 4 * unit by omega,
    h4, hd, show 2048 + 4 * unit + unit = 2048 + 5 * unit by omega,
    h5, hd, show 2048 + 5 * unit + unit = 2048 + 6 * unit by omega,
    h6, hd, show 2048 + 6 * unit + unit = 2048 + 7 * unit by omega,
    h7, hd, show 2048 + 7 * unit + unit = 2048 + 8 * unit by omega] at hm1
  have ha : ((array64 work hdr ⋆
      array64 (work + BitVec.ofNat 64 (8 * 2048)) pool ⋆
      array64 (work + BitVec.ofNat 64 (8 * (2048 + 2 * unit))) tmon ⋆
      array64 (work + BitVec.ofNat 64 (8 * (2048 + 3 * unit))) tcoef ⋆
      array64 (work + BitVec.ofNat 64 (8 * (2048 + 4 * unit))) tmpMon ⋆
      array64 (work + BitVec.ofNat 64 (8 * (2048 + 5 * unit))) tmpCoef ⋆
      array64 (work + BitVec.ofNat 64 (8 * (2048 + 6 * unit))) ix ⋆
      array64 (work + BitVec.ofNat 64 (8 * (2048 + 7 * unit))) ix2) ⋆
      (array64 (work + BitVec.ofNat 64 (8 * (2048 + 8 * unit))) tail ⋆ R)) m := by
    simp only [Std.ExtHashMap.sep_assoc] at hm1 ⊢; exact hm1
  have hwm : (Bv64WorkMem work unit hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆
      (array64 (work + BitVec.ofNat 64 (8 * (2048 + 8 * unit))) tail ⋆ R)) m := by
    rcases (sep_iff.mp ha) with ⟨m1, m2, hdisj, hunion, hm1', hm2'⟩
    exact sep_iff.mpr ⟨m1, m2, hdisj, hunion,
      ⟨by simp [hdr]; omega, by simp [pool]; omega, by simp [tmon]; omega, by simp [tcoef]; omega,
       by simp [tmpMon]; omega, by simp [tmpCoef]; omega, by simp [ix]; omega, by simp [ix2]; omega,
       hu64, by omega, hm1'⟩, hm2'⟩
  have hhdrGet : ∀ k < 2048, hdr.getD k 0#64 = pk6.getD k 0#64 := fun k hk => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [hdr]; omega),
      List.getElem?_eq_getElem (by omega : k < pk6.length), Option.getD_some, Option.getD_some]
    simp [hdr]
  have hg0 : hdr.getD 0 0#64 = 1#64 := by
    rw [hhdrGet 0 (by omega), hpk6, bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by omega)]
  have hg1 : hdr.getD 1 0#64 = 0#64 := by
    rw [hhdrGet 1 (by omega), hpk6, bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_self _ _ _ (by simp; omega)]
  have hg2 : hdr.getD 2 0#64 = 0#64 := by
    rw [hhdrGet 2 (by omega), hpk6, bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by simp; omega)]
  have hg3 : hdr.getD 3 0#64 = 0#64 := by
    rw [hhdrGet 3 (by omega), hpk6, bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_self _ _ _ (by simp; omega)]
  have hg4 : hdr.getD 4 0#64 = 0#64 := by
    rw [hhdrGet 4 (by omega), hpk6, bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by simp; omega)]
  have hp0 : pool.getD 0 0#64 = 0#64 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [pool]; omega),
      Option.getD_some]
    simp only [pool, List.getElem_take, List.getElem_drop, Nat.add_zero]
    rw [bv64_getElem_getD0 pk6 (by omega) rfl, hpk6, bv64_getD_set_self _ _ _ (by simp; omega)]
  refine ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, tail, by simp [tail, hpkL], hwm,
    ⟨by rw [hg0]; decide, by rw [hg0]; simp; omega, hp0, by rw [hg1]; simp,
     by rw [hg2]; decide, by rw [hg3]; decide, by rw [hg4]; decide,
     fun k hk => by rw [hg1] at hk; simp at hk,
     fun s hs => by rw [hg2] at hs; simp at hs,
     fun h hh => by rw [hg3] at hh; simp at hh,
     fun t ht => by rw [hg4] at ht; simp at ht⟩,
    fun _ _ => ⟨fun s hs => by rw [hg2] at hs; simp at hs,
      fun t ht => by rw [hg4] at ht; simp at ht⟩, hg2, hg3, hg4⟩

private theorem bv64_work_rejoin {work : BitVec 64} {unit wlen : Nat}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 tail : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (htailL : tail.length = wlen - (2048 + 8 * unit)) (hfit : 2048 + 8 * unit ≤ wlen)
    (hw58 : wlen < 2 ^ 58)
    (hm : (Bv64WorkMem work unit hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆
      (array64 (work + BitVec.ofNat 64 (8 * (2048 + 8 * unit))) tail ⋆ R)) m) :
    ∃ ws' : List (BitVec 64), ws'.length = wlen ∧ (array64 work ws' ⋆ R) m := by
  rcases (sep_iff.mp hm) with ⟨m1, m2, hdisj, hunion, hwm, hm2⟩
  rcases hwm with ⟨hhL, hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L, hu64, hu58, hsep⟩
  let ws' := hdr ++ pool ++ tmon ++ tcoef ++ tmpMon ++ tmpCoef ++ ix ++ ix2 ++ tail
  have hlen : ws'.length = wlen := by
    simp [ws', hhL, hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L, htailL]; omega
  have hsplit : array64 work ws' =
      (array64 work hdr ⋆ array64 (work + BitVec.ofNat 64 (8 * 2048)) pool ⋆
       array64 (work + BitVec.ofNat 64 (8 * (2048 + 2 * unit))) tmon ⋆
       array64 (work + BitVec.ofNat 64 (8 * (2048 + 3 * unit))) tcoef ⋆
       array64 (work + BitVec.ofNat 64 (8 * (2048 + 4 * unit))) tmpMon ⋆
       array64 (work + BitVec.ofNat 64 (8 * (2048 + 5 * unit))) tmpCoef ⋆
       array64 (work + BitVec.ofNat 64 (8 * (2048 + 6 * unit))) ix ⋆
       array64 (work + BitVec.ofNat 64 (8 * (2048 + 7 * unit))) ix2 ⋆
       array64 (work + BitVec.ofNat 64 (8 * (2048 + 8 * unit))) tail) := by
    have h0 := array64_split work ws' 2048 (by omega) (by omega)
    have ht0 : ws'.take 2048 = hdr := by
      simp only [ws', List.append_assoc]; rw [List.take_left' hhL]
    have hd0 : ws'.drop 2048 = pool ++ tmon ++ tcoef ++ tmpMon ++ tmpCoef ++ ix ++ ix2 ++ tail := by
      simp only [ws', List.append_assoc]; rw [List.drop_left' hhL]
    have h1 := bv64_array64_split_add work (ws'.drop 2048) 2048 (2 * unit)
      (by simp [hd0, hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L, htailL])
      (by simp [hd0, hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L, htailL]; omega)
    have ht1 : (ws'.drop 2048).take (2 * unit) = pool := by
      rw [hd0]; simp only [List.append_assoc]; rw [List.take_left' hpL]
    have hd1 : (ws'.drop 2048).drop (2 * unit) =
        tmon ++ tcoef ++ tmpMon ++ tmpCoef ++ ix ++ ix2 ++ tail := by
      rw [hd0]; simp only [List.append_assoc]; rw [List.drop_left' hpL]
    have h2 := bv64_array64_split_add work ((ws'.drop 2048).drop (2 * unit)) (2048 + 2 * unit) unit
      (by rw [hd1]; simp [htmL, htcL, htmpML, htmpCL, hixL, hix2L, htailL])
      (by rw [hd1]; simp [htmL, htcL, htmpML, htmpCL, hixL, hix2L, htailL]; omega)
    have ht2 : ((ws'.drop 2048).drop (2 * unit)).take unit = tmon := by
      rw [hd1]; simp only [List.append_assoc]; rw [List.take_left' htmL]
    have hd2 : ((ws'.drop 2048).drop (2 * unit)).drop unit =
        tcoef ++ tmpMon ++ tmpCoef ++ ix ++ ix2 ++ tail := by
      rw [hd1]; simp only [List.append_assoc]; rw [List.drop_left' htmL]
    have h3 := bv64_array64_split_add work (((ws'.drop 2048).drop (2 * unit)).drop unit)
      (2048 + 3 * unit) unit
      (by rw [hd2]; simp [htcL, htmpML, htmpCL, hixL, hix2L, htailL])
      (by rw [hd2]; simp [htcL, htmpML, htmpCL, hixL, hix2L, htailL]; omega)
    have ht3 : (((ws'.drop 2048).drop (2 * unit)).drop unit).take unit = tcoef := by
      rw [hd2]; simp only [List.append_assoc]; rw [List.take_left' htcL]
    have hd3 : (((ws'.drop 2048).drop (2 * unit)).drop unit).drop unit =
        tmpMon ++ tmpCoef ++ ix ++ ix2 ++ tail := by
      rw [hd2]; simp only [List.append_assoc]; rw [List.drop_left' htcL]
    have h4 := bv64_array64_split_add work
      ((((ws'.drop 2048).drop (2 * unit)).drop unit).drop unit) (2048 + 4 * unit) unit
      (by rw [hd3]; simp [htmpML, htmpCL, hixL, hix2L, htailL])
      (by rw [hd3]; simp [htmpML, htmpCL, hixL, hix2L, htailL]; omega)
    have ht4 : ((((ws'.drop 2048).drop (2 * unit)).drop unit).drop unit).take unit = tmpMon := by
      rw [hd3]; simp only [List.append_assoc]; rw [List.take_left' htmpML]
    have hd4 : ((((ws'.drop 2048).drop (2 * unit)).drop unit).drop unit).drop unit =
        tmpCoef ++ ix ++ ix2 ++ tail := by
      rw [hd3]; simp only [List.append_assoc]; rw [List.drop_left' htmpML]
    have h5 := bv64_array64_split_add work
      (((((ws'.drop 2048).drop (2 * unit)).drop unit).drop unit).drop unit) (2048 + 5 * unit) unit
      (by rw [hd4]; simp [htmpCL, hixL, hix2L, htailL])
      (by rw [hd4]; simp [htmpCL, hixL, hix2L, htailL]; omega)
    have ht5 : (((((ws'.drop 2048).drop (2 * unit)).drop unit).drop unit).drop unit).take unit =
        tmpCoef := by
      rw [hd4]; simp only [List.append_assoc]; rw [List.take_left' htmpCL]
    have hd5 : (((((ws'.drop 2048).drop (2 * unit)).drop unit).drop unit).drop unit).drop unit =
        ix ++ ix2 ++ tail := by
      rw [hd4]; simp only [List.append_assoc]; rw [List.drop_left' htmpCL]
    have h6 := bv64_array64_split_add work
      ((((((ws'.drop 2048).drop (2 * unit)).drop unit).drop unit).drop unit).drop unit)
      (2048 + 6 * unit) unit
      (by rw [hd5]; simp [hixL, hix2L, htailL])
      (by rw [hd5]; simp [hixL, hix2L, htailL]; omega)
    have ht6 :
        ((((((ws'.drop 2048).drop (2 * unit)).drop unit).drop unit).drop unit).drop unit).take
          unit = ix := by
      rw [hd5]; simp only [List.append_assoc]; rw [List.take_left' hixL]
    have hd6 :
        ((((((ws'.drop 2048).drop (2 * unit)).drop unit).drop unit).drop unit).drop unit).drop
          unit = ix2 ++ tail := by
      rw [hd5]; simp only [List.append_assoc]; rw [List.drop_left' hixL]
    have h7 := bv64_array64_split_add work
      (((((((ws'.drop 2048).drop (2 * unit)).drop unit).drop unit).drop unit).drop unit).drop unit)
      (2048 + 7 * unit) unit
      (by rw [hd6]; simp [hix2L, htailL])
      (by rw [hd6]; simp [hix2L, htailL]; omega)
    have ht7 :
        (((((((ws'.drop 2048).drop (2 * unit)).drop unit).drop unit).drop unit).drop unit).drop
          unit).take unit = ix2 := by
      rw [hd6]; rw [List.take_left' hix2L]
    have hd7 :
        (((((((ws'.drop 2048).drop (2 * unit)).drop unit).drop unit).drop unit).drop unit).drop
          unit).drop unit = tail := by
      rw [hd6]; rw [List.drop_left' hix2L]
    rw [h0, ht0, h1, ht1, h2, ht2, show 2048 + 2 * unit + unit = 2048 + 3 * unit by omega,
      h3, ht3, show 2048 + 3 * unit + unit = 2048 + 4 * unit by omega,
      h4, ht4, show 2048 + 4 * unit + unit = 2048 + 5 * unit by omega,
      h5, ht5, show 2048 + 5 * unit + unit = 2048 + 6 * unit by omega,
      h6, ht6, show 2048 + 6 * unit + unit = 2048 + 7 * unit by omega,
      h7, ht7, hd7, show 2048 + 7 * unit + unit = 2048 + 8 * unit by omega]
    simp only [Std.ExtHashMap.sep_assoc]
  refine ⟨ws', hlen, ?_⟩
  rw [hsplit]
  have htot : ((array64 work hdr ⋆ array64 (work + BitVec.ofNat 64 (8 * 2048)) pool ⋆
      array64 (work + BitVec.ofNat 64 (8 * (2048 + 2 * unit))) tmon ⋆
      array64 (work + BitVec.ofNat 64 (8 * (2048 + 3 * unit))) tcoef ⋆
      array64 (work + BitVec.ofNat 64 (8 * (2048 + 4 * unit))) tmpMon ⋆
      array64 (work + BitVec.ofNat 64 (8 * (2048 + 5 * unit))) tmpCoef ⋆
      array64 (work + BitVec.ofNat 64 (8 * (2048 + 6 * unit))) ix ⋆
      array64 (work + BitVec.ofNat 64 (8 * (2048 + 7 * unit))) ix2) ⋆
      (array64 (work + BitVec.ofNat 64 (8 * (2048 + 8 * unit))) tail ⋆ R)) m :=
    sep_iff.mpr ⟨m1, m2, hdisj, hunion, hsep, hm2⟩
  simp only [Std.ExtHashMap.sep_assoc] at htot ⊢
  exact htot

private theorem bv64_unit_of_wwords {wwords : BitVec 64} {wlen : Nat}
    (hwsL : wlen = wwords.toNat) (hw2560 : 2560 ≤ wlen) (hws58 : wlen < 2 ^ 58) :
    let unit := (wwords - 2048#64) >>> (3 : Nat)
    unit.toNat = (wlen - 2048) / 8 ∧ 64 ≤ unit.toNat ∧ 2048 + 8 * unit.toNat ≤ wlen := by
  intro unit
  have hu : unit.toNat = (wlen - 2048) / 8 := by
    dsimp only [unit]
    rw [BitVec.toNat_ushiftRight,
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr
        (by rw [show (2048#64 : BitVec 64).toNat = 2048 from rfl]; omega)),
      show (2048#64 : BitVec 64).toNat = 2048 from rfl,
      Nat.shiftRight_eq_div_pow]; omega
  exact ⟨hu, by omega, by omega⟩

/-! ## 2. Pure Stack-Setup Helpers -/

private theorem bv64_reset_sp0 {unit : Nat} {hdr pool tmon tcoef : List (BitVec 64)}
    (hhL : hdr.length = 2048) (hwf : Bv64StateWf unit hdr pool tmon tcoef)
    (hideal : Bv64IdealSound hdr pool tmon tcoef) :
    let hdr' := hdr.set 2 0#64
    Bv64StateWf unit hdr' pool tmon tcoef ∧
    Bv64IdealSound hdr' pool tmon tcoef ∧
    hdr'.getD 2 0#64 = 0#64 ∧
    hdr'.getD 3 0#64 = hdr.getD 3 0#64 ∧
    hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
    (∀ h < (hdr.getD 3 0#64).toNat, ∀ ctx, bv64HypDen ctx hdr' pool tmon tcoef h =
      bv64HypDen ctx hdr pool tmon tcoef h) := by
  intro hdr'
  have hg2 : hdr'.getD 2 0#64 = 0#64 := bv64_getD_set_self _ _ _ (by omega)
  have hgOth : ∀ u, u ≠ 2 → hdr'.getD u 0#64 = hdr.getD u 0#64 := fun u hu =>
    bv64_getD_set_ne _ _ _ _ (by omega)
  have hwf' : Bv64StateWf unit hdr' pool tmon tcoef :=
    ⟨by rw [hgOth 0 (by omega)]; exact hwf.1, by rw [hgOth 0 (by omega)]; exact hwf.2.1, hwf.2.2.1,
     by rw [hgOth 1 (by omega)]; exact hwf.2.2.2.1, by rw [hg2]; decide,
     by rw [hgOth 3 (by omega)]; exact hwf.2.2.2.2.2.1,
     by rw [hgOth 4 (by omega)]; exact hwf.2.2.2.2.2.2.1,
     fun k hk => by
         rw [hgOth 0 (by omega)]; rw [hgOth 1 (by omega)] at hk;
         exact hwf.2.2.2.2.2.2.2.1 k hk,
     fun s hs => by rw [hg2] at hs; simp at hs,
     fun h hh => by
       rw [hgOth 3 (by omega)] at hh; rw [hgOth (256 + h) (by omega), hgOth (512 + h) (by omega),
         hgOth 1 (by omega)]; exact hwf.2.2.2.2.2.2.2.2.2.1 h hh,
     fun t ht => by
       rw [hgOth 4 (by omega)] at ht; rw [hgOth (768 + t) (by omega), hgOth (1280 + t) (by omega),
         hgOth 1 (by omega)]; exact hwf.2.2.2.2.2.2.2.2.2.2 t ht⟩
  have hhyp : ∀ h < (hdr.getD 3 0#64).toNat, ∀ ctx,
      bv64HypDen ctx hdr' pool tmon tcoef h = bv64HypDen ctx hdr pool tmon tcoef h := fun h _ ctx =>
          by
    unfold bv64HypDen; rw [hgOth (256 + h) (by omega), hgOth (512 + h) (by omega)]
  have hideal' : Bv64IdealSound hdr' pool tmon tcoef := fun ctx hhyps => by
    have h0 : ∀ h < (hdr.getD 3 0#64).toNat, bv64HypDen ctx hdr pool tmon tcoef h = 0#64 :=
        fun h hh => by
      rw [← hhyp h hh ctx]; exact hhyps h (by rw [hgOth 3 (by omega)]; exact hh)
    refine ⟨fun s hs => by rw [hg2] at hs; simp at hs, fun t ht => ?_⟩
    rw [hgOth 4 (by omega)] at ht
    unfold bv64StepDen; rw [hgOth (768 + t) (by omega), hgOth (1280 + t) (by omega)]
    exact (hideal ctx h0).2 t ht
  exact ⟨hwf', hideal', hg2, hgOth 3 (by omega), hgOth 4 (by omega), hhyp⟩

private theorem bv64_setup_sub2 {unit : Nat} {hdr pool tmon tcoef : List (BitVec 64)}
    {b0 len0 b1 len1 id0 id1 : BitVec 64}
    (hhL : hdr.length = 2048) (hwf : Bv64StateWf unit hdr pool tmon tcoef)
    (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (hb0 : b0.toNat + len0.toNat ≤ (hdr.getD 1 0#64).toNat)
    (hb1 : b1.toNat + len1.toNat ≤ (hdr.getD 1 0#64).toNat)
    (hi0 : id0 = 0#64 ∨ id0 = 1#64) (hi1 : id1 = 0#64 ∨ id1 = 1#64)
    (hs0 : ∀ ctx, (∀ h < (hdr.getD 3 0#64).toNat, bv64HypDen ctx hdr pool tmon tcoef h = 0#64) →
      id0 = 1#64 → polyDenA ctx pool (polySlice tmon tcoef b0.toNat len0.toNat) = 0#64)
    (hs1 : ∀ ctx, (∀ h < (hdr.getD 3 0#64).toNat, bv64HypDen ctx hdr pool tmon tcoef h = 0#64) →
      id1 = 1#64 → polyDenA ctx pool (polySlice tmon tcoef b1.toNat len1.toNat) = 0#64) :
    let hdr' := ((((((hdr.set 65 b1).set 129 len1).set 193 id1).set 64 b0).set 128 len0).set
      192 id0).set 2 2#64
    Bv64StateWf unit hdr' pool tmon tcoef ∧
    Bv64IdealSound hdr' pool tmon tcoef ∧
    hdr'.getD 2 0#64 = 2#64 ∧
    hdr'.getD 3 0#64 = hdr.getD 3 0#64 ∧
    (∀ ctx, bv64StkDen ctx hdr' pool tmon tcoef 0 =
      polyDenA ctx pool (polySlice tmon tcoef b0.toNat len0.toNat)) ∧
    (∀ ctx, bv64StkDen ctx hdr' pool tmon tcoef 1 =
      polyDenA ctx pool (polySlice tmon tcoef b1.toNat len1.toNat)) := by
  intro hdr'
  have hg2 : hdr'.getD 2 0#64 = 2#64 := bv64_getD_set_self _ _ _ (by simp [hhL])
  have hg64 : hdr'.getD 64 0#64 = b0 := by
    dsimp only [hdr']; rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_self _ _ _ (by simp [hhL])]
  have hg128 : hdr'.getD 128 0#64 = len0 := by
    dsimp only [hdr']; rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by simp [hhL])]
  have hg192 : hdr'.getD 192 0#64 = id0 := by
    dsimp only [hdr']; rw [bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by simp [hhL])]
  have hg65 : hdr'.getD 65 0#64 = b1 := by
    dsimp only [hdr']; rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by simp [hhL])]
  have hg129 : hdr'.getD 129 0#64 = len1 := by
    dsimp only [hdr']; rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_self _ _ _ (by simp [hhL])]
  have hg193 : hdr'.getD 193 0#64 = id1 := by
    dsimp only [hdr']; rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by simp [hhL])]
  have hgOth : ∀ u, u ≠ 2 → u ≠ 64 → u ≠ 65 → u ≠ 128 → u ≠ 129 → u ≠ 192 → u ≠ 193 →
      hdr'.getD u 0#64 = hdr.getD u 0#64 := fun u h2 h64 h65 h128 h129 h192 h193 => by
    dsimp only [hdr']; rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega)]
  have hwf' : Bv64StateWf unit hdr' pool tmon tcoef := by
    refine ⟨by
        rw [hgOth 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)]; exact hwf.1,
      by rw [hgOth 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)];
          exact hwf.2.1,
      hwf.2.2.1,
      by rw [hgOth 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)];
          exact hwf.2.2.2.1,
      by rw [hg2]; decide,
      by rw [hgOth 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)];
          exact hwf.2.2.2.2.2.1,
      by rw [hgOth 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)];
          exact hwf.2.2.2.2.2.2.1,
      fun k hk => by
        rw [hgOth 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        rw [hgOth 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega)] at hk
        exact hwf.2.2.2.2.2.2.2.1 k hk,
      fun s hs => by
        rw [hg2] at hs; rw [hgOth 1 (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega)]
        have hs2 : s = 0 ∨ s = 1 := by simp at hs; omega
        rcases hs2 with rfl | rfl
        · rw [Nat.add_zero, Nat.add_zero, Nat.add_zero, hg64, hg128, hg192]; exact ⟨hb0, hi0⟩
        · rw [show 64 + 1 = 65 from rfl, show 128 + 1 = 129 from rfl, show 192 + 1 = 193 from rfl,
            hg65, hg129, hg193]; exact ⟨hb1, hi1⟩,
      fun h hh => by
        rw [hgOth 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega)] at hh
        rw [hgOth (256 + h) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega),
          hgOth (512 + h) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega),
          hgOth 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact hwf.2.2.2.2.2.2.2.2.2.1 h hh,
      fun t ht => by
        rw [hgOth 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega)] at ht
        rw [hgOth (768 + t) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega),
          hgOth (1280 + t) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega),
          hgOth 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact hwf.2.2.2.2.2.2.2.2.2.2 t ht⟩
  have hideal' : Bv64IdealSound hdr' pool tmon tcoef := fun ctx hhyps => by
    have h0 : ∀ h < (hdr.getD 3 0#64).toNat, bv64HypDen ctx hdr pool tmon tcoef h = 0#64 :=
        fun h hh => by
      have h1 := hhyps h (by
          rw [hgOth 3 (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)]; exact hh)
      unfold bv64HypDen at h1 ⊢
      rwa [hgOth (256 + h) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega),
        hgOth (512 + h) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega)] at h1
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hg2] at hs
      have hs2 : s = 0 ∨ s = 1 := by simp at hs; omega
      rcases hs2 with rfl | rfl
      · unfold bv64StkDen; simp only [Nat.add_zero] at hid ⊢
        rw [hg192] at hid; rw [hg64, hg128]; exact hs0 ctx h0 hid
      · unfold bv64StkDen; rw [show 192 + 1 = 193 from rfl, hg193] at hid
        rw [show 64 + 1 = 65 from rfl, show 128 + 1 = 129 from rfl, hg65, hg129]
        exact hs1 ctx h0 hid
    · rw [hgOth 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)] at ht
      unfold bv64StepDen
      rw [hgOth (768 + t) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega),
        hgOth (1280 + t) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega)]
      exact (hideal ctx h0).2 t ht
  exact ⟨hwf', hideal', hg2,
    hgOth 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    fun ctx => by unfold bv64StkDen; simp only [Nat.add_zero, hg64, hg128],
    fun ctx => by
        unfold bv64StkDen; rw [show 64 + 1 = 65 from rfl, show 128 + 1 = 129 from rfl,
        hg65, hg129]⟩

private theorem bv64_extends_trans {h0 p0 tm0 tc0 h1 p1 tm1 tc1 h2 p2 tm2 tc2 : List (BitVec 64)}
    (e1 : Bv64Extends h0 p0 tm0 tc0 h1 p1 tm1 tc1)
    (e2 : Bv64Extends h1 p1 tm1 tc1 h2 p2 tm2 tc2) :
    Bv64Extends h0 p0 tm0 tc0 h2 p2 tm2 tc2 :=
  bv64Extends_trans e1 e2

private theorem bv64_extends_set2 {h0 p0 tm0 tc0 h1 p1 tm1 tc1 : List (BitVec 64)}
    (e1 : Bv64Extends h0 p0 tm0 tc0 h1 p1 tm1 tc1) (v : BitVec 64) :
    Bv64Extends h0 p0 tm0 tc0 (h1.set 2 v) p1 tm1 tc1 := by
  have hg : ∀ u, u ≠ 2 → (h1.set 2 v).getD u 0#64 = h1.getD u 0#64 := fun u hu =>
    bv64_getD_set_ne _ _ _ _ (by omega)
  refine ⟨by rw [hg 0 (by omega)]; exact e1.1, by rw [hg 1 (by omega)]; exact e1.2.1,
    e1.2.2.1, e1.2.2.2.1, e1.2.2.2.2.1,
    by rw [hg 3 (by omega)]; exact e1.2.2.2.2.2.1,
    by rw [hg 4 (by omega)]; exact e1.2.2.2.2.2.2.1,
    fun h hh => by
      rw [hg (256 + h) (by omega), hg (512 + h) (by omega)]; exact e1.2.2.2.2.2.2.2.1 h hh,
    fun t ht => by
      rw [hg (768 + t) (by omega), hg (1280 + t) (by omega)]; exact e1.2.2.2.2.2.2.2.2 t ht⟩

private theorem bv64_extends_sub2 {h0 p0 tm0 tc0 h1 p1 tm1 tc1 : List (BitVec 64)}
    {b0 len0 b1 len1 id0 id1 : BitVec 64}
    (e1 : Bv64Extends h0 p0 tm0 tc0 h1 p1 tm1 tc1) :
    Bv64Extends h0 p0 tm0 tc0
      (((((((h1.set 65 b1).set 129 len1).set 193 id1).set 64 b0).set 128 len0).set
        192 id0).set 2 2#64) p1 tm1 tc1 := by
  have hg : ∀ u, u ≠ 2 → u ≠ 64 → u ≠ 65 → u ≠ 128 → u ≠ 129 → u ≠ 192 → u ≠ 193 →
      (((((((h1.set 65 b1).set 129 len1).set 193 id1).set 64 b0).set 128 len0).set
        192 id0).set 2 2#64).getD u 0#64 = h1.getD u 0#64 := fun u _ _ _ _ _ _ _ => by
    rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega)]
  refine ⟨by
      rw [hg 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)];
      exact e1.1,
    by rw [hg 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)];
        exact e1.2.1,
    e1.2.2.1, e1.2.2.2.1, e1.2.2.2.2.1,
    by rw [hg 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)];
        exact e1.2.2.2.2.2.1,
    by rw [hg 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)];
        exact e1.2.2.2.2.2.2.1,
    fun h hh => by
      rw [hg (256 + h) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hg (512 + h) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact e1.2.2.2.2.2.2.2.1 h hh,
    fun t ht => by
      rw [hg (768 + t) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hg (1280 + t) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact e1.2.2.2.2.2.2.2.2 t ht⟩

/-! ## 3. Helper WP Proofs (`eval_diff`, `check_cert_eq`, `check_cert_unsat`) -/

/-- `crp_bv64_eval_diff` satisfies `bv64EvalDiffSpec`. -/
public theorem crp_bv64_eval_diff_wp (Γ : Env)
    (hEval : Γ.Has "crp_bv64_eval_rpn" bv64EvalRpnSpec)
    (hAdd : Γ.Has "crp_bv64_op_addsub" bv64OpAddSubSpec) :
    ∀ xs m Q X, bv64EvalDiffSpec xs m Q X → Func.wp Γ crp_bv64_eval_diff_body xs m Q X := by
  rintro ⟨prob, pwords, work, unit, pos, ⟨⟩⟩ mem Q X
    ⟨hdr0, pool0, tmon0, tcoef0, tmpM0, tmpC0, ix0, ix20, ps, R, hm, hpsL, hps58, hsp0, hwf0,
      hideal0, hQ⟩
  unfold Func.wp crp_bv64_eval_diff_body
  sym =>
    fsteps_nogrp
    · tactic => exact hQ 0#64 _ _ _ _ _ _ _ _ mem hm (fun h => absurd rfl h)
    · tactic => exact hQ 0#64 _ _ _ _ _ _ _ _ mem hm (fun h => absurd rfl h)
    · ftactic =>
        rename_i hcPos0
        have hcL0 := hc
        have hpos0Lt : pos.toNat < ps.length := by omega
        have hpos0Idx : (pos * 8#64).toNat / 8 = pos.toNat := bv64_mul8_div8 pos (by omega)
        generalize hl0V : ps[(pos * 8#64).toNat / 8]'(by omega) = l0 at ⊢
        have hl0Eq : l0 = ps[pos.toNat]'hpos0Lt := hl0V.symm.trans (by congr 1)
        have hl0Fit : pos.toNat + 1 + l0.toNat ≤ ps.length := by
          have h1 : (1 : BitVec 64).toNat = 1 := rfl
          have hidxP : pos.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = (pos * 8#64).toNat / 8 := by
            rw [BitVec.toNat_mul]; rfl
          simp only [h1, hidxP, hl0V] at hcL0; omega
        have hspA := array64_split prob ps (pos.toNat + 1) (by omega) (by omega)
        have hptrA : prob + (pos + 1#64) * 8#64 =
            prob + BitVec.ofNat 64 (8 * (pos.toNat + 1)) := by
          congr 1; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul,
            bv64_add_toNat pos 1#64 (by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega),
            show (1#64 : BitVec 64).toNat = 1 from rfl,
            show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hwmE0 : (Bv64WorkMem work unit.toNat hdr0 pool0 tmon0 tcoef0 tmpM0 tmpC0 ix0 ix20 ⋆
            array64 (prob + (pos + 1#64) * 8#64) (ps.drop (pos.toNat + 1)) ⋆
            (array64 prob (ps.take (pos.toNat + 1)) ⋆ R)) mem := by
          rw [hptrA]; have h := hm; rw [hspA] at h; framecalc using h
      fcall hEval using hwmE0
      rename_i r0 hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b m1 heval0
      ftactic =>
        have hwm1 : (Bv64WorkMem work unit.toNat hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b ⋆
            array64 prob ps ⋆ R) m1 := by
          rw [hspA]; rw [hptrA] at hm; framecalc using hm
        clear hm hwmE0
      fsteps_nogrp
      · tactic => exact hQ 0#64 _ _ _ _ _ _ _ _ m1 hwm1 (fun h => absurd rfl h)
      · ftactic =>
          obtain ⟨hwf1, hideal1, hext1, hstk1⟩ := heval0 hc
          obtain ⟨hh1L, hp1L, htm1L, htc1L, htmpM1L, htmpC1L, hix1aL, hix1bL, hu64, hu58,
            hsep1⟩ := bv64WorkMem_to_sep (m := m1) (by framecalc using hwm1)
          clear hwm1
        fsteps_nogrp
        · tactic =>
            have hwm := bv64WorkMem_of_sep hh1L hp1L htm1L htc1L htmpM1L htmpC1L hix1aL hix1bL
              hu64 hu58 hsep1
            rw [← sep_assoc] at hwm
            exact hQ 0#64 _ _ _ _ _ _ _ _ m1 hwm (fun h => absurd rfl h)
        · tactic =>
            rename_i mR pkR hpkR _ _
            have hsep : (array64 work pkR ⋆ array64 (bv64PtrPool work) pool1 ⋆
                array64 (bv64PtrTmon work unit) tm1 ⋆ array64 (bv64PtrTcoef work unit) tc1 ⋆
                array64 (bv64PtrTmpMon work unit) tmpM1 ⋆ array64 (bv64PtrTmpCoef work unit) tmpC1 ⋆
                array64 (bv64PtrIx work unit) ix1a ⋆ array64 (bv64PtrIx2 work unit) ix1b ⋆
                (array64 prob ps ⋆ R)) mR := by framecalc
            have hwm := bv64WorkMem_of_sep (by rw [hpkR]; simp [hh1L]) hp1L htm1L htc1L htmpM1L
              htmpC1L hix1aL hix1bL hu64 hu58 hsep
            rw [← sep_assoc] at hwm
            exact hQ 0#64 _ _ _ _ _ _ _ _ mR hwm (fun h => absurd rfl h)
        · tactic =>
            rename_i mR pkR hpkR _ _ _
            have hsep : (array64 work pkR ⋆ array64 (bv64PtrPool work) pool1 ⋆
                array64 (bv64PtrTmon work unit) tm1 ⋆ array64 (bv64PtrTcoef work unit) tc1 ⋆
                array64 (bv64PtrTmpMon work unit) tmpM1 ⋆ array64 (bv64PtrTmpCoef work unit) tmpC1 ⋆
                array64 (bv64PtrIx work unit) ix1a ⋆ array64 (bv64PtrIx2 work unit) ix1b ⋆
                (array64 prob ps ⋆ R)) mR := by framecalc
            have hwm := bv64WorkMem_of_sep (by rw [hpkR]; simp [hh1L]) hp1L htm1L htc1L htmpM1L
              htmpC1L hix1aL hix1bL hu64 hu58 hsep
            rw [← sep_assoc] at hwm
            exact hQ 0#64 _ _ _ _ _ _ _ _ mR hwm (fun h => absurd rfl h)
        · ftactic =>
            rename_i hcSp1 mR pkR hpkR _ _ hcPos1
            have hcL1 := hc
            have hsp1 : hdr1.getD 2 0#64 = 1#64 := by
              rw [← bv64_getElem_getD0 hdr1 (by omega : 16 / 8 < hdr1.length) rfl]; exact hcSp1
            have hpkR' : pkR = hdr1.set 2 0#64 := hpkR
            have hwmR : (Bv64WorkMem work unit.toNat pkR pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b ⋆
                (array64 prob ps ⋆ R)) mR :=
              bv64WorkMem_of_sep (by rw [hpkR']; simp [hh1L]) hp1L htm1L htc1L htmpM1L htmpC1L
                hix1aL hix1bL hu64 hu58 (by framecalc)
            obtain ⟨hwfR, hidealR, hspR, _, _, _⟩ := bv64_reset_sp0 hh1L hwf1 hideal1
            rw [← hpkR'] at hwfR hidealR hspR
            have hpos1Eq : (pos + 1#64 + l0).toNat = pos.toNat + 1 + l0.toNat := by
              rw [bv64_add_toNat _ l0 (by
                rw [bv64_add_toNat pos 1#64 (by
                    rw [show (1#64 : BitVec 64).toNat = 1 from rfl];
                    omega),
                  show (1#64 : BitVec 64).toNat = 1 from rfl]; omega),
                bv64_add_toNat pos 1#64 (by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega)]
              rfl
            have hpos1Lt : pos.toNat + 1 + l0.toNat < ps.length := by
              have h1 : (1 : BitVec 64).toNat = 1 := rfl; simp only [h1] at hcPos1; omega
            have hpos1Idx : ((pos + 1#64 + l0) * 8#64).toNat / 8 = pos.toNat + 1 + l0.toNat := by
              rw [bv64_mul8_div8 _ (by rw [hpos1Eq]; omega), hpos1Eq]
            generalize hl1V : ps[((pos + 1#64 + l0) * 8#64).toNat / 8]'(by omega) = l1 at ⊢
            have hl1Eq : l1 = ps[pos.toNat + 1 + l0.toNat]'hpos1Lt := hl1V.symm.trans (by congr 1)
            have hl1Fit : pos.toNat + 1 + l0.toNat + 1 + l1.toNat ≤ ps.length := by
              have h1 : (1 : BitVec 64).toNat = 1 := rfl
              have hidxP : (pos.toNat + 1 + l0.toNat) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 =
                  ((pos + 1#64 + l0) * 8#64).toNat / 8 := by rw [hpos1Idx]; omega
              simp only [h1, hidxP, hl1V] at hcL1; omega
            have hspB := array64_split prob ps (pos.toNat + 1 + l0.toNat + 1) (by omega) (by omega)
            have hptrB : prob + (pos + 1#64 + l0 + 1#64) * 8#64 =
                prob + BitVec.ofNat 64 (8 * (pos.toNat + 1 + l0.toNat + 1)) := by
              congr 1; apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul,
                bv64_add_toNat _ 1#64 (by
                    rw [hpos1Eq, show (1#64 : BitVec 64).toNat = 1 from rfl];
                    omega),
                hpos1Eq, show (1#64 : BitVec 64).toNat = 1 from rfl,
                show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            have hwmE1 : (Bv64WorkMem work unit.toNat pkR pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b ⋆
                array64 (prob + (pos + 1#64 + l0 + 1#64) * 8#64)
                  (ps.drop (pos.toNat + 1 + l0.toNat + 1)) ⋆
                (array64 prob (ps.take (pos.toNat + 1 + l0.toNat + 1)) ⋆ R)) mR := by
              rw [hptrB]; rw [hspB] at hwmR; framecalc using hwmR
            clear hwmR hsep1
          fcall hEval using hwmE1
          rename_i r1 hdr2 pool2 tm2 tc2 tmpM2 tmpC2 ix2a ix2b m2 heval1
          ftactic =>
            have hwm2 : (Bv64WorkMem work unit.toNat hdr2 pool2 tm2 tc2 tmpM2 tmpC2 ix2a ix2b ⋆
                array64 prob ps ⋆ R) m2 := by
              rw [hspB]; rw [hptrB] at hm; framecalc using hm
            clear hm hwmE1
          fsteps_nogrp
          · tactic => exact hQ 0#64 _ _ _ _ _ _ _ _ m2 hwm2 (fun h => absurd rfl h)
          · ftactic =>
              obtain ⟨hwf2, hideal2, hext2, hstk2⟩ := heval1 hc
              obtain ⟨hh2L, hp2L, htm2L, htc2L, htmpM2L, htmpC2L, hix2aL, hix2bL, _, _, hsep2⟩ :=
                bv64WorkMem_to_sep (m := m2) (by framecalc using hwm2)
              clear hwm2
            fsteps_nogrp
            · tactic =>
                have hwm := bv64WorkMem_of_sep hh2L hp2L htm2L htc2L htmpM2L htmpC2L hix2aL hix2bL
                  hu64 hu58 hsep2
                rw [← sep_assoc] at hwm
                exact hQ 0#64 _ _ _ _ _ _ _ _ m2 hwm (fun h => absurd rfl h)
            · ftactic =>
                rename_i pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ _ pk4 hpk4 _ _ _ pk5 hpk5 _ _
                  _ pk6 hpk6 _ _ m3 pk7 hpk7 _ _
                have hsp2 : hdr2.getD 2 0#64 = 1#64 := by
                  rw [← bv64_getElem_getD0 hdr2 (by omega : 16 / 8 < hdr2.length) rfl]; exact hc
                have hpk1' : pk1 = hdr2.set 65 (hdr2.getD 64 0#64) := by
                  rw [hpk1, bv64_getElem_getD0 hdr2 (by omega) rfl]
                have hg128_pk1 : pk1[128]'(by rw [hpk1']; simp [hh2L]) = hdr2.getD 128 0#64 := by
                  rw [bv64_getElem_getD0 pk1 (by rw [hpk1']; simp [hh2L]) rfl, hpk1',
                    bv64_getD_set_ne _ _ _ _ (by omega)]
                have hpk7' : pk7 = ((((((hdr2.set 65 (hdr2.getD 64 0#64)).set 129
                    (hdr2.getD 128 0#64)).set 193 0#64).set 64 (hdr1.getD 64 0#64)).set
                    128 (hdr1.getD 128 0#64)).set 192 0#64).set 2 2#64 := by
                  rw [hpk7, hpk6, hpk5, hpk4, hpk3, hpk2, hg128_pk1, hpk1',
                    bv64_getElem_getD0 hdr1 (by omega) rfl, bv64_getElem_getD0 hdr1 (by omega) rfl]
                have hwmS : (Bv64WorkMem work unit.toNat pk7 pool2 tm2 tc2 tmpM2 tmpC2 ix2a ix2b ⋆
                    (array64 prob ps ⋆ R)) m3 :=
                  bv64WorkMem_of_sep (by rw [hpk7']; simp [hh2L]) hp2L htm2L htc2L htmpM2L htmpC2L
                    hix2aL hix2bL hu64 hu58 (by framecalc)
                have hb0Bnd : (hdr1.getD 64 0#64).toNat + (hdr1.getD 128 0#64).toNat ≤
                    (hdr2.getD 1 0#64).toNat := by
                  have h1 := (hwf1.2.2.2.2.2.2.2.2.1 0 (by rw [hsp1]; decide)).1
                  simp only [Nat.add_zero] at h1
                  have h2 := hext2.2.1; rw [hpkR', bv64_getD_set_ne _ _ _ _ (by omega)] at h2; omega
                have hb1Bnd : (hdr2.getD 64 0#64).toNat + (hdr2.getD 128 0#64).toNat ≤
                    (hdr2.getD 1 0#64).toNat := by
                  have h1 := (hwf2.2.2.2.2.2.2.2.2.1 0 (by rw [hsp2]; decide)).1
                  simpa only [Nat.add_zero] using h1
                obtain ⟨hwfS, hidealS, hspS, _, hstkS0, hstkS1⟩ :=
                  bv64_setup_sub2 hh2L hwf2 hideal2 hb0Bnd hb1Bnd (Or.inl rfl) (Or.inl rfl)
                    (fun _ _ h => absurd h (by decide)) (fun _ _ h => absurd h (by decide))
                rw [← hpk7'] at hwfS hidealS hspS hstkS0 hstkS1
                clear hsep2
              fcall hAdd using hwmS
              rename_i rS hdr3 tm3 tc3 tmpM3 tmpC3 ix3a ix3b m4 hsubP
              fsteps_nogrp
              tactic =>
                refine hQ rS hdr3 pool2 tm3 tc3 tmpM3 tmpC3 ix3a ix3b m4 (by framecalc using hm)
                  fun hrS => ?_
                obtain ⟨_, hwf3, hideal3, hext3, hsp3, _, _, hsubDen⟩ := hsubP hrS
                have hext02 : Bv64Extends hdr0 pool0 tmon0 tcoef0 hdr2 pool2 tm2 tc2 :=
                  bv64_extends_trans (by rw [hpkR']; exact bv64_extends_set2 hext1 0#64) hext2
                have hext0S : Bv64Extends hdr0 pool0 tmon0 tcoef0 pk7 pool2 tm2 tc2 := by
                  rw [hpk7']; exact bv64_extends_sub2 hext02
                have hsp3Eq : hdr3.getD 2 0#64 = 1#64 := by
                  apply BitVec.eq_of_toNat_eq; rw [hsp3, hspS]; decide
                refine ⟨hwf3, hideal3, bv64_extends_trans hext0S hext3, hsp3Eq, fun ctx => ?_⟩
                have hd := hsubDen ctx; rw [hspS] at hd
                simp only [show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.sub_self,
                  show 2 - 1 = 1 from rfl] at hd
                have hd' : bv64StkDen ctx hdr3 pool2 tm3 tc3 0 =
                    bv64StkDen ctx pk7 pool2 tm2 tc2 0 - bv64StkDen ctx pk7 pool2 tm2 tc2 1 := by
                  split at hd
                  · exact hd
                  · rename_i hne; exact absurd (by decide) hne
                rw [hd', hstkS0 ctx, hstkS1 ctx]
                have hlhsEq : polyDenA ctx pool2 (polySlice tm2 tc2 (hdr1.getD 64 0#64).toNat
                    (hdr1.getD 128 0#64).toNat) =
                    denoteHeadExprK ctx (wordStream (ps.drop pos.toNat)) := by
                  have h1 := bv64Extends_polyDenA hwfR hp1L hp2L htm1L htm2L htc1L htc2L
                    hext2 hwf2 (by
                      rw [hpkR', bv64_getD_set_ne _ _ _ _ (by omega)]
                      have h := (hwf1.2.2.2.2.2.2.2.2.1 0 (by rw [hsp1]; decide)).1
                      simpa only [Nat.add_zero] using h) ctx
                  rw [h1]
                  have hs := (hstk1 rfl).2 ctx; rw [hsp1, hsp0] at hs
                  simp only [show (1#64 : BitVec 64).toNat = 1 from rfl,
                    show (0#64 : BitVec 64).toNat = 0 from rfl, bv64StkList] at hs
                  change bv64StkDen ctx hdr1 pool1 tm1 tc1 0 = _
                  rw [denoteHeadExprK_wordStream ctx ps pos.toNat hpos0Lt, ← hl0Eq]
                  unfold denoteExprK; rw [← hs]
                have hrhsEq : polyDenA ctx pool2 (polySlice tm2 tc2 (hdr2.getD 64 0#64).toNat
                    (hdr2.getD 128 0#64).toNat) =
                    denoteHeadExprK ctx (skipOneExprK (wordStream (ps.drop pos.toNat))) := by
                  have hs := (hstk2 rfl).2 ctx; rw [hsp2, hspR] at hs
                  simp only [show (1#64 : BitVec 64).toNat = 1 from rfl,
                    show (0#64 : BitVec 64).toNat = 0 from rfl, bv64StkList] at hs
                  change bv64StkDen ctx hdr2 pool2 tm2 tc2 0 = _
                  rw [skipOneExprK_wordStream ps pos.toNat hpos0Lt, ← hl0Eq,
                    denoteHeadExprK_wordStream ctx ps (pos.toNat + 1 + l0.toNat) hpos1Lt, ← hl1Eq]
                  unfold denoteExprK; rw [← hs]
                rw [hlhsEq, hrhsEq]

private theorem bv64_cert_eq_finish {unit : Nat}
    {hdr0 pool0 tm0 tc0 pkR hdr1 pool1 tm1 tc1 pk4 hdr2 tm2 tc2 : List (BitVec 64)}
    (hp0L : pool0.length = 2 * unit) (hp1L : pool1.length = 2 * unit)
    (htm0L : tm0.length = unit) (htm1L : tm1.length = unit)
    (htc0L : tc0.length = unit) (htc1L : tc1.length = unit)
    (hwf0 : Bv64StateWf unit hdr0 pool0 tm0 tc0)
    (hwfR : Bv64StateWf unit pkR pool0 tm0 tc0)
    (hwf1 : Bv64StateWf unit hdr1 pool1 tm1 tc1)
    (hideal1 : Bv64IdealSound hdr1 pool1 tm1 tc1)
    (hext1 : Bv64Extends pkR pool0 tm0 tc0 hdr1 pool1 tm1 tc1)
    (hpkR' : pkR = hdr0.set 2 0#64)
    (hsp0 : hdr0.getD 2 0#64 = 1#64) (hnhR : pkR.getD 3 0#64 = hdr0.getD 3 0#64)
    (hhypR : ∀ h < (hdr0.getD 3 0#64).toNat, ∀ ctx,
      bv64HypDen ctx pkR pool0 tm0 tc0 h = bv64HypDen ctx hdr0 pool0 tm0 tc0 h)
    (hsp1 : hdr1.getD 2 0#64 = 1#64) (hid1 : hdr1.getD 192 0#64 = 1#64)
    (hspS : pk4.getD 2 0#64 = 2#64) (hlen0 : hdr2.getD 128 0#64 = 0#64)
    (hstkS0 : ∀ ctx, bv64StkDen ctx pk4 pool1 tm1 tc1 0 =
      polyDenA ctx pool1 (polySlice tm1 tc1 (hdr1.getD 64 0#64).toNat (hdr1.getD 128 0#64).toNat))
    (hstkS1 : ∀ ctx, bv64StkDen ctx pk4 pool1 tm1 tc1 1 =
      polyDenA ctx pool1 (polySlice tm1 tc1 (hdr0.getD 64 0#64).toNat (hdr0.getD 128 0#64).toNat))
    (hsubFDen : ∀ ctx, bv64StkDen ctx hdr2 pool1 tm2 tc2 ((pk4.getD 2 0#64).toNat - 2) =
      if (1 : Val i64) ≠ 0#64 then
        bv64StkDen ctx pk4 pool1 tm1 tc1 ((pk4.getD 2 0#64).toNat - 2) -
          bv64StkDen ctx pk4 pool1 tm1 tc1 ((pk4.getD 2 0#64).toNat - 1)
      else
        bv64StkDen ctx pk4 pool1 tm1 tc1 ((pk4.getD 2 0#64).toNat - 2) +
          bv64StkDen ctx pk4 pool1 tm1 tc1 ((pk4.getD 2 0#64).toNat - 1)) :
    ∀ ctx : Context (BitVec 64),
      (∀ h < (hdr0.getD 3 0#64).toNat, bv64HypDen ctx hdr0 pool0 tm0 tc0 h = 0#64) →
      bv64StkDen ctx hdr0 pool0 tm0 tc0 0 = 0#64 := by
  intro ctx hhyps0
  have hhyps1 : ∀ h < (hdr1.getD 3 0#64).toNat, bv64HypDen ctx hdr1 pool1 tm1 tc1 h = 0#64 := by
    intro h hh; rw [hext1.2.2.2.2.2.1, hnhR] at hh
    rw [bv64Extends_hypDen hwfR hp0L hp1L htm0L htm1L htc0L htc1L hext1 hwf1
      (by rw [hnhR]; exact hh) ctx, hhypR h hh ctx]
    exact hhyps0 h hh
  have hcert0 : bv64StkDen ctx hdr1 pool1 tm1 tc1 0 = 0#64 :=
    (hideal1 ctx hhyps1).1 0 (by rw [hsp1]; decide) hid1
  have hdf := hsubFDen ctx; rw [hspS] at hdf
  simp only [show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.sub_self,
    show 2 - 1 = 1 from rfl] at hdf
  have hdf' : bv64StkDen ctx hdr2 pool1 tm2 tc2 0 =
      bv64StkDen ctx pk4 pool1 tm1 tc1 0 - bv64StkDen ctx pk4 pool1 tm1 tc1 1 := by
    split at hdf
    · exact hdf
    · rename_i hne; exact absurd (by decide) hne
  have hz2 : bv64StkDen ctx hdr2 pool1 tm2 tc2 0 = 0#64 := by
    unfold bv64StkDen
    simp only [Nat.add_zero, hlen0, show (0#64 : BitVec 64).toNat = 0 from rfl,
      polySlice_zero, polyDenA]
  rw [hz2, hstkS0 ctx, hstkS1 ctx] at hdf'
  have hc0' : polyDenA ctx pool1 (polySlice tm1 tc1 (hdr1.getD 64 0#64).toNat
      (hdr1.getD 128 0#64).toNat) = 0#64 := hcert0
  rw [hc0'] at hdf'
  have hg0 : polyDenA ctx pool1 (polySlice tm1 tc1 (hdr0.getD 64 0#64).toNat
      (hdr0.getD 128 0#64).toNat) = 0#64 := (bv64_eq_of_sub_eq_zero hdf'.symm).symm
  rw [bv64Extends_polyDenA hwfR hp0L hp1L htm0L htm1L htc0L htc1L hext1 hwf1
    (by rw [hpkR', bv64_getD_set_ne _ _ _ _ (by omega)]
        have h := (hwf0.2.2.2.2.2.2.2.2.1 0 (by rw [hsp0]; decide)).1
        simpa only [Nat.add_zero] using h) ctx] at hg0
  exact hg0

private theorem bv64WorkMem_split_hdr {work : BitVec 64} {unit : Nat}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Bv64WorkMem work unit hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m) :
    hdr.length = 2048 ∧ pool.length = 2 * unit ∧ tmon.length = unit ∧ tcoef.length = unit ∧
    ∃ Rrest : Mem 64 → Prop, (array64 work hdr ⋆ Rrest) m ∧
      ∀ hdr' m', hdr'.length = 2048 → (array64 work hdr' ⋆ Rrest) m' →
        (Bv64WorkMem work unit hdr' pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m' := by
  rcases sep_iff.mp hm with ⟨m1, m2, hd, hu, hwm, hR⟩
  rcases hwm with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hsep⟩
  let tailP : Mem 64 → Prop :=
    array64 (work + BitVec.ofNat 64 (8 * 2048)) pool ⋆
    array64 (work + BitVec.ofNat 64 (8 * (2048 + 2 * unit))) tmon ⋆
    array64 (work + BitVec.ofNat 64 (8 * (2048 + 3 * unit))) tcoef ⋆
    array64 (work + BitVec.ofNat 64 (8 * (2048 + 4 * unit))) tmpMon ⋆
    array64 (work + BitVec.ofNat 64 (8 * (2048 + 5 * unit))) tmpCoef ⋆
    array64 (work + BitVec.ofNat 64 (8 * (2048 + 6 * unit))) ix ⋆
    array64 (work + BitVec.ofNat 64 (8 * (2048 + 7 * unit))) ix2
  have h0 : (array64 work hdr ⋆ (tailP ⋆ R)) m := by
    have ha : ((array64 work hdr ⋆ tailP) ⋆ R) m := by
      refine sep_iff.mpr ⟨m1, m2, hd, hu, ?_, hR⟩
      simp only [tailP, sep_assoc] at hsep ⊢; exact hsep
    simpa only [sep_assoc] using ha
  refine ⟨h1, h2, h3, h4, tailP ⋆ R, h0, fun hdr' m' hh' hm' => ?_⟩
  have ha' : ((array64 work hdr' ⋆ tailP) ⋆ R) m' := by simpa only [sep_assoc] using hm'
  rcases sep_iff.mp ha' with ⟨m1', m2', hd', hu', h1', hR'⟩
  refine sep_iff.mpr ⟨m1', m2', hd', hu', ⟨hh', h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_⟩, hR'⟩
  simp only [tailP, sep_assoc] at h1' ⊢; exact h1'

private theorem bv64WorkMem_split_hptc {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m) :
    hdr.length = 2048 ∧ pool.length = 2 * unit.toNat ∧ tmon.length = unit.toNat ∧
    tcoef.length = unit.toNat ∧ 64 ≤ unit.toNat ∧ 2048 + 8 * unit.toNat < 2 ^ 58 ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 work hdr ⋆ array64 (bv64PtrPool work) pool ⋆
       array64 (bv64PtrTmon work unit) tmon ⋆ array64 (bv64PtrTcoef work unit) tcoef ⋆ Rrest) m ∧
      ∀ m', (array64 work hdr ⋆ array64 (bv64PtrPool work) pool ⋆
          array64 (bv64PtrTmon work unit) tmon ⋆ array64 (bv64PtrTcoef work unit) tcoef ⋆
              Rrest) m' →
        (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hsep⟩ := bv64WorkMem_to_sep hm
  let tailP : Mem 64 → Prop :=
    array64 (bv64PtrTmpMon work unit) tmpMon ⋆
    array64 (bv64PtrTmpCoef work unit) tmpCoef ⋆
    array64 (bv64PtrIx work unit) ix ⋆
    array64 (bv64PtrIx2 work unit) ix2 ⋆ R
  refine ⟨h1, h2, h3, h4, h9, h10, tailP, ?_, fun m' hm' => ?_⟩
  · simp only [tailP, sep_assoc] at hsep ⊢; exact hsep
  · refine bv64WorkMem_of_sep h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ?_
    simp only [tailP, sep_assoc] at hm' ⊢; exact hm'

/-- `crp_bv64_check_cert_eq` satisfies `bv64CheckCertEqSpec`. -/
public theorem crp_bv64_check_cert_eq_wp (Γ : Env)
    (hEval : Γ.Has "crp_bv64_eval_rpn" bv64EvalRpnSpec)
    (hAdd : Γ.Has "crp_bv64_op_addsub" bv64OpAddSubSpec) :
    ∀ xs m Q X, bv64CheckCertEqSpec xs m Q X → Func.wp Γ crp_bv64_check_cert_eq_body xs m Q X := by
  rintro ⟨cert, cwords, work, unit, ⟨⟩⟩ mem Q X
    ⟨hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, cs, R, hm, hcsL, hcs58, hsp0, hwf0,
      hideal0, hQ⟩
  obtain ⟨hh0L, hp0L, htm0L, htc0L, R0, hsep0, hre0⟩ :=
    bv64WorkMem_split_hdr (by rw [sep_assoc] at hm; exact hm)
  clear hm
  unfold Func.wp crp_bv64_check_cert_eq_body
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 pkR hpkR _ hm1
      have hpkR' : pkR = hdr0.set 2 0#64 := hpkR
      have hwmR : (Bv64WorkMem work unit.toNat pkR pool0 tm0 tc0 tmpM0 tmpC0 ix0 ix20 ⋆
          array64 cert cs ⋆ R) m1 := by
        have h := hre0 pkR m1 (by rw [hpkR']; simp [hh0L]) hm1
        rwa [← sep_assoc] at h
      obtain ⟨hwfR, hidealR, hspR, hnhR, _, hhypR⟩ := bv64_reset_sp0 hh0L hwf0 hideal0
      rw [← hpkR'] at hwfR hidealR hspR hnhR hhypR
      clear hsep0 hm1
    fcall hEval using hwmR
    rename_i rC hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b m2 hevalC
    fsteps_nogrp
    · tactic =>
        exact hQ 0#64 _ _ _ _ _ _ _ _ m2 (by simpa only [sep_assoc] using hm)
          (fun h => absurd h (by decide))
    · ftactic =>
        obtain ⟨hwf1, hideal1, hext1, _⟩ := hevalC hc
        obtain ⟨hh1L, hp1L, htm1L, htc1L, R1, hsep1, hre1⟩ := bv64WorkMem_split_hdr hm
        clear hm hwmR
      fsteps_nogrp
      · tactic =>
          have hwm := hre1 hdr1 m2 hh1L hsep1; rw [← sep_assoc] at hwm
          exact hQ 0#64 _ _ _ _ _ _ _ _ m2 hwm (fun h => absurd h (by decide))
      · tactic =>
          have hwm := hre1 hdr1 m2 hh1L hsep1; rw [← sep_assoc] at hwm
          exact hQ 0#64 _ _ _ _ _ _ _ _ m2 hwm (fun h => absurd h (by decide))
      · ftactic =>
          rename_i hcSp1 _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ m3 pk4 hpk4 _ hm3
          have hsp1 : hdr1.getD 2 0#64 = 1#64 := by
            rw [← bv64_getElem_getD0 hdr1 (by omega : 16 / 8 < hdr1.length) rfl]; exact hcSp1
          have hid1 : hdr1.getD 192 0#64 = 1#64 := by
            rw [← bv64_getElem_getD0 hdr1 (by omega : 1536 / 8 < hdr1.length) rfl]; exact hc
          have hpk4' : pk4 = (((hdr1.set 65 (hdr0.getD 64 0#64)).set
              129 (hdr0.getD 128 0#64)).set 193 0#64).set 2 2#64 := by
            rw [hpk4, hpk3, hpk2, hpk1, bv64_getElem_getD0 hdr0 (by omega) rfl,
              bv64_getElem_getD0 hdr0 (by omega) rfl]
          have hpk4Full := hpk4'.trans (bv64_pk4_full hh1L)
          have hwmS : (Bv64WorkMem work unit.toNat pk4 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b ⋆
              (array64 cert cs ⋆ R)) m3 :=
            hre1 pk4 m3 (by rw [hpk4']; simp [hh1L]) hm3
          have hgbBnd : (hdr0.getD 64 0#64).toNat + (hdr0.getD 128 0#64).toNat ≤
              (hdr1.getD 1 0#64).toNat := by
            have h1 := (hwf0.2.2.2.2.2.2.2.2.1 0 (by rw [hsp0]; decide)).1
            simp only [Nat.add_zero] at h1
            have h2 := hext1.2.1; rw [hpkR', bv64_getD_set_ne _ _ _ _ (by omega)] at h2; omega
          have hcbBnd : (hdr1.getD 64 0#64).toNat + (hdr1.getD 128 0#64).toNat ≤
              (hdr1.getD 1 0#64).toNat := by
            have h1 := (hwf1.2.2.2.2.2.2.2.2.1 0 (by rw [hsp1]; decide)).1
            simpa only [Nat.add_zero] using h1
          obtain ⟨hwfS, hidealS, hspS, _, hstkS0, hstkS1⟩ :=
            bv64_setup_sub2 hh1L hwf1 hideal1 hcbBnd hgbBnd (Or.inr hid1) (Or.inl rfl)
              (fun ctx hhyps1 _ => (hideal1 ctx hhyps1).1 0 (by rw [hsp1]; decide) hid1)
              (fun _ _ h => absurd h (by decide))
          rw [← hpk4Full] at hwfS hidealS hspS hstkS0 hstkS1
          clear hsep1 hm3
        fcall hAdd using hwmS
        rename_i rF hdr2 tm2 tc2 tmpM2 tmpC2 ix2a ix2b m4 hsubF
        fsteps_nogrp
        · tactic =>
            exact hQ 0#64 _ _ _ _ _ _ _ _ m4 (by simpa only [sep_assoc] using hm)
              (fun h => absurd h (by decide))
        · ftactic =>
            obtain ⟨_, _, _, _, _, _, _, hsubFDen⟩ := hsubF hc
            obtain ⟨hh2L, _, _, _, R2, hsep2, hre2⟩ := bv64WorkMem_split_hdr hm
            clear hm hwmS
          fsteps_nogrp
          · tactic =>
              have hlen0 : hdr2.getD 128 0#64 = 0#64 := by
                rw [← bv64_getElem_getD0 hdr2 (by omega : 1024 / 8 < hdr2.length) rfl]; exact hc
              have hwm2 := hre2 hdr2 m4 hh2L hsep2; rw [← sep_assoc] at hwm2
              exact hQ 1#64 _ _ _ _ _ _ _ _ m4 hwm2 fun _ =>
                bv64_cert_eq_finish hp0L hp1L htm0L htm1L htc0L htc1L hwf0 hwfR hwf1 hideal1
                  hext1 hpkR' hsp0 hnhR hhypR hsp1 hid1 hspS hlen0 hstkS0 hstkS1 hsubFDen
          · tactic =>
              have hwm2 := hre2 hdr2 m4 hh2L hsep2; rw [← sep_assoc] at hwm2
              exact hQ 0#64 _ _ _ _ _ _ _ _ m4 hwm2 (fun h => absurd h (by decide))

private structure UnsatPtrs3 (work unit pP pTM pTC : BitVec 64) : Prop where
  hpP : pP = bv64PtrPool work
  hpTM : pTM = bv64PtrTmon work unit
  hpTC : pTC = bv64PtrTcoef work unit

/-- `crp_bv64_check_cert_unsat` satisfies `bv64CheckCertUnsatSpec`. -/
public theorem crp_bv64_check_cert_unsat_wp (Γ : Env)
    (hEval : Γ.Has "crp_bv64_eval_rpn" bv64EvalRpnSpec) :
    ∀ xs m Q X, bv64CheckCertUnsatSpec xs m Q X →
      Func.wp Γ crp_bv64_check_cert_unsat_body xs m Q X := by
  rintro ⟨cert, cwords, work, unit, ⟨⟩⟩ mem Q X
    ⟨hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, cs, R, hm, hcsL, hcs58, hsp0, hwf0,
      hideal0, hQ⟩
  obtain ⟨_, hp0L, htm0L, htc0L, _, _, _⟩ :=
    bv64WorkMem_split_hdr (by have h := hm; rw [sep_assoc] at h; exact h)
  unfold Func.wp crp_bv64_check_cert_unsat_body
  sym =>
    fcall hEval using hm
    rename_i rC hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b m1 hevalC
    fsteps_nogrp
    · tactic =>
        exact hQ 0#64 _ _ _ _ _ _ _ _ m1 (by simpa only [sep_assoc] using hm)
          (fun h => absurd h (by decide))
    · ftactic =>
        obtain ⟨hwf1, hideal1, hext1, _⟩ := hevalC hc
        obtain ⟨hh1L, hp1L, htm1L, htc1L, hu64, hu58, R1, hsep1, hre1⟩ :=
          bv64WorkMem_split_hptc hm
        clear hm
      fsteps_nogrp
      · tactic =>
          have hwm := hre1 m1 hsep1; rw [← sep_assoc] at hwm
          exact hQ 0#64 _ _ _ _ _ _ _ _ m1 hwm (fun h => absurd h (by decide))
      · tactic =>
          have hwm := hre1 m1 hsep1; rw [← sep_assoc] at hwm
          exact hQ 0#64 _ _ _ _ _ _ _ _ m1 hwm (fun h => absurd h (by decide))
      · tactic =>
          have hwm := hre1 m1 hsep1; rw [← sep_assoc] at hwm
          exact hQ 0#64 _ _ _ _ _ _ _ _ m1 hwm (fun h => absurd h (by decide))
      · tactic =>
          rename_i hcSp hcId
          have hcLen := hc
          have hsp1 : hdr1.getD 2 0#64 = 1#64 := by
            rw [← bv64_getElem_getD0 hdr1 (by omega : 16 / 8 < hdr1.length) rfl]; exact hcSp
          have hid1 : hdr1.getD 192 0#64 = 1#64 := by
            rw [← bv64_getElem_getD0 hdr1 (by omega : 1536 / 8 < hdr1.length) rfl]; exact hcId
          have hlen1 : hdr1.getD 128 0#64 = 1#64 := by
            rw [← bv64_getElem_getD0 hdr1 (by omega : 1024 / 8 < hdr1.length) rfl]; exact hcLen
          have hb0Lt : (hdr1.getD 64 0#64).toNat < (hdr1.getD 1 0#64).toNat := by
            have h1 := (hwf1.2.2.2.2.2.2.2.2.1 0 (by rw [hsp1]; decide)).1
            simp only [Nat.add_zero, hlen1, show (1#64 : BitVec 64).toNat = 1 from rfl] at h1
            omega
          have htt1 : (hdr1.getD 1 0#64).toNat ≤ unit.toNat := hwf1.2.2.2.1
          generalize hb0V : hdr1[512 / 8]'(by omega) = b0 at ⊢
          have hb0Eq : b0 = hdr1.getD 64 0#64 :=
            hb0V.symm.trans (bv64_getElem_getD0 hdr1 (by omega) rfl)
          have hb0Idx : (b0 * 8#64).toNat / 8 = b0.toNat :=
            bv64_mul8_div8 b0 (by rw [hb0Eq]; omega)
          have hb0IdxLtM : (b0 * 8#64).toNat / 8 < tm1.length := by rw [hb0Idx, hb0Eq]; omega
          have hb0IdxLtC : (b0 * 8#64).toNat / 8 < tc1.length := by rw [hb0Idx, hb0Eq]; omega
          dsimp only [bv64PtrPool, bv64PtrTmon, bv64PtrTcoef] at hsep1
          generalize hpTC : work + 2048 * 8 + 2 * unit * 8 + unit * 8 = pTC at hsep1 ⊢
          generalize hpTM : work + 2048 * 8 + 2 * unit * 8 = pTM at hsep1 ⊢
          generalize hpP : work + 2048 * 8 = pP at hsep1 ⊢
          have hptrs : UnsatPtrs3 work unit pP pTM pTC := ⟨hpP.symm, hpTM.symm, hpTC.symm⟩
          clear hpP hpTM hpTC
          sym =>
            fsteps_nogrp
            tactic =>
              generalize hm0V : tm1[(b0 * 8#64).toNat / 8]'hb0IdxLtM = m0 at ⊢
              have hm0Eq : m0 = tm1.getD b0.toNat 0#64 :=
                hm0V.symm.trans (bv64_getElem_getD0 tm1 hb0IdxLtM hb0Idx)
              have hm0Val : MonValid pool1 (hdr1.getD 0 0#64).toNat m0.toNat := by
                rw [hm0Eq, hb0Eq]; exact hwf1.2.2.2.2.2.2.2.1 _ hb0Lt
              have hm0Idx : (m0 * 8#64).toNat / 8 = m0.toNat :=
                bv64_mul8_div8 m0 (by have := hm0Val.1; have := hwf1.2.1; omega)
              have hm0IdxLt : (m0 * 8#64).toNat / 8 < pool1.length := by
                rw [hm0Idx]; have := hm0Val.1; have := hm0Val.2.1; omega
              sym =>
                fsteps_nogrp
                · tactic =>
                    rw [hptrs.hpP, hptrs.hpTM, hptrs.hpTC] at hsep1
                    have hwm := hre1 m1 hsep1; rw [← sep_assoc] at hwm
                    exact hQ 0#64 _ _ _ _ _ _ _ _ m1 hwm (fun h => absurd h (by decide))
                · tactic =>
                    rename_i hcP0
                    have hcC0 := hc
                    have hp0Eq : pool1.getD m0.toNat 0#64 = 0#64 := by
                      rw [← bv64_getElem_getD0 pool1 hm0IdxLt hm0Idx]; exact hcP0
                    have hc0Ne : tc1.getD b0.toNat 0#64 ≠ 0#64 := by
                      rw [← bv64_getElem_getD0 tc1 hb0IdxLtC hb0Idx]; exact hcC0
                    rw [hptrs.hpP, hptrs.hpTM, hptrs.hpTC] at hsep1
                    have hwm := hre1 m1 hsep1; rw [← sep_assoc] at hwm
                    refine hQ 1#64 _ _ _ _ _ _ _ _ m1 hwm fun _ ctx hhyps0 => ?_
                    have hhyps1 : ∀ h < (hdr1.getD 3 0#64).toNat,
                        bv64HypDen ctx hdr1 pool1 tm1 tc1 h = 0#64 := by
                      intro h hh
                      rw [hext1.2.2.2.2.2.1] at hh
                      rw [bv64Extends_hypDen hwf0 hp0L hp1L htm0L htm1L htc0L htc1L hext1 hwf1
                        hh ctx]
                      exact hhyps0 h hh
                    have hcert0 : bv64StkDen ctx hdr1 pool1 tm1 tc1 0 = 0#64 :=
                      (hideal1 ctx hhyps1).1 0 (by rw [hsp1]; decide) hid1
                    unfold bv64StkDen at hcert0
                    simp only [Nat.add_zero, hlen1, ← hb0Eq,
                      show (1#64 : BitVec 64).toNat = 1 from rfl] at hcert0
                    rw [show (1 : Nat) = 0 + 1 from rfl,
                      polySlice_succ _ _ _ _ (by rw [htm1L, hb0Eq]; omega)
                        (by rw [htc1L, hb0Eq]; omega),
                      polySlice_zero, List.nil_append] at hcert0
                    simp only [polyDenA, BitVec.add_zero] at hcert0
                    rw [bv64_getElem_getD0 tm1 (by rw [htm1L, hb0Eq]; omega) (Nat.add_zero _),
                      bv64_getElem_getD0 tc1 (by rw [htc1L, hb0Eq]; omega) (Nat.add_zero _),
                      ← hm0Eq, monWordsDen_unit ctx pool1 _ hp0Eq, Semiring.mul_one] at hcert0
                    exact hc0Ne hcert0
                · tactic =>
                    rw [hptrs.hpP, hptrs.hpTM, hptrs.hpTC] at hsep1
                    have hwm := hre1 m1 hsep1; rw [← sep_assoc] at hwm
                    exact hQ 0#64 _ _ _ _ _ _ _ _ m1 hwm (fun h => absurd h (by decide))

/-! ## 4. Top-Level `crp_bv64_check_words` & `crp_bv64_check` WP Proofs -/

/-- `crp_bv64_check_words` satisfies `bv64CheckWordsSpec`. -/
public theorem crp_bv64_check_words_wp (Γ : Env)
    (hHyps : Γ.Has "crp_bv64_load_hyps" bv64LoadHypsSpec)
    (hDiff : Γ.Has "crp_bv64_eval_diff" bv64EvalDiffSpec)
    (hCertEq : Γ.Has "crp_bv64_check_cert_eq" bv64CheckCertEqSpec)
    (hCertUnsat : Γ.Has "crp_bv64_check_cert_unsat" bv64CheckCertUnsatSpec) :
    ∀ xs m Q X, bv64CheckWordsSpec xs m Q X → Func.wp Γ crp_bv64_check_words_body xs m Q X := by
  rintro ⟨prob, pwords, cert, cwords, work, wwords, ⟨⟩⟩ mem Q X
    ⟨ps, cs, ws, R, hm, hpsL, hcsL, hwsL, hps58, hcs58, hws58, hQ⟩
  unfold Func.wp crp_bv64_check_words_body
  sym =>
    fsteps_nogrp
    · tactic => exact hQ 0#64 ws mem rfl hm (fun h => absurd h (by decide))
    · tactic => exact hQ 0#64 ws mem rfl hm (fun h => absurd h (by decide))
    · tactic => exact hQ 0#64 ws mem rfl hm (fun h => absurd h (by decide))
    · tactic =>
        refine hQ 0#64 _ _ ?_ (by framecalc) (fun h => absurd h (by decide)); simp [*]
    · -- Mode 0 (`RING_EQ`)
      ftactic =>
        rename_i hcP hcW _ _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ _ pk4 hpk4 _ _
          _ pk5 hpk5 _ _ m1 pk6 hpk6 _ _ hcMode0
        have hcNe := hc
        have hp2 : 2 ≤ ps.length := by
          change ¬pwords.toNat < (2#64 : BitVec 64).toNat at hcP
          rw [show (2#64 : BitVec 64).toNat = 2 from rfl] at hcP; omega
        have hw2560 : 2560 ≤ ws.length := by
          change ¬wwords.toNat < (2560#64 : BitVec 64).toNat at hcW
          rw [show (2560#64 : BitVec 64).toNat = 2560 from rfl] at hcW; omega
        obtain ⟨_, hu64, hfitW⟩ := bv64_unit_of_wwords hwsL hw2560 hws58
        have hpk6' : pk6 = (((((ws.set 0 1#64).set 1 0#64).set 2 0#64).set 3 0#64).set
            4 0#64).set 2048 0#64 := by rw [hpk6, hpk5, hpk4, hpk3, hpk2, hpk1]
        have hm1W : (array64 work pk6 ⋆ (array64 prob ps ⋆ array64 cert cs ⋆ R)) m1 := by framecalc
        obtain ⟨hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, tail, htailL, hwm0,
          hwf0, hideal0, hsp0, _, _⟩ := bv64_work_init_split hu64 hfitW hws58 hpk6' hm1W
        have hmode0 : (ps.getD 0 0#64 >>> 32).toNat = 0 := by
          rw [← bv64_getElem_getD0 ps (by omega : 0 / 8 < ps.length) rfl]; rw [hcMode0]; rfl
        have hn2 : (ps.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat = 2 := by
          have h2 : ps[8 / 8]'(by omega) &&& 4294967295#64 = 2#64 := by simpa using hcNe
          rw [← bv64_getElem_getD0 ps (by omega : 8 / 8 < ps.length) rfl,
            show (0xFFFFFFFF#64 : BitVec 64) = 4294967295#64 from rfl, h2]; rfl
        have hwmD : (Bv64WorkMem work ((wwords - 2048#64) >>> (3 : Nat)).toNat hdr0 pool0 tm0 tc0
            tmpM0 tmpC0 ix0 ix20 ⋆ array64 prob ps ⋆
            (array64 (work + BitVec.ofNat 64 (8 * (2048 + 8 * ((wwords - 2048#64) >>>
                (3 : Nat)).toNat)))
              tail ⋆ array64 cert cs ⋆ R)) m1 := by framecalc using hwm0
      fcall hDiff using hwmD
      rename_i rD hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b m2 hdiffP
      fsteps_nogrp
      · tactic =>
          obtain ⟨ws', hws'L, hmF⟩ := bv64_work_rejoin htailL hfitW hws58 (m :=
              m2) (by framecalc using hm)
          exact hQ 0#64 ws' m2 hws'L (by framecalc using hmF) (fun h => absurd h (by decide))
      · ftactic =>
          obtain ⟨_, _, _, _, hdiffDen⟩ := hdiffP hc
          obtain ⟨hh1L, hp1L, htm1L, htc1L, htmpM1L, htmpC1L, hix1aL, hix1bL, hu64', hu58,
            hsep1⟩ := bv64WorkMem_to_sep (m := m2) (by framecalc using hm)
          clear hm
        fsteps_nogrp
        · tactic =>
            have hlen0 : hdr1.getD 128 0#64 = 0#64 := by
              rw [← bv64_getElem_getD0 hdr1 (by omega : 1024 / 8 < hdr1.length) rfl]; exact hc
            have hwm1 := bv64WorkMem_of_sep hh1L hp1L htm1L htc1L htmpM1L htmpC1L hix1aL hix1bL
              hu64' hu58 hsep1
            obtain ⟨ws', hws'L, hmF⟩ := bv64_work_rejoin htailL hfitW hws58 (m := m2)
              (by framecalc using hwm1)
            refine hQ 1#64 ws' m2 hws'L (by framecalc using hmF) fun _ =>
              ⟨hp2, Or.inl ⟨hmode0, hn2, fun ctx => ?_⟩⟩
            have hd := hdiffDen ctx
            have hz : bv64StkDen ctx hdr1 pool1 tm1 tc1 0 = 0#64 := by
              unfold bv64StkDen
              simp only [Nat.add_zero, hlen0, show (0#64 : BitVec 64).toNat = 0 from rfl,
                polySlice_zero, polyDenA]
            rw [hz, show BitVec.toNat (2 : BitVec 64) = 2 from rfl, ← probBody_wordStream] at hd
            exact bv64_eq_of_sub_eq_zero hd.symm
        · tactic =>
            have hwm1 := bv64WorkMem_of_sep hh1L hp1L htm1L htc1L htmpM1L htmpC1L hix1aL hix1bL
              hu64' hu58 hsep1
            obtain ⟨ws', hws'L, hmF⟩ := bv64_work_rejoin htailL hfitW hws58 (m := m2)
              (by framecalc using hwm1)
            exact hQ 0#64 ws' m2 hws'L (by framecalc using hmF) (fun h => absurd h (by decide))
    · tactic =>
        refine hQ 0#64 _ _ ?_ (by framecalc) (fun h => absurd h (by decide)); simp [*]
    · tactic =>
        refine hQ 0#64 _ _ ?_ (by framecalc) (fun h => absurd h (by decide)); simp [*]
    · -- Mode 1 (`IDEAL_EQ`)
      ftactic =>
        rename_i hcP hcW _ _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ _ pk4 hpk4 _ _
          _ pk5 hpk5 _ _ m1 pk6 hpk6 _ _ _ hcMode1 hcN2
        have hcM256 := hc
        have hp2 : 2 ≤ ps.length := by
          change ¬pwords.toNat < (2#64 : BitVec 64).toNat at hcP
          rw [show (2#64 : BitVec 64).toNat = 2 from rfl] at hcP; omega
        have hw2560 : 2560 ≤ ws.length := by
          change ¬wwords.toNat < (2560#64 : BitVec 64).toNat at hcW
          rw [show (2560#64 : BitVec 64).toNat = 2560 from rfl] at hcW; omega
        obtain ⟨_, hu64, hfitW⟩ := bv64_unit_of_wwords hwsL hw2560 hws58
        have hpk6' : pk6 = (((((ws.set 0 1#64).set 1 0#64).set 2 0#64).set 3 0#64).set
            4 0#64).set 2048 0#64 := by rw [hpk6, hpk5, hpk4, hpk3, hpk2, hpk1]
        have hm1W : (array64 work pk6 ⋆ (array64 prob ps ⋆ array64 cert cs ⋆ R)) m1 := by framecalc
        obtain ⟨hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, tail, htailL, hwm0,
          hwf0, hideal0, hsp0, hnh0, hns0⟩ := bv64_work_init_split hu64 hfitW hws58 hpk6' hm1W
        have hmode1 : (ps.getD 0 0#64 >>> 32).toNat = 1 := by
          rw [← bv64_getElem_getD0 ps (by omega : 0 / 8 < ps.length) rfl]; rw [hcMode1]; rfl
        have hw1Eq : ps[8 / 8]'(by omega) = ps.getD 1 0#64 := bv64_getElem_getD0 ps (by omega) rfl
        have hn2 : 2 ≤ (ps.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat := by
          change ¬ (ps[8 / 8]'(by omega) &&& 4294967295#64).toNat < (2#64 : BitVec 64).toNat at hcN2
          rw [show (2#64 : BitVec 64).toNat = 2 from rfl] at hcN2
          rw [← hw1Eq, show (0xFFFFFFFF#64 : BitVec 64) = 4294967295#64 from rfl]; omega
        have hmEq : ((ps[8 / 8]'(by omega) &&& 4294967295#64) - 2#64).toNat =
            (ps.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat - 2 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
            rw [← hw1Eq, show (0xFFFFFFFF#64 : BitVec 64) = 4294967295#64 from rfl] at hn2
            rw [show (2#64 : BitVec 64).toNat = 2 from rfl]; exact hn2)),
            show (2#64 : BitVec 64).toNat = 2 from rfl, hw1Eq]
        have hm256 : ((ps[8 / 8]'(by omega) &&& 4294967295#64) - 2#64).toNat ≤ 256 := by
          change ¬ (256#64 : BitVec 64).toNat <
            ((ps[8 / 8]'(by omega) &&& 4294967295#64) - 2#64).toNat at hcM256
          rw [show (256#64 : BitVec 64).toNat = 256 from rfl] at hcM256; omega
        have hwmH : (Bv64WorkMem work ((wwords - 2048#64) >>> (3 : Nat)).toNat hdr0 pool0 tm0 tc0
            tmpM0 tmpC0 ix0 ix20 ⋆ array64 prob ps ⋆
            (array64 (work + BitVec.ofNat 64 (8 * (2048 + 8 * ((wwords - 2048#64) >>>
                (3 : Nat)).toNat)))
              tail ⋆ array64 cert cs ⋆ R)) m1 := by framecalc using hwm0
      fcall hHyps using hwmH
      rename_i pos0 hdrH poolH tmH tcH tmpMH tmpCH ixH1 ixH2 mH hhypsP
      fsteps_nogrp
      · tactic =>
          obtain ⟨ws', hws'L, hmF⟩ := bv64_work_rejoin htailL hfitW hws58 (m :=
              mH) (by framecalc using hm)
          exact hQ 0#64 ws' mH hws'L (by framecalc using hmF) (fun h => absurd h (by decide))
      · ftactic =>
          obtain ⟨_, hwfH, hidealH, hspH, hnhH, hskipH, hhypsDenH⟩ := hhypsP hc
          obtain ⟨_, hpHL, htmHL, htcHL, _, _, _, _, _, _, _⟩ :=
            bv64WorkMem_to_sep (m := mH) (by framecalc using hm)
          have hwmD := hm
        fcall hDiff using hwmD
        rename_i rD hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b m2 hdiffP
        fsteps_nogrp
        · tactic =>
            obtain ⟨ws', hws'L, hmF⟩ := bv64_work_rejoin htailL hfitW hws58 (m :=
                m2) (by framecalc using hm)
            exact hQ 0#64 ws' m2 hws'L (by framecalc using hmF) (fun h => absurd h (by decide))
        · ftactic =>
            obtain ⟨hwf1, hideal1, hext1, hsp1, hdiffDen⟩ := hdiffP hc
            obtain ⟨_, hp1L, htm1L, htc1L, _, _, _, _, _, _, _⟩ :=
              bv64WorkMem_to_sep (m := m2) (by framecalc using hm)
            have hwmC : (Bv64WorkMem work ((wwords - 2048#64) >>>
                (3 : Nat)).toNat hdr1 pool1 tm1 tc1
                tmpM1 tmpC1 ix1a ix1b ⋆ array64 cert cs ⋆
                (array64 (work + BitVec.ofNat 64 (8 * (2048 + 8 * ((wwords - 2048#64) >>>
                    (3 : Nat)).toNat)))
                  tail ⋆ array64 prob ps ⋆ R)) m2 := by framecalc using hm
            clear hm
          fcall hCertEq using hwmC
          rename_i rC hdr2 pool2 tm2 tc2 tmpM2 tmpC2 ix2a ix2b m3 hcertP
          fsteps_nogrp
          tactic =>
            obtain ⟨ws', hws'L, hmF⟩ := bv64_work_rejoin htailL hfitW hws58 (m :=
                m3) (by framecalc using hm)
            refine hQ rC ws' m3 hws'L (by framecalc using hmF) fun hrC =>
              ⟨hp2, Or.inr (Or.inl ⟨hmode1, hn2, fun ctx hhypsIn => ?_⟩)⟩
            have hhyps1 : ∀ h < (hdr1.getD 3 0#64).toNat,
                bv64HypDen ctx hdr1 pool1 tm1 tc1 h = 0#64 := by
              intro h hh
              rw [hext1.2.2.2.2.2.1, hnhH] at hh
              rw [bv64Extends_hypDen hwfH hpHL hp1L htmHL htm1L htcHL htc1L hext1 hwf1
                (by rw [hnhH]; exact hh) ctx]
              exact hhypsDenH ctx (by simpa [hmEq] using hhypsIn) h hh
            have hg0 := hcertP hrC ctx hhyps1
            have hd := hdiffDen ctx
            rw [hg0] at hd
            unfold denoteGoalLhsK denoteGoalRhsK
            have hskipH' : skipExprsK ((ps.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat - 2)
                (probBody (wordStream ps)) = wordStream (ps.drop pos0.toNat) := by
              simpa [hmEq] using hskipH
            rw [hskipH']
            exact bv64_eq_of_sub_eq_zero hd.symm
    · tactic =>
        refine hQ 0#64 _ _ ?_ (by framecalc) (fun h => absurd h (by decide)); simp [*]
    · -- Mode 2 (`IDEAL_UNSAT`)
      ftactic =>
        rename_i hcP hcW _ _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ _ pk4 hpk4 _ _
          _ pk5 hpk5 _ _ m1 pk6 hpk6 _ _ _ _ hcMode2
        have hcM256 := hc
        have hp2 : 2 ≤ ps.length := by
          change ¬pwords.toNat < (2#64 : BitVec 64).toNat at hcP
          rw [show (2#64 : BitVec 64).toNat = 2 from rfl] at hcP; omega
        have hw2560 : 2560 ≤ ws.length := by
          change ¬wwords.toNat < (2560#64 : BitVec 64).toNat at hcW
          rw [show (2560#64 : BitVec 64).toNat = 2560 from rfl] at hcW; omega
        obtain ⟨_, hu64, hfitW⟩ := bv64_unit_of_wwords hwsL hw2560 hws58
        have hpk6' : pk6 = (((((ws.set 0 1#64).set 1 0#64).set 2 0#64).set 3 0#64).set
            4 0#64).set 2048 0#64 := by rw [hpk6, hpk5, hpk4, hpk3, hpk2, hpk1]
        have hm1W : (array64 work pk6 ⋆ (array64 prob ps ⋆ array64 cert cs ⋆ R)) m1 := by framecalc
        obtain ⟨hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, tail, htailL, hwm0,
          hwf0, hideal0, hsp0, hnh0, hns0⟩ := bv64_work_init_split hu64 hfitW hws58 hpk6' hm1W
        have hmode2 : (ps.getD 0 0#64 >>> 32).toNat = 2 := by
          rw [← bv64_getElem_getD0 ps (by omega : 0 / 8 < ps.length) rfl]; rw [hcMode2]; rfl
        have hw1Eq : ps[8 / 8]'(by omega) = ps.getD 1 0#64 := bv64_getElem_getD0 ps (by omega) rfl
        have hm256 : (ps[8 / 8]'(by omega) &&& 4294967295#64).toNat ≤ 256 := by
          change ¬ (256#64 : BitVec 64).toNat <
            (ps[8 / 8]'(by omega) &&& 4294967295#64).toNat at hcM256
          rw [show (256#64 : BitVec 64).toNat = 256 from rfl] at hcM256; omega
        have hwmH : (Bv64WorkMem work ((wwords - 2048#64) >>> (3 : Nat)).toNat hdr0 pool0 tm0 tc0
            tmpM0 tmpC0 ix0 ix20 ⋆ array64 prob ps ⋆
            (array64 (work + BitVec.ofNat 64 (8 * (2048 + 8 * ((wwords - 2048#64) >>>
                (3 : Nat)).toNat)))
              tail ⋆ array64 cert cs ⋆ R)) m1 := by framecalc using hwm0
      fcall hHyps using hwmH
      rename_i pos0 hdrH poolH tmH tcH tmpMH tmpCH ixH1 ixH2 mH hhypsP
      fsteps_nogrp
      · tactic =>
          obtain ⟨ws', hws'L, hmF⟩ := bv64_work_rejoin htailL hfitW hws58 (m :=
              mH) (by framecalc using hm)
          exact hQ 0#64 ws' mH hws'L (by framecalc using hmF) (fun h => absurd h (by decide))
      · ftactic =>
          obtain ⟨_, hwfH, hidealH, hspH, hnhH, _, hhypsDenH⟩ := hhypsP hc
          have hwmC : (Bv64WorkMem work ((wwords - 2048#64) >>> (3 : Nat)).toNat hdrH poolH tmH tcH
              tmpMH tmpCH ixH1 ixH2 ⋆ array64 cert cs ⋆
              (array64 (work + BitVec.ofNat 64 (8 * (2048 + 8 * ((wwords - 2048#64) >>>
                  (3 : Nat)).toNat)))
                tail ⋆ array64 prob ps ⋆ R)) mH := by framecalc using hm
          clear hm
        fcall hCertUnsat using hwmC
        rename_i rC hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b m2 hunsatP
        fsteps_nogrp
        tactic =>
          obtain ⟨ws', hws'L, hmF⟩ := bv64_work_rejoin htailL hfitW hws58 (m :=
              m2) (by framecalc using hm)
          refine hQ rC ws' m2 hws'L (by framecalc using hmF) fun hrC =>
            ⟨hp2, Or.inr (Or.inr ⟨hmode2, fun ctx hhypsIn => ?_⟩)⟩
          exact hunsatP hrC ctx fun h hh => by
            rw [hnhH] at hh
            exact hhypsDenH ctx (by
              simpa [hw1Eq, show (0xFFFFFFFF#64 : BitVec 64) =
                  4294967295#64 from rfl] using hhypsIn)
              h hh
    · tactic =>
        refine hQ 0#64 _ _ ?_ (by framecalc) (fun h => absurd h (by decide)); simp [*]

/-- `crp_bv64_check` satisfies `bv64CheckSpec`. -/
public theorem crp_bv64_check_wp (Γ : Env)
    (hWords : Γ.Has "crp_bv64_check_words" bv64CheckWordsSpec) :
    ∀ xs m Q X, bv64CheckSpec xs m Q X → Func.wp Γ crp_bv64_check_body xs m Q X := by
  rintro ⟨prob, plen, cert, clen, work, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, cb, wb, R, hm, hpl, hcl, hwl, hpb60, hcb60, hwb60, hQ⟩
  unfold Func.wp crp_bv64_check_body
  sym =>
    fsteps_nogrp
    · tactic => exact hQ 0#64 wb mem rfl hm (fun h => absurd h (by decide))
    · tactic => exact hQ 0#64 wb mem rfl hm (fun h => absurd h (by decide))
    · tactic => exact hQ 0#64 wb mem rfl hm (fun h => absurd h (by decide))
    · ftactic =>
        rename_i hcP hcC
        have hcW := hc
        have hmod8 : ∀ x : BitVec 64, (x &&& 7#64) = 0#64 → x.toNat % 8 = 0 := fun x hx => by
          have h1 : (x &&& 7#64).toNat = 0 := by rw [hx]; rfl
          rw [BitVec.toNat_and] at h1
          change x.toNat &&& (2 ^ 3 - 1) = 0 at h1
          rwa [Nat.and_two_pow_sub_one_eq_mod] at h1
        have hp8 : pb.length = 8 * (pb.length / 8) := by have := hmod8 plen hcP; omega
        have hc8 : cb.length = 8 * (cb.length / 8) := by have := hmod8 clen hcC; omega
        have hw8 : wb.length = 8 * (wb.length / 8) := by have := hmod8 wlen hcW; omega
        obtain ⟨ps, hpsL, hpsB⟩ := exists_words (pb.length / 8) pb hp8
        obtain ⟨cs, hcsL, hcsB⟩ := exists_words (cb.length / 8) cb hc8
        obtain ⟨ws, hwsL, hwsB⟩ := exists_words (wb.length / 8) wb hw8
        have hmArr : (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ws ⋆ R) mem := by
          rw [array64_eq_bytes prob ps (by omega), array64_eq_bytes cert cs (by omega),
            array64_eq_bytes work ws (by omega), hpsB, hcsB, hwsB]
          exact hm
        have hshr : ∀ x : BitVec 64, (x >>> (3 : Nat)).toNat = x.toNat / 8 := fun x => by
          rw [BitVec.toNat_ushiftRight]; exact Nat.shiftRight_eq_div_pow x.toNat 3
        have hpsEq : ps.length = (plen >>> (3 : Nat)).toNat := by rw [hshr, hpl, hpsL]
        have hcsEq : cs.length = (clen >>> (3 : Nat)).toNat := by rw [hshr, hcl, hcsL]
        have hwsEq : ws.length = (wlen >>> (3 : Nat)).toNat := by rw [hshr, hwl, hwsL]
      fcall hWords using hmArr
      rename_i r ws' m' hws'L hvalid
      fsteps_nogrp
      tactic =>
        have hwb'L : (bytes64 ws').length = wb.length := by rw [bytes64_length, hws'L, hwsL]; omega
        have hmB : (bytes prob pb ⋆ bytes cert cb ⋆ bytes work (bytes64 ws') ⋆ R) m' := by
          rw [array64_eq_bytes prob ps (by omega), array64_eq_bytes cert cs (by omega),
            array64_eq_bytes work ws' (by omega), hpsB, hcsB] at hm
          framecalc using hm
        exact hQ r (bytes64 ws') m' hwb'L hmB fun hr => ⟨ps, hpsB, hvalid hr⟩

/-! ## 5. Profile A Environment & `crpBv64_moduleOk` -/

/-- Contract environment for all functions in `crpBv64Module`. -/
@[expose] public def crpBv64Env : Env
  | "crp_min", [.bits 64, .bits 64], [.bits 64] => minSpec
  | "crp_mon_cmp", [.bits 64, .bits 64, .bits 64], [.bits 64] => monCmpSpec
  | "crp_mon_mul", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => monMulSpec
  | "crp_merge_pass", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [] =>
    mergePassSpec
  | "crp_sort_ix", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [] => sortIxSpec
  | "crp_bv64_copy_terms", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [] =>
    bv64CopyTermsSpec
  | "crp_bv64_scan_group", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    bv64ScanGroupSpec
  | "crp_bv64_combine", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => bv64CombineSpec
  | "crp_bv64_op_neg", [.bits 64, .bits 64], [.bits 64] => bv64OpNegSpec
  | "crp_bv64_op_addsub", [.bits 64, .bits 64, .bits 64], [.bits 64] => bv64OpAddSubSpec
  | "crp_bv64_mul_row", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    bv64MulRowSpec
  | "crp_bv64_mul_slices", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => bv64MulSlicesSpec
  | "crp_bv64_pow_step", [.bits 64, .bits 64, .bits 64], [.bits 64] => bv64PowStepSpec
  | "crp_bv64_op_pow", [.bits 64, .bits 64, .bits 64], [.bits 64] => bv64OpPowSpec
  | "crp_bv64_eval_step", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => bv64EvalStepSpec
  | "crp_bv64_eval_rpn", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    bv64EvalRpnSpec
  | "crp_bv64_load_hyps", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    bv64LoadHypsSpec
  | "crp_bv64_eval_diff", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    bv64EvalDiffSpec
  | "crp_bv64_check_cert_eq", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    bv64CheckCertEqSpec
  | "crp_bv64_check_cert_unsat", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    bv64CheckCertUnsatSpec
  | "crp_bv64_check_words", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => bv64CheckWordsSpec
  | "crp_bv64_check", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    bv64CheckSpec
  | _, _, _ => fun _ _ _ _ => False

private theorem crpBv64_acyclic : crpBv64Module.checkAcyclic = true := by t_kernel_rfl

/-- Every function in `crpBv64Module` is well-formed and satisfies its FrameCalc contract. -/
public theorem crpBv64_moduleOk : ModuleOk crpBv64Env crpBv64Module := by
  refine Module.moduleOk_of_checkAcyclic crpBv64_acyclic (fun fn hfn => ?_) (fun fn hfn => ?_)
  · simp only [crpBv64Module, crpBv64Fns, List.mem_append] at hfn
    rcases hfn with hmon | hcore
    · simp only [crpMon_fns, List.mem_cons, List.not_mem_nil, or_false] at hmon
      rcases hmon with rfl | rfl | rfl | rfl | rfl
      · exact crp_min_wf
      · exact crp_mon_cmp_wf
      · exact crp_mon_mul_wf
      · exact crp_merge_pass_wf
      · exact crp_sort_ix_wf
    · simp only [crpBv64Core_fns, List.mem_cons, List.not_mem_nil, or_false] at hcore
      rcases hcore with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
      · exact crp_bv64_copy_terms_wf
      · exact crp_bv64_scan_group_wf
      · exact crp_bv64_combine_wf
      · exact crp_bv64_op_neg_wf
      · exact crp_bv64_op_addsub_wf
      · exact crp_bv64_mul_row_wf
      · exact crp_bv64_mul_slices_wf
      · exact crp_bv64_pow_step_wf
      · exact crp_bv64_op_pow_wf
      · exact crp_bv64_eval_step_wf
      · exact crp_bv64_eval_rpn_wf
      · exact crp_bv64_load_hyps_wf
      · exact crp_bv64_eval_diff_wf
      · exact crp_bv64_check_cert_eq_wf
      · exact crp_bv64_check_cert_unsat_wf
      · exact crp_bv64_check_words_wf
      · exact crp_bv64_check_wf
  · simp only [crpBv64Module, crpBv64Fns, List.mem_append] at hfn
    rcases hfn with hmon | hcore
    · simp only [crpMon_fns, List.mem_cons, List.not_mem_nil, or_false] at hmon
      rcases hmon with rfl | rfl | rfl | rfl | rfl
      · exact crp_min_wp crpBv64Env
      · exact crp_mon_cmp_wp crpBv64Env
      · exact crp_mon_mul_wp crpBv64Env
      · exact crp_merge_pass_wp crpBv64Env (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      · exact crp_sort_ix_wp crpBv64Env (fun _ _ _ _ h => h)
    · simp only [crpBv64Core_fns, List.mem_cons, List.not_mem_nil, or_false] at hcore
      rcases hcore with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
      · exact crp_bv64_copy_terms_wp crpBv64Env
      · exact crp_bv64_scan_group_wp crpBv64Env (fun _ _ _ _ h => h)
      · exact crp_bv64_combine_wp crpBv64Env (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h)
      · exact crp_bv64_op_neg_wp crpBv64Env
      · exact crp_bv64_op_addsub_wp crpBv64Env (fun _ _ _ _ h => h)
      · exact crp_bv64_mul_row_wp crpBv64Env (fun _ _ _ _ h => h)
      · exact crp_bv64_mul_slices_wp crpBv64Env (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      · exact crp_bv64_pow_step_wp crpBv64Env (fun _ _ _ _ h => h)
      · exact crp_bv64_op_pow_wp crpBv64Env (fun _ _ _ _ h => h)
      · exact crp_bv64_eval_step_wp crpBv64Env (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      · exact crp_bv64_eval_rpn_wp crpBv64Env (fun _ _ _ _ h => h)
      · exact crp_bv64_load_hyps_wp crpBv64Env (fun _ _ _ _ h => h)
      · exact crp_bv64_eval_diff_wp crpBv64Env (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      · exact crp_bv64_check_cert_eq_wp crpBv64Env (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      · exact crp_bv64_check_cert_unsat_wp crpBv64Env (fun _ _ _ _ h => h)
      · exact crp_bv64_check_words_wp crpBv64Env (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      · exact crp_bv64_check_wp crpBv64Env (fun _ _ _ _ h => h)

end LeanQbe.T.Examples.GrindCheckers.CommRing
