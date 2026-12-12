/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.Bv64EvalProofs
import LeanQbe.T.Examples.GrindCheckers.CommRing.RpnEvalStepKit
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.FlatLemmas

/-!
# `GrindCheckers.CommRing.Bv64CheckProofs`: Profile A Top-Level Checker WP & `ModuleOk`

Proves (`<= std3`, `0` sorry):
* `crp_bv64_check_wp`.
* `crpBv64Env` and `crpBv64_moduleOk : ModuleOk crpBv64Env crpBv64Module`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Workspace Slice / Rejoin / Init Helpers -/

private theorem bv64_array64_split_add (p : BitVec 64) (ws : List (BitVec 64)) (a k : Nat)
    (hk : k ≤ ws.length) (_h : 8 * (a + ws.length) < 2 ^ 64) :
    array64 (p + BitVec.ofNat 64 (8 * a)) ws =
      (array64 (p + BitVec.ofNat 64 (8 * a)) (ws.take k) ⋆
       array64 (p + BitVec.ofNat 64 (8 * (a + k))) (ws.drop k)) :=
  Common.array64_split_add p ws a k hk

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
    (_hw58 : wlen < 2 ^ 58)
    (hm : (Bv64WorkMem work unit hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆
      (array64 (work + BitVec.ofNat 64 (8 * (2048 + 8 * unit))) tail ⋆ R)) m) :
    ∃ ws' : List (BitVec 64), ws'.length = wlen ∧ (array64 work ws' ⋆ R) m := by
  rcases (sep_iff.mp hm) with ⟨m1, m2, hdisj, hunion, hwm, hm2⟩
  rcases hwm with ⟨hhL, hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L, _, _, hsep⟩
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
    dsimp only [ws']
    repeat rw [array64_append]
    simp only [List.length_append, hhL, hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L]
    have e3 : 2048 + 2 * unit + unit = 2048 + 3 * unit := by omega
    have e4 : 2048 + 3 * unit + unit = 2048 + 4 * unit := by omega
    have e5 : 2048 + 4 * unit + unit = 2048 + 5 * unit := by omega
    have e6 : 2048 + 5 * unit + unit = 2048 + 6 * unit := by omega
    have e7 : 2048 + 6 * unit + unit = 2048 + 7 * unit := by omega
    have e8 : 2048 + 7 * unit + unit = 2048 + 8 * unit := by omega
    rw [e3, e4, e5, e6, e7, e8]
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

/-! ## 2. Helper WP Proofs (`eval_diff`, `check_cert_eq`, `check_cert_unsat`) -/

private theorem sep_assoc_r {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : ((A ⋆ B) ⋆ C) m) : (A ⋆ (B ⋆ C)) m := sep_cast h (by ac_rfl)

private theorem sep4_1 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (A ⋆ (B ⋆ C ⋆ D ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep4_2 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (B ⋆ (A ⋆ C ⋆ D ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep4_3 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (C ⋆ (A ⋆ B ⋆ D ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep4_4 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (D ⋆ (A ⋆ B ⋆ C ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep_prob_front {P C W R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ C ⋆ W ⋆ R) m) : (P ⋆ (C ⋆ W ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep_work_front {P C W R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ C ⋆ W ⋆ R) m) : (W ⋆ (P ⋆ C ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep_work_back {P C W R : Mem 64 → Prop} {m : Mem 64}
    (h : (W ⋆ (P ⋆ C ⋆ R)) m) : (P ⋆ C ⋆ W ⋆ R) m := sep_cast h (by ac_rfl)

private theorem set_len {l : List (BitVec 64)} {i : Nat} {v : BitVec 64} {k : Nat}
    (h : k < l.length) : k < (l.set i v).length := by
  rw [List.length_set]; exact h

private theorem crp_bv64_eval_diff_wp (Γ : Env)
    (hEval : Γ.Has "crp_bv64_eval_rpn" bv64EvalRpnSpec)
    (hAdd : Γ.Has "crp_bv64_op_addsub" bv64OpAddSubSpec) :
    ∀ xs m Q X, bv64EvalDiffSpec xs m Q X → Func.wp Γ crp_bv64_eval_diff_body xs m Q X := by
  rintro ⟨prob, pwords, work, unit, pos, ⟨⟩⟩ mem Q X
    ⟨hdr0, pool0, tmon0, tcoef0, tmpM0, tmpC0, ix0, ix20, ps, R, hm, hpsL, hps58, hsp0, hwf0,
      hideal0, hQ⟩
  refine bv64RpnKit.eval_diff_wp Γ (bv64_has_evalRpn hEval) (bv64_has_opAddSub hAdd)
    (prob, pwords, work, unit, pos, ()) mem Q X
    ⟨hdr0, ⟨pool0, tmon0, tcoef0, tmpM0, tmpC0, ix0, ix20⟩, ps, R, hm, hpsL, hps58, hsp0, hwf0,
      (bv64RpnKit_ideal_iff _ _).mpr hideal0,
      fun r hdr' st' m' hm' hpost => hQ r hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon st'.tmpCoef
        st'.ix st'.ix2 m' hm' fun hr => ?_⟩
  obtain ⟨hwf', hideal', hext', h2, hden⟩ := hpost hr
  exact ⟨hwf', (bv64RpnKit_ideal_iff _ _).mp hideal', hext', h2, fun ctx => hden ⟨⟩ ctx⟩

private theorem bv64WorkMem_split_hptc_ro {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m) :
    hdr.length = 2048 ∧ pool.length = 2 * unit.toNat ∧ tmon.length = unit.toNat ∧
    tcoef.length = unit.toNat ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 work hdr ⋆ array64 (bv64PtrPool work) pool ⋆
       array64 (bv64PtrTmon work unit) tmon ⋆
       array64 (bv64PtrTcoef work unit) tcoef ⋆ Rrest) m := by
  obtain ⟨h1, h2, h3, h4, _, _, _, _, _, _, hsep⟩ := bv64WorkMem_to_sep hm
  refine ⟨h1, h2, h3, h4,
    array64 (bv64PtrTmpMon work unit) tmpMon ⋆ array64 (bv64PtrTmpCoef work unit) tmpCoef ⋆
      array64 (bv64PtrIx work unit) ix ⋆ array64 (bv64PtrIx2 work unit) ix2 ⋆ R, ?_⟩
  simp only [sep_assoc] at hsep ⊢; exact hsep

private theorem crp_bv64_check_cert_eq_wp (Γ : Env)
    (hEval : Γ.Has "crp_bv64_eval_rpn" bv64EvalRpnSpec)
    (hAdd : Γ.Has "crp_bv64_op_addsub" bv64OpAddSubSpec) :
    ∀ xs m Q X, bv64CheckCertEqSpec xs m Q X → Func.wp Γ crp_bv64_check_cert_eq_body xs m Q X := by
  rintro ⟨cert, cwords, work, unit, ⟨⟩⟩ mem Q X
    ⟨hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, cs, R, hm, hcsL, hcs58, hsp0, hwf0,
      hideal0, hQ⟩
  exact bv64RpnKit.check_cert_eq_wp Γ (bv64_has_evalRpn hEval) (bv64_has_opAddSub hAdd)
    (cert, cwords, work, unit, ()) mem Q X
    ⟨hdr0, ⟨pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20⟩, cs, R, hm, hcsL, hcs58, hsp0, hwf0,
      (bv64RpnKit_ideal_iff _ _).mpr hideal0,
      fun r hdr' st' m' hm' hpost => hQ r hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon st'.tmpCoef
        st'.ix st'.ix2 m' hm' fun hr ctx hhyps => hpost hr ⟨⟩ ctx hhyps⟩

private theorem bv64_cert_unsat_contradiction {unit : Nat}
    {hdr1 pool1 tm1 tc1 : List (BitVec 64)}
    (htm1L : tm1.length = unit) (htc1L : tc1.length = unit)
    (hwf1 : Bv64StateWf unit hdr1 pool1 tm1 tc1)
    (hideal1 : Bv64IdealSound hdr1 pool1 tm1 tc1)
    (hsp1 : hdr1.getD 2 0#64 = 1#64) (hid1 : hdr1.getD 192 0#64 = 1#64)
    (hlen1 : hdr1.getD 128 0#64 = 1#64)
    (hp0Eq : pool1.getD (tm1.getD (hdr1.getD 64 0#64).toNat 0#64).toNat 0#64 = 0#64)
    (hc0Ne : tc1.getD (hdr1.getD 64 0#64).toNat 0#64 ≠ 0#64)
    (ctx : Context (BitVec 64))
    (hhyps1 : ∀ h < (hdr1.getD 3 0#64).toNat, bv64HypDen ctx hdr1 pool1 tm1 tc1 h = 0#64) :
    False := by
  have hb0Lt : (hdr1.getD 64 0#64).toNat < unit := by
    have h1 := (hwf1.2.2.2.2.2.2.2.2.1 0 (by rw [hsp1]; decide)).1
    simp only [Nat.add_zero, hlen1, show (1#64 : BitVec 64).toNat = 1 from rfl] at h1
    exact Nat.lt_of_lt_of_le h1 hwf1.2.2.2.1
  have hcert0 : bv64StkDen ctx hdr1 pool1 tm1 tc1 0 = 0#64 :=
    (hideal1 ctx hhyps1).1 0 (by rw [hsp1]; decide) hid1
  unfold bv64StkDen at hcert0
  simp only [Nat.add_zero, hlen1, show (1#64 : BitVec 64).toNat = 1 from rfl] at hcert0
  rw [show (1 : Nat) = 0 + 1 from rfl,
    polySlice_succ _ _ _ _ (by rw [htm1L]; omega) (by rw [htc1L]; omega),
    polySlice_zero, List.nil_append] at hcert0
  simp only [polyDenA, BitVec.add_zero] at hcert0
  rw [bv64_getElem_getD0 tm1 (by rw [htm1L]; omega) (Nat.add_zero _),
    bv64_getElem_getD0 tc1 (by rw [htc1L]; omega) (Nat.add_zero _),
    monWordsDen_unit ctx pool1 _ hp0Eq, Semiring.mul_one] at hcert0
  exact hc0Ne hcert0

private theorem crp_bv64_check_cert_unsat_wp (Γ : Env)
    (hEval : Γ.Has "crp_bv64_eval_rpn" bv64EvalRpnSpec) :
    ∀ xs m Q X, bv64CheckCertUnsatSpec xs m Q X →
      Func.wp Γ crp_bv64_check_cert_unsat_body xs m Q X := by
  rintro ⟨(cert : BitVec 64), (cwords : BitVec 64), (work : BitVec 64), (unit : BitVec 64), ⟨⟩⟩
    mem Q X
    ⟨hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, cs, R, hm, hcsL, hcs58, _, hwf0,
      hideal0, hQ⟩
  obtain ⟨_, hp0L, htm0L, htc0L, _⟩ :=
    bv64WorkMem_split_hptc_ro (sep_assoc_r hm)
  unfold Func.wp crp_bv64_check_cert_unsat_body; dsimp only [op1, op2]
  refine kit_call_step hEval (work, unit, cert, cwords, 1#64, ())
    ⟨hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, cs, R, hm,
     Nat.le_of_eq hcsL.symm, Nat.lt_trans hcs58 (by decide), hwf0, hideal0,
     fun rC hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b m1 hm1 hevalC => ?_⟩
  dsimp only
  have hfail : Q (0#64, ()) m1 :=
    hQ 0#64 hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b m1 hm1 (fun h => absurd h (by decide))
  refine kit_wp_jnz_eq (fun _ => by rw [wp_ret]; exact hfail) fun hrcNe => ?_
  dsimp only [Arg.val] at hrcNe
  obtain ⟨hwf1, hideal1, hext1, _⟩ := hevalC hrcNe
  obtain ⟨hh1L, hp1L, htm1L, htc1L, R1, hsep1⟩ :=
    bv64WorkMem_split_hptc_ro (sep_assoc_r hm1)
  clear hevalC hrcNe
  refine kit_wp_mul_add (wp_load_array64 (i := 2) (kit_addr_mul8_imm work 2) (hh1L ▸ by decide)
    (sep4_1 hsep1) ?_)
  refine kit_wp_jnz_ne (fun _ => by rw [wp_ret]; exact hfail) fun hcSp => ?_
  refine kit_wp_mul_add (wp_load_array64 (i := 192) (kit_addr_mul8_imm work 192)
    (hh1L ▸ by decide) (sep4_1 hsep1) ?_)
  refine kit_wp_jnz_ne (fun _ => by rw [wp_ret]; exact hfail) fun hcId => ?_
  refine kit_wp_mul_add (wp_load_array64 (i := 128) (kit_addr_mul8_imm work 128)
    (hh1L ▸ by decide) (sep4_1 hsep1) ?_)
  refine kit_wp_jnz_ne (fun _ => by rw [wp_ret]; exact hfail) fun hcLen => ?_
  refine kit_wp_mul_add (wp_load_array64 (i := 64) (kit_addr_mul8_imm work 64)
    (hh1L ▸ by decide) (sep4_1 hsep1) ?_)
  refine kit_wp_mul_add (kit_wp_step_mul_i64 (kit_wp_mul_add (kit_wp_mul_add ?_)))
  dsimp only [Arg.val] at hcSp hcId hcLen
  have hsp1 : hdr1.getD 2 0#64 = 1#64 := by
    rw [← bv64_getElem_getD0 hdr1 (hh1L ▸ by decide) rfl]; exact hcSp
  have hid1 : hdr1.getD 192 0#64 = 1#64 := by
    rw [← bv64_getElem_getD0 hdr1 (hh1L ▸ by decide) rfl]; exact hcId
  have hlen1 : hdr1.getD 128 0#64 = 1#64 := by
    rw [← bv64_getElem_getD0 hdr1 (hh1L ▸ by decide) rfl]; exact hcLen
  have hb0Eq : hdr1[64]'(hh1L ▸ by decide) = hdr1.getD 64 0#64 :=
    bv64_getElem_getD0 hdr1 (hh1L ▸ by decide) rfl
  have hb0LtT : (hdr1.getD 64 0#64).toNat < (hdr1.getD 1 0#64).toNat := by
    have h1 := (hwf1.2.2.2.2.2.2.2.2.1 0 (by rw [hsp1]; decide)).1
    simp only [Nat.add_zero, hlen1, show (1#64 : BitVec 64).toNat = 1 from rfl] at h1
    exact h1
  have hb0Lt : (hdr1.getD 64 0#64).toNat < unit.toNat :=
    Nat.lt_of_lt_of_le hb0LtT hwf1.2.2.2.1
  have hb0LtM : (hdr1[64]'(hh1L ▸ by decide)).toNat < tm1.length := by
    rw [hb0Eq, htm1L]; exact hb0Lt
  have hb0LtC : (hdr1[64]'(hh1L ▸ by decide)).toNat < tc1.length := by
    rw [hb0Eq, htc1L]; exact hb0Lt
  refine kit_wp_mul_add (wp_load_array64 (kit_addr_mul8_var (bv64PtrTmon work unit) _)
    hb0LtM (sep4_3 hsep1) ?_)
  refine kit_wp_mul_add (wp_load_array64 (kit_addr_mul8_var (bv64PtrTcoef work unit) _)
    hb0LtC (sep4_4 hsep1) ?_)
  have hm0Eq : tm1[(hdr1[64]'(hh1L ▸ by decide)).toNat]'hb0LtM =
      tm1.getD (hdr1.getD 64 0#64).toNat 0#64 := by
    rw [bv64_getElem_getD0 tm1 hb0LtM rfl, hb0Eq]
  have hm0Lt : (tm1[(hdr1[64]'(hh1L ▸ by decide)).toNat]'hb0LtM).toNat < pool1.length := by
    rw [hm0Eq]
    have hmV := hwf1.2.2.2.2.2.2.2.1 (hdr1.getD 64 0#64).toNat hb0LtT
    have h1 := hmV.1; have h2 := hmV.2.1; omega
  refine kit_wp_mul_add (wp_load_array64 (kit_addr_mul8_var (bv64PtrPool work) _)
    hm0Lt (sep4_2 hsep1) ?_)
  refine kit_wp_jnz_ne (fun _ => by rw [wp_ret]; exact hfail) fun hcP0 => ?_
  refine kit_wp_jnz_ne (fun hcC0 => ?_) (fun _ => by rw [wp_ret]; exact hfail)
  rw [wp_ret]; dsimp only [Arg.val] at hcP0 hcC0
  have hp0Eq : pool1.getD (tm1.getD (hdr1.getD 64 0#64).toNat 0#64).toNat 0#64 = 0#64 := by
    rw [← hm0Eq, ← bv64_getElem_getD0 pool1 hm0Lt rfl]; exact hcP0
  have hc0Ne : tc1.getD (hdr1.getD 64 0#64).toNat 0#64 ≠ 0#64 := by
    rw [← hb0Eq, ← bv64_getElem_getD0 tc1 hb0LtC rfl]; exact hcC0
  refine hQ 1#64 hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b m1 hm1 fun _ ctx hhyps0 =>
    bv64_cert_unsat_contradiction htm1L htc1L hwf1 hideal1 hsp1 hid1 hlen1 hp0Eq hc0Ne ctx
      fun h hh => ?_
  rw [hext1.2.2.2.2.2.1] at hh
  rw [bv64Extends_hypDen hwf0 hp0L hp1L htm0L htm1L htc0L htc1L hext1 hwf1 hh ctx]
  exact hhyps0 h hh

/-! ## 3. Top-Level `crp_bv64_check_words` & `crp_bv64_check` WP Proofs -/

private theorem crp_bv64_check_words_wp (Γ : Env)
    (hHyps : Γ.Has "crp_bv64_load_hyps" bv64LoadHypsSpec)
    (hDiff : Γ.Has "crp_bv64_eval_diff" bv64EvalDiffSpec)
    (hCertEq : Γ.Has "crp_bv64_check_cert_eq" bv64CheckCertEqSpec)
    (hCertUnsat : Γ.Has "crp_bv64_check_cert_unsat" bv64CheckCertUnsatSpec) :
    ∀ xs m Q X, bv64CheckWordsSpec xs m Q X → Func.wp Γ crp_bv64_check_words_body xs m Q X := by
  rintro ⟨(prob : BitVec 64), (pwords : BitVec 64), (cert : BitVec 64), (cwords : BitVec 64),
    (work : BitVec 64), (wwords : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨ps, cs, ws, R, hm, hpsL, hcsL, hwsL, hps58, hcs58, hws58, hQ⟩
  have hfail0 : Q (0#64, ()) mem := hQ 0#64 ws mem rfl hm (fun h => absurd h (by decide))
  unfold Func.wp crp_bv64_check_words_body; dsimp only [op1, op2]
  refine kit_wp_jnz_ult (fun _ => by rw [wp_ret]; exact hfail0) fun hcP => ?_
  refine kit_wp_jnz_ult (fun _ => by rw [wp_ret]; exact hfail0) fun hcW => ?_
  dsimp only [Arg.val] at hcP hcW
  have hp2 : 2 ≤ ps.length := hpsL.symm ▸ hcP
  have hw2560 : 2560 ≤ ws.length := hwsL.symm ▸ hcW
  obtain ⟨_, hu64, hfitW⟩ := bv64_unit_of_wwords hwsL hw2560 hws58
  have hp0lt : 0 < ps.length := Nat.lt_of_lt_of_le (by decide) hp2
  have hp1lt : 1 < ps.length := Nat.lt_of_lt_of_le (by decide) hp2
  refine kit_wp_step_sub_i64 (kit_wp_step_lshr3_i64 (kit_wp_mul_add
    (wp_load_array64 (i := 0) (kit_addr_mul8_imm prob 0) hp0lt (sep_prob_front hm) ?_)))
  refine kit_wp_step_and_i64 (kit_wp_jnz_ne (fun _ => by rw [wp_ret]; exact hfail0) fun _ => ?_)
  refine kit_wp_step_lshr_i64 (kit_wp_mul_add
    (wp_load_array64 (i := 1) (kit_addr_mul8_imm prob 1) hp1lt (sep_prob_front hm) ?_))
  refine kit_wp_step_and_i64 ?_
  have h2048lt : 2048 < ws.length := by omega
  have hlt : ∀ {k}, k < 2048 → k < ws.length := fun hk => Nat.lt_trans hk h2048lt
  refine kit_wp_mul_add (wp_store_array64 (kit_addr_mul8_imm work 0) (hlt (by decide))
    (sep_work_front hm) fun m1 hm1 => ?_)
  refine kit_wp_mul_add (wp_store_array64 (kit_addr_mul8_imm work 1) (set_len (hlt (by decide)))
    hm1 fun m2 hm2 => ?_)
  refine kit_wp_mul_add (wp_store_array64 (kit_addr_mul8_imm work 2)
    (set_len (set_len (hlt (by decide)))) hm2 fun m3 hm3 => ?_)
  refine kit_wp_mul_add (wp_store_array64 (kit_addr_mul8_imm work 3)
    (set_len (set_len (set_len (hlt (by decide))))) hm3 fun m4 hm4 => ?_)
  refine kit_wp_mul_add (wp_store_array64 (kit_addr_mul8_imm work 4)
    (set_len (set_len (set_len (set_len (hlt (by decide)))))) hm4 fun m5 hm5 => ?_)
  refine kit_wp_mul_add (wp_store_array64 (kit_addr_mul8_imm work 2048)
    (set_len (set_len (set_len (set_len (set_len h2048lt))))) hm5 fun m6 hm6 => ?_)
  dsimp only [Arg.val] at hm6
  have hpk6L : ((((((ws.set 0 1).set 1 0).set 2 0).set 3 0).set 4 0).set 2048 0).length =
      ws.length := by
    repeat rw [List.length_set]
  have hfail1 : Q (0#64, ()) m6 :=
    hQ 0#64 _ m6 hpk6L (sep_work_back hm6) (fun h => absurd h (by decide))
  obtain ⟨hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, tail,
    htailL, hwm0, hwf0, hideal0, hsp0, hnh0, hns0⟩ :=
    bv64_work_init_split hu64 hfitW hws58 rfl hm6
  have hwm0' : (bv64RpnKit.WorkMem work ((wwords - 2048#64) >>> (3 : Nat)).toNat hdr0
      ⟨pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20⟩ ⋆ array64 prob ps ⋆
      (array64 (work + BitVec.ofNat 64
        (8 * (2048 + 8 * ((wwords - 2048#64) >>> (3 : Nat)).toNat)))
        tail ⋆ array64 cert cs ⋆ R)) m6 := sep_cast hwm0 (by ac_rfl)
  have hideal0' : bv64RpnKit.IdealSound hdr0 ⟨pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20⟩ :=
    (bv64RpnKit_ideal_iff _ _).mpr hideal0
  have hw0Eq : ps[0]'hp0lt = ps.getD 0 0#64 := bv64_getElem_getD0 ps hp0lt rfl
  have hw1Eq : ps[1]'hp1lt = ps.getD 1 0#64 := bv64_getElem_getD0 ps hp1lt rfl
  refine kit_wp_jnz_eq (fun hcMode0 => ?_) fun _ => ?_
  · -- Mode 0 (`RING_EQ`)
    refine kit_wp_jnz_ne (fun _ => by rw [wp_ret]; exact hfail1) fun hcN2 => ?_
    dsimp only [Arg.val] at hcMode0 hcN2
    have hmode0 : (ps.getD 0 0#64 >>> 32).toNat = 0 := by
      rw [← hw0Eq]; change (ps[0]'hp0lt >>> (32 : Nat)).toNat = 0
      have hc' : ps[0]'hp0lt >>> (32 : Nat) = 0#64 := hcMode0
      rw [hc']; rfl
    have hn2 : (ps.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat = 2 := by
      have hc' : ps[1]'hp1lt &&& 0xFFFFFFFF#64 = 2#64 := hcN2
      rw [← hw1Eq, hc']; rfl
    exact bv64RpnKit.check_words_mode0_wp (Bv64ProbValid ps) "crp_bv64_eval_diff" Γ
      (bv64_has_evalDiff hDiff) prob pwords cert work ((wwords - 2048#64) >>> (3 : Nat))
      ps cs ws.length hdr0 _ _ R m6 Q X hpsL hps58 hsp0 hwf0 hideal0' hwm0'
      (fun _ _ _ _ hm' => bv64_work_rejoin htailL hfitW hws58 hm')
      (fun h => ⟨hp2, Or.inl ⟨hmode0, hn2, fun ctx => h ⟨⟩ ctx⟩⟩) hQ
  · refine kit_wp_jnz_eq (fun hcMode1 => ?_) fun _ => ?_
    · -- Mode 1 (`IDEAL_EQ`)
      refine kit_wp_jnz_ult (fun _ => by rw [wp_ret]; exact hfail1) fun hcGe2 => ?_
      refine kit_wp_step_sub_i64
        (kit_wp_jnz_ugt (fun _ => by rw [wp_ret]; exact hfail1) fun hcLe256 => ?_)
      dsimp only [Arg.val] at hcMode1 hcGe2 hcLe256
      have hmode1 : (ps.getD 0 0#64 >>> 32).toNat = 1 := by
        rw [← hw0Eq]; change (ps[0]'hp0lt >>> (32 : Nat)).toNat = 1
        have hc' : ps[0]'hp0lt >>> (32 : Nat) = 1#64 := hcMode1
        rw [hc']; rfl
      have hn2 : 2 ≤ (ps.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat := by
        rw [← hw1Eq]; exact hcGe2
      have hmEq : ((ps[1]'hp1lt &&& 4294967295#64) - 2#64).toNat =
          (ps.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat - 2 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          rw [← hw1Eq, show (0xFFFFFFFF#64 : BitVec 64) = 4294967295#64 from rfl] at hn2
          exact hn2)), show (2#64 : BitVec 64).toNat = 2 from rfl, hw1Eq]
      exact bv64RpnKit.check_words_mode1_wp (Bv64ProbValid ps)
        "crp_bv64_load_hyps" "crp_bv64_eval_diff" "crp_bv64_check_cert_eq" Γ
        (bv64_has_loadHyps hHyps) (bv64_has_evalDiff hDiff) (bv64_has_checkCertEq hCertEq)
        prob pwords cert cwords work ((wwords - 2048#64) >>> (3 : Nat))
        ((ps[1]'hp1lt &&& 4294967295#64) - 2#64) ps cs ws.length hdr0 _ _ R m6 Q X
        hpsL hps58 hp2 hcsL hcs58 hcLe256 hsp0 hnh0 hns0 hwf0 hideal0' hwm0'
        (fun _ _ _ _ hm' => bv64_work_rejoin htailL hfitW hws58 hm')
        (fun h => ⟨hp2, Or.inr (Or.inl ⟨hmode1, hn2, fun ctx hhyps => by
          simpa [denoteGoalLhsK, denoteGoalRhsK, hmEq] using
            h ⟨⟩ ctx (by simpa [hmEq] using hhyps)⟩)⟩) hQ
    · -- Mode 2 (`IDEAL_UNSAT`)
      refine kit_wp_jnz_eq (fun hcMode2 => ?_) fun _ => by rw [wp_ret]; exact hfail1
      refine kit_wp_jnz_ugt (fun _ => by rw [wp_ret]; exact hfail1) fun hcLe256 => ?_
      dsimp only [Arg.val] at hcMode2 hcLe256
      have hmode2 : (ps.getD 0 0#64 >>> 32).toNat = 2 := by
        rw [← hw0Eq]; change (ps[0]'hp0lt >>> (32 : Nat)).toNat = 2
        have hc' : ps[0]'hp0lt >>> (32 : Nat) = 2#64 := hcMode2
        rw [hc']; rfl
      exact bv64RpnKit.check_words_mode2_wp (Bv64ProbValid ps) _
        "crp_bv64_load_hyps" "crp_bv64_check_cert_unsat" Γ
        (bv64_has_loadHyps hHyps) (bv64_has_checkCertUnsat hCertUnsat)
        prob pwords cert cwords work ((wwords - 2048#64) >>> (3 : Nat))
        (ps[1]'hp1lt &&& 4294967295#64) ps cs ws.length hdr0 _ _ R m6 Q X
        hpsL hps58 hp2 hcsL hcs58 hcLe256 hsp0 hnh0 hns0 hwf0 hideal0' hwm0'
        (fun _ _ _ _ hm' => bv64_work_rejoin htailL hfitW hws58 hm')
        (fun hdrH _ hnhH hhypsDen hunsat =>
          ⟨hp2, Or.inr (Or.inr ⟨hmode2, fun ctx hhypsIn =>
            hunsat ctx fun h hh => by
              rw [hnhH] at hh
              exact hhypsDen ⟨⟩ ctx (by
                simpa [hw1Eq, show (0xFFFFFFFF#64 : BitVec 64) = 4294967295#64 from rfl]
                  using hhypsIn) h hh⟩)⟩) hQ

/-- `crp_bv64_check` satisfies `bv64CheckSpec`. -/
public theorem crp_bv64_check_wp (Γ : Env)
    (hWords : Γ.Has "crp_bv64_check_words" bv64CheckWordsSpec) :
    ∀ xs m Q X, bv64CheckSpec xs m Q X → Func.wp Γ crp_bv64_check_body xs m Q X :=
  crp_check_kit_wp Bv64ProbValid Γ hWords

/-! ## 4. Profile A Environment & `crpBv64_moduleOk` -/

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
