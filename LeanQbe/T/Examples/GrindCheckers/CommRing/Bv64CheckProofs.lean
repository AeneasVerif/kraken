/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.Bv64EvalProofs
import LeanQbe.T.Examples.GrindCheckers.CommRing.RpnEvalStepKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# `GrindCheckers.CommRing.Bv64CheckProofs`: Profile A Top-Level Checker WP & `ModuleOk`

Proves (`<= std3`, `0` sorry):
* `crp_bv64_eval_diff_wp`, `crp_bv64_check_cert_eq_wp`, `crp_bv64_check_cert_unsat_wp`.
* `crp_bv64_check_words_wp`, `crp_bv64_check_wp`.
* `crpBv64Env` and `crpBv64_moduleOk : ModuleOk crpBv64Env crpBv64Module`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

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

/-- `crp_bv64_eval_diff` satisfies `bv64EvalDiffSpec`. -/
public theorem crp_bv64_eval_diff_wp (Γ : Env)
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
  exact bv64RpnKit.check_cert_eq_wp Γ (bv64_has_evalRpn hEval) (bv64_has_opAddSub hAdd)
    (cert, cwords, work, unit, ()) mem Q X
    ⟨hdr0, ⟨pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20⟩, cs, R, hm, hcsL, hcs58, hsp0, hwf0,
      (bv64RpnKit_ideal_iff _ _).mpr hideal0,
      fun r hdr' st' m' hm' hpost => hQ r hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon st'.tmpCoef
        st'.ix st'.ix2 m' hm' fun hr ctx hhyps => hpost hr ⟨⟩ ctx hhyps⟩

private structure UnsatPtrs3 (work unit pP pTM pTC : BitVec 64) : Prop where
  hpP : pP = bv64PtrPool work
  hpTM : pTM = bv64PtrTmon work unit
  hpTC : pTC = bv64PtrTcoef work unit

/-- `crp_bv64_check_cert_unsat` satisfies `bv64CheckCertUnsatSpec`. -/
public theorem crp_bv64_check_cert_unsat_wp (Γ : Env)
    (hEval : Γ.Has "crp_bv64_eval_rpn" bv64EvalRpnSpec) :
    ∀ xs m Q X, bv64CheckCertUnsatSpec xs m Q X →
      Func.wp Γ crp_bv64_check_cert_unsat_body xs m Q X := by
  rintro ⟨(cert : BitVec 64), (cwords : BitVec 64), (work : BitVec 64), (unit : BitVec 64), ⟨⟩⟩
    mem Q X
    ⟨hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, cs, R, hm, hcsL, hcs58, hsp0, hwf0,
      hideal0, hQ⟩
  obtain ⟨_, hp0L, htm0L, htc0L, _, _, _, _, _, _, _⟩ :=
    bv64WorkMem_to_sep (by have h := hm; rw [sep_assoc] at h; exact h)
  unfold Func.wp crp_bv64_check_cert_unsat_body
  dsimp only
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
            rw [← bv64_getElem_getD0 hdr1 (by omega : 2 < hdr1.length) rfl]; exact hcSp
          have hid1 : hdr1.getD 192 0#64 = 1#64 := by
            rw [← bv64_getElem_getD0 hdr1 (by omega : 192 < hdr1.length) rfl]; exact hcId
          have hlen1 : hdr1.getD 128 0#64 = 1#64 := by
            rw [← bv64_getElem_getD0 hdr1 (by omega : 128 < hdr1.length) rfl]; exact hcLen
          have hb0Lt : (hdr1.getD 64 0#64).toNat < (hdr1.getD 1 0#64).toNat := by
            have h1 := (hwf1.2.2.2.2.2.2.2.2.1 0 (by rw [hsp1]; decide)).1
            simp only [Nat.add_zero, hlen1, show (1#64 : BitVec 64).toNat = 1 from rfl] at h1
            omega
          have htt1 : (hdr1.getD 1 0#64).toNat ≤ unit.toNat := hwf1.2.2.2.1
          generalize hb0V : hdr1[64]'(by omega) = b0 at ⊢
          have hb0Eq : b0 = hdr1.getD 64 0#64 :=
            hb0V.symm.trans (bv64_getElem_getD0 hdr1 (by omega) rfl)
          have hb0LtM : b0.toNat < tm1.length := by rw [hb0Eq]; omega
          have hb0LtC : b0.toNat < tc1.length := by rw [hb0Eq]; omega
          dsimp only [bv64PtrPool, bv64PtrTmon, bv64PtrTcoef] at hsep1
          generalize hpTC : work + 2048 * 8 + 2 * unit * 8 + unit * 8 = pTC at hsep1 ⊢
          generalize hpTM : work + 2048 * 8 + 2 * unit * 8 = pTM at hsep1 ⊢
          generalize hpP : work + 2048 * 8 = pP at hsep1 ⊢
          have hptrs : UnsatPtrs3 work unit pP pTM pTC := ⟨hpP.symm, hpTM.symm, hpTC.symm⟩
          clear hpP hpTM hpTC
          sym =>
            fsteps_nogrp
            tactic =>
              generalize hm0V : tm1[b0.toNat]'hb0LtM = m0 at ⊢
              have hm0Eq : m0 = tm1.getD b0.toNat 0#64 :=
                hm0V.symm.trans (bv64_getElem_getD0 tm1 hb0LtM rfl)
              have hm0Val : MonValid pool1 (hdr1.getD 0 0#64).toNat m0.toNat := by
                rw [hm0Eq, hb0Eq]; exact hwf1.2.2.2.2.2.2.2.1 _ hb0Lt
              have hm0Lt : m0.toNat < pool1.length := by
                have := hm0Val.1; have := hm0Val.2.1; omega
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
                      rw [← bv64_getElem_getD0 pool1 hm0Lt rfl]; exact hcP0
                    have hc0Ne : tc1.getD b0.toNat 0#64 ≠ 0#64 := by
                      rw [← bv64_getElem_getD0 tc1 hb0LtC rfl]; exact hcC0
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

private theorem check_sep_w3 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ D))) m) : (C ⋆ (A ⋆ B ⋆ D)) m :=
  sep_cast h (by ac_rfl)

private theorem check_sep_assoc_l4 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ D))) m) : (A ⋆ B ⋆ C ⋆ D) m :=
  sep_cast h (by ac_rfl)

private theorem bv64_words_init {prob pwords cert work wwords : BitVec 64}
    {ps cs ws : List (BitVec 64)} (pk6 : List (BitVec 64)) {R : Mem 64 → Prop} {m1 : Mem 64}
    (hpsL : ps.length = pwords.toNat) (hwsL : ws.length = wwords.toNat)
    (hws58 : ws.length < 2 ^ 58)
    (hcP : ¬pwords.toNat < (2#64 : BitVec 64).toNat)
    (hcW : ¬wwords.toNat < (2560#64 : BitVec 64).toNat)
    (hpk6 : pk6 = (((((ws.set 0 1#64).set 1 0#64).set 2 0#64).set 3 0#64).set
      4 0#64).set 2048 0#64)
    (hm1 : (array64 work pk6 ⋆ (array64 prob ps ⋆ array64 cert cs ⋆ R)) m1) :
    let u := (wwords - 2048#64) >>> (3 : Nat)
    2 ≤ ps.length ∧ 2048 + 8 * u.toNat ≤ ws.length ∧
    ∃ (hdr0 pool0 tm0 tc0 tmpM0 tmpC0 ix0 ix20 tail : List (BitVec 64)),
      tail.length = ws.length - (2048 + 8 * u.toNat) ∧
      (Bv64WorkMem work u.toNat hdr0 pool0 tm0 tc0 tmpM0 tmpC0 ix0 ix20 ⋆
        array64 prob ps ⋆
        (array64 (work + BitVec.ofNat 64 (8 * (2048 + 8 * u.toNat))) tail ⋆
          array64 cert cs ⋆ R)) m1 ∧
      Bv64StateWf u.toNat hdr0 pool0 tm0 tc0 ∧
      Bv64IdealSound hdr0 pool0 tm0 tc0 ∧
      hdr0.getD 2 0#64 = 0#64 ∧ hdr0.getD 3 0#64 = 0#64 ∧ hdr0.getD 4 0#64 = 0#64 := by
  intro u
  have hp2 : 2 ≤ ps.length := by
    rw [show (2#64 : BitVec 64).toNat = 2 from rfl] at hcP; omega
  have hw2560 : 2560 ≤ ws.length := by
    rw [show (2560#64 : BitVec 64).toNat = 2560 from rfl] at hcW; omega
  obtain ⟨_, hu64, hfitW⟩ := bv64_unit_of_wwords hwsL hw2560 hws58
  obtain ⟨hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, tail, htailL, hwm0,
    hwf0, hideal0, hsp0, hnh0, hns0⟩ := bv64_work_init_split hu64 hfitW hws58 hpk6 hm1
  exact ⟨hp2, hfitW, hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, tail, htailL,
    sep_cast hwm0 (by ac_rfl), hwf0, hideal0, hsp0, hnh0, hns0⟩

private theorem bv64_ps_mode {ps : List (BitVec 64)} {k : BitVec 64}
    (hp2 : 2 ≤ ps.length) (hc : ps[0]'(Nat.lt_of_lt_of_le (by decide) hp2) >>> 32 = k) :
    (ps.getD 0 0#64 >>> 32).toNat = k.toNat := by
  rw [← bv64_getElem_getD0 ps (Nat.lt_of_lt_of_le (by decide) hp2) rfl, hc]

/-- `crp_bv64_check_words` satisfies `bv64CheckWordsSpec`. -/
public theorem crp_bv64_check_words_wp (Γ : Env)
    (hHyps : Γ.Has "crp_bv64_load_hyps" bv64LoadHypsSpec)
    (hDiff : Γ.Has "crp_bv64_eval_diff" bv64EvalDiffSpec)
    (hCertEq : Γ.Has "crp_bv64_check_cert_eq" bv64CheckCertEqSpec)
    (hCertUnsat : Γ.Has "crp_bv64_check_cert_unsat" bv64CheckCertUnsatSpec) :
    ∀ xs m Q X, bv64CheckWordsSpec xs m Q X → Func.wp Γ crp_bv64_check_words_body xs m Q X := by
  rintro ⟨(prob : BitVec 64), (pwords : BitVec 64), (cert : BitVec 64), (cwords : BitVec 64),
    (work : BitVec 64), (wwords : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨ps, cs, ws, R, hm, hpsL, hcsL, hwsL, hps58, hcs58, hws58, hQ⟩
  unfold Func.wp crp_bv64_check_words_body
  dsimp only
  sym =>
    fsteps
    · tactic => exact hQ 0#64 ws mem rfl hm (fun h => absurd h (by decide))
    · tactic => exact hQ 0#64 ws mem rfl hm (fun h => absurd h (by decide))
    · tactic => exact hQ 0#64 ws mem rfl hm (fun h => absurd h (by decide))
    · tactic =>
        refine hQ 0#64 _ _ ?_ (check_sep_assoc_l4 (by assumption)) (fun h => absurd h (by decide))
        simp only [*, List.length_set]
    · -- Mode 0 (`RING_EQ`)
      tactic =>
        rename_i hcP hcW _ _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ _ pk4 hpk4 _ _
          _ pk5 hpk5 _ _ m1 pk6 hpk6 _ _ hcMode0
        have hm1W := check_sep_w3 (by assumption)
        obtain ⟨hp2, hfitW, hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, tail, htailL,
          hwm0, hwf0, hideal0, hsp0, _, _⟩ :=
          bv64_words_init pk6 hpsL hwsL hws58 hcP hcW
            (by rw [hpk6, hpk5, hpk4, hpk3, hpk2, hpk1]) hm1W
        have hmode0 := bv64_ps_mode hp2 hcMode0
        have hp1 : 1 < ps.length := Nat.lt_of_lt_of_le (by decide) hp2
        have hn2 : (ps.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat = 2 := by
          have h2 : ps[1]'hp1 &&& 4294967295#64 = 2#64 := by simpa using hc
          rw [← bv64_getElem_getD0 ps hp1 rfl,
            show (0xFFFFFFFF#64 : BitVec 64) = 4294967295#64 from rfl, h2]; rfl
        exact bv64RpnKit.check_words_mode0_wp (Bv64ProbValid ps) "crp_bv64_eval_diff" Γ
          (bv64_has_evalDiff hDiff) prob pwords cert work ((wwords - 2048#64) >>> (3 : Nat))
          ps cs ws.length hdr0 ⟨pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20⟩ _ R m1 Q X
          hpsL hps58 hsp0 hwf0 ((bv64RpnKit_ideal_iff _ _).mpr hideal0) hwm0
          (fun _ _ _ _ hm' => bv64_work_rejoin htailL hfitW hws58 hm')
          (fun h => ⟨hp2, Or.inl ⟨hmode0, hn2, fun ctx => h ⟨⟩ ctx⟩⟩) hQ
    · tactic =>
        refine hQ 0#64 _ _ ?_ (check_sep_assoc_l4 (by assumption)) (fun h => absurd h (by decide))
        simp only [*, List.length_set]
    · tactic =>
        refine hQ 0#64 _ _ ?_ (check_sep_assoc_l4 (by assumption)) (fun h => absurd h (by decide))
        simp only [*, List.length_set]
    · -- Mode 1 (`IDEAL_EQ`)
      tactic =>
        rename_i hcP hcW _ _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ _ pk4 hpk4 _ _
          _ pk5 hpk5 _ _ m1 pk6 hpk6 _ _ _ hcMode1 hcN2
        have hm1W := check_sep_w3 (by assumption)
        obtain ⟨hp2, hfitW, hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, tail, htailL,
          hwm0, hwf0, hideal0, hsp0, hnh0, hns0⟩ :=
          bv64_words_init pk6 hpsL hwsL hws58 hcP hcW
            (by rw [hpk6, hpk5, hpk4, hpk3, hpk2, hpk1]) hm1W
        have hmode1 := bv64_ps_mode hp2 hcMode1
        have hp1 : 1 < ps.length := Nat.lt_of_lt_of_le (by decide) hp2
        have hw1Eq : ps[1]'hp1 = ps.getD 1 0#64 := bv64_getElem_getD0 ps hp1 rfl
        have hn2 : 2 ≤ (ps.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat := by
          change ¬(ps[1]'hp1 &&& 4294967295#64).toNat < (2#64 : BitVec 64).toNat at hcN2
          rw [show (2#64 : BitVec 64).toNat = 2 from rfl] at hcN2
          rw [← hw1Eq, show (0xFFFFFFFF#64 : BitVec 64) = 4294967295#64 from rfl]; omega
        have hmEq : ((ps[1]'hp1 &&& 4294967295#64) - 2#64).toNat =
            (ps.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat - 2 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
            rw [← hw1Eq, show (0xFFFFFFFF#64 : BitVec 64) = 4294967295#64 from rfl] at hn2
            rw [show (2#64 : BitVec 64).toNat = 2 from rfl]; exact hn2)),
            show (2#64 : BitVec 64).toNat = 2 from rfl, hw1Eq]
        have hm256 : ((ps[1]'hp1 &&& 4294967295#64) - 2#64).toNat ≤ 256 := by
          change ¬(256#64 : BitVec 64).toNat <
            ((ps[1]'hp1 &&& 4294967295#64) - 2#64).toNat at hc
          rw [show (256#64 : BitVec 64).toNat = 256 from rfl] at hc; omega
        exact bv64RpnKit.check_words_mode1_wp (Bv64ProbValid ps)
          "crp_bv64_load_hyps" "crp_bv64_eval_diff" "crp_bv64_check_cert_eq" Γ
          (bv64_has_loadHyps hHyps) (bv64_has_evalDiff hDiff) (bv64_has_checkCertEq hCertEq)
          prob pwords cert cwords work ((wwords - 2048#64) >>> (3 : Nat))
          ((ps[1]'hp1 &&& 4294967295#64) - 2#64) ps cs ws.length hdr0
          ⟨pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20⟩ _ R m1 Q X
          hpsL hps58 hp2 hcsL hcs58 hm256 hsp0 hnh0 hns0 hwf0
          ((bv64RpnKit_ideal_iff _ _).mpr hideal0) hwm0
          (fun _ _ _ _ hm' => bv64_work_rejoin htailL hfitW hws58 hm')
          (fun h => ⟨hp2, Or.inr (Or.inl ⟨hmode1, hn2, fun ctx hhyps => by
            simpa [denoteGoalLhsK, denoteGoalRhsK, hmEq] using
              h ⟨⟩ ctx (by simpa [hmEq] using hhyps)⟩)⟩) hQ
    · tactic =>
        refine hQ 0#64 _ _ ?_ (check_sep_assoc_l4 (by assumption)) (fun h => absurd h (by decide))
        simp only [*, List.length_set]
    · -- Mode 2 (`IDEAL_UNSAT`)
      tactic =>
        rename_i hcP hcW _ _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ _ pk4 hpk4 _ _
          _ pk5 hpk5 _ _ m1 pk6 hpk6 _ _ _ _ hcMode2
        have hm1W := check_sep_w3 (by assumption)
        obtain ⟨hp2, hfitW, hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, tail, htailL,
          hwm0, hwf0, hideal0, hsp0, hnh0, hns0⟩ :=
          bv64_words_init pk6 hpsL hwsL hws58 hcP hcW
            (by rw [hpk6, hpk5, hpk4, hpk3, hpk2, hpk1]) hm1W
        have hmode2 := bv64_ps_mode hp2 hcMode2
        have hp1 : 1 < ps.length := Nat.lt_of_lt_of_le (by decide) hp2
        have hw1Eq : ps[1]'hp1 = ps.getD 1 0#64 := bv64_getElem_getD0 ps hp1 rfl
        have hm256 : (ps[1]'hp1 &&& 4294967295#64).toNat ≤ 256 := by
          change ¬(256#64 : BitVec 64).toNat < (ps[1]'hp1 &&& 4294967295#64).toNat at hc
          rw [show (256#64 : BitVec 64).toNat = 256 from rfl] at hc; omega
        exact bv64RpnKit.check_words_mode2_wp (Bv64ProbValid ps) _
          "crp_bv64_load_hyps" "crp_bv64_check_cert_unsat" Γ
          (bv64_has_loadHyps hHyps) (bv64_has_checkCertUnsat hCertUnsat)
          prob pwords cert cwords work ((wwords - 2048#64) >>> (3 : Nat))
          (ps[1]'hp1 &&& 4294967295#64) ps cs ws.length hdr0
          ⟨pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20⟩ _ R m1 Q X
          hpsL hps58 hp2 hcsL hcs58 hm256 hsp0 hnh0 hns0 hwf0
          ((bv64RpnKit_ideal_iff _ _).mpr hideal0) hwm0
          (fun _ _ _ _ hm' => bv64_work_rejoin htailL hfitW hws58 hm')
          (fun hdrH _ hnhH hhypsDen hunsat =>
            ⟨hp2, Or.inr (Or.inr ⟨hmode2, fun ctx hhypsIn =>
              hunsat ctx fun h hh => by
                rw [hnhH] at hh
                exact hhypsDen ⟨⟩ ctx (by
                  simpa [hw1Eq, show (0xFFFFFFFF#64 : BitVec 64) = 4294967295#64 from rfl]
                    using hhypsIn) h hh⟩)⟩) hQ
    · tactic =>
        refine hQ 0#64 _ _ ?_ (check_sep_assoc_l4 (by assumption)) (fun h => absurd h (by decide))
        simp only [*, List.length_set]

/-- `crp_bv64_check` satisfies `bv64CheckSpec`. -/
public theorem crp_bv64_check_wp (Γ : Env)
    (hWords : Γ.Has "crp_bv64_check_words" bv64CheckWordsSpec) :
    ∀ xs m Q X, bv64CheckSpec xs m Q X → Func.wp Γ crp_bv64_check_body xs m Q X :=
  crp_check_kit_wp Bv64ProbValid Γ hWords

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
