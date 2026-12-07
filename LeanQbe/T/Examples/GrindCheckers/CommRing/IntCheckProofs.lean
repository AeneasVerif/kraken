/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntCertProofs
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `GrindCheckers.CommRing.IntCheckProofs`: Profile B Top-Level Checker WP Proofs

Proves (`<= std3`, `0` sorry):
* `crp_int_check_words_wp`
* `crp_int_check_wp`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

private structure IntWordsCtx0 (prob cert work : BitVec 64)
    (ps cs ws : List (BitVec 64)) (R : Mem 64 → Prop)
    (Q : Tup Val [i64] → Mem 64 → Prop) : Prop where
  hQ : ∀ (r : BitVec 64) (ws' : List (BitVec 64)) (mem' : Mem 64),
    ws'.length = ws.length →
    (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ws' ⋆ R) mem' →
    (r = 1#64 → IntProbValid ps) →
    Q (r, ()) mem'

private structure IntWordsMode0Ctx (prob cert work unit : BitVec 64)
    (ps cs ws hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b bp1 bnA1 bnB1 bnO1 tail : List (BitVec 64))
    (R R1 : Mem 64 → Prop) (Q : Tup Val [i64] → Mem 64 → Prop) : Prop where
  c0 : IntWordsCtx0 prob cert work ps cs ws R Q
  hp2 : 2 ≤ ps.length
  hmode0 : (ps.getD 0 0#64 >>> 32).toNat = 0
  hn2 : (ps.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat = 2
  htailL : tail.length = ws.length - (2048 + 16 * unit.toNat)
  hfitW : 2048 + 16 * unit.toNat ≤ ws.length
  hws58 : ws.length < 2 ^ 58
  hdiffDen : ∀ {α : Type} [CommRing α] (ctx : Context α),
    intStkDen ctx hdr1 pool1 tm1 tc1 bp1 0 =
      denoteHeadExprK ctx (wordStream (ps.drop (2#64 : BitVec 64).toNat)) -
        denoteHeadExprK ctx (skipOneExprK (wordStream (ps.drop (2#64 : BitVec 64).toNat)))
  hre1 : ∀ hdr' m', hdr'.length = 2048 → (array64 work hdr' ⋆ R1) m' →
    (IntWorkMem work unit.toNat hdr' pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b bp1 bnA1 bnB1 bnO1 ⋆
      (array64 prob ps ⋆
        (array64 (work + BitVec.ofNat 64 (8 * (2048 + 16 * unit.toNat))) tail ⋆
          (array64 cert cs ⋆ R)))) m'

private theorem int_words_init {prob pwords cert work wwords : BitVec 64}
    {ps cs ws : List (BitVec 64)} (pk8 : List (BitVec 64)) {R : Mem 64 → Prop} {m1 : Mem 64}
    (hpsL : ps.length = pwords.toNat) (hwsL : ws.length = wwords.toNat)
    (hws58 : ws.length < 2 ^ 58)
    (hcP : ¬pwords.toNat < (2#64 : BitVec 64).toNat)
    (hcW : ¬wwords.toNat < (3072#64 : BitVec 64).toNat)
    (hpk8 : pk8 = (((((((ws.set 0 1#64).set 1 0#64).set 2 0#64).set 3 0#64).set
      4 0#64).set 7 1#64).set 2048 0#64).set
      (((2048#64 + 9#64 * ((wwords - 2048#64) >>> (4 : Nat))) * 8#64).toNat / 8) 0#64)
    (hm1 : (array64 work pk8 ⋆ (array64 prob ps ⋆ array64 cert cs ⋆ R)) m1) :
    let u := (wwords - 2048#64) >>> (4 : Nat)
    2 ≤ ps.length ∧ 2048 + 16 * u.toNat ≤ ws.length ∧
    ∃ (hdr0 pool0 tm0 tc0 tmpM0 tmpC0 ix0 ix20 bp0 bnA0 bnB0 bnO0 tail : List (BitVec 64)),
      tail.length = ws.length - (2048 + 16 * u.toNat) ∧
      (IntWorkMem work u.toNat hdr0 pool0 tm0 tc0 tmpM0 tmpC0 ix0 ix20 bp0 bnA0 bnB0 bnO0 ⋆
        array64 prob ps ⋆
        (array64 (work + BitVec.ofNat 64 (8 * (2048 + 16 * u.toNat))) tail ⋆
          array64 cert cs ⋆ R)) m1 ∧
      IntStateWf u.toNat hdr0 pool0 tm0 tc0 bp0 ∧
      IntIdealSound hdr0 pool0 tm0 tc0 bp0 ∧
      hdr0.getD 2 0#64 = 0#64 ∧ hdr0.getD 3 0#64 = 0#64 ∧ hdr0.getD 4 0#64 = 0#64 := by
  intro u
  have hp2 : 2 ≤ ps.length := by rw [show (2#64 : BitVec 64).toNat = 2 from rfl] at hcP; omega
  have hw3072 : 3072 ≤ ws.length := by
    rw [show (3072#64 : BitVec 64).toNat = 3072 from rfl] at hcW; omega
  obtain ⟨_, hu64, hfitW⟩ := int_unit_of_wwords hwsL hw3072 hws58
  have hpk8' := hpk8.trans (int_pk8_full (by omega))
  obtain ⟨hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0, tail,
    htailL, hwm0, hwf0, hideal0, hsp0, hnh0, hns0⟩ :=
    int_work_init_split hu64 hfitW hws58 hpk8' hm1
  exact ⟨hp2, hfitW, hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0, tail,
    htailL, by framecalc using hwm0, hwf0, hideal0, hsp0, hnh0, hns0⟩

/-- `crp_int_check_words` satisfies `intCheckWordsSpec`. -/
public theorem crp_int_check_words_wp (Γ : Env)
    (hHyps : Γ.Has "crp_int_load_hyps" intLoadHypsSpec)
    (hDiff : Γ.Has "crp_int_eval_diff" intEvalDiffSpec)
    (hCertEq : Γ.Has "crp_int_check_cert_eq" intCheckCertEqSpec)
    (hCertUnsat : Γ.Has "crp_int_check_cert_unsat" intCheckCertUnsatSpec) :
    ∀ xs m Q X, intCheckWordsSpec xs m Q X → Func.wp Γ crp_int_check_words_body xs m Q X := by
  rintro ⟨prob, pwords, cert, cwords, work, wwords, ⟨⟩⟩ mem Q X
    ⟨ps, cs, ws, R, hm, hpsL, hcsL, hwsL, hps58, hcs58, hws58, hQ⟩
  have hctx0 : IntWordsCtx0 prob cert work ps cs ws R Q := ⟨hQ⟩
  clear hQ
  unfold Func.wp crp_int_check_words_body
  sym =>
    fsteps_nogrp
    · tactic => exact hctx0.hQ 0#64 ws mem rfl hm (fun h => absurd h (by decide))
    · tactic => exact hctx0.hQ 0#64 ws mem rfl hm (fun h => absurd h (by decide))
    · tactic => exact hctx0.hQ 0#64 ws mem rfl hm (fun h => absurd h (by decide))
    · tactic =>
        refine hctx0.hQ 0#64 _ _ ?_ (by framecalc) (fun h => absurd h (by decide)); simp [*]
    · -- Mode 0 (`RING_EQ`)
      ftactic =>
        rename_i hcP hcW _ _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ _ pk4 hpk4 _ _
          _ pk5 hpk5 _ _ _ pk6 hpk6 _ _ _ pk7 hpk7 _ _ m1 pk8 hpk8 _ _ hcMode0
        have hcNe := hc
        obtain ⟨hp2, hfitW, hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0,
          tail, htailL, hwmD, hwf0, hideal0, hsp0, _, _⟩ :=
          int_words_init pk8 (cs := cs) (R := R) (m1 := m1) hpsL hwsL hws58 hcP hcW
            (by rw [hpk8, hpk7, hpk6, hpk5, hpk4, hpk3, hpk2, hpk1]) (by framecalc)
        have hmode0 : (ps.getD 0 0#64 >>> 32).toNat = 0 := by
          rw [← bv64_getElem_getD0 ps (by omega : 0 / 8 < ps.length) rfl]; rw [hcMode0]; rfl
        have hn2 : (ps.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat = 2 := by
          have h2 : ps[8 / 8]'(by omega) &&& 4294967295#64 = 2#64 := by simpa using hcNe
          rw [← bv64_getElem_getD0 ps (by omega : 8 / 8 < ps.length) rfl,
            show (0xFFFFFFFF#64 : BitVec 64) = 4294967295#64 from rfl, h2]; rfl
      fcall hDiff using hwmD
      rename_i rD hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b bp1 bnA1 bnB1 bnO1 m2 hdiffP
      ftactic => clear hwmD hwf0 hideal0 hsp0
      fsteps_nogrp
      · tactic =>
          obtain ⟨ws', hws'L, hmF⟩ :=
            int_work_rejoin htailL hfitW hws58 (m := m2) (by framecalc using hm)
          exact hctx0.hQ 0#64 ws' m2 hws'L (by framecalc using hmF) (fun h => absurd h (by decide))
      · ftactic =>
          obtain ⟨_, _, _, _, hdiffDen⟩ := hdiffP hc
          obtain ⟨hh1L, _, _, _, _, _, _, R1, hsep1, hre1⟩ := intWorkMem_split_hdr hm
          have hctxM0 : IntWordsMode0Ctx prob cert work ((wwords - 2048#64) >>> (4 : Nat))
              ps cs ws hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b bp1 bnA1 bnB1 bnO1 tail R R1 Q :=
            ⟨hctx0, hp2, hmode0, hn2, htailL, hfitW, hws58, hdiffDen, hre1⟩
          clear hm hdiffP hc hctx0 hp2 hmode0 hn2 htailL hfitW hdiffDen hre1
        fsteps_nogrp
        · tactic =>
            have hlen0 : hdr1.getD 128 0#64 = 0#64 := by
              rw [← bv64_getElem_getD0 hdr1 (by omega : 1024 / 8 < hdr1.length) rfl]; exact hc
            have hwm1 := hctxM0.hre1 hdr1 m2 hh1L hsep1
            obtain ⟨ws', hws'L, hmF⟩ := int_work_rejoin hctxM0.htailL hctxM0.hfitW hctxM0.hws58
              (m := m2) (by framecalc using hwm1)
            refine hctxM0.c0.hQ 1#64 ws' m2 hws'L (by framecalc using hmF) fun _ =>
              ⟨hctxM0.hp2, Or.inl ⟨hctxM0.hmode0, hctxM0.hn2, fun ctx => ?_⟩⟩
            have hd := hctxM0.hdiffDen ctx
            have hz : intStkDen ctx hdr1 pool1 tm1 tc1 bp1 0 = 0 := by
              unfold intStkDen
              simp only [Nat.add_zero, hlen0, show (0#64 : BitVec 64).toNat = 0 from rfl,
                polySlice_zero, polyDenB]
            rw [hz, show (2#64 : BitVec 64).toNat = 2 from rfl, ← probBody_wordStream] at hd
            exact int_eq_of_sub_eq_zero hd.symm
        · tactic =>
            have hwm1 := hctxM0.hre1 hdr1 m2 hh1L hsep1
            obtain ⟨ws', hws'L, hmF⟩ := int_work_rejoin hctxM0.htailL hctxM0.hfitW hctxM0.hws58
              (m := m2) (by framecalc using hwm1)
            exact hctxM0.c0.hQ 0#64 ws' m2 hws'L (by framecalc using hmF)
              (fun h => absurd h (by decide))
    · tactic =>
        refine hctx0.hQ 0#64 _ _ ?_ (by framecalc) (fun h => absurd h (by decide)); simp [*]
    · tactic =>
        refine hctx0.hQ 0#64 _ _ ?_ (by framecalc) (fun h => absurd h (by decide)); simp [*]
    · -- Mode 1 (`IDEAL_EQ`)
      ftactic =>
        rename_i hcP hcW _ _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ _ pk4 hpk4 _ _
          _ pk5 hpk5 _ _ _ pk6 hpk6 _ _ _ pk7 hpk7 _ _ m1 pk8 hpk8 _ _ _ hcMode1 hcN2
        have hcM256 := hc
        obtain ⟨hp2, hfitW, hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0,
          tail, htailL, hwmH, hwf0, hideal0, hsp0, hnh0, hns0⟩ :=
          int_words_init pk8 (cs := cs) (R := R) (m1 := m1) hpsL hwsL hws58 hcP hcW
            (by rw [hpk8, hpk7, hpk6, hpk5, hpk4, hpk3, hpk2, hpk1]) (by framecalc)
        have hmode1 : (ps.getD 0 0#64 >>> 32).toNat = 1 := by
          rw [← bv64_getElem_getD0 ps (by omega : 0 / 8 < ps.length) rfl]; rw [hcMode1]; rfl
        have hw1Eq : ps[8 / 8]'(by omega) = ps.getD 1 0#64 := bv64_getElem_getD0 ps (by omega) rfl
        have hn2 : 2 ≤ (ps.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat := by
          change ¬(ps[8 / 8]'(by omega) &&& 4294967295#64).toNat < (2#64 : BitVec 64).toNat at hcN2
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
      fcall hHyps using hwmH
      rename_i pos0 hdrH poolH tmH tcH tmpMH tmpCH ixH1 ixH2 bpH bnAH bnBH bnOH mH hhypsP
      ftactic => clear hwmH hwf0 hideal0 hsp0 hnh0 hns0
      fsteps_nogrp
      · tactic =>
          obtain ⟨ws', hws'L, hmF⟩ :=
            int_work_rejoin htailL hfitW hws58 (m := mH) (by framecalc using hm)
          exact hctx0.hQ 0#64 ws' mH hws'L (by framecalc using hmF) (fun h => absurd h (by decide))
      · ftactic =>
          obtain ⟨_, hwfH, hidealH, hspH, hnhH, hskipH, hhypsDenH⟩ := hhypsP hc
          obtain ⟨_, hpHL, htmHL, htcHL, hbpHL, _, _, _, _, _⟩ := intWorkMem_split_hdr hm
          have hwmD := hm
        fcall hDiff using hwmD
        rename_i rD hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b bp1 bnA1 bnB1 bnO1 m2 hdiffP
        ftactic => clear hwmD
        fsteps_nogrp
        · tactic =>
            obtain ⟨ws', hws'L, hmF⟩ :=
              int_work_rejoin htailL hfitW hws58 (m := m2) (by framecalc using hm)
            exact hctx0.hQ 0#64 ws' m2 hws'L (by framecalc using hmF) (fun h =>
                absurd h (by decide))
        · ftactic =>
            obtain ⟨hwf1, hideal1, hext1, hsp1, hdiffDen⟩ := hdiffP hc
            obtain ⟨_, hp1L, htm1L, htc1L, hbp1L, _, _, _, _, _⟩ := intWorkMem_split_hdr hm
            let uNat := ((wwords - 2048#64) >>> (4 : Nat)).toNat
            have hwmC : (IntWorkMem work uNat hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b bp1 bnA1
                bnB1 bnO1 ⋆ array64 cert cs ⋆
                (array64 (work + BitVec.ofNat 64 (8 * (2048 + 16 * uNat))) tail ⋆
                  array64 prob ps ⋆ R)) m2 := by framecalc using hm
            clear hm
          fcall hCertEq using hwmC
          rename_i rC hdr2 pool2 tm2 tc2 tmpM2 tmpC2 ix2a ix2b bp2 bnA2 bnB2 bnO2 m3 hcertP
          ftactic => clear hwmC hideal1 hsp1
          fsteps_nogrp
          tactic =>
            obtain ⟨ws', hws'L, hmF⟩ :=
              int_work_rejoin htailL hfitW hws58 (m := m3) (by framecalc using hm)
            refine hctx0.hQ rC ws' m3 hws'L (by framecalc using hmF) fun hrC =>
              ⟨hp2, Or.inr (Or.inl ⟨hmode1, hn2, fun ctx hhypsIn => ?_⟩)⟩
            have hhyps1 : ∀ h < (hdr1.getD 3 0#64).toNat,
                intHypDen ctx hdr1 pool1 tm1 tc1 bp1 h = 0 := by
              intro h hh
              rw [hext1.2.2.2.2.2.2.2.1, hnhH] at hh
              rw [intExtends_hypDen hwfH hpHL hp1L htmHL htm1L htcHL htc1L hbpHL hbp1L hext1 hwf1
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
            exact int_eq_of_sub_eq_zero hd.symm
    · tactic =>
        refine hctx0.hQ 0#64 _ _ ?_ (by framecalc) (fun h => absurd h (by decide)); simp [*]
    · -- Mode 2 (`IDEAL_UNSAT`)
      ftactic =>
        rename_i hcP hcW _ _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ _ pk4 hpk4 _ _
          _ pk5 hpk5 _ _ _ pk6 hpk6 _ _ _ pk7 hpk7 _ _ m1 pk8 hpk8 _ _ _ _ hcMode2
        have hcM256 := hc
        obtain ⟨hp2, hfitW, hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0,
          tail, htailL, hwmH, hwf0, hideal0, hsp0, hnh0, hns0⟩ :=
          int_words_init pk8 (cs := cs) (R := R) (m1 := m1) hpsL hwsL hws58 hcP hcW
            (by rw [hpk8, hpk7, hpk6, hpk5, hpk4, hpk3, hpk2, hpk1]) (by framecalc)
        have hmode2 : (ps.getD 0 0#64 >>> 32).toNat = 2 := by
          rw [← bv64_getElem_getD0 ps (by omega : 0 / 8 < ps.length) rfl]; rw [hcMode2]; rfl
        have hw1Eq : ps[8 / 8]'(by omega) = ps.getD 1 0#64 := bv64_getElem_getD0 ps (by omega) rfl
        have hm256 : (ps[8 / 8]'(by omega) &&& 4294967295#64).toNat ≤ 256 := by
          change ¬ (256#64 : BitVec 64).toNat <
            (ps[8 / 8]'(by omega) &&& 4294967295#64).toNat at hcM256
          rw [show (256#64 : BitVec 64).toNat = 256 from rfl] at hcM256; omega
      fcall hHyps using hwmH
      rename_i pos0 hdrH poolH tmH tcH tmpMH tmpCH ixH1 ixH2 bpH bnAH bnBH bnOH mH hhypsP
      ftactic => clear hwmH hwf0 hideal0 hsp0 hnh0 hns0
      fsteps_nogrp
      · tactic =>
          obtain ⟨ws', hws'L, hmF⟩ :=
            int_work_rejoin htailL hfitW hws58 (m := mH) (by framecalc using hm)
          exact hctx0.hQ 0#64 ws' mH hws'L (by framecalc using hmF) (fun h => absurd h (by decide))
      · ftactic =>
          obtain ⟨_, hwfH, hidealH, hspH, hnhH, _, hhypsDenH⟩ := hhypsP hc
          let uNat := ((wwords - 2048#64) >>> (4 : Nat)).toNat
          have hwmC : (IntWorkMem work uNat hdrH poolH tmH tcH tmpMH tmpCH ixH1 ixH2 bpH bnAH bnBH
              bnOH ⋆ array64 cert cs ⋆
              (array64 (work + BitVec.ofNat 64 (8 * (2048 + 16 * uNat))) tail ⋆
                array64 prob ps ⋆ R)) mH := by framecalc using hm
          clear hm
        fcall hCertUnsat using hwmC
        rename_i rC hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b bp1 bnA1 bnB1 bnO1 m2 hunsatP
        ftactic => clear hwmC hwfH hidealH hspH
        fsteps_nogrp
        tactic =>
          obtain ⟨ws', hws'L, hmF⟩ :=
            int_work_rejoin htailL hfitW hws58 (m := m2) (by framecalc using hm)
          refine hctx0.hQ rC ws' m2 hws'L (by framecalc using hmF) fun hrC =>
            ⟨hp2, Or.inr (Or.inr ⟨hmode2, fun ctx hhypsIn => ?_⟩)⟩
          exact hunsatP hrC ctx fun h hh => by
            rw [hnhH] at hh
            exact hhypsDenH ctx (by
              simpa [hw1Eq, show (0xFFFFFFFF#64 : BitVec 64) = 4294967295#64 from rfl] using
                hhypsIn) h hh
    · tactic =>
        refine hctx0.hQ 0#64 _ _ ?_ (by framecalc) (fun h => absurd h (by decide)); simp [*]

/-- `crp_int_check` satisfies `intCheckSpec`. -/
public theorem crp_int_check_wp (Γ : Env)
    (hWords : Γ.Has "crp_int_check_words" intCheckWordsSpec) :
    ∀ xs m Q X, intCheckSpec xs m Q X → Func.wp Γ crp_int_check_body xs m Q X := by
  rintro ⟨prob, plen, cert, clen, work, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, cb, wb, R, hm, hpl, hcl, hwl, hpb60, hcb60, hwb60, hQ⟩
  unfold Func.wp crp_int_check_body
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

end LeanQbe.T.Examples.GrindCheckers.CommRing
