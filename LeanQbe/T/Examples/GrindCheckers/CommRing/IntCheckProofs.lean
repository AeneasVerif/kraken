/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntCertProofs
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `GrindCheckers.CommRing.IntCheckProofs`: Profile B Top-Level Checker WP Proofs

Proves (`<= std3`, `0` sorry):
* `crp_int_check_words_wp` (delegating Mode 0 / Mode 1 / Mode 2 to `intRpnKit` in `RpnEvalStepKit`)
* `crp_int_check_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC

private theorem int_has_loadHyps {Γ : Env} (h : Γ.Has "crp_int_load_hyps" intLoadHypsSpec) :
    Γ.Has "crp_int_load_hyps" intRpnKit.loadHypsSpec := by
  intro xs m Q X ⟨hdr, st, ps, R, hm, h1, h2, h3, h4, h5, h6, h7, hwf, hideal, hQ⟩
  refine h xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    st.bnPool, st.bnA, st.bnB, st.bnOut, ps, R, hm, h1, h2, h3, h4, h5, h6, h7, hwf,
    (intRpnKit_ideal_iff hdr st).mp hideal,
    fun pos hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hp =>
      hQ pos hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm'
        fun hpos => ?_⟩
  obtain ⟨a, hwf', hideal', b, c, d, e⟩ := hp hpos
  exact ⟨a, hwf', (intRpnKit_ideal_iff _ _).mpr hideal', b, c, d,
    fun ⟨α, inst⟩ ctx => @e α inst ctx⟩

private theorem int_has_evalDiff {Γ : Env} (h : Γ.Has "crp_int_eval_diff" intEvalDiffSpec) :
    Γ.Has "crp_int_eval_diff" intRpnKit.evalDiffSpec := by
  intro xs m Q X ⟨hdr, st, ps, R, hm, h1, h2, h3, hwf, hideal, hQ⟩
  refine h xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    st.bnPool, st.bnA, st.bnB, st.bnOut, ps, R, hm, h1, h2, h3, hwf,
    (intRpnKit_ideal_iff hdr st).mp hideal,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hp =>
      hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm' fun hr => ?_⟩
  obtain ⟨hwf', hideal', hext', h2', hden⟩ := hp hr
  exact ⟨hwf', (intRpnKit_ideal_iff _ _).mpr hideal', hext', h2',
    fun ⟨α, inst⟩ ctx => @hden α inst ctx⟩

private theorem int_has_checkCertEq {Γ : Env}
    (h : Γ.Has "crp_int_check_cert_eq" intCheckCertEqSpec) :
    Γ.Has "crp_int_check_cert_eq" intRpnKit.checkCertEqSpec := by
  intro xs m Q X ⟨hdr, st, cs, R, hm, h1, h2, h3, hwf, hideal, hQ⟩
  exact h xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    st.bnPool, st.bnA, st.bnB, st.bnOut, cs, R, hm, h1, h2, h3, hwf,
    (intRpnKit_ideal_iff hdr st).mp hideal,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hp =>
      hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm'
        fun hr ⟨α, inst⟩ ctx => @hp hr α inst ctx⟩

private theorem int_has_checkCertUnsat {Γ : Env}
    (h : Γ.Has "crp_int_check_cert_unsat" intCheckCertUnsatSpec) :
    Γ.Has "crp_int_check_cert_unsat"
      (intRpnKit.checkCertUnsatSpec fun hdr st =>
        ∀ {α : Type} [CommRing α] [IsCharP α 0] (ctx : Context α),
          (∀ j < (hdr.getD 3 0#64).toNat,
            intHypDen ctx hdr st.pool st.tmon st.tcoef st.bnPool j = 0) → False) := by
  intro xs m Q X ⟨hdr, st, cs, R, hm, h1, h2, h3, hwf, hideal, hQ⟩
  exact h xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    st.bnPool, st.bnA, st.bnB, st.bnOut, cs, R, hm, h1, h2, h3, hwf,
    (intRpnKit_ideal_iff hdr st).mp hideal,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' bp' ba' bb' bo' m' hm' hp =>
      hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2', bp', ba', bb', bo'⟩ m' hm' hp⟩

private theorem int_words_init {prob pwords cert work wwords : BitVec 64}
    {ps cs ws : List (BitVec 64)} (pk8 : List (BitVec 64)) {R : Mem 64 → Prop} {m1 : Mem 64}
    (hpsL : ps.length = pwords.toNat) (hwsL : ws.length = wwords.toNat)
    (hws58 : ws.length < 2 ^ 58)
    (hcP : ¬pwords.toNat < (2#64 : BitVec 64).toNat)
    (hcW : ¬wwords.toNat < (3072#64 : BitVec 64).toNat)
    (hpk8 : pk8 = (((((((ws.set 0 1#64).set 1 0#64).set 2 0#64).set 3 0#64).set
      4 0#64).set 7 1#64).set 2048 0#64).set (9 * ((wwords.toNat - 2048) / 16) + 2048) 0#64)
    (hm1 : (array64 work pk8 ⋆ (array64 prob ps ⋆ array64 cert cs ⋆ R)) m1) :
    let u := (wwords - 2048#64) >>> (4 : Nat)
    2 ≤ ps.length ∧ 2048 + 16 * u.toNat ≤ ws.length ∧
    ∃ (st0 : IntRpnSt) (hdr0 tail : List (BitVec 64)),
      tail.length = ws.length - (2048 + 16 * u.toNat) ∧
      (intRpnKit.WorkMem work u.toNat hdr0 st0 ⋆ array64 prob ps ⋆
        (array64 (work + BitVec.ofNat 64 (8 * (2048 + 16 * u.toNat))) tail ⋆
          array64 cert cs ⋆ R)) m1 ∧
      intRpnKit.StateWf u.toNat hdr0 st0 ∧ intRpnKit.IdealSound hdr0 st0 ∧
      hdr0.getD 2 0#64 = 0#64 ∧ hdr0.getD 3 0#64 = 0#64 ∧ hdr0.getD 4 0#64 = 0#64 := by
  intro u
  have hp2 : 2 ≤ ps.length := by rw [show (2#64 : BitVec 64).toNat = 2 from rfl] at hcP; omega
  have hw3072 : 3072 ≤ ws.length := by
    rw [show (3072#64 : BitVec 64).toNat = 3072 from rfl] at hcW; omega
  obtain ⟨_, hu64, hfitW⟩ := int_unit_of_wwords hwsL hw3072 hws58
  have huEq : (wwords.toNat - 2048) / 16 = u.toNat := by
    dsimp only [u]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      bv64_sub_ofNat_toNat wwords 2048 (by omega)]
  have hpk8' : pk8 = (((((((ws.set 0 1#64).set 1 0#64).set 2 0#64).set 3 0#64).set
      4 0#64).set 7 1#64).set 2048 0#64).set (2048 + 9 * u.toNat) 0#64 := by
    rw [hpk8, huEq, Nat.add_comm]
  obtain ⟨hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0, tail,
    htailL, hwm0, hwf0, hideal0, hsp0, hnh0, hns0⟩ :=
    int_work_init_split hu64 hfitW hws58 hpk8' hm1
  exact ⟨hp2, hfitW, ⟨pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0⟩,
    hdr0, tail, htailL, sep_cast hwm0 (by ac_rfl), hwf0,
    (intRpnKit_ideal_iff _ _).mpr hideal0, hsp0, hnh0, hns0⟩

private theorem int_sep_w3 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ D))) m) : (C ⋆ (A ⋆ B ⋆ D)) m :=
  sep_cast h (by ac_rfl)

private theorem int_sep_assoc_l4 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ D))) m) : (A ⋆ B ⋆ C ⋆ D) m :=
  sep_cast h (by ac_rfl)

/-- `crp_int_check_words` satisfies `intCheckWordsSpec`. -/
public theorem crp_int_check_words_wp (Γ : Env)
    (hHyps : Γ.Has "crp_int_load_hyps" intLoadHypsSpec)
    (hDiff : Γ.Has "crp_int_eval_diff" intEvalDiffSpec)
    (hCertEq : Γ.Has "crp_int_check_cert_eq" intCheckCertEqSpec)
    (hCertUnsat : Γ.Has "crp_int_check_cert_unsat" intCheckCertUnsatSpec) :
    ∀ xs m Q X, intCheckWordsSpec xs m Q X → Func.wp Γ crp_int_check_words_body xs m Q X := by
  rintro ⟨(prob : BitVec 64), (pwords : BitVec 64), (cert : BitVec 64), (cwords : BitVec 64),
      (work : BitVec 64), (wwords : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨ps, cs, ws, R, hm, hpsL, hcsL, hwsL, hps58, hcs58, hws58, hQ⟩
  unfold Func.wp crp_int_check_words_body; dsimp only
  sym =>
    fsteps
    · tactic => exact hQ 0#64 ws mem rfl hm (fun h => absurd h (by decide))
    · tactic => exact hQ 0#64 ws mem rfl hm (fun h => absurd h (by decide))
    · tactic => exact hQ 0#64 ws mem rfl hm (fun h => absurd h (by decide))
    · tactic =>
        refine hQ 0#64 _ _ ?_ (int_sep_assoc_l4 (by assumption)) (fun h => absurd h (by decide))
        simp only [*, List.length_set]
    · -- Mode 0 (`RING_EQ`)
      tactic =>
        rename_i hcP hcW _ _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ _ pk4 hpk4 _ _
          _ pk5 hpk5 _ _ _ pk6 hpk6 _ _ _ pk7 hpk7 _ _ m1 pk8 hpk8 _ _ hcMode0
        obtain ⟨hp2, hfitW, st0, hdr0, tail, htailL, hwm0, hwf0, hideal0, hsp0, _, _⟩ :=
          int_words_init pk8 (cs := cs) (R := R) (m1 := m1) hpsL hwsL hws58 hcP hcW
            (by rw [hpk8, hpk7, hpk6, hpk5, hpk4, hpk3, hpk2, hpk1]) (int_sep_w3 (by assumption))
        have hmode0 : (ps.getD 0 0#64 >>> 32).toNat = 0 := by
          rw [← bv64_getElem_getD0 ps (by omega : 0 < ps.length) rfl, hcMode0]; rfl
        have hn2 : (ps.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat = 2 := by
          have h2 : ps[1]'(by omega) &&& 4294967295#64 = 2#64 := by simpa using hc
          rw [← bv64_getElem_getD0 ps (by omega : 1 < ps.length) rfl,
            show (0xFFFFFFFF#64 : BitVec 64) = 4294967295#64 from rfl, h2]; rfl
        exact intRpnKit.check_words_mode0_wp (IntProbValid ps) "crp_int_eval_diff" Γ
          (int_has_evalDiff hDiff) prob pwords cert work ((wwords - 2048#64) >>> (4 : Nat))
          ps cs ws.length hdr0 st0 _ R m1 Q X hpsL hps58 hsp0 hwf0 hideal0 hwm0
          (fun _ _ _ _ hm' => int_work_rejoin htailL hfitW hws58 hm')
          (fun h => ⟨hp2, Or.inl ⟨hmode0, hn2,
            fun {α : Type} [inst : CommRing α] ctx => h ⟨α, inst⟩ ctx⟩⟩) hQ
    · tactic =>
        refine hQ 0#64 _ _ ?_ (int_sep_assoc_l4 (by assumption)) (fun h => absurd h (by decide))
        simp only [*, List.length_set]
    · tactic =>
        refine hQ 0#64 _ _ ?_ (int_sep_assoc_l4 (by assumption)) (fun h => absurd h (by decide))
        simp only [*, List.length_set]
    · -- Mode 1 (`IDEAL_EQ`)
      tactic =>
        rename_i hcP hcW _ _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ _ pk4 hpk4 _ _
          _ pk5 hpk5 _ _ _ pk6 hpk6 _ _ _ pk7 hpk7 _ _ m1 pk8 hpk8 _ _ _ hcMode1 hcN2
        obtain ⟨hp2, hfitW, st0, hdr0, tail, htailL, hwm0, hwf0, hideal0, hsp0, hnh0, hns0⟩ :=
          int_words_init pk8 (cs := cs) (R := R) (m1 := m1) hpsL hwsL hws58 hcP hcW
            (by rw [hpk8, hpk7, hpk6, hpk5, hpk4, hpk3, hpk2, hpk1]) (int_sep_w3 (by assumption))
        have hmode1 : (ps.getD 0 0#64 >>> 32).toNat = 1 := by
          rw [← bv64_getElem_getD0 ps (by omega : 0 < ps.length) rfl, hcMode1]; rfl
        have hw1Eq : ps[1]'(by omega) = ps.getD 1 0#64 := bv64_getElem_getD0 ps (by omega) rfl
        have hn2 : 2 ≤ (ps.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat := by
          change ¬(ps[1]'(by omega) &&& 4294967295#64).toNat < (2#64 : BitVec 64).toNat at hcN2
          rw [show (2#64 : BitVec 64).toNat = 2 from rfl] at hcN2
          rw [← hw1Eq, show (0xFFFFFFFF#64 : BitVec 64) = 4294967295#64 from rfl]; omega
        have hmEq : ((ps[1]'(by omega) &&& 4294967295#64) - 2#64).toNat =
            (ps.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat - 2 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
            rw [← hw1Eq, show (0xFFFFFFFF#64 : BitVec 64) = 4294967295#64 from rfl] at hn2
            rw [show (2#64 : BitVec 64).toNat = 2 from rfl]; exact hn2)),
            show (2#64 : BitVec 64).toNat = 2 from rfl, hw1Eq]
        have hm256 : ((ps[1]'(by omega) &&& 4294967295#64) - 2#64).toNat ≤ 256 := by
          change ¬(256#64 : BitVec 64).toNat <
            ((ps[1]'(by omega) &&& 4294967295#64) - 2#64).toNat at hc
          rw [show (256#64 : BitVec 64).toNat = 256 from rfl] at hc; omega
        exact intRpnKit.check_words_mode1_wp (IntProbValid ps)
          "crp_int_load_hyps" "crp_int_eval_diff" "crp_int_check_cert_eq" Γ
          (int_has_loadHyps hHyps) (int_has_evalDiff hDiff) (int_has_checkCertEq hCertEq)
          prob pwords cert cwords work ((wwords - 2048#64) >>> (4 : Nat))
          ((ps[1]'(by omega) &&& 4294967295#64) - 2#64) ps cs ws.length hdr0 st0 _ R m1 Q X
          hpsL hps58 hp2 hcsL hcs58 hm256 hsp0 hnh0 hns0 hwf0 hideal0 hwm0
          (fun _ _ _ _ hm' => int_work_rejoin htailL hfitW hws58 hm')
          (fun h => ⟨hp2, Or.inr (Or.inl ⟨hmode1, hn2,
            fun {α : Type} [inst : CommRing α] ctx hhyps => by
              simpa [denoteGoalLhsK, denoteGoalRhsK, hmEq] using
                h ⟨α, inst⟩ ctx (by simpa [hmEq] using hhyps)⟩)⟩) hQ
    · tactic =>
        refine hQ 0#64 _ _ ?_ (int_sep_assoc_l4 (by assumption)) (fun h => absurd h (by decide))
        simp only [*, List.length_set]
    · -- Mode 2 (`IDEAL_UNSAT`)
      tactic =>
        rename_i hcP hcW _ _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ _ pk4 hpk4 _ _
          _ pk5 hpk5 _ _ _ pk6 hpk6 _ _ _ pk7 hpk7 _ _ m1 pk8 hpk8 _ _ _ _ hcMode2
        obtain ⟨hp2, hfitW, st0, hdr0, tail, htailL, hwm0, hwf0, hideal0, hsp0, hnh0, hns0⟩ :=
          int_words_init pk8 (cs := cs) (R := R) (m1 := m1) hpsL hwsL hws58 hcP hcW
            (by rw [hpk8, hpk7, hpk6, hpk5, hpk4, hpk3, hpk2, hpk1]) (int_sep_w3 (by assumption))
        have hmode2 : (ps.getD 0 0#64 >>> 32).toNat = 2 := by
          rw [← bv64_getElem_getD0 ps (by omega : 0 < ps.length) rfl, hcMode2]; rfl
        have hw1Eq : ps[1]'(by omega) = ps.getD 1 0#64 := bv64_getElem_getD0 ps (by omega) rfl
        have hm256 : (ps[1]'(by omega) &&& 4294967295#64).toNat ≤ 256 := by
          change ¬(256#64 : BitVec 64).toNat < (ps[1]'(by omega) &&& 4294967295#64).toNat at hc
          rw [show (256#64 : BitVec 64).toNat = 256 from rfl] at hc; omega
        exact intRpnKit.check_words_mode2_wp (IntProbValid ps) _
          "crp_int_load_hyps" "crp_int_check_cert_unsat" Γ
          (int_has_loadHyps hHyps) (int_has_checkCertUnsat hCertUnsat)
          prob pwords cert cwords work ((wwords - 2048#64) >>> (4 : Nat))
          (ps[1]'(by omega) &&& 4294967295#64) ps cs ws.length hdr0 st0 _ R m1 Q X
          hpsL hps58 hp2 hcsL hcs58 hm256 hsp0 hnh0 hns0 hwf0 hideal0 hwm0
          (fun _ _ _ _ hm' => int_work_rejoin htailL hfitW hws58 hm')
          (fun hdrH _ hnhH hhypsDen hunsat =>
            ⟨hp2, Or.inr (Or.inr ⟨hmode2,
              fun {α : Type} [inst : CommRing α] [IsCharP α 0] ctx hhypsIn =>
                hunsat ctx fun h hh => by
                  rw [hnhH] at hh
                  exact hhypsDen ⟨α, inst⟩ ctx (by
                    simpa [hw1Eq, show (0xFFFFFFFF#64 : BitVec 64) = 4294967295#64 from rfl]
                      using hhypsIn) h hh⟩)⟩) hQ
    · tactic =>
        refine hQ 0#64 _ _ ?_ (int_sep_assoc_l4 (by assumption)) (fun h => absurd h (by decide))
        simp only [*, List.length_set]

/-- `crp_int_check` satisfies `intCheckSpec`. -/
public theorem crp_int_check_wp (Γ : Env)
    (hWords : Γ.Has "crp_int_check_words" intCheckWordsSpec) :
    ∀ xs m Q X, intCheckSpec xs m Q X → Func.wp Γ crp_int_check_body xs m Q X :=
  fun xs m Q X hspec =>
    func_wp_of_renameCalls bv64ToIntSym Γ crp_bv64_check_body crp_int_check_body xs m Q X rfl
      (crp_check_kit_wp IntProbValid (fun s => Γ (bv64ToIntSym s)) hWords xs m Q X hspec)

end LeanQbe.T.Examples.GrindCheckers.CommRing
