/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntCheckLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `GrindCheckers.CommRing.IntCertProofs`: Profile B Certificate Checker WP Proofs

Proves (`<= std3`, `0` sorry):
* `crp_int_check_cert_eq_wp`
* `crp_int_check_cert_unsat_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC

/-! ## 1. `crp_int_check_cert_eq_wp` -/

/-- `crp_int_check_cert_eq` satisfies `intCheckCertEqSpec`. -/
public theorem crp_int_check_cert_eq_wp (Γ : Env)
    (hRpn : Γ.Has "crp_int_eval_rpn" intEvalRpnSpec)
    (hAddSub : Γ.Has "crp_int_op_addsub" intOpAddSubSpec) :
    ∀ xs m Q X, intCheckCertEqSpec xs m Q X → Func.wp Γ crp_int_check_cert_eq_body xs m Q X := by
  rintro ⟨cert, cwords, work, unit, ⟨⟩⟩ mem Q X
    ⟨hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0, cs, R, hm,
      hcsL, hcs58, hsp0, hwf0, hideal0, hQ⟩
  refine func_wp_of_renameCalls bv64ToIntSym Γ crp_bv64_check_cert_eq_body
    crp_int_check_cert_eq_body (cert, cwords, work, unit, ()) mem Q X rfl ?_
  exact intRpnKit.check_cert_eq_wp (fun s => Γ (bv64ToIntSym s)) (int_has_evalRpn hRpn)
    (int_has_opAddSub hAddSub) (cert, cwords, work, unit, ()) mem Q X
    ⟨hdr0, ⟨pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0⟩, cs, R, hm,
      hcsL, hcs58, hsp0, hwf0, (intRpnKit_ideal_iff _ _).mpr hideal0,
      fun r hdr' st' m' hm' hpost => hQ r hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon st'.tmpCoef
        st'.ix st'.ix2 st'.bnPool st'.bnA st'.bnB st'.bnOut m' hm'
        fun hr {α : Type} [inst : CommRing α] ctx hhyps => hpost hr ⟨α, inst⟩ ctx hhyps⟩

/-! ## 2. `crp_int_check_cert_unsat_wp` -/

private structure IntUnsatCtx0 (cert work unit : BitVec 64)
    (hdr0 pool0 tm0 tc0 bp0 cs : List (BitVec 64)) (R : Mem 64 → Prop)
    (Q : Tup Val [i64] → Mem 64 → Prop) : Prop where
  hp0L : pool0.length = 3 * unit.toNat
  htm0L : tm0.length = unit.toNat
  htc0L : tc0.length = unit.toNat
  hbp0L : bp0.length = 4 * unit.toNat
  hwf0 : IntStateWf unit.toNat hdr0 pool0 tm0 tc0 bp0
  hQ : ∀ (r : BitVec 64)
    (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' : List (BitVec 64))
    (mem' : Mem 64),
    (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
      bnB' bnOut' ⋆ array64 cert cs ⋆ R) mem' →
    (r = 1#64 → ∀ {α : Type} [CommRing α] [IsCharP α 0] (ctx : Context α),
      (∀ h < (hdr0.getD 3 0#64).toNat, intHypDen ctx hdr0 pool0 tm0 tc0 bp0 h = 0) → False) →
    Q (r, ()) mem'

private structure IntUnsatCtx1 (cert work unit : BitVec 64)
    (hdr0 pool0 tm0 tc0 bp0 cs hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b bp1 bnA1 bnB1 bnO1 :
      List (BitVec 64)) (R R1 : Mem 64 → Prop) (Q : Tup Val [i64] → Mem 64 → Prop) : Prop where
  c0 : IntUnsatCtx0 cert work unit hdr0 pool0 tm0 tc0 bp0 cs R Q
  hbp1L : bp1.length = 4 * unit.toNat
  hwf1 : IntStateWf unit.toNat hdr1 pool1 tm1 tc1 bp1
  hideal1 : IntIdealSound hdr1 pool1 tm1 tc1 bp1
  hext1 : IntExtends hdr0 pool0 tm0 tc0 bp0 hdr1 pool1 tm1 tc1 bp1
  hre1 : ∀ m', (array64 work hdr1 ⋆ array64 (intPtrPool work) pool1 ⋆
      array64 (intPtrTmon work unit) tm1 ⋆ array64 (intPtrTcoef work unit) tc1 ⋆ R1) m' →
    (IntWorkMem work unit.toNat hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b bp1 bnA1 bnB1 bnO1 ⋆
      (array64 cert cs ⋆ R)) m'

private structure IntUnsatPtrs3 (work unit pP pTM pTC : BitVec 64) : Prop where
  hpP : pP = intPtrPool work
  hpTM : pTM = intPtrTmon work unit
  hpTC : pTC = intPtrTcoef work unit

/-- `crp_int_check_cert_unsat` satisfies `intCheckCertUnsatSpec`. -/
public theorem crp_int_check_cert_unsat_wp (Γ : Env)
    (hRpn : Γ.Has "crp_int_eval_rpn" intEvalRpnSpec) :
    ∀ xs m Q X, intCheckCertUnsatSpec xs m Q X →
      Func.wp Γ crp_int_check_cert_unsat_body xs m Q X := by
  rintro ⟨(cert : BitVec 64), (cwords : BitVec 64), (work : BitVec 64), (unit : BitVec 64), ⟨⟩⟩
    mem Q X
    ⟨hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0, cs, R, hm,
      hcsL, hcs58, _, hwf0, hideal0, hQ⟩
  obtain ⟨_, hp0L, htm0L, htc0L, hbp0L, _, _, _, _, _⟩ :=
    intWorkMem_split_hdr (by have h := hm; rw [sep_assoc] at h; exact h)
  have hctx0 : IntUnsatCtx0 cert work unit hdr0 pool0 tm0 tc0 bp0 cs R Q :=
    ⟨hp0L, htm0L, htc0L, hbp0L, hwf0, hQ⟩
  have hcsLe : cwords.toNat ≤ cs.length := by omega
  have hcs59 : cs.length < 2 ^ 59 := by omega
  clear hp0L htm0L htc0L hbp0L hcsL hcs58 hQ
  unfold Func.wp crp_int_check_cert_unsat_body; dsimp only
  sym =>
    fcall hRpn using hm
    rename_i rC hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b bp1 bnA1 bnB1 bnO1 m1 hevalC
    ftactic => clear hwf0 hideal0 hcsLe hcs59
    fsteps_nogrp
    · tactic =>
        exact hctx0.hQ 0#64 _ _ _ _ _ _ _ _ _ _ _ _ m1 (by simpa only [sep_assoc] using hm)
          (fun h => absurd h (by decide))
    · ftactic =>
        obtain ⟨hwf1, hideal1, hext1, _⟩ := hevalC hc
        obtain ⟨hh1L, hp1L, htm1L, htc1L, hbp1L, hu64, hu58, R1, hsep1, hre1⟩ :=
          intWorkMem_split_hptc_ro hm
        have hctx1 : IntUnsatCtx1 cert work unit hdr0 pool0 tm0 tc0 bp0 cs hdr1 pool1 tm1 tc1
            tmpM1 tmpC1 ix1a ix1b bp1 bnA1 bnB1 bnO1 R R1 Q :=
          ⟨hctx0, hbp1L, hwf1, hideal1, hext1, hre1⟩
        clear hm hevalC hc hctx0 hbp1L hwf1 hideal1 hext1 hre1
      fsteps
      · tactic =>
          have hwm := hctx1.hre1 m1 hsep1; rw [← sep_assoc] at hwm
          exact hctx1.c0.hQ 0#64 _ _ _ _ _ _ _ _ _ _ _ _ m1 hwm (fun h => absurd h (by decide))
      · tactic =>
          have hwm := hctx1.hre1 m1 hsep1; rw [← sep_assoc] at hwm
          exact hctx1.c0.hQ 0#64 _ _ _ _ _ _ _ _ _ _ _ _ m1 hwm (fun h => absurd h (by decide))
      · tactic =>
          have hwm := hctx1.hre1 m1 hsep1; rw [← sep_assoc] at hwm
          exact hctx1.c0.hQ 0#64 _ _ _ _ _ _ _ _ _ _ _ _ m1 hwm (fun h => absurd h (by decide))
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
            have h1 := (hctx1.hwf1.2.2.2.2.2.2.2.2.2.2.1 0 (by rw [hsp1]; decide)).1
            simp only [Nat.add_zero, hlen1, show (1#64 : BitVec 64).toNat = 1 from rfl] at h1; omega
          have htt1 : (hdr1.getD 1 0#64).toNat ≤ unit.toNat := hctx1.hwf1.2.2.2.2.2.1
          generalize hb0V : hdr1[64]'(by omega) = b0 at ⊢
          have hb0Eq : b0 = hdr1.getD 64 0#64 :=
            hb0V.symm.trans (bv64_getElem_getD0 hdr1 (by omega) rfl)
          have hb0LtM : b0.toNat < tm1.length := by rw [hb0Eq]; omega
          have hb0LtC : b0.toNat < tc1.length := by rw [hb0Eq]; omega
          dsimp only [intPtrPool, intPtrTmon, intPtrTcoef] at hsep1
          generalize hpTC : work + 2048 * 8 + 3 * unit * 8 + unit * 8 = pTC at hsep1 ⊢
          generalize hpTM : work + 2048 * 8 + 3 * unit * 8 = pTM at hsep1 ⊢
          generalize hpP : work + 2048 * 8 = pP at hsep1 ⊢
          have hptrs : IntUnsatPtrs3 work unit pP pTM pTC := ⟨hpP.symm, hpTM.symm, hpTC.symm⟩
          clear hpP hpTM hpTC hcSp hcId hc hcLen hb0V
          sym =>
            fsteps
            tactic =>
              generalize hm0V : tm1[b0.toNat]'hb0LtM = m0 at ⊢
              have hm0Eq : m0 = tm1.getD b0.toNat 0#64 :=
                hm0V.symm.trans (bv64_getElem_getD0 tm1 hb0LtM rfl)
              have hm0Val : MonValid pool1 (hdr1.getD 0 0#64).toNat m0.toNat := by
                rw [hm0Eq, hb0Eq]; exact (hctx1.hwf1.2.2.2.2.2.2.2.2.2.1 _ hb0Lt).1
              have hm0Lt : m0.toNat < pool1.length := by
                have := hm0Val.1; have := hm0Val.2.1; omega
              clear hm0V hm0Val
              sym =>
                fsteps
                · tactic =>
                    rw [hptrs.hpP, hptrs.hpTM, hptrs.hpTC] at hsep1
                    have hwm := hctx1.hre1 m1 hsep1; rw [← sep_assoc] at hwm
                    exact hctx1.c0.hQ 0#64 _ _ _ _ _ _ _ _ _ _ _ _ m1 hwm
                      (fun h => absurd h (by decide))
                · tactic =>
                    rename_i hcP0
                    have hcC0 := hc
                    have hp0Eq : pool1.getD (tm1.getD (hdr1.getD 64 0#64).toNat 0#64).toNat 0#64 =
                        0#64 := by
                      rw [← hb0Eq, ← hm0Eq, ← bv64_getElem_getD0 pool1 hm0Lt rfl]; exact hcP0
                    have hc0Ne : tc1.getD (hdr1.getD 64 0#64).toNat 0#64 ≠ 1#64 := by
                      rw [← hb0Eq, ← bv64_getElem_getD0 tc1 hb0LtC rfl]; exact hcC0
                    rw [hptrs.hpP, hptrs.hpTM, hptrs.hpTC] at hsep1
                    have hwm := hctx1.hre1 m1 hsep1; rw [← sep_assoc] at hwm
                    refine hctx1.c0.hQ 1#64 _ _ _ _ _ _ _ _ _ _ _ _ m1 hwm
                      fun _ α _ _ ctx hhyps0 => ?_
                    refine int_cert_unsat_contradiction htm1L htc1L hctx1.hwf1 hctx1.hideal1
                      hsp1 hid1 hlen1 hp0Eq hc0Ne ctx fun h hh => ?_
                    rw [hctx1.hext1.2.2.2.2.2.2.2.1] at hh
                    rw [intExtends_hypDen hctx1.c0.hwf0 hctx1.c0.hp0L hp1L hctx1.c0.htm0L htm1L
                      hctx1.c0.htc0L htc1L hctx1.c0.hbp0L hctx1.hbp1L hctx1.hext1 hctx1.hwf1 hh ctx]
                    exact hhyps0 h hh
                · tactic =>
                    rw [hptrs.hpP, hptrs.hpTM, hptrs.hpTC] at hsep1
                    have hwm := hctx1.hre1 m1 hsep1; rw [← sep_assoc] at hwm
                    exact hctx1.c0.hQ 0#64 _ _ _ _ _ _ _ _ _ _ _ _ m1 hwm
                      (fun h => absurd h (by decide))

end LeanQbe.T.Examples.GrindCheckers.CommRing
