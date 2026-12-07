/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntCheckLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `GrindCheckers.CommRing.IntCertProofs`: Profile B Certificate Checker WP Proofs

Proves (`<= std3`, `0` sorry):
* `crp_int_check_cert_eq_wp`
* `crp_int_check_cert_unsat_wp`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

/-! ## 1. `crp_int_check_cert_eq_wp` -/

private structure CertEqQ (cert work unit : BitVec 64)
    (hdr0 pool0 tm0 tc0 bp0 cs : List (BitVec 64)) (R : Mem 64 → Prop)
    (Q : Tup Val [i64] → Mem 64 → Prop) : Prop where
  hQ : ∀ (r : BitVec 64)
    (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' : List (BitVec 64))
    (mem' : Mem 64),
    (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
      bnB' bnOut' ⋆ array64 cert cs ⋆ R) mem' →
    (r = 1#64 → ∀ {α : Type} [CommRing α] (ctx : Context α),
      (∀ h < (hdr0.getD 3 0#64).toNat, intHypDen ctx hdr0 pool0 tm0 tc0 bp0 h = 0) →
      intStkDen ctx hdr0 pool0 tm0 tc0 bp0 0 = 0) →
    Q (r, ()) mem'

private structure CertEqCtx0 (cert cwords work unit : BitVec 64)
    (hdr0 pool0 tm0 tc0 tmpM0 tmpC0 ix0 ix20 bp0 bnA0 bnB0 bnO0 cs : List (BitVec 64))
    (R R0 : Mem 64 → Prop) (Q : Tup Val [i64] → Mem 64 → Prop) : Prop where
  q : CertEqQ cert work unit hdr0 pool0 tm0 tc0 bp0 cs R Q
  hp0L : pool0.length = 3 * unit.toNat
  htm0L : tm0.length = unit.toNat
  htc0L : tc0.length = unit.toNat
  hbp0L : bp0.length = 4 * unit.toNat
  hcsL : cs.length = cwords.toNat
  hcs58 : cs.length < 2 ^ 58
  hsp0 : hdr0.getD 2 0#64 = 1#64
  hwf0 : IntStateWf unit.toNat hdr0 pool0 tm0 tc0 bp0
  hideal0 : IntIdealSound hdr0 pool0 tm0 tc0 bp0
  hre0 : ∀ hdr' m', hdr'.length = 2048 → (array64 work hdr' ⋆ R0) m' →
    (IntWorkMem work unit.toNat hdr' pool0 tm0 tc0 tmpM0 tmpC0 ix0 ix20 bp0 bnA0 bnB0 bnO0 ⋆
      (array64 cert cs ⋆ R)) m'

private structure CertEqCtx1 (cert cwords work unit : BitVec 64)
    (hdr0 pool0 tm0 tc0 tmpM0 tmpC0 ix0 ix20 bp0 bnA0 bnB0 bnO0 cs pkR : List (BitVec 64))
    (R R0 : Mem 64 → Prop) (Q : Tup Val [i64] → Mem 64 → Prop) : Prop where
  c0 : CertEqCtx0 cert cwords work unit hdr0 pool0 tm0 tc0 tmpM0 tmpC0 ix0 ix20 bp0 bnA0 bnB0 bnO0
    cs R R0 Q
  hpkR : pkR = hdr0.set 2 0#64
  hwfR : IntStateWf unit.toNat pkR pool0 tm0 tc0 bp0
  hnhR : pkR.getD 3 0#64 = hdr0.getD 3 0#64
  hhypR : ∀ h < (hdr0.getD 3 0#64).toNat, ∀ {α : Type} [CommRing α] (ctx : Context α),
    intHypDen ctx pkR pool0 tm0 tc0 bp0 h = intHypDen ctx hdr0 pool0 tm0 tc0 bp0 h

private structure CertEqCtx2 (cert cwords work unit : BitVec 64)
    (hdr0 pool0 tm0 tc0 tmpM0 tmpC0 ix0 ix20 bp0 bnA0 bnB0 bnO0 cs pkR
     hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b bp1 bnA1 bnB1 bnO1 : List (BitVec 64))
    (R R0 R1 : Mem 64 → Prop) (Q : Tup Val [i64] → Mem 64 → Prop) : Prop where
  c1 : CertEqCtx1 cert cwords work unit hdr0 pool0 tm0 tc0 tmpM0 tmpC0 ix0 ix20 bp0 bnA0 bnB0 bnO0
    cs pkR R R0 Q
  hp1L : pool1.length = 3 * unit.toNat
  htm1L : tm1.length = unit.toNat
  htc1L : tc1.length = unit.toNat
  hbp1L : bp1.length = 4 * unit.toNat
  hwf1 : IntStateWf unit.toNat hdr1 pool1 tm1 tc1 bp1
  hideal1 : IntIdealSound hdr1 pool1 tm1 tc1 bp1
  hext1 : IntExtends pkR pool0 tm0 tc0 bp0 hdr1 pool1 tm1 tc1 bp1
  hre1 : ∀ hdr' m', hdr'.length = 2048 → (array64 work hdr' ⋆ R1) m' →
    (IntWorkMem work unit.toNat hdr' pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b bp1 bnA1 bnB1 bnO1 ⋆
      (array64 cert cs ⋆ R)) m'

private structure CertEqPostAdd (cert work unit : BitVec 64)
    (hdr0 pool0 tm0 tc0 bp0 cs pool1 tm1 tc1 bp1 pk4 : List (BitVec 64))
    (R : Mem 64 → Prop) (Q : Tup Val [i64] → Mem 64 → Prop) : Prop where
  q : CertEqQ cert work unit hdr0 pool0 tm0 tc0 bp0 cs R Q
  hfinish : ∀ (hdr2 tm2 tc2 bp2 : List (BitVec 64)), hdr2.getD 128 0#64 = 0#64 →
    (∀ {α : Type} [CommRing α] (ctx : Context α),
      intStkDen ctx hdr2 pool1 tm2 tc2 bp2 ((pk4.getD 2 0#64).toNat - 2) =
        if (1 : Val i64) ≠ 0#64 then
          intStkDen ctx pk4 pool1 tm1 tc1 bp1 ((pk4.getD 2 0#64).toNat - 2) -
            intStkDen ctx pk4 pool1 tm1 tc1 bp1 ((pk4.getD 2 0#64).toNat - 1)
        else
          intStkDen ctx pk4 pool1 tm1 tc1 bp1 ((pk4.getD 2 0#64).toNat - 2) +
            intStkDen ctx pk4 pool1 tm1 tc1 bp1 ((pk4.getD 2 0#64).toNat - 1)) →
    ∀ {α : Type} [CommRing α] (ctx : Context α),
      (∀ h < (hdr0.getD 3 0#64).toNat, intHypDen ctx hdr0 pool0 tm0 tc0 bp0 h = 0) →
      intStkDen ctx hdr0 pool0 tm0 tc0 bp0 0 = 0

private structure CertEqEnd (cert work unit : BitVec 64)
    (hdr0 pool0 tm0 tc0 bp0 cs pool1 hdr2 tm2 tc2 tmpM2 tmpC2 ix2a ix2b bp2 bnA2 bnB2 bnO2 :
      List (BitVec 64)) (R R2 : Mem 64 → Prop) (Q : Tup Val [i64] → Mem 64 → Prop) : Prop where
  q : CertEqQ cert work unit hdr0 pool0 tm0 tc0 bp0 cs R Q
  hre2 : ∀ hdr' m', hdr'.length = 2048 → (array64 work hdr' ⋆ R2) m' →
    (IntWorkMem work unit.toNat hdr' pool1 tm2 tc2 tmpM2 tmpC2 ix2a ix2b bp2 bnA2 bnB2 bnO2 ⋆
      (array64 cert cs ⋆ R)) m'
  hdone : hdr2.getD 128 0#64 = 0#64 → ∀ {α : Type} [CommRing α] (ctx : Context α),
    (∀ h < (hdr0.getD 3 0#64).toNat, intHypDen ctx hdr0 pool0 tm0 tc0 bp0 h = 0) →
    intStkDen ctx hdr0 pool0 tm0 tc0 bp0 0 = 0

/-- `crp_int_check_cert_eq` satisfies `intCheckCertEqSpec`. -/
public theorem crp_int_check_cert_eq_wp (Γ : Env)
    (hRpn : Γ.Has "crp_int_eval_rpn" intEvalRpnSpec)
    (hAddSub : Γ.Has "crp_int_op_addsub" intOpAddSubSpec) :
    ∀ xs m Q X, intCheckCertEqSpec xs m Q X → Func.wp Γ crp_int_check_cert_eq_body xs m Q X := by
  rintro ⟨cert, cwords, work, unit, ⟨⟩⟩ mem Q X
    ⟨hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0, cs, R, hm,
      hcsL, hcs58, hsp0, hwf0, hideal0, hQ⟩
  obtain ⟨hh0L, hp0L, htm0L, htc0L, hbp0L, _, _, R0, hsep0, hre0⟩ :=
    intWorkMem_split_hdr (by rw [sep_assoc] at hm; exact hm)
  have hctx0 : CertEqCtx0 cert cwords work unit hdr0 pool0 tm0 tc0 tmpM0 tmpC0 ix0 ix20 bp0 bnA0
      bnB0 bnO0 cs R R0 Q :=
    ⟨⟨hQ⟩, hp0L, htm0L, htc0L, hbp0L, hcsL, hcs58, hsp0, hwf0, hideal0, hre0⟩
  clear hm hp0L htm0L htc0L hbp0L hcsL hcs58 hsp0 hwf0 hideal0 hre0 hQ
  unfold Func.wp crp_int_check_cert_eq_body
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 pkR hpkR _ hm1
      have hpkR' : pkR = hdr0.set 2 0#64 := hpkR
      have hwmR : (IntWorkMem work unit.toNat pkR pool0 tm0 tc0 tmpM0 tmpC0 ix0 ix20 bp0 bnA0 bnB0
          bnO0 ⋆ array64 cert cs ⋆ R) m1 := by
        have h := hctx0.hre0 pkR m1 (by rw [hpkR']; simp [hh0L]) hm1; rwa [← sep_assoc] at h
      obtain ⟨hwfR, hidealR, _, hnhR, _, hhypR⟩ := int_reset_sp0 hh0L hctx0.hwf0 hctx0.hideal0
      rw [← hpkR'] at hwfR hidealR hnhR hhypR
      have hctx1 : CertEqCtx1 cert cwords work unit hdr0 pool0 tm0 tc0 tmpM0 tmpC0 ix0 ix20 bp0 bnA0
          bnB0 bnO0 cs pkR R R0 Q := ⟨hctx0, hpkR', hwfR, hnhR, hhypR⟩
      have hcsLe : cwords.toNat ≤ cs.length := by have := hctx0.hcsL; omega
      have hcs59 : cs.length < 2 ^ 59 := by have := hctx0.hcs58; omega
      clear hctx0 hsep0 hm1 hpkR hpkR' hnhR hhypR
    fcall hRpn using hwmR
    rename_i rC hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b bp1 bnA1 bnB1 bnO1 m2 hevalC
    ftactic => clear hwmR hwfR hidealR hcsLe hcs59
    fsteps_nogrp
    · tactic =>
        exact hctx1.c0.q.hQ 0#64 _ _ _ _ _ _ _ _ _ _ _ _ m2 (by simpa only [sep_assoc] using hm)
          (fun h => absurd h (by decide))
    · ftactic =>
        obtain ⟨hwf1, hideal1, hext1, _⟩ := hevalC hc
        obtain ⟨hh1L, hp1L, htm1L, htc1L, hbp1L, _, _, R1, hsep1, hre1⟩ := intWorkMem_split_hdr hm
        have hctx2 : CertEqCtx2 cert cwords work unit hdr0 pool0 tm0 tc0 tmpM0 tmpC0 ix0 ix20 bp0
            bnA0 bnB0 bnO0 cs pkR hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b bp1 bnA1 bnB1 bnO1
            R R0 R1 Q := ⟨hctx1, hp1L, htm1L, htc1L, hbp1L, hwf1, hideal1, hext1, hre1⟩
        clear hm hevalC hc hctx1 hp1L htm1L htc1L hbp1L hwf1 hideal1 hext1 hre1
      fsteps_nogrp
      · tactic =>
          have hwm := hctx2.hre1 hdr1 m2 hh1L hsep1; rw [← sep_assoc] at hwm
          exact hctx2.c1.c0.q.hQ 0#64 _ _ _ _ _ _ _ _ _ _ _ _ m2 hwm (fun h => absurd h (by decide))
      · tactic =>
          have hwm := hctx2.hre1 hdr1 m2 hh1L hsep1; rw [← sep_assoc] at hwm
          exact hctx2.c1.c0.q.hQ 0#64 _ _ _ _ _ _ _ _ _ _ _ _ m2 hwm (fun h => absurd h (by decide))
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
          have hpk4Full := hpk4'.trans (int_pk4_full hh1L)
          have hwmS : (IntWorkMem work unit.toNat pk4 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b bp1 bnA1
              bnB1 bnO1 ⋆ (array64 cert cs ⋆ R)) m3 :=
            hctx2.hre1 pk4 m3 (by rw [hpk4']; simp [hh1L]) hm3
          have hgbBnd : (hdr0.getD 64 0#64).toNat + (hdr0.getD 128 0#64).toNat ≤
              (hdr1.getD 1 0#64).toNat := by
            have h1 :=
              (hctx2.c1.c0.hwf0.2.2.2.2.2.2.2.2.2.2.1 0 (by rw [hctx2.c1.c0.hsp0]; decide)).1
            simp only [Nat.add_zero] at h1
            have h2 := hctx2.hext1.2.1
            rw [hctx2.c1.hpkR, bv64_getD_set_ne _ _ _ _ (by omega)] at h2; omega
          have hcbBnd : (hdr1.getD 64 0#64).toNat + (hdr1.getD 128 0#64).toNat ≤
              (hdr1.getD 1 0#64).toNat := by
            simpa only [Nat.add_zero] using
              (hctx2.hwf1.2.2.2.2.2.2.2.2.2.2.1 0 (by rw [hsp1]; decide)).1
          obtain ⟨hwfS, hidealS, hspS, _, hstkS0, hstkS1⟩ :=
            int_setup_sub2 hh1L hctx2.hwf1 hctx2.hideal1 hcbBnd hgbBnd (Or.inr hid1) (Or.inl rfl)
              (fun ctx hhyps1 _ => (hctx2.hideal1 ctx hhyps1).1 0 (by rw [hsp1]; decide) hid1)
              (fun _ _ h => absurd h (by decide))
          rw [← hpk4Full] at hwfS hidealS hspS hstkS0 hstkS1
          have hctx3 : CertEqPostAdd cert work unit hdr0 pool0 tm0 tc0 bp0 cs pool1 tm1 tc1 bp1 pk4
              R Q :=
            ⟨hctx2.c1.c0.q, fun _ _ _ _ hlen0 hsubFDen =>
              int_cert_eq_finish hctx2.c1.c0.hp0L hctx2.hp1L hctx2.c1.c0.htm0L hctx2.htm1L
                hctx2.c1.c0.htc0L hctx2.htc1L hctx2.c1.c0.hbp0L hctx2.hbp1L hctx2.c1.c0.hwf0
                hctx2.c1.hwfR hctx2.hwf1 hctx2.hideal1 hctx2.hext1 hctx2.c1.hpkR hctx2.c1.c0.hsp0
                hctx2.c1.hnhR hctx2.c1.hhypR hsp1 hid1 hspS hlen0 hstkS0 hstkS1 hsubFDen⟩
          clear hctx2 hsep1 hm3 hcSp1 hc hpk1 hpk2 hpk3 hpk4 hpk4' hpk4Full hgbBnd hcbBnd
            hsp1 hid1 hspS hstkS0 hstkS1
        fcall hAddSub using hwmS
        rename_i rF hdr2 tm2 tc2 tmpM2 tmpC2 ix2a ix2b bp2 bnA2 bnB2 bnO2 m4 hsubF
        ftactic => clear hwmS hwfS hidealS
        fsteps_nogrp
        · tactic =>
            exact hctx3.q.hQ 0#64 _ _ _ _ _ _ _ _ _ _ _ _ m4 (by simpa only [sep_assoc] using hm)
              (fun h => absurd h (by decide))
        · ftactic =>
            obtain ⟨_, _, _, _, _, _, _, hsubFDen⟩ := hsubF hc
            obtain ⟨hh2L, _, _, _, _, _, _, R2, hsep2, hre2⟩ := intWorkMem_split_hdr hm
            have hctx4 : CertEqEnd cert work unit hdr0 pool0 tm0 tc0 bp0 cs pool1 hdr2 tm2 tc2
                tmpM2 tmpC2 ix2a ix2b bp2 bnA2 bnB2 bnO2 R R2 Q :=
              ⟨hctx3.q, hre2, fun hlen0 => hctx3.hfinish hdr2 tm2 tc2 bp2 hlen0 hsubFDen⟩
            clear hm hsubF hc hctx3 hsubFDen hre2
          fsteps_nogrp
          · tactic =>
              have hlen0 : hdr2.getD 128 0#64 = 0#64 := by
                rw [← bv64_getElem_getD0 hdr2 (by omega : 1024 / 8 < hdr2.length) rfl]; exact hc
              have hwm2 := hctx4.hre2 hdr2 m4 hh2L hsep2; rw [← sep_assoc] at hwm2
              exact hctx4.q.hQ 1#64 _ _ _ _ _ _ _ _ _ _ _ _ m4 hwm2 fun _ => hctx4.hdone hlen0
          · tactic =>
              have hwm2 := hctx4.hre2 hdr2 m4 hh2L hsep2; rw [← sep_assoc] at hwm2
              exact hctx4.q.hQ 0#64 _ _ _ _ _ _ _ _ _ _ _ _ m4 hwm2 (fun h => absurd h (by decide))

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
  rintro ⟨cert, cwords, work, unit, ⟨⟩⟩ mem Q X
    ⟨hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0, cs, R, hm,
      hcsL, hcs58, _, hwf0, hideal0, hQ⟩
  obtain ⟨_, hp0L, htm0L, htc0L, hbp0L, _, _, _, _, _⟩ :=
    intWorkMem_split_hdr (by have h := hm; rw [sep_assoc] at h; exact h)
  have hctx0 : IntUnsatCtx0 cert work unit hdr0 pool0 tm0 tc0 bp0 cs R Q :=
    ⟨hp0L, htm0L, htc0L, hbp0L, hwf0, hQ⟩
  have hcsLe : cwords.toNat ≤ cs.length := by omega
  have hcs59 : cs.length < 2 ^ 59 := by omega
  clear hp0L htm0L htc0L hbp0L hcsL hcs58 hQ
  unfold Func.wp crp_int_check_cert_unsat_body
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
      fsteps_nogrp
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
            rw [← bv64_getElem_getD0 hdr1 (by omega : 16 / 8 < hdr1.length) rfl]; exact hcSp
          have hid1 : hdr1.getD 192 0#64 = 1#64 := by
            rw [← bv64_getElem_getD0 hdr1 (by omega : 1536 / 8 < hdr1.length) rfl]; exact hcId
          have hlen1 : hdr1.getD 128 0#64 = 1#64 := by
            rw [← bv64_getElem_getD0 hdr1 (by omega : 1024 / 8 < hdr1.length) rfl]; exact hcLen
          have hb0Lt : (hdr1.getD 64 0#64).toNat < (hdr1.getD 1 0#64).toNat := by
            have h1 := (hctx1.hwf1.2.2.2.2.2.2.2.2.2.2.1 0 (by rw [hsp1]; decide)).1
            simp only [Nat.add_zero, hlen1, show (1#64 : BitVec 64).toNat = 1 from rfl] at h1; omega
          have htt1 : (hdr1.getD 1 0#64).toNat ≤ unit.toNat := hctx1.hwf1.2.2.2.2.2.1
          generalize hb0V : hdr1[512 / 8]'(by omega) = b0 at ⊢
          have hb0Eq : b0 = hdr1.getD 64 0#64 :=
            hb0V.symm.trans (bv64_getElem_getD0 hdr1 (by omega) rfl)
          have hb0Idx : (b0 * 8#64).toNat / 8 = b0.toNat :=
            bv64_mul8_div8 b0 (by rw [hb0Eq]; omega)
          have hb0IdxLtM : (b0 * 8#64).toNat / 8 < tm1.length := by rw [hb0Idx, hb0Eq]; omega
          have hb0IdxLtC : (b0 * 8#64).toNat / 8 < tc1.length := by rw [hb0Idx, hb0Eq]; omega
          dsimp only [intPtrPool, intPtrTmon, intPtrTcoef] at hsep1
          generalize hpTC : work + 2048 * 8 + 3 * unit * 8 + unit * 8 = pTC at hsep1 ⊢
          generalize hpTM : work + 2048 * 8 + 3 * unit * 8 = pTM at hsep1 ⊢
          generalize hpP : work + 2048 * 8 = pP at hsep1 ⊢
          have hptrs : IntUnsatPtrs3 work unit pP pTM pTC := ⟨hpP.symm, hpTM.symm, hpTC.symm⟩
          clear hpP hpTM hpTC hcSp hcId hc hcLen hb0V
          sym =>
            fsteps_nogrp
            tactic =>
              generalize hm0V : tm1[(b0 * 8#64).toNat / 8]'hb0IdxLtM = m0 at ⊢
              have hm0Eq : m0 = tm1.getD b0.toNat 0#64 :=
                hm0V.symm.trans (bv64_getElem_getD0 tm1 hb0IdxLtM hb0Idx)
              have hm0Val : MonValid pool1 (hdr1.getD 0 0#64).toNat m0.toNat := by
                rw [hm0Eq, hb0Eq]; exact (hctx1.hwf1.2.2.2.2.2.2.2.2.2.1 _ hb0Lt).1
              have hm0Idx : (m0 * 8#64).toNat / 8 = m0.toNat :=
                bv64_mul8_div8 m0 (by have := hm0Val.1; have := hctx1.hwf1.2.1; omega)
              have hm0IdxLt : (m0 * 8#64).toNat / 8 < pool1.length := by
                rw [hm0Idx]; have := hm0Val.1; have := hm0Val.2.1; omega
              clear hm0V hm0Val
              sym =>
                fsteps_nogrp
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
                      rw [← hb0Eq, ← hm0Eq, ← bv64_getElem_getD0 pool1 hm0IdxLt hm0Idx]; exact hcP0
                    have hc0Ne : tc1.getD (hdr1.getD 64 0#64).toNat 0#64 ≠ 1#64 := by
                      rw [← hb0Eq, ← bv64_getElem_getD0 tc1 hb0IdxLtC hb0Idx]; exact hcC0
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
