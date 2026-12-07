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
# `GrindCheckers.CommRing.IntEvalDiffProofs`: Profile B Goal Difference WP Proof

Proves `crp_int_eval_diff_wp` (`<= std3`, `0` sorry).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

private theorem intWorkMem_split_hdr_prob {work unit prob : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ps : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ array64 prob ps ⋆ R) m) :
    hdr.length = 2048 ∧ pool.length = 3 * unit.toNat ∧ tmon.length = unit.toNat ∧
    tcoef.length = unit.toNat ∧ bnPool.length = 4 * unit.toNat ∧
    ∃ Rh : Mem 64 → Prop,
      (array64 work hdr ⋆ array64 prob ps ⋆ Rh) m ∧
      ∀ hdr' m', hdr'.length = 2048 → (array64 work hdr' ⋆ array64 prob ps ⋆ Rh) m' →
        (IntWorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2
          bnPool bnA bnB bnOut ⋆ array64 prob ps ⋆ R) m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hsep⟩ :=
    intWorkMem_to_sep (by rw [sep_assoc] at hm; exact hm)
  let Rh : Mem 64 → Prop :=
    array64 (intPtrPool work) pool ⋆ array64 (intPtrTmon work unit) tmon ⋆
    array64 (intPtrTcoef work unit) tcoef ⋆ array64 (intPtrTmpMon work unit) tmpMon ⋆
    array64 (intPtrTmpCoef work unit) tmpCoef ⋆ array64 (intPtrIx work unit) ix ⋆
    array64 (intPtrIx2 work unit) ix2 ⋆ array64 (intPtrBnPool work unit) bnPool ⋆
    array64 (intPtrBnA work unit) bnA ⋆ array64 (intPtrBnB work unit) bnB ⋆
    array64 (intPtrBnOut work unit) bnOut ⋆ R
  refine ⟨h1, h2, h3, h4, h9, Rh, ?_, fun hdr' m' hh' hm' => ?_⟩
  · dsimp only [Rh]; framecalc using hsep
  · have h' : (IntWorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2
        bnPool bnA bnB bnOut ⋆ (array64 prob ps ⋆ R)) m' :=
      intWorkMem_of_sep hh' h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
        (by dsimp only [Rh] at hm'; framecalc using hm')
    rwa [← sep_assoc] at h'

private structure EvalDiffPostCtx (prob work unit pos : BitVec 64)
    (hdr0 pool0 tmon0 tcoef0 bp0 ps
      hdr1 pool1 tm1 tc1 bp1 pkR
      hdr2 pool2 tm2 tc2 bp2 pk7 : List (BitVec 64))
    (R : Mem 64 → Prop) (Q : Tup Val [i64] → Mem 64 → Prop) : Prop where
  hp1L : pool1.length = 3 * unit.toNat
  htm1L : tm1.length = unit.toNat
  htc1L : tc1.length = unit.toNat
  hbp1L : bp1.length = 4 * unit.toNat
  hp2L : pool2.length = 3 * unit.toNat
  htm2L : tm2.length = unit.toNat
  htc2L : tc2.length = unit.toNat
  hbp2L : bp2.length = 4 * unit.toNat
  hwf1 : IntStateWf unit.toNat hdr1 pool1 tm1 tc1 bp1
  hwfR : IntStateWf unit.toNat pkR pool1 tm1 tc1 bp1
  hwf2 : IntStateWf unit.toNat hdr2 pool2 tm2 tc2 bp2
  hext0S : IntExtends hdr0 pool0 tmon0 tcoef0 bp0 pk7 pool2 tm2 tc2 bp2
  hext2 : IntExtends pkR pool1 tm1 tc1 bp1 hdr2 pool2 tm2 tc2 bp2
  hpkR : pkR = hdr1.set 2 0#64
  hsp1 : hdr1.getD 2 0#64 = 1#64
  hspS : pk7.getD 2 0#64 = 2#64
  hstkS0 : ∀ {α : Type} [CommRing α] (ctx : Context α),
    intStkDen ctx pk7 pool2 tm2 tc2 bp2 0 =
      polyDenB ctx pool2 bp2
        (polySlice tm2 tc2 (hdr1.getD 64 0#64).toNat (hdr1.getD 128 0#64).toNat)
  hstkS1 : ∀ {α : Type} [CommRing α] (ctx : Context α),
    intStkDen ctx pk7 pool2 tm2 tc2 bp2 1 =
      polyDenB ctx pool2 bp2
        (polySlice tm2 tc2 (hdr2.getD 64 0#64).toNat (hdr2.getD 128 0#64).toNat)
  hlhs : ∀ {α : Type} [CommRing α] (ctx : Context α),
    intStkDen ctx hdr1 pool1 tm1 tc1 bp1 0 = denoteHeadExprK ctx (wordStream (ps.drop pos.toNat))
  hrhs : ∀ {α : Type} [CommRing α] (ctx : Context α),
    intStkDen ctx hdr2 pool2 tm2 tc2 bp2 0 =
      denoteHeadExprK ctx (skipOneExprK (wordStream (ps.drop pos.toNat)))
  hQ : ∀ (r : BitVec 64)
    (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' : List (BitVec 64))
    (mem' : Mem 64),
    (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
      bnB' bnOut' ⋆ array64 prob ps ⋆ R) mem' →
    (r ≠ 0#64 →
      IntStateWf unit.toNat hdr' pool' tmon' tcoef' bnPool' ∧
      IntIdealSound hdr' pool' tmon' tcoef' bnPool' ∧
      IntExtends hdr0 pool0 tmon0 tcoef0 bp0 hdr' pool' tmon' tcoef' bnPool' ∧
      hdr'.getD 2 0#64 = 1#64 ∧
      (∀ {α : Type} [CommRing α] (ctx : Context α),
        intStkDen ctx hdr' pool' tmon' tcoef' bnPool' 0 =
          denoteHeadExprK ctx (wordStream (ps.drop pos.toNat)) -
            denoteHeadExprK ctx (skipOneExprK (wordStream (ps.drop pos.toNat))))) →
    Q (r, ()) mem'

/-- `crp_int_eval_diff` satisfies `intEvalDiffSpec`. -/
public theorem crp_int_eval_diff_wp (Γ : Env)
    (hEval : Γ.Has "crp_int_eval_rpn" intEvalRpnSpec)
    (hAdd : Γ.Has "crp_int_op_addsub" intOpAddSubSpec) :
    ∀ xs m Q X, intEvalDiffSpec xs m Q X → Func.wp Γ crp_int_eval_diff_body xs m Q X := by
  rintro ⟨prob, pwords, work, unit, pos, ⟨⟩⟩ mem Q X
    ⟨hdr0, pool0, tmon0, tcoef0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0, ps, R,
      hm, hpsL, hps58, hsp0, hwf0, hideal0, hQ⟩
  unfold Func.wp crp_int_eval_diff_body
  sym =>
    fsteps_nogrp
    · tactic => exact hQ 0#64 _ _ _ _ _ _ _ _ _ _ _ _ mem hm (fun h => absurd rfl h)
    · tactic => exact hQ 0#64 _ _ _ _ _ _ _ _ _ _ _ _ mem hm (fun h => absurd rfl h)
    · ftactic =>
        rename_i hcPos0; have hcL0 := hc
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
        have hwmE0 : (IntWorkMem work unit.toNat hdr0 pool0 tmon0 tcoef0 tmpM0 tmpC0 ix0 ix20
            bp0 bnA0 bnB0 bnO0 ⋆
            array64 (prob + (pos + 1#64) * 8#64) (ps.drop (pos.toNat + 1)) ⋆
            (array64 prob (ps.take (pos.toNat + 1)) ⋆ R)) mem := by
          rw [hptrA]; have h := hm; rw [hspA] at h; framecalc using h
        clear hm
      fcall hEval using hwmE0
      rename_i r0 hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b bp1 bnA1 bnB1 bnO1 m1 heval0
      ftactic =>
        have hwm1 : (IntWorkMem work unit.toNat hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b
            bp1 bnA1 bnB1 bnO1 ⋆ array64 prob ps ⋆ R) m1 := by
          rw [hspA]; rw [hptrA] at hm; framecalc using hm
        clear hm hwmE0 hwf0 hideal0
      fsteps_nogrp
      · tactic => exact hQ 0#64 _ _ _ _ _ _ _ _ _ _ _ _ m1 hwm1 (fun h => absurd rfl h)
      · ftactic =>
          obtain ⟨hwf1, hideal1, hext1, hstk1⟩ := heval0 hc
          obtain ⟨hh1L, hp1L, htm1L, htc1L, hbp1L, Rh1, hsepH1, hreH1⟩ :=
            intWorkMem_split_hdr_prob hwm1
          clear hwm1 heval0 hc
        fsteps_nogrp
        · tactic =>
            exact hQ 0#64 _ _ _ _ _ _ _ _ _ _ _ _ m1 (hreH1 hdr1 m1 hh1L hsepH1)
              (fun h => absurd rfl h)
        · tactic =>
            rename_i mR pkR hpkR _ _
            have hwm := hreH1 pkR mR (by rw [hpkR]; simp [hh1L]) (by framecalc)
            exact hQ 0#64 _ _ _ _ _ _ _ _ _ _ _ _ mR hwm (fun h => absurd rfl h)
        · tactic =>
            rename_i mR pkR hpkR _ _ _
            have hwm := hreH1 pkR mR (by rw [hpkR]; simp [hh1L]) (by framecalc)
            exact hQ 0#64 _ _ _ _ _ _ _ _ _ _ _ _ mR hwm (fun h => absurd rfl h)
        · ftactic =>
            rename_i hcSp1 mR pkR hpkR _ _ hcPos1
            have hcL1 := hc
            have hsp1 : hdr1.getD 2 0#64 = 1#64 := by
              rw [← bv64_getElem_getD0 hdr1 (by omega : 16 / 8 < hdr1.length) rfl]; exact hcSp1
            have hpkR' : pkR = hdr1.set 2 0#64 := hpkR
            have hwmR := hreH1 pkR mR (by rw [hpkR']; simp [hh1L]) (by framecalc)
            rw [sep_assoc] at hwmR
            obtain ⟨hwfR, hidealR, hspR, _, _, _⟩ := int_reset_sp0 hh1L hwf1 hideal1
            rw [← hpkR'] at hwfR hidealR hspR
            have hpos1Eq : (pos + 1#64 + l0).toNat = pos.toNat + 1 + l0.toNat := by
              rw [bv64_add_toNat _ l0 (by
                rw [bv64_add_toNat pos 1#64
                    (by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega),
                  show (1#64 : BitVec 64).toNat = 1 from rfl]; omega),
                bv64_add_toNat pos 1#64
                  (by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega)]; rfl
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
                bv64_add_toNat _ 1#64
                  (by rw [hpos1Eq, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega),
                hpos1Eq, show (1#64 : BitVec 64).toNat = 1 from rfl,
                show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            have hwmE1 : (IntWorkMem work unit.toNat pkR pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b
                bp1 bnA1 bnB1 bnO1 ⋆
                array64 (prob + (pos + 1#64 + l0 + 1#64) * 8#64)
                  (ps.drop (pos.toNat + 1 + l0.toNat + 1)) ⋆
                (array64 prob (ps.take (pos.toNat + 1 + l0.toNat + 1)) ⋆ R)) mR := by
              rw [hptrB]; rw [hspB] at hwmR; framecalc using hwmR
            clear hwmR hsepH1 hreH1 hideal1
          fcall hEval using hwmE1
          rename_i r1 hdr2 pool2 tm2 tc2 tmpM2 tmpC2 ix2a ix2b bp2 bnA2 bnB2 bnO2 m2 heval1
          ftactic =>
            have hwm2 : (IntWorkMem work unit.toNat hdr2 pool2 tm2 tc2 tmpM2 tmpC2 ix2a ix2b
                bp2 bnA2 bnB2 bnO2 ⋆ array64 prob ps ⋆ R) m2 := by
              rw [hspB]; rw [hptrB] at hm; framecalc using hm
            clear hm hwmE1 hidealR
          fsteps_nogrp
          · tactic => exact hQ 0#64 _ _ _ _ _ _ _ _ _ _ _ _ m2 hwm2 (fun h => absurd rfl h)
          · ftactic =>
              obtain ⟨hwf2, hideal2, hext2, hstk2⟩ := heval1 hc
              obtain ⟨hh2L, hp2L, htm2L, htc2L, hbp2L, _, _, Rh2, hsepH2, hreH2⟩ :=
                intWorkMem_split_hdr (by rw [sep_assoc] at hwm2; exact hwm2)
              clear hwm2 heval1 hc
            fsteps_nogrp
            · tactic =>
                have hwm := hreH2 hdr2 m2 hh2L hsepH2; rw [← sep_assoc] at hwm
                exact hQ 0#64 _ _ _ _ _ _ _ _ _ _ _ _ m2 hwm (fun h => absurd rfl h)
            · ftactic =>
                rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ _ pk4 hpk4 _ _ _ pk5 hpk5 _ _
                  _ pk6 hpk6 _ _ m3 pk7 hpk7 _ hm3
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
                have hwmS := hreH2 pk7 m3 (by rw [hpk7']; simp [hh2L]) hm3
                have hb0Bnd : (hdr1.getD 64 0#64).toNat + (hdr1.getD 128 0#64).toNat ≤
                    (hdr2.getD 1 0#64).toNat := by
                  have h1 := (hwf1.2.2.2.2.2.2.2.2.2.2.1 0 (by rw [hsp1]; decide)).1
                  simp only [Nat.add_zero] at h1
                  have h2 := hext2.2.1
                  rw [hpkR', bv64_getD_set_ne _ _ _ _ (by omega)] at h2; omega
                have hb1Bnd : (hdr2.getD 64 0#64).toNat + (hdr2.getD 128 0#64).toNat ≤
                    (hdr2.getD 1 0#64).toNat := by
                  simpa only [Nat.add_zero] using
                    (hwf2.2.2.2.2.2.2.2.2.2.2.1 0 (by rw [hsp2]; decide)).1
                obtain ⟨hwfS, hidealS, hspS, _, hstkS0, hstkS1⟩ :=
                  int_setup_sub2 hh2L hwf2 hideal2 hb0Bnd hb1Bnd (Or.inl rfl) (Or.inl rfl)
                    (fun _ _ h => absurd h (by decide)) (fun _ _ h => absurd h (by decide))
                rw [← hpk7'] at hwfS hidealS hspS hstkS0 hstkS1
                have hext02 : IntExtends hdr0 pool0 tmon0 tcoef0 bp0 hdr2 pool2 tm2 tc2 bp2 :=
                  intExtends_trans (by rw [hpkR']; exact int_extends_set2 hext1 0#64) hext2
                have hext0S : IntExtends hdr0 pool0 tmon0 tcoef0 bp0 pk7 pool2 tm2 tc2 bp2 := by
                  rw [hpk7']; exact int_extends_sub2 hext02
                have hlhs : ∀ {α : Type} [CommRing α] (ctx : Context α),
                    intStkDen ctx hdr1 pool1 tm1 tc1 bp1 0 =
                      denoteHeadExprK ctx (wordStream (ps.drop pos.toNat)) := fun ctx => by
                  have hs := (hstk1 rfl).2 ctx; rw [hsp1, hsp0] at hs
                  simp only [show (1#64 : BitVec 64).toNat = 1 from rfl,
                    show (0#64 : BitVec 64).toNat = 0 from rfl, intStkList] at hs
                  rw [denoteHeadExprK_wordStream ctx ps pos.toNat hpos0Lt, ← hl0Eq]
                  unfold denoteExprK; rw [← hs]
                have hrhs : ∀ {α : Type} [CommRing α] (ctx : Context α),
                    intStkDen ctx hdr2 pool2 tm2 tc2 bp2 0 =
                      denoteHeadExprK ctx (skipOneExprK (wordStream (ps.drop pos.toNat))) :=
                  fun ctx => by
                    have hs := (hstk2 rfl).2 ctx; rw [hsp2, hspR] at hs
                    simp only [show (1#64 : BitVec 64).toNat = 1 from rfl,
                      show (0#64 : BitVec 64).toNat = 0 from rfl, intStkList] at hs
                    rw [skipOneExprK_wordStream ps pos.toNat hpos0Lt, ← hl0Eq,
                      denoteHeadExprK_wordStream ctx ps (pos.toNat + 1 + l0.toNat) hpos1Lt, ← hl1Eq]
                    unfold denoteExprK; rw [← hs]
                have hpctx : EvalDiffPostCtx prob work unit pos hdr0 pool0 tmon0 tcoef0 bp0 ps
                    hdr1 pool1 tm1 tc1 bp1 pkR hdr2 pool2 tm2 tc2 bp2 pk7 R Q :=
                  ⟨hp1L, htm1L, htc1L, hbp1L, hp2L, htm2L, htc2L, hbp2L, hwf1, hwfR, hwf2,
                    hext0S, hext2, hpkR', hsp1, hspS, hstkS0, hstkS1, hlhs, hrhs, hQ⟩
                clear hsepH2 hm3 hreH2 hideal2 hwf1 hwfR hwf2 hext1 hext2 hext02 hext0S
                  hstk1 hstk2 hstkS0 hstkS1 hlhs hrhs hQ hpk1 hpk2 hpk3 hpk4 hpk5 hpk6 hpk7
                  hpk1' hg128_pk1 hpk7' hb0Bnd hb1Bnd hpkR hpkR'
              fcall hAdd using hwmS
              rename_i rS hdr3 tm3 tc3 tmpM3 tmpC3 ix3a ix3b bp3 bnA3 bnB3 bnO3 m4 hsubP
              ftactic => clear hwmS hwfS hidealS
              fsteps_nogrp
              tactic =>
                refine hpctx.hQ rS hdr3 pool2 tm3 tc3 tmpM3 tmpC3 ix3a ix3b bp3 bnA3 bnB3 bnO3
                  m4 (by simpa only [sep_assoc] using hm) fun hrS => ?_
                obtain ⟨_, hwf3, hideal3, hext3, hsp3, _, _, hsubDen⟩ := hsubP hrS
                have hsp3Eq : hdr3.getD 2 0#64 = 1#64 := by
                  apply BitVec.eq_of_toNat_eq; rw [hsp3, hpctx.hspS]; decide
                refine ⟨hwf3, hideal3, intExtends_trans hpctx.hext0S hext3, hsp3Eq, fun ctx => ?_⟩
                have hd := hsubDen ctx; rw [hpctx.hspS] at hd
                simp only [show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.sub_self,
                  show 2 - 1 = 1 from rfl] at hd
                have hd' : intStkDen ctx hdr3 pool2 tm3 tc3 bp3 0 =
                    intStkDen ctx pk7 pool2 tm2 tc2 bp2 0 -
                      intStkDen ctx pk7 pool2 tm2 tc2 bp2 1 := by
                  split at hd
                  · exact hd
                  · rename_i hne; exact absurd (by decide) hne
                rw [hd', hpctx.hstkS0 ctx, hpctx.hstkS1 ctx]
                have hlhsEq : polyDenB ctx pool2 bp2 (polySlice tm2 tc2 (hdr1.getD 64 0#64).toNat
                    (hdr1.getD 128 0#64).toNat) =
                    denoteHeadExprK ctx (wordStream (ps.drop pos.toNat)) := by
                  rw [intExtends_polyDenB hpctx.hwfR hpctx.hp1L hpctx.hp2L hpctx.htm1L hpctx.htm2L
                    hpctx.htc1L hpctx.htc2L hpctx.hbp1L hpctx.hbp2L hpctx.hext2 hpctx.hwf2 (by
                      rw [hpctx.hpkR, bv64_getD_set_ne _ _ _ _ (by omega)]
                      simpa only [Nat.add_zero] using
                        (hpctx.hwf1.2.2.2.2.2.2.2.2.2.2.1 0 (by rw [hpctx.hsp1]; decide)).1) ctx]
                  exact hpctx.hlhs ctx
                rw [hlhsEq]
                change denoteHeadExprK ctx (wordStream (ps.drop pos.toNat)) -
                  intStkDen ctx hdr2 pool2 tm2 tc2 bp2 0 = _
                rw [hpctx.hrhs ctx]

end LeanQbe.T.Examples.GrindCheckers.CommRing
