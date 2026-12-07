/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntCombineProofs
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `GrindCheckers.CommRing.IntOpsProofs`: Profile B Neg / AddSub WP Proofs

Proves (`<= std3`, `0` sorry):
* `crp_int_op_neg_wp`, `crp_int_op_addsub_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

/-! ## 3. `crp_int_op_neg_wp` & `crp_int_op_addsub_wp` -/

/-- Pure postcondition assembly for `crp_int_op_neg`. -/
private theorem int_op_neg_post {unit : Nat}
    {hdr0 hdrL pool tm0 tc0 bnPool0 tmL tcL bnPoolL : List (BitVec 64)}
    {abase alen ttop : BitVec 64}
    (hhLL : hdrL.length = 2048) (hpL : pool.length = 3 * unit)
    (htm0L : tm0.length = unit) (htmLL : tmL.length = unit)
    (htc0L : tc0.length = unit) (htcLL : tcL.length = unit)
    (hbp0L : bnPool0.length = 4 * unit) (hbpLL : bnPoolL.length = 4 * unit)
    (hu58 : 2048 + 16 * unit < 2 ^ 58)
    (hwf0 : IntStateWf unit hdr0 pool tm0 tc0 bnPool0)
    (hideal0 : IntIdealSound hdr0 pool tm0 tc0 bnPool0)
    (hsp1 : 1 ≤ (hdr0.getD 2 0#64).toNat)
    (habEq : abase = hdr0.getD (64 + ((hdr0.getD 2 0#64).toNat - 1)) 0#64)
    (halEq : alen = hdr0.getD (128 + ((hdr0.getD 2 0#64).toNat - 1)) 0#64)
    (httEq : ttop = hdr0.getD 1 0#64)
    (hfitT : ttop.toNat + alen.toNat ≤ unit)
    (hhdrOth : ∀ u, u ≠ 7 → hdrL.getD u 0#64 = hdr0.getD u 0#64)
    (hb1 : (hdr0.getD 7 0#64).toNat ≤ (hdrL.getD 7 0#64).toNat)
    (hb2 : (hdrL.getD 7 0#64).toNat ≤ 4 * unit)
    (hbPref : bnPoolL.take (hdr0.getD 7 0#64).toNat = bnPool0.take (hdr0.getD 7 0#64).toNat)
    (htmPref : tmL.take ttop.toNat = tm0.take ttop.toNat)
    (htcPref : tcL.take ttop.toNat = tc0.take ttop.toNat)
    (hvLoop : ∀ u < alen.toNat, MonValid pool (hdr0.getD 0 0#64).toNat (tmL.getD (ttop.toNat +
        u) 0#64).toNat ∧
      CoefValid bnPoolL (hdrL.getD 7 0#64).toNat (tcL.getD (ttop.toNat + u) 0#64))
    (hdenLoop : ∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool bnPoolL (polySlice tmL tcL ttop.toNat alen.toNat) =
        - polyDenB ctx pool bnPool0 (polySlice tm0 tc0 abase.toNat alen.toNat)) :
    let sp := hdr0.getD 2 0#64
    let h3 := ((hdrL.set 1 (ttop + alen)).set (64 + (sp.toNat - 1)) ttop).set
      (128 + (sp.toNat - 1)) alen
    IntStateWf unit h3 pool tmL tcL bnPoolL ∧
    IntIdealSound h3 pool tmL tcL bnPoolL ∧
    IntExtends hdr0 pool tm0 tc0 bnPool0 h3 pool tmL tcL bnPoolL ∧
    h3.getD 2 0#64 = hdr0.getD 2 0#64 ∧
    h3.getD 4 0#64 = hdr0.getD 4 0#64 ∧
    (∀ s < (hdr0.getD 2 0#64).toNat - 1,
      h3.getD (64 + s) 0#64 = hdr0.getD (64 + s) 0#64 ∧
      h3.getD (128 + s) 0#64 = hdr0.getD (128 + s) 0#64 ∧
      h3.getD (192 + s) 0#64 = hdr0.getD (192 + s) 0#64) ∧
    (∀ {α : Type} [CommRing α] (ctx : Context α),
      intStkDen ctx h3 pool tmL tcL bnPoolL ((hdr0.getD 2 0#64).toNat - 1) =
        - intStkDen ctx hdr0 pool tm0 tc0 bnPool0 ((hdr0.getD 2 0#64).toNat - 1)) := by
  intro sp h3
  have hspDef : sp.toNat = (hdr0.getD 2 0#64).toNat := rfl
  have hspLe64 : sp.toNat ≤ 64 := hwf0.2.2.2.2.2.2.1
  have h3_1 : (h3.getD 1 0#64).toNat = ttop.toNat + alen.toNat := by
    dsimp only [h3]
    rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by omega), bv64_add_toNat _ _ (by omega)]
  have h3Oth : ∀ u, u ≠ 1 → u ≠ 7 → u ≠ 64 + (sp.toNat - 1) →
      u ≠ 128 + (sp.toNat - 1) → h3.getD u 0#64 = hdr0.getD u 0#64 :=
    fun u h1ne h7ne h64ne h128ne => by
      dsimp only [h3]
      rw [bv64_getD_set_ne _ _ _ _ (by omega),
        bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega)]
      exact hhdrOth u h7ne
  have h3_7 : h3.getD 7 0#64 = hdrL.getD 7 0#64 := by
    dsimp only [h3]
    rw [bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega)]
  have h3_64 : h3.getD (64 + (sp.toNat - 1)) 0#64 = ttop := by
    dsimp only [h3]
    rw [bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by simp [hhLL]; omega)]
  have h3_128 : h3.getD (128 + (sp.toNat - 1)) 0#64 = alen := by
    dsimp only [h3]
    rw [bv64_getD_set_self _ _ _ (by simp [hhLL]; omega)]
  have hwfF : IntStateWf unit h3 pool tmL tcL bnPoolL := by
    refine ⟨by rw [h3Oth 0 (by omega) (by omega) (by omega) (by omega)]; exact hwf0.1,
      by rw [h3Oth 0 (by omega) (by omega) (by omega) (by omega)]; exact hwf0.2.1,
      hwf0.2.2.1,
      by rw [h3_7]; have := hwf0.2.2.2.1; omega,
      by rw [h3_7]; exact hb2,
      by rw [h3_1]; exact hfitT,
      by rw [h3Oth 2 (by omega) (by omega) (by omega) (by omega)]; exact hwf0.2.2.2.2.2.2.1,
      by rw [h3Oth 3 (by omega) (by omega) (by omega) (by omega)]; exact hwf0.2.2.2.2.2.2.2.1,
      by rw [h3Oth 4 (by omega) (by omega) (by omega) (by omega)]; exact hwf0.2.2.2.2.2.2.2.2.1,
      fun k hk => ?_, fun s hs => ?_, fun h hh => ?_, fun t ht => ?_⟩
    · rw [h3_1] at hk; rw [h3Oth 0 (by omega) (by omega) (by omega) (by omega), h3_7]
      by_cases hkt : k < ttop.toNat
      · rw [list_getD_prefix 0#64 htmPref hkt (by omega) (by omega),
          list_getD_prefix 0#64 htcPref hkt (by omega) (by omega)]
        have h := hwf0.2.2.2.2.2.2.2.2.2.1 k (by rw [← httEq]; exact hkt)
        exact ⟨h.1, (coefValid_prefix hbPref hb1 (by omega) h.2).1⟩
      · have hku : k - ttop.toNat < alen.toNat := by omega
        have h := hvLoop (k - ttop.toNat) hku
        rwa [show ttop.toNat + (k - ttop.toNat) = k by omega] at h
    · rw [h3Oth 2 (by omega) (by omega) (by omega) (by omega)] at hs
      rw [h3_1]
      by_cases hst : s = sp.toNat - 1
      · subst hst; rw [h3_64, h3_128, h3Oth (192 + (sp.toNat - 1)) (by omega) (by omega) (by omega)
            (by omega)]
        exact ⟨Nat.le_refl _, (hwf0.2.2.2.2.2.2.2.2.2.2.1 (sp.toNat - 1) (by omega)).2⟩
      · rw [h3Oth (64 + s) (by omega) (by omega) (by omega) (by omega),
          h3Oth (128 + s) (by omega) (by omega) (by omega) (by omega),
          h3Oth (192 + s) (by omega) (by omega) (by omega) (by omega)]
        have h := hwf0.2.2.2.2.2.2.2.2.2.2.1 s hs
        exact ⟨by rw [← httEq] at h; omega, h.2⟩
    · rw [h3Oth 3 (by omega) (by omega) (by omega) (by omega)] at hh
      rw [h3_1, h3Oth (256 + h) (by omega) (by omega) (by omega) (by omega),
        h3Oth (512 + h) (by omega) (by omega) (by omega) (by omega)]
      have h := hwf0.2.2.2.2.2.2.2.2.2.2.2.1 h hh; rw [← httEq] at h; omega
    · rw [h3Oth 4 (by omega) (by omega) (by omega) (by omega)] at ht
      rw [h3_1, h3Oth (768 + t) (by omega) (by omega) (by omega) (by omega),
        h3Oth (1280 + t) (by omega) (by omega) (by omega) (by omega)]
      have h := hwf0.2.2.2.2.2.2.2.2.2.2.2.2 t ht; rw [← httEq] at h; omega
  have hextF : IntExtends hdr0 pool tm0 tc0 bnPool0 h3 pool tmL tcL bnPoolL :=
    ⟨by rw [h3Oth 0 (by omega) (by omega) (by omega) (by omega)]; exact Nat.le_refl _,
     by rw [h3_1, httEq]; omega, by rw [h3_7]; exact hb1, rfl,
     by rw [← httEq]; exact htmPref, by rw [← httEq]; exact htcPref, hbPref,
     h3Oth 3 (by omega) (by omega) (by omega) (by omega),
     by rw [h3Oth 4 (by omega) (by omega) (by omega) (by omega)]; exact Nat.le_refl _,
     fun h _ => ⟨h3Oth (256 + h) (by omega) (by omega) (by omega) (by omega),
       h3Oth (512 + h) (by omega) (by omega) (by omega) (by omega)⟩,
     fun t _ => ⟨h3Oth (768 + t) (by omega) (by omega) (by omega) (by omega),
       h3Oth (1280 + t) (by omega) (by omega) (by omega) (by omega)⟩⟩
  have hidealF : IntIdealSound h3 pool tmL tcL bnPoolL := by
    intro α _ ctx hhypsF
    have hhyps0 : ∀ h < (hdr0.getD 3 0#64).toNat,
        intHypDen ctx hdr0 pool tm0 tc0 bnPool0 h = 0 := fun h hh => by
      rw [← intExtends_hypDen hwf0 hpL hpL htm0L htmLL htc0L htcLL hbp0L hbpLL hextF hwfF hh ctx]
      exact hhypsF h (by rw [h3Oth 3 (by omega) (by omega) (by omega) (by omega)]; exact hh)
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [h3Oth 2 (by omega) (by omega) (by omega) (by omega)] at hs
      by_cases hst : s = sp.toNat - 1
      · subst hst
        rw [h3Oth (192 + (sp.toNat - 1)) (by omega) (by omega) (by omega) (by omega)] at hid
        have hz0 := (hideal0 ctx hhyps0).1 (sp.toNat - 1) (by omega) hid
        unfold intStkDen; rw [h3_64, h3_128, hdenLoop ctx, habEq, halEq]
        change - intStkDen ctx hdr0 pool tm0 tc0 bnPool0 (sp.toNat - 1) = 0
        rw [hz0, AddCommGroup.neg_zero]
      · rw [h3Oth (192 + s) (by omega) (by omega) (by omega) (by omega)] at hid
        rw [intExtends_stkDen hwf0 hpL hpL htm0L htmLL htc0L htcLL hbp0L hbpLL hextF hwfF hs
          (h3Oth (64 + s) (by omega) (by omega) (by omega) (by omega))
          (h3Oth (128 + s) (by omega) (by omega) (by omega) (by omega)) ctx]
        exact (hideal0 ctx hhyps0).1 s hs hid
    · rw [h3Oth 4 (by omega) (by omega) (by omega) (by omega)] at ht
      rw [intExtends_stepDen hwf0 hpL hpL htm0L htmLL htc0L htcLL hbp0L hbpLL hextF hwfF ht ctx]
      exact (hideal0 ctx hhyps0).2 t ht
  exact ⟨hwfF, hidealF, hextF,
    h3Oth 2 (by omega) (by omega) (by omega) (by omega),
    h3Oth 4 (by omega) (by omega) (by omega) (by omega),
    fun s hs => ⟨h3Oth (64 + s) (by omega) (by omega) (by omega) (by omega),
      h3Oth (128 + s) (by omega) (by omega) (by omega) (by omega),
      h3Oth (192 + s) (by omega) (by omega) (by omega) (by omega)⟩,
    fun ctx => by unfold intStkDen; rw [h3_64, h3_128, hdenLoop ctx, habEq, halEq]⟩

/-- Boxed entry context for `crp_int_op_neg_wp` (keeps `lctx` tiny during `fsteps_nogrp`). -/
private structure IntNegEntryCtx (work unit : BitVec 64)
    (hdr0 pool tm0 tc0 tmpM tmpC ix ix2 bnPool0 bnA bnB bnOut0 : List (BitVec 64))
    (R Rhdr : Mem 64 → Prop)
    (Q : Tup Val [i64] → Mem 64 → Prop) : Prop where
  hpL : pool.length = 3 * unit.toNat
  htm0L : tm0.length = unit.toNat
  htc0L : tc0.length = unit.toNat
  hbp0L : bnPool0.length = 4 * unit.toNat
  hu64 : 64 ≤ unit.toNat
  hu58 : 2048 + 16 * unit.toNat < 2 ^ 58
  hwf0 : IntStateWf unit.toNat hdr0 pool tm0 tc0 bnPool0
  hideal0 : IntIdealSound hdr0 pool tm0 tc0 bnPool0
  hreH : ∀ hdr' m', hdr'.length = 2048 → (array64 work hdr' ⋆ Rhdr) m' →
    (IntWorkMem work unit.toNat hdr' pool tm0 tc0 tmpM tmpC ix ix2 bnPool0 bnA bnB bnOut0 ⋆ R) m'
  hQ : ∀ (r : BitVec 64) (hdr' tmon' tcoef' bnPool' bnOut' : List (BitVec 64)) (mem' : Mem 64),
    (IntWorkMem work unit.toNat hdr' pool tmon' tcoef' tmpM tmpC ix ix2 bnPool' bnA bnB bnOut' ⋆ R)
      mem' →
    (r ≠ 0#64 →
      1 ≤ (hdr0.getD 2 0#64).toNat ∧
      IntStateWf unit.toNat hdr' pool tmon' tcoef' bnPool' ∧
      IntIdealSound hdr' pool tmon' tcoef' bnPool' ∧
      IntExtends hdr0 pool tm0 tc0 bnPool0 hdr' pool tmon' tcoef' bnPool' ∧
      hdr'.getD 2 0#64 = hdr0.getD 2 0#64 ∧
      hdr'.getD 4 0#64 = hdr0.getD 4 0#64 ∧
      (∀ s < (hdr0.getD 2 0#64).toNat - 1,
        hdr'.getD (64 + s) 0#64 = hdr0.getD (64 + s) 0#64 ∧
        hdr'.getD (128 + s) 0#64 = hdr0.getD (128 + s) 0#64 ∧
        hdr'.getD (192 + s) 0#64 = hdr0.getD (192 + s) 0#64) ∧
      (∀ {α : Type} [CommRing α] (ctx : Context α),
        intStkDen ctx hdr' pool tmon' tcoef' bnPool' ((hdr0.getD 2 0#64).toNat - 1) =
          - intStkDen ctx hdr0 pool tm0 tc0 bnPool0 ((hdr0.getD 2 0#64).toNat - 1))) →
    Q (r, ()) mem'

/-- Boxed loop-iteration context for `int_op_neg_loop_step_wp`. -/
private structure IntNegLoopCtx (work unit abase alen ttop sp i : BitVec 64)
    (hdr0 pool tm0 tc0 tmpM tmpC ix ix2 bnPool0 bnA bnB bnOut0
      hdrL tmL tcL bnPoolL bnOutL : List (BitVec 64))
    (R Rtc : Mem 64 → Prop)
    (Q : Tup Val [i64] → Mem 64 → Prop) : Prop where
  hpL : pool.length = 3 * unit.toNat
  htm0L : tm0.length = unit.toNat
  htc0L : tc0.length = unit.toNat
  hbp0L : bnPool0.length = 4 * unit.toNat
  hbpLL : bnPoolL.length = 4 * unit.toNat
  hu64 : 64 ≤ unit.toNat
  hu58 : 2048 + 16 * unit.toNat < 2 ^ 58
  hwf0 : IntStateWf unit.toNat hdr0 pool tm0 tc0 bnPool0
  hideal0 : IntIdealSound hdr0 pool tm0 tc0 bnPool0
  hsp1 : 1 ≤ (hdr0.getD 2 0#64).toNat
  habEq : abase = hdr0.getD (64 + ((hdr0.getD 2 0#64).toNat - 1)) 0#64
  halEq : alen = hdr0.getD (128 + ((hdr0.getD 2 0#64).toNat - 1)) 0#64
  httEq : ttop = hdr0.getD 1 0#64
  hspEq : sp = hdr0.getD 2 0#64
  hfitT : ttop.toNat + alen.toNat ≤ unit.toNat
  habBnd : abase.toNat + alen.toNat ≤ ttop.toNat
  hhdrOth : ∀ u, u ≠ 7 → hdrL.getD u 0#64 = hdr0.getD u 0#64
  hb1 : (hdr0.getD 7 0#64).toNat ≤ (hdrL.getD 7 0#64).toNat
  hb2 : (hdrL.getD 7 0#64).toNat ≤ 4 * unit.toNat
  hbPref : bnPoolL.take (hdr0.getD 7 0#64).toNat = bnPool0.take (hdr0.getD 7 0#64).toNat
  htmPref : tmL.take ttop.toNat = tm0.take ttop.toNat
  htcPref : tcL.take ttop.toNat = tc0.take ttop.toNat
  hvLoop : ∀ u < i.toNat, MonValid pool (hdr0.getD 0 0#64).toNat (tmL.getD (ttop.toNat +
      u) 0#64).toNat ∧
    CoefValid bnPoolL (hdrL.getD 7 0#64).toNat (tcL.getD (ttop.toNat + u) 0#64)
  hdenLoop : ∀ {α : Type} [CommRing α] (ctx : Context α),
    polyDenB ctx pool bnPoolL (polySlice tmL tcL ttop.toNat i.toNat) =
      - polyDenB ctx pool bnPool0 (polySlice tm0 tc0 abase.toNat i.toNat)
  hreTC : ∀ tm' tc' m', tm'.length = unit.toNat → tc'.length = unit.toNat →
    (array64 (intPtrTmon work unit) tm' ⋆ array64 (intPtrTcoef work unit) tc' ⋆ Rtc) m' →
    (IntWorkMem work unit.toNat hdrL pool tm' tc' tmpM tmpC ix ix2 bnPoolL bnA bnB bnOutL ⋆ R) m'
  hQ : ∀ (r : BitVec 64) (hdr' tmon' tcoef' bnPool' bnOut' : List (BitVec 64)) (mem' : Mem 64),
    (IntWorkMem work unit.toNat hdr' pool tmon' tcoef' tmpM tmpC ix ix2 bnPool' bnA bnB bnOut' ⋆ R)
      mem' →
    (r ≠ 0#64 →
      1 ≤ (hdr0.getD 2 0#64).toNat ∧
      IntStateWf unit.toNat hdr' pool tmon' tcoef' bnPool' ∧
      IntIdealSound hdr' pool tmon' tcoef' bnPool' ∧
      IntExtends hdr0 pool tm0 tc0 bnPool0 hdr' pool tmon' tcoef' bnPool' ∧
      hdr'.getD 2 0#64 = hdr0.getD 2 0#64 ∧
      hdr'.getD 4 0#64 = hdr0.getD 4 0#64 ∧
      (∀ s < (hdr0.getD 2 0#64).toNat - 1,
        hdr'.getD (64 + s) 0#64 = hdr0.getD (64 + s) 0#64 ∧
        hdr'.getD (128 + s) 0#64 = hdr0.getD (128 + s) 0#64 ∧
        hdr'.getD (192 + s) 0#64 = hdr0.getD (192 + s) 0#64) ∧
      (∀ {α : Type} [CommRing α] (ctx : Context α),
        intStkDen ctx hdr' pool tmon' tcoef' bnPool' ((hdr0.getD 2 0#64).toNat - 1) =
          - intStkDen ctx hdr0 pool tm0 tc0 bnPool0 ((hdr0.getD 2 0#64).toNat - 1))) →
    Q (r, ()) mem'

/-- Standalone loop-step WP for `crp_int_op_neg`'s `while (i < alen)` loop. -/
private theorem int_op_neg_loop_step_wp (Γ : Env) (hIntNeg : Γ.Has "crp_int_neg" intNegSpec)
    {work unit abase alen ttop sp i : BitVec 64}
    {hdr0 pool tm0 tc0 tmpM tmpC ix ix2 bnPool0 bnA bnB bnOut0
      hdrL tmL tcL bnPoolL bnOutL : List (BitVec 64)}
    {R Rtc : Mem 64 → Prop} {Q : Tup Val [i64] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {ml : Mem 64} {kLoop : Tup Val [i64] → Mem 64 → Prop}
    (htmLL : tmL.length = unit.toNat) (htcLL : tcL.length = unit.toNat)
    (hile : i.toNat ≤ alen.toNat)
    (hu64' : 64 ≤ unit.toNat) (hu58' : 2048 + 16 * unit.toNat < 2 ^ 58)
    (habiLt : i.toNat < alen.toNat → abase.toNat + i.toNat < ttop.toNat)
    (htiLt : i.toNat < alen.toNat → ttop.toNat + i.toNat < unit.toNat)
    (hidxA' : ((64#64 + sp - 1#64) * 8#64).toNat / 8 = 64 + ((hdr0.getD 2 0#64).toNat - 1))
    (hidxL' : ((128#64 + sp - 1#64) * 8#64).toNat / 8 = 128 + ((hdr0.getD 2 0#64).toNat - 1))
    (hsepTC : (array64 (work + 2048 * 8 + 3 * unit * 8) tmL ⋆
      array64 (work + 2048 * 8 + 3 * unit * 8 + unit * 8) tcL ⋆ Rtc) ml)
    (hlctx : IntNegLoopCtx work unit abase alen ttop sp i
      hdr0 pool tm0 tc0 tmpM tmpC ix ix2 bnPool0 bnA bnB bnOut0
      hdrL tmL tcL bnPoolL bnOutL R Rtc Q)
    (ih : ∀ (ys : Tup Val [i64]) (m' : Mem 64),
      ((match ys with | (i, ()) => alen.toNat - i.toNat) <
        match (i, ()) with | (i, ()) => alen.toNat - i.toNat) →
      (match ys with
        | (i, ()) =>
          ∃ (hdrL tmL tcL bnPoolL bnOutL : List (BitVec 64)),
            (IntWorkMem work unit.toNat hdrL pool tmL tcL tmpM tmpC ix ix2
              bnPoolL bnA bnB bnOutL ⋆ R) m' ∧
            (∀ u, u ≠ 7 → hdrL.getD u 0#64 = hdr0.getD u 0#64) ∧
            (hdr0.getD 7 0#64).toNat ≤ (hdrL.getD 7 0#64).toNat ∧
            (hdrL.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
            bnPoolL.take (hdr0.getD 7 0#64).toNat = bnPool0.take (hdr0.getD 7 0#64).toNat ∧
            tmL.take ttop.toNat = tm0.take ttop.toNat ∧
            tcL.take ttop.toNat = tc0.take ttop.toNat ∧
            i.toNat ≤ alen.toNat ∧
            (∀ u < i.toNat, MonValid pool (hdr0.getD 0 0#64).toNat (tmL.getD (ttop.toNat +
                u) 0#64).toNat ∧
              CoefValid bnPoolL (hdrL.getD 7 0#64).toNat (tcL.getD (ttop.toNat + u) 0#64)) ∧
            (∀ {α : Type} [CommRing α] (ctx : Context α),
              polyDenB ctx pool bnPoolL (polySlice tmL tcL ttop.toNat i.toNat) =
                - polyDenB ctx pool bnPool0 (polySlice tm0 tc0 abase.toNat i.toNat))) →
      kLoop ys m') :
    wp Γ Q X
      ((Blocks.cons (V := Val) (L := fun ts => Tup Val ts → Mem 64 → Prop) (rs := [i64]) (ts :=
          [i64])
        (fun p =>
          Expr.let_
            { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.cmp CmpOp.ult
                (Ty.bits 64) Ty.bool rfl,
              args := (Arg.var p.fst, Arg.var alen, ()) }
            fun p_1 =>
            Expr.jnz (Arg.var p_1.fst)
              (Expr.let_
                { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                  args := (Arg.var abase, Arg.var p.fst, ()) }
                fun p_2 =>
                Expr.let_
                  { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                    args := (Arg.var p_2.fst, Arg.imm 8, ()) }
                  fun p_3 =>
                  Expr.let_
                    { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                      args :=
                        (Arg.var (work + 2048 * 8 + 3 * unit * 8 + unit * 8), Arg.var p_3.fst, ()) }
                    fun p_4 =>
                    Expr.load (Ty.bits 64) (Arg.var p_4.fst) fun ld =>
                      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "crp_int_neg"
                        (Arg.var work, Arg.var unit, Arg.var ld, PUnit.unit)
                        fun p_5 =>
                        Expr.let_
                          { sig := [Ty.bits 64, Ty.bits 64],
                              code := OpCode.cmp CmpOp.eq (Ty.bits 64) Ty.bool rfl,
                            args := (Arg.var p_5.fst, Arg.imm 0, ()) }
                          fun p_6 =>
                          Expr.jnz (Arg.var p_6.fst) (Expr.ret (Arg.imm 0, ()))
                            (Expr.let_
                              { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                                args := (Arg.var ttop, Arg.var p.fst, ()) }
                              fun p_7 =>
                              Expr.let_
                                { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                                  args := (Arg.var p_7.fst, Arg.imm 8, ()) }
                                fun p_8 =>
                                Expr.let_
                                  { sig := [Ty.bits 64, Ty.bits 64],
                                      code := OpCode.add (Ty.bits 64),
                                    args :=
                                      (Arg.var (work + 2048 * 8 + 3 * unit * 8), Arg.var p_8.fst,
                                          ()) }
                                  fun p_9 =>
                                  Expr.let_
                                    { sig := [Ty.bits 64, Ty.bits 64],
                                        code := OpCode.add (Ty.bits 64),
                                      args := (Arg.var abase, Arg.var p.fst, ()) }
                                    fun p_10 =>
                                    Expr.let_
                                      { sig := [Ty.bits 64, Ty.bits 64],
                                          code := OpCode.mul (Ty.bits 64),
                                        args := (Arg.var p_10.fst, Arg.imm 8, ()) }
                                      fun p_11 =>
                                      Expr.let_
                                        { sig := [Ty.bits 64, Ty.bits 64],
                                            code := OpCode.add (Ty.bits 64),
                                          args :=
                                            (Arg.var (work + 2048 * 8 + 3 * unit * 8),
                                                Arg.var p_11.fst, ()) }
                                        fun p_12 =>
                                        Expr.load (Ty.bits 64) (Arg.var p_12.fst) fun ld =>
                                          Expr.store (t := i64) (Arg.var ld) (Arg.var p_9.fst)
                                            (Expr.let_
                                              { sig := [Ty.bits 64, Ty.bits 64],
                                                  code := OpCode.add (Ty.bits 64),
                                                args := (Arg.var ttop, Arg.var p.fst, ()) }
                                              fun p_13 =>
                                              Expr.let_
                                                { sig := [Ty.bits 64, Ty.bits 64],
                                                    code := OpCode.mul (Ty.bits 64),
                                                  args := (Arg.var p_13.fst, Arg.imm 8, ()) }
                                                fun p_14 =>
                                                Expr.let_
                                                  { sig := [Ty.bits 64, Ty.bits 64],
                                                      code := OpCode.add (Ty.bits 64),
                                                    args :=
                                                      (Arg.var (work + 2048 * 8 + 3 * unit * 8 +
                                                          unit * 8),
                                                        Arg.var p_14.fst, ()) }
                                                  fun p_15 =>
                                                  Expr.store (t :=
                                                      i64) (Arg.var p_5.fst) (Arg.var p_15.fst)
                                                    (Expr.let_
                                                      { sig := [Ty.bits 64, Ty.bits 64],
                                                        code := OpCode.add (Ty.bits 64),
                                                        args := (Arg.var p.fst, Arg.imm 1, ()) }
                                                      fun p =>
                                                      Expr.jump kLoop (Arg.var p.fst, ())))))
              (Expr.let_
                { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                  args := (Arg.imm 1, Arg.imm 8, ()) }
                fun p =>
                Expr.let_
                  { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                    args := (Arg.var work, Arg.var p.fst, ()) }
                  fun p =>
                  Expr.let_
                    { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                      args := (Arg.var ttop, Arg.var alen, ()) }
                    fun p_2 =>
                    Expr.store (t := i64) (Arg.var p_2.fst) (Arg.var p.fst)
                      (Expr.let_
                        { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                          args := (Arg.imm 64, Arg.var sp, ()) }
                        fun p =>
                        Expr.let_
                          { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.sub (Ty.bits 64),
                            args := (Arg.var p.fst, Arg.imm 1, ()) }
                          fun p =>
                          Expr.let_
                            { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                              args := (Arg.var p.fst, Arg.imm 8, ()) }
                            fun p =>
                            Expr.let_
                              { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                                args := (Arg.var work, Arg.var p.fst, ()) }
                              fun p =>
                              Expr.store (t := i64) (Arg.var ttop) (Arg.var p.fst)
                                (Expr.let_
                                  { sig := [Ty.bits 64, Ty.bits 64],
                                      code := OpCode.add (Ty.bits 64),
                                    args := (Arg.imm 128, Arg.var sp, ()) }
                                  fun p =>
                                  Expr.let_
                                    { sig := [Ty.bits 64, Ty.bits 64],
                                        code := OpCode.sub (Ty.bits 64),
                                      args := (Arg.var p.fst, Arg.imm 1, ()) }
                                    fun p =>
                                    Expr.let_
                                      { sig := [Ty.bits 64, Ty.bits 64],
                                          code := OpCode.mul (Ty.bits 64),
                                        args := (Arg.var p.fst, Arg.imm 8, ()) }
                                      fun p =>
                                      Expr.let_
                                        { sig := [Ty.bits 64, Ty.bits 64],
                                            code := OpCode.add (Ty.bits 64),
                                          args := (Arg.var work, Arg.var p.fst, ()) }
                                        fun p =>
                                        Expr.store (t := i64) (Arg.var alen) (Arg.var p.fst)
                                            (Expr.ret (Arg.imm 1, ()))))))
        Blocks.nil).get Member.here (i, PUnit.unit)) ml := by
  sym =>
    fsteps_nogrp
    · -- `i < alen`
      ftactic =>
        have hilt : i.toNat < alen.toNat := hc
        have habi_bnd : abase.toNat + i.toNat < ttop.toNat := habiLt hilt
        have hti_bnd : ttop.toNat + i.toNat < unit.toNat := htiLt hilt
        have habi : ((abase + i) * 8#64).toNat / 8 = abase.toNat + i.toNat := by
          rw [bv64_mul8_div8 (abase + i) (by rw [bv64_add_toNat _ _ (by omega)]; omega),
            bv64_add_toNat _ _ (by omega)]
        have hti : ((ttop + i) * 8#64).toNat / 8 = ttop.toNat + i.toNat := by
          rw [bv64_mul8_div8 (ttop + i) (by rw [bv64_add_toNat _ _ (by omega)]; omega),
            bv64_add_toNat _ _ (by omega)]
        have habiLtC : ((abase + i) * 8#64).toNat / 8 < tcL.length := by rw [habi]; omega
        change (array64 (intPtrTmon work unit) tmL ⋆ array64 (intPtrTcoef work unit) tcL ⋆
            Rtc) ml at hsepTC
        rw [intPtrTmon_eq_c0, intPtrTcoef_eq_c0] at hsepTC
      fsteps_nogrp
      ftactic =>
        rw [← intPtrTcoef_eq_c0, ← intPtrTmon_eq_c0] at hsepTC
        have hwmCall := hlctx.hreTC tmL tcL ml htmLL htcLL hsepTC
        have hcEq : tcL.getD (abase.toNat + i.toNat) 0#64 = tc0.getD (abase.toNat + i.toNat) 0#64 :=
          list_getD_prefix 0#64 hlctx.htcPref habi_bnd (by rw [hlctx.htc0L]; omega) (by omega)
        have hmEq : tmL.getD (abase.toNat + i.toNat) 0#64 = tm0.getD (abase.toNat + i.toNat) 0#64 :=
          list_getD_prefix 0#64 hlctx.htmPref habi_bnd (by rw [hlctx.htm0L]; omega) (by omega)
        have hcvI : CoefValid bnPoolL (hdrL.getD 7 0#64).toNat
            (tcL.getD (abase.toNat + i.toNat) 0#64) := by
          rw [hcEq]
          exact (coefValid_prefix hlctx.hbPref hlctx.hb1 (by rw [hlctx.hbpLL]; exact hlctx.hb2)
            (hlctx.hwf0.2.2.2.2.2.2.2.2.2.1 (abase.toNat + i.toNat)
              (by rw [← hlctx.httEq]; exact habi_bnd)).2).1
        have hvalI : coefVal bnPoolL (tcL.getD (abase.toNat + i.toNat) 0#64) =
            coefVal bnPool0 (tc0.getD (abase.toNat + i.toNat) 0#64) := by
          rw [hcEq]
          exact (coefValid_prefix hlctx.hbPref hlctx.hb1 (by rw [hlctx.hbpLL]; exact hlctx.hb2)
            (hlctx.hwf0.2.2.2.2.2.2.2.2.2.1 (abase.toNat + i.toNat)
              (by rw [← hlctx.httEq]; exact habi_bnd)).2).2
        have hcLoadEq : tcL[((abase + i) * 8#64).toNat / 8]'habiLtC =
            tcL.getD (abase.toNat + i.toNat) 0#64 :=
          bv64_getElem_getD0 tcL habiLtC habi
        have hcvCall : CoefValid bnPoolL (hdrL.getD 7 0#64).toNat
            (tcL[((abase + i) * 8#64).toNat / 8]'habiLtC) := by
          rw [hcLoadEq]; exact hcvI
        have hbL1 : 1 ≤ (hdrL.getD 7 0#64).toNat := by
          have := hlctx.hwf0.2.2.2.1; have := hlctx.hb1; omega
        have hbL2 : (hdrL.getD 7 0#64).toNat ≤ 4 * unit.toNat := hlctx.hb2
        clear hsepTC
      fcall hIntNeg using hwmCall
      rename_i nc hdr1 bnPool1 bnOut1 m1 hhdr1Oth hb1_1 hb1_2 hb1Pref hnegP
      fsteps_nogrp
      · tactic =>
          exact hlctx.hQ 0#64 hdr1 tmL tcL bnPool1 bnOut1 m1 hm (fun h => absurd rfl h)
      · ftactic =>
          obtain ⟨hncV, hncVal⟩ := hnegP hc
          obtain ⟨_, _, _, _, Rtc1, hsepTC1, hreTC1⟩ := intWorkMem_split_tmc hm
          have hbp1L : bnPool1.length = 4 * unit.toNat :=
            (intWorkMem_to_sep hm).2.2.2.2.2.2.2.2.1
          have habiLtM : ((abase + i) * 8#64).toNat / 8 < tmL.length := by rw [habi]; omega
          have htiLtM : ((ttop + i) * 8#64).toNat / 8 < tmL.length := by rw [hti]; omega
          have htiLtC : ((ttop + i) * 8#64).toNat / 8 < tcL.length := by rw [hti]; omega
          clear hm hwmCall
          rw [intPtrTmon_eq_c0, intPtrTcoef_eq_c0] at hsepTC1
        fsteps_nogrp
        · tactic =>
            have hti1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
            show alen.toNat - (i + 1).toNat < alen.toNat - i.toNat
            rw [hti1]
            exact Nat.sub_lt_sub_left hilt (Nat.lt_succ_self i.toNat)
        · tactic =>
            rename_i _ tm1 htm1 _ _ m2 tc1 htc1 _ hm2
            obtain ⟨hpL, htm0L, htc0L, hbp0L, hbpLL, hu64, hu58, hwf0, hideal0, hsp1,
              habEq, halEq, httEq, hspEq, hfitT, habBnd, hhdrOth, hb1, hb2, hbPref,
              htmPref, htcPref, hvLoop, hdenLoop, _, hQ⟩ := hlctx
            have hti1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
            have htm1Eq : tm1 = tmL.set (ttop.toNat + i.toNat) (tm0.getD (abase.toNat +
                i.toNat) 0#64) := by
              rw [htm1, hti, ← hmEq]
              congr 1; exact bv64_getElem_getD0 tmL habiLtM habi
            have htc1Eq : tc1 = tcL.set (ttop.toNat + i.toNat) nc := by
              rw [htc1, hti]
            rw [← intPtrTcoef_eq_c0, ← intPtrTmon_eq_c0] at hm2
            have hwm2 := hreTC1 tm1 tc1 m2 (by rw [htm1Eq]; simp [htmLL])
              (by rw [htc1Eq]; simp [htcLL]) (by framecalc using hm2)
            have htake0 : bnPool1.take (hdr0.getD 7 0#64).toNat =
                bnPool0.take (hdr0.getD 7 0#64).toNat := by
              have := congrArg (List.take (hdr0.getD 7 0#64).toNat) hb1Pref
              rw [List.take_take, List.take_take, Nat.min_eq_left hb1] at this
              exact this.trans hbPref
            refine ⟨hdr1, tm1, tc1, bnPool1, bnOut1, hwm2,
              fun u hu => (hhdr1Oth u hu).trans (hhdrOth u hu),
              Nat.le_trans hb1 hb1_1, hb1_2, htake0,
              by rw [htm1Eq, bv64_take_set_ge _ _ _ _ (by omega)]; exact htmPref,
              by rw [htc1Eq, bv64_take_set_ge _ _ _ _ (by omega)]; exact htcPref,
              by rw [hti1]; omega, fun u hu => ?_, fun ctx => ?_⟩
            · rw [hti1] at hu
              by_cases hui : u = i.toNat
              · subst hui
                rw [htm1Eq, htc1Eq, bv64_getD_set_self _ _ _ (by omega),
                  bv64_getD_set_self _ _ _ (by omega)]
                exact ⟨(hwf0.2.2.2.2.2.2.2.2.2.1 (abase.toNat + i.toNat) (by
                    rw [← httEq];
                    omega)).1, hncV⟩
              · rw [htm1Eq, htc1Eq, bv64_getD_set_ne _ _ _ _ (by omega),
                  bv64_getD_set_ne _ _ _ _ (by omega)]
                exact ⟨(hvLoop u (by omega)).1,
                  (coefValid_prefix hb1Pref hb1_1 (by omega) (hvLoop u (by omega)).2).1⟩
            · rw [hti1]
              have hps1 : polySlice tm1 tc1 ttop.toNat (i.toNat + 1) =
                  polySlice tmL tcL ttop.toNat i.toNat ++
                    [(tm0.getD (abase.toNat + i.toNat) 0#64, nc)] := by
                rw [htm1Eq, htc1Eq]
                have hs := polySlice_succ (tmL.set (ttop.toNat + i.toNat) (tm0.getD (abase.toNat +
                    i.toNat) 0#64))
                  (tcL.set (ttop.toNat + i.toNat) nc) ttop.toNat i.toNat
                  (by rw [List.length_set, htmLL]; omega)
                  (by rw [List.length_set, htcLL]; omega)
                rw [List.getElem_set_self (by rw [List.length_set, htmLL]; omega),
                  List.getElem_set_self (by rw [List.length_set, htcLL]; omega)] at hs
                rw [hs, polySlice_prefix (bv64_take_set_ge tmL (ttop.toNat + i.toNat) _ _
                    (Nat.le_refl _))
                  (bv64_take_set_ge tcL (ttop.toNat + i.toNat) _ _ (Nat.le_refl _)) (Nat.le_refl _)
                  (by omega) (by rw [List.length_set, htmLL]; omega) (by omega)
                  (by rw [List.length_set, htcLL]; omega)]
              have hps0 : polySlice tm0 tc0 abase.toNat (i.toNat + 1) =
                  polySlice tm0 tc0 abase.toNat i.toNat ++
                    [(tm0.getD (abase.toNat + i.toNat) 0#64,
                        tc0.getD (abase.toNat + i.toNat) 0#64)] := by
                have hs := polySlice_succ tm0 tc0 abase.toNat i.toNat (by omega) (by omega)
                rwa [bv64_getElem_getD0 tm0 (by omega) rfl,
                  bv64_getElem_getD0 tc0 (by omega) rfl] at hs
              have htvL : TermsValidB pool (hdr0.getD 0 0#64).toNat bnPoolL (hdrL.getD 7 0#64).toNat
                  (polySlice tmL tcL ttop.toNat i.toNat) := by
                intro t ht; rw [List.mem_iff_getElem] at ht
                rcases ht with ⟨u, hu, rfl⟩
                have hlen := polySlice_length tmL tcL ttop.toNat i.toNat (by omega) (by omega)
                rw [polySlice_getElem tmL tcL ttop.toNat i.toNat u (by omega) (by omega) (by omega),
                  bv64_getElem_getD0 tmL (by omega) rfl, bv64_getElem_getD0 tcL (by omega) rfl]
                exact hvLoop u (by omega)
              have hprefDen := (polyDenB_prefix ctx rfl (Nat.le_refl _) (by have := hwf0.2.1; omega)
                hb1Pref hb1_1 (by omega) htvL).2
              rw [hps1, hps0, polyDenB_append, polyDenB_append, hprefDen, hdenLoop ctx]
              simp only [polyDenB, AddCommMonoid.add_zero]
              rw [hncVal, hcLoadEq, hvalI, zsmul_neg_eq, AddCommGroup.neg_add]
    · -- `i ≥ alen`: finish by updating `work[1]`, `work[64+sp-1]`, `work[128+sp-1]`
      ftactic =>
        have hiEq : i.toNat = alen.toNat := by omega
        have hwmL' := hlctx.hreTC tmL tcL ml htmLL htcLL hsepTC
        obtain ⟨hhLL, _, _, _, _, _, _, RhdrF, hsepHF, hreHF⟩ :=
          intWorkMem_split_hdr hwmL'
        have hidxALt : ((64#64 + sp - 1#64) * 8#64).toNat / 8 < hdrL.length := by
          rw [hidxA']; have := hlctx.hwf0.2.2.2.2.2.2.1; omega
        have hidxLLt : ((128#64 + sp - 1#64) * 8#64).toNat / 8 < hdrL.length := by
          rw [hidxL']; have := hlctx.hwf0.2.2.2.2.2.2.1; omega
        clear hwmL' hsepTC
      fsteps_nogrp
      tactic =>
        rename_i _ h1 hh1 _ _ _ h2 hh2 _ _ mF h3 hh3 _ hmF
        obtain ⟨hpL, htm0L, htc0L, hbp0L, hbpLL, hu64, hu58, hwf0, hideal0, hsp1,
          habEq, halEq, httEq, hspEq, hfitT, habBnd, hhdrOth, hb1, hb2, hbPref,
          htmPref, htcPref, hvLoop, hdenLoop, _, hQ⟩ := hlctx
        have hh3L : h3.length = 2048 := by rw [hh3, hh2, hh1]; simp [hhLL]
        have hwmF := hreHF h3 mF hh3L hmF
        have h3Eq : h3 = ((hdrL.set 1 (ttop + alen)).set (64 +
            ((hdr0.getD 2 0#64).toNat - 1)) ttop).set
            (128 + ((hdr0.getD 2 0#64).toNat - 1)) alen := by
          rw [hh3, hh2, hh1, hidxL', hidxA']
        rw [hiEq] at hvLoop hdenLoop
        have hpost := int_op_neg_post hhLL hpL htm0L htmLL htc0L htcLL hbp0L hbpLL hu58
          hwf0 hideal0 hsp1 habEq halEq httEq hfitT hhdrOth hb1 hb2 hbPref htmPref htcPref
          hvLoop hdenLoop
        dsimp only at hpost
        rw [← h3Eq] at hpost
        exact hQ 1#64 h3 tmL tcL bnPoolL bnOutL mF hwmF fun _ => ⟨hsp1, hpost⟩

/-- `crp_int_op_neg` satisfies `intOpNegSpec`. -/
public theorem crp_int_op_neg_wp (Γ : Env) (hIntNeg : Γ.Has "crp_int_neg" intNegSpec) :
    ∀ xs m Q X, intOpNegSpec xs m Q X → Func.wp Γ crp_int_op_neg_body xs m Q X := by
  rintro ⟨work, unit, ⟨⟩⟩ mem Q X
    ⟨hdr0, pool, tm0, tc0, tmpM, tmpC, ix, ix2, bnPool0, bnA, bnB, bnOut0, R,
      hm, hwf0, hideal0, hQ⟩
  obtain ⟨hh0L, hpL, htm0L, htc0L, hbp0L, hu64, hu58, Rhdr, hsepH, hreH⟩ :=
    intWorkMem_split_hdr hm
  clear hm
  have hspLe0 : (hdr0[2]'(by omega)).toNat ≤ 64 := by
    rw [bv64_getElem_getD0 hdr0 (by omega) rfl]; exact hwf0.2.2.2.2.2.2.1
  have hctx : IntNegEntryCtx work unit hdr0 pool tm0 tc0 tmpM tmpC ix ix2 bnPool0 bnA bnB bnOut0
      R Rhdr Q := ⟨hpL, htm0L, htc0L, hbp0L, hu64, hu58, hwf0, hideal0, hreH, hQ⟩
  clear hpL htm0L htc0L hbp0L hu64 hu58 hwf0 hideal0 hreH hQ
  unfold Func.wp crp_int_op_neg_body
  sym =>
    fsteps_nogrp
    · tactic =>
        exact hctx.hQ 0#64 hdr0 tm0 tc0 bnPool0 bnOut0 mem (hctx.hreH hdr0 mem hh0L hsepH)
          (fun h => absurd rfl h)
    · tactic =>
        exact hctx.hQ 0#64 hdr0 tm0 tc0 bnPool0 bnOut0 mem (hctx.hreH hdr0 mem hh0L hsepH)
          (fun h => absurd rfl h)
    · tactic =>
        rename_i hcSp
        obtain ⟨hpL, htm0L, htc0L, hbp0L, hu64, hu58, hwf0, hideal0, hreH, hQ⟩ := hctx
        have hspEq0 : hdr0[2]'(by omega) = hdr0.getD 2 0#64 :=
          bv64_getElem_getD0 hdr0 (by omega) rfl
        have hsp1 : 1 ≤ (hdr0.getD 2 0#64).toNat := by
          have h1 : hdr0[16 / 8]'(by omega) = hdr0.getD 2 0#64 :=
            bv64_getElem_getD0 hdr0 (by omega) rfl
          rw [h1] at hcSp; change ¬(hdr0.getD 2 0#64).toNat < 1 at hcSp; omega
        have hspLe64 : (hdr0.getD 2 0#64).toNat ≤ 64 := hwf0.2.2.2.2.2.2.1
        have hidx64 : ((64#64 + hdr0[2]'(by omega) - 1#64) * 8#64).toNat / 8 =
            64 + ((hdr0.getD 2 0#64).toNat - 1) := by
          rw [hspEq0]; exact bv64_slot_idx 64 1 _ (by omega) hsp1 hspLe64
        have hidx128 : ((128#64 + hdr0[2]'(by omega) - 1#64) * 8#64).toNat / 8 =
            128 + ((hdr0.getD 2 0#64).toNat - 1) := by
          rw [hspEq0]; exact bv64_slot_idx 128 1 _ (by omega) hsp1 hspLe64
        have hfit0 : (hdr0[8 / 8]'(by omega)).toNat +
            (hdr0[((128#64 + hdr0[2]'(by omega) - 1#64) * 8#64).toNat / 8]'(by
              rw [hidx128]; omega)).toNat ≤ unit.toNat := by
          have htt0 : (hdr0[8 / 8]'(by omega)).toNat ≤ unit.toNat := by
            rw [bv64_getElem_getD0 hdr0 (by omega) rfl]; exact hwf0.2.2.2.2.2.1
          have heqIdx : (2 ^ 64 - 1 % 2 ^ 64 + (128 + (hdr0[2]'(by omega)).toNat)) % 2 ^ 64 *
              (8 % 2 ^ 64) % 2 ^ 64 / 8 =
              ((128#64 + hdr0[2]'(by omega) - 1#64) * 8#64).toNat / 8 := by
            rw [hidx128, hspEq0]; omega
          simp only [heqIdx] at hc; omega
        generalize habDef : hdr0[((64#64 + hdr0[2]'(by omega) - 1#64) * 8#64).toNat / 8]'(by
            rw [hidx64]; omega) = abase
        generalize halDef : hdr0[((128#64 + hdr0[2]'(by omega) - 1#64) * 8#64).toNat / 8]'(by
            rw [hidx128]; omega) = alen at hfit0 ⊢
        generalize httDef : hdr0[8 / 8]'(by omega) = ttop at hfit0 ⊢
        generalize hspV : hdr0[16 / 8]'(by omega) = sp
        have hspEq : sp = hdr0.getD 2 0#64 :=
          hspV.symm.trans (bv64_getElem_getD0 hdr0 (by omega) rfl)
        have hidxA : ((64#64 + sp - 1#64) * 8#64).toNat / 8 =
            64 + ((hdr0.getD 2 0#64).toNat - 1) := by
          rw [hspEq]; exact bv64_slot_idx 64 1 _ (by omega) hsp1 hspLe64
        have hidxL : ((128#64 + sp - 1#64) * 8#64).toNat / 8 =
            128 + ((hdr0.getD 2 0#64).toNat - 1) := by
          rw [hspEq]; exact bv64_slot_idx 128 1 _ (by omega) hsp1 hspLe64
        have habEq : abase = hdr0.getD (64 + ((hdr0.getD 2 0#64).toNat - 1)) 0#64 :=
          habDef.symm.trans (bv64_getElem_getD0 hdr0 (by rw [hidx64]; omega) hidx64)
        have halEq : alen = hdr0.getD (128 + ((hdr0.getD 2 0#64).toNat - 1)) 0#64 :=
          halDef.symm.trans (bv64_getElem_getD0 hdr0 (by rw [hidx128]; omega) hidx128)
        have httEq : ttop = hdr0.getD 1 0#64 :=
          httDef.symm.trans (bv64_getElem_getD0 hdr0 (by omega) rfl)
        have hfitT : ttop.toNat + alen.toNat ≤ unit.toNat := hfit0
        have habBnd : abase.toNat + alen.toNat ≤ ttop.toNat := by
          rw [habEq, halEq, httEq]
          exact (hwf0.2.2.2.2.2.2.2.2.2.2.1 ((hdr0.getD 2 0#64).toNat - 1) (by omega)).1
        have hwm0 := hreH hdr0 mem hh0L hsepH
        clear hsepH habDef halDef httDef hspV hfit0 hcSp hc hspEq0 hspLe0 hidx64 hidx128
        refine wp_loop_inv (ts := [i64])
          (fun (i, ()) ml =>
            ∃ (hdrL tmL tcL bnPoolL bnOutL : List (BitVec 64)),
              (IntWorkMem work unit.toNat hdrL pool tmL tcL tmpM tmpC ix ix2
                bnPoolL bnA bnB bnOutL ⋆ R) ml ∧
              (∀ u, u ≠ 7 → hdrL.getD u 0#64 = hdr0.getD u 0#64) ∧
              (hdr0.getD 7 0#64).toNat ≤ (hdrL.getD 7 0#64).toNat ∧
              (hdrL.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
              bnPoolL.take (hdr0.getD 7 0#64).toNat = bnPool0.take (hdr0.getD 7 0#64).toNat ∧
              tmL.take ttop.toNat = tm0.take ttop.toNat ∧
              tcL.take ttop.toNat = tc0.take ttop.toNat ∧
              i.toNat ≤ alen.toNat ∧
              (∀ u < i.toNat, MonValid pool (hdr0.getD 0 0#64).toNat (tmL.getD (ttop.toNat +
                  u) 0#64).toNat ∧
                CoefValid bnPoolL (hdrL.getD 7 0#64).toNat (tcL.getD (ttop.toNat + u) 0#64)) ∧
              (∀ {α : Type} [CommRing α] (ctx : Context α),
                polyDenB ctx pool bnPoolL (polySlice tmL tcL ttop.toNat i.toNat) =
                  - polyDenB ctx pool bnPool0 (polySlice tm0 tc0 abase.toNat i.toNat)))
          (fun (i, ()) _ => alen.toNat - i.toNat)
          (fun _ _ => ?_) (fun _ (i, ()) ml hinv ih => ?_)
        · sym =>
            fsteps_nogrp
            tactic =>
              refine ⟨hdr0, tm0, tc0, bnPool0, bnOut0, hwm0, fun _ _ => rfl, Nat.le_refl _,
                hwf0.2.2.2.2.1, rfl, rfl, rfl, Nat.zero_le _,
                fun u hu => by rw [show (0 : BitVec 64).toNat = 0 from rfl] at hu; omega,
                fun ctx => ?_⟩
              simp only [show (0 : BitVec 64).toNat = 0 from rfl, polySlice_zero, polyDenB,
                AddCommGroup.neg_zero]
        · rcases hinv with ⟨hdrL, tmL, tcL, bnPoolL, bnOutL, hwmL, hhdrOth, hb1, hb2, hbPref,
            htmPref, htcPref, hile, hvLoop, hdenLoop⟩
          have hbpLL : bnPoolL.length = 4 * unit.toNat :=
            (intWorkMem_to_sep hwmL).2.2.2.2.2.2.2.2.1
          obtain ⟨htmLL, htcLL, _, _, Rtc, hsepTC, hreTC⟩ := intWorkMem_split_tmc hwmL
          have hlctx : IntNegLoopCtx work unit abase alen ttop sp i
              hdr0 pool tm0 tc0 tmpM tmpC ix ix2 bnPool0 bnA bnB bnOut0
              hdrL tmL tcL bnPoolL bnOutL R Rtc Q :=
            ⟨hpL, htm0L, htc0L, hbp0L, hbpLL, hu64, hu58, hwf0, hideal0, hsp1, habEq, halEq,
             httEq, hspEq, hfitT, habBnd, hhdrOth, hb1, hb2, hbPref, htmPref, htcPref, hvLoop,
             hdenLoop, hreTC, hQ⟩
          exact int_op_neg_loop_step_wp Γ hIntNeg htmLL htcLL hile hu64 hu58
            (fun hilt => by omega) (fun hilt => by omega) hidxA hidxL hsepTC hlctx ih

private theorem int_band_ideal_eq1 {a b : BitVec 64}
    (ha : a = 0#64 ∨ a = 1#64) (hb : b = 0#64 ∨ b = 1#64) :
    (a &&& b = 0#64 ∨ a &&& b = 1#64) ∧ (a &&& b = 1#64 ↔ a = 1#64 ∧ b = 1#64) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

private theorem int_polySlice_split {tm tc : List (BitVec 64)} {b n1 n2 : Nat}
    (hm : b + (n1 + n2) ≤ tm.length) (hc : b + (n1 + n2) ≤ tc.length) :
    polySlice tm tc b (n1 + n2) =
      polySlice tm tc b n1 ++ polySlice tm tc (b + n1) n2 := by
  apply List.ext_getElem
  · rw [polySlice_length _ _ _ _ hm hc, List.length_append,
      polySlice_length _ _ _ _ (by omega) (by omega),
      polySlice_length _ _ _ _ (by omega) (by omega)]
  · intro i hi1 hi2
    have hlt : i < n1 + n2 := by rw [polySlice_length _ _ _ _ hm hc] at hi1; exact hi1
    rw [polySlice_getElem _ _ _ _ i hlt hm hc]
    have hl1 : (polySlice tm tc b n1).length = n1 :=
      polySlice_length _ _ _ _ (by omega) (by omega)
    by_cases h1 : i < n1
    · rw [List.getElem_append_left (by omega), polySlice_getElem _ _ _ _ i h1 (by omega) (by omega)]
    · rw [List.getElem_append_right (by omega)]
      simp only [hl1]
      rw [polySlice_getElem _ _ _ _ (i - n1) (by omega) (by omega) (by omega)]
      congr 1 <;> congr 1 <;> omega

/-- Pure postcondition assembly for `crp_int_op_addsub`. -/
private theorem int_op_addsub_post {unit : Nat}
    {hdr0 hdrC pool tm0 tc0 bnPool0 tm2 tc2 bnPool2 tmon' tcoef' bnPoolC : List (BitVec 64)}
    {abase alen aid bbase blen bid ttop k neg_b : BitVec 64}
    (hhCL : hdrC.length = 2048) (hpL : pool.length = 3 * unit)
    (htm0L : tm0.length = unit) (htm2L : tm2.length = unit) (htm'L : tmon'.length = unit)
    (htc0L : tc0.length = unit) (htc2L : tc2.length = unit) (htc'L : tcoef'.length = unit)
    (hbp0L : bnPool0.length = 4 * unit) (_hbp2L : bnPool2.length = 4 * unit)
    (hbpCL : bnPoolC.length = 4 * unit)
    (hu58 : 2048 + 16 * unit < 2 ^ 58)
    (hwf0 : IntStateWf unit hdr0 pool tm0 tc0 bnPool0)
    (hideal0 : IntIdealSound hdr0 pool tm0 tc0 bnPool0)
    (hsp2 : 2 ≤ (hdr0.getD 2 0#64).toNat)
    (habEq : abase = hdr0.getD (64 + ((hdr0.getD 2 0#64).toNat - 2)) 0#64)
    (halEq : alen = hdr0.getD (128 + ((hdr0.getD 2 0#64).toNat - 2)) 0#64)
    (haiEq : aid = hdr0.getD (192 + ((hdr0.getD 2 0#64).toNat - 2)) 0#64)
    (hbbEq : bbase = hdr0.getD (64 + ((hdr0.getD 2 0#64).toNat - 1)) 0#64)
    (hblEq : blen = hdr0.getD (128 + ((hdr0.getD 2 0#64).toNat - 1)) 0#64)
    (hbiEq : bid = hdr0.getD (192 + ((hdr0.getD 2 0#64).toNat - 1)) 0#64)
    (httEq : ttop = hdr0.getD 1 0#64)
    (hfit : ttop.toNat + alen.toNat + blen.toNat ≤ unit)
    (hhdrCOth : ∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 → u ≠ 15 →
      hdrC.getD u 0#64 = hdr0.getD u 0#64)
    (hb1 : (hdr0.getD 7 0#64).toNat ≤ (hdrC.getD 7 0#64).toNat)
    (hb2 : (hdrC.getD 7 0#64).toNat ≤ 4 * unit)
    (hbPref : bnPoolC.take (hdr0.getD 7 0#64).toNat = bnPool0.take (hdr0.getD 7 0#64).toNat)
    (htmPref : tmon'.take ttop.toNat = tm0.take ttop.toNat)
    (htcPref : tcoef'.take ttop.toNat = tc0.take ttop.toNat)
    (hkLe : k.toNat ≤ alen.toNat + blen.toNat)
    (hvOut : ∀ j < k.toNat, MonValid pool (hdr0.getD 0 0#64).toNat (tmon'.getD (ttop.toNat +
        j) 0#64).toNat ∧
      CoefValid bnPoolC (hdrC.getD 7 0#64).toNat (tcoef'.getD (ttop.toNat + j) 0#64))
    (hcombDen : ∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool bnPoolC (polySlice tmon' tcoef' ttop.toNat k.toNat) =
        polyDenB ctx pool bnPool2 (polySlice tm2 tc2 ttop.toNat (alen.toNat + blen.toNat)))
    (hpreDen : ∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool bnPool2 (polySlice tm2 tc2 ttop.toNat (alen.toNat + blen.toNat)) =
        if neg_b ≠ 0#64 then
          polyDenB ctx pool bnPool0 (polySlice tm0 tc0 abase.toNat alen.toNat) -
            polyDenB ctx pool bnPool0 (polySlice tm0 tc0 bbase.toNat blen.toNat)
        else
          polyDenB ctx pool bnPool0 (polySlice tm0 tc0 abase.toNat alen.toNat) +
            polyDenB ctx pool bnPool0 (polySlice tm0 tc0 bbase.toNat blen.toNat)) :
    let sp := hdr0.getD 2 0#64
    let h5 := ((((hdrC.set 1 (ttop + k)).set 2 (sp - 1#64)).set
      (64 + (sp.toNat - 2)) ttop).set (128 + (sp.toNat - 2)) k).set
      (192 + (sp.toNat - 2)) (aid &&& bid)
    IntStateWf unit h5 pool tmon' tcoef' bnPoolC ∧
    IntIdealSound h5 pool tmon' tcoef' bnPoolC ∧
    IntExtends hdr0 pool tm0 tc0 bnPool0 h5 pool tmon' tcoef' bnPoolC ∧
    (h5.getD 2 0#64).toNat = (hdr0.getD 2 0#64).toNat - 1 ∧
    h5.getD 4 0#64 = hdr0.getD 4 0#64 ∧
    (∀ s < (hdr0.getD 2 0#64).toNat - 2,
      h5.getD (64 + s) 0#64 = hdr0.getD (64 + s) 0#64 ∧
      h5.getD (128 + s) 0#64 = hdr0.getD (128 + s) 0#64 ∧
      h5.getD (192 + s) 0#64 = hdr0.getD (192 + s) 0#64) ∧
    (∀ {α : Type} [CommRing α] (ctx : Context α),
      intStkDen ctx h5 pool tmon' tcoef' bnPoolC ((hdr0.getD 2 0#64).toNat - 2) =
        if neg_b ≠ 0#64 then
          intStkDen ctx hdr0 pool tm0 tc0 bnPool0 ((hdr0.getD 2 0#64).toNat - 2) -
            intStkDen ctx hdr0 pool tm0 tc0 bnPool0 ((hdr0.getD 2 0#64).toNat - 1)
        else
          intStkDen ctx hdr0 pool tm0 tc0 bnPool0 ((hdr0.getD 2 0#64).toNat - 2) +
            intStkDen ctx hdr0 pool tm0 tc0 bnPool0 ((hdr0.getD 2 0#64).toNat - 1)) := by
  intro sp h5
  have hspDef : sp.toNat = (hdr0.getD 2 0#64).toNat := rfl
  have hspLe64 : sp.toNat ≤ 64 := hwf0.2.2.2.2.2.2.1
  have haInfo := hwf0.2.2.2.2.2.2.2.2.2.2.1 (sp.toNat - 2) (by omega)
  have hbInfo := hwf0.2.2.2.2.2.2.2.2.2.2.1 (sp.toNat - 1) (by omega)
  have haid01 : aid = 0#64 ∨ aid = 1#64 := by rw [haiEq]; exact haInfo.2
  have hbid01 : bid = 0#64 ∨ bid = 1#64 := by rw [hbiEq]; exact hbInfo.2
  have hband := int_band_ideal_eq1 haid01 hbid01
  have h5_1 : (h5.getD 1 0#64).toNat = ttop.toNat + k.toNat := by
    dsimp only [h5]
    rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by omega), bv64_add_toNat _ _ (by omega)]
  have h5_2 : (h5.getD 2 0#64).toNat = sp.toNat - 1 := by
    dsimp only [h5]
    rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by simp [hhCL]),
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          rw [show (1#64 : BitVec 64).toNat = 1 from rfl];
          omega)),
      show (1#64 : BitVec 64).toNat = 1 from rfl]
  have h5_7 : h5.getD 7 0#64 = hdrC.getD 7 0#64 := by
    dsimp only [h5]
    rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega)]
  have h5_64 : h5.getD (64 + (sp.toNat - 2)) 0#64 = ttop := by
    dsimp only [h5]
    rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by simp [hhCL]; omega)]
  have h5_128 : h5.getD (128 + (sp.toNat - 2)) 0#64 = k := by
    dsimp only [h5]
    rw [bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by simp [hhCL]; omega)]
  have h5_192 : h5.getD (192 + (sp.toNat - 2)) 0#64 = aid &&& bid := by
    dsimp only [h5]
    rw [bv64_getD_set_self _ _ _ (by simp [hhCL]; omega)]
  have h5Oth : ∀ u, u ≠ 1 → u ≠ 2 → u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 → u ≠ 15 →
      u ≠ 64 + (sp.toNat - 2) → u ≠ 128 + (sp.toNat - 2) → u ≠ 192 + (sp.toNat - 2) →
      h5.getD u 0#64 = hdr0.getD u 0#64 :=
    fun u h1 h2 h7 h8 h9 h14 h15 h64 h128 h192 => by
      dsimp only [h5]
      rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
        bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
        bv64_getD_set_ne _ _ _ _ (by omega)]
      exact hhdrCOth u h7 h8 h9 h14 h15
  have hwfF : IntStateWf unit h5 pool tmon' tcoef' bnPoolC := by
    refine ⟨by
        rw [h5Oth 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)]; exact hwf0.1,
      by rw [h5Oth 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)]; exact hwf0.2.1,
      hwf0.2.2.1,
      by rw [h5_7]; have := hwf0.2.2.2.1; omega,
      by rw [h5_7]; exact hb2,
      by rw [h5_1]; omega,
      by rw [h5_2]; omega,
      by rw [h5Oth 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)]; exact hwf0.2.2.2.2.2.2.2.1,
      by rw [h5Oth 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)]; exact hwf0.2.2.2.2.2.2.2.2.1,
      fun u hu => ?_, fun s hs => ?_, fun h hh => ?_, fun t ht => ?_⟩
    · rw [h5_1] at hu
      rw [h5Oth 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega), h5_7]
      by_cases hut : u < ttop.toNat
      · rw [list_getD_prefix 0#64 htmPref hut (by omega) (by omega),
          list_getD_prefix 0#64 htcPref hut (by omega) (by omega)]
        have h := hwf0.2.2.2.2.2.2.2.2.2.1 u (by rw [← httEq]; exact hut)
        exact ⟨h.1, (coefValid_prefix hbPref hb1 (by omega) h.2).1⟩
      · have h := hvOut (u - ttop.toNat) (by omega)
        rwa [show ttop.toNat + (u - ttop.toNat) = u by omega] at h
    · rw [h5_2] at hs; rw [h5_1]
      by_cases hst : s = sp.toNat - 2
      · subst hst; rw [h5_64, h5_128, h5_192]; exact ⟨Nat.le_refl _, hband.1⟩
      · rw [h5Oth (64 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega),
          h5Oth (128 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega),
          h5Oth (192 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega)]
        have h := hwf0.2.2.2.2.2.2.2.2.2.2.1 s (by omega)
        exact ⟨by rw [← httEq] at h; omega, h.2⟩
    · rw [h5Oth 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)] at hh
      rw [h5_1, h5Oth (256 + h) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega),
        h5Oth (512 + h) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)]
      have h := hwf0.2.2.2.2.2.2.2.2.2.2.2.1 h hh; rw [← httEq] at h; omega
    · rw [h5Oth 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)] at ht
      rw [h5_1, h5Oth (768 + t) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega),
        h5Oth (1280 + t) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)]
      have h := hwf0.2.2.2.2.2.2.2.2.2.2.2.2 t ht; rw [← httEq] at h; omega
  have hextF : IntExtends hdr0 pool tm0 tc0 bnPool0 h5 pool tmon' tcoef' bnPoolC :=
    ⟨by rw [h5Oth 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)]; exact Nat.le_refl _,
     by rw [h5_1, httEq]; omega, by rw [h5_7]; exact hb1, rfl,
     by rw [← httEq]; exact htmPref, by rw [← httEq]; exact htcPref, hbPref,
     h5Oth 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
         (by omega) (by omega),
     by rw [h5Oth 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
         (by omega) (by omega) (by omega)]; exact Nat.le_refl _,
     fun h _ => ⟨h5Oth (256 + h) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
         (by omega) (by omega) (by omega) (by omega),
       h5Oth (512 + h) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
           (by omega) (by omega) (by omega)⟩,
     fun t _ => ⟨h5Oth (768 + t) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
         (by omega) (by omega) (by omega) (by omega),
       h5Oth (1280 + t) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
           (by omega) (by omega) (by omega)⟩⟩
  have htopDen : ∀ {α : Type} [CommRing α] (ctx : Context α),
      intStkDen ctx h5 pool tmon' tcoef' bnPoolC (sp.toNat - 2) =
        if neg_b ≠ 0#64 then
          intStkDen ctx hdr0 pool tm0 tc0 bnPool0 (sp.toNat - 2) -
            intStkDen ctx hdr0 pool tm0 tc0 bnPool0 (sp.toNat - 1)
        else
          intStkDen ctx hdr0 pool tm0 tc0 bnPool0 (sp.toNat - 2) +
            intStkDen ctx hdr0 pool tm0 tc0 bnPool0 (sp.toNat - 1) := by
    intro α _ ctx
    unfold intStkDen; rw [h5_64, h5_128, hcombDen ctx, hpreDen ctx, habEq, halEq, hbbEq, hblEq]
  have hidealF : IntIdealSound h5 pool tmon' tcoef' bnPoolC := by
    intro α _ ctx hhypsF
    have hhyps0 : ∀ h < (hdr0.getD 3 0#64).toNat,
        intHypDen ctx hdr0 pool tm0 tc0 bnPool0 h = 0 := fun h hh => by
      rw [← intExtends_hypDen hwf0 hpL hpL htm0L htm'L htc0L htc'L hbp0L hbpCL hextF hwfF hh ctx]
      exact hhypsF h (by
          rw [h5Oth 3 (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hh)
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [h5_2] at hs
      by_cases hst : s = sp.toNat - 2
      · subst hst
        rw [h5_192] at hid
        obtain ⟨ha1, hb1'⟩ := hband.2.mp hid
        have hza := (hideal0 ctx hhyps0).1 (sp.toNat - 2) (by omega) (by rw [← haiEq]; exact ha1)
        have hzb := (hideal0 ctx hhyps0).1 (sp.toNat - 1) (by omega) (by rw [← hbiEq]; exact hb1')
        rw [htopDen ctx, hza, hzb]
        split
        · rw [AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_zero, AddCommMonoid.add_zero]
        · rw [AddCommMonoid.add_zero]
      · rw [h5Oth (192 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)] at hid
        rw [intExtends_stkDen hwf0 hpL hpL htm0L htm'L htc0L htc'L hbp0L hbpCL hextF hwfF (by omega)
          (h5Oth (64 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega))
          (h5Oth (128 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega)) ctx]
        exact (hideal0 ctx hhyps0).1 s (by omega) hid
    · rw [h5Oth 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)] at ht
      rw [intExtends_stepDen hwf0 hpL hpL htm0L htm'L htc0L htc'L hbp0L hbpCL hextF hwfF ht ctx]
      exact (hideal0 ctx hhyps0).2 t ht
  exact ⟨hwfF, hidealF, hextF, h5_2,
    h5Oth 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega),
    fun s hs => ⟨h5Oth (64 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega),
      h5Oth (128 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega),
      h5Oth (192 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)⟩,
    htopDen⟩

/-- Pure denotation step for Loop 2 of `crp_int_op_addsub`. -/
private theorem int_addsub_step_den
    {pool tm0 tc0 bnPool0 tm2 tc2 bnPoolL bnPool1 : List (BitVec 64)}
    {mtop btopL btop1 dst bbase j : Nat} {cNew : BitVec 64} {neg_b : BitVec 64}
    (hmtop : mtop ≤ pool.length)
    (htm0L : bbase + (j + 1) ≤ tm0.length) (htc0L : bbase + (j + 1) ≤ tc0.length)
    (htm2L : dst + (j + 1) ≤ tm2.length) (htc2L : dst + (j + 1) ≤ tc2.length)
    (hb1Pref : bnPool1.take btopL = bnPoolL.take btopL) (hbLe : btopL ≤ btop1)
    (hbp1L : btop1 ≤ bnPool1.length)
    (hv2 : ∀ u < j, MonValid pool mtop (tm2.getD (dst + u) 0#64).toNat ∧
      CoefValid bnPoolL btopL (tc2.getD (dst + u) 0#64))
    (hden2 : ∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool bnPoolL (polySlice tm2 tc2 dst j) =
        if neg_b ≠ 0#64 then - polyDenB ctx pool bnPool0 (polySlice tm0 tc0 bbase j)
        else polyDenB ctx pool bnPool0 (polySlice tm0 tc0 bbase j))
    (hcNew : coefVal bnPool1 cNew =
      if neg_b ≠ 0#64 then - coefVal bnPool0 (tc0.getD (bbase + j) 0#64)
      else coefVal bnPool0 (tc0.getD (bbase + j) 0#64)) :
    ∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool bnPool1
          (polySlice (tm2.set (dst + j) (tm0.getD (bbase + j) 0#64))
            (tc2.set (dst + j) cNew) dst (j + 1)) =
        if neg_b ≠ 0#64 then - polyDenB ctx pool bnPool0 (polySlice tm0 tc0 bbase (j + 1))
        else polyDenB ctx pool bnPool0 (polySlice tm0 tc0 bbase (j + 1)) := by
  intro α _ ctx
  have hps1 : polySlice (tm2.set (dst + j) (tm0.getD (bbase + j) 0#64))
      (tc2.set (dst + j) cNew) dst (j + 1) =
      polySlice tm2 tc2 dst j ++ [(tm0.getD (bbase + j) 0#64, cNew)] := by
    have hs := polySlice_succ (tm2.set (dst + j) (tm0.getD (bbase + j) 0#64))
      (tc2.set (dst + j) cNew) dst j
      (by rw [List.length_set]; omega) (by rw [List.length_set]; omega)
    rw [List.getElem_set_self (by rw [List.length_set]; omega),
      List.getElem_set_self (by rw [List.length_set]; omega)] at hs
    rw [hs, polySlice_prefix (bv64_take_set_ge tm2 (dst + j) _ _ (Nat.le_refl _))
      (bv64_take_set_ge tc2 (dst + j) _ _ (Nat.le_refl _)) (Nat.le_refl _)
      (by omega) (by rw [List.length_set]; omega) (by omega) (by rw [List.length_set]; omega)]
  have hps0 : polySlice tm0 tc0 bbase (j + 1) =
      polySlice tm0 tc0 bbase j ++
        [(tm0.getD (bbase + j) 0#64, tc0.getD (bbase + j) 0#64)] := by
    have hs := polySlice_succ tm0 tc0 bbase j (by omega) (by omega)
    rwa [bv64_getElem_getD0 tm0 (by omega) rfl, bv64_getElem_getD0 tc0 (by omega) rfl] at hs
  have htv2 : TermsValidB pool mtop bnPoolL btopL (polySlice tm2 tc2 dst j) := by
    intro t ht; rw [List.mem_iff_getElem] at ht
    rcases ht with ⟨u, hu, rfl⟩
    have hlen := polySlice_length tm2 tc2 dst j (by omega) (by omega)
    rw [polySlice_getElem tm2 tc2 dst j u (by omega) (by omega) (by omega),
      bv64_getElem_getD0 tm2 (by omega) rfl, bv64_getElem_getD0 tc2 (by omega) rfl]
    exact hv2 u (by omega)
  have hprefDen := (polyDenB_prefix ctx rfl (Nat.le_refl _) hmtop hb1Pref hbLe hbp1L htv2).2
  have hd := hden2 ctx
  rw [hps1, hps0, polyDenB_append, polyDenB_append, hprefDen, hd]
  simp only [polyDenB, AddCommMonoid.add_zero]
  rw [hcNew]
  split
  · rw [zsmul_neg_eq, AddCommGroup.neg_add]
  · rfl

/-- Pure pre-combine denotation assembly for `crp_int_op_addsub`. -/
private theorem int_addsub_pre_den
    {pool tm0 tc0 bnPool0 tm1 tc1 tm2 tc2 bnPoolL : List (BitVec 64)}
    {mtop btop0 btopL abase alen bbase blen ttop : Nat} {neg_b : BitVec 64}
    (hmtop : mtop ≤ pool.length)
    (htm0L : abase + alen ≤ tm0.length) (htc0L : abase + alen ≤ tc0.length)
    (htm1L : ttop + alen ≤ tm1.length) (htc1L : ttop + alen ≤ tc1.length)
    (htm2L : ttop + (alen + blen) ≤ tm2.length) (htc2L : ttop + (alen + blen) ≤ tc2.length)
    (hbPref : bnPoolL.take btop0 = bnPool0.take btop0) (hb1 : btop0 ≤ btopL)
    (hbpLL : btopL ≤ bnPoolL.length)
    (htm2P : tm2.take (ttop + alen) = tm1.take (ttop + alen))
    (htc2P : tc2.take (ttop + alen) = tc1.take (ttop + alen))
    (hpsA : polySlice tm1 tc1 ttop alen = polySlice tm0 tc0 abase alen)
    (hvA : ∀ u < alen, MonValid pool mtop (tm0.getD (abase + u) 0#64).toNat ∧
      CoefValid bnPool0 btop0 (tc0.getD (abase + u) 0#64))
    (hden2 : ∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool bnPoolL (polySlice tm2 tc2 (ttop + alen) blen) =
        if neg_b ≠ 0#64 then - polyDenB ctx pool bnPool0 (polySlice tm0 tc0 bbase blen)
        else polyDenB ctx pool bnPool0 (polySlice tm0 tc0 bbase blen)) :
    ∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool bnPoolL (polySlice tm2 tc2 ttop (alen + blen)) =
        if neg_b ≠ 0#64 then
          polyDenB ctx pool bnPool0 (polySlice tm0 tc0 abase alen) -
            polyDenB ctx pool bnPool0 (polySlice tm0 tc0 bbase blen)
        else
          polyDenB ctx pool bnPool0 (polySlice tm0 tc0 abase alen) +
            polyDenB ctx pool bnPool0 (polySlice tm0 tc0 bbase blen) := by
  intro α _ ctx
  rw [int_polySlice_split (by omega) (by omega), polyDenB_append]
  have hpsA2 : polySlice tm2 tc2 ttop alen = polySlice tm0 tc0 abase alen := by
    rw [polySlice_prefix htm2P htc2P (Nat.le_refl _) (by omega) (by omega) (by omega) (by omega),
        hpsA]
  have htvA : TermsValidB pool mtop bnPool0 btop0 (polySlice tm0 tc0 abase alen) := by
    intro t ht; rw [List.mem_iff_getElem] at ht
    rcases ht with ⟨u, hu, rfl⟩
    have hlen := polySlice_length tm0 tc0 abase alen (by omega) (by omega)
    rw [polySlice_getElem tm0 tc0 abase alen u (by omega) (by omega) (by omega),
      bv64_getElem_getD0 tm0 (by omega) rfl, bv64_getElem_getD0 tc0 (by omega) rfl]
    exact hvA u (by omega)
  have hdenA := (polyDenB_prefix ctx rfl (Nat.le_refl _) hmtop hbPref hb1 hbpLL htvA).2
  rw [hpsA2, hdenA, hden2 ctx]
  split
  · rw [AddCommGroup.sub_eq_add_neg]
  · rfl

/-- Boxed entry context for `crp_int_op_addsub_wp`. -/
private structure IntAddSubEntryCtx (work unit neg_b : BitVec 64)
    (hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0 : List (BitVec 64))
    (R Rhdr : Mem 64 → Prop)
    (Q : Tup Val [i64] → Mem 64 → Prop) : Prop where
  hpL : pool.length = 3 * unit.toNat
  htm0L : tm0.length = unit.toNat
  htc0L : tc0.length = unit.toNat
  hbp0L : bnPool0.length = 4 * unit.toNat
  hu64 : 64 ≤ unit.toNat
  hu58 : 2048 + 16 * unit.toNat < 2 ^ 58
  hwf0 : IntStateWf unit.toNat hdr0 pool tm0 tc0 bnPool0
  hideal0 : IntIdealSound hdr0 pool tm0 tc0 bnPool0
  hreH : ∀ hdr' m', hdr'.length = 2048 → (array64 work hdr' ⋆ Rhdr) m' →
    (IntWorkMem work unit.toNat hdr' pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0 ⋆
        R) m'
  hQ : ∀ (r : BitVec 64)
    (hdr' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' : List (BitVec 64))
    (mem' : Mem 64),
    (IntWorkMem work unit.toNat hdr' pool tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
      bnB' bnOut' ⋆ R) mem' →
    (r ≠ 0#64 →
      2 ≤ (hdr0.getD 2 0#64).toNat ∧
      IntStateWf unit.toNat hdr' pool tmon' tcoef' bnPool' ∧
      IntIdealSound hdr' pool tmon' tcoef' bnPool' ∧
      IntExtends hdr0 pool tm0 tc0 bnPool0 hdr' pool tmon' tcoef' bnPool' ∧
      (hdr'.getD 2 0#64).toNat = (hdr0.getD 2 0#64).toNat - 1 ∧
      hdr'.getD 4 0#64 = hdr0.getD 4 0#64 ∧
      (∀ s < (hdr0.getD 2 0#64).toNat - 2,
        hdr'.getD (64 + s) 0#64 = hdr0.getD (64 + s) 0#64 ∧
        hdr'.getD (128 + s) 0#64 = hdr0.getD (128 + s) 0#64 ∧
        hdr'.getD (192 + s) 0#64 = hdr0.getD (192 + s) 0#64) ∧
      (∀ {α : Type} [CommRing α] (ctx : Context α),
        intStkDen ctx hdr' pool tmon' tcoef' bnPool' ((hdr0.getD 2 0#64).toNat - 2) =
          if neg_b ≠ 0#64 then
            intStkDen ctx hdr0 pool tm0 tc0 bnPool0 ((hdr0.getD 2 0#64).toNat - 2) -
              intStkDen ctx hdr0 pool tm0 tc0 bnPool0 ((hdr0.getD 2 0#64).toNat - 1)
          else
            intStkDen ctx hdr0 pool tm0 tc0 bnPool0 ((hdr0.getD 2 0#64).toNat - 2) +
              intStkDen ctx hdr0 pool tm0 tc0 bnPool0 ((hdr0.getD 2 0#64).toNat - 1))) →
    Q (r, ()) mem'

/-- Boxed body context for `crp_int_op_addsub_wp` (keeps `lctx` minimal across loops). -/
private structure IntAddSubBodyCtx (work unit neg_b abase alen aid bbase blen bid ttop sp : BitVec
    64)
    (hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0 : List (BitVec 64))
    (R : Mem 64 → Prop) (Q : Tup Val [i64] → Mem 64 → Prop) : Prop where
  hpL : pool.length = 3 * unit.toNat
  htm0L : tm0.length = unit.toNat
  htc0L : tc0.length = unit.toNat
  hbp0L : bnPool0.length = 4 * unit.toNat
  hu64 : 64 ≤ unit.toNat
  hu58 : 2048 + 16 * unit.toNat < 2 ^ 58
  hwf0 : IntStateWf unit.toNat hdr0 pool tm0 tc0 bnPool0
  hideal0 : IntIdealSound hdr0 pool tm0 tc0 bnPool0
  hsp2 : 2 ≤ (hdr0.getD 2 0#64).toNat
  hspLe64 : (hdr0.getD 2 0#64).toNat ≤ 64
  hspEq : sp = hdr0.getD 2 0#64
  hidxA : ((64#64 + sp - 2#64) * 8#64).toNat / 8 = 64 + ((hdr0.getD 2 0#64).toNat - 2)
  hidxAL : ((128#64 + sp - 2#64) * 8#64).toNat / 8 = 128 + ((hdr0.getD 2 0#64).toNat - 2)
  hidxAI : ((192#64 + sp - 2#64) * 8#64).toNat / 8 = 192 + ((hdr0.getD 2 0#64).toNat - 2)
  habEq : abase = hdr0.getD (64 + ((hdr0.getD 2 0#64).toNat - 2)) 0#64
  halEq : alen = hdr0.getD (128 + ((hdr0.getD 2 0#64).toNat - 2)) 0#64
  haiEq : aid = hdr0.getD (192 + ((hdr0.getD 2 0#64).toNat - 2)) 0#64
  hbbEq : bbase = hdr0.getD (64 + ((hdr0.getD 2 0#64).toNat - 1)) 0#64
  hblEq : blen = hdr0.getD (128 + ((hdr0.getD 2 0#64).toNat - 1)) 0#64
  hbiEq : bid = hdr0.getD (192 + ((hdr0.getD 2 0#64).toNat - 1)) 0#64
  httEq : ttop = hdr0.getD 1 0#64
  hfitAB : ttop.toNat + alen.toNat + blen.toNat ≤ unit.toNat
  habBnd : abase.toNat + alen.toNat ≤ ttop.toNat
  hbbBnd : bbase.toNat + blen.toNat ≤ ttop.toNat
  hQ : ∀ (r : BitVec 64)
    (hdr' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' : List (BitVec 64))
    (mem' : Mem 64),
    (IntWorkMem work unit.toNat hdr' pool tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
      bnB' bnOut' ⋆ R) mem' →
    (r ≠ 0#64 →
      2 ≤ (hdr0.getD 2 0#64).toNat ∧
      IntStateWf unit.toNat hdr' pool tmon' tcoef' bnPool' ∧
      IntIdealSound hdr' pool tmon' tcoef' bnPool' ∧
      IntExtends hdr0 pool tm0 tc0 bnPool0 hdr' pool tmon' tcoef' bnPool' ∧
      (hdr'.getD 2 0#64).toNat = (hdr0.getD 2 0#64).toNat - 1 ∧
      hdr'.getD 4 0#64 = hdr0.getD 4 0#64 ∧
      (∀ s < (hdr0.getD 2 0#64).toNat - 2,
        hdr'.getD (64 + s) 0#64 = hdr0.getD (64 + s) 0#64 ∧
        hdr'.getD (128 + s) 0#64 = hdr0.getD (128 + s) 0#64 ∧
        hdr'.getD (192 + s) 0#64 = hdr0.getD (192 + s) 0#64) ∧
      (∀ {α : Type} [CommRing α] (ctx : Context α),
        intStkDen ctx hdr' pool tmon' tcoef' bnPool' ((hdr0.getD 2 0#64).toNat - 2) =
          if neg_b ≠ 0#64 then
            intStkDen ctx hdr0 pool tm0 tc0 bnPool0 ((hdr0.getD 2 0#64).toNat - 2) -
              intStkDen ctx hdr0 pool tm0 tc0 bnPool0 ((hdr0.getD 2 0#64).toNat - 1)
          else
            intStkDen ctx hdr0 pool tm0 tc0 bnPool0 ((hdr0.getD 2 0#64).toNat - 2) +
              intStkDen ctx hdr0 pool tm0 tc0 bnPool0 ((hdr0.getD 2 0#64).toNat - 1))) →
    Q (r, ()) mem'

/-- Boxed Loop-2 iteration context for `crp_int_op_addsub_wp`. -/
private structure IntAddSubLoop2Ctx (work unit neg_b abase alen bbase blen ttop j : BitVec 64)
    (hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0
      tm1 tc1 hdrL tm2 tc2 bnPoolL bnOutL : List (BitVec 64))
    (R Rtc2 : Mem 64 → Prop) : Prop where
  htm1L : tm1.length = unit.toNat
  htc1L : tc1.length = unit.toNat
  htm1P : tm1.take ttop.toNat = tm0.take ttop.toNat
  htc1P : tc1.take ttop.toNat = tc0.take ttop.toNat
  hcopyA : ∀ u < alen.toNat,
    tm1.getD (ttop.toNat + u) 0#64 = tm0.getD (abase.toNat + u) 0#64 ∧
    tc1.getD (ttop.toNat + u) 0#64 = tc0.getD (abase.toNat + u) 0#64
  hpsA : polySlice tm1 tc1 ttop.toNat alen.toNat = polySlice tm0 tc0 abase.toNat alen.toNat
  hbpLL : bnPoolL.length = 4 * unit.toNat
  hhdrOth : ∀ u, u ≠ 7 → hdrL.getD u 0#64 = hdr0.getD u 0#64
  hb1 : (hdr0.getD 7 0#64).toNat ≤ (hdrL.getD 7 0#64).toNat
  hb2 : (hdrL.getD 7 0#64).toNat ≤ 4 * unit.toNat
  hbPref : bnPoolL.take (hdr0.getD 7 0#64).toNat = bnPool0.take (hdr0.getD 7 0#64).toNat
  htm2P : tm2.take (ttop.toNat + alen.toNat) = tm1.take (ttop.toNat + alen.toNat)
  htc2P : tc2.take (ttop.toNat + alen.toNat) = tc1.take (ttop.toNat + alen.toNat)
  hv2 : ∀ u < j.toNat,
    MonValid pool (hdr0.getD 0 0#64).toNat (tm2.getD (ttop.toNat + alen.toNat + u) 0#64).toNat ∧
    CoefValid bnPoolL (hdrL.getD 7 0#64).toNat (tc2.getD (ttop.toNat + alen.toNat + u) 0#64)
  hden2 : ∀ {α : Type} [CommRing α] (ctx : Context α),
    polyDenB ctx pool bnPoolL (polySlice tm2 tc2 (ttop.toNat + alen.toNat) j.toNat) =
      if neg_b ≠ 0#64 then
        - polyDenB ctx pool bnPool0 (polySlice tm0 tc0 bbase.toNat j.toNat)
      else
        polyDenB ctx pool bnPool0 (polySlice tm0 tc0 bbase.toNat j.toNat)
  hreTC2 : ∀ tm' tc' m', tm'.length = unit.toNat → tc'.length = unit.toNat →
    (array64 (intPtrTmon work unit) tm' ⋆ array64 (intPtrTcoef work unit) tc' ⋆ Rtc2) m' →
    (IntWorkMem work unit.toNat hdrL pool tm' tc' tmpM0 tmpC0 ix0 ix20 bnPoolL bnA0 bnB0 bnOutL ⋆
        R) m'

private theorem addsub_polySlice_copy_eq {tm1 tc1 tm0 tc0 : List (BitVec 64)}
    {ttop abase alen unit : Nat} (htm1L : tm1.length = unit) (htc1L : tc1.length = unit)
    (htm0L : tm0.length = unit) (htc0L : tc0.length = unit)
    (hfit : ttop + alen ≤ unit) (habBnd : abase + alen ≤ ttop)
    (hcopyA : ∀ u < alen,
      tm1.getD (ttop + u) 0#64 = tm0.getD (abase + u) 0#64 ∧
      tc1.getD (ttop + u) 0#64 = tc0.getD (abase + u) 0#64) :
    polySlice tm1 tc1 ttop alen = polySlice tm0 tc0 abase alen := by
  apply List.ext_getElem
  · rw [polySlice_length _ _ _ _ (by omega) (by omega),
      polySlice_length _ _ _ _ (by omega) (by omega)]
  · intro u hu1 _
    have hu : u < alen := by
      rw [polySlice_length _ _ _ _ (by omega) (by omega)] at hu1; exact hu1
    rw [polySlice_getElem _ _ _ _ u hu (by omega) (by omega),
      polySlice_getElem _ _ _ _ u hu (by omega) (by omega),
      bv64_getElem_getD0 tm1 (by omega) rfl, bv64_getElem_getD0 tc1 (by omega) rfl,
      bv64_getElem_getD0 tm0 (by omega) rfl, bv64_getElem_getD0 tc0 (by omega) rfl,
      (hcopyA u hu).1, (hcopyA u hu).2]

private theorem addsub_b_term_src {work unit neg_b abase alen aid bbase blen bid ttop sp j :
      BitVec 64}
    {hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0
      tm1 tc1 hdrL tm2 tc2 bnPoolL bnOutL : List (BitVec 64)}
    {R Rtc2 : Mem 64 → Prop} {Q : Tup Val [i64] → Mem 64 → Prop}
    (htm0L : tm0.length = unit.toNat) (htc0L : tc0.length = unit.toNat)
    (htm2L : tm2.length = unit.toNat) (htc2L : tc2.length = unit.toNat)
    (hjlt : j.toNat < blen.toNat)
    (hbctx : IntAddSubBodyCtx work unit neg_b abase alen aid bbase blen bid ttop sp
      hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0 R Q)
    (hl2ctx : IntAddSubLoop2Ctx work unit neg_b abase alen bbase blen ttop j
      hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0
      tm1 tc1 hdrL tm2 tc2 bnPoolL bnOutL R Rtc2) :
    tm2.getD (bbase.toNat + j.toNat) 0#64 = tm0.getD (bbase.toNat + j.toNat) 0#64 ∧
    tc2.getD (bbase.toNat + j.toNat) 0#64 = tc0.getD (bbase.toNat + j.toNat) 0#64 ∧
    CoefValid bnPoolL (hdrL.getD 7 0#64).toNat (tc2.getD (bbase.toNat + j.toNat) 0#64) ∧
    coefVal bnPoolL (tc2.getD (bbase.toNat + j.toNat) 0#64) =
      coefVal bnPool0 (tc0.getD (bbase.toNat + j.toNat) 0#64) := by
  have := hbctx.hfitAB; have := hbctx.hbbBnd
  have htm2P0 : tm2.take ttop.toNat = tm0.take ttop.toNat := by
    have h := congrArg (List.take ttop.toNat) hl2ctx.htm2P
    rw [List.take_take, List.take_take, Nat.min_eq_left (by omega)] at h
    exact h.trans hl2ctx.htm1P
  have htc2P0 : tc2.take ttop.toNat = tc0.take ttop.toNat := by
    have h := congrArg (List.take ttop.toNat) hl2ctx.htc2P
    rw [List.take_take, List.take_take, Nat.min_eq_left (by omega)] at h
    exact h.trans hl2ctx.htc1P
  have hmSrc := list_getD_prefix 0#64 htm2P0 (i := bbase.toNat + j.toNat)
    (by omega) (by omega) (by omega)
  have hcSrc := list_getD_prefix 0#64 htc2P0 (i := bbase.toNat + j.toNat)
    (by omega) (by omega) (by omega)
  have hpref := coefValid_prefix hl2ctx.hbPref hl2ctx.hb1 (by rw [hl2ctx.hbpLL]; exact hl2ctx.hb2)
    (hbctx.hwf0.2.2.2.2.2.2.2.2.2.1 (bbase.toNat + j.toNat) (by rw [← hbctx.httEq]; omega)).2
  exact ⟨hmSrc, hcSrc, by rw [hcSrc]; exact hpref.1, by rw [hcSrc]; exact hpref.2⟩

private theorem addsub_combine_valid {work unit neg_b abase alen aid bbase blen bid ttop sp j :
      BitVec 64}
    {hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0
      tm1 tc1 hdrL tm2 tc2 bnPoolL bnOutL : List (BitVec 64)}
    {R Rtc2 : Mem 64 → Prop} {Q : Tup Val [i64] → Mem 64 → Prop}
    (htm2L : tm2.length = unit.toNat) (htc2L : tc2.length = unit.toNat)
    (hjEq : j.toNat = blen.toNat)
    (habSum : (alen + blen).toNat = alen.toNat + blen.toNat)
    (hbctx : IntAddSubBodyCtx work unit neg_b abase alen aid bbase blen bid ttop sp
      hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0 R Q)
    (hl2ctx : IntAddSubLoop2Ctx work unit neg_b abase alen bbase blen ttop j
      hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0
      tm1 tc1 hdrL tm2 tc2 bnPoolL bnOutL R Rtc2) :
    ∀ u < (alen + blen).toNat,
      MonValid pool (hdr0.getD 0 0#64).toNat (tm2.getD (ttop.toNat + u) 0#64).toNat ∧
      CoefValid bnPoolL (hdrL.getD 7 0#64).toNat (tc2.getD (ttop.toNat + u) 0#64) := by
  have := hbctx.hfitAB; have := hbctx.habBnd
  intro u hu; rw [habSum] at hu
  by_cases hua : u < alen.toNat
  · rw [list_getD_prefix 0#64 hl2ctx.htm2P (by omega) (by rw [hl2ctx.htm1L]; omega) (by omega),
      list_getD_prefix 0#64 hl2ctx.htc2P (by omega) (by rw [hl2ctx.htc1L]; omega) (by omega),
      (hl2ctx.hcopyA u hua).1, (hl2ctx.hcopyA u hua).2]
    have h := hbctx.hwf0.2.2.2.2.2.2.2.2.2.1 (abase.toNat + u) (by rw [← hbctx.httEq]; omega)
    exact ⟨h.1,
      (coefValid_prefix hl2ctx.hbPref hl2ctx.hb1 (by rw [hl2ctx.hbpLL]; exact hl2ctx.hb2) h.2).1⟩
  · have h := hl2ctx.hv2 (u - alen.toNat) (by omega)
    rwa [show ttop.toNat + alen.toNat + (u - alen.toNat) = ttop.toNat + u by omega] at h

private theorem addsub_finish_q {work unit neg_b abase alen aid bbase blen bid ttop sp j kp1 :
      BitVec 64}
    {hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0
      tm1 tc1 hdrL tm2 tc2 bnPoolL bnOutL
      hdrC tmon' tcoef' tmpM' tmpC' ix' ix2' bnPoolC bnAC bnBC bnOutC h5 : List (BitVec 64)}
    {R Rtc2 : Mem 64 → Prop} {Q : Tup Val [i64] → Mem 64 → Prop} {mF : Mem 64}
    (hhCL : hdrC.length = 2048) (htm0L : tm0.length = unit.toNat)
    (htc0L : tc0.length = unit.toNat) (htm2L : tm2.length = unit.toNat)
    (htc2L : tc2.length = unit.toNat) (htm'L : tmon'.length = unit.toNat)
    (htc'L : tcoef'.length = unit.toNat) (hbpCL : bnPoolC.length = 4 * unit.toNat)
    (hu58 : 2048 + 16 * unit.toNat < 2 ^ 58) (hfitAB : ttop.toNat + alen.toNat +
        blen.toNat ≤ unit.toNat)
    (hmtopLe : (hdr0.getD 0 0#64).toNat ≤ pool.length)
    (hjEq : j.toNat = blen.toNat) (habSum : (alen + blen).toNat = alen.toNat + blen.toNat)
    (hkEq : (kp1 - 1#64).toNat = kp1.toNat - 1)
    (hkLe : kp1.toNat - 1 ≤ (alen + blen).toNat)
    (hbctx : IntAddSubBodyCtx work unit neg_b abase alen aid bbase blen bid ttop sp
      hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0 R Q)
    (hl2ctx : IntAddSubLoop2Ctx work unit neg_b abase alen bbase blen ttop j
      hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0
      tm1 tc1 hdrL tm2 tc2 bnPoolL bnOutL R Rtc2)
    (hhdrCOth : ∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 → u ≠ 15 → hdrC.getD u 0#64 = hdrL.getD u 0#64)
    (hbC1 : (hdrL.getD 7 0#64).toNat ≤ (hdrC.getD 7 0#64).toNat)
    (hbC2 : (hdrC.getD 7 0#64).toNat ≤ 4 * unit.toNat)
    (hbCPref : bnPoolC.take (hdrL.getD 7 0#64).toNat = bnPoolL.take (hdrL.getD 7 0#64).toNat)
    (htmCPref : tmon'.take ttop.toNat = tm2.take ttop.toNat)
    (htcCPref : tcoef'.take ttop.toNat = tc2.take ttop.toNat)
    (hvOut : ∀ u < kp1.toNat - 1,
      MonValid pool (hdr0.getD 0 0#64).toNat (tmon'.getD (ttop.toNat + u) 0#64).toNat ∧
      CoefValid bnPoolC (hdrC.getD 7 0#64).toNat (tcoef'.getD (ttop.toNat + u) 0#64))
    (hcombDen : ∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool bnPoolC (polySlice tmon' tcoef' ttop.toNat (kp1.toNat - 1)) =
        polyDenB ctx pool bnPoolL (polySlice tm2 tc2 ttop.toNat (alen + blen).toNat))
    (h5Eq : h5 = ((((hdrC.set 1 (ttop + (kp1 - 1#64))).set 2 (sp - 1#64)).set
      (64 + ((hdr0.getD 2 0#64).toNat - 2)) ttop).set
      (128 + ((hdr0.getD 2 0#64).toNat - 2)) (kp1 - 1#64)).set
      (192 + ((hdr0.getD 2 0#64).toNat - 2)) (aid &&& bid))
    (hwmF : (IntWorkMem work unit.toNat h5 pool tmon' tcoef' tmpM' tmpC' ix' ix2' bnPoolC
      bnAC bnBC bnOutC ⋆ R) mF) :
    Q (1#64, ()) mF := by
  have := hbctx.habBnd; have := hbctx.hbbBnd
  have htake0 : bnPoolC.take (hdr0.getD 7 0#64).toNat = bnPool0.take (hdr0.getD 7 0#64).toNat := by
    have h := congrArg (List.take (hdr0.getD 7 0#64).toNat) hbCPref
    rw [List.take_take, List.take_take, Nat.min_eq_left hl2ctx.hb1] at h
    exact h.trans hl2ctx.hbPref
  have htmPrefAll : tmon'.take ttop.toNat = tm0.take ttop.toNat := by
    have h1 := congrArg (List.take ttop.toNat) hl2ctx.htm2P
    rw [List.take_take, List.take_take, Nat.min_eq_left (by omega)] at h1
    exact htmCPref.trans (h1.trans hl2ctx.htm1P)
  have htcPrefAll : tcoef'.take ttop.toNat = tc0.take ttop.toNat := by
    have h1 := congrArg (List.take ttop.toNat) hl2ctx.htc2P
    rw [List.take_take, List.take_take, Nat.min_eq_left (by omega)] at h1
    exact htcCPref.trans (h1.trans hl2ctx.htc1P)
  have hpreDen {α : Type} [CommRing α] (ctx : Context α) :=
    int_addsub_pre_den (abase := abase.toNat) (alen := alen.toNat)
      (bbase := bbase.toNat) (blen := blen.toNat) (ttop := ttop.toNat) hmtopLe
      (by omega) (by omega) (by rw [hl2ctx.htm1L]; omega) (by rw [hl2ctx.htc1L]; omega)
      (by omega) (by omega) hl2ctx.hbPref hl2ctx.hb1 (by rw [hl2ctx.hbpLL]; exact hl2ctx.hb2)
      hl2ctx.htm2P hl2ctx.htc2P hl2ctx.hpsA
      (fun u _ => hbctx.hwf0.2.2.2.2.2.2.2.2.2.1 (abase.toNat + u) (by rw [← hbctx.httEq]; omega))
      (fun {α} [CommRing α] ctx => by have h := hl2ctx.hden2 ctx; rwa [hjEq] at h) ctx
  have hpost := int_op_addsub_post hhCL hbctx.hpL htm0L htm2L htm'L htc0L htc2L htc'L
    hbctx.hbp0L hl2ctx.hbpLL hbpCL hu58 hbctx.hwf0 hbctx.hideal0 hbctx.hsp2
    hbctx.habEq hbctx.halEq hbctx.haiEq hbctx.hbbEq hbctx.hblEq hbctx.hbiEq hbctx.httEq hfitAB
    (fun u h7 h8 h9 h14 h15 => (hhdrCOth u h7 h8 h9 h14 h15).trans (hl2ctx.hhdrOth u h7))
    (Nat.le_trans hl2ctx.hb1 hbC1) hbC2 htake0 htmPrefAll htcPrefAll
    (by rw [hkEq]; omega) (by intro u hu; rw [hkEq] at hu; exact hvOut u hu)
    (fun {α} [CommRing α] ctx => by have h := hcombDen ctx; rw [hkEq]; rw [habSum] at h; exact h)
    hpreDen
  dsimp only at hpost
  have h5Eq' := h5Eq; rw [hbctx.hspEq] at h5Eq'; rw [← h5Eq'] at hpost
  exact hbctx.hQ 1#64 h5 tmon' tcoef' tmpM' tmpC' ix' ix2' bnPoolC bnAC bnBC bnOutC mF hwmF
    fun _ => ⟨hbctx.hsp2, hpost⟩

private def IntAddSubLoop2Inv (work unit neg_b _abase alen bbase blen ttop : BitVec 64)
    (hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 tm1 tc1 : List (BitVec 64))
    (R : Mem 64 → Prop) (j : BitVec 64) (ml2 : Mem 64) : Prop :=
  ∃ (hdrL tm2 tc2 bnPoolL bnOutL : List (BitVec 64)),
    (IntWorkMem work unit.toNat hdrL pool tm2 tc2 tmpM0 tmpC0 ix0 ix20
      bnPoolL bnA0 bnB0 bnOutL ⋆ R) ml2 ∧
    (∀ u, u ≠ 7 → hdrL.getD u 0#64 = hdr0.getD u 0#64) ∧
    (hdr0.getD 7 0#64).toNat ≤ (hdrL.getD 7 0#64).toNat ∧
    (hdrL.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
    bnPoolL.take (hdr0.getD 7 0#64).toNat = bnPool0.take (hdr0.getD 7 0#64).toNat ∧
    tm2.take (ttop.toNat + alen.toNat) = tm1.take (ttop.toNat + alen.toNat) ∧
    tc2.take (ttop.toNat + alen.toNat) = tc1.take (ttop.toNat + alen.toNat) ∧
    j.toNat ≤ blen.toNat ∧
    (∀ u < j.toNat,
      MonValid pool (hdr0.getD 0 0#64).toNat
        (tm2.getD (ttop.toNat + alen.toNat + u) 0#64).toNat ∧
      CoefValid bnPoolL (hdrL.getD 7 0#64).toNat
        (tc2.getD (ttop.toNat + alen.toNat + u) 0#64)) ∧
    (∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool bnPoolL (polySlice tm2 tc2 (ttop.toNat + alen.toNat) j.toNat) =
        if neg_b ≠ 0#64 then
          - polyDenB ctx pool bnPool0 (polySlice tm0 tc0 bbase.toNat j.toNat)
        else
          polyDenB ctx pool bnPool0 (polySlice tm0 tc0 bbase.toNat j.toNat))

private theorem addsub_loop2_init
    {work unit neg_b abase alen aid bbase blen bid ttop sp z : BitVec 64}
    {hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0 tm1 tc1 : List (BitVec 64)}
    {R : Mem 64 → Prop} {Q : Tup Val [i64] → Mem 64 → Prop} {ml : Mem 64}
    (hz : z.toNat = 0)
    (hbctx : IntAddSubBodyCtx work unit neg_b abase alen aid bbase blen bid ttop sp
      hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0 R Q)
    (hwm1 : (IntWorkMem work unit.toNat hdr0 pool tm1 tc1 tmpM0 tmpC0 ix0 ix20
      bnPool0 bnA0 bnB0 bnOut0 ⋆ R) ml) :
    IntAddSubLoop2Inv work unit neg_b abase alen bbase blen ttop
      hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 tm1 tc1 R z ml := by
  refine ⟨hdr0, tm1, tc1, bnPool0, bnOut0, hwm1, fun _ _ => rfl, Nat.le_refl _,
    hbctx.hwf0.2.2.2.2.1, rfl, rfl, rfl, by rw [hz]; exact Nat.zero_le _,
    fun u hu => by rw [hz] at hu; omega, fun ctx => ?_⟩
  simp only [hz, polySlice_zero, polyDenB]
  split
  · exact AddCommGroup.neg_zero.symm
  · rfl

private theorem addsub_loop2_step_neg
    {work unit neg_b abase alen aid bbase blen bid ttop sp j j' nc : BitVec 64}
    {hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0
      tm1 tc1 hdrL tm2 tc2 bnPoolL bnOutL hdr1 tm2' tc2' bnPool1 bnOut1 : List (BitVec 64)}
    {R Rtc2 : Mem 64 → Prop} {Q : Tup Val [i64] → Mem 64 → Prop} {m2 : Mem 64}
    (htm0L : tm0.length = unit.toNat) (htc0L : tc0.length = unit.toNat)
    (htm2L : tm2.length = unit.toNat) (htc2L : tc2.length = unit.toNat)
    (hbp1L : bnPool1.length = 4 * unit.toNat)
    (hjlt : j.toNat < blen.toNat) (hj1 : j'.toNat = j.toNat + 1) (hnegNe : neg_b ≠ 0#64)
    (hbctx : IntAddSubBodyCtx work unit neg_b abase alen aid bbase blen bid ttop sp
      hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0 R Q)
    (hl2ctx : IntAddSubLoop2Ctx work unit neg_b abase alen bbase blen ttop j
      hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0
      tm1 tc1 hdrL tm2 tc2 bnPoolL bnOutL R Rtc2)
    (hhdr1Oth : ∀ u, u ≠ 7 → hdr1.getD u 0#64 = hdrL.getD u 0#64)
    (hb1_1 : (hdrL.getD 7 0#64).toNat ≤ (hdr1.getD 7 0#64).toNat)
    (hb1_2 : (hdr1.getD 7 0#64).toNat ≤ 4 * unit.toNat)
    (hb1Pref : bnPool1.take (hdrL.getD 7 0#64).toNat = bnPoolL.take (hdrL.getD 7 0#64).toNat)
    (hncV : CoefValid bnPool1 (hdr1.getD 7 0#64).toNat nc)
    (hncVal : coefVal bnPool1 nc = - coefVal bnPool0 (tc0.getD (bbase.toNat + j.toNat) 0#64))
    (htm2'Eq : tm2' = tm2.set (ttop.toNat + alen.toNat + j.toNat)
      (tm0.getD (bbase.toNat + j.toNat) 0#64))
    (htc2'Eq : tc2' = tc2.set (ttop.toNat + alen.toNat + j.toNat) nc)
    (hwm2 : (IntWorkMem work unit.toNat hdr1 pool tm2' tc2' tmpM0 tmpC0 ix0 ix20
      bnPool1 bnA0 bnB0 bnOut1 ⋆ R) m2) :
    IntAddSubLoop2Inv work unit neg_b abase alen bbase blen ttop
      hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 tm1 tc1 R j' m2 := by
  have := hbctx.hfitAB; have := hbctx.hbbBnd
  have htake0 : bnPool1.take (hdr0.getD 7 0#64).toNat =
      bnPool0.take (hdr0.getD 7 0#64).toNat := by
    have := congrArg (List.take (hdr0.getD 7 0#64).toNat) hb1Pref
    rw [List.take_take, List.take_take, Nat.min_eq_left hl2ctx.hb1] at this
    exact this.trans hl2ctx.hbPref
  refine ⟨hdr1, tm2', tc2', bnPool1, bnOut1, hwm2,
    fun u hu => (hhdr1Oth u hu).trans (hl2ctx.hhdrOth u hu),
    Nat.le_trans hl2ctx.hb1 hb1_1, hb1_2, htake0,
    by rw [htm2'Eq, bv64_take_set_ge _ _ _ _ (by omega)]; exact hl2ctx.htm2P,
    by rw [htc2'Eq, bv64_take_set_ge _ _ _ _ (by omega)]; exact hl2ctx.htc2P,
    by rw [hj1]; omega, fun u hu => ?_, fun ctx => ?_⟩
  · rw [hj1] at hu
    by_cases huj : u = j.toNat
    · subst huj
      rw [htm2'Eq, htc2'Eq, bv64_getD_set_self _ _ _ (by omega),
        bv64_getD_set_self _ _ _ (by omega)]
      exact ⟨(hbctx.hwf0.2.2.2.2.2.2.2.2.2.1 (bbase.toNat + j.toNat)
        (by rw [← hbctx.httEq]; omega)).1, hncV⟩
    · rw [htm2'Eq, htc2'Eq, bv64_getD_set_ne _ _ _ _ (by omega),
        bv64_getD_set_ne _ _ _ _ (by omega)]
      exact ⟨(hl2ctx.hv2 u (by omega)).1,
        (coefValid_prefix hb1Pref hb1_1 (by omega) (hl2ctx.hv2 u (by omega)).2).1⟩
  · rw [hj1, htm2'Eq, htc2'Eq]
    exact int_addsub_step_den (by have := hbctx.hwf0.2.1; rw [hbctx.hpL]; omega)
      (by omega) (by omega) (by omega) (by omega) hb1Pref hb1_1 (by omega)
      hl2ctx.hv2 hl2ctx.hden2
      (by rw [hncVal]; split <;> first | rfl | contradiction) ctx

private theorem addsub_loop2_step_pos
    {work unit neg_b abase alen aid bbase blen bid ttop sp j j' : BitVec 64}
    {hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0
      tm1 tc1 hdrL tm2 tc2 bnPoolL bnOutL tm2' tc2' : List (BitVec 64)}
    {R Rtc2 : Mem 64 → Prop} {Q : Tup Val [i64] → Mem 64 → Prop} {m2 : Mem 64}
    (htm0L : tm0.length = unit.toNat) (htc0L : tc0.length = unit.toNat)
    (htm2L : tm2.length = unit.toNat) (htc2L : tc2.length = unit.toNat)
    (hjlt : j.toNat < blen.toNat) (hj1 : j'.toNat = j.toNat + 1) (hneg0 : neg_b = 0#64)
    (hbctx : IntAddSubBodyCtx work unit neg_b abase alen aid bbase blen bid ttop sp
      hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0 R Q)
    (hl2ctx : IntAddSubLoop2Ctx work unit neg_b abase alen bbase blen ttop j
      hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0
      tm1 tc1 hdrL tm2 tc2 bnPoolL bnOutL R Rtc2)
    (hcSrc : tc2.getD (bbase.toNat + j.toNat) 0#64 = tc0.getD (bbase.toNat + j.toNat) 0#64)
    (hcvJ : CoefValid bnPoolL (hdrL.getD 7 0#64).toNat (tc2.getD (bbase.toNat + j.toNat) 0#64))
    (hvalJ : coefVal bnPoolL (tc2.getD (bbase.toNat + j.toNat) 0#64) =
      coefVal bnPool0 (tc0.getD (bbase.toNat + j.toNat) 0#64))
    (htm2'Eq : tm2' = tm2.set (ttop.toNat + alen.toNat + j.toNat)
      (tm0.getD (bbase.toNat + j.toNat) 0#64))
    (htc2'Eq : tc2' = tc2.set (ttop.toNat + alen.toNat + j.toNat)
      (tc0.getD (bbase.toNat + j.toNat) 0#64))
    (hwm2 : (IntWorkMem work unit.toNat hdrL pool tm2' tc2' tmpM0 tmpC0 ix0 ix20
      bnPoolL bnA0 bnB0 bnOutL ⋆ R) m2) :
    IntAddSubLoop2Inv work unit neg_b abase alen bbase blen ttop
      hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 tm1 tc1 R j' m2 := by
  have := hbctx.hfitAB; have := hbctx.hbbBnd
  refine ⟨hdrL, tm2', tc2', bnPoolL, bnOutL, hwm2, hl2ctx.hhdrOth, hl2ctx.hb1,
    hl2ctx.hb2, hl2ctx.hbPref,
    by rw [htm2'Eq, bv64_take_set_ge _ _ _ _ (by omega)]; exact hl2ctx.htm2P,
    by rw [htc2'Eq, bv64_take_set_ge _ _ _ _ (by omega)]; exact hl2ctx.htc2P,
    by rw [hj1]; omega, fun u hu => ?_, fun ctx => ?_⟩
  · rw [hj1] at hu
    by_cases huj : u = j.toNat
    · subst huj
      rw [htm2'Eq, htc2'Eq, bv64_getD_set_self _ _ _ (by omega),
        bv64_getD_set_self _ _ _ (by omega)]
      exact ⟨(hbctx.hwf0.2.2.2.2.2.2.2.2.2.1 (bbase.toNat + j.toNat)
        (by rw [← hbctx.httEq]; omega)).1, by rw [← hcSrc]; exact hcvJ⟩
    · rw [htm2'Eq, htc2'Eq, bv64_getD_set_ne _ _ _ _ (by omega),
        bv64_getD_set_ne _ _ _ _ (by omega)]
      exact hl2ctx.hv2 u (by omega)
  · rw [hj1, htm2'Eq, htc2'Eq]
    exact int_addsub_step_den (by have := hbctx.hwf0.2.1; rw [hbctx.hpL]; omega)
      (by omega) (by omega) (by omega) (by omega)
      rfl (Nat.le_refl _) (by rw [hl2ctx.hbpLL]; exact hl2ctx.hb2) hl2ctx.hv2 hl2ctx.hden2
      (by
        have h1 : coefVal bnPoolL (tc0.getD (bbase.toNat + j.toNat) 0#64) =
            coefVal bnPool0 (tc0.getD (bbase.toNat + j.toNat) 0#64) := by
          rw [← hcSrc, hvalJ, hcSrc]
        rw [h1]; split <;> first | contradiction | rfl) ctx

/-- `crp_int_op_addsub` satisfies `intOpAddSubSpec`. -/
public theorem crp_int_op_addsub_wp (Γ : Env)
    (hIntNeg : Γ.Has "crp_int_neg" intNegSpec)
    (hCombine : Γ.Has "crp_int_combine" intCombineSpec) :
    ∀ xs m Q X, intOpAddSubSpec xs m Q X → Func.wp Γ crp_int_op_addsub_body xs m Q X := by
  rintro ⟨work, unit, neg_b, ⟨⟩⟩ mem Q X
    ⟨hdr0, pool, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bnPool0, bnA0, bnB0, bnOut0, R,
      hm, hwf0, hideal0, hQ⟩
  obtain ⟨hh0L, hpL, htm0L, htc0L, hbp0L, hu64, hu58, Rhdr, hsepH, hreH⟩ :=
    intWorkMem_split_hdr hm
  clear hm
  have hspLe0 : (hdr0[2]'(by omega)).toNat ≤ 64 := by
    rw [bv64_getElem_getD0 hdr0 (by omega) rfl]; exact hwf0.2.2.2.2.2.2.1
  have hctx : IntAddSubEntryCtx work unit neg_b hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20
      bnPool0 bnA0 bnB0 bnOut0 R Rhdr Q :=
    ⟨hpL, htm0L, htc0L, hbp0L, hu64, hu58, hwf0, hideal0, hreH, hQ⟩
  clear hpL htm0L htc0L hbp0L hu64 hu58 hwf0 hideal0 hreH hQ
  unfold Func.wp crp_int_op_addsub_body
  sym =>
    fsteps_nogrp
    · tactic =>
        exact hctx.hQ 0#64 hdr0 tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0 mem
          (hctx.hreH hdr0 mem hh0L hsepH) (fun h => absurd rfl h)
    · tactic =>
        exact hctx.hQ 0#64 hdr0 tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0 mem
          (hctx.hreH hdr0 mem hh0L hsepH) (fun h => absurd rfl h)
    · tactic =>
        exact hctx.hQ 0#64 hdr0 tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0 mem
          (hctx.hreH hdr0 mem hh0L hsepH) (fun h => absurd rfl h)
    · tactic =>
        rename_i hcSp hcFitA
        obtain ⟨hpL, htm0L, htc0L, hbp0L, hu64, hu58, hwf0, hideal0, hreH, hQ⟩ := hctx
        have hspEq0 : hdr0[2]'(by omega) = hdr0.getD 2 0#64 :=
          bv64_getElem_getD0 hdr0 (by omega) rfl
        have hsp2 : 2 ≤ (hdr0.getD 2 0#64).toNat := by
          have h1 : hdr0[16 / 8]'(by omega) = hdr0.getD 2 0#64 :=
            bv64_getElem_getD0 hdr0 (by omega) rfl
          rw [h1] at hcSp; change ¬(hdr0.getD 2 0#64).toNat < 2 at hcSp; omega
        have hspLe64 : (hdr0.getD 2 0#64).toNat ≤ 64 := hwf0.2.2.2.2.2.2.1
        have hidxA0 : ((64#64 + hdr0[2]'(by omega) - 2#64) * 8#64).toNat / 8 =
            64 + ((hdr0.getD 2 0#64).toNat - 2) := by
          rw [hspEq0]; exact bv64_slot_idx 64 2 _ (by omega) hsp2 hspLe64
        have hidxAL0 : ((128#64 + hdr0[2]'(by omega) - 2#64) * 8#64).toNat / 8 =
            128 + ((hdr0.getD 2 0#64).toNat - 2) := by
          rw [hspEq0]; exact bv64_slot_idx 128 2 _ (by omega) hsp2 hspLe64
        have hidxAI0 : ((192#64 + hdr0[2]'(by omega) - 2#64) * 8#64).toNat / 8 =
            192 + ((hdr0.getD 2 0#64).toNat - 2) := by
          rw [hspEq0]; exact bv64_slot_idx 192 2 _ (by omega) hsp2 hspLe64
        have hidxB0 : ((64#64 + hdr0[2]'(by omega) - 1#64) * 8#64).toNat / 8 =
            64 + ((hdr0.getD 2 0#64).toNat - 1) := by
          rw [hspEq0]; exact bv64_slot_idx 64 1 _ (by omega) (by omega) hspLe64
        have hidxBL0 : ((128#64 + hdr0[2]'(by omega) - 1#64) * 8#64).toNat / 8 =
            128 + ((hdr0.getD 2 0#64).toNat - 1) := by
          rw [hspEq0]; exact bv64_slot_idx 128 1 _ (by omega) (by omega) hspLe64
        have hidxBI0 : ((192#64 + hdr0[2]'(by omega) - 1#64) * 8#64).toNat / 8 =
            192 + ((hdr0.getD 2 0#64).toNat - 1) := by
          rw [hspEq0]; exact bv64_slot_idx 192 1 _ (by omega) (by omega) hspLe64
        have htt0 : (hdr0[8 / 8]'(by omega)).toNat ≤ unit.toNat := by
          rw [bv64_getElem_getD0 hdr0 (by omega) rfl]; exact hwf0.2.2.2.2.2.1
        have hfitA : (hdr0[8 / 8]'(by omega)).toNat +
            (hdr0[((128#64 + hdr0[2]'(by omega) - 2#64) * 8#64).toNat / 8]'(by
              rw [hidxAL0]; omega)).toNat ≤ unit.toNat := by
          have heq : (2 ^ 64 - 2 % 2 ^ 64 + (128 + (hdr0[2]'(by omega)).toNat)) % 2 ^ 64 *
              (8 % 2 ^ 64) % 2 ^ 64 / 8 =
              ((128#64 + hdr0[2]'(by omega) - 2#64) * 8#64).toNat / 8 := by
            rw [hidxAL0, hspEq0]; omega
          simp only [heq] at hcFitA; omega
        have hfitAB : (hdr0[8 / 8]'(by omega)).toNat +
            (hdr0[((128#64 + hdr0[2]'(by omega) - 2#64) * 8#64).toNat / 8]'(by
              rw [hidxAL0]; omega)).toNat +
            (hdr0[((128#64 + hdr0[2]'(by omega) - 1#64) * 8#64).toNat / 8]'(by
              rw [hidxBL0]; omega)).toNat ≤ unit.toNat := by
          have heqA : (2 ^ 64 - 2 % 2 ^ 64 + (128 + (hdr0[2]'(by omega)).toNat)) % 2 ^ 64 *
              (8 % 2 ^ 64) % 2 ^ 64 / 8 =
              ((128#64 + hdr0[2]'(by omega) - 2#64) * 8#64).toNat / 8 := by
            rw [hidxAL0, hspEq0]; omega
          have heqB : (2 ^ 64 - 1 % 2 ^ 64 + (128 + (hdr0[2]'(by omega)).toNat)) % 2 ^ 64 *
              (8 % 2 ^ 64) % 2 ^ 64 / 8 =
              ((128#64 + hdr0[2]'(by omega) - 1#64) * 8#64).toNat / 8 := by
            rw [hidxBL0, hspEq0]; omega
          simp only [heqA, heqB] at hc; omega
        generalize habDef : hdr0[((64#64 + hdr0[2]'(by omega) - 2#64) * 8#64).toNat / 8]'(by
            rw [hidxA0]; omega) = abase
        generalize halDef : hdr0[((128#64 + hdr0[2]'(by omega) - 2#64) * 8#64).toNat / 8]'(by
            rw [hidxAL0]; omega) = alen at hfitA hfitAB ⊢
        generalize haiDef : hdr0[((192#64 + hdr0[2]'(by omega) - 2#64) * 8#64).toNat / 8]'(by
            rw [hidxAI0]; omega) = aid
        generalize hbbDef : hdr0[((64#64 + hdr0[2]'(by omega) - 1#64) * 8#64).toNat / 8]'(by
            rw [hidxB0]; omega) = bbase
        generalize hblDef : hdr0[((128#64 + hdr0[2]'(by omega) - 1#64) * 8#64).toNat / 8]'(by
            rw [hidxBL0]; omega) = blen at hfitAB ⊢
        generalize hbiDef : hdr0[((192#64 + hdr0[2]'(by omega) - 1#64) * 8#64).toNat / 8]'(by
            rw [hidxBI0]; omega) = bid
        generalize httDef : hdr0[8 / 8]'(by omega) = ttop at htt0 hfitA hfitAB ⊢
        generalize hspV : hdr0[16 / 8]'(by omega) = sp
        have hspEq : sp = hdr0.getD 2 0#64 :=
          hspV.symm.trans (bv64_getElem_getD0 hdr0 (by omega) rfl)
        have hidxA : ((64#64 + sp - 2#64) * 8#64).toNat / 8 =
            64 + ((hdr0.getD 2 0#64).toNat - 2) := by
          rw [hspEq]; exact bv64_slot_idx 64 2 _ (by omega) hsp2 hspLe64
        have hidxAL : ((128#64 + sp - 2#64) * 8#64).toNat / 8 =
            128 + ((hdr0.getD 2 0#64).toNat - 2) := by
          rw [hspEq]; exact bv64_slot_idx 128 2 _ (by omega) hsp2 hspLe64
        have hidxAI : ((192#64 + sp - 2#64) * 8#64).toNat / 8 =
            192 + ((hdr0.getD 2 0#64).toNat - 2) := by
          rw [hspEq]; exact bv64_slot_idx 192 2 _ (by omega) hsp2 hspLe64
        have habEq : abase = hdr0.getD (64 + ((hdr0.getD 2 0#64).toNat - 2)) 0#64 :=
          habDef.symm.trans (bv64_getElem_getD0 hdr0 (by rw [hidxA0]; omega) hidxA0)
        have halEq : alen = hdr0.getD (128 + ((hdr0.getD 2 0#64).toNat - 2)) 0#64 :=
          halDef.symm.trans (bv64_getElem_getD0 hdr0 (by rw [hidxAL0]; omega) hidxAL0)
        have haiEq : aid = hdr0.getD (192 + ((hdr0.getD 2 0#64).toNat - 2)) 0#64 :=
          haiDef.symm.trans (bv64_getElem_getD0 hdr0 (by rw [hidxAI0]; omega) hidxAI0)
        have hbbEq : bbase = hdr0.getD (64 + ((hdr0.getD 2 0#64).toNat - 1)) 0#64 :=
          hbbDef.symm.trans (bv64_getElem_getD0 hdr0 (by rw [hidxB0]; omega) hidxB0)
        have hblEq : blen = hdr0.getD (128 + ((hdr0.getD 2 0#64).toNat - 1)) 0#64 :=
          hblDef.symm.trans (bv64_getElem_getD0 hdr0 (by rw [hidxBL0]; omega) hidxBL0)
        have hbiEq : bid = hdr0.getD (192 + ((hdr0.getD 2 0#64).toNat - 1)) 0#64 :=
          hbiDef.symm.trans (bv64_getElem_getD0 hdr0 (by rw [hidxBI0]; omega) hidxBI0)
        have httEq : ttop = hdr0.getD 1 0#64 :=
          httDef.symm.trans (bv64_getElem_getD0 hdr0 (by omega) rfl)
        have habBnd : abase.toNat + alen.toNat ≤ ttop.toNat := by
          rw [habEq, halEq, httEq]
          exact (hwf0.2.2.2.2.2.2.2.2.2.2.1 ((hdr0.getD 2 0#64).toNat - 2) (by omega)).1
        have hbbBnd : bbase.toNat + blen.toNat ≤ ttop.toNat := by
          rw [hbbEq, hblEq, httEq]
          exact (hwf0.2.2.2.2.2.2.2.2.2.2.1 ((hdr0.getD 2 0#64).toNat - 1) (by omega)).1
        have hwm0 := hreH hdr0 mem hh0L hsepH
        have hbctx : IntAddSubBodyCtx work unit neg_b abase alen aid bbase blen bid ttop sp
            hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0 R Q :=
          ⟨hpL, htm0L, htc0L, hbp0L, hu64, hu58, hwf0, hideal0, hsp2, hspLe64, hspEq,
           hidxA, hidxAL, hidxAI, habEq, halEq, haiEq, hbbEq, hblEq, hbiEq, httEq,
           hfitAB, habBnd, hbbBnd, hQ⟩
        -- Loop 1: copy `a` terms (`i < alen`) to `tmon/tcoef[ttop + i]`
        obtain ⟨_, _, _, _, Rtc0, hsepTC0, hreTC0⟩ := intWorkMem_split_tmc hwm0
        clear hwm0 hsepH habDef halDef haiDef hbbDef hblDef hbiDef httDef hspV hcSp hcFitA hc
          hspEq0 hspLe0 hidxA0 hidxAL0 hidxAI0 hidxB0 hidxBL0 hidxBI0 htt0 hfitA
          hpL hbp0L hwf0 hideal0 hreH hQ hsp2 hspLe64 hspEq hidxA hidxAL hidxAI
          habEq halEq haiEq hbbEq hblEq hbiEq httEq
        rw [intPtrTmon_eq_c0, intPtrTcoef_eq_c0] at hsepTC0
        refine wp_loop_inv (ts := [i64])
          (fun (i, ()) ml =>
            ∃ (tm1 tc1 : List (BitVec 64)),
              tm1.length = unit.toNat ∧ tc1.length = unit.toNat ∧
              (array64 (work + 16384#64 + 3#64 * unit * 8#64) tm1 ⋆
               array64 (work + 16384#64 + 3#64 * unit * 8#64 + unit * 8#64) tc1 ⋆ Rtc0) ml ∧
              i.toNat ≤ alen.toNat ∧
              tm1.take ttop.toNat = tm0.take ttop.toNat ∧
              tc1.take ttop.toNat = tc0.take ttop.toNat ∧
              (∀ u < i.toNat,
                tm1.getD (ttop.toNat + u) 0#64 = tm0.getD (abase.toNat + u) 0#64 ∧
                tc1.getD (ttop.toNat + u) 0#64 = tc0.getD (abase.toNat + u) 0#64))
          (fun (i, ()) _ => alen.toNat - i.toNat)
          (fun _ _ => ?_) (fun _ (i, ()) ml hinv1 ih1 => ?_)
        · sym =>
            fsteps_nogrp
            tactic =>
              exact ⟨tm0, tc0, htm0L, htc0L, hsepTC0, Nat.zero_le _, rfl, rfl,
                fun u hu => by rw [show (0 : BitVec 64).toNat = 0 from rfl] at hu; omega⟩
        · rcases hinv1 with ⟨tm1, tc1, htm1L, htc1L, hsep1, hile, htm1P, htc1P, hcopyA⟩
          sym =>
            fsteps_nogrp
            · -- `i < alen`
              tactic =>
                have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
                omega
            · tactic =>
                rename_i _ tm1' htm1' _ _ m2 tc1' htc1' _ hm2
                have hilt : i.toNat < alen.toNat := hc
                have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
                have habi : ((abase + i) * 8#64).toNat / 8 = abase.toNat + i.toNat := by
                  rw [bv64_mul8_div8 (abase + i) (by rw [bv64_add_toNat _ _ (by omega)]; omega),
                    bv64_add_toNat _ _ (by omega)]
                have hti : ((ttop + i) * 8#64).toNat / 8 = ttop.toNat + i.toNat := by
                  rw [bv64_mul8_div8 (ttop + i) (by rw [bv64_add_toNat _ _ (by omega)]; omega),
                    bv64_add_toNat _ _ (by omega)]
                have hmSrc : tm1[((abase + i) * 8#64).toNat / 8]'(by rw [habi]; omega) =
                    tm0.getD (abase.toNat + i.toNat) 0#64 := by
                  rw [bv64_getElem_getD0 tm1 (by rw [habi]; omega) habi]
                  exact list_getD_prefix 0#64 htm1P (by omega) (by omega) (by omega)
                have hcSrc : tc1[((abase + i) * 8#64).toNat / 8]'(by rw [habi]; omega) =
                    tc0.getD (abase.toNat + i.toNat) 0#64 := by
                  rw [bv64_getElem_getD0 tc1 (by rw [habi]; omega) habi]
                  exact list_getD_prefix 0#64 htc1P (by omega) (by omega) (by omega)
                have htm1'Eq : tm1' = tm1.set (ttop.toNat + i.toNat) (tm0.getD (abase.toNat +
                    i.toNat) 0#64) := by
                  rw [htm1', hti, hmSrc]
                have htc1'Eq : tc1' = tc1.set (ttop.toNat + i.toNat) (tc0.getD (abase.toNat +
                    i.toNat) 0#64) := by
                  rw [htc1', hti, hcSrc]
                refine ⟨tm1', tc1', by rw [htm1'Eq]; simp [htm1L], by rw [htc1'Eq]; simp [htc1L],
                  by framecalc using hm2, by rw [hi1]; omega,
                  by rw [htm1'Eq, bv64_take_set_ge _ _ _ _ (by omega)]; exact htm1P,
                  by rw [htc1'Eq, bv64_take_set_ge _ _ _ _ (by omega)]; exact htc1P,
                  fun u hu => ?_⟩
                rw [hi1] at hu
                by_cases hui : u = i.toNat
                · subst hui
                  rw [htm1'Eq, htc1'Eq, bv64_getD_set_self _ _ _ (by omega),
                    bv64_getD_set_self _ _ _ (by omega)]
                  exact ⟨rfl, rfl⟩
                · rw [htm1'Eq, htc1'Eq, bv64_getD_set_ne _ _ _ _ (by omega),
                    bv64_getD_set_ne _ _ _ _ (by omega)]
                  exact hcopyA u (by omega)
            · -- `i ≥ alen`: start Loop 2 (`j < blen`)
              tactic =>
                have hiEq : i.toNat = alen.toNat := by omega
                rw [hiEq] at hcopyA
                rw [← intPtrTcoef_eq_c0, ← intPtrTmon_eq_c0] at hsep1
                have hwm1 := hreTC0 tm1 tc1 ml htm1L htc1L hsep1
                have hpsA := addsub_polySlice_copy_eq htm1L htc1L htm0L htc0L
                  (by omega) habBnd hcopyA
                clear hsep1 hsepTC0 hreTC0 ih1
                refine wp_loop_inv (ts := [i64])
                  (fun (j, ()) ml2 =>
                    IntAddSubLoop2Inv work unit neg_b abase alen bbase blen ttop
                      hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 tm1 tc1 R j ml2)
                  (fun (j, ()) _ => blen.toNat - j.toNat)
                  (fun _ _ => ?_) (fun _ (j, ()) ml2 hinv2 ih2 => ?_)
                · sym =>
                    fsteps_nogrp
                    tactic =>
                      exact addsub_loop2_init rfl hbctx hwm1
                · rcases hinv2 with ⟨hdrL, tm2, tc2, bnPoolL, bnOutL, hwmL, hhdrOth, hb1, hb2,
                    hbPref, htm2P, htc2P, hjle, hv2, hden2⟩
                  have hbpLL : bnPoolL.length = 4 * unit.toNat :=
                    (intWorkMem_to_sep hwmL).2.2.2.2.2.2.2.2.1
                  obtain ⟨htm2L, htc2L, _, _, Rtc2, hsepTC2, hreTC2⟩ := intWorkMem_split_tmc hwmL
                  have hl2ctx : IntAddSubLoop2Ctx work unit neg_b abase alen bbase blen ttop j
                      hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0
                      tm1 tc1 hdrL tm2 tc2 bnPoolL bnOutL R Rtc2 :=
                    ⟨htm1L, htc1L, htm1P, htc1P, hcopyA, hpsA, hbpLL, hhdrOth, hb1, hb2,
                     hbPref, htm2P, htc2P, hv2, hden2, hreTC2⟩
                  clear hwmL hwm1 htm1L htc1L htm1P htc1P hcopyA hpsA hbpLL hhdrOth hb1 hb2
                    hbPref htm2P htc2P hv2 hden2 hreTC2 hile hiEq
                  sym =>
                    fsteps_nogrp
                    · -- `j < blen`
                      ftactic =>
                        have hjlt : j.toNat < blen.toNat := hc
                        have hbbj : ((bbase + j) * 8#64).toNat / 8 = bbase.toNat + j.toNat := by
                          rw [bv64_mul8_div8 (bbase + j) (by
                              rw [bv64_add_toNat _ _ (by omega)];
                              omega),
                            bv64_add_toNat _ _ (by omega)]
                        have htaj : ((ttop + alen + j) * 8#64).toNat / 8 =
                            ttop.toNat + alen.toNat + j.toNat := by
                          have h1 : (ttop + alen).toNat = ttop.toNat + alen.toNat :=
                              bv64_add_toNat _ _ (by omega)
                          rw [bv64_mul8_div8 (ttop + alen + j) (by
                              rw [bv64_add_toNat _ _
                              (by omega), h1]; omega),
                            bv64_add_toNat _ _ (by omega), h1]
                        have hbbjLtM : ((bbase + j) * 8#64).toNat / 8 < tm2.length := by
                            rw [hbbj];
                            omega
                        have hbbjLtC : ((bbase + j) * 8#64).toNat / 8 < tc2.length := by
                            rw [hbbj];
                            omega
                        have htajLtM : ((ttop + alen + j) * 8#64).toNat / 8 < tm2.length :=
                            by rw [htaj]; omega
                        have htajLtC : ((ttop + alen + j) * 8#64).toNat / 8 < tc2.length :=
                            by rw [htaj]; omega
                        change (array64 (intPtrTmon work unit) tm2 ⋆
                            array64 (intPtrTcoef work unit) tc2 ⋆ Rtc2) ml2 at hsepTC2
                        rw [intPtrTmon_eq_c0, intPtrTcoef_eq_c0] at hsepTC2
                      fsteps_nogrp
                      · -- `neg_b != 0`: call `crp_int_neg`, store `tcoef[ttop + alen + j] = nc`
                        ftactic =>
                          rename_i mS1 tm2' htm2' _ hmS1
                          have hnegNe : neg_b ≠ 0#64 := hc
                          obtain ⟨hmSrc, hcSrc, hcvJ, hvalJ⟩ :=
                            addsub_b_term_src htm0L htc0L htm2L htc2L hjlt hbctx hl2ctx
                          have htm2'Eq : tm2' = tm2.set (ttop.toNat + alen.toNat + j.toNat)
                              (tm0.getD (bbase.toNat + j.toNat) 0#64) := by
                            rw [htm2', htaj, ← hmSrc]
                            congr 1; exact bv64_getElem_getD0 tm2 hbbjLtM hbbj
                          have htm2'L : tm2'.length = unit.toNat := by rw [htm2'Eq]; simp [htm2L]
                          rw [← intPtrTcoef_eq_c0, ← intPtrTmon_eq_c0] at hmS1
                          have hwmCall := hl2ctx.hreTC2 tm2' tc2 mS1 htm2'L htc2L
                              (by framecalc using hmS1)
                          have hcLoadEq : tc2[((bbase + j) * 8#64).toNat / 8]'hbbjLtC =
                              tc2.getD (bbase.toNat + j.toNat) 0#64 :=
                            bv64_getElem_getD0 tc2 hbbjLtC hbbj
                          have hcvCall : CoefValid bnPoolL (hdrL.getD 7 0#64).toNat
                              (tc2[((bbase + j) * 8#64).toNat / 8]'hbbjLtC) := by
                            rw [hcLoadEq]; exact hcvJ
                          have hbL1 : 1 ≤ (hdrL.getD 7 0#64).toNat := by
                            have := hbctx.hwf0.2.2.2.1; have := hl2ctx.hb1; omega
                          have hbL2 : (hdrL.getD 7 0#64).toNat ≤ 4 * unit.toNat := hl2ctx.hb2
                          clear hsepTC2 hmS1 hmSrc hcSrc
                        fcall hIntNeg using hwmCall
                        rename_i nc hdr1 bnPool1 bnOut1 m1 hhdr1Oth hb1_1 hb1_2 hb1Pref hnegP
                        fsteps_nogrp
                        · tactic =>
                            exact hbctx.hQ 0#64 hdr1 tm2' tc2 tmpM0 tmpC0 ix0 ix20 bnPool1 bnA0 bnB0
                                bnOut1
                              m1 hm (fun h => absurd rfl h)
                        · ftactic =>
                            obtain ⟨hncV, hncVal⟩ := hnegP hc
                            obtain ⟨_, _, _, _, Rtc3, hsepTC3, hreTC3⟩ := intWorkMem_split_tmc hm
                            have hbp1L : bnPool1.length = 4 * unit.toNat :=
                              (intWorkMem_to_sep hm).2.2.2.2.2.2.2.2.1
                            clear hm hwmCall
                            rw [intPtrTmon_eq_c0, intPtrTcoef_eq_c0] at hsepTC3
                          fsteps_nogrp
                          · tactic =>
                              have hj1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
                              omega
                          · tactic =>
                              rename_i m2 tc2' htc2' _ hm2
                              have hj1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
                              have htc2'Eq : tc2' = tc2.set (ttop.toNat + alen.toNat +
                                  j.toNat) nc := by
                                rw [htc2', htaj]
                              rw [← intPtrTcoef_eq_c0, ← intPtrTmon_eq_c0] at hm2
                              have hwm2 := hreTC3 tm2' tc2' m2 htm2'L (by
                                  rw [htc2'Eq];
                                  simp [htc2L])
                                (by framecalc using hm2)
                              exact addsub_loop2_step_neg htm0L htc0L htm2L htc2L hbp1L hjlt hj1
                                hnegNe hbctx hl2ctx hhdr1Oth hb1_1 hb1_2 hb1Pref hncV
                                (by rw [hncVal, hcLoadEq, hvalJ]) htm2'Eq htc2'Eq hwm2
                      · -- `neg_b == 0`: copy `tcoef[bbase + j]` directly
                        tactic =>
                          have hj1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
                          omega
                      · tactic =>
                          rename_i _ tm2' htm2' _ _ m2 tc2' htc2' _ hm2
                          have hneg0 : neg_b = 0#64 := hc
                          have hj1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
                          obtain ⟨hmSrc, hcSrc, hcvJ, hvalJ⟩ :=
                            addsub_b_term_src htm0L htc0L htm2L htc2L hjlt hbctx hl2ctx
                          have htm2'Eq : tm2' = tm2.set (ttop.toNat + alen.toNat + j.toNat)
                              (tm0.getD (bbase.toNat + j.toNat) 0#64) := by
                            rw [htm2', htaj, ← hmSrc]
                            congr 1; exact bv64_getElem_getD0 tm2 hbbjLtM hbbj
                          have htc2'Eq : tc2' = tc2.set (ttop.toNat + alen.toNat + j.toNat)
                              (tc0.getD (bbase.toNat + j.toNat) 0#64) := by
                            rw [htc2', htaj, ← hcSrc]
                            congr 1; exact bv64_getElem_getD0 tc2 hbbjLtC hbbj
                          rw [← intPtrTcoef_eq_c0, ← intPtrTmon_eq_c0] at hm2
                          have hwm2 := hl2ctx.hreTC2 tm2' tc2' m2 (by rw [htm2'Eq]; simp [htm2L])
                            (by rw [htc2'Eq]; simp [htc2L]) (by framecalc using hm2)
                          exact addsub_loop2_step_pos htm0L htc0L htm2L htc2L hjlt hj1 hneg0
                            hbctx hl2ctx hcSrc hcvJ hvalJ htm2'Eq htc2'Eq hwm2
                    · -- `j ≥ blen`: call `crp_int_combine(work, unit, ttop, alen + blen)`
                      ftactic =>
                        have hjEq : j.toNat = blen.toNat := by omega
                        have hwmL := hl2ctx.hreTC2 tm2 tc2 ml2 htm2L htc2L hsepTC2
                        have habSum : (alen + blen).toNat = alen.toNat + blen.toNat :=
                          bv64_add_toNat _ _ (by omega)
                        have hmtopLe : (hdr0.getD 0 0#64).toNat ≤ pool.length := by
                          have := hbctx.hwf0.2.1; rw [hbctx.hpL]; exact this
                        have hbL1 : 1 ≤ (hdrL.getD 7 0#64).toNat := by
                          have := hbctx.hwf0.2.2.2.1; have := hl2ctx.hb1; omega
                        have hbL2 : (hdrL.getD 7 0#64).toNat ≤ 4 * unit.toNat := hl2ctx.hb2
                        have hcombValid :=
                          addsub_combine_valid htm2L htc2L hjEq habSum hbctx hl2ctx
                        clear ih2 hsepTC2
                      fcall hCombine using hwmL
                      rename_i kp1 hdrC tmon' tcoef' tmpM' tmpC' ix' ix2' bnPoolC bnAC bnBC bnOutC
                          mC
                        hhdrCOth hbC1 hbC2 hbCPref htmCPref htcCPref hcombP
                      fsteps_nogrp
                      · tactic =>
                          exact hbctx.hQ 0#64 hdrC tmon' tcoef' tmpM' tmpC' ix' ix2' bnPoolC bnAC
                              bnBC bnOutC
                            mC hm (fun h => absurd rfl h)
                      · ftactic =>
                          obtain ⟨hkp1Ge1, hkLe, hvOut, hcombDen⟩ := hcombP hc
                          obtain ⟨hhCL, _, htm'L, htc'L, hbpCL, _, _, RhdrC, hsepHC, hreHC⟩ :=
                            intWorkMem_split_hdr hm
                          have hidxALt : ((64#64 + sp - 2#64) * 8#64).toNat / 8 < hdrC.length := by
                            rw [hbctx.hidxA]; have := hbctx.hspLe64; omega
                          have hidxALLt : ((128#64 + sp - 2#64) * 8#64).toNat / 8 < hdrC.length :=
                              by
                            rw [hbctx.hidxAL]; have := hbctx.hspLe64; omega
                          have hidxAILt : ((192#64 + sp - 2#64) * 8#64).toNat / 8 < hdrC.length :=
                              by
                            rw [hbctx.hidxAI]; have := hbctx.hspLe64; omega
                          clear hm hwmL
                        fsteps_nogrp
                        tactic =>
                          rename_i _ h1 hh1 _ _ _ h2 hh2 _ _ _ h3 hh3 _ _ _ h4 hh4 _ _ mF h5 hh5 _
                              hmF
                          have hh5L : h5.length = 2048 := by
                            rw [hh5, hh4, hh3, hh2, hh1]; simp [hhCL]
                          have hwmF := hreHC h5 mF hh5L hmF
                          have hkEq : (kp1 - 1#64).toNat = kp1.toNat - 1 :=
                            BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                                rw [show
                                (1#64 : BitVec 64).toNat = 1 from rfl]; omega))
                          have h5Eq : h5 = ((((hdrC.set 1 (ttop + (kp1 - 1#64))).set 2
                              (sp - 1#64)).set
                              (64 + ((hdr0.getD 2 0#64).toNat - 2)) ttop).set
                              (128 + ((hdr0.getD 2 0#64).toNat - 2)) (kp1 - 1#64)).set
                              (192 + ((hdr0.getD 2 0#64).toNat - 2)) (aid &&& bid) := by
                            rw [hh5, hh4, hh3, hh2, hh1, hbctx.hidxAI, hbctx.hidxAL, hbctx.hidxA]
                          exact addsub_finish_q hhCL htm0L htc0L htm2L htc2L htm'L htc'L hbpCL
                            hu58 hfitAB hmtopLe hjEq habSum hkEq hkLe hbctx hl2ctx
                            hhdrCOth hbC1 hbC2 hbCPref htmCPref htcCPref hvOut hcombDen h5Eq hwmF

end LeanQbe.T.Examples.GrindCheckers.CommRing
