/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntCombineProofs
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `GrindCheckers.CommRing.IntOpsProofs`: Profile B Neg / AddSub WP Proofs

Proves (`<= std3`, `0` sorry):
* `crp_int_op_neg_wp`, `crp_int_op_addsub_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC

/-! ## 3. `crp_int_op_neg_wp` & `crp_int_op_addsub_wp` -/

private theorem int_idx_lt {x n u len i : Nat}
    (hx : x + n ≤ u) (hi : i < n) (hl : len = u) : x + i < len :=
  hl ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi x) hx

private theorem int_add2_idx_lt {x y n u len i : Nat}
    (hx : x + y + n ≤ u) (hi : i < n) (hl : len = u) : x + y + i < len :=
  hl ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi (x + y)) hx

private theorem int_le_of_add_le {a b u : Nat} (h : a + b ≤ u) : a ≤ u :=
  Nat.le_trans (Nat.le_add_right a b) h

private theorem int_eq_len_le {a b u : Nat} (h : a ≤ u) (he : b = u) : a ≤ b := he ▸ h

private theorem ops_sep_assoc_l3 {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ R)) m) : (A ⋆ B ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem int_lt_pow58 {u k : Nat}
    (hu : 2048 + 16 * u < 2 ^ 58) (hk : k ≤ u) : k < 2 ^ 59 := by
  omega

private theorem int_lt_2p64 {u k : Nat}
    (hu : 2048 + 16 * u < 2 ^ 58) (hk : k ≤ u) : k < 2 ^ 64 :=
  Nat.lt_trans (int_lt_pow58 hu hk) (by decide)

private theorem int_eq_of_lt_succ_not_lt {u i : Nat}
    (hu : u < i + 1) (hn : ¬u < i) : u = i :=
  Nat.le_antisymm (Nat.lt_succ_iff.mp hu) (Nat.not_lt.mp hn)

private theorem int_len_set {l : List (BitVec 64)} {i n : Nat} {v : BitVec 64}
    (h : l.length = n) : (l.set i v).length = n := by
  rw [List.length_set, h]

private theorem int_hdr_neg_slots {sp : Nat} (h1 : 1 ≤ sp) (h64 : sp ≤ 64) :
    sp + 63 = 64 + (sp - 1) ∧ sp + 127 = 128 + (sp - 1) := by
  omega

private theorem int_hdr_addsub_slots {sp : Nat} (h2 : 2 ≤ sp) (h64 : sp ≤ 64) :
    sp + 62 = 64 + (sp - 2) ∧ sp + 126 = 128 + (sp - 2) ∧ sp + 190 = 192 + (sp - 2) ∧
    sp + 63 = 64 + (sp - 1) ∧ sp + 127 = 128 + (sp - 1) ∧ sp + 191 = 192 + (sp - 1) := by
  omega

private theorem int_fit_sub_le {unit ttop len : BitVec 64}
    (htt : ttop.toNat ≤ unit.toNat) (hc : ¬(unit - ttop).toNat < len.toNat) :
    ttop.toNat + len.toNat ≤ unit.toNat := by
  rw [BitVec.toNat_sub_of_le htt] at hc; omega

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
  have hsp1m : sp.toNat - 1 < 64 := Nat.lt_of_lt_of_le (Nat.sub_lt hsp1 Nat.zero_lt_one) hspLe64
  have hsp1_s : (sp.toNat - 1) + 1 = sp.toNat := Nat.sub_add_cancel hsp1
  obtain ⟨⟨hg0, hg3, hg4, hgHyp, hgStp⟩, h3_7, h3_1raw, hg2, h3_64, h3_128, hg192, hgStk⟩ :=
    hdr_set3_neg_slots (hdr := hdr0) (hdrL := hdrL) (sp1 := sp.toNat - 1)
      (v1 := ttop + alen) (v2 := ttop) (v3 := alen) hhLL hsp1m hhdrOth
  have h3_1 : (h3.getD 1 0#64).toNat = ttop.toNat + alen.toNat := by
    rw [h3_1raw, bv64_add_toNat _ _ (int_lt_2p64 hu58 hfitT)]
  have hwfF : IntStateWf unit h3 pool tmL tcL bnPoolL := by
    rcases hwf0 with ⟨hm1, hmle, hp0, hbp1, _, _, hsp, hnh, hns, hmV, hstk, hhyp, hstp⟩
    refine ⟨by rw [hg0]; exact hm1, by rw [hg0]; exact hmle, hp0,
      by rw [h3_7]; exact Nat.le_trans hbp1 hb1, by rw [h3_7]; exact hb2, by rw [h3_1]; exact hfitT,
      by rw [hg2]; exact hsp, by rw [hg3]; exact hnh, by rw [hg4]; exact hns,
      fun k hk => ?_, fun s hs => ?_, fun h hh => ?_, fun t ht => ?_⟩
    · rw [h3_1] at hk; rw [hg0, h3_7]
      have htt_u := int_le_of_add_le hfitT
      by_cases hkt : k < ttop.toNat
      · rw [list_getD_prefix 0#64 htmPref hkt
            (int_eq_len_le htt_u htm0L) (int_eq_len_le htt_u htmLL),
          list_getD_prefix 0#64 htcPref hkt
            (int_eq_len_le htt_u htc0L) (int_eq_len_le htt_u htcLL)]
        have h := hmV k (by rw [← httEq]; exact hkt)
        exact ⟨h.1, (coefValid_prefix hbPref hb1 (int_eq_len_le hb2 hbpLL) h.2).1⟩
      · have hkt_ge : ttop.toNat ≤ k := Nat.not_lt.mp hkt
        have h := hvLoop (k - ttop.toNat) (Nat.sub_lt_left_of_lt_add hkt_ge hk)
        rwa [Nat.add_sub_of_le hkt_ge] at h
    · rw [hg2] at hs; rw [h3_1]
      by_cases hst : s < sp.toNat - 1
      · obtain ⟨a, b, c⟩ := hgStk s hst; rw [a, b, c]
        have h := hstk s hs
        exact ⟨Nat.le_trans (by rw [httEq]; exact h.1) (Nat.le_add_right _ _), h.2⟩
      · have hse : s = sp.toNat - 1 :=
          int_eq_of_lt_succ_not_lt (by rwa [hsp1_s]) hst
        subst hse; rw [h3_64, h3_128, hg192 _ hsp1m]
        exact ⟨Nat.le_refl _, (hstk (sp.toNat - 1) (Nat.sub_lt hsp1 Nat.zero_lt_one)).2⟩
    · rw [hg3] at hh; obtain ⟨a, b⟩ := hgHyp h; rw [h3_1, a, b]
      have h := hhyp h hh; rw [← httEq] at h; exact Nat.le_trans h (Nat.le_add_right _ _)
    · rw [hg4] at ht; obtain ⟨a, b⟩ := hgStp t; rw [h3_1, a, b]
      have h := hstp t ht; rw [← httEq] at h; exact Nat.le_trans h (Nat.le_add_right _ _)
  have hextF : IntExtends hdr0 pool tm0 tc0 bnPool0 h3 pool tmL tcL bnPoolL :=
    ⟨by rw [hg0]; exact Nat.le_refl _, by rw [h3_1, httEq]; exact Nat.le_add_right _ _,
      by rw [h3_7]; exact hb1, rfl,
      by rw [← httEq]; exact htmPref, by rw [← httEq]; exact htcPref, hbPref,
      hg3, by rw [hg4]; exact Nat.le_refl _, fun h _ => hgHyp h, fun t _ => hgStp t⟩
  have hidealF : IntIdealSound h3 pool tmL tcL bnPoolL := by
    intro α _ ctx hhypsF
    have hhyps0 : ∀ h < (hdr0.getD 3 0#64).toNat,
        intHypDen ctx hdr0 pool tm0 tc0 bnPool0 h = 0 := fun h hh => by
      rw [← intExtends_hypDen hwf0 hpL hpL htm0L htmLL htc0L htcLL hbp0L hbpLL hextF hwfF hh ctx]
      exact hhypsF h (by rw [hg3]; exact hh)
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hg2] at hs; rw [hg192 s (Nat.lt_of_lt_of_le hs hspLe64)] at hid
      by_cases hst : s < sp.toNat - 1
      · obtain ⟨a, b, _⟩ := hgStk s hst
        rw [intExtends_stkDen hwf0 hpL hpL htm0L htmLL htc0L htcLL hbp0L hbpLL hextF hwfF hs
          a b ctx]
        exact (hideal0 ctx hhyps0).1 s hs hid
      · have hse : s = sp.toNat - 1 :=
          int_eq_of_lt_succ_not_lt (by rwa [hsp1_s]) hst
        subst hse
        have hz0 := (hideal0 ctx hhyps0).1 (sp.toNat - 1) (Nat.sub_lt hsp1 Nat.zero_lt_one) hid
        unfold intStkDen; rw [h3_64, h3_128, hdenLoop ctx, habEq, halEq]
        change - intStkDen ctx hdr0 pool tm0 tc0 bnPool0 (sp.toNat - 1) = 0
        rw [hz0, AddCommGroup.neg_zero]
    · rw [hg4] at ht
      rw [intExtends_stepDen hwf0 hpL hpL htm0L htmLL htc0L htcLL hbp0L hbpLL hextF hwfF ht ctx]
      exact (hideal0 ctx hhyps0).2 t ht
  exact ⟨hwfF, hidealF, hextF, hg2, hg4, hgStk,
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

private theorem int_neg_loop_pre
    {work unit abase alen ttop sp i : BitVec 64}
    {hdr0 pool tm0 tc0 tmpM tmpC ix ix2 bnPool0 bnA bnB bnOut0
      hdrL tmL tcL bnPoolL bnOutL : List (BitVec 64)}
    {R Rtc : Mem 64 → Prop} {Q : Tup Val [i64] → Mem 64 → Prop}
    (htmLL : tmL.length = unit.toNat) (htcLL : tcL.length = unit.toNat)
    (habi_bnd : abase.toNat + i.toNat < ttop.toNat)
    (hlctx : IntNegLoopCtx work unit abase alen ttop sp i
      hdr0 pool tm0 tc0 tmpM tmpC ix ix2 bnPool0 bnA bnB bnOut0
      hdrL tmL tcL bnPoolL bnOutL R Rtc Q) :
    let habiLtC : abase.toNat + i.toNat < tcL.length :=
      int_eq_len_le (Nat.lt_of_lt_of_le habi_bnd (int_le_of_add_le hlctx.hfitT)) htcLL
    let habiLtM : abase.toNat + i.toNat < tmL.length :=
      int_eq_len_le (Nat.lt_of_lt_of_le habi_bnd (int_le_of_add_le hlctx.hfitT)) htmLL
    tcL.getD (abase.toNat + i.toNat) 0#64 = tc0.getD (abase.toNat + i.toNat) 0#64 ∧
    tmL.getD (abase.toNat + i.toNat) 0#64 = tm0.getD (abase.toNat + i.toNat) 0#64 ∧
    CoefValid bnPoolL (hdrL.getD 7 0#64).toNat (tcL.getD (abase.toNat + i.toNat) 0#64) ∧
    coefVal bnPoolL (tcL.getD (abase.toNat + i.toNat) 0#64) =
      coefVal bnPool0 (tc0.getD (abase.toNat + i.toNat) 0#64) ∧
    CoefValid bnPoolL (hdrL.getD 7 0#64).toNat (tcL[abase.toNat + i.toNat]'habiLtC) ∧
    1 ≤ (hdrL.getD 7 0#64).toNat ∧ (hdrL.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
    habiLtM = habiLtM := by
  have htt_u := int_le_of_add_le hlctx.hfitT
  have hcEq : tcL.getD (abase.toNat + i.toNat) 0#64 = tc0.getD (abase.toNat + i.toNat) 0#64 :=
    list_getD_prefix 0#64 hlctx.htcPref habi_bnd
      (int_eq_len_le htt_u hlctx.htc0L) (int_eq_len_le htt_u htcLL)
  have hmEq : tmL.getD (abase.toNat + i.toNat) 0#64 = tm0.getD (abase.toNat + i.toNat) 0#64 :=
    list_getD_prefix 0#64 hlctx.htmPref habi_bnd
      (int_eq_len_le htt_u hlctx.htm0L) (int_eq_len_le htt_u htmLL)
  have hcv := coefValid_prefix hlctx.hbPref hlctx.hb1 (int_eq_len_le hlctx.hb2 hlctx.hbpLL)
    (hlctx.hwf0.2.2.2.2.2.2.2.2.2.1 (abase.toNat + i.toNat)
      (by rw [← hlctx.httEq]; exact habi_bnd)).2
  have hcvI : CoefValid bnPoolL (hdrL.getD 7 0#64).toNat
      (tcL.getD (abase.toNat + i.toNat) 0#64) := by
    rw [hcEq]; exact hcv.1
  have hvalI : coefVal bnPoolL (tcL.getD (abase.toNat + i.toNat) 0#64) =
      coefVal bnPool0 (tc0.getD (abase.toNat + i.toNat) 0#64) := by
    rw [hcEq]; exact hcv.2
  refine ⟨hcEq, hmEq, hcvI, hvalI, ?_, Nat.le_trans hlctx.hwf0.2.2.2.1 hlctx.hb1, hlctx.hb2, rfl⟩
  rw [bv64_getElem_getD0 tcL _ rfl]; exact hcvI

private theorem int_neg_loop_step_pure
    {work unit abase alen ttop sp i nc : BitVec 64}
    {hdr0 pool tm0 tc0 tmpM tmpC ix ix2 bnPool0 bnA bnB bnOut0
      hdrL tmL tcL bnPoolL bnOutL hdr1 tm1 tc1 bnPool1 bnOut1 : List (BitVec 64)}
    {R Rtc Rtc1 : Mem 64 → Prop} {Q : Tup Val [i64] → Mem 64 → Prop} {m2 : Mem 64}
    (htmLL : tmL.length = unit.toNat) (htcLL : tcL.length = unit.toNat)
    (hbp1L : bnPool1.length = 4 * unit.toNat)
    (hu58 : 2048 + 16 * unit.toNat < 2 ^ 58)
    (hilt : i.toNat < alen.toNat)
    (habi_bnd : abase.toNat + i.toNat < ttop.toNat)
    (hlctx : IntNegLoopCtx work unit abase alen ttop sp i
      hdr0 pool tm0 tc0 tmpM tmpC ix ix2 bnPool0 bnA bnB bnOut0
      hdrL tmL tcL bnPoolL bnOutL R Rtc Q)
    (hreTC1 : ∀ tm' tc' m', tm'.length = unit.toNat → tc'.length = unit.toNat →
      (array64 (intPtrTmon work unit) tm' ⋆ array64 (intPtrTcoef work unit) tc' ⋆ Rtc1) m' →
      (IntWorkMem work unit.toNat hdr1 pool tm' tc' tmpM tmpC ix ix2 bnPool1 bnA bnB bnOut1 ⋆
        R) m')
    (hmEq : tmL.getD (abase.toNat + i.toNat) 0#64 = tm0.getD (abase.toNat + i.toNat) 0#64)
    (hvalI : coefVal bnPoolL (tcL.getD (abase.toNat + i.toNat) 0#64) =
      coefVal bnPool0 (tc0.getD (abase.toNat + i.toNat) 0#64))
    (hhdr1Oth : ∀ u, u ≠ 7 → hdr1.getD u 0#64 = hdrL.getD u 0#64)
    (hb1_1 : (hdrL.getD 7 0#64).toNat ≤ (hdr1.getD 7 0#64).toNat)
    (hb1_2 : (hdr1.getD 7 0#64).toNat ≤ 4 * unit.toNat)
    (hb1Pref : bnPool1.take (hdrL.getD 7 0#64).toNat = bnPoolL.take (hdrL.getD 7 0#64).toNat)
    (hncV : CoefValid bnPool1 (hdr1.getD 7 0#64).toNat nc)
    {hvc : abase.toNat + i.toNat < tcL.length}
    (hncVal : coefVal bnPool1 nc = - coefVal bnPoolL (tcL[abase.toNat + i.toNat]'hvc))
    {hvm : abase.toNat + i.toNat < tmL.length}
    (htm1 : tm1 = tmL.set (ttop.toNat + i.toNat) (tmL[abase.toNat + i.toNat]'hvm))
    (htc1 : tc1 = tcL.set (ttop.toNat + i.toNat) nc)
    (hm2 : (array64 (intPtrTmon work unit) tm1 ⋆ array64 (intPtrTcoef work unit) tc1 ⋆ Rtc1) m2) :
    ∃ (hdrL tmL tcL bnPoolL bnOutL : List (BitVec 64)),
      (IntWorkMem work unit.toNat hdrL pool tmL tcL tmpM tmpC ix ix2
        bnPoolL bnA bnB bnOutL ⋆ R) m2 ∧
      (∀ u, u ≠ 7 → hdrL.getD u 0#64 = hdr0.getD u 0#64) ∧
      (hdr0.getD 7 0#64).toNat ≤ (hdrL.getD 7 0#64).toNat ∧
      (hdrL.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
      bnPoolL.take (hdr0.getD 7 0#64).toNat = bnPool0.take (hdr0.getD 7 0#64).toNat ∧
      tmL.take ttop.toNat = tm0.take ttop.toNat ∧
      tcL.take ttop.toNat = tc0.take ttop.toNat ∧
      (i + 1).toNat ≤ alen.toNat ∧
      (∀ u < (i + 1).toNat, MonValid pool (hdr0.getD 0 0#64).toNat (tmL.getD (ttop.toNat +
          u) 0#64).toNat ∧
        CoefValid bnPoolL (hdrL.getD 7 0#64).toNat (tcL.getD (ttop.toNat + u) 0#64)) ∧
      (∀ {α : Type} [CommRing α] (ctx : Context α),
        polyDenB ctx pool bnPoolL (polySlice tmL tcL ttop.toNat (i + 1).toNat) =
          - polyDenB ctx pool bnPool0 (polySlice tm0 tc0 abase.toNat (i + 1).toNat)) := by
  have hti1 : (i + 1).toNat = i.toNat + 1 :=
    bv64_add1_toNat i (int_lt_2p64 hu58 (Nat.le_trans (Nat.le_trans (Nat.succ_le_of_lt hilt)
      (Nat.le_add_left _ _)) hlctx.hfitT))
  have htm1Eq : tm1 = tmL.set (ttop.toNat + i.toNat) (tm0.getD (abase.toNat + i.toNat) 0#64) := by
    rw [htm1, ← hmEq]; congr 1; exact bv64_getElem_getD0 tmL hvm rfl
  have hwm2 := hreTC1 tm1 tc1 m2 (htm1Eq ▸ int_len_set htmLL) (htc1 ▸ int_len_set htcLL) hm2
  have htake0 := take_prefix_trans hlctx.hb1 hlctx.hbPref hb1Pref
  have htti_tm : ttop.toNat + i.toNat < tmL.length := int_idx_lt hlctx.hfitT hilt htmLL
  have htti_tc : ttop.toNat + i.toNat < tcL.length := int_idx_lt hlctx.hfitT hilt htcLL
  have htt_tm0 : ttop.toNat ≤ tm0.length := int_eq_len_le (int_le_of_add_le hlctx.hfitT) hlctx.htm0L
  have htt_tc0 : ttop.toNat ≤ tc0.length := int_eq_len_le (int_le_of_add_le hlctx.hfitT) hlctx.htc0L
  have hab_u : abase.toNat + alen.toNat ≤ unit.toNat :=
    Nat.le_trans hlctx.habBnd (int_le_of_add_le hlctx.hfitT)
  have habi_tm0 : abase.toNat + i.toNat < tm0.length := int_idx_lt hab_u hilt hlctx.htm0L
  have habi_tc0 : abase.toNat + i.toNat < tc0.length := int_idx_lt hab_u hilt hlctx.htc0L
  have hbp1_bnd : (hdr1.getD 7 0#64).toNat ≤ bnPool1.length := int_eq_len_le hb1_2 hbp1L
  refine ⟨hdr1, tm1, tc1, bnPool1, bnOut1, hwm2,
    fun u hu => (hhdr1Oth u hu).trans (hlctx.hhdrOth u hu),
    Nat.le_trans hlctx.hb1 hb1_1, hb1_2, htake0,
    by rw [htm1Eq, bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact hlctx.htmPref,
    by rw [htc1, bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact hlctx.htcPref,
    hti1 ▸ Nat.succ_le_of_lt hilt, fun u hu => ?_, fun ctx => ?_⟩
  · rw [hti1] at hu
    by_cases hui : u < i.toNat
    · rw [htm1Eq, htc1,
        bv64_getD_set_ne _ _ _ _ (fun h => Nat.ne_of_lt (Nat.add_lt_add_left hui _) h.symm),
        bv64_getD_set_ne _ _ _ _ (fun h => Nat.ne_of_lt (Nat.add_lt_add_left hui _) h.symm)]
      exact ⟨(hlctx.hvLoop u hui).1,
        (coefValid_prefix hb1Pref hb1_1 hbp1_bnd (hlctx.hvLoop u hui).2).1⟩
    · have hue : u = i.toNat := int_eq_of_lt_succ_not_lt hu hui
      subst hue
      rw [htm1Eq, htc1, bv64_getD_set_self _ _ _ htti_tm, bv64_getD_set_self _ _ _ htti_tc]
      exact ⟨(hlctx.hwf0.2.2.2.2.2.2.2.2.2.1 (abase.toNat + i.toNat)
        (hlctx.httEq ▸ habi_bnd)).1, hncV⟩
  · rw [hti1]
    have htti_s : ttop.toNat + i.toNat + 1 ≤ tmL.length :=
      Nat.add_assoc _ _ _ ▸ Nat.succ_le_of_lt htti_tm
    have htti_sc : ttop.toNat + i.toNat + 1 ≤ tcL.length :=
      Nat.add_assoc _ _ _ ▸ Nat.succ_le_of_lt htti_tc
    have hps1 : polySlice tm1 tc1 ttop.toNat (i.toNat + 1) =
        polySlice tmL tcL ttop.toNat i.toNat ++ [(tm0.getD (abase.toNat + i.toNat) 0#64, nc)] := by
      rw [htm1Eq, htc1]
      have hs := polySlice_succ
        (tmL.set (ttop.toNat + i.toNat) (tm0.getD (abase.toNat + i.toNat) 0#64))
        (tcL.set (ttop.toNat + i.toNat) nc) ttop.toNat i.toNat
        (by rw [List.length_set]; exact htti_s) (by rw [List.length_set]; exact htti_sc)
      rw [List.getElem_set_self (by rw [List.length_set]; exact htti_tm),
        List.getElem_set_self (by rw [List.length_set]; exact htti_tc)] at hs
      rw [hs, polySlice_prefix (bv64_take_set_ge tmL (ttop.toNat + i.toNat) _ _ (Nat.le_refl _))
        (bv64_take_set_ge tcL (ttop.toNat + i.toNat) _ _ (Nat.le_refl _)) (Nat.le_refl _)
        (Nat.le_of_lt htti_tm) (by rw [List.length_set]; exact Nat.le_of_lt htti_tm)
        (Nat.le_of_lt htti_tc) (by rw [List.length_set]; exact Nat.le_of_lt htti_tc)]
    have hps0 : polySlice tm0 tc0 abase.toNat (i.toNat + 1) =
        polySlice tm0 tc0 abase.toNat i.toNat ++
          [(tm0.getD (abase.toNat + i.toNat) 0#64, tc0.getD (abase.toNat + i.toNat) 0#64)] := by
      have hs := polySlice_succ tm0 tc0 abase.toNat i.toNat
        (Nat.add_assoc _ _ _ ▸ Nat.succ_le_of_lt habi_tm0)
        (Nat.add_assoc _ _ _ ▸ Nat.succ_le_of_lt habi_tc0)
      rwa [bv64_getElem_getD0 tm0 habi_tm0 rfl, bv64_getElem_getD0 tc0 habi_tc0 rfl] at hs
    have htvL : TermsValidB pool (hdr0.getD 0 0#64).toNat bnPoolL (hdrL.getD 7 0#64).toNat
        (polySlice tmL tcL ttop.toNat i.toNat) := by
      intro t ht; rw [List.mem_iff_getElem] at ht
      rcases ht with ⟨u, hu, rfl⟩
      have hu_i : u < i.toNat :=
        (polySlice_length tmL tcL ttop.toNat i.toNat
          (int_le_of_add_le htti_s) (int_le_of_add_le htti_sc)) ▸ hu
      rw [polySlice_getElem tmL tcL ttop.toNat i.toNat u hu_i
          (int_le_of_add_le htti_s) (int_le_of_add_le htti_sc),
        bv64_getElem_getD0 tmL (int_idx_lt hlctx.hfitT (Nat.lt_trans hu_i hilt) htmLL) rfl,
        bv64_getElem_getD0 tcL (int_idx_lt hlctx.hfitT (Nat.lt_trans hu_i hilt) htcLL) rfl]
      exact hlctx.hvLoop u hu_i
    have hprefDen := (polyDenB_prefix ctx rfl (Nat.le_refl _)
      (int_eq_len_le hlctx.hwf0.2.1 hlctx.hpL) hb1Pref hb1_1 hbp1_bnd htvL).2
    rw [hps1, hps0, polyDenB_append, polyDenB_append, hprefDen, hlctx.hdenLoop ctx]
    simp only [polyDenB, AddCommMonoid.add_zero]
    rw [hncVal, bv64_getElem_getD0 tcL hvc rfl, hvalI, zsmul_neg_eq, AddCommGroup.neg_add]

private theorem int_neg_loop_exit_pure
    {work unit abase alen ttop sp i : BitVec 64}
    {hdr0 pool tm0 tc0 tmpM tmpC ix ix2 bnPool0 bnA bnB bnOut0
      hdrL tmL tcL bnPoolL bnOutL h1 h2 h3 : List (BitVec 64)}
    {R Rtc RhdrF : Mem 64 → Prop} {Q : Tup Val [i64] → Mem 64 → Prop} {mF : Mem 64}
    (hhLL : hdrL.length = 2048) (htmLL : tmL.length = unit.toNat) (htcLL : tcL.length = unit.toNat)
    (hspLe64 : sp.toNat ≤ 64) (hiEq : i.toNat = alen.toNat)
    (hlctx : IntNegLoopCtx work unit abase alen ttop sp i
      hdr0 pool tm0 tc0 tmpM tmpC ix ix2 bnPool0 bnA bnB bnOut0
      hdrL tmL tcL bnPoolL bnOutL R Rtc Q)
    (hreHF : ∀ hdr' m', hdr'.length = 2048 → (array64 work hdr' ⋆ RhdrF) m' →
      (IntWorkMem work unit.toNat hdr' pool tmL tcL tmpM tmpC ix ix2 bnPoolL bnA bnB bnOutL ⋆
        R) m')
    (hh1 : h1 = hdrL.set 1 (ttop + alen))
    (hh2 : h2 = h1.set (sp.toNat + 63) ttop)
    (hh3 : h3 = h2.set (sp.toNat + 127) alen)
    (hmF : (array64 work h3 ⋆ RhdrF) mF) :
    Q (1#64, ()) mF := by
  have hh3L : h3.length = 2048 := by
    rw [hh3, hh2, hh1]; exact int_len_set (int_len_set (int_len_set hhLL))
  have hwmF := hreHF h3 mF hh3L hmF
  have ⟨h63, h127⟩ := int_hdr_neg_slots (hlctx.hspEq ▸ hlctx.hsp1) hspLe64
  have h63' : sp.toNat + 63 = 64 + ((hdr0.getD 2 0#64).toNat - 1) := by
    rw [← hlctx.hspEq]; exact h63
  have h127' : sp.toNat + 127 = 128 + ((hdr0.getD 2 0#64).toNat - 1) := by
    rw [← hlctx.hspEq]; exact h127
  have h3Eq : h3 = ((hdrL.set 1 (ttop + alen)).set (64 + ((hdr0.getD 2 0#64).toNat - 1)) ttop).set
      (128 + ((hdr0.getD 2 0#64).toNat - 1)) alen := by
    rw [hh3, hh2, hh1, h127', h63']
  have hvLoop := hiEq ▸ hlctx.hvLoop
  have hdenLoop : ∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool bnPoolL (polySlice tmL tcL ttop.toNat alen.toNat) =
        - polyDenB ctx pool bnPool0 (polySlice tm0 tc0 abase.toNat alen.toNat) := fun ctx =>
    hiEq ▸ hlctx.hdenLoop ctx
  have hpost := int_op_neg_post hhLL hlctx.hpL hlctx.htm0L htmLL hlctx.htc0L htcLL
    hlctx.hbp0L hlctx.hbpLL hlctx.hu58 hlctx.hwf0 hlctx.hideal0 hlctx.hsp1 hlctx.habEq
    hlctx.halEq hlctx.httEq hlctx.hfitT hlctx.hhdrOth hlctx.hb1 hlctx.hb2 hlctx.hbPref
    hlctx.htmPref hlctx.htcPref hvLoop hdenLoop
  dsimp only at hpost
  rw [← h3Eq] at hpost
  exact hlctx.hQ 1#64 h3 tmL tcL bnPoolL bnOutL mF hwmF fun _ => ⟨hlctx.hsp1, hpost⟩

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
    (_hu64' : 64 ≤ unit.toNat) (hu58' : 2048 + 16 * unit.toNat < 2 ^ 58)
    (habiLt : i.toNat < alen.toNat → abase.toNat + i.toNat < ttop.toNat)
    (htiLt : i.toNat < alen.toNat → ttop.toNat + i.toNat < unit.toNat)
    (hspLe64' : sp.toNat ≤ 64) (_hsp1' : 1 ≤ sp.toNat)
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
        have habiLtC : abase.toNat + i.toNat < tcL.length :=
          int_eq_len_le (Nat.lt_of_lt_of_le habi_bnd (int_le_of_add_le hlctx.hfitT)) htcLL
        change (array64 (intPtrTmon work unit) tmL ⋆ array64 (intPtrTcoef work unit) tcL ⋆
            Rtc) ml at hsepTC
        rw [intPtrTmon_eq_c0, intPtrTcoef_eq_c0] at hsepTC
      fsteps_nogrp
      ftactic =>
        rw [← intPtrTcoef_eq_c0, ← intPtrTmon_eq_c0] at hsepTC
        have hwmCall := hlctx.hreTC tmL tcL ml htmLL htcLL hsepTC
        obtain ⟨_, hmEq, _, hvalI, _, hcvCall, hbL1, hbL2, habiLtM⟩ :=
          int_neg_loop_pre htmLL htcLL habi_bnd hlctx
        clear hsepTC
      fcall hIntNeg using hwmCall
      rename_i nc hdr1 bnPool1 bnOut1 m1 hhdr1Oth hb1_1 hb1_2 hb1Pref hnegP
      fsteps
      · tactic =>
          exact hlctx.hQ 0#64 hdr1 tmL tcL bnPool1 bnOut1 m1 hm (fun h => absurd rfl h)
      · ftactic =>
          obtain ⟨hncV, hncVal⟩ := hnegP hc
          obtain ⟨_, _, _, _, Rtc1, hsepTC1, hreTC1⟩ := intWorkMem_split_tmc hm
          have hbp1L : bnPool1.length = 4 * unit.toNat :=
            (intWorkMem_to_sep hm).2.2.2.2.2.2.2.2.1
          clear hm hwmCall
          rw [intPtrTmon_eq_c0, intPtrTcoef_eq_c0] at hsepTC1
        fsteps
        · tactic => exact bv64_dec_measure hilt
        · tactic =>
            rename_i _ tm1 htm1 _ _ m2 tc1 htc1 _ hm2
            rw [← intPtrTcoef_eq_c0, ← intPtrTmon_eq_c0] at hm2
            exact int_neg_loop_step_pure htmLL htcLL hbp1L hu58' hilt habi_bnd hlctx hreTC1
              hmEq hvalI hhdr1Oth hb1_1 hb1_2 hb1Pref hncV hncVal htm1 htc1
              (ops_sep_assoc_l3 hm2)
    · -- `i ≥ alen`: finish by updating `work[1]`, `work[64+sp-1]`, `work[128+sp-1]`
      ftactic =>
        have hiEq : i.toNat = alen.toNat := Nat.le_antisymm hile (Nat.not_lt.mp hc)
        have hwmL' := hlctx.hreTC tmL tcL ml htmLL htcLL hsepTC
        obtain ⟨hhLL, _, _, _, _, _, _, RhdrF, hsepHF, hreHF⟩ :=
          intWorkMem_split_hdr hwmL'
        clear hwmL' hsepTC
      fsteps
      tactic =>
        rename_i _ h1 hh1 _ _ _ h2 hh2 _ _ mF h3 hh3 _ hmF
        exact int_neg_loop_exit_pure hhLL htmLL htcLL hspLe64' hiEq hlctx hreHF hh1 hh2 hh3 hmF

/-- `crp_int_op_neg` satisfies `intOpNegSpec`. -/
public theorem crp_int_op_neg_wp (Γ : Env) (hIntNeg : Γ.Has "crp_int_neg" intNegSpec) :
    ∀ xs m Q X, intOpNegSpec xs m Q X → Func.wp Γ crp_int_op_neg_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨hdr0, pool, tm0, tc0, tmpM, tmpC, ix, ix2, bnPool0, bnA, bnB, bnOut0, R,
      hm, hwf0, hideal0, hQ⟩
  obtain ⟨hh0L, hpL, htm0L, htc0L, hbp0L, hu64, hu58, Rhdr, hsepH, hreH⟩ :=
    intWorkMem_split_hdr hm
  clear hm
  have h2_0 : 2 < hdr0.length := hh0L ▸ by decide
  have hspLe0 : (hdr0[2]'h2_0).toNat ≤ 64 := by
    rw [bv64_getElem_getD0 hdr0 h2_0 rfl]; exact hwf0.2.2.2.2.2.2.1
  have hctx : IntNegEntryCtx work unit hdr0 pool tm0 tc0 tmpM tmpC ix ix2 bnPool0 bnA bnB bnOut0
      R Rhdr Q := ⟨hpL, htm0L, htc0L, hbp0L, hu64, hu58, hwf0, hideal0, hreH, hQ⟩
  clear hpL htm0L htc0L hbp0L hu64 hu58 hwf0 hideal0 hreH hQ
  unfold Func.wp crp_int_op_neg_body
  dsimp only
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
        have hspEq0 : hdr0[2]'h2_0 = hdr0.getD 2 0#64 :=
          bv64_getElem_getD0 hdr0 h2_0 rfl
        have hsp1 : 1 ≤ (hdr0.getD 2 0#64).toNat := by
          rw [hspEq0] at hcSp; exact Nat.not_lt.mp hcSp
        have hspLe64 : (hdr0.getD 2 0#64).toNat ≤ 64 := hwf0.2.2.2.2.2.2.1
        have ⟨h63_raw, h127_raw⟩ := int_hdr_neg_slots hsp1 hspLe64
        have h63_0 : (hdr0[2]'h2_0).toNat + 63 = 64 + ((hdr0.getD 2 0#64).toNat - 1) := by
          rw [hspEq0]; exact h63_raw
        have h127_0 : (hdr0[2]'h2_0).toNat + 127 = 128 + ((hdr0.getD 2 0#64).toNat - 1) := by
          rw [hspEq0]; exact h127_raw
        have h1_0 : 1 < hdr0.length := hh0L ▸ by decide
        have hsp1m := Nat.lt_of_lt_of_le (Nat.sub_lt hsp1 Nat.zero_lt_one) hspLe64
        have h63_lt : (hdr0[2]'h2_0).toNat + 63 < hdr0.length :=
          h63_0 ▸ hh0L ▸ Nat.lt_trans (Nat.add_lt_add_left hsp1m 64) (by decide)
        have h127_lt : (hdr0[2]'h2_0).toNat + 127 < hdr0.length :=
          h127_0 ▸ hh0L ▸ Nat.lt_trans (Nat.add_lt_add_left hsp1m 128) (by decide)
        have hfit0 : (hdr0[1]'h1_0).toNat +
            (hdr0[(hdr0[2]'h2_0).toNat + 127]'h127_lt).toNat ≤ unit.toNat :=
          int_fit_sub_le (by rw [bv64_getElem_getD0 hdr0 h1_0 rfl]; exact hwf0.2.2.2.2.2.1) hc
        generalize habDef : hdr0[(hdr0[2]'h2_0).toNat + 63]'h63_lt = abase
        generalize halDef : hdr0[(hdr0[2]'h2_0).toNat + 127]'h127_lt = alen at hfit0 ⊢
        generalize httDef : hdr0[1]'h1_0 = ttop at hfit0 ⊢
        generalize hspV : hdr0[2]'h2_0 = sp
        have hspEq : sp = hdr0.getD 2 0#64 := hspV.symm.trans hspEq0
        have hspLeL : sp.toNat ≤ 64 := by rw [hspEq]; exact hspLe64
        have hsp1L : 1 ≤ sp.toNat := by rw [hspEq]; exact hsp1
        have habEq : abase = hdr0.getD (64 + ((hdr0.getD 2 0#64).toNat - 1)) 0#64 :=
          habDef.symm.trans (bv64_getElem_getD0 hdr0 h63_lt h63_0)
        have halEq : alen = hdr0.getD (128 + ((hdr0.getD 2 0#64).toNat - 1)) 0#64 :=
          halDef.symm.trans (bv64_getElem_getD0 hdr0 h127_lt h127_0)
        have httEq : ttop = hdr0.getD 1 0#64 :=
          httDef.symm.trans (bv64_getElem_getD0 hdr0 h1_0 rfl)
        have hfitT : ttop.toNat + alen.toNat ≤ unit.toNat := hfit0
        have habBnd : abase.toNat + alen.toNat ≤ ttop.toNat := by
          rw [habEq, halEq, httEq]
          exact (hwf0.2.2.2.2.2.2.2.2.2.2.1 ((hdr0.getD 2 0#64).toNat - 1)
            (Nat.sub_lt hsp1 Nat.zero_lt_one)).1
        have hwm0 := hreH hdr0 mem hh0L hsepH
        clear hsepH habDef halDef httDef hspV hfit0 hcSp hc hspEq0 hspLe0 h63_0 h127_0 h1_0 h2_0
          h63_lt h127_lt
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
          (fun _ _ => ?_) (fun _ ((i : BitVec 64), ()) ml hinv ih => ?_)
        · sym =>
            fsteps
            tactic =>
              refine ⟨hdr0, tm0, tc0, bnPool0, bnOut0, hwm0, fun _ _ => rfl, Nat.le_refl _,
                hwf0.2.2.2.2.1, rfl, rfl, rfl, Nat.zero_le _,
                fun _ hu => absurd hu (Nat.not_lt_zero _),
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
            (fun hilt => Nat.lt_of_lt_of_le (Nat.add_lt_add_left hilt _) habBnd)
            (fun hilt => Nat.lt_of_lt_of_le (Nat.add_lt_add_left hilt _) hfitT)
            hspLeL hsp1L hsepTC hlctx ih

/-- Pure postcondition assembly for `crp_int_op_addsub`. -/
private theorem int_op_addsub_post {unit : Nat}
    {hdr0 hdrC pool tm0 tc0 bnPool0 tm2 tc2 bnPool2 tmon' tcoef' bnPoolC : List (BitVec 64)}
    {abase alen aid bbase blen bid ttop k neg_b : BitVec 64}
    (hhCL : hdrC.length = 2048) (hpL : pool.length = 3 * unit)
    (htm0L : tm0.length = unit) (_htm2L : tm2.length = unit) (htm'L : tmon'.length = unit)
    (htc0L : tc0.length = unit) (_htc2L : tc2.length = unit) (htc'L : tcoef'.length = unit)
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
  have hsp2m : sp.toNat - 2 < 64 :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) (by decide)) hspLe64
  have hsp1m : sp.toNat - 1 < 64 :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) Nat.zero_lt_one) hspLe64
  have hsp2_s : (sp.toNat - 2) + 1 = sp.toNat - 1 := by omega
  have haInfo := hwf0.2.2.2.2.2.2.2.2.2.2.1 (sp.toNat - 2)
    (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) (by decide))
  have hbInfo := hwf0.2.2.2.2.2.2.2.2.2.2.1 (sp.toNat - 1)
    (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) Nat.zero_lt_one)
  have haid01 : aid = 0#64 ∨ aid = 1#64 := by rw [haiEq]; exact haInfo.2
  have hbid01 : bid = 0#64 ∨ bid = 1#64 := by rw [hbiEq]; exact hbInfo.2
  have hband := bv64_band_ideal_eq1 haid01 hbid01
  obtain ⟨⟨hg0, hg3, hg4, hgHyp, hgStp⟩, h5_7, h5_1raw, h5_2raw, h5_64, h5_128, h5_192, hgStk⟩ :=
    hdr_set5_addsub_slots (hdr := hdr0) (hdr' := hdrC) (sp2 := sp.toNat - 2)
      (v1 := ttop + k) (v2 := sp - 1#64) (v3 := ttop) (v4 := k) (v5 := aid &&& bid)
      hhCL hsp2m hhdrCOth
  have hfitK : ttop.toNat + k.toNat ≤ unit :=
    Nat.le_trans (Nat.add_le_add_left hkLe _) (Nat.add_assoc _ _ _ ▸ hfit)
  have h5_1 : (h5.getD 1 0#64).toNat = ttop.toNat + k.toNat := by
    rw [h5_1raw, bv64_add_toNat _ _ (int_lt_2p64 hu58 hfitK)]
  have h5_2 : (h5.getD 2 0#64).toNat = sp.toNat - 1 := by
    rw [h5_2raw]; exact bv64_sub_ofNat_toNat sp 1 (Nat.le_trans (by decide) hsp2)
  have hwfF : IntStateWf unit h5 pool tmon' tcoef' bnPoolC := by
    rcases hwf0 with ⟨hm1, hmle, hp0, hbp1, _, _, _, hnh, hns, hmV, hstk, hhyp, hstp⟩
    refine ⟨by rw [hg0]; exact hm1, by rw [hg0]; exact hmle, hp0,
      by rw [h5_7]; exact Nat.le_trans hbp1 hb1, by rw [h5_7]; exact hb2, by rw [h5_1]; exact hfitK,
      by rw [h5_2]; exact Nat.le_trans (Nat.sub_le _ _) hspLe64,
      by rw [hg3]; exact hnh, by rw [hg4]; exact hns,
      fun u hu => ?_, fun s hs => ?_, fun h hh => ?_, fun t ht => ?_⟩
    · rw [h5_1] at hu; rw [hg0, h5_7]
      have htt_u := int_le_of_add_le hfitK
      by_cases hut : u < ttop.toNat
      · rw [list_getD_prefix 0#64 htmPref hut
            (int_eq_len_le htt_u htm0L) (int_eq_len_le htt_u htm'L),
          list_getD_prefix 0#64 htcPref hut (int_eq_len_le htt_u htc0L) (int_eq_len_le htt_u htc'L)]
        have h := hmV u (by rw [← httEq]; exact hut)
        exact ⟨h.1, (coefValid_prefix hbPref hb1 (int_eq_len_le hb2 hbpCL) h.2).1⟩
      · have hut_ge : ttop.toNat ≤ u := Nat.not_lt.mp hut
        have h := hvOut (u - ttop.toNat) (Nat.sub_lt_left_of_lt_add hut_ge hu)
        rwa [Nat.add_sub_of_le hut_ge] at h
    · rw [h5_2] at hs; rw [h5_1]
      by_cases hst : s < sp.toNat - 2
      · obtain ⟨a, b, c⟩ := hgStk s hst; rw [a, b, c]
        have h := hstk s
          (Nat.lt_trans hst (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) (by decide)))
        exact ⟨Nat.le_trans (by rw [httEq]; exact h.1) (Nat.le_add_right _ _), h.2⟩
      · have hse : s = sp.toNat - 2 := int_eq_of_lt_succ_not_lt (hsp2_s ▸ hs) hst
        subst hse; rw [h5_64, h5_128, h5_192]; exact ⟨Nat.le_refl _, hband.1⟩
    · rw [hg3] at hh; obtain ⟨a, b⟩ := hgHyp h; rw [h5_1, a, b]
      have h := hhyp h hh; rw [← httEq] at h; exact Nat.le_trans h (Nat.le_add_right _ _)
    · rw [hg4] at ht; obtain ⟨a, b⟩ := hgStp t; rw [h5_1, a, b]
      have h := hstp t ht; rw [← httEq] at h; exact Nat.le_trans h (Nat.le_add_right _ _)
  have hextF : IntExtends hdr0 pool tm0 tc0 bnPool0 h5 pool tmon' tcoef' bnPoolC :=
    ⟨by rw [hg0]; exact Nat.le_refl _, by rw [h5_1, httEq]; exact Nat.le_add_right _ _,
      by rw [h5_7]; exact hb1, rfl,
      by rw [← httEq]; exact htmPref, by rw [← httEq]; exact htcPref, hbPref,
      hg3, by rw [hg4]; exact Nat.le_refl _, fun h _ => hgHyp h, fun t _ => hgStp t⟩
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
      exact hhypsF h (by rw [hg3]; exact hh)
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [h5_2] at hs
      by_cases hst : s < sp.toNat - 2
      · obtain ⟨a, b, c⟩ := hgStk s hst; rw [c] at hid
        have hs' : s < (hdr0.getD 2 0#64).toNat :=
          Nat.lt_trans hs (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) Nat.zero_lt_one)
        rw [intExtends_stkDen hwf0 hpL hpL htm0L htm'L htc0L htc'L hbp0L hbpCL hextF hwfF
          hs' a b ctx]
        exact (hideal0 ctx hhyps0).1 s hs' hid
      · have hse : s = sp.toNat - 2 := int_eq_of_lt_succ_not_lt (hsp2_s ▸ hs) hst
        subst hse; rw [h5_192] at hid
        obtain ⟨ha1, hb1'⟩ := hband.2.mp hid
        have hza := (hideal0 ctx hhyps0).1 (sp.toNat - 2)
          (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) (by decide))
          (by rw [← haiEq]; exact ha1)
        have hzb := (hideal0 ctx hhyps0).1 (sp.toNat - 1)
          (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) Nat.zero_lt_one)
          (by rw [← hbiEq]; exact hb1')
        rw [htopDen ctx, hza, hzb]
        split
        · rw [AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_zero, AddCommMonoid.add_zero]
        · rw [AddCommMonoid.add_zero]
    · rw [hg4] at ht
      rw [intExtends_stepDen hwf0 hpL hpL htm0L htm'L htc0L htc'L hbp0L hbpCL hextF hwfF ht ctx]
      exact (hideal0 ctx hhyps0).2 t ht
  exact ⟨hwfF, hidealF, hextF, h5_2, hg4, hgStk, htopDen⟩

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
  rw [polySlice_split tm2 tc2 ttop alen blen (by omega) (by omega), polyDenB_append]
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
    polySlice tm1 tc1 ttop alen = polySlice tm0 tc0 abase alen :=
  polySlice_eq_of_getD (by omega) (by omega) (by omega) (by omega)
    (fun u hu => (hcopyA u hu).1) (fun u hu => (hcopyA u hu).2)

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
  have htm2P0 := take_prefix_trans (Nat.le_add_right ttop.toNat alen.toNat)
    hl2ctx.htm1P hl2ctx.htm2P
  have htc2P0 := take_prefix_trans (Nat.le_add_right ttop.toNat alen.toNat)
    hl2ctx.htc1P hl2ctx.htc2P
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
  have htake0 := take_prefix_trans hl2ctx.hb1 hl2ctx.hbPref hbCPref
  have htmPrefAll := htmCPref.trans
    (take_prefix_trans (Nat.le_add_right ttop.toNat alen.toNat) hl2ctx.htm1P hl2ctx.htm2P)
  have htcPrefAll := htcCPref.trans
    (take_prefix_trans (Nat.le_add_right ttop.toNat alen.toNat) hl2ctx.htc1P hl2ctx.htc2P)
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
    fun _ hu => absurd hu (hz ▸ Nat.not_lt_zero _), fun ctx => ?_⟩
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
  have htake0 := take_prefix_trans hl2ctx.hb1 hl2ctx.hbPref hb1Pref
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

private theorem int_addsub_loop1_step_pure
    {work unit abase alen ttop i : BitVec 64}
    {tm0 tc0 tm1 tc1 tm1' tc1' : List (BitVec 64)}
    {Rtc0 : Mem 64 → Prop} {m2 : Mem 64}
    (htm0L : tm0.length = unit.toNat) (htc0L : tc0.length = unit.toNat)
    (htm1L : tm1.length = unit.toNat) (htc1L : tc1.length = unit.toNat)
    (hu58 : 2048 + 16 * unit.toNat < 2 ^ 58)
    (hfitAB : ttop.toNat + alen.toNat + 0 ≤ unit.toNat)
    (habBnd : abase.toNat + alen.toNat ≤ ttop.toNat)
    (hilt : i.toNat < alen.toNat)
    (htm1P : tm1.take ttop.toNat = tm0.take ttop.toNat)
    (htc1P : tc1.take ttop.toNat = tc0.take ttop.toNat)
    (hcopyA : ∀ u < i.toNat,
      tm1.getD (ttop.toNat + u) 0#64 = tm0.getD (abase.toNat + u) 0#64 ∧
      tc1.getD (ttop.toNat + u) 0#64 = tc0.getD (abase.toNat + u) 0#64)
    {hvm : abase.toNat + i.toNat < tm1.length}
    {hvc : abase.toNat + i.toNat < tc1.length}
    (htm1' : tm1' = tm1.set (ttop.toNat + i.toNat) (tm1[abase.toNat + i.toNat]'hvm))
    (htc1' : tc1' = tc1.set (ttop.toNat + i.toNat) (tc1[abase.toNat + i.toNat]'hvc))
    (hm2 : (array64 (work + 16384#64 + 3#64 * unit * 8#64) tm1' ⋆
      array64 (work + 16384#64 + 3#64 * unit * 8#64 + unit * 8#64) tc1' ⋆ Rtc0) m2) :
    ∃ (tm1 tc1 : List (BitVec 64)),
      tm1.length = unit.toNat ∧ tc1.length = unit.toNat ∧
      (array64 (work + 16384#64 + 3#64 * unit * 8#64) tm1 ⋆
       array64 (work + 16384#64 + 3#64 * unit * 8#64 + unit * 8#64) tc1 ⋆ Rtc0) m2 ∧
      (i + 1).toNat ≤ alen.toNat ∧
      tm1.take ttop.toNat = tm0.take ttop.toNat ∧
      tc1.take ttop.toNat = tc0.take ttop.toNat ∧
      (∀ u < (i + 1).toNat,
        tm1.getD (ttop.toNat + u) 0#64 = tm0.getD (abase.toNat + u) 0#64 ∧
        tc1.getD (ttop.toNat + u) 0#64 = tc0.getD (abase.toNat + u) 0#64) := by
  have hfitA : ttop.toNat + alen.toNat ≤ unit.toNat := hfitAB
  have htt_u := int_le_of_add_le hfitA
  have habi_tt : abase.toNat + i.toNat < ttop.toNat :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hilt _) habBnd
  have htti_tm : ttop.toNat + i.toNat < tm1.length := int_idx_lt hfitA hilt htm1L
  have htti_tc : ttop.toNat + i.toNat < tc1.length := int_idx_lt hfitA hilt htc1L
  have hi1 : (i + 1).toNat = i.toNat + 1 :=
    bv64_add1_toNat i (int_lt_2p64 hu58 (Nat.le_trans (Nat.le_trans (Nat.succ_le_of_lt hilt)
      (Nat.le_add_left _ _)) hfitA))
  have hmSrc : tm1[abase.toNat + i.toNat]'hvm = tm0.getD (abase.toNat + i.toNat) 0#64 := by
    rw [bv64_getElem_getD0 tm1 hvm rfl]
    exact list_getD_prefix 0#64 htm1P habi_tt
      (int_eq_len_le htt_u htm0L) (int_eq_len_le htt_u htm1L)
  have hcSrc : tc1[abase.toNat + i.toNat]'hvc = tc0.getD (abase.toNat + i.toNat) 0#64 := by
    rw [bv64_getElem_getD0 tc1 hvc rfl]
    exact list_getD_prefix 0#64 htc1P habi_tt
      (int_eq_len_le htt_u htc0L) (int_eq_len_le htt_u htc1L)
  have htm1'Eq : tm1' = tm1.set (ttop.toNat + i.toNat) (tm0.getD (abase.toNat + i.toNat) 0#64) := by
    rw [htm1', hmSrc]
  have htc1'Eq : tc1' = tc1.set (ttop.toNat + i.toNat) (tc0.getD (abase.toNat + i.toNat) 0#64) := by
    rw [htc1', hcSrc]
  refine ⟨tm1', tc1', htm1'Eq ▸ int_len_set htm1L, htc1'Eq ▸ int_len_set htc1L, hm2,
    hi1 ▸ Nat.succ_le_of_lt hilt,
    by rw [htm1'Eq, bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htm1P,
    by rw [htc1'Eq, bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htc1P,
    fun u hu => ?_⟩
  rw [hi1] at hu
  by_cases hui : u < i.toNat
  · rw [htm1'Eq, htc1'Eq,
      bv64_getD_set_ne _ _ _ _ (fun h => Nat.ne_of_lt (Nat.add_lt_add_left hui _) h.symm),
      bv64_getD_set_ne _ _ _ _ (fun h => Nat.ne_of_lt (Nat.add_lt_add_left hui _) h.symm)]
    exact hcopyA u hui
  · have hue : u = i.toNat := int_eq_of_lt_succ_not_lt hu hui
    subst hue
    rw [htm1'Eq, htc1'Eq, bv64_getD_set_self _ _ _ htti_tm, bv64_getD_set_self _ _ _ htti_tc]
    exact ⟨rfl, rfl⟩

private theorem int_addsub_loop2_src_b
    {work unit neg_b abase alen aid bbase blen bid ttop sp j : BitVec 64}
    {hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0
      tm1 tc1 hdrL tm2 tc2 bnPoolL bnOutL tm2' : List (BitVec 64)}
    {R Rtc2 : Mem 64 → Prop} {Q : Tup Val [i64] → Mem 64 → Prop} {mS1 : Mem 64}
    (htm0L : tm0.length = unit.toNat) (htc0L : tc0.length = unit.toNat)
    (htm2L : tm2.length = unit.toNat) (htc2L : tc2.length = unit.toNat)
    (hjlt : j.toNat < blen.toNat)
    (hbctx : IntAddSubBodyCtx work unit neg_b abase alen aid bbase blen bid ttop sp
      hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0 R Q)
    (hl2ctx : IntAddSubLoop2Ctx work unit neg_b abase alen bbase blen ttop j
      hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0
      tm1 tc1 hdrL tm2 tc2 bnPoolL bnOutL R Rtc2)
    {hbbjLtM : bbase.toNat + j.toNat < tm2.length}
    {hbbjLtC : bbase.toNat + j.toNat < tc2.length}
    (htm2' : tm2' = tm2.set (alen.toNat + ttop.toNat + j.toNat)
      (tm2[bbase.toNat + j.toNat]'hbbjLtM))
    (hmS1 : (array64 (work + 2048 * 8 + 3 * unit * 8) tm2' ⋆
      (array64 (work + 2048 * 8 + 3 * unit * 8 + unit * 8) tc2 ⋆ Rtc2)) mS1) :
    tm2' = tm2.set (ttop.toNat + alen.toNat + j.toNat) (tm0.getD (bbase.toNat + j.toNat) 0#64) ∧
    tm2'.length = unit.toNat ∧
    (IntWorkMem work unit.toNat hdrL pool tm2' tc2 tmpM0 tmpC0 ix0 ix20 bnPoolL bnA0 bnB0
      bnOutL ⋆ R) mS1 ∧
    tc2[bbase.toNat + j.toNat]'hbbjLtC = tc2.getD (bbase.toNat + j.toNat) 0#64 ∧
    CoefValid bnPoolL (hdrL.getD 7 0#64).toNat (tc2[bbase.toNat + j.toNat]'hbbjLtC) ∧
    coefVal bnPoolL (tc2.getD (bbase.toNat + j.toNat) 0#64) =
      coefVal bnPool0 (tc0.getD (bbase.toNat + j.toNat) 0#64) ∧
    1 ≤ (hdrL.getD 7 0#64).toNat ∧ (hdrL.getD 7 0#64).toNat ≤ 4 * unit.toNat := by
  obtain ⟨hmSrc, _, hcvJ, hvalJ⟩ :=
    addsub_b_term_src htm0L htc0L htm2L htc2L hjlt hbctx hl2ctx
  have htm2'Eq : tm2' = tm2.set (ttop.toNat + alen.toNat + j.toNat)
      (tm0.getD (bbase.toNat + j.toNat) 0#64) := by
    rw [htm2', Nat.add_comm alen.toNat ttop.toNat, ← hmSrc]
    congr 1; exact bv64_getElem_getD0 tm2 hbbjLtM rfl
  have htm2'L : tm2'.length = unit.toNat := htm2'Eq ▸ int_len_set htm2L
  have hwmCall := hl2ctx.hreTC2 tm2' tc2 mS1 htm2'L htc2L
    (by rw [intPtrTmon_eq_c0, intPtrTcoef_eq_c0]; exact ops_sep_assoc_l3 hmS1)
  have hcLoadEq : tc2[bbase.toNat + j.toNat]'hbbjLtC = tc2.getD (bbase.toNat + j.toNat) 0#64 :=
    bv64_getElem_getD0 tc2 hbbjLtC rfl
  refine ⟨htm2'Eq, htm2'L, hwmCall, hcLoadEq, hcLoadEq ▸ hcvJ, hvalJ,
    Nat.le_trans hbctx.hwf0.2.2.2.1 hl2ctx.hb1, hl2ctx.hb2⟩

private theorem int_addsub_loop2_neg_wrap
    {work unit neg_b abase alen aid bbase blen bid ttop sp j nc : BitVec 64}
    {hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0
      tm1 tc1 hdrL tm2 tc2 bnPoolL bnOutL hdr1 tm2' tc2' bnPool1 bnOut1 : List (BitVec 64)}
    {R Rtc2 Rtc3 : Mem 64 → Prop} {Q : Tup Val [i64] → Mem 64 → Prop} {m2 : Mem 64}
    (htm0L : tm0.length = unit.toNat) (htc0L : tc0.length = unit.toNat)
    (htm2L : tm2.length = unit.toNat) (htc2L : tc2.length = unit.toNat)
    (htm2'L : tm2'.length = unit.toNat) (hbp1L : bnPool1.length = 4 * unit.toNat)
    (hjlt : j.toNat < blen.toNat) (hnegNe : neg_b ≠ 0#64)
    (hbctx : IntAddSubBodyCtx work unit neg_b abase alen aid bbase blen bid ttop sp
      hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0 R Q)
    (hl2ctx : IntAddSubLoop2Ctx work unit neg_b abase alen bbase blen ttop j
      hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0
      tm1 tc1 hdrL tm2 tc2 bnPoolL bnOutL R Rtc2)
    (hreTC3 : ∀ tm' tc' m', tm'.length = unit.toNat → tc'.length = unit.toNat →
      (array64 (intPtrTmon work unit) tm' ⋆ array64 (intPtrTcoef work unit) tc' ⋆ Rtc3) m' →
      (IntWorkMem work unit.toNat hdr1 pool tm' tc' tmpM0 tmpC0 ix0 ix20 bnPool1 bnA0 bnB0
        bnOut1 ⋆ R) m')
    (hhdr1Oth : ∀ u, u ≠ 7 → hdr1.getD u 0#64 = hdrL.getD u 0#64)
    (hb1_1 : (hdrL.getD 7 0#64).toNat ≤ (hdr1.getD 7 0#64).toNat)
    (hb1_2 : (hdr1.getD 7 0#64).toNat ≤ 4 * unit.toNat)
    (hb1Pref : bnPool1.take (hdrL.getD 7 0#64).toNat = bnPoolL.take (hdrL.getD 7 0#64).toNat)
    (hncV : CoefValid bnPool1 (hdr1.getD 7 0#64).toNat nc)
    {hbbjLtC : bbase.toNat + j.toNat < tc2.length}
    (hcLoadEq : tc2[bbase.toNat + j.toNat]'hbbjLtC = tc2.getD (bbase.toNat + j.toNat) 0#64)
    (hvalJ : coefVal bnPoolL (tc2.getD (bbase.toNat + j.toNat) 0#64) =
      coefVal bnPool0 (tc0.getD (bbase.toNat + j.toNat) 0#64))
    (hncVal : coefVal bnPool1 nc = - coefVal bnPoolL (tc2[bbase.toNat + j.toNat]'hbbjLtC))
    (htm2'Eq : tm2' = tm2.set (ttop.toNat + alen.toNat + j.toNat)
      (tm0.getD (bbase.toNat + j.toNat) 0#64))
    (htc2' : tc2' = tc2.set (alen.toNat + ttop.toNat + j.toNat) nc)
    (hm2 : (array64 (intPtrTmon work unit) tm2' ⋆ array64 (intPtrTcoef work unit) tc2' ⋆ Rtc3)
      m2) :
    IntAddSubLoop2Inv work unit neg_b abase alen bbase blen ttop
      hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 tm1 tc1 R (j + 1) m2 := by
  have hj1 : (j + 1).toNat = j.toNat + 1 :=
    bv64_add1_toNat j (int_lt_2p64 hbctx.hu58 (Nat.le_trans (Nat.succ_le_of_lt hjlt)
      (Nat.le_trans (Nat.le_add_left _ _) hbctx.hfitAB)))
  have htc2'Eq : tc2' = tc2.set (ttop.toNat + alen.toNat + j.toNat) nc := by
    rw [htc2', Nat.add_comm alen.toNat ttop.toNat]
  have hwm2 := hreTC3 tm2' tc2' m2 htm2'L (htc2'Eq ▸ int_len_set htc2L) hm2
  exact addsub_loop2_step_neg htm0L htc0L htm2L htc2L hbp1L hjlt hj1 hnegNe hbctx hl2ctx
    hhdr1Oth hb1_1 hb1_2 hb1Pref hncV (by rw [hncVal, hcLoadEq, hvalJ]) htm2'Eq htc2'Eq hwm2

private theorem int_addsub_loop2_pos_wrap
    {work unit neg_b abase alen aid bbase blen bid ttop sp j : BitVec 64}
    {hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0
      tm1 tc1 hdrL tm2 tc2 bnPoolL bnOutL tm2' tc2' : List (BitVec 64)}
    {R Rtc2 : Mem 64 → Prop} {Q : Tup Val [i64] → Mem 64 → Prop} {m2 : Mem 64}
    (htm0L : tm0.length = unit.toNat) (htc0L : tc0.length = unit.toNat)
    (htm2L : tm2.length = unit.toNat) (htc2L : tc2.length = unit.toNat)
    (hjlt : j.toNat < blen.toNat) (hneg0 : neg_b = 0#64)
    (hbctx : IntAddSubBodyCtx work unit neg_b abase alen aid bbase blen bid ttop sp
      hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0 R Q)
    (hl2ctx : IntAddSubLoop2Ctx work unit neg_b abase alen bbase blen ttop j
      hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0
      tm1 tc1 hdrL tm2 tc2 bnPoolL bnOutL R Rtc2)
    {hbbjLtM : bbase.toNat + j.toNat < tm2.length}
    {hbbjLtC : bbase.toNat + j.toNat < tc2.length}
    (htm2' : tm2' = tm2.set (alen.toNat + ttop.toNat + j.toNat)
      (tm2[bbase.toNat + j.toNat]'hbbjLtM))
    (htc2' : tc2' = tc2.set (alen.toNat + ttop.toNat + j.toNat)
      (tc2[bbase.toNat + j.toNat]'hbbjLtC))
    (hm2 : (array64 (intPtrTmon work unit) tm2' ⋆ array64 (intPtrTcoef work unit) tc2' ⋆ Rtc2)
      m2) :
    IntAddSubLoop2Inv work unit neg_b abase alen bbase blen ttop
      hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 tm1 tc1 R (j + 1) m2 := by
  have hj1 : (j + 1).toNat = j.toNat + 1 :=
    bv64_add1_toNat j (int_lt_2p64 hbctx.hu58 (Nat.le_trans (Nat.succ_le_of_lt hjlt)
      (Nat.le_trans (Nat.le_add_left _ _) hbctx.hfitAB)))
  obtain ⟨hmSrc, hcSrc, hcvJ, hvalJ⟩ :=
    addsub_b_term_src htm0L htc0L htm2L htc2L hjlt hbctx hl2ctx
  have htm2'Eq : tm2' = tm2.set (ttop.toNat + alen.toNat + j.toNat)
      (tm0.getD (bbase.toNat + j.toNat) 0#64) := by
    rw [htm2', Nat.add_comm alen.toNat ttop.toNat, ← hmSrc]
    congr 1; exact bv64_getElem_getD0 tm2 hbbjLtM rfl
  have htc2'Eq : tc2' = tc2.set (ttop.toNat + alen.toNat + j.toNat)
      (tc0.getD (bbase.toNat + j.toNat) 0#64) := by
    rw [htc2', Nat.add_comm alen.toNat ttop.toNat, ← hcSrc]
    congr 1; exact bv64_getElem_getD0 tc2 hbbjLtC rfl
  have hwm2 := hl2ctx.hreTC2 tm2' tc2' m2 (htm2'Eq ▸ int_len_set htm2L)
    (htc2'Eq ▸ int_len_set htc2L) hm2
  exact addsub_loop2_step_pos htm0L htc0L htm2L htc2L hjlt hj1 hneg0 hbctx hl2ctx
    hcSrc hcvJ hvalJ htm2'Eq htc2'Eq hwm2

private theorem int_addsub_comb_pre
    {work unit neg_b abase alen aid bbase blen bid ttop sp j : BitVec 64}
    {hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0
      tm1 tc1 hdrL tm2 tc2 bnPoolL bnOutL : List (BitVec 64)}
    {R Rtc2 : Mem 64 → Prop} {Q : Tup Val [i64] → Mem 64 → Prop} {ml2 : Mem 64}
    (htm2L : tm2.length = unit.toNat) (htc2L : tc2.length = unit.toNat)
    (hjEq : j.toNat = blen.toNat)
    (hbctx : IntAddSubBodyCtx work unit neg_b abase alen aid bbase blen bid ttop sp
      hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0 R Q)
    (hl2ctx : IntAddSubLoop2Ctx work unit neg_b abase alen bbase blen ttop j
      hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0
      tm1 tc1 hdrL tm2 tc2 bnPoolL bnOutL R Rtc2)
    (hsepTC2 : (array64 (intPtrTmon work unit) tm2 ⋆ array64 (intPtrTcoef work unit) tc2 ⋆ Rtc2)
      ml2) :
    (IntWorkMem work unit.toNat hdrL pool tm2 tc2 tmpM0 tmpC0 ix0 ix20 bnPoolL bnA0 bnB0 bnOutL ⋆
      R) ml2 ∧
    (alen + blen).toNat = alen.toNat + blen.toNat ∧
    (hdr0.getD 0 0#64).toNat ≤ pool.length ∧
    1 ≤ (hdrL.getD 7 0#64).toNat ∧ (hdrL.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
    ttop.toNat + (alen + blen).toNat ≤ unit.toNat ∧
    (∀ u < (alen + blen).toNat,
      MonValid pool (hdr0.getD 0 0#64).toNat (tm2.getD (ttop.toNat + u) 0#64).toNat ∧
      CoefValid bnPoolL (hdrL.getD 7 0#64).toNat (tc2.getD (ttop.toNat + u) 0#64)) := by
  have habSum : (alen + blen).toNat = alen.toNat + blen.toNat :=
    bv64_add_toNat _ _ (int_lt_2p64 hbctx.hu58 (Nat.le_trans (Nat.le_add_left _ ttop.toNat)
      (Nat.add_assoc _ _ _ ▸ hbctx.hfitAB)))
  refine ⟨hl2ctx.hreTC2 tm2 tc2 ml2 htm2L htc2L hsepTC2, habSum,
    int_eq_len_le hbctx.hwf0.2.1 hbctx.hpL,
    Nat.le_trans hbctx.hwf0.2.2.2.1 hl2ctx.hb1, hl2ctx.hb2,
    by rw [habSum, ← Nat.add_assoc]; exact hbctx.hfitAB,
    addsub_combine_valid htm2L htc2L hjEq habSum hbctx hl2ctx⟩

private theorem int_addsub_comb_post
    {work unit neg_b abase alen aid bbase blen bid ttop sp j kp1 : BitVec 64}
    {hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0
      tm1 tc1 hdrL tm2 tc2 bnPoolL bnOutL
      hdrC tmon' tcoef' tmpM' tmpC' ix' ix2' bnPoolC bnAC bnBC bnOutC
      h1 h2 h3 h4 h5 : List (BitVec 64)}
    {R Rtc2 RhdrC : Mem 64 → Prop} {Q : Tup Val [i64] → Mem 64 → Prop} {mF : Mem 64}
    (hhCL : hdrC.length = 2048) (htm0L : tm0.length = unit.toNat)
    (htc0L : tc0.length = unit.toNat) (htm2L : tm2.length = unit.toNat)
    (htc2L : tc2.length = unit.toNat) (htm'L : tmon'.length = unit.toNat)
    (htc'L : tcoef'.length = unit.toNat) (hbpCL : bnPoolC.length = 4 * unit.toNat)
    (hmtopLe : (hdr0.getD 0 0#64).toNat ≤ pool.length)
    (hjEq : j.toNat = blen.toNat) (habSum : (alen + blen).toNat = alen.toNat + blen.toNat)
    (hkp1Ge1 : 1 ≤ kp1.toNat) (hkLe : kp1.toNat - 1 ≤ (alen + blen).toNat)
    (hbctx : IntAddSubBodyCtx work unit neg_b abase alen aid bbase blen bid ttop sp
      hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0 R Q)
    (hl2ctx : IntAddSubLoop2Ctx work unit neg_b abase alen bbase blen ttop j
      hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0
      tm1 tc1 hdrL tm2 tc2 bnPoolL bnOutL R Rtc2)
    (hreHC : ∀ hdr' m', hdr'.length = 2048 → (array64 work hdr' ⋆ RhdrC) m' →
      (IntWorkMem work unit.toNat hdr' pool tmon' tcoef' tmpM' tmpC' ix' ix2' bnPoolC bnAC bnBC
        bnOutC ⋆ R) m')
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
    (hh1 : h1 = hdrC.set 1 (ttop + (kp1 - 1#64)))
    (hh2 : h2 = h1.set 2 (sp - 1#64))
    (hh3 : h3 = h2.set (sp.toNat + 62) ttop)
    (hh4 : h4 = h3.set (sp.toNat + 126) (kp1 - 1#64))
    (hh5 : h5 = h4.set (sp.toNat + 190) (aid &&& bid))
    (hmF : (array64 work h5 ⋆ RhdrC) mF) :
    Q (1#64, ()) mF := by
  have hh5L : h5.length = 2048 := by
    rw [hh5, hh4, hh3, hh2, hh1]
    exact int_len_set (int_len_set (int_len_set (int_len_set (int_len_set hhCL))))
  have hwmF := hreHC h5 mF hh5L hmF
  have hkEq : (kp1 - 1#64).toNat = kp1.toNat - 1 := bv64_sub_ofNat_toNat kp1 1 hkp1Ge1
  have ⟨h62, h126, h190, _⟩ := int_hdr_addsub_slots (hbctx.hspEq ▸ hbctx.hsp2)
    (hbctx.hspEq ▸ hbctx.hspLe64)
  have h62' : sp.toNat + 62 = 64 + ((hdr0.getD 2 0#64).toNat - 2) := by
    rw [← hbctx.hspEq]; exact h62
  have h126' : sp.toNat + 126 = 128 + ((hdr0.getD 2 0#64).toNat - 2) := by
    rw [← hbctx.hspEq]; exact h126
  have h190' : sp.toNat + 190 = 192 + ((hdr0.getD 2 0#64).toNat - 2) := by
    rw [← hbctx.hspEq]; exact h190
  have h5Eq : h5 = ((((hdrC.set 1 (ttop + (kp1 - 1#64))).set 2 (sp - 1#64)).set
      (64 + ((hdr0.getD 2 0#64).toNat - 2)) ttop).set
      (128 + ((hdr0.getD 2 0#64).toNat - 2)) (kp1 - 1#64)).set
      (192 + ((hdr0.getD 2 0#64).toNat - 2)) (aid &&& bid) := by
    rw [hh5, hh4, hh3, hh2, hh1, h190', h126', h62']
  exact addsub_finish_q hhCL htm0L htc0L htm2L htc2L htm'L htc'L hbpCL hbctx.hu58 hbctx.hfitAB
    hmtopLe hjEq habSum hkEq hkLe hbctx hl2ctx hhdrCOth hbC1 hbC2 hbCPref
    htmCPref htcCPref hvOut hcombDen h5Eq hwmF

/-- `crp_int_op_addsub` satisfies `intOpAddSubSpec`. -/
public theorem crp_int_op_addsub_wp (Γ : Env)
    (hIntNeg : Γ.Has "crp_int_neg" intNegSpec)
    (hCombine : Γ.Has "crp_int_combine" intCombineSpec) :
    ∀ xs m Q X, intOpAddSubSpec xs m Q X → Func.wp Γ crp_int_op_addsub_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), (neg_b : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨hdr0, pool, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bnPool0, bnA0, bnB0, bnOut0, R,
      hm, hwf0, hideal0, hQ⟩
  obtain ⟨hh0L, hpL, htm0L, htc0L, hbp0L, hu64, hu58, Rhdr, hsepH, hreH⟩ :=
    intWorkMem_split_hdr hm
  clear hm
  have h2_0 : 2 < hdr0.length := hh0L ▸ by decide
  have hspLe0 : (hdr0[2]'h2_0).toNat ≤ 64 := by
    rw [bv64_getElem_getD0 hdr0 h2_0 rfl]; exact hwf0.2.2.2.2.2.2.1
  have hctx : IntAddSubEntryCtx work unit neg_b hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20
      bnPool0 bnA0 bnB0 bnOut0 R Rhdr Q :=
    ⟨hpL, htm0L, htc0L, hbp0L, hu64, hu58, hwf0, hideal0, hreH, hQ⟩
  clear hpL htm0L htc0L hbp0L hu64 hu58 hwf0 hideal0 hreH hQ
  unfold Func.wp crp_int_op_addsub_body
  dsimp only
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
        have hspEq0 : hdr0[2]'h2_0 = hdr0.getD 2 0#64 := bv64_getElem_getD0 hdr0 h2_0 rfl
        have hsp2 : 2 ≤ (hdr0.getD 2 0#64).toNat := by
          rw [hspEq0] at hcSp; exact Nat.not_lt.mp hcSp
        have hspLe64 : (hdr0.getD 2 0#64).toNat ≤ 64 := hwf0.2.2.2.2.2.2.1
        have ⟨h62_raw, h126_raw, h190_raw, h63_raw, h127_raw, h191_raw⟩ :=
          int_hdr_addsub_slots hsp2 hspLe64
        have h62_0 : (hdr0[2]'h2_0).toNat + 62 = 64 + ((hdr0.getD 2 0#64).toNat - 2) := by
          rw [hspEq0]; exact h62_raw
        have h126_0 : (hdr0[2]'h2_0).toNat + 126 = 128 + ((hdr0.getD 2 0#64).toNat - 2) := by
          rw [hspEq0]; exact h126_raw
        have h190_0 : (hdr0[2]'h2_0).toNat + 190 = 192 + ((hdr0.getD 2 0#64).toNat - 2) := by
          rw [hspEq0]; exact h190_raw
        have h63_0 : (hdr0[2]'h2_0).toNat + 63 = 64 + ((hdr0.getD 2 0#64).toNat - 1) := by
          rw [hspEq0]; exact h63_raw
        have h127_0 : (hdr0[2]'h2_0).toNat + 127 = 128 + ((hdr0.getD 2 0#64).toNat - 1) := by
          rw [hspEq0]; exact h127_raw
        have h191_0 : (hdr0[2]'h2_0).toNat + 191 = 192 + ((hdr0.getD 2 0#64).toNat - 1) := by
          rw [hspEq0]; exact h191_raw
        have h1_0 : 1 < hdr0.length := hh0L ▸ by decide
        have hsp2m : (hdr0.getD 2 0#64).toNat - 2 < 64 :=
          Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) (by decide)) hspLe64
        have hsp1m : (hdr0.getD 2 0#64).toNat - 1 < 64 :=
          Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2)
            Nat.zero_lt_one) hspLe64
        have h62_lt : (hdr0[2]'h2_0).toNat + 62 < hdr0.length :=
          h62_0 ▸ hh0L ▸ Nat.lt_trans (Nat.add_lt_add_left hsp2m 64) (by decide)
        have h126_lt : (hdr0[2]'h2_0).toNat + 126 < hdr0.length :=
          h126_0 ▸ hh0L ▸ Nat.lt_trans (Nat.add_lt_add_left hsp2m 128) (by decide)
        have h190_lt : (hdr0[2]'h2_0).toNat + 190 < hdr0.length :=
          h190_0 ▸ hh0L ▸ Nat.lt_trans (Nat.add_lt_add_left hsp2m 192) (by decide)
        have h63_lt : (hdr0[2]'h2_0).toNat + 63 < hdr0.length :=
          h63_0 ▸ hh0L ▸ Nat.lt_trans (Nat.add_lt_add_left hsp1m 64) (by decide)
        have h127_lt : (hdr0[2]'h2_0).toNat + 127 < hdr0.length :=
          h127_0 ▸ hh0L ▸ Nat.lt_trans (Nat.add_lt_add_left hsp1m 128) (by decide)
        have h191_lt : (hdr0[2]'h2_0).toNat + 191 < hdr0.length :=
          h191_0 ▸ hh0L ▸ Nat.lt_trans (Nat.add_lt_add_left hsp1m 192) (by decide)
        have htt0 : (hdr0[1]'h1_0).toNat ≤ unit.toNat := by
          rw [bv64_getElem_getD0 hdr0 h1_0 rfl]; exact hwf0.2.2.2.2.2.1
        have hfitA : (hdr0[1]'h1_0).toNat + (hdr0[(hdr0[2]'h2_0).toNat + 126]'h126_lt).toNat ≤
            unit.toNat := int_fit_sub_le htt0 hcFitA
        have hfitAB : (hdr0[1]'h1_0).toNat + (hdr0[(hdr0[2]'h2_0).toNat + 126]'h126_lt).toNat +
            (hdr0[(hdr0[2]'h2_0).toNat + 127]'h127_lt).toNat ≤ unit.toNat := by
          omega
        generalize habDef : hdr0[(hdr0[2]'h2_0).toNat + 62]'h62_lt = abase
        generalize halDef : hdr0[(hdr0[2]'h2_0).toNat + 126]'h126_lt = alen
          at hfitA hfitAB ⊢
        generalize haiDef : hdr0[(hdr0[2]'h2_0).toNat + 190]'h190_lt = aid
        generalize hbbDef : hdr0[(hdr0[2]'h2_0).toNat + 63]'h63_lt = bbase
        generalize hblDef : hdr0[(hdr0[2]'h2_0).toNat + 127]'h127_lt = blen at hfitAB ⊢
        generalize hbiDef : hdr0[(hdr0[2]'h2_0).toNat + 191]'h191_lt = bid
        generalize httDef : hdr0[1]'h1_0 = ttop at htt0 hfitA hfitAB ⊢
        generalize hspV : hdr0[2]'h2_0 = sp
        have hspEq : sp = hdr0.getD 2 0#64 := hspV.symm.trans hspEq0
        have hspLeL : sp.toNat ≤ 64 := by rw [hspEq]; exact hspLe64
        have hsp2L : 2 ≤ sp.toNat := by rw [hspEq]; exact hsp2
        have habEq : abase = hdr0.getD (64 + ((hdr0.getD 2 0#64).toNat - 2)) 0#64 :=
          habDef.symm.trans (bv64_getElem_getD0 hdr0 h62_lt h62_0)
        have halEq : alen = hdr0.getD (128 + ((hdr0.getD 2 0#64).toNat - 2)) 0#64 :=
          halDef.symm.trans (bv64_getElem_getD0 hdr0 h126_lt h126_0)
        have haiEq : aid = hdr0.getD (192 + ((hdr0.getD 2 0#64).toNat - 2)) 0#64 :=
          haiDef.symm.trans (bv64_getElem_getD0 hdr0 h190_lt h190_0)
        have hbbEq : bbase = hdr0.getD (64 + ((hdr0.getD 2 0#64).toNat - 1)) 0#64 :=
          hbbDef.symm.trans (bv64_getElem_getD0 hdr0 h63_lt h63_0)
        have hblEq : blen = hdr0.getD (128 + ((hdr0.getD 2 0#64).toNat - 1)) 0#64 :=
          hblDef.symm.trans (bv64_getElem_getD0 hdr0 h127_lt h127_0)
        have hbiEq : bid = hdr0.getD (192 + ((hdr0.getD 2 0#64).toNat - 1)) 0#64 :=
          hbiDef.symm.trans (bv64_getElem_getD0 hdr0 h191_lt h191_0)
        have httEq : ttop = hdr0.getD 1 0#64 :=
          httDef.symm.trans (bv64_getElem_getD0 hdr0 h1_0 rfl)
        have habBnd : abase.toNat + alen.toNat ≤ ttop.toNat := by
          rw [habEq, halEq, httEq]
          exact (hwf0.2.2.2.2.2.2.2.2.2.2.1 ((hdr0.getD 2 0#64).toNat - 2)
            (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) (by decide))).1
        have hbbBnd : bbase.toNat + blen.toNat ≤ ttop.toNat := by
          rw [hbbEq, hblEq, httEq]
          exact (hwf0.2.2.2.2.2.2.2.2.2.2.1 ((hdr0.getD 2 0#64).toNat - 1)
            (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) Nat.zero_lt_one)).1
        have hwm0 := hreH hdr0 mem hh0L hsepH
        have hbctx : IntAddSubBodyCtx work unit neg_b abase alen aid bbase blen bid ttop sp
            hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0 R Q :=
          ⟨hpL, htm0L, htc0L, hbp0L, hu64, hu58, hwf0, hideal0, hsp2, hspLe64, hspEq,
           habEq, halEq, haiEq, hbbEq, hblEq, hbiEq, httEq,
           hfitAB, habBnd, hbbBnd, hQ⟩
        -- Loop 1: copy `a` terms (`i < alen`) to `tmon/tcoef[ttop + i]`
        obtain ⟨_, _, _, _, Rtc0, hsepTC0, hreTC0⟩ := intWorkMem_split_tmc hwm0
        clear hwm0 hsepH habDef halDef haiDef hbbDef hblDef hbiDef httDef hspV hcSp hcFitA hc
          hspEq0 hspLe0 h62_0 h126_0 h190_0 h63_0 h127_0 h191_0 h1_0 h2_0 h62_lt h126_lt h190_lt
          h63_lt h127_lt h191_lt h62_raw h126_raw h190_raw h63_raw h127_raw h191_raw htt0 hfitA
          hpL hbp0L hwf0 hideal0 hreH hQ hsp2 hspLe64 hspEq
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
          (fun _ _ => ?_) (fun _ ((i : BitVec 64), ()) ml hinv1 ih1 => ?_)
        · sym =>
            fsteps
            tactic =>
              exact ⟨tm0, tc0, htm0L, htc0L, hsepTC0, Nat.zero_le _, rfl, rfl,
                fun _ hu => absurd hu (Nat.not_lt_zero _)⟩
        · rcases hinv1 with ⟨tm1, tc1, htm1L, htc1L, hsep1, hile, htm1P, htc1P, hcopyA⟩
          sym =>
            fsteps
            · -- `i < alen`
              tactic => exact bv64_dec_measure hc
            · tactic =>
                rename_i _ tm1' htm1' _ _ m2 tc1' htc1' _ hm2
                exact int_addsub_loop1_step_pure htm0L htc0L htm1L htc1L hu58
                  (int_le_of_add_le hfitAB) habBnd hc htm1P htc1P hcopyA htm1' htc1'
                  (ops_sep_assoc_l3 hm2)
            · -- `i ≥ alen`: start Loop 2 (`j < blen`)
              tactic =>
                have hiEq : i.toNat = alen.toNat := Nat.le_antisymm hile (Nat.not_lt.mp hc)
                rw [hiEq] at hcopyA
                rw [← intPtrTcoef_eq_c0, ← intPtrTmon_eq_c0] at hsep1
                have hwm1 := hreTC0 tm1 tc1 ml htm1L htc1L hsep1
                have hpsA := addsub_polySlice_copy_eq htm1L htc1L htm0L htc0L
                  (int_le_of_add_le hfitAB) habBnd hcopyA
                clear hsep1 hsepTC0 hreTC0 ih1
                refine wp_loop_inv (ts := [i64])
                  (fun (j, ()) ml2 =>
                    IntAddSubLoop2Inv work unit neg_b abase alen bbase blen ttop
                      hdr0 pool tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 tm1 tc1 R j ml2)
                  (fun (j, ()) _ => blen.toNat - j.toNat)
                  (fun _ _ => ?_) (fun _ ((j : BitVec 64), ()) ml2 hinv2 ih2 => ?_)
                · sym =>
                    fsteps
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
                    fstep
                    fstep
                    · -- `j < blen`
                      ftactic =>
                        have hjlt : j.toNat < blen.toNat := hc
                        have hbb_u :=
                          Nat.le_trans hbbBnd (int_le_of_add_le (int_le_of_add_le hfitAB))
                        have hbbjLtM : bbase.toNat + j.toNat < tm2.length :=
                          int_idx_lt hbb_u hjlt htm2L
                        have hbbjLtC : bbase.toNat + j.toNat < tc2.length :=
                          int_idx_lt hbb_u hjlt htc2L
                      fsteps_nogrp
                      · -- `neg_b != 0`: call `crp_int_neg`, store `tcoef[ttop + alen + j] = nc`
                        ftactic =>
                          rename_i mS1 tm2' htm2' _ hmS1
                          have hnegNe : neg_b ≠ 0#64 := hc
                          obtain ⟨htm2'Eq, htm2'L, hwmCall, hcLoadEq, hcvCall, hvalJ, hbL1, hbL2⟩ :=
                            int_addsub_loop2_src_b htm0L htc0L htm2L htc2L hjlt hbctx hl2ctx
                              htm2' hmS1
                        fcall hIntNeg using hwmCall
                        rename_i nc hdr1 bnPool1 bnOut1 m1 hhdr1Oth hb1_1 hb1_2 hb1Pref hnegP
                        fsteps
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
                            dsimp only
                          fsteps
                          · tactic => exact bv64_dec_measure hjlt
                          · tactic =>
                              rename_i m2 tc2' htc2' _ hm2
                              rw [← intPtrTcoef_eq_c0, ← intPtrTmon_eq_c0] at hm2
                              exact int_addsub_loop2_neg_wrap htm0L htc0L htm2L htc2L htm2'L hbp1L
                                hjlt hnegNe hbctx hl2ctx hreTC3 hhdr1Oth hb1_1 hb1_2 hb1Pref
                                hncV hcLoadEq hvalJ hncVal htm2'Eq htc2' (ops_sep_assoc_l3 hm2)
                      · -- `neg_b == 0`: copy `tcoef[bbase + j]` directly
                        tactic => exact bv64_dec_measure hjlt
                      · tactic =>
                          rename_i _ tm2' htm2' _ _ m2 tc2' htc2' _ hm2
                          exact int_addsub_loop2_pos_wrap htm0L htc0L htm2L htc2L hjlt hc hbctx
                            hl2ctx htm2' htc2'
                            (by
                              rw [intPtrTmon_eq_c0, intPtrTcoef_eq_c0]
                              exact ops_sep_assoc_l3 hm2)
                    · -- `j ≥ blen`: call `crp_int_combine(work, unit, ttop, alen + blen)`
                      fsteps
                      ftactic =>
                        have hjEq : j.toNat = blen.toNat := Nat.le_antisymm hjle (Nat.not_lt.mp hc)
                        obtain ⟨hwmL, habSum, hmtopLe, hbL1, hbL2, _, hcombValid⟩ :=
                          int_addsub_comb_pre htm2L htc2L hjEq hbctx hl2ctx hsepTC2
                        clear ih2 hsepTC2
                      fcall hCombine using hwmL
                      rename_i kp1 hdrC tmon' tcoef' tmpM' tmpC' ix' ix2' bnPoolC bnAC bnBC bnOutC
                          mC
                        hhdrCOth hbC1 hbC2 hbCPref htmCPref htcCPref hcombP
                      fsteps
                      · tactic =>
                          exact hbctx.hQ 0#64 hdrC tmon' tcoef' tmpM' tmpC' ix' ix2' bnPoolC bnAC
                              bnBC bnOutC
                            mC hm (fun h => absurd rfl h)
                      · ftactic =>
                          obtain ⟨hkp1Ge1, hkLe, hvOut, hcombDen⟩ := hcombP hc
                          obtain ⟨hhCL, _, htm'L, htc'L, hbpCL, _, _, RhdrC, hsepHC, hreHC⟩ :=
                            intWorkMem_split_hdr hm
                          clear hm hwmL
                        fsteps
                        tactic =>
                          rename_i _ h1 hh1 _ _ _ h2 hh2 _ _ _ h3 hh3 _ _ _ h4 hh4 _ _ mF h5 hh5 _
                              hmF
                          exact int_addsub_comb_post hhCL htm0L htc0L htm2L htc2L htm'L htc'L hbpCL
                            hmtopLe hjEq habSum hkp1Ge1 hkLe hbctx hl2ctx hreHC hhdrCOth hbC1 hbC2
                            hbCPref htmCPref htcCPref hvOut hcombDen hh1 hh2 hh3 hh4 hh5 hmF

end LeanQbe.T.Examples.GrindCheckers.CommRing
