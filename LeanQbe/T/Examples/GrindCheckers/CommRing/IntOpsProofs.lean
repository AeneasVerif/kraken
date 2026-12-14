/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntCombineProofs
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# `GrindCheckers.CommRing.IntOpsProofs`: Profile B Neg / AddSub WP Proofs

Proves (`<= std3`, `0` sorry):
* `crp_int_op_neg_wp`, `crp_int_op_addsub_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Lightweight Arithmetic & `polySlice` Helpers -/

private theorem int_lt_2p64 {u k : Nat} (hu : 2048 + 16 * u < 2 ^ 58) (hk : k ≤ u) :
    k < 2 ^ 64 := by
  have h1 : k ≤ 16 * u := Nat.le_trans hk (Nat.le_mul_of_pos_left u (by decide))
  exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.le_add_left _ _)) hu) (by decide)

private theorem int_fit_sub_le {unit ttop len : BitVec 64}
    (htt : ttop.toNat ≤ unit.toNat) (hc : len.toNat ≤ (unit - ttop).toNat) :
    ttop.toNat + len.toNat ≤ unit.toNat := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr htt)] at hc
  exact Nat.le_trans (Nat.add_le_add_left hc ttop.toNat)
    (Nat.le_of_eq (Nat.add_sub_of_le htt))

private theorem int_fit_sub2_le {unit ttop alen blen : BitVec 64}
    (hfitA : ttop.toNat + alen.toNat ≤ unit.toNat)
    (hc : blen.toNat ≤ (unit - ttop - alen).toNat) :
    ttop.toNat + alen.toNat + blen.toNat ≤ unit.toNat := by
  have htt := le_of_add_le_left hfitA
  have h1 : (unit - ttop).toNat = unit.toNat - ttop.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr htt)
  have hal : alen.toNat ≤ unit.toNat - ttop.toNat := Nat.le_sub_of_add_le' hfitA
  have h2 : (unit - ttop - alen).toNat = unit.toNat - ttop.toNat - alen.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (h1.symm ▸ hal)), h1]
  rw [h2] at hc
  have h3 := Nat.le_trans (Nat.add_le_add_left hc alen.toNat) (Nat.le_of_eq (Nat.add_sub_of_le hal))
  rw [Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_left h3 ttop.toNat) (Nat.le_of_eq (Nat.add_sub_of_le htt))

private theorem int_sub2_succ {n : Nat} (h : 2 ≤ n) : n - 2 + 1 = n - 1 := by
  have h1 : 1 ≤ n - 1 := Nat.le_sub_of_add_le h
  rw [show n - 2 = n - 1 - 1 from (Nat.sub_sub n 1 1).symm, Nat.sub_add_cancel h1]

private theorem nat_lt_of_add_succ_le {a j n : Nat} (h : a + (j + 1) ≤ n) : a + j < n := by
  rw [← Nat.add_assoc] at h; exact h

private theorem nat_add_succ_le_of_lt {a j n : Nat} (h : a + j < n) : a + (j + 1) ≤ n := by
  rw [← Nat.add_assoc]; exact h

private theorem int_polySlice_termsValid {pool bnPool tm tc : List (BitVec 64)}
    {mtop btop base len : Nat}
    (htm : base + len ≤ tm.length) (htc : base + len ≤ tc.length)
    (hv : ∀ u < len, MonValid pool mtop (tm.getD (base + u) 0#64).toNat ∧
      CoefValid bnPool btop (tc.getD (base + u) 0#64)) :
    TermsValidB pool mtop bnPool btop (polySlice tm tc base len) := by
  intro t ht; rw [List.mem_iff_getElem] at ht; rcases ht with ⟨u, hu, rfl⟩
  have hlen := polySlice_length tm tc base len htm htc
  have hul : u < len := hlen ▸ hu
  rw [polySlice_getElem tm tc base len u hul htm htc,
    bv64_getElem_getD0 tm (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hul base) htm) rfl,
    bv64_getElem_getD0 tc (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hul base) htc) rfl]
  exact hv u hul

private theorem int_polySlice_set_succ {tm tc : List (BitVec 64)} {dst j : Nat}
    {vm vc : BitVec 64} (htm : dst + (j + 1) ≤ tm.length) (htc : dst + (j + 1) ≤ tc.length) :
    polySlice (tm.set (dst + j) vm) (tc.set (dst + j) vc) dst (j + 1) =
      polySlice tm tc dst j ++ [(vm, vc)] := by
  have htm' : dst + (j + 1) ≤ (tm.set (dst + j) vm).length := by rw [List.length_set]; exact htm
  have htc' : dst + (j + 1) ≤ (tc.set (dst + j) vc).length := by rw [List.length_set]; exact htc
  have hs := polySlice_succ (tm.set (dst + j) vm) (tc.set (dst + j) vc) dst j htm' htc'
  have htmJ := nat_lt_of_add_succ_le htm
  have htcJ := nat_lt_of_add_succ_le htc
  rw [List.getElem_set_self (by rw [List.length_set]; exact htmJ),
    List.getElem_set_self (by rw [List.length_set]; exact htcJ)] at hs
  rw [hs, polySlice_prefix (bv64_take_set_ge tm (dst + j) _ _ (Nat.le_refl _))
    (bv64_take_set_ge tc (dst + j) _ _ (Nat.le_refl _)) (Nat.le_refl _)
    (Nat.le_of_lt htmJ) (by rw [List.length_set]; exact Nat.le_of_lt htmJ)
    (Nat.le_of_lt htcJ) (by rw [List.length_set]; exact Nat.le_of_lt htcJ)]

private theorem int_polySlice_succ_getD {tm tc : List (BitVec 64)} {base j : Nat}
    (htm : base + (j + 1) ≤ tm.length) (htc : base + (j + 1) ≤ tc.length) :
    polySlice tm tc base (j + 1) =
      polySlice tm tc base j ++ [(tm.getD (base + j) 0#64, tc.getD (base + j) 0#64)] := by
  have hs := polySlice_succ tm tc base j htm htc
  rwa [bv64_getElem_getD0 tm (nat_lt_of_add_succ_le htm) rfl,
    bv64_getElem_getD0 tc (nat_lt_of_add_succ_le htc) rfl] at hs

private theorem int_addsub_step_den
    {pool tm0 tc0 bnPool0 tm2 tc2 bnPoolL bnPool1 : List (BitVec 64)}
    {mtop btopL btop1 dst bbase j : Nat} {cNew neg_b : BitVec 64}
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
  have htv2 := int_polySlice_termsValid
    (Nat.le_of_lt (nat_lt_of_add_succ_le htm2L))
    (Nat.le_of_lt (nat_lt_of_add_succ_le htc2L)) hv2
  rw [int_polySlice_set_succ htm2L htc2L, int_polySlice_succ_getD htm0L htc0L,
    polyDenB_append, polyDenB_append,
    (polyDenB_prefix ctx rfl (Nat.le_refl _) hmtop hb1Pref hbLe hbp1L htv2).2, hden2 ctx]
  simp only [polyDenB, AddCommMonoid.add_zero]
  rw [hcNew]
  split
  · rw [zsmul_neg_eq, AddCommGroup.neg_add]
  · rfl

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
  have htm2L' : ttop + alen + blen ≤ tm2.length := Nat.add_assoc ttop alen blen ▸ htm2L
  have htc2L' : ttop + alen + blen ≤ tc2.length := Nat.add_assoc ttop alen blen ▸ htc2L
  have htm2A := le_of_add_le_left htm2L'
  have htc2A := le_of_add_le_left htc2L'
  rw [polySlice_split tm2 tc2 ttop alen blen htm2L' htc2L', polyDenB_append]
  have hpsA2 : polySlice tm2 tc2 ttop alen = polySlice tm0 tc0 abase alen := by
    rw [polySlice_prefix htm2P htc2P (Nat.le_refl _) htm1L htm2A htc1L htc2A, hpsA]
  have htvA := int_polySlice_termsValid htm0L htc0L hvA
  rw [hpsA2, (polyDenB_prefix ctx rfl (Nat.le_refl _) hmtop hbPref hb1 hbpLL htvA).2, hden2 ctx]
  split
  · rw [AddCommGroup.sub_eq_add_neg]
  · rfl

/-! ## 2. Pure Postcondition Lemmas -/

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
    (hvLoop : ∀ u < alen.toNat,
      MonValid pool (hdr0.getD 0 0#64).toNat (tmL.getD (ttop.toNat + u) 0#64).toNat ∧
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
  rcases hwf0 with ⟨hm1, hmle, hp0, hbp1, hbp2, htt0, hspLe64, hnh, hns, hmV, hstk, hhyp, hstp⟩
  have hwf0 : IntStateWf unit hdr0 pool tm0 tc0 bnPool0 :=
    ⟨hm1, hmle, hp0, hbp1, hbp2, htt0, hspLe64, hnh, hns, hmV, hstk, hhyp, hstp⟩
  have hsp1m : sp.toNat - 1 < 64 := Nat.lt_of_lt_of_le (Nat.sub_lt hsp1 Nat.zero_lt_one) hspLe64
  have hsp1_s : (sp.toNat - 1) + 1 = sp.toNat := Nat.sub_add_cancel hsp1
  obtain ⟨⟨hg0, hg3, hg4, hgHyp, hgStp⟩, h3_7, h3_1raw, hg2, h3_64, h3_128, hg192, hgStk⟩ :=
    hdr_set3_neg_slots (hdr := hdr0) (hdrL := hdrL) (sp1 := sp.toNat - 1)
      (v1 := ttop + alen) (v2 := ttop) (v3 := alen) hhLL hsp1m hhdrOth
  have h3_1 : (h3.getD 1 0#64).toNat = ttop.toNat + alen.toNat := by
    rw [h3_1raw, bv64_add_toNat _ _ (int_lt_2p64 hu58 hfitT)]
  have hwfF : IntStateWf unit h3 pool tmL tcL bnPoolL := by
    refine ⟨hg0 ▸ hm1, hg0 ▸ hmle, hp0, h3_7 ▸ Nat.le_trans hbp1 hb1, h3_7 ▸ hb2,
      h3_1 ▸ hfitT, hg2 ▸ hspLe64, hg3 ▸ hnh, hg4 ▸ hns,
      fun k hk => ?_, fun s hs => ?_, fun h hh => ?_, fun t ht => ?_⟩
    · rw [h3_1] at hk; rw [hg0, h3_7]
      have htt_u := le_of_add_le_left hfitT
      by_cases hkt : k < ttop.toNat
      · rw [list_getD_prefix 0#64 htmPref hkt (htm0L ▸ htt_u) (htmLL ▸ htt_u),
            list_getD_prefix 0#64 htcPref hkt (htc0L ▸ htt_u) (htcLL ▸ htt_u)]
        have h := hmV k (httEq ▸ hkt)
        exact ⟨h.1, (coefValid_prefix hbPref hb1 (hbpLL ▸ hb2) h.2).1⟩
      · have hkt_ge := Nat.not_lt.mp hkt
        have h := hvLoop (k - ttop.toNat) (Nat.sub_lt_left_of_lt_add hkt_ge hk)
        rwa [Nat.add_sub_of_le hkt_ge] at h
    · rw [hg2] at hs; rw [h3_1]
      by_cases hst : s < sp.toNat - 1
      · obtain ⟨a, b, c⟩ := hgStk s hst; rw [a, b, c]
        have h := hstk s hs
        exact ⟨Nat.le_trans (httEq.symm ▸ h.1) (Nat.le_add_right _ _), h.2⟩
      · rw [eq_of_lt_succ_not_lt (hsp1_s.symm ▸ hs) hst, h3_64, h3_128, hg192 _ hsp1m]
        exact ⟨Nat.le_refl _, (hstk (sp.toNat - 1) (Nat.sub_lt hsp1 Nat.zero_lt_one)).2⟩
    · rw [hg3] at hh; obtain ⟨a, b⟩ := hgHyp h; rw [h3_1, a, b]
      exact Nat.le_trans (httEq.symm ▸ hhyp h hh) (Nat.le_add_right _ _)
    · rw [hg4] at ht; obtain ⟨a, b⟩ := hgStp t; rw [h3_1, a, b]
      exact Nat.le_trans (httEq.symm ▸ hstp t ht) (Nat.le_add_right _ _)
  have hextF : IntExtends hdr0 pool tm0 tc0 bnPool0 h3 pool tmL tcL bnPoolL :=
    ⟨hg0 ▸ Nat.le_refl _, by rw [h3_1, httEq]; exact Nat.le_add_right _ _,
      h3_7 ▸ hb1, rfl, httEq ▸ htmPref, httEq ▸ htcPref, hbPref,
      hg3, hg4 ▸ Nat.le_refl _, fun h _ => hgHyp h, fun t _ => hgStp t⟩
  have hidealF : IntIdealSound h3 pool tmL tcL bnPoolL := by
    intro α _ ctx hhypsF
    have hhyps0 : ∀ h < (hdr0.getD 3 0#64).toNat,
        intHypDen ctx hdr0 pool tm0 tc0 bnPool0 h = 0 := fun h hh => by
      rw [← intExtends_hypDen hwf0 hpL hpL htm0L htmLL htc0L htcLL hbp0L hbpLL hextF hwfF hh ctx]
      exact hhypsF h (hg3.symm ▸ hh)
    have hb0 := hideal0 ctx hhyps0
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hg2] at hs; rw [hg192 s (Nat.lt_of_lt_of_le hs hspLe64)] at hid
      by_cases hst : s < sp.toNat - 1
      · obtain ⟨a, b, _⟩ := hgStk s hst
        rw [intExtends_stkDen hwf0 hpL hpL htm0L htmLL htc0L htcLL hbp0L hbpLL hextF hwfF hs
          a b ctx]
        exact hb0.1 s hs hid
      · rw [eq_of_lt_succ_not_lt (hsp1_s.symm ▸ hs) hst] at hid ⊢
        have hz0 := hb0.1 (sp.toNat - 1) (Nat.sub_lt hsp1 Nat.zero_lt_one) hid
        unfold intStkDen; rw [h3_64, h3_128, hdenLoop ctx, habEq, halEq]
        change - intStkDen ctx hdr0 pool tm0 tc0 bnPool0 (sp.toNat - 1) = 0
        rw [hz0, AddCommGroup.neg_zero]
    · rw [hg4] at ht
      rw [intExtends_stepDen hwf0 hpL hpL htm0L htmLL htc0L htcLL hbp0L hbpLL hextF hwfF ht ctx]
      exact hb0.2 t ht
  exact ⟨hwfF, hidealF, hextF, hg2, hg4, hgStk,
    fun ctx => by unfold intStkDen; rw [h3_64, h3_128, hdenLoop ctx, habEq, halEq]⟩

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
    (hvOut : ∀ j < k.toNat,
      MonValid pool (hdr0.getD 0 0#64).toNat (tmon'.getD (ttop.toNat + j) 0#64).toNat ∧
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
  rcases hwf0 with ⟨hm1, hmle, hp0, hbp1, hbp2, htt0, hspLe64, hnh, hns, hmV, hstk, hhyp, hstp⟩
  have hwf0 : IntStateWf unit hdr0 pool tm0 tc0 bnPool0 :=
    ⟨hm1, hmle, hp0, hbp1, hbp2, htt0, hspLe64, hnh, hns, hmV, hstk, hhyp, hstp⟩
  have hspPos : 0 < sp.toNat := Nat.lt_of_lt_of_le (by decide) hsp2
  have hsp2Lt : sp.toNat - 2 < sp.toNat := Nat.sub_lt hspPos (by decide)
  have hsp1Lt : sp.toNat - 1 < sp.toNat := Nat.sub_lt hspPos Nat.zero_lt_one
  have hsp2m : sp.toNat - 2 < 64 := Nat.lt_of_lt_of_le hsp2Lt hspLe64
  have hsp2_s : (sp.toNat - 2) + 1 = sp.toNat - 1 := int_sub2_succ hsp2
  have hband := bv64_band_ideal_eq1 (haiEq ▸ (hstk _ hsp2Lt).2) (hbiEq ▸ (hstk _ hsp1Lt).2)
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
    refine ⟨hg0 ▸ hm1, hg0 ▸ hmle, hp0, h5_7 ▸ Nat.le_trans hbp1 hb1, h5_7 ▸ hb2,
      h5_1 ▸ hfitK, h5_2 ▸ Nat.le_trans (Nat.sub_le _ _) hspLe64, hg3 ▸ hnh, hg4 ▸ hns,
      fun u hu => ?_, fun s hs => ?_, fun h hh => ?_, fun t ht => ?_⟩
    · rw [h5_1] at hu; rw [hg0, h5_7]
      have htt_u := le_of_add_le_left hfitK
      by_cases hut : u < ttop.toNat
      · rw [list_getD_prefix 0#64 htmPref hut (htm0L ▸ htt_u) (htm'L ▸ htt_u),
            list_getD_prefix 0#64 htcPref hut (htc0L ▸ htt_u) (htc'L ▸ htt_u)]
        have h := hmV u (httEq ▸ hut)
        exact ⟨h.1, (coefValid_prefix hbPref hb1 (hbpCL ▸ hb2) h.2).1⟩
      · have hut_ge := Nat.not_lt.mp hut
        have h := hvOut (u - ttop.toNat) (Nat.sub_lt_left_of_lt_add hut_ge hu)
        rwa [Nat.add_sub_of_le hut_ge] at h
    · rw [h5_2] at hs; rw [h5_1]
      by_cases hst : s < sp.toNat - 2
      · obtain ⟨a, b, c⟩ := hgStk s hst; rw [a, b, c]
        have h := hstk s (Nat.lt_trans hst hsp2Lt)
        exact ⟨Nat.le_trans (httEq.symm ▸ h.1) (Nat.le_add_right _ _), h.2⟩
      · rw [eq_of_lt_succ_not_lt (hsp2_s ▸ hs) hst, h5_64, h5_128, h5_192]
        exact ⟨Nat.le_refl _, hband.1⟩
    · rw [hg3] at hh; obtain ⟨a, b⟩ := hgHyp h; rw [h5_1, a, b]
      exact Nat.le_trans (httEq.symm ▸ hhyp h hh) (Nat.le_add_right _ _)
    · rw [hg4] at ht; obtain ⟨a, b⟩ := hgStp t; rw [h5_1, a, b]
      exact Nat.le_trans (httEq.symm ▸ hstp t ht) (Nat.le_add_right _ _)
  have hextF : IntExtends hdr0 pool tm0 tc0 bnPool0 h5 pool tmon' tcoef' bnPoolC :=
    ⟨hg0 ▸ Nat.le_refl _, by rw [h5_1, httEq]; exact Nat.le_add_right _ _,
      h5_7 ▸ hb1, rfl, httEq ▸ htmPref, httEq ▸ htcPref, hbPref,
      hg3, hg4 ▸ Nat.le_refl _, fun h _ => hgHyp h, fun t _ => hgStp t⟩
  have htopDen : ∀ {α : Type} [CommRing α] (ctx : Context α),
      intStkDen ctx h5 pool tmon' tcoef' bnPoolC (sp.toNat - 2) =
        if neg_b ≠ 0#64 then
          intStkDen ctx hdr0 pool tm0 tc0 bnPool0 (sp.toNat - 2) -
            intStkDen ctx hdr0 pool tm0 tc0 bnPool0 (sp.toNat - 1)
        else
          intStkDen ctx hdr0 pool tm0 tc0 bnPool0 (sp.toNat - 2) +
            intStkDen ctx hdr0 pool tm0 tc0 bnPool0 (sp.toNat - 1) := by
    intro α _ ctx; unfold intStkDen
    rw [h5_64, h5_128, hcombDen ctx, hpreDen ctx, habEq, halEq, hbbEq, hblEq]
  have hidealF : IntIdealSound h5 pool tmon' tcoef' bnPoolC := by
    intro α _ ctx hhypsF
    have hhyps0 : ∀ h < (hdr0.getD 3 0#64).toNat,
        intHypDen ctx hdr0 pool tm0 tc0 bnPool0 h = 0 := fun h hh => by
      rw [← intExtends_hypDen hwf0 hpL hpL htm0L htm'L htc0L htc'L hbp0L hbpCL hextF hwfF hh ctx]
      exact hhypsF h (hg3.symm ▸ hh)
    have hb0 := hideal0 ctx hhyps0
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [h5_2] at hs
      by_cases hst : s < sp.toNat - 2
      · obtain ⟨a, b, c⟩ := hgStk s hst; rw [c] at hid
        have hs' := Nat.lt_trans hs hsp1Lt
        rw [intExtends_stkDen hwf0 hpL hpL htm0L htm'L htc0L htc'L hbp0L hbpCL hextF hwfF
          hs' a b ctx]
        exact hb0.1 s hs' hid
      · rw [eq_of_lt_succ_not_lt (hsp2_s ▸ hs) hst] at hid ⊢
        rw [h5_192] at hid; obtain ⟨ha1, hb1'⟩ := hband.2.mp hid
        have hza := hb0.1 (sp.toNat - 2) hsp2Lt (haiEq.symm ▸ ha1)
        have hzb := hb0.1 (sp.toNat - 1) hsp1Lt (hbiEq.symm ▸ hb1')
        rw [htopDen ctx, hza, hzb]
        split
        · rw [AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_zero, AddCommMonoid.add_zero]
        · rw [AddCommMonoid.add_zero]
    · rw [hg4] at ht
      rw [intExtends_stepDen hwf0 hpL hpL htm0L htm'L htc0L htc'L hbp0L hbpCL hextF hwfF ht ctx]
      exact hb0.2 t ht
  exact ⟨hwfF, hidealF, hextF, h5_2, hg4, hgStk, htopDen⟩

/-! ## 3. Loop Invariants & `crp_int_op_neg_wp` -/

private def negLoopInv (work unit : BitVec 64)
    (hdr0 pool tm0 tc0 tmpM tmpC ix ix2 bnPool0 bnA bnB : List (BitVec 64))
    (R : Mem 64 → Prop) (abase alen ttop i : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ hdrL tmL tcL bnPoolL bnOutL : List (BitVec 64),
    (IntWorkMem work unit.toNat hdrL pool tmL tcL tmpM tmpC ix ix2
      bnPoolL bnA bnB bnOutL ⋆ R) ml ∧
    (∀ u, u ≠ 7 → hdrL.getD u 0#64 = hdr0.getD u 0#64) ∧
    (hdr0.getD 7 0#64).toNat ≤ (hdrL.getD 7 0#64).toNat ∧
    (hdrL.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
    bnPoolL.take (hdr0.getD 7 0#64).toNat = bnPool0.take (hdr0.getD 7 0#64).toNat ∧
    tmL.take ttop.toNat = tm0.take ttop.toNat ∧ tcL.take ttop.toNat = tc0.take ttop.toNat ∧
    i.toNat ≤ alen.toNat ∧
    (∀ u < i.toNat, MonValid pool (hdr0.getD 0 0#64).toNat (tmL.getD (ttop.toNat + u) 0#64).toNat ∧
      CoefValid bnPoolL (hdrL.getD 7 0#64).toNat (tcL.getD (ttop.toNat + u) 0#64)) ∧
    (∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool bnPoolL (polySlice tmL tcL ttop.toNat i.toNat) =
        - polyDenB ctx pool bnPool0 (polySlice tm0 tc0 abase.toNat i.toNat))

/-- `crp_int_op_neg` satisfies `intOpNegSpec`. -/
public theorem crp_int_op_neg_wp (Γ : Env) (hIntNeg : Γ.Has "crp_int_neg" intNegSpec) :
    ∀ xs m Q X, intOpNegSpec xs m Q X → Func.wp Γ crp_int_op_neg_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨hdr0, pool, tm0, tc0, tmpM, tmpC, ix, ix2, bnPool0, bnA, bnB, bnOut0, R,
      hm, hwf0, hideal0, hQ⟩
  have hfail : Q (0#64, ()) mem :=
    hQ 0#64 hdr0 tm0 tc0 bnPool0 bnOut0 mem hm (fun h => absurd rfl h)
  obtain ⟨hh0L, hpL, htm0L, htc0L, hbp0L, _, hu58, Rhdr, hsepH, _⟩ := intWorkMem_split_hdr hm
  rcases hwf0 with ⟨hm1, hmle, hp0, hbp1, hbp2, htt0, hspLe0, hnh, hns, hmV0, hstk0, hhyp0, hstp0⟩
  have hwf0 : IntStateWf unit.toNat hdr0 pool tm0 tc0 bnPool0 :=
    ⟨hm1, hmle, hp0, hbp1, hbp2, htt0, hspLe0, hnh, hns, hmV0, hstk0, hhyp0, hstp0⟩
  have hh1 : 1 < hdr0.length := hh0L ▸ by decide
  have hh2 : 2 < hdr0.length := hh0L ▸ by decide
  have hspEq : hdr0[2]'hh2 = hdr0.getD 2 0#64 := bv64_getElem_getD0 hdr0 hh2 rfl
  have httEq : hdr0[1]'hh1 = hdr0.getD 1 0#64 := bv64_getElem_getD0 hdr0 hh1 rfl
  have huLt64 : unit.toNat < 2 ^ 64 := int_lt_2p64 hu58 (Nat.le_refl _)
  unfold Func.wp crp_int_op_neg_body; dsimp only [op1, op2]
  refine wp_mul_add (wp_load_array64 (i := 2) (addr_mul8_imm work 2) hh2 hsepH ?_)
  rw [hspEq]; generalize hspDef : hdr0.getD 2 0#64 = sp at hspLe0 ⊢
  refine wp_jnz_ult (fun _ => hfail) fun hsp1 => ?_
  dsimp only [Arg.val] at hsp1
  have hsp1m : sp.toNat - 1 < 64 := Nat.lt_of_lt_of_le (Nat.sub_lt hsp1 Nat.zero_lt_one) hspLe0
  have hhB : 64 + (sp.toNat - 1) < hdr0.length :=
    hh0L ▸ Nat.lt_trans (Nat.add_lt_add_left hsp1m 64) (by decide)
  have hhLv : 128 + (sp.toNat - 1) < hdr0.length :=
    hh0L ▸ Nat.lt_trans (Nat.add_lt_add_left hsp1m 128) (by decide)
  refine wp_add_sub_mul_add (wp_load_array64
    (addr_slot_sub work 64 1 sp (by decide) (by decide) hsp1 hspLe0) hhB hsepH ?_)
  refine wp_add_sub_mul_add (wp_load_array64
    (addr_slot_sub work 128 1 sp (by decide) (by decide) hsp1 hspLe0) hhLv hsepH ?_)
  refine wp_mul_add (wp_load_array64 (i := 1) (addr_mul8_imm work 1) hh1 hsepH ?_)
  rw [bv64_getElem_getD0 hdr0 hhB rfl, bv64_getElem_getD0 hdr0 hhLv rfl, httEq]
  generalize habEq : hdr0.getD (64 + (sp.toNat - 1)) 0#64 = abase
  generalize halEq : hdr0.getD (128 + (sp.toNat - 1)) 0#64 = alen
  generalize httDef : hdr0.getD 1 0#64 = ttop
  refine wp_step_sub_i64 (wp_jnz_ugt (fun _ => hfail) fun hcFit => ?_)
  dsimp only [Arg.val] at hcFit; clear hsepH
  have hfitT := int_fit_sub_le (httDef ▸ htt0) hcFit
  have habBnd : abase.toNat + alen.toNat ≤ ttop.toNat := by
    rw [← habEq, ← halEq, ← httDef, ← hspDef]
    exact (hstk0 _ (Nat.sub_lt (hspDef.symm ▸ hsp1) Nat.zero_lt_one)).1
  refine wp_mul_add (wp_step_mul_i64 (wp_mul_add (wp_mul_add ?_)))
  refine wp_loop_inv (ts := [i64])
    (fun x ml => negLoopInv work unit hdr0 pool tm0 tc0 tmpM tmpC ix ix2 bnPool0 bnA bnB R
      abase alen ttop x.1 ml)
    (fun x _ => alen.toNat - x.1.toNat)
    (fun J hJ => ?_) (fun J x ml hinv ih => ?_)
  · rw [wp_jump]; dsimp only [vals, Arg.val]
    refine hJ _ mem ⟨hdr0, tm0, tc0, bnPool0, bnOut0, hm, fun _ _ => rfl, Nat.le_refl _,
      hbp2, rfl, rfl, rfl, Nat.zero_le _, fun _ hu => absurd hu (Nat.not_lt_zero _), fun ctx => by
        simp only [show (0 : BitVec 64).toNat = 0 from rfl, polySlice_zero, polyDenB,
          AddCommGroup.neg_zero]⟩
  · rcases x with ⟨i, ⟨⟩⟩; dsimp only at hinv ih
    rcases hinv with ⟨hdrL, tmL, tcL, bnPoolL, bnOutL, hwmL, hhdrOth, hb1, hb2, hbPref,
      htmPref, htcPref, hile, hvLoop, hdenLoop⟩
    clear hm; dsimp only [Blocks.get_here]
    refine wp_jnz_ult (fun hilt => ?_) fun hige => ?_
    · dsimp only [Arg.val] at hilt
      obtain ⟨htmLL, htcLL, _, _, Rtc, hsepTC, _⟩ := intWorkMem_split_tmc hwmL
      have hbpLL : bnPoolL.length = 4 * unit.toNat := (intWorkMem_split_hdr hwmL).2.2.2.2.1
      have habi_tt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hilt _) habBnd
      have habiU := Nat.lt_of_lt_of_le habi_tt (le_of_add_le_left hfitT)
      have habi64 := Nat.lt_trans habiU huLt64
      have hsrcLtC : abase.toNat + i.toNat < tcL.length := htcLL ▸ habiU
      refine wp_add_mul_add ?_; dsimp only [Arg.val]
      refine wp_load_array64 (addr_add_mul8 (intPtrTcoef work unit) _ i habi64) hsrcLtC
        (sep2_2 hsepTC) ?_
      clear hsepTC
      have hcSrc : tcL[abase.toNat + i.toNat]'hsrcLtC = tc0.getD (abase.toNat + i.toNat) 0#64 :=
        (bv64_getElem_getD0 tcL hsrcLtC rfl).trans (list_getD_prefix 0#64 htcPref habi_tt
          (htc0L ▸ le_of_add_le_left hfitT) (htcLL ▸ le_of_add_le_left hfitT))
      have hcv0 := (hmV0 _ (httDef.symm ▸ habi_tt)).2
      have hcvP := coefValid_prefix hbPref hb1 (hbpLL ▸ hb2) hcv0
      refine call_step hIntNeg ⟨hdrL, pool, tmL, tcL, tmpM, tmpC, ix, ix2,
        bnPoolL, bnA, bnB, bnOutL, R, hwmL, Nat.le_trans hbp1 hb1, hb2,
        by dsimp only [Arg.val]; rw [hcSrc]; exact hcvP.1, ?_⟩
      intro nc hdr1 bnPool1 bnOut1 m1 hm1 hhdr1Oth hb1_1 hb1_2 hb1Pref hnegP
      dsimp only [vals, Tup.map, Arg.val] at hm1 hhdr1Oth hb1_1 hb1_2 hb1Pref hnegP ⊢
      refine wp_jnz_eq
        (fun _ => hQ 0#64 hdr1 tmL tcL bnPool1 bnOut1 m1 hm1 (fun h => absurd rfl h))
        fun hncNz => ?_
      dsimp only [Arg.val] at hncNz
      obtain ⟨hncV, hncVal⟩ := hnegP hncNz; rw [hcSrc, hcvP.2] at hncVal
      obtain ⟨_, _, _, _, Rtc1, hsepTC1, hreTC1⟩ := intWorkMem_split_tmc hm1
      have hbp1L : bnPool1.length = 4 * unit.toNat := (intWorkMem_split_hdr hm1).2.2.2.2.1
      clear hm1 hwmL
      have httiU := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hilt _) hfitT
      have htti64 := Nat.lt_trans httiU huLt64
      have hsrcLtM : abase.toNat + i.toNat < tmL.length := htmLL ▸ habiU
      refine wp_add_mul_add (wp_add_mul_add ?_); dsimp only [Arg.val]
      refine wp_load_array64 (addr_add_mul8 (intPtrTmon work unit) _ i habi64) hsrcLtM
        (sep2_1 hsepTC1) ?_
      refine wp_store_array64 (addr_add_mul8 (intPtrTmon work unit) _ i htti64) (htmLL ▸ httiU)
        (sep2_1 hsepTC1) fun m2 hm2 => ?_
      refine wp_add_mul_add ?_; dsimp only [Arg.val]
      refine wp_store_array64 (addr_add_mul8 (intPtrTcoef work unit) _ i htti64) (htcLL ▸ httiU)
        (sep2_2 (sep2_1_back hm2)) fun m3 hm3 => wp_step_add_i64 ?_
      rw [wp_jump]; dsimp only [vals, Arg.val] at hm3 ⊢
      have hmSrc : tmL[abase.toNat + i.toNat]'hsrcLtM = tm0.getD (abase.toNat + i.toNat) 0#64 :=
        (bv64_getElem_getD0 tmL hsrcLtM rfl).trans (list_getD_prefix 0#64 htmPref habi_tt
          (htm0L ▸ le_of_add_le_left hfitT) (htmLL ▸ le_of_add_le_left hfitT))
      have hi1 := Common.bv64_add1_toNat i (Nat.lt_of_le_of_lt
        (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) httiU)) huLt64)
      have hwm3 := hreTC1 _ _ m3 (len_set htmLL) (len_set htcLL) (sep2_2_back hm3)
      refine ih (i + 1, ()) m3 (Nat.sub_lt_sub_left hilt (hi1 ▸ Nat.lt_succ_self _))
        ⟨hdr1, _, _, bnPool1, bnOut1, hwm3, fun u hu => (hhdr1Oth u hu).trans (hhdrOth u hu),
          Nat.le_trans hb1 hb1_1, hb1_2, take_prefix_trans hb1 hbPref hb1Pref,
          by rw [bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htmPref,
          by rw [bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htcPref,
          hi1 ▸ hilt, fun u hu => ?_, fun ctx => ?_⟩
      · rw [hi1] at hu
        by_cases hui : u < i.toNat
        · rw [bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt (Nat.add_lt_add_left hui _)),
              bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt (Nat.add_lt_add_left hui _))]
          exact ⟨(hvLoop u hui).1,
            (coefValid_prefix hb1Pref hb1_1 (hbp1L ▸ hb1_2) (hvLoop u hui).2).1⟩
        · rw [eq_of_lt_succ_not_lt hu hui, bv64_getD_set_self _ _ _ (htmLL ▸ httiU),
            bv64_getD_set_self _ _ _ (htcLL ▸ httiU), hmSrc]
          exact ⟨(hmV0 _ (httDef.symm ▸ habi_tt)).1, hncV⟩
      · rw [hi1, hmSrc]
        have h1ne : (1#64 : BitVec 64) ≠ 0#64 := by decide
        have hstep := int_addsub_step_den (neg_b := 1#64) (hpL ▸ hmle)
          (htm0L ▸ nat_add_succ_le_of_lt habiU) (htc0L ▸ nat_add_succ_le_of_lt habiU)
          (htmLL ▸ nat_add_succ_le_of_lt httiU) (htcLL ▸ nat_add_succ_le_of_lt httiU)
          hb1Pref hb1_1 (hbp1L ▸ hb1_2) hvLoop
          (fun ctx => by rw [ite_eq_left_of_eq_true _ _ (eq_true h1ne)]; exact hdenLoop ctx)
          (by rw [ite_eq_left_of_eq_true _ _ (eq_true h1ne)]; exact hncVal) ctx
        rwa [ite_eq_left_of_eq_true _ _ (eq_true h1ne)] at hstep
    · dsimp only [Arg.val] at hige
      have hiEq := Nat.le_antisymm hile hige
      obtain ⟨hhLL, _, htmLL, htcLL, hbpLL, _, _, RhdrF, hsepHF, hreHF⟩ := intWorkMem_split_hdr hwmL
      clear hwmL
      refine wp_mul_add (wp_step_add_i64 (wp_store_array64 (addr_mul8_imm work 1)
        (hhLL ▸ by decide) hsepHF fun m1 hm1 => ?_))
      refine wp_add_sub_mul_add (wp_store_array64
        (addr_slot_sub work 64 1 sp (by decide) (by decide) hsp1 hspLe0)
        (set_lt (hhLL ▸ hh0L ▸ hhB)) hm1 fun m2 hm2 => ?_)
      refine wp_add_sub_mul_add (wp_store_array64
        (addr_slot_sub work 128 1 sp (by decide) (by decide) hsp1 hspLe0)
        (set_lt (set_lt (hhLL ▸ hh0L ▸ hhLv))) hm2 fun mF hmF => ?_)
      dsimp only [Arg.val] at hmF
      have hwmF := hreHF _ mF (len_set (len_set (len_set hhLL))) hmF
      rw [← hspDef] at hwmF
      have hpost := int_op_neg_post hhLL hpL htm0L htmLL htc0L htcLL hbp0L hbpLL hu58 hwf0 hideal0
        (hspDef.symm ▸ hsp1) (hspDef.symm ▸ habEq.symm) (hspDef.symm ▸ halEq.symm) httDef.symm
        hfitT hhdrOth hb1 hb2 hbPref htmPref htcPref
        (hiEq ▸ hvLoop) (fun ctx => hiEq ▸ hdenLoop ctx)
      exact hQ 1#64 _ tmL tcL bnPoolL bnOutL mF hwmF fun _ => ⟨hspDef.symm ▸ hsp1, hpost⟩

/-! ## 4. Loop Invariants & `crp_int_op_addsub_wp` -/

private def addSubCopyAInv (work unit : BitVec 64) (tm0 tc0 : List (BitVec 64))
    (Rtc0 : Mem 64 → Prop) (abase alen ttop i : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ tm1 tc1 : List (BitVec 64),
    tm1.length = unit.toNat ∧ tc1.length = unit.toNat ∧
    (array64 (intPtrTmon work unit) tm1 ⋆ array64 (intPtrTcoef work unit) tc1 ⋆ Rtc0) ml ∧
    i.toNat ≤ alen.toNat ∧
    tm1.take ttop.toNat = tm0.take ttop.toNat ∧ tc1.take ttop.toNat = tc0.take ttop.toNat ∧
    ∀ u < i.toNat, tm1.getD (ttop.toNat + u) 0#64 = tm0.getD (abase.toNat + u) 0#64 ∧
      tc1.getD (ttop.toNat + u) 0#64 = tc0.getD (abase.toNat + u) 0#64

private def addSubLoopBInv (work unit neg_b : BitVec 64)
    (hdr0 pool tm0 tc0 tm1 tc1 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 : List (BitVec 64))
    (R : Mem 64 → Prop) (dst0 bbase0 blen0 : Nat) (j : BitVec 64) (ml2 : Mem 64) : Prop :=
  ∃ hdrL tm2 tc2 bnPoolL bnOutL : List (BitVec 64),
    (IntWorkMem work unit.toNat hdrL pool tm2 tc2 tmpM0 tmpC0 ix0 ix20
      bnPoolL bnA0 bnB0 bnOutL ⋆ R) ml2 ∧
    (∀ u, u ≠ 7 → hdrL.getD u 0#64 = hdr0.getD u 0#64) ∧
    (hdr0.getD 7 0#64).toNat ≤ (hdrL.getD 7 0#64).toNat ∧
    (hdrL.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
    bnPoolL.take (hdr0.getD 7 0#64).toNat = bnPool0.take (hdr0.getD 7 0#64).toNat ∧
    tm2.take dst0 = tm1.take dst0 ∧ tc2.take dst0 = tc1.take dst0 ∧ j.toNat ≤ blen0 ∧
    (∀ u < j.toNat, MonValid pool (hdr0.getD 0 0#64).toNat (tm2.getD (dst0 + u) 0#64).toNat ∧
      CoefValid bnPoolL (hdrL.getD 7 0#64).toNat (tc2.getD (dst0 + u) 0#64)) ∧
    (∀ {α : Type} [CommRing α] (ctx : Context α),
      polyDenB ctx pool bnPoolL (polySlice tm2 tc2 dst0 j.toNat) =
        if neg_b ≠ 0#64 then - polyDenB ctx pool bnPool0 (polySlice tm0 tc0 bbase0 j.toNat)
        else polyDenB ctx pool bnPool0 (polySlice tm0 tc0 bbase0 j.toNat))

/-- `crp_int_op_addsub` satisfies `intOpAddSubSpec`. -/
public theorem crp_int_op_addsub_wp (Γ : Env)
    (hIntNeg : Γ.Has "crp_int_neg" intNegSpec)
    (hCombine : Γ.Has "crp_int_combine" intCombineSpec) :
    ∀ xs m Q X, intOpAddSubSpec xs m Q X → Func.wp Γ crp_int_op_addsub_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), (neg_b : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨hdr0, pool, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bnPool0, bnA0, bnB0, bnOut0,
      R, hm, hwf0, hideal0, hQ⟩
  have hfail : Q (0#64, ()) mem :=
    hQ 0#64 hdr0 tm0 tc0 tmpM0 tmpC0 ix0 ix20 bnPool0 bnA0 bnB0 bnOut0 mem hm
      (fun h => absurd rfl h)
  obtain ⟨hh0L, hpL, htm0L, htc0L, hbp0L, _, hu58, Rhdr, hsepH, _⟩ := intWorkMem_split_hdr hm
  rcases hwf0 with ⟨hm1, hmle, hp0, hbp1, hbp2, htt0, hspLe0, hnh, hns, hmV0, hstk0, hhyp0, hstp0⟩
  have hwf0 : IntStateWf unit.toNat hdr0 pool tm0 tc0 bnPool0 :=
    ⟨hm1, hmle, hp0, hbp1, hbp2, htt0, hspLe0, hnh, hns, hmV0, hstk0, hhyp0, hstp0⟩
  have hh1 : 1 < hdr0.length := hh0L ▸ by decide
  have hh2 : 2 < hdr0.length := hh0L ▸ by decide
  have hspEq : hdr0[2]'hh2 = hdr0.getD 2 0#64 := bv64_getElem_getD0 hdr0 hh2 rfl
  have httEq : hdr0[1]'hh1 = hdr0.getD 1 0#64 := bv64_getElem_getD0 hdr0 hh1 rfl
  have huLt64 : unit.toNat < 2 ^ 64 := int_lt_2p64 hu58 (Nat.le_refl _)
  unfold Func.wp crp_int_op_addsub_body; dsimp only [op1, op2]
  refine wp_mul_add (wp_load_array64 (i := 2) (addr_mul8_imm work 2) hh2 hsepH ?_)
  rw [hspEq]; generalize hspDef : hdr0.getD 2 0#64 = sp at hspLe0 ⊢
  refine wp_jnz_ult (fun _ => hfail) fun hsp2 => ?_
  dsimp only [Arg.val] at hsp2
  have hsp1 : 1 ≤ sp.toNat := Nat.le_trans (by decide) hsp2
  have hspPos : 0 < sp.toNat := Nat.lt_of_lt_of_le (by decide) hsp2
  have hsp2m : sp.toNat - 2 < 64 := Nat.lt_of_lt_of_le (Nat.sub_lt hspPos (by decide)) hspLe0
  have hsp1m : sp.toNat - 1 < 64 := Nat.lt_of_lt_of_le (Nat.sub_lt hsp1 Nat.zero_lt_one) hspLe0
  have hhAB : 64 + (sp.toNat - 2) < hdr0.length :=
    hh0L ▸ Nat.lt_trans (Nat.add_lt_add_left hsp2m 64) (by decide)
  have hhAL : 128 + (sp.toNat - 2) < hdr0.length :=
    hh0L ▸ Nat.lt_trans (Nat.add_lt_add_left hsp2m 128) (by decide)
  have hhAI : 192 + (sp.toNat - 2) < hdr0.length :=
    hh0L ▸ Nat.lt_trans (Nat.add_lt_add_left hsp2m 192) (by decide)
  have hhBB : 64 + (sp.toNat - 1) < hdr0.length :=
    hh0L ▸ Nat.lt_trans (Nat.add_lt_add_left hsp1m 64) (by decide)
  have hhBL : 128 + (sp.toNat - 1) < hdr0.length :=
    hh0L ▸ Nat.lt_trans (Nat.add_lt_add_left hsp1m 128) (by decide)
  have hhBI : 192 + (sp.toNat - 1) < hdr0.length :=
    hh0L ▸ Nat.lt_trans (Nat.add_lt_add_left hsp1m 192) (by decide)
  refine wp_add_sub_mul_add (wp_load_array64
    (addr_slot_sub work 64 2 sp (by decide) (by decide) hsp2 hspLe0) hhAB hsepH ?_)
  refine wp_add_sub_mul_add (wp_load_array64
    (addr_slot_sub work 128 2 sp (by decide) (by decide) hsp2 hspLe0) hhAL hsepH ?_)
  refine wp_add_sub_mul_add (wp_load_array64
    (addr_slot_sub work 192 2 sp (by decide) (by decide) hsp2 hspLe0) hhAI hsepH ?_)
  refine wp_add_sub_mul_add (wp_load_array64
    (addr_slot_sub work 64 1 sp (by decide) (by decide) hsp1 hspLe0) hhBB hsepH ?_)
  refine wp_add_sub_mul_add (wp_load_array64
    (addr_slot_sub work 128 1 sp (by decide) (by decide) hsp1 hspLe0) hhBL hsepH ?_)
  refine wp_add_sub_mul_add (wp_load_array64
    (addr_slot_sub work 192 1 sp (by decide) (by decide) hsp1 hspLe0) hhBI hsepH ?_)
  refine wp_mul_add (wp_load_array64 (i := 1) (addr_mul8_imm work 1) hh1 hsepH ?_)
  rw [bv64_getElem_getD0 hdr0 hhAB rfl, bv64_getElem_getD0 hdr0 hhAL rfl,
    bv64_getElem_getD0 hdr0 hhAI rfl, bv64_getElem_getD0 hdr0 hhBB rfl,
    bv64_getElem_getD0 hdr0 hhBL rfl, bv64_getElem_getD0 hdr0 hhBI rfl, httEq]
  generalize habEq : hdr0.getD (64 + (sp.toNat - 2)) 0#64 = abase
  generalize halEq : hdr0.getD (128 + (sp.toNat - 2)) 0#64 = alen
  generalize haiEq : hdr0.getD (192 + (sp.toNat - 2)) 0#64 = aid
  generalize hbbEq : hdr0.getD (64 + (sp.toNat - 1)) 0#64 = bbase
  generalize hblEq : hdr0.getD (128 + (sp.toNat - 1)) 0#64 = blen
  generalize hbiEq : hdr0.getD (192 + (sp.toNat - 1)) 0#64 = bid
  generalize httDef : hdr0.getD 1 0#64 = ttop
  refine wp_step_sub_i64 (wp_jnz_ugt (fun _ => hfail) fun hcFitA => ?_)
  refine wp_step_sub_i64 (wp_step_sub_i64 (wp_jnz_ugt (fun _ => hfail) fun hcFitB => ?_))
  dsimp only [Arg.val] at hcFitA hcFitB; clear hsepH
  have hfitA := int_fit_sub_le (httDef ▸ htt0) hcFitA
  have hfitAB := int_fit_sub2_le hfitA hcFitB
  have habBnd : abase.toNat + alen.toNat ≤ ttop.toNat := by
    rw [← habEq, ← halEq, ← httDef, ← hspDef]
    exact (hstk0 _ (Nat.sub_lt (hspDef.symm ▸ hspPos) (by decide))).1
  have hbbBnd : bbase.toNat + blen.toNat ≤ ttop.toNat := by
    rw [← hbbEq, ← hblEq, ← httDef, ← hspDef]
    exact (hstk0 _ (Nat.sub_lt (hspDef.symm ▸ hspPos) Nat.zero_lt_one)).1
  obtain ⟨_, _, _, _, Rtc0, hsepTC0, hreTC0⟩ := intWorkMem_split_tmc hm
  clear hm hcFitA hcFitB
  refine wp_mul_add (wp_step_mul_i64 (wp_mul_add (wp_mul_add ?_))); dsimp only [Arg.val]
  refine wp_loop_inv (ts := [i64])
    (fun x ml => addSubCopyAInv work unit tm0 tc0 Rtc0 abase alen ttop x.1 ml)
    (fun x _ => alen.toNat - x.1.toNat) (fun J1 hJ1 => ?_) (fun J1 x ml hinv1 ih1 => ?_)
  · rw [wp_jump]; dsimp only [vals, Arg.val]
    exact hJ1 _ mem ⟨tm0, tc0, htm0L, htc0L, hsepTC0, Nat.zero_le _, rfl, rfl,
      fun _ hu => absurd hu (Nat.not_lt_zero _)⟩
  · rcases x with ⟨i, ⟨⟩⟩; dsimp only at hinv1 ih1
    rcases hinv1 with ⟨tm1, tc1, htm1L, htc1L, hsep1, hile, htm1P, htc1P, hcopyA⟩
    clear hsepTC0; dsimp only [Blocks.get_here]
    refine wp_jnz_ult (fun hilt => ?_) fun hige => ?_
    · dsimp only [Arg.val] at hilt
      have habi_tt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hilt _) habBnd
      have habiU := Nat.lt_of_lt_of_le habi_tt (le_of_add_le_left hfitA)
      have httiU := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hilt _) hfitA
      have habi64 := Nat.lt_trans habiU huLt64; have htti64 := Nat.lt_trans httiU huLt64
      refine wp_add_mul_add (wp_add_mul_add ?_); dsimp only [Arg.val]
      refine wp_load_array64 (addr_add_mul8 (intPtrTmon work unit) _ i habi64) (htm1L ▸ habiU)
        (sep2_1 hsep1) ?_
      refine wp_store_array64 (addr_add_mul8 (intPtrTmon work unit) _ i htti64) (htm1L ▸ httiU)
        (sep2_1 hsep1) fun m1 hm1 => ?_
      refine wp_add_mul_add (wp_add_mul_add ?_); dsimp only [Arg.val]
      refine wp_load_array64 (addr_add_mul8 (intPtrTcoef work unit) _ i habi64) (htc1L ▸ habiU)
        (sep2_2 (sep2_1_back hm1)) ?_
      refine wp_store_array64 (addr_add_mul8 (intPtrTcoef work unit) _ i htti64) (htc1L ▸ httiU)
        (sep2_2 (sep2_1_back hm1)) fun m2 hm2 => wp_step_add_i64 ?_
      rw [wp_jump]; dsimp only [vals, Arg.val] at hm2 ⊢
      have hi1 := Common.bv64_add1_toNat i (Nat.lt_of_le_of_lt
        (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) httiU)) huLt64)
      have hmSrc := (bv64_getElem_getD0 tm1 (htm1L ▸ habiU) rfl).trans
        (list_getD_prefix 0#64 htm1P habi_tt
          (htm0L ▸ le_of_add_le_left hfitA) (htm1L ▸ le_of_add_le_left hfitA))
      have hcSrc := (bv64_getElem_getD0 tc1 (htc1L ▸ habiU) rfl).trans
        (list_getD_prefix 0#64 htc1P habi_tt
          (htc0L ▸ le_of_add_le_left hfitA) (htc1L ▸ le_of_add_le_left hfitA))
      refine ih1 (i + 1, ()) m2 (Nat.sub_lt_sub_left hilt (hi1 ▸ Nat.lt_succ_self _))
        ⟨_, _, len_set htm1L, len_set htc1L, sep2_2_back hm2, hi1 ▸ hilt,
          by rw [bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htm1P,
          by rw [bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htc1P, fun u hu => ?_⟩
      rw [hi1] at hu
      by_cases hui : u < i.toNat
      · rw [bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt (Nat.add_lt_add_left hui _)),
            bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt (Nat.add_lt_add_left hui _))]
        exact hcopyA u hui
      · rw [eq_of_lt_succ_not_lt hu hui, bv64_getD_set_self _ _ _ (htm1L ▸ httiU),
          bv64_getD_set_self _ _ _ (htc1L ▸ httiU), hmSrc, hcSrc]
        exact ⟨rfl, rfl⟩
    · dsimp only [Arg.val] at hige
      rw [Nat.le_antisymm hile hige] at hcopyA
      have hwm1 := hreTC0 tm1 tc1 ml htm1L htc1L hsep1
      have hpsA := polySlice_eq_of_getD (htm1L ▸ hfitA) (htc1L ▸ hfitA)
        (htm0L ▸ Nat.le_trans habBnd (le_of_add_le_left hfitA))
        (htc0L ▸ Nat.le_trans habBnd (le_of_add_le_left hfitA))
        (fun u hu => (hcopyA u hu).1) (fun u hu => (hcopyA u hu).2)
      clear hsep1 hreTC0 ih1 hile
      let dst0 := ttop.toNat + alen.toNat
      refine wp_loop_inv (ts := [i64])
        (fun x ml2 => addSubLoopBInv work unit neg_b hdr0 pool tm0 tc0 tm1 tc1 tmpM0 tmpC0 ix0 ix20
          bnPool0 bnA0 bnB0 R dst0 bbase.toNat blen.toNat x.1 ml2)
        (fun x _ => blen.toNat - x.1.toNat) (fun J2 hJ2 => ?_) (fun J2 x ml2 hinv2 ih2 => ?_)
      · rw [wp_jump]; dsimp only [vals, Arg.val]
        refine hJ2 _ ml ⟨hdr0, tm1, tc1, bnPool0, bnOut0, hwm1, fun _ _ => rfl, Nat.le_refl _,
          hbp2, rfl, rfl, rfl, Nat.zero_le _, fun _ hu => absurd hu (Nat.not_lt_zero _),
          fun ctx => by
            simp only [show (0 : BitVec 64).toNat = 0 from rfl, polySlice_zero, polyDenB]
            split; exact AddCommGroup.neg_zero.symm; rfl⟩
      · rcases x with ⟨j, ⟨⟩⟩; dsimp only at hinv2 ih2
        rcases hinv2 with ⟨hdrL, tm2, tc2, bnPoolL, bnOutL, hwmL, hhdrOth, hb1, hb2,
          hbPref, htm2P, htc2P, hjle, hv2, hden2⟩
        clear hwm1; dsimp only [Blocks.get_here]
        refine wp_jnz_ult (fun hjlt => ?_) fun hjge => ?_
        · dsimp only [Arg.val] at hjlt
          obtain ⟨htm2L, htc2L, _, _, Rtc2, hsepTC2, hreTC2⟩ := intWorkMem_split_tmc hwmL
          have hbpLL : bnPoolL.length = 4 * unit.toNat := (intWorkMem_split_hdr hwmL).2.2.2.2.1
          have hbbj_tt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjlt _) hbbBnd
          have hbbjU := Nat.lt_of_lt_of_le hbbj_tt (le_of_add_le_left hfitA)
          have hdstU := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjlt _) hfitAB
          have hbbj64 := Nat.lt_trans hbbjU huLt64; have hdst64 := Nat.lt_trans hdstU huLt64
          have htm2P0 := take_prefix_trans (Nat.le_add_right _ _) htm1P htm2P
          have htc2P0 := take_prefix_trans (Nat.le_add_right _ _) htc1P htc2P
          have hmSrc := (bv64_getElem_getD0 tm2 (htm2L ▸ hbbjU) rfl).trans
            (list_getD_prefix 0#64 htm2P0 hbbj_tt
              (htm0L ▸ le_of_add_le_left hfitA) (htm2L ▸ le_of_add_le_left hfitA))
          have hcSrc := (bv64_getElem_getD0 tc2 (htc2L ▸ hbbjU) rfl).trans
            (list_getD_prefix 0#64 htc2P0 hbbj_tt
              (htc0L ▸ le_of_add_le_left hfitA) (htc2L ▸ le_of_add_le_left hfitA))
          have hcv0 := hmV0 _ (httDef.symm ▸ hbbj_tt)
          have hcvP := coefValid_prefix hbPref hb1 (hbpLL ▸ hb2) hcv0.2
          have hj1 := Common.bv64_add1_toNat j (Nat.lt_of_le_of_lt
            (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hdstU)) huLt64)
          refine wp_add2_mul_add (wp_add_mul_add ?_); dsimp only [Arg.val]
          refine wp_load_array64 (addr_add_mul8 (intPtrTmon work unit) _ j hbbj64) (htm2L ▸ hbbjU)
            (sep2_1 hsepTC2) ?_
          refine wp_store_array64 (addr_add2_mul8 (intPtrTmon work unit) _ _ j hdst64)
            (htm2L ▸ hdstU) (sep2_1 hsepTC2) fun mS1 hmS1 => ?_
          refine wp_add_mul_add ?_; dsimp only [Arg.val]
          refine wp_load_array64 (addr_add_mul8 (intPtrTcoef work unit) _ j hbbj64) (htc2L ▸ hbbjU)
            (sep2_2 (sep2_1_back hmS1)) ?_
          refine wp_jnz_ne (fun hnegNe => ?_) fun hneg0 => ?_
          · dsimp only [Arg.val] at hnegNe hmS1
            have hwmCall := hreTC2 _ tc2 mS1 (len_set htm2L) htc2L (sep2_1_back hmS1)
            clear hwmL hsepTC2 hreTC2 hmS1
            refine call_step hIntNeg ⟨hdrL, pool, _, tc2, tmpM0, tmpC0, ix0, ix20,
              bnPoolL, bnA0, bnB0, bnOutL, R, hwmCall, Nat.le_trans hbp1 hb1, hb2,
              by dsimp only [vals, Tup.map, Arg.val]; rw [hcSrc]; exact hcvP.1, ?_⟩
            intro nc hdr1 bnPool1 bnOut1 m1 hm1 hhdr1Oth hb1_1 hb1_2 hb1Pref hnegP
            dsimp only [vals, Tup.map, Arg.val] at hm1 hhdr1Oth hb1_1 hb1_2 hb1Pref hnegP ⊢
            refine wp_jnz_eq
              (fun _ => hQ 0#64 hdr1 _ tc2 tmpM0 tmpC0 ix0 ix20 bnPool1 bnA0 bnB0 bnOut1
                m1 hm1 (fun h => absurd rfl h))
              fun hncNz => ?_
            dsimp only [Arg.val] at hncNz
            obtain ⟨hncV, hncVal⟩ := hnegP hncNz; rw [hcSrc, hcvP.2] at hncVal
            obtain ⟨_, _, _, _, Rtc3, hsepTC3, hreTC3⟩ := intWorkMem_split_tmc hm1
            have hbp1L : bnPool1.length = 4 * unit.toNat := (intWorkMem_split_hdr hm1).2.2.2.2.1
            clear hm1 hwmCall
            refine wp_add2_mul_add ?_; dsimp only [Arg.val]
            refine wp_store_array64 (addr_add2_mul8 (intPtrTcoef work unit) _ _ j hdst64)
              (htc2L ▸ hdstU) (sep2_2 hsepTC3) fun m2 hm2 => wp_step_add_i64 ?_
            rw [wp_jump]; dsimp only [vals, Arg.val] at hm2 ⊢
            have hwm2 := hreTC3 _ _ m2 (len_set htm2L) (len_set htc2L) (sep2_2_back hm2)
            refine ih2 (j + 1, ()) m2 (Nat.sub_lt_sub_left hjlt (hj1 ▸ Nat.lt_succ_self _))
              ⟨hdr1, _, _, bnPool1, bnOut1, hwm2, fun u hu => (hhdr1Oth u hu).trans (hhdrOth u hu),
                Nat.le_trans hb1 hb1_1, hb1_2, take_prefix_trans hb1 hbPref hb1Pref,
                by rw [bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htm2P,
                by rw [bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htc2P,
                hj1 ▸ hjlt, fun u hu => ?_, fun ctx => ?_⟩
            · rw [hj1] at hu
              by_cases huj : u < j.toNat
              · rw [bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt (Nat.add_lt_add_left huj _)),
                    bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt (Nat.add_lt_add_left huj _))]
                exact ⟨(hv2 u huj).1,
                  (coefValid_prefix hb1Pref hb1_1 (hbp1L ▸ hb1_2) (hv2 u huj).2).1⟩
              · rw [eq_of_lt_succ_not_lt hu huj, bv64_getD_set_self _ _ _ (htm2L ▸ hdstU),
                  bv64_getD_set_self _ _ _ (htc2L ▸ hdstU), hmSrc]
                exact ⟨hcv0.1, hncV⟩
            · rw [hj1, hmSrc]
              exact int_addsub_step_den (hpL ▸ hmle)
                (htm0L ▸ nat_add_succ_le_of_lt hbbjU) (htc0L ▸ nat_add_succ_le_of_lt hbbjU)
                (htm2L ▸ nat_add_succ_le_of_lt hdstU) (htc2L ▸ nat_add_succ_le_of_lt hdstU)
                hb1Pref hb1_1 (hbp1L ▸ hb1_2) hv2 hden2
                (by rw [hncVal]; split <;> first | rfl | contradiction) ctx
          · dsimp only [Arg.val] at hneg0 hmS1
            refine wp_add2_mul_add ?_; dsimp only [Arg.val]
            refine wp_store_array64 (addr_add2_mul8 (intPtrTcoef work unit) _ _ j hdst64)
              (htc2L ▸ hdstU) (sep2_2 (sep2_1_back hmS1)) fun m2 hm2 => wp_step_add_i64 ?_
            rw [wp_jump]; dsimp only [vals, Arg.val] at hm2 ⊢
            have hwm2 := hreTC2 _ _ m2 (len_set htm2L) (len_set htc2L) (sep2_2_back hm2)
            refine ih2 (j + 1, ()) m2 (Nat.sub_lt_sub_left hjlt (hj1 ▸ Nat.lt_succ_self _))
              ⟨hdrL, _, _, bnPoolL, bnOutL, hwm2, hhdrOth, hb1, hb2, hbPref,
                by rw [bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htm2P,
                by rw [bv64_take_set_ge _ _ _ _ (Nat.le_add_right _ _)]; exact htc2P,
                hj1 ▸ hjlt, fun u hu => ?_, fun ctx => ?_⟩
            · rw [hj1] at hu
              by_cases huj : u < j.toNat
              · rw [bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt (Nat.add_lt_add_left huj _)),
                    bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt (Nat.add_lt_add_left huj _))]
                exact hv2 u huj
              · rw [eq_of_lt_succ_not_lt hu huj, bv64_getD_set_self _ _ _ (htm2L ▸ hdstU),
                  bv64_getD_set_self _ _ _ (htc2L ▸ hdstU), hmSrc, hcSrc]
                exact ⟨hcv0.1, hcvP.1⟩
            · rw [hj1, hmSrc, hcSrc]
              exact int_addsub_step_den (hpL ▸ hmle)
                (htm0L ▸ nat_add_succ_le_of_lt hbbjU) (htc0L ▸ nat_add_succ_le_of_lt hbbjU)
                (htm2L ▸ nat_add_succ_le_of_lt hdstU) (htc2L ▸ nat_add_succ_le_of_lt hdstU)
                rfl (Nat.le_refl _) (hbpLL ▸ hb2) hv2 hden2
                (by rw [hcvP.2]; split <;> first | contradiction | rfl) ctx
        · dsimp only [Arg.val] at hjge
          have hjEq := Nat.le_antisymm hjle hjge; clear ih2
          obtain ⟨_, _, htm2L, htc2L, hbpLL, _, _, _, _, _⟩ := intWorkMem_split_hdr hwmL
          have habSum : (alen + blen).toNat = alen.toNat + blen.toNat :=
            bv64_add_toNat _ _ (int_lt_2p64 hu58 (Nat.le_trans (Nat.le_add_left _ _)
              (Nat.add_assoc _ _ _ ▸ hfitAB)))
          refine wp_step_add_i64 ?_
          refine call_step hCombine ⟨hdrL, pool, tm2, tc2, tmpM0, tmpC0, ix0, ix20,
            bnPoolL, bnA0, bnB0, bnOutL, (hdr0.getD 0 0#64).toNat, R, hwmL, hpL ▸ hmle,
            Nat.le_trans hbp1 hb1, hb2,
            by dsimp only [vals, Tup.map, Arg.val]; rw [habSum, ← Nat.add_assoc]; exact hfitAB,
            fun u hu => by
              dsimp only [vals, Tup.map, Arg.val] at hu ⊢; rw [habSum] at hu
              by_cases hua : u < alen.toNat
              · rw [list_getD_prefix 0#64 htm2P (Nat.add_lt_add_left hua _)
                    (htm1L ▸ hfitA) (htm2L ▸ hfitA),
                  list_getD_prefix 0#64 htc2P (Nat.add_lt_add_left hua _)
                    (htc1L ▸ hfitA) (htc2L ▸ hfitA),
                  (hcopyA u hua).1, (hcopyA u hua).2]
                have h := hmV0 _
                  (httDef.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hua _) habBnd)
                exact ⟨h.1, (coefValid_prefix hbPref hb1 (hbpLL ▸ hb2) h.2).1⟩
              · have huaGe := Nat.not_lt.mp hua
                have h := hv2 (u - alen.toNat) (hjEq ▸ Nat.sub_lt_left_of_lt_add huaGe hu)
                rwa [Nat.add_assoc, Nat.add_sub_of_le huaGe] at h, ?_⟩
          intro kp1 hdrC tmon' tcoef' tmpM' tmpC' ix' ix2' bnPoolC bnAC bnBC bnOutC mC
            hmC hhdrCOth hbC1 hbC2 hbCPref htmCPref htcCPref hcombP
          dsimp only [vals, Tup.map, Arg.val] at hmC ⊢
          refine wp_jnz_eq
            (fun _ => hQ 0#64 hdrC tmon' tcoef' tmpM' tmpC' ix' ix2' bnPoolC bnAC bnBC bnOutC
              mC hmC (fun h => absurd rfl h))
            fun hkp1Nz => ?_
          dsimp only [Arg.val] at hkp1Nz
          obtain ⟨hkp1Ge1, hkLe, hvOut, hcombDen⟩ := hcombP hkp1Nz
          obtain ⟨hhCL, _, htm'L, htc'L, hbpCL, _, _, RhdrC, hsepHC, hreHC⟩ :=
            intWorkMem_split_hdr hmC
          clear hmC hwmL hcombP
          refine wp_step_sub_i64 (wp_mul_add (wp_step_add_i64
            (wp_store_array64 (addr_mul8_imm work 1) (hhCL ▸ by decide) hsepHC fun m1 hm1 => ?_)))
          refine wp_mul_add (wp_step_sub_i64
            (wp_store_array64 (addr_mul8_imm work 2) (set_lt (hhCL ▸ by decide))
              hm1 fun m2 hm2 => ?_))
          refine wp_add_sub_mul_add (wp_store_array64
            (addr_slot_sub work 64 2 sp (by decide) (by decide) hsp2 hspLe0)
            (set_lt (set_lt (hhCL ▸ hh0L ▸ hhAB))) hm2 fun m3 hm3 => ?_)
          refine wp_add_sub_mul_add (wp_store_array64
            (addr_slot_sub work 128 2 sp (by decide) (by decide) hsp2 hspLe0)
            (set_lt (set_lt (set_lt (hhCL ▸ hh0L ▸ hhAL)))) hm3 fun m4 hm4 => ?_)
          refine wp_add_sub_mul_add (wp_step_and_i64 (wp_store_array64
            (addr_slot_sub work 192 2 sp (by decide) (by decide) hsp2 hspLe0)
            (set_lt (set_lt (set_lt (set_lt (hhCL ▸ hh0L ▸ hhAI))))) hm4 fun mF hmF => ?_))
          dsimp only [Arg.val] at hmF
          have hwmF := hreHC _ mF (len_set (len_set (len_set (len_set (len_set hhCL))))) hmF
          rw [← hspDef] at hwmF
          have hkEq : (kp1 - 1#64).toNat = kp1.toNat - 1 := bv64_sub_ofNat_toNat kp1 1 hkp1Ge1
          have hpreDen {α : Type} [CommRing α] (ctx : Context α) :=
            int_addsub_pre_den (hpL ▸ hmle)
              (htm0L ▸ Nat.le_trans habBnd (le_of_add_le_left hfitA))
              (htc0L ▸ Nat.le_trans habBnd (le_of_add_le_left hfitA))
              (htm1L ▸ hfitA) (htc1L ▸ hfitA)
              (htm2L ▸ Nat.add_assoc _ _ _ ▸ hfitAB) (htc2L ▸ Nat.add_assoc _ _ _ ▸ hfitAB)
              hbPref hb1 (hbpLL ▸ hb2) htm2P htc2P hpsA
              (fun u hu => hmV0 _
                (httDef.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hu _) habBnd))
              (fun ctx => hjEq ▸ hden2 ctx) ctx
          have hpost := int_op_addsub_post (k := kp1 - 1#64)
            hhCL hpL htm0L htm2L htm'L htc0L htc2L htc'L hbp0L hbpLL hbpCL hu58 hwf0 hideal0
            (hspDef.symm ▸ hsp2) (hspDef.symm ▸ habEq.symm) (hspDef.symm ▸ halEq.symm)
            (hspDef.symm ▸ haiEq.symm) (hspDef.symm ▸ hbbEq.symm) (hspDef.symm ▸ hblEq.symm)
            (hspDef.symm ▸ hbiEq.symm) httDef.symm hfitAB
            (fun u h7 h8 h9 h14 h15 => (hhdrCOth u h7 h8 h9 h14 h15).trans (hhdrOth u h7))
            (Nat.le_trans hb1 hbC1) hbC2 (take_prefix_trans hb1 hbPref hbCPref)
            (htmCPref.trans (take_prefix_trans (Nat.le_add_right _ _) htm1P htm2P))
            (htcCPref.trans (take_prefix_trans (Nat.le_add_right _ _) htc1P htc2P))
            (by rw [hkEq, ← habSum]; exact hkLe)
            (fun u hu => by rw [hkEq] at hu; exact hvOut u hu)
            (fun ctx => by rw [hkEq, ← habSum]; exact hcombDen ctx) hpreDen
          exact hQ 1#64 _ tmon' tcoef' tmpM' tmpC' ix' ix2' bnPoolC bnAC bnBC bnOutC mF hwmF
            fun _ => ⟨hspDef.symm ▸ hsp2, hpost⟩

end LeanQbe.T.Examples.GrindCheckers.CommRing
