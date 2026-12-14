/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Minimize.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Shared Pure Invariants & Step Lemmas for `kissat_shrink_block`
(`Proofs.Minimize.ShrinkBlkHelpers`)

Purely structural helpers (`ShrinkBaseInv`, `ShrinkBlk8`, `ShrinkStk8`, `ShrinkAll8`,
`ShrinkCovAt`, `ShrinkClInv`, and step/completion lemmas) over `Spec.Minimize.Base`.
(`0` `Src.*` imports, `0` `Proof.*` imports, `0` `public section`.)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Minimize

open Std Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Minimize
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. `minDfsHdrUpd` & `minMarkHdr` Helpers -/

public theorem minDfsHdrUpd_self (h : FullHdr) :
    minDfsHdrUpd h h.min_clr_len h.min_clr_full h.search_ticks = h := by
  cases h; rfl

public theorem minDfsHdrUpd_compose (h : FullHdr) (m1 f1 t1 m2 f2 t2 : BitVec 64) :
    minDfsHdrUpd (minDfsHdrUpd h m1 f1 t1) m2 f2 t2 = minDfsHdrUpd h m2 f2 t2 := by
  cases h; rfl

public theorem minDfsHdrUpd_set_ticks (h : FullHdr) (m f t1 t2 : BitVec 64) :
    (minDfsHdrUpd h m f t1).set_search_ticks t2 = minDfsHdrUpd h m f t2 := by
  cases h; rfl

public theorem minDfsHdrUpd_minMarkHdr (h : FullHdr) (mcf ticks : BitVec 64)
    (mcl : BitVec 64) (mrk : List (BitVec 8)) (v : Nat) (tag : BitVec 8) :
    let h1 := minDfsHdrUpd h mcl mcf ticks
    let h2 := minMarkHdr h1 mrk v tag
    h2 = minDfsHdrUpd h h2.min_clr_len h2.min_clr_full ticks := by
  intro h1 h2
  dsimp only [h2, minMarkHdr]
  split
  · rfl
  · split
    · split <;> (cases h; rfl)
    · rfl

public theorem minDfsHdrUpd_cur_vars (h : FullHdr) (m f t : BitVec 64) :
    (minDfsHdrUpd h m f t).cur_vars = h.cur_vars := rfl

public theorem minDfsHdrUpd_max_vars (h : FullHdr) (m f t : BitVec 64) :
    (minDfsHdrUpd h m f t).max_vars = h.max_vars := rfl

public theorem minDfsHdrUpd_cur_level (h : FullHdr) (m f t : BitVec 64) :
    (minDfsHdrUpd h m f t).cur_level = h.cur_level := rfl

public theorem minDfsHdrUpd_trail_end (h : FullHdr) (m f t : BitVec 64) :
    (minDfsHdrUpd h m f t).trail_end = h.trail_end := rfl

public theorem minDfsHdrUpd_arena_len (h : FullHdr) (m f t : BitVec 64) :
    (minDfsHdrUpd h m f t).arena_len = h.arena_len := rfl

public theorem minMarkMrk_dom_step {h : FullHdr} {mrk : List (BitVec 8)}
    (hmrk_len : h.cur_vars.toNat ≤ mrk.length)
    (hdom : ∀ w < h.cur_vars.toNat, (mrk[w]?.getD 0#8 &&& 0xF1#8) = 0#8)
    {v : Nat} (hv : v < h.cur_vars.toNat) {tag : BitVec 8}
    (htag : tag = 2#8 ∨ tag = 4#8) :
    ∀ w < h.cur_vars.toNat, ((minMarkMrk h mrk v tag)[w]?.getD 0#8 &&& 0xF1#8) = 0#8 := by
  intro w hw
  unfold minMarkMrk; dsimp only; split
  · exact hdom w hw
  · by_cases hweq : w = v
    · subst w
      rw [List.getElem?_set_self (by omega), Option.getD_some]
      rcases htag with rfl | rfl
      · exact bv8_and_dom_or2 (hdom v hv)
      · exact bv8_and_dom_or4 (hdom v hv)
    · rw [List.getElem?_set_ne (Ne.symm hweq)]; exact hdom w hw

public theorem minMarkStep_clr_cov {h : FullHdr} {mrk : List (BitVec 8)}
    {mclr : List (BitVec 32)}
    (hcv32 : h.cur_vars.toNat < 2 ^ 32)
    (hmclr_len : h.cur_vars.toNat ≤ mclr.length)
    (hdom : ∀ w < h.cur_vars.toNat, (mrk[w]?.getD 0#8 &&& 0xF1#8) = 0#8)
    (hcov : h.min_clr_full = 0#64 → ∀ w < h.cur_vars.toNat, (mrk[w]?.getD 0#8 &&& 6#8) ≠ 0#8 →
      ∃ j < h.min_clr_len.toNat, (mclr[j]?.getD 0#32).toNat = w)
    {v : Nat} (hv : v < h.cur_vars.toNat)
    (hno8 : (mrk[v]?.getD 0#8 &&& 8#8) = 0#8) (tag : BitVec 8) :
    let h' := minMarkHdr h mrk v tag
    let mrk' := minMarkMrk h mrk v tag
    let mclr' := minMarkMclr h mrk mclr v tag
    h'.min_clr_full = 0#64 → ∀ w < h.cur_vars.toNat, (mrk'[w]?.getD 0#8 &&& 6#8) ≠ 0#8 →
      ∃ j < h'.min_clr_len.toNat, (mclr'[j]?.getD 0#32).toNat = w := by
  dsimp only [minMarkHdr, minMarkMrk, minMarkMclr]
  have hnot : ¬ (h.cur_vars.toNat ≤ v) := by omega
  by_cases htag : (mrk[v]?.getD 0#8 &&& tag) ≠ 0#8
  · simp [hnot, htag]; exact hcov
  · simp only [hnot, htag, or_self, ↓reduceIte]
    intro hmcf w hw hnz
    by_cases hcur0 : mrk[v]?.getD 0#8 = 0#8
    · by_cases hlt : h.min_clr_len.toNat < h.cur_vars.toNat
      · simp only [hcur0, hlt, ↓reduceIte, and_self] at hmcf hnz ⊢
        have hmcl' : (h.set_min_clr_len (h.min_clr_len + 1#64)).min_clr_len.toNat =
            h.min_clr_len.toNat + 1 := by
          change (h.min_clr_len + 1#64).toNat = h.min_clr_len.toNat + 1
          have := h.cur_vars.isLt; bv_omega
        have hmcf' : (h.set_min_clr_len (h.min_clr_len + 1#64)).min_clr_full =
            h.min_clr_full := rfl
        rw [hmcf'] at hmcf; rw [hmcl']
        by_cases hweq : w = v
        · subst w
          refine ⟨h.min_clr_len.toNat, by omega, ?_⟩
          rw [List.getElem?_set_self (by omega), Option.getD_some, bv32_ofNat_toNat (by omega)]
        · have hnz' : (mrk[w]?.getD 0#8 &&& 6#8) ≠ 0#8 := by
            simpa [List.getElem?_set_ne (Ne.symm hweq)] using hnz
          obtain ⟨j, hj, hjeq⟩ := hcov hmcf w hw hnz'
          exact ⟨j, by omega, by rw [List.getElem?_set_ne (by omega)]; exact hjeq⟩
      · simp only [hcur0, hlt, ↓reduceIte] at hmcf
        have hmcf' : (h.set_min_clr_full 1#64).min_clr_full = 1#64 := rfl
        rw [hmcf'] at hmcf; cases hmcf
    · simp only [hcur0, ↓reduceIte, false_and] at hmcf hnz ⊢
      by_cases hweq : w = v
      · subst w
        have h6 : (mrk[v]?.getD 0#8 &&& 6#8) ≠ 0#8 := fun h6 =>
          hcur0 (bv8_eq_zero_of_masks _ (hdom v hv) hno8 h6)
        exact hcov hmcf v hv h6
      · have hnz' : (mrk[w]?.getD 0#8 &&& 6#8) ≠ 0#8 := by
          simpa [List.getElem?_set_ne (Ne.symm hweq)] using hnz
        exact hcov hmcf w hw hnz'

public theorem minMarkMrk_self_bit2 {h : FullHdr} {mrk : List (BitVec 8)}
    {v : Nat} (hv : v < h.cur_vars.toNat) (hv_len : v < mrk.length) :
    ((minMarkMrk h mrk v 2#8)[v]?.getD 0#8 &&& 2#8) ≠ 0#8 := by
  unfold minMarkMrk; dsimp only
  by_cases hor : h.cur_vars.toNat ≤ v ∨ (mrk[v]?.getD 0#8 &&& 2#8) ≠ 0#8
  · simp only [hor, ↓reduceIte]
    rcases hor with hge | hne
    · exact absurd hge (by omega)
    · exact hne
  · simp only [hor, ↓reduceIte, List.getElem?_set_self hv_len, Option.getD_some]
    exact bv8_and2_of_or2 _

/-! ## 2. Block-Shrinking Invariants -/

public abbrev ShrinkBlk8 (tmp : List (BitVec 32)) (mrk : List (BitVec 8))
    (beg end_b : Nat) : Prop :=
  ∀ j, beg ≤ j → j < end_b → (mrk[(tmp[j]?.getD 0#32).toNat / 2]?.getD 0#8 &&& 8#8) ≠ 0#8

public abbrev ShrinkStk8 (mrk : List (BitVec 8)) (sstk : List (BitVec 32)) (slen : Nat) : Prop :=
  ∀ j < slen, (mrk[(sstk[j]?.getD 0#32).toNat]?.getD 0#8 &&& 8#8) ≠ 0#8

public abbrev ShrinkAll8 (cv : Nat) (blvl : BitVec 32) (vals : List (BitVec 8))
    (trl lvl rsns ar : List (BitVec 32)) (clvl trl_end alen : Nat)
    (mrk : List (BitVec 8)) (t_next t_in : Nat) : Prop :=
  ∀ w < cv, (mrk[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
    (lvl[w]?.getD 0#32).toNat = blvl.toNat ∧
    ∃ idx < trl_end, (trl[idx]?.getD 0#32).toNat / 2 = w ∧
      (idx ≤ t_next ∨ ShrinkResolved cv clvl alen vals trl lvl rsns ar mrk idx ∨ idx = t_in)

@[expose] public noncomputable def shrinkRsnLit (ar : List (BitVec 32)) (rsn : BitVec 32)
    (is_bin : Bool) (i : Nat) : Nat :=
  if is_bin then (rsn &&& 0x7FFFFFFF#32).toNat
  else (ar[rsn.toNat + 3 + i]?.getD 0#32).toNat

public abbrev ShrinkCovAt (vals : List (BitVec 8)) (trl lvl ar : List (BitVec 32))
    (mrk : List (BitVec 8)) (t_in : Nat) (rsn : BitVec 32) (is_bin : Bool) (k : Nat) : Prop :=
  let q := shrinkRsnLit ar rsn is_bin k
  q = (trl[t_in]?.getD 0#32).toNat ∨
  ((lvl[q / 2]?.getD 0#32).toNat = 0 ∧ vals[q]?.getD 0#8 = 0xFF#8) ∨
  ∃ m < t_in, (trl[m]?.getD 0#32).toNat = q ^^^ 1 ∧
    ((lvl[q / 2]?.getD 0#32).toNat = 0 ∨ (mrk[q / 2]?.getD 0#8 &&& 2#8) ≠ 0#8 ∨
      (mrk[q / 2]?.getD 0#8 &&& 8#8) ≠ 0#8)

public structure ShrinkBaseInv (h : FullHdr) (vals mrk mrk1 : List (BitVec 8))
    (tmp mclr mclr1 lvl rsns sstk sstk1 wsort wsort1 ar trl : List (BitVec 32))
    (mcl1 : BitVec 64) (mcf1 : BitVec 64) (slen keepLen : Nat) : Prop where
  mrk_len : mrk1.length = mrk.length
  mclr_len : mclr1.length = mclr.length
  mcl_le : mcl1.toNat ≤ h.max_vars.toNat
  sstk_len : sstk1.length = sstk.length
  wsort_len : wsort1.length = wsort.length
  slen_le : slen ≤ h.cur_vars.toNat
  mrk_above : ∀ w, h.cur_vars.toNat ≤ w → mrk1[w]? = mrk[w]?
  min_inv : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
    mcl1.toNat mcf1 vals mrk1 mclr1 trl lvl rsns ar (activeTmpLits tmp keepLen)
  mono2 : ∀ w < h.cur_vars.toNat,
    (mrk[w]?.getD 0#8 &&& 2#8) ≠ 0#8 → (mrk1[w]?.getD 0#8 &&& 2#8) ≠ 0#8
  bit8_sstk : ∀ w < h.cur_vars.toNat, (mrk1[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
    ∃ j < slen, (sstk1[j]?.getD 0#32).toNat = w
  sstk_lt : ∀ j < slen, (sstk1[j]?.getD 0#32).toNat < h.cur_vars.toNat

public theorem shrink_set_bit8_monos {cv v : Nat} {mrk1 : List (BitVec 8)}
    (hmrk : cv ≤ mrk1.length) (hv : v < cv) :
    let mrk2 := mrk1.set v (mrk1[v]?.getD 0#8 ||| 8#8)
    (∀ w, cv ≤ w → mrk2[w]? = mrk1[w]?) ∧
    (∀ w < cv, (mrk1[w]?.getD 0#8 &&& 2#8) ≠ 0#8 → (mrk2[w]?.getD 0#8 &&& 2#8) ≠ 0#8) ∧
    (∀ w < cv, (mrk1[w]?.getD 0#8 &&& 8#8) ≠ 0#8 → (mrk2[w]?.getD 0#8 &&& 8#8) ≠ 0#8) := by
  intro mrk2
  refine ⟨fun w hw => List.getElem?_set_ne (by omega), fun w hw h2 => ?_, fun w hw h8 => ?_⟩
  · dsimp only [mrk2]; by_cases hwe : w = v
    · subst w; rw [List.getElem?_set_self (by omega), Option.getD_some, bv8_and2_pres_or8]; exact h2
    · rwa [List.getElem?_set_ne (Ne.symm hwe)]
  · dsimp only [mrk2]; by_cases hwe : w = v
    · subst w; rw [List.getElem?_set_self (by omega), Option.getD_some]; exact bv8_and8_of_or8 _
    · rwa [List.getElem?_set_ne (Ne.symm hwe)]

public theorem shrinkOkInv_lvl_lt_no8 {cv : Nat} {lvl : List (BitVec 32)} {mrk : List (BitVec 8)}
    {blvl : BitVec 32} {ov : Nat}
    (hlvl_bl : ∀ w < cv, (mrk[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
      (lvl[w]?.getD 0#32).toNat = blvl.toNat)
    (hlov : (lvl[ov]?.getD 0#32).toNat < blvl.toNat) :
    ∀ w < cv, (lvl[w]?.getD 0#32).toNat ≤ (lvl[ov]?.getD 0#32).toNat →
      (mrk[w]?.getD 0#8 &&& 8#8) = 0#8 := fun w hw hle => by
  by_cases hnz : (mrk[w]?.getD 0#8 &&& 8#8) = 0#8
  · exact hnz
  · exfalso; have := hlvl_bl w hw hnz; omega

public theorem shrink_cov_lift {F_cur : List (List Nat)} {h : FullHdr} {vals : List (BitVec 8)}
    {lvl rsns trl ar : List (BitVec 32)} (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    {mrk1 mrk2 : List (BitVec 8)} {t_in i_nat : Nat} {rsn ot : BitVec 32} {is_bin : Bool}
    (ht : t_in < h.trail_end.toNat)
    (hm2 : ∀ w < h.cur_vars.toNat,
      (mrk1[w]?.getD 0#8 &&& 2#8) ≠ 0#8 → (mrk2[w]?.getD 0#8 &&& 2#8) ≠ 0#8)
    (hm8 : ∀ w < h.cur_vars.toNat,
      (mrk1[w]?.getD 0#8 &&& 8#8) ≠ 0#8 → (mrk2[w]?.getD 0#8 &&& 8#8) ≠ 0#8)
    (hprev : ∀ k < i_nat, ShrinkCovAt vals trl lvl ar mrk1 t_in rsn is_bin k)
    (hot_eq : ot.toNat = shrinkRsnLit ar rsn is_bin i_nat)
    (hstep : ot.toNat = (trl[t_in]?.getD 0#32).toNat ∨
      ((lvl[ot.toNat / 2]?.getD 0#32).toNat = 0 ∧ vals[ot.toNat]?.getD 0#8 = 0xFF#8) ∨
      ∃ m < t_in, (trl[m]?.getD 0#32).toNat = ot.toNat ^^^ 1 ∧
        ((lvl[ot.toNat / 2]?.getD 0#32).toNat = 0 ∨
          (mrk2[ot.toNat / 2]?.getD 0#8 &&& 2#8) ≠ 0#8 ∨
          (mrk2[ot.toNat / 2]?.getD 0#8 &&& 8#8) ≠ 0#8)) :
    ∀ k < i_nat + 1, ShrinkCovAt vals trl lvl ar mrk2 t_in rsn is_bin k := by
  intro k hk
  by_cases hki : k = i_nat
  · subst k; dsimp only [ShrinkCovAt]; rw [← hot_eq]; exact hstep
  · dsimp only [ShrinkCovAt]
    rcases hprev k (by omega) with heq | h0_ff | ⟨m, hm, hmeq, hdep⟩
    · exact Or.inl heq
    · exact Or.inr (Or.inl h0_ff)
    · refine Or.inr (Or.inr ⟨m, hm, hmeq, ?_⟩)
      have hqm : shrinkRsnLit ar rsn is_bin k / 2 < h.cur_vars.toNat := by
        have hm_lt := htr.trail_lits_lt m (Nat.lt_trans hm ht)
        have hln := xor1_div2 (shrinkRsnLit ar rsn is_bin k)
        rw [← hmeq] at hln; omega
      rcases hdep with h0 | h2 | h8
      · exact Or.inl h0
      · exact Or.inr (Or.inl (hm2 _ hqm h2))
      · exact Or.inr (Or.inr (hm8 _ hqm h8))

public theorem shrink_step_pre_push8 {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk mrk1 : List (BitVec 8)}
    {tmp mclr mclr1 lvl rsns ws2 sstk sstk1 wsort wsort1 ar trl : List (BitVec 32)}
    (hbds : MinBaseBounds h mrk mclr lvl rsns ws2 wsort ar trl vals)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hsstk_len : h.max_vars.toNat ≤ sstk.length)
    {blvl ot : BitVec 32} {beg end_b keepLen open_i slen t_lim huip k_ot : Nat}
    {mcl1 mcf1 : BitVec 64}
    (hb : ShrinkBaseInv h vals mrk mrk1 tmp mclr mclr1 lvl rsns sstk sstk1 wsort wsort1 ar trl
      mcl1 mcf1 slen keepLen)
    (hblk_lt : ∀ j, beg ≤ j → j < end_b → (tmp[j]?.getD 0#32).toNat / 2 < h.cur_vars.toNat)
    (hblk_8 : ShrinkBlk8 tmp mrk1 beg end_b) (hsstk_8 : ShrinkStk8 mrk1 sstk1 slen)
    (h8_pre : ShrinkAll8 h.cur_vars.toNat blvl vals trl lvl rsns ar h.cur_level.toNat
      h.trail_end.toNat h.arena_len.toNat mrk1 t_lim huip)
    (hcnt_pre : trailCount8 trl mrk1 (min (t_lim + 1) h.trail_end.toNat) ≤ open_i - 1)
    (hop2 : 2 ≤ open_i) (hopl : open_i ≤ (end_b - beg) + slen)
    (hsl_lt : slen < h.cur_vars.toNat) (hot_bd : ot.toNat < 2 * h.cur_vars.toNat)
    (huip_te : huip < h.trail_end.toNat) (hk_lt : k_ot < huip)
    (hk_eq : (trl[k_ot]?.getD 0#32).toNat = ot.toNat ^^^ 1) (hk_tlim : k_ot ≤ t_lim)
    (hlov_eq : (lvl[ot.toNat / 2]?.getD 0#32).toNat = blvl.toNat) :
    let ov := ot >>> 1
    let mrk2 := mrk1.set ov.toNat (mrk1[ov.toNat]?.getD 0#8 ||| 8#8)
    let sstk2 := sstk1.set slen ov
    ShrinkBaseInv h vals mrk mrk2 tmp mclr mclr1 lvl rsns sstk sstk2 wsort wsort1 ar trl
      mcl1 mcf1 (slen + 1) keepLen ∧
    ShrinkBlk8 tmp mrk2 beg end_b ∧ ShrinkStk8 mrk2 sstk2 (slen + 1) ∧
    ShrinkAll8 h.cur_vars.toNat blvl vals trl lvl rsns ar h.cur_level.toNat
      h.trail_end.toNat h.arena_len.toNat mrk2 t_lim huip ∧
    trailCount8 trl mrk2 (min (t_lim + 1) h.trail_end.toNat) ≤ open_i + 1 - 1 ∧
    2 ≤ open_i + 1 ∧ open_i + 1 ≤ (end_b - beg) + (slen + 1) ∧
    (mrk2[ot.toNat / 2]?.getD 0#8 &&& 8#8) ≠ 0#8 := by
  intro ov mrk2 sstk2
  have hcv := hbds.cv_le
  have hmrk1_cv : h.cur_vars.toNat ≤ mrk1.length := by
    rw [hb.mrk_len]; exact le_trans hcv hbds.mrk_len
  have hsstk1_cv : h.cur_vars.toNat ≤ sstk1.length := by
    rw [hb.sstk_len]; exact le_trans hcv hsstk_len
  have hov_nat : ov.toNat = ot.toNat / 2 := bv32_shr1_toNat ot
  have hov_lt : ov.toNat < h.cur_vars.toNat := by rw [hov_nat]; omega
  obtain ⟨hab2, hmono2, hmono8⟩ := shrink_set_bit8_monos hmrk1_cv hov_lt
  have hmin2 := minMarkInv_set_bit8 htr hmrk1_cv hb.min_inv hov_lt
  have hb2 : ShrinkBaseInv h vals mrk mrk2 tmp mclr mclr1 lvl rsns sstk sstk2 wsort wsort1 ar trl
      mcl1 mcf1 (slen + 1) keepLen := by
    refine ⟨by simp [mrk2, hb.mrk_len], hb.mclr_len, hb.mcl_le, by simp [sstk2, hb.sstk_len],
      hb.wsort_len, by omega, fun w hw' => (hab2 w hw').trans (hb.mrk_above w hw'), hmin2,
      fun w hw' h2 => hmono2 w hw' (hb.mono2 w hw' h2), fun w hw' h8 => ?_, fun j hj => ?_⟩
    · by_cases hwe : w = ov.toNat
      · subst w; exact ⟨slen, by omega, by
          dsimp only [sstk2]; rw [List.getElem?_set_self (by omega), Option.getD_some]⟩
      · dsimp only [mrk2] at h8; rw [List.getElem?_set_ne (Ne.symm hwe)] at h8
        obtain ⟨j, hj, hje⟩ := hb.bit8_sstk w hw' h8
        exact ⟨j, by omega, by dsimp only [sstk2]; rwa [List.getElem?_set_ne (by omega)]⟩
    · dsimp only [sstk2]; by_cases hjs : j = slen
      · subst j; rw [List.getElem?_set_self (by omega), Option.getD_some]; exact hov_lt
      · rw [List.getElem?_set_ne (Ne.symm hjs)]; exact hb.sstk_lt j (by omega)
  refine ⟨hb2, fun j hj1 hj2 => hmono8 _ (hblk_lt j hj1 hj2) (hblk_8 j hj1 hj2), fun j hj => ?_,
    fun w hw' h8 => ?_, ?_, by omega, by omega, ?_⟩
  · dsimp only [sstk2]; by_cases hjs : j = slen
    · subst j; rw [List.getElem?_set_self (by omega), Option.getD_some]
      dsimp only [mrk2]; rw [List.getElem?_set_self (by omega), Option.getD_some]
      exact bv8_and8_of_or8 _
    · rw [List.getElem?_set_ne (Ne.symm hjs)]
      exact hmono8 _ (hb.sstk_lt j (by omega)) (hsstk_8 j (by omega))
  · by_cases hwe : w = ov.toNat
    · subst w; refine ⟨by rw [hov_nat]; exact hlov_eq, k_ot, Nat.lt_trans hk_lt huip_te, ?_,
        Or.inl hk_tlim⟩
      have hln := xor1_div2 ot.toNat; rw [hk_eq, hln, hov_nat]
    · dsimp only [mrk2] at h8; rw [List.getElem?_set_ne (Ne.symm hwe)] at h8
      obtain ⟨hl, idx, hidx_te, hidx_v, hdisj⟩ := h8_pre w hw' h8
      exact ⟨hl, idx, hidx_te, hidx_v, hdisj.elim Or.inl fun hdis => hdis.elim
        (fun h2 => Or.inr (Or.inl (shrinkResolved_mono htr hmono2 hmono8 h2))) (Or.inr ∘ Or.inr)⟩
  · have htc := trailCount8_set_bit8_le (trl := trl) (mrk := mrk1)
      (fun i j hi hj heq => htr.trail_vars_nodup i j (by omega) (by omega) heq)
      ov.toNat (min (t_lim + 1) h.trail_end.toNat) (Nat.min_le_right _ _)
    dsimp only [mrk2]; omega
  · rw [← hov_nat]; dsimp only [mrk2]
    rw [List.getElem?_set_self (by omega), Option.getD_some]
    exact bv8_and8_of_or8 _

public theorem shrink_step_pre_mark2 {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk mrk1 mrk2 : List (BitVec 8)}
    {tmp mclr mclr2 lvl rsns sstk sstk1 wsort wsort2 ar trl : List (BitVec 32)}
    {blvl : BitVec 32} {beg end_b keepLen open_cnt slen t_lim idx_uip : Nat}
    {mcl2 mcf2 : BitVec 64}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hb : ShrinkBaseInv h vals mrk mrk2 tmp mclr mclr2 lvl rsns sstk sstk1 wsort wsort2 ar trl
      mcl2 mcf2 slen keepLen)
    (hmono2 : ∀ w < h.cur_vars.toNat,
      (mrk1[w]?.getD 0#8 &&& 2#8) ≠ 0#8 → (mrk2[w]?.getD 0#8 &&& 2#8) ≠ 0#8)
    (hbit8 : ∀ w < h.cur_vars.toNat,
      (mrk2[w]?.getD 0#8 &&& 8#8) = (mrk1[w]?.getD 0#8 &&& 8#8))
    (hblk_lt : ∀ j, beg ≤ j → j < end_b → (tmp[j]?.getD 0#32).toNat / 2 < h.cur_vars.toNat)
    (hblk_8 : ShrinkBlk8 tmp mrk1 beg end_b) (hsstk_8 : ShrinkStk8 mrk1 sstk1 slen)
    (h8_pre : ShrinkAll8 h.cur_vars.toNat blvl vals trl lvl rsns ar h.cur_level.toNat
      h.trail_end.toNat h.arena_len.toNat mrk1 t_lim idx_uip)
    (hcnt_pre : trailCount8 trl mrk1 (min (t_lim + 1) h.trail_end.toNat) ≤ open_cnt - 1) :
    ShrinkBlk8 tmp mrk2 beg end_b ∧ ShrinkStk8 mrk2 sstk1 slen ∧
    ShrinkAll8 h.cur_vars.toNat blvl vals trl lvl rsns ar h.cur_level.toNat
      h.trail_end.toNat h.arena_len.toNat mrk2 t_lim idx_uip ∧
    trailCount8 trl mrk2 (min (t_lim + 1) h.trail_end.toNat) ≤ open_cnt - 1 := by
  have hm8 : ∀ w < h.cur_vars.toNat, (mrk1[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
      (mrk2[w]?.getD 0#8 &&& 8#8) ≠ 0#8 := fun w hw' h8 => by rwa [hbit8 w hw']
  refine ⟨fun j hj1 hj2 => by rw [hbit8 _ (hblk_lt j hj1 hj2)]; exact hblk_8 j hj1 hj2,
    fun j hj => by rw [hbit8 _ (hb.sstk_lt j hj)]; exact hsstk_8 j hj, fun w hw' h8 => ?_, ?_⟩
  · rw [hbit8 w hw'] at h8
    obtain ⟨hl, idx, hidx_te, hidx_v, hdisj⟩ := h8_pre w hw' h8
    exact ⟨hl, idx, hidx_te, hidx_v, hdisj.elim Or.inl fun hdis => hdis.elim
      (fun h2 => Or.inr (Or.inl (shrinkResolved_mono htr hmono2 hm8 h2))) (Or.inr ∘ Or.inr)⟩
  · have htc := trailCount8_eq_of_bit8_eq (trl := trl) (mrk1 := mrk1) (mrk2 := mrk2)
      (n := min (t_lim + 1) h.trail_end.toNat) (fun j hj => by
        have := htr.trail_lits_lt j (Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)); omega) hbit8
    rw [htc]; exact hcnt_pre

public theorem shrink_blk_success_finish {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk mrk1 mrkf : List (BitVec 8)}
    {tmp tmp' mclr mclr1 mclrf lvl rsns ws2 sstk sstk1 wsort wsort1 ar trl : List (BitVec 32)}
    {beg end_b keepLen slen idx_uip : Nat} {blvl uip : BitVec 32}
    {mcl1 mcf1 mclf mcff : BitVec 64}
    (hbds : MinBaseBounds h mrk mclr lvl rsns ws2 wsort ar trl vals)
    (htmp_len0 : h.max_vars.toNat ≤ tmp.length)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hbe : beg < end_b) (hek : end_b ≤ keepLen) (hkc : keepLen ≤ h.cur_vars.toNat)
    (hkeep_spec : ∀ k < keepLen, tmp[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      let l := (tmp[k]?.getD 0#32).toNat
      l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 0xFF#8 ∧
      (mrk[l / 2]?.getD 0#8 &&& 2#8) ≠ 0#8)
    (hb : ShrinkBaseInv h vals mrk mrk1 tmp mclr mclr1 lvl rsns sstk sstk1 wsort wsort1 ar trl
      mcl1 mcf1 slen keepLen)
    (htmp'_len : tmp'.length = tmp.length)
    (hdomf : ∀ w < h.cur_vars.toNat, (mrkf[w]?.getD 0#8 &&& 0xF1#8) = 0#8)
    (hcovf : mcff = 0#64 → ∀ w < h.cur_vars.toNat, (mrkf[w]?.getD 0#8 &&& 6#8) ≠ 0#8 →
      ∃ k < mclf.toNat, (mclrf[k]?.getD 0#32).toNat = w)
    (hmono1f : ∀ w < h.cur_vars.toNat,
      (mrk1[w]?.getD 0#8 &&& 2#8) ≠ 0#8 → (mrkf[w]?.getD 0#8 &&& 2#8) ≠ 0#8)
    (h8_to_2f : ∀ w < h.cur_vars.toNat,
      (mrk1[w]?.getD 0#8 &&& 8#8) ≠ 0#8 → (mrkf[w]?.getD 0#8 &&& 2#8) ≠ 0#8)
    (hnew2_only : ∀ w < h.cur_vars.toNat, (mrkf[w]?.getD 0#8 &&& 2#8) ≠ 0#8 →
      (mrk1[w]?.getD 0#8 &&& 2#8) ≠ 0#8 ∨ (mrk1[w]?.getD 0#8 &&& 8#8) ≠ 0#8)
    (huip_te : idx_uip < h.trail_end.toNat)
    (huip_eq : (trl[idx_uip]?.getD 0#32).toNat = uip.toNat)
    (huip_8 : (mrk1[uip.toNat / 2]?.getD 0#8 &&& 8#8) ≠ 0#8)
    (huip_lvl : (lvl[uip.toNat / 2]?.getD 0#32).toNat = blvl.toNat)
    (hres : ∀ w < h.cur_vars.toNat, (mrk1[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
      w = uip.toNat / 2 ∨ ∃ idx < h.trail_end.toNat, idx_uip < idx ∧
        (trl[idx]?.getD 0#32).toNat / 2 = w ∧
        ShrinkResolved h.cur_vars.toNat h.cur_level.toNat h.arena_len.toNat vals trl lvl rsns ar
          mrk1 idx)
    (hblk1 : ShrinkBlk8 tmp mrk1 beg end_b)
    (htmp_out : ∀ k < keepLen, (k < beg ∨ end_b ≤ k) → tmp'[k]? = tmp[k]?)
    (htmp_beg : tmp'[beg]? = some (uip ^^^ 1#32))
    (htmp_rest : ∀ k, beg < k → k < end_b → tmp'[k]? = some 0xFFFFFFFF#32) :
    let keep' := activeTmpLits tmp' keepLen
    MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      mclf.toNat mcff vals mrkf mclrf trl lvl rsns ar keep' ∧
    ((cnfOfClauses F_cur).EntailsClause (cnfClause (activeTmpLits tmp keepLen)) →
      (cnfOfClauses F_cur).EntailsClause (cnfClause keep')) ∧
    (∀ k, beg ≤ k → k < end_b → tmp'[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      (lvl[(tmp'[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = blvl.toNat) ∧
    (∀ k < keepLen, tmp'[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      let l := (tmp'[k]?.getD 0#32).toNat
      l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 0xFF#8 ∧
      (mrkf[l / 2]?.getD 0#8 &&& 2#8) ≠ 0#8) := by
  intro keep'
  have hcv := hbds.cv_le
  have hmv31 := hbds.mv_lt
  have huip_lt : uip.toNat < 2 * h.cur_vars.toNat := by
    rw [← huip_eq]; exact htr.trail_lits_lt _ huip_te
  obtain ⟨hnuip_xor, hnuip_lt⟩ := bv32_xor1_toNat_lt huip_lt
  have hnuip_ne : (uip ^^^ 1#32) ≠ 0xFFFFFFFF#32 := by
    intro heq
    have : uip.toNat = 4294967294 := by bv_omega
    omega
  have hnuip_mem : (uip ^^^ 1#32).toNat ∈ keep' := by
    dsimp only [keep', activeTmpLits]; rw [mem_filter_map_toNat_take]
    exact ⟨beg, by rw [htmp'_len]; omega, uip ^^^ 1#32, htmp_beg, hnuip_ne, rfl⟩
  have hmin_f : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      mclf.toNat mcff vals mrkf mclrf trl lvl rsns ar keep' := by
    refine ⟨hdomf, hcovf, fun idx hi h2f => ?_⟩
    have hv_lt : (trl[idx]?.getD 0#32).toNat / 2 < h.cur_vars.toNat := by
      have := htr.trail_lits_lt idx hi; omega
    by_cases hv8 : (mrk1[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0#8 &&& 8#8) ≠ 0#8
    · rcases hres _ hv_lt hv8 with hvu | ⟨idx2, hi2, _, hv2, hr2⟩
      · have hidx := htr.trail_vars_nodup idx idx_uip hi huip_te (by rw [huip_eq]; exact hvu)
        subst hidx; left; rwa [huip_eq, ← hnuip_xor]
      · have hidx := htr.trail_vars_nodup idx idx2 hi hi2 hv2.symm; subst hidx
        exact Or.inr (shrinkResolved_to_rem htr hmono1f h8_to_2f hr2)
    · rcases hb.min_inv.rem_sound idx hi ((hnew2_only _ hv_lt h2f).resolve_right hv8) with
        hin | hok
      · dsimp only [activeTmpLits] at hin; rw [mem_filter_map_toNat_take] at hin
        obtain ⟨k, hk, b, hkb, hne, hbn⟩ := hin
        have hkbnd : k < beg ∨ end_b ≤ k := by
          by_cases hlt_b : k < beg; · exact Or.inl hlt_b
          by_cases hge_e : end_b ≤ k; · exact Or.inr hge_e
          exfalso; have h8k := hblk1 k (by omega) (by omega)
          have htmp_b : (tmp[k]?.getD 0#32).toNat / 2 = (trl[idx]?.getD 0#32).toNat / 2 := by
            rw [hkb, Option.getD_some, hbn]; exact xor1_div2 _
          rw [htmp_b] at h8k; exact hv8 h8k
        left; dsimp only [keep', activeTmpLits]; rw [mem_filter_map_toNat_take]
        exact ⟨k, by rw [htmp'_len]; omega, b, (htmp_out k (by omega) hkbnd).trans hkb, hne, hbn⟩
      · exact Or.inr (remSound_lift_mrk2 htr hmono1f hok)
  have hEnt_f : (cnfOfClauses F_cur).EntailsClause (cnfClause (activeTmpLits tmp keepLen)) →
      (cnfOfClauses F_cur).EntailsClause (cnfClause keep') := by
    intro hEnt0
    refine minMark_entails htr hmin_f hEnt0 fun l hl => ?_
    dsimp only [activeTmpLits] at hl; rw [mem_filter_map_toNat_take] at hl
    obtain ⟨k, hk, b, hkb, hne, rfl⟩ := hl
    obtain ⟨hlt, hfals, hm2⟩ := hkeep_spec k (by omega) (by rwa [hkb, Option.getD_some])
    have hlb : (tmp[k]?.getD 0#32).toNat = b.toNat := by rw [hkb, Option.getD_some]
    rw [hlb] at hlt hfals hm2
    exact ⟨hlt, hfals, Or.inr (hmono1f _ (by omega) (hb.mono2 _ (by omega) hm2))⟩
  have hlvl_f : ∀ k, beg ≤ k → k < end_b → tmp'[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      (lvl[(tmp'[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = blvl.toNat := by
    intro k hk1 hk2 hne; by_cases hkb : k = beg
    · subst k; rw [show tmp'[beg]?.getD 0#32 = uip ^^^ 1#32 by rw [htmp_beg, Option.getD_some],
        hnuip_xor, xor1_div2 uip.toNat, huip_lvl]
    · exfalso; rw [htmp_rest k (by omega) hk2, Option.getD_some] at hne; exact hne rfl
  refine ⟨hmin_f, hEnt_f, hlvl_f, fun k hk hne => ?_⟩
  by_cases hkbnd : k < beg ∨ end_b ≤ k
  · rw [htmp_out k hk hkbnd] at hne ⊢
    obtain ⟨hlt, hfals, hm2⟩ := hkeep_spec k hk hne
    exact ⟨hlt, hfals, hmono1f _ (by omega) (hb.mono2 _ (by omega) hm2)⟩
  · have hk1 : k = beg := by
      by_cases hke : k = beg; · exact hke
      exfalso; rw [htmp_rest k (by omega) (by omega), Option.getD_some] at hne; exact hne rfl
    subst k; rw [show tmp'[beg]?.getD 0#32 = uip ^^^ 1#32 by rw [htmp_beg, Option.getD_some]]
    exact ⟨hnuip_lt,
      (htr.vals_neg_iff _ hnuip_lt).mpr (by
        rw [hnuip_xor, xor1_xor1, ← huip_eq]; exact htr.trail_vals_true idx_uip huip_te),
      h8_to_2f _ (by omega) (by rwa [hnuip_xor, xor1_div2 uip.toNat])⟩

public theorem shrink_init_step {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk mrk1 : List (BitVec 8)}
    {tmp mclr lvl rsns ws2 sstk sstk1 wsort ar trl tpos : List (BitVec 32)}
    (hbds : MinBaseBounds h mrk mclr lvl rsns ws2 wsort ar trl vals)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hsstk_len : h.max_vars.toNat ≤ sstk.length)
    {beg end_b keepLen slen k : Nat} {blvl : BitVec 32} {max_tr : BitVec 64}
    (hbeg_k : beg ≤ k) (hk_lt : k < end_b) (hend_kl : end_b ≤ keepLen)
    (hkl_cv : keepLen ≤ h.cur_vars.toNat)
    (hblk : ∀ j, beg ≤ j → j < end_b →
      let l := (tmp[j]?.getD 0#32).toNat
      l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 0xFF#8 ∧
      (lvl[l / 2]?.getD 0#32).toNat = blvl.toNat ∧
      (tpos[l / 2]?.getD 0#32).toNat ≤ max_tr.toNat)
    (hb : ShrinkBaseInv h vals mrk mrk1 tmp mclr mclr lvl rsns sstk sstk1 wsort wsort ar trl
      h.min_clr_len h.min_clr_full slen keepLen)
    (hsstk_8 : ShrinkStk8 mrk1 sstk1 slen)
    (hblk_prev : ∀ j, beg ≤ j → j < k →
      (mrk1[(tmp[j]?.getD 0#32).toNat / 2]?.getD 0#8 &&& 8#8) ≠ 0#8)
    (hcnt_le : trailCount8 trl mrk1 (min (max_tr.toNat + 1) h.trail_end.toNat) ≤ slen)
    (hno8_other : ∀ w < h.cur_vars.toNat, (mrk1[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
      ∃ j, beg ≤ j ∧ j < k ∧ (tmp[j]?.getD 0#32).toNat / 2 = w)
    (hslen_k : slen = k - beg) (hk_arr : k < tmp.length) :
    let v := tmp[k]'hk_arr >>> 1
    let mrk2 := mrk1.set v.toNat (mrk1[v.toNat]?.getD 0#8 ||| 8#8)
    let sstk2 := sstk1.set slen v
    v.toNat < h.cur_vars.toNat ∧ slen < sstk1.length ∧ v.toNat < mrk1.length ∧
    ShrinkBaseInv h vals mrk mrk2 tmp mclr mclr lvl rsns sstk sstk2 wsort wsort ar trl
      h.min_clr_len h.min_clr_full (slen + 1) keepLen ∧
    ShrinkStk8 mrk2 sstk2 (slen + 1) ∧
    (∀ j, beg ≤ j → j < k + 1 →
      (mrk2[(tmp[j]?.getD 0#32).toNat / 2]?.getD 0#8 &&& 8#8) ≠ 0#8) ∧
    trailCount8 trl mrk2 (min (max_tr.toNat + 1) h.trail_end.toNat) ≤ slen + 1 ∧
    (∀ w < h.cur_vars.toNat, (mrk2[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
      ∃ j, beg ≤ j ∧ j < k + 1 ∧ (tmp[j]?.getD 0#32).toNat / 2 = w) := by
  intro v mrk2 sstk2
  have hcv := hbds.cv_le
  have hmrk1_cv : h.cur_vars.toNat ≤ mrk1.length := by
    rw [hb.mrk_len]; exact le_trans hcv hbds.mrk_len
  have hv_nat : v.toNat = (tmp[k]?.getD 0#32).toNat / 2 := by
    dsimp only [v]; rw [bv32_shr1_toNat, List.getElem?_eq_getElem hk_arr, Option.getD_some]
  have hv_lt : v.toNat < h.cur_vars.toNat := by
    rw [hv_nat]; have := (hblk k hbeg_k hk_lt).1; omega
  have hsl_lt : slen < h.cur_vars.toNat := by omega
  have hsl_arr : slen < sstk1.length := by
    rw [hb.sstk_len]; exact lt_of_lt_of_le hsl_lt (le_trans hcv hsstk_len)
  have hv_mrk : v.toNat < mrk1.length := by omega
  obtain ⟨hab2, hmono2, hmono8⟩ := shrink_set_bit8_monos hmrk1_cv hv_lt
  have hmin2 := minMarkInv_set_bit8 htr hmrk1_cv hb.min_inv hv_lt
  have hb2 : ShrinkBaseInv h vals mrk mrk2 tmp mclr mclr lvl rsns sstk sstk2 wsort wsort ar trl
      h.min_clr_len h.min_clr_full (slen + 1) keepLen := by
    refine ⟨by simp [mrk2, hb.mrk_len], hb.mclr_len, hb.mcl_le, by simp [sstk2, hb.sstk_len],
      hb.wsort_len, by omega, fun w hw' => (hab2 w hw').trans (hb.mrk_above w hw'), hmin2,
      fun w hw' h2 => hmono2 w hw' (hb.mono2 w hw' h2), fun w hw' h8 => ?_, fun j hj => ?_⟩
    · by_cases hwe : w = v.toNat
      · subst w; exact ⟨slen, by omega, by
          dsimp only [sstk2]; rw [List.getElem?_set_self hsl_arr, Option.getD_some]⟩
      · dsimp only [mrk2] at h8; rw [List.getElem?_set_ne (Ne.symm hwe)] at h8
        obtain ⟨j, hj, hje⟩ := hb.bit8_sstk w hw' h8
        exact ⟨j, by omega, by dsimp only [sstk2]; rwa [List.getElem?_set_ne (by omega)]⟩
    · dsimp only [sstk2]; by_cases hjs : j = slen
      · subst j; rw [List.getElem?_set_self hsl_arr, Option.getD_some]; exact hv_lt
      · rw [List.getElem?_set_ne (Ne.symm hjs)]; exact hb.sstk_lt j (by omega)
  have htc := trailCount8_set_bit8_le (trl := trl) (mrk := mrk1)
    (fun i j hi hj heq => htr.trail_vars_nodup i j (by omega) (by omega) heq)
    v.toNat (min (max_tr.toNat + 1) h.trail_end.toNat) (Nat.min_le_right _ _)
  refine ⟨hv_lt, hsl_arr, hv_mrk, hb2, fun j hj => ?_, fun j hj1 hj2 => ?_,
    by dsimp only [mrk2]; omega, fun w hw' h8 => ?_⟩
  · dsimp only [sstk2]; by_cases hjs : j = slen
    · subst j; rw [List.getElem?_set_self hsl_arr, Option.getD_some]
      dsimp only [mrk2]; rw [List.getElem?_set_self hv_mrk, Option.getD_some]
      exact bv8_and8_of_or8 _
    · rw [List.getElem?_set_ne (Ne.symm hjs)]
      exact hmono8 _ (hb.sstk_lt j (by omega)) (hsstk_8 j (by omega))
  · by_cases hjk : j = k
    · subst j; rw [← hv_nat]; dsimp only [mrk2]
      rw [List.getElem?_set_self hv_mrk, Option.getD_some]
      exact bv8_and8_of_or8 _
    · have hjl : (tmp[j]?.getD 0#32).toNat / 2 < h.cur_vars.toNat := by
        have := (hblk j hj1 (by omega)).1; omega
      exact hmono8 _ hjl (hblk_prev j hj1 (by omega))
  · by_cases hwe : w = v.toNat
    · subst w; exact ⟨k, hbeg_k, by omega, hv_nat.symm⟩
    · dsimp only [mrk2] at h8; rw [List.getElem?_set_ne (Ne.symm hwe)] at h8
      obtain ⟨j, hj1, hj2, hje⟩ := hno8_other w hw' h8
      exact ⟨j, hj1, by omega, hje⟩

public theorem shrink_init_all8 {F_cur : List (List Nat)} {h : FullHdr} {vals : List (BitVec 8)}
    {tmp lvl rsns ar trl tpos : List (BitVec 32)}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (htpos_inv : ∀ i < h.trail_end.toNat,
      (tpos[(trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = i)
    {beg end_b : Nat} {blvl : BitVec 32} {max_tr : BitVec 64} {mrk1 : List (BitVec 8)}
    (hblvl_pos : 0 < blvl.toNat)
    (hblk : ∀ j, beg ≤ j → j < end_b →
      let l := (tmp[j]?.getD 0#32).toNat
      l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 0xFF#8 ∧
      (lvl[l / 2]?.getD 0#32).toNat = blvl.toNat ∧
      (tpos[l / 2]?.getD 0#32).toNat ≤ max_tr.toNat)
    (hno8_other : ∀ w < h.cur_vars.toNat, (mrk1[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
      ∃ j, beg ≤ j ∧ j < end_b ∧ (tmp[j]?.getD 0#32).toNat / 2 = w) :
    ShrinkAll8 h.cur_vars.toNat blvl vals trl lvl rsns ar h.cur_level.toNat
      h.trail_end.toNat h.arena_len.toNat mrk1 max_tr.toNat h.trail_end.toNat := by
  intro w hwv h8
  obtain ⟨j, hj1, hj2, hjeq⟩ := hno8_other w hwv h8
  have hbj := hblk j hj1 hj2
  obtain ⟨idx, hi, hieq⟩ := htr.vals_pos_on_trail _
    (by have := xor1_div2 (tmp[j]?.getD 0#32).toNat; omega)
    ((htr.vals_neg_iff _ hbj.1).mp hbj.2.1)
    (by rw [xor1_div2, hbj.2.2.1]; exact hblvl_pos)
  have hidx_v : (trl[idx]?.getD 0#32).toNat / 2 = w := by
    have hln := xor1_div2 (tmp[j]?.getD 0#32).toNat; rw [hieq, hln, hjeq]
  have htp := htpos_inv idx hi
  have htp_eq : (tpos[w]?.getD 0#32).toNat = idx := by rw [← hidx_v]; exact htp
  refine ⟨by rw [← hjeq]; exact hbj.2.2.1, idx, hi, hidx_v, Or.inl ?_⟩
  rw [← htp_eq, ← hjeq]; exact hbj.2.2.2

public theorem shrink_trail_found {F_cur : List (List Nat)} {h : FullHdr} {vals : List (BitVec 8)}
    {lvl rsns trl ar : List (BitVec 32)} (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    {blvl lit : BitVec 32} {mrk1 : List (BitVec 8)} {open_i t_in t_cur : Nat}
    (h8_in : ShrinkAll8 h.cur_vars.toNat blvl vals trl lvl rsns ar h.cur_level.toNat
      h.trail_end.toNat h.arena_len.toNat mrk1 t_in h.trail_end.toNat)
    (hcnt_in : trailCount8 trl mrk1 (min (t_in + 1) h.trail_end.toNat) ≤ open_i)
    (ht_le : t_cur ≤ t_in) (ht_te : t_cur < h.trail_end.toNat)
    (hlit_eq : lit = trl[t_cur]?.getD 0#32)
    (h8_above : ∀ j, t_cur < j → j ≤ min t_in (h.trail_end.toNat - 1) →
      (mrk1[(trl[j]?.getD 0#32).toNat / 2]?.getD 0#8 &&& 8#8) = 0#8)
    (h8_lit : (mrk1[(lit >>> 1).toNat]?.getD 0#8 &&& 8#8) ≠ 0#8) :
    trailCount8 trl mrk1 t_cur ≤ open_i - 1 ∧
    ShrinkAll8 h.cur_vars.toNat blvl vals trl lvl rsns ar h.cur_level.toNat
      h.trail_end.toNat h.arena_len.toNat mrk1 (t_cur - 1) t_cur ∧
    (mrk1[(lit >>> 1).toNat]?.getD 0#8 &&& 8#8) ≠ 0#8 ∧
    (lvl[lit.toNat / 2]?.getD 0#32).toNat = blvl.toNat := by
  have hlt2v := htr.trail_lits_lt t_cur ht_te
  have hdiv : (lit >>> 1).toNat = (trl[t_cur]?.getD 0#32).toNat / 2 := by
    rw [bv32_shr1_toNat, ← hlit_eq]
  have h8_tc : (mrk1[(trl[t_cur]?.getD 0#32).toNat / 2]?.getD 0#8 &&& 8#8) ≠ 0#8 := by
    rwa [← hdiv]
  have hmn_eq : min (t_in + 1) h.trail_end.toNat = min t_in (h.trail_end.toNat - 1) + 1 := by omega
  have htc_zero := trailCount8_eq_of_zero_range (trl := trl) (mrk := mrk1)
    (a := t_cur + 1) (b := min (t_in + 1) h.trail_end.toNat) (by omega)
    (fun j hj1 hj2 => h8_above j (by omega) (by omega))
  rw [trailCount8_step_nz h8_tc] at htc_zero
  have hcnt' : trailCount8 trl mrk1 t_cur ≤ open_i - 1 := by omega
  have h8' : ShrinkAll8 h.cur_vars.toNat blvl vals trl lvl rsns ar h.cur_level.toNat
      h.trail_end.toNat h.arena_len.toNat mrk1 (t_cur - 1) t_cur := by
    intro w hwv hw8
    obtain ⟨hl, idx, hi, hv, hdisj⟩ := h8_in w hwv hw8
    refine ⟨hl, idx, hi, hv, ?_⟩
    rcases hdisj with hle | hres | heq_te
    · by_cases hit : idx = t_cur
      · exact Or.inr (Or.inr hit)
      · have hnot : ¬ t_cur < idx := by
          intro hgt
          have hz := h8_above idx hgt (by omega)
          rw [hv] at hz; exact hw8 hz
        exact Or.inl (by omega)
    · exact Or.inr (Or.inl hres)
    · exfalso; omega
  have hbl := (h8' (lit.toNat / 2) (by rw [hlit_eq]; omega)
    (by rwa [← hlit_eq] at h8_tc)).1
  exact ⟨hcnt', h8', h8_lit, hbl⟩

public theorem shrink_open1_done {cv clvl trl_end alen t_uip : Nat}
    {blvl uip : BitVec 32} {vals : List (BitVec 8)}
    {trl lvl rsns ar : List (BitVec 32)} {mrk1 : List (BitVec 8)}
    (huip_eq : (trl[t_uip]?.getD 0#32).toNat = uip.toNat)
    (h8_all : ShrinkAll8 cv blvl vals trl lvl rsns ar clvl trl_end alen mrk1 (t_uip - 1) t_uip)
    (hcnt : trailCount8 trl mrk1 t_uip = 0) :
    ∀ w < cv, (mrk1[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
      w = uip.toNat / 2 ∨ ∃ idx < trl_end, t_uip < idx ∧
        (trl[idx]?.getD 0#32).toNat / 2 = w ∧
        ShrinkResolved cv clvl alen vals trl lvl rsns ar mrk1 idx := by
  intro w hwv hw8
  obtain ⟨_, idx, hi, hv, hdisj⟩ := h8_all w hwv hw8
  rcases hdisj with hlt | hres | heq
  · by_cases ht0 : t_uip = 0
    · rw [ht0] at hlt; have : idx = 0 := by omega
      subst this; left; rw [← hv, ← huip_eq, ht0]
    · exfalso; have hz := trailCount8_eq_zero_mem hcnt (by omega : idx < t_uip)
      rw [hv] at hz; exact hw8 hz
  · by_cases hi_le : t_uip < idx
    · exact Or.inr ⟨idx, hi, hi_le, hv, hres⟩
    · by_cases heq : idx = t_uip
      · subst heq; left; rw [← hv, huip_eq]
      · exfalso; have hz := trailCount8_eq_zero_mem hcnt (by omega : idx < t_uip)
        rw [hv] at hz; exact hw8 hz
  · subst heq; left; rw [← hv, huip_eq]

public structure ShrinkClInv (h : FullHdr) (vals mrk mrk0 : List (BitVec 8))
    (tmp mclr lvl rsns sstk wsort ar trl : List (BitVec 32))
    (blvl uip rsn : BitVec 32) (beg end_b keepLen t_uip : Nat)
    (is_bin : Bool) (open_i slen i_nat : Nat) (failed : Bool)
    (mrk1 : List (BitVec 8)) (mclr1 sstk1 wsort1 : List (BitVec 32))
    (mcl1 mcf1 : BitVec 64) : Prop where
  base : ShrinkBaseInv h vals mrk mrk1 tmp mclr mclr1 lvl rsns sstk sstk1 wsort wsort1 ar trl
    mcl1 mcf1 slen keepLen
  mono2_prev : ∀ w < h.cur_vars.toNat,
    (mrk0[w]?.getD 0#8 &&& 2#8) ≠ 0#8 → (mrk1[w]?.getD 0#8 &&& 2#8) ≠ 0#8
  ok : failed = false →
    ShrinkBlk8 tmp mrk1 beg end_b ∧ ShrinkStk8 mrk1 sstk1 slen ∧
    ShrinkAll8 h.cur_vars.toNat blvl vals trl lvl rsns ar h.cur_level.toNat
      h.trail_end.toNat h.arena_len.toNat mrk1 (t_uip - 1) t_uip ∧
    trailCount8 trl mrk1 t_uip ≤ open_i - 1 ∧
    2 ≤ open_i ∧ open_i ≤ (end_b - beg) + slen ∧
    (∀ k < i_nat, ShrinkCovAt vals trl lvl ar mrk1 t_uip rsn is_bin k)

public theorem shrink_cl_after_step {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk1 : List (BitVec 8)} {lvl rsns trl ar : List (BitVec 32)}
    (hal : h.arena_len.toNat ≤ ar.length)
    {blvl uip rsn : BitVec 32} {t_uip open_i : Nat} {is_bin : Bool}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (ht_te : t_uip < h.trail_end.toNat) (ht_pos : 0 < t_uip)
    (huip_eq : (trl[t_uip]?.getD 0#32).toNat = uip.toNat)
    (huip_lvl : (lvl[uip.toNat / 2]?.getD 0#32).toNat = blvl.toNat)
    (hblvl_lt : blvl.toNat < h.cur_level.toNat)
    (hrsn_ne : rsn ≠ 0xFFFFFFFF#32)
    (hrsn_eq : rsn = rsns[(trl[t_uip]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32)
    (his_bin : (is_bin = true) ↔ (rsn &&& 0x80000000#32) ≠ 0#32)
    (hcsz_cov : ∀ j < (if is_bin then 1 else arenaClauseSize ar rsn.toNat),
      ShrinkCovAt vals trl lvl ar mrk1 t_uip rsn is_bin j)
    (h8_all : ShrinkAll8 h.cur_vars.toNat blvl vals trl lvl rsns ar h.cur_level.toNat
      h.trail_end.toNat h.arena_len.toNat mrk1 (t_uip - 1) t_uip)
    (hcnt : trailCount8 trl mrk1 t_uip ≤ open_i - 1) :
    ShrinkAll8 h.cur_vars.toNat blvl vals trl lvl rsns ar h.cur_level.toNat
      h.trail_end.toNat h.arena_len.toNat mrk1 (t_uip - 1) h.trail_end.toNat ∧
    trailCount8 trl mrk1 (min ((t_uip - 1) + 1) h.trail_end.toNat) ≤ open_i - 1 := by
  have hres : ShrinkResolved h.cur_vars.toNat h.cur_level.toNat h.arena_len.toNat vals
      trl lvl rsns ar mrk1 t_uip := by
    apply shrink_rsn_loop_done htr hal ht_te (by rw [huip_eq, huip_lvl]; exact hblvl_lt)
      (by rwa [← hrsn_eq])
    dsimp only; rw [← hrsn_eq]; intro j hj
    by_cases hbn : (rsn &&& 0x80000000#32) ≠ 0#32
    · have hibt : is_bin = true := his_bin.mpr hbn
      have hj' := hcsz_cov j (by
        simp only [eq_true hbn, ↓reduceIte] at hj; simp only [eq_true hibt, ↓reduceIte]; exact hj)
      simpa only [ShrinkCovAt, shrinkRsnLit, eq_true hibt, eq_true hbn, ↓reduceIte] using hj'
    · have hibf : is_bin = false := Bool.eq_false_iff.mpr fun ht => hbn (his_bin.mp ht)
      have hf' : (is_bin = true) = False := by rw [hibf]; exact Bool.false_eq_true
      have hj' := hcsz_cov j (by
        simp only [eq_false hbn, ↓reduceIte] at hj; simp only [hf', ↓reduceIte]; exact hj)
      simpa only [ShrinkCovAt, shrinkRsnLit, hf', eq_false hbn, ↓reduceIte] using hj'
  refine ⟨fun w hwv hw8 => ?_, ?_⟩
  · obtain ⟨hl, idx, hi, hv, hdisj⟩ := h8_all w hwv hw8
    refine ⟨hl, idx, hi, hv, ?_⟩
    rcases hdisj with hle | hsr | hit
    · exact Or.inl hle
    · exact Or.inr (Or.inl hsr)
    · subst hit; exact Or.inr (Or.inl hres)
  · rw [show t_uip - 1 + 1 = t_uip by omega, Nat.min_eq_left (le_of_lt ht_te)]; exact hcnt

public theorem shrink_reason_facts {F_cur : List (List Nat)} {h : FullHdr} {vals : List (BitVec 8)}
    {lvl rsns trl ar : List (BitVec 32)}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hal : h.arena_len.toNat ≤ ar.length)
    {t_uip : Nat} {uip blvl rsn : BitVec 32} {is_bin : Bool}
    (ht_te : t_uip < h.trail_end.toNat)
    (huip_eq : (trl[t_uip]?.getD 0#32).toNat = uip.toNat)
    (huip_lvl : (lvl[uip.toNat / 2]?.getD 0#32).toNat = blvl.toNat)
    (hblvl_lt : blvl.toNat < h.cur_level.toNat)
    (hrsn_eq : rsn = rsns[(trl[t_uip]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32)
    (hrsn_ne : rsn ≠ 0xFFFFFFFF#32)
    (his_bin : (is_bin = true) ↔ (rsn &&& 0x80000000#32) ≠ 0#32) :
    (is_bin = false →
      rsn.toNat ∈ arenaClauseRefs ar h.arena_len.toNat ∧
      arenaClauseGarb ar rsn.toNat = false ∧
      rsn.toNat + 3 ≤ h.arena_len.toNat ∧ 3 ≤ arenaClauseSize ar rsn.toNat ∧
      rsn.toNat + 3 + arenaClauseSize ar rsn.toNat ≤ h.arena_len.toNat) ∧
    (∀ k < (if is_bin then 1 else arenaClauseSize ar rsn.toNat),
      let q := shrinkRsnLit ar rsn is_bin k
      q < 2 * h.cur_vars.toNat ∧
      (q = uip.toNat ∨ ((lvl[q / 2]?.getD 0#32).toNat = 0 ∧ vals[q]?.getD 0#8 = 0xFF#8) ∨
        ∃ m < t_uip, (trl[m]?.getD 0#32).toNat = q ^^^ 1 ∧
          (lvl[q / 2]?.getD 0#32).toNat ≤ blvl.toNat)) := by
  have hr := htr.reason_inv_below t_uip ht_te (by rw [huip_eq, huip_lvl]; exact hblvl_lt)
    (by rwa [← hrsn_eq])
  rw [← hrsn_eq] at hr
  refine ⟨fun hbf => ?_, fun k hk => ?_⟩
  · have hb : ¬ (rsn &&& 0x80000000#32) ≠ 0#32 := fun ht => by
      have := his_bin.mpr ht; rw [hbf] at this; cases this
    simp only [eq_false hb, ↓reduceIte] at hr
    have hwf := htr.arena.refs_wf _ hr.1
    exact ⟨hr.1, hr.2.1, hwf.1, hwf.2.1, hwf.2.2.1⟩
  · by_cases hbt : (rsn &&& 0x80000000#32) ≠ 0#32
    · have hibt : is_bin = true := his_bin.mpr hbt
      simp only [eq_true hbt, ↓reduceIte] at hr
      have hq : shrinkRsnLit ar rsn is_bin k = (rsn &&& 0x7FFFFFFF#32).toNat := by
        simp [shrinkRsnLit, hibt]
      rw [hq]; obtain ⟨hlt, _, h0 | ⟨m, hm, hmeq, hml⟩⟩ := hr
      · exact ⟨hlt, Or.inr (Or.inl h0)⟩
      · exact ⟨hlt, Or.inr (Or.inr ⟨m, hm, hmeq, by rw [huip_eq, huip_lvl] at hml; exact hml⟩)⟩
    · have hibf : is_bin = false := Bool.eq_false_iff.mpr fun ht => hbt (his_bin.mp ht)
      simp only [hibf] at hk
      simp only [eq_false hbt, ↓reduceIte] at hr
      have hq : shrinkRsnLit ar rsn is_bin k =
          (ar[rsn.toNat + 3 + k]?.getD 0#32).toNat := by simp [shrinkRsnLit, hibf]
      have hmem := arena_lits_mem htr hal hr.1 hk
      have hq_lt := htr.arena.lits_lt _ hr.1 hr.2.1 _ hmem
      rw [hq]
      rcases hr.2.2 _ hmem with heq | h0 | ⟨m, hm, hmeq, hml⟩
      · exact ⟨hq_lt, Or.inl (by rw [heq, huip_eq])⟩
      · exact ⟨hq_lt, Or.inr (Or.inl h0)⟩
      · exact ⟨hq_lt, Or.inr (Or.inr ⟨m, hm, hmeq, by rw [huip_eq, huip_lvl] at hml; exact hml⟩)⟩

public theorem shrink_cl_step_skip {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk mrk0 mrk1 : List (BitVec 8)}
    {tmp mclr mclr1 lvl rsns sstk sstk1 wsort wsort1 ar trl : List (BitVec 32)}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    {blvl uip rsn ot : BitVec 32} {beg end_b keepLen t_uip open_i slen i_nat : Nat}
    {mcl1 mcf1 : BitVec 64} {is_bin : Bool}
    (ht_te : t_uip < h.trail_end.toNat)
    (hinv : ShrinkClInv h vals mrk mrk0 tmp mclr lvl rsns sstk wsort ar trl
      blvl uip rsn beg end_b keepLen t_uip is_bin open_i slen i_nat false
      mrk1 mclr1 sstk1 wsort1 mcl1 mcf1)
    (hot_eq : ot.toNat = shrinkRsnLit ar rsn is_bin i_nat)
    (hstep : ot.toNat = uip.toNat ∨
      ((lvl[ot.toNat / 2]?.getD 0#32).toNat = 0 ∧ vals[ot.toNat]?.getD 0#8 = 0xFF#8) ∨
      ∃ m < t_uip, (trl[m]?.getD 0#32).toNat = ot.toNat ^^^ 1 ∧
        ((lvl[ot.toNat / 2]?.getD 0#32).toNat = 0 ∨
          (mrk1[ot.toNat / 2]?.getD 0#8 &&& 8#8) ≠ 0#8))
    (huip_eq : (trl[t_uip]?.getD 0#32).toNat = uip.toNat) :
    ShrinkClInv h vals mrk mrk0 tmp mclr lvl rsns sstk wsort ar trl
      blvl uip rsn beg end_b keepLen t_uip is_bin open_i slen (i_nat + 1) false
      mrk1 mclr1 sstk1 wsort1 mcl1 mcf1 := by
  obtain ⟨hblk, hstk, h8, hcnt, hop2, hopl, hcov⟩ := hinv.ok rfl
  refine ⟨hinv.base, hinv.mono2_prev, fun _ => ⟨hblk, hstk, h8, hcnt, hop2, hopl, ?_⟩⟩
  refine shrink_cov_lift htr ht_te (fun _ _ h' => h') (fun _ _ h' => h') hcov hot_eq ?_
  rcases hstep with heq | h0 | ⟨m, hm, hmeq, hdep⟩
  · exact Or.inl (heq.trans huip_eq.symm)
  · exact Or.inr (Or.inl h0)
  · exact Or.inr (Or.inr ⟨m, hm, hmeq, hdep.elim Or.inl (Or.inr ∘ Or.inr)⟩)

public theorem shrink_cl_step_lower_ok {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk mrk0 mrk1 mrk2 : List (BitVec 8)}
    {tmp mclr mclr1 mclr2 lvl rsns sstk sstk1 wsort wsort1 wsort2 ar trl : List (BitVec 32)}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    {blvl uip rsn ot : BitVec 32} {beg end_b keepLen t_uip open_i slen i_nat : Nat}
    {mcl1 mcl2 mcf1 mcf2 : BitVec 64} {is_bin : Bool}
    (ht_te : t_uip < h.trail_end.toNat)
    (hblk_lt : ∀ j, beg ≤ j → j < end_b → (tmp[j]?.getD 0#32).toNat / 2 < h.cur_vars.toNat)
    (hinv : ShrinkClInv h vals mrk mrk0 tmp mclr lvl rsns sstk wsort ar trl
      blvl uip rsn beg end_b keepLen t_uip is_bin open_i slen i_nat false
      mrk1 mclr1 sstk1 wsort1 mcl1 mcf1)
    (hot_eq : ot.toNat = shrinkRsnLit ar rsn is_bin i_nat)
    (hot_src : ∃ m < t_uip, (trl[m]?.getD 0#32).toNat = ot.toNat ^^^ 1)
    (hmrk2_len : mrk2.length = mrk1.length) (hmclr2_len : mclr2.length = mclr1.length)
    (hwsort2_len : wsort2.length = wsort1.length) (hmcl2_le : mcl2.toNat ≤ h.max_vars.toNat)
    (hab : ∀ w, h.cur_vars.toNat ≤ w → mrk2[w]? = mrk1[w]?)
    (hm2 : ∀ w < h.cur_vars.toNat,
      (mrk1[w]?.getD 0#8 &&& 2#8) ≠ 0#8 → (mrk2[w]?.getD 0#8 &&& 2#8) ≠ 0#8)
    (hm8 : ∀ w < h.cur_vars.toNat,
      (mrk2[w]?.getD 0#8 &&& 8#8) = (mrk1[w]?.getD 0#8 &&& 8#8))
    (hmin2 : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      mcl2.toNat mcf2 vals mrk2 mclr2 trl lvl rsns ar (activeTmpLits tmp keepLen))
    (hgot2 : (mrk2[(ot >>> 1).toNat]?.getD 0#8 &&& 2#8) ≠ 0#8) :
    ShrinkClInv h vals mrk mrk0 tmp mclr lvl rsns sstk wsort ar trl
      blvl uip rsn beg end_b keepLen t_uip is_bin open_i slen (i_nat + 1) false
      mrk2 mclr2 sstk1 wsort2 mcl2 mcf2 := by
  have hb := hinv.base
  obtain ⟨hblk, hstk, h8, hcnt, hop2, hopl, hcov⟩ := hinv.ok rfl
  have hb2 : ShrinkBaseInv h vals mrk mrk2 tmp mclr mclr2 lvl rsns sstk sstk1 wsort wsort2 ar trl
      mcl2 mcf2 slen keepLen := by
    refine ⟨hmrk2_len.trans hb.mrk_len, hmclr2_len.trans hb.mclr_len, hmcl2_le,
      hb.sstk_len, hwsort2_len.trans hb.wsort_len, hb.slen_le,
      fun w hw => (hab w hw).trans (hb.mrk_above w hw), hmin2,
      fun w hw h2 => hm2 w hw (hb.mono2 w hw h2), fun w hw h8w => ?_, hb.sstk_lt⟩
    rw [hm8 w hw] at h8w; exact hb.bit8_sstk w hw h8w
  obtain ⟨m, hm, hmeq⟩ := hot_src
  obtain ⟨hblk2, hstk2, h8_2, hcnt2⟩ := shrink_step_pre_mark2 htr hb2 hm2 hm8 hblk_lt
    hblk hstk h8 (by rw [show t_uip - 1 + 1 = t_uip by omega,
      Nat.min_eq_left (le_of_lt ht_te)]; exact hcnt)
  rw [show t_uip - 1 + 1 = t_uip by omega, Nat.min_eq_left (le_of_lt ht_te)] at hcnt2
  refine ⟨hb2, fun w hw h0 => hm2 w hw (hinv.mono2_prev w hw h0),
    fun _ => ⟨hblk2, hstk2, h8_2, hcnt2, hop2, hopl, ?_⟩⟩
  refine shrink_cov_lift htr ht_te hm2 (fun w hw h8w => by rw [hm8 w hw]; exact h8w) hcov
    hot_eq (Or.inr (Or.inr ?_))
  exact ⟨m, hm, hmeq, Or.inr (Or.inl (by rwa [← bv32_shr1_toNat ot]))⟩

public theorem shrink_cl_step_fail {h : FullHdr} {vals mrk mrk0 mrk1 mrk2 : List (BitVec 8)}
    {tmp mclr mclr1 mclr2 lvl rsns sstk sstk1 wsort wsort1 wsort2 ar trl : List (BitVec 32)}
    {blvl uip rsn : BitVec 32} {beg end_b keepLen t_uip open_i slen i_nat : Nat}
    {mcl1 mcl2 mcf1 mcf2 : BitVec 64} {is_bin : Bool}
    (hinv : ShrinkClInv h vals mrk mrk0 tmp mclr lvl rsns sstk wsort ar trl
      blvl uip rsn beg end_b keepLen t_uip is_bin open_i slen i_nat false
      mrk1 mclr1 sstk1 wsort1 mcl1 mcf1)
    (hmrk2_len : mrk2.length = mrk1.length) (hmclr2_len : mclr2.length = mclr1.length)
    (hwsort2_len : wsort2.length = wsort1.length) (hmcl2_le : mcl2.toNat ≤ h.max_vars.toNat)
    (hab : ∀ w, h.cur_vars.toNat ≤ w → mrk2[w]? = mrk1[w]?)
    (hm2 : ∀ w < h.cur_vars.toNat,
      (mrk1[w]?.getD 0#8 &&& 2#8) ≠ 0#8 → (mrk2[w]?.getD 0#8 &&& 2#8) ≠ 0#8)
    (hm8 : ∀ w < h.cur_vars.toNat,
      (mrk2[w]?.getD 0#8 &&& 8#8) = (mrk1[w]?.getD 0#8 &&& 8#8))
    (hmin2 : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      mcl2.toNat mcf2 vals mrk2 mclr2 trl lvl rsns ar (activeTmpLits tmp keepLen)) :
    ShrinkClInv h vals mrk mrk0 tmp mclr lvl rsns sstk wsort ar trl
      blvl uip rsn beg end_b keepLen t_uip is_bin open_i slen (i_nat + 1) true
      mrk2 mclr2 sstk1 wsort2 mcl2 mcf2 := by
  have hb := hinv.base
  refine ⟨⟨hmrk2_len.trans hb.mrk_len, hmclr2_len.trans hb.mclr_len, hmcl2_le,
      hb.sstk_len, hwsort2_len.trans hb.wsort_len, hb.slen_le,
      fun w hw => (hab w hw).trans (hb.mrk_above w hw), hmin2,
      fun w hw h2 => hm2 w hw (hb.mono2 w hw h2),
      fun w hw h8w => by rw [hm8 w hw] at h8w; exact hb.bit8_sstk w hw h8w, hb.sstk_lt⟩,
    fun w hw h0 => hm2 w hw (hinv.mono2_prev w hw h0), fun hf => by cases hf⟩

public theorem shrink_cl_step_push {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk mrk0 mrk1 : List (BitVec 8)}
    {tmp mclr mclr1 lvl rsns ws2 sstk sstk1 wsort wsort1 ar trl : List (BitVec 32)}
    (hbds : MinBaseBounds h mrk mclr lvl rsns ws2 wsort ar trl vals)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hsstk_len : h.max_vars.toNat ≤ sstk.length)
    {blvl uip rsn ot : BitVec 32} {beg end_b keepLen t_uip open_i slen i_nat : Nat}
    {mcl1 mcf1 : BitVec 64} {is_bin : Bool}
    (ht_te : t_uip < h.trail_end.toNat)
    (hblk_lt : ∀ j, beg ≤ j → j < end_b → (tmp[j]?.getD 0#32).toNat / 2 < h.cur_vars.toNat)
    (hinv : ShrinkClInv h vals mrk mrk0 tmp mclr lvl rsns sstk wsort ar trl
      blvl uip rsn beg end_b keepLen t_uip is_bin open_i slen i_nat false
      mrk1 mclr1 sstk1 wsort1 mcl1 mcf1)
    (hot_eq : ot.toNat = shrinkRsnLit ar rsn is_bin i_nat)
    (hot_bd : ot.toNat < 2 * h.cur_vars.toNat)
    (hot_src : ∃ m < t_uip, (trl[m]?.getD 0#32).toNat = ot.toNat ^^^ 1)
    (hlov : (lvl[ot.toNat / 2]?.getD 0#32).toNat = blvl.toNat)
    (hsl_lt : slen < h.cur_vars.toNat) :
    let ov := ot >>> 1
    let mrk2 := mrk1.set ov.toNat (mrk1[ov.toNat]?.getD 0#8 ||| 8#8)
    let sstk2 := sstk1.set slen ov
    ShrinkClInv h vals mrk mrk0 tmp mclr lvl rsns sstk wsort ar trl
      blvl uip rsn beg end_b keepLen t_uip is_bin (open_i + 1) (slen + 1) (i_nat + 1) false
      mrk2 mclr1 sstk2 wsort1 mcl1 mcf1 := by
  intro ov mrk2 sstk2
  have hb := hinv.base
  obtain ⟨hblk, hstk, h8, hcnt, hop2, hopl, hcov⟩ := hinv.ok rfl
  obtain ⟨m, hm, hmeq⟩ := hot_src
  have hcv := hbds.cv_le
  have hmrk1_cv : h.cur_vars.toNat ≤ mrk1.length := by
    rw [hb.mrk_len]; exact le_trans hcv hbds.mrk_len
  have hov_lt : ov.toNat < h.cur_vars.toNat := by rw [bv32_shr1_toNat]; omega
  obtain ⟨_, hmono2, hmono8⟩ := shrink_set_bit8_monos hmrk1_cv hov_lt
  obtain ⟨hb2, hblk2, hstk2, h8_2, hcnt2, hop2', hopl', h8ov⟩ := shrink_step_pre_push8
    hbds htr hsstk_len hb hblk_lt hblk hstk h8
    (by rw [show t_uip - 1 + 1 = t_uip by omega, Nat.min_eq_left (le_of_lt ht_te)]; exact hcnt)
    hop2 hopl hsl_lt hot_bd ht_te hm hmeq (by omega) hlov
  rw [show t_uip - 1 + 1 = t_uip by omega, Nat.min_eq_left (le_of_lt ht_te)] at hcnt2
  refine ⟨hb2, fun w hw h0 => hmono2 w hw (hinv.mono2_prev w hw h0),
    fun _ => ⟨hblk2, hstk2, h8_2, hcnt2, hop2', hopl', ?_⟩⟩
  exact shrink_cov_lift htr ht_te hmono2 hmono8 hcov hot_eq
    (Or.inr (Or.inr ⟨m, hm, hmeq, Or.inr (Or.inr h8ov)⟩))

public theorem shrink_clear_step {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk mrk1 : List (BitVec 8)}
    {tmp mclr mclr1 lvl rsns ws2 sstk sstk1 wsort wsort1 ar trl : List (BitVec 32)}
    (hbds : MinBaseBounds h mrk mclr lvl rsns ws2 wsort ar trl vals)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hsstk_len : h.max_vars.toNat ≤ sstk.length)
    {mcl1 mcf1 : BitVec 64} {slen i keepLen : Nat}
    (hb : ShrinkBaseInv h vals mrk mrk1 tmp mclr mclr1 lvl rsns sstk sstk1 wsort wsort1 ar trl
      mcl1 mcf1 slen keepLen) (hi : i < slen)
    (hrem8 : ∀ w < h.cur_vars.toNat, (mrk1[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
      ∃ j, i ≤ j ∧ j < slen ∧ (sstk1[j]?.getD 0#32).toNat = w) :
    let sv := sstk1[i]'(by
      rw [hb.sstk_len]; have := hb.slen_le; have := hbds.cv_le; omega)
    let mrk2 := mrk1.set sv.toNat (mrk1[sv.toNat]?.getD 0#8 &&& 0xF7#8)
    sv.toNat < h.cur_vars.toNat ∧ sv.toNat < mrk1.length ∧
    ShrinkBaseInv h vals mrk mrk2 tmp mclr mclr1 lvl rsns sstk sstk1 wsort wsort1 ar trl
      mcl1 mcf1 slen keepLen ∧
    (∀ w < h.cur_vars.toNat, (mrk1[w]?.getD 0#8 &&& 2#8) ≠ 0#8 →
      (mrk2[w]?.getD 0#8 &&& 2#8) ≠ 0#8) ∧
    (∀ w < h.cur_vars.toNat, (mrk2[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
      ∃ j, i + 1 ≤ j ∧ j < slen ∧ (sstk1[j]?.getD 0#32).toNat = w) := by
  intro sv mrk2
  have hcv := hbds.cv_le; have := hb.slen_le
  have hsv_lt : sv.toNat < h.cur_vars.toNat := by
    have := hb.sstk_lt i hi
    rwa [List.getElem?_eq_getElem (by rw [hb.sstk_len]; omega),
      Option.getD_some] at this
  have hmrk1_cv : h.cur_vars.toNat ≤ mrk1.length := by
    rw [hb.mrk_len]; exact le_trans hcv hbds.mrk_len
  have hsv_arr : sv.toNat < mrk1.length := by omega
  have hm2 : ∀ w < h.cur_vars.toNat, (mrk1[w]?.getD 0#8 &&& 2#8) ≠ 0#8 →
      (mrk2[w]?.getD 0#8 &&& 2#8) ≠ 0#8 := fun w _ h2 => by
    dsimp only [mrk2]; by_cases hwe : w = sv.toNat
    · subst w; rwa [List.getElem?_set_self hsv_arr, Option.getD_some, bv8_and2_pres_clear8]
    · rwa [List.getElem?_set_ne (Ne.symm hwe)]
  have hrem' : ∀ w < h.cur_vars.toNat, (mrk2[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
      ∃ j, i + 1 ≤ j ∧ j < slen ∧ (sstk1[j]?.getD 0#32).toNat = w := fun w hw h8 => by
    dsimp only [mrk2] at h8; by_cases hwe : w = sv.toNat
    · subst w; rw [List.getElem?_set_self hsv_arr, Option.getD_some] at h8
      exact absurd (bv8_and8_clear _) h8
    · rw [List.getElem?_set_ne (Ne.symm hwe)] at h8
      obtain ⟨j, hj1, hj2, hjeq⟩ := hrem8 w hw h8
      refine ⟨j, ?_, hj2, hjeq⟩
      by_cases hji : j = i
      · subst j; exfalso; apply hwe
        rw [← hjeq, List.getElem?_eq_getElem (by rw [hb.sstk_len]; omega),
          Option.getD_some]
      · omega
  have hmin2 := minMarkInv_clear_bit8 htr hmrk1_cv hb.min_inv hsv_lt
  have hb2 : ShrinkBaseInv h vals mrk mrk2 tmp mclr mclr1 lvl rsns sstk sstk1 wsort wsort1 ar trl
      mcl1 mcf1 slen keepLen := by
    refine ⟨by simp [mrk2, hb.mrk_len], hb.mclr_len, hb.mcl_le, hb.sstk_len, hb.wsort_len,
      hb.slen_le, fun w hw => by
        dsimp only [mrk2]; rw [List.getElem?_set_ne (by omega)]; exact hb.mrk_above w hw,
      hmin2, fun w hw h2 => hm2 w hw (hb.mono2 w hw h2), fun w hw h8 => ?_, hb.sstk_lt⟩
    obtain ⟨j, _, hj2, hjeq⟩ := hrem' w hw h8; exact ⟨j, hj2, hjeq⟩
  exact ⟨hsv_lt, hsv_arr, hb2, hm2, hrem'⟩

public theorem shrink_succ_tmp_step {tmp1 : List (BitVec 32)} {beg k len tlen : Nat}
    (hlen : tmp1.length = tlen) (hk_lt : k < len) (hkl : len ≤ tlen)
    (hff : ∀ j, beg ≤ j → j < k → tmp1[j]? = some 0xFFFFFFFF#32) :
    let tmp2 := tmp1.set k 0xFFFFFFFF#32
    k < tmp1.length ∧ tmp2.length = tlen ∧
    (∀ j, beg ≤ j → j < k + 1 → tmp2[j]? = some 0xFFFFFFFF#32) := by
  intro tmp2
  have hk_arr : k < tmp1.length := by rw [hlen]; omega
  refine ⟨hk_arr, by simp [tmp2, hlen], fun j hj1 hj2 => ?_⟩
  by_cases hjk : j = k
  · subst j; exact List.getElem?_set_self hk_arr
  · dsimp only [tmp2]; rw [List.getElem?_set_ne (Ne.symm hjk)]; exact hff j hj1 (by omega)

public theorem shrink_succ_mark_step {h : FullHdr}
    {mrk1 mrk_i : List (BitVec 8)}
    {mclr mclr_i sstk1 : List (BitVec 32)}
    {mcl_i mcf_i ticks1 : BitVec 64} {slen i : Nat}
    (hcv32 : h.cur_vars.toNat < 2 ^ 32)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hmrk_cv : h.cur_vars.toNat ≤ mrk1.length)
    (hmclr_cv : h.cur_vars.toNat ≤ mclr.length)
    (hsstk : h.cur_vars.toNat ≤ sstk1.length) (hslen : slen ≤ h.cur_vars.toNat)
    (hsstk_lt : ∀ j < slen, (sstk1[j]?.getD 0#32).toNat < h.cur_vars.toNat)
    (hsstk_8 : ShrinkStk8 mrk1 sstk1 slen) (hi : i < slen)
    (hmrki : mrk_i.length = mrk1.length) (hmclri : mclr_i.length = mclr.length)
    (hmcli : mcl_i.toNat ≤ h.max_vars.toNat)
    (hdom_i : ∀ w < h.cur_vars.toNat, (mrk_i[w]?.getD 0#8 &&& 0xF1#8) = 0#8)
    (hcov_i : mcf_i = 0#64 → ∀ w < h.cur_vars.toNat, (mrk_i[w]?.getD 0#8 &&& 6#8) ≠ 0#8 →
      ∃ k < mcl_i.toNat, (mclr_i[k]?.getD 0#32).toNat = w)
    (hm_above : ∀ w, h.cur_vars.toNat ≤ w → mrk_i[w]? = mrk1[w]?)
    (hm2_i : ∀ w < h.cur_vars.toNat,
      (mrk1[w]?.getD 0#8 &&& 2#8) ≠ 0#8 → (mrk_i[w]?.getD 0#8 &&& 2#8) ≠ 0#8)
    (hdone_2 : ∀ k < i, (mrk_i[(sstk1[k]?.getD 0#32).toNat]?.getD 0#8 &&& 2#8) ≠ 0#8)
    (hrem8 : ∀ w < h.cur_vars.toNat, (mrk_i[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
      ∃ j, i ≤ j ∧ j < slen ∧ (sstk1[j]?.getD 0#32).toNat = w)
    (hnew2_i : ∀ w < h.cur_vars.toNat, (mrk_i[w]?.getD 0#8 &&& 2#8) ≠ 0#8 →
      (mrk1[w]?.getD 0#8 &&& 2#8) ≠ 0#8 ∨ (mrk1[w]?.getD 0#8 &&& 8#8) ≠ 0#8)
    (h8_orig : ∀ w < h.cur_vars.toNat, (mrk_i[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
      (mrk1[w]?.getD 0#8 &&& 8#8) ≠ 0#8) :
    let sv := sstk1[i]'(by omega)
    let mrk_mid := mrk_i.set sv.toNat (mrk_i[sv.toNat]?.getD 0#8 &&& 0xF7#8)
    let h_mid := minDfsHdrUpd h mcl_i mcf_i ticks1
    let h_fin := minMarkHdr h_mid mrk_mid sv.toNat 2#8
    let mrk_fin := minMarkMrk h_mid mrk_mid sv.toNat 2#8
    let mclr_fin := minMarkMclr h_mid mrk_mid mclr_i sv.toNat 2#8
    sv.toNat < h.cur_vars.toNat ∧ sv.toNat < mrk_i.length ∧
    (mrk_mid[sv.toNat]?.getD 0#8 &&& 8#8) = 0#8 ∧
    (∀ w < h.cur_vars.toNat, (mrk_mid[w]?.getD 0#8 &&& 0xF1#8) = 0#8) ∧
    (mcf_i = 0#64 → ∀ w < h.cur_vars.toNat, (mrk_mid[w]?.getD 0#8 &&& 6#8) ≠ 0#8 →
      ∃ k < mcl_i.toNat, (mclr_i[k]?.getD 0#32).toNat = w) ∧
    (mrk_fin.length = mrk1.length ∧ mclr_fin.length = mclr.length ∧
      h_fin.min_clr_len.toNat ≤ h.max_vars.toNat ∧
      (∀ w < h.cur_vars.toNat, (mrk_fin[w]?.getD 0#8 &&& 0xF1#8) = 0#8) ∧
      (h_fin.min_clr_full = 0#64 → ∀ w < h.cur_vars.toNat, (mrk_fin[w]?.getD 0#8 &&& 6#8) ≠ 0#8 →
        ∃ k < h_fin.min_clr_len.toNat, (mclr_fin[k]?.getD 0#32).toNat = w) ∧
      (∀ w, h.cur_vars.toNat ≤ w → mrk_fin[w]? = mrk1[w]?) ∧
      (∀ w < h.cur_vars.toNat,
        (mrk1[w]?.getD 0#8 &&& 2#8) ≠ 0#8 → (mrk_fin[w]?.getD 0#8 &&& 2#8) ≠ 0#8) ∧
      (∀ k < i + 1, (mrk_fin[(sstk1[k]?.getD 0#32).toNat]?.getD 0#8 &&& 2#8) ≠ 0#8) ∧
      (∀ w < h.cur_vars.toNat, (mrk_fin[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
        ∃ j, i + 1 ≤ j ∧ j < slen ∧ (sstk1[j]?.getD 0#32).toNat = w) ∧
      (∀ w < h.cur_vars.toNat, (mrk_fin[w]?.getD 0#8 &&& 2#8) ≠ 0#8 →
        (mrk1[w]?.getD 0#8 &&& 2#8) ≠ 0#8 ∨ (mrk1[w]?.getD 0#8 &&& 8#8) ≠ 0#8) ∧
      (∀ w < h.cur_vars.toNat, (mrk_fin[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
        (mrk1[w]?.getD 0#8 &&& 8#8) ≠ 0#8)) := by
  intro sv mrk_mid h_mid h_fin mrk_fin mclr_fin
  have hsi : (sstk1[i]?.getD 0#32) = sv := by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hsv_lt : sv.toNat < h.cur_vars.toNat := by have := hsstk_lt i hi; rwa [hsi] at this
  have hsv_arr : sv.toNat < mrk_i.length := by omega
  have hsv_8 : (mrk1[sv.toNat]?.getD 0#8 &&& 8#8) ≠ 0#8 := by
    have := hsstk_8 i hi; rwa [hsi] at this
  have hm_mid_8 : (mrk_mid[sv.toNat]?.getD 0#8 &&& 8#8) = 0#8 := by
    dsimp only [mrk_mid]; rw [List.getElem?_set_self hsv_arr, Option.getD_some]
    exact bv8_and8_clear _
  have hdom_mid : ∀ w < h.cur_vars.toNat, (mrk_mid[w]?.getD 0#8 &&& 0xF1#8) = 0#8 := fun w hw => by
    dsimp only [mrk_mid]; by_cases hwe : w = sv.toNat
    · subst w; rw [List.getElem?_set_self hsv_arr, Option.getD_some]
      exact bv8_and_dom_clear8 (hdom_i _ hw)
    · rw [List.getElem?_set_ne (Ne.symm hwe)]; exact hdom_i w hw
  have hcov_mid : mcf_i = 0#64 → ∀ w < h.cur_vars.toNat, (mrk_mid[w]?.getD 0#8 &&& 6#8) ≠ 0#8 →
      ∃ k < mcl_i.toNat, (mclr_i[k]?.getD 0#32).toNat = w := fun hmcf w hw hnz => by
    refine hcov_i hmcf w hw ?_
    dsimp only [mrk_mid] at hnz; by_cases hwe : w = sv.toNat
    · subst w; rwa [List.getElem?_set_self hsv_arr, Option.getD_some, bv8_and6_pres_clear8] at hnz
    · rwa [List.getElem?_set_ne (Ne.symm hwe)] at hnz
  have hm2_mid : ∀ w < h.cur_vars.toNat, (mrk_i[w]?.getD 0#8 &&& 2#8) ≠ 0#8 →
      (mrk_mid[w]?.getD 0#8 &&& 2#8) ≠ 0#8 := fun w _ h2 => by
    dsimp only [mrk_mid]; by_cases hwe : w = sv.toNat
    · subst w; rwa [List.getElem?_set_self hsv_arr, Option.getD_some, bv8_and2_pres_clear8]
    · rwa [List.getElem?_set_ne (Ne.symm hwe)]
  have hmrk_mid_len : mrk_mid.length = mrk1.length := by simp [mrk_mid, hmrki]
  have h_mid_cv : h_mid.cur_vars = h.cur_vars := rfl
  have h_mid_mv : h_mid.max_vars = h.max_vars := rfl
  have h_mid_mcl : h_mid.min_clr_len = mcl_i := rfl
  have h_mid_mcf : h_mid.min_clr_full = mcf_i := rfl
  have hlen_mrk_fin : mrk_fin.length = mrk1.length :=
    (minMarkMrk_length h_mid mrk_mid sv.toNat 2#8).trans hmrk_mid_len
  have hlen_mclr_fin : mclr_fin.length = mclr.length :=
    (minMarkMclr_length h_mid mrk_mid mclr_i sv.toNat 2#8).trans hmclri
  have hmcl_fin_le : h_fin.min_clr_len.toNat ≤ h.max_vars.toNat := by
    change h_fin.min_clr_len.toNat ≤ h_mid.max_vars.toNat
    exact minMarkHdr_min_clr_len_le (h := h_mid) hmcli hcv mrk_mid sv.toNat 2#8
  have hab_fin : ∀ w, h.cur_vars.toNat ≤ w → mrk_fin[w]? = mrk_mid[w]? :=
    minMarkStep_mrk_above (h := h_mid) hsv_lt 2#8
  obtain ⟨hbit8_fin, hm2_fin⟩ := minMarkStep_bit8_mono2 (h := h_mid)
    (by rw [hmrk_mid_len]; exact hmrk_cv) hsv_lt (Or.inl rfl) hm_mid_8
  have hdom_fin : ∀ w < h.cur_vars.toNat, (mrk_fin[w]?.getD 0#8 &&& 0xF1#8) = 0#8 :=
    minMarkMrk_dom_step (h := h_mid) (by rw [hmrk_mid_len]; exact hmrk_cv)
      hdom_mid hsv_lt (Or.inl rfl)
  have hcov_fin : h_fin.min_clr_full = 0#64 →
      ∀ w < h.cur_vars.toNat, (mrk_fin[w]?.getD 0#8 &&& 6#8) ≠ 0#8 →
        ∃ k < h_fin.min_clr_len.toNat, (mclr_fin[k]?.getD 0#32).toNat = w :=
    minMarkStep_clr_cov (h := h_mid) hcv32 (by rw [hmclri]; exact hmclr_cv) hdom_mid hcov_mid
      hsv_lt hm_mid_8 2#8
  have hstep_sv2 : (mrk_fin[sv.toNat]?.getD 0#8 &&& 2#8) ≠ 0#8 :=
    minMarkMrk_self_bit2 (h := h_mid) hsv_lt (by rw [hmrk_mid_len]; omega)
  have hrem_fin : ∀ w < h.cur_vars.toNat, (mrk_fin[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
      ∃ j, i + 1 ≤ j ∧ j < slen ∧ (sstk1[j]?.getD 0#32).toNat = w := fun w hw h8w => by
    rw [hbit8_fin w hw] at h8w; dsimp only [mrk_mid] at h8w
    by_cases hwe : w = sv.toNat
    · subst w; rw [List.getElem?_set_self hsv_arr, Option.getD_some] at h8w
      exact absurd (bv8_and8_clear _) h8w
    · rw [List.getElem?_set_ne (Ne.symm hwe)] at h8w
      obtain ⟨j, hj1, hj2, hjeq⟩ := hrem8 w hw h8w
      refine ⟨j, ?_, hj2, hjeq⟩
      by_cases hji : j = i
      · subst j; exfalso; apply hwe; rw [← hjeq, hsi]
      · omega
  refine ⟨hsv_lt, hsv_arr, hm_mid_8, hdom_mid, hcov_mid,
    hlen_mrk_fin, hlen_mclr_fin, hmcl_fin_le, hdom_fin, hcov_fin,
    fun w hw => (hab_fin w hw).trans (by
      dsimp only [mrk_mid]; rw [List.getElem?_set_ne (by omega)]; exact hm_above w hw),
    fun w hw h2 => hm2_fin w hw (hm2_mid w hw (hm2_i w hw h2)),
    fun k hk => by
      by_cases hki : k = i
      · subst k; rwa [hsi]
      · have hk' : k < i := by omega
        have hlt_k := hsstk_lt k (by omega)
        exact hm2_fin _ hlt_k (hm2_mid _ hlt_k (hdone_2 k hk')),
    hrem_fin, fun w hw h2 => ?_, fun w hw h8w => ?_⟩
  · by_cases hwe : w = sv.toNat
    · subst w; exact Or.inr hsv_8
    · have h2_mid : (mrk_mid[w]?.getD 0#8 &&& 2#8) ≠ 0#8 := by
        dsimp only [mrk_fin, minMarkMrk] at h2; split at h2
        · exact h2
        · rwa [List.getElem?_set_ne (Ne.symm hwe)] at h2
      dsimp only [mrk_mid] at h2_mid; rw [List.getElem?_set_ne (Ne.symm hwe)] at h2_mid
      exact hnew2_i w hw h2_mid
  · rw [hbit8_fin w hw] at h8w; dsimp only [mrk_mid] at h8w
    by_cases hwe : w = sv.toNat
    · subst w; rw [List.getElem?_set_self hsv_arr, Option.getD_some] at h8w
      exact absurd (bv8_and8_clear _) h8w
    · rw [List.getElem?_set_ne (Ne.symm hwe)] at h8w; exact h8_orig w hw h8w

public theorem shrink_tmp_nodup {tmp lvl tmp' : List (BitVec 32)}
    {beg end_b keepLen : Nat} {blvl uip : BitVec 32}
    (htmp_le : keepLen ≤ tmp.length) (htmp'_le : keepLen ≤ tmp'.length)
    (huip_lvl : (lvl[uip.toNat / 2]?.getD 0#32).toNat = blvl.toNat)
    (htmp_out : ∀ k < keepLen, (k < beg ∨ end_b ≤ k) → tmp'[k]? = tmp[k]?)
    (htmp_beg : tmp'[beg]? = some (uip ^^^ 1#32))
    (htmp_rest : ∀ k, beg < k → k < end_b → tmp'[k]? = some 0xFFFFFFFF#32)
    (hnd0 : ((activeTmpLits tmp keepLen).map (· / 2)).Nodup)
    (hout_lvl : ∀ k < keepLen, (k < beg ∨ end_b ≤ k) →
      tmp[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      (lvl[(tmp[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≠ blvl.toNat) :
    ((activeTmpLits tmp' keepLen).map (· / 2)).Nodup := by
  dsimp only [activeTmpLits] at hnd0 ⊢
  rw [List.map_map] at hnd0 ⊢
  have hcomp : ((fun x : Nat => x / 2) ∘ BitVec.toNat) = fun x : BitVec 32 => x.toNat / 2 := rfl
  rw [hcomp] at hnd0 ⊢
  rw [nodup_filter_map_div2_iff htmp'_le]
  intro i j hij hj hni hnj heq
  have hnone_mid : ∀ k, beg < k → k < end_b → tmp'[k]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 :=
    fun k h1 h2 => by rw [htmp_rest k h1 h2, Option.getD_some]
  by_cases hi_in : beg ≤ i ∧ i < end_b
  · have hib : i = beg := by
      by_cases he : i = beg; · exact he
      exfalso; exact hni (hnone_mid i (by omega) hi_in.2)
    subst i
    have hj_out : j < beg ∨ end_b ≤ j := by
      by_cases hjb : j < end_b
      · exfalso; exact hnj (hnone_mid j hij hjb)
      · exact Or.inr (by omega)
    have hlv_i : (lvl[(tmp'[beg]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = blvl.toNat := by
      rw [htmp_beg, Option.getD_some, (bv32_xor1_toNat_lt (by omega : uip.toNat < 2 * 2^31)).1,
        xor1_div2, huip_lvl]
    have hnj_orig : tmp[j]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
      rwa [← htmp_out j hj hj_out]
    have hlv_j := hout_lvl j hj hj_out hnj_orig
    have hteq : tmp'[j]? = tmp[j]? := htmp_out j hj hj_out
    have hgj : (tmp'[j]?.getD 0#32).toNat / 2 = (tmp[j]?.getD 0#32).toNat / 2 := by rw [hteq]
    rw [← heq] at hgj; rw [← hgj] at hlv_j; exact hlv_j hlv_i
  · have hi_out : i < beg ∨ end_b ≤ i := by omega
    by_cases hj_in : beg ≤ j ∧ j < end_b
    · have hjb : j = beg := by
        by_cases he : j = beg; · exact he
        exfalso; exact hnj (hnone_mid j (by omega) hj_in.2)
      subst j
      have hlv_j : (lvl[(tmp'[beg]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = blvl.toNat := by
        rw [htmp_beg, Option.getD_some, (bv32_xor1_toNat_lt (by omega : uip.toNat < 2 * 2^31)).1,
          xor1_div2, huip_lvl]
      have hni_orig : tmp[i]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
        rwa [← htmp_out i (by omega) hi_out]
      have hlv_i := hout_lvl i (by omega) hi_out hni_orig
      have htei : tmp'[i]? = tmp[i]? := htmp_out i (by omega) hi_out
      have hgi : (tmp'[i]?.getD 0#32).toNat / 2 = (tmp[i]?.getD 0#32).toNat / 2 := by rw [htei]
      rw [heq] at hgi; rw [← hgi] at hlv_i; exact hlv_i hlv_j
    · have hj_out : j < beg ∨ end_b ≤ j := by omega
      have hall := (nodup_filter_map_div2_iff htmp_le).mp hnd0 i j hij hj
      rw [htmp_out i (by omega) hi_out] at hni heq
      rw [htmp_out j hj hj_out] at hnj heq
      exact hall hni hnj heq

end LeanQbe.T.Examples.Kissat.Proofs.Minimize
