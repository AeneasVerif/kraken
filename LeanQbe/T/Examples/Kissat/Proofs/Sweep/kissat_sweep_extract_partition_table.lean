/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_extract_partition_table
public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.PartHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array

/-!
# Soundness of `kissat_sweep_extract_partition_table` (`Proofs.Sweep`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep

private abbrev extractPhtHeap (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (mclr sstk scr : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ (array (t := i32) h.min_clr mclr ⋆ (array (t := i32) h.shrink_stk sstk ⋆
    (array (t := i32) h.work_stk1 vs.work_stk1 ⋆ (array (t := i64) h.sim_sig vs.sim_sig ⋆
      (array (t := i32) h.scratch_buf scr ⋆ R)))))

private theorem extractPhtHeap_eq (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (mclr sstk scr : List (BitVec 32)) (R : Mem 64 → Prop) :
    extractPhtHeap h hp vs mclr sstk scr R =
      (Eq (h.At hp) ⋆ ArrSet h sweepExtractPhtArrs
        { vs with scratch_buf := scr, shrink_stk := sstk, min_clr := mclr } ⋆ R) := by
  simp only [extractPhtHeap, sweepExtractPhtArrs, ArrSet, ArrSet.sepL, arrAtom,
    array64_eq_array, sep_assoc, sep_emp, List.map]

private def ExtractOuterInv (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (nv : BitVec 32) (L : KittenLayout) (R : Mem 64 → Prop)
    (ncls b : BitVec 32) (scr sstk mclr : List (BitVec 32)) (ml : Mem 64) : Prop :=
  b.toNat ≤ swpPhtSz ∧ ncls.toNat ≤ h.max_vars.toNat ∧
  scr.length = h.scratch_cap.toNat ∧ sstk.length = h.max_vars.toNat ∧
  mclr.length = h.max_vars.toNat ∧
  (∀ idx < h.scratch_cap.toNat, idx < swpPhtHead ∨ L.phtMerged ≤ idx →
    scr[idx]? = vs.scratch_buf[idx]?) ∧
  SweepPhtOk nv.toNat scr ∧
  (∀ ci < ncls.toNat, (sstk[ci]?.getD 0xFFFFFFFF#32).toNat < nv.toNat) ∧
  extractPhtHeap h hp vs mclr sstk scr R ml

private def ExtractBucketInv (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (nv : BitVec 32) (L : KittenLayout) (R : Mem 64 → Prop)
    (ncls guard : BitVec 32) (scr sstk mclr : List (BitVec 32)) (ml : Mem 64) : Prop :=
  guard.toNat ≤ nv.toNat ∧ ncls.toNat ≤ h.max_vars.toNat ∧
  scr.length = h.scratch_cap.toNat ∧ sstk.length = h.max_vars.toNat ∧
  mclr.length = h.max_vars.toNat ∧
  (∀ idx < h.scratch_cap.toNat, idx < swpPhtHead ∨ L.phtMerged ≤ idx →
    scr[idx]? = vs.scratch_buf[idx]?) ∧
  SweepPhtOk nv.toNat scr ∧
  (∀ ci < ncls.toNat, (sstk[ci]?.getD 0xFFFFFFFF#32).toNat < nv.toNat) ∧
  extractPhtHeap h hp vs mclr sstk scr R ml

private def ExtractInnerInv (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (nv : BitVec 32) (L : KittenLayout) (R : Mem 64 → Prop) (sstk : List (BitVec 32))
    (inner_g y keep_tail cls_tail csz : BitVec 32)
    (scr mclr : List (BitVec 32)) (ml : Mem 64) : Prop :=
  (y = 0xFFFFFFFF#32 ∨ y.toNat < cls_tail.toNat) ∧
  cls_tail.toNat < nv.toNat ∧
  (keep_tail = 0xFFFFFFFF#32 ∨
    (keep_tail.toNat < nv.toNat ∧ (y = 0xFFFFFFFF#32 ∨ y.toNat < keep_tail.toNat))) ∧
  1 ≤ csz.toNat ∧ csz.toNat + inner_g.toNat ≤ nv.toNat + 1 ∧
  scr.length = h.scratch_cap.toNat ∧ mclr.length = h.max_vars.toNat ∧
  (∀ idx < h.scratch_cap.toNat, idx < swpPhtHead ∨ L.phtMerged ≤ idx →
    scr[idx]? = vs.scratch_buf[idx]?) ∧
  SweepPhtOk nv.toNat scr ∧
  extractPhtHeap h hp vs mclr sstk scr R ml

private theorem ext_frame_head {cap : Nat} {L : KittenLayout} {b : Nat} {v : BitVec 32}
    {scr scr0 : List (BitVec 32)} (hb : b < swpPhtSz)
    (hfr : ∀ idx < cap, idx < swpPhtHead ∨ L.phtMerged ≤ idx → scr[idx]? = scr0[idx]?)
    (_h512 : 512 ≤ L.maxV) :
    ∀ idx < cap, idx < swpPhtHead ∨ L.phtMerged ≤ idx →
      (scr.set (swpPhtHead + b) v)[idx]? = scr0[idx]? := by
  intro idx hidx hcond
  rw [List.getElem?_set_ne]
  · exact hfr idx hidx hcond
  · unfold swpPhtHead at hcond ⊢
    unfold swpPhtSz at hb
    unfold KittenLayout.phtMerged at hcond
    omega

private theorem ext_frame_next {cap nv : Nat} {L : KittenLayout} {i : Nat} {v : BitVec 32}
    {scr scr0 : List (BitVec 32)} (hi : i < nv) (hnv : nv ≤ L.maxV)
    (hfr : ∀ idx < cap, idx < swpPhtHead ∨ L.phtMerged ≤ idx → scr[idx]? = scr0[idx]?) :
    ∀ idx < cap, idx < swpPhtHead ∨ L.phtMerged ≤ idx →
      (scr.set (swpPhtNext + i) v)[idx]? = scr0[idx]? := by
  intro idx hidx hcond
  rw [List.getElem?_set_ne]
  · exact hfr idx hidx hcond
  · unfold swpPhtHead at hcond
    unfold swpPhtNext
    unfold KittenLayout.phtMerged at hcond
    omega

private theorem ext_bv32_sub1_toNat {x : BitVec 32} (hx : 0 < x.toNat) :
    (x - 1#32).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_sub, show (1#32).toNat = 1 by decide]
  have hlt : x.toNat < 2 ^ 32 := x.isLt
  omega

private theorem ext_clear_head_ok {cap nv : Nat} {L : KittenLayout} {b h0 : BitVec 32}
    {scr scr0 scr_c : List (BitVec 32)}
    (hb : b.toNat < swpPhtSz) (hh0 : h0.toNat < nv) (hge_scr : kittenMinScr ≤ cap)
    (h512 : 512 ≤ L.maxV) (_hbd : swpPhtNext + nv ≤ cap) (hscrL : scr.length = cap)
    (hfr : ∀ idx < cap, idx < swpPhtHead ∨ L.phtMerged ≤ idx → scr[idx]? = scr0[idx]?)
    (hpht : SweepPhtOk nv scr)
    (hscr_c : scr_c = scr.set (256#32 + b).toNat 0xFFFFFFFF#32)
    (hy0_bd : h0.toNat + 1280 < scr_c.length) :
    let y0 := scr_c[h0.toNat + 1280]'hy0_bd
    scr_c.length = cap ∧
    (∀ idx < cap, idx < swpPhtHead ∨ L.phtMerged ≤ idx → scr_c[idx]? = scr0[idx]?) ∧
    SweepPhtOk nv scr_c ∧ (y0 = 0xFFFFFFFF#32 ∨ y0.toNat < h0.toNat) := by
  have hidx_b : (256#32 + b).toNat = swpPhtHead + b.toNat := by
    unfold swpPhtHead
    rw [BitVec.toNat_add, show (256#32).toNat = 256 by decide,
      Nat.mod_eq_of_lt (by unfold swpPhtSz at hb; omega)]
  have hscr_c' : scr_c = scr.set (swpPhtHead + b.toNat) 0xFFFFFFFF#32 := by rw [hscr_c, hidx_b]
  have hpht_c : SweepPhtOk nv scr_c := by
    rw [hscr_c']
    exact swp_pht_clear_head hb hscrL
      (by unfold swpPhtHead swpPhtSz; unfold kittenMinScr at hge_scr; omega) hpht
  have hfr_c : ∀ idx < cap, idx < swpPhtHead ∨ L.phtMerged ≤ idx → scr_c[idx]? = scr0[idx]? := by
    rw [hscr_c']; exact ext_frame_head hb hfr h512
  refine ⟨by rw [hscr_c', List.length_set, hscrL], hfr_c, hpht_c, ?_⟩
  have hadd : h0.toNat + 1280 = swpPhtNext + h0.toNat := by unfold swpPhtNext; omega
  have hget : scr_c[h0.toNat + 1280]'hy0_bd = scr_c[swpPhtNext + h0.toNat]?.getD 0xFFFFFFFF#32 := by
    simp only [hadd]
    rw [List.getElem?_eq_getElem (by rw [← hadd]; exact hy0_bd), Option.getD_some]
  rw [hget]; exact swp_pht_next_step hpht_c hh0

private theorem ext_inner_step_prep {nv : BitVec 32} {y keep_t cls_t ing : BitVec 32}
    {scr : List (BitVec 32)} (hy_lt : y.toNat < nv.toNat) (hnv_le8k : nv.toNat ≤ 8192)
    (hy_cls : y = 0xFFFFFFFF#32 ∨ y.toNat < cls_t.toNat)
    (hkeep : keep_t = 0xFFFFFFFF#32 ∨
      (keep_t.toNat < nv.toNat ∧ (y = 0xFFFFFFFF#32 ∨ y.toNat < keep_t.toNat)))
    (hing : 0 < ing.toNat) (hpht : SweepPhtOk nv.toNat scr) (hy_bd : y.toNat + 1280 < scr.length) :
    let ny := scr[y.toNat + 1280]'hy_bd
    y.toNat < cls_t.toNat ∧
    (keep_t = 0xFFFFFFFF#32 ∨ (keep_t.toNat < nv.toNat ∧ y.toNat < keep_t.toNat)) ∧
    (ny = 0xFFFFFFFF#32 ∨ ny.toNat < y.toNat) ∧
    (ing - 1#32).toNat = ing.toNat - 1 := by
  refine ⟨?_, ?_, ?_, ext_bv32_sub1_toNat hing⟩
  · rcases hy_cls with rfl | h
    · exact absurd rfl (swp_ne_ff_of_lt hnv_le8k hy_lt)
    · exact h
  · rcases hkeep with rfl | ⟨hk1, hk2⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨hk1, ?_⟩
      rcases hk2 with rfl | h2
      · exact absurd rfl (swp_ne_ff_of_lt hnv_le8k hy_lt)
      · exact h2
  · have hadd : y.toNat + 1280 = swpPhtNext + y.toNat := by unfold swpPhtNext; omega
    have hget : scr[y.toNat + 1280]'hy_bd = scr[swpPhtNext + y.toNat]?.getD 0xFFFFFFFF#32 := by
      simp only [hadd]
      rw [List.getElem?_eq_getElem (by rw [← hadd]; exact hy_bd), Option.getD_some]
    rw [hget]; exact swp_pht_next_step hpht hy_lt

private theorem ext_match_ok {cap nv maxV : Nat} {L : KittenLayout}
    {y ny keep_t cls_t csz ing pv : BitVec 32} {scr scr0 mclr scr' mclr' : List (BitVec 32)}
    (hy : y.toNat < nv) (hcls : cls_t.toNat < nv) (hy_cls : y.toNat < cls_t.toNat)
    (hkeep : keep_t = 0xFFFFFFFF#32 ∨ (keep_t.toNat < nv ∧ y.toNat < keep_t.toNat))
    (hny : ny = 0xFFFFFFFF#32 ∨ ny.toNat < y.toNat)
    (hcsz1 : 1 ≤ csz.toNat) (hcsz_bd : csz.toNat + ing.toNat ≤ nv + 1)
    (hing : 0 < ing.toNat) (hnv_lv : nv ≤ L.maxV) (hle8k : L.maxV ≤ 8192)
    (hscrL : scr.length = cap) (hmclrL : mclr.length = maxV) (hbd_next : swpPhtNext + nv ≤ cap)
    (hfr : ∀ idx < cap, idx < swpPhtHead ∨ L.phtMerged ≤ idx → scr[idx]? = scr0[idx]?)
    (hpht : SweepPhtOk nv scr)
    (hscr' : scr' = scr.set (cls_t.toNat + 1280) y) (hmclr' : mclr' = mclr.set y.toNat pv) :
    (ny = 0xFFFFFFFF#32 ∨ ny.toNat < y.toNat) ∧ y.toNat < nv ∧
    (keep_t = 0xFFFFFFFF#32 ∨
      (keep_t.toNat < nv ∧ (ny = 0xFFFFFFFF#32 ∨ ny.toNat < keep_t.toNat))) ∧
    1 ≤ (csz + 1#32).toNat ∧ (csz + 1#32).toNat + (ing - 1#32).toNat ≤ nv + 1 ∧
    scr'.length = cap ∧ mclr'.length = maxV ∧
    (∀ idx < cap, idx < swpPhtHead ∨ L.phtMerged ≤ idx → scr'[idx]? = scr0[idx]?) ∧
    SweepPhtOk nv scr' := by
  subst hscr' hmclr'
  have hcsz1' : (csz + 1#32).toNat = csz.toNat + 1 := swp_bv32_add1_toNat (by omega)
  have hing' : (ing - 1#32).toNat = ing.toNat - 1 := ext_bv32_sub1_toNat hing
  have heq : scr.set (cls_t.toNat + 1280) y = scr.set (swpPhtNext + cls_t.toNat) y := by
    congr 1; unfold swpPhtNext; omega
  rw [heq]
  refine ⟨hny, hy, ?_, by omega, by omega, by simp [hscrL], by simp [hmclrL],
    ext_frame_next hcls hnv_lv hfr, swp_pht_set_next hcls (Or.inr hy_cls) hscrL hbd_next hpht⟩
  rcases hkeep with rfl | ⟨hk_nv, _⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨hk_nv, ?_⟩
    rcases hny with rfl | hny_y
    · exact Or.inl rfl
    · exact Or.inr (by omega)

private theorem ext_keep_ok {nv : Nat} {ny y cls_t : BitVec 32}
    (hy : y.toNat < nv) (hcls_y : y.toNat < cls_t.toNat)
    (hny : ny = 0xFFFFFFFF#32 ∨ ny.toNat < y.toNat) :
    (ny = 0xFFFFFFFF#32 ∨ ny.toNat < cls_t.toNat) ∧
    (y = 0xFFFFFFFF#32 ∨ (y.toNat < nv ∧ (ny = 0xFFFFFFFF#32 ∨ ny.toNat < y.toNat))) := by
  refine ⟨?_, Or.inr ⟨hy, hny⟩⟩
  rcases hny with rfl | hny_y
  · exact Or.inl rfl
  · exact Or.inr (by omega)

private theorem ext_relink_head_ok {cap nv : Nat} {L : KittenLayout} {b y : BitVec 32}
    {scr scr0 scr' : List (BitVec 32)} (hb : b.toNat < swpPhtSz) (hy : y.toNat < nv)
    (hge_scr : kittenMinScr ≤ cap) (h512 : 512 ≤ L.maxV) (hscrL : scr.length = cap)
    (hfr : ∀ idx < cap, idx < swpPhtHead ∨ L.phtMerged ≤ idx → scr[idx]? = scr0[idx]?)
    (hpht : SweepPhtOk nv scr) (hscr' : scr' = scr.set (256#32 + b).toNat y) :
    scr'.length = cap ∧
    (∀ idx < cap, idx < swpPhtHead ∨ L.phtMerged ≤ idx → scr'[idx]? = scr0[idx]?) ∧
    SweepPhtOk nv scr' := by
  have hidx_b : (256#32 + b).toNat = swpPhtHead + b.toNat := by
    unfold swpPhtHead
    rw [BitVec.toNat_add, show (256#32).toNat = 256 by decide,
      Nat.mod_eq_of_lt (by unfold swpPhtSz at hb; omega)]
  have hscr'2 : scr' = scr.set (swpPhtHead + b.toNat) y := by rw [hscr', hidx_b]
  rw [hscr'2]
  exact ⟨by simp [hscrL], ext_frame_head hb hfr h512, swp_pht_set_head hb hy hscrL
    (by unfold swpPhtHead swpPhtSz; unfold kittenMinScr at hge_scr; omega) hpht⟩

private theorem ext_relink_keep_ok {cap nv : Nat} {L : KittenLayout} {y keep_t : BitVec 32}
    {scr scr0 scr' : List (BitVec 32)} (hkt_ne : keep_t ≠ 0xFFFFFFFF#32)
    (hkeep : keep_t = 0xFFFFFFFF#32 ∨ (keep_t.toNat < nv ∧ y.toNat < keep_t.toNat))
    (hnv_lv : nv ≤ L.maxV) (hscrL : scr.length = cap) (hbd : swpPhtNext + nv ≤ cap)
    (hfr : ∀ idx < cap, idx < swpPhtHead ∨ L.phtMerged ≤ idx → scr[idx]? = scr0[idx]?)
    (hpht : SweepPhtOk nv scr) (hscr' : scr' = scr.set (keep_t.toNat + 1280) y) :
    scr'.length = cap ∧
    (∀ idx < cap, idx < swpPhtHead ∨ L.phtMerged ≤ idx → scr'[idx]? = scr0[idx]?) ∧
    SweepPhtOk nv scr' := by
  rcases hkeep with rfl | ⟨hk_nv, hy_k⟩
  · exact absurd rfl hkt_ne
  · have hscr'2 : scr' = scr.set (swpPhtNext + keep_t.toNat) y := by
      rw [hscr']; congr 1; unfold swpPhtNext; omega
    rw [hscr'2]
    exact ⟨by simp [hscrL], ext_frame_next hk_nv hnv_lv hfr,
      swp_pht_set_next hk_nv (Or.inr hy_k) hscrL hbd hpht⟩

private theorem ext_post_keep_ok {cap nv : Nat} {L : KittenLayout} {idx : BitVec 32}
    {scr scr0 scr' : List (BitVec 32)} (hi : idx.toNat < nv) (hnv_lv : nv ≤ L.maxV)
    (hscrL : scr.length = cap) (hbd : swpPhtNext + nv ≤ cap)
    (hfr : ∀ j < cap, j < swpPhtHead ∨ L.phtMerged ≤ j → scr[j]? = scr0[j]?)
    (hpht : SweepPhtOk nv scr) (hscr' : scr' = scr.set (idx.toNat + 1280) 0xFFFFFFFF#32) :
    scr'.length = cap ∧
    (∀ j < cap, j < swpPhtHead ∨ L.phtMerged ≤ j → scr'[j]? = scr0[j]?) ∧
    SweepPhtOk nv scr' := by
  have heq : scr.set (idx.toNat + 1280) 0xFFFFFFFF#32 = scr.set (swpPhtNext + idx.toNat)
      0xFFFFFFFF#32 := by congr 1; unfold swpPhtNext; omega
  rw [hscr', heq]
  exact ⟨by simp [hscrL], ext_frame_next hi hnv_lv hfr,
    swp_pht_set_next hi (Or.inl rfl) hscrL hbd hpht⟩

private theorem ext_post_push_ok {nv cap : Nat} {ncls h0 : BitVec 32}
    {sstk sstk' : List (BitVec 32)} (hh0 : h0.toNat < nv)
    (hnc_lt_mod : ncls.toNat % 2 ^ 64 < cap) (_hncls_le : ncls.toNat ≤ cap)
    (hsstkL : sstk.length = cap) (hmax_lt : cap < 2 * dimacsBound)
    (hheads : ∀ ci < ncls.toNat, (sstk[ci]?.getD 0xFFFFFFFF#32).toNat < nv)
    (hsstk' : sstk' = sstk.set ncls.toNat h0) :
    (ncls + (1 : BitVec 32)).toNat ≤ cap ∧ sstk'.length = cap ∧
    ∀ ci < (ncls + (1 : BitVec 32)).toNat, (sstk'[ci]?.getD 0xFFFFFFFF#32).toNat < nv := by
  have hnc_lt : ncls.toNat < cap := by
    rwa [Nat.mod_eq_of_lt (Nat.lt_trans ncls.isLt (by decide))] at hnc_lt_mod
  have hn1 : (ncls + (1 : BitVec 32)).toNat = ncls.toNat + 1 :=
    swp_bv32_add1_toNat (by unfold dimacsBound at hmax_lt; omega)
  refine ⟨by rw [hn1]; omega, by rw [hsstk', List.length_set, hsstkL], ?_⟩
  intro ci hci
  rw [hn1] at hci
  rw [hsstk']
  by_cases hci_eq : ci = ncls.toNat
  · subst hci_eq
    rw [List.getElem?_set_self (by rw [hsstkL]; exact hnc_lt), Option.getD_some]
    exact hh0
  · rw [List.getElem?_set_ne (Ne.symm hci_eq)]
    exact hheads ci (by omega)

private def ExtractScrInv (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (nv : BitVec 32) (L : KittenLayout) (R : Mem 64 → Prop)
    (mclr sstk scr' : List (BitVec 32)) (mj : Mem 64) : Prop :=
  scr'.length = h.scratch_cap.toNat ∧
  (∀ idx < h.scratch_cap.toNat, idx < swpPhtHead ∨ L.phtMerged ≤ idx →
    scr'[idx]? = vs.scratch_buf[idx]?) ∧
  SweepPhtOk nv.toNat scr' ∧ extractPhtHeap h hp vs mclr sstk scr' R mj

public theorem kissat_sweep_extract_partition_table_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec) :
    ∀ args m Q X,
      sweepExtractPhtSpec args m Q X →
      Func.wp Γ kissat_sweep_extract_partition_table_body args m Q X := by
  rintro ⟨hp, nv, smask, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hmv_lt, hcap_lt, hcur_le, hlens, hnv_lv, hnv_mv, hcone, hpht0, hm, hpost⟩
  rw [← extractPhtHeap_eq] at hm
  dsimp only [extractPhtHeap] at hm
  have hmclr_len : vs.min_clr.length = h.max_vars.toNat := hlens .min_clr (by decide)
  have hsstk_len : vs.shrink_stk.length = h.max_vars.toNat := hlens .shrink_stk (by decide)
  have hw1_len : vs.work_stk1.length = 2 * h.max_vars.toNat := hlens .work_stk1 (by decide)
  have hsig_len : vs.sim_sig.length = h.max_vars.toNat := hlens .sim_sig (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlens .scratch_buf (by decide)
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  unfold Func.wp kissat_sweep_extract_partition_table_body
  dsimp only
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hMaxV (h.scratch_cap, ()) m _ _ ?_)
      dsimp only [kittenMaxVarsSpec]
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine hpost 0#32 vs.scratch_buf vs.shrink_stk vs.min_clr m
              hscr_len hsstk_len hmclr_len (fun _ _ _ => rfl) (Nat.zero_le _)
              (swp_part_of_pht hpht0) ?_
            rw [← extractPhtHeap_eq]; exact hm
        · ftactic =>
            refine hpost 0#32 vs.scratch_buf vs.shrink_stk vs.min_clr m
              hscr_len hsstk_len hmclr_len (fun _ _ _ => rfl) (Nat.zero_le _)
              (swp_part_of_pht hpht0) ?_
            rw [← extractPhtHeap_eq]; exact hm
        · ftactic =>
            have hmv_ne0 :
                (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 ≠ 0#32 := by
              assumption
            rcases swp_layout_of_mv_ne hcap_lt hmv_ne0 with
              ⟨hge_scr, hL_valid, hL_maxV, hL_scrLen, hL_ge512, hL_le8k, hL_phtLt, hL_k6⟩
            have hnv_le8k : nv.toNat ≤ 8192 := by
              change nv.toNat ≤ L.maxV at hnv_lv; omega
            have hbd_next : swpPhtNext + nv.toNat ≤ h.scratch_cap.toNat := by
              have hkb := hL_k6; unfold KittenLayout.k6Base at hkb
              change nv.toNat ≤ L.maxV at hnv_lv; unfold swpPhtNext; omega
            refine wp_while_state (ts := [i32, i32])
              (α := BitVec 32 × BitVec 32 × List (BitVec 32) × List (BitVec 32) ×
                List (BitVec 32))
              (fun st => (st.1, st.2.1, ())) (fun st => swpPhtSz - st.2.1.toNat)
              (fun st ml => ExtractOuterInv h hp vs nv L R st.1 st.2.1 st.2.2.1 st.2.2.2.1
                st.2.2.2.2 ml) ?_ ?_
            · intro L_out hL_out
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact hL_out (0#32, 0#32, vs.scratch_buf, vs.shrink_stk, vs.min_clr) m
                    ⟨Nat.zero_le _, Nat.zero_le _, hscr_len, hsstk_len, hmclr_len,
                     fun _ _ _ => rfl, hpht0, fun _ hi => by simp at hi, hm⟩
            · rintro L_out ⟨ncls, b, scr, sstk, mclr⟩ ml
                ⟨hb_le, hncls_le, hscrL, hsstkL, hmclrL, hfrL, hphtL, hheadsL, hmL⟩ hL_out
              clear hm hpht0
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                · ftactic =>
                    clear hpost hlens
                    have hb_lt : b.toNat < swpPhtSz := by
                      unfold swpPhtSz; exact (by assumption : b.toNat < BitVec.toNat 1024#32)
                    have hb1 : (b + 1#32).toNat = b.toNat + 1 :=
                      swp_bv32_add1_toNat (by unfold swpPhtSz at hb_lt; omega)
                    refine wp_while_state (ts := [i32, i32])
                      (α := BitVec 32 × BitVec 32 × List (BitVec 32) × List (BitVec 32) ×
                        List (BitVec 32))
                      (fun st => (st.1, st.2.1, ())) (fun st => st.2.1.toNat)
                      (fun st ml2 => ExtractBucketInv h hp vs nv L R st.1 st.2.1 st.2.2.1
                        st.2.2.2.1 st.2.2.2.2 ml2) ?_ ?_
                    · intro L_bk hL_bk
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact hL_bk (ncls, nv, scr, sstk, mclr) ml
                            ⟨Nat.le_refl nv.toNat, hncls_le, hscrL, hsstkL, hmclrL, hfrL, hphtL,
                             hheadsL, hmL⟩
                    · rintro L_bk ⟨ncls_b, guard, scr_b, sstk_b, mclr_b⟩ ml_b
                        ⟨hg_le, hncls_b, hscr_bL, hsstk_bL, hmclr_bL, hfr_b, hpht_b,
                         hheads_b, hm_b⟩ hL_bk
                      clear hmL hfrL hphtL hheadsL
                      rw [Blocks.get_here]; dsimp only
                      dsimp only [ExtractBucketInv] at hg_le hncls_b hscr_bL hsstk_bL
                      dsimp only [ExtractBucketInv] at hmclr_bL hfr_b hpht_b hheads_b hm_b hL_bk
                      refine wp_join0 (fun mj => ExtractOuterInv h hp vs nv L R ncls_b
                          (b + 1#32) scr_b sstk_b mclr_b mj) ?_ ?_
                      · intro _ mj hInvOut
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine hL_out (ncls_b, b + 1#32, scr_b, sstk_b, mclr_b) mj
                              (by dsimp only; rw [hb1]; unfold swpPhtSz at hb_lt ⊢; omega) hInvOut
                      · intro Js hJs
                        have hhead_b_eq : ((256 : BitVec 32) + b).toNat = 256 + b.toNat := by
                          rw [BitVec.toNat_add, show ((256 : BitVec 32)).toNat = 256 by decide,
                            Nat.mod_eq_of_lt (by unfold swpPhtSz at hb_lt; omega)]
                        have hhead_b_lt : ((256 : BitVec 32) + b).toNat < scr_b.length := by
                          rw [hhead_b_eq, hscr_bL]; unfold swpPhtSz at hb_lt
                          unfold kittenMinScr at hge_scr; omega
                        have hhead_b_lt256 : 256 + b.toNat < scr_b.length :=
                          hhead_b_eq ▸ hhead_b_lt
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              rename_i scr_c hscr_c hlen_c _ _ mclr_c hmclr_c hmlen_c hm_c
                              have hh0_lt :
                                  (scr_b[256 + b.toNat]'(hhead_b_lt256)).toNat < nv.toNat := by
                                assumption
                              have hg_pos : 0 < guard.toNat := by assumption
                              let h0 := scr_b[256 + b.toNat]'(hhead_b_lt256)
                              have hh0_lt' : h0.toNat < nv.toNat := hh0_lt
                              have hsig_bd : ∀ hp',
                                  (vs.work_stk1[h0.toNat]'hp').toNat < vs.sim_sig.length := by
                                intro hp'
                                have h1 := hcone _ hh0_lt'
                                rw [List.getElem?_eq_getElem hp', Option.getD_some] at h1; omega
                              have hphtn_h0 : ((1280 : BitVec 32) + h0).toNat < scr_c.length := by
                                rw [hlen_c, hscr_bL, BitVec.toNat_add,
                                  show ((1280 : BitVec 32)).toNat = 1280 by decide,
                                  Nat.mod_eq_of_lt (by omega)]
                                unfold swpPhtNext at hbd_next; omega
                              have hmclr_h0 : h0.toNat < mclr_b.length := by rw [hmclr_bL]; omega
                              have hw1_h0 : h0.toNat < vs.work_stk1.length := by rw [hw1_len]; omega
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  have hy0_bd : h0.toNat + 1280 < scr_c.length := by
                                    rw [hlen_c, hscr_bL]; unfold swpPhtNext at hbd_next; omega
                                  have hc := ext_clear_head_ok hb_lt hh0_lt' hge_scr hL_ge512
                                    hbd_next hscr_bL hfr_b hpht_b (hhead_b_eq ▸ hscr_c) hy0_bd
                                  rcases hc with ⟨hscr_cL, hfr_c, hpht_c, hy0_rel⟩
                                  have hmclr_cL : mclr_c.length = h.max_vars.toNat := by
                                    rw [hmlen_c, hmclr_bL]
                                  clear hm_b hfr_b hpht_b
                                  refine wp_while_state (ts := [i32, i32, i32, i32, i32])
                                    (α := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 ×
                                      BitVec 32 × List (BitVec 32) × List (BitVec 32))
                                    (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1,
                                      st.2.2.2.2.1, ()))
                                    (fun st => st.2.2.2.2.1.toNat)
                                    (fun st ml_in => ExtractInnerInv h hp vs nv L R sstk_b
                                      st.2.2.2.2.1 st.2.2.2.1 st.1 st.2.1 st.2.2.1
                                      st.2.2.2.2.2.1 st.2.2.2.2.2.2 ml_in) ?_ ?_
                                  · intro L_in hL_in
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        exact hL_in (0xFFFFFFFF#32, h0, 1#32,
                                            scr_c[h0.toNat + 1280]'(hy0_bd), nv, scr_c, mclr_c)
                                          _ ⟨hy0_rel, hh0_lt', Or.inl rfl, by dsimp only; decide,
                                           by dsimp only
                                              rw [show (1#32).toNat = 1 by decide]; omega,
                                           hscr_cL, hmclr_cL, hfr_c, hpht_c, hm_c⟩
                                  · rintro L_in ⟨keep_t, cls_t, csz, y, ing, scr_in, mclr_in⟩
                                      ml_in ⟨hy_cls, hcls_lt, hkeep_rel, hcsz1, hcsz_bd,
                                        hscr_inL, hmclr_inL, hfr_in, hpht_in, hm_in⟩ hL_in
                                    clear hscr_cL hmclr_cL hfr_c hpht_c hm_c
                                    dsimp only at hy_cls hcls_lt hkeep_rel hcsz1 hcsz_bd
                                    dsimp only at hscr_inL hmclr_inL hfr_in hpht_in hm_in
                                    rw [Blocks.get_here]; dsimp only
                                    refine wp_join0 (fun mj => mj = ml_in ∧
                                        ExtractInnerInv h hp vs nv L R sstk_b ing y keep_t cls_t
                                          csz scr_in mclr_in mj) ?_ ?_
                                    · rintro _ mj ⟨rfl, _, hcls_lt', _, _, _, hscr_inL',
                                        hmclr_inL', hfr_in', hpht_in', hm_in'⟩
                                      rw [Blocks.get_here]
                                      have hphtn_cls : cls_t.toNat + 1280 < scr_in.length := by
                                        rw [hscr_inL']; unfold swpPhtNext at hbd_next; omega
                                      clear hm_in
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          rename_i scr_k1 hscr_k1 _ hm_k1
                                          rcases ext_post_keep_ok hcls_lt' hnv_lv hscr_inL'
                                            hbd_next hfr_in' hpht_in' hscr_k1 with
                                            ⟨hscr_k1L, hfr_k1, hpht_k1⟩
                                          refine wp_join0 (fun mj2 => ∃ scr_k2, ExtractScrInv h hp
                                              vs nv L R mclr_in sstk_b scr_k2 mj2) ?_ ?_
                                          · rintro _ mj2 ⟨scr_k2, hscr_k2L, hfr_k2, hpht_k2, hm_k2⟩
                                            rw [Blocks.get_here]
                                            refine wp_join_state1 (fun nc' : BitVec 32 => nc')
                                              (fun nc' mj3 => nc'.toNat ≤ h.max_vars.toNat ∧
                                                ∃ sstk', sstk'.length = h.max_vars.toNat ∧
                                                  (∀ ci < nc'.toNat, (sstk'[ci]?.getD
                                                    0xFFFFFFFF#32).toNat < nv.toNat) ∧
                                                  extractPhtHeap h hp vs mclr_in sstk' scr_k2 R mj3)
                                              ?_ ?_
                                            · rintro _ nc' mj3
                                                ⟨hnc_le, sstk', hsstk'L, hheads', hm3⟩
                                              rw [Blocks.get_here]; dsimp only
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  have hg1 := ext_bv32_sub1_toNat hg_pos
                                                  exact hL_bk (nc', guard - 1#32, scr_k2, sstk',
                                                      mclr_in) mj3
                                                    (by dsimp only; rw [hg1]; omega)
                                                    ⟨by rw [hg1]; omega, hnc_le, hscr_k2L,
                                                     hsstk'L, hmclr_inL', hfr_k2, hpht_k2,
                                                     hheads', hm3⟩
                                            · intro Js_n hJs_n
                                              have hsstk_bd : ncls_b.toNat < sstk_b.length →
                                                  ncls_b.toNat < h.max_vars.toNat := by
                                                rw [hsstk_bL]; exact id
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    rename_i sstk' hsstk' _ hm3
                                                    have hps := ext_post_push_ok hh0_lt'
                                                      (by assumption) hncls_b hsstk_bL hmv_lt
                                                      hheads_b hsstk'
                                                    exact ⟨hps.1, sstk', hps.2.1, hps.2.2, hm3⟩
                                                · ftactic =>
                                                    exact ⟨hncls_b, sstk_b, hsstk_bL, hheads_b,
                                                      hm_k2⟩
                                                · ftactic =>
                                                    exact ⟨hncls_b, sstk_b, hsstk_bL, hheads_b,
                                                      hm_k2⟩
                                          · intro Js_k hJs_k
                                            have hkt_bd : keep_t.toNat < nv.toNat →
                                                ((1280 : BitVec 32) + keep_t).toNat <
                                                  scr_k1.length := by
                                              intro hk_nv
                                              rw [hscr_k1L, BitVec.toNat_add,
                                                show ((1280 : BitVec 32)).toNat = 1280 by decide,
                                                Nat.mod_eq_of_lt (by omega)]
                                              unfold swpPhtNext at hbd_next; omega
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have hk_nv : keep_t.toNat < nv.toNat := by
                                                    assumption
                                                  have hkt_in := hkt_bd hk_nv
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      rename_i scr_k2 hscr_k2 _ hm_k2
                                                      have hpk := ext_post_keep_ok hk_nv hnv_lv
                                                        hscr_k1L hbd_next hfr_k1 hpht_k1 hscr_k2
                                                      exact ⟨scr_k2, hpk.1, hpk.2.1, hpk.2.2, hm_k2⟩
                                              · ftactic =>
                                                  exact ⟨scr_k1, hscr_k1L, hfr_k1, hpht_k1, hm_k1⟩
                                    · intro Js_in hJs_in
                                      clear hL_out hL_bk hJs hncls_b hheads_b hg_pos
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have hy_lt : y.toNat < nv.toNat := by assumption
                                            have hing_pos : 0 < ing.toNat := by assumption
                                            have hphtn_y : y.toNat + 1280 < scr_in.length := by
                                              rw [hscr_inL]; unfold swpPhtNext at hbd_next; omega
                                            have hw1_y : y.toNat < vs.work_stk1.length := by
                                              rw [hw1_len]; omega
                                            have hsig_y : ∀ hp', (vs.work_stk1[y.toNat]'hp').toNat <
                                                vs.sim_sig.length := fun hp' => by
                                              have h1 := hcone y.toNat hy_lt
                                              rw [List.getElem?_eq_getElem hp', Option.getD_some]
                                                at h1
                                              omega
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                let ny := scr_in[y.toNat + 1280]'(hphtn_y)
                                                rcases ext_inner_step_prep hy_lt hnv_le8k hy_cls
                                                    hkeep_rel hing_pos hpht_in hphtn_y with
                                                  ⟨hy_cls', hkeep', hny_rel, hing1⟩
                                                refine wp_join_state (ts := [i32, i32, i32])
                                                  (α := BitVec 32 × BitVec 32 × BitVec 32 ×
                                                    List (BitVec 32) × List (BitVec 32))
                                                  (fun st => (st.1, st.2.1, st.2.2.1, ()))
                                                  (fun st mj => ExtractInnerInv h hp vs nv L R
                                                    sstk_b (ing - 1#32) ny st.1 st.2.1 st.2.2.1
                                                    st.2.2.2.1 st.2.2.2.2 mj) ?_ ?_
                                                · rintro _ ⟨kt', ct', cz', scr', mclr'⟩ mj hIf
                                                  rw [Blocks.get_here]; dsimp only
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      exact hL_in (kt', ct', cz', ny, ing - 1#32,
                                                        scr', mclr') mj (by
                                                          dsimp only; rw [hing1]; omega) hIf
                                                · intro Js hJs
                                                  refine wp_join0 (fun mj => mj = ml_in ∧
                                                      extractPhtHeap h hp vs mclr_in sstk_b scr_in
                                                        R mj) ?_ ?_
                                                  · rintro _ mj ⟨rfl, hm_j⟩
                                                    clear hm_in
                                                    rw [Blocks.get_here]
                                                    sym =>
                                                      fsteps_nogrp
                                                      ftactic =>
                                                        refine wp_join_state1 (t := i32)
                                                          (fun pv : BitVec 32 => pv)
                                                          (fun _ mj' => mj' = mj) ?_ ?_
                                                        · rintro _ pv mj' rfl
                                                          rw [Blocks.get_here]; dsimp only
                                                          have hmclr_y :
                                                              y.toNat < mclr_in.length := by
                                                            rw [hmclr_inL]; omega
                                                          have hphtn_cls :
                                                              cls_t.toNat + 1280 <
                                                                scr_in.length := by
                                                            rw [hscr_inL]
                                                            unfold swpPhtNext at hbd_next; omega
                                                          sym =>
                                                            fsteps_nogrp
                                                            ftactic =>
                                                              rename_i mclr' hmclr' _ _ _ scr' hscr'
                                                                _ hm'
                                                              have hok := ext_match_ok (pv := pv)
                                                                hy_lt hcls_lt hy_cls' hkeep'
                                                                hny_rel hcsz1 hcsz_bd hing_pos
                                                                hnv_lv hL_le8k hscr_inL hmclr_inL
                                                                hbd_next hfr_in hpht_in hscr' hmclr'
                                                              exact hJs (keep_t, y, csz + 1#32,
                                                                  scr', mclr') _
                                                                ⟨hok.1, hok.2.1, hok.2.2.1,
                                                                 hok.2.2.2.1, hok.2.2.2.2.1,
                                                                 hok.2.2.2.2.2.1,
                                                                 hok.2.2.2.2.2.2.1,
                                                                 hok.2.2.2.2.2.2.2.1,
                                                                 hok.2.2.2.2.2.2.2.2, hm'⟩
                                                        · intro _ _
                                                          sym =>
                                                            fsteps_nogrp
                                                            · ftactic => rfl
                                                            · ftactic => rfl
                                                  · intro Js_1 hJs_1
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic => exact ⟨rfl, hm_in⟩
                                                      · ftactic => exact ⟨rfl, hm_in⟩
                                                      · ftactic =>
                                                          refine wp_join0 (fun mj => ∃ scr',
                                                              ExtractScrInv h hp vs nv L R mclr_in
                                                                sstk_b scr' mj) ?_ ?_
                                                          · rintro _ mj ⟨scr', hscr'L, hfr',
                                                              hpht', hm'⟩
                                                            clear hm_in
                                                            rw [Blocks.get_here]; dsimp only
                                                            sym =>
                                                              fsteps_nogrp
                                                              ftactic =>
                                                                have hk := ext_keep_ok hy_lt
                                                                  hy_cls' hny_rel
                                                                exact hJs (y, cls_t, csz, scr',
                                                                    mclr_in) mj
                                                                  ⟨hk.1, hcls_lt, hk.2, hcsz1,
                                                                   by
                                                                     rw [hing1]
                                                                     exact Nat.le_trans
                                                                       (Nat.add_le_add_left
                                                                         (Nat.sub_le _ 1) _)
                                                                       hcsz_bd,
                                                                   hscr'L, hmclr_inL, hfr', hpht',
                                                                   hm'⟩
                                                          · intro Js_2 hJs_2
                                                            have hhead_b_in :
                                                                ((256 : BitVec 32) + b).toNat <
                                                                  scr_in.length := by
                                                              rw [hscr_inL, ← hscr_bL]
                                                              exact hhead_b_lt
                                                            sym =>
                                                              fsteps_nogrp
                                                              · ftactic =>
                                                                  rename_i scr' hscr' _ hm'
                                                                  have hr := ext_relink_head_ok
                                                                    hb_lt hy_lt hge_scr hL_ge512
                                                                    hscr_inL hfr_in hpht_in
                                                                    (hhead_b_eq ▸ hscr')
                                                                  exact ⟨scr', hr.1, hr.2.1,
                                                                    hr.2.2, hm'⟩
                                                              · ftactic =>
                                                                  have hkt_ne :
                                                                      keep_t ≠ 0xFFFFFFFF#32 := by
                                                                    assumption
                                                                  have hkt_in : keep_t.toNat +
                                                                      1280 < scr_in.length := by
                                                                    rw [hscr_inL]
                                                                    unfold swpPhtNext at hbd_next
                                                                    rcases hkeep' with rfl | ⟨_, _⟩
                                                                    · exact absurd rfl hkt_ne
                                                                    · omega
                                                                  sym =>
                                                                    fsteps_nogrp
                                                                    ftactic =>
                                                                      rename_i scr' hscr' _ hm'
                                                                      have hr := ext_relink_keep_ok
                                                                        hkt_ne hkeep' hnv_lv
                                                                        hscr_inL hbd_next hfr_in
                                                                        hpht_in hscr'
                                                                      exact ⟨scr', hr.1, hr.2.1,
                                                                        hr.2.2, hm'⟩
                                        · ftactic => exact ⟨rfl, hy_cls, hcls_lt, hkeep_rel,
                                            hcsz1, hcsz_bd, hscr_inL, hmclr_inL, hfr_in,
                                            hpht_in, hm_in⟩
                                        · ftactic => exact ⟨rfl, hy_cls, hcls_lt, hkeep_rel,
                                            hcsz1, hcsz_bd, hscr_inL, hmclr_inL, hfr_in,
                                            hpht_in, hm_in⟩
                          · ftactic =>
                              exact ⟨by rw [hb1]; unfold swpPhtSz at hb_lt ⊢; omega,
                                hncls_b, hscr_bL, hsstk_bL, hmclr_bL, hfr_b, hpht_b,
                                hheads_b, hm_b⟩
                          · ftactic =>
                              exact ⟨by rw [hb1]; unfold swpPhtSz at hb_lt ⊢; omega,
                                hncls_b, hscr_bL, hsstk_bL, hmclr_bL, hfr_b, hpht_b,
                                hheads_b, hm_b⟩
                · ftactic =>
                    refine hpost ncls scr sstk mclr ml hscrL hsstkL hmclrL hfrL hncls_le
                      ⟨by rw [hsstkL]; exact hncls_le, hphtL.2, hheadsL⟩ ?_
                    rw [← extractPhtHeap_eq]; exact hmL

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
