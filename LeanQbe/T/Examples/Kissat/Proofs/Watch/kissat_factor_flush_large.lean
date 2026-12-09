/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_factor_flush_large
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Deps
public import LeanQbe.T.Examples.Kissat.Src.Watch
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# FrameCalc WP Soundness Proof for `kissat_factor_flush_large`
(`Proofs.Watch.kissat_factor_flush_large`)

Verifies `Src.Watch.kissat_factor_flush_large_body` against the universal binary-filter
specification `Spec.Watch.factorFlushLargeSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Src.Watch

private abbrev FfMem (hp : BitVec 64) (h : FullHdr) (wu : BitVec 64)
    (wvec wstk wsort : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq ((h.set_wusable wu).At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
    array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ R

fc_unfold FfMem

private theorem ffMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h watchPushArrs vs ⋆ R) m) :
    FfMem hp h h.wusable vs.watch_vec vs.watch_stk vs.wsort R m := by
  have hset : h.set_wusable h.wusable = h := by cases h; simp [FullHdr.set_wusable]
  rw [FfMem, hset]
  simpa only [watchPushArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map, sep_emp, sep_assoc]
    using hm

private theorem ffMem_to_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {wvec' wstk' wsort' : List (BitVec 32)} {wlen' wu' : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : FfMem hp (h.set_wlen wlen') wu' wvec' wstk' wsort' R m) :
    (Eq ((factorFlushHdr h wlen' wu').At hp) ⋆ ArrSet (factorFlushHdr h wlen' wu') watchPushArrs
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') ⋆ R) m := by
  have h1 : (h.set_wlen wlen').set_wusable wu' = factorFlushHdr h wlen' wu' := rfl
  have harr : ArrSet (factorFlushHdr h wlen' wu') watchPushArrs
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') =
      (array (t := i32) (h.set_wlen wlen').watch_vec wvec' ⋆
        (array (t := i32) (h.set_wlen wlen').watch_stk wstk' ⋆
          array (t := i32) (h.set_wlen wlen').wsort wsort')) := by
    simp only [watchPushArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp, sep_emp]
    rfl
  rw [harr]
  simpa only [FfMem, h1, sep_assoc] using hm

private def SliceFilteredFrom (wvec0 wstk0 : List (BitVec 32)) (l : Nat)
    (wstk : List (BitVec 32)) (off sz : Nat) : Prop :=
  ∀ k < sz, ∃ w0, wstk[off + k]? = some w0 ∧
    (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
    ∃ k0 < watchSize wvec0 l, wstk0[watchOff wvec0 l + k0]? = some w0

private theorem sliceFilteredFrom_mono {wvec0 wstk0 wstk wstk' : List (BitVec 32)}
    {l off sz : Nat} (hw : ∀ k < sz, wstk'[off + k]? = wstk[off + k]?)
    (h : SliceFilteredFrom wvec0 wstk0 l wstk off sz) :
    SliceFilteredFrom wvec0 wstk0 l wstk' off sz := by
  intro k hk
  obtain ⟨w0, h1, h2, h3, h4⟩ := h k hk
  exact ⟨w0, (hw k hk).trans h1, h2, h3, h4⟩

private theorem sliceFilteredFrom_relocate {wvec0 wstk0 wstk wstk' : List (BitVec 32)}
    {l off off' sz : Nat} (hw : ∀ k < sz, wstk'[off' + k]? = wstk[off + k]?)
    (h : SliceFilteredFrom wvec0 wstk0 l wstk off sz) :
    SliceFilteredFrom wvec0 wstk0 l wstk' off' sz := by
  intro k hk
  obtain ⟨w0, h1, h2, h3, h4⟩ := h k hk
  exact ⟨w0, (hw k hk).trans h1, h2, h3, h4⟩

private theorem sliceFilteredFrom_ne_sentinel {wvec0 wstk0 wstk : List (BitVec 32)}
    {l off sz : Nat} (h : SliceFilteredFrom wvec0 wstk0 l wstk off sz) :
    ∀ idx < sz, wstk[off + idx]? ≠ some 0xFFFFFFFF#32 := by
  intro idx hk
  obtain ⟨w0, h1, _, hne, _⟩ := h idx hk
  simpa [h1] using hne

private def FfOuterInv (cv mx wlen wc : Nat) (wvec0 wstk0 : List (BitVec 32))
    (l : Nat) (wvec wstk : List (BitVec 32)) : Prop :=
  l ≤ 2 * cv ∧
  wvec.length = 4 * mx ∧
  wstk.length = wc ∧
  WatchStackLayout cv wlen wvec wstk ∧
  (∀ j < l, SliceFilteredFrom wvec0 wstk0 j wstk (watchOff wvec j) (watchSize wvec j)) ∧
  (∀ j, l ≤ j → j < 2 * cv →
    watchOff wvec j = watchOff wvec0 j ∧ watchSize wvec j = watchSize wvec0 j ∧
    ∀ k < watchSize wvec0 j, wstk[watchOff wvec0 j + k]? = wstk0[watchOff wvec0 j + k]?)

private theorem ff_step_keep_post {cv mx wlen wc l off sz q : Nat}
    {wvec0 wstk0 wvec wstk wstk1 wstk2 : List (BitVec 32)}
    (hl : l < 2 * cv) (hcv : cv ≤ mx) (hwv : wvec.length = 4 * mx) (hwl2 : wstk2.length = wc)
    (hlay : WatchStackLayout cv wlen wvec wstk)
    (hoff : off = watchOff wvec l) (hsz : sz = watchSize wvec l)
    (hq_ge : off ≤ q) (hq_le : q ≤ off + sz) (hsz32 : q - off < 2 ^ 32)
    (hout1 : ∀ idx, idx < off ∨ off + sz ≤ idx → wstk1[idx]? = wstk[idx]?)
    (hout2 : ∀ idx, idx < q ∨ off + sz ≤ idx → wstk2[idx]? = wstk1[idx]?)
    (hfilt1 : SliceFilteredFrom wvec0 wstk0 l wstk1 off (q - off))
    (hall : ∀ j < l, SliceFilteredFrom wvec0 wstk0 j wstk (watchOff wvec j) (watchSize wvec j))
    (hrem : ∀ j, l ≤ j → j < 2 * cv →
      watchOff wvec j = watchOff wvec0 j ∧ watchSize wvec j = watchSize wvec0 j ∧
      ∀ k < watchSize wvec0 j, wstk[watchOff wvec0 j + k]? = wstk0[watchOff wvec0 j + k]?) :
    FfOuterInv cv mx wlen wc wvec0 wstk0 (l + 1)
      (wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off))) wstk2 := by
  let wvec' := wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off))
  have hwv1 : 2 * l + 1 < wvec.length := by omega
  have hout : ∀ idx, idx < watchOff wvec l ∨ watchOff wvec l + watchSize wvec l ≤ idx →
      wstk2[idx]? = wstk[idx]? := by
    intro idx hi
    rw [← hoff, ← hsz] at hi
    rcases hi with hi | hi
    · exact (hout2 idx (Or.inl (by omega))).trans (hout1 idx (Or.inl hi))
    · exact (hout2 idx (Or.inr hi)).trans (hout1 idx (Or.inr hi))
  have hfilt2 : SliceFilteredFrom wvec0 wstk0 l wstk2 off (q - off) :=
    sliceFilteredFrom_mono (fun k hk => hout2 (off + k) (Or.inl (by omega))) hfilt1
  have hns : ∀ idx < q - off, wstk2[watchOff wvec l + idx]? ≠ some 0xFFFFFFFF#32 := by
    intro idx hk; rw [← hoff]; exact sliceFilteredFrom_ne_sentinel hfilt2 idx hk
  have hlay' := watchStackLayout_shrink_slice hlay hl hwv1
    (by rw [← hsz]; omega) hsz32 hout hns
  have hoff_self : watchOff wvec' l = off := by rw [watchOff_set_size_self, hoff]
  have hsz_self : watchSize wvec' l = q - off := by
    rw [watchSize_set_size_self hwv1, wt_bv32_ofNat hsz32]
  refine ⟨by omega, by simp [hwv], hwl2, hlay', fun j hj => ?_, fun j hj1 hj2 => ?_⟩
  · by_cases hjl : j = l
    · subst hjl; rw [hoff_self, hsz_self]; exact hfilt2
    · rw [watchOff_set_size_other hjl, watchSize_set_size_other hjl]
      by_cases hj0 : watchSize wvec j = 0
      · intro k hk; omega
      · have hjpos : 0 < watchSize wvec j := Nat.pos_of_ne_zero hj0
        by_cases hl0 : sz = 0
        · exact sliceFilteredFrom_mono (fun k _ =>
            hout (watchOff wvec j + k) (by rw [← hoff, ← hsz]; omega)) (hall j (by omega))
        · have hlpos : 0 < watchSize wvec l := by rw [← hsz]; omega
          have hd := hlay.disjoint j l (by omega) hl hjl hjpos hlpos
          exact sliceFilteredFrom_mono (fun k hk =>
            hout (watchOff wvec j + k) (by
              rcases hd with h1 | h2
              · exact Or.inl (by omega)
              · exact Or.inr (by omega))) (hall j (by omega))
  · have hjl : j ≠ l := by omega
    obtain ⟨hj_off, hj_sz, hj_eq⟩ := hrem j (by omega) hj2
    refine ⟨by rw [watchOff_set_size_other hjl, hj_off],
      by rw [watchSize_set_size_other hjl, hj_sz], fun k hk => ?_⟩
    have hjpos : 0 < watchSize wvec j := by omega
    by_cases hl0 : sz = 0
    · exact (hout (watchOff wvec0 j + k) (by rw [← hoff, ← hsz]; omega)).trans (hj_eq k hk)
    · have hlpos : 0 < watchSize wvec l := by rw [← hsz]; omega
      have hd := hlay.disjoint j l (by omega) hl hjl hjpos hlpos
      have heq_out : wstk2[watchOff wvec0 j + k]? = wstk[watchOff wvec0 j + k]? :=
        hout (watchOff wvec0 j + k) (by
          rw [← hj_off]
          rcases hd with h1 | h2
          · exact Or.inl (by omega)
          · exact Or.inr (by omega))
      exact heq_out.trans (hj_eq k hk)

private theorem ff_exit_nodefrag {hp : BitVec 64} {h : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {wvec wstk : List (BitVec 32)} {wu : BitVec 64}
    {m : Mem 64} {Q : Post []}
    (hb : WatchHdrBounds h) (hlen : ArrLensOk h watchPushArrs vs)
    (hinv : FfOuterInv h.cur_vars.toNat h.max_vars.toNat h.wlen.toNat h.wcap.toNat
      vs.watch_vec vs.watch_stk (2 * h.cur_vars.toNat) wvec wstk)
    (hm : FfMem hp h wu wvec wstk vs.wsort R m)
    (hQ : ∀ (wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' : BitVec 64) (m' : Mem 64),
      let h' := factorFlushHdr h wlen' wu'
      let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
      WatchHdrBounds h' → ArrLensOk h' watchPushArrs vs' →
      WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
      (∀ l < 2 * h'.cur_vars.toNat, ∀ k < watchSize wvec' l,
        ∃ w0, wstk'[watchOff wvec' l + k]? = some w0 ∧
          (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
          ∃ k0 < watchSize vs.watch_vec l,
            vs.watch_stk[watchOff vs.watch_vec l + k0]? = some w0) →
      (Eq (h'.At hp) ⋆ ArrSet h' watchPushArrs vs' ⋆ R) m' → Q () m') :
    Q () m := by
  rcases hinv with ⟨_, hwv, hwl, hlay, hall, _⟩
  let h' := factorFlushHdr h h.wlen wu
  have hcfg : h.CfgEq h' := rfl
  have hb' : WatchHdrBounds h' :=
    { max_vars_lt := hb.max_vars_lt, wcap_lt := hb.wcap_lt,
      cur_vars_le := hb.cur_vars_le, wlen_le := hb.wlen_le }
  have hlen' : ArrLensOk h' watchPushArrs
      (((vs.set .watch_vec wvec).set .watch_stk wstk).set .wsort vs.wsort) := by
    have hws : vs.wsort.length = expectedArrLen h .wsort := hlen .wsort (by decide)
    have hwv_len : wvec.length = expectedArrLen h .watch_vec := hwv
    have hwl_len : wstk.length = expectedArrLen h .watch_stk := hwl
    exact wt_arrLensOk_set
      (wt_arrLensOk_set
        (wt_arrLensOk_set (wt_arrLensOk_congr_hdr hcfg hlen)
          (by rw [expectedArrLen_congr_hdr hcfg]; exact hwv_len))
        (by rw [expectedArrLen_congr_hdr hcfg]; exact hwl_len))
      (by rw [expectedArrLen_congr_hdr hcfg]; exact hws)
  have hm' : (Eq (h'.At hp) ⋆ ArrSet h' watchPushArrs
      (((vs.set .watch_vec wvec).set .watch_stk wstk).set .wsort vs.wsort) ⋆ R) m := by
    have hs : h.set_wlen h.wlen = h := by cases h; simp [FullHdr.set_wlen]
    exact ffMem_to_arrSet (by simpa [hs] using hm)
  exact hQ wvec wstk vs.wsort h.wlen wu m hb' hlen' hlay hall hm'

private theorem ff_exit_defrag {Γ : Env} {hp : BitVec 64} {h : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {wvec wstk : List (BitVec 32)} {wu : BitVec 64}
    {m : Mem 64} {Q : Post []} {X : XPost}
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec)
    (hb : WatchHdrBounds h) (hlen : ArrLensOk h watchPushArrs vs)
    (hinv : FfOuterInv h.cur_vars.toNat h.max_vars.toNat h.wlen.toNat h.wcap.toNat
      vs.watch_vec vs.watch_stk (2 * h.cur_vars.toNat) wvec wstk)
    (hm : FfMem hp h wu wvec wstk vs.wsort R m)
    (hQ : ∀ (wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' : BitVec 64) (m' : Mem 64),
      let h' := factorFlushHdr h wlen' wu'
      let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
      WatchHdrBounds h' → ArrLensOk h' watchPushArrs vs' →
      WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
      (∀ l < 2 * h'.cur_vars.toNat, ∀ k < watchSize wvec' l,
        ∃ w0, wstk'[watchOff wvec' l + k]? = some w0 ∧
          (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
          ∃ k0 < watchSize vs.watch_vec l,
            vs.watch_stk[watchOff vs.watch_vec l + k0]? = some w0) →
      (Eq (h'.At hp) ⋆ ArrSet h' watchPushArrs vs' ⋆ R) m' → Q () m') :
    Γ "kissat_defrag_vectors" [i64] [] (hp, ()) m (fun () m' => Q () m') X := by
  rcases hinv with ⟨_, hwv, hwl, hlay, hall, _⟩
  let h0 := h.set_wusable wu
  let vs0 := (vs.set .watch_vec wvec).set .watch_stk wstk
  have hcfg0 : h.CfgEq h0 := rfl
  have hb0 : WatchHdrBounds h0 :=
    { max_vars_lt := hb.max_vars_lt, wcap_lt := hb.wcap_lt,
      cur_vars_le := hb.cur_vars_le, wlen_le := hb.wlen_le }
  have hlen0 : ArrLensOk h0 watchPushArrs vs0 := by
    have hwv_len : wvec.length = expectedArrLen h .watch_vec := hwv
    have hwl_len : wstk.length = expectedArrLen h .watch_stk := hwl
    have h1 := wt_arrLensOk_set (a := .watch_vec) (xs := wvec)
      (wt_arrLensOk_congr_hdr hcfg0 hlen)
      (by rw [expectedArrLen_congr_hdr hcfg0]; exact hwv_len)
    exact wt_arrLensOk_set (a := .watch_stk) (xs := wstk) h1
      (by rw [expectedArrLen_congr_hdr hcfg0]; exact hwl_len)
  have hm0 : (Eq (h0.At hp) ⋆ ArrSet h0 watchPushArrs vs0 ⋆ R) m := by
    have harr : ArrSet h0 watchPushArrs vs0 =
        (array (t := i32) h.watch_vec wvec ⋆
          (array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort vs.wsort)) := by
      simp only [watchPushArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp, sep_emp, vs0]
      rfl
    rw [harr]
    simpa only [FfMem, sep_assoc] using hm
  refine hDefrag (hp, ()) m (fun () m' => Q () m') X ⟨h0, vs0, R, hb0, hlen0, hlay, hm0, ?_⟩
  intro wvec' wstk' wsort' wlen' m'
  dsimp only
  have hd_eq : defragHdr h0 wlen' = factorFlushHdr h wlen' 0#64 := by
    cases h; simp [h0, defragHdr, factorFlushHdr, FullHdr.set_wusable, FullHdr.set_wlen]
  intro hb' hlen' hlay' _ hslice hm'
  rw [hd_eq] at hb' hlen' hlay' hm'
  have hall' : ∀ l < 2 * h.cur_vars.toNat,
      SliceFilteredFrom vs.watch_vec vs.watch_stk l wstk'
        (watchOff wvec' l) (watchSize wvec' l) := by
    intro l hl
    obtain ⟨hsz_eq, hcont⟩ := hslice l hl
    rw [hsz_eq]
    exact sliceFilteredFrom_relocate (fun k hk => hcont k hk) (hall l hl)
  have hvs_eq : ((vs0.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort' =
      ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort' := by
    cases vs; rfl
  rw [hvs_eq] at hlen' hm'
  exact hQ wvec' wstk' wsort' wlen' 0#64 m' hb' hlen' hlay' hall' hm'

/-- FrameCalc WP soundness proof for `kissat_factor_flush_large` against
`Spec.Watch.factorFlushLargeSpec`. -/
public theorem kissat_factor_flush_large_wp (Γ : Env)
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec) :
    ∀ a m Q X, factorFlushLargeSpec a m Q X →
      Func.wp Γ kissat_factor_flush_large_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨h, vs, R, hb, hlen, hlay0, hm0, hQ⟩
  have hmem0 := ffMem_of_arrSet hm0
  clear hm0
  have hmx := hb.max_vars_lt; have hwc := hb.wcap_lt; unfold dimacsBound at hmx hwc
  have hcv := hb.cur_vars_le; have hwle := hb.wlen_le
  have hwv := hlen .watch_vec (by decide)
  have hwl := hlen .watch_stk (by decide)
  change vs.watch_vec.length = 4 * h.max_vars.toNat at hwv
  change vs.watch_stk.length = h.wcap.toNat at hwl
  dsimp only [Func.wp, kissat_factor_flush_large_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_while_state1 (t := i64)
          (α := Nat × List (BitVec 32) × List (BitVec 32) × BitVec 64)
          (fun st => BitVec.ofNat 64 st.1) (fun st => 2 * h.cur_vars.toNat - st.1)
          (fun (l, wvec, wstk, wu) ml =>
            FfMem hp h wu wvec wstk vs.wsort R ml ∧
            FfOuterInv h.cur_vars.toNat h.max_vars.toNat h.wlen.toNat h.wcap.toNat
              vs.watch_vec vs.watch_stk l wvec wstk) ?_ ?_
        · intro J hJ
          sym =>
            fsteps
            ftactic =>
              exact hJ (0, vs.watch_vec, vs.watch_stk, h.wusable) m0 ⟨hmem0,
                Nat.zero_le _, hwv, hwl, hlay0,
                fun _ hj => by omega, fun _ _ _ => ⟨rfl, rfl, fun _ _ => rfl⟩⟩
        · intro J ⟨l, wvec, wstk, wu⟩ ml ⟨hml, hinv_l⟩ ih
          rcases hinv_l with ⟨hl_le, hwv_l, hwl_l, hlay_l, hall_l, hrem_l⟩
          rw [Blocks.get_here]
          dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hl_lt : l < 2 * h.cur_vars.toNat := by assumption
                have hwv0 : 2 * l < wvec.length := by omega
                have hwv1 : 2 * l + 1 < wvec.length := by omega
                have hbd := hlay_l.bounds l hl_lt
                let off := watchOff wvec l
                let sz := watchSize wvec l
                have hoff_eq : off = wvec[2 * l].toNat := by
                  unfold off watchOff; rw [List.getElem?_eq_getElem hwv0, Option.getD_some]
                have hsz_eq : sz = wvec[2 * l + 1].toNat := by
                  unfold sz watchSize; rw [List.getElem?_eq_getElem hwv1, Option.getD_some]
                have hbd_le : off + sz ≤ h.wlen.toNat := hbd
                obtain ⟨hl_off0, hl_sz0, hl_eq0⟩ := hrem_l l (Nat.le_refl _) hl_lt
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine wp_join0 (fun m_next =>
                        ∃ wvec' wstk' wu',
                          FfMem hp h wu' wvec' wstk' vs.wsort R m_next ∧
                          FfOuterInv h.cur_vars.toNat h.max_vars.toNat h.wlen.toNat h.wcap.toNat
                            vs.watch_vec vs.watch_stk (l + 1) wvec' wstk') ?_ ?_
                      · intro Js m_next ⟨wvec', wstk', wu', hm_n, hinv_n⟩
                        rw [Blocks.get_here]
                        sym =>
                          fsteps
                          ftactic =>
                            rw [show BitVec.ofNat 64 l + 1 = BitVec.ofNat 64 (l + 1) from
                              (BitVec.ofNat_add _ _).symm]
                            exact ih (l + 1, wvec', wstk', wu') m_next (by omega) ⟨hm_n, hinv_n⟩
                      · intro Js hJs
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hsz_pos : 0 < sz := by rw [hsz_eq]; exact ‹0 < _›
                              refine wp_while_state (ts := [i64, i64])
                                (α := Nat × Nat × List (BitVec 32))
                                (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, ()))
                                (fun st => off + sz - st.1)
                                (fun (p, q, wstk1) m1 =>
                                  FfMem hp h wu wvec wstk1 vs.wsort R m1 ∧
                                  off ≤ q ∧ q ≤ p ∧ p ≤ off + sz ∧ wstk1.length = h.wcap.toNat ∧
                                  (∀ idx, idx < off ∨ p ≤ idx → wstk1[idx]? = wstk[idx]?) ∧
                                  SliceFilteredFrom vs.watch_vec vs.watch_stk l wstk1 off
                                    (q - off)) ?_ ?_
                              · intro J1 hJ1
                                sym =>
                                  fsteps
                                  ftactic =>
                                    have hoff_bv : BitVec.setWidth 64 wvec[2 * l] =
                                        BitVec.ofNat 64 off := by
                                      apply BitVec.eq_of_toNat_eq
                                      rw [wt_bv32_setWidth64, wt_bv64_ofNat (by omega), ← hoff_eq]
                                    rw [hoff_bv]
                                    exact hJ1 (off, off, wstk) ml
                                      ⟨hml, Nat.le_refl _, Nat.le_refl _, by omega, hwl_l,
                                        fun _ _ => rfl, fun k hk => by omega⟩
                              · intro J1 ⟨p, q, wstk1⟩ m1
                                    ⟨hm1, hq_ge, hq_le, hp_le, hwl1, hout1, hfilt1⟩ ih1
                                rw [Blocks.get_here]
                                dsimp only
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hp_lt : p < off + sz := by
                                        rw [hoff_eq, hsz_eq]; exact ‹p < _ + _›
                                      have hp_w : p < wstk1.length := by omega
                                      refine wp_join_state1 (t := i64)
                                        (α := Nat × List (BitVec 32))
                                        (fun st => BitVec.ofNat 64 st.1)
                                        (fun (q', wstk') mn =>
                                          FfMem hp h wu wvec wstk' vs.wsort R mn ∧
                                          off ≤ q' ∧ q' ≤ p + 1 ∧ wstk'.length = h.wcap.toNat ∧
                                          (∀ idx, idx < off ∨ p + 1 ≤ idx →
                                            wstk'[idx]? = wstk[idx]?) ∧
                                          SliceFilteredFrom vs.watch_vec vs.watch_stk l wstk' off
                                            (q' - off)) ?_ ?_
                                      · intro _ ⟨q', wstk'⟩ mn ⟨hmn, hq'1, hq'2, hwl', hout', hf'⟩
                                        rw [Blocks.get_here]
                                        dsimp only
                                        sym =>
                                          fsteps
                                          ftactic =>
                                            rw [show BitVec.ofNat 64 p + 1 = BitVec.ofNat 64 (p + 1)
                                              from (BitVec.ofNat_add _ _).symm]
                                            exact ih1 (p + 1, q', wstk') mn (by omega)
                                              ⟨hmn, hq'1, hq'2, by omega, hwl', hout', hf'⟩
                                      · intro Jk hJk
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hq_w : q < wstk1.length := by omega
                                              let w0 := wstk1[p]'hp_w
                                              have hfl : (w0 &&& 0x80000000#32) ≠ 0#32 := by
                                                exact ‹_ ≠ 0#32›
                                              have hw0_at_wstk : wstk[p]? = some w0 := by
                                                rw [← hout1 p (Or.inr (Nat.le_refl _))]
                                                exact List.getElem?_eq_getElem hp_w
                                              have hne : w0 ≠ 0xFFFFFFFF#32 := by
                                                intro heq
                                                have hns := hlay_l.no_sentinel l hl_lt (p - off)
                                                  (by omega)
                                                have hidx : watchOff wvec l + (p - off) = p := by
                                                  change off + (p - off) = p; omega
                                                rw [hidx, hw0_at_wstk, heq] at hns
                                                exact hns rfl
                                              have hw0_orig :
                                                  vs.watch_stk[watchOff vs.watch_vec l +
                                                    (p - off)]? = some w0 := by
                                                have hidx : watchOff vs.watch_vec l + (p - off) =
                                                    p := by
                                                  rw [← hl_off0]
                                                  change off + (p - off) = p; omega
                                                rw [← hl_eq0 (p - off) (by rw [← hl_sz0]; omega),
                                                  hidx, hw0_at_wstk]
                                              let wstk' := wstk1.set q w0
                                              have hfilt' : SliceFilteredFrom vs.watch_vec
                                                  vs.watch_stk l wstk' off (q + 1 - off) := by
                                                intro k hk
                                                by_cases hkq : k = q - off
                                                · subst hkq
                                                  have hidx : off + (q - off) = q := by omega
                                                  refine ⟨w0, ?_, hfl, hne, p - off,
                                                    by rw [← hl_sz0]; omega, hw0_orig⟩
                                                  dsimp only [wstk']
                                                  rw [hidx, List.getElem?_set_self hq_w]
                                                · obtain ⟨w1, h1, h2, h3, h4⟩ :=
                                                    hfilt1 k (by omega)
                                                  refine ⟨w1, ?_, h2, h3, h4⟩
                                                  dsimp only [wstk']
                                                  rw [List.getElem?_set_ne (by omega)]
                                                  exact h1
                                              have hm_next :=
                                                ‹(Eq ((h.set_wusable wu).toBytes.At hp) ⋆ _) _›
                                              have hpk_eq := ‹_ = wstk1.set q wstk1[p]›
                                              rw [hpk_eq] at hm_next
                                              rw [show BitVec.ofNat 64 q + 1 =
                                                  BitVec.ofNat 64 (q + 1)
                                                from (BitVec.ofNat_add _ _).symm]
                                              refine hJk (q + 1, wstk') _
                                                ⟨by simpa only [FfMem, sep_assoc] using hm_next,
                                                  by omega, by omega, by simp [wstk', hwl1],
                                                  fun idx hidx => by
                                                    dsimp only [wstk']
                                                    rw [List.getElem?_set_ne (by
                                                      rcases hidx with h1 | h2 <;> omega)]
                                                    exact hout1 idx (by
                                                      rcases hidx with h1 | h2
                                                      · exact Or.inl h1
                                                      · exact Or.inr (by omega)),
                                                  hfilt'⟩
                                          · ftactic =>
                                              exact hJk (q, wstk1) m1
                                                ⟨hm1, hq_ge, by omega, hwl1,
                                                  fun idx hidx => hout1 idx (by
                                                    rcases hidx with h1 | h2
                                                    · exact Or.inl h1
                                                    · exact Or.inr (by omega)),
                                                  hfilt1⟩
                                  · ftactic =>
                                      have hp_eq : p = off + sz := by
                                        rw [← hoff_eq, ← hsz_eq] at *; omega
                                      subst hp_eq
                                      refine wp_while_state1 (t := i64)
                                        (α := Nat × List (BitVec 32))
                                        (fun st => BitVec.ofNat 64 st.1)
                                        (fun st => off + sz - st.1)
                                        (fun (r, wstk2) m2 =>
                                          FfMem hp h wu wvec wstk2 vs.wsort R m2 ∧
                                          q ≤ r ∧ r ≤ off + sz ∧ wstk2.length = h.wcap.toNat ∧
                                          (∀ idx, idx < q ∨ r ≤ idx →
                                            wstk2[idx]? = wstk1[idx]?)) ?_ ?_
                                      · intro J2 hJ2
                                        sym =>
                                          fsteps
                                          ftactic =>
                                            exact hJ2 (q, wstk1) m1
                                              ⟨hm1, Nat.le_refl _, hq_le, hwl1, fun _ _ => rfl⟩
                                      · intro J2 ⟨r, wstk2⟩ m2 ⟨hm2, hr_ge, hr_le, hwl2, hout2⟩ ih2
                                        rw [Blocks.get_here]
                                        dsimp only
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hr_lt : r < off + sz := by
                                                rw [hoff_eq, hsz_eq]; exact ‹r < _ + _›
                                              have hr_w : r < wstk2.length := by omega
                                              have hm_next :=
                                                ‹(Eq ((h.set_wusable wu).toBytes.At hp) ⋆ _) _›
                                              have hpk_eq := ‹_ = wstk2.set r 4294967295#32›
                                              rw [hpk_eq] at hm_next
                                              rw [show BitVec.ofNat 64 r + 1 =
                                                BitVec.ofNat 64 (r + 1) from
                                                (BitVec.ofNat_add _ _).symm]
                                              exact ih2 (r + 1, wstk2.set r 0xFFFFFFFF#32) _
                                                (by omega)
                                                ⟨by simpa only [FfMem, sep_assoc] using hm_next,
                                                  by omega, by omega, by simp [hwl2],
                                                  fun idx hidx => by
                                                    rw [List.getElem?_set_ne (by
                                                      rcases hidx with h1 | h2 <;> omega)]
                                                    exact hout2 idx (by
                                                      rcases hidx with h1 | h2
                                                      · exact Or.inl h1
                                                      · exact Or.inr (by omega))⟩
                                          · ftactic =>
                                              have hr_eq : r = off + sz := by
                                                rw [← hoff_eq, ← hsz_eq] at *; omega
                                              subst hr_eq
                                              have hsz32 : q - off < 2 ^ 32 := by
                                                have := hlay_l.bounds l hl_lt
                                                omega
                                              have hm_next := ‹(Eq ((h.set_wusable _).toBytes.At hp)
                                                ⋆ _) _›
                                              have hpk_wv := ‹_ = wvec.set (2 * l + 1) _›
                                              have hqoff_bv : BitVec.setWidth 32
                                                  (BitVec.ofNat 64 q - BitVec.setWidth 64
                                                    wvec[2 * l]) =
                                                  BitVec.ofNat 32 (q - off) := by
                                                apply BitVec.eq_of_toNat_eq
                                                have hq64 : q < 2 ^ 64 := by omega
                                                simp only [BitVec.toNat_setWidth, BitVec.toNat_sub,
                                                  BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq64,
                                                  ← hoff_eq]
                                                have := wvec[2 * l].isLt
                                                omega
                                              have hwu_bv : wu + (BitVec.setWidth 64 wvec[2 * l] +
                                                  BitVec.setWidth 64 wvec[2 * l + 1] -
                                                  BitVec.ofNat 64 q) =
                                                  wu + BitVec.ofNat 64 (off + sz - q) := by
                                                congr 1; apply BitVec.eq_of_toNat_eq
                                                have hq64 : q < 2 ^ 64 := by omega
                                                simp only [BitVec.toNat_sub, BitVec.toNat_add,
                                                  BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                                                  Nat.mod_eq_of_lt hq64, ← hoff_eq, ← hsz_eq]
                                                omega
                                              rw [hpk_wv, hqoff_bv] at hm_next
                                              rw [hwu_bv] at hm_next
                                              refine ⟨wvec.set (2 * l + 1)
                                                  (BitVec.ofNat 32 (q - off)),
                                                wstk2, wu + BitVec.ofNat 64 (off + sz - q),
                                                by simpa only [FfMem, sep_assoc] using hm_next,
                                                ff_step_keep_post hl_lt hcv hwv_l hwl2 hlay_l
                                                  rfl rfl hq_ge hq_le hsz32 hout1 hout2
                                                  hfilt1 hall_l hrem_l⟩
                          · ftactic =>
                              have hsz0 : sz = 0 := by rw [hsz_eq]; omega
                              refine ⟨wvec, wstk, wu, hml, by omega, hwv_l, hwl_l, hlay_l,
                                fun j hj => ?_,
                                fun j hj1 hj2 => hrem_l j (by omega) hj2⟩
                              by_cases hjl : j = l
                              · subst hjl; intro k hk; change k < sz at hk; omega
                              · exact hall_l j (by omega)
            · ftactic =>
                have hl_eq : l = 2 * h.cur_vars.toNat := by omega
                subst hl_eq
                have hinv_end : FfOuterInv h.cur_vars.toNat h.max_vars.toNat
                    h.wlen.toNat h.wcap.toNat vs.watch_vec vs.watch_stk
                    (2 * h.cur_vars.toNat) wvec wstk :=
                  ⟨hl_le, hwv_l, hwl_l, hlay_l, hall_l, hrem_l⟩
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine wp_join0 (fun m_end => Q () m_end) ?_ ?_
                      · intro _ m_end hq
                        rw [Blocks.get_here]; sym => fsteps; exact hq
                      · intro Je hJe
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              refine LeanQbe.T.wp_call_of_spec _ _ ?_
                              refine ff_exit_defrag hDefrag hb hlen hinv_end hml ?_
                              intro wvec' wstk' wsort' wlen' wu' m' _ _ hb' hlen' hlay' hfilt' hm'
                              have hq :=
                                hQ wvec' wstk' wsort' wlen' wu' m' hb' hlen' hlay' hfilt' hm'
                              sym => fsteps; exact hJe m' hq
                          · ftactic =>
                              exact ff_exit_nodefrag hb hlen hinv_end hml hQ

end LeanQbe.T.Examples.Kissat.Proofs.Watch
