/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_factor_unwatch_large
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
public import LeanQbe.T.Examples.Kissat.Src.Watch
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# FrameCalc WP Soundness Proof for `kissat_factor_unwatch_large`
(`Proofs.Watch.kissat_factor_unwatch_large`)

Verifies `Src.Watch.kissat_factor_unwatch_large_body` against
`Spec.Watch.factorUnwatchLargeSpec` (`OPT-B9a` 1-word occurrence removal).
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

private abbrev FunwMem (hp : BitVec 64) (h : FullHdr)
    (wvec wstk : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
    array (t := i32) h.watch_stk wstk ⋆ R

fc_unfold FunwMem

private theorem funwMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h watchBaseArrs vs ⋆ R) m) :
    FunwMem hp h vs.watch_vec vs.watch_stk R m := by
  simpa only [FunwMem, watchBaseArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map, sep_emp,
    sep_assoc] using hm

private theorem funwMem_to_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {wu' : BitVec 64} {wvec' wstk' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : FunwMem hp (h.set_wusable wu') wvec' wstk' R m) :
    (Eq ((h.set_wusable wu').At hp) ⋆ ArrSet (h.set_wusable wu') watchBaseArrs
      ((vs.set .watch_vec wvec').set .watch_stk wstk') ⋆ R) m := by
  have harr : ArrSet (h.set_wusable wu') watchBaseArrs
      ((vs.set .watch_vec wvec').set .watch_stk wstk') =
      (array (t := i32) (h.set_wusable wu').watch_vec wvec' ⋆
        array (t := i32) (h.set_wusable wu').watch_stk wstk') := by
    simp only [watchBaseArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp, sep_emp]
  rw [harr]
  simpa only [FunwMem, sep_assoc] using hm

private theorem factorWatchSliceOk_erase1 {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p rem q0 : Nat}
    (hslice : FactorWatchSliceOk F_cur cv al ar wstk lit p rem)
    (hlo : p < q0) (hhi : q0 ≤ p + rem)
    (hpre : ∀ idx, p ≤ idx → idx < q0 - 1 → wstk'[idx]? = wstk[idx]?)
    (hmid : ∀ idx, q0 - 1 ≤ idx → idx < p + rem - 1 → wstk'[idx]? = wstk[idx + 1]?) :
    FactorWatchSliceOk F_cur cv al ar wstk' lit p (rem - 1) := by
  induction hslice with
  | empty => omega
  | @bin p rem' w0 hp hflag hne hlt hent hrest ih =>
    by_cases heq : p = q0 - 1
    · refine factorWatchSliceOk_relocate (fun idx hidx => ?_) hrest
      have hm := hmid (p + idx) (by omega) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 idx] using hm
    · have hp_lt : p < q0 - 1 := by omega
      rw [show rem' + 1 - 1 = (rem' - 1) + 1 by omega]
      exact .bin (by rw [hpre p (Nat.le_refl _) hp_lt, hp]) hflag hne hlt hent
        (ih (by omega) (by omega) (fun idx h1 h2 => hpre idx (by omega) h2)
          (fun idx h1 h2 => hmid idx h1 (by omega)))
  | @occ p rem' cref hp hflag hlt href hrest ih =>
    by_cases heq : p = q0 - 1
    · refine factorWatchSliceOk_relocate (fun idx hidx => ?_) hrest
      have hm := hmid (p + idx) (by omega) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 idx] using hm
    · have hp_lt : p < q0 - 1 := by omega
      rw [show rem' + 1 - 1 = (rem' - 1) + 1 by omega]
      exact .occ (by rw [hpre p (Nat.le_refl _) hp_lt, hp]) hflag hlt href
        (ih (by omega) (by omega) (fun idx h1 h2 => hpre idx (by omega) h2)
          (fun idx h1 h2 => hmid idx h1 (by omega)))

private def FunwShiftInv (wstk0 : List (BitVec 32)) (off sz q0 q : Nat)
    (wstk : List (BitVec 32)) : Prop :=
  off < q0 ∧ q0 ≤ q ∧ q ≤ off + sz ∧ wstk.length = wstk0.length ∧
  (∀ idx < q0 - 1, wstk[idx]? = wstk0[idx]?) ∧
  (∀ idx, q0 - 1 ≤ idx → idx + 1 < q → wstk[idx]? = wstk0[idx + 1]?) ∧
  (∀ idx, q ≤ idx → wstk[idx]? = wstk0[idx]?)

private theorem funw_shift_step {wstk0 wstk : List (BitVec 32)} {off sz q0 q : Nat}
    (h : FunwShiftInv wstk0 off sz q0 q wstk) (hlt : q < off + sz)
    (hq_lt : q < wstk.length) (hq1_lt : q - 1 < wstk.length) :
    FunwShiftInv wstk0 off sz q0 (q + 1) (wstk.set (q - 1) (wstk[q]'hq_lt)) := by
  rcases h with ⟨hlo, hqq0, hhi, hlen, hpre, hmid, hpost⟩
  refine ⟨hlo, by omega, by omega, by simp [hlen], ?_, ?_, ?_⟩
  · intro idx hidx; rw [List.getElem?_set_ne (by omega)]; exact hpre idx hidx
  · intro idx h1 h2
    by_cases hcur : idx = q - 1
    · subst hcur
      rw [List.getElem?_set_self hq1_lt]
      have hidx1 : (q - 1) + 1 = q := by omega
      rw [← List.getElem?_eq_getElem hq_lt, hidx1, hpost q (Nat.le_refl _)]
    · rw [List.getElem?_set_ne (Ne.symm hcur)]; exact hmid idx h1 (by omega)
  · intro idx hidx; rw [List.getElem?_set_ne (by omega)]; exact hpost idx (by omega)

private theorem funw_noop {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {lit : BitVec 32} {m : Mem 64} {Q : Post []}
    (hlen : ArrLensOk h watchBaseArrs vs)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hm : FunwMem hp h vs.watch_vec vs.watch_stk R m)
    (hQ : ∀ wvec' wstk' wu' m',
      let h' := h.set_wusable wu'
      let vs' := (vs.set .watch_vec wvec').set .watch_stk wstk'
      ArrLensOk h' watchBaseArrs vs' →
      WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
      (∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
        watchOff wvec' l = watchOff vs.watch_vec l ∧
        watchSize wvec' l = watchSize vs.watch_vec l ∧
        ∀ k < watchSize vs.watch_vec l,
          wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) →
      (lit.toNat < 2 * h.cur_vars.toNat →
        watchOff wvec' lit.toNat = watchOff vs.watch_vec lit.toNat ∧
        watchSize wvec' lit.toNat ≤ watchSize vs.watch_vec lit.toNat ∧
        ∀ k < watchSize wvec' lit.toNat,
          ∃ j < watchSize vs.watch_vec lit.toNat,
            wstk'[watchOff wvec' lit.toNat + k]? =
              vs.watch_stk[watchOff vs.watch_vec lit.toNat + j]?) →
      (∀ F_cur alen ar,
        FactorWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar
          vs.watch_vec vs.watch_stk →
        FactorWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat ar wvec' wstk') →
      (Eq (h'.At hp) ⋆ ArrSet h' watchBaseArrs vs' ⋆ R) m' → Q () m') : Q () m := by
  have h_self : h.set_wusable h.wusable = h := by cases h; rfl
  refine hQ vs.watch_vec vs.watch_stk h.wusable m (by rw [h_self]; exact hlen)
    (h_self.symm ▸ hlay)
    (fun _ _ _ => ⟨rfl, rfl, fun _ _ => rfl⟩)
    (fun _ => ⟨rfl, Nat.le_refl _, fun k hk => ⟨k, hk, rfl⟩⟩)
    (fun _ _ _ hf => h_self.symm ▸ hf) (funwMem_to_arrSet (h_self.symm ▸ hm))

private theorem funw_finish_post {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {lit : BitVec 32} {off sz q0 : Nat} {wstk1 : List (BitVec 32)}
    {m : Mem 64} {Q : Post []}
    (hb : WatchHdrBounds h) (hlen : ArrLensOk h watchBaseArrs vs)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hoff : watchOff vs.watch_vec lit.toNat = off)
    (hsz : watchSize vs.watch_vec lit.toNat = sz)
    (hinv : FunwShiftInv vs.watch_stk off sz q0 (off + sz) wstk1)
    (hm : FunwMem hp (h.set_wusable (h.wusable + 1#64))
      (vs.watch_vec.set (2 * lit.toNat + 1) (BitVec.ofNat 32 (sz - 1)))
      (wstk1.set (off + sz - 1) 0xFFFFFFFF#32) R m)
    (hQ : ∀ wvec' wstk' wu' m',
      let h' := h.set_wusable wu'
      let vs' := (vs.set .watch_vec wvec').set .watch_stk wstk'
      ArrLensOk h' watchBaseArrs vs' →
      WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
      (∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
        watchOff wvec' l = watchOff vs.watch_vec l ∧
        watchSize wvec' l = watchSize vs.watch_vec l ∧
        ∀ k < watchSize vs.watch_vec l,
          wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) →
      (lit.toNat < 2 * h.cur_vars.toNat →
        watchOff wvec' lit.toNat = watchOff vs.watch_vec lit.toNat ∧
        watchSize wvec' lit.toNat ≤ watchSize vs.watch_vec lit.toNat ∧
        ∀ k < watchSize wvec' lit.toNat,
          ∃ j < watchSize vs.watch_vec lit.toNat,
            wstk'[watchOff wvec' lit.toNat + k]? =
              vs.watch_stk[watchOff vs.watch_vec lit.toNat + j]?) →
      (∀ F_cur alen ar,
        FactorWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar
          vs.watch_vec vs.watch_stk →
        FactorWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat ar wvec' wstk') →
      (Eq (h'.At hp) ⋆ ArrSet h' watchBaseArrs vs' ⋆ R) m' → Q () m') : Q () m := by
  rcases hinv with ⟨hlo, hqq0, hhi, hlen1, hpre, hmid, hpost⟩
  have hcv := hb.cur_vars_le
  have hwv := hlen .watch_vec (by decide)
  have hwl := hlen .watch_stk (by decide)
  change vs.watch_vec.length = 4 * h.max_vars.toNat at hwv
  change vs.watch_stk.length = h.wcap.toNat at hwl
  have hwv1 : 2 * lit.toNat + 1 < vs.watch_vec.length := by omega
  have hsz_lt32 : sz - 1 < 2 ^ 32 := by
    have hlt := (vs.watch_vec[2 * lit.toNat + 1]?.getD 0#32).isLt
    change watchSize vs.watch_vec lit.toNat < 2 ^ 32 at hlt
    omega
  let wvec' := vs.watch_vec.set (2 * lit.toNat + 1) (BitVec.ofNat 32 (sz - 1))
  let wstk' := wstk1.set (off + sz - 1) 0xFFFFFFFF#32
  let h' := h.set_wusable (h.wusable + 1#64)
  have hlen' : ArrLensOk h' watchBaseArrs ((vs.set .watch_vec wvec').set .watch_stk wstk') := by
    have hcfg : h.CfgEq h' := rfl
    exact wt_arrLensOk_set
      (wt_arrLensOk_set (wt_arrLensOk_congr_hdr hcfg hlen) (by
        change wvec'.length = 4 * h'.max_vars.toNat
        simp [wvec', hwv, h', FullHdr.set_wusable]))
      (by
        change wstk'.length = h'.wcap.toNat
        simp [wstk', hlen1, hwl, h', FullHdr.set_wusable])
  have hoff_l : watchOff wvec' lit.toNat = off := by
    rw [watchOff_set_size_self, hoff]
  have hsz_l : watchSize wvec' lit.toNat = sz - 1 := by
    rw [watchSize_set_size_self hwv1, wt_bv32_ofNat hsz_lt32]
  have hoth_wv : ∀ l, l ≠ lit.toNat →
      watchOff wvec' l = watchOff vs.watch_vec l ∧
      watchSize wvec' l = watchSize vs.watch_vec l := fun l hne =>
    ⟨watchOff_set_size_other hne _, watchSize_set_size_other hne _⟩
  have hkeep : ∀ idx, idx < off ∨ off + sz ≤ idx → wstk'[idx]? = vs.watch_stk[idx]? := by
    intro idx hcond
    rcases hcond with hi | hi
    · rw [List.getElem?_set_ne (by omega)]; exact hpre idx (by omega)
    · rw [List.getElem?_set_ne (by omega)]; exact hpost idx hi
  have hpre_slice : ∀ idx, off ≤ idx → idx < q0 - 1 → wstk'[idx]? = vs.watch_stk[idx]? := by
    intro idx _ hi; rw [List.getElem?_set_ne (by omega)]; exact hpre idx hi
  have hmid_slice : ∀ idx, q0 - 1 ≤ idx → idx < off + sz - 1 →
      wstk'[idx]? = vs.watch_stk[idx + 1]? := by
    intro idx h1 h2; rw [List.getElem?_set_ne (by omega)]; exact hmid idx h1 (by omega)
  have hnosent : ∀ idx < sz - 1, wstk'[off + idx]? ≠ some 0xFFFFFFFF#32 := by
    intro idx hidx
    by_cases hlt_q : off + idx < q0 - 1
    · rw [hpre_slice (off + idx) (Nat.le_add_right _ _) hlt_q, ← hoff]
      exact hlay.no_sentinel lit.toNat hlit idx (by omega)
    · rw [hmid_slice (off + idx) (by omega) (by omega)]
      rw [show off + idx + 1 = off + (idx + 1) by omega, ← hoff]
      exact hlay.no_sentinel lit.toNat hlit (idx + 1) (by omega)
  have hlay' : WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' := by
    change WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec' wstk'
    exact watchStackLayout_shrink_slice hlay hlit hwv1 (by omega) hsz_lt32
      (by simpa [hoff, hsz] using hkeep) (by simpa [hoff] using hnosent)
  have hother_fn : ∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
      ∀ k < watchSize vs.watch_vec l,
        wstk'[watchOff vs.watch_vec l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]? := by
    intro l hl hne k hk
    by_cases hsz0 : sz = 0
    · omega
    · have hd := hlay.disjoint l lit.toNat hl hlit hne (by omega) (by rw [hsz]; omega)
      rw [hoff, hsz] at hd
      rcases hd with hd | hd
      · exact hkeep _ (Or.inl (by omega))
      · exact hkeep _ (Or.inr (by omega))
  refine hQ wvec' wstk' (h.wusable + 1#64) m hlen' hlay' (fun l hl hne => ?_)
    (fun _ => ?_) (fun F_cur alen ar hf => ?_) (funwMem_to_arrSet hm)
  · obtain ⟨ho, hs⟩ := hoth_wv l hne
    exact ⟨ho, hs, fun k hk => by rw [ho]; exact hother_fn l hl hne k hk⟩
  · refine ⟨hoff_l.trans hoff.symm, by rw [hsz_l, hsz]; omega, fun k hk => ?_⟩
    rw [hsz_l] at hk; rw [hoff_l, hoff, hsz]
    by_cases hlt_q : off + k < q0 - 1
    · exact ⟨k, by omega, hpre_slice (off + k) (Nat.le_add_right _ _) hlt_q⟩
    · have hmd := hmid_slice (off + k) (by omega) (by omega)
      rw [Nat.add_assoc] at hmd
      exact ⟨k + 1, by omega, hmd⟩
  · refine ⟨hlay', fun l hl => ?_⟩
    by_cases hll : l = lit.toNat
    · subst hll; rw [hoff_l, hsz_l]
      have hsl := hf.slices lit.toNat hlit
      rw [hoff, hsz] at hsl
      exact factorWatchSliceOk_erase1 hsl hlo hqq0 hpre_slice hmid_slice
    · obtain ⟨ho, hs⟩ := hoth_wv l hll
      rw [ho, hs]
      exact factorWatchSliceOk_relocate (hother_fn l hl hll) (hf.slices l hl)

/-- FrameCalc WP soundness proof for `kissat_factor_unwatch_large` against
`Spec.Watch.factorUnwatchLargeSpec`. -/
public theorem kissat_factor_unwatch_large_wp (Γ : Env) :
    ∀ a m Q X, factorUnwatchLargeSpec a m Q X →
      Func.wp Γ kissat_factor_unwatch_large_body a m Q X := by
  rintro ⟨hp, lit, cref, ⟨⟩⟩ m0 Q X ⟨h, vs, R, hb, hlen, hlay, hm0, hQ⟩
  have hmem0 := funwMem_of_arrSet hm0
  clear hm0
  have hmx := hb.max_vars_lt; have hwc := hb.wcap_lt; unfold dimacsBound at hmx hwc
  have hcv := hb.cur_vars_le; have hwle := hb.wlen_le
  have hwv := hlen .watch_vec (by decide); have hwl := hlen .watch_stk (by decide)
  change vs.watch_vec.length = 4 * h.max_vars.toNat at hwv
  change vs.watch_stk.length = h.wcap.toNat at hwl
  unfold Func.wp kissat_factor_unwatch_large_body
  sym =>
    fsteps_nogrp
    · ftactic => exact funw_noop hlen hlay hmem0 hQ
    · ftactic => exact funw_noop hlen hlay hmem0 hQ
    · ftactic => exact funw_noop hlen hlay hmem0 hQ
    · ftactic =>
        have hlit : lit.toNat < 2 * h.cur_vars.toNat := by bv_alg
        have hwv0 : 2 * lit.toNat < vs.watch_vec.length := by omega
        have hwv1 : 2 * lit.toNat + 1 < vs.watch_vec.length := by omega
        have hbd := hlay.bounds lit.toNat hlit
        let off := watchOff vs.watch_vec lit.toNat
        let sz := watchSize vs.watch_vec lit.toNat
        have hoff_eq : off = vs.watch_vec[2 * lit.toNat].toNat := by
          unfold off watchOff
          rw [List.getElem?_eq_getElem hwv0, Option.getD_some]
        have hsz_eq : sz = vs.watch_vec[2 * lit.toNat + 1].toNat := by
          unfold sz watchSize
          rw [List.getElem?_eq_getElem hwv1, Option.getD_some]
        have hbd_le : off + sz ≤ h.wlen.toNat := hbd
        have hsz_pos : 0 < sz := by
          have : sz ≠ 0 := fun hz => hc <| by
            apply BitVec.eq_of_toNat_eq
            rw [wt_bv32_setWidth64, ← hsz_eq, hz]
            rfl
          omega
        refine wp_join_state (ts := [i64, .bool]) (α := Nat × Bool)
          (fun st => (BitVec.ofNat 64 st.1, st.2, ()))
          (fun (q0, removed) ms => FunwMem hp h vs.watch_vec vs.watch_stk R ms ∧
            off ≤ q0 ∧ q0 ≤ off + sz ∧ (removed = true → off < q0)) ?_ ?_
        · intro _ ⟨q0, removed⟩ ms ⟨hms, hq0_ge, hq0_le, hrem⟩
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hq_lo := hrem (by assumption)
                refine wp_while_state1 (t := i64) (α := Nat × List (BitVec 32))
                  (fun st => BitVec.ofNat 64 st.1) (fun st => off + sz - st.1)
                  (fun (q, wstk1) m2 =>
                    FunwShiftInv vs.watch_stk off sz q0 q wstk1 ∧
                    FunwMem hp h vs.watch_vec wstk1 R m2) ?_ ?_
                · intro Js hJs
                  sym =>
                    fsteps
                    ftactic =>
                      exact hJs (q0, vs.watch_stk) ms
                        ⟨⟨hq_lo, Nat.le_refl _, hq0_le, rfl,
                          fun _ _ => rfl, fun _ _ _ => by omega, fun _ _ => rfl⟩, hms⟩
                · intro Js ⟨q, wstk1⟩ m2 ⟨hinv1, hm2⟩ ih
                  rw [Blocks.get_here]
                  dsimp only
                  have hq_ge : off < q := by have := hinv1.1; have := hinv1.2.1; omega
                  have hq_le : q ≤ off + sz := hinv1.2.2.1
                  have hwl1 : wstk1.length = h.wcap.toNat := hinv1.2.2.2.1.trans hwl
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hlt_q : q < off + sz := by rw [← hoff_eq, ← hsz_eq] at hc; exact hc
                        have hq_lt : q < wstk1.length := by omega
                        have hq1_lt : q - 1 < wstk1.length := by omega
                        sym =>
                          fsteps
                          ftactic =>
                            have hpk_eq := ‹_ = wstk1.set (q - 1) wstk1[q]›
                            have hm_out :=
                              ‹(Eq (h.toBytes.At hp) ⋆
                                (array (t := i32) h.watch_vec vs.watch_vec ⋆
                                  (array (t := i32) h.watch_stk _ ⋆ R))) _›
                            rw [hpk_eq] at hm_out
                            rw [show BitVec.ofNat 64 q + 1 = BitVec.ofNat 64 (q + 1) from
                              (BitVec.ofNat_add _ _).symm]
                            refine ih (q + 1, wstk1.set (q - 1) (wstk1[q]'hq_lt)) _ (by omega)
                              ⟨funw_shift_step hinv1 hlt_q hq_lt hq1_lt, ?_⟩
                            simpa only [FunwMem, sep_assoc] using hm_out
                    · ftactic =>
                        have heq_q : q = off + sz := by rw [← hoff_eq, ← hsz_eq] at hc; omega
                        subst heq_q
                        have hsz_bv : BitVec.setWidth 32
                            (BitVec.setWidth 64 vs.watch_vec[2 * lit.toNat + 1] - 1#64) =
                            BitVec.ofNat 32 (sz - 1) := by
                          apply BitVec.eq_of_toNat_eq
                          have hlt32 := vs.watch_vec[2 * lit.toNat + 1].isLt
                          simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
                          omega
                        have hidx_eq : vs.watch_vec[2 * lit.toNat + 1].toNat +
                            vs.watch_vec[2 * lit.toNat].toNat - 1 = off + sz - 1 := by omega
                        have hpk_wv := ‹_ = vs.watch_vec.set (2 * lit.toNat + 1) _›
                        have hpk_ws := ‹_ = wstk1.set _ 4294967295#32›
                        have hm_out :=
                          ‹(Eq ((h.set_wusable (h.wusable + 1#64)).toBytes.At hp) ⋆ _) _›
                        rw [hpk_wv, hpk_ws, hidx_eq, hsz_bv] at hm_out
                        refine funw_finish_post hb hlen hlay hlit rfl rfl hinv1 ?_ hQ
                        change (Eq ((h.set_wusable (h.wusable + 1#64)).At hp) ⋆
                          (array (t := i32) (h.set_wusable (h.wusable + 1#64)).watch_vec _ ⋆
                            (array (t := i32) (h.set_wusable (h.wusable + 1#64)).watch_stk _ ⋆ R)))
                          _ at hm_out
                        simpa only [FunwMem, sep_assoc] using hm_out
            · ftactic => exact funw_noop hlen hlay hms hQ
        · intro J_out hJ_out
          refine wp_while_state1 (t := i64) (α := Nat)
            (fun p => BitVec.ofNat 64 p) (fun p => off + sz - p)
            (fun p ms => FunwMem hp h vs.watch_vec vs.watch_stk R ms ∧
              off ≤ p ∧ p ≤ off + sz) ?_ ?_
          · intro J hJ
            sym =>
              fsteps
              ftactic =>
                have hoff_bv : BitVec.setWidth 64 vs.watch_vec[2 * lit.toNat] =
                    BitVec.ofNat 64 off := by
                  apply BitVec.eq_of_toNat_eq
                  rw [wt_bv32_setWidth64, wt_bv64_ofNat (by omega), ← hoff_eq]
                rw [hoff_bv]
                exact hJ off m0 ⟨hmem0, Nat.le_refl _, by omega⟩
          · intro J p ms ⟨hms, hp_ge, hp_le⟩ ih
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hp_lt : p < off + sz := by
                    rw [hoff_eq, hsz_eq]; exact ‹p < _ + _›
                  rw [show BitVec.ofNat 64 p + 1 = BitVec.ofNat 64 (p + 1) from
                    (BitVec.ofNat_add _ _).symm]
                  exact hJ_out (p + 1, true) ms ⟨hms, by omega, by omega, fun _ => by omega⟩
              · ftactic =>
                  have hp_lt : p < off + sz := by
                    rw [hoff_eq, hsz_eq]; exact ‹p < _ + _›
                  have hp_bv : (BitVec.ofNat 64 p).toNat = p := wt_bv64_ofNat (by omega)
                  have h1_bv : (1 : BitVec 64).toNat = 1 := rfl
                  rw [hp_bv, h1_bv]; omega
              · ftactic =>
                  have hp_lt : p < off + sz := by
                    rw [hoff_eq, hsz_eq]; exact ‹p < _ + _›
                  have hp_bv : (BitVec.ofNat 64 p).toNat = p := wt_bv64_ofNat (by omega)
                  have h1_bv : (1 : BitVec 64).toNat = 1 := rfl
                  refine ⟨hms, ?_, ?_⟩ <;> rw [hp_bv, h1_bv] <;> omega
              · ftactic =>
                  have hp_eq : p = off + sz := by rw [← hoff_eq, ← hsz_eq] at hc; omega
                  subst hp_eq
                  exact hJ_out (off + sz, false) ms ⟨hms, by omega, Nat.le_refl _, Bool.noConfusion⟩

end LeanQbe.T.Examples.Kissat.Proofs.Watch
