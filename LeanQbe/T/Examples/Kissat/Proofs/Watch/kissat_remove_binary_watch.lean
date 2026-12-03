/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_remove_binary_watch
public import LeanQbe.T.Examples.Kissat.Src.Watch
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Watch.BinUnwatchHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Soundness Proof for `kissat_remove_binary_watch` (`Proofs.Watch.kissat_remove_binary_watch`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Src.Watch

private theorem removeBinaryWatch_noop {h : FullHdr} {lit : BitVec 32} {vs : ArrVals}
    {hp : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hlen : ArrLensOk h watchBaseArrs vs)
    (hm : (Eq (h.toBytes.At hp) ⋆
      (array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk) ⋆ R) m)
    (hQ : ∀ (wvec' wstk' : List (BitVec 32)) (wu' : BitVec 64) (m' : Mem 64),
      have h' := h.set_wusable wu'
      have vs' := (vs.set .watch_vec wvec').set .watch_stk wstk'
      ArrLensOk h' watchBaseArrs vs' →
      (lit.toNat < 2 * h.cur_vars.toNat →
        watchOff wvec' lit.toNat = watchOff vs.watch_vec lit.toNat ∧
        watchSize wvec' lit.toNat ≤ watchSize vs.watch_vec lit.toNat) →
      (∀ l, l < 2 * h.cur_vars.toNat → l ≠ lit.toNat →
        watchOff wvec' l = watchOff vs.watch_vec l ∧
        watchSize wvec' l = watchSize vs.watch_vec l) →
      (∀ idx, idx < h.wcap.toNat →
        (lit.toNat < 2 * h.cur_vars.toNat →
          idx < watchOff vs.watch_vec lit.toNat ∨
          watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat ≤ idx) →
        wstk'[idx]? = vs.watch_stk[idx]?) →
      (∀ F_cur alen ar,
        WatchSliceOk F_cur h.cur_vars.toNat alen ar vs.watch_stk lit.toNat
          (watchOff vs.watch_vec lit.toNat) (watchSize vs.watch_vec lit.toNat) →
        WatchSliceOk F_cur h'.cur_vars.toNat alen ar wstk' lit.toNat
          (watchOff wvec' lit.toNat) (watchSize wvec' lit.toNat)) →
      (∀ F_cur alen ar,
        DenseWatchSliceOk F_cur h.cur_vars.toNat alen ar vs.watch_stk lit.toNat
          (watchOff vs.watch_vec lit.toNat) (watchSize vs.watch_vec lit.toNat) →
        DenseWatchSliceOk F_cur h'.cur_vars.toNat alen ar wstk' lit.toNat
          (watchOff wvec' lit.toNat) (watchSize wvec' lit.toNat)) →
      (WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk →
        WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk') →
      (∀ F_cur alen ar,
        ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
          vs.watch_vec vs.watch_stk →
        ModeWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat h'.dense_mode ar
          wvec' wstk') →
      (∀ F_cur alen ar,
        WatchSliceOk F_cur h.cur_vars.toNat alen ar vs.watch_stk lit.toNat
          (watchOff vs.watch_vec lit.toNat) (watchSize vs.watch_vec lit.toNat) →
        (Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' lit.toNat)
          (watchSize wvec' lit.toNat)).Sublist
          (Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec lit.toNat)
            (watchSize vs.watch_vec lit.toNat))) →
      (Eq (h'.toBytes.At hp) ⋆ ArrSet h' watchBaseArrs vs' ⋆ R) m' →
      Q PUnit.unit m') :
    Q PUnit.unit m := by
  refine hQ vs.watch_vec vs.watch_stk h.wusable m ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact wt_arrLensOk_congr_hdr (by rfl)
      (wt_arrLensOk_set (wt_arrLensOk_set hlen
        (wt_arrLensOk_get hlen (a := .watch_vec) (by decide)))
        (wt_arrLensOk_get hlen (a := .watch_stk) (by decide)))
  · intro _; exact ⟨rfl, Nat.le_refl _⟩
  · intro _ _ _; exact ⟨rfl, rfl⟩
  · intro _ _ _; rfl
  · intro _ _ _ hs; exact hs
  · intro _ _ _ hs; exact hs
  · intro hlay; exact hlay
  · intro _ _ _ hmw; exact hmw
  · intro _ _ _ _; exact .refl _
  · have hself : h.set_wusable h.wusable = h := by cases h; rfl
    rw [hself, wt_arrSet_watchBaseArrs]
    have h1 : ((vs.set .watch_vec vs.watch_vec).set .watch_stk vs.watch_stk).watch_vec =
        vs.watch_vec := rfl
    have h2 : ((vs.set .watch_vec vs.watch_vec).set .watch_stk vs.watch_stk).watch_stk =
        vs.watch_stk := rfl
    rw [h1, h2]
    exact hm

private theorem removeBinaryWatch_finish {h : FullHdr} {lit : BitVec 32} {vs : ArrVals}
    {hp : BitVec 64} {R : Mem 64 → Prop} {m' : Mem 64} {Q : Post []}
    {wvec' wstk' : List (BitVec 32)} {wu' : BitVec 64}
    {q0 : Nat} {w0 : BitVec 32}
    (hlen : ArrLensOk h watchBaseArrs vs) (hb : WatchHdrBounds h)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (h2l1 : 2 * lit.toNat + 1 < vs.watch_vec.length)
    (hbd_lit : watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat ≤ h.wlen.toNat)
    (hsz_pos : 0 < watchSize vs.watch_vec lit.toNat)
    (hq0_ge : watchOff vs.watch_vec lit.toNat ≤ q0)
    (hq0_lt : q0 < watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat)
    (hw0 : vs.watch_stk[q0]? = some w0)
    (hw0_bin : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hwvec' : wvec' = vs.watch_vec.set (2 * lit.toNat + 1)
      (BitVec.ofNat 32 (watchSize vs.watch_vec lit.toNat - 1)))
    (hwstk_len : wstk'.length = h.wcap.toNat)
    (hpre : ∀ i, watchOff vs.watch_vec lit.toNat ≤ i → i < q0 → wstk'[i]? = vs.watch_stk[i]?)
    (hsh : ∀ i, q0 ≤ i →
      i < watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat - 1 →
      wstk'[i]? = vs.watch_stk[i + 1]?)
    (hout : ∀ idx,
      (idx < watchOff vs.watch_vec lit.toNat ∨
        watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat ≤ idx) →
      wstk'[idx]? = vs.watch_stk[idx]?)
    (hm' : (Eq ((h.set_wusable wu').toBytes.At hp) ⋆
      (array (t := i32) h.watch_vec wvec' ⋆ array (t := i32) h.watch_stk wstk') ⋆ R) m')
    (hQ : ∀ (wvec' wstk' : List (BitVec 32)) (wu' : BitVec 64) (m' : Mem 64),
      have h' := h.set_wusable wu'
      have vs' := (vs.set .watch_vec wvec').set .watch_stk wstk'
      ArrLensOk h' watchBaseArrs vs' →
      (lit.toNat < 2 * h.cur_vars.toNat →
        watchOff wvec' lit.toNat = watchOff vs.watch_vec lit.toNat ∧
        watchSize wvec' lit.toNat ≤ watchSize vs.watch_vec lit.toNat) →
      (∀ l, l < 2 * h.cur_vars.toNat → l ≠ lit.toNat →
        watchOff wvec' l = watchOff vs.watch_vec l ∧
        watchSize wvec' l = watchSize vs.watch_vec l) →
      (∀ idx, idx < h.wcap.toNat →
        (lit.toNat < 2 * h.cur_vars.toNat →
          idx < watchOff vs.watch_vec lit.toNat ∨
          watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat ≤ idx) →
        wstk'[idx]? = vs.watch_stk[idx]?) →
      (∀ F_cur alen ar,
        WatchSliceOk F_cur h.cur_vars.toNat alen ar vs.watch_stk lit.toNat
          (watchOff vs.watch_vec lit.toNat) (watchSize vs.watch_vec lit.toNat) →
        WatchSliceOk F_cur h'.cur_vars.toNat alen ar wstk' lit.toNat
          (watchOff wvec' lit.toNat) (watchSize wvec' lit.toNat)) →
      (∀ F_cur alen ar,
        DenseWatchSliceOk F_cur h.cur_vars.toNat alen ar vs.watch_stk lit.toNat
          (watchOff vs.watch_vec lit.toNat) (watchSize vs.watch_vec lit.toNat) →
        DenseWatchSliceOk F_cur h'.cur_vars.toNat alen ar wstk' lit.toNat
          (watchOff wvec' lit.toNat) (watchSize wvec' lit.toNat)) →
      (WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk →
        WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk') →
      (∀ F_cur alen ar,
        ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
          vs.watch_vec vs.watch_stk →
        ModeWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat h'.dense_mode ar
          wvec' wstk') →
      (∀ F_cur alen ar,
        WatchSliceOk F_cur h.cur_vars.toNat alen ar vs.watch_stk lit.toNat
          (watchOff vs.watch_vec lit.toNat) (watchSize vs.watch_vec lit.toNat) →
        (Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' lit.toNat)
          (watchSize wvec' lit.toNat)).Sublist
          (Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec lit.toNat)
            (watchSize vs.watch_vec lit.toNat))) →
      (Eq (h'.toBytes.At hp) ⋆ ArrSet h' watchBaseArrs vs' ⋆ R) m' →
      Q PUnit.unit m') :
    Q PUnit.unit m' := by
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat :=
    wt_arrLensOk_get hlen (a := .watch_vec) (by decide)
  have hwv_len0 : vs.watch_vec.length = expectedArrLen h .watch_vec :=
    wt_arrLensOk_get hlen (a := .watch_vec) (by decide)
  have hcv := hb.cur_vars_le
  have hmv := hb.max_vars_lt
  unfold dimacsBound at hmv
  have hsz_eq' : watchSize vs.watch_vec lit.toNat =
      (vs.watch_vec[2 * lit.toNat + 1]'h2l1).toNat := by
    unfold watchSize; rw [List.getElem?_eq_getElem h2l1, Option.getD_some]
  have hoff_self : watchOff wvec' lit.toNat = watchOff vs.watch_vec lit.toNat := by
    rw [hwvec']; exact watchOff_set_size_self _
  have hsz_self : watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat - 1 := by
    rw [hwvec', watchSize_set_size_self h2l1]
    exact wt_bv32_ofNat (by have := (vs.watch_vec[2 * lit.toNat + 1]'h2l1).isLt; omega)
  have hwvec_len' : wvec'.length = expectedArrLen h .watch_vec := by
    rw [hwvec']; simpa only [List.length_set] using hwv_len0
  have hwstk_len' : wstk'.length = expectedArrLen h .watch_stk := hwstk_len
  have hlay_fn : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk →
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec' wstk' := by
    intro hlay
    rw [hwvec']
    refine watchStackLayout_shrink_slice hlay hlit h2l1 (by omega)
      (by have := (vs.watch_vec[2 * lit.toNat + 1]'h2l1).isLt; omega) hout ?_
    intro idx hidx
    by_cases hiq : watchOff vs.watch_vec lit.toNat + idx < q0
    · rw [hpre _ (by omega) hiq]
      exact hlay.no_sentinel lit.toNat hlit idx (by omega)
    · rw [hsh _ (by omega) (by omega)]
      exact hlay.no_sentinel lit.toNat hlit (idx + 1) (by omega)
  refine hQ wvec' wstk' wu' m' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact wt_arrLensOk_congr_hdr (by rfl)
      (wt_arrLensOk_set (wt_arrLensOk_set hlen hwvec_len') hwstk_len')
  · intro _; exact ⟨hoff_self, by rw [hsz_self]; omega⟩
  · intro l hl hne; rw [hwvec']
    exact ⟨watchOff_set_size_other hne _, watchSize_set_size_other hne _⟩
  · intro idx hidx hid; exact hout idx (hid hlit)
  · intro F_cur alen ar hs
    rw [hoff_self, hsz_self]
    exact watchSliceOk_erase1 hq0_ge hq0_lt hw0 hw0_bin hpre hsh hs
  · intro F_cur alen ar hds
    rw [hoff_self, hsz_self]
    exact denseWatchSliceOk_erase1 hq0_ge hq0_lt hw0 hw0_bin hpre hsh hds
  · exact hlay_fn
  · intro F_cur alen ar hmw
    rw [hwvec']
    exact wt_modeWatchesInv_erase_slice hlit h2l1 hbd_lit (by omega) hout
      (fun hlay => by rw [← hwvec']; exact hlay_fn hlay)
      (fun _ _ _ hs => watchSliceOk_erase1 hq0_ge hq0_lt hw0 hw0_bin hpre hsh hs)
      (fun _ _ _ hds => denseWatchSliceOk_erase1 hq0_ge hq0_lt hw0 hw0_bin hpre hsh hds)
      hmw
  · intro F_cur alen ar hs
    rw [hoff_self, hsz_self, arenaWatchLargePairs_erase1 hq0_ge hq0_lt hw0 hw0_bin hpre hsh hs]
    exact .refl _
  · rw [wt_arrSet_watchBaseArrs]
    have h1 : (h.set_wusable wu').watch_vec = h.watch_vec := rfl
    have h2 : (h.set_wusable wu').watch_stk = h.watch_stk := rfl
    have h3 : ((vs.set .watch_vec wvec').set .watch_stk wstk').watch_vec = wvec' := rfl
    have h4 : ((vs.set .watch_vec wvec').set .watch_stk wstk').watch_stk = wstk' := rfl
    rw [h1, h2, h3, h4]
    exact hm'

/-- WP soundness proof for `kissat_remove_binary_watch` against
`Spec.Watch.removeBinaryWatchSpec`. -/
public theorem kissat_remove_binary_watch_wp (Γ : Env) :
    ∀ a m Q X, removeBinaryWatchSpec a m Q X →
      Func.wp Γ kissat_remove_binary_watch_body a m Q X := by
  rintro ⟨hp, lit, other, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hbd, hm, hQ⟩
  rw [wt_arrSet_watchBaseArrs] at hm
  have hmv := hb.max_vars_lt
  have hwc := hb.wcap_lt
  unfold dimacsBound at hmv hwc
  have hcv := hb.cur_vars_le
  have hwl := hb.wlen_le
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat :=
    wt_arrLensOk_get hlen (a := .watch_vec) (by decide)
  have hws_len : vs.watch_stk.length = h.wcap.toNat :=
    wt_arrLensOk_get hlen (a := .watch_stk) (by decide)
  unfold Func.wp kissat_remove_binary_watch_body
  sym =>
    fsteps_nogrp
    · ftactic => exact removeBinaryWatch_noop hlen hm hQ
    · ftactic => exact removeBinaryWatch_noop hlen hm hQ
    · ftactic =>
        have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := by assumption
        have h2l : 2 * lit.toNat < vs.watch_vec.length := by omega
        have h2l1 : 2 * lit.toNat + 1 < vs.watch_vec.length := by omega
        let off := watchOff vs.watch_vec lit.toNat
        let sz := watchSize vs.watch_vec lit.toNat
        have hoff_eq : (vs.watch_vec[2 * lit.toNat]'h2l).toNat = off := by
          unfold off watchOff; rw [List.getElem?_eq_getElem h2l, Option.getD_some]
        have hsz_eq : (vs.watch_vec[2 * lit.toNat + 1]'h2l1).toNat = sz := by
          unfold sz watchSize; rw [List.getElem?_eq_getElem h2l1, Option.getD_some]
        have hsz_pos : 0 < sz := by
          have hc : ¬(BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]'h2l1) = 0#64) := by
            assumption
          apply Classical.byContradiction
          intro h0
          apply hc; apply BitVec.eq_of_toNat_eq
          rw [wt_bv32_setWidth64, hsz_eq]; simp [show sz = 0 by omega]
        have hbd_lit : off + sz ≤ h.wlen.toNat := hbd hlit_lt
        refine wp_join_group (fun (q, rem, _) m' =>
          m' = m ∧
          (rem = true →
            off < q.toNat ∧ q.toNat ≤ off + sz ∧
            ((vs.watch_stk[q.toNat - 1]?.getD 0#32) &&& 0x80000000#32) ≠ 0#32)) ?_ ?_
        · rintro J ⟨q, rem, _⟩ m' ⟨hm'_eq, hrem⟩
          rw [hm'_eq]; clear hm'_eq m'
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hrem_t : rem = true := by assumption
                obtain ⟨hq_gt, hq_le, hq_bin⟩ := hrem hrem_t
                let q0 := q.toNat - 1
                have hq0_ge : off ≤ q0 := by omega
                have hq0_lt : q0 < off + sz := by omega
                have hw0_bin : ((vs.watch_stk[q0]'(by omega)) &&& 0x80000000#32) ≠ 0#32 := by
                  have hge := List.getElem?_eq_getElem (l := vs.watch_stk) (i := q0) (by omega)
                  dsimp only [q0] at hge ⊢
                  rw [hge, Option.getD_some] at hq_bin
                  exact hq_bin
                have hend_bv :
                    (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat]'h2l) +
                      BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]'h2l1)).toNat =
                    off + sz := by
                  rw [BitVec.toNat_add, wt_bv32_setWidth64, wt_bv32_setWidth64,
                    hoff_eq, hsz_eq, Nat.mod_eq_of_lt (by omega)]
                have hend_eq :
                    BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat]'h2l) +
                      BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]'h2l1) =
                    BitVec.ofNat 64 (off + sz) :=
                  BitVec.eq_of_toNat_eq (by rw [hend_bv, wt_bv64_ofNat (by omega)])
                refine wp_while_state1 (fun (x : Tup Val [i64]) => x.1)
                  (fun (p, _) => off + sz - p.toNat)
                  (fun (p, _) m'' => ∃ wstkL : List (BitVec 32),
                    wstkL.length = h.wcap.toNat ∧ q0 + 1 ≤ p.toNat ∧ p.toNat ≤ off + sz ∧
                    (∀ i, i < h.wcap.toNat → (i < q0 ∨ p.toNat - 1 ≤ i) →
                      wstkL[i]? = vs.watch_stk[i]?) ∧
                    (∀ i, q0 ≤ i → i < p.toNat - 1 → wstkL[i]? = vs.watch_stk[i + 1]?) ∧
                    (Eq (h.toBytes.At hp) ⋆
                      (array (t := i32) h.watch_vec vs.watch_vec ⋆
                        array (t := i32) h.watch_stk wstkL) ⋆ R) m'')
                  ?_ ?_
                · intro L hL
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact hL (q, PUnit.unit) m ⟨vs.watch_stk, hws_len, by omega, hq_le,
                        fun _ _ _ => rfl, fun _ h1 h2 => by omega, hm⟩
                · rintro L ⟨p, _⟩ m'' ⟨wstkL, hL_len, hp_ge, hp_le, hL_out, hL_sh, hm''⟩ hL
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hc_p : p.toNat < (vs.watch_vec[2 * lit.toNat]'h2l).toNat +
                            (vs.watch_vec[2 * lit.toNat + 1]'h2l1).toNat := by assumption
                        rename_i pk hpk _hpk_len hm_fin
                        rw [hoff_eq, hsz_eq] at hc_p
                        have hp_lt : p.toNat < off + sz := hc_p
                        have hp1_nat : (p + 1 : BitVec 64).toNat = p.toNat + 1 := by bv_omega
                        have hv_eq : wstkL[p.toNat]'(by omega) =
                            vs.watch_stk[p.toNat]'(by omega) := by
                          have he := hL_out p.toNat (by omega) (Or.inr (by omega))
                          rw [List.getElem?_eq_getElem (by omega),
                            List.getElem?_eq_getElem (by omega)] at he
                          exact Option.some.inj he
                        refine hL (p + 1, PUnit.unit) _ (by dsimp only; rw [hp1_nat]; omega)
                          ⟨pk, by rw [hpk, List.length_set]; exact hL_len,
                            by rw [hp1_nat]; omega, by rw [hp1_nat]; omega, ?_, ?_, ?_⟩
                        · intro i hi hio
                          rw [hp1_nat, Nat.add_sub_cancel] at hio
                          rw [hpk, List.getElem?_set_ne (by omega)]
                          exact hL_out i hi (by
                            rcases hio with h1 | h2; exact Or.inl h1; exact Or.inr (by omega))
                        · intro i h1 h2
                          rw [hp1_nat, Nat.add_sub_cancel] at h2
                          by_cases hie : i = p.toNat - 1
                          · subst hie
                            rw [hpk, List.getElem?_set_self (by omega), hv_eq,
                              List.getElem?_eq_getElem (by omega)]
                            have hp1_eq : p.toNat - 1 + 1 = p.toNat := by omega
                            simp only [hp1_eq]
                          · rw [hpk, List.getElem?_set_ne (Ne.symm hie)]
                            exact hL_sh i h1 (by omega)
                        · simpa only [sep_assoc] using hm_fin
                    · ftactic =>
                        have hc_ge : (vs.watch_vec[2 * lit.toNat]'h2l).toNat +
                            (vs.watch_vec[2 * lit.toNat + 1]'h2l1).toNat ≤ p.toNat := by
                          assumption
                        rename_i pk1 hpk1 _l1 _hm1 _m2 pk2 hpk2 _l2 _hm2 _m3 hm3
                        rw [hoff_eq, hsz_eq] at hc_ge
                        have hp_eq : p.toNat = off + sz := by omega
                        have hsz_m1 : BitVec.setWidth 32
                            (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]'h2l1) - 1#64) =
                            BitVec.ofNat 32 (sz - 1) := by
                          apply BitVec.eq_of_toNat_eq
                          have := (vs.watch_vec[2 * lit.toNat + 1]'h2l1).isLt
                          rw [wt_bv64_setWidth32 (by bv_omega), wt_bv32_ofNat (by omega)]
                          bv_omega
                        let wstk' := wstkL.set (off + sz - 1) 0xFFFFFFFF#32
                        let wvec' := vs.watch_vec.set (2 * lit.toNat + 1)
                          (BitVec.ofNat 32 (sz - 1))
                        have hpk1_eq : pk1 = wstk' := by
                          rw [hpk1]; congr 1; rw [hoff_eq, hsz_eq]; omega
                        have hpk2_eq : pk2 = wvec' := by
                          rw [hpk2, hsz_m1]
                        refine removeBinaryWatch_finish
                          (wvec' := wvec') (wstk' := wstk') (wu' := h.wusable + 1#64)
                          hlen hb hlit_lt h2l1 hbd_lit hsz_pos
                          hq0_ge hq0_lt (List.getElem?_eq_getElem (by omega)) hw0_bin rfl
                          (by dsimp only [wstk']; rw [List.length_set]; exact hL_len) ?_ ?_ ?_ ?_ hQ
                        · intro i h1 h2
                          dsimp only [wstk']
                          rw [List.getElem?_set_ne (by omega)]
                          exact hL_out i (by omega) (Or.inl h2)
                        · intro i h1 h2
                          dsimp only [wstk']
                          rw [List.getElem?_set_ne (by omega)]
                          exact hL_sh i h1 (by omega)
                        · intro idx hid
                          by_cases hidx : idx < h.wcap.toNat
                          · dsimp only [wstk']
                            rw [List.getElem?_set_ne (by omega)]
                            exact hL_out idx hidx (by
                              rcases hid with h1 | h2
                              · exact Or.inl (by omega)
                              · exact Or.inr (by omega))
                          · dsimp only [wstk']
                            rw [List.getElem?_eq_none (by rw [List.length_set, hL_len]; omega),
                              List.getElem?_eq_none (by omega)]
                        · rw [hpk1_eq, hpk2_eq] at hm3
                          simpa only [sep_assoc] using hm3
            · ftactic => exact removeBinaryWatch_noop hlen hm hQ
        · intro Js hJ
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_while_state1 (fun (x : Tup Val [i64]) => x.1)
                (fun (p, _) => off + sz - p.toNat)
                (fun (p, _) m' => m' = m ∧ off ≤ p.toNat ∧ p.toNat ≤ off + sz) ?_ ?_
              · intro L hL
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact hL (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat]'h2l),
                      PUnit.unit) m ⟨rfl, by rw [wt_bv32_setWidth64, hoff_eq]; exact Nat.le_refl _,
                        by rw [wt_bv32_setWidth64, hoff_eq]; omega⟩
              · rintro L ⟨p, _⟩ m' ⟨hm'_eq, hp_ge, hp_le⟩ hL
                rw [hm'_eq]; clear hm'_eq m'
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hp_lt : p.toNat < off + sz := by
                        have hc : p.toNat < (vs.watch_vec[2 * lit.toNat]'h2l).toNat +
                            (vs.watch_vec[2 * lit.toNat + 1]'h2l1).toNat := by assumption
                        rw [hoff_eq, hsz_eq] at hc; exact hc
                      have hp1_nat : (p + 1 : BitVec 64).toNat = p.toNat + 1 := by bv_omega
                      refine wp_join_group (fun (p2, _b, _) m2 =>
                        m2 = m ∧ p.toNat < p2.toNat ∧ p2.toNat ≤ off + sz) ?_ ?_
                      · rintro J2 ⟨p2, _b, _⟩ m2 ⟨hm2_eq, hlt2, hle2⟩
                        rw [hm2_eq]; clear hm2_eq m2
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact hL (p2, PUnit.unit) m (by dsimp only; omega)
                              ⟨rfl, by omega, hle2⟩
                      · intro J2 hJ2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hbin : (vs.watch_stk[p.toNat]'(by omega) &&&
                                  0x80000000#32) ≠ 0#32 := by assumption
                              refine ⟨rfl, fun _ => ⟨by rw [hp1_nat]; omega,
                                by rw [hp1_nat]; omega, ?_⟩⟩
                              rw [hp1_nat, Nat.add_sub_cancel, List.getElem?_eq_getElem (by omega),
                                Option.getD_some]
                              exact hbin
                          · ftactic =>
                              refine ⟨rfl, by rw [hp1_nat]; omega, by rw [hp1_nat]; omega⟩
                          · ftactic =>
                              refine wp_join_group (fun (p3, _) m3 =>
                                m3 = m ∧ p.toNat < p3.toNat ∧ p3.toNat ≤ off + sz) ?_ ?_
                              · rintro J3 ⟨p3, _⟩ m3 ⟨hm3_eq, hlt3, hle3⟩
                                rw [hm3_eq]; clear hm3_eq m3
                                rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fsteps_nogrp
                                  ftactic => exact ⟨rfl, hlt3, hle3⟩
                              · intro J3 hJ3
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hp2_nat : ((p + 1 : BitVec 64) + 1 : BitVec 64).toNat =
                                          p.toNat + 2 := by bv_omega
                                      have hc : p.toNat + 1 <
                                          (vs.watch_vec[2 * lit.toNat]'h2l).toNat +
                                          (vs.watch_vec[2 * lit.toNat + 1]'h2l1).toNat := by
                                        assumption
                                      rw [hoff_eq, hsz_eq] at hc
                                      exact ⟨rfl, by rw [hp2_nat]; omega, by rw [hp2_nat]; omega⟩
                                  · ftactic =>
                                      exact ⟨rfl, by rw [hp1_nat]; omega, by rw [hp1_nat]; omega⟩
                  · ftactic => exact ⟨rfl, fun h => by cases h⟩

end LeanQbe.T.Examples.Kissat.Proofs.Watch
