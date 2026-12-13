/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_pop_watch
public import LeanQbe.T.Examples.Kissat.Src.Watch
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Watch.BinUnwatchHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# WP Soundness Proof for `kissat_pop_watch` (`Proofs.Watch.kissat_pop_watch`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Src.Watch

/-- WP soundness proof for `kissat_pop_watch` against `Spec.Watch.popWatchSpec`. -/
public theorem kissat_pop_watch_wp (Γ : Env) :
    ∀ a m Q X, popWatchSpec a m Q X → Func.wp Γ kissat_pop_watch_body a m Q X := by
  rintro ⟨hp, lit, cnt, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hlay, hlit, hcnt0, hcnt_le, hm, hQ⟩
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
  have h2l : 2 * lit.toNat < vs.watch_vec.length := by omega
  have h2l1 : 2 * lit.toNat + 1 < vs.watch_vec.length := by omega
  let off := watchOff vs.watch_vec lit.toNat
  let sz := watchSize vs.watch_vec lit.toNat
  have hoff_eq : (vs.watch_vec[2 * lit.toNat]'h2l).toNat = off := by
    unfold off watchOff; rw [List.getElem?_eq_getElem h2l, Option.getD_some]
  have hsz_eq : (vs.watch_vec[2 * lit.toNat + 1]'h2l1).toNat = sz := by
    unfold sz watchSize; rw [List.getElem?_eq_getElem h2l1, Option.getD_some]
  have hbd : off + sz ≤ h.wlen.toNat := hlay.bounds lit.toNat hlit
  let Inv : BitVec 64 × List (BitVec 32) → Mem 64 → Prop := fun (k, wstkL) mL =>
    sz - cnt.toNat ≤ k.toNat ∧ k.toNat ≤ sz ∧
    wstkL.length = h.wcap.toNat ∧
    (∀ idx, idx < off + (sz - cnt.toNat) → wstkL[idx]? = vs.watch_stk[idx]?) ∧
    (∀ idx, off + k.toNat ≤ idx → idx < h.wcap.toNat → wstkL[idx]? = vs.watch_stk[idx]?) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk wstkL ⋆ R) mL
  unfold Func.wp kissat_pop_watch_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32))
        (fun st => st.1) (fun st => sz - st.1.toNat) Inv ?_ ?_
      · intro _ hLoop
        sym =>
          fsteps_nogrp
          ftactic =>
            have hk_eq : (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]'h2l1) -
                BitVec.setWidth 64 cnt).toNat = sz - cnt.toNat := by
              rw [← hsz_eq]; bv_alg
            exact hLoop (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]'h2l1) -
                BitVec.setWidth 64 cnt, vs.watch_stk) m
              ⟨by omega, by omega, hws_len, fun _ _ => rfl, fun _ _ _ => rfl,
                by simpa only [sep_assoc] using hm⟩
      · rintro _ ⟨k, wstkL⟩ mL ⟨hk_ge, hk_le, hwsL, hpre, hpost, hmL⟩ hLoop
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              rename_i m' pk hpk hpk_len hm'
              have hk_lt : k.toNat < sz := by
                have hcmp :
                    k.toNat < (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]'h2l1)).toNat :=
                  by assumption
                rw [wt_bv32_setWidth64, hsz_eq] at hcmp; exact hcmp
              have hk1 : (k + 1#64).toNat = k.toNat + 1 := by bv_alg
              refine hLoop (k + 1#64, pk) m' (by dsimp only; rw [hk1]; omega)
                ⟨by omega, by omega, by omega,
                  fun idx hi => by
                    rw [hpk, List.getElem?_set_ne (by omega)]; exact hpre idx hi,
                  fun idx hi1 hi2 => by
                    rw [hpk, List.getElem?_set_ne (by omega)]; exact hpost idx (by omega) hi2,
                  by simpa only [sep_assoc] using hm'⟩
          · ftactic =>
              rename_i pk hpk hpk_len _hm1 m' hm'
              have hk_eq : k.toNat = sz := by
                have hcmp :
                    (vs.watch_vec[2 * lit.toNat + 1]'h2l1).toNat ≤ k.toNat := by assumption
                omega
              have hsz_lt32 : sz - cnt.toNat < 2 ^ 32 := by
                have := (vs.watch_vec[2 * lit.toNat + 1]'h2l1).isLt; omega
              have hval_eq :
                  BitVec.setWidth 32
                    (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]'h2l1) -
                      BitVec.setWidth 64 cnt) = BitVec.ofNat 32 (sz - cnt.toNat) := by
                apply BitVec.eq_of_toNat_eq
                have hle_bv : BitVec.setWidth 64 cnt ≤
                    BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]'h2l1) := by
                  rw [BitVec.le_def, wt_bv32_setWidth64, wt_bv32_setWidth64, hsz_eq]
                  exact hcnt_le
                rw [BitVec.toNat_setWidth, BitVec.toNat_sub_of_le hle_bv,
                  wt_bv32_setWidth64, wt_bv32_setWidth64, hsz_eq, wt_bv32_ofNat hsz_lt32,
                  Nat.mod_eq_of_lt (by omega)]
              have hpk_eq : pk =
                  vs.watch_vec.set (2 * lit.toNat + 1) (BitVec.ofNat 32 (sz - cnt.toNat)) := by
                rw [hpk, hval_eq]
              let wu' := h.wusable + BitVec.setWidth 64 cnt
              let h' := h.set_wusable wu'
              have hcfg : h.CfgEq h' := rfl
              have hlen' : ArrLensOk h' watchBaseArrs
                  ((vs.set .watch_vec pk).set .watch_stk wstkL) :=
                wt_arrLensOk_set
                  (wt_arrLensOk_set (wt_arrLensOk_congr_hdr hcfg hlen)
                    (by rw [expectedArrLen_congr_hdr hcfg .watch_vec]
                        exact hpk_len.trans hwv_len))
                  (by rw [expectedArrLen_congr_hdr hcfg .watch_stk]; exact hwsL)
              have hout : ∀ idx, idx < off ∨ off + sz ≤ idx →
                  wstkL[idx]? = vs.watch_stk[idx]? := by
                intro idx hidx
                rcases hidx with hi | hi
                · exact hpre idx (by omega)
                · by_cases hwc_lt : idx < h.wcap.toNat
                  · exact hpost idx (by omega) hwc_lt
                  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
              have hns : ∀ idx < sz - cnt.toNat, wstkL[off + idx]? ≠ some 0xFFFFFFFF#32 := by
                intro idx hidx
                rw [hpre (off + idx) (by omega)]
                exact hlay.no_sentinel lit.toNat hlit idx (by omega)
              have hlay' : WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat pk wstkL := by
                rw [hpk_eq]
                exact watchStackLayout_shrink_slice hlay hlit h2l1 (Nat.sub_le _ _) hsz_lt32
                  hout hns
              have hoff_self : watchOff pk lit.toNat = off := by
                rw [hpk_eq]; exact watchOff_set_size_self _
              have hsz_self : watchSize pk lit.toNat = sz - cnt.toNat := by
                rw [hpk_eq, watchSize_set_size_self h2l1, wt_bv32_ofNat hsz_lt32]
              refine hQ pk wstkL wu' m' hlen' hlay' (fun l hl hne => ?_) hoff_self hsz_self
                (fun j hj => by rw [hoff_self]; exact hpre (off + j) (by omega)) ?_
              · have ho_eq : watchOff pk l = watchOff vs.watch_vec l := by
                  rw [hpk_eq]; exact watchOff_set_size_other hne _
                have hs_eq : watchSize pk l = watchSize vs.watch_vec l := by
                  rw [hpk_eq]; exact watchSize_set_size_other hne _
                refine ⟨ho_eq, hs_eq, fun j hj => ?_⟩
                rw [ho_eq]
                have hbd_l := hlay.bounds l hl
                by_cases hsz0 : sz = 0
                · by_cases hlt_p : watchOff vs.watch_vec l + j < off + (sz - cnt.toNat)
                  · exact hpre _ hlt_p
                  · exact hpost _ (by omega) (by omega)
                · have := hlay.disjoint l lit.toNat hl hlit hne (by omega) (by omega)
                  exact hout (watchOff vs.watch_vec l + j) (by omega)
              · rw [wt_arrSet_watchBaseArrs]
                have h1 : h'.watch_vec = h.watch_vec := rfl
                have h2 : h'.watch_stk = h.watch_stk := rfl
                have h3 : ((vs.set .watch_vec pk).set .watch_stk wstkL).watch_vec = pk := rfl
                have h4 : ((vs.set .watch_vec pk).set .watch_stk wstkL).watch_stk = wstkL := rfl
                rw [h1, h2, h3, h4]
                simpa only [sep_assoc] using hm'

end LeanQbe.T.Examples.Kissat.Proofs.Watch
