/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_delete_binary
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_remove_binary_watch
public import LeanQbe.T.Examples.Kissat.Src.Watch
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Watch.BinUnwatchHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Watch.Deps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Soundness Proof for `kissat_delete_binary` (`Proofs.Watch.kissat_delete_binary`)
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

private theorem wt_delBin_hdr_set (h : FullHdr) (wu1 wu2 nb' : BitVec 64) :
    ((h.set_wusable wu1).set_wusable wu2).set_num_binary nb' = deleteBinaryHdr h wu2 nb' := by
  cases h; rfl

private theorem wt_delBin_hdr_noop (h : FullHdr) (wu1 wu2 : BitVec 64) :
    (h.set_wusable wu1).set_wusable wu2 = deleteBinaryHdr h wu2 h.num_binary := by
  cases h; rfl

/-- WP soundness proof for `kissat_delete_binary` against `Spec.Watch.deleteBinarySpec`. -/
public theorem kissat_delete_binary_wp (Γ : Env)
    (hRem : Γ.Has "kissat_remove_binary_watch" removeBinaryWatchSpec) :
    ∀ a m Q X, deleteBinarySpec a m Q X → Func.wp Γ kissat_delete_binary_body a m Q X := by
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hlay, ha_lt, hb_lt, hm, hQ⟩
  rw [wt_arrSet_deleteBinaryArrs] at hm
  have hcall : Γ.Has "kissat_remove_binary_watch" removeBinaryWatchDelBinSpec :=
    Env.Has.of_le hRem removeBinaryWatchSpec_to_delBin
  unfold Func.wp kissat_delete_binary_body
  refine ⟨fun _ m1 => ∃ wvec1 wstk1 wu1,
    have h1 := h.set_wusable wu1
    have vs1 := ((vs.set .watch_vec wvec1).set .watch_stk wstk1)
    ArrLensOk h1 deleteBinaryArrs vs1 ∧
    WatchStackLayout h1.cur_vars.toNat h1.wlen.toNat wvec1 wstk1 ∧
    (∀ F_cur alen ar,
      ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
        vs.watch_vec vs.watch_stk →
      ModeWatchesInv F_cur h1.cur_vars.toNat alen h1.wlen.toNat h1.dense_mode ar
        wvec1 wstk1) ∧
    (Eq (h1.toBytes.At hp) ⋆
      (array (t := i32) h1.flags vs1.flags ⋆
        array (t := i32) h1.watch_vec wvec1 ⋆
        array (t := i32) h1.watch_stk wstk1) ⋆ R) m1,
    X, hcall (hp, a, b, PUnit.unit) m _ X ?_, ?_, fun _ _ _ _ h => h⟩
  · refine ⟨h, vs, R, hb, hlen, hlay.bounds a.toNat, ?_, ?_⟩
    · rw [wt_arrSet_deleteBinaryArrs]; exact hm
    · intro wvec1 wstk1 wu1 m1 _h1 _vs1 hlen1 hlay1_fn hmw1 hm1
      rw [wt_arrSet_deleteBinaryArrs] at hm1
      exact ⟨wvec1, wstk1, wu1, hlen1, hlay1_fn hlay, hmw1, hm1⟩
  · rintro ⟨⟩ m1 ⟨wvec1, wstk1, wu1, hlen1, hlay1, hmw1, hm1⟩
    let h1 := h.set_wusable wu1
    let vs1 := (vs.set .watch_vec wvec1).set .watch_stk wstk1
    have hb1 : WatchHdrBounds h1 := ⟨hb.max_vars_lt, hb.wcap_lt, hb.cur_vars_le, hb.wlen_le⟩
    refine ⟨fun _ m2 => ∃ wvec2 wstk2 wu2,
      have h2 := h1.set_wusable wu2
      have vs2 := (vs1.set .watch_vec wvec2).set .watch_stk wstk2
      ArrLensOk h2 deleteBinaryArrs vs2 ∧
      WatchStackLayout h2.cur_vars.toNat h2.wlen.toNat wvec2 wstk2 ∧
      (∀ F_cur alen ar,
        ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
          vs.watch_vec vs.watch_stk →
        ModeWatchesInv F_cur h2.cur_vars.toNat alen h2.wlen.toNat h2.dense_mode ar
          wvec2 wstk2) ∧
      (Eq (h2.toBytes.At hp) ⋆
        (array (t := i32) h2.flags vs2.flags ⋆
          array (t := i32) h2.watch_vec wvec2 ⋆
          array (t := i32) h2.watch_stk wstk2) ⋆ R) m2,
      X, hcall (hp, b, a, PUnit.unit) m1 _ X ?_, ?_, fun _ _ _ _ h => h⟩
    · refine ⟨h1, vs1, R, hb1, hlen1, hlay1.bounds b.toNat, ?_, ?_⟩
      · rw [wt_arrSet_deleteBinaryArrs]; exact hm1
      · intro wvec2 wstk2 wu2 m2 _h2 _vs2 hlen2 hlay2_fn hmw2 hm2
        rw [wt_arrSet_deleteBinaryArrs] at hm2
        refine ⟨wvec2, wstk2, wu2, hlen2, hlay2_fn hlay1, ?_, hm2⟩
        intro F_cur alen ar hmw0
        exact hmw2 F_cur alen ar (hmw1 F_cur alen ar hmw0)
    · rintro ⟨⟩ m2 ⟨wvec2, wstk2, wu2, hlen2, hlay2, hmw2, hm2⟩
      let h2 := h1.set_wusable wu2
      let vs2 := (vs1.set .watch_vec wvec2).set .watch_stk wstk2
      have hfl_len : vs.flags.length = h.max_vars.toNat :=
        wt_arrLensOk_get hlen (a := .flags) (by decide)
      have hfl2_eq : h2.flags = h.flags := rfl
      have hvsfl2_eq : vs2.flags = vs.flags := rfl
      rw [hfl2_eq, hvsfl2_eq] at hm2
      have hmv := hb.max_vars_lt
      unfold dimacsBound at hmv
      have ha_idx : (a >>> (1 : BitVec 32)).toNat < vs.flags.length := by
        rw [hfl_len, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
          show (1 : BitVec 32).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow]
        omega
      have ha_idx' : (a >>> (1 : Nat)).toNat < vs.flags.length := by
        rw [hfl_len, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        omega
      have hb_idx : (b >>> (1 : BitVec 32)).toNat < vs.flags.length := by
        rw [hfl_len, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
          show (1 : BitVec 32).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow]
        omega
      have hb_idx' : (b >>> (1 : Nat)).toNat < vs.flags.length := by
        rw [hfl_len, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        omega
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_group (fun _ m' => m' = m2) ?_ ?_
          · rintro J ⟨_maskA, _⟩ m' hm'_eq
            rw [hm'_eq]; clear hm'_eq m'
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              ftactic =>
                rename_i m3 pk1 hpk1 _l1 hm3
                refine wp_join_group (fun _ m' => m' = m3) ?_ ?_
                · rintro J₂ ⟨_maskB, _⟩ m' hm'_eq
                  rw [hm'_eq]; clear hm'_eq m'
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i m4 pk2 hpk2 _l2 hm4
                      refine wp_join_group (fun _ m' => ∃ nb' : BitVec 64,
                        (Eq ((deleteBinaryHdr h wu2 nb').toBytes.At hp) ⋆
                          (array (t := i32) h.flags pk2 ⋆
                            array (t := i32) h.watch_vec wvec2 ⋆
                            array (t := i32) h.watch_stk wstk2) ⋆ R) m') ?_ ?_
                      · rintro J₃ _ m' ⟨nb', hm'⟩
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            have hlen_fin : ArrLensOk (deleteBinaryHdr h wu2 nb')
                                deleteBinaryArrs
                                (((vs.set .flags pk2).set .watch_vec wvec2).set
                                  .watch_stk wstk2) := by
                              have hwv2 : wvec2.length = expectedArrLen h .watch_vec :=
                                wt_arrLensOk_get hlen2 (a := .watch_vec) (by decide)
                              have hws2 : wstk2.length = expectedArrLen h .watch_stk :=
                                wt_arrLensOk_get hlen2 (a := .watch_stk) (by decide)
                              have hpk2_len : pk2.length = expectedArrLen h .flags := by
                                rw [hpk2, List.length_set, hpk1, List.length_set]
                                exact wt_arrLensOk_get hlen (a := .flags) (by decide)
                              exact wt_arrLensOk_congr_hdr (wt_deleteBinaryHdr_cfgEq h wu2 nb')
                                (wt_arrLensOk_set (wt_arrLensOk_set (wt_arrLensOk_set hlen
                                  hpk2_len) hwv2) hws2)
                            have h1 : (deleteBinaryHdr h wu2 nb').cur_vars = h.cur_vars := rfl
                            have h2' : (deleteBinaryHdr h wu2 nb').wlen = h.wlen := rfl
                            have h3 : (deleteBinaryHdr h wu2 nb').dense_mode = h.dense_mode := rfl
                            refine hQ pk2 wvec2 wstk2 wu2 nb' m' hlen_fin
                              (by rw [h1, h2']; exact hlay2)
                              (fun F_cur alen ar hmw0 => by
                                rw [h1, h2', h3]; exact hmw2 F_cur alen ar hmw0) ?_
                            rw [wt_arrSet_deleteBinaryArrs]
                            have hf1 : (deleteBinaryHdr h wu2 nb').flags = h.flags := rfl
                            have hf2 : (deleteBinaryHdr h wu2 nb').watch_vec = h.watch_vec := rfl
                            have hf3 : (deleteBinaryHdr h wu2 nb').watch_stk = h.watch_stk := rfl
                            have hv1 : (((vs.set .flags pk2).set .watch_vec wvec2).set
                                .watch_stk wstk2).flags = pk2 := rfl
                            have hv2 : (((vs.set .flags pk2).set .watch_vec wvec2).set
                                .watch_stk wstk2).watch_vec = wvec2 := rfl
                            have hv3 : (((vs.set .flags pk2).set .watch_vec wvec2).set
                                .watch_stk wstk2).watch_stk = wstk2 := rfl
                            rw [hf1, hf2, hf3, hv1, hv2, hv3]
                            exact hm'
                      · intro J₃ hJ₃
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              rename_i hm5
                              have hwv_h : (h1.set_wusable wu2).watch_vec = h.watch_vec := rfl
                              have hws_h : (h1.set_wusable wu2).watch_stk = h.watch_stk := rfl
                              dsimp only [h1] at hm5
                              rw [hwv_h, hws_h, wt_delBin_hdr_set h wu1 wu2] at hm5
                              refine ⟨h.num_binary - 1#64, ?_⟩
                              simpa only [sep_assoc] using hm5
                          · ftactic =>
                              have hwv_h : (h1.set_wusable wu2).watch_vec = h.watch_vec := rfl
                              have hws_h : (h1.set_wusable wu2).watch_stk = h.watch_stk := rfl
                              dsimp only [h1] at hm4
                              rw [hwv_h, hws_h, wt_delBin_hdr_noop h wu1 wu2] at hm4
                              refine ⟨h.num_binary, ?_⟩
                              simpa only [sep_assoc] using hm4
                · intro J₂ hJ₂
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact rfl
                    · ftactic => exact rfl
          · intro J hJ
            sym =>
              fsteps_nogrp
              · ftactic => exact rfl
              · ftactic => exact rfl

end LeanQbe.T.Examples.Kissat.Proofs.Watch
