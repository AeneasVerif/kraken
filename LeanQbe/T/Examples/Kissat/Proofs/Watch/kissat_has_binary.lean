/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_has_binary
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
# Soundness Proof for `kissat_has_binary` (`Proofs.Watch.kissat_has_binary`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Src.Watch

/-- WP soundness proof for `kissat_has_binary` against `Spec.Watch.hasBinarySpec`. -/
public theorem kissat_has_binary_wp (Γ : Env) :
    ∀ a m Q X, hasBinarySpec a m Q X → Func.wp Γ kissat_has_binary_body a m Q X := by
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X ⟨h, F_cur, alen, ar, vs, R, hb, hlen, hmw, hm, hQ⟩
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
  unfold Func.wp kissat_has_binary_body
  sym =>
    fsteps_nogrp
    · ftactic => intro hf; cases hf
    · ftactic => intro hf; cases hf
    · ftactic => intro hf; cases hf
    · ftactic => intro hf; cases hf
    · ftactic =>
        have ha_nat : a.toNat < 2 * h.cur_vars.toNat := by assumption
        have hb_nat : b.toNat < 2 * h.cur_vars.toNat := by assumption
        have ha_ne : a ≠ b := by assumption
        have ha_neq : a ≠ b ^^^ 1#32 := by assumption
        have h2a1 : 2 * a.toNat + 1 < vs.watch_vec.length := by omega
        have h2b1 : 2 * b.toNat + 1 < vs.watch_vec.length := by omega
        refine wp_join_group (fun (src, _) m' =>
          m' = m ∧
          ((vs.watch_vec[2 * a.toNat + 1].toNat ≤ vs.watch_vec[2 * b.toNat + 1].toNat →
              src = a) ∧
           (vs.watch_vec[2 * b.toNat + 1].toNat < vs.watch_vec[2 * a.toNat + 1].toNat →
              src = b))) ?_ ?_
        · rintro J ⟨src, _⟩ m' ⟨hm'_eq, hsrc_eq⟩
          rw [hm'_eq]; clear hm'_eq m'
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (fun (tgt, _) m'' =>
                m'' = m ∧ ((src = a ∧ tgt = b) ∨ (src = b ∧ tgt = a))) ?_ ?_
              · rintro J₂ ⟨tgt, _⟩ m'' ⟨hm''_eq, hpair⟩
                rw [hm''_eq]; clear hm''_eq m''
                rw [Blocks.get_here]; dsimp only
                have hsrc_lt : src.toNat < 2 * h.cur_vars.toNat := by
                  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
                have h2s : 2 * src.toNat < vs.watch_vec.length := by omega
                have h2s1 : 2 * src.toNat + 1 < vs.watch_vec.length := by omega
                let off := watchOff vs.watch_vec src.toNat
                let sz := watchSize vs.watch_vec src.toNat
                have hoff_eq : (vs.watch_vec[2 * src.toNat]'h2s).toNat = off := by
                  unfold off watchOff; rw [List.getElem?_eq_getElem h2s, Option.getD_some]
                have hsz_eq : (vs.watch_vec[2 * src.toNat + 1]'h2s1).toNat = sz := by
                  unfold sz watchSize; rw [List.getElem?_eq_getElem h2s1, Option.getD_some]
                have hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat
                    vs.watch_vec vs.watch_stk := by
                  by_cases hdm : h.dense_mode = 0#64 <;>
                    simp only [ModeWatchesInv, hdm, ↓reduceIte] at hmw
                  · exact hmw.layout
                  · exact hmw.layout
                have hbd : off + sz ≤ h.wlen.toNat := hlay.bounds src.toNat hsrc_lt
                have hslice : WatchSliceOk F_cur h.cur_vars.toNat alen ar vs.watch_stk
                    src.toNat off sz := by
                  by_cases hdm : h.dense_mode = 0#64 <;>
                    simp only [ModeWatchesInv, hdm, ↓reduceIte] at hmw
                  · exact hmw.slices src.toNat hsrc_lt
                  · exact denseWatchSliceOk_to_watchSliceOk (hmw.slices src.toNat hsrc_lt)
                have hend_bv :
                    (BitVec.setWidth 64 (vs.watch_vec[2 * src.toNat]'h2s) +
                      BitVec.setWidth 64 (vs.watch_vec[2 * src.toNat + 1]'h2s1)).toNat =
                    off + sz := by
                  rw [BitVec.toNat_add, wt_bv32_setWidth64, wt_bv32_setWidth64,
                    hoff_eq, hsz_eq, Nat.mod_eq_of_lt (by omega)]
                have hend_eq :
                    BitVec.setWidth 64 (vs.watch_vec[2 * src.toNat]'h2s) +
                      BitVec.setWidth 64 (vs.watch_vec[2 * src.toNat + 1]'h2s1) =
                    BitVec.ofNat 64 (off + sz) :=
                  BitVec.eq_of_toNat_eq (by rw [hend_bv, wt_bv64_ofNat (by omega)])
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_while_state1 (fun (x : Tup Val [i64]) => x.1)
                      (fun (p, _) => off + sz - p.toNat)
                      (fun (p, _) m''' => m''' = m ∧ off ≤ p.toNat ∧ p.toNat ≤ off + sz ∧
                        WatchSliceOk F_cur h.cur_vars.toNat alen ar vs.watch_stk
                          src.toNat p.toNat (off + sz - p.toNat))
                      ?_ ?_
                    · intro L hL
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine hL (BitVec.setWidth 64 (vs.watch_vec[2 * src.toNat]'h2s),
                            PUnit.unit) m ⟨rfl, ?_, ?_, ?_⟩
                          · rw [wt_bv32_setWidth64, hoff_eq]; exact Nat.le_refl _
                          · rw [wt_bv32_setWidth64, hoff_eq]; omega
                          · rw [wt_bv32_setWidth64, hoff_eq]
                            simpa only [Nat.add_sub_cancel_left] using hslice
                    · rintro L ⟨p, _⟩ m''' ⟨hm3_eq, hp_ge, hp_le, hws⟩ hL
                      rw [hm3_eq]; clear hm3_eq m'''
                      rw [Blocks.get_here]; dsimp only
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hp_lt : p.toNat < off + sz := by
                              have hc : p.toNat < (vs.watch_vec[2 * src.toNat]'h2s).toNat +
                                  (vs.watch_vec[2 * src.toNat + 1]'h2s1).toNat := by assumption
                              rw [hoff_eq, hsz_eq] at hc; exact hc
                            refine wp_join_group (fun (p', _) m4 =>
                              m4 = m ∧ p.toNat < p'.toNat ∧ p'.toNat ≤ off + sz ∧
                              WatchSliceOk F_cur h.cur_vars.toNat alen ar vs.watch_stk
                                src.toNat p'.toNat (off + sz - p'.toNat)) ?_ ?_
                            · rintro J3 ⟨p', _⟩ m4 ⟨hm4_eq, hlt, hle', hws'⟩
                              rw [hm4_eq]; clear hm4_eq m4
                              rw [Blocks.get_here]; dsimp only
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  exact hL (p', PUnit.unit) m (by dsimp only; omega)
                                    ⟨rfl, by omega, hle', hws'⟩
                            · intro Js3 hJ3
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hbin : (vs.watch_stk[p.toNat]'(by omega) &&&
                                        0x80000000#32) ≠ 0#32 := by assumption
                                    have hhit : (vs.watch_stk[p.toNat]'(by omega) &&&
                                        0x7FFFFFFF#32) = tgt := by assumption
                                    have ⟨_, _, hent, _⟩ := watchSliceOk_step_bin hws (by omega)
                                      (List.getElem?_eq_getElem (by omega)) hbin
                                    rw [hhit] at hent
                                    intro _
                                    refine ⟨ha_nat, hb_nat, ha_ne, ha_neq, ?_⟩
                                    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                                    · exact hent
                                    · exact entails_swap2 hent
                                · ftactic =>
                                    have hbin : (vs.watch_stk[p.toNat]'(by omega) &&&
                                        0x80000000#32) ≠ 0#32 := by assumption
                                    have ⟨_, _, _, hrest⟩ := watchSliceOk_step_bin hws (by omega)
                                      (List.getElem?_eq_getElem (by omega)) hbin
                                    have hp1 : (p + 1 : BitVec 64).toNat = p.toNat + 1 := by
                                      bv_alg
                                    refine ⟨rfl, by rw [hp1]; omega, by rw [hp1]; omega, ?_⟩
                                    rw [hp1]
                                    have hsub : off + sz - (p.toNat + 1) =
                                        off + sz - p.toNat - 1 := by omega
                                    rw [hsub]; exact hrest
                                · ftactic =>
                                    have hnb : (vs.watch_stk[p.toNat]'(by omega) &&&
                                        0x80000000#32) = 0#32 := by assumption
                                    have ⟨_, _, _, _, _, hrest⟩ := watchSliceOk_step_large hws
                                      (by omega) (List.getElem?_eq_getElem (by omega)) hnb
                                    have hp2 : (p + 2 : BitVec 64).toNat = p.toNat + 2 := by
                                      bv_alg
                                    refine ⟨rfl, by rw [hp2]; omega, by rw [hp2]; omega, ?_⟩
                                    rw [hp2]
                                    have hsub : off + sz - (p.toNat + 2) =
                                        off + sz - p.toNat - 2 := by omega
                                    rw [hsub]; exact hrest
                        · ftactic => intro hf; cases hf
              · intro Js₂ hJ₂
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hc : vs.watch_vec[2 * a.toNat + 1].toNat ≤
                          vs.watch_vec[2 * b.toNat + 1].toNat := by assumption
                      exact ⟨rfl, Or.inl ⟨hsrc_eq.1 hc, rfl⟩⟩
                  · ftactic =>
                      have hc : vs.watch_vec[2 * b.toNat + 1].toNat <
                          vs.watch_vec[2 * a.toNat + 1].toNat := by assumption
                      exact ⟨rfl, Or.inr ⟨hsrc_eq.2 hc, rfl⟩⟩
        · intro Js hJ
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hc : vs.watch_vec[2 * a.toNat + 1].toNat ≤
                    vs.watch_vec[2 * b.toNat + 1].toNat := by assumption
                exact ⟨rfl, ⟨fun _ => rfl, fun hlt => by omega⟩⟩
            · ftactic =>
                have hc : vs.watch_vec[2 * b.toNat + 1].toNat <
                    vs.watch_vec[2 * a.toNat + 1].toNat := by assumption
                exact ⟨rfl, ⟨fun hle => by omega, fun _ => rfl⟩⟩

end LeanQbe.T.Examples.Kissat.Proofs.Watch
