/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_skip_ws_comments
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_is_ws
public import LeanQbe.T.Examples.Kissat.Src.Dimacs
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep

/-!
# WP Soundness Proof for `kissat_skip_ws_comments` (`Proofs.Dimacs.kissat_skip_ws_comments`)
-/

set_option autoImplicit false
set_option framecalc.check false

public section

namespace LeanQbe.T.Examples.Kissat.Proofs.Dimacs

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Src.Dimacs

theorem kissat_skip_ws_comments_wp (Γ : Env)
    (hWs : Γ.Has "kissat_is_ws" kissatIsWsSpec) :
    ∀ xs m Q X, kissatSkipWsCommentsSpec xs m Q X →
      Func.wp Γ kissat_skip_ws_comments_body xs m Q X := by
  rintro ⟨p, cend, ⟨⟩⟩ m Q X ⟨cnf_ptr, bs, i0, R, rfl, rfl, hbound, hi0, hm, hQ⟩
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i64])
        (fun (q, ()) m' =>
          ∃ j, i0 ≤ j ∧ j ≤ bs.length ∧ q = cnf_ptr + BitVec.ofNat 64 j ∧
          bs.drop j = skipWsComments (bs.drop i0) ∧ m = m')
        ?_ ?_
      · rintro _ ⟨q, ⟨⟩⟩ m' ⟨j, hij, hjl, rfl, hdrop, rfl⟩
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps
          all_goals tactic => first | exact hij | exact hjl | exact hdrop
      · intro Jret hRet
        refine wp_loop_inv (ts := [i64])
          (fun (q, ()) mL =>
            ∃ k, i0 ≤ k ∧ k ≤ bs.length ∧ q = cnf_ptr + BitVec.ofNat 64 k ∧
            skipWsComments (bs.drop k) = skipWsComments (bs.drop i0) ∧ m = mL)
          (fun (q, ()) _ => ((cnf_ptr + BitVec.ofNat 64 bs.length) - q).toNat)
          (fun J hLoop => ?_)
          (fun J (q, ()) mL ⟨k, hik, hkl, hq_eq, hdrop, hmL⟩ hLoop => ?_)
        · sym =>
            fsteps
            ftactic => exact ⟨i0, Nat.le_refl _, hi0, rfl, rfl, rfl⟩
        · subst hq_eq; subst hmL
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hk_lt : k < bs.length := cursor_lt_of_mod_lt hbound hkl (by assumption)
                refine wp_join_group (ts := [i64])
                  (fun (q', ()) m' =>
                    ∃ k', k < k' ∧ k' ≤ bs.length ∧ q' = cnf_ptr + BitVec.ofNat 64 k' ∧
                    skipWsComments (bs.drop k') = skipWsComments (bs.drop i0) ∧ m = m')
                  ?_ ?_
                · rintro _ ⟨q', ⟨⟩⟩ m' ⟨k', hkk', hk'l, rfl, hdrop', rfl⟩
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps
                    · ftactic =>
                        rw [cursor_sub_eq hbound hk'l, cursor_sub_eq hbound (Nat.le_of_lt hk_lt)]
                        bv_omega
                    · ftactic => exact ⟨k', by omega, hk'l, rfl, hdrop', rfl⟩
                · intro Jc hJc
                  c0_hcall hWs
                  · simp only [kissatIsWsSpec]
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hws : isDimacsWs bs[k] = true := by
                            rw [← isWsWord_ofUInt8, ← u8_toBitVec_zext64,
                              ← ofInt_ofBytes_take1 bs k hk_lt]
                            assumption
                          sym =>
                            fsteps
                            ftactic =>
                              exact ⟨k + 1, Nat.lt_succ_self _, hk_lt, bv64_add1_eq_add_succ,
                                by rw [skipWsComments_drop_ws hk_lt hws, hdrop], rfl⟩
                      · ftactic =>
                          have hnw : isDimacsWs bs[k] = false := by
                            rw [← isWsWord_ofUInt8, ← u8_toBitVec_zext64,
                              ← ofInt_ofBytes_take1 bs k hk_lt]
                            assumption
                          have hc99 : bs[k] = 99 := by
                            apply bv64_u8_eq.mp
                            rw [← u8_toBitVec_zext64, ← ofInt_ofBytes_take1 bs k hk_lt]
                            assumption
                          refine wp_join_group (ts := [i64])
                            (fun (q', ()) m' =>
                              ∃ k', k < k' ∧ k' ≤ bs.length ∧
                              q' = cnf_ptr + BitVec.ofNat 64 k' ∧
                              skipWsComments (bs.drop k') =
                                skipWsComments (bs.drop i0) ∧ m = m')
                            ?_ ?_
                          · rintro _ ⟨q', ⟨⟩⟩ m' hinv'
                            rw [Blocks.get_here]; dsimp only
                            sym =>
                              fsteps
                              ftactic => exact hinv'
                          · intro Jd hJd
                            refine wp_loop_inv (ts := [i64])
                              (fun (r, ()) mr =>
                                ∃ k', k + 1 ≤ k' ∧ k' ≤ bs.length ∧
                                r = cnf_ptr + BitVec.ofNat 64 k' ∧
                                skipWsCommentsAux true (bs.drop k') =
                                  skipWsComments (bs.drop i0) ∧ m = mr)
                              (fun (r, ()) _ =>
                                ((cnf_ptr + BitVec.ofNat 64 bs.length) - r).toNat)
                              (fun Jcm hLcm => ?_)
                              (fun Jcm (r, ()) mr
                                ⟨k', hk'1, hk'l, hr_eq, hdrop', hmr⟩ hLcm => ?_)
                            · sym =>
                                fsteps
                                ftactic =>
                                  refine ⟨k + 1, Nat.le_refl _, hk_lt,
                                    bv64_add1_eq_add_succ, ?_, rfl⟩
                                  rw [skipWsComments_drop_comment hk_lt hc99, hdrop]
                            · subst hr_eq; subst hmr
                              rw [Blocks.get_here]; dsimp only
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hk'_lt : k' < bs.length :=
                                      cursor_lt_of_mod_lt hbound hk'l (by assumption)
                                    have hc10 : bs[k'] = 10 := by
                                      apply bv64_u8_eq.mp
                                      rw [← u8_toBitVec_zext64,
                                        ← ofInt_ofBytes_take1 bs k' hk'_lt]
                                      assumption
                                    refine ⟨k' + 1, by omega, hk'_lt,
                                      bv64_add1_eq_add_succ, ?_, rfl⟩
                                    have hs := skipWsCommentsAux_true_step hk'_lt
                                    simp only [hc10, ↓reduceIte] at hs
                                    rw [hs, hdrop']
                                · ftactic =>
                                    have hk'_lt : k' < bs.length :=
                                      cursor_lt_of_mod_lt hbound hk'l (by assumption)
                                    bv_omega
                                · ftactic =>
                                    have hk'_lt : k' < bs.length :=
                                      cursor_lt_of_mod_lt hbound hk'l (by assumption)
                                    have hne10 : bs[k'] ≠ 10 := fun h => by
                                      have h0 :
                                          (BitVec.ofInt 8
                                            (Int.ofBytes ((bs.drop k').take 1))).setWidth
                                            64 = 10#64 := by
                                        rw [ofInt_ofBytes_take1 bs k' hk'_lt,
                                          u8_toBitVec_zext64, h]; rfl
                                      exact (‹(BitVec.ofInt 8
                                        (Int.ofBytes ((bs.drop k').take 1))).setWidth 64 ≠
                                        10#64›) h0
                                    refine ⟨k' + 1, by omega, hk'_lt,
                                      bv64_add1_eq_add_succ, ?_, rfl⟩
                                    have hs := skipWsCommentsAux_true_step hk'_lt
                                    simp only [hne10, ↓reduceIte] at hs
                                    rw [hs, hdrop']
                                · ftactic =>
                                    have hk'_eq : k' = bs.length :=
                                      cursor_eq_of_not_mod_lt hbound hk'l (by assumption)
                                    refine ⟨k', by omega, hk'l, rfl, ?_, rfl⟩
                                    rw [← hdrop', skipWsCommentsAux_true_eof hk'_eq,
                                      skipWsComments_eof hk'_eq]
                      · ftactic =>
                          have hnw : isDimacsWs bs[k] = false := by
                            rw [← isWsWord_ofUInt8, ← u8_toBitVec_zext64,
                              ← ofInt_ofBytes_take1 bs k hk_lt]
                            assumption
                          have hne99 : bs[k] ≠ 99 := fun h => by
                            have h0 :
                                (BitVec.ofInt 8
                                  (Int.ofBytes ((bs.drop k).take 1))).setWidth 64 =
                                  99#64 := by
                              rw [ofInt_ofBytes_take1 bs k hk_lt, u8_toBitVec_zext64, h]; rfl
                            exact (‹(BitVec.ofInt 8
                              (Int.ofBytes ((bs.drop k).take 1))).setWidth 64 ≠ 99#64›) h0
                          exact ⟨k, hik, hkl, rfl,
                            by rw [← hdrop, skipWsComments_drop_stop hk_lt hnw hne99], rfl⟩
            · ftactic =>
                have hk_eq : k = bs.length :=
                  cursor_eq_of_not_mod_lt hbound hkl (by assumption)
                exact ⟨k, hik, hkl, rfl,
                  by rw [← hdrop, skipWsComments_eof hk_eq, hk_eq, List.drop_length], rfl⟩

end LeanQbe.T.Examples.Kissat.Proofs.Dimacs
