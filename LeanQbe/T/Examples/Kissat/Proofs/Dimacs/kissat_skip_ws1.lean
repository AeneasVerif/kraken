/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_skip_ws1
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_is_ws
public import LeanQbe.T.Examples.Kissat.Src.Dimacs
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# WP Soundness Proof for `kissat_skip_ws1` (`Proofs.Dimacs.kissat_skip_ws1`)
-/

set_option autoImplicit false
set_option framecalc.check true

public section

namespace LeanQbe.T.Examples.Kissat.Proofs.Dimacs

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Src.Dimacs

theorem kissat_skip_ws1_wp (Γ : Env)
    (hWs : Γ.Has "kissat_is_ws" kissatIsWsSpec) :
    ∀ xs m Q X, kissatSkipWs1Spec xs m Q X →
      Func.wp Γ kissat_skip_ws1_body xs m Q X := by
  rintro ⟨cend, d_ptr, ⟨⟩⟩ m Q X ⟨d, cnf_ptr, bs, i0, R, hcur, rfl, hbound, hi0, hm, hQ⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hi0_eq : i0 = bs.length := cursor_eq_of_mod_le hcur hbound hi0 (by assumption)
        rw [skipWs1_eof hi0_eq] at hQ
        exact hQ
    · ftactic =>
        have hi0_lt : i0 < bs.length := cursor_lt_of_not_mod_le hcur hbound hi0 (by assumption)
        refine wp_call_of_spec _ _ ?_
        dsimp only [LeanQbe.T.vals, Arg.val]
        apply hWs
        simp only [kissatIsWsSpec]
        sym =>
            fsteps_nogrp
            · ftactic =>
                have hws : isDimacsWs bs[i0] = true := by
                  rw [← isWsWord_ofUInt8, ← u8_toBitVec_zext64,
                    ← ofInt_ofBytes_take1 bs i0 hi0_lt]
                  assumption
                rw [skipWs1_cons_ws hi0_lt hws] at hQ
                refine wp_join_group (ts := [i64])
                  (fun (q, ()) m' =>
                    ∃ j, i0 < j ∧ j ≤ bs.length ∧ q = cnf_ptr + BitVec.ofNat 64 j ∧
                    bs.drop j = skipWs (bs.drop (i0 + 1)) ∧ m = m')
                  ?_ ?_
                · rintro _ ⟨q, ⟨⟩⟩ m' ⟨j, hij, hjl, rfl, hdrop, rfl⟩
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps
                    ftactic =>
                      refine hQ j _ hij hjl hdrop ?_
                      framecalc
                · intro Jret hRet
                  refine wp_loop_inv (ts := [i64])
                    (fun (q, ()) mL =>
                      ∃ k, i0 + 1 ≤ k ∧ k ≤ bs.length ∧ q = cnf_ptr + BitVec.ofNat 64 k ∧
                      skipWs (bs.drop k) = skipWs (bs.drop (i0 + 1)) ∧ m = mL)
                    (fun (q, ()) _ => ((cnf_ptr + BitVec.ofNat 64 bs.length) - q).toNat)
                    (fun J hLoop => ?_)
                    (fun J (q, ()) mL ⟨k, hik, hkl, hq_eq, hdrop, hmL⟩ hLoop => ?_)
                  · sym =>
                      fsteps
                      ftactic =>
                        exact ⟨i0 + 1, Nat.le_refl _, hi0_lt,
                          by rw [hcur]; bv_omega, rfl, rfl⟩
                  · subst hq_eq; subst hmL
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hk_lt : k < bs.length :=
                            cursor_lt_of_mod_lt hbound hkl (by assumption)
                          refine wp_call_of_spec _ _ ?_
                          dsimp only [LeanQbe.T.vals, Arg.val]
                          apply hWs
                          simp only [kissatIsWsSpec]
                          sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hk_lt : k < bs.length :=
                                    cursor_lt_of_mod_lt hbound hkl (by assumption)
                                  bv_omega
                              · ftactic =>
                                  have hws_k : isDimacsWs bs[k] = true := by
                                    rw [← isWsWord_ofUInt8, ← u8_toBitVec_zext64,
                                      ← ofInt_ofBytes_take1 bs k hk_lt]
                                    assumption
                                  exact ⟨k + 1, by omega, hk_lt, bv64_add1_eq_add_succ, by
                                    rw [show Dimacs.skipWs = skipWs from rfl] at hdrop ⊢
                                    rw [skipWs_drop_ws hk_lt hws_k, hdrop], rfl⟩
                              · ftactic =>
                                  have hnw_k : isDimacsWs bs[k] = false := by
                                    rw [← isWsWord_ofUInt8, ← u8_toBitVec_zext64,
                                      ← ofInt_ofBytes_take1 bs k hk_lt]
                                    assumption
                                  exact ⟨k, by omega, hkl, rfl, by
                                    rw [show Dimacs.skipWs = skipWs from rfl] at hdrop ⊢
                                    rw [← hdrop, skipWs_drop_stop hk_lt hnw_k], rfl⟩
                      · ftactic =>
                          have hk_eq : k = bs.length :=
                            cursor_eq_of_not_mod_lt hbound hkl (by assumption)
                          exact ⟨k, by omega, hkl, rfl, by
                            rw [show Dimacs.skipWs = skipWs from rfl] at hdrop ⊢
                            rw [← hdrop, skipWs_eof hk_eq, hk_eq, List.drop_length], rfl⟩
            · ftactic =>
                have hnw : isDimacsWs bs[i0] = false := by
                  rw [← isWsWord_ofUInt8, ← u8_toBitVec_zext64,
                    ← ofInt_ofBytes_take1 bs i0 hi0_lt]
                  assumption
                rw [skipWs1_cons_nonws hi0_lt hnw] at hQ
                exact hQ

end LeanQbe.T.Examples.Kissat.Proofs.Dimacs
