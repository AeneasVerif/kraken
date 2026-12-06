/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_read_nat
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_is_digit
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_is_ws
public import LeanQbe.T.Examples.Kissat.Src.Dimacs
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# WP Soundness Proof for `kissat_read_nat` (`Proofs.Dimacs.kissat_read_nat`)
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

theorem kissat_read_nat_wp (Γ : Env)
    (hDig : Γ.Has "kissat_is_digit" kissatIsDigitSpec)
    (hWs : Γ.Has "kissat_is_ws" kissatIsWsSpec) :
    ∀ xs m Q X, kissatReadNatSpec xs m Q X →
      Func.wp Γ kissat_read_nat_body xs m Q X := by
  rintro ⟨cend, d_ptr, ⟨⟩⟩ m Q X ⟨d, cnf_ptr, bs, i0, R, hcur, rfl, hbound, hi0, hm, hQ⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hi0_eq : i0 = bs.length := cursor_eq_of_mod_le hcur hbound hi0 (by assumption)
        have hnil : parseNat (bs.drop i0) = none := by rw [hi0_eq, List.drop_length]; rfl
        rw [hnil] at hQ; dsimp only at hQ; exact hQ
    · ftactic =>
        have hi0_lt : i0 < bs.length := cursor_lt_of_not_mod_le hcur hbound hi0 (by assumption)
        refine wp_call_of_spec _ _ ?_
        dsimp only [LeanQbe.T.vals, Arg.val]
        apply hDig
        simp only [kissatIsDigitSpec]
        sym =>
            fsteps_nogrp
            · ftactic =>
                have hdig0 : isDimacsDigit bs[i0] = true := by
                  rw [← isDigitWord_ofUInt8, ← u8_toBitVec_zext64,
                    ← ofInt_ofBytes_take1 bs i0 hi0_lt]
                  assumption
                have hparse0 :
                    parseNat (bs.drop i0) =
                      parseDigitsAux (bs[i0].toNat - 48) (bs.drop (i0 + 1)) := by
                  rw [drop_eq_cons_of_lt hi0_lt]; simp [parseNat, hdig0]
                have hinit : bs[i0].toNat - 48 < dimacsBound := by
                  have := bs[i0].toNat_lt; unfold dimacsBound; omega
                refine wp_join_group (ts := [i64, i64])
                  (fun (q, accv, ()) m' =>
                    ∃ j v rest, i0 < j ∧ j ≤ bs.length ∧ v < dimacsBound ∧
                    q = cnf_ptr + BitVec.ofNat 64 j ∧ accv = BitVec.ofNat 64 v ∧
                    parseDigitsAux (bs[i0].toNat - 48) (bs.drop (i0 + 1)) = some (v, rest) ∧
                    bs.drop j = rest ∧ m = m')
                  ?_ ?_
                · rintro _ ⟨q, accv, ⟨⟩⟩ m' ⟨j, v, rest, hij, hjl, hv, rfl, rfl, hpd, hdrop, rfl⟩
                  rw [Blocks.get_here]; dsimp only
                  rw [hparse0, hpd] at hQ
                  sym =>
                    fsteps
                    ftactic =>
                      refine hQ j _ hv hij hjl hdrop ?_
                      framecalc
                · intro Jret hRet
                  refine wp_loop_inv (ts := [i64, i64])
                    (fun (q, accv, ()) mL =>
                      ∃ k acc, i0 + 1 ≤ k ∧ k ≤ bs.length ∧ acc < dimacsBound ∧
                      q = cnf_ptr + BitVec.ofNat 64 k ∧ accv = BitVec.ofNat 64 acc ∧
                      parseDigitsAux acc (bs.drop k) =
                        parseDigitsAux (bs[i0].toNat - 48) (bs.drop (i0 + 1)) ∧ m = mL)
                    (fun (q, _) _ => ((cnf_ptr + BitVec.ofNat 64 bs.length) - q).toNat)
                    (fun J hLoop => ?_)
                    (fun J (q, accv, ()) mL
                      ⟨k, acc, hik, hkl, hacc, hq_eq, hacc_eq, hpd, hmL⟩ hLoop => ?_)
                  · sym =>
                      fsteps
                      ftactic =>
                        refine ⟨i0 + 1, bs[i0].toNat - 48, Nat.le_refl _, hi0_lt, hinit,
                          by rw [hcur]; bv_omega, ?_, rfl, rfl⟩
                        rw [← bv64_digit_sub48 bs[i0] hdig0, ← u8_toBitVec_zext64,
                          ← ofInt_ofBytes_take1 bs i0 hi0_lt]; rfl
                  · subst hq_eq; subst hacc_eq; subst hmL
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hk_lt : k < bs.length :=
                            cursor_lt_of_mod_lt hbound hkl (by assumption)
                          refine wp_call_of_spec _ _ ?_
                          dsimp only [LeanQbe.T.vals, Arg.val]
                          apply hDig
                          simp only [kissatIsDigitSpec]
                          sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hdig_k : isDimacsDigit bs[k] = true := by
                                    rw [← isDigitWord_ofUInt8, ← u8_toBitVec_zext64,
                                      ← ofInt_ofBytes_take1 bs k hk_lt]
                                    assumption
                                  have hacc' : ¬acc * 10 + (bs[k].toNat - 48) < dimacsBound := by
                                    apply bv64_acc_ge_bound hacc hdig_k
                                    rw [← u8_toBitVec_toNat bs[k], ← ofInt_ofBytes_take1 bs k hk_lt]
                                    assumption
                                  have heq := parseDigitsAux_digit_step (acc := acc) hk_lt hdig_k
                                  simp only [hacc', ↓reduceIte] at heq
                                  rw [show Dimacs.parseDigitsAux =
                                    parseDigitsAux from rfl] at hpd hparse0
                                  rw [heq] at hpd
                                  rw [hparse0, ← hpd] at hQ; dsimp only at hQ; exact hQ
                              · ftactic =>
                                  have hk_lt : k < bs.length :=
                                    cursor_lt_of_mod_lt hbound hkl (by assumption)
                                  bv_omega
                              · ftactic =>
                                  have hdig_k : isDimacsDigit bs[k] = true := by
                                    rw [← isDigitWord_ofUInt8, ← u8_toBitVec_zext64,
                                      ← ofInt_ofBytes_take1 bs k hk_lt]
                                    assumption
                                  have hlt_b : acc * 10 + (bs[k].toNat - 48) < dimacsBound := by
                                    apply bv64_acc_lt_bound hacc hdig_k
                                    rw [← u8_toBitVec_toNat bs[k], ← ofInt_ofBytes_take1 bs k hk_lt]
                                    assumption
                                  refine ⟨k + 1, acc * 10 + (bs[k].toNat - 48), by omega, hk_lt,
                                    hlt_b, bv64_add1_eq_add_succ, ?_, ?_, rfl⟩
                                  · rw [← bv64_acc_step acc bs[k] hacc hdig_k, ← u8_toBitVec_zext64,
                                      ← ofInt_ofBytes_take1 bs k hk_lt]; rfl
                                  · have heq := parseDigitsAux_digit_step (acc := acc) hk_lt hdig_k
                                    simp only [hlt_b, ↓reduceIte] at heq
                                    rw [show Dimacs.parseDigitsAux =
                                      parseDigitsAux from rfl] at hpd ⊢
                                    rw [← heq, hpd]
                              · ftactic =>
                                  have hnd_k : isDimacsDigit bs[k] = false := by
                                    rw [← isDigitWord_ofUInt8, ← u8_toBitVec_zext64,
                                      ← ofInt_ofBytes_take1 bs k hk_lt]
                                    assumption
                                  refine wp_call_of_spec _ _ ?_
                                  dsimp only [LeanQbe.T.vals, Arg.val]
                                  apply hWs
                                  simp only [kissatIsWsSpec]
                                  sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hws_k : isDimacsWs bs[k] = true := by
                                            rw [← isWsWord_ofUInt8, ← u8_toBitVec_zext64,
                                              ← ofInt_ofBytes_take1 bs k hk_lt]
                                            assumption
                                          refine ⟨k, acc, bs.drop k, by omega, hkl, hacc, rfl,
                                            rfl, ?_, rfl, rfl⟩
                                          rw [show Dimacs.parseDigitsAux =
                                      parseDigitsAux from rfl] at hpd ⊢
                                          rw [← hpd, parseDigitsAux_ws_stop hk_lt hnd_k hws_k]
                                      · ftactic =>
                                          have hnw_k : isDimacsWs bs[k] = false := by
                                            rw [← isWsWord_ofUInt8, ← u8_toBitVec_zext64,
                                              ← ofInt_ofBytes_take1 bs k hk_lt]
                                            assumption
                                          rw [show Dimacs.parseDigitsAux =
                                    parseDigitsAux from rfl] at hpd hparse0
                                          rw [parseDigitsAux_other_fail hk_lt hnd_k hnw_k] at hpd
                                          rw [hparse0, ← hpd] at hQ; dsimp only at hQ; exact hQ
                      · ftactic =>
                          have hk_eq : k = bs.length :=
                            cursor_eq_of_not_mod_lt hbound hkl (by assumption)
                          refine ⟨k, acc, [], by omega, hkl, hacc, rfl, rfl, ?_,
                            by rw [hk_eq, List.drop_length], rfl⟩
                          rw [show Dimacs.parseDigitsAux = parseDigitsAux from rfl] at hpd ⊢
                          rw [← hpd, parseDigitsAux_eof hk_eq]
            · ftactic =>
                have hnd : isDimacsDigit bs[i0] = false := by
                  rw [← isDigitWord_ofUInt8, ← u8_toBitVec_zext64,
                    ← ofInt_ofBytes_take1 bs i0 hi0_lt]
                  assumption
                have hnone : parseNat (bs.drop i0) = none := by
                  rw [drop_eq_cons_of_lt hi0_lt]; simp [parseNat, hnd]
                rw [hnone] at hQ; dsimp only at hQ; exact hQ

end LeanQbe.T.Examples.Kissat.Proofs.Dimacs
