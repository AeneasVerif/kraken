/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_mvanish
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_mhas_from
public import LeanQbe.T.Examples.Arisca.Src.Poly
import LeanQbe.T.Examples.Arisca.Proofs.Poly.Basic
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude
import Kraken.Separation

/-!
# WP Soundness Proof for `ar_mvanish` (`Arisca.Proofs.Poly.ar_mvanish`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Poly

open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Src.Poly

/-- WP soundness proof for `ar_mvanish` against `arMvanishSpec`. -/
public theorem ar_mvanish_wp (Γ : T.Env)
    (hHas : Γ.Has "ar_mhas_from" arMhasFromSpec) :
    ∀ xs m Q X, arMvanishSpec xs m Q X → Func.wp Γ ar_mvanish_body xs m Q X := by
  rintro ⟨cx, mPtr, ⟨⟩⟩ m Q X
    ⟨s, partnerArr, mBase, mArr, mOff, σ, R, hmPtr, hM, hlt32, hn32, hPart, hm, hQ⟩
  subst hmPtr
  have hM0 : mOff < mArr.length := hM.1
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_group (fun rem ⟨i, ⟨⟩⟩ m' =>
          m' = m ∧ 1 ≤ i.toNat ∧ i.toNat ≤ (mArr.getD mOff 0#32).toNat + 1 ∧
          rem = (mArr.getD mOff 0#32).toNat + 1 - i.toNat) ?_ ?_
      · intro J rem ⟨i, ⟨⟩⟩ m' hrec ⟨hm', hi1, hile, hrem⟩
        subst m'
        sym =>
          peel_blocks; fstep; fstep
          · ftactic =>
              have hilt : i.toNat ≤ (mArr.getD mOff 0#32).toNat := by
                rw [getD_eq_getElem mArr 0#32 hM0]
                exact BitVec.le_def.mp (by simpa using ‹i ≤ mArr[_]'_›)
              have hlt_m : mOff + i.toNat < mArr.length := by have := hM.2; omega
              have hip1 : (i + 1).toNat = i.toNat + 1 := by
                rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega : i.toNat + 1 < 2 ^ 32)]
              have hnext := hrec ((mArr.getD mOff 0#32).toNat + 1 - (i + 1).toNat)
                (i + 1, ⟨⟩) m (by omega) ⟨rfl, by omega, by omega, rfl⟩
              sym =>
                fsteps
                · ftactic =>
                    let x := mArr[mOff + i.toNat]'hlt_m
                    have hvlt : (x >>> (1 : Nat)).toNat < s.n_nets.toNat := by
                      simpa [x, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                    have hp_lt : (x >>> (1 : Nat)).toNat < partnerArr.length := by
                      have := hPart.1; omega
                    refine wp_load_arr32_idx (base := s.partner) (xs := partnerArr) (off := 0)
                      (i := x >>> (1 : Nat))
                      (R := arCtxMem cx s ⋆ array (t := i32) mBase mArr ⋆ R)
                      (by dsimp only [x]; simp) (by simpa using hp_lt) (by framecalc) ?_
                    sym =>
                      fsteps
                      · ftactic =>
                          refine FC.Head.head_wp_call rfl (hHas _ _ _ _
                            ⟨mBase, mArr, mOff,
                              arCtxMem cx s ⋆ array (t := i32) s.partner partnerArr ⋆ R,
                              rfl, hM, hlt32,
                              by dsimp only [Arg.val]; rw [hip1]; omega,
                              by dsimp only [Arg.val]; rw [hip1]; exact Nat.succ_le_succ hilt,
                              by framecalc, fun ok hok _ => ?_⟩)
                          sym =>
                            fsteps
                            · ftactic =>
                                intro _
                                obtain ⟨idx, hlo, hidx_le, hidx_eq⟩ := hok ‹ok = true›
                                have hx_even : x.toNat % 2 = 0 := by
                                  have h1 := congrArg BitVec.toNat
                                    (by simpa [x] : (x &&& 1#32) = 0#32)
                                  rwa [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl,
                                    show (0#32 : BitVec 32).toNat = 0 from rfl,
                                    Nat.and_one_is_mod] at h1
                                have hx_eq : x.toNat = 2 * (x >>> (1 : Nat)).toNat := by
                                  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
                                    Nat.pow_one]; omega
                                let v := (x >>> (1 : Nat)).toNat
                                let p := partnerArr.getD v 0#32
                                have hp_ne : p ≠ cNone32 := by
                                  dsimp only [p]
                                  rw [getD_eq_getElem partnerArr 0#32 hp_lt]
                                  simpa [v, cNone32] using
                                    ‹¬ partnerArr[0 + (x >>> (1 : Nat)).toNat]'_ = 4294967295›
                                have hpr := hPart.2 v hvlt hp_ne
                                have hmem1 : 2 * v ∈ symListAt mArr mOff := by
                                  rw [mem_symListAt_iff]
                                  exact ⟨i.toNat, hi1, hilt, by
                                    rw [getD_eq_getElem mArr 0#32 hlt_m, ← hx_eq]⟩
                                have hmem2 : 2 * p.toNat ∈ symListAt mArr mOff := by
                                  rw [mem_symListAt_iff]
                                  dsimp only [Arg.val] at hlo hidx_eq
                                  rw [hip1] at hlo; simp only [Nat.zero_add] at hidx_eq
                                  refine ⟨idx, by omega, hidx_le, ?_⟩
                                  rw [hidx_eq]
                                  have hlt_nets : p.toNat < s.n_nets.toNat := hpr.1
                                  dsimp only [p] at hlt_nets ⊢
                                  rw [getD_eq_getElem partnerArr 0#32 hp_lt] at hlt_nets ⊢
                                  rw [BitVec.toNat_mul, show (2 : BitVec 32).toNat = 2 from rfl,
                                    Nat.mod_eq_of_lt (by omega)]
                                cases hσv : σ (2 * v)
                                · exact monoValL_false_of_mem hmem1 hσv
                                · cases hσp : σ (2 * p.toNat)
                                  · exact monoValL_false_of_mem hmem2 hσp
                                  · exact False.elim (hpr.2 ⟨hσv, hσp⟩)
                            · ftactic => exact hnext
                      · ftactic => exact hnext
                      · ftactic => exact hnext
                · ftactic => exact hnext
                · ftactic => exact hnext
          · fsteps
            ftactic => intro h; cases h
      · intro J hJ
        sym =>
          fsteps_nogrp
          ftactic =>
            have h1_nat : (1#32 : BitVec 32).toNat = 1 := rfl
            exact hJ ((mArr.getD mOff 0#32).toNat + 1 - 1) (1#32, ⟨⟩) m
              ⟨rfl, by decide, by rw [h1_nat]; omega, rfl⟩

end LeanQbe.T.Examples.Arisca.Proofs.Poly
