/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_mvanish
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_mhas_from
public import LeanQbe.T.Examples.Arisca.Src.Poly
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Ctx
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Sem
import LeanQbe.T.Examples.Arisca.Proofs.Poly.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
meta import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
import Kraken.Separation

/-!
# WP Soundness Proof for `ar_mvanish` (`Arisca.Proofs.Poly.ar_mvanish`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Arisca.Proofs.Poly

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.C0Step
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Src.Poly

/-- WP soundness proof for `ar_mvanish` against `arMvanishSpec`. -/
public theorem ar_mvanish_wp (Γ : T.Env)
    (hHas : Γ.Has "ar_mhas_from" arMhasFromSpec) :
    ∀ xs m Q X, arMvanishSpec xs m Q X → Func.wp Γ ar_mvanish_body xs m Q X := by
  rintro ⟨cx, mPtr, ⟨⟩⟩ m Q X
    ⟨s, partnerArr, mBase, mArr, mOff, σ, R, hmPtr, hM, hlt32, hn32, hPart, hm, hQ⟩
  subst hmPtr
  have hM0 : mOff < mArr.length := hM.1
  let Rm := arCtxMem cx s ⋆ array (t := i32) s.partner partnerArr ⋆ R
  let Rp := arCtxMem cx s ⋆ array (t := i32) mBase mArr ⋆ R
  unfold Func.wp ar_mvanish_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_group (fun rem ⟨i, ⟨⟩⟩ m' =>
          m' = m ∧ 1 ≤ i.toNat ∧ i.toNat ≤ (mArr.getD mOff 0#32).toNat + 1 ∧
          rem = (mArr.getD mOff 0#32).toNat + 1 - i.toNat) ?_ ?_
      · intro J rem ⟨i, ⟨⟩⟩ m' hrec ⟨hm', hi1, hile, hrem⟩
        subst hm'
        ar_hsteps
        · have hilt : i.toNat ≤ (mArr.getD mOff 0#32).toNat := by
            rw [getD_eq_getElem mArr 0#32 hM0]; simpa using hc
          have hlt_m : mOff + i.toNat < mArr.length := by have := hM.2; omega
          have hip1 : (i + 1).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega : i.toNat + 1 < 2 ^ 32)]
          try ar_hsteps
          · exact wp_load_arr32_idx (base := mBase) (off := mOff) (i := i) (R := Rm)
              rfl hlt_m (sep_cast hm (by dsimp only [Rm]; ac_rfl)) (by
              let x := mArr[mOff + i.toNat]'hlt_m
              ar_hsteps
              · have hvlt : (x >>> (1 : Nat)).toNat < s.n_nets.toNat := hc
                try ar_hsteps
                · exact wp_load_arr32_idx (base := s.partner) (xs := partnerArr) (off := 0)
                    (i := x >>> (1 : Nat)) (R := Rp) (by dsimp only [x]; simp)
                    (by have := hPart.1; omega)
                    (sep_cast hm (by dsimp only [Rp]; ac_rfl)) (by
                    ar_hsteps
                    · refine wp_call_of_spec _ _ (hHas _ _ _ _
                        ⟨mBase, mArr, mOff, Rm, rfl, hM, hlt32,
                          by dsimp only [Arg.val]; rw [hip1]; omega,
                          by dsimp only [Arg.val]; rw [hip1]; exact Nat.succ_le_succ hilt,
                          sep_cast hm (by dsimp only [Rm]; ac_rfl), fun ok hok _ => ?_⟩)
                      ar_hsteps
                      · refine hQ true (fun _ => ?_)
                        obtain ⟨idx, hlo, hidx_le, hidx_eq⟩ := hok hc
                        have hx_even : x.toNat % 2 = 0 := by
                          have hev : (mArr[mOff + i.toNat]'hlt_m &&& 1#32) = 0#32 := ‹_›
                          have h1 := congrArg BitVec.toNat hev
                          rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl,
                            show (0#32 : BitVec 32).toNat = 0 from rfl,
                            Nat.and_one_is_mod] at h1
                          exact h1
                        have hx_eq : x.toNat = 2 * (x >>> (1 : Nat)).toNat := by
                          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
                          omega
                        let v := (x >>> (1 : Nat)).toNat
                        let p := partnerArr.getD v 0#32
                        have hp_ne : p ≠ cNone32 := by
                          dsimp only [p]
                          rw [getD_eq_getElem partnerArr 0#32 (by have := hPart.1; omega)]
                          simpa [v, cNone32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
                            Nat.pow_one] using ‹¬ partnerArr[0 + x.toNat / 2 ^ 1]'_ = 4294967295#32›
                        have hpr := hPart.2 v hvlt hp_ne
                        have hmem1 : 2 * v ∈ symListAt mArr mOff := by
                          rw [mem_symListAt_iff]
                          exact ⟨i.toNat, hi1, hilt, by
                            rw [getD_eq_getElem mArr 0#32 hlt_m, ← hx_eq]⟩
                        have hmem2 : 2 * p.toNat ∈ symListAt mArr mOff := by
                          rw [mem_symListAt_iff]
                          dsimp only [Arg.val] at hlo
                          rw [hip1] at hlo
                          refine ⟨idx, by omega, hidx_le, ?_⟩
                          dsimp only [Arg.val] at hidx_eq
                          simp only [Nat.zero_add] at hidx_eq
                          rw [hidx_eq]
                          dsimp only [p]
                          have hlt_nets : (partnerArr.getD v 0#32).toNat < s.n_nets.toNat := by
                            dsimp only [p] at hpr; exact hpr.1
                          rw [getD_eq_getElem partnerArr 0#32
                            (by have := hPart.1; omega)] at hlt_nets ⊢
                          dsimp only [v] at hlt_nets
                          rw [BitVec.toNat_mul, show (2 : BitVec 32).toNat = 2 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        by_cases hv_f : σ (2 * v) = false
                        · exact monoValL_false_of_mem hmem1 hv_f
                        · have hp_f : σ (2 * p.toNat) = false := by
                            have hσv : σ (2 * v) = true := by
                              cases h : σ (2 * v) with
                              | true => rfl
                              | false => exact absurd h hv_f
                            cases hσp : σ (2 * p.toNat) with
                            | false => rfl
                            | true => exact False.elim (hpr.2 ⟨hσv, hσp⟩)
                          exact monoValL_false_of_mem hmem2 hp_f
                      · exact hrec ((mArr.getD mOff 0#32).toNat + 1 - (i + 1).toNat)
                          (i + 1, ⟨⟩) m' (by omega) ⟨rfl, by omega, by omega, rfl⟩
                    · exact hrec ((mArr.getD mOff 0#32).toNat + 1 - (i + 1).toNat)
                        (i + 1, ⟨⟩) m' (by omega) ⟨rfl, by omega, by omega, rfl⟩
                    · exact hrec ((mArr.getD mOff 0#32).toNat + 1 - (i + 1).toNat)
                        (i + 1, ⟨⟩) m' (by omega) ⟨rfl, by omega, by omega, rfl⟩)
              · exact hrec ((mArr.getD mOff 0#32).toNat + 1 - (i + 1).toNat)
                  (i + 1, ⟨⟩) m' (by omega) ⟨rfl, by omega, by omega, rfl⟩
              · exact hrec ((mArr.getD mOff 0#32).toNat + 1 - (i + 1).toNat)
                  (i + 1, ⟨⟩) m' (by omega) ⟨rfl, by omega, by omega, rfl⟩)
        · exact hQ false (fun h => by cases h)
      · intro J hJ
        sym =>
          fsteps_nogrp
          tactic =>
            have h1_nat : (1#32 : BitVec 32).toNat = 1 := rfl
            exact hJ ((mArr.getD mOff 0#32).toNat + 1 - 1) (1#32, ⟨⟩) m
              ⟨rfl, by decide, by rw [h1_nat]; omega, rfl⟩

end LeanQbe.T.Examples.Arisca.Proofs.Poly
