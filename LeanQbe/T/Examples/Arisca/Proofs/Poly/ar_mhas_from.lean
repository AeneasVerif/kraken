/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_mhas_from
public import LeanQbe.T.Examples.Arisca.Src.Poly
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Sem
import LeanQbe.T.Examples.Arisca.Proofs.Poly.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
meta import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics

/-!
# WP Soundness Proof for `ar_mhas_from` (`Arisca.Proofs.Poly.ar_mhas_from`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Arisca.Proofs.Poly

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.C0Step
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Src.Poly

/-- WP soundness proof for `ar_mhas_from` against `arMhasFromSpec`. -/
public theorem ar_mhas_from_wp (Γ : T.Env) :
    ∀ xs m Q X, arMhasFromSpec xs m Q X → Func.wp Γ ar_mhas_from_body xs m Q X := by
  rintro ⟨mPtr, lo, s, ⟨⟩⟩ m Q X ⟨base, xs, off, R, hmPtr, hM, hlt32, hlo1, hlo_le, hm, hQ⟩
  subst hmPtr
  have hM0 : off < xs.length := hM.1
  unfold Func.wp ar_mhas_from_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_group (fun rem ⟨lo', hi', ⟨⟩⟩ m' =>
          m' = m ∧ lo.toNat ≤ lo'.toNat ∧ lo'.toNat ≤ hi'.toNat ∧
          hi'.toNat ≤ (xs.getD off 0#32).toNat + 1 ∧
          rem = hi'.toNat - lo'.toNat ∧
          (MonoSorted xs off →
            (∀ k, lo.toNat ≤ k → k < lo'.toNat → (xs.getD (off + k) 0#32).toNat < s.toNat) ∧
            (∀ k, hi'.toNat ≤ k → k ≤ (xs.getD off 0#32).toNat →
              s.toNat ≤ (xs.getD (off + k) 0#32).toNat))) ?_ ?_
      · intro J rem ⟨lo', hi', ⟨⟩⟩ m' hrec ⟨hm', hlo_lo', hle, hhi_le, hrem, hsort⟩
        subst hm'
        ar_hsteps
        · have hlt : lo'.toNat < hi'.toNat := hc
          let mid := lo' + ((hi' - lo') >>> (1 : Nat))
          have hmid_bounds : lo'.toNat ≤ mid.toNat ∧ mid.toNat < hi'.toNat := by
            have hsub : (hi' - lo').toNat = hi'.toNat - lo'.toNat :=
              BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)
            have hsh : ((hi' - lo') >>> (1 : Nat)).toNat = (hi'.toNat - lo'.toNat) / 2 := by
              rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one, hsub]
            have hsum : lo'.toNat + (hi'.toNat - lo'.toNat) / 2 < 2 ^ 32 := by omega
            have hm_eq : mid.toNat = lo'.toNat + (hi'.toNat - lo'.toNat) / 2 := by
              dsimp only [mid]; rw [BitVec.toNat_add, hsh, Nat.mod_eq_of_lt hsum]
            omega
          have hlt_mid : off + mid.toNat < xs.length := by have := hM.2; omega
          try ar_hsteps
          · exact wp_load_arr32_idx (base := base) (off := off) (i := mid) rfl hlt_mid hm (by
              ar_hsteps
              · have hmid1 : (mid + 1).toNat = mid.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega : mid.toNat + 1 < 2 ^ 32)]
                have hmid_val : (xs.getD (off + mid.toNat) 0#32).toNat < s.toNat := by
                  rw [getD_eq_getElem xs 0#32 hlt_mid]; exact hc
                refine hrec (hi'.toNat - (mid + 1).toNat) (mid + 1, hi', ⟨⟩) m' (by omega)
                  ⟨rfl, by omega, by omega, hhi_le, rfl, fun hms => ?_⟩
                refine ⟨fun k hk_lo hk_lt => ?_, (hsort hms).2⟩
                rw [hmid1] at hk_lt
                by_cases hkm : k = mid.toNat
                · subst hkm; exact hmid_val
                · have hms' := (monoSorted_iff xs off).mp hms
                  have hlt_k : (xs.getD (off + 1 + (k - 1)) 0#32).toNat <
                      (xs.getD (off + 1 + (mid.toNat - 1)) 0#32).toNat :=
                    hms' (k - 1) (mid.toNat - 1) (by omega) (by omega)
                  rw [show off + 1 + (k - 1) = off + k by omega,
                    show off + 1 + (mid.toNat - 1) = off + mid.toNat by omega] at hlt_k
                  omega
              · have hmid_val : s.toNat ≤ (xs.getD (off + mid.toNat) 0#32).toNat := by
                  rw [getD_eq_getElem xs 0#32 hlt_mid]; exact Nat.le_of_not_lt hc
                refine hrec (mid.toNat - lo'.toNat) (lo', mid, ⟨⟩) m' (by omega)
                  ⟨rfl, hlo_lo', hmid_bounds.1, by omega, rfl, fun hms => ?_⟩
                refine ⟨(hsort hms).1, fun k hk_lo hk_le => ?_⟩
                by_cases hkm : k = mid.toNat
                · subst hkm; exact hmid_val
                · have hms' := (monoSorted_iff xs off).mp hms
                  have hlt_k : (xs.getD (off + 1 + (mid.toNat - 1)) 0#32).toNat <
                      (xs.getD (off + 1 + (k - 1)) 0#32).toNat :=
                    hms' (mid.toNat - 1) (k - 1) (by omega) (by omega)
                  rw [show off + 1 + (k - 1) = off + k by omega,
                    show off + 1 + (mid.toNat - 1) = off + mid.toNat by omega] at hlt_k
                  omega)
        · have hnot : ¬ lo'.toNat < hi'.toNat := hc
          have hlo_hi : lo'.toNat = hi'.toNat := by omega
          try ar_hsteps
          · exact wp_load_arr32_0 (base := base) (off := off) rfl hM0 hm (by
              ar_hsteps
              · have hilt : lo'.toNat ≤ (xs.getD off 0#32).toNat := by
                  rw [getD_eq_getElem xs 0#32 hM0]; exact hc
                have hlt_m : off + lo'.toNat < xs.length := by have := hM.2; omega
                try ar_hsteps
                · exact wp_load_arr32_idx (base := base) (off := off) (i := lo') rfl hlt_m hm (by
                    ar_hsteps
                    · refine hQ true (fun _ => ?_) (fun _ h => by cases h)
                      have heqs : xs[off + lo'.toNat]'hlt_m = s := by simpa using ‹_›
                      exact ⟨lo'.toNat, hlo_lo', hilt, by
                        rw [getD_eq_getElem xs 0#32 hlt_m]; exact heqs⟩
                    · refine hQ false (fun h => by cases h) (fun hms _ idx h1 h2 heq => ?_)
                      have hs_ne : xs.getD (off + lo'.toNat) 0#32 ≠ s := by
                        rw [getD_eq_getElem xs 0#32 hlt_m]; exact ‹xs[off + lo'.toNat]'hlt_m ≠ s›
                      rcases Nat.lt_trichotomy idx lo'.toNat with hlt | rfl | hgt
                      · have := (hsort hms).1 idx h1 hlt
                        rw [heq] at this; omega
                      · exact hs_ne heq
                      · have hlo_le_val := (hsort hms).2 lo'.toNat (by omega) hilt
                        have hms' := (monoSorted_iff xs off).mp hms
                        have hlt_k := hms' (lo'.toNat - 1) (idx - 1) (by omega) (by omega)
                        rw [show off + 1 + (lo'.toNat - 1) = off + lo'.toNat by omega,
                          show off + 1 + (idx - 1) = off + idx by omega, heq] at hlt_k
                        omega)
              · refine hQ false (fun h => by cases h) (fun hms _ idx h1 h2 heq => ?_)
                have hgt : (xs.getD off 0#32).toNat < lo'.toNat := by
                  have h0 := getD_eq_getElem xs 0#32 hM0
                  rw [h0]; exact BitVec.not_le.mp hc
                have := (hsort hms).1 idx h1 (by omega)
                rw [heq] at this; omega)
      · intro J hJ
        sym =>
          fsteps_nogrp
          tactic =>
            have h0 := getD_eq_getElem xs 0#32 hM0
            have h4 : 4 * off / 4 = off := by omega
            have hhiNat : (xs[4 * off / 4]'(by simpa using hM0) + 1).toNat =
                (xs.getD off 0#32).toNat + 1 := by
              rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl]
              simp only [h4]
              rw [← h0, Nat.mod_eq_of_lt hlt32]
            exact hJ ((xs[4 * off / 4]'(by simpa using hM0) + 1).toNat - lo.toNat)
              (lo, xs[4 * off / 4]'(by simpa using hM0) + 1, ⟨⟩) m
              ⟨rfl, Nat.le_refl _, by omega, by omega, rfl, fun _ =>
                ⟨fun _ _ _ => by omega, fun k hk1 hk2 => by omega⟩⟩

end LeanQbe.T.Examples.Arisca.Proofs.Poly
