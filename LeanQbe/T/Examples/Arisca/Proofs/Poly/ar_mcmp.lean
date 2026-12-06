/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_mcmp
public import LeanQbe.T.Examples.Arisca.Src.Poly
import LeanQbe.T.Examples.Arisca.Proofs.Poly.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
meta import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
import Kraken.Separation

/-!
# WP Soundness Proof for `ar_mcmp` (`Arisca.Proofs.Poly.ar_mcmp`)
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
open LeanQbe.T.Examples.Arisca.Src.Poly

private theorem ar_mcmp_shared_wp (Γ : T.Env) :
    ∀ aPtr bPtr m Q X, arMcmpSharedPre aPtr bPtr m Q →
      Func.wp Γ ar_mcmp_body (aPtr, bPtr, ⟨⟩) m Q X := by
  rintro aPtr bPtr m Q X ⟨base, xs, offA, offB, R, haPtr, hbPtr, hA, hB, hlt32, hm, hQ⟩
  subst haPtr; subst hbPtr
  have hA0 : offA < xs.length := hA.1
  have hB0 : offB < xs.length := hB.1
  unfold Func.wp ar_mcmp_body
  sym =>
    fsteps_nogrp
    · fsteps
      · tactic => intro heq; exact absurd heq (by decide)
      · tactic => intro heq; exact absurd heq (by decide)
    · ftactic =>
        have hlen_eq : xs.getD offA 0#32 = xs.getD offB 0#32 := by
          rw [getD_eq_getElem xs 0#32 hA0, getD_eq_getElem xs 0#32 hB0]
          simpa using ‹xs[4 * offA / 4]'_ = xs[4 * offB / 4]'_›
        have hlenNat : (xs.getD offA 0#32).toNat = (xs.getD offB 0#32).toNat :=
          congrArg BitVec.toNat hlen_eq
        refine wp_loop_group (fun rem ⟨i, ⟨⟩⟩ m' =>
            m' = m ∧ 1 ≤ i.toNat ∧ i.toNat ≤ (xs.getD offA 0#32).toNat + 1 ∧
            rem = (xs.getD offA 0#32).toNat + 1 - i.toNat ∧
            (∀ k, 1 ≤ k → k < i.toNat →
              xs.getD (offA + k) 0#32 = xs.getD (offB + k) 0#32))
          ?_ ?_
        · intro J rem ⟨i, ⟨⟩⟩ m' hrec ⟨hm', hi1, hile, hrem, hpref⟩
          subst hm'
          ar_hsteps
          · have hilt : i.toNat ≤ (xs.getD offA 0#32).toNat := by
              rw [getD_eq_getElem xs 0#32 hA0]; simpa using hc
            have hlt_a : offA + i.toNat < xs.length := by have := hA.2; omega
            have hlt_b : offB + i.toNat < xs.length := by have := hB.2; omega
            try ar_hsteps
            · exact wp_load_arr32_idx (base := base) (off := offA) (i := i) rfl hlt_a hm (by
                try ar_hsteps
                · exact wp_load_arr32_idx (base := base) (off := offB) (i := i) rfl hlt_b hm (by
                    ar_hsteps
                    · try ar_hsteps
                      · exact wp_load_arr32_idx (base := base) (off := offA) (i := i) rfl hlt_a
                          hm (by
                          try ar_hsteps
                          · exact wp_load_arr32_idx (base := base) (off := offB) (i := i) rfl
                              hlt_b hm (by
                              ar_hsteps
                              · exact hQ (-1#32) (fun heq => absurd heq (by decide))
                              · exact hQ 1#32 (fun heq => absurd heq (by decide))))
                    · have hi_eq :
                          xs.getD (offA + i.toNat) 0#32 = xs.getD (offB + i.toNat) 0#32 := by
                        rw [getD_eq_getElem xs 0#32 hlt_a, getD_eq_getElem xs 0#32 hlt_b]
                        exact ‹xs[offA + i.toNat]'hlt_a = xs[offB + i.toNat]'hlt_b›
                      have hip1 : (i + 1).toNat = i.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega : i.toNat + 1 < 2 ^ 32)]
                      exact hrec ((xs.getD offA 0#32).toNat + 1 - (i + 1).toNat)
                        (i + 1, ⟨⟩) m' (by omega)
                        ⟨rfl, by omega, by omega, rfl, fun k hk1 hklt => by
                          by_cases hki : k = i.toNat
                          · subst hki; exact hi_eq
                          · exact hpref k hk1 (by omega)⟩))
          · refine hQ 0#32 (fun _ => ?_)
            have hi_eq : i.toNat = (xs.getD offA 0#32).toNat + 1 := by
              have hlt' : (xs[4 * offA / 4]'(by simpa using hA0)).toNat < i.toNat :=
                BitVec.not_le.mp hc
              have h0 : (xs[4 * offA / 4]'(by simpa using hA0)).toNat =
                  (xs.getD offA 0#32).toNat := by
                symm; exact congrArg BitVec.toNat (by simpa using getD_eq_getElem xs 0#32 hA0)
              omega
            simp only [symListAt, hlenNat]
            apply List.map_congr_left
            intro k hk
            rw [List.mem_range] at hk
            have heq := hpref (k + 1) (by omega) (by omega)
            rw [show offA + 1 + k = offA + (k + 1) by omega,
              show offB + 1 + k = offB + (k + 1) by omega, heq]
        · intro J hJ
          sym =>
            fsteps_nogrp
            tactic =>
              have h1_nat : (1#32 : BitVec 32).toNat = 1 := rfl
              exact hJ ((xs.getD offA 0#32).toNat + 1 - 1) (1#32, ⟨⟩) m
                ⟨rfl, by decide, by rw [h1_nat]; omega, rfl, fun k hk1 hklt => by omega⟩

private theorem ar_mcmp_slice_wp (Γ : T.Env) :
    ∀ aPtr bPtr m Q X, arMcmpSlicePre aPtr bPtr m Q →
      Func.wp Γ ar_mcmp_body (aPtr, bPtr, ⟨⟩) m Q X := by
  rintro aPtr bPtr m Q X ⟨ma, mb, R, hA, hB, hlt32, hm, hQ⟩
  have hA0 : 0 < ma.length := hA.1
  have hB0 : 0 < mb.length := hB.1
  unfold Func.wp ar_mcmp_body
  sym =>
    fsteps_nogrp
    · fsteps
      · tactic => intro heq; exact absurd heq (by decide)
      · tactic => intro heq; exact absurd heq (by decide)
    · ftactic =>
        have hlen_eq : ma.getD 0 0#32 = mb.getD 0 0#32 := by
          rw [getD_eq_getElem ma 0#32 hA0, getD_eq_getElem mb 0#32 hB0]
          simpa using ‹ma[0]'_ = mb[0]'_›
        have hlenNat : (ma.getD 0 0#32).toNat = (mb.getD 0 0#32).toNat :=
          congrArg BitVec.toNat hlen_eq
        have hmA : (array (t := i32) aPtr ma ⋆ (array (t := i32) bPtr mb ⋆ R)) m :=
          sep_cast hm (by ac_rfl)
        have hmB : (array (t := i32) bPtr mb ⋆ (array (t := i32) aPtr ma ⋆ R)) m :=
          sep_cast hm (by ac_rfl)
        refine wp_loop_group (fun rem ⟨i, ⟨⟩⟩ m' =>
            m' = m ∧ 1 ≤ i.toNat ∧ i.toNat ≤ (ma.getD 0 0#32).toNat + 1 ∧
            rem = (ma.getD 0 0#32).toNat + 1 - i.toNat ∧
            (∀ k, 1 ≤ k → k < i.toNat → ma.getD k 0#32 = mb.getD k 0#32))
          ?_ ?_
        · intro J rem ⟨i, ⟨⟩⟩ m' hrec ⟨hm', hi1, hile, hrem, hpref⟩
          subst hm'
          ar_hsteps
          · have hilt : i.toNat ≤ (ma.getD 0 0#32).toNat := by
              rw [getD_eq_getElem ma 0#32 hA0]; exact hc
            have hlt_a : i.toNat < ma.length := by have := hA.2; omega
            have hlt_b : i.toNat < mb.length := by have := hB.2; omega
            ar_hsteps
            · exact hQ (-1#32) (fun heq => absurd heq (by decide))
            · exact hQ 1#32 (fun heq => absurd heq (by decide))
            · have hi_eq : ma.getD i.toNat 0#32 = mb.getD i.toNat 0#32 := by
                rw [getD_eq_getElem ma 0#32 hlt_a, getD_eq_getElem mb 0#32 hlt_b]
                simpa [Nat.mod_eq_of_lt (by omega : i.toNat < 2 ^ 64)] using
                  ‹ma[i.toNat % 2 ^ 64] = mb[i.toNat % 2 ^ 64]›
              have hip1 : (i + 1).toNat = i.toNat + 1 := by
                rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega : i.toNat + 1 < 2 ^ 32)]
              exact hrec ((ma.getD 0 0#32).toNat + 1 - (i + 1).toNat)
                (i + 1, ⟨⟩) m' (by omega)
                ⟨rfl, by omega, by omega, rfl, fun k hk1 hklt => by
                  by_cases hki : k = i.toNat
                  · subst hki; exact hi_eq
                  · exact hpref k hk1 (by omega)⟩
          · refine hQ 0#32 (fun _ => ?_)
            have hi_eq : i.toNat = (ma.getD 0 0#32).toNat + 1 := by
              have hlt' := BitVec.not_le.mp hc
              have h0 : (ma[0 + 0]'(by simpa using hA0)).toNat = (ma.getD 0 0#32).toNat := by
                symm; exact congrArg BitVec.toNat (getD_eq_getElem ma 0#32 hA0)
              have hlt_nat : (ma[0 + 0]'(by simpa using hA0)).toNat < i.toNat := hlt'
              omega
            simp only [symListAt, Nat.zero_add, hlenNat]
            apply List.map_congr_left
            intro k hk
            rw [List.mem_range] at hk
            rw [Nat.add_comm 1 k, hpref (k + 1) (by omega) (by omega)]
        · intro J hJ
          sym =>
            fsteps_nogrp
            tactic =>
              have h1_nat : (1#32 : BitVec 32).toNat = 1 := rfl
              exact hJ ((ma.getD 0 0#32).toNat + 1 - 1) (1#32, ⟨⟩) m
                ⟨rfl, by decide, by rw [h1_nat]; omega, rfl, fun k hk1 hklt => by omega⟩

/-- WP soundness proof for `ar_mcmp` against `arMcmpCombSpec` (shared-array and
disjoint-slice modes). -/
public theorem ar_mcmp_wp (Γ : T.Env) :
    ∀ xs m Q X, arMcmpCombSpec xs m Q X → Func.wp Γ ar_mcmp_body xs m Q X := by
  rintro ⟨aPtr, bPtr, ⟨⟩⟩ m Q X (h | h)
  · exact ar_mcmp_shared_wp Γ aPtr bPtr m Q X h
  · exact ar_mcmp_slice_wp Γ aPtr bPtr m Q X h

end LeanQbe.T.Examples.Arisca.Proofs.Poly
