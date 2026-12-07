/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_msig
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_sigbit
public import LeanQbe.T.Examples.Arisca.Src.Poly
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Sem
import LeanQbe.T.Examples.Arisca.Proofs.Poly.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
meta import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics

/-!
# WP Soundness Proof for `ar_msig` (`Arisca.Proofs.Poly.ar_msig`)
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

/-- WP soundness proof for `ar_msig` against `arMsigSpec`. -/
public theorem ar_msig_wp (Γ : T.Env)
    (hSig : Γ.Has "ar_sigbit" arSigbitSpec) :
    ∀ xs m Q X, arMsigSpec xs m Q X → Func.wp Γ ar_msig_body xs m Q X := by
  rintro ⟨mPtr, ⟨⟩⟩ m Q X ⟨base, xs, off, R, hmPtr, hM, hlt32, hm, hQ⟩
  subst hmPtr
  have hM0 : off < xs.length := hM.1
  unfold Func.wp ar_msig_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_group (fun rem ⟨g, i, ⟨⟩⟩ m' =>
          m' = m ∧ 1 ≤ i.toNat ∧ i.toNat ≤ (xs.getD off 0#32).toNat + 1 ∧
          rem = (xs.getD off 0#32).toNat + 1 - i.toNat ∧
          ∀ t, 1 ≤ t → t < i.toNat → (g &&& sigBit (xs.getD (off + t) 0#32)) ≠ 0#64) ?_ ?_
      · intro J rem ⟨g, i, ⟨⟩⟩ m' hrec ⟨hm', hi1, hile, hrem, hsig⟩
        subst hm'
        ar_hsteps
        · have hilt : i.toNat ≤ (xs.getD off 0#32).toNat := by
            rw [getD_eq_getElem xs 0#32 hM0]; simpa using hc
          have hlt_m : off + i.toNat < xs.length := by have := hM.2; omega
          try ar_hsteps
          · exact wp_load_arr32_idx (base := base) (off := off) (i := i) rfl hlt_m hm (by
              ar_hsteps
              refine wp_call_of_spec _ _ (hSig _ _ _ _ (fun ret hret => ?_))
              ar_hsteps
              have hip1 : (i + 1).toNat = i.toNat + 1 := by
                rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega : i.toNat + 1 < 2 ^ 32)]
              refine hrec ((xs.getD off 0#32).toNat + 1 - (i + 1).toNat)
                (g ||| ret, i + 1, ⟨⟩) m' (by omega) ⟨rfl, by omega, by omega, rfl, ?_⟩
              intro t ht1 htlt
              rw [hip1] at htlt
              dsimp only [Arg.val] at hret
              rw [hret]
              by_cases hti : t = i.toNat
              · rw [hti, getD_eq_getElem xs 0#32 hlt_m]
                exact or_and_sigBit_ne_zero g (xs[off + i.toNat]'hlt_m)
              · exact and_sigBit_or_left (hsig t ht1 (by omega)))
        · refine hQ g (fun x hx => ?_)
          have hi_eq : i.toNat = (xs.getD off 0#32).toNat + 1 := by
            have hlt' : (xs[4 * off / 4]'(by simpa using hM0)).toNat < i.toNat :=
              BitVec.not_le.mp hc
            have h0 : (xs[4 * off / 4]'(by simpa using hM0)).toNat =
                (xs.getD off 0#32).toNat := by
              symm; exact congrArg BitVec.toNat (by simpa using getD_eq_getElem xs 0#32 hM0)
            omega
          rw [mem_symListAt_iff] at hx
          obtain ⟨t, ht1, htle, rfl⟩ := hx
          have hne := hsig t ht1 (by omega)
          rwa [BitVec.ofNat_toNat]
      · intro J hJ
        sym =>
          fsteps_nogrp
          tactic =>
            have h1_nat : (1#32 : BitVec 32).toNat = 1 := rfl
            exact hJ ((xs.getD off 0#32).toNat + 1 - 1) (0#64, 1#32, ⟨⟩) m
              ⟨rfl, by decide, by rw [h1_nat]; omega, rfl, fun t ht1 htlt => by omega⟩

end LeanQbe.T.Examples.Arisca.Proofs.Poly
