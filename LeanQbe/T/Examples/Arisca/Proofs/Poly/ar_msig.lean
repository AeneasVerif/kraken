/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_msig
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_sigbit
public import LeanQbe.T.Examples.Arisca.Src.Poly
import LeanQbe.T.Examples.Arisca.Proofs.Poly.Basic
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `ar_msig` (`Arisca.Proofs.Poly.ar_msig`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Poly

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Src.Poly

/-- WP soundness proof for `ar_msig` against `arMsigSpec`. -/
public theorem ar_msig_wp (Γ : T.Env)
    (hSig : Γ.Has "ar_sigbit" arSigbitSpec) :
    ∀ xs m Q X, arMsigSpec xs m Q X → Func.wp Γ ar_msig_body xs m Q X := by
  rintro ⟨mPtr, ⟨⟩⟩ m Q X ⟨base, xs, off, R, hmPtr, hM, hlt32, hm, hQ⟩
  subst hmPtr
  have hM0 : off < xs.length := hM.1
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_group (fun rem ⟨g, i, ⟨⟩⟩ m' =>
          m' = m ∧ 1 ≤ i.toNat ∧ i.toNat ≤ (xs.getD off 0#32).toNat + 1 ∧
          rem = (xs.getD off 0#32).toNat + 1 - i.toNat ∧
          ∀ t, 1 ≤ t → t < i.toNat → (g &&& sigBit (xs.getD (off + t) 0#32)) ≠ 0#64) ?_ ?_
      · intro J rem ⟨g, i, ⟨⟩⟩ m' hrec ⟨hm', hi1, hile, hrem, hsig⟩
        subst hm'
        sym =>
          peel_blocks; fstep; fstep
          · ftactic =>
              have hilt : i.toNat ≤ (xs.getD off 0#32).toNat := by
                rw [getD_eq_getElem xs 0#32 hM0]
                exact BitVec.le_def.mp (by simpa using ‹i ≤ xs[_]'_›)
              have hlt_m : off + i.toNat < xs.length := by have := hM.2; omega
              sym =>
                fsteps; fcall hSig; fsteps
                ftactic =>
                  have hip1 : (i + 1).toNat = i.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega : i.toNat + 1 < 2 ^ 32)]
                  refine hrec ((xs.getD off 0#32).toNat + 1 - (i + 1).toNat)
                    (g ||| _, i + 1, ⟨⟩) m' (by omega) ⟨rfl, by omega, by omega, rfl, ?_⟩
                  intro t ht1 htlt
                  rw [hip1] at htlt
                  subst ‹_ = sigBit _›
                  by_cases hti : t = i.toNat
                  · rw [hti, getD_eq_getElem xs 0#32 hlt_m]
                    exact or_and_sigBit_ne_zero g (xs[off + i.toNat]'hlt_m)
                  · exact and_sigBit_or_left (hsig t ht1 (by omega))
          · fsteps
            ftactic =>
              intro x hx
              have hi_eq : i.toNat = (xs.getD off 0#32).toNat + 1 := by
                have h0 := congrArg BitVec.toNat (getD_eq_getElem xs 0#32 hM0)
                have hlt' : (xs[off]'hM0).toNat < i.toNat :=
                  BitVec.lt_def.mp (by simpa using BitVec.not_le.mp ‹¬ i ≤ xs[_]'_›)
                omega
              rw [mem_symListAt_iff] at hx
              obtain ⟨t, ht1, _, rfl⟩ := hx
              simpa [BitVec.ofNat_toNat] using hsig t ht1 (by omega)
      · intro J hJ
        sym =>
          fsteps_nogrp
          ftactic =>
            have h1_nat : (1#32 : BitVec 32).toNat = 1 := rfl
            exact hJ ((xs.getD off 0#32).toNat + 1 - 1) (0#64, 1#32, ⟨⟩) m
              ⟨rfl, by decide, by rw [h1_nat]; omega, rfl, fun _ _ _ => by omega⟩

end LeanQbe.T.Examples.Arisca.Proofs.Poly
