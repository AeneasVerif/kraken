/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_aalloc
public import LeanQbe.T.Examples.Arisca.Src.Header
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proof for `ar_aalloc` (`Arisca.Proofs.Header.ar_aalloc`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Header

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Src.Header

/-- WP soundness proof for `ar_aalloc` against `arAallocSpec`. -/
public theorem ar_aalloc_wp (Γ : Env) :
    ∀ xs m Q X, arAallocSpec xs m Q X → Func.wp Γ ar_aalloc_body xs m Q X := by
  rintro ⟨cx, nbytes, ⟨⟩⟩ m Q X ⟨s, R, hwpos, htop, hfit, hm, hQ⟩
  have hpad_nat := bv64_pad8_toNat s.top
  sym =>
    fsteps
    · ftactic => exact hQ 0#64 s m (Or.inl ⟨rfl, rfl, hm⟩)
    · ftactic => exact hQ 0#64 s m (Or.inl ⟨rfl, rfl, hm⟩)
    · ftactic =>
        let pad := (8 - s.top.toNat % 8) % 8
        let t := s.top.toNat + pad
        have hpad_le : pad ≤ s.wlen.toNat - s.top.toNat := by dsimp only [pad]; wnf_omega
        have hfit_bytes : pad + nbytes.toNat ≤ s.wlen.toNat - s.top.toNat := by
          dsimp only [pad]; wnf_omega
        have hadr1 : s.top + ((8 - (s.top &&& 7)) &&& 7) = BitVec.ofNat 64 t := by
          apply BitVec.eq_of_toNat_eq; dsimp only [t, pad]; wnf_omega
        have htop_eq : s.top + ((8 - (s.top &&& 7)) &&& 7) + nbytes =
            BitVec.ofNat 64 (t + nbytes.toNat) := by
          apply BitVec.eq_of_toNat_eq; dsimp only [t, pad]; wnf_omega
        have hret_ne : s.w + BitVec.ofNat 64 t ≠ 0#64 := by
          intro h0; have := congrArg BitVec.toNat h0; dsimp only [t, pad] at this; wnf_omega
        rw [hadr1]
        exact hQ (s.w + BitVec.ofNat 64 t) { s with top := BitVec.ofNat 64 (t + nbytes.toNat) } _
          (Or.inr ⟨hret_ne, by omega, rfl, rfl, by rw [htop_eq] at *; framecalc⟩)

end LeanQbe.T.Examples.Arisca.Proofs.Header
