/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_nat_bytes_ptr
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.Basic
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `lcnf_ffi_nat_bytes_ptr` (`Runtime.Proofs.Ffi.lcnf_ffi_nat_bytes_ptr`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi

open LeanQbe.T
open scoped LeanQbe.T.FC LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
  LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.FcRec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_nat_bytes_ptr`. -/
public theorem lcnf_ffi_nat_bytes_ptr_wp (Γ : Env) :
    ∀ xs m Q X, ffiNatBytesPtrSpec xs m Q X →
      Func.wp Γ lcnf_ffi_nat_bytes_ptr_body xs m Q X := by
  intro ⟨rt, a, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, lcnf_ffi_nat_bytes_ptr_body, ffiNatBytesPtrSpec] at hPre ⊢
  change LeanQbe.T.wp _ _ _ _ _
  by_cases hodd : (a &&& 1#64) ≠ 0#64
  · rw [ite_eq_left hodd] at hPre
    rcases hPre with ⟨scr, scrLimbs, R, hcapLt, hm, hPost⟩
    by_cases hfail : scr = 0#64 ∨ scrLimbs.length = 0
    · rw [ite_eq_left hfail] at hPost
      sym =>
        fsteps
        all_goals ftactic =>
          first
            | exact hPost
            | (exfalso; exact hodd ‹(a &&& 1#64) = 0#64›)
            | (exfalso
               rcases hfail with rfl | h0
               · exact ‹(0#64 : BitVec 64) ≠ 0› rfl
               · apply ‹BitVec.ofNat 64 scrLimbs.length ≠ 0›
                 rw [h0]; rfl)
    · rw [ite_eq_right hfail] at hPost
      have hscrNz : scr ≠ 0#64 := fun h => hfail (Or.inl h)
      have hlenPos : 0 < scrLimbs.length :=
        Nat.pos_of_ne_zero fun h0 => hfail (Or.inr h0)
      rcases scrLimbs with _ | ⟨w0, tl⟩
      · simp at hlenPos
      · rw [array64_cons] at hm
        sym =>
          fsteps
          all_goals ftactic =>
            first
              | (try apply hPost
                 rw [List.set_cons_zero, array64_cons]
                 framecalc [-FC.cell64_eq_bytes])
              | (exfalso; c0_grind)
  · rw [ite_eq_right hodd] at hPre
    have heven : (a &&& 1#64) = 0#64 := Classical.not_not.mp hodd
    sym =>
      fsteps
      all_goals ftactic =>
        first
          | exact hPre
          | (exfalso; exact ‹(a &&& 1#64) ≠ 0› heven)

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi
