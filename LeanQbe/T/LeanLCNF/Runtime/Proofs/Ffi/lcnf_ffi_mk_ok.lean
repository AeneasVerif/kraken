/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_mk_ok
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_alloc
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.Basic
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Ffi
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `lcnf_ffi_mk_ok` (`Runtime.Proofs.Ffi.lcnf_ffi_mk_ok`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi

open LeanQbe.T
open LeanQbe.T.C0HeadStep
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

local macro "ffi_steps" : tactic => `(tactic| (try change LeanQbe.T.wp _ _ _ _ _; c0_hsteps))
local macro "ffi_call" h:ident : tactic =>
  `(tactic| (refine LeanQbe.T.wp_call_of_spec _ _ ($h _ _ _ _ ?_); try c0_let_simp))

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_mk_ok`. -/
public theorem lcnf_ffi_mk_ok_wp (Γ : Env) (hAlloc : Γ.Has "lcnf_alloc" lcnfAllocRemSpec) :
    ∀ xs m Q X, ffiMkOkSpec xs m Q X →
      Func.wp Γ lcnf_ffi_mk_ok_body xs m Q X := by
  intro ⟨rt, val, ⟨⟩⟩ m Q X ⟨st, R, hm, hPost⟩
  dsimp only [Func.wp, lcnf_ffi_mk_ok_body]
  by_cases hrem : 16 ≤ st.rem
  · rw [ite_eq_left hrem] at hPost
    ffi_steps
    · exfalso; have := st.curLeEnd; omega
    · exfalso; have := ffi_sub_rem st; have : (16 : BitVec 64).toNat = 16 := rfl; omega
    · ffi_call hAlloc
      dsimp only [lcnfAllocRemSpec, vals, Tup.map, Arg.val]
      refine ⟨st, R, by decide, by decide, by decide, Or.inr hrem, hm,
        fun p st' m1 hp0 hp8 hpr hremLe hremLo hm1 => ?_⟩
      rw [show align8 (BitVec.toNat 16) = 16 by decide] at hm1
      obtain ⟨w0, w1, hp2⟩ := region_to_2cells_rem_ffi (by decide) (by decide)
        (by framecalc using hm1 : (region p 16 ⋆ (rtC0Inv rt st' ⋆ R)) m1)
      clear hm1
      change LeanQbe.T.wp _ _ _ _ _
      sym =>
        fsteps
        ftactic =>
          refine hPost p st' _ hp0 hp8 hpr hremLe hremLo (mkFfiResOkObj_canon hp0 hp8) ?_
          rw [lcnfObjMem_mkFfiResOkObj]
          unfold ffiResOkHeader
        framecalc [-FC.cell64_eq_bytes]
  · rw [ite_eq_right hrem] at hPost
    ffi_steps <;> first
      | exact hPost
      | (exfalso; have := ffi_sub_rem st; have : (16 : BitVec 64).toNat = 16 := rfl; omega)

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi
