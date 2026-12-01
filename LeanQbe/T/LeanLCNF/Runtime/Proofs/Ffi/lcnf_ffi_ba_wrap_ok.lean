/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_ba_wrap_ok
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_ba_of_bytes
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_mk_ok
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.Basic
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# WP Soundness Proof for `lcnf_ffi_ba_wrap_ok` (`Runtime.Proofs.Ffi.lcnf_ffi_ba_wrap_ok`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi

open LeanQbe.T
open LeanQbe.T.C0HeadStep
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

local macro "ffi_steps" : tactic => `(tactic| (try change LeanQbe.T.wp _ _ _ _ _; c0_hsteps))
local macro "ffi_call" h:ident : tactic =>
  `(tactic| (refine LeanQbe.T.wp_call_of_spec _ _ ($h _ _ _ _ ?_); try c0_let_simp))

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_ba_wrap_ok`. -/
public theorem lcnf_ffi_ba_wrap_ok_wp (Γ : Env)
    (hBaOfBytes : Γ.Has "lcnf_ffi_ba_of_bytes" ffiBaOfBytesSpec)
    (hMkOk : Γ.Has "lcnf_ffi_mk_ok" ffiMkOkSpec) :
    ∀ xs m Q X, ffiBaWrapOkSpec xs m Q X →
      Func.wp Γ lcnf_ffi_ba_wrap_ok_body xs m Q X := by
  intro ⟨rt, srcPtr, len, ⟨⟩⟩ m Q X ⟨st, srcData, R, hlen, hm, hPost⟩
  dsimp only [Func.wp, lcnf_ffi_ba_wrap_ok_body]
  by_cases hvalid : len.toNat ≤ ffiBaMaxCap ∧ baAllocBytes len.toNat + 16 ≤ st.rem
  · rw [ite_eq_left hvalid] at hPost
    have hsum := ffi_ba_wrap_sz_toNat len hvalid.1
    ffi_steps
    · exfalso; unfold ffiBaMaxCap at hvalid
      have : (268435416 : BitVec 64).toNat = 268435416 := rfl; omega
    · exfalso; have := st.curLeEnd; omega
    · exfalso; have := ffi_sub_rem st; rw [← hsum] at hvalid; omega
    · ffi_call hBaOfBytes
      dsimp only [ffiBaOfBytesSpec, vals, Tup.map, Arg.val]
      refine ⟨st, srcData, R, hlen, hm, ?_⟩
      rw [ite_eq_left ⟨hvalid.1, by omega⟩]
      intro ba st1 m1 hba0 hba8 hpr1 hrem1Le hrem1Lo hbaCanon hm1
      ffi_steps
      ffi_call hMkOk
      dsimp only [ffiMkOkSpec, vals, Tup.map, Arg.val]
      refine ⟨st1, lcnfObjMem (mkBaObj ba 1#32 len.toNat srcData) ⋆ bytes srcPtr srcData ⋆ R,
        by framecalc, ?_⟩
      have hrem16 : 16 ≤ st1.rem := by omega
      rw [ite_eq_left hrem16]
      intro p st2 m2 hp0 hp8 hpr2 hrem2Le hrem2Lo hokCanon hm2
      ffi_steps
      exact hPost p ba st2 m2 hp0 hp8 hba0 hba8 (hpr1.trans hpr2) (by omega) (by omega)
        hbaCanon hokCanon (by framecalc)
  · rw [ite_eq_right hvalid] at hPost
    by_cases hcap : len.toNat ≤ ffiBaMaxCap
    · have hsum := ffi_ba_wrap_sz_toNat len hcap
      ffi_steps <;> first
        | exact hPost
        | (exfalso; unfold ffiBaMaxCap at hcap
           have : (268435416 : BitVec 64).toNat = 268435416 := rfl; omega)
        | (exfalso; have := ffi_sub_rem st; rw [← hsum] at hvalid
           exact hvalid ⟨hcap, by omega⟩)
    · ffi_steps <;> first
        | exact hPost
        | (exfalso; unfold ffiBaMaxCap at hcap
           have : (268435416 : BitVec 64).toNat = 268435416 := rfl; omega)

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi
