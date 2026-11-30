/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_nat_wrap_ok
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_nat_of_bytes
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_mk_ok
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.Basic
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# WP Soundness Proof for `lcnf_ffi_nat_wrap_ok` (`Runtime.Proofs.Ffi.lcnf_ffi_nat_wrap_ok`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi

open LeanQbe.T
open LeanQbe.T.C0HeadStep
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi

local macro "ffi2_steps" : tactic =>
  `(tactic| (try change LeanQbe.T.wp _ _ _ _ _; c0_hsteps))
local macro "ffi2_call" h:ident : tactic =>
  `(tactic| (refine LeanQbe.T.wp_call_of_spec _ _ ($h _ _ _ _ ?_); try c0_let_simp))

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_nat_wrap_ok`. -/
public theorem lcnf_ffi_nat_wrap_ok_wp (Γ : Env)
    (hNatOfBytes : Γ.Has "lcnf_ffi_nat_of_bytes" ffiNatOfBytesSpec)
    (hMkOk : Γ.Has "lcnf_ffi_mk_ok" ffiMkOkSpec) :
    ∀ xs m Q X, ffiNatWrapOkSpec xs m Q X →
      Func.wp Γ lcnf_ffi_nat_wrap_ok_body xs m Q X := by
  intro ⟨rt, srcPtr, len, ⟨⟩⟩ m Q X ⟨st, srcData, R, hlen, hm, hPost⟩
  dsimp only [Func.wp, lcnf_ffi_nat_wrap_ok_body]
  by_cases hle7 : len.toNat ≤ 7
  · rw [ite_eq_left hle7] at hPost
    by_cases hrem16 : 16 ≤ st.rem
    · rw [ite_eq_left hrem16] at hPost
      ffi2_steps <;> first
        | (ffi2_call hNatOfBytes
           dsimp only [ffiNatOfBytesSpec, vals, Tup.map, Arg.val]
           refine ⟨st, srcData, R, hlen, hm, ?_⟩
           rw [ite_eq_left hle7]
           ffi2_steps
           ffi2_call hMkOk
           dsimp only [ffiMkOkSpec, vals, Tup.map, Arg.val]
           refine ⟨st, bytes srcPtr srcData ⋆ R, by framecalc, ?_⟩
           rw [ite_eq_left hrem16]
           intro p st' m' hp0 hp8 hpr hremLe hremLo hokCanon hm'
           ffi2_steps
           exact hPost p st' m' hp0 hp8 hpr hremLe hremLo hokCanon (by framecalc))
        | (exfalso; have hc : st.hdr.s_end.toNat < st.hdr.s_cur.toNat := by assumption
           have := st.curLeEnd; omega)
        | (exfalso; try rw [ffi_sub_rem st] at *
           try rw [show (16 : BitVec 64).toNat = 16 from rfl] at *; omega)
    · rw [ite_eq_right hrem16] at hPost
      ffi2_steps <;> first
        | exact hPost
        | (exfalso; try rw [ffi_sub_rem st] at *
           try rw [show (16 : BitVec 64).toNat = 16 from rfl] at *; omega)
  · rw [ite_eq_right hle7] at hPost
    have hgt7 : 7 < len.toNat := Nat.lt_of_not_le hle7
    by_cases hvalid : len.toNat ≤ ffiNatMaxBytes ∧ natSAllocBytes len.toNat + 16 ≤ st.rem
    · rw [ite_eq_left hvalid] at hPost
      ffi2_steps <;> first
        | (ffi2_call hNatOfBytes
           dsimp only [ffiNatOfBytesSpec, vals, Tup.map, Arg.val]
           refine ⟨st, srcData, R, hlen, hm, ?_⟩
           rw [ite_eq_right hle7, ite_eq_left ⟨hvalid.1, by omega⟩]
           intro natP st1 newObj m1 hnat0 hnat8 hnatEven hpr1 hrem1Le hrem1Lo haddr hrtCan
             hmpzCan hm1
           ffi2_steps
           ffi2_call hMkOk
           dsimp only [ffiMkOkSpec, vals, Tup.map, Arg.val]
           refine ⟨st1, lcnfObjMem newObj ⋆ bytes srcPtr srcData ⋆ R, by framecalc, ?_⟩
           have hrem16 : 16 ≤ st1.rem := by omega
           rw [ite_eq_left hrem16]
           intro p st2 m2 hp0 hp8 hpr2 hrem2Le hrem2Lo hokCanon hm2
           ffi2_steps
           exact hPost p natP st2 newObj m2 hp0 hp8 hnat0 hnat8 hnatEven
             (RtC0State.PreservesMeta.trans hpr1 hpr2) (by omega) (by omega)
             haddr hrtCan hmpzCan hokCanon (by framecalc))
        | (unfold ffiNatMaxBytes at hvalid
           have hc := (by assumption : 268435431 < len.toNat); omega)
        | (have hc := (by assumption : st.hdr.s_end.toNat < st.hdr.s_cur.toNat)
           have := st.curLeEnd; omega)
        | (exfalso; try rw [ffi_sub_rem st] at *
           try rw [ffi_nat_wrap_sz_rhs_eq len hvalid.1 hgt7] at *; omega)
    · rw [ite_eq_right hvalid] at hPost
      by_cases hcap : len.toNat ≤ ffiNatMaxBytes
      · ffi2_steps <;> first
          | exact hPost
          | (unfold ffiNatMaxBytes at hcap
             have hc := (by assumption : 268435431 < len.toNat); omega)
          | (have hc := (by assumption : st.hdr.s_end.toNat < st.hdr.s_cur.toNat)
             have := st.curLeEnd; omega)
          | (exfalso; try rw [ffi_sub_rem st] at *
             try rw [ffi_nat_wrap_sz_rhs_eq len hcap hgt7] at *
             exact hvalid ⟨hcap, by omega⟩)
      · ffi2_steps <;> first
          | exact hPost
          | (unfold ffiNatMaxBytes at hcap
             have hc := (by assumption : ¬ 268435431 < len.toNat); omega)

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi
