/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_restore_scratch
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.Basic
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Ffi
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `lcnf_ffi_restore_scratch` (`Runtime.Proofs.Ffi.lcnf_ffi_restore_scratch`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi

open LeanQbe.T
open scoped LeanQbe.T.FC LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.FcRec
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_restore_scratch`. -/
public theorem lcnf_ffi_restore_scratch_wp (Γ : Env) :
    ∀ xs m Q X, ffiRestoreScratchSpec xs m Q X →
      Func.wp Γ lcnf_ffi_restore_scratch_body xs m Q X := by
  intro ⟨rt, savedEnd, ⟨⟩⟩ m Q X
    ⟨stMid, wptr, wend, wcap, tailPad, R, hMidEnd, hadd1, hnat1, hnat2, hm, hk⟩
  dsimp only [Func.wp, lcnf_ffi_restore_scratch_body]
  have hmerge := rtC0Inv_restore_top_merge (st := stMid) hMidEnd hadd1 hnat1 hnat2
  have hle : stMid.hdr.s_cur.toNat ≤ savedEnd.toNat := by
    have := stMid.curLeEnd; rw [hMidEnd] at this; omega
  change LeanQbe.T.wp _ _ _ _ _
  sym =>
    fsteps
    ftactic =>
      refine hk (stMid.withEnd savedEnd hle) _
        (stMid.withEnd_preservesMetaExceptEnd savedEnd hle) rfl hmerge.2.1 ?_
      unfold rtC0Inv
      rw [← hmerge.1, LcnfC0Rt_At_eq_RtHdrRec_At]
      dsimp only [RtC0State.withEnd]
      simp only [toRtHdrRec_set_s_end, Std.ExtHashMap.sep_assoc] at *
      assumption

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi
