/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0FfiPilot
public import LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot.lcnf_c0_kissat_raw
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_get_end
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_carve_scratch
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_restore_scratch
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.FfiPilot
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `lcnf_c0_kissat_raw` (`Runtime.Proofs.FfiPilot.lcnf_c0_kissat_raw`)

Proves `lcnf_c0_kissat_raw_wp` for `lcnf_c0_kissat_raw.body` against `pilotKissatRawSpec`
(`Γ`-parametric, `set_option framecalc.check true`, zero `public section`, zero legacy or hub
imports).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.LcnfC0FfiPilot
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
open LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Plain
open scoped LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC

local macro "fp_steps" : tactic => `(tactic| (try change LeanQbe.T.wp _ _ _ _ _; c0_hfast))
local macro "fp_call " h:ident : tactic =>
  `(tactic| refine LeanQbe.T.wp_call_of_spec _ _ ($h _ _ _ _ ?_))

/-- WP soundness proof for `lcnf_c0_kissat_raw` against `pilotKissatRawSpec`. -/
public theorem lcnf_c0_kissat_raw_wp (Γ : Env)
    (hGetEnd : Γ.Has "lcnf_ffi_get_end" ffiGetEndSpec)
    (hCarve : Γ.Has "lcnf_ffi_carve_scratch" ffiCarveScratchSpec)
    (hSolve : Γ.Has "kissat_solve_bytes" plainSolveBytesCoreSpec)
    (hRestore : Γ.Has "lcnf_ffi_restore_scratch" ffiRestoreScratchSpec) :
    ∀ xs m Q X, pilotKissatRawSpec xs m Q X →
      Func.wp Γ lcnf_c0_kissat_raw.body xs m Q X := by
  intro ⟨rt, cnfPtr, cnfLen, workReq, fuel, ⟨⟩⟩ m Q X
    ⟨st, cnfBytes, R, hcl, hcfit, hm, hPost⟩
  dsimp only [Func.wp, lcnf_c0_kissat_raw, lcnf_c0_kissat_raw_body]
  by_cases hvalid : workReq = 0#64 ∨ 2 ^ 64 - 8 < workReq.toNat
  · have hnotOk : ¬ ffiCarveOk st workReq := fun h => by
      rcases hvalid with h0 | hhi
      · exact h.1 h0
      · have := h.2.1; omega
    rw [ite_eq_right hnotOk] at hPost
    sym => fsteps
  · have hnz : workReq ≠ 0#64 := fun h => hvalid (Or.inl h)
    have hhi : workReq.toNat ≤ 2 ^ 64 - 8 := by omega
    have hwcapBv := ffiCarveWcap_bv_eq hhi
    fp_steps <;> first
      | (exfalso; exact hnz (by assumption))
      | (exfalso
         have hgt : (18446744073709551608 : BitVec 64).toNat < workReq.toNat := by assumption
         rw [show (18446744073709551608 : BitVec 64).toNat = 2 ^ 64 - 8 from by decide] at hgt
         omega)
      | (fp_call hGetEnd
         dsimp only [ffiGetEndSpec, vals, Tup.map, Arg.val]
         refine ⟨st, bytes cnfPtr cnfBytes ⋆ R, sep_ac hm, ?_⟩
         fp_steps
         fp_call hCarve
         dsimp only [ffiCarveScratchSpec, vals, Tup.map, Arg.val]
         refine ⟨st, bytes cnfPtr cnfBytes ⋆ R, sep_ac hm, ?_⟩
         by_cases hok : ffiCarveOk st workReq
         · rw [dite_eq_left hok]
           rw [ite_eq_left hok] at hPost
           intro m1 hwptrNz hwptrMod hwcapGe hpresEnd hmidEnd hm1
           have hwprops := ffiCarveWptr_props hok
           let wptr := ffiCarveWptr st workReq
           let wend := ffiCarveWend st.hdr.s_end
           let wcap := ffiCarveWcap workReq
           let tailPad := st.hdr.s_end.toNat - wend.toNat
           let stCarved := st.withEnd wptr hwprops.2.2.2.2.1
           have hwfit : wptr.toNat + wcap < 2 ^ 64 := by
             have hsum := ffiCarve_wptr_add_wcap hok
             have := (ffiCarveWend st.hdr.s_end).isLt
             change wptr.toNat + wcap = (ffiCarveWend st.hdr.s_end).toNat at hsum
             omega
           fp_steps <;> first
             | (exfalso; exact hwptrNz (by assumption))
             | (rw [show (7 : BitVec 64) = 7#64 from rfl,
                  show (18446744073709551608 : BitVec 64) = 0xfffffffffffffff8#64 from rfl,
                  hwcapBv]
                fp_call hSolve
                dsimp only [plainSolveBytesCoreSpec, vals, Tup.map, Arg.val]
                refine ⟨cnfBytes, wcap, rtC0Inv rt stCarved ⋆ region wend tailPad ⋆ R,
                  hcl, rfl, hcfit, hwfit, (by framecalc [-FC.region_open]),
                  fun r m2 hr hu hs hunsW hsatW hm2 => ?_⟩
                fp_steps
                fp_call hRestore
                dsimp only [ffiRestoreScratchSpec, vals, Tup.map, Arg.val]
                refine ⟨stCarved, wptr, wend, wcap, tailPad, bytes cnfPtr cnfBytes ⋆ R,
                  hmidEnd, hwprops.2.2.2.2.2.2.2.2, ffiCarve_wptr_add_wcap hok,
                  ffiCarve_wend_add_tail st, (by framecalc [-FC.region_open]),
                  fun stRestored m3 hpresR hendR hremR hm3 => ?_⟩
                fp_steps
                have hremEq : stRestored.rem = st.rem := by
                  rw [hremR]; exact ffiCarve_rem_reclaim hok
                exact hPost r stRestored m3 hr hu hs hunsW hsatW
                  (hpresEnd.trans hpresR) hendR hremEq (by framecalc [-FC.region_open]))
         · rw [dite_eq_right hok]
           rw [ite_eq_right hok] at hPost
           fp_steps <;> first
             | exact hPost
             | (exfalso; exact ‹(0#64 : BitVec 64) ≠ 0#64› rfl))

end LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot
