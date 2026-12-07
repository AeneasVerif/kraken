/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Strings
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.r2b_str_alloc_cap
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_alloc
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Strings
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.C0MemTactics
meta import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.C0MemTactics
import Kraken.Separation
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `r2b_str_alloc_cap` (`Runtime.Proofs.Strings.r2b_str_alloc_cap`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

local macro "r2b_steps" : tactic => `(tactic| (try change LeanQbe.T.wp _ _ _ _ _; lc_hsteps))
local macro "r2b_call" h:ident : tactic =>
  `(tactic| (refine LeanQbe.T.wp_call_of_spec _ _ ($h _ _ _ _ ?_); try lc_hstraight))

/-- `Γ`-parametric WP soundness proof for `r2b_str_alloc_cap` against `r2bStrAllocCapSpec`. -/
public theorem r2b_str_alloc_cap_wp (Γ : Env)
    (hlcnf_alloc : Γ.Has "lcnf_alloc" lcnfAllocRemSpec) :
    ∀ xs m Q X, r2bStrAllocCapSpec xs m Q X → Func.wp Γ r2b_str_alloc_cap_body xs m Q X := by
  intro ⟨rt, cap, sz, len, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, r2b_str_alloc_cap_body, r2bStrAllocCapSpec] at hPre ⊢
  by_cases hvalid : sz.toNat < strMaxCap ∧ sz.toNat < cap.toNat ∧ cap.toNat ≤ strMaxCap
  · rw [ite_eq_left hvalid] at hPre
    rcases hPre with ⟨st, R, hav, hm, hk⟩
    have hszMax : sz.toNat < 268435415 := by unfold strMaxCap at hvalid; exact hvalid.1
    have hszCap : sz.toNat < cap.toNat := hvalid.2.1
    have hcapMax : cap.toNat ≤ 268435415 := by unfold strMaxCap at hvalid; exact hvalid.2.2
    have hszEq : ((32 + cap + 7 &&& 18446744073709551608 : BitVec 64)).toNat =
        strAllocBytes cap.toNat := str_sz_mask_toNat cap hvalid.2.2
    have hszLe : ((32 + cap + 7 &&& 18446744073709551608 : BitVec 64)).toNat ≤ 268435448 := by
      rw [hszEq]; unfold strAllocBytes align8; omega
    have hid : align8 (strAllocBytes cap.toNat) = strAllocBytes cap.toNat :=
      align8_idemp (32 + cap.toNat)
    r2b_steps
    r2b_call hlcnf_alloc
    dsimp only [lcnfAllocRemSpec, vals, Tup.map, Arg.val]
    rw [show (~~~7 : BitVec 64) = 18446744073709551608 from by decide, hszEq, hid]
    refine ⟨st, R, by rw [← hszEq]; exact hszLe, ?_, ?_, hav, hm,
      fun p st' m1 hp0 hp8 hpr hrem1 hrem2 hm1 => ?_⟩
    · have := strAllocBytes_ge cap.toNat; unfold rtMinObjBytes; omega
    · unfold strAllocBytes align8 rtMaxObjBytes; omega
    · have hfit : strAllocBytes cap.toNat ≤ 2 ^ 64 := by
        unfold strAllocBytes align8; omega
      have hge32 : 32 + sz.toNat + 1 ≤ strAllocBytes cap.toNat := by
        have := strAllocBytes_ge cap.toNat; omega
      have hm1' : ∃ (w0 w1 w2 w3 : BitVec 64) (b0 : BitVec 8),
          (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
            cell64 (p + 24#64) w3 ⋆ region (p + 32#64) sz.toNat ⋆
            cell (t := i8) (p + 32#64 + sz) b0 ⋆
            region (p + 32#64 + sz + 1#64) (strAllocBytes cap.toNat - (32 + sz.toNat + 1)) ⋆
            rtC0Inv rt st' ⋆ R) m1 := by
        framecalc
      obtain ⟨w0, w1, w2, w3, b0, hm1'⟩ := hm1'
      clear hm1
      have hhdr : strHeaderWord = 17942622390420766721#64 := rfl
      have hzero : Int.toBytes 1 (BitVec.truncate 8 0#64).toInt = [(0 : UInt8)] := rfl
      sym =>
        fsteps
        ftactic => refine hk p st' _ hp0 hp8 hpr hrem1 hrem2 ?_
        rw [hhdr]
        framecalc
  · rw [ite_eq_right hvalid] at hPre
    unfold strMaxCap at hvalid
    r2b_steps <;> first
      | exact hPre
      | (exfalso
         have h1 : ¬ (268435415#64).toNat ≤ sz.toNat := by assumption
         have h2 : ¬ cap.toNat ≤ sz.toNat := by assumption
         have h3 : ¬ (268435415#64).toNat < cap.toNat := by assumption
         omega)

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings
