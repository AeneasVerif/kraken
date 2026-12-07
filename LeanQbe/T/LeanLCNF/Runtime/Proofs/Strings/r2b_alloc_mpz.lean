/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Strings
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.r2b_alloc_mpz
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
# WP Soundness Proof for `r2b_alloc_mpz` (`Runtime.Proofs.Strings.r2b_alloc_mpz`)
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

/-- `Γ`-parametric WP soundness proof for `r2b_alloc_mpz` against `r2bAllocMpzSpec`. -/
public theorem r2b_alloc_mpz_wp (Γ : Env)
    (hlcnf_alloc : Γ.Has "lcnf_alloc" lcnfAllocRemSpec) :
    ∀ xs m Q X, r2bAllocMpzSpec xs m Q X → Func.wp Γ r2b_alloc_mpz_body xs m Q X := by
  intro ⟨rt, cap, sz, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, r2b_alloc_mpz_body, r2bAllocMpzSpec] at hPre ⊢
  by_cases hvalid : sz.toNat ≤ cap.toNat ∧ cap.toNat ≤ 33554429
  · rw [ite_eq_left hvalid] at hPre
    rcases hPre with ⟨st, R, hav, hm, hk⟩
    have hcapLe := hvalid.2
    have hszEq := mpz_sz_mask_toNat cap hcapLe
    have hszLe : ((16 : BitVec 64) + 8 * cap).toNat ≤ 268435448 := by
      rw [hszEq]; unfold mpzAllocBytes; omega
    have hid : align8 (mpzAllocBytes cap.toNat) = mpzAllocBytes cap.toNat := by
      unfold mpzAllocBytes align8; omega
    r2b_steps
    r2b_call hlcnf_alloc
    dsimp only [lcnfAllocRemSpec, vals, Tup.map, Arg.val]
    rw [hszEq, hid]
    refine ⟨st, R, by rw [← hszEq]; exact hszLe, ?_, ?_, hav, hm,
      fun p st' m1 hp0 hp8 hpr hrem1 hrem2 hm1 => ?_⟩
    · unfold mpzAllocBytes rtMinObjBytes; omega
    · unfold mpzAllocBytes rtMaxObjBytes; omega
    · have hge16 : 16 ≤ mpzAllocBytes cap.toNat := by unfold mpzAllocBytes; omega
      have hfit16 : mpzAllocBytes cap.toNat ≤ 2 ^ 64 := by unfold mpzAllocBytes; omega
      have hm1' : ∃ w0 w1 : BitVec 64,
          (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ region (p + 16#64) (8 * cap.toNat) ⋆
            rtC0Inv rt st' ⋆ R) m1 := by
        have hremEq : mpzAllocBytes cap.toNat - 16 = 8 * cap.toNat := by
          unfold mpzAllocBytes; omega
        rw [← hremEq]; framecalc
      obtain ⟨w0, w1, hm1'⟩ := hm1'
      clear hm1
      have hsh : sz <<< (BitVec.signExtend 64 32#32) = sz <<< (32 : Nat) := by
        rw [BitVec.shiftLeft_eq']; rfl
      have hhdr : mpzHeaderWord = 18014398509481984001#64 := rfl
      sym =>
        fsteps
        ftactic => refine hk p st' _ hp0 hp8 hpr hrem1 hrem2 ?_
        rw [← hsh, hhdr]
        framecalc
  · rw [ite_eq_right hvalid] at hPre
    r2b_steps <;> first
      | exact hPre
      | (exfalso
         have h1 : ¬ (33554429#64).toNat < cap.toNat := by assumption
         have h2 : ¬ cap.toNat < sz.toNat := by assumption
         omega)

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings
