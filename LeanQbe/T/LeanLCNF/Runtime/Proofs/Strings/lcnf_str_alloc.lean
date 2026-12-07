/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Strings
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.lcnf_str_alloc
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.r2b_str_alloc_cap
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.C0MemTactics
meta import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.C0MemTactics

/-!
# WP Soundness Proof for `lcnf_str_alloc` (`Runtime.Proofs.Strings.lcnf_str_alloc`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings

open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

local macro "r2b_steps" : tactic => `(tactic| (try change LeanQbe.T.wp _ _ _ _ _; lc_hsteps))
local macro "r2b_call" h:ident : tactic =>
  `(tactic| (refine LeanQbe.T.wp_call_of_spec _ _ ($h _ _ _ _ ?_); try lc_hstraight))

/-- `Γ`-parametric WP soundness proof for `lcnf_str_alloc` against `lcnfStrAllocSpec`. -/
public theorem lcnf_str_alloc_wp (Γ : Env)
    (hr2b_str_alloc_cap : Γ.Has "r2b_str_alloc_cap" r2bStrAllocCapSpec) :
    ∀ xs m Q X, lcnfStrAllocSpec xs m Q X → Func.wp Γ lcnf_str_alloc_body xs m Q X := by
  intro ⟨rt, sz, len, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, lcnf_str_alloc_body, lcnfStrAllocSpec] at hPre ⊢
  by_cases hov : strMaxCap ≤ sz.toNat
  · rw [ite_eq_left hov] at hPre
    unfold strMaxCap at hov
    r2b_steps
    exact hPre
  · rw [ite_eq_right hov] at hPre
    rcases hPre with ⟨st, R, hav, hm, hk⟩
    have hlt : sz.toNat < 268435415 := by unfold strMaxCap at hov; omega
    have hcapNat : (sz + 1).toNat = sz.toNat + 1 := by
      simp [BitVec.toNat_add]; omega
    r2b_steps
    r2b_call hr2b_str_alloc_cap
    dsimp only [r2bStrAllocCapSpec, vals, Tup.map, Arg.val]
    rw [ite_eq_left (by rw [hcapNat]; unfold strMaxCap; omega)]
    rw [hcapNat]
    exact ⟨st, R, hav, hm, hk⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings
