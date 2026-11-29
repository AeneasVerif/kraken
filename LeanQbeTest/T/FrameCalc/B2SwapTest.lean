module

import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbeTest.T.FrameCalc.Budget
import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# framecalc v2: Bedrock2 `swap.v` (`swap`, `bad_swap`, `swap_swap`), memory safety + frame

Port: `LeanQbeTest/T/FrameCalc/Bedrock2/Swap.lean`. Two `u64` cells `cell64 pa va ⋆ cell64 pb vb`;
the specs keep the cells (contents existential) and the frame `R`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace FCB2SwapTest

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0

c0_decl! swapmod "
void swap(u64 *a, u64 *b) {
  u64 t = *b;
  *b = *a;
  *a = t;
}

void bad_swap(u64 *a, u64 *b) {
  *b = *a;
  *a = *b;
}

void swap_swap(u64 *a, u64 *b) {
  swap(a, b);
  swap(a, b);
}
"

fc_budget 1600 in
theorem swap_safe (Γ : Env) (X : XPost) (pa pb va vb : BitVec 64) (R : Mem 64 → Prop)
    (m : Mem 64) (hm : (cell64 pa va ⋆ cell64 pb vb ⋆ R) m) :
    Func.wp Γ swap_body (pa, pb, ()) m
      (fun _ m' => ∃ va' vb' : BitVec 64, (cell64 pa va' ⋆ cell64 pb vb' ⋆ R) m') X := by
  sym =>
  fsteps
  all_goals framecalc

#eval Lean.collectAxioms ``swap_safe

fc_budget 1500 in
theorem bad_swap_safe (Γ : Env) (X : XPost) (pa pb va vb : BitVec 64) (R : Mem 64 → Prop)
    (m : Mem 64) (hm : (cell64 pa va ⋆ cell64 pb vb ⋆ R) m) :
    Func.wp Γ bad_swap_body (pa, pb, ()) m
      (fun _ m' => ∃ va' vb' : BitVec 64, (cell64 pa va' ⋆ cell64 pb vb' ⋆ R) m') X := by
  sym =>
  fsteps
  all_goals framecalc

#eval Lean.collectAxioms ``bad_swap_safe

fc_budget 1200 in
/-- `spec_of_swap_same` (aliased arguments), frame-only: one cell, `pb = pa` from the E-graph. -/
theorem swap_same_safe (Γ : Env) (X : XPost) (pa pb va : BitVec 64) (R : Mem 64 → Prop)
    (m : Mem 64) (hab : pb = pa) (hm : (cell64 pa va ⋆ R) m) :
    Func.wp Γ swap_body (pa, pb, ()) m
      (fun _ m' => ∃ va' : BitVec 64, (cell64 pa va' ⋆ R) m') X := by
  sym =>
  fsteps
  all_goals framecalc

#eval Lean.collectAxioms ``swap_same_safe

/-- `swap`'s frame-only contract, as a callee spec (CPS, like `svGetSpec` in `C0StepTest`). -/
def SwapFrameSpec : Spec [i64, i64] [] := fun (pa, pb, ()) m Q _ =>
  ∃ (va vb : BitVec 64) (R : Mem 64 → Prop), (cell64 pa va ⋆ cell64 pb vb ⋆ R) m ∧
    ∀ (va' vb' : BitVec 64) (m' : Mem 64), (cell64 pa va' ⋆ cell64 pb vb' ⋆ R) m' → Q () m'

fc_budget 1100 in
theorem swap_swap_safe (Γ : Env) (X : XPost)
    (hSwap : ∀ a m Q X, SwapFrameSpec a m Q X → Γ "swap" [i64, i64] [] a m Q X)
    (pa pb va vb : BitVec 64) (R : Mem 64 → Prop)
    (m : Mem 64) (hm : (cell64 pa va ⋆ cell64 pb vb ⋆ R) m) :
    Func.wp Γ swap_swap_body (pa, pb, ()) m
      (fun _ m' => ∃ va' vb' : BitVec 64, (cell64 pa va' ⋆ cell64 pb vb' ⋆ R) m') X := by
  sym =>
  fsteps
  -- first call: `fsteps` stops at `Expr.call`; frame `swap`'s precondition at the call site
  ftactic => c0_hcall hSwap; simp only [SwapFrameSpec]
  framecalc
  ftactic => intro va₁ vb₁ m₁ hm₁
  -- second call (tail call: its post is the caller's)
  ftactic => c0_hcall hSwap; simp only [SwapFrameSpec]
  framecalc
  ftactic => intro va₂ vb₂ m₂ hm₂
  framecalc

#eval Lean.collectAxioms ``swap_swap_safe

end FCB2SwapTest
