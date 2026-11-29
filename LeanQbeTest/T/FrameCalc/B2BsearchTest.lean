module

import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbeTest.T.FrameCalc.Budget
import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# framecalc v2: Bedrock2 `bsearch` (C0 port), memory safety + frame

Port: `LeanQbeTest/T/FrameCalc/Bedrock2/Bsearch.lean` (Bedrock2 `Demos.bsearch`, spec
`spec_of_bsearch`). The heap is a typed array `array (t := i64) left xs` (LeanQbe's C0 logic);
loads are at `mid = left + (((right - left) >> 4) << 3)`, inside a loop.

* **Bridge.** `C0Bridges` normalizes `array (t := i64)` to `array64`; the loop's load is handled
  by `array64`'s element-focus procedure and `cell64`'s byte equation with no local bridges.
* **Invariant.** Unframed (no stores, so the array stays in the heap fact): both cursors are
  8-aligned offsets from `left`, ordered, within the array. Measure: the gap.
* **Addresses.** The shift-based `mid` goes through the `array64` procedure at offset
  `(mid - left).toNat`, and the solver discharges the alignment and bounds guards.

Spec: the Bedrock2 one (array unchanged, result unconstrained) — it is already a frame spec.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace FCB2BsearchTest

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0

c0_decl! bsearchmod "
u64 bsearch(u64 left, u64 right, u64 target) {
  while (right - left) {
    u64 mid = left + (((right - left) >> 4ULL) << 3ULL);
    if (*(u64 *)mid < target) {
      left = mid + 8ULL;
    } else {
      right = mid;
    }
  }
  return left;
}
"

/-! ## `bsearch` -/

fc_budget 30000 in
theorem bsearch_safe (Γ : Env) (X : XPost) (left right target : BitVec 64)
    (xs : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array (t := i64) left xs ⋆ R) m) (hlen : (right - left).toNat = 8 * xs.length) :
    Func.wp Γ bsearch_body (left, right, target, ()) m
      (fun _ m' => (array (t := i64) left xs ⋆ R) m') X := by
  sym =>
  fsteps
  ftactic =>
    refine wp_loop_inv
      (fun (l, r, ()) m' => (l - left).toNat % 8 = 0 ∧ (r - left).toNat % 8 = 0 ∧
        (l - left).toNat ≤ (r - left).toNat ∧ (r - left).toNat ≤ 8 * xs.length ∧
        (array (t := i64) left xs ⋆ R) m')
      (fun (l, r, ()) _ => (r - left).toNat - (l - left).toNat) (fun J hJ => ?_)
      (fun J (l, r, ()) m' hi ih => ?_)
  all_goals fsteps
  all_goals first (framecalc) (tactic => bv_omega)

#eval Lean.collectAxioms ``bsearch_safe

end FCB2BsearchTest
