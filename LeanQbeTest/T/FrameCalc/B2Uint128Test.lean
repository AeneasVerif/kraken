module

import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbeTest.T.FrameCalc.Budget
import LeanQbeTest.T.FrameCalc.Bedrock2.Uint128
import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# framecalc v2: Bedrock2 `uint128_32` (`uint128_add`), memory safety + frame

Port: `LeanQbeTest/T/FrameCalc/Bedrock2/Uint128.lean` (Bedrock2 `uint128_32.v`,
`spec_of_uint128_add`). Frame-only specs (memory safety plus frame, contents existential) for
`uint128_add` and callers exercising aliased operands:

* `uint128_add_safe`: Bedrock2's aliased footprint precondition — two read-only containment views
  `m =*> array (t := i32) pa a`, `m =*> array (t := i32) pb b`, and the read-write output buffer
  `(array (t := i32) ps s ⋆ R) m`. Opening a containment hypothesis retires it (`retireHyp`), so
  each is opened once and the whole body steps with plain `fsteps`.
* `uint128_add_self_safe`: caller `uint128_add(x, x, x)` with all three pointers equal, starting
  from a single heap fact `(array (t := i32) x xs ⋆ R) m`.
* `uint128_add_double_safe`: caller `uint128_add(s, x, x)` with aliased source pointers and a
  disjoint destination, preserving `array (t := i32) x xs` in the frame.

Uses `C0Bridges` for `i32` cell and array rules and element slicing.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace FCB2Uint128Test

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbeTest.T.FrameCalc.Bedrock2.Uint128

/-! ## `uint128_add` and aliased callers -/

fc_budget 14000 in
theorem uint128_add_safe (Γ : Env) (X : XPost) (ps pa pb : BitVec 64)
    (a b s : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (ha_len : a.length = 4) (hb_len : b.length = 4) (hs_len : s.length = 4)
    (ha : m =*> array (t := i32) pa a)
    (hb : m =*> array (t := i32) pb b)
    (hs : (array (t := i32) ps s ⋆ R) m) :
    Func.wp Γ uint128_add_body (ps, pa, pb, ()) m
      (fun _ m' => ∃ s' : List (BitVec 32), s'.length = 4 ∧ (array (t := i32) ps s' ⋆ R) m') X := by
  sym =>
  fsteps
  all_goals framecalc

/-- `uint128_add`'s frame-only callee contract (aliased inputs via `=*>`). -/
def uint128AddSpec : Spec [i64, i64, i64] [i32] := fun (ps, pa, pb, ()) m Q _ =>
  ∃ (a b s : List (BitVec 32)) (R : Mem 64 → Prop),
    a.length = 4 ∧ b.length = 4 ∧ s.length = 4 ∧
    (m =*> array (t := i32) pa a) ∧ (m =*> array (t := i32) pb b) ∧ (array (t := i32) ps s ⋆ R) m ∧
    ∀ (c : BitVec 32) (s' : List (BitVec 32)) (m' : Mem 64),
      s'.length = 4 → (array (t := i32) ps s' ⋆ R) m' → Q (c, ()) m'

fc_budget 700 in
theorem uint128_add_ok (Γ : Env) :
    ∀ args m Q X, uint128AddSpec args m Q X → Func.wp Γ uint128_add_body args m Q X := by
  intro ⟨ps, pa, pb, ()⟩ m Q X ⟨a, b, s, R, ha_len, hb_len, hs_len, ha, hb, hs, hQ⟩
  refine wp_mono (fun (c, ()) m' h => ?_) (fun _ _ _ _ h => h) _ m
    (uint128_add_safe Γ X ps pa pb a b s R m ha_len hb_len hs_len ha hb hs)
  obtain ⟨s', hs', hm'⟩ := h
  exact hQ c s' m' hs' hm'

c0_decl! u128caller "
u32 uint128_add(u64 s, u64 a, u64 b);

u32 uint128_add_self(u64 x) {
  u32 c = uint128_add(x, x, x);
  return c;
}

u32 uint128_add_double(u64 s, u64 x) {
  u32 c = uint128_add(s, x, x);
  return c;
}
"

fc_budget 800 in
/-- Calling `uint128_add(x, x, x)` with all three pointers equal from a single heap fact. -/
theorem uint128_add_self_safe (Γ : Env) (X : XPost) (x : BitVec 64)
    (xs : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (hAdd : ∀ args m Q X, uint128AddSpec args m Q X →
      Γ "uint128_add" [i64, i64, i64] [i32] args m Q X)
    (hx_len : xs.length = 4)
    (hm : (array (t := i32) x xs ⋆ R) m) :
    Func.wp Γ uint128_add_self_body (x, ()) m
      (fun _ m' =>
        ∃ xs' : List (BitVec 32), xs'.length = 4 ∧ (array (t := i32) x xs' ⋆ R) m') X := by
  sym =>
  fsteps
  ftactic =>
    c0_hcall hAdd; dsimp only [uint128AddSpec]
    repeat' apply Exists.intro
    refine ⟨hx_len, hx_len, hx_len, ?_, ?_, ?_, ?_⟩
  · framecalc
  · framecalc
  · framecalc
  · ftactic => intro c s' m' hs' hm'
    fsteps
    framecalc

fc_budget 1100 in
/-- Calling `uint128_add(s, x, x)` with aliased sources disjoint from the destination. -/
theorem uint128_add_double_safe (Γ : Env) (X : XPost) (s x : BitVec 64)
    (ss xs : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (hAdd : ∀ args m Q X, uint128AddSpec args m Q X →
      Γ "uint128_add" [i64, i64, i64] [i32] args m Q X)
    (hs_len : ss.length = 4) (hx_len : xs.length = 4)
    (hm : (array (t := i32) s ss ⋆ array (t := i32) x xs ⋆ R) m) :
    Func.wp Γ uint128_add_double_body (s, x, ()) m
      (fun _ m' => ∃ ss' : List (BitVec 32), ss'.length = 4 ∧
        (array (t := i32) s ss' ⋆ array (t := i32) x xs ⋆ R) m') X := by
  sym =>
  fsteps
  ftactic =>
    c0_hcall hAdd; dsimp only [uint128AddSpec]
    repeat' apply Exists.intro
    refine ⟨hx_len, hx_len, hs_len, ?_, ?_, ?_, ?_⟩
  · framecalc
  · framecalc
  · framecalc
  · ftactic => intro c s' m' hs' hm'
    fsteps
    framecalc

#eval Lean.collectAxioms ``uint128_add_safe
#eval Lean.collectAxioms ``uint128_add_ok
#eval Lean.collectAxioms ``uint128_add_self_safe
#eval Lean.collectAxioms ``uint128_add_double_safe

end FCB2Uint128Test
