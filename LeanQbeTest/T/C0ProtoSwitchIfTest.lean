/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Frontend.C0
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0Switch
import LeanQbe.T.FlatLemmas
import LeanQbe.T.PrintCpp
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Logic.C0HeadStep
meta import LeanQbe.T.Logic.C0Switch
meta import LeanQbe.T.PrintCpp

/-!
# Verification Suite: C0 `switch` Overhaul, `flattenElseIf`, `C0Switch`, and OPT-12 Balanced `.ult`

Verifies:
1. Hoisted `switch` arm blocks (zero fallthrough code duplication), multi-label arms, implicit and
   explicit `fallthrough`, non-falling switches (no outer break-join group), and negative checks
   (duplicate `default`, duplicate `case`, non-integer scrutinee, decl before fallthrough).
2. Opt-in `flattenElseIf := true` (1 flat join group for `if / else if / else` chains).
3. OPT-12 balanced `.ult` switch bisection (`K ≥ 8` dense zero-based, dense shifted, and sparse
   signed/unsigned cases) plus `balancedSwitch := false` A/B flag.
4. `wp_join_switch` / `c0_switch_dispatch` / `c0_switch_next` WP proofs for BOTH linear fallthrough
   switches and OPT-12 balanced `.ult` switches, with `#print axioms` strictly `<= std3`.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.C0ProtoSwitchIfTest

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.C0HeadStep

private def strContains (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def lowerC0With (src : String) (flattenElseIf : Bool := false)
    (balancedSwitch : Bool := true) : Except String LModule := do
  let tu ← parseC0 src
  lowerTranslationUnit tu (flattenElseIf := flattenElseIf) (balancedSwitch := balancedSwitch)

private partial def countOpUlt : LExpr → Nat
  | .let_ op _ k =>
    let cur := match op with | ⟨_, _, .cmp .ult _ _ _, _⟩ => 1 | _ => 0
    cur + countOpUlt k
  | .load _ _ _ k | .store _ _ _ k | .call _ _ _ _ _ k => countOpUlt k
  | .jnz _ t e => countOpUlt t + countOpUlt e
  | .group blks k =>
    blks.foldl (fun acc (_, _, b) => acc + countOpUlt b) (countOpUlt k)
  | _ => 0

private partial def countOpEq : LExpr → Nat
  | .let_ op _ k =>
    let cur := match op with | ⟨_, _, .cmp .eq _ _ _, _⟩ => 1 | _ => 0
    cur + countOpEq k
  | .load _ _ _ k | .store _ _ _ k | .call _ _ _ _ _ k => countOpEq k
  | .jnz _ t e => countOpEq t + countOpEq e
  | .group blks k =>
    blks.foldl (fun acc (_, _, b) => acc + countOpEq b) (countOpEq k)
  | _ => 0

/-! ## 1. Hoisted `switch` Arms, Fallthrough Chains, & `c0_switch_dispatch` WP -/

section FallthroughSwitch

c0_decl! (wf := true) fallMod "
u32 sw_fall(u32 x) {
  u32 acc = 1u;
  switch (x) {
    case 0:
      acc = acc + 10u;
    case 1:
      acc = acc + 20u;
      break;
    case 2:
    case 3:
      acc = acc + 30u;
      break;
    default:
      acc = acc + 100u;
      break;
  }
  return acc;
}
"

def swFallSpec (x : BitVec 32) : BitVec 32 :=
  if x == 0#32 then 31#32
  else if x == 1#32 then 21#32
  else if x == 2#32 || x == 3#32 then 31#32
  else 101#32

theorem sw_fall_wp (Γ : Env) (x : BitVec 32) (m : Mem 64)
    (Q : Post [i32]) (X : XPost)
    (hQ : Q (swFallSpec x, ()) m) :
    Func.wp Γ sw_fall_body (x, ()) m Q X := by
  dsimp only [Func.wp, sw_fall_body]
  refine wp_join_group (fun (acc, ()) m' => acc = swFallSpec x ∧ m' = m) ?_ ?_
  · intro _ ⟨acc, ⟨⟩⟩ m' ⟨hacc, hm'⟩
    dsimp only [Blocks.get_here]
    c0_hsteps
    rw [hacc, hm']
    exact hQ
  · intro Jbrk hBrk
    c0_switch_dispatch
      ((fun () m' => x = 0#32 ∧ m' = m),
       (fun (acc, ()) m' =>
         ((x = 0#32 ∧ acc = 11#32) ∨ (x = 1#32 ∧ acc = 1#32)) ∧ m' = m),
       (fun () m' => (x = 2#32 ∨ x = 3#32) ∧ m' = m),
       (fun () m' =>
         x ≠ 0#32 ∧ x ≠ 1#32 ∧ x ≠ 2#32 ∧ x ≠ 3#32 ∧ m' = m), ())
    · -- Arm 0: case 0 falls through to arm 1
      rcases hsp with ⟨hx, rfl⟩
      c0_hsteps_nogrp
      c0_switch_next
      exact ⟨Or.inl ⟨hx, by decide⟩, rfl⟩
    · -- Arm 1: case 1 (or fallthrough from case 0) breaks
      rcases xs with ⟨acc, ⟨⟩⟩
      rcases hsp with ⟨hcase, rfl⟩
      c0_hsteps_nogrp
      apply hBrk
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by decide, rfl⟩
    · -- Arm 2: case 2 / case 3
      rcases hsp with ⟨hx, rfl⟩
      c0_hsteps_nogrp
      apply hBrk
      rcases hx with rfl | rfl <;> exact ⟨by decide, rfl⟩
    · -- Arm 3: default
      rcases hsp with ⟨h0, h1, h2, h3, rfl⟩
      c0_hsteps_nogrp
      apply hBrk
      refine ⟨?_, rfl⟩
      simp only [swFallSpec, Bool.or_eq_true, beq_iff_eq, h0, h1, h2, h3, or_self, ite_false]
      decide
    · exact ⟨by assumption, rfl⟩
    · exact ⟨Or.inr ⟨by assumption, rfl⟩, rfl⟩
    · exact ⟨Or.inl (by assumption), rfl⟩
    · exact ⟨Or.inr (by assumption), rfl⟩
    · exact ⟨by assumption, by assumption, by assumption, by assumption, rfl⟩

end FallthroughSwitch

/-! ## 2. `flattenElseIf := true` Single-Join Flattening -/

section FlattenElseIf

private def elseIfSrc : String := "
u32 classify_if(u32 x) {
  u32 r = 0u;
  if (x == 0u) {
    r = 10u;
  } else if (x == 1u) {
    r = 20u;
  } else if (x == 2u) {
    r = 30u;
  } else {
    r = 40u;
  }
  return r;
}
"

c0_decl! (wf := true, flattenElseIf := true) flatIfMod "
u32 classify_if(u32 x) {
  u32 r = 0u;
  if (x == 0u) {
    r = 10u;
  } else if (x == 1u) {
    r = 20u;
  } else if (x == 2u) {
    r = 30u;
  } else {
    r = 40u;
  }
  return r;
}
"

-- Default (`flattenElseIf := false`) nests 3 `if_join` groups; flattened uses exactly 1.
#guard match lowerC0With elseIfSrc (flattenElseIf := false) with
  | .ok m => match m.fns with
    | [f] => (f.shape.groups.filter (·.kind == "if_join")).length == 3
    | _ => false
  | .error _ => false

#guard match lowerC0With elseIfSrc (flattenElseIf := true) with
  | .ok m => match m.fns with
    | [f] => (f.shape.groups.filter (·.kind == "if_join")).length == 1
    | _ => false
  | .error _ => false

theorem classify_if_wp (Γ : Env) (x : BitVec 32) (m : Mem 64)
    (Q : Post [i32]) (X : XPost)
    (hQ : Q ((if x == 0#32 then 10#32 else if x == 1#32 then 20#32
              else if x == 2#32 then 30#32 else 40#32), ()) m) :
    Func.wp Γ classify_if_body (x, ()) m Q X := by
  dsimp only [Func.wp, classify_if_body]
  c0_hsteps
  all_goals simp_all

end FlattenElseIf

/-! ## 3. OPT-12 Balanced `.ult` Switch Bisection (Dense, Shifted, Sparse, & A/B Toggle) -/

section Opt12BalancedSwitch

private def dense8Src : String := "
u32 sw_dense8(u32 x) {
  switch (x) {
    case 0: return 10u;
    case 1: return 11u;
    case 2: return 12u;
    case 3: return 13u;
    case 4: return 14u;
    case 5: return 15u;
    case 6: return 16u;
    case 7: return 17u;
    default: return 99u;
  }
}
"

private def shiftedDense8Src : String := "
u32 sw_shifted8(u32 x) {
  switch (x) {
    case 10: return 1u;
    case 11: return 2u;
    case 12: return 3u;
    case 13: return 4u;
    case 14: return 5u;
    case 15: return 6u;
    case 16: return 7u;
    case 17: return 8u;
    default: return 0u;
  }
}
"

private def sparse9Src : String := "
i32 sw_sparse9(i32 x) {
  switch (x) {
    case -5: return 1;
    case -1: return 2;
    case 0:  return 3;
    case 3:  return 4;
    case 7:  return 5;
    case 15: return 6;
    case 31: return 7;
    case 63: return 8;
    case 127: return 9;
    default: return -1;
  }
}
"

-- Dense 8-case with OPT-12 enabled: 1 range `.ult` + 7 tree `.ult` = 8 `.ult`, 0 `.eq`!
#guard match lowerC0With dense8Src (balancedSwitch := true) with
  | .ok m => match m.fns with
    | [f] => countOpUlt f.body == 8 && countOpEq f.body == 0 &&
        (f.shape.groups.filter (·.kind == "switch_join")).isEmpty
    | _ => false
  | .error _ => false

-- A/B toggle `balancedSwitch := false`: 0 `.ult`, 8 `.eq`!
#guard match lowerC0With dense8Src (balancedSwitch := false) with
  | .ok m => match m.fns with
    | [f] => countOpUlt f.body == 0 && countOpEq f.body == 8
    | _ => false
  | .error _ => false

-- Shifted dense 8-case: 8 `.ult`, 0 `.eq`!
#guard match lowerC0With shiftedDense8Src (balancedSwitch := true) with
  | .ok m => match m.fns with
    | [f] => countOpUlt f.body == 8 && countOpEq f.body == 0
    | _ => false
  | .error _ => false

-- Sparse 9-case: 8 internal `.ult` + 9 leaf `.eq`!
#guard match lowerC0With sparse9Src (balancedSwitch := true) with
  | .ok m => match m.fns with
    | [f] => countOpUlt f.body == 8 && countOpEq f.body == 9
    | _ => false
  | .error _ => false

c0_decl! (wf := true, balancedSwitch := true) opt12Mod "
u32 sw_dense8(u32 x) {
  switch (x) {
    case 0: return 10u;
    case 1: return 11u;
    case 2: return 12u;
    case 3: return 13u;
    case 4: return 14u;
    case 5: return 15u;
    case 6: return 16u;
    case 7: return 17u;
    default: return 99u;
  }
}
u32 sw_shifted8(u32 x) {
  switch (x) {
    case 10: return 1u;
    case 11: return 2u;
    case 12: return 3u;
    case 13: return 4u;
    case 14: return 5u;
    case 15: return 6u;
    case 16: return 7u;
    case 17: return 8u;
    default: return 0u;
  }
}
i32 sw_sparse9(i32 x) {
  switch (x) {
    case -5: return 1;
    case -1: return 2;
    case 0:  return 3;
    case 3:  return 4;
    case 7:  return 5;
    case 15: return 6;
    case 31: return 7;
    case 63: return 8;
    case 127: return 9;
    default: return -1;
  }
}
"

#guard (PrintCpp.ppModule opt12Mod_fns).isOk

def dense8Spec (x : BitVec 32) : BitVec 32 :=
  if x.toNat < 8 then 10#32 + x else 99#32

theorem sw_dense8_wp (Γ : Env) (x : BitVec 32) (m : Mem 64)
    (Q : Post [i32]) (X : XPost)
    (hQ : Q (dense8Spec x, ()) m) :
    Func.wp Γ sw_dense8_body (x, ()) m Q X := by
  dsimp only [Func.wp, sw_dense8_body]
  c0_switch_dispatch
    ((fun () m' => x = 0#32 ∧ m' = m),
     (fun () m' => x = 1#32 ∧ m' = m),
     (fun () m' => x = 2#32 ∧ m' = m),
     (fun () m' => x = 3#32 ∧ m' = m),
     (fun () m' => x = 4#32 ∧ m' = m),
     (fun () m' => x = 5#32 ∧ m' = m),
     (fun () m' => x = 6#32 ∧ m' = m),
     (fun () m' => x = 7#32 ∧ m' = m),
     (fun () m' => 8 ≤ x.toNat ∧ m' = m), ())
  · rcases hsp with ⟨rfl, rfl⟩; c0_hsteps_nogrp; simpa [dense8Spec] using hQ
  · rcases hsp with ⟨rfl, rfl⟩; c0_hsteps_nogrp; simpa [dense8Spec] using hQ
  · rcases hsp with ⟨rfl, rfl⟩; c0_hsteps_nogrp; simpa [dense8Spec] using hQ
  · rcases hsp with ⟨rfl, rfl⟩; c0_hsteps_nogrp; simpa [dense8Spec] using hQ
  · rcases hsp with ⟨rfl, rfl⟩; c0_hsteps_nogrp; simpa [dense8Spec] using hQ
  · rcases hsp with ⟨rfl, rfl⟩; c0_hsteps_nogrp; simpa [dense8Spec] using hQ
  · rcases hsp with ⟨rfl, rfl⟩; c0_hsteps_nogrp; simpa [dense8Spec] using hQ
  · rcases hsp with ⟨rfl, rfl⟩; c0_hsteps_nogrp; simpa [dense8Spec] using hQ
  · rcases hsp with ⟨hge, rfl⟩
    c0_hsteps_nogrp
    have hspec : dense8Spec x = 99#32 := by simp [dense8Spec, Nat.not_lt.mpr hge]
    simpa [hspec] using hQ
  all_goals refine ⟨?_, rfl⟩
  all_goals first
    | (simp at *; omega)
    | (apply BitVec.eq_of_toNat_eq; simp at *; omega)

end Opt12BalancedSwitch

/-! ## 4. Negative Diagnostics & Axiom Cleanliness -/

section NegativeAndAxioms

#guard match parseC0
    "u32 f(u32 x) { switch (x) { default: default: return 1u; } }" with
  | .error e => strContains e "duplicate 'default'"
  | .ok _ => false

#guard match lowerC0With
    "u32 f(u32 x) { switch (x) { default: return 1u; default: return 2u; } }" with
  | .error e => strContains e "duplicate 'default'"
  | .ok _ => false

#guard match lowerC0With
    "u32 f(u32 x) { switch (x) { case 1: return 1u; case 1: return 2u; default: return 0u; } }" with
  | .error e => strContains e "duplicate case value"
  | .ok _ => false

#guard match lowerC0With
    ("u32 f(u32 x) { switch (x) { case 0: u32 y = 1u; " ++
     "case 1: return 2u; default: return 3u; } }") with
  | .error e => strContains e "fallthrough switch arm"
  | .ok _ => false

#guard match lowerC0With
    "u32 f(f64 x) { switch (x) { case 0: return 1u; default: return 2u; } }" with
  | .error e => strContains e "integer type"
  | .ok _ => false

#print axioms sw_fall_wf
#print axioms sw_fall_wp
#print axioms classify_if_wf
#print axioms classify_if_wp
#print axioms sw_dense8_wf
#print axioms sw_dense8_wp
#print axioms sw_shifted8_wf
#print axioms sw_sparse9_wf

end NegativeAndAxioms

end LeanQbeTest.T.C0ProtoSwitchIfTest
