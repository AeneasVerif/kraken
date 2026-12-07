/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Frontend.C0
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Switch
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.FlatLemmas
import LeanQbe.T.PrintCpp
import LeanQbeTest.T.Common.C0TestKit
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.PrintCpp
meta import LeanQbeTest.T.Common.C0TestKit
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Verification Suite: C0 `switch`, `flattenElseIf`, FrameCalc V2, and OPT-12 Balanced `.ult`

Verifies:
1. Hoisted `switch` arm blocks (zero fallthrough code duplication), multi-label arms, implicit and
   explicit `fallthrough`, non-falling switches (no outer break-join group), and negative checks
   (duplicate `default`, duplicate `case`, non-integer scrutinee, decl before fallthrough).
2. Opt-in `flattenElseIf := true` (1 flat join group for `if / else if / else` chains).
3. OPT-12 balanced `.ult` switch bisection (`K ≥ 8` dense zero-based, dense shifted, and sparse
   signed/unsigned cases) plus `balancedSwitch := false` A/B flag.
4. FrameCalc V2 (`fsteps` / `fsteps_nogrp` + `wp_join_dag` / `wp_join_multi`) WP proofs for BOTH
   linear fallthrough switches and OPT-12 balanced `.ult` switches, with `#print axioms` strictly
   `<= std3`.
-/

set_option autoImplicit false
set_option framecalc.check true

section

namespace LeanQbeTest.T.C0ProtoSwitchIfTest

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbeTest.T.Common.C0TestKit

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

/-! ## 1. Hoisted `switch` Arms, Fallthrough Chains, & FrameCalc `wp_join_dag` WP -/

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
    sym =>
      fsteps_nogrp
      tactic => rw [hacc, hm']; exact hQ
  · intro Jbrk hBrk
    let P0 : Cont [] := fun () m' => x = 0#32 ∧ m' = m
    let P1 : Cont [i32] := fun (acc, ()) m' =>
      ((x = 0#32 ∧ acc = 11#32) ∨ (x = 1#32 ∧ acc = 1#32)) ∧ m' = m
    let P2 : Cont [] := fun () m' => (x = 2#32 ∨ x = 3#32) ∧ m' = m
    let P3 : Cont [] := fun () m' =>
      x ≠ 0#32 ∧ x ≠ 1#32 ∧ x ≠ 2#32 ∧ x ≠ 3#32 ∧ m' = m
    let rank : ∀ {ts}, Member ts [[], [i32], [], []] → Nat := fun {ts} i =>
      match ts, i with
      | _, .here => 3
      | _, .there .here => 2
      | _, .there (.there .here) => 1
      | _, .there (.there (.there .here)) => 0
      | _, .there (.there (.there (.there j))) => nomatch j
    refine wp_join_dag (P0, P1, P2, P3, ()) rank ?_ ?_
    · rintro ⟨J0, J1, J2, J3, ⟨⟩⟩ _ts i hrec xs ml hs
      cases i with
      | here =>
        dsimp only [Blocks.get_here, Tup.get, P0] at hs ⊢
        rcases hs with ⟨hx, rfl⟩
        have hJ1 : ∀ xs' ml', P1 xs' ml' → J1 xs' ml' := hrec (.there .here) (by decide)
        sym =>
          fsteps_nogrp
          tactic => exact ⟨Or.inl ⟨hx, by decide⟩, rfl⟩
      | there i =>
        cases i with
        | here =>
          rcases xs with ⟨acc, ⟨⟩⟩
          dsimp only [Blocks.get_there, Blocks.get_here, Tup.get, P1] at hs ⊢
          rcases hs with ⟨hcase, rfl⟩
          sym =>
            fsteps_nogrp
            tactic => rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by decide, rfl⟩
        | there i =>
          cases i with
          | here =>
            dsimp only [Blocks.get_there, Blocks.get_here, Tup.get, P2] at hs ⊢
            rcases hs with ⟨hx, rfl⟩
            sym =>
              fsteps_nogrp
              tactic => rcases hx with rfl | rfl <;> exact ⟨by decide, rfl⟩
          | there i =>
            cases i with
            | here =>
              dsimp only [Blocks.get_there, Blocks.get_here, Tup.get, P3] at hs ⊢
              rcases hs with ⟨h0, h1, h2, h3, rfl⟩
              sym =>
                fsteps_nogrp
                tactic =>
                  refine ⟨?_, rfl⟩
                  simp only [swFallSpec, Bool.or_eq_true, beq_iff_eq, h0, h1, h2, h3,
                    or_self, ite_false]
                  decide
            | there i => cases i
    · rintro ⟨J0, J1, J2, J3, ⟨⟩⟩ hJs
      have hJ0 : ∀ xs ml, P0 xs ml → J0 xs ml := hJs .here
      have hJ1 : ∀ xs ml, P1 xs ml → J1 xs ml := hJs (.there .here)
      have hJ2 : ∀ xs ml, P2 xs ml → J2 xs ml := hJs (.there (.there .here))
      have hJ3 : ∀ xs ml, P3 xs ml → J3 xs ml := hJs (.there (.there (.there .here)))
      sym =>
        fsteps_nogrp
        · tactic => exact ⟨by assumption, rfl⟩
        · tactic => exact ⟨Or.inr ⟨by assumption, rfl⟩, rfl⟩
        · tactic => exact ⟨Or.inl (by assumption), rfl⟩
        · tactic => exact ⟨Or.inr (by assumption), rfl⟩
        · tactic => exact ⟨by assumption, by assumption, by assumption, by assumption, rfl⟩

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
#guard match lowerC0Str elseIfSrc (flattenElseIf := false) with
  | .ok m => match m.fns with
    | [f] => (f.shape.groups.filter (·.kind == "if_join")).length == 3
    | _ => false
  | .error _ => false

#guard match lowerC0Str elseIfSrc (flattenElseIf := true) with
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
  sym =>
    fsteps
    all_goals tactic => simp_all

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
#guard match lowerC0Str dense8Src (balancedSwitch := true) with
  | .ok m => match m.fns with
    | [f] => countOpUlt f.body == 8 && countOpEq f.body == 0 &&
        (f.shape.groups.filter (·.kind == "switch_join")).isEmpty
    | _ => false
  | .error _ => false

-- A/B toggle `balancedSwitch := false`: 0 `.ult`, 8 `.eq`!
#guard match lowerC0Str dense8Src (balancedSwitch := false) with
  | .ok m => match m.fns with
    | [f] => countOpUlt f.body == 0 && countOpEq f.body == 8
    | _ => false
  | .error _ => false

-- Shifted dense 8-case: 8 `.ult`, 0 `.eq`!
#guard match lowerC0Str shiftedDense8Src (balancedSwitch := true) with
  | .ok m => match m.fns with
    | [f] => countOpUlt f.body == 8 && countOpEq f.body == 0
    | _ => false
  | .error _ => false

-- Sparse 9-case: 8 internal `.ult` + 9 leaf `.eq`!
#guard match lowerC0Str sparse9Src (balancedSwitch := true) with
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
  sym =>
    c0_switch_dispatch
    all_goals
      fsteps_nogrp
      try tactic =>
        first
        | (rcases hsw with rfl; exact hQ)
        | (have hspec : dense8Spec x = 99#32 := by simp [dense8Spec, Nat.not_lt.mpr hsw]
           simpa [hspec] using hQ)

def shifted8Spec (x : BitVec 32) : BitVec 32 :=
  if 10 ≤ x.toNat ∧ x.toNat < 18 then x - 9#32 else 0#32

theorem sw_shifted8_wp (Γ : Env) (x : BitVec 32) (m : Mem 64)
    (Q : Post [i32]) (X : XPost)
    (hQ : Q (shifted8Spec x, ()) m) :
    Func.wp Γ sw_shifted8_body (x, ()) m Q X := by
  dsimp only [Func.wp, sw_shifted8_body]
  sym =>
    c0_switch_dispatch
    all_goals
      fsteps_nogrp
      try tactic =>
        first
        | (rcases hsw with rfl; simpa [shifted8Spec] using hQ)
        | (have hnot : ¬ (10 ≤ x.toNat ∧ x.toNat < 18) := by
             intro ⟨hlo, hhi⟩
             have hb : (x - 10#32).toNat = x.toNat - 10 := by
               rw [BitVec.toNat_sub]; simp; omega
             omega
           have hspec : shifted8Spec x = 0#32 := by simp [shifted8Spec, hnot]
           simpa [hspec] using hQ)

def sparse9Spec (x : BitVec 32) : BitVec 32 :=
  if x == BitVec.ofInt 32 (-5) then 1#32
  else if x == BitVec.ofInt 32 (-1) then 2#32
  else if x == 0#32 then 3#32
  else if x == 3#32 then 4#32
  else if x == 7#32 then 5#32
  else if x == 15#32 then 6#32
  else if x == 31#32 then 7#32
  else if x == 63#32 then 8#32
  else if x == 127#32 then 9#32
  else BitVec.ofInt 32 (-1)

theorem sw_sparse9_wp (Γ : Env) (x : BitVec 32) (m : Mem 64)
    (Q : Post [i32]) (X : XPost)
    (hQ : Q (sparse9Spec x, ()) m) :
    Func.wp Γ sw_sparse9_body (x, ()) m Q X := by
  dsimp only [Func.wp, sw_sparse9_body]
  sym =>
    c0_switch_dispatch
    all_goals
      fsteps_nogrp
      try tactic =>
        first
        | (rcases hsw with rfl; simpa [sparse9Spec] using hQ)
        | (have hne : ∀ k ∈ [0#32, 3#32, 7#32, 15#32, 31#32, 63#32, 127#32,
              4294967291#32, 4294967295#32], x ≠ k := hsw
           simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
             forall_eq] at hne
           rcases hne with ⟨h0, h3, h7, h15, h31, h63, h127, hm5, hm1⟩
           simpa [sparse9Spec, h0, h3, h7, h15, h31, h63, h127, hm5, hm1] using hQ)

end Opt12BalancedSwitch

/-! ## 4. Negative Diagnostics & Axiom Cleanliness -/

section NegativeAndAxioms

#guard match parseC0
    "u32 f(u32 x) { switch (x) { default: default: return 1u; } }" with
  | .error e => strContains e "duplicate 'default'"
  | .ok _ => false

#guard match lowerC0Str
    "u32 f(u32 x) { switch (x) { default: return 1u; default: return 2u; } }" with
  | .error e => strContains e "duplicate 'default'"
  | .ok _ => false

#guard match lowerC0Str
    "u32 f(u32 x) { switch (x) { case 1: return 1u; case 1: return 2u; default: return 0u; } }" with
  | .error e => strContains e "duplicate case value"
  | .ok _ => false

#guard match lowerC0Str
    ("u32 f(u32 x) { switch (x) { case 0: u32 y = 1u; " ++
     "case 1: return 2u; default: return 3u; } }") with
  | .error e => strContains e "fallthrough switch arm"
  | .ok _ => false

#guard match lowerC0Str
    "u32 f(f64 x) { switch (x) { case 0: return 1u; default: return 2u; } }" with
  | .error e => strContains e "integer type"
  | .ok _ => false

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

#eval show MetaM Unit from do
  checkAllowedAxioms
    [ ``sw_fall_wf
    , ``sw_fall_wp
    , ``classify_if_wf
    , ``classify_if_wp
    , ``sw_dense8_wf
    , ``sw_dense8_wp
    , ``sw_shifted8_wf
    , ``sw_shifted8_wp
    , ``sw_sparse9_wf
    , ``sw_sparse9_wp
    ]

end

end NegativeAndAxioms

end LeanQbeTest.T.C0ProtoSwitchIfTest
