/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega
meta import LeanQbe.T.Logic.FrameCalcExt.SimpRecipeTactics
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Unit & Regression Tests for FrameCalc V2.10 Rank #3
(`fsteps_straight`, `fguard`/`fguard_ok`/`fguard_split`, `fcall!` OOM+FastPath, `fc_recipe!` V2)

Exercises all four V2.10 Rank #3 primitives in `by` and `sym =>` modes under `framecalc.check true`
and `<= std3`, verifying zero `Meta.Grind` spinup on straight-line/guard/SepCtx-call steps and zero
quotation/macro/IR leaks on `fc_recipe!` V2 (`rcasesPat`, `at ident`, bracketed token lists).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.FrameCalc.StepperGuardRecipeV210Test

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC

/-! ## 1. `fsteps_straight` & `fguard` / `fguard_ok` / `fguard_split` -/

private def guardChainExpr (x : BitVec 32) : Expr Val Cont [i64] :=
  .let_ (op2 (.cmp .ugt i32 Ty.bool) (Arg.var x) (Arg.imm 10#32)) fun c1 =>
    .jnz (Arg.var c1.1) (.ret (Arg.imm 0#64, ()))
      (.let_ (op2 (.cmp .eq i32 Ty.bool) (Arg.var x) (Arg.imm 5#32)) fun c2 =>
        .jnz (Arg.var c2.1) (.ret (Arg.imm 2#64, ()))
          (.ret (Arg.imm 1#64, ())))

private theorem fguard_ok_and_split_test (Γ : Env) (Q : Post [i64]) (X : XPost)
    (x : BitVec 32) (m : Mem 64)
    (herr : Q (0#64, ()) m)
    (h5 : x = 5#32 → Q (2#64, ()) m)
    (hok : x.toNat ≤ 10 → x ≠ 5#32 → Q (1#64, ()) m) :
    wp Γ Q X (guardChainExpr x) m := by
  unfold guardChainExpr
  fguard_ok herr => hle10
  fguard_split hx5, hne5 => exact h5 hx5
  fsteps_straight
  exact hok hle10 hne5

private theorem fguard_dead_branch_prune_test (Γ : Env) (Q : Post [i64]) (X : XPost)
    (x : BitVec 32) (m : Mem 64)
    (hle : x.toNat ≤ 3) (hok : Q (1#64, ()) m) :
    wp Γ Q X (guardChainExpr x) m := by
  unfold guardChainExpr
  fguard
  fguard
  fsteps_straight
  exact hok

private theorem fguard_in_sym_mode_test (Γ : Env) (Q : Post [i64]) (X : XPost)
    (x : BitVec 32) (m : Mem 64)
    (hx : x = 5#32) (h5 : Q (2#64, ()) m) :
    wp Γ Q X (guardChainExpr x) m := by
  subst hx
  unfold guardChainExpr
  sym =>
    fguard
    fguard
    fsteps_straight
    tactic => exact h5

/-! ## 2. `fcall!` `O(N)` `SepCtx` FastPath & Integrated `{0, 1}` OOM Handling -/

private def styleBSomeSpec : Spec [i64] [i64] := fun (p, ()) m Q _ =>
  ∃ (v : BitVec 64) (R : Mem 64 → Prop),
    (cell64 p v ⋆ R) m ∧
    ∀ (rc : BitVec 64) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) →
      ((rc = 1#64 → (cell64 p (v + 1#64) ⋆ R) m') ∧
       (rc = 0#64 → (cell64 p v ⋆ R) m')) →
      Q (rc, ()) m'

private def styleASomeSpec : Spec [i64] [i64] := fun (p, ()) m Q _ =>
  ∃ (v : BitVec 64) (R : Mem 64 → Prop),
    (cell64 p v ⋆ R) m ∧
    ∀ (rc : BitVec 64) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → (cell64 p (v + 1#64) ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (cell64 p v ⋆ R) m' → Q (0#64, ()) m')

private def twoOomCallsExpr (p q : BitVec 64) : Expr Val Cont [i64] :=
  .call (as := [i64]) (bs := [i64]) "oom_step" (Arg.var p, ()) fun r1 =>
    .let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var r1.1) (Arg.imm 0#64)) fun c1 =>
      .jnz (Arg.var c1.1) (.ret (Arg.imm 0#64, ()))
        (.call (as := [i64]) (bs := [i64]) "oom_step" (Arg.var q, ()) fun r2 =>
          .let_ (op2 (.cmp .ne i64 Ty.bool) (Arg.var r2.1) (Arg.imm 0#64)) fun c2 =>
            .jnz (Arg.var c2.1) (.ret (Arg.imm 1#64, ())) (.ret (Arg.imm 0#64, ())))

private theorem fcall_oom_style_b_fastpath_test (Γ : Env) (X : XPost)
    (hStep : Γ.Has "oom_step" styleBSomeSpec)
    (p q vp vq : BitVec 64) (R : Mem 64 → Prop) (m0 : Mem 64)
    (hm : (cell64 p vp ⋆ cell64 q vq ⋆ R) m0) :
    wp Γ (fun (r : Tup Val [i64]) m' =>
      r.1 = 0#64 ∨ (r.1 = 1#64 ∧ (cell64 p (vp + 1#64) ⋆ cell64 q (vq + 1#64) ⋆ R) m'))
      X (twoOomCallsExpr p q) m0 := by
  unfold twoOomCallsExpr
  fcall! hStep (on_fail := fsteps_straight; exact Or.inl rfl)
  fcall! hStep (on_fail := fsteps_straight; exact Or.inl rfl)
  fsteps_straight
  exact Or.inr ⟨rfl, by fperm⟩

private theorem fcall_oom_style_a_fastpath_test (Γ : Env) (X : XPost)
    (hStep : Γ.Has "oom_step" styleASomeSpec)
    (p q vp vq : BitVec 64) (R : Mem 64 → Prop) (m0 : Mem 64)
    (hm : (cell64 p vp ⋆ cell64 q vq ⋆ R) m0) :
    wp Γ (fun (r : Tup Val [i64]) m' =>
      r.1 = 0#64 ∨ (r.1 = 1#64 ∧ (cell64 p (vp + 1#64) ⋆ cell64 q (vq + 1#64) ⋆ R) m'))
      X (twoOomCallsExpr p q) m0 := by
  unfold twoOomCallsExpr
  fcall! hStep (on_fail := fsteps_straight; exact Or.inl rfl)
  fcall! hStep (on_fail := fsteps_straight; exact Or.inl rfl)
  fsteps_straight
  exact Or.inr ⟨rfl, by fperm⟩

private theorem fcall_oom_auto_resolve_test (Γ : Env) (X : XPost)
    (hStep : Γ.Has "oom_step" styleBSomeSpec)
    (p vp : BitVec 64) (R : Mem 64 → Prop) (m0 : Mem 64)
    (hm : (cell64 p vp ⋆ R) m0) :
    wp Γ (fun (r : Tup Val [i64]) m' =>
      r.1 = 0#64 ∨ (r.1 = 1#64 ∧ (cell64 p (vp + 1#64) ⋆ R) m')) X
      (.call (as := [i64]) (bs := [i64]) "oom_step" (Arg.var p, ()) fun r1 =>
        .let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var r1.1) (Arg.imm 0#64)) fun c1 =>
          .jnz (Arg.var c1.1) (.ret (Arg.imm 0#64, ())) (.ret (Arg.imm 1#64, ()))) m0 := by
  fcall! (on_fail := fsteps_straight; exact Or.inl rfl)
  fsteps_straight
  exact Or.inr ⟨rfl, by fperm⟩

/-! ## 3. `fc_recipe!` V2 (`rcasesPat`, `at ident`, Bracketed Token Lists, Nested Recipes) -/

local fc_recipe! rcasesAndSimp (h pat lemmas loc) := "
  rcases $h with $pat
  simp only $lemmas $loc
"

local fc_recipe! rNestedOuter (h pat) := "
  frecipe rcasesAndSimp $h $pat [Nat.add_zero, Nat.zero_add] at *
"

private theorem frecipe_v2_rcases_at_bracket_test (a b c : Nat)
    (h : (a + 0 = b) ∧ (0 + b = c)) : a = c := by
  frecipe rcasesAndSimp h ⟨hab, hbc⟩ [Nat.add_zero, Nat.zero_add] at hab
  frecipe rcasesAndSimp hbc _ [Nat.zero_add] at hbc
  exact hab.trans hbc

private theorem frecipe_v2_nested_stripinfo_test (a b : Nat)
    (h : (a + 0 = b) ∧ (0 + b = a)) : a = b := by
  frecipe rNestedOuter h ⟨hab, _⟩
  exact hab

/-! ## 4. `<= std3` & Zero-Macro Audit -/

#eval LeanQbeTest.T.Common.AxiomAudit.checkDeclsStd3 [
  ``fguard_ok_and_split_test,
  ``fguard_dead_branch_prune_test,
  ``fguard_in_sym_mode_test,
  ``fcall_oom_style_b_fastpath_test,
  ``fcall_oom_style_a_fastpath_test,
  ``fcall_oom_auto_resolve_test,
  ``frecipe_v2_rcases_at_bracket_test,
  ``frecipe_v2_nested_stripinfo_test
]

meta section
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1
  for (declName, _) in env.constants.map₂.toList do
    let n := declName.toString
    if hasSub n "Macro" || hasSub n "macro" || hasSub n "rcasesAndSimp" then
      throwError "V2.10 regression: unexpected macro/closure decl `{n}`"
end

end LeanQbeTest.T.FrameCalc.StepperGuardRecipeV210Test
