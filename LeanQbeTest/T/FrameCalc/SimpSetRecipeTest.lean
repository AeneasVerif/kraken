/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.FrameCalc
meta import LeanQbe.T.Logic.FrameCalcExt.SimpRecipeTactics
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Unit & Regression Tests for FrameCalc V2.9 (`fc_simp_set!`, `fsimp`, `fleaf`, `fc_recipe!`)

Exercises all zero-quotation, zero-`LCNF`/`IR` simp-set and tactic-recipe primitives in both `by`
and `sym =>` modes under `<= std3` and verifies that `local fc_simp_set!` / `local fc_recipe!` /
`local fc_grind_recipe!` introduce ZERO macro declarations and ZERO `IR.declMapExt` closures.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FrameCalc.SimpSetRecipeTest

/-! ## 1. Pure Helpers & Declarative `fc_simp_set!` Declarations -/

private def doubleOfNat (n : Nat) : Nat := n + 0
private def wrapVal (x : BitVec 64) : BitVec 64 := x + 0#64
private def tagWrap (x : Nat) : Nat := x

private theorem doubleOfNat_eq (n : Nat) : doubleOfNat n = n := rfl
private theorem bv64_add_zero_test (x : BitVec 64) : x + 0#64 = x := BitVec.add_zero x
private theorem nat_add_one_rev (n : Nat) : n + 1 = Nat.succ n := rfl
private theorem tagWrap_eq (x : Nat) : tagWrap x = x := rfl

/-- Documented declarative simp set verifying `(docComment)?` support. -/
local fc_simp_set! baseArith
    (maxSteps := 12000) (decide := false) (zeta := false) (zetaDelta := false) := [
  ↓reduceIte, ↓BitVec.reduceLT, ↓BitVec.reduceLE,
  Nat.add_zero, Nat.zero_add, bv64_add_zero_test,
  Bool.true_and, Bool.and_true, Bool.false_eq_true, Bool.true_eq_false
]

local fc_simp_set! revSet := [←nat_add_one_rev]

local fc_simp_set! specUnfold := [wrapVal, tagWrap]

local fc_simp_set! leafExt extends baseArith
    (failIfUnchanged := false) (dsimpAll := true)
    (dsimp := [doubleOfNat_eq])
    (dsimp := [tagWrap_eq])
    (unfold := [specUnfold]) := [
  BitVec.reduceEq, Nat.reduceAdd, Nat.reduceLT, eq_self, true_and, and_true
]

namespace ScopedDemo
scoped fc_simp_set! scopedOnly := [Nat.add_zero, Nat.zero_add]
scoped fc_recipe! scopedClose (h) := "exact $h"
end ScopedDemo

/-! ## 2. `fsimp` Tests (`by` & `sym =>`, `↓`, `←`, `*`, `at`, `extends`, `-erase`, `scoped`) -/

private theorem fsimp_by_basic_test (x : BitVec 64) (h : x = 5#64) :
    (if (1#64 : BitVec 64) < 2#64 then x + 0#64 else 9#64) = 5#64 := by
  fsimp [baseArith, *]

private theorem fsimp_by_reverse_and_loc_test (n m : Nat)
    (h : Nat.succ n + 0 = Nat.succ m) : n + 1 = m + 1 := by
  fsimp [baseArith, revSet] at h ⊢
  exact h

private theorem fsimp_by_erase_and_unfold_test (x : BitVec 64) :
    wrapVal x = x + 0#64 := by
  fsimp [leafExt, specUnfold, -bv64_add_zero_test]

private theorem fsimp_sym_mode_test (x : BitVec 64) (h : x = 7#64) :
    (if (2#64 : BitVec 64) ≤ 3#64 then x + 0#64 else 0#64) = 7#64 := by
  sym =>
    fsimp [baseArith, *]

private theorem fsimp_scoped_test (n : Nat) : 0 + (n + 0) = n := by
  open scoped ScopedDemo in
  fsimp [scopedOnly]

/-! ## 3. `fleaf` Tests (`by` & `sym =>`, `dsimp` pre-passes, `guard`, `unfold`, `And` leaf) -/

private theorem fleaf_by_dsimp_and_conj_test (x : BitVec 64) (n : Nat)
    (hx : x = 3#64) (hn : doubleOfNat (tagWrap n) = 4) :
    (if (1#64 : BitVec 64) < 4#64 then x + 0#64 else 0#64) = 3#64 ∧
    (n = 4 ∧ True) := by
  fleaf [leafExt, *]

/-! ## 4. `fc_recipe!` & `fc_grind_recipe!` Tests (`by` & `sym =>`, multi-param, boundaries) -/

/-- Documented zero-arg tactic recipe verifying `(docComment)?` support. -/
local fc_recipe! rZero := "refine ⟨rfl, rfl⟩"

local fc_recipe! rMultiParam (a ab hEq tgt) := "
  have h1 : $a + 0 = $a := Nat.add_zero $a
  have h2 : $ab + 0 = $ab := Nat.add_zero $ab
  have h3 : ${a} = ${ab} := $hEq
  refine ⟨?_, ?_⟩
  · rw [h1, h3]
  · exact $tgt
"

local fc_recipe! rNumAndTerm (k proofTerm) := "
  have _hk : $k = $k := rfl
  exact $proofTerm
"

local fc_recipe! rDollarOp (f x) := "
  exact congrArg $f $ rfl (a := $x)
"

local fc_grind_recipe! gSplitAndClose (setName) := "
  all_goals fleaf [$setName, *]
"

private theorem frecipe_zero_arg_test (n : Nat) : n = n ∧ True = True := by
  frecipe rZero

private theorem frecipe_multi_param_boundary_test (x xy : Nat)
    (hEq : x = xy) (hTgt : xy + 0 = xy) :
    (x + 0 = xy) ∧ (xy + 0 = xy) := by
  frecipe rMultiParam x xy hEq hTgt

private theorem frecipe_num_and_paren_term_test (a b : Nat) (h : a = b) : b = a := by
  frecipe rNumAndTerm 42 (Eq.symm h)

private theorem frecipe_dollar_application_preserved_test (n : Nat) :
    Nat.succ n = Nat.succ n := by
  frecipe rDollarOp Nat.succ n

private theorem frecipe_in_sym_mode_test (x xy : Nat)
    (hEq : x = xy) (hTgt : xy + 0 = xy) :
    (x + 0 = xy) ∧ (xy + 0 = xy) := by
  sym =>
    frecipe rMultiParam x xy hEq hTgt

private theorem fgrind_recipe_in_sym_mode_test (x : BitVec 64) (hx : x = 11#64) :
    (if (1#64 : BitVec 64) < 5#64 then x + 0#64 else 0#64) = 11#64 := by
  sym =>
    frecipe gSplitAndClose leafExt

private theorem frecipe_scoped_test (p : Prop) (hp : p) : p := by
  open scoped ScopedDemo in
  frecipe scopedClose hp

/-! ## 5. `fleaf (guard := ...)` + `(unfold := [localLet])` End-to-End Test -/

local fc_recipe! splitConj := "refine ⟨?_, ?_⟩"

private theorem fleaf_guard_unfold_and_local_let_test
    (Q : BitVec 64 → Nat → Prop) (x : BitVec 64)
    (hQ : Q (wrapVal x) (doubleOfNat 2)) :
    let y := x + 0#64
    Q (if (0#64 : BitVec 64) < 1#64 then y else 9#64) 2 ∧ (1 + 1 = 2) := by
  intro y
  sym =>
    frecipe splitConj
    all_goals try fleaf (guard := Q _ _) (unfold := [specUnfold, y]) [leafExt, *] at hQ ⊢
    fleaf [leafExt]

/-! ## 5b. Concurrent `Elab.async` Cache & `try`-Rollback Regression Tests -/

private def asyncUnfoldFn : Nat → Nat
  | 0 => 1
  | k + 1 => k + 2

private theorem async_ne_one_two : (1 : Nat) ≠ 2 := by decide
private theorem async_conj_add (n : Nat) : n + 0 = n ∧ 0 + n = n :=
  ⟨Nat.add_zero n, Nat.zero_add n⟩

local fc_simp_set! asyncRaceSet := [
  beq_iff_eq, decide_eq_false_iff_not, ←nat_add_one_rev, async_conj_add,
  async_ne_one_two, asyncUnfoldFn, and_true, true_and, false_implies
]

-- Delayed earlier theorem: under `Elab.async` (`-j 4`), `fsimp_async_race_late_test` populates
-- `simpPackCacheRef` first; this theorem must still elaborate cleanly (including after a `try`
-- env rollback) without seeing cross-branch `_simp_1_N` constants or missing realized equations.
private theorem fsimp_async_race_early_test (a : Nat) :
    ((a == a) = true) ∧ (asyncUnfoldFn 0 = 1) ∧ (asyncUnfoldFn (a + 1) = a + 2) ∧
    (Nat.succ a = a + 1) ∧ (a + 0 = a) ∧ (0 + a = a) ∧ ((1 : Nat) = 2 → False) := by
  have _d1 : (List.range 60).length = 60 := by decide
  have _d2 : (List.range 60).length = 60 := by decide
  try (fsimp [asyncRaceSet]; exact absurd rfl async_ne_one_two)
  fsimp [asyncRaceSet]

private theorem fsimp_async_race_late_test (a : Nat) :
    ((a == a) = true) ∧ (asyncUnfoldFn 0 = 1) ∧ (asyncUnfoldFn (a + 1) = a + 2) ∧
    (Nat.succ a = a + 1) ∧ (a + 0 = a) := by
  fsimp [asyncRaceSet]

/-! ## 6. Zero `LCNF`/`IR` Macro-Closure & `<= std3` Audit -/

#eval LeanQbeTest.T.Common.AxiomAudit.checkDeclsStd3 [
  ``fsimp_by_basic_test,
  ``fsimp_by_reverse_and_loc_test,
  ``fsimp_by_erase_and_unfold_test,
  ``fsimp_sym_mode_test,
  ``fsimp_scoped_test,
  ``fleaf_by_dsimp_and_conj_test,
  ``frecipe_zero_arg_test,
  ``frecipe_multi_param_boundary_test,
  ``frecipe_num_and_paren_term_test,
  ``frecipe_dollar_application_preserved_test,
  ``frecipe_in_sym_mode_test,
  ``fgrind_recipe_in_sym_mode_test,
  ``frecipe_scoped_test,
  ``fleaf_guard_unfold_and_local_let_test,
  ``fsimp_async_race_early_test,
  ``fsimp_async_race_late_test
]

meta section
open Lean Elab Command LeanQbe.T.FC.Ext in
#eval show CommandElabM Unit from do
  let env ← getEnv
  -- 1. Verify `↓` pre-order flag and `←` reverse flag are preserved in `fcSimpSetExt`.
  let some bs ← findSimpSet? `baseArith
    | throwError "V2.9 regression: `baseArith` missing from fcSimpSetExt"
  let hasPreIte := bs.items.any fun it =>
    it.declName == `reduceIte && it.kind == .simproc (post := false)
  unless hasPreIte do
    throwError "V2.9 regression: `↓reduceIte` not recorded as pre-order `.simproc (post := false)`"
  let some rs ← findSimpSet? `revSet
    | throwError "V2.9 regression: `revSet` missing from fcSimpSetExt"
  let hasRev := rs.items.any fun it =>
    it.kind == .thm (post := true) (inv := true)
  unless hasRev do
    throwError "V2.9 regression: `←nat_add_one_rev` not recorded with `inv := true`"
  -- 2. Verify `substRecipeBody` token-boundary, brace, escape, `$ `, & unknown-param rules.
  let pmap : Std.HashMap String String :=
    (({} : Std.HashMap String String).insert "a" "X").insert "ab" "Y"
  match substRecipeBody "f $a $ab ${a}z $$a (g $ h)" pmap with
  | .ok s =>
    unless s == "f X Y Xz $a (g $ h)" do
      throwError "V2.9 regression: substRecipeBody mismatch: got `{s}`"
  | .error e => throwError "V2.9 regression: unexpected substRecipeBody error: {e}"
  match substRecipeBody "exact $missing" pmap with
  | .error "$missing" => pure ()
  | other => throwError "V2.9 regression: expected unbound placeholder error, got {repr other}"
  -- 3. Assert ZERO macro / auxiliary env constants were generated by `fc_simp_set!` / `fc_recipe!`
  --    and ZERO `_simp_` aux lemmas were minted during `fsimp [asyncRaceSet]`.
  let hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1
  for (declName, _) in env.constants.map₂.toList do
    let n := declName.toString
    if hasSub n "Macro" || hasSub n "macro" ||
       hasSub n "baseArith" || hasSub n "leafExt" ||
       hasSub n "rMultiParam" || hasSub n "gSplitAndClose" ||
       ((hasSub n "fsimp_async_race_early_test" || hasSub n "fsimp_async_race_late_test") &&
        hasSub n "_simp_") then
      throwError "V2.9 regression: unexpected env decl generated by fc_simp_set!/fc_recipe!: {n}"
end

end LeanQbeTest.T.FrameCalc.SimpSetRecipeTest
