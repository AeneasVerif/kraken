/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Cpc.Rare.Dsl
import LeanQbe.T.Examples.Cpc.Rare.Tactics
import LeanQbe.T.Native.Std3Guard
meta import Lean.Elab.Command
meta import LeanQbe.T.Native.Std3Guard

/-!
# `Cpc.RareAsyncCacheTest`: Concurrent `Elab.async` & Zero-`_simp_` Regression Suite

Verifies that `Cpc.Rare.Tactics`'s process-global `thmsCacheRef` builds aux-decl-free
`SimpTheorems` (`Int.lt_irrefl`, `Int.not_lt`, `Int.not_le`, `decide_eq_false_iff_not`,
`List.Pairwise.nil`, definition unfolds) safely under concurrent `Elab.async` multi-theorem
elaboration and `try`-rollback without minting `<decl>._simp_1_N` auxiliary constants.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Cpc.RareAsyncCacheTest

open LeanQbe.T.Examples.Cpc.Rare
open LeanQbe.T.Examples.Cpc.Rare.Dsl

private theorem rare_arith_async_race_early :
    (mkRewriteRule (pIntLt (pvar 0) (pvar 0)) pFalse (guards := [gInt 0])).Sound := by
  have _d1 : (List.range 60).length = 60 := by decide
  have _d2 : (List.range 60).length = 60 := by decide
  try (rare_arith; fail)
  rare_arith

private theorem rare_arith_async_race_late :
    (mkRewriteRule (pIntLt (pvar 0) (pvar 0)) pFalse (guards := [gInt 0])).Sound := by
  rare_arith

private theorem rare_bv_async_race_early :
    (mkRewriteRule (pBvXor2 (pvar 0) (pvar 0))
      (withBvWidth 0 0 (bvxZero (eReg 0))) (guards := [gWidth 0 0])).Sound := by
  have _d1 : (List.range 60).length = 60 := by decide
  have _d2 : (List.range 60).length = 60 := by decide
  try (rare_bv; fail)
  rare_bv

private theorem rare_bv_async_race_late :
    (mkRewriteRule (pBvXor2 (pvar 0) (pvar 0))
      (withBvWidth 0 0 (bvxZero (eReg 0))) (guards := [gWidth 0 0])).Sound := by
  rare_bv

private theorem rare_bool_async_race_early :
    (mkRewriteRule (pNot (pNot (pvar 0))) (pvar 0) (guards := [gBool 0])).Sound := by
  have _d1 : (List.range 60).length = 60 := by decide
  have _d2 : (List.range 60).length = 60 := by decide
  try (rare_bool; fail)
  rare_bool

private theorem rare_bool_async_race_late :
    (mkRewriteRule (pNot (pNot (pvar 0))) (pvar 0) (guards := [gBool 0])).Sound := by
  rare_bool

#assert_std3 rare_arith_async_race_early
#assert_std3 rare_arith_async_race_late
#assert_std3 rare_bv_async_race_early
#assert_std3 rare_bv_async_race_late
#assert_std3 rare_bool_async_race_early
#assert_std3 rare_bool_async_race_late

meta section
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1
  for (declName, _) in env.constants.map₂.toList do
    let n := declName.toString
    if hasSub n "_simp_" then
      throwError "async cache regression: unexpected `_simp_` aux lemma minted: {n}"
end

end LeanQbeTest.T.Cpc.RareAsyncCacheTest
