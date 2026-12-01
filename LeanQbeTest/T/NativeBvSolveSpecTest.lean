/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Native.BvSolve
import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free `BvSolve` Spec & `O(m log m)` `bvWordsEncodeSplit` Tests (`NativeBvSolveSpecTest`)

Tests `LeanQbe.T.Examples.Native.BvSolve` (`0` ISA imports, `0` Kissat `Build` imports):
1. `bvSolveProc`, `bvSolveDom_of_len_le` on `nvProgBytes` (`52` bytes) and a `328`-word UNSAT chain.
2. `bvWordsEncodeSplit` equality with `encodeBytes (BVProg.wordsToBytesLE ws)` on `nvWords`
   (`13` words) and kernel reduction of `bvWordsEncodeSplit` on `328` words (`1,312` bytes).
3. End-to-end `unsat_of_bv_solve_sizedBytes` discharging `BVLogicalExpr.Unsat` without
   `decodeBytesAux` quadratic kernel overhead.
4. `#assert_std3` on pure theorems plus `auditDeclStd3` verifying zero disallowed axioms, zero
   `unsafe`, zero `@[extern]`, and only `Std.Tactic.BVDecide.*` hash-cons overrides on
   `BVLogicalExpr`-typed declarations.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.NativeBvSolveSpecTest

open Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Native.BvSolve

def nvWords : List Nat :=
  [0x31505642, 1, 0, 1, 0, 0, 0, 0, 25, 1, 0, 0, 0]

private theorem nvDomOk :
    bvSolveDom 262144 15000000 #[BVProg.wordsToBytesLE nvWords] = true :=
  bvSolveDom_of_len_le (by simp [nvWords, BVProg.wordsToBytesLE, maxNativeArenaBytes])

private theorem nvEnc_eq_encodeBytes :
    bvWordsEncodeSplit nvWords = encodeBytes (BVProg.wordsToBytesLE nvWords) := by
  t_kernel_rfl

private theorem nvParse_ok : BVProg.parseWords nvWords = some (.const false) := by t_kernel_rfl

/-- `unsat_of_bv_solve_sizedBytes` closes `(.const false).Unsat` from `bvSolvePost` on `nvWords`. -/
theorem nv_unsat_of_post
    (hpost : bvSolvePost
      (sizedInputs #[⟨4 * nvWords.length, encodeBytes (BVProg.wordsToBytesLE nvWords)⟩])
      ⟨20#64, sizedOutputs #[]⟩) :
    (BVLogicalExpr.const false).Unsat :=
  unsat_of_bv_solve_sizedBytes nvWords (.const false)
    (encodeBytes (BVProg.wordsToBytesLE nvWords)) hpost nvParse_ok nvEnc_eq_encodeBytes

def mkAndNodes : Nat → List Nat → List Nat
  | 0, acc => [25, 1, 0, 0, 0] ++ acc
  | k + 1, acc => mkAndNodes k ([27, 1, k, 0, 0] ++ acc)

def bigChainExpr : Nat → BVLogicalExpr
  | 0 => .const false
  | k + 1 => .gate .and (bigChainExpr k) (.const false)

def chainCount : Nat := 63

def bigWords : List Nat :=
  [0x31505642, 1, 0, chainCount + 1, 0, chainCount, 0, 0] ++ mkAndNodes chainCount []

private theorem bigWords_len : bigWords.length = 328 := by t_kernel_rfl

private theorem bigEnc_sentinel :
    bvWordsEncodeSplit bigWords >>> (32 * 328) = 1 := by t_kernel_rfl

private theorem bigEnc_magic :
    bvWordsEncodeSplit bigWords % 4294967296 = 0x31505642 := by t_kernel_rfl

private theorem bigParse_ok : BVProg.parseWords bigWords = some (bigChainExpr chainCount) := by
  t_kernel_rfl

/-- `unsat_of_bv_solve_sizedBytes` closes `328`-word (`1,312`-byte) `BVP1` UNSAT formula cleanly. -/
theorem big_unsat_of_post
    (hpost : bvSolvePost (sizedInputs #[⟨4 * bigWords.length, bvWordsEncodeSplit bigWords⟩])
      ⟨20#64, sizedOutputs #[]⟩) :
    (bigChainExpr chainCount).Unsat :=
  unsat_of_bv_solve_sizedBytes bigWords (bigChainExpr chainCount) (bvWordsEncodeSplit bigWords)
    hpost bigParse_ok rfl

#assert_std3 LeanQbe.T.Examples.Native.BvSolve.bvSolveDom_of_len_le
#assert_std3 LeanQbe.T.Examples.Native.BvSolve.bvWordsBodyEncode_eq
#assert_std3 LeanQbe.T.Examples.Native.BvSolve.bvWordsEncodeSplit_eq
#assert_std3 nvDomOk
#assert_std3 nvEnc_eq_encodeBytes
#assert_std3 bigWords_len
#assert_std3 bigEnc_sentinel
#assert_std3 bigEnc_magic

run_meta do
  for declNm in
      [ ``LeanQbe.T.Examples.Native.BvSolve.bvSolveUnit
      , ``LeanQbe.T.Examples.Native.BvSolve.bvSolve_callSpec
      , ``LeanQbe.T.Examples.Native.BvSolve.bvSolveProc
      , ``LeanQbe.T.Examples.Native.BvSolve.unsat_of_bv_solve_sizedBytes
      , ``nv_unsat_of_post
      , ``big_unsat_of_post ] do
    let rep ← LeanQbe.T.Native.Std3Guard.auditDeclStd3 declNm
    if !rep.disallowedAxioms.isEmpty || !rep.unsafeDecls.isEmpty ||
        !rep.externDecls.isEmpty || !rep.missingDecls.isEmpty || rep.kernelError?.isSome then
      throwError "BvSolve std3/kernel audit failed on {declNm}:\n{rep.formatErrors s!"{declNm}"}"
    for (c, _) in rep.implementedByDecls do
      unless c.getRoot == `Std do
        throwError "unexpected non-Std @[implemented_by] {c} in {declNm}"

end LeanQbeTest.T.NativeBvSolveSpecTest
