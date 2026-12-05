/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.RegaLemmas3b
import LeanQbe.T.MainHints
import LeanQbe.T.Spill
import LeanQbe.T.Examples.Kissat.Src.PropSearch
import LeanQbeTest.T.RegaTestKit
meta import LeanQbe.T.Arm64.TargLemmas
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Examples.Kissat.Src.PropSearch
meta import LeanQbeTest.T.RegaTestKit

/-!
# `C5 Layer 2` (`Hints.flagOnlyBool`) Dead `cset` Elimination Tests on Arm64

Tests for `Hints.flagOnlyBool` on `armTarget`:
1. `Rega.lowerOp` eliminates `cset` (`CSINC _ XZR XZR _`) when `flagOnlyBool[ip] = true` and
   `dest` is `.gpr` (both `jnz` and `select` consumers).
2. Trap 1 fallback: `flagOnlyBool[ip] = true` on `imm`/`imm` and `imm`/`var` (where `armCmpImmIns?`
   swaps the condition) falls back cleanly to GPR allocation without failing `Rega.lowerFn`.
3. Live `Spill.hints` + `Rega.lowerFn` on `kissat_search_propagate` succeeds cleanly.
4. `<= std3` axioms on `Rega.lowerOp_ok` and `armTarget`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FlagOnlyBoolArm64Test

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbeTest.T.RegaTestKit

meta def countCsetArm64 (ds : List armTarget.Directive) : Nat :=
  ds.foldl (fun acc d => match d with
    | .instr ins => match ins.operation with
      | .CSINC _ (.low .XZR _) (.low .XZR _) _ => acc + 1
      | _ => acc
    | _ => acc) 0

meta def findFirstCmpIp : Live.Tree → Option Nat
  | .let_ _ ip _ [.bool] op k =>
    let { sig := _, code, args := _ } := op
    match code with
    | .cmp _ (.bits _) .bool _ => some ip
    | _ => findFirstCmpIp k
  | .let_ _ _ _ _ _ k | .load _ _ _ _ _ k | .store _ _ _ _ _ k
  | .call _ _ _ _ _ _ _ k | .skip _ _ k => findFirstCmpIp k
  | .jnz _ _ _ _ t e => findFirstCmpIp t <|> findFirstCmpIp e
  | _ => none

meta def firstCmpIpOf (f : Fn) : Nat :=
  let mf := f.mid armLegalTarget
  let (t0, _, _, _, _, _) := Live.Tree.ofFn mf
  (findFirstCmpIp t0).getD 0

meta def cmpJnzFn : Fn :=
  ⟨"cmpJnz", [i64, i64], [i64], fun _ _ (x, y, ()) =>
    .let_ (op2 (.cmp .ult i64) (.var x) (.var y)) fun (c, ()) =>
    .jnz (.var c) (.ret (.imm 11#64, ())) (.ret (.imm 22#64, ()))⟩

meta def cmpSelectFn : Fn :=
  ⟨"cmpSelect", [i64, i64, i64, i64], [i64], fun _ _ (x, y, a, b, ()) =>
    .let_ (op2 (.cmp .sgt i64) (.var x) (.var y)) fun (c, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var a) (.var b)) fun (r, ()) =>
    .ret (.var r, ())⟩

meta def cmpImmImmFn : Fn :=
  ⟨"cmpImmImm", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.cmp .ult i64) (.imm 3#64) (.imm 5#64)) fun (c, ()) =>
    .jnz (.var c) (.ret (.var x, ())) (.ret (.imm 0#64, ()))⟩

meta def cmpImmVarFn : Fn :=
  ⟨"cmpImmVar", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.cmp .ult i64) (.imm 5#64) (.var x)) fun (c, ()) =>
    .jnz (.var c) (.ret (.var x, ())) (.ret (.imm 0#64, ()))⟩

meta def testForceFlagOnlyEliminatesCset (f : Fn) : Bool :=
  let mf := f.mid armLegalTarget
  let ip := firstCmpIpOf f
  let h0 := Spill.hints armTarget.toIsa mf
  let hGpr := { h0 with dest := h0.dest.insert (mf.as.length) (.gpr (.reg .X0)),
                        flagOnlyBool := .empty }
  let hFlag := { hGpr with flagOnlyBool := Trie.empty.insert ip true }
  match Rega.lowerFn armTarget.toIsa hGpr mf.ext mf,
        Rega.lowerFn armTarget.toIsa hFlag mf.ext mf with
  | .ok c0, .ok c1 => countCsetArm64 c0 == 1 && countCsetArm64 c1 == 0
  | _, _ => false

#guard testForceFlagOnlyEliminatesCset cmpJnzFn
#guard testForceFlagOnlyEliminatesCset cmpSelectFn

#guard
  [cmpImmImmFn, cmpImmVarFn].all fun f =>
    let mf := f.mid armLegalTarget
    let ip := firstCmpIpOf f
    let h0 := Spill.hints armTarget.toIsa mf
    let hFlag := { h0 with flagOnlyBool := Trie.empty.insert ip true }
    (Rega.lowerFn armTarget.toIsa hFlag mf.ext mf).isOk &&
    (compileModule armTarget.toIsa armLegalTarget armTarget.frame.raBytes [] [] 0 [f]
      [hFlag]).isOk

#guard
  match LeanQbe.T.Examples.Kissat.Src.PropSearch.fns.find?
      (·.name == "kissat_search_propagate") with
  | none => false
  | some f =>
    let mf := f.mid armLegalTarget
    let h := Fn.computeHints armTarget.toIsa armLegalTarget f
    match Rega.lowerFn armTarget.toIsa h mf.ext mf with
    | .ok c => countCsetArm64 c ≤ 1
    | .error _ => false

#print axioms LeanQbe.T.Rega.lowerOp_ok
#print axioms LeanQbe.T.Arm64.armTarget

end LeanQbeTest.T.FlagOnlyBoolArm64Test
