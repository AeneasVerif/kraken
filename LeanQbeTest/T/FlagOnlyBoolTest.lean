/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.RegaLemmas3b
import LeanQbe.T.MainHints
import LeanQbe.T.Spill
import LeanQbe.T.Examples.Kissat.Src.PropSearch
import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Search
import LeanQbeTest.T.RegaTestKit
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Examples.Kissat.Src.PropSearch
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Search
meta import LeanQbeTest.T.RegaTestKit

/-!
# `C5 Layer 2` (`Hints.flagOnlyBool`) Dead `setcc` Elimination Tests on x64 (`FlagOnlyBoolTest`)

Tests for `Hints.flagOnlyBool` on `x64Target`:
1. `Rega.lowerOp` eliminates `setcc` when `flagOnlyBool[ip] = true` and `dest` is `.gpr`
   (both `jnz` and `select` consumers).
2. Trap 1 fallback: `flagOnlyBool[ip] = true` on an `imm`/`imm` compare falls back cleanly to
   normal GPR allocation (`resolveDsts`) without failing `Rega.lowerFn` or `compileModule`.
3. Live `Spill.hints` + `Rega.lowerFn` on `kissat_search_propagate` emits `3` `setcc`s
   (`bigbig` + two `ifopt`/`trySelectBitMask` `{-1, 1}` polarity selects).
4. Backward-compatible `OracleDecoder` decoding: stored `hint_kissat_solve_bytes.flagOnlyBool`
   decodes as `.empty`.
5. `<= std3` axioms on `Rega.lowerOp_ok` and `x64Target`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FlagOnlyBoolTest

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbeTest.T.RegaTestKit

meta def countSetccX64 (ds : List x64Isa.Directive) : Nat :=
  ds.foldl (fun acc d => match d with
    | .instr (.regular _ _ (.setcc _ _)) => acc + 1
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
  let mf := f.mid x64LegalTarget
  let (t0, _, _, _, _, _) := Live.Tree.ofFn mf
  (findFirstCmpIp t0).getD 0

/-- `cmp .ult` consumed only by `jnz`: forcing `dest` to `.gpr .rax` + `flagOnlyBool = true`
eliminates `setcc`. -/
meta def cmpJnzFn : Fn :=
  ⟨"cmpJnz", [i64, i64], [i64], fun _ _ (x, y, ()) =>
    .let_ (op2 (.cmp .ult i64) (.var x) (.var y)) fun (c, ()) =>
    .jnz (.var c) (.ret (.imm 11#64, ())) (.ret (.imm 22#64, ()))⟩

/-- `cmp .sgt` consumed only by `select`: forcing `dest` to `.gpr .rax` + `flagOnlyBool = true`
eliminates `setcc`. -/
meta def cmpSelectFn : Fn :=
  ⟨"cmpSelect", [i64, i64, i64, i64], [i64], fun _ _ (x, y, a, b, ()) =>
    .let_ (op2 (.cmp .sgt i64) (.var x) (.var y)) fun (c, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var a) (.var b)) fun (r, ()) =>
    .ret (.var r, ())⟩

/-- Constant `imm`/`imm` compare: `.flag cc` lowering returns `none`, so Trap 1 fallback to
`resolveDsts` must succeed. -/
meta def cmpImmImmFn : Fn :=
  ⟨"cmpImmImm", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.cmp .ult i64) (.imm 3#64) (.imm 5#64)) fun (c, ()) =>
    .jnz (.var c) (.ret (.var x, ())) (.ret (.imm 0#64, ()))⟩

meta def testForceFlagOnlyEliminatesSetcc (f : Fn) : Bool :=
  let mf := f.mid x64LegalTarget
  let ip := firstCmpIpOf f
  let h0 := Spill.hints x64Isa mf
  let hGpr := { h0 with dest := h0.dest.insert (mf.as.length) (.gpr .rax),
                        flagOnlyBool := .empty }
  let hFlag := { hGpr with flagOnlyBool := Trie.empty.insert ip true }
  match Rega.lowerFn x64Isa hGpr mf.ext mf,
        Rega.lowerFn x64Isa hFlag mf.ext mf with
  | .ok c0, .ok c1 => countSetccX64 c0 == 1 && countSetccX64 c1 == 0
  | _, _ => false

#guard testForceFlagOnlyEliminatesSetcc cmpJnzFn
#guard testForceFlagOnlyEliminatesSetcc cmpSelectFn

#guard
  let mf := cmpImmImmFn.mid x64LegalTarget
  let ip := firstCmpIpOf cmpImmImmFn
  let h0 := Spill.hints x64Isa mf
  let hFlag := { h0 with flagOnlyBool := Trie.empty.insert ip true }
  (Rega.lowerFn x64Isa hFlag mf.ext mf).isOk &&
  (compileModule x64Isa x64LegalTarget x64Frame.raBytes [] [] 0 [cmpImmImmFn]
    [hFlag]).isOk

#guard
  match LeanQbe.T.Examples.Kissat.Src.PropSearch.fns.find?
      (·.name == "kissat_search_propagate") with
  | none => false
  | some f =>
    let mf := f.mid x64LegalTarget
    let h := Fn.computeHints x64Isa x64LegalTarget f
    let hNo := { h with flagOnlyBool := .empty }
    match Rega.lowerFn x64Isa hNo mf.ext mf,
          Rega.lowerFn x64Isa h mf.ext mf with
    | .ok c0, .ok c1 => countSetccX64 c0 == 3 && countSetccX64 c1 == 3
    | _, _ => false

#guard
  let h := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Search.hint_kissat_solve_bytes
  Spill.foldTrie h.flagOnlyBool 0 1 true (fun _ _ _ => false)

#assert_std3 LeanQbe.T.Rega.lowerOp_ok
#assert_std3 LeanQbe.T.Amd64.x64Target

end LeanQbeTest.T.FlagOnlyBoolTest
