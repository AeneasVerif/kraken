module

import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Amd64.IselZeroLemmas
import LeanQbe.T.OptFlatPathCondLemmas
import LeanQbe.T.RegaLemmasZero
import LeanQbe.T.RegaLemmas4
import LeanQbe.T.Spill
import LeanQbe.T.MainFlatLemmas
import LeanQbeTest.T.X64DirPreds
meta import Lean
meta import LeanQbe.T.Amd64.TargLemmas
meta import LeanQbe.T.Amd64.IselZeroLemmas
meta import LeanQbe.T.OptFlatPathCond
meta import LeanQbe.T.RegaLemmasZero
meta import LeanQbe.T.Spill
meta import LeanQbe.T.MainFlat
meta import LeanQbeTest.T.X64DirPreds

/-!
# `SpillFlags` Dead-Flag Pruning & Guard-Head Threading Tests (`SpillFlagsDeadTest`)

Regression tests for `fix-spillflags-dead`:
1. `boolImmZeroShuffleFn`: `.jump` passing `(.imm false, .imm 0#64)` into a flag-homed `.bool`
   parameter plus a GPR parameter keeps `deadFlags[ipJ] == false` (`jumpHasFlagImm`), avoiding
   flag-clobbering `xorl` inside `shuffle`; poisoning `deadFlags[ipJ] := true` triggers
   `"jump: shuffle"`.
2. `boolImmHoistClearFn`: hoisted `clearAt` across an anchor `a` and intervening operations keeps
   `deadFlags` `false` along `[a, ipTarget]`, avoiding `xorl` clobbering the cleared zero flag.
3. `boolArgClearConflictFn` (both param orders): `.jump` passing both `.imm false`
   (flag-homed) and a dying `.var v` `.bool` argument does not place `clearAt[ipJ]` alongside
   flag-homed `v`.
4. End-to-end `Func.pathCondOpt` + `Fn.mid` + `x64Target` compilation of `.bool`-parameter
   guard-head-threaded functions (`boolParamHeadFn`, `boolParamHeadZeroFn`).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.SpillFlagsDeadTest

open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.X64DirPreds

/-! ## Helpers -/

meta def hintsOf (fs : List Fn) : List x64Target.toIsa.Hints :=
  fs.map (Fn.computeHints x64Target.toIsa x64LegalTarget)

meta def chk (fs : List Fn) : Bool :=
  checkCompile x64Target x64Layout x64LegalTarget [] [] 0 fs (hintsOf fs) 2048

meta def directHints (f : Fn) : x64Target.toIsa.Hints :=
  Spill.hints x64Target.toIsa f

meta def directLowerOk (f : Fn) : Bool :=
  match Rega.lowerFn x64Target.toIsa (directHints f) f.ext f with
  | .ok _ => true
  | .error _ => false

meta def codeOf (fs : List Fn) : List Directive :=
  extractCode (compileModule x64Target.toIsa x64LegalTarget x64Target.frame.raBytes [] [] 0 fs
    (hintsOf fs))

meta def isXorZeroDir : Directive → Bool
  | .instr (.regular _ .W32 (.xor (.reg (.low rd .W32)) (.regOrMem (.reg (.low rs .W32))))) =>
    rd == rs
  | _ => false

/-! ## 1. `.jump` with `.imm false` + `.imm 0#64` (`jumpHasFlagImm`) -/

/-- `.jnz` jumps to `j(b : .bool, p : i64)` with `(.var cmpVar, .var y)` on one arm and
`(.imm false, .imm 0#64)` on the other; `lv` at the `.imm false` jump is empty, yet `b` is
flag-homed (`Cond.c` ∈ `zeroFlags`) so `deadFlags[ipJ]` must be `false`. -/
meta def boolImmZeroShuffleFn : Fn :=
  ⟨"boolImmZeroShuffle", [i64, i64, i64], [i64], fun _ _ (x, y, z, ()) =>
    .group (sig := [[.bool, i64]])
      (fun _ => .cons (fun (b, p, ()) =>
        .let_ (op2 (.add i64) (.var p) (.imm 7#64)) fun (q, ()) =>
        .let_ (op3 (.select i64) (.var b) (.var q) (.var p)) fun (r, ()) =>
        .ret (.var r, ())) .nil)
      (fun (j, ()) =>
        .let_ (op2 (.cmp .eq i64) (.var x) (.var z)) fun (branchCond, ()) =>
        .jnz (.var branchCond)
          (.let_ (op2 (.cmp .ult i64) (.var x) (.var y)) fun (cmpVar, ()) =>
           .jump j (.var cmpVar, .var y, ()))
          (.jump j (.imm false, .imm 0#64, ())))⟩

#guard directLowerOk boolImmZeroShuffleFn
#guard chk [boolImmZeroShuffleFn]

meta def hasClearAt (h : x64Target.toIsa.Hints) (ip : Nat) : Bool :=
  (h.pre.find? ip).any (·.clearFlags)

meta def clearFlagIps (h : x64Target.toIsa.Hints) : List Nat :=
  (List.range 64).filter (hasClearAt h)

meta def boolImmZeroPoisonFails : Bool :=
  let h := directHints boolImmZeroShuffleFn
  let clrIps := clearFlagIps h
  !clrIps.isEmpty &&
    clrIps.all fun ip =>
      let hBad := { h with deadFlags := h.deadFlags.insert ip true }
      match Rega.lowerFn x64Target.toIsa hBad boolImmZeroShuffleFn.ext boolImmZeroShuffleFn with
      | .error "jump: shuffle" => true
      | _ => false

#guard boolImmZeroPoisonFails

/-! ## 2. Hoisted `clearAt` Keeps `deadFlags` False Across `[a, ipTarget]` -/

/-- Anchor `c1` (`addc ... (.imm false)`) has `c1` live across `c2` (`addc ... (.imm false)`),
forcing `c2`'s `clearAt` to hoist to `ip 1` (`c1`). `deadFlags` at `[1, 2]` must stay `false`. -/
meta def boolImmHoistClearFn : Fn :=
  ⟨"boolImmHoistClear", [i64, i64, i64, i64], [i64], fun _ _ (x, y, z, w, ()) =>
    .let_ (op1 (.copy i32) (.imm 0#32)) fun (z0, ()) =>
    .let_ (op3 (.addc 64) (.var x) (.var y) (.imm false)) fun (_s1, c1, ()) =>
    .let_ (op3 (.addc 64) (.var z) (.var w) (.imm false)) fun (s2, c2, ()) =>
    .let_ (op1 (.zext 32 64) (.var z0)) fun (z64, ()) =>
    .let_ (op3 (.select i64) (.var c1) (.var s2) (.var z64)) fun (t1, ()) =>
    .let_ (op3 (.select i64) (.var c2) (.var t1) (.var x)) fun (r, ()) =>
    .ret (.var r, ())⟩

#guard directLowerOk boolImmHoistClearFn
#guard chk [boolImmHoistClearFn]

meta def boolImmHoistHasHoist : Bool :=
  let h := directHints boolImmHoistClearFn
  hasClearAt h 1 && !hasClearAt h 2

meta def boolImmHoistDeadFalse : Bool :=
  let h := directHints boolImmHoistClearFn
  !h.deadFlags.getD 1 false && !h.deadFlags.getD 2 false

#guard boolImmHoistHasHoist
#guard boolImmHoistDeadFalse

/-! ## 3. Dying `.bool` Jump-Arg vs `clearAt[ipJ]` (Both Parameter Orders) -/

/-- `.jump` passes both `.imm false` (flag-homed) and `.var dyingBool` (last use at `.jump`)
into block parameters `(b1, b2)` or `(b2, b1)`. Must succeed cleanly in both parameter orders. -/
meta def boolArgClearConflictFn1 : Fn :=
  ⟨"boolArgClearConflict1", [i64, i64, i64, i64], [i64], fun _ _ (x, y, z, p, ()) =>
    .group (sig := [[.bool, .bool, i64]])
      (fun _ => .cons (fun (b1, b2, v, ()) =>
        .let_ (op2 (.add i64) (.var v) (.imm 1#64)) fun (v1, ()) =>
        .let_ (op3 (.select i64) (.var b1) (.var v1) (.var v)) fun (s1, ()) =>
        .let_ (op3 (.select i64) (.var b2) (.var s1) (.var x)) fun (r, ()) =>
        .ret (.var r, ())) .nil)
      (fun (j, ()) =>
        .let_ (op2 (.cmp .ult i64) (.var x) (.var y)) fun (cmpVar, ()) =>
        .let_ (op2 (.cmp .ult i64) (.var y) (.var z)) fun (dyingBool, ()) =>
        .let_ (op2 (.cmp .eq i64) (.var x) (.var z)) fun (br, ()) =>
        .jnz (.var br)
          (.jump j (.var cmpVar, .var dyingBool, .var p, ()))
          (.jump j (.imm false, .var dyingBool, .var p, ())))⟩

meta def boolArgClearConflictFn2 : Fn :=
  ⟨"boolArgClearConflict2", [i64, i64, i64, i64], [i64], fun _ _ (x, y, z, p, ()) =>
    .group (sig := [[.bool, .bool, i64]])
      (fun _ => .cons (fun (b2, b1, v, ()) =>
        .let_ (op2 (.add i64) (.var v) (.imm 1#64)) fun (v1, ()) =>
        .let_ (op3 (.select i64) (.var b1) (.var v1) (.var v)) fun (s1, ()) =>
        .let_ (op3 (.select i64) (.var b2) (.var s1) (.var x)) fun (r, ()) =>
        .ret (.var r, ())) .nil)
      (fun (j, ()) =>
        .let_ (op2 (.cmp .ult i64) (.var x) (.var y)) fun (cmpVar, ()) =>
        .let_ (op2 (.cmp .ult i64) (.var y) (.var z)) fun (dyingBool, ()) =>
        .let_ (op2 (.cmp .eq i64) (.var x) (.var z)) fun (br, ()) =>
        .jnz (.var br)
          (.jump j (.var dyingBool, .var cmpVar, .var p, ()))
          (.jump j (.var dyingBool, .imm false, .var p, ())))⟩

#guard directLowerOk boolArgClearConflictFn1 && directLowerOk boolArgClearConflictFn2
#guard chk [boolArgClearConflictFn1, boolArgClearConflictFn2]

/-! ## 4. End-to-End `Func.pathCondOpt` + `Fn.mid` + `x64Target` Check on `.bool`-Param Head -/

meta def boolParamHeadZeroFn : Fn :=
  ⟨"boolParamHeadZero", [i64, .bool, i64], [i64], fun _ _ (x, b, c, ()) =>
    .group (sig := [[i64], [.bool, i64, i64]])
      (fun (done, _head, ()) => .cons
        (fun (r, ()) => .ret (.var r, ()))
        (.cons (fun (flg, v, z, ()) =>
          .jnz (.var flg)
            (.jump done (.var v, ()))
            (.let_ (op2 (.add i64) (.var v) (.var z)) fun (v1, ()) =>
             .jump done (.var v1, ()))) .nil))
      (fun (_done, head, ()) =>
        .jnz (.var b)
          (.jump head (.imm true, .var x, .var c, ()))
          (.jump head (.imm false, .var x, .imm 0#64, ())))⟩

#guard chk [boolParamHeadZeroFn]
#guard chk [{ boolParamHeadZeroFn with body := Func.pathCondOpt boolParamHeadZeroFn.body }]

meta def boolParamHeadDirectFn : Fn :=
  ⟨"boolParamHeadDirect", [i64, .bool], [i64], fun _ _ (x, b, ()) =>
    .group (sig := [[i64], [.bool, i64]])
      (fun (done, _head, ()) => .cons
        (fun (r, ()) => .ret (.var r, ()))
        (.cons (fun (flg, v, ()) =>
          .jnz (.var flg)
            (.jump done (.var v, ()))
            (.let_ (op2 (.add i64) (.var v) (.imm 1)) fun (v1, ()) =>
             .jump done (.var v1, ()))) .nil))
      (fun (_done, head, ()) =>
        .jnz (.var b)
          (.jump head (.imm true, .var x, ()))
          (.jump head (.imm false, .var x, ())))⟩

#guard chk [boolParamHeadDirectFn]
#guard chk [{ boolParamHeadDirectFn with body := Func.pathCondOpt boolParamHeadDirectFn.body }]

/-! ## 5. Axiom Audit (`std3`) & Target Isolation -/

open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  for m in env.header.moduleNames do
    let s := m.toString
    if (s.splitOn "Arm64").length > 1 || s.startsWith "Kraken.AArch64" ||
        (s.splitOn "Vll").length > 1 then
      throwError "SpillFlagsDeadTest imports Arm64/AArch64/Vll: {s}"
  for nm in [``LeanQbe.T.Rega.lowerFn_correct, ``LeanQbe.T.Rega.tryMoviZero_ok,
      ``LeanQbe.T.OptFlatPathCond.pathCondOptFlat_eq] do
    let axs ← Lean.collectAxioms nm
    let allowed := [``propext, ``Classical.choice, ``Quot.sound]
    let bad := axs.filter (!allowed.contains ·)
    if !bad.isEmpty then throwError "Disallowed axioms for {nm}: {bad.toList}"
    let some ci := env.find? nm | throwError "Missing {nm}"
    if ci.isUnsafe then throwError "{nm} is unsafe"

end LeanQbeTest.T.SpillFlagsDeadTest
