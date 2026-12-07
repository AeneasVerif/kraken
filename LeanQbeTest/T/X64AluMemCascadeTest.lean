module

import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Driver
import LeanQbe.T.MainLemmas
import LeanQbe.T.Spill
import LeanQbeTest.T.RegaTestKit
import LeanQbeTest.T.X64DirPreds
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Driver
meta import LeanQbe.T.MainLemmas
meta import LeanQbe.T.Spill
meta import LeanQbeTest.T.RegaTestKit
meta import LeanQbeTest.T.X64DirPreds

/-!
# SysV x86-64 `aluMem` + `zext` Pruning Cascade Non-Regression Tests (`X64AluMemCascadeTest`)

Guards against the `Spill.hints` `badAlu0` one-shot retry bug (`wasm_fn_97` `let: op` regression):
1. When `elideAluMemTreeDeps` elides a `load` whose address uses a `zext 32 64` index (`idx`),
   `x64AluMemIns` rejects `add rd := rs + mem[base + idx]` if `rd == idx` (or `rd == base`) and
   `rs ≠ rd`.
2. Dropping a first batch of conflicting candidates (`badAlu0`) and re-running `colorPass` can
   assign `rd == idx` on another surviving `aluMem` candidate; `Spill.hints` must iterate
   `checkAluBadIps` to fixpoint (and filter `aluCands` to `keptAlu`) so both `Rega.lowerFn`
   (`checkCompile`) and `Driver.compileFnFlat` succeed cleanly.
3. Axiom audit (`<= std3`) on `x64Target`, `x64LabelClean`, and `compile_sound`.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.X64AluMemCascadeTest

open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.RegaTestKit LeanQbeTest.T.X64DirPreds

meta def flatChk (f : Fn) : Bool :=
  match LeanQbe.T.Driver.compileFnFlat x64Isa x64LegalTarget f with
  | .ok _ => true
  | .error _ => false

/-- `zext 32 64` index `i` dies at `load`, while `other` (`a`) is live across the `add`:
`rd` of `add` must not collide with `i` unless `a` shares `rd` or the load is un-elided. -/
meta def zextIdxDieAluMemFn : Fn :=
  ⟨"zext_idx_die_alumem", [i64, i32, i64], [i64], fun _ _ (b, i, a, ()) =>
    .let_ (op1 (.zext 32 64) (.var i)) fun (z, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var z)) fun (p, ()) =>
    .load i64 (.var p) fun v =>
    .let_ (op2 (.add i64) (.var a) (.var v)) fun (r, ()) =>
    .let_ (op2 (.add i64) (.var r) (.var a)) fun (r2, ()) =>
    .ret (.var r2, ())⟩

/-- Multi-candidate `aluMem` + `zext 32 64` cascade under register pressure (`13` live values
forcing register reuse across consecutive `load + add` pairs). -/
meta def multiAluMemCascadeFn : Fn :=
  ⟨"multi_alumem_cascade", [i64, i32, i32, i64], [i64], fun _ _ (b, i1, i2, a, ()) =>
    .let_ (op1 (.zext 32 64) (.var i1)) fun (z1, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var z1)) fun (p1, ()) =>
    .load i64 (.var p1) fun v1 =>
    .let_ (op2 (.add i64) (.var a) (.var v1)) fun (r1, ()) =>
    .let_ (op2 (.add i64) (.var r1) (.imm 1)) fun (x1, ()) =>
    .let_ (op2 (.add i64) (.var r1) (.imm 2)) fun (x2, ()) =>
    .let_ (op2 (.add i64) (.var r1) (.imm 3)) fun (x3, ()) =>
    .let_ (op2 (.add i64) (.var r1) (.imm 4)) fun (x4, ()) =>
    .let_ (op2 (.add i64) (.var r1) (.imm 5)) fun (x5, ()) =>
    .let_ (op2 (.add i64) (.var r1) (.imm 6)) fun (x6, ()) =>
    .let_ (op2 (.add i64) (.var r1) (.imm 7)) fun (x7, ()) =>
    .let_ (op2 (.add i64) (.var r1) (.imm 8)) fun (x8, ()) =>
    .let_ (op2 (.add i64) (.var r1) (.imm 9)) fun (x9, ()) =>
    .let_ (op2 (.add i64) (.var r1) (.imm 10)) fun (x10, ()) =>
    .let_ (op1 (.zext 32 64) (.var i2)) fun (z2, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var z2)) fun (p2, ()) =>
    .load i64 (.var p2) fun v2 =>
    .let_ (op2 (.add i64) (.var a) (.var v2)) fun (r2, ()) =>
    .let_ (op2 (.add i64) (.var r2) (.var x1)) fun (s1, ()) =>
    .let_ (op2 (.add i64) (.var s1) (.var x2)) fun (s2, ()) =>
    .let_ (op2 (.add i64) (.var s2) (.var x3)) fun (s3, ()) =>
    .let_ (op2 (.add i64) (.var s3) (.var x4)) fun (s4, ()) =>
    .let_ (op2 (.add i64) (.var s4) (.var x5)) fun (s5, ()) =>
    .let_ (op2 (.add i64) (.var s5) (.var x6)) fun (s6, ()) =>
    .let_ (op2 (.add i64) (.var s6) (.var x7)) fun (s7, ()) =>
    .let_ (op2 (.add i64) (.var s7) (.var x8)) fun (s8, ()) =>
    .let_ (op2 (.add i64) (.var s8) (.var x9)) fun (s9, ()) =>
    .let_ (op2 (.add i64) (.var s9) (.var x10)) fun (s10, ()) =>
    .ret (.var s10, ())⟩

/-- Same-register accumulator `acc := acc + *(base + zext i)`: allowed to fold cleanly. -/
meta def sameRegZextAluMemFn : Fn :=
  ⟨"same_reg_zext_alumem", [i64, i32, i64], [i64], fun _ _ (b, i, acc, ()) =>
    .let_ (op1 (.zext 32 64) (.var i)) fun (z, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var z)) fun (p, ()) =>
    .load i64 (.var p) fun v =>
    .let_ (op2 (.add i64) (.var acc) (.var v)) fun (r, ()) =>
    .ret (.var r, ())⟩

/-- Non-commutative `sub` with `zext 32 64`-indexed elided `load`: both `a - *p` and `*p - a`. -/
meta def subZextAluMemFn : Fn :=
  ⟨"sub_zext_alumem", [i64, i32, i64], [i64], fun _ _ (b, i, a, ()) =>
    .let_ (op1 (.zext 32 64) (.var i)) fun (z, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var z)) fun (p, ()) =>
    .load i64 (.var p) fun v =>
    .let_ (op2 (.sub i64) (.var a) (.var v)) fun (d1, ()) =>
    .load i64 (.var p) fun v2 =>
    .let_ (op2 (.sub i64) (.var v2) (.var d1)) fun (d2, ()) =>
    .ret (.var d2, ())⟩

#guard x64Chk [zextIdxDieAluMemFn, multiAluMemCascadeFn, sameRegZextAluMemFn, subZextAluMemFn]
#guard flatChk zextIdxDieAluMemFn
#guard flatChk multiAluMemCascadeFn
#guard flatChk sameRegZextAluMemFn
#guard flatChk subZextAluMemFn

#assert_std3 LeanQbe.T.Amd64.x64Target
#assert_std3 LeanQbe.T.Amd64.x64LabelClean
#assert_std3 LeanQbe.T.compile_sound

end LeanQbeTest.T.X64AluMemCascadeTest
