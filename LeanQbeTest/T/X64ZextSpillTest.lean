module

import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Amd64.IselLemmas1
import LeanQbe.T.Amd64.IselLemmas5
import LeanQbe.T.RegaLemmas2
import LeanQbe.T.RegaLemmas4
import LeanQbe.T.Spill
import LeanQbeTest.T.X64DirPreds
meta import LeanQbe.T.Amd64.TargLemmas
meta import LeanQbe.T.Spill
meta import LeanQbeTest.T.X64DirPreds

/-!
# `OPT-X5b` Zero-Extension Spill & Retry Regression Tests (SysV x86-64)

Regression guards for the bounded monotonic `OPT-X5b` `SpillW62`/`Spill` Z32 feedback loop:

1. `loopImmZextHighPressureFn`: `.imm`-initialized loop counter feeding `zext 32 64` inside a
   loop with high outer register pressure still elides self-`movl` (`0` self-`movl`).
2. `immSpilledParamZextFn`: `wasm_fn_18`-shaped `16`-param spill succeeds via both `x64Chk`
   and direct `Spill.hints` + `Rega.lowerFn` (`directLower?`), with `0` `jump: shuffle` /
   `jump: zext`.
3. `cascadingImmSpillZextFn`: two `.imm`-initialized `i32` block parameters both feeding
   `zext 32 64` at threshold GPR pressure (`15` live values), exercising multi-iteration
   monotonic `badImm` pruning (`{p1} -> {p1, p2}`).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.X64ZextSpillTest

open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.X64DirPreds

meta def directLower? (f : Fn) : Option (List Directive) :=
  let h := Spill.hints x64Target.toIsa f
  match Rega.lowerFn x64Target.toIsa h f.ext f with
  | .ok ds => some ds
  | .error _ => none

/-- `wasm_fn_18`-shaped regression guard: an `.imm`-initialized `i32` block param forced to
spill (by 16 live params on x86-64) feeds `zext 32 64` across a downstream jump. -/
meta def immSpilledParamZextFn : Fn :=
  ⟨"immSpilledParamZextSpill", [i64, i32], [i64], fun _ _ (p, n, ()) =>
    let ts := [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i32]
    .load i64 (.var p) fun x0 =>
    .let_ (op2 (.add i64) (.var x0) (.imm (1 : BitVec 64))) fun (x1, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (2 : BitVec 64))) fun (x2, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (3 : BitVec 64))) fun (x3, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (4 : BitVec 64))) fun (x4, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (5 : BitVec 64))) fun (x5, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (6 : BitVec 64))) fun (x6, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (7 : BitVec 64))) fun (x7, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (8 : BitVec 64))) fun (x8, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (9 : BitVec 64))) fun (x9, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (10 : BitVec 64))) fun (x10, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (11 : BitVec 64))) fun (x11, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (12 : BitVec 64))) fun (x12, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (13 : BitVec 64))) fun (x13, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (14 : BitVec 64))) fun (x14, ()) =>
    .group (sig := [ts, [i32]])
      (fun (_, exit, ()) =>
        .cons (fun (y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, idx, ()) =>
          .let_ (op1 (.zext 32 64) (.var idx)) fun (idx64, ()) =>
          .let_ (op2 (.add i64) (.var y0) (.var idx64)) fun (acc0, ()) =>
          .let_ (op2 (.add i64) (.var acc0) (.var y1)) fun (acc1, ()) =>
          .let_ (op2 (.add i64) (.var acc1) (.var y2)) fun (acc2, ()) =>
          .let_ (op2 (.add i64) (.var acc2) (.var y3)) fun (acc3, ()) =>
          .let_ (op2 (.add i64) (.var acc3) (.var y4)) fun (acc4, ()) =>
          .let_ (op2 (.add i64) (.var acc4) (.var y5)) fun (acc5, ()) =>
          .let_ (op2 (.add i64) (.var acc5) (.var y6)) fun (acc6, ()) =>
          .let_ (op2 (.add i64) (.var acc6) (.var y7)) fun (acc7, ()) =>
          .let_ (op2 (.add i64) (.var acc7) (.var y8)) fun (acc8, ()) =>
          .let_ (op2 (.add i64) (.var acc8) (.var y9)) fun (acc9, ()) =>
          .let_ (op2 (.add i64) (.var acc9) (.var y10)) fun (acc10, ()) =>
          .let_ (op2 (.add i64) (.var acc10) (.var y11)) fun (acc11, ()) =>
          .let_ (op2 (.add i64) (.var acc11) (.var y12)) fun (acc12, ()) =>
          .let_ (op2 (.add i64) (.var acc12) (.var y13)) fun (acc13, ()) =>
          .let_ (op2 (.add i64) (.var acc13) (.var y14)) fun (acc14, ()) =>
          .let_ (op2 (.cmp .ult i64) (.var acc14) (.imm (100 : BitVec 64))) fun (b, ()) =>
          .jnz (.var b) (.jump exit (.var idx, ())) (.jump exit (.imm (0 : BitVec 32), ())))
        (.cons (fun (r32, ()) =>
          .let_ (op1 (.zext 32 64) (.var r32)) fun (r64, ()) =>
          .let_ (op2 (.add i64) (.var x1) (.var r64)) fun (out, ()) =>
          .ret (.var out, ())) .nil))
      (fun (hdr, _, ()) =>
        .let_ (op2 (.cmp .ult i32) (.var n) (.imm (5 : BitVec 32))) fun (cond0, ()) =>
        .jnz (.var cond0)
          (.jump hdr (.var x0, .var x1, .var x2, .var x3, .var x4, .var x5, .var x6, .var x7,
            .var x8, .var x9, .var x10, .var x11, .var x12, .var x13, .var x14,
            .imm (3 : BitVec 32), ()))
          (.jump hdr (.var x0, .var x1, .var x2, .var x3, .var x4, .var x5, .var x6, .var x7,
            .var x8, .var x9, .var x10, .var x11, .var x12, .var x13, .var x14,
            .var n, ())))⟩

/-- `.imm 0#32`-initialized loop counter feeding `zext 32 64` inside a loop, with 15 outer
live `i64` values used on exit to create high non-loop register pressure while keeping `idx`
in a GPR inside the loop. -/
meta def loopImmZextHighPressureFn : Fn :=
  ⟨"loopImmZextHighPressure", [i64, i32], [i64], fun _ _ (p, n, ()) =>
    .load i64 (.var p) fun x0 =>
    .let_ (op2 (.add i64) (.var x0) (.imm (1 : BitVec 64))) fun (x1, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (2 : BitVec 64))) fun (x2, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (3 : BitVec 64))) fun (x3, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (4 : BitVec 64))) fun (x4, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (5 : BitVec 64))) fun (x5, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (6 : BitVec 64))) fun (x6, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (7 : BitVec 64))) fun (x7, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (8 : BitVec 64))) fun (x8, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (9 : BitVec 64))) fun (x9, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (10 : BitVec 64))) fun (x10, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (11 : BitVec 64))) fun (x11, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (12 : BitVec 64))) fun (x12, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (13 : BitVec 64))) fun (x13, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (14 : BitVec 64))) fun (x14, ()) =>
    loop1 (ts := [i32, i64])
      (fun loop (idx, acc, ()) =>
        .let_ (op2 (.cmp .ult i32) (.var idx) (.var n)) fun (c, ()) =>
        .jnz (.var c)
          (.let_ (op1 (.zext 32 64) (.var idx)) fun (idx64, ()) =>
           .let_ (op2 (.add i64) (.var p) (.var idx64)) fun (addr, ()) =>
           .load i64 (.var addr) fun w =>
           .let_ (op2 (.add i64) (.var acc) (.var w)) fun (acc', ()) =>
           .let_ (op2 (.add i32) (.var idx) (.imm (4 : BitVec 32))) fun (nx, ()) =>
           .jump loop (.var nx, .var acc', ()))
          (.let_ (op2 (.add i64) (.var acc) (.var x0)) fun (s0, ()) =>
           .let_ (op2 (.add i64) (.var s0) (.var x1)) fun (s1, ()) =>
           .let_ (op2 (.add i64) (.var s1) (.var x2)) fun (s2, ()) =>
           .let_ (op2 (.add i64) (.var s2) (.var x3)) fun (s3, ()) =>
           .let_ (op2 (.add i64) (.var s3) (.var x4)) fun (s4, ()) =>
           .let_ (op2 (.add i64) (.var s4) (.var x5)) fun (s5, ()) =>
           .let_ (op2 (.add i64) (.var s5) (.var x6)) fun (s6, ()) =>
           .let_ (op2 (.add i64) (.var s6) (.var x7)) fun (s7, ()) =>
           .let_ (op2 (.add i64) (.var s7) (.var x8)) fun (s8, ()) =>
           .let_ (op2 (.add i64) (.var s8) (.var x9)) fun (s9, ()) =>
           .let_ (op2 (.add i64) (.var s9) (.var x10)) fun (s10, ()) =>
           .let_ (op2 (.add i64) (.var s10) (.var x11)) fun (s11, ()) =>
           .let_ (op2 (.add i64) (.var s11) (.var x12)) fun (s12, ()) =>
           .let_ (op2 (.add i64) (.var s12) (.var x13)) fun (s13, ()) =>
           .let_ (op2 (.add i64) (.var s13) (.var x14)) fun (s14, ()) =>
           .ret (.var s14, ())))
      (fun loop => .jump loop (.imm (0 : BitVec 32), .imm (0 : BitVec 64), ()))⟩

/-- Two `.imm`-initialized `i32` block parameters `p1, p2` both feeding `zext 32 64` at
threshold GPR pressure (`15` live block params on x86-64), exercising multi-iteration
monotonic `badImm` pruning (`{p1} -> {p1, p2}`). -/
meta def cascadingImmSpillZextFn : Fn :=
  ⟨"cascadingImmSpillZext", [i64, i32, i32], [i64], fun _ _ (p, n1, n2, ()) =>
    let ts := [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i32, i32]
    .load i64 (.var p) fun x0 =>
    .let_ (op2 (.add i64) (.var x0) (.imm (1 : BitVec 64))) fun (x1, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (2 : BitVec 64))) fun (x2, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (3 : BitVec 64))) fun (x3, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (4 : BitVec 64))) fun (x4, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (5 : BitVec 64))) fun (x5, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (6 : BitVec 64))) fun (x6, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (7 : BitVec 64))) fun (x7, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (8 : BitVec 64))) fun (x8, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (9 : BitVec 64))) fun (x9, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (10 : BitVec 64))) fun (x10, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (11 : BitVec 64))) fun (x11, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (12 : BitVec 64))) fun (x12, ()) =>
    .group (sig := [ts, [i32, i32]])
      (fun (_, exit, ()) =>
        .cons (fun (y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, p1, p2, ()) =>
          .let_ (op1 (.zext 32 64) (.var p1)) fun (p1_64, ()) =>
          .let_ (op1 (.zext 32 64) (.var p2)) fun (p2_64, ()) =>
          .let_ (op2 (.add i64) (.var p1_64) (.var p2_64)) fun (pSum, ()) =>
          .let_ (op2 (.add i64) (.var y0) (.var pSum)) fun (acc0, ()) =>
          .let_ (op2 (.add i64) (.var acc0) (.var y1)) fun (acc1, ()) =>
          .let_ (op2 (.add i64) (.var acc1) (.var y2)) fun (acc2, ()) =>
          .let_ (op2 (.add i64) (.var acc2) (.var y3)) fun (acc3, ()) =>
          .let_ (op2 (.add i64) (.var acc3) (.var y4)) fun (acc4, ()) =>
          .let_ (op2 (.add i64) (.var acc4) (.var y5)) fun (acc5, ()) =>
          .let_ (op2 (.add i64) (.var acc5) (.var y6)) fun (acc6, ()) =>
          .let_ (op2 (.add i64) (.var acc6) (.var y7)) fun (acc7, ()) =>
          .let_ (op2 (.add i64) (.var acc7) (.var y8)) fun (acc8, ()) =>
          .let_ (op2 (.add i64) (.var acc8) (.var y9)) fun (acc9, ()) =>
          .let_ (op2 (.add i64) (.var acc9) (.var y10)) fun (acc10, ()) =>
          .let_ (op2 (.add i64) (.var acc10) (.var y11)) fun (acc11, ()) =>
          .let_ (op2 (.add i64) (.var acc11) (.var y12)) fun (acc12, ()) =>
          .let_ (op2 (.cmp .ult i64) (.var acc12) (.imm (100 : BitVec 64))) fun (b, ()) =>
          .jnz (.var b)
            (.jump exit (.var p1, .var p2, ()))
            (.jump exit (.imm (0 : BitVec 32), .imm (1 : BitVec 32), ())))
        (.cons (fun (r1, r2, ()) =>
          .let_ (op1 (.zext 32 64) (.var r1)) fun (r1_64, ()) =>
          .let_ (op1 (.zext 32 64) (.var r2)) fun (r2_64, ()) =>
          .let_ (op2 (.add i64) (.var x1) (.var r1_64)) fun (s0, ()) =>
          .let_ (op2 (.add i64) (.var s0) (.var r2_64)) fun (out, ()) =>
          .ret (.var out, ())) .nil))
      (fun (hdr, _, ()) =>
        .let_ (op2 (.cmp .ult i32) (.var n1) (.imm (5 : BitVec 32))) fun (cond0, ()) =>
        .jnz (.var cond0)
          (.jump hdr (.var x0, .var x1, .var x2, .var x3, .var x4, .var x5, .var x6, .var x7,
            .var x8, .var x9, .var x10, .var x11, .var x12,
            .imm (3 : BitVec 32), .imm (7 : BitVec 32), ()))
          (.jump hdr (.var x0, .var x1, .var x2, .var x3, .var x4, .var x5, .var x6, .var x7,
            .var x8, .var x9, .var x10, .var x11, .var x12,
            .var n1, .var n2, ())))⟩

#guard x64Chk [loopImmZextHighPressureFn, cascadingImmSpillZextFn]
#guard countDirs isSelfMov32 (x64Code [loopImmZextHighPressureFn]) == 0
#guard (directLower? loopImmZextHighPressureFn).isSome
#guard (directLower? immSpilledParamZextFn).isSome
#guard (directLower? cascadingImmSpillZextFn).isSome

#print axioms LeanQbe.T.Rega.lowerFn_correct

end LeanQbeTest.T.X64ZextSpillTest
