module

import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.MainLemmas
import LeanQbe.T.Driver
import LeanQbe.T.MainInline
import LeanQbe.T.Spill
import LeanQbeTest.T.Arm64DirPreds
import LeanQbeTest.T.RegaTestKit
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Spill
meta import LeanQbeTest.T.Arm64DirPreds
meta import LeanQbeTest.T.RegaTestKit

/-!
# `OPT-X5b` Zero-Extension Spill & Retry Regression Tests (AArch64)

Arm64 regression guards for the bounded monotonic `OPT-X5b` `SpillW62`/`Spill` Z32 feedback loop:

1. `armImmSpilledParamZextFn`: exceeds Arm64's `27` GPRs (`16` allocatable + `11` callee-saved),
   forcing an `.imm`-initialized `i32` block param feeding `zext 32 64` to spill to a stack
   slot (exercising the `wasm_fn_150` spill-retry path on Arm64 cleanly).
2. `armLoopImmZextHighPressureFn`: `.imm`-initialized `i32` loop counter feeding `zext 32 64`
   inside a loop with `28` outer live `i64` variables still elides `UBFM #0, #31` /
   `ORR w, wzr, w` zero-extensions (`0` redundant zero-extension directives).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.Arm64ZextSpillTest

open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64
open LeanQbeTest.T.RegaTestKit LeanQbeTest.T.Arm64DirPreds

meta def directLowerArm64? (f : Fn) : Option (List Directive) :=
  let h := Spill.hints armIsa f
  match Rega.lowerFn armIsa h f.ext f with
  | .ok ds => some ds
  | .error _ => none

/-- Arm64 `wasm_fn_150`-shaped regression guard: `28` live block parameters (`27` `i64` +
`1` `.imm`-fed `i32`) exceed Arm64's `27` GPRs, forcing `idx` to spill across `zext 32 64`
and a downstream jump without `jump: shuffle` or `jump: zext`. -/
meta def armImmSpilledParamZextFn : Fn :=
  ⟨"armImmSpilledParamZext", [i64, i32], [i64], fun _ _ (p, n, ()) =>
    let ts := List.replicate 27 i64 ++ [i32]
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
    .let_ (op2 (.add i64) (.var x0) (.imm (15 : BitVec 64))) fun (x15, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (16 : BitVec 64))) fun (x16, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (17 : BitVec 64))) fun (x17, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (18 : BitVec 64))) fun (x18, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (19 : BitVec 64))) fun (x19, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (20 : BitVec 64))) fun (x20, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (21 : BitVec 64))) fun (x21, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (22 : BitVec 64))) fun (x22, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (23 : BitVec 64))) fun (x23, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (24 : BitVec 64))) fun (x24, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (25 : BitVec 64))) fun (x25, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (26 : BitVec 64))) fun (x26, ()) =>
    .group (sig := [ts, [i32]])
      (fun (_, exit, ()) =>
        .cons (fun (y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15,
            y16, y17, y18, y19, y20, y21, y22, y23, y24, y25, y26, idx, ()) =>
          .let_ (op1 (.zext 32 64) (.var idx)) fun (idx64, ()) =>
          .let_ (op2 (.add i64) (.var y0) (.var idx64)) fun (a0, ()) =>
          .let_ (op2 (.add i64) (.var a0) (.var y1)) fun (a1, ()) =>
          .let_ (op2 (.add i64) (.var a1) (.var y2)) fun (a2, ()) =>
          .let_ (op2 (.add i64) (.var a2) (.var y3)) fun (a3, ()) =>
          .let_ (op2 (.add i64) (.var a3) (.var y4)) fun (a4, ()) =>
          .let_ (op2 (.add i64) (.var a4) (.var y5)) fun (a5, ()) =>
          .let_ (op2 (.add i64) (.var a5) (.var y6)) fun (a6, ()) =>
          .let_ (op2 (.add i64) (.var a6) (.var y7)) fun (a7, ()) =>
          .let_ (op2 (.add i64) (.var a7) (.var y8)) fun (a8, ()) =>
          .let_ (op2 (.add i64) (.var a8) (.var y9)) fun (a9, ()) =>
          .let_ (op2 (.add i64) (.var a9) (.var y10)) fun (a10, ()) =>
          .let_ (op2 (.add i64) (.var a10) (.var y11)) fun (a11, ()) =>
          .let_ (op2 (.add i64) (.var a11) (.var y12)) fun (a12, ()) =>
          .let_ (op2 (.add i64) (.var a12) (.var y13)) fun (a13, ()) =>
          .let_ (op2 (.add i64) (.var a13) (.var y14)) fun (a14, ()) =>
          .let_ (op2 (.add i64) (.var a14) (.var y15)) fun (a15, ()) =>
          .let_ (op2 (.add i64) (.var a15) (.var y16)) fun (a16, ()) =>
          .let_ (op2 (.add i64) (.var a16) (.var y17)) fun (a17, ()) =>
          .let_ (op2 (.add i64) (.var a17) (.var y18)) fun (a18, ()) =>
          .let_ (op2 (.add i64) (.var a18) (.var y19)) fun (a19, ()) =>
          .let_ (op2 (.add i64) (.var a19) (.var y20)) fun (a20, ()) =>
          .let_ (op2 (.add i64) (.var a20) (.var y21)) fun (a21, ()) =>
          .let_ (op2 (.add i64) (.var a21) (.var y22)) fun (a22, ()) =>
          .let_ (op2 (.add i64) (.var a22) (.var y23)) fun (a23, ()) =>
          .let_ (op2 (.add i64) (.var a23) (.var y24)) fun (a24, ()) =>
          .let_ (op2 (.add i64) (.var a24) (.var y25)) fun (a25, ()) =>
          .let_ (op2 (.add i64) (.var a25) (.var y26)) fun (a26, ()) =>
          .let_ (op2 (.cmp .ult i64) (.var a26) (.imm (100 : BitVec 64))) fun (b, ()) =>
          .jnz (.var b) (.jump exit (.var idx, ())) (.jump exit (.imm (0 : BitVec 32), ())))
        (.cons (fun (r32, ()) =>
          .let_ (op1 (.zext 32 64) (.var r32)) fun (r64, ()) =>
          .let_ (op2 (.add i64) (.var x1) (.var r64)) fun (out, ()) =>
          .ret (.var out, ())) .nil))
      (fun (hdr, _, ()) =>
        .let_ (op2 (.cmp .ult i32) (.var n) (.imm (5 : BitVec 32))) fun (cond0, ()) =>
        .jnz (.var cond0)
          (.jump hdr (.var x0, .var x1, .var x2, .var x3, .var x4, .var x5, .var x6, .var x7,
            .var x8, .var x9, .var x10, .var x11, .var x12, .var x13, .var x14, .var x15,
            .var x16, .var x17, .var x18, .var x19, .var x20, .var x21, .var x22, .var x23,
            .var x24, .var x25, .var x26, .imm (3 : BitVec 32), ()))
          (.jump hdr (.var x0, .var x1, .var x2, .var x3, .var x4, .var x5, .var x6, .var x7,
            .var x8, .var x9, .var x10, .var x11, .var x12, .var x13, .var x14, .var x15,
            .var x16, .var x17, .var x18, .var x19, .var x20, .var x21, .var x22, .var x23,
            .var x24, .var x25, .var x26, .var n, ())))⟩

/-- Arm64 `.imm`-initialized loop counter feeding `zext 32 64` with `28` outer live `i64`
values still elides `UBFM #0, #31` / `ORR w, wzr, w`. -/
meta def armLoopImmZextHighPressureFn : Fn :=
  ⟨"armLoopImmZextHighPressure", [i64, i32], [i64], fun _ _ (p, n, ()) =>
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
    .let_ (op2 (.add i64) (.var x0) (.imm (15 : BitVec 64))) fun (x15, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (16 : BitVec 64))) fun (x16, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (17 : BitVec 64))) fun (x17, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (18 : BitVec 64))) fun (x18, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (19 : BitVec 64))) fun (x19, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (20 : BitVec 64))) fun (x20, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (21 : BitVec 64))) fun (x21, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (22 : BitVec 64))) fun (x22, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (23 : BitVec 64))) fun (x23, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (24 : BitVec 64))) fun (x24, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (25 : BitVec 64))) fun (x25, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (26 : BitVec 64))) fun (x26, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (27 : BitVec 64))) fun (x27, ()) =>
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
           .let_ (op2 (.add i64) (.var s14) (.var x15)) fun (s15, ()) =>
           .let_ (op2 (.add i64) (.var s15) (.var x16)) fun (s16, ()) =>
           .let_ (op2 (.add i64) (.var s16) (.var x17)) fun (s17, ()) =>
           .let_ (op2 (.add i64) (.var s17) (.var x18)) fun (s18, ()) =>
           .let_ (op2 (.add i64) (.var s18) (.var x19)) fun (s19, ()) =>
           .let_ (op2 (.add i64) (.var s19) (.var x20)) fun (s20, ()) =>
           .let_ (op2 (.add i64) (.var s20) (.var x21)) fun (s21, ()) =>
           .let_ (op2 (.add i64) (.var s21) (.var x22)) fun (s22, ()) =>
           .let_ (op2 (.add i64) (.var s22) (.var x23)) fun (s23, ()) =>
           .let_ (op2 (.add i64) (.var s23) (.var x24)) fun (s24, ()) =>
           .let_ (op2 (.add i64) (.var s24) (.var x25)) fun (s25, ()) =>
           .let_ (op2 (.add i64) (.var s25) (.var x26)) fun (s26, ()) =>
           .let_ (op2 (.add i64) (.var s26) (.var x27)) fun (s27, ()) =>
           .ret (.var s27, ())))
      (fun loop => .jump loop (.imm (0 : BitVec 32), .imm (0 : BitVec 64), ()))⟩

/-- Regression (`PR-R49-1`): `p0 = base + ((zext 32->64 idx) <<< 2)` has only one syntactic use
(`p1 = p0 + 12`), while `p2 = p1 + 4` elides to `addImm64 p0 16` (`addrDeps` root `p0`).
`fastAddDeferHints` must count `addrDeps` so `p0` is not deferred by `deferLea` into `p1`, which
previously broke Arm64 `lowerStore` (`store: op/addr`) on `kissat_propagate_ignore_hot`. -/
meta def armDeferLeaAddrDepsStoreFn : Fn :=
  ⟨"armDeferLeaAddrDepsStore", [i64, i32, i32, i32, i32, i64], [i64],
    fun _ _ (base, idx, v0, v1, v2, k, ()) =>
      .let_ (op1 (.zext 32 64) (.var idx)) fun (z, ()) =>
      .let_ (op2 (.shl i64) (.var z) (.imm (2 : BitVec 64))) fun (s, ()) =>
      .let_ (op2 (.add i64) (.var base) (.var s)) fun (p0, ()) =>
      .let_ (op2 (.add i64) (.var p0) (.imm (12 : BitVec 64))) fun (p1, ()) =>
      .store (.var v0) (.var p1) <|
      .let_ (op2 (.add i64) (.var p1) (.imm (4 : BitVec 64))) fun (p2, ()) =>
      .store (.var v1) (.var p2) <|
      .let_ (op2 (.shl i64) (.var k) (.imm (2 : BitVec 64))) fun (ks, ()) =>
      .let_ (op2 (.add i64) (.var p1) (.var ks)) fun (pk, ()) =>
      .store (.var v2) (.var pk) <|
      .ret (.var p1, ())⟩

#guard armChk [armImmSpilledParamZextFn, armLoopImmZextHighPressureFn, armDeferLeaAddrDepsStoreFn]
#guard countDirs isArmOrrWOrUbfmDir (armCode [armLoopImmZextHighPressureFn]) == 0
#guard (directLowerArm64? armImmSpilledParamZextFn).isSome
#guard (directLowerArm64? armLoopImmZextHighPressureFn).isSome
#guard (directLowerArm64? armDeferLeaAddrDepsStoreFn).isSome

#assert_std3 LeanQbe.T.Arm64.armTarget
#assert_std3 LeanQbe.T.compile_sound

end LeanQbeTest.T.Arm64ZextSpillTest
