module

import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.Arm64.IselLemmas4
import LeanQbe.T.MainLemmas
import LeanQbe.T.Spill
import LeanQbeTest.T.Arm64DirPreds
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Arm64.Isel
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Spill
meta import LeanQbeTest.T.Arm64DirPreds

/-!
# Wave C3 IR Speedups (`AddrRangeOpt`) End-to-End AArch64 Codegen Tests

Verifies end-to-end compilation through `armTarget` (`Rega.lowerFn` + `checkCompile`) for:
1. Loop-aware address reassociation (`base + ((inv + iv) << 2)` and
   `base + ((zext(iv) + zext(inv)) << 2)`):
   hoists invariant `base + (inv << 2)` out of the loop (pre-loop `ADD_s ... LSL #2`) and emits a
   single scaled-index `LDR w, [xB, xI, lsl #2]` (`UXTX #2`) inside the loop.
2. Signed/unsigned range-check collapse (`0x30 <=s x && x <s 0x3a`, `(0 <=s x && x <s 64)`):
   emits single comparison + conditional branch with zero `AND`/`CSET`.
3. Standard-axiom audit (`#print axioms`).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.AddrRangeOptArm64Test

open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64 LeanQbeTest.T.Arm64DirPreds

/-! ## Helpers -/

meta def isIdxScale2Ldr : Directive → Bool
  | .instr { operation := .LDR _ (.addr { off := .reg { ext := e, .. }, .. }), .. } =>
    e.amount == .E2
  | _ => false

meta def isUbfmDir : Directive → Bool
  | .instr { operation := .UBFM .., .. } => true
  | _ => false

meta def isAddShift2Dir : Directive → Bool
  | .instr { operation := .ADD_s _ _ sr, .. } => sr.shift == .LSL && sr.amount == 2
  | _ => false

meta def isAddUxtw2Dir : Directive → Bool
  | .instr {
      operation := .ADD_e _ _ (.ext { ext := { type := .UXTW, amount := .E2 }, .. }), .. } =>
    true
  | _ => false

meta def isCselDir : Directive → Bool
  | .instr { operation := .CSEL .., .. } => true
  | _ => false

meta def isAnyAndDir (d : Directive) : Bool :=
  Arm64DirPreds.isAndDir d || isAndsDir d

meta def isCsincCsetDir : Directive → Bool
  | .instr { operation := .CSINC .., .. } => true
  | _ => false

/-! ## 1. Hoisted Shifted Base + Single `[xB, xI, lsl #2]` Loop Load -/

meta def arm64LoopIdxFn : Fn :=
  ⟨"arm64LoopIdx", [i64, i64, i64], [i64], fun _ _ (base, inv, n, ()) =>
    loop1 (ts := [i64, i64])
      (fun lp (iv, acc, ()) =>
        .let_ (op2 (.cmp .eq i64) (.var iv) (.var n)) fun (done, ()) =>
        .jnz (.var done) (.ret (.var acc, ()))
          (.let_ (op2 (.add i64) (.var inv) (.var iv)) fun (idx, ()) =>
           .let_ (op2 (.shl i64) (.var idx) (.imm 2)) fun (off, ()) =>
           .let_ (op2 (.add i64) (.var base) (.var off)) fun (ptr, ()) =>
           .load i32 (.var ptr) fun w =>
           .let_ (op1 (.zext 32 64) (.var w)) fun (w64, ()) =>
           .let_ (op2 (.add i64) (.var acc) (.var w64)) fun (acc', ()) =>
           .let_ (op2 (.add i64) (.var iv) (.imm 1)) fun (iv', ()) =>
           .jump lp (.var iv', .var acc', ())))
      (fun lp => .jump lp (.imm 0, .imm 0, ()))⟩

meta def arm64LoopZextIdxFn : Fn :=
  ⟨"arm64LoopZextIdx", [i64, i32, i32], [i64], fun _ _ (base, inv, n, ()) =>
    loop1 (ts := [i32, i64])
      (fun lp (iv, acc, ()) =>
        .let_ (op2 (.cmp .eq i32) (.var iv) (.var n)) fun (done, ()) =>
        .jnz (.var done) (.ret (.var acc, ()))
          (.let_ (op1 (.zext 32 64) (.var iv)) fun (iv64, ()) =>
           .let_ (op1 (.zext 32 64) (.var inv)) fun (inv64, ()) =>
           .let_ (op2 (.add i64) (.var iv64) (.var inv64)) fun (idx, ()) =>
           .let_ (op2 (.shl i64) (.var idx) (.imm 2)) fun (off, ()) =>
           .let_ (op2 (.add i64) (.var base) (.var off)) fun (ptr, ()) =>
           .load i32 (.var ptr) fun w =>
           .let_ (op1 (.zext 32 64) (.var w)) fun (w64, ()) =>
           .let_ (op2 (.add i64) (.var acc) (.var w64)) fun (acc', ()) =>
           .let_ (op2 (.add i32) (.var iv) (.imm 1)) fun (iv', ()) =>
           .jump lp (.var iv', .var acc', ())))
      (fun lp => .jump lp (.imm 0, .imm 0, ()))⟩

meta def arm64LoopZextDispIdxFn : Fn :=
  ⟨"arm64LoopZextDispIdx", [i64, i32, i32], [i64], fun _ _ (base, inv, n, ()) =>
    loop1 (ts := [i32, i64])
      (fun lp (iv, acc, ()) =>
        .let_ (op2 (.cmp .eq i32) (.var iv) (.var n)) fun (done, ()) =>
        .jnz (.var done) (.ret (.var acc, ()))
          (.let_ (op1 (.zext 32 64) (.var iv)) fun (iv64, ()) =>
           .let_ (op2 (.add i64) (.var iv64) (.imm 3)) fun (ivDisp, ()) =>
           .let_ (op1 (.zext 32 64) (.var inv)) fun (inv64, ()) =>
           .let_ (op2 (.add i64) (.var ivDisp) (.var inv64)) fun (idx, ()) =>
           .let_ (op2 (.shl i64) (.var idx) (.imm 2)) fun (off, ()) =>
           .let_ (op2 (.add i64) (.var base) (.var off)) fun (ptr, ()) =>
           .load i32 (.var ptr) fun w =>
           .let_ (op1 (.zext 32 64) (.var w)) fun (w64, ()) =>
           .let_ (op2 (.add i64) (.var acc) (.var w64)) fun (acc', ()) =>
           .let_ (op2 (.add i32) (.var iv) (.imm 1)) fun (iv', ()) =>
           .jump lp (.var iv', .var acc', ())))
      (fun lp => .jump lp (.imm 0, .imm 0, ()))⟩

#guard armChk [arm64LoopIdxFn]
#guard armChk [arm64LoopZextIdxFn]
#guard armChk [arm64LoopZextDispIdxFn]
#guard countDirs isIdxScale2Ldr (armCode [arm64LoopIdxFn]) == 1
#guard countDirs isUbfmDir (armCode [arm64LoopIdxFn]) == 0
#guard countDirs isAddShift2Dir (armCode [arm64LoopIdxFn]) == 1
#guard countDirs isIdxScale2Ldr (armCode [arm64LoopZextIdxFn]) == 1
#guard countDirs isUbfmDir (armCode [arm64LoopZextIdxFn]) == 0
#guard countDirs isAddUxtw2Dir (armCode [arm64LoopZextIdxFn]) == 1
#guard countDirs isIdxScale2Ldr (armCode [arm64LoopZextDispIdxFn]) == 1
#guard countDirs isUbfmDir (armCode [arm64LoopZextDispIdxFn]) == 0
#guard countDirs isAddUxtw2Dir (armCode [arm64LoopZextDispIdxFn]) == 1

/-! ## 2. Collapsed Range Checks (Zero `AND`/`CSET`, Single Compare) -/

meta def arm64DigitBranchFn : Fn :=
  ⟨"arm64DigitBranch", [i8, i64, i64], [i64], fun _ _ (ch, a, b, ()) =>
    .let_ (op2 (.cmp .sge i8) (.var ch) (.imm 0x30#8)) fun (c1, ()) =>
    .let_ (op2 (.cmp .slt i8) (.var ch) (.imm 0x3a#8)) fun (c2, ()) =>
    .let_ (op2 (.and .bool) (.var c1) (.var c2)) fun (ok, ()) =>
    .jnz (.var ok) (.ret (.var a, ())) (.ret (.var b, ()))⟩

meta def arm64DigitStoreBranchFn : Fn :=
  ⟨"arm64DigitStoreBranch", [i8, i64, i64], [i64], fun _ _ (ch, p, a, ()) =>
    .let_ (op2 (.cmp .sge i8) (.var ch) (.imm 0x30#8)) fun (c1, ()) =>
    .let_ (op2 (.cmp .slt i8) (.var ch) (.imm 0x3a#8)) fun (c2, ()) =>
    .let_ (op2 (.and .bool) (.var c1) (.var c2)) fun (ok, ()) =>
    .jnz (.var ok) (.store (.var a) (.var p) (.ret (.imm 1, ()))) (.ret (.imm 0, ()))⟩

meta def arm64ZeroLoBranchFn : Fn :=
  ⟨"arm64ZeroLoBranch", [i32, i64, i64], [i64], fun _ _ (x, a, b, ()) =>
    .let_ (op2 (.cmp .sge i32) (.var x) (.imm 0#32)) fun (c1, ()) =>
    .let_ (op2 (.cmp .slt i32) (.var x) (.imm 64#32)) fun (c2, ()) =>
    .let_ (op2 (.and .bool) (.var c1) (.var c2)) fun (ok, ()) =>
    .jnz (.var ok) (.ret (.var a, ())) (.ret (.var b, ()))⟩

meta def arm64ZextSignedRangeBranchFn : Fn :=
  ⟨"arm64ZextSignedRangeBranch", [i32, i64, i64], [i64], fun _ _ (x, a, b, ()) =>
    .let_ (op1 (.zext 32 64) (.var x)) fun (z1, ()) =>
    .let_ (op2 (.cmp .sge i64) (.var z1) (.imm 0#64)) fun (c1, ()) =>
    .let_ (op1 (.zext 32 64) (.var x)) fun (z2, ()) =>
    .let_ (op2 (.cmp .slt i64) (.var z2) (.imm 64#64)) fun (c2, ()) =>
    .let_ (op2 (.and .bool) (.var c1) (.var c2)) fun (ok, ()) =>
    .jnz (.var ok) (.ret (.var a, ())) (.ret (.var b, ()))⟩

#guard armChk [arm64DigitBranchFn]
#guard armChk [arm64DigitStoreBranchFn]
#guard armChk [arm64ZeroLoBranchFn]
#guard armChk [arm64ZextSignedRangeBranchFn]
#guard countDirs isAnyAndDir (armCode [arm64DigitBranchFn]) == 0
#guard countDirs isCsincCsetDir (armCode [arm64DigitBranchFn]) == 0
#guard countDirs isSubsDir (armCode [arm64DigitBranchFn]) == 1
#guard countDirs isCselDir (armCode [arm64DigitBranchFn]) == 1
#guard countDirs isAnyAndDir (armCode [arm64DigitStoreBranchFn]) == 0
#guard countDirs isCsincCsetDir (armCode [arm64DigitStoreBranchFn]) == 0
#guard countDirs isBcondDir (armCode [arm64DigitStoreBranchFn]) == 1
#guard countDirs isAnyAndDir (armCode [arm64ZeroLoBranchFn]) == 0
#guard countDirs isCsincCsetDir (armCode [arm64ZeroLoBranchFn]) == 0
#guard countDirs isSubsDir (armCode [arm64ZeroLoBranchFn]) == 1
#guard countDirs isAnyAndDir (armCode [arm64ZextSignedRangeBranchFn]) == 0
#guard countDirs isCsincCsetDir (armCode [arm64ZextSignedRangeBranchFn]) == 0
#guard countDirs isSubsDir (armCode [arm64ZextSignedRangeBranchFn]) == 1

/-! ## 3. Axiom Audit -/

#assert_std3 LeanQbe.T.Arm64.armGprSpec
#assert_std3 LeanQbe.T.Arm64.armLabelClean
#assert_std3 LeanQbe.T.compile_sound

end LeanQbeTest.T.AddrRangeOptArm64Test
