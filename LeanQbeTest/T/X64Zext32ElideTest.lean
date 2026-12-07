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
# Redundant 32-to-64 Zero-Extension Elision Tests (SysV x86-64)

Regression tests on `x64Target` for verified elision of redundant 32->64 zero-extension
moves (`movl %r, %r`) on x86-64:

1. Redundant `movl %r, %r` is elided when a GPR already holds a proven zero-extended
   32-bit value (32-bit ALU `add 32`, 32-bit load `load i32`, incoming ABI argument).
2. Non-canonical 64-bit values (e.g. 64-bit ALU `add 64` truncated to 32-bit) STILL
   emit `movl %r, %r` safely before returning or when zero-extended.
3. Axiom audit (`#print axioms`) confirming only standard Lean axioms.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.X64Zext32ElideTest

open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.X64DirPreds

/-! ## 1. Verified Elision of Redundant 32->64 Zero-Extension -/

/-- 32-bit ALU (`add 32`) returned: GPR is hardware zero-extended, so `canonAbi` emits no `movl`. -/
meta def add32RetFn : Fn :=
  ⟨"add32Ret", [i32, i32], [i32], fun _ _ (a, b, ()) =>
    .let_ (op2 (.add i32) (.var a) (.var b)) fun (c, ()) => .ret (.var c, ())⟩

/-- 32-bit ALU (`xor 32`) returned: emits no `movl`. -/
meta def xor32RetFn : Fn :=
  ⟨"xor32Ret", [i32, i32], [i32], fun _ _ (a, b, ()) =>
    .let_ (op2 (.xor i32) (.var a) (.var b)) fun (c, ()) => .ret (.var c, ())⟩

/-- 32-bit load returned: `load i32` hardware zero-extends upper 32 bits, emits no `movl`. -/
meta def load32RetFn : Fn :=
  ⟨"load32Ret", [i64], [i32], fun _ _ (p, ()) =>
    .load i32 (.var p) fun x => .ret (.var x, ())⟩

/-- `zext 32 64` of 32-bit ALU op: elided completely, emitting no instructions. -/
meta def zextAdd32Fn : Fn :=
  ⟨"zextAdd32", [i32, i32], [i64], fun _ _ (a, b, ()) =>
    .let_ (op2 (.add i32) (.var a) (.var b)) fun (c, ()) =>
    .let_ (op1 (.zext 32 64) (.var c)) fun (d, ()) => .ret (.var d, ())⟩

#guard x64Chk [add32RetFn] && x64Chk [xor32RetFn] && x64Chk [load32RetFn] && x64Chk [zextAdd32Fn]
#guard countDirs isSelfMov32 (x64Code [add32RetFn]) == 0
#guard countDirs isSelfMov32 (x64Code [xor32RetFn]) == 0
#guard countDirs isSelfMov32 (x64Code [load32RetFn]) == 0
#guard countDirs isSelfMov32 (x64Code [zextAdd32Fn]) == 0

/-! ## 2. Non-Canonical 64-bit Values Safely Preserve `movl` -/

/-- Truncated 64-bit `add 64` returned as `i32`: upper bits non-zero, must emit `movl`. -/
meta def truncAdd64RetFn : Fn :=
  ⟨"truncAdd64Ret", [i64, i64], [i32], fun _ _ (a, b, ()) =>
    .let_ (op2 (.add i64) (.var a) (.var b)) fun (c, ()) =>
    .let_ (op1 (.trunc 64 32) (.var c)) fun (d, ()) => .ret (.var d, ())⟩

/-- `zext 32 64` of truncated 64-bit value: must emit `movl` to clear upper bits safely. -/
meta def truncAdd64ZextFn : Fn :=
  ⟨"truncAdd64Zext", [i64, i64], [i64], fun _ _ (a, b, ()) =>
    .let_ (op2 (.add i64) (.var a) (.var b)) fun (c, ()) =>
    .let_ (op1 (.trunc 64 32) (.var c)) fun (d, ()) =>
    .let_ (op1 (.zext 32 64) (.var d)) fun (e, ()) => .ret (.var e, ())⟩

#guard x64Chk [truncAdd64RetFn] && x64Chk [truncAdd64ZextFn]
#guard countDirs isSelfMov32 (x64Code [truncAdd64RetFn]) >= 1
#guard countDirs isSelfMov32 (x64Code [truncAdd64ZextFn]) >= 1

/-! ## 3. Loop-Carried `.gprZ` Fixpoint & `.imm -> Spilled Param` Regression -/

/-- Loop-carried `i32` param initialized with `.imm 0#32`, updated via distinct-arm
`.select i32` and `.copy i32` around the back-edge: `OPT-10a` preserves `.gprZ` so returning
`i32` emits zero self-`movl`s. -/
meta def loopImmCopySelectZ32Fn : Fn :=
  ⟨"loopImmCopySelectZ32", [i64, i32], [i32], fun _ _ (p, n, ()) =>
    loop1 (ts := [i32])
      (fun loop (idx, ()) =>
        .let_ (op2 (.cmp .ult i32) (.var idx) (.var n)) fun (c, ()) =>
        .jnz (.var c)
          (.load i32 (.var p) fun v =>
            .let_ (op2 (.add i32) (.var idx) (.imm (1 : BitVec 32))) fun (nx, ()) =>
            .let_ (op2 (.cmp .ne i32) (.var v) (.imm (0 : BitVec 32))) fun (b, ()) =>
            .let_ (op3 (.select i32) (.var b) (.var nx) (.var v)) fun (sel, ()) =>
            .let_ (op1 (.copy i32) (.var sel)) fun (cp, ()) =>
            .jump loop (.var cp, ()))
          (.ret (.var idx, ())))
      (fun loop => .jump loop (.imm (0 : BitVec 32), ()))⟩

/-- `wasm_fn_18`-shaped regression guard: an `.imm`-initialized `i32` block param forced to
spill (by 16 live params on x86-64) feeds `zext 32 64` while staying live across a downstream
jump. Must compile cleanly without `jump: shuffle` failure. -/
meta def immSpilledParamZextFn : Fn :=
  ⟨"immSpilledParamZext", [i64, i32], [i64], fun _ _ (p, n, ()) =>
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

#guard x64Chk [loopImmCopySelectZ32Fn] && x64Chk [immSpilledParamZextFn]
#guard countDirs isSelfMov32 (x64Code [loopImmCopySelectZ32Fn]) == 0

/-- Direct `Spill.hints` + `Rega.lowerFn` (bypassing `Fn.mid`) test builder for `.copy (.bits n)`
where source `x` stays live across the copy (`x` and `y` both passed to join block). -/
meta def directCopyJoinFn (n : Nat) : Fn :=
  ⟨s!"directCopyJoin{n}", [Ty.bits n], [Ty.bits n], fun _ _ (x, ()) =>
    .group (sig := [[Ty.bits n, Ty.bits n]])
      (fun (_, ()) =>
        .cons (fun (a, b, ()) =>
          .let_ (op2 (.add (Ty.bits n)) (.var a) (.var b)) fun (s, ()) => .ret (.var s, ()))
          .nil)
      (fun (j, ()) =>
        .let_ (op1 (.copy (Ty.bits n)) (.var x)) fun (y, ()) =>
        .jump j (.var x, .var y, ()))⟩

meta def directLower? (f : Fn) : Option (List Directive) :=
  let h := Spill.hints x64Target.toIsa f
  match Rega.lowerFn x64Target.toIsa h f.ext f with
  | .ok ds => some ds
  | .error _ => none

-- `.copy i32` preserves `.gprZ` across non-coalesced copies; `.copy i8/i16` must not claim `.gprZ`.
#guard match directLower? (directCopyJoinFn 32) with
  | some ds => countDirs isSelfMov32 ds == 0
  | none => false
#guard (directLower? (directCopyJoinFn 8)).isSome
#guard (directLower? (directCopyJoinFn 16)).isSome

/-- X5-hints: loop-carried `u32` index feeding `zext 32 64` array addressing inside the loop body
and updated across `.call` (`i32` ABI return) + `.select i32` + `.add i32` back-edges emits zero
redundant `movl %eX, %eX` self zero-extensions. -/
meta def loopCallSelectZext64Fn : Fn :=
  ⟨"loopCallSelectZext64", [i64, i32], [i64], fun _ _ (base, n, ()) =>
    loop1 (ts := [i32, i64])
      (fun loop (idx, acc, ()) =>
        .let_ (op2 (.cmp .ult i32) (.var idx) (.var n)) fun (c, ()) =>
        .jnz (.var c)
          (.let_ (op1 (.zext 32 64) (.var idx)) fun (idx64, ()) =>
           .let_ (op2 (.shl i64) (.var idx64) (.imm (2 : BitVec 64))) fun (off, ()) =>
           .let_ (op2 (.add i64) (.var base) (.var off)) fun (ptr, ()) =>
           .load i32 (.var ptr) fun v =>
           .let_ (op1 (.zext 32 64) (.var v)) fun (v64, ()) =>
           .let_ (op2 (.add i64) (.var acc) (.var v64)) fun (acc', ()) =>
           .call (as := [i32]) (bs := [i32]) "step_u32" (.var v, ()) fun (cRet, ()) =>
           .let_ (op2 (.add i32) (.var idx) (.imm (1 : BitVec 32))) fun (nx, ()) =>
           .let_ (op2 (.cmp .ult i32) (.var cRet) (.var nx)) fun (pickNx, ()) =>
           .let_ (op3 (.select i32) (.var pickNx) (.var nx) (.var cRet)) fun (nextIdx, ()) =>
           .jump loop (.var nextIdx, .var acc', ()))
          (.ret (.var acc, ())))
      (fun loop => .jump loop (.imm (0 : BitVec 32), .imm (0 : BitVec 64), ()))⟩

/-- X5-hints: nested outer + inner loops carrying `u32` indices across both back-edges and indexing
64-bit pointers via `zext 32 64` emit zero redundant `movl %eX, %eX` self zero-extensions. -/
meta def nestedLoopBackEdgeZext64Fn : Fn :=
  ⟨"nestedLoopBackEdgeZext64", [i64, i32, i32], [i64], fun _ _ (base, n, m, ()) =>
    loop1 (ts := [i32, i64])
      (fun outer (i, acc, ()) =>
        .let_ (op2 (.cmp .ult i32) (.var i) (.var n)) fun (ci, ()) =>
        .jnz (.var ci)
          (loop1 (ts := [i32, i64])
            (fun inner (j, iacc, ()) =>
              .let_ (op2 (.cmp .ult i32) (.var j) (.var m)) fun (cj, ()) =>
              .jnz (.var cj)
                (.let_ (op2 (.add i32) (.var i) (.var j)) fun (ij, ()) =>
                 .let_ (op1 (.zext 32 64) (.var ij)) fun (ij64, ()) =>
                 .let_ (op2 (.shl i64) (.var ij64) (.imm (2 : BitVec 64))) fun (off, ()) =>
                 .let_ (op2 (.add i64) (.var base) (.var off)) fun (ptr, ()) =>
                 .load i32 (.var ptr) fun w =>
                 .let_ (op1 (.zext 32 64) (.var w)) fun (w64, ()) =>
                 .let_ (op2 (.add i64) (.var iacc) (.var w64)) fun (iacc', ()) =>
                 .let_ (op2 (.add i32) (.var j) (.imm (1 : BitVec 32))) fun (j', ()) =>
                 .jump inner (.var j', .var iacc', ()))
                (.let_ (op2 (.add i32) (.var i) (.imm (1 : BitVec 32))) fun (i', ()) =>
                 .jump outer (.var i', .var iacc, ())))
            (fun inner => .jump inner (.imm (0 : BitVec 32), .var acc, ())))
          (.ret (.var acc, ())))
      (fun outer => .jump outer (.imm (0 : BitVec 32), .imm (0 : BitVec 64), ()))⟩

meta def stepU32Fn : Fn :=
  ⟨"step_u32", [i32], [i32], fun _ _ (v, ()) =>
    .let_ (op2 (.add i32) (.var v) (.imm (1 : BitVec 32))) fun (r, ()) => .ret (.var r, ())⟩

#guard x64Chk [stepU32Fn, loopCallSelectZext64Fn] && x64Chk [nestedLoopBackEdgeZext64Fn]
#guard countDirs isSelfMov32 (x64Code [stepU32Fn, loopCallSelectZext64Fn]) == 0
#guard countDirs isSelfMov32 (x64Code [nestedLoopBackEdgeZext64Fn]) == 0

/-! ## 4. Axiom Audit -/

#print axioms LeanQbe.T.Rega.lowerFn_correct
#print axioms LeanQbe.T.Rega.abiHeld_ok
#print axioms LeanQbe.T.Rega.skipOk_of_abiSkips
#print axioms LeanQbe.T.Rega.lowerOp_ok
#print axioms LeanQbe.T.Rega.lowerLoad_ok

end LeanQbeTest.T.X64Zext32ElideTest
