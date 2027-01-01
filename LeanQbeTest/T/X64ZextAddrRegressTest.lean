module

import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.MainLemmas
import LeanQbe.T.Spill
import LeanQbeTest.T.RegaTestKit
import LeanQbeTest.T.X64DirPreds
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.MainLemmas
meta import LeanQbe.T.Spill
meta import LeanQbeTest.T.RegaTestKit
meta import LeanQbeTest.T.X64DirPreds

/-!
# SysV x86-64 Non-Regression Tests for `.zext 32 64` Addressing (`X64ZextAddrRegressTest`)

Verifies that adding Arm64 `UXTW` index-extension fusion preserves `x64Target` soundness and
code quality:
1. `x64Isa.addrZextGprZOnly := true` gates `supportsAddrZextIdx` so canonical `.gprZ`
   zero extensions fold into x64 SIB addressing while non-`.gprZ` (`trunc`) preserves `movl`.
2. Programs with `zext 32 64` + scaled index compile cleanly (`checkCompile = true`) and still
   fold `[base + zext <<< sc + disp]` / `base + (zext <<< sc)` via x64 SIB addressing.
3. Axiom audit (`std3` only) on `x64Target`, `x64LabelClean`, and `compile_sound`.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.X64ZextAddrRegressTest

open Kraken.X64
open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.RegaTestKit LeanQbeTest.T.X64DirPreds

theorem x64_supportsAddrZextIdx_rfl :
    x64Target.toIsa.addrZextGprZOnly = true ∧
    x64Target.toIsa.supportsAddrZextIdx i64 .s1 0#64 = true ∧
    x64Target.toIsa.supportsAddrZextIdx i32 .s4 0#64 = true :=
  ⟨rfl, rfl, rfl⟩

/-- Non-canonical `add 64` -> `trunc 64 32` -> `zext 32 64`: x64 MUST still emit `movl`! -/
meta def truncAddZextLoadX64Fn : Fn :=
  ⟨"trunc_add_zext_load_x64", [i64, i64], [i32], fun _ _ (b, y, ()) =>
    .let_ (op2 (.add i64) (.var y) (.imm 1)) fun (y1, ()) =>
    .let_ (op1 (.trunc 64 32) (.var y1)) fun (w, ()) =>
    .let_ (op1 (.zext 32 64) (.var w)) fun (z, ()) =>
    .let_ (op2 (.shl i64) (.var z) (.imm 2)) fun (sc, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var sc)) fun (p, ()) =>
    .load i32 (.var p) fun v => .ret (.var v, ())⟩

meta def loadI32ZextX64Fn : Fn :=
  ⟨"load_i32_zext_x64", [i64, i32], [i32], fun _ _ (b, i, ()) =>
    .let_ (op1 (.zext 32 64) (.var i)) fun (z, ()) =>
    .let_ (op2 (.shl i64) (.var z) (.imm 2)) fun (sc, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var sc)) fun (p, ()) =>
    .load i32 (.var p) fun v => .ret (.var v, ())⟩

meta def loadI64ZextDispX64Fn : Fn :=
  ⟨"load_i64_zext_disp_x64", [i64, i32], [i64], fun _ _ (b, i, ()) =>
    .let_ (op1 (.zext 32 64) (.var i)) fun (z, ()) =>
    .let_ (op2 (.shl i64) (.var z) (.imm 3)) fun (sc, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var sc)) fun (p0, ()) =>
    .let_ (op2 (.add i64) (.var p0) (.imm 16)) fun (p, ()) =>
    .load i64 (.var p) fun v => .ret (.var v, ())⟩

meta def storeI32ZextX64Fn : Fn :=
  ⟨"store_i32_zext_x64", [i64, i32, i32], [i64], fun _ _ (b, i, v, ()) =>
    .let_ (op1 (.zext 32 64) (.var i)) fun (z, ()) =>
    .let_ (op2 (.shl i64) (.var z) (.imm 2)) fun (sc, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var sc)) fun (p, ()) =>
    .store (.var v) (.var p) (.ret (.imm 0, ()))⟩

meta def leaScaledZextX64Fn : Fn :=
  ⟨"lea_scaled_zext_x64", [i64, i32], [i64], fun _ _ (b, i, ()) =>
    .let_ (op1 (.zext 32 64) (.var i)) fun (z, ()) =>
    .let_ (op2 (.shl i64) (.var z) (.imm 3)) fun (sc, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var sc)) fun (p0, ()) =>
    .let_ (op2 (.add i64) (.var p0) (.imm 8)) fun (r, ()) => .ret (.var r, ())⟩

/-- Fused `cmpMemZextIdx` with canonical `.gprZ` index: `0` `movl` and `0` heap load. -/
meta def cmpMemZextX64Fn : Fn :=
  ⟨"cmp_mem_zext_x64", [i64, i32], [i64], fun _ _ (b, i, ()) =>
    .let_ (op1 (.zext 32 64) (.var i)) fun (z, ()) =>
    .let_ (op2 (.shl i64) (.var z) (.imm 2)) fun (sc, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var sc)) fun (p, ()) =>
    .load i32 (.var p) fun v =>
    .let_ (op2 (.cmp .eq i32) (.var v) (.imm 5#32)) fun (c, ()) =>
    .jnz (.var c) (.ret (.imm 1#64, ())) (.ret (.imm 0#64, ()))⟩

/-- `ar[cref] & PH_GARB != 0` with canonical `.gprZ` index lowers to a single `testb`,
`0` `movl`, `0` `lea`, and `0` `and`. -/
meta def testMemZextGarbX64Fn : Fn :=
  ⟨"test_mem_zext_garb_x64", [i64, i32], [i64], fun _ _ (b, i, ()) =>
    .let_ (op1 (.zext 32 64) (.var i)) fun (z, ()) =>
    .let_ (op2 (.shl i64) (.var z) (.imm 2)) fun (sc, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var sc)) fun (p, ()) =>
    .load i32 (.var p) fun v =>
    .let_ (op2 (.and i32) (.var v) (.imm 0x00080000#32)) fun (t, ()) =>
    .let_ (op2 (.cmp .ne i32) (.var t) (.imm 0#32)) fun (c, ()) =>
    .jnz (.var c) (.ret (.imm 1#64, ())) (.ret (.imm 0#64, ()))⟩

def isTestbMemDir : Directive → Bool
  | .instr (.regular _ .W8 (.test (.mem _) _)) => true
  | _ => false

#guard x64Chk [truncAddZextLoadX64Fn, loadI32ZextX64Fn, loadI64ZextDispX64Fn,
  storeI32ZextX64Fn, leaScaledZextX64Fn, cmpMemZextX64Fn, testMemZextGarbX64Fn]
#guard countDirs isSelfMov32 (x64Code [truncAddZextLoadX64Fn]) >= 1
#guard countDirs isSelfMov32 (x64Code [loadI32ZextX64Fn]) == 0
#guard countDirs isSelfMov32 (x64Code [loadI64ZextDispX64Fn]) == 0
#guard countDirs isSelfMov32 (x64Code [storeI32ZextX64Fn]) == 0
#guard countDirs isSelfMov32 (x64Code [cmpMemZextX64Fn]) == 0
#guard countDirs isSelfMov32 (x64Code [testMemZextGarbX64Fn]) == 0
#guard countDirs isLeaAny (x64Code [testMemZextGarbX64Fn]) == 0
#guard countDirs isAndDir (x64Code [testMemZextGarbX64Fn]) == 0
#guard countDirs isTestDir (x64Code [testMemZextGarbX64Fn]) == 1
#guard countDirs isTestbMemDir (x64Code [testMemZextGarbX64Fn]) == 1
#guard countDirs isLea64 (x64Code [leaScaledZextX64Fn]) == 1

#assert_std3 LeanQbe.T.Amd64.x64Target
#assert_std3 LeanQbe.T.Amd64.x64LabelClean
#assert_std3 LeanQbe.T.compile_sound

end LeanQbeTest.T.X64ZextAddrRegressTest
