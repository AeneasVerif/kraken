module

import LeanQbe.T.Arm64.Targ
import LeanQbe.T.Spill
import LeanQbeTest.T.Arm64DirPreds
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Spill
meta import LeanQbeTest.T.Arm64DirPreds

/-!
# W2-R1 Arm64 Non-Regression Tests (`W2R1AddrSumP4Arm64Test`)

Companion Arm64 tests verifying:
1. `R1-ADDRSUM0` does not regress Arm64 byte-array addressing: multi-offset `(base + idx) + disp`
   keeps `base + idx` in an allocatable GPR with `0` `add x16` scratch instructions.
2. `P4` (`x * 10 + y` and LRAT `d = b - 48; acc * 10 + d`) lowers cleanly on `armTarget` to shifted
   `add` instructions with `0` `add x16` scratch overhead.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.W2R1AddrSumP4Arm64Test

open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64 LeanQbeTest.T.Arm64DirPreds

meta def isArmAddX16 : Directive → Bool
  | .instr { operation := .ADD_s (.low (.reg .X16) _) _ _, .. } => true
  | .instr { operation := .ADD_e (.low (.reg .X16) _) _ _, .. } => true
  | _ => false

meta def byteSibStoreMultiFn : Fn :=
  ⟨"byteSibStoreMulti", [i64, i64, i64], [i64], fun _ _ (base, idx, val, ()) =>
    .let_ (op2 (.add i64) (.var base) (.var idx)) fun (t, ()) =>
    .let_ (op2 (.add i64) (.var t) (.imm 8#64)) fun (p1, ()) =>
    .let_ (op2 (.add i64) (.var t) (.imm 16#64)) fun (p2, ()) =>
    .store (t := i64) (.var val) (.var t) (
    .store (t := i64) (.var val) (.var p1) (
    .store (t := i64) (.var val) (.var p2) (
    .ret (.var val, ()))))⟩

meta def mul10AddVar64Fn : Fn :=
  ⟨"mul10AddVar64", [i64, i64], [i64], fun _ _ (x, y, ()) =>
    .let_ (op2 (.mul i64) (.var x) (.imm 10#64)) fun (m, ()) =>
    .let_ (op2 (.add i64) (.var m) (.var y)) fun (r, ()) => .ret (.var r, ())⟩

meta def mul10DimacsDigit64Fn : Fn :=
  ⟨"mul10DimacsDigit64", [i64, i64], [i64, i64], fun _ _ (acc, b, ()) =>
    .let_ (op2 (.sub i64) (.var b) (.imm 48#64)) fun (d, ()) =>
    .let_ (op2 (.mul i64) (.var acc) (.imm 10#64)) fun (m, ()) =>
    .let_ (op2 (.add i64) (.var m) (.var d)) fun (r, ()) =>
    .ret (.var r, .var d, ())⟩

meta def mul10AddVar32ZextFn : Fn :=
  ⟨"mul10AddVar32Zext", [i32, i32], [i64], fun _ _ (x, y, ()) =>
    .let_ (op2 (.mul i32) (.var x) (.imm 10#32)) fun (m, ()) =>
    .let_ (op2 (.add i32) (.var m) (.var y)) fun (r, ()) =>
    .let_ (op1 (.zext 32 64) (.var r)) fun (z, ()) =>
    .ret (.var z, ())⟩

#guard armChk [byteSibStoreMultiFn, mul10AddVar64Fn, mul10DimacsDigit64Fn, mul10AddVar32ZextFn]
#guard countDirs isArmAddX16 (armCode [byteSibStoreMultiFn]) == 0
#guard countDirs isArmAddX16 (armCode [mul10AddVar64Fn]) == 0
#guard countDirs isArmAddX16 (armCode [mul10DimacsDigit64Fn]) == 0
#guard countDirs isArmAddX16 (armCode [mul10AddVar32ZextFn]) == 0

#assert_std3 LeanQbe.T.Arm64.arm_gprSpec

end LeanQbeTest.T.W2R1AddrSumP4Arm64Test
