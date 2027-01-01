module

import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Amd64.IselLemmas1
import LeanQbe.T.Amd64.IselLemmas5
import LeanQbe.T.RegaLemmas2
import LeanQbe.T.RegaLemmas4
import LeanQbe.T.Spill
import LeanQbeTest.T.X64DirPreds
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Spill
meta import LeanQbeTest.T.X64DirPreds

/-!
# `canonAbi` Elision, Canonical Zero-Extension Tracking, and `load + sext` Fusion

Regression tests on `x64Target` (a `Kraken.X64` instance; every check compiles through the
verified `Rega.lowerFn` via `checkCompile`) for:

1. `canonAbi` elision (`Rega.abiSkips`): a `ret true` materialized as `movl $1, %eax` needs no
   `movzbl %al, %eax`; an `i32` loaded by `movl (%rdi), %e..` and passed to / returned from a call
   needs no `movl %eX, %eX`.
2. Canonical (`AbiGprHolds`) `.gprZ` tracking of every x64 scalar load (`GprIsa.zeroExtLoad`):
   `zext 8 64 (load i8 p)` emits no register `movzx`.
3. `load (.bits m) + sext m n` fusion (`Rega.loadSextNext` + `Rega.tryLoadSext` +
   `GprIsa.loadSext`): one `movs{b,w,l}q (%rdi), %r..` and no register `movsx`.
4. Axiom audit (`#print axioms`) confirming only `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.CanonAbiZextTest

open Kraken.X64
open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.X64DirPreds

/-! ## Helpers -/

/-- Register-source `movzx` (`movzbl %al, %eax`, the `canonAbi bool/i8` idiom). -/
meta def isMovzxReg : Directive → Bool
  | .instr (.regular _ _ (.movzx _ (.reg _))) => true
  | _ => false

/-- Register-source `movsx`. -/
meta def isMovsxReg : Directive → Bool
  | .instr (.regular _ _ (.movsx _ (.reg _))) => true
  | _ => false

/-- Memory-source `movsx` (`movs{b,w,l}q (addr), %r..`). -/
meta def isMovsxMem : Directive → Bool
  | .instr (.regular _ _ (.movsx _ (.mem _))) => true
  | _ => false

#guard isSelfMov32 (ins32 (.mov (.reg (d .rcx)) (.regOrMem (.reg (d .rcx)))))
#guard !isSelfMov32 (ins32 (.mov (.reg (d .rcx)) (.regOrMem (.reg (d .rdx)))))
#guard isMovzxReg (ins32 (.movzx (.reg (d .rax)) (.reg (b8 .rax))))
#guard isMovsxReg (ins (.movsx (.reg (q .rax)) (.reg (b8 .rax))))
meta def movsxMem8 : Directive :=
  ins (.movsx (.reg (q .rax)) (.mem { base := none, idx := none } : RegOrMem .W8))

#guard !isMovsxReg movsxMem8 && isMovsxMem movsxMem8

/-! ## 1. `canonAbi` elision -/

/-- `ret true`: `movl $1, %eax` is already the canonical ABI `bool`. -/
meta def retTrueFn : Fn :=
  ⟨"retTrue", [i64], [.bool], fun _ _ (_, ()) => .ret (.imm true, ())⟩

/-- `ret (x : i8)` of a narrow `i8` immediate (`movl $200, %eax`, no `movzbl`). -/
meta def retImm8Fn : Fn :=
  ⟨"retImm8", [i64], [i8], fun _ _ (_, ()) => .ret (.imm 200, ())⟩

/-- Identity on `i32`: the incoming ABI argument is already canonical (`.gprZ` binding). -/
meta def g32Fn : Fn :=
  ⟨"g32", [i32], [i32], fun _ _ (x, ()) => .ret (.var x, ())⟩

/-- `g32 (load i32 p)`: the loaded argument and the returned call result are canonical. -/
meta def callLoadFn : Fn :=
  ⟨"callLoad", [i64], [i32], fun _ _ (p, ()) =>
    .load i32 (.var p) fun x =>
    .call "g32" (as := [i32]) (bs := [i32]) (.var x, ()) fun (r, ()) => .ret (.var r, ())⟩

#guard x64Chk [retTrueFn] && x64Chk [retImm8Fn] && x64Chk [g32Fn, callLoadFn]
#guard countDirs isMovzxReg (x64Code [retTrueFn]) == 0
#guard countDirs isMovzxReg (x64Code [retImm8Fn]) == 0
#guard countDirs isSelfMov32 (x64Code [g32Fn, callLoadFn]) == 0

/-! ## 2. Canonical narrow loads: `zext 8 64 (load i8 p)` -/

meta def zextLoadFn : Fn :=
  ⟨"zextLoad", [i64], [i64], fun _ _ (p, ()) =>
    .load i8 (.var p) fun x =>
    .let_ (op1 (.zext 8 64) (.var x)) fun (y, ()) => .ret (.var y, ())⟩

/-- `i16` load returned as `i16`: no `movzwl %ax, %eax` before `ret`. -/
meta def retLoad16Fn : Fn :=
  ⟨"retLoad16", [i64], [i16], fun _ _ (p, ()) =>
    .load i16 (.var p) fun x => .ret (.var x, ())⟩

#guard x64Chk [zextLoadFn] && x64Chk [retLoad16Fn]
#guard countDirs isMovzxReg (x64Code [zextLoadFn]) == 0
#guard countDirs isMovzxReg (x64Code [retLoad16Fn]) == 0

/-! ## 3. `load + sext` fusion -/

meta def sextLoadFn (m : Nat) : Fn :=
  ⟨"sextLoad", [i64], [i64], fun _ _ (p, ()) =>
    .load (.bits m) (.var p) fun x =>
    .let_ (op1 (.sext m 64) (.var x)) fun (y, ()) => .ret (.var y, ())⟩

#guard [8, 16, 32].all fun m => x64Chk [sextLoadFn m]
#guard [8, 16, 32].all fun m => countDirs isMovsxMem (x64Code [sextLoadFn m]) == 1
#guard [8, 16, 32].all fun m => countDirs isMovsxReg (x64Code [sextLoadFn m]) == 0

/-! ## 4. Axiom audit -/

#assert_std3 LeanQbe.T.Rega.lowerFn_correct
#assert_std3 LeanQbe.T.Rega.abiHeld_ok
#assert_std3 LeanQbe.T.Rega.skipOk_of_abiSkips
#assert_std3 LeanQbe.T.Amd64.x64Gpr_load_zext
#assert_std3 LeanQbe.T.Amd64.x64Gpr_loadSext_spec
#assert_std3 LeanQbe.T.Amd64.x64GprSpec
#assert_std3 LeanQbe.T.Amd64.x64LabelClean

end LeanQbeTest.T.CanonAbiZextTest
