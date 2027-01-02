module

import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Amd64.IselLemmas5
import LeanQbe.T.Amd64.IselZeroLemmas
import LeanQbe.T.RegaLemmasZero
import LeanQbe.T.RegaLemmas4
import LeanQbe.T.Spill
import LeanQbe.T.MainFlatLemmas
import LeanQbe.T.MainHints
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.Common.AxiomAudit
import LeanQbeTest.T.X64DirPreds
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Spill
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.MainHints
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbeTest.T.X64DirPreds

/-!
# x64 `xorl %rd, %rd` Zero-Idiom & Flag-Liveness Gate Tests (`X64ZeroIdiomTest`)

Regression tests covering Wave-4 Shard 2 (`C-P1.2`) on production `x64Target` / `x64Gpr`:
1. Production `x64Gpr.moviDeadFlags?` and `Rega.execMovi` rules emit `xorl %ed, %ed` (`maskAll`)
   when flags are dead or `deadHint = true`, and `moviI` (`maskNone`) when flags are live or
   `c ≠ 0`.
2. Emits 2-byte `xorl %ed, %ed` (and zero `mov $0`) for zero materializations (`copy i32 0`,
   `copy i64 0`, `copy bool false`, `ofBool 64 false`, and after flag-setting `mul 32` via
   `Hints.deadFlags`) when status flags are dead.
3. Preserves flag-safe `mov $0` when a live `.flag` variable spans across zero materialization
   (e.g. between `cmp` and `select`/`jnz`), with `0` spurious `test` instructions.
4. Untrusted `Hints.deadFlags` fails closed when poisoned (`true` while a `.flag` is live).
5. `MainFlat` (`compileFlatFn`) parity on all zero-idiom cases, AArch64/Vll isolation checks, and
   `<= std3` axiom audit.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.X64ZeroIdiomTest

open Kraken.X64
open LeanQbe.T LeanQbe.T.Amd64
open LeanQbeTest.T.Common.AxiomAudit LeanQbeTest.T.X64DirPreds

/-! ## 1. Production `x64Gpr.moviDeadFlags?` & `Rega.execMovi` Rules -/

theorem x64Gpr_moviDeadFlags_eq : x64Gpr.moviDeadFlags? = some x64MoviDeadFlags := rfl

private def emptySymSt : Rega.SymState x64Isa :=
  { regs := [], slots := .empty, defs := .empty, vecWidths := .empty }

private def liveFlagSymSt : Rega.SymState x64Isa :=
  { emptySymSt with flags := some (.cmp 64 (.var 0) (.var 1) false) }

example :
    x64MoviDeadFlags .rax 0#64 =
      ([.instr (x64InsI .W32 (.xor (.reg (d .rax)) (.reg (d .rax))))], maskAll) := rfl

example :
    x64MoviDeadFlags .rax 5#64 = ([.instr (moviI .rax 5#64)], maskNone) := rfl

example :
    Rega.execMovi x64Isa emptySymSt false .rax 0#64 =
      ([.instr (x64InsI .W32 (.xor (.reg (d .rax)) (.reg (d .rax))))], maskAll) := rfl

example :
    Rega.execMovi x64Isa liveFlagSymSt false .rax 0#64 = ([moviD .rax 0#64], maskNone) := rfl

example :
    Rega.execMovi x64Isa liveFlagSymSt true .rax 0#64 =
      ([.instr (x64InsI .W32 (.xor (.reg (d .rax)) (.reg (d .rax))))], maskAll) := rfl

/-! ## 2. Dead Flags Emit `xorl %ed, %ed` (`0` `mov $0`) -/

meta def retZero32Fn : Fn :=
  ⟨"retZero32", [i64], [i32], fun _ _ (_, ()) =>
    .let_ (op1 (.copy i32) (.imm 0#32)) fun (z, ()) => .ret (.var z, ())⟩

meta def retZero64Fn : Fn :=
  ⟨"retZero64", [i64], [i64], fun _ _ (_, ()) =>
    .let_ (op1 (.copy i64) (.imm 0#64)) fun (z, ()) => .ret (.var z, ())⟩

meta def retZeroOfBoolFn : Fn :=
  ⟨"retZeroOfBool", [i64], [i64], fun _ _ (_, ()) =>
    .let_ (op1 (.ofBool 64) (.imm false)) fun (z, ()) => .ret (.var z, ())⟩

/-- Zero constant after flag-clobbering `mul 32`, emitted via 2-byte `xorl %ed, %ed`. -/
meta def mulThenZeroFn : Fn :=
  ⟨"mulThenZero", [i32, i32], [i32, i64], fun _ _ (a, b, ()) =>
    .let_ (op2 (.mul i32) (.var a) (.var b)) fun (s, ()) =>
    .let_ (op1 (.copy i64) (.imm 0#64)) fun (z, ()) =>
    .ret (.var s, .var z, ())⟩

#guard x64Chk [retZero32Fn] && x64Chk [retZero64Fn] &&
  x64Chk [retZeroOfBoolFn] && x64Chk [mulThenZeroFn]
#guard countDirs isXorZeroDir (x64Code [retZero32Fn]) >= 1
#guard countDirs isMoviZeroDir (x64Code [retZero32Fn]) == 0
#guard countDirs isXorZeroDir (x64Code [retZero64Fn]) >= 1
#guard countDirs isMoviZeroDir (x64Code [retZero64Fn]) == 0
#guard countDirs isXorZeroDir (x64Code [retZeroOfBoolFn]) >= 1
#guard countDirs isMoviZeroDir (x64Code [retZeroOfBoolFn]) == 0
#guard countDirs isXorZeroDir (x64Code [mulThenZeroFn]) >= 1
#guard countDirs isMoviZeroDir (x64Code [mulThenZeroFn]) == 0

/-! ## 4. Live `FlagFact` / `.flag` Preserves `mov $0` (Zero Spurious Clobbering) -/

/-- `z = 0` between `c = (x <u y)` and `select`/`jnz`: `deadFlags = false` preserves `c` in
hardware flags without clobbering (`xorZero = 0`, `moviZero >= 1`, `test = 0`). -/
meta def liveFlagCmpZeroJnzFn : Fn :=
  ⟨"liveFlagCmpZeroJnz", [i64, i64, i64], [i64], fun _ _ (x, y, a, ()) =>
    .let_ (op2 (.cmp .ult i64) (.var x) (.var y)) fun (c, ()) =>
    .let_ (op1 (.copy i64) (.imm 0#64)) fun (z, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var a) (.var z)) fun (s, ()) =>
    .jnz (.var c) (.ret (.var s, ())) (.ret (.var z, ()))⟩

/-- Zero constant between `c = (x == y)` and `ofBool`:
- without `earlyOpt` copy-prop (`Rega.lowerFn` directly), `copy 0` stays before `ofBool` and
  preserves live status flags (`xorZero = 0`, `moviZero >= 1`);
- through full `Fn.mid` (`codeOf`), `earlyOpt` copy-propagates `0#64` into `.ret` after `ofBool`,
  where `c` is dead so `Hints.deadFlags` emits 2-byte `xorl` (`xorZero = 1`, `moviZero = 0`). -/
meta def liveFlagCmpOfBoolZeroFn : Fn :=
  ⟨"liveFlagCmpOfBoolZero", [i64, i64], [i64, i64], fun _ _ (x, y, ()) =>
    .let_ (op2 (.cmp .eq i64) (.var x) (.var y)) fun (c, ()) =>
    .let_ (op1 (.copy i64) (.imm 0#64)) fun (z, ()) =>
    .let_ (op1 (.ofBool 64) (.var c)) fun (b, ()) =>
    .ret (.var b, .var z, ())⟩

#guard x64Chk [liveFlagCmpZeroJnzFn] && x64Chk [liveFlagCmpOfBoolZeroFn]
#guard countDirs isXorZeroDir (x64Code [liveFlagCmpZeroJnzFn]) == 0
#guard countDirs isMoviZeroDir (x64Code [liveFlagCmpZeroJnzFn]) >= 1
#guard countDirs isTestDir (x64Code [liveFlagCmpZeroJnzFn]) == 0
#guard countDirs isXorZeroDir (x64Code [liveFlagCmpOfBoolZeroFn]) == 1
#guard countDirs isMoviZeroDir (x64Code [liveFlagCmpOfBoolZeroFn]) == 0
#guard
  let h := Spill.hints x64Isa liveFlagCmpOfBoolZeroFn
  match Rega.lowerFn x64Isa h liveFlagCmpOfBoolZeroFn.ext liveFlagCmpOfBoolZeroFn with
  | .ok ds => countDirs isXorZeroDir ds == 0 && countDirs isMoviZeroDir ds >= 1
  | .error _ => false

/-! ## 5. Untrusted `Hints.deadFlags` Fails Closed & `MainFlat` Parity Check -/

meta def badHintCheck : Bool :=
  let h := Fn.computeHints x64Isa x64LegalTarget liveFlagCmpZeroJnzFn
  let hBad := { h with deadFlags := h.deadFlags.insert 1 true }
  match Rega.lowerFn x64Isa hBad {} liveFlagCmpZeroJnzFn with
  | .error _ => true
  | .ok _ => false

#guard badHintCheck

#guard x64FlatParityCheck retZero32Fn && x64FlatParityCheck retZero64Fn &&
  x64FlatParityCheck retZeroOfBoolFn && x64FlatParityCheck mulThenZeroFn &&
  x64FlatParityCheck liveFlagCmpZeroJnzFn && x64FlatParityCheck liveFlagCmpOfBoolZeroFn

/-! ## 6. Axiom Audit (`std3`) & Isolation Checks -/

theorem x64ZeroIdiom_gprSpec_check : GprTarget x64Mach x64Gpr x64Scratch :=
  x64_gprSpec

theorem x64ZeroIdiom_labelClean_check : Rega.LabelClean x64Target.toIsa :=
  x64LabelClean

theorem x64ZeroIdiom_moviDeadFlags_spec_check {h : Host} {k : Nat} {rd : Reg64}
    {c0 : BitVec 64} {s : MachineData} {post : MachineState → Prop} :
    x64Mach.FallsTo x64Gpr.condReads h k (x64MoviDeadFlags rd c0).1 (rd :: x64Scratch) []
      (x64MoviDeadFlags rd c0).2 s
      (fun s' => s'.regs.get64 rd = c0 ∧ s'.dmem = s.dmem) post :=
  x64Gpr_moviDeadFlags_spec

theorem x64ZeroIdiom_flat_eq_check (h : x64Target.toIsa.Hints) (f : TFlatFn)
    (hwf : f.wfCheck = true) :
    compileFlatFn x64Target.toIsa x64LegalTarget h f =
      compileFn x64Target.toIsa x64LegalTarget h f.toFn :=
  compileFlatFn_eq_compileFn x64Target.toIsa x64LegalTarget h f hwf

#assert_std3 LeanQbe.T.Amd64.x64Gpr_moviDeadFlags_spec
#assert_std3 LeanQbe.T.Amd64.x64Gpr_moviDeadFlags_noLab
#assert_std3 LeanQbe.T.Amd64.x64_gprSpec
#assert_std3 LeanQbe.T.Amd64.x64LabelClean
#assert_std3 LeanQbe.T.Rega.tryMoviZero_ok
#assert_std3 LeanQbe.T.Rega.tryMoviZero_clean
#assert_std3 LeanQbe.T.Rega.execMove_ok
#assert_std3 LeanQbe.T.Rega.lowerFn_correct
#assert_std3 LeanQbe.T.compileFlatFn_eq_compileFn
#assert_std3 x64ZeroIdiom_gprSpec_check
#assert_std3 x64ZeroIdiom_labelClean_check
#assert_std3 x64ZeroIdiom_moviDeadFlags_spec_check
#assert_std3 x64ZeroIdiom_flat_eq_check

#eval checkEnvNoArmOrVll "X64ZeroIdiomTest"

end LeanQbeTest.T.X64ZeroIdiomTest
