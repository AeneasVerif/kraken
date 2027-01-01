module

import LeanQbe.T.Amd64.Targ
import LeanQbe.T.RegaLemmas0
import LeanQbe.T.RegaW62Lemmas2
import LeanQbe.T.RegaLemmas4
import LeanQbe.T.Spill
import LeanQbeTest.T.X64DirPreds
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Spill
meta import LeanQbeTest.T.X64DirPreds

/-!
# W2-R1 Compiler Tests: `R1-ADDRSUM0` Byte-Array SIB & `P4` Two-`lea` Multiply-Add Fusion

Targeted regression and edge-case tests verifying:
1. **`R1-ADDRSUM0` (`sh = 0` byte-array `[base + idx + disp]` SIB addressing):**
   - `*(base + idx + disp)` folds into a single x86-64 `disp(%base, %idx, 1)` SIB memory operand
     across loads, multi-offset stores, `(base + d0) + idx + d1` struct-array bases, and
     `zext 32 64` 32-bit zero-extended indices, with zero `lea`/`add` setup instructions.
   - Edge cases: `disp32` overflow (`2^33`) falls back cleanly; live `base + idx` values reuse
     the materialized register (`disp(%t)`); `addrCse = true` (Arm64 policy) preserves `base + idx`
     un-elided as a shared base register rather than expanding into `sh = 0` indexed offsets.
2. **`P4` (`x * {6, 10, 12} + y` / `x * {6, 10, 12} ± c` two-`lea` & 32-bit `x * {3, 5, 9} ± c`):**
   - 64-bit and 32-bit `x * 10 + y`, LRAT/Kissat `d = b - 48; acc * 10 + d`, `x * 10 ± imm`,
     `x * 6 + y`, and `x * 12 + y` lower to two `lea` instructions (`0` `add`/`sub`/`shl`/`imul`).
   - Edge cases: aliasing live/dying operands (`(x, x*10+y)`, `(x*10+y, y)`, `x*10+x`), 32-bit
     upper-32 zeroing (`zext 32 64` elision), and `disp32` overflow fallback.
3. End-to-end verified lowering (`x64Chk`) and standard-axiom audit (`<= std3`).
   (Full `armTarget` lowering and `0` `add x16` guards live in `W2R1AddrSumP4Arm64Test.lean`.)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.W2R1AddrSumP4Test

open Kraken.X64
open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.X64DirPreds

/-! ## Shared Test IR Functions -/

/-- `*(u8*)((base + idx) + 16)`: single `movzbl 16(%base, %idx, 1), %eax` on x86-64. -/
meta def byteSibLoadDispFn : Fn :=
  ⟨"byteSibLoadDisp", [i64, i64], [i8], fun _ _ (base, idx, ()) =>
    .let_ (op2 (.add i64) (.var base) (.var idx)) fun (t, ()) =>
    .let_ (op2 (.add i64) (.var t) (.imm 16#64)) fun (p, ()) =>
    .load i8 (.var p) fun v => .ret (.var v, ())⟩

/-- Multi-offset `u64` stores to `(base + idx) + {0, 8, 16}` (memset-loop style). -/
meta def byteSibStoreMultiFn : Fn :=
  ⟨"byteSibStoreMulti", [i64, i64, i64], [i64], fun _ _ (base, idx, val, ()) =>
    .let_ (op2 (.add i64) (.var base) (.var idx)) fun (t, ()) =>
    .let_ (op2 (.add i64) (.var t) (.imm 8#64)) fun (p1, ()) =>
    .let_ (op2 (.add i64) (.var t) (.imm 16#64)) fun (p2, ()) =>
    .store (t := i64) (.var val) (.var t) (
    .store (t := i64) (.var val) (.var p1) (
    .store (t := i64) (.var val) (.var p2) (
    .ret (.var val, ()))))⟩

/-- Struct-header byte array `((hdr + 80) + idx) + {0, 8}` (`lrat_check_bytes` pattern). -/
meta def byteSibStructBaseFn : Fn :=
  ⟨"byteSibStructBase", [i64, i64], [i64], fun _ _ (hdr, idx, ()) =>
    .let_ (op2 (.add i64) (.var hdr) (.imm 80#64)) fun (vb, ()) =>
    .let_ (op2 (.add i64) (.var vb) (.var idx)) fun (p0, ()) =>
    .let_ (op2 (.add i64) (.var p0) (.imm 8#64)) fun (p1, ()) =>
    .load i64 (.var p0) fun a =>
    .load i64 (.var p1) fun b =>
    .let_ (op2 (.xor i64) (.var a) (.var b)) fun (r, ()) =>
    .ret (.var r, ())⟩

/-- `zext 32 64` 32-bit index + `sh = 0` byte base + displacement `12(%base, %idx, 1)`. -/
meta def byteSibZextIdxFn : Fn :=
  ⟨"byteSibZextIdx", [i64, i32], [i8], fun _ _ (base, idx32, ()) =>
    .let_ (op1 (.zext 32 64) (.var idx32)) fun (z, ()) =>
    .let_ (op2 (.add i64) (.var base) (.var z)) fun (t, ()) =>
    .let_ (op2 (.add i64) (.var t) (.imm 12#64)) fun (p, ()) =>
    .load i8 (.var p) fun v => .ret (.var v, ())⟩

/-- Edge case: `disp32` overflow (`2^33`) must not elide into an invalid 32-bit SIB displacement. -/
meta def byteSibDispOverflowFn : Fn :=
  ⟨"byteSibDispOverflow", [i64, i64], [i8], fun _ _ (base, idx, ()) =>
    .let_ (op2 (.add i64) (.var base) (.var idx)) fun (t, ()) =>
    .let_ (op2 (.add i64) (.var t) (.imm (BitVec.ofNat 64 (2 ^ 33)))) fun (p, ()) =>
    .load i8 (.var p) fun v => .ret (.var v, ())⟩

/-- Edge case: `t = base + idx` returned alongside `*(t + 16)` reuses `t` (`16(%t)`). -/
meta def byteSibKeepLiveBaseFn : Fn :=
  ⟨"byteSibKeepLiveBase", [i64, i64], [i64, i8], fun _ _ (base, idx, ()) =>
    .let_ (op2 (.add i64) (.var base) (.var idx)) fun (t, ()) =>
    .let_ (op2 (.add i64) (.var t) (.imm 16#64)) fun (p, ()) =>
    .load i8 (.var p) fun v => .ret (.var t, .var v, ())⟩

/-- P4: 64-bit `x * 10 + y` → `leaq (%rx, %rx, 4), %rd; leaq (%ry, %rd, 2), %rd`. -/
meta def mul10AddVar64Fn : Fn :=
  ⟨"mul10AddVar64", [i64, i64], [i64], fun _ _ (x, y, ()) =>
    .let_ (op2 (.mul i64) (.var x) (.imm 10#64)) fun (m, ()) =>
    .let_ (op2 (.add i64) (.var m) (.var y)) fun (r, ()) => .ret (.var r, ())⟩

/-- P4 commutative: `y + 10 * x` → two `leaq`. -/
meta def commMul10AddVar64Fn : Fn :=
  ⟨"commMul10AddVar64", [i64, i64], [i64], fun _ _ (x, y, ()) =>
    .let_ (op2 (.mul i64) (.imm 10#64) (.var x)) fun (m, ()) =>
    .let_ (op2 (.add i64) (.var y) (.var m)) fun (r, ()) => .ret (.var r, ())⟩

/-- LRAT / Kissat decimal digit step: `d = b - 48` (with `b` kept live for `lb_is_ws(b)` fallback
and `d` kept live for `< 10` check), `acc' = acc * 10 + d` → three `leaq`, zero `addq`/`subq`. -/
meta def mul10DimacsDigit64Fn : Fn :=
  ⟨"mul10DimacsDigit64", [i64, i64], [i64, i64, i64], fun _ _ (acc, b, ()) =>
    .let_ (op2 (.sub i64) (.var b) (.imm 48#64)) fun (d, ()) =>
    .let_ (op2 (.mul i64) (.var acc) (.imm 10#64)) fun (m, ()) =>
    .let_ (op2 (.add i64) (.var m) (.var d)) fun (r, ()) =>
    .ret (.var r, .var d, .var b, ())⟩

/-- In-place `b - 48` (`b` dead) + `acc * 10 + d` → `subq $48` + two `leaq`, zero `addq`. -/
meta def mul10Sub48DeadBFn : Fn :=
  ⟨"mul10Sub48DeadB", [i64, i64], [i64], fun _ _ (b, acc, ()) =>
    .let_ (op2 (.sub i64) (.var b) (.imm 48#64)) fun (d, ()) =>
    .let_ (op2 (.mul i64) (.var acc) (.imm 10#64)) fun (m, ()) =>
    .let_ (op2 (.add i64) (.var m) (.var d)) fun (r, ()) =>
    .ret (.var r, ())⟩

/-- P4 immediate: `x * 10 + 7` and `x * 10 - 48` → two `leaq` (`disp8(%rd, %rd, 1)`). -/
meta def mul10AddImm64Fn : Fn :=
  ⟨"mul10AddImm64", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.mul i64) (.var x) (.imm 10#64)) fun (m, ()) =>
    .let_ (op2 (.add i64) (.var m) (.imm 7#64)) fun (r, ()) => .ret (.var r, ())⟩

meta def mul10SubImm64Fn : Fn :=
  ⟨"mul10SubImm64", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.mul i64) (.var x) (.imm 10#64)) fun (m, ()) =>
    .let_ (op2 (.sub i64) (.var m) (.imm 48#64)) fun (r, ()) => .ret (.var r, ())⟩

/-- P4 `x * 6 + y` and `x * 12 + y` → two `leaq` (`0` `addq`/`shlq`/`imul`). -/
meta def mul6AddVar64Fn : Fn :=
  ⟨"mul6AddVar64", [i64, i64], [i64], fun _ _ (x, y, ()) =>
    .let_ (op2 (.mul i64) (.var x) (.imm 6#64)) fun (m, ()) =>
    .let_ (op2 (.add i64) (.var m) (.var y)) fun (r, ()) => .ret (.var r, ())⟩

meta def mul12AddVar64Fn : Fn :=
  ⟨"mul12AddVar64", [i64, i64], [i64], fun _ _ (x, y, ()) =>
    .let_ (op2 (.mul i64) (.var x) (.imm 12#64)) fun (m, ()) =>
    .let_ (op2 (.add i64) (.var m) (.var y)) fun (r, ()) => .ret (.var r, ())⟩

/-- Aliasing edge cases: `(x, x * 10 + y)` (`x` live, `y` dies), `(x * 10 + y, y)` (`y` live),
and `x * 10 + x` (`11 * x`, `rx == ry`). -/
meta def mul10KeepXLiveFn : Fn :=
  ⟨"mul10KeepXLive", [i64, i64], [i64, i64], fun _ _ (x, y, ()) =>
    .let_ (op2 (.mul i64) (.var x) (.imm 10#64)) fun (m, ()) =>
    .let_ (op2 (.add i64) (.var m) (.var y)) fun (r, ()) =>
    .ret (.var x, .var r, ())⟩

meta def mul10KeepYLiveFn : Fn :=
  ⟨"mul10KeepYLive", [i64, i64], [i64, i64], fun _ _ (x, y, ()) =>
    .let_ (op2 (.mul i64) (.var x) (.imm 10#64)) fun (m, ()) =>
    .let_ (op2 (.add i64) (.var m) (.var y)) fun (r, ()) =>
    .ret (.var r, .var y, ())⟩

meta def mul10SameXYFn : Fn :=
  ⟨"mul10SameXY", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.mul i64) (.var x) (.imm 10#64)) fun (m, ()) =>
    .let_ (op2 (.add i64) (.var m) (.var x)) fun (r, ()) =>
    .ret (.var r, ())⟩

/-- 32-bit `x * 10 + y` followed by `zext 32 64` (verifies `leal` + upper-32 zeroing). -/
meta def mul10AddVar32ZextFn : Fn :=
  ⟨"mul10AddVar32Zext", [i32, i32], [i64], fun _ _ (x, y, ()) =>
    .let_ (op2 (.mul i32) (.var x) (.imm 10#32)) fun (m, ()) =>
    .let_ (op2 (.add i32) (.var m) (.var y)) fun (r, ()) =>
    .let_ (op1 (.zext 32 64) (.var r)) fun (z, ()) =>
    .ret (.var z, ())⟩

/-- 32-bit `x * 10 - 48` and 32-bit single-`lea` `x * 3 + 1`, `x * 5 - 3`. -/
meta def mul10SubImm32Fn : Fn :=
  ⟨"mul10SubImm32", [i32], [i32], fun _ _ (x, ()) =>
    .let_ (op2 (.mul i32) (.var x) (.imm 10#32)) fun (m, ()) =>
    .let_ (op2 (.sub i32) (.var m) (.imm 48#32)) fun (r, ()) => .ret (.var r, ())⟩

meta def mul3Add1_32Fn : Fn :=
  ⟨"mul3Add1_32", [i32], [i32], fun _ _ (x, ()) =>
    .let_ (op2 (.mul i32) (.var x) (.imm 3#32)) fun (m, ()) =>
    .let_ (op2 (.add i32) (.var m) (.imm 1#32)) fun (r, ()) => .ret (.var r, ())⟩

meta def mul5Sub3_32Fn : Fn :=
  ⟨"mul5Sub3_32", [i32], [i32], fun _ _ (x, ()) =>
    .let_ (op2 (.mul i32) (.var x) (.imm 5#32)) fun (m, ()) =>
    .let_ (op2 (.sub i32) (.var m) (.imm 3#32)) fun (r, ()) => .ret (.var r, ())⟩

/-- Edge case: `x * 10 + 2^33` (`disp32` overflow) falls back cleanly. -/
meta def mul10BigImm64Fn : Fn :=
  ⟨"mul10BigImm64", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.mul i64) (.var x) (.imm 10#64)) fun (m, ()) =>
    .let_ (op2 (.add i64) (.var m) (.imm (BitVec.ofNat 64 (2 ^ 33)))) fun (r, ()) =>
    .ret (.var r, ())⟩

/-- Edge case: 8-store unrolled loop (`addrByteUses >= 5`) keeps `t = base + idx` in one `lea`
base register rather than emitting 8 SIB stores. -/
meta def byteSibUnrolled8Fn : Fn :=
  ⟨"byteSibUnrolled8", [i64, i64, i64], [i64], fun _ _ (base, idx, val, ()) =>
    .let_ (op2 (.add i64) (.var base) (.var idx)) fun (t, ()) =>
    .let_ (op2 (.add i64) (.var t) (.imm 8#64)) fun (p1, ()) =>
    .let_ (op2 (.add i64) (.var t) (.imm 16#64)) fun (p2, ()) =>
    .let_ (op2 (.add i64) (.var t) (.imm 24#64)) fun (p3, ()) =>
    .let_ (op2 (.add i64) (.var t) (.imm 32#64)) fun (p4, ()) =>
    .let_ (op2 (.add i64) (.var t) (.imm 40#64)) fun (p5, ()) =>
    .let_ (op2 (.add i64) (.var t) (.imm 48#64)) fun (p6, ()) =>
    .let_ (op2 (.add i64) (.var t) (.imm 56#64)) fun (p7, ()) =>
    .store (t := i64) (.var val) (.var t) (
    .store (t := i64) (.var val) (.var p1) (
    .store (t := i64) (.var val) (.var p2) (
    .store (t := i64) (.var val) (.var p3) (
    .store (t := i64) (.var val) (.var p4) (
    .store (t := i64) (.var val) (.var p5) (
    .store (t := i64) (.var val) (.var p6) (
    .store (t := i64) (.var val) (.var p7) (
    .ret (.var val, ())))))))))⟩

/-- Edge case: when `m = x * 10` stays live, `m + y` reuses `m`'s GPR instead of recomputing. -/
meta def mul10LiveMVarFn : Fn :=
  ⟨"mul10LiveMVar", [i64, i64], [i64, i64], fun _ _ (x, y, ()) =>
    .let_ (op2 (.mul i64) (.var x) (.imm 10#64)) fun (m, ()) =>
    .let_ (op2 (.add i64) (.var m) (.var y)) fun (r, ()) =>
    .ret (.var m, .var r, ())⟩

meta def allTestFns : List Fn :=
  [byteSibLoadDispFn, byteSibStoreMultiFn, byteSibStructBaseFn, byteSibZextIdxFn,
   byteSibDispOverflowFn, byteSibKeepLiveBaseFn, byteSibUnrolled8Fn, mul10AddVar64Fn,
   commMul10AddVar64Fn, mul10DimacsDigit64Fn, mul10Sub48DeadBFn, mul10AddImm64Fn,
   mul10SubImm64Fn, mul6AddVar64Fn, mul12AddVar64Fn, mul10KeepXLiveFn, mul10KeepYLiveFn,
   mul10SameXYFn, mul10LiveMVarFn, mul10AddVar32ZextFn, mul10SubImm32Fn, mul3Add1_32Fn,
   mul5Sub3_32Fn, mul10BigImm64Fn]

/-! ## 1. x86-64 Verification & Directive Shape Guards -/

meta def isAddOrSubDir : Directive → Bool
  | .instr (.regular _ _ (.add _ _)) => true
  | .instr (.regular _ _ (.sub _ _)) => true
  | _ => false

meta def isImulDir : Directive → Bool
  | .instr (.regular _ _ (.imul _ _ _)) => true
  | .instr (.regular _ _ (.imul1 _)) => true
  | _ => false

meta def isMovlRegDir : Directive → Bool
  | .instr (.regular _ .W32 (.mov (.reg (.low _ .W32)) (.regOrMem (.reg (.low _ .W32))))) => true
  | _ => false

meta def isAddDir : Directive → Bool
  | .instr (.regular _ _ (.add _ _)) => true
  | _ => false

meta def isSibS1DispMem : Directive → Bool
  | .instr (.regular _ _ (.mov (.mem { base := some (.reg _), idx := some ⟨_, .W8⟩, .. }) _)) =>
    true
  | .instr (.regular _ _
      (.mov _ (.regOrMem (.mem { base := some (.reg _), idx := some ⟨_, .W8⟩, .. })))) =>
    true
  | .instr (.regular _ _
      (.movzx _ (.mem { base := some (.reg _), idx := some ⟨_, .W8⟩, .. }))) =>
    true
  | .instr (.regular _ _
      (.xor _ (.regOrMem (.mem { base := some (.reg _), idx := some ⟨_, .W8⟩, .. })))) =>
    true
  | _ => false

#guard x64Chk allTestFns

-- R1-ADDRSUM0 x86-64 checks: single SIB `disp(%base, %idx, 1)` with zero `lea` / `add` / `sub`.
#guard countDirs isSibS1DispMem (x64Code [byteSibLoadDispFn]) == 1 &&
  countDirs isLeaAny (x64Code [byteSibLoadDispFn]) == 0 &&
  countDirs isAddOrSubDir (x64Code [byteSibLoadDispFn]) == 0

#guard countDirs isSibS1DispMem (x64Code [byteSibStoreMultiFn]) == 3 &&
  countDirs isLeaAny (x64Code [byteSibStoreMultiFn]) == 0 &&
  countDirs isAddOrSubDir (x64Code [byteSibStoreMultiFn]) == 0

#guard countDirs isSibS1DispMem (x64Code [byteSibStructBaseFn]) == 2 &&
  countDirs isLeaAny (x64Code [byteSibStructBaseFn]) == 0 &&
  countDirs isAddOrSubDir (x64Code [byteSibStructBaseFn]) == 0

#guard countDirs isSibS1DispMem (x64Code [byteSibZextIdxFn]) == 1 &&
  countDirs isLeaAny (x64Code [byteSibZextIdxFn]) == 0 &&
  countDirs isMovlRegDir (x64Code [byteSibZextIdxFn]) == 0

-- When `t = base + idx` is returned live or serves 8 unrolled stores, `disp(%t)` avoids SIB bloat.
#guard countDirs isSibS1DispMem (x64Code [byteSibKeepLiveBaseFn]) == 0
#guard countDirs isSibS1DispMem (x64Code [byteSibUnrolled8Fn]) == 0 &&
  countDirs isLeaAny (x64Code [byteSibUnrolled8Fn]) +
    countDirs isAddOrSubDir (x64Code [byteSibUnrolled8Fn]) == 1

-- Under `addrCse = true` (Arm64 policy), `ip 0` (`t = base + idx`) stays un-elided.
meta def x64AddrCseIsa : Isa :=
  { x64Target.toIsa with gpr := { x64Target.toIsa.gpr with addrCse := true } }

#guard (Fn.computeHints x64Target.toIsa x64LegalTarget byteSibLoadDispFn).elide.getD 0 false == true
#guard (Fn.computeHints x64AddrCseIsa x64LegalTarget byteSibLoadDispFn).elide.getD 0 false == false

-- P4 x86-64 checks: two `lea`s with zero `add`/`sub`/`shl`/`imul`.
#guard countDirs isLea64 (x64Code [mul10AddVar64Fn]) == 2 &&
  countDirs isAddOrSubDir (x64Code [mul10AddVar64Fn]) == 0 &&
  countDirs isImulDir (x64Code [mul10AddVar64Fn]) == 0

#guard countDirs isLea64 (x64Code [commMul10AddVar64Fn]) == 2 &&
  countDirs isAddOrSubDir (x64Code [commMul10AddVar64Fn]) == 0

#guard countDirs isLea64 (x64Code [mul10DimacsDigit64Fn]) == 3 &&
  countDirs isAddOrSubDir (x64Code [mul10DimacsDigit64Fn]) == 0 &&
  countDirs isImulDir (x64Code [mul10DimacsDigit64Fn]) == 0

#guard countDirs isLea64 (x64Code [mul10Sub48DeadBFn]) == 2 &&
  countDirs isAddDir (x64Code [mul10Sub48DeadBFn]) == 0 &&
  countDirs isImulDir (x64Code [mul10Sub48DeadBFn]) == 0

#guard countDirs isLea64 (x64Code [mul10AddImm64Fn]) == 2 &&
  countDirs isAddOrSubDir (x64Code [mul10AddImm64Fn]) == 0

#guard countDirs isLea64 (x64Code [mul10SubImm64Fn]) == 2 &&
  countDirs isAddOrSubDir (x64Code [mul10SubImm64Fn]) == 0

#guard countDirs isLea64 (x64Code [mul6AddVar64Fn]) == 2 &&
  countDirs isAddOrSubDir (x64Code [mul6AddVar64Fn]) == 0

#guard countDirs isLea64 (x64Code [mul12AddVar64Fn]) == 2 &&
  countDirs isAddOrSubDir (x64Code [mul12AddVar64Fn]) == 0 &&
  countDirs isShlDir (x64Code [mul12AddVar64Fn]) == 0

-- Aliasing register edge cases all fuse into two `leaq`s with zero `addq`.
#guard countDirs isLea64 (x64Code [mul10KeepXLiveFn]) == 2 &&
  countDirs isAddOrSubDir (x64Code [mul10KeepXLiveFn]) == 0

#guard countDirs isLea64 (x64Code [mul10KeepYLiveFn]) == 2 &&
  countDirs isAddOrSubDir (x64Code [mul10KeepYLiveFn]) == 0

#guard countDirs isLea64 (x64Code [mul10SameXYFn]) == 2 &&
  countDirs isAddOrSubDir (x64Code [mul10SameXYFn]) == 0

-- When `m = x * 10` is live, `m + y` uses `m` (`1` `leaq` for `x*5` + `addq`, not 3 `leaq`).
#guard countDirs isLea64 (x64Code [mul10LiveMVarFn]) <= 2

-- 32-bit `leal` fusion + upper-32 zeroing (`0` `movl` on `zext 32 64`).
#guard countDirs isLea32 (x64Code [mul10AddVar32ZextFn]) == 2 &&
  countDirs isAddOrSubDir (x64Code [mul10AddVar32ZextFn]) == 0 &&
  countDirs isMovlRegDir (x64Code [mul10AddVar32ZextFn]) == 0

#guard countDirs isLea32 (x64Code [mul10SubImm32Fn]) == 2 &&
  countDirs isAddOrSubDir (x64Code [mul10SubImm32Fn]) == 0

#guard countDirs isLea32 (x64Code [mul3Add1_32Fn]) == 1 &&
  countDirs isAddOrSubDir (x64Code [mul3Add1_32Fn]) == 0

#guard countDirs isLea32 (x64Code [mul5Sub3_32Fn]) == 1 &&
  countDirs isAddOrSubDir (x64Code [mul5Sub3_32Fn]) == 0

/-! ## 2. Standard-Axiom Audit (`<= std3`) -/

#assert_std3 LeanQbe.T.Rega.wp_recordDef
#assert_std3 LeanQbe.T.Rega.addrDefOf_ok
#assert_std3 LeanQbe.T.Rega.tryMulAdd_ok
#assert_std3 LeanQbe.T.Rega.lowerFn_correct
#assert_std3 LeanQbe.T.Amd64.x64_gprSpec

end LeanQbeTest.T.W2R1AddrSumP4Test
