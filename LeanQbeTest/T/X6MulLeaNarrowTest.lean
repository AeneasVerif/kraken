module

import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Amd64.IselLemmas1
import LeanQbe.T.Amd64.IselLemmas5
import LeanQbe.T.RegaLemmas0
import LeanQbe.T.RegaLemmas4
import LeanQbe.T.Spill
import LeanQbeTest.T.X64DirPreds
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Spill
meta import LeanQbeTest.T.X64DirPreds

/-!
# Tier-1 Compiler PR X6-P2 + X6-P3: `mul` by `{3,5,9} ± c` & Narrow 8/16-bit `add`/`sub` → `lea`

Regression tests on `x64Target` verifying:
1. **P2**: `x * {3, 5, 9} ± c` (and commutative `{3, 5, 9} * x ± c`) at 64 bits lower to a single
   3-component `leaq disp(%r, %r, scale), %rd` with zero `addq`/`subq`/`imul`.
2. **P3**: 8-bit and 16-bit `add`/`sub $imm` into a distinct destination register lower to a single
   flag-free 32-bit `leal disp(%r), %rd32` (no `mov` + `subb`/`addb`/`subw`/`addw`).
3. End-to-end verified lowering (`x64Chk`) and standard-axiom audit (`<= std3`).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.X6MulLeaNarrowTest

open Kraken.X64
open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.X64DirPreds

meta def isLeaSameIdx64 (sc : AddrScale) (disp : Int64) : Directive → Bool
  | .instr (.regular _ .W64
      (.lea _ { base := some (.reg rb), idx := some ⟨ri, sw⟩, disp := .int64 d })) =>
    rb == ri && sw == scaleWidth sc && d == disp
  | _ => false

meta def isLeaDisp32 (disp : Int64) : Directive → Bool
  | .instr (.regular _ .W32 (.lea _ { base := some (.reg _), idx := none, disp := .int64 d })) =>
    d == disp
  | _ => false

meta def isAddOrSubDir : Directive → Bool
  | .instr (.regular _ _ (.add _ _)) => true
  | .instr (.regular _ _ (.sub _ _)) => true
  | _ => false

meta def isImulDir : Directive → Bool
  | .instr (.regular _ _ (.imul _ _ _)) => true
  | .instr (.regular _ _ (.imul1 _)) => true
  | _ => false

/-! ## 1. P2: `x * {3, 5, 9} ± c` → single `leaq disp(%r, %r, scale)` -/

/-- `3*x + 1` (Collatz step): single `lea 1(%r, %r, 2)`. -/
meta def mul3Add1Fn : Fn :=
  ⟨"mul3Add1", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.mul i64) (.var x) (.imm 3#64)) fun (t, ()) =>
    .let_ (op2 (.add i64) (.var t) (.imm 1#64)) fun (r, ()) => .ret (.var r, ())⟩

/-- `3*x - 1`: single `lea -1(%r, %r, 2)`. -/
meta def mul3Sub1Fn : Fn :=
  ⟨"mul3Sub1", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.mul i64) (.var x) (.imm 3#64)) fun (t, ()) =>
    .let_ (op2 (.sub i64) (.var t) (.imm 1#64)) fun (r, ()) => .ret (.var r, ())⟩

/-- `5*x + 7`: single `lea 7(%r, %r, 4)`. -/
meta def mul5Add7Fn : Fn :=
  ⟨"mul5Add7", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.mul i64) (.var x) (.imm 5#64)) fun (t, ()) =>
    .let_ (op2 (.add i64) (.var t) (.imm 7#64)) fun (r, ()) => .ret (.var r, ())⟩

/-- `5*x - 3`: single `lea -3(%r, %r, 4)`. -/
meta def mul5Sub3Fn : Fn :=
  ⟨"mul5Sub3", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.mul i64) (.var x) (.imm 5#64)) fun (t, ()) =>
    .let_ (op2 (.sub i64) (.var t) (.imm 3#64)) fun (r, ()) => .ret (.var r, ())⟩

/-- `9*x + 16`: single `lea 16(%r, %r, 8)`. -/
meta def mul9Add16Fn : Fn :=
  ⟨"mul9Add16", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.mul i64) (.var x) (.imm 9#64)) fun (t, ()) =>
    .let_ (op2 (.add i64) (.var t) (.imm 16#64)) fun (r, ()) => .ret (.var r, ())⟩

/-- `9*x - 5`: single `lea -5(%r, %r, 8)`. -/
meta def mul9Sub5Fn : Fn :=
  ⟨"mul9Sub5", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.mul i64) (.var x) (.imm 9#64)) fun (t, ()) =>
    .let_ (op2 (.sub i64) (.var t) (.imm 5#64)) fun (r, ()) => .ret (.var r, ())⟩

/-- Commutative `3 * x + 1`, `5 * x - 2`, `9 * x + 4`. -/
meta def commMul3Add1Fn : Fn :=
  ⟨"commMul3Add1", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.mul i64) (.imm 3#64) (.var x)) fun (t, ()) =>
    .let_ (op2 (.add i64) (.imm 1#64) (.var t)) fun (r, ()) => .ret (.var r, ())⟩

meta def commMul5Sub2Fn : Fn :=
  ⟨"commMul5Sub2", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.mul i64) (.imm 5#64) (.var x)) fun (t, ()) =>
    .let_ (op2 (.sub i64) (.var t) (.imm 2#64)) fun (r, ()) => .ret (.var r, ())⟩

meta def commMul9Add4Fn : Fn :=
  ⟨"commMul9Add4", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.mul i64) (.imm 9#64) (.var x)) fun (t, ()) =>
    .let_ (op2 (.add i64) (.var t) (.imm 4#64)) fun (r, ()) => .ret (.var r, ())⟩

#guard x64Chk [mul3Add1Fn, mul3Sub1Fn, mul5Add7Fn, mul5Sub3Fn, mul9Add16Fn, mul9Sub5Fn,
  commMul3Add1Fn, commMul5Sub2Fn, commMul9Add4Fn]

#guard countDirs (isLeaSameIdx64 .s2 (Int64.ofInt 1)) (x64Code [mul3Add1Fn]) == 1 &&
  countDirs isLeaAny (x64Code [mul3Add1Fn]) == 1 &&
  countDirs isAddOrSubDir (x64Code [mul3Add1Fn]) == 0 &&
  countDirs isImulDir (x64Code [mul3Add1Fn]) == 0

#guard countDirs (isLeaSameIdx64 .s2 (Int64.ofInt (-1))) (x64Code [mul3Sub1Fn]) == 1 &&
  countDirs isLeaAny (x64Code [mul3Sub1Fn]) == 1 &&
  countDirs isAddOrSubDir (x64Code [mul3Sub1Fn]) == 0

#guard countDirs (isLeaSameIdx64 .s4 (Int64.ofInt 7)) (x64Code [mul5Add7Fn]) == 1 &&
  countDirs isLeaAny (x64Code [mul5Add7Fn]) == 1 &&
  countDirs isAddOrSubDir (x64Code [mul5Add7Fn]) == 0

#guard countDirs (isLeaSameIdx64 .s4 (Int64.ofInt (-3))) (x64Code [mul5Sub3Fn]) == 1 &&
  countDirs isLeaAny (x64Code [mul5Sub3Fn]) == 1 &&
  countDirs isAddOrSubDir (x64Code [mul5Sub3Fn]) == 0

#guard countDirs (isLeaSameIdx64 .s8 (Int64.ofInt 16)) (x64Code [mul9Add16Fn]) == 1 &&
  countDirs isLeaAny (x64Code [mul9Add16Fn]) == 1 &&
  countDirs isAddOrSubDir (x64Code [mul9Add16Fn]) == 0

#guard countDirs (isLeaSameIdx64 .s8 (Int64.ofInt (-5))) (x64Code [mul9Sub5Fn]) == 1 &&
  countDirs isLeaAny (x64Code [mul9Sub5Fn]) == 1 &&
  countDirs isAddOrSubDir (x64Code [mul9Sub5Fn]) == 0

#guard countDirs (isLeaSameIdx64 .s2 (Int64.ofInt 1)) (x64Code [commMul3Add1Fn]) == 1 &&
  countDirs isAddOrSubDir (x64Code [commMul3Add1Fn]) == 0
#guard countDirs (isLeaSameIdx64 .s4 (Int64.ofInt (-2))) (x64Code [commMul5Sub2Fn]) == 1 &&
  countDirs isAddOrSubDir (x64Code [commMul5Sub2Fn]) == 0
#guard countDirs (isLeaSameIdx64 .s8 (Int64.ofInt 4)) (x64Code [commMul9Add4Fn]) == 1 &&
  countDirs isAddOrSubDir (x64Code [commMul9Add4Fn]) == 0

/-! ## 2. P3: 8/16-bit `add`/`sub $imm` into distinct reg → 32-bit `lea` -/

-- Direct ISel checks: narrow `add`/`sub $imm` with `ra != rd` emit 32-bit `lea` with `maskNone`.
#guard opBinLeaImm? .W8 .sub .rax 0x30#8 .rdx ==
  some ([x64InsI .W32 (.lea (d .rdx) (atDisp .rax (Int64.ofInt (-0x30))))], maskNone)
#guard opBinLeaImm? .W8 .add .rax 5#8 .rdx ==
  some ([x64InsI .W32 (.lea (d .rdx) (atDisp .rax (Int64.ofInt 5)))], maskNone)
#guard opBinLeaImm? .W16 .sub .rax 0x100#16 .rdx ==
  some ([x64InsI .W32 (.lea (d .rdx) (atDisp .rax (Int64.ofInt (-0x100))))], maskNone)
#guard opBinLeaImm? .W16 .add .rax 42#16 .rdx ==
  some ([x64InsI .W32 (.lea (d .rdx) (atDisp .rax (Int64.ofInt 42)))], maskNone)
-- Same-register destination still falls back to in-place `subb`/`addb`.
#guard (opBinLeaImm? .W8 .sub .rax 0x30#8 .rax).isNone
#guard (opBinLeaImm? .W16 .add .rax 1#16 .rax).isNone

/-- Kissat `next_lit`-style 8-bit `sub $0x30` keeping original byte live: emits
`lea -0x30(%r), %r32`, with zero `subb` and zero `add`/`sub` instructions. -/
meta def narrowSub8KeepSrcFn : Fn :=
  ⟨"narrowSub8KeepSrc", [.bits 8], [.bits 8, .bits 8], fun _ _ (c, ()) =>
    .let_ (op2 (.sub (.bits 8)) (.var c) (.imm 0x30#8)) fun (d, ()) =>
    .ret (.var c, .var d, ())⟩

/-- 8-bit `add $5` keeping original byte live: emits `lea 5(%r), %r32`, zero `addb`. -/
meta def narrowAdd8KeepSrcFn : Fn :=
  ⟨"narrowAdd8KeepSrc", [.bits 8], [.bits 8, .bits 8], fun _ _ (c, ()) =>
    .let_ (op2 (.add (.bits 8)) (.var c) (.imm 5#8)) fun (d, ()) =>
    .ret (.var c, .var d, ())⟩

/-- 16-bit `sub $0x100` keeping original word live: emits `lea -0x100(%r), %r32`, zero `subw`. -/
meta def narrowSub16KeepSrcFn : Fn :=
  ⟨"narrowSub16KeepSrc", [.bits 16], [.bits 16, .bits 16], fun _ _ (x, ()) =>
    .let_ (op2 (.sub (.bits 16)) (.var x) (.imm 0x100#16)) fun (d, ()) =>
    .ret (.var x, .var d, ())⟩

/-- 16-bit `add $42` keeping original word live: emits `lea 42(%r), %r32`, zero `addw`. -/
meta def narrowAdd16KeepSrcFn : Fn :=
  ⟨"narrowAdd16KeepSrc", [.bits 16], [.bits 16, .bits 16], fun _ _ (x, ()) =>
    .let_ (op2 (.add (.bits 16)) (.var x) (.imm 42#16)) fun (d, ()) =>
    .ret (.var x, .var d, ())⟩

#guard x64Chk [narrowSub8KeepSrcFn, narrowAdd8KeepSrcFn, narrowSub16KeepSrcFn, narrowAdd16KeepSrcFn]

#guard countDirs (isLeaDisp32 (Int64.ofInt (-0x30))) (x64Code [narrowSub8KeepSrcFn]) == 1 &&
  countDirs isAddOrSubDir (x64Code [narrowSub8KeepSrcFn]) == 0
#guard countDirs (isLeaDisp32 (Int64.ofInt 5)) (x64Code [narrowAdd8KeepSrcFn]) == 1 &&
  countDirs isAddOrSubDir (x64Code [narrowAdd8KeepSrcFn]) == 0
#guard countDirs (isLeaDisp32 (Int64.ofInt (-0x100))) (x64Code [narrowSub16KeepSrcFn]) == 1 &&
  countDirs isAddOrSubDir (x64Code [narrowSub16KeepSrcFn]) == 0
#guard countDirs (isLeaDisp32 (Int64.ofInt 42)) (x64Code [narrowAdd16KeepSrcFn]) == 1 &&
  countDirs isAddOrSubDir (x64Code [narrowAdd16KeepSrcFn]) == 0

/-! ## 3. Axiom Audit (`<= std3`) -/

#assert_std3 LeanQbe.T.Rega.wp_recordDef
#assert_std3 LeanQbe.T.Rega.lowerFn_correct
#assert_std3 LeanQbe.T.Amd64.x64GprSpec

end LeanQbeTest.T.X6MulLeaNarrowTest
