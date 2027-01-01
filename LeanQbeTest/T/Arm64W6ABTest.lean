module

import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.MainLemmas
import LeanQbe.T.Driver
import LeanQbe.T.MainInline
import LeanQbeTest.T.KissatSrcCorpusCommon
import LeanQbe.T.Examples.Kissat.Src.Dense
import LeanQbe.T.Examples.Kissat.Src.Internal
import LeanQbe.T.Examples.Kissat.Src.Restart
import LeanQbe.T.Examples.Kissat.Src.Walk
import LeanQbe.T.Examples.Kissat.Src.Analyze
import LeanQbeTest.T.Arm64DirPreds
import LeanQbeTest.T.RegaTestKit
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.MainLemmas
meta import LeanQbe.T.Driver
meta import LeanQbe.T.MainInline
meta import LeanQbeTest.T.KissatSrcCorpusCommon
meta import LeanQbe.T.Examples.Kissat.Src.Dense
meta import LeanQbe.T.Examples.Kissat.Src.Internal
meta import LeanQbe.T.Examples.Kissat.Src.Restart
meta import LeanQbe.T.Examples.Kissat.Src.Walk
meta import LeanQbe.T.Examples.Kissat.Src.Analyze
meta import LeanQbeTest.T.Arm64DirPreds
meta import LeanQbeTest.T.RegaTestKit
meta import Kraken.AArch64.Print

/-!
# Arm64 Wave-6 `W6-A + W6-B` (`w6ab`) Activation Tests

End-to-end `Live` -> `Spill` -> `Rega` -> `Arm64.Isel` activation `#guard`s for the verified
Arm64 `w6ab` bundle, each checked against the same compiler with the bundle switched off
(`armIsaNoW6ab`):

* **W6-B** (`GprIsa.addrCse`): in-block address CSE (`[p, #c]` shares one `add xP, xB, xI, lsl #k`
  instead of per-access `add x16`).
* **W6-A** zero-extension drop (`GprIsa.widenZextCmp`): `CBZ`/`CBNZ` and narrow `cmp` vs imm/reg
  of `.gprZ` values emit without `UBFM #0, #7`/`#15`.
* **W6-A** `ldrsb`/`ldrsh` fusion (`GprIsa.cmpMem := armCmpMem`): single-use narrow loads feeding
  signed compares fuse into `LDRSB`/`LDRSH` + `CMP` (no `SBFM`).
* **W6-A** shifted-register ALU & CMP (`GprIsa.shiftAlu`, `GprIsa.shiftCmp`): `lsl`/`lsr`/`asr`
  feeding `add`/`sub`/`and`/`or`/`xor` or `cmp` fuse into shifted-operand instructions.
* Real `Kissat.Src` hot functions (`kissat_push_watch_impl`, `kissat_dense_propagate_literal`, ...)
  emit strictly fewer instructions with the bundle on.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.Arm64W6ABTest

open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64
open LeanQbeTest.T.RegaTestKit LeanQbeTest.T.Arm64DirPreds

/-! ## 1. Compilation helpers (bundle on / off) -/

/-- `armIsa` with every `w6ab` and later `opt3b`/`opt3c` hook switched off
(the pre-`w6ab` Arm64 backend). -/
meta def armIsaNoW6ab : Isa :=
  { armIsa with
    gpr :=
      { armGpr with
        addrCse := false
        widenZextCmp := false
        shiftAlu := fun _ _ _ _ _ _ _ => none
        zeroUpper32ShiftAlu := false
        deferShiftAlu := false
        shiftCmp := fun _ _ _ _ _ _ _ _ => none
        shiftCmpFlagsOut? := fun _ _ _ _ => none
        cmpMem := fun _ _ _ _ _ => none
        cmpMemZextIdx := fun _ _ _ _ _ _ _ _ => none
        storeAddrScr? := none
        storeZextIdxAddrScr? := none
        loadAddrScr? := none
        loadZextIdxAddrScr? := none
        opAddrScr? := none
        leaArithScr? := none
        leaArithZextScr? := none
        scrAddrReg? := none }
    supportsCmpMem := fun _ => false
    supportsCmpMemZextIdx := fun _ => false }

/-- Emitted code of `fs` with the `w6ab` bundle off. -/
meta def armCodeOff (fs : List Fn) : List Directive :=
  armCodeWith armIsaNoW6ab fs

/-- `add x16, xB, xI, lsl/uxtw #k` (per-access scratch address recomputation). -/
meta def isAddrX16Dir : Directive → Bool
  | .instr { operation := .ADD_s (.low (.reg .X16) .W64) _ _, .. }
  | .instr { operation := .ADD_e (.low (.reg .X16) .W64) _ (.ext _), .. } => true
  | _ => false

/-- `add xD, xB, #imm` (64-bit address offset materialization when `w6ab` address CSE is off). -/
meta def isAddImmConst64Dir : Directive → Bool
  | .instr ⟨.W64, .ADD_e _ _ (.imm _)⟩ => true
  | _ => false

/-- Any non-zero shifted-register `add` (`add xD, xB, xI, lsl #k`). -/
meta def isAddShiftedDir : Directive → Bool
  | .instr { operation := .ADD_s _ _ sr, .. } => sr.amount != 0
  | _ => false

meta def isLdrsbOrLdrshDir : Directive → Bool
  | .instr { operation := .LDRSB .., .. }
  | .instr { operation := .LDRSH .., .. } => true
  | _ => false

meta def isSbfmExtDir : Directive → Bool
  | .instr { operation := .SBFM _ _ 0 7, .. }
  | .instr { operation := .SBFM _ _ 0 15, .. } => true
  | _ => false

meta def isCbzOrCbnzDir (d : Directive) : Bool :=
  isCbzDir d || isCbnzDir d

meta def isShiftedAluNonZeroDir : Directive → Bool
  | .instr { operation := .ADD_s _ _ sr, .. }
  | .instr { operation := .SUB_s _ _ sr, .. }
  | .instr { operation := .AND_s _ _ sr, .. }
  | .instr { operation := .ORR_s _ _ sr, .. }
  | .instr { operation := .EOR_s _ _ sr, .. } => sr.amount != 0
  | _ => false

meta def isShiftedSubsDir : Directive → Bool
  | .instr { operation := .SUBS_s (.low .XZR _) _ sr, .. } => sr.amount != 0
  | _ => false

meta def isShiftStandaloneDir : Directive → Bool
  | .instr { operation := .UBFM _ _ r s, .. } => !(r == 0 && (s == 7 || s == 15 || s == 31))
  | .instr { operation := .SBFM _ _ r s, .. } => !(r == 0 && (s == 7 || s == 15 || s == 31))
  | _ => false

/-! ## 2. W6-B litmus: repeated `[base + idx << k + c]` accesses share one address `add` -/

/-- Four `i32` stores at `[b + (i << 2) + {4, 8, 12, 16}]`. -/
meta def cseStoresFn : Fn :=
  ⟨"w6b_cse_stores", [i64, i64, i32], [i64], fun _ _ (b, i, v, ()) =>
    .let_ (op2 (.shl i64) (.var i) (.imm 2)) fun (s, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var s)) fun (p, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 4)) fun (p4, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 8)) fun (p8, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 12)) fun (p12, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 16)) fun (p16, ()) =>
    .store (.var v) (.var p4) (.store (.var v) (.var p8)
      (.store (.var v) (.var p12) (.store (.var v) (.var p16) (.ret (.imm 0, ())))))⟩

/-- Four `i32` loads at `[b + (i << 3) + {4, 8, 12, 16}]`, summed. -/
meta def cseLoadsFn : Fn :=
  ⟨"w6b_cse_loads", [i64, i64], [i32], fun _ _ (b, i, ()) =>
    .let_ (op2 (.shl i64) (.var i) (.imm 3)) fun (s, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var s)) fun (p, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 4)) fun (p4, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 8)) fun (p8, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 12)) fun (p12, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 16)) fun (p16, ()) =>
    .load i32 (.var p4) fun x =>
    .load i32 (.var p8) fun y =>
    .load i32 (.var p12) fun z =>
    .load i32 (.var p16) fun w =>
    .let_ (op2 (.add i32) (.var x) (.var y)) fun (xy, ()) =>
    .let_ (op2 (.add i32) (.var xy) (.var z)) fun (xyz, ()) =>
    .let_ (op2 (.add i32) (.var xyz) (.var w)) fun (r, ()) => .ret (.var r, ())⟩

/-- RMW at a single offset `[b + (i << 2) + 4]` (2 mem uses of `p4`): `addrCseUses` counts
both load and store uses (`u = 2`), sharing 1 `ADD_s` instead of 2 `add x16` recomputations. -/
meta def cseRmwFn : Fn :=
  ⟨"w6b_cse_rmw", [i64, i64], [i32], fun _ _ (b, i, ()) =>
    .let_ (op2 (.shl i64) (.var i) (.imm 2)) fun (s, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var s)) fun (p, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 4)) fun (p4, ()) =>
    .load i32 (.var p4) fun x =>
    .let_ (op2 (.add i32) (.var x) (.imm 1)) fun (y, ()) =>
    .store (.var y) (.var p4) (.ret (.var y, ()))⟩

/-- Single access `[b + (i << 2) + 4]`: `addrCse` + `[x0, #4]` folding saves `add #4` (`3 < 4`). -/
meta def cseSingleFn : Fn :=
  ⟨"w6b_cse_single", [i64, i64], [i32], fun _ _ (b, i, ()) =>
    .let_ (op2 (.shl i64) (.var i) (.imm 2)) fun (s, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var s)) fun (p, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 4)) fun (p4, ()) =>
    .load i32 (.var p4) fun x => .ret (.var x, ())⟩

#guard armChk [cseStoresFn, cseLoadsFn, cseRmwFn, cseSingleFn]

-- Note: `armAddrIdxValid` eliminates `add x16` indexed-disp traps in both `on` and `off`; with
-- `w6ab` on, `addrCse` shares one `ADD_s` and folds all `add #disp` into `[x0, #disp]`.
#guard countDirs isAddrX16Dir (armCodeOff [cseStoresFn]) == 0 &&
  countDirs isAddImmConst64Dir (armCodeOff [cseStoresFn]) == 4
#guard countDirs isAddrX16Dir (armCode [cseStoresFn]) == 0 &&
  countDirs isAddImmConst64Dir (armCode [cseStoresFn]) == 0 &&
  countDirs isAddShiftedDir (armCode [cseStoresFn]) == 1
#guard insnCount (armCode [cseStoresFn]) < insnCount (armCodeOff [cseStoresFn])

#guard countDirs isAddrX16Dir (armCodeOff [cseLoadsFn]) == 0 &&
  countDirs isAddImmConst64Dir (armCodeOff [cseLoadsFn]) == 4
#guard countDirs isAddrX16Dir (armCode [cseLoadsFn]) == 0 &&
  countDirs isAddImmConst64Dir (armCode [cseLoadsFn]) == 0 &&
  countDirs isAddShiftedDir (armCode [cseLoadsFn]) == 1
#guard insnCount (armCode [cseLoadsFn]) < insnCount (armCodeOff [cseLoadsFn])

#guard countDirs isAddrX16Dir (armCodeOff [cseRmwFn]) == 0 &&
  countDirs isAddImmConst64Dir (armCodeOff [cseRmwFn]) == 1
#guard countDirs isAddrX16Dir (armCode [cseRmwFn]) == 0 &&
  countDirs isAddImmConst64Dir (armCode [cseRmwFn]) == 0 &&
  countDirs isAddShiftedDir (armCode [cseRmwFn]) == 1
#guard insnCount (armCode [cseRmwFn]) < insnCount (armCodeOff [cseRmwFn])

#guard countDirs isAddrX16Dir (armCode [cseSingleFn]) == 0 &&
  countDirs isAddImmConst64Dir (armCode [cseSingleFn]) == 0 &&
  countDirs isAddImmConst64Dir (armCodeOff [cseSingleFn]) == 1 &&
  insnCount (armCode [cseSingleFn]) < insnCount (armCodeOff [cseSingleFn])

/-- Dominating `addrSum(b, i, 2, 0)` + distinct `addrSum(b, i, 2, {4, 8, 12})` siblings (`F1` CSE
without `addImm64` links): shares one `add xP, b, i, lsl #2` with 0 `add x16`. -/
meta def cseSibLoadsFn : Fn :=
  ⟨"f1_cse_sib_loads", [i64, i64], [i32], fun _ _ (b, i, ()) =>
    .let_ (op2 (.shl i64) (.var i) (.imm 2)) fun (s, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var s)) fun (p0, ()) =>
    .let_ (op2 (.add i64) (.var b) (.imm 4)) fun (b4, ()) =>
    .let_ (op2 (.add i64) (.var b4) (.var s)) fun (p4, ()) =>
    .let_ (op2 (.add i64) (.var b) (.imm 8)) fun (b8, ()) =>
    .let_ (op2 (.add i64) (.var b8) (.var s)) fun (p8, ()) =>
    .let_ (op2 (.add i64) (.var b) (.imm 12)) fun (b12, ()) =>
    .let_ (op2 (.add i64) (.var b12) (.var s)) fun (p12, ()) =>
    .load i32 (.var p0) fun x0 =>
    .load i32 (.var p4) fun x1 =>
    .load i32 (.var p8) fun x2 =>
    .load i32 (.var p12) fun x3 =>
    .let_ (op2 (.add i32) (.var x0) (.var x1)) fun (s01, ()) =>
    .let_ (op2 (.add i32) (.var s01) (.var x2)) fun (s012, ()) =>
    .let_ (op2 (.add i32) (.var s012) (.var x3)) fun (r, ()) => .ret (.var r, ())⟩

/-- Scaled `zext` pointer `p0 = b + ((zext 32 64 i) <<< 2)` shared across `{0, 4, 8}` loads and
`p0 + 12` arith (`skipCse` suppresses `tryLeaArithZext` `add x16` re-materialization). -/
meta def cseZextArithFn : Fn :=
  ⟨"f1_cse_zext_arith", [i64, i32], [i64, i32], fun _ _ (b, i, ()) =>
    .let_ (op1 (.zext 32 64) (.var i)) fun (z, ()) =>
    .let_ (op2 (.shl i64) (.var z) (.imm 2)) fun (s, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var s)) fun (p0, ()) =>
    .let_ (op2 (.add i64) (.var b) (.imm 4)) fun (b4, ()) =>
    .let_ (op2 (.add i64) (.var b4) (.var s)) fun (p4, ()) =>
    .let_ (op2 (.add i64) (.var b) (.imm 8)) fun (b8, ()) =>
    .let_ (op2 (.add i64) (.var b8) (.var s)) fun (p8, ()) =>
    .load i32 (.var p0) fun x0 =>
    .load i32 (.var p4) fun x1 =>
    .load i32 (.var p8) fun x2 =>
    .let_ (op2 (.add i64) (.var p0) (.imm 12)) fun (p12, ()) =>
    .let_ (op2 (.add i32) (.var x0) (.var x1)) fun (s01, ()) =>
    .let_ (op2 (.add i32) (.var s01) (.var x2)) fun (r, ()) =>
    .ret (.var p12, .var r, ())⟩

#guard armChk [cseSibLoadsFn, cseZextArithFn]

#guard countDirs isAddrX16Dir (armCodeOff [cseSibLoadsFn]) == 0 &&
  countDirs isAddImmConst64Dir (armCodeOff [cseSibLoadsFn]) == 3
#guard countDirs isAddrX16Dir (armCode [cseSibLoadsFn]) == 0 &&
  countDirs isAddImmConst64Dir (armCode [cseSibLoadsFn]) == 0 &&
  countDirs isAddShiftedDir (armCode [cseSibLoadsFn]) == 1
#guard insnCount (armCode [cseSibLoadsFn]) < insnCount (armCodeOff [cseSibLoadsFn])

#guard countDirs isAddrX16Dir (armCodeOff [cseZextArithFn]) == 0 &&
  countDirs isAddImmConst64Dir (armCodeOff [cseZextArithFn]) == 3
#guard countDirs isAddrX16Dir (armCode [cseZextArithFn]) == 0 &&
  countDirs isAddImmConst64Dir (armCode [cseZextArithFn]) == 1
#guard insnCount (armCode [cseZextArithFn]) < insnCount (armCodeOff [cseZextArithFn])

/-! ## 3. W6-A litmus: zero-extension drop (`CBZ`/`CBNZ` and narrow `cmp` vs imm) -/

/-- `ldrb v; if v != 0 ...` with `v` also stored (prevents if-conversion, emits `CBZ`). -/
meta def zextCbnzFn : Fn :=
  ⟨"w6a_zext_cbnz", [i64, i64, i64], [i64], fun _ _ (b, a, dst, ()) =>
    .load i8 (.var b) fun v =>
    .let_ (op1 (.zext 8 64) (.var v)) fun (w, ()) =>
    .let_ (op2 (.cmp .ne i8) (.var v) (.imm 0)) fun (c, ()) =>
    .jnz (.var c) (.store (.var w) (.var dst) (.ret (.var w, ()))) (.ret (.var a, ()))⟩

/-- `ldrh v; if v == 0 ...` (16-bit, `CBNZ`). -/
meta def zextCbz16Fn : Fn :=
  ⟨"w6a_zext_cbz16", [i64, i64, i64], [i64], fun _ _ (b, a, dst, ()) =>
    .load i16 (.var b) fun v =>
    .let_ (op1 (.zext 16 64) (.var v)) fun (w, ()) =>
    .let_ (op2 (.cmp .eq i16) (.var v) (.imm 0)) fun (c, ()) =>
    .jnz (.var c) (.store (.var w) (.var dst) (.ret (.var w, ()))) (.ret (.var a, ()))⟩

/-- `ldrb v; if (zext 8 32 v) == 32 ...` (white-space check with `v` kept alive). -/
meta def zextCmpImmFn : Fn :=
  ⟨"w6a_zext_cmp_imm", [i64, i64], [i64], fun _ _ (b, a, ()) =>
    .load i8 (.var b) fun v =>
    .let_ (op1 (.zext 8 32) (.var v)) fun (vz, ()) =>
    .let_ (op2 (.cmp .eq i32) (.var vz) (.imm 32)) fun (c, ()) =>
    .let_ (op1 (.zext 8 64) (.var v)) fun (w, ()) =>
    .jnz (.var c) (.ret (.var w, ())) (.ret (.var a, ()))⟩

#guard armChk [zextCbnzFn, zextCbz16Fn, zextCmpImmFn]

#guard countDirs isExtDir (armCodeOff [zextCbnzFn]) == 1 &&
  countDirs isCbzOrCbnzDir (armCodeOff [zextCbnzFn]) == 1
#guard countDirs isExtDir (armCode [zextCbnzFn]) == 0 &&
  countDirs isCbzOrCbnzDir (armCode [zextCbnzFn]) == 1
#guard insnCount (armCode [zextCbnzFn]) + 1 == insnCount (armCodeOff [zextCbnzFn])

#guard countDirs isExtDir (armCode [zextCbz16Fn]) == 0 &&
  countDirs isCbzOrCbnzDir (armCode [zextCbz16Fn]) == 1
#guard insnCount (armCode [zextCbz16Fn]) + 1 == insnCount (armCodeOff [zextCbz16Fn])

#guard countDirs isExtDir (armCodeOff [zextCmpImmFn]) == 1
#guard countDirs isExtDir (armCode [zextCmpImmFn]) == 0 &&
  countDirs isSubsImmDir (armCode [zextCmpImmFn]) == 1
#guard insnCount (armCode [zextCmpImmFn]) + 1 == insnCount (armCodeOff [zextCmpImmFn])

/-! ## 4. W6-A litmus: `ldrb` + `sxtb` + `cmp` -> `ldrsb` + `cmp` (`cmpMem`) -/

/-- Kissat `value > 0` on a signed byte: `(sext 8 32 (load i8 [b])) >s 0`. -/
meta def ldrsbCmpFn : Fn :=
  ⟨"w6a_ldrsb_cmp", [i64, i64, i64], [i64], fun _ _ (b, x, y, ()) =>
    .load i8 (.var b) fun v =>
    .let_ (op1 (.sext 8 32) (.var v)) fun (sv, ()) =>
    .let_ (op2 (.cmp .sgt i32) (.var sv) (.imm 0)) fun (c, ()) =>
    .jnz (.var c) (.ret (.var x, ())) (.ret (.var y, ()))⟩

/-- `(sext 16 32 (load i16 [b])) <s 7`. -/
meta def ldrshCmpFn : Fn :=
  ⟨"w6a_ldrsh_cmp", [i64, i64, i64], [i64], fun _ _ (b, x, y, ()) =>
    .load i16 (.var b) fun v =>
    .let_ (op1 (.sext 16 32) (.var v)) fun (sv, ()) =>
    .let_ (op2 (.cmp .slt i32) (.var sv) (.imm 7)) fun (c, ()) =>
    .jnz (.var c) (.ret (.var x, ())) (.ret (.var y, ()))⟩

#guard armChk [ldrsbCmpFn, ldrshCmpFn]

#guard countDirs isSbfmExtDir (armCodeOff [ldrsbCmpFn]) == 0 &&
  countDirs isLdrsbOrLdrshDir (armCodeOff [ldrsbCmpFn]) == 0
#guard countDirs isSbfmExtDir (armCode [ldrsbCmpFn]) == 0 &&
  countDirs isLdrsbOrLdrshDir (armCode [ldrsbCmpFn]) == 1
#guard insnCount (armCode [ldrsbCmpFn]) == insnCount (armCodeOff [ldrsbCmpFn])

#guard countDirs isSbfmExtDir (armCode [ldrshCmpFn]) == 0 &&
  countDirs isLdrsbOrLdrshDir (armCode [ldrshCmpFn]) == 1
#guard insnCount (armCode [ldrshCmpFn]) + 1 == insnCount (armCodeOff [ldrshCmpFn])

/-! ## 5. W6-A litmus: shifted-register ALU and shifted-register CMP fusion -/

/-- `a + (b >>> 5)` (`add x0, x0, x1, lsr #5`). -/
meta def shiftAluLsrFn : Fn :=
  ⟨"w6a_shift_alu_lsr", [i64, i64], [i64], fun _ _ (a, b, ()) =>
    .let_ (op2 (.lshr i64) (.var b) (.imm 5)) fun (s, ()) =>
    .let_ (op2 (.add i64) (.var a) (.var s)) fun (r, ()) => .ret (.var r, ())⟩

/-- `(b <<< 3) ^ a` (32-bit commutative `eor w0, w0, w1, lsl #3`). -/
meta def shiftAlu32XorFn : Fn :=
  ⟨"w6a_shift_alu32_xor", [i32, i32], [i32], fun _ _ (a, b, ()) =>
    .let_ (op2 (.shl i32) (.var b) (.imm 3)) fun (s, ()) =>
    .let_ (op2 (.xor i32) (.var s) (.var a)) fun (r, ()) => .ret (.var r, ())⟩

/-- `a <u (b >>> 2)` (`subs xzr, x0, x1, lsr #2` + `b.lo`). -/
meta def shiftCmpLsrFn : Fn :=
  ⟨"w6a_shift_cmp_lsr", [i64, i64, i64, i64], [i64], fun _ _ (a, b, x, y, ()) =>
    .let_ (op2 (.lshr i64) (.var b) (.imm 2)) fun (s, ()) =>
    .let_ (op2 (.cmp .ult i64) (.var a) (.var s)) fun (c, ()) =>
    .jnz (.var c) (.ret (.var x, ())) (.ret (.var y, ()))⟩

/-- `(a >>>a 4) <=s b` (`lhsShift = true`, `subs xzr, x1, x0, asr #4` + `b.ge`). -/
meta def shiftCmpLhsAsrFn : Fn :=
  ⟨"w6a_shift_cmp_lhs_asr", [i64, i64, i64, i64], [i64], fun _ _ (a, b, x, y, ()) =>
    .let_ (op2 (.ashr i64) (.var a) (.imm 4)) fun (s, ()) =>
    .let_ (op2 (.cmp .sle i64) (.var s) (.var b)) fun (c, ()) =>
    .jnz (.var c) (.ret (.var x, ())) (.ret (.var y, ()))⟩

#guard armChk [shiftAluLsrFn, shiftAlu32XorFn, shiftCmpLsrFn, shiftCmpLhsAsrFn]

#guard countDirs isShiftStandaloneDir (armCodeOff [shiftAluLsrFn]) == 1
#guard countDirs isShiftStandaloneDir (armCode [shiftAluLsrFn]) == 0 &&
  countDirs isShiftedAluNonZeroDir (armCode [shiftAluLsrFn]) == 1
#guard insnCount (armCode [shiftAluLsrFn]) + 1 == insnCount (armCodeOff [shiftAluLsrFn])

#guard countDirs isShiftStandaloneDir (armCode [shiftAlu32XorFn]) == 0 &&
  countDirs isShiftedAluNonZeroDir (armCode [shiftAlu32XorFn]) == 1
#guard insnCount (armCode [shiftAlu32XorFn]) + 1 == insnCount (armCodeOff [shiftAlu32XorFn])

#guard countDirs isShiftStandaloneDir (armCodeOff [shiftCmpLsrFn]) == 1
#guard countDirs isShiftStandaloneDir (armCode [shiftCmpLsrFn]) == 0 &&
  countDirs isShiftedSubsDir (armCode [shiftCmpLsrFn]) == 1
#guard insnCount (armCode [shiftCmpLsrFn]) + 1 == insnCount (armCodeOff [shiftCmpLsrFn])

#guard countDirs isShiftStandaloneDir (armCode [shiftCmpLhsAsrFn]) == 0 &&
  countDirs isShiftedSubsDir (armCode [shiftCmpLhsAsrFn]) == 1
#guard insnCount (armCode [shiftCmpLhsAsrFn]) + 1 == insnCount (armCodeOff [shiftCmpLhsAsrFn])

meta def isCmnLsl24Dir : Directive → Bool
  | .instr { operation := .ADDS_s (.low .XZR .W32) (.low .XZR .W32) sr, .. } =>
    sr.amount == 24 && sr.shift == .LSL
  | _ => false

/-! ## 5b. F4a litmus: 1-instruction signed narrow compare (`cmn wzr, wA, lsl #(32-n)`) -/

/-- Signed `i8 > 0` as a conditional branch (`cmn wzr, w0, lsl #24` + `b.gt`, `0` `sxtb`). -/
meta def scmpI8SgtBranchFn : Fn :=
  ⟨"f4a_scmp_i8_sgt_br", [i8, i64, i64, i64], [i64], fun _ _ (v, a, b, dst, ()) =>
    .let_ (op2 (.cmp .sgt i8) (.var v) (.imm 0)) fun (c, ()) =>
    .jnz (.var c) (.store (.var a) (.var dst) (.ret (.var a, ()))) (.ret (.var b, ()))⟩

/-- Signed `i8 <= 0` as a conditional branch (`cmn wzr, w0, lsl #24` + `b.le`, `0` `sxtb`). -/
meta def scmpI8SleBranchFn : Fn :=
  ⟨"f4a_scmp_i8_sle_br", [i8, i64, i64, i64], [i64], fun _ _ (v, a, b, dst, ()) =>
    .let_ (op2 (.cmp .sle i8) (.var v) (.imm 0)) fun (c, ()) =>
    .jnz (.var c) (.store (.var a) (.var dst) (.ret (.var a, ()))) (.ret (.var b, ()))⟩

/-- Signed `i8 > 0` materialized via `cset` (`cmn wzr, w0, lsl #24` + `csinc`, `0` `sxtb`). -/
meta def scmpI8SgtCsetFn : Fn :=
  ⟨"f4a_scmp_i8_sgt_cset", [i8], [.bool], fun _ _ (v, ()) =>
    .let_ (op2 (.cmp .sgt i8) (.var v) (.imm 0)) fun (c, ()) => .ret (.var c, ())⟩

/-- Signed `i8 <= 0` materialized via `cset` (`cmn wzr, w0, lsl #24` + `csinc`, `0` `sxtb`). -/
meta def scmpI8SleCsetFn : Fn :=
  ⟨"f4a_scmp_i8_sle_cset", [i8], [.bool], fun _ _ (v, ()) =>
    .let_ (op2 (.cmp .sle i8) (.var v) (.imm 0)) fun (c, ()) => .ret (.var c, ())⟩

/-- Flag-contract regression: `cmn` (`C = 0`) is NOT reused for a subsequent unsigned `> 0`. -/
meta def scmpI8NoUnsignedReuseFn : Fn :=
  ⟨"f4a_scmp_i8_no_ureuse", [i8, i64, i64], [i64], fun _ _ (v, a, b, ()) =>
    .let_ (op2 (.cmp .sgt i8) (.var v) (.imm 0)) fun (cs, ()) =>
    .let_ (op2 (.cmp .ugt i8) (.var v) (.imm 0)) fun (cu, ()) =>
    .let_ (op1 (.ofBool 64) (.var cs)) fun (xs, ()) =>
    .let_ (op1 (.ofBool 64) (.var cu)) fun (xu, ()) =>
    .let_ (op2 (.add i64) (.var xs) (.var xu)) fun (sum, ()) =>
    .let_ (op2 (.add i64) (.var a) (.var b)) fun (ab, ()) =>
    .let_ (op2 (.add i64) (.var sum) (.var ab)) fun (r, ()) => .ret (.var r, ())⟩

#guard armChk [scmpI8SgtBranchFn, scmpI8SleBranchFn, scmpI8SgtCsetFn, scmpI8SleCsetFn,
  scmpI8NoUnsignedReuseFn]

#guard countDirs isExtDir (armCode [scmpI8SgtBranchFn]) == 0 &&
  countDirs isCmnLsl24Dir (armCode [scmpI8SgtBranchFn]) == 1 &&
  countDirs isBcondDir (armCode [scmpI8SgtBranchFn]) == 1

#guard countDirs isExtDir (armCode [scmpI8SleBranchFn]) == 0 &&
  countDirs isCmnLsl24Dir (armCode [scmpI8SleBranchFn]) == 1 &&
  countDirs isBcondDir (armCode [scmpI8SleBranchFn]) == 1

#guard countDirs isExtDir (armCode [scmpI8SgtCsetFn]) == 0 &&
  countDirs isCmnLsl24Dir (armCode [scmpI8SgtCsetFn]) == 1 &&
  countDirs isCsetDir (armCode [scmpI8SgtCsetFn]) == 1

#guard countDirs isExtDir (armCode [scmpI8SleCsetFn]) == 0 &&
  countDirs isCmnLsl24Dir (armCode [scmpI8SleCsetFn]) == 1 &&
  countDirs isCsetDir (armCode [scmpI8SleCsetFn]) == 1

#guard countDirs isCmnLsl24Dir (armCode [scmpI8NoUnsignedReuseFn]) == 1 &&
  countDirs isCsetDir (armCode [scmpI8NoUnsignedReuseFn]) == 2

#guard armCmpFlagsOut .sgt 8 (.gpr (.reg .X0)) (.imm 0#8) (.flag .gt) == none
#guard armCmpFlagsOut .sle 8 (.imm 0#8) (.gpr (.reg .X0)) (.flag .ge) == none

/-! ## 6. Real `Kissat.Src` hot-function activation (not dead code) -/

/-- `Kissat.Src` hot functions tested across the `w6ab` bundle. -/
meta def kissatHotFns : List Fn :=
  LeanQbeTest.T.KissatSrcCorpusCommon.srcCorpusFns ++
    [ Examples.Kissat.Src.Dense.kissat_dense_propagate_literal
    , Examples.Kissat.Src.Internal.kissat_zero_tables_part1
    , Examples.Kissat.Src.Restart.kissat_switch_search_mode
    , Examples.Kissat.Src.Walk.kissat_rephase
    , Examples.Kissat.Src.Analyze.kissat_analyze_core ]

meta def kissatHotFn? (nm : Sym) : Option Fn :=
  kissatHotFns.find? (·.name == nm)

/-- `(on, off)` production (`Driver.compileFnFlat`) instruction counts of `Kissat.Src` `nm`. -/
meta def hotPair (nm : Sym) : Nat × Nat :=
  match kissatHotFn? nm with
  | some f =>
    (okInsns (Driver.compileFnFlat armIsa armLegalTarget f),
      okInsns (Driver.compileFnFlat armIsaNoW6ab armLegalTarget f))
  | none => (0, 0)

meta def hotWins (nm : Sym) : Bool :=
  let (on, off) := hotPair nm
  0 < on && on < off

#guard hotWins "kissat_push_watch_impl"
#guard hotWins "kissat_dense_propagate_literal"
#guard hotWins "kissat_zero_tables_part1"
#guard hotWins "kissat_reduce"
#guard hotWins "kissat_sort_reducibles"
#guard hotWins "kissat_decide_core"
#guard hotWins "kissat_switch_search_mode"
#guard hotWins "kissat_rephase"
#guard hotWins "kissat_analyze_core"

/-! ## 7. Axiom audit (`std3` only) -/

#assert_std3 LeanQbe.T.Arm64.armTarget
#assert_std3 LeanQbe.T.Arm64.armLabelClean
#assert_std3 LeanQbe.T.compile_sound

end LeanQbeTest.T.Arm64W6ABTest
