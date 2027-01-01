module

import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.Arm64.IselLemmas4
import LeanQbe.T.Arm64.IselFlagHooksLemmas
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.Common.AxiomAudit
import LeanQbeTest.T.Arm64DirPreds
import LeanQbeTest.T.RegaTestKit
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.IselFlagHooks
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbeTest.T.Arm64DirPreds
meta import LeanQbeTest.T.RegaTestKit
meta import Kraken.AArch64.Print

/-!
# Arm64 Flag-Setting ALU (`ADDS`/`SUBS`/`ANDS`), `cmpMemFlagsOut?`, and `armCmpKeepSa` Tests

Verifies Wave-B `ARM-1` Part 1 (`LeanQbe/T/Arm64/`) end-to-end through `Spill` -> `Rega` -> `Isel`:
1. `armGpr.aluZeroOut?` (`ADDS`/`SUBS`/`ANDS` at 32/64 bits) eliminates redundant `CMP #0` before
   `select` (`CSEL`) and `jnz` (`B.<cond>`).
2. Live flags across 32/64-bit `.add`/`.sub` imm fall back to flag-preserving `ADD`/`SUB` via
   `VariantHint.disp`, keeping `0` `CSET`.
3. `armGpr.cmpMemFlagsOut?` reuses signed `armCmpMem` (`LDRSB`/`LDRSH`/`LDRSW`/`LDR` + `SUBS`)
   flags directly across multi-consumer `.select`/`.jnz` without `CSET` or duplicate `SUBS`.
4. `armOpAddrScr` preserves `.X16` `ScrAddr` across non-clobbering compares (`armCmpKeepSa`);
   end-to-end scaled-pair loads hoist `b + (i << 2)` to a GPR (`ADD_s`, `0` `.X16`) and
   coalesce `[p4]`/`[p8]` into `LDP`.
5. `<= std3` axioms and Amd64/Vll isolation.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.Arm64FlagsZeroOutTest

open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64
open LeanQbeTest.T.Common.AxiomAudit LeanQbeTest.T.RegaTestKit LeanQbeTest.T.Arm64DirPreds

meta def isAddsDir : Directive → Bool
  | .instr { operation := .ADDS_e .., .. }
  | .instr { operation := .ADDS_s .., .. } => true
  | _ => false

meta def isAluSubsDir : Directive → Bool
  | .instr { operation := .SUBS_e (.low (.reg _) _) .., .. }
  | .instr { operation := .SUBS_s (.low (.reg _) _) .., .. } => true
  | _ => false

meta def isCmpSubsDir : Directive → Bool
  | .instr { operation := .SUBS_e (.low .XZR _) .., .. }
  | .instr { operation := .SUBS_s (.low .XZR _) .., .. } => true
  | _ => false

meta def isLdrsbDir : Directive → Bool
  | .instr { operation := .LDRSB .., .. } => true
  | _ => false

meta def isLdpDir : Directive → Bool
  | .instr { operation := .LDP .., .. } => true
  | _ => false

meta def isX16AddScaledDir : Directive → Bool
  | .instr { operation := .ADD_s (.low (.reg .X16) .W64) _ sr, .. } => sr.amount != 0
  | _ => false

meta def isNonX16AddScaledDir : Directive → Bool
  | .instr { operation := .ADD_s (.low (.reg d) .W64) _ sr, .. } =>
    d != .X16 && sr.amount != 0
  | _ => false

/-! ## 1. `aluZeroOut?` (`ADDS`/`SUBS`/`ANDS` + `0` `CMP #0`) -/

/-- `add i64` + `cmp .eq 0` + `select` emits `ADDS_s`, `0` `CMP #0`, `0` `CSET`, `0` `CBZ`. -/
meta def addZeroSelect64Fn : Fn :=
  ⟨"addZeroSelect64", [i64, i64, i64], [i64], fun _ _ (x, y, a, ()) =>
    .let_ (op2 (.add i64) (.var x) (.var y)) fun (s, ()) =>
    .let_ (op2 (.cmp .eq i64) (.var s) (.imm 0#64)) fun (c, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var a) (.var s)) fun (r, ()) =>
    .ret (.var r, ())⟩

/-- `add i32 imm` + `cmp .ne 0` + `select` emits `ADDS_e`, `0` `CMP #0`, `0` `CSET`. -/
meta def addImmZeroSelect32Fn : Fn :=
  ⟨"addImmZeroSelect32", [i32, i32], [i32], fun _ _ (x, b, ()) =>
    .let_ (op2 (.add i32) (.var x) (.imm 7#32)) fun (s, ()) =>
    .let_ (op2 (.cmp .ne i32) (.var s) (.imm 0#32)) fun (c, ()) =>
    .let_ (op3 (.select i32) (.var c) (.var s) (.var b)) fun (r, ()) =>
    .ret (.var r, ())⟩

/-- `sub i64` + `cmp .eq 0` + `select` emits `SUBS_s`, `0` `CMP #0`, `0` `CSET`. -/
meta def subZeroSelect64Fn : Fn :=
  ⟨"subZeroSelect64", [i64, i64, i64], [i64], fun _ _ (x, y, a, ()) =>
    .let_ (op2 (.sub i64) (.var x) (.var y)) fun (s, ()) =>
    .let_ (op2 (.cmp .eq i64) (.var s) (.imm 0#64)) fun (c, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var a) (.var s)) fun (r, ()) =>
    .ret (.var r, ())⟩

/-- `sub i64 imm` + `cmp .eq 0` consumed by both `select` & `jnz`: `1` `SUBS_e`, `0` `CMP #0`. -/
meta def subImmZeroBranchFn : Fn :=
  ⟨"subImmZeroBranch", [i64, i64, i64], [i64], fun _ _ (x, a, b, ()) =>
    .let_ (op2 (.sub i64) (.var x) (.imm 12#64)) fun (s, ()) =>
    .let_ (op2 (.cmp .eq i64) (.var s) (.imm 0#64)) fun (c, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var a) (.var s)) fun (r, ()) =>
    .jnz (.var c) (.ret (.var r, ())) (.ret (.var b, ()))⟩

/-- `and i64` + `cmp .ne 0` + `select` emits `ANDS_s`, `0` `CMP #0`, `0` `CSET`. -/
meta def andZeroSelect64Fn : Fn :=
  ⟨"andZeroSelect64", [i64, i64, i64], [i64], fun _ _ (x, y, b, ()) =>
    .let_ (op2 (.and i64) (.var x) (.var y)) fun (s, ()) =>
    .let_ (op2 (.cmp .ne i64) (.var s) (.imm 0#64)) fun (c, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var s) (.var b)) fun (r, ()) =>
    .ret (.var r, ())⟩

/-- `and i32 imm` + `cmp .eq 0` + `select` emits `ANDS_i`, `0` `CMP #0`, `0` `CSET`. -/
meta def andImmZeroSelect32Fn : Fn :=
  ⟨"andImmZeroSelect32", [i32, i32], [i32], fun _ _ (x, a, ()) =>
    .let_ (op2 (.and i32) (.var x) (.imm 0xff#32)) fun (s, ()) =>
    .let_ (op2 (.cmp .eq i32) (.var s) (.imm 0#32)) fun (c, ()) =>
    .let_ (op3 (.select i32) (.var c) (.var a) (.var s)) fun (r, ()) =>
    .ret (.var r, ())⟩

#guard armChk [addZeroSelect64Fn] &&
  countDirs isAddsDir (armCode [addZeroSelect64Fn]) == 1 &&
  countDirs isCmpSubsDir (armCode [addZeroSelect64Fn]) == 0 &&
  countDirs isCsetDir (armCode [addZeroSelect64Fn]) == 0

#guard armChk [addImmZeroSelect32Fn] &&
  countDirs isAddsDir (armCode [addImmZeroSelect32Fn]) == 1 &&
  countDirs isCmpSubsDir (armCode [addImmZeroSelect32Fn]) == 0 &&
  countDirs isCsetDir (armCode [addImmZeroSelect32Fn]) == 0

#guard armChk [subZeroSelect64Fn] &&
  countDirs isAluSubsDir (armCode [subZeroSelect64Fn]) == 1 &&
  countDirs isCmpSubsDir (armCode [subZeroSelect64Fn]) == 0 &&
  countDirs isCsetDir (armCode [subZeroSelect64Fn]) == 0

#guard armChk [subImmZeroBranchFn] &&
  countDirs isAluSubsDir (armCode [subImmZeroBranchFn]) == 1 &&
  countDirs isCmpSubsDir (armCode [subImmZeroBranchFn]) == 0 &&
  countDirs isCsetDir (armCode [subImmZeroBranchFn]) == 0

#guard armChk [andZeroSelect64Fn] &&
  countDirs isAndsDir (armCode [andZeroSelect64Fn]) == 1 &&
  countDirs isCmpSubsDir (armCode [andZeroSelect64Fn]) == 0 &&
  countDirs isCsetDir (armCode [andZeroSelect64Fn]) == 0

#guard armChk [andImmZeroSelect32Fn] &&
  countDirs isAndsDir (armCode [andImmZeroSelect32Fn]) == 1 &&
  countDirs isCmpSubsDir (armCode [andImmZeroSelect32Fn]) == 0 &&
  countDirs isCsetDir (armCode [andImmZeroSelect32Fn]) == 0

/-! ## 2. Live Flag Preservation Across `.add`/`.sub` Immediate (`VariantHint.disp`) -/

/-- Live `cmp` flag across `add i64 a, 8` picks `ADD_e` (`.disp 8`), keeping `0` `CSET`. -/
meta def liveFlagAcrossAddFn : Fn :=
  ⟨"liveFlagAcrossAdd", [i64, i64, i64, i64], [i64], fun _ _ (x, y, a, b, ()) =>
    .let_ (op2 (.cmp .ult i64) (.var x) (.var y)) fun (c, ()) =>
    .let_ (op2 (.add i64) (.var a) (.imm 8#64)) fun (a8, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var a8) (.var b)) fun (r, ()) =>
    .ret (.var r, ())⟩

#guard armChk [liveFlagAcrossAddFn] &&
  countDirs isAddsDir (armCode [liveFlagAcrossAddFn]) == 0 &&
  countDirs isAddImmDir (armCode [liveFlagAcrossAddFn]) == 1 &&
  countDirs isCsetDir (armCode [liveFlagAcrossAddFn]) == 0

/-- Live `cmp` flag across `add i64 a, z` (two vars) picks `.noFlags` (`ADD_s`), `0` `CSET`. -/
meta def liveFlagAcrossAddVarFn : Fn :=
  ⟨"liveFlagAcrossAddVar", [i64, i64, i64, i64, i64], [i64], fun _ _ (x, y, a, z, b, ()) =>
    .let_ (op2 (.cmp .ult i64) (.var x) (.var y)) fun (c, ()) =>
    .let_ (op2 (.add i64) (.var a) (.var z)) fun (az, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var az) (.var b)) fun (r, ()) =>
    .ret (.var r, ())⟩

/-- Live `cmp` flag across `and i32 a, z` (two vars) picks `.noFlags` (`AND_s`), `0` `CSET`. -/
meta def liveFlagAcrossAndVarFn : Fn :=
  ⟨"liveFlagAcrossAndVar", [i64, i64, i32, i32, i32], [i32], fun _ _ (x, y, a, z, b, ()) =>
    .let_ (op2 (.cmp .ult i64) (.var x) (.var y)) fun (c, ()) =>
    .let_ (op2 (.and i32) (.var a) (.var z)) fun (az, ()) =>
    .let_ (op3 (.select i32) (.var c) (.var az) (.var b)) fun (r, ()) =>
    .ret (.var r, ())⟩

#guard armChk [liveFlagAcrossAddVarFn] &&
  countDirs isAddsDir (armCode [liveFlagAcrossAddVarFn]) == 0 &&
  countDirs isCsetDir (armCode [liveFlagAcrossAddVarFn]) == 0

#guard armChk [liveFlagAcrossAndVarFn] &&
  countDirs isAndsDir (armCode [liveFlagAcrossAndVarFn]) == 0 &&
  countDirs isAndDir (armCode [liveFlagAcrossAndVarFn]) == 1 &&
  countDirs isCsetDir (armCode [liveFlagAcrossAndVarFn]) == 0

/-- `ADDS` + indexed pair (`[(b+4)+(i<<2)]`, `[(b+8)+(i<<2)]`): hoists `b + (i << 2)` to a GPR
(`1` non-`X16` `ADD_s`, `0` `X16`), coalesces to `1` `LDP`, and emits `ADDS` (`0` `CMP #0`). -/
meta def addsUnderScrAddrFn : Fn :=
  ⟨"addsUnderScrAddr", [i64, i64, i64, i64], [i64], fun _ _ (b, i, x, y, ()) =>
    .let_ (op2 (.shl i64) (.var i) (.imm 2#64)) fun (s, ()) =>
    .let_ (op2 (.add i64) (.var b) (.imm 4#64)) fun (b4, ()) =>
    .let_ (op2 (.add i64) (.var b4) (.var s)) fun (p4, ()) =>
    .let_ (op2 (.add i64) (.var b) (.imm 8#64)) fun (b8, ()) =>
    .let_ (op2 (.add i64) (.var b8) (.var s)) fun (p8, ()) =>
    .load i32 (.var p4) fun lv1 =>
    .let_ (op2 (.add i64) (.var x) (.var y)) fun (sm, ()) =>
    .let_ (op2 (.cmp .eq i64) (.var sm) (.imm 0#64)) fun (c, ()) =>
    .load i32 (.var p8) fun lv2 =>
    .let_ (op1 (.zext 32 64) (.var lv1)) fun (lv1w, ()) =>
    .let_ (op1 (.zext 32 64) (.var lv2)) fun (lv2w, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var lv1w) (.var lv2w)) fun (r, ()) =>
    .ret (.var r, ())⟩

#guard armChk [addsUnderScrAddrFn] &&
  countDirs isAddsDir (armCode [addsUnderScrAddrFn]) == 1 &&
  countDirs isCmpSubsDir (armCode [addsUnderScrAddrFn]) == 0 &&
  countDirs isCsetDir (armCode [addsUnderScrAddrFn]) == 0 &&
  countDirs isLdpDir (armCode [addsUnderScrAddrFn]) == 1 &&
  countDirs isNonX16AddScaledDir (armCode [addsUnderScrAddrFn]) == 1 &&
  countDirs isX16AddScaledDir (armCode [addsUnderScrAddrFn]) == 0

/-- Indexed pair loads around `[p] == 5` hoist `b + (i << 2)` to a GPR and coalesce to `LDP`. -/
meta def cmpMemAddrScrKeepFn : Fn :=
  ⟨"cmpMemAddrScrKeep", [i64, i64, i64], [i32], fun _ _ (b, i, p, ()) =>
    .let_ (op2 (.shl i64) (.var i) (.imm 2#64)) fun (s, ()) =>
    .let_ (op2 (.add i64) (.var b) (.imm 4#64)) fun (b4, ()) =>
    .let_ (op2 (.add i64) (.var b4) (.var s)) fun (p4, ()) =>
    .let_ (op2 (.add i64) (.var b) (.imm 8#64)) fun (b8, ()) =>
    .let_ (op2 (.add i64) (.var b8) (.var s)) fun (p8, ()) =>
    .load i32 (.var p4) fun x =>
    .load i32 (.var p) fun pv =>
    .let_ (op2 (.cmp .eq i32) (.var pv) (.imm 5#32)) fun (c, ()) =>
    .load i32 (.var p8) fun y =>
    .let_ (op3 (.select i32) (.var c) (.var x) (.var y)) fun (r, ()) =>
    .ret (.var r, ())⟩

/-- Indexed pair loads around fused `LDRSW` hoist `b + (i << 2)` to a GPR and coalesce to `LDP`. -/
meta def loadSextAddrScrKeepFn : Fn :=
  ⟨"loadSextAddrScrKeep", [i64, i64, i64], [i64], fun _ _ (b, i, p, ()) =>
    .let_ (op2 (.shl i64) (.var i) (.imm 2#64)) fun (s, ()) =>
    .let_ (op2 (.add i64) (.var b) (.imm 4#64)) fun (b4, ()) =>
    .let_ (op2 (.add i64) (.var b4) (.var s)) fun (p4, ()) =>
    .let_ (op2 (.add i64) (.var b) (.imm 8#64)) fun (b8, ()) =>
    .let_ (op2 (.add i64) (.var b8) (.var s)) fun (p8, ()) =>
    .load i32 (.var p4) fun x =>
    .load i32 (.var p) fun pv =>
    .let_ (op1 (.sext 32 64) (.var pv)) fun (sv, ()) =>
    .load i32 (.var p8) fun y =>
    .let_ (op1 (.zext 32 64) (.var x)) fun (xw, ()) =>
    .let_ (op1 (.zext 32 64) (.var y)) fun (yw, ()) =>
    .let_ (op2 (.add i64) (.var xw) (.var yw)) fun (xy, ()) =>
    .let_ (op2 (.add i64) (.var xy) (.var sv)) fun (r, ()) =>
    .ret (.var r, ())⟩

#guard armChk [cmpMemAddrScrKeepFn] &&
  countDirs isCmpSubsDir (armCode [cmpMemAddrScrKeepFn]) == 1 &&
  countDirs isCsetDir (armCode [cmpMemAddrScrKeepFn]) == 0 &&
  countDirs isLdpDir (armCode [cmpMemAddrScrKeepFn]) == 1 &&
  countDirs isNonX16AddScaledDir (armCode [cmpMemAddrScrKeepFn]) == 1 &&
  countDirs isX16AddScaledDir (armCode [cmpMemAddrScrKeepFn]) == 0

#guard armChk [loadSextAddrScrKeepFn] &&
  countDirs isLdrswDir (armCode [loadSextAddrScrKeepFn]) == 1 &&
  countDirs isLdpDir (armCode [loadSextAddrScrKeepFn]) == 1 &&
  countDirs isNonX16AddScaledDir (armCode [loadSextAddrScrKeepFn]) == 1 &&
  countDirs isX16AddScaledDir (armCode [loadSextAddrScrKeepFn]) == 0

/-! ## 3. `armGpr.cmpMemFlagsOut?` Hook & Flag Reuse -/

#guard armGpr.cmpMemFlagsOut? .slt (.flag .lt) == some true
#guard armGpr.cmpMemFlagsOut? .sgt (.gpr (.reg .X0)) == some true
#guard armGpr.cmpMemFlagsOut? .sle (.flag .gt) == none
#guard armGpr.cmpMemFlagsOut? .eq (.flag .eq) == none
#guard armGpr.cmpMemFlagsOut? .ult (.gpr (.reg .X0)) == none

/-- Signed byte `cmpMem` (`[p] <s 0`) consumed by `select` + `jnz`: `1` `LDRSB`, `1` `SUBS`,
`0` `CSET`. -/
meta def cmpMemSignedReuseFn : Fn :=
  ⟨"cmpMemSignedReuse", [i64, i64, i64, i64], [i64], fun _ _ (p, a, b, d, ()) =>
    .load i8 (.var p) fun v =>
    .let_ (op2 (.cmp .slt i8) (.var v) (.imm 0#8)) fun (c, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var a) (.var b)) fun (r, ()) =>
    .jnz (.var c) (.store (t := i64) (.var r) (.var p) (.ret (.var r, ()))) (.ret (.var d, ()))⟩

#guard armChk [cmpMemSignedReuseFn] &&
  countDirs isLdrsbDir (armCode [cmpMemSignedReuseFn]) == 1 &&
  countDirs isCmpSubsDir (armCode [cmpMemSignedReuseFn]) == 1 &&
  countDirs isCsetDir (armCode [cmpMemSignedReuseFn]) == 0

/-! ## 4. `armCmpKeepSa`: `.X16` `ScrAddr` Preservation Across Non-Clobbering Compares -/

#guard (armOpAddrScr [] (some (.idxShift false (.reg .X1) (.reg .X2) .s4)) (.cmp .eq i8)
    (.gpr (.reg .X0), .imm 0#8, ()) (.flag .eq, ()) .default).isSome &&
  (match armOpAddrScr [] (some (.idxShift false (.reg .X1) (.reg .X2) .s4)) (.cmp .eq i8)
      (.gpr (.reg .X0), .imm 0#8, ()) (.flag .eq, ()) .default with
   | some (_, _, _, saOut) => saOut == some (.idxShift false (.reg .X1) (.reg .X2) .s4)
   | none => false)

#guard match armOpAddrScr [] (some (.idxShift false (.reg .X1) (.reg .X2) .s4)) (.cmp .eq i32)
      (.imm 5#32, .gpr (.reg .X0), ()) (.flag .eq, ()) .default with
   | some (_, _, _, saOut) => saOut == some (.idxShift false (.reg .X1) (.reg .X2) .s4)
   | none => false

/-- Indexed pair `[(b + 4) + (i << 2)]` / `[(b + 8) + (i << 2)]` across imm-LHS compare hoists
`b + (i << 2)` (`1` non-`X16` `ADD_s`, `0` `X16`) and coalesces loads into `1` `LDP`. -/
meta def cmpKeepSaLoadsFn : Fn :=
  ⟨"cmpKeepSaLoads", [i64, i64, i32], [i32], fun _ _ (b, i, k, ()) =>
    .let_ (op2 (.shl i64) (.var i) (.imm 2#64)) fun (s, ()) =>
    .let_ (op2 (.add i64) (.var b) (.imm 4#64)) fun (b4, ()) =>
    .let_ (op2 (.add i64) (.var b4) (.var s)) fun (p4, ()) =>
    .let_ (op2 (.add i64) (.var b) (.imm 8#64)) fun (b8, ()) =>
    .let_ (op2 (.add i64) (.var b8) (.var s)) fun (p8, ()) =>
    .load i32 (.var p4) fun x =>
    .let_ (op2 (.cmp .eq i32) (.imm 5#32) (.var k)) fun (c, ()) =>
    .load i32 (.var p8) fun y =>
    .let_ (op3 (.select i32) (.var c) (.var x) (.var y)) fun (r, ()) =>
    .ret (.var r, ())⟩

#guard armChk [cmpKeepSaLoadsFn] &&
  countDirs isCmpSubsDir (armCode [cmpKeepSaLoadsFn]) == 1 &&
  countDirs isCsetDir (armCode [cmpKeepSaLoadsFn]) == 0 &&
  countDirs isLdpDir (armCode [cmpKeepSaLoadsFn]) == 1 &&
  countDirs isNonX16AddScaledDir (armCode [cmpKeepSaLoadsFn]) == 1 &&
  countDirs isX16AddScaledDir (armCode [cmpKeepSaLoadsFn]) == 0

/-! ## 4b. Dead-Flag ALU `.noFlags` (`SpillFlags.fillDeadNoFlags`, `C3`) -/

/-- Dead-flag 32/64-bit `.add`/`.sub`/`.and` (including `add` feeding non-zero `.ult` compare
`i' < n`) must receive `.noFlags` and emit `0` `ADDS`/`ANDS`/`ADDS`-like flag-setting ALU ops,
while still keeping `CMP` (`SUBS XZR`) for the `.ult` compare. -/
meta def deadFlagAluNoFlagsFn : Fn :=
  ⟨"deadFlagAluNoFlags", [i64, i64, i32, i32], [i64], fun _ _ (i, n, a, b, ()) =>
    .let_ (op2 (.add i64) (.var i) (.imm 1#64)) fun (i1, ()) =>
    .let_ (op2 (.sub i64) (.var n) (.var i1)) fun (d, ()) =>
    .let_ (op2 (.and i32) (.var a) (.var b)) fun (m, ()) =>
    .let_ (op1 (.zext 32 64) (.var m)) fun (m64, ()) =>
    .let_ (op2 (.add i64) (.var d) (.var m64)) fun (res, ()) =>
    .let_ (op2 (.cmp .ult i64) (.var i1) (.var n)) fun (c, ()) =>
    .jnz (.var c) (.ret (.var res, ())) (.ret (.var i1, ()))⟩

#guard armChk [deadFlagAluNoFlagsFn] &&
  countDirs isAddsDir (armCode [deadFlagAluNoFlagsFn]) == 0 &&
  countDirs isAluSubsDir (armCode [deadFlagAluNoFlagsFn]) == 0 &&
  countDirs isAndsDir (armCode [deadFlagAluNoFlagsFn]) == 0

/-! ## 4b. C5 Remat & NoFlags Branch Dead CSET Elision -/

/-- `cmp` followed by `.noFlags` ALU, `.load`, and `.store` before `.jnz` emits `0` `CSET`. -/
meta def noFlagsAluLoadStoreJnzArm64Fn : Fn :=
  ⟨"noFlagsAluLoadStoreJnzArm64", [i64, i64, i64, i64, i64], [i64],
    fun _ _ (a, b, d, e, ptr, ()) =>
      .let_ (op2 (.cmp .ult i64) (.var a) (.var b)) fun (cond, ()) =>
      .let_ (op2 (.add i64) (.var d) (.var e)) fun (s1, ()) =>
      .let_ (op2 (.sub i64) (.var s1) (.var e)) fun (s2, ()) =>
      .load i64 (.var ptr) fun lv =>
      .store (t := i64) (.var s2) (.var ptr)
      (.jnz (.var cond) (.ret (.var lv, ())) (.ret (.var s2, ())))⟩

#guard armChk [noFlagsAluLoadStoreJnzArm64Fn] &&
  countDirs isCsetDir (armCode [noFlagsAluLoadStoreJnzArm64Fn]) == 0 &&
  countDirs isAddsDir (armCode [noFlagsAluLoadStoreJnzArm64Fn]) == 0 &&
  countDirs isAluSubsDir (armCode [noFlagsAluLoadStoreJnzArm64Fn]) == 0

/-- Spilled `addImm64` rematerialized at a `cmp` -> `.jnz` with local free GPR keeps `.flag`
instead of dropping to `dropFl` (`0` `CSET`, `elide` non-empty). -/
meta def rematCmpJnzKeepFlagArm64Fn : Fn :=
  ⟨"rematCmpJnzKeepFlagArm64", [i64, i64, i64, i64, i64, i64, i64, i64], [i64],
    fun _ _ (b0, b1, b2, b3, b4, b5, b6, lim, ()) =>
      .let_ (op2 (.add i64) (.var b0) (.imm 8#64)) fun (p0, ()) =>
      .let_ (op2 (.add i64) (.var b1) (.imm 16#64)) fun (q0, ()) =>
      .let_ (op2 (.add i64) (.var b2) (.imm 24#64)) fun (q1, ()) =>
      .let_ (op2 (.add i64) (.var b3) (.imm 32#64)) fun (q2, ()) =>
      .let_ (op2 (.add i64) (.var b4) (.imm 40#64)) fun (q3, ()) =>
      .let_ (op2 (.add i64) (.var b5) (.imm 48#64)) fun (q4, ()) =>
      .let_ (op2 (.add i64) (.var b6) (.imm 56#64)) fun (q5, ()) =>
      .let_ (op2 (.add i64) (.var lim) (.imm 64#64)) fun (q6, ()) =>
      .let_ (op2 (.add i64) (.var b0) (.var b1)) fun (k0, ()) =>
      .let_ (op2 (.add i64) (.var b2) (.var b3)) fun (k1, ()) =>
      .let_ (op2 (.add i64) (.var b4) (.var b5)) fun (k2, ()) =>
      .let_ (op2 (.add i64) (.var b6) (.var lim)) fun (k3, ()) =>
      .call (as := [i64]) (bs := [i64]) "extFn" (.var b0, ()) fun (rc0, ()) =>
      .let_ (op2 (.add i64) (.var b0) (.var rc0)) fun (b0a, ()) =>
      .let_ (op2 (.add i64) (.var k0) (.var b0)) fun (k0a, ()) =>
      .let_ (op2 (.add i64) (.var k1) (.var b0a)) fun (k1a, ()) =>
      .let_ (op2 (.add i64) (.var k2) (.var lim)) fun (k2a, ()) =>
      .let_ (op2 (.add i64) (.var k3) (.var lim)) fun (k3a, ()) =>
      .let_ (op2 (.add i64) (.var q0) (.var b1)) fun (q0a, ()) =>
      .let_ (op2 (.add i64) (.var q1) (.var b2)) fun (q1a, ()) =>
      .let_ (op2 (.add i64) (.var q2) (.var b3)) fun (q2a, ()) =>
      .let_ (op2 (.add i64) (.var q3) (.var b4)) fun (q3a, ()) =>
      .let_ (op2 (.add i64) (.var q4) (.var b5)) fun (q4a, ()) =>
      .let_ (op2 (.add i64) (.var q5) (.var b6)) fun (q5a, ()) =>
      .let_ (op2 (.add i64) (.var q6) (.var b0)) fun (q6a, ()) =>
      .call (as := [i64]) (bs := [i64]) "extFn" (.var b0, ()) fun (rc1, ()) =>
      .let_ (op2 (.cmp .ult i64) (.var p0) (.var lim)) fun (c, ()) =>
      .let_ (op2 (.add i64) (.var b0) (.var k0a)) fun (s0, ()) =>
      .let_ (op2 (.add i64) (.var s0) (.var k1a)) fun (s1, ()) =>
      .let_ (op2 (.add i64) (.var s1) (.var k2a)) fun (s2, ()) =>
      .let_ (op2 (.add i64) (.var s2) (.var k3a)) fun (s3, ()) =>
      .let_ (op2 (.add i64) (.var s3) (.var q0a)) fun (s4, ()) =>
      .let_ (op2 (.add i64) (.var s4) (.var q1a)) fun (s5, ()) =>
      .let_ (op2 (.add i64) (.var s5) (.var q2a)) fun (s6, ()) =>
      .let_ (op2 (.add i64) (.var s6) (.var q3a)) fun (s7, ()) =>
      .let_ (op2 (.add i64) (.var s7) (.var q4a)) fun (s8, ()) =>
      .let_ (op2 (.add i64) (.var s8) (.var q5a)) fun (s9, ()) =>
      .let_ (op2 (.add i64) (.var s9) (.var q6a)) fun (s10, ()) =>
      .let_ (op2 (.add i64) (.var s10) (.var rc1)) fun (tot, ()) =>
      .jnz (.var c) (.ret (.var tot, ())) (.ret (.var b0, ()))⟩

#guard Arm64DirPreds.armChk [rematCmpJnzKeepFlagArm64Fn] [(⟨"extFn", [i64], [i64]⟩, 0)]
#guard countDirs isCsetDir
  (Arm64DirPreds.armCode [rematCmpJnzKeepFlagArm64Fn] [(⟨"extFn", [i64], [i64]⟩, 0)]) == 0
#guard match armHintsOf [rematCmpJnzKeepFlagArm64Fn] with
  | [h] => match h.elide with | .empty => false | _ => true
  | _ => false

/-! ## 5. Axiom & Target Isolation Checks -/

#assert_std3 LeanQbe.T.Arm64.armTarget
#assert_std3 LeanQbe.T.Arm64.armGprSpec
#assert_std3 LeanQbe.T.Arm64.armAluZeroOut_spec

#eval checkEnvNoX64OrVll "Arm64FlagsZeroOutTest"

end LeanQbeTest.T.Arm64FlagsZeroOutTest
