module

public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.MainLemmas
public import LeanQbeTest.T.Arm64DirPreds
public import LeanQbeTest.T.Arm64UxtwTest
public import LeanQbeTest.T.RegaTestKit
meta import LeanQbe.T.Arm64.TargLemmas
meta import LeanQbe.T.MainLemmas
meta import LeanQbeTest.T.Arm64DirPreds
meta import LeanQbeTest.T.Arm64UxtwTest
meta import LeanQbeTest.T.RegaTestKit
public meta import Kraken.AArch64.Print

/-!
# Arm64 `.X16` `ScrAddr` Cache (`opt3b`) & `OPT-13` `ldrsb`/`uxtb` Elision (`opt3c`) Litmus Tests

End-to-end `Live` -> `Spill` -> `Rega` -> `Arm64.Isel` litmus tests (`checkCompile` + emitted
assembly inspection) covering:
1. `.X16` `ScrAddr` cache reuse across indexed loads/stores, unaligned-disp `base + disp` pairs,
   and `leaArithZextScr -> load`, plus store-then-load reuse.
2. `.X16` `ScrAddr` invalidation across function calls and `.X16`-clobbering address forms.
3. `OPT-13` `armCmpMemZextIdx` / `cmpZeroMemZext`: `ldrsb` / `ldrsh` via `uxtw` for signed
   `8`/`16`-bit indexed loads (zero `sxtb`/`sxth`) and `ldrb` via `uxtw` for unsigned compares.
4. `OPT-13` range-safe `sub` `uxtb`/`uxth` elision (`subGprZFact?` + `widenSubZextPair`),
   including exact `c1 + c2 < 2^m` vs `>= 2^m` overflow and signed-compare boundaries.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Arm64Opt3b13Test

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbeTest.T.RegaTestKit LeanQbeTest.T.Arm64DirPreds LeanQbeTest.T.Arm64UxtwTest

/-! ## 1. Baselines & Instruction Predicates -/

@[expose] meta def armIsaNoScrAddr : Isa :=
  { armTarget.toIsa with
    gpr :=
      { armGpr with
        storeAddrScr? := none
        storeZextIdxAddrScr? := none
        loadAddrScr? := none
        loadZextIdxAddrScr? := none
        opAddrScr? := none
        leaArithScr? := none
        leaArithZextScr? := none
        scrAddrReg? := none } }

@[expose] meta def armIsaNoOpt13 : Isa :=
  { armTarget.toIsa with
    supportsCmpMemZextIdx := fun _ => false
    gpr :=
      { armGpr with
        cmpMemZextIdx := fun _ _ _ _ _ _ _ _ => none
        widenZextCmp := false } }

meta def armChk (fs : List Fn) (exs : List (SigEntry × Nat) := []) : Bool :=
  chk armTarget armLayout armLegalTarget fs exs

meta def armCode (fs : List Fn) (exs : List (SigEntry × Nat) := []) :
    List armTarget.toIsa.Directive :=
  codeOf armTarget armLegalTarget fs exs

meta def codeWith (isa : Isa) (fs : List Fn) (exs : List (SigEntry × Nat) := []) :
    List isa.Directive :=
  extractCode (compileModule isa armLegalTarget armTarget.frame.raBytes exs [] 0 fs
    (fs.map (Fn.computeHints isa armLegalTarget)))

meta def isInstrDir : Directive → Bool
  | .instr _ => true
  | _ => false

meta def insnCount (ds : List Directive) : Nat :=
  countDirs isInstrDir ds

meta def isX16WriteDir (d : armTarget.toIsa.Directive) : Bool :=
  let s := Kraken.AArch64.Print.directive d
  s.startsWith "add x16," || s.startsWith "sub x16,"

meta def isLdrsbUxtwDir (d : armTarget.toIsa.Directive) : Bool :=
  let s := Kraken.AArch64.Print.directive d
  s.startsWith "ldrsb " && s.contains "uxtw"

meta def isLdrshUxtwDir (d : armTarget.toIsa.Directive) : Bool :=
  let s := Kraken.AArch64.Print.directive d
  s.startsWith "ldrsh " && s.contains "uxtw"

meta def isLdrbUxtwDir (d : armTarget.toIsa.Directive) : Bool :=
  let s := Kraken.AArch64.Print.directive d
  s.startsWith "ldrb " && s.contains "uxtw"

meta def isSxtbDir : Directive → Bool
  | .instr { operation := .SBFM _ _ 0 7, .. } => true
  | _ => false

meta def isSxthDir : Directive → Bool
  | .instr { operation := .SBFM _ _ 0 15, .. } => true
  | _ => false

/-! ## 2. `.X16` `ScrAddr` Cache Reuse & Invalidation (`opt3b`) -/

/-- `leaArithScr` (`p1 = (b + 8) + i <<< 3`) populates `.X16 = b + i <<< 3` for load at `+ 16`
(distinct offset chains where `addrCse` has no shared `p0` node). -/
meta def scrIdxDispReuseFn : Fn :=
  ⟨"scr_idx_disp_reuse", [i64, i64], [i64, i64], fun _ _ (b, i, ()) =>
    .let_ (op2 (.shl i64) (.var i) (.imm 3)) fun (sc, ()) =>
    .let_ (op2 (.add i64) (.var b) (.imm 8)) fun (b8, ()) =>
    .let_ (op2 (.add i64) (.var b8) (.var sc)) fun (p1, ()) =>
    .let_ (op2 (.add i64) (.var b) (.imm 16)) fun (b16, ()) =>
    .let_ (op2 (.add i64) (.var b16) (.var sc)) fun (p2, ()) =>
    .load i64 (.var p2) fun v2 =>
    .ret (.var p1, .var v2, ())⟩

/-- Consecutive `base + idx_k <<< 3 + 5` (unaligned disp `5`) reuse `x16 = base + 5`. -/
meta def scrBaseDispReuseFn : Fn :=
  ⟨"scr_base_disp_reuse", [i64, i64, i64], [i64], fun _ _ (b, i, j, ()) =>
    .let_ (op2 (.shl i64) (.var i) (.imm 3)) fun (si, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var si)) fun (pi0, ()) =>
    .let_ (op2 (.add i64) (.var pi0) (.imm 5)) fun (pi, ()) =>
    .let_ (op2 (.shl i64) (.var j) (.imm 3)) fun (sj, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var sj)) fun (pj0, ()) =>
    .let_ (op2 (.add i64) (.var pj0) (.imm 5)) fun (pj, ()) =>
    .load i64 (.var pi) fun v1 =>
    .load i64 (.var pj) fun v2 =>
    .let_ (op2 (.add i64) (.var v1) (.var v2)) fun (s, ()) =>
    .ret (.var s, ())⟩

/-- `store` followed by `load` with shared `b + 5` (`[b + (zext idx) <<< 3 + 5]`) reuses `.X16`. -/
meta def scrStoreThenLoadFn : Fn :=
  ⟨"scr_store_load", [i64, i32, i32, i64], [i64], fun _ _ (b, i, j, val, ()) =>
    .let_ (op1 (.zext 32 64) (.var i)) fun (zi, ()) =>
    .let_ (op2 (.shl i64) (.var zi) (.imm 3)) fun (sci, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var sci)) fun (p0i, ()) =>
    .let_ (op2 (.add i64) (.var p0i) (.imm 5)) fun (p1, ()) =>
    .let_ (op1 (.zext 32 64) (.var j)) fun (zj, ()) =>
    .let_ (op2 (.shl i64) (.var zj) (.imm 3)) fun (scj, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var scj)) fun (p0j, ()) =>
    .let_ (op2 (.add i64) (.var p0j) (.imm 5)) fun (p2, ()) =>
    .store (t := i64) (.var val) (.var p1)
      (.load i64 (.var p2) fun v2 => .ret (.var v2, ()))⟩

/-- `leaArithZextScr` (`p1 = (b + 8) + z <<< 3`) populates `.X16` for subsequent load at `+ 16`
(distinct offset chains where `addrCse` has no shared `p0` node). -/
meta def scrLeaZextReuseFn : Fn :=
  ⟨"scr_lea_zext_reuse", [i64, i32], [i64, i64], fun _ _ (b, i, ()) =>
    .let_ (op1 (.zext 32 64) (.var i)) fun (z, ()) =>
    .let_ (op2 (.shl i64) (.var z) (.imm 3)) fun (sc, ()) =>
    .let_ (op2 (.add i64) (.var b) (.imm 8)) fun (b8, ()) =>
    .let_ (op2 (.add i64) (.var b8) (.var sc)) fun (p1, ()) =>
    .let_ (op2 (.add i64) (.var b) (.imm 16)) fun (b16, ()) =>
    .let_ (op2 (.add i64) (.var b16) (.var sc)) fun (p2, ()) =>
    .load i64 (.var p2) fun v2 =>
    .ret (.var p1, .var v2, ())⟩

meta def scrCalleeFn : Fn :=
  ⟨"scr_callee", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.add i64) (.var x) (.imm 1)) fun (r, ()) => .ret (.var r, ())⟩

/-- Function call invalidates cached `.X16`: reload after call must re-emit `add x16`. -/
meta def scrKillCallFn : Fn :=
  ⟨"scr_kill_call", [i64, i64, i64], [i64], fun _ _ (b, i, j, ()) =>
    .let_ (op2 (.shl i64) (.var i) (.imm 3)) fun (si, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var si)) fun (pi0, ()) =>
    .let_ (op2 (.add i64) (.var pi0) (.imm 5)) fun (p1, ()) =>
    .let_ (op2 (.shl i64) (.var j) (.imm 3)) fun (sj, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var sj)) fun (pj0, ()) =>
    .let_ (op2 (.add i64) (.var pj0) (.imm 5)) fun (p2, ()) =>
    .load i64 (.var p1) fun v1 =>
    .call "scr_callee" (as := [i64]) (bs := [i64]) (.var v1, ()) fun (c1, ()) =>
    .load i64 (.var p2) fun v2 =>
    .let_ (op2 (.add i64) (.var c1) (.var v2)) fun (r, ()) =>
    .ret (.var r, ())⟩

/-- Intervening store to an `.X16`-clobbering address `[q + k <<< 3 + 7]` overwrites cache. -/
meta def scrKillBigDispStoreFn : Fn :=
  ⟨"scr_kill_clobber_store", [i64, i64, i64, i64, i64], [i64], fun _ _ (b, i, j, q, k, ()) =>
    .let_ (op2 (.shl i64) (.var i) (.imm 3)) fun (si, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var si)) fun (pi0, ()) =>
    .let_ (op2 (.add i64) (.var pi0) (.imm 5)) fun (p1, ()) =>
    .let_ (op2 (.shl i64) (.var j) (.imm 3)) fun (sj, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var sj)) fun (pj0, ()) =>
    .let_ (op2 (.add i64) (.var pj0) (.imm 5)) fun (p2, ()) =>
    .let_ (op2 (.shl i64) (.var k) (.imm 3)) fun (sk, ()) =>
    .let_ (op2 (.add i64) (.var q) (.var sk)) fun (pk0, ()) =>
    .let_ (op2 (.add i64) (.var pk0) (.imm 7)) fun (pOther, ()) =>
    .load i64 (.var p1) fun v1 =>
    .store (t := i64) (.var v1) (.var pOther)
      (.load i64 (.var p2) fun v2 =>
       .let_ (op2 (.add i64) (.var v1) (.var v2)) fun (r, ()) =>
       .ret (.var r, ()))⟩

#guard armChk [scrIdxDispReuseFn, scrBaseDispReuseFn, scrStoreThenLoadFn,
  scrLeaZextReuseFn, scrCalleeFn, scrKillCallFn, scrKillBigDispStoreFn]
#guard countDirs isX16WriteDir (armCode [scrIdxDispReuseFn]) == 1 &&
  insnCount (armCode [scrIdxDispReuseFn]) < insnCount (codeWith armIsaNoScrAddr [scrIdxDispReuseFn])
#guard countDirs isX16WriteDir (armCode [scrBaseDispReuseFn]) == 1 &&
  insnCount (armCode [scrBaseDispReuseFn]) <
    insnCount (codeWith armIsaNoScrAddr [scrBaseDispReuseFn])
#guard countDirs isX16WriteDir (armCode [scrStoreThenLoadFn]) == 1 &&
  insnCount (armCode [scrStoreThenLoadFn]) <
    insnCount (codeWith armIsaNoScrAddr [scrStoreThenLoadFn])
#guard countDirs isX16WriteDir (armCode [scrLeaZextReuseFn]) == 1 &&
  insnCount (armCode [scrLeaZextReuseFn]) <
    insnCount (codeWith armIsaNoScrAddr [scrLeaZextReuseFn])
#guard countDirs isX16WriteDir (armCode [scrCalleeFn, scrKillCallFn]) == 2
#guard countDirs isX16WriteDir (armCode [scrKillBigDispStoreFn]) == 3

/-! ## 3. `OPT-13a`: `ldrsb` / `ldrsh` via `uxtw` (`armCmpMemZextIdx` & `cmpZeroMemZext`) -/

/-- Signed 8-bit compare on `[base + zext 32 64 idx]` emits `ldrsb [x, w, uxtw]` with `0` `sxtb`. -/
meta def ldrsbUxtwCmpFn : Fn :=
  ⟨"ldrsb_uxtw_cmp", [i64, i32], [i64], fun _ _ (b, i, ()) =>
    .let_ (op1 (.zext 32 64) (.var i)) fun (z, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var z)) fun (p, ()) =>
    .load i8 (.var p) fun v =>
    .let_ (op1 (.sext 8 64) (.var v)) fun (sv, ()) =>
    .let_ (op2 (.cmp .slt i64) (.var sv) (.imm 10)) fun (c, ()) =>
    .jnz (.var c) (.ret (.imm 1, ())) (.ret (.imm 0, ()))⟩

/-- Non-adjacent `load i8 [b + zext i] ... sext 8 64 -> cmp`: `opt3c` emits `ldrsb` (`0` `sxtb`),
strictly beating `armIsaNoOpt13` (`ldrb + sxtb`). -/
meta def ldrsbUxtwGapCmpFn : Fn :=
  ⟨"ldrsb_uxtw_gap_cmp", [i64, i32, i64], [i64], fun _ _ (b, i, aux, ()) =>
    .let_ (op1 (.zext 32 64) (.var i)) fun (z, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var z)) fun (p, ()) =>
    .load i8 (.var p) fun v =>
    .let_ (op2 (.add i64) (.var aux) (.imm 1)) fun (a1, ()) =>
    .let_ (op1 (.sext 8 64) (.var v)) fun (sv, ()) =>
    .let_ (op2 (.cmp .slt i64) (.var sv) (.imm 10)) fun (c, ()) =>
    .jnz (.var c) (.ret (.var a1, ())) (.ret (.imm 0, ()))⟩

/-- Signed zero-check `sext 8 64 (load i8 [b + zext i]) <s 0` triggers `cmpZeroMemZext`. -/
meta def ldrsbUxtwJnz0Fn : Fn :=
  ⟨"ldrsb_uxtw_jnz0", [i64, i32], [i64], fun _ _ (b, i, ()) =>
    .let_ (op1 (.zext 32 64) (.var i)) fun (z, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var z)) fun (p, ()) =>
    .load i8 (.var p) fun v =>
    .let_ (op1 (.sext 8 64) (.var v)) fun (sv, ()) =>
    .let_ (op2 (.cmp .slt i64) (.var sv) (.imm 0)) fun (c, ()) =>
    .jnz (.var c) (.ret (.imm 1, ())) (.ret (.imm 0, ()))⟩

/-- Unsigned 8-bit compare on `[base + zext idx]` emits `ldrb [x, w, uxtw]` (no `ldrsb`/`uxtb`). -/
meta def ldrbUxtwUnsignedFn : Fn :=
  ⟨"ldrb_uxtw_unsigned", [i64, i32], [i64], fun _ _ (b, i, ()) =>
    .let_ (op1 (.zext 32 64) (.var i)) fun (z, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var z)) fun (p, ()) =>
    .load i8 (.var p) fun v =>
    .let_ (op1 (.zext 8 64) (.var v)) fun (zv, ()) =>
    .let_ (op2 (.cmp .ult i64) (.var zv) (.imm 200)) fun (c, ()) =>
    .jnz (.var c) (.ret (.imm 1, ())) (.ret (.imm 0, ()))⟩

/-- Signed 16-bit compare on `[base + (zext idx) <<< 1]` emits `ldrsh [x, w, uxtw #1]`. -/
meta def ldrshUxtwCmpFn : Fn :=
  ⟨"ldrsh_uxtw_cmp", [i64, i32], [i64], fun _ _ (b, i, ()) =>
    .let_ (op1 (.zext 32 64) (.var i)) fun (z, ()) =>
    .let_ (op2 (.shl i64) (.var z) (.imm 1)) fun (sc, ()) =>
    .let_ (op2 (.add i64) (.var b) (.var sc)) fun (p, ()) =>
    .load i16 (.var p) fun v =>
    .let_ (op1 (.sext 16 64) (.var v)) fun (sv, ()) =>
    .let_ (op2 (.cmp .sge i64) (.var sv) (.imm (-5))) fun (c, ()) =>
    .jnz (.var c) (.ret (.imm 1, ())) (.ret (.imm 0, ()))⟩

#guard armChk [ldrsbUxtwCmpFn, ldrsbUxtwGapCmpFn, ldrsbUxtwJnz0Fn,
  ldrbUxtwUnsignedFn, ldrshUxtwCmpFn]
#guard countDirs isLdrsbUxtwDir (armCode [ldrsbUxtwCmpFn]) == 1 &&
  countDirs isSxtbDir (armCode [ldrsbUxtwCmpFn]) == 0
#guard countDirs isLdrsbUxtwDir (armCode [ldrsbUxtwGapCmpFn]) == 1 &&
  countDirs isSxtbDir (armCode [ldrsbUxtwGapCmpFn]) == 0 &&
  countDirs isSxtbDir (codeWith armIsaNoOpt13 [ldrsbUxtwGapCmpFn]) == 1 &&
  insnCount (armCode [ldrsbUxtwGapCmpFn]) < insnCount (codeWith armIsaNoOpt13 [ldrsbUxtwGapCmpFn])
#guard countDirs isLdrsbUxtwDir (armCode [ldrsbUxtwJnz0Fn]) == 1 &&
  countDirs isSxtbDir (armCode [ldrsbUxtwJnz0Fn]) == 0
#guard countDirs isLdrbUxtwDir (armCode [ldrbUxtwUnsignedFn]) == 1 &&
  countDirs isLdrsbUxtwDir (armCode [ldrbUxtwUnsignedFn]) == 0 &&
  countDirs isUbfmZext8Dir (armCode [ldrbUxtwUnsignedFn]) == 0 &&
  countDirs isSxtbDir (armCode [ldrbUxtwUnsignedFn]) == 0
#guard countDirs isLdrshUxtwDir (armCode [ldrshUxtwCmpFn]) == 1 &&
  countDirs isSxthDir (armCode [ldrshUxtwCmpFn]) == 0

/-! ## 4. `OPT-13b`: Range-Safe `sub` `uxtb`/`uxth` Elision & Edge Cases -/

/-- Exact `i8` `.ult` boundary (`c1 = 1, c2 = 254`, `255 <= 256`): elides `ubfm #0, #7`. -/
meta def subZext8ExactOkFn : Fn :=
  ⟨"sub_zext8_exact_ok", [(.bits 8)], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.sub (.bits 8)) (.var x) (.imm 1)) fun (y, ()) =>
    .let_ (op1 (.zext 8 64) (.var y)) fun (y64, ()) =>
    .let_ (op2 (.cmp .ult i64) (.var y64) (.imm 254)) fun (c, ()) =>
    .jnz (.var c) (.ret (.imm 1, ())) (.ret (.imm 0, ()))⟩

/-- Overflow boundary (`c1 = 2, c2 = 255`, `2 + 255 = 257 > 256`): MUST retain `ubfm #0, #7`. -/
meta def subZext8OverflowKeepFn : Fn :=
  ⟨"sub_zext8_overflow_keep", [(.bits 8)], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.sub (.bits 8)) (.var x) (.imm 2)) fun (y, ()) =>
    .let_ (op1 (.zext 8 64) (.var y)) fun (y64, ()) =>
    .let_ (op2 (.cmp .ult i64) (.var y64) (.imm 255)) fun (c, ()) =>
    .jnz (.var c) (.ret (.imm 1, ())) (.ret (.imm 0, ()))⟩

/-- Exact `.ule` overflow boundary (`c1 = 6, c2 = 250`, `6 + 250 = 256` not `< 256`):
keeps `ubfm`. -/
meta def subZext8UleKeepFn : Fn :=
  ⟨"sub_zext8_ule_keep", [(.bits 8)], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.sub (.bits 8)) (.var x) (.imm 6)) fun (y, ()) =>
    .let_ (op1 (.zext 8 64) (.var y)) fun (y64, ()) =>
    .let_ (op2 (.cmp .ule i64) (.var y64) (.imm 250)) fun (c, ()) =>
    .jnz (.var c) (.ret (.imm 1, ())) (.ret (.imm 0, ()))⟩

/-- Swapped imm-on-LHS (`10 <u zext 8 64 (x - 3)`): `3 + 10 = 13 < 256`, elides `ubfm #0, #7`. -/
meta def subZext8ImmLhsElideFn : Fn :=
  ⟨"sub_zext8_imm_lhs", [(.bits 8)], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.sub (.bits 8)) (.var x) (.imm 3)) fun (y, ()) =>
    .let_ (op1 (.zext 8 64) (.var y)) fun (y64, ()) =>
    .let_ (op2 (.cmp .ult i64) (.imm 10) (.var y64)) fun (c, ()) =>
    .jnz (.var c) (.ret (.imm 1, ())) (.ret (.imm 0, ()))⟩

/-- `i16` range-sub elision (`c1 = 10, c2 = 65500`, `65510 < 65536`): elides `ubfm #0, #15`. -/
meta def subZext16ElideFn : Fn :=
  ⟨"sub_zext16_elide", [(.bits 16)], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.sub (.bits 16)) (.var x) (.imm 10)) fun (y, ()) =>
    .let_ (op1 (.zext 16 64) (.var y)) fun (y64, ()) =>
    .let_ (op2 (.cmp .ult i64) (.var y64) (.imm 65500)) fun (c, ()) =>
    .jnz (.var c) (.ret (.imm 1, ())) (.ret (.imm 0, ()))⟩

/-- Signed compare (`sext 8 64` + `.slt`) on `x - 1` MUST preserve `sxtb` (`0` unsound elision). -/
meta def subSext8SignedKeepFn : Fn :=
  ⟨"sub_sext8_signed_keep", [(.bits 8)], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.sub (.bits 8)) (.var x) (.imm 1)) fun (y, ()) =>
    .let_ (op1 (.sext 8 64) (.var y)) fun (y64, ()) =>
    .let_ (op2 (.cmp .slt i64) (.var y64) (.imm 5)) fun (c, ()) =>
    .jnz (.var c) (.ret (.imm 1, ())) (.ret (.imm 0, ()))⟩

#guard armChk [subZext8ExactOkFn, subZext8OverflowKeepFn, subZext8UleKeepFn,
  subZext8ImmLhsElideFn, subZext16ElideFn, subSext8SignedKeepFn]
#guard countDirs isUbfmZext8Dir (armCode [subZext8ExactOkFn]) == 0 &&
  insnCount (armCode [subZext8ExactOkFn]) < insnCount (codeWith armIsaNoOpt13 [subZext8ExactOkFn])
#guard countDirs isUbfmZext8Dir (armCode [subZext8OverflowKeepFn]) >= 1
#guard countDirs isUbfmZext8Dir (armCode [subZext8UleKeepFn]) >= 1
#guard countDirs isUbfmZext8Dir (armCode [subZext8ImmLhsElideFn]) == 0 &&
  insnCount (armCode [subZext8ImmLhsElideFn]) <
    insnCount (codeWith armIsaNoOpt13 [subZext8ImmLhsElideFn])
#guard countDirs isUbfmZext16Dir (armCode [subZext16ElideFn]) == 0 &&
  insnCount (armCode [subZext16ElideFn]) < insnCount (codeWith armIsaNoOpt13 [subZext16ElideFn])
#guard countDirs isSxtbDir (armCode [subSext8SignedKeepFn]) == 1

end LeanQbeTest.T.Arm64Opt3b13Test
