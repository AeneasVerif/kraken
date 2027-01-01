module

import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.Arm64.IselPairLemmas5
import LeanQbe.T.Arm64.AsmV2.Encode
import LeanQbe.T.MainLemmas
import LeanQbe.T.Driver
import LeanQbeTest.T.Arm64DirPreds
import LeanQbeTest.T.RegaTestKit
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.AsmV2.Encode
meta import LeanQbe.T.MainLemmas
meta import LeanQbe.T.Driver
meta import LeanQbeTest.T.Arm64DirPreds
meta import LeanQbeTest.T.RegaTestKit

/-!
# Wave-8 PR-W8-3 Tests: `Spill*` & `Arm64/IselPair` Peepholes

Focused unit and end-to-end tests covering PR-W8-3:
1. `Arm64/IselPair.selfOrrStep?` 64->32 narrowing (`CSINC`/`CSEL`/`CSINV`/`CSNEG`, `ORR_s` `MOV`,
   `UBFM` `LSL`) and redundant `UBFM xD, xD, #0, #imms` elision (`MOVZ`, `CSET`, `ORR_s` `MOV`,
   `LDRB`, `LDRH`), with `AsmV2.assembleArm64` verification.
2. `Arm64/IselPair.pairDupUbfmAdd?`: folds duplicate `UBFM` + `ADD_e` across an independent
   register-indexed load (`kitten_propagate` watch-header pattern), with `AsmV2` roundtrip.
3. `SpillRemat` call-arg `base + constDisp` rematerialization (`rematBkExtraCost` `u.isTerm`).
4. `SpillW62.hoistLoopConsts` `prefersRegImm` fix (`1 << x` hoisted out of loop).
5. Axiom audit (`<= std3`): `selfOrrStep_effects_iff`, `pairBlock_effects_iff`,
   `lowerFn_pair_correct`, `armTarget`, `armLabelClean`, `compile_sound`.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.Arm64Wave8SpillPairBfxilTest

open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbeTest.T.RegaTestKit LeanQbeTest.T.Arm64DirPreds

meta def asmOkDirs (ds : List Directive) : Bool :=
  (assembleArm64 ds {}).isOk

meta def chkAndAsm (fs : List Fn) : Bool :=
  armChk fs && fs.all armFlatParityCheck && asmOkDirs (armCode fs)

/-! ## 1. `Arm64/IselPair.selfOrrStep?` Narrowing & `UBFM` Elision -/

meta def sampleSelfMov32 (d : XReg) : Directive := mkSelfMov32 d
meta def sampleSelfUbfm8 (d : XReg) : Directive := mkSelfUbfm64 d 7

meta def sampleCsinc64 : Directive :=
  .instr ⟨.W64, .CSINC (.low (.reg .X0) .W64) (.low (.reg .X1) .W64) (.low (.reg .X1) .W64) .LS⟩

meta def sampleCset64 : Directive :=
  .instr ⟨.W64, .CSINC (.low (.reg .X0) .W64) (.low .XZR .W64) (.low .XZR .W64) .HS⟩

meta def sampleMov64 : Directive :=
  .instr ⟨.W64, .ORR_s (.low (.reg .X0) .W64) (.low .XZR .W64)
    { reg := .low (.reg .X3) .W64, amount := 0, shift := .LSL }⟩

meta def sampleLsl64 : Directive :=
  .instr ⟨.W64, .UBFM (.low (.reg .X0) .W64) (.low (.reg .X2) .W64) 63 62⟩

meta def sampleMovz1 : Directive :=
  .instr ⟨.W64, .MOVZ (.low (.reg .X0) .W64) (.int64 1) .LSL0⟩

meta def sampleLdrb0 : Directive :=
  .instr ⟨.W32, .LDRB (.low (.reg .X0) .W32)
    { base := .low (.reg .X1) .W64, off := .imm { imm := .int64 0, index := none } }⟩

#guard match selfOrrStep? sampleCsinc64 (sampleSelfMov32 .X0) with
  | some dp@(.instr ⟨.W32, .CSINC ..⟩) => asmOkDirs [dp]
  | _ => false

#guard match selfOrrStep? sampleCset64 (sampleSelfUbfm8 .X0) with
  | some dp => dp == sampleCset64 && asmOkDirs [dp]
  | none => false

#guard match selfOrrStep? sampleMov64 (sampleSelfMov32 .X0) with
  | some dp@(.instr ⟨.W32, .ORR_s ..⟩) => asmOkDirs [dp]
  | _ => false

#guard match selfOrrStep? sampleMov64 (sampleSelfUbfm8 .X0) with
  | some dp@(.instr ⟨.W64, .UBFM (.low (.reg .X0) .W64) (.low (.reg .X3) .W64) 0 7⟩) =>
    asmOkDirs [dp]
  | _ => false

#guard match selfOrrStep? sampleLsl64 (sampleSelfMov32 .X0) with
  | some dp@(.instr ⟨.W32, .UBFM (.low (.reg .X0) .W32) (.low (.reg .X2) .W32) 31 30⟩) =>
    asmOkDirs [dp]
  | _ => false

#guard match selfOrrStep? sampleMovz1 (sampleSelfUbfm8 .X0) with
  | some dp => dp == sampleMovz1 && asmOkDirs [dp]
  | none => false

#guard match selfOrrStep? sampleLdrb0 (sampleSelfUbfm8 .X0) with
  | some dp => dp == sampleLdrb0 && asmOkDirs [dp]
  | none => false

/-! ## 2. `Arm64/IselPair.pairDupUbfmAdd?` (`kitten_propagate` Watch Header) -/

meta def sampleKittenWatchHdr : List Directive :=
  [ .instr ⟨.W32, .UBFM (.low (.reg .X0) .W32) (.low (.reg .X21) .W32) 31 30⟩
  , .instr ⟨.W32, .LDR (.low (.reg .X19) .W32) (.addr (mkIndexedAddr .X20 .X0 true .E2))⟩
  , .instr ⟨.W32, .UBFM (.low (.reg .X8) .W32) (.low (.reg .X21) .W32) 31 30⟩
  , .instr ⟨.W32, .ADD_e (.low (.reg .X8) .W32) (.low (.reg .X8) .W32)
      (.imm { imm := .int64 1, shift := .S0 })⟩
  , .instr ⟨.W32, .LDR (.low (.reg .X3) .W32) (.addr (mkIndexedAddr .X20 .X8 true .E2))⟩ ]

#guard match pairDupUbfmAdd? sampleKittenWatchHdr with
  | some out =>
    out.length == 4 &&
    pairDirs sampleKittenWatchHdr == out &&
    asmOkDirs out
  | none => false

/-! ## 3. End-to-End `SpillRemat` Call-Arg Remat & `SpillW62` Loop `1 << x` Hoist -/

def leafSinkFn : Fn :=
  ⟨"w8_leaf_sink", [i64, i64], [i64], fun _ _ (p, q, ()) =>
    .let_ (op2 (.add i64) (.var p) (.var q)) fun (s, ()) =>
    .ret (.var s, ())⟩

def callArgRematFn : Fn :=
  ⟨"w8_call_arg_remat", [i64], [i64], fun _ _ (base, ()) =>
    .let_ (op2 (.add i64) (.var base) (.imm 0x80#64)) fun (p1, ()) =>
    .let_ (op2 (.add i64) (.var base) (.imm 0x100#64)) fun (p2, ()) =>
    .let_ (op2 (.add i64) (.var base) (.imm 0x180#64)) fun (p3, ()) =>
    .call (as := [i64, i64]) (bs := [i64]) "w8_leaf_sink" (.var p1, .var p2, ()) fun (r1, ()) =>
    .call (as := [i64, i64]) (bs := [i64]) "w8_leaf_sink" (.var p2, .var p3, ()) fun (r2, ()) =>
    .call (as := [i64, i64]) (bs := [i64]) "w8_leaf_sink" (.var p1, .var p3, ()) fun (r3, ()) =>
    .let_ (op2 (.add i64) (.var r1) (.var r2)) fun (s1, ()) =>
    .let_ (op2 (.add i64) (.var s1) (.var r3)) fun (s2, ()) =>
    .ret (.var s2, ())⟩

def hoistShl1LoopFn : Fn :=
  ⟨"w8_hoist_shl1_loop", [i64, i64], [i64], fun _ _ (p, n, ()) =>
    .group (sig := [[i64, i64]])
      (fun (lp, ()) =>
        .cons (fun (i, acc, ()) =>
          .let_ (op2 (.shl i64) (.imm 3#64) (.var i)) fun (sh, ()) =>
          .let_ (op2 (.xor i64) (.var acc) (.var sh)) fun (acc1, ()) =>
          .let_ (op2 (.add i64) (.var i) (.imm 1#64)) fun (i1, ()) =>
          .let_ (op2 (.cmp .ult i64) (.var i1) (.var n)) fun (c, ()) =>
          .jnz (.var c) (.jump lp (.var i1, .var acc1, ())) (.ret (.var acc1, ())))
        .nil)
      fun (lp, ()) =>
        .jump lp (.imm 0#64, .var p, ())⟩

#guard chkAndAsm [leafSinkFn, callArgRematFn]
#guard chkAndAsm [hoistShl1LoopFn]

/-! ## 4. Axiom Audit (`<= std3` only) -/

#assert_std3 LeanQbe.T.Arm64.selfOrrStep_effects_iff
#assert_std3 LeanQbe.T.Arm64.pairBlock_effects_iff
#assert_std3 LeanQbe.T.Arm64.lowerFn_pair_correct
#assert_std3 LeanQbe.T.Arm64.armTarget
#assert_std3 LeanQbe.T.Arm64.armLabelClean
#assert_std3 LeanQbe.T.compile_sound

end LeanQbeTest.T.Arm64Wave8SpillPairBfxilTest

end
