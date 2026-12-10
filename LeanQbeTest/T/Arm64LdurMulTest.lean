/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Arm64.IselCorePure
import LeanQbe.T.Arm64.IselLemmas1
import LeanQbe.T.Arm64.IselLemmas2
import LeanQbe.T.Arm64.IselCcmpLemmas
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.Arm64.AsmV2.Encode
import LeanQbe.T.Arm64.AsmV2.Sound
import LeanQbe.T.Driver
import LeanQbe.T.Examples.LratBytesProg
import LeanQbe.Claims.Arm64.Compiler
import LeanQbeTest.T.Arm64DirPreds
import LeanQbeTest.T.RegaTestKit
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Arm64.IselCorePure
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.AsmV2.Encode
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Examples.LratBytesProg
meta import LeanQbeTest.T.Arm64DirPreds
meta import LeanQbeTest.T.RegaTestKit

/-!
# Arm64 `A2-CORE` Tests (`LDUR`/`STUR`, `mul 6/10/12`, `ccmp` Large-Imm, 3-Chunk Constants)

End-to-end compilation, `AsmV2` encode/decode round-trip, and `<= std3` soundness tests for:
1. Unscaled loads/stores (`LDUR`/`STUR`/`LDURB`/`STURB`/`LDURSB`/`LDURH`/`STURH`/`LDURSH`/
   `LDURSW`) for signed byte displacements in `-256..255` (and out-of-range fallback).
2. Constant multiply by `6`, `10`, `12` (`ADD_s + UBFM`) and `7` (`SUB_s + SUB`, `2^k - 1`) as
   `0`-`MADD` sequences (`mul 11` positive `MADD` control), plus LRAT `mul 10` elimination.
3. Large-immediate `ccmp` (`|imm| > 31`) via scratch `.X17` + `CCMP_reg`.
4. Staged 3-chunk 64-bit constant materialization (`armMovImm3Chunk?` / `armMovImm3I`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Arm64LdurMulTest

open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbeTest.T.RegaTestKit LeanQbeTest.T.Arm64DirPreds

/-! ## 1. Directive & Assembler Round-Trip Helpers -/

meta def isLdurAnyDir : Directive → Bool
  | .instr { operation := .LDUR .., .. }
  | .instr { operation := .LDURB .., .. }
  | .instr { operation := .LDURSB .., .. }
  | .instr { operation := .LDURH .., .. }
  | .instr { operation := .LDURSH .., .. }
  | .instr { operation := .LDURSW .., .. } => true
  | _ => false

meta def isSturAnyDir : Directive → Bool
  | .instr { operation := .STUR .., .. }
  | .instr { operation := .STURB .., .. }
  | .instr { operation := .STURH .., .. } => true
  | _ => false

meta def isMaddDir : Directive → Bool
  | .instr { operation := .MADD .., .. } => true
  | _ => false

meta def isCcmpRegDir : Directive → Bool
  | .instr { operation := .CCMP_reg .., .. } => true
  | _ => false

meta def asmRoundTripOk (dirs : List Directive) : Bool :=
  match assembleArm64 dirs with
  | .error _ => false
  | .ok blob =>
    let n := blob.codeEnd / 4
    (List.range n).all fun i => (decodeWord (readU32LE blob.bytes (4 * i))).isSome

/-! ## 2. `LDUR` / `STUR` Unscaled Displacement Tests (`-256..255`) -/

/-- Negative (`-8`, `-4`) and unaligned (`+3`) 64/32-bit loads & stores lower to `LDUR`/`STUR`. -/
def ldurStur6432Fn : Fn :=
  let m8 : BitVec 64 := BitVec.ofInt 64 (-8)
  let m4 : BitVec 64 := BitVec.ofInt 64 (-4)
  ⟨"ldur_stur_64_32", [i64, i64], [i64], fun _ _ (p, v, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm m8)) fun (p1, ()) =>
    .load i64 (.var p1) fun x =>
    .let_ (op2 (.add i64) (.var p) (.imm m4)) fun (p2, ()) =>
    .load i32 (.var p2) fun y =>
    .let_ (op2 (.add i64) (.var p) (.imm 3)) fun (p3, ()) =>
    .load i64 (.var p3) fun z =>
    .let_ (op1 (.zext 32 64) (.var y)) fun (yz, ()) =>
    .let_ (op2 (.add i64) (.var x) (.var yz)) fun (s1, ()) =>
    .let_ (op2 (.add i64) (.var s1) (.var z)) fun (s2, ()) =>
    .let_ (op2 (.add i64) (.var s2) (.var v)) fun (s3, ()) =>
    .store (t := i64) (.var s3) (.var p1) (
    .store (t := i32) (.var y) (.var p2) (
    .ret (.var s3, ())))⟩

/-- Subword negative (`-256`, `-2`, `-1`) and unaligned (`+1`) loads & stores emit
`LDURB`/`STURB`/`LDURH`/`STURH`. -/
def ldurSturSubwordFn : Fn :=
  let m256 : BitVec 64 := BitVec.ofInt 64 (-256)
  let m2 : BitVec 64 := BitVec.ofInt 64 (-2)
  let m1 : BitVec 64 := BitVec.ofInt 64 (-1)
  ⟨"ldur_stur_subword", [i64, i8, i16], [i64], fun _ _ (p, b, h, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm m256)) fun (pB, ()) =>
    .load i8 (.var pB) fun xb =>
    .let_ (op2 (.add i64) (.var p) (.imm m2)) fun (pH, ()) =>
    .load i16 (.var pH) fun xh =>
    .let_ (op2 (.add i64) (.var p) (.imm m1)) fun (pB2, ()) =>
    .store (t := i8) (.var b) (.var pB2) (
    .let_ (op2 (.add i64) (.var p) (.imm 1)) fun (pH2, ()) =>
    .store (t := i16) (.var h) (.var pH2) (
    .let_ (op1 (.zext 8 64) (.var xb)) fun (zb, ()) =>
    .let_ (op1 (.zext 16 64) (.var xh)) fun (zh, ()) =>
    .let_ (op2 (.add i64) (.var zb) (.var zh)) fun (s, ()) =>
    .ret (.var s, ())))⟩

/-- Sign-extending loads at negative displacements (`-1`, `-2`, `-4`) emit
`LDURSB`/`LDURSH`/`LDURSW`. -/
def ldurSextFn : Fn :=
  let m1 : BitVec 64 := BitVec.ofInt 64 (-1)
  let m2 : BitVec 64 := BitVec.ofInt 64 (-2)
  let m4 : BitVec 64 := BitVec.ofInt 64 (-4)
  ⟨"ldur_sext", [i64], [i64], fun _ _ (p, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm m1)) fun (p1, ()) =>
    .load i8 (.var p1) fun b =>
    .let_ (op1 (.sext 8 64) (.var b)) fun (sb, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm m2)) fun (p2, ()) =>
    .load i16 (.var p2) fun h =>
    .let_ (op1 (.sext 16 64) (.var h)) fun (sh, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm m4)) fun (p4, ()) =>
    .load i32 (.var p4) fun w =>
    .let_ (op1 (.sext 32 64) (.var w)) fun (sw, ()) =>
    .let_ (op2 (.add i64) (.var sb) (.var sh)) fun (s1, ()) =>
    .let_ (op2 (.add i64) (.var s1) (.var sw)) fun (s2, ()) =>
    .ret (.var s2, ())⟩

/-- Boundary out-of-range offsets (`-257` and unaligned `+257`) do NOT emit `LDUR`. -/
def ldurOorFn : Fn :=
  let m257 : BitVec 64 := BitVec.ofInt 64 (-257)
  ⟨"ldur_oor", [i64], [i64], fun _ _ (p, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm m257)) fun (p1, ()) =>
    .load i64 (.var p1) fun a =>
    .let_ (op2 (.add i64) (.var p) (.imm 257)) fun (p2, ()) =>
    .load i64 (.var p2) fun b =>
    .let_ (op2 (.add i64) (.var a) (.var b)) fun (s, ()) =>
    .ret (.var s, ())⟩

#guard armChk [ldurStur6432Fn, ldurSturSubwordFn, ldurSextFn, ldurOorFn]
#guard countDirs isLdurAnyDir (armCode [ldurStur6432Fn]) == 3
#guard countDirs isSturAnyDir (armCode [ldurStur6432Fn]) == 2
#guard asmRoundTripOk (armCode [ldurStur6432Fn])
#guard countDirs isLdurAnyDir (armCode [ldurSturSubwordFn]) == 2
#guard countDirs isSturAnyDir (armCode [ldurSturSubwordFn]) == 2
#guard asmRoundTripOk (armCode [ldurSturSubwordFn])
#guard countDirs isLdurAnyDir (armCode [ldurSextFn]) == 3
#guard asmRoundTripOk (armCode [ldurSextFn])
#guard countDirs isLdurAnyDir (armCode [ldurOorFn]) == 0
#guard asmRoundTripOk (armCode [ldurOorFn])

/-! ## 3. Kernel `AsmV2` Encode/Decode Round-Trip Witnesses (`LDUR*`/`STUR*`) -/

private def uAddr (off : Int) : UnscaledAddrExpr :=
  { base := .low (.reg .X1) .W64, imm := Int64.ofInt off }

/-- Constructive `<= std3` `AsmV2` encode/decode + `ArmMatchesKraken` witness for `LDUR` (`-8`). -/
theorem ldur64_asmV2_roundtrip :
    let ins : Instr := ⟨.W64, .LDUR (.low (.reg .X0) .W64) (uAddr (-8))⟩
    let rLbl : String → Except String Int := fun _ => .error "none"
    let rPool : ConstExpr → Except String Int := fun _ => .error "none"
    ∃ w, encodeInstr rLbl rPool ins = .ok w ∧
      ∃ dec, decodeWord w = some dec ∧
        dec.encId = "LDUR_64_ldst_unscaled" ∧
        ArmMatchesKraken dec ins 0 (fun _ => none) (fun _ => none) := by
  let ins : Instr := ⟨.W64, .LDUR (.low (.reg .X0) .W64) (uAddr (-8))⟩
  let rLbl : String → Except String Int := fun _ => .error "none"
  let rPool : ConstExpr → Except String Int := fun _ => .error "none"
  have henc : encodeInstr rLbl rPool ins = .ok 0xf85f8020#32 := rfl
  have ⟨dec, hdec, hm⟩ := encodeInstr_sound rLbl rPool 0 (fun _ => none) (fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) ins 0xf85f8020#32 henc
  have h0 : decodeWord 0xf85f8020#32 =
      some { encId := "LDUR_64_ldst_unscaled", op := .ldur, width := .W64,
             vals := [(.imm9, 504), (.rn, 1), (.rt, 0)] } := rfl
  refine ⟨0xf85f8020#32, henc, dec, hdec, ?_, hm⟩
  rw [h0] at hdec; cases hdec; rfl

/-- Constructive `<= std3` `AsmV2` encode/decode + `ArmMatchesKraken` witness for `STUR` (-256). -/
theorem stur64_asmV2_roundtrip :
    let ins : Instr := ⟨.W64, .STUR (.low (.reg .X0) .W64) (uAddr (-256))⟩
    let rLbl : String → Except String Int := fun _ => .error "none"
    let rPool : ConstExpr → Except String Int := fun _ => .error "none"
    ∃ w, encodeInstr rLbl rPool ins = .ok w ∧
      ∃ dec, decodeWord w = some dec ∧
        dec.encId = "STUR_64_ldst_unscaled" ∧
        ArmMatchesKraken dec ins 0 (fun _ => none) (fun _ => none) := by
  let ins : Instr := ⟨.W64, .STUR (.low (.reg .X0) .W64) (uAddr (-256))⟩
  let rLbl : String → Except String Int := fun _ => .error "none"
  let rPool : ConstExpr → Except String Int := fun _ => .error "none"
  have henc : encodeInstr rLbl rPool ins = .ok 0xf8100020#32 := rfl
  have ⟨dec, hdec, hm⟩ := encodeInstr_sound rLbl rPool 0 (fun _ => none) (fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) ins 0xf8100020#32 henc
  have h0 : decodeWord 0xf8100020#32 =
      some { encId := "STUR_64_ldst_unscaled", op := .stur, width := .W64,
             vals := [(.imm9, 256), (.rn, 1), (.rt, 0)] } := rfl
  refine ⟨0xf8100020#32, henc, dec, hdec, ?_, hm⟩
  rw [h0] at hdec; cases hdec; rfl

/-! ## 4. `mul` by `6`, `10`, `12`, `7` as Shift-Add/Sub (`0 MADD`) vs `mul 11` (`1 MADD`) -/

def mul6Fn : Fn :=
  ⟨"mul6_64", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.mul i64) (.var x) (.imm 6)) fun (r, ()) => .ret (.var r, ())⟩

def mul10Fn : Fn :=
  ⟨"mul10_64", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.mul i64) (.var x) (.imm 10)) fun (r, ()) => .ret (.var r, ())⟩

def mul12Fn : Fn :=
  ⟨"mul12_64", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.mul i64) (.var x) (.imm 12)) fun (r, ()) => .ret (.var r, ())⟩

def mul10W32Fn : Fn :=
  ⟨"mul10_32", [i32], [i32], fun _ _ (x, ()) =>
    .let_ (op2 (.mul i32) (.var x) (.imm 10)) fun (r, ()) => .ret (.var r, ())⟩

def mul7CtrlFn : Fn :=
  ⟨"mul7_64", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.mul i64) (.var x) (.imm 7)) fun (r, ()) => .ret (.var r, ())⟩

def mul11CtrlFn : Fn :=
  ⟨"mul11_64", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.mul i64) (.var x) (.imm 11)) fun (r, ()) => .ret (.var r, ())⟩

#guard armChk [mul6Fn, mul10Fn, mul12Fn, mul10W32Fn, mul7CtrlFn, mul11CtrlFn]
#guard countDirs isMaddDir (armCode [mul6Fn]) == 0
#guard countDirs isMaddDir (armCode [mul10Fn]) == 0
#guard countDirs isMaddDir (armCode [mul12Fn]) == 0
#guard countDirs isMaddDir (armCode [mul10W32Fn]) == 0
#guard countDirs isMaddDir (armCode [mul7CtrlFn]) == 0
#guard countDirs isSubZrDir (armCode [mul7CtrlFn]) == 1
#guard countDirs isMaddDir (armCode [mul11CtrlFn]) == 1
#guard asmRoundTripOk (armCode [mul6Fn, mul10Fn, mul12Fn, mul10W32Fn, mul7CtrlFn, mul11CtrlFn])

-- Real LRAT decimal parser (`lratBytesFns`) eliminates ALL `MADD` (`mul 10`) instructions.
#guard match Driver.compileFns armIsa armLegalTarget Examples.LratBytes.lratBytesFns with
  | .ok ds => countDirs isMaddDir ds == 0 && asmRoundTripOk ds
  | .error _ => false

/-! ## 5. Large-Immediate `ccmp` (`|imm| > 31`) & Staged 3-Chunk Constants -/

/-- Guarded short-circuit `||` whose shared `lblTrue` arm loads from `p` (`> 2` ops, so neither
`IfOpt` nor `TailDup` eliminates the join) and exercises multi-chunk `0x12345` `CCMP_reg`. -/
def ccmpMultiChunkImmFn : Fn :=
  ⟨"ccmp_multi_chunk", [i64, i64, i64], [i64], fun _ _ (a, b, p, ()) =>
    .group (sig := [[]])
      (fun (lblTrue, ()) => .cons (ts := []) (fun () =>
        .load i64 (.var p) fun v =>
        .let_ (op2 (.add i64) (.var v) (.imm 1)) fun (v1, ()) =>
        .let_ (op2 (.xor i64) (.var v1) (.var b)) fun (v2, ()) =>
        .ret (.var v2, ())) .nil)
      (fun (lblTrue, ()) =>
        .let_ (op2 (.cmp .eq i64) (.var a) (.imm 5)) fun (c1, ()) =>
        .jnz (.var c1)
          (.jump lblTrue ())
          (.let_ (op2 (.cmp .eq i64) (.var b) (.imm 0x12345)) fun (c2, ()) =>
           .jnz (.var c2)
             (.jump lblTrue ())
             (.ret (.imm (0 : BitVec 64), ()))))⟩

#guard armChk [ccmpMultiChunkImmFn]
#guard countDirs isCcmpRegDir (armCode [ccmpMultiChunkImmFn]) == 1
#guard asmRoundTripOk (armCode [ccmpMultiChunkImmFn])

#guard (armMovImm3Chunk? .X0 0x0000123456789abc#64).map List.length == some 3
#guard (armMovImm3Chunk? .X0 (~~~0x0000123456789abc#64)).map List.length == some 3
#guard asmRoundTripOk (emitClean (armMovImm3I .X0 0x0000123456789abc#64))
#guard asmRoundTripOk (emitClean (armMovImm3I .X0 (~~~0x0000123456789abc#64)))

/-! ## 6. Axiom Audit (`<= std3`) -/

#assert_std3 LeanQbe.T.Arm64.armLoadDir_wp
#assert_std3 LeanQbe.T.Arm64.armStoreDir_wp
#assert_std3 LeanQbe.T.Arm64.armLoadSextDir_wp
#assert_std3 LeanQbe.T.Arm64.armMovImm3_wp
#assert_std3 LeanQbe.T.Arm64.armMovImm3I_isPure
#assert_std3 LeanQbe.T.Arm64.armMovImm3I_noPair
#assert_std3 LeanQbe.T.Arm64.armCcmp_spec
#assert_std3 LeanQbe.T.Arm64.AsmV2.encodeInstr_sound
#assert_std3 LeanQbe.T.Arm64.AsmV2.assembleArm64_sound
#assert_std3 LeanQbe.Claims.Arm64.Compiler.compile_arm64_sound

end LeanQbeTest.T.Arm64LdurMulTest
