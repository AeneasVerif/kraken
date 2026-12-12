/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Arm64.IselCore
import LeanQbe.T.Arm64.Isel
import LeanQbe.T.Arm64.IselFlagHooks
import LeanQbe.T.Arm64.IselLemmas4
import LeanQbe.T.Arm64.AsmV2.ElfLower
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.MainFlat
import LeanQbe.T.Driver
import LeanQbeTest.T.KissatSrcCorpusCommon
import LeanQbeTest.T.Arm64DirPreds
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Arm64.IselCore
meta import LeanQbe.T.Arm64.Isel
meta import LeanQbe.T.Arm64.IselFlagHooks
meta import LeanQbe.T.Arm64.AsmV2.ElfLower
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.Driver
meta import LeanQbeTest.T.KissatSrcCorpusCommon
meta import LeanQbeTest.T.Arm64DirPreds

/-!
# AArch64 Wave-3 PR-A8 Extended-Reg / Bitfield / Strength-Reduce / CBZ-TBZ Isel Tests

Verifies:
1. 4 KiB page-aligned displacement anchoring (`armPageAnchor?`, `armSetupAddrScr2` cache hit/miss).
2. Generalized constant-multiply strength reduction (`armMulNegPow2?`, `armMulOneMinusPow2?`,
   `armMulPow2Minus1?`, popcount-2 `armMulShiftAdd?`, `armMulRegImmScrIns`, `armPreferRegImm`).
3. Logical immediate fast paths (`0`/`~~~0` -> `MOV`/`ORR`/`ORN`, 8/16-bit repeated logical imms).
4. Narrow 8/16-bit immediate shifts (`UBFM`/`SBFM`), zero-shift `ORR_s`, and narrow rotates.
5. Unsigned power-of-2 range comparisons (`UBFM`/`ADDS_s`/`ANDS_i+CSET`) & narrow `SUBS_e` compares.
6. Flag-free `UBFM`/`SBFM` `select` on `.gpr` booleans (`armSelectBoolGprFast?`).
7. Carry/borrow `addc`/`subb` (`xzr`, `ADDS_e`/`SUBS_e` imm12, `LSL #31` borrow-in).
8. Single-bit `armTestOpIns` (`UBFM`/`ANDS_i`) and `armTestJccIns` (`TBZ`/`TBNZ`/`CBZ`/`CBNZ`).
9. `Arm64.AsmV2` `encodeInstr`/`decodeWord` soundness roundtrip theorems (`<= std3`) and
   end-to-end compilation + `lowerDirectives` + `decodeWord` verification on A8 stress functions
   and Kissat `Src` core.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.Arm64A8IselExtTest

open Lean Meta
open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbeTest.T.Arm64DirPreds

/-! ## 1. 4 KiB Page-Aligned Displacement Anchoring -/

#guard armPageAnchor? 8 (Int64.ofInt 50000) == some (BitVec.ofNat 64 49152, Int64.ofNat 848)
#guard armPageAnchor? 8 (Int64.ofInt (-50000)) == some (-(BitVec.ofNat 64 53248), Int64.ofNat 3248)
#guard armPageAnchor? 8 (Int64.ofInt 50003) == none
#guard armPageAnchor? 0 (Int64.ofInt 50000) == none

#guard
  let (ins1, _, _, sa1) := armSetupAddrScr2 [] none 8 (.baseDisp (.reg .X1) (Int64.ofInt 50000))
  let (ins2, _, _, sa2) := armSetupAddrScr2 [] sa1 8 (.baseDisp (.reg .X1) (Int64.ofInt 50008))
  ins1.length == 1 && ins2.isEmpty && sa1 == sa2 &&
    sa1 == some (.baseDisp (.reg .X1) (BitVec.ofNat 64 49152))

/-! ## 2. Strength-Reduced Constant Multiplication -/

#guard armMulNegPow2? (-(1#64 <<< 3)) == some 3
#guard armMulOneMinusPow2? (1#64 - (1#64 <<< 4)) == some 4
#guard armMulPow2Minus1? ((1#64 <<< 5) - 1#64) == some 5
#guard armMulPow2Minus1? (1#64) == none
#guard armMulShiftAdd? (18#64) == some (3, 1)
#guard armMulShiftAdd? (24#64) == some (1, 3)
#guard armMulShiftAdd? (40#64) == some (2, 3)
#guard armMulShiftAdd? (48#64) == some (1, 4)

#guard (armMulRegImmIns .W64 .X0 .X1 (-(1#64 <<< 3))).length == 1
#guard (armMulRegImmIns .W64 .X0 .X1 (1#64 - (1#64 <<< 4))).length == 1
#guard (armMulRegImmIns .W64 .X0 .X1 (24#64)).length == 2
#guard (armMulRegImmIns .W64 .X0 .X1 (31#64)).length == 2
#guard armPreferRegImm (.mul (.bits 64)) 64 (-(1#64 <<< 3)) == false
#guard armPreferRegImm (.mul (.bits 64)) 64 (1#64 - (1#64 <<< 4)) == false
#guard armPreferRegImm (.mul (.bits 64)) 64 (10#64) == false
#guard armPreferRegImm (.udiv 64) 64 7#64 == true

/-! ## 3. Logical Immediate Fast Paths (`0`, `~~~0`, 8/16-bit Repeated Elements) -/

#guard
  match armBinOpScrIns [] .and 64 (.gpr (.reg .X1)) (.imm 0#64) .X0 with
  | some (ins, cl, _) => ins.length == 1 && cl == maskNone
  | none => false

#guard
  match armBinOpScrIns [] .xor 64 (.gpr (.reg .X1)) (.imm (~~~0#64)) .X0 with
  | some ([⟨.W64, .ORN_s ..⟩], cl, _) => cl == maskNone
  | _ => false

#guard
  match armBinOpScrIns [] .and 8 (.gpr (.reg .X1)) (.imm (0x55#8)) .X0 with
  | some ([⟨.W32, .AND_i ..⟩], cl, _) => cl == maskNone
  | _ => false

#guard
  match armBinOpScrIns [] .or 16 (.imm (0x0F0F#16)) (.gpr (.reg .X1)) .X0 with
  | some ([⟨.W32, .ORR_i ..⟩], cl, _) => cl == maskNone
  | _ => false

#guard armPreferRegImm (.and (.bits 8)) 8 0x55#64 == false
#guard armPreferRegImm (.xor (.bits 64)) 64 (~~~0#64) == false

/-! ## 4. Narrow 8/16-Bit Shifts (`UBFM`/`SBFM`), Zero-Shift, and Narrow Rotates -/

#guard
  match armShiftOpIns .shl 32 (.gpr (.reg .X1)) (.imm 0#32) .X0 with
  | some ([⟨.W32, .ORR_s ..⟩], cl) => cl == maskNone
  | _ => false

#guard
  match armShiftOpIns .lshr 8 (.gpr (.reg .X1)) (.imm 3#8) .X0 with
  | some ([⟨.W32, .UBFM _ _ 3 7⟩], cl) => cl == maskNone
  | _ => false

#guard
  match armShiftOpIns .ashr 16 (.gpr (.reg .X1)) (.imm 5#16) .X0 with
  | some ([⟨.W32, .SBFM _ _ 5 15⟩], cl) => cl == maskNone
  | _ => false

#guard
  match armShiftOpIns .shl 8 (.gpr (.reg .X1)) (.imm 2#8) .X0 with
  | some ([⟨.W32, .UBFM _ _ 30 29⟩], cl) => cl == maskNone
  | _ => false

#guard
  match armRotOpIns false 8 (.gpr (.reg .X1)) (.imm 3#8) .X0 with
  | some ([_, _, ⟨.W32, .UBFM _ _ 3 10⟩], cl) => cl == maskNone
  | _ => false

#guard
  match armRotOpIns true 16 (.gpr (.reg .X1)) (.imm 0#16) .X0 with
  | some ([⟨.W32, .ORR_s ..⟩], cl) => cl == maskNone
  | _ => false

/-! ## 5. Unsigned Power-of-2 Comparisons & Narrow Extended-Reg Compares -/

#guard armCmpRangeMask? .ult (0x1000000#64) == some (24, true)
#guard armCmpRangeMask? .uge (0x1000000#64) == some (24, false)
#guard armCmpRangeMask? .ule (0xFFFFFF#64) == some (24, true)
#guard armCmpRangeMask? .ugt (0xFFFFFF#64) == some (24, false)

#guard
  match armCmpOpScrIns [] .uge 64 (.gpr (.reg .X1)) (.imm (1#64 <<< 63)) (.gpr (.reg .X0)) with
  | some ([⟨.W64, .UBFM _ _ 63 63⟩], cl, _) => cl == maskNone
  | _ => false

#guard
  match armCmpOpScrIns [] .ult 32 (.gpr (.reg .X1)) (.imm (1#32 <<< 31)) (.flag .cc) with
  | some ([⟨.W32, .ADDS_s ..⟩], cl, _) => cl == maskNZCV
  | _ => false

#guard
  match armCmpOpScrIns [] .ult 64 (.gpr (.reg .X1)) (.imm (0x1000000#64)) (.gpr (.reg .X0)) with
  | some ([⟨.W64, .ANDS_i ..⟩, ⟨.W64, .CSINC ..⟩], cl, _) => cl == maskNZCV
  | _ => false

#guard
  match armCmpOpScrIns [] .ult 8 (.gpr (.reg .X1)) (.gpr (.reg .X2)) (.flag .cc) with
  | some ([⟨.W32, .UBFM ..⟩, ⟨.W32, .SUBS_e ..⟩], cl, _) => cl == maskNZCV
  | _ => false

#guard armCmpPow2Special .uge 64 (1#64 <<< 63) (.gpr (.reg .X0)) == true
#guard armPreferRegImm (.cmp .uge (.bits 64) .bool rfl) 64 (1#64 <<< 63) == false

/-! ## 6. Flag-Free Bitfield `select` on `.gpr` Booleans -/

#guard
  match armSelectOpScrIns [] 64 (.gpr (.reg .X1)) (.imm (1#64 <<< 4)) (.imm 0#64) .X0 with
  | some ([⟨.W64, .UBFM _ _ 60 0⟩], cl, _) => cl == maskNone
  | _ => false

#guard
  match armSelectOpScrIns [] 32 (.gpr (.reg .X1)) (.imm (-(1#32 <<< 3))) (.imm 0#32) .X0 with
  | some ([⟨.W32, .SBFM _ _ 29 0⟩], cl, _) => cl == maskNone
  | _ => false

#guard
  match armSelectOpScrIns [] 64 (.gpr (.reg .X1)) (.imm 0#64) (.imm (1#64 <<< 5)) .X0 with
  | some ([⟨.W32, .EOR_i ..⟩, ⟨.W64, .UBFM _ _ 59 0⟩], cl, _) => cl == maskNone
  | _ => false

/-! ## 7. Carry/Borrow `addc`/`subb` Fast Paths -/

#guard
  match armAddcOpIns 64 (.gpr (.reg .X1)) (.imm 0#64) (.flag .cs) .X0 (.flag .cs) .default with
  | some ([⟨.W64, .ADCS _ _ (.low .XZR .W64)⟩], cl) => cl == maskNZCV
  | _ => false

#guard
  match armAddcOpIns 64 (.gpr (.reg .X1)) (.imm 42#64) (.imm false) .X0 (.flag .cs) .default with
  | some ([⟨.W64, .ADDS_e ..⟩], cl) => cl == maskNZCV
  | _ => false

#guard
  match armAddcOpIns 64 (.gpr (.reg .X1)) (.imm 0#64) (.imm true) .X0 (.flag .cs) .default with
  | some ([⟨.W64, .ADDS_e ..⟩], cl) => cl == maskNZCV
  | _ => false

#guard
  match armSubbOpIns 64 (.gpr (.reg .X1)) (.imm 0#64) (.gpr (.reg .X2))
      .X0 (.flag .cc) .default with
  | some ([⟨.W32, .AND_i ..⟩, ⟨.W64, .SUBS_s ..⟩], cl) => cl == maskNZCV
  | _ => false

#guard
  match armSubbOpIns 64 (.gpr (.reg .X1)) (.gpr (.reg .X2)) (.gpr (.reg .X3))
      .X0 (.flag .cc) .default with
  | some ([⟨.W32, .SUBS_s _ _ { amount := 31, shift := .LSL, .. }⟩, ⟨.W64, .SBCS ..⟩], cl) =>
    cl == maskNZCV
  | _ => false

/-! ## 8. Single-Bit `armTestOpIns`, `armTestJccIns`, & `armZeroExtOp` -/

#guard
  match armTestOpIns 64 true (.gpr (.reg .X1)) (.imm (1#64 <<< 7)) (.gpr (.reg .X0)) with
  | some ([⟨.W64, .UBFM _ _ 7 7⟩], cl) => cl == maskNone
  | _ => false

#guard
  match armTestOpIns 32 true (.gpr (.reg .X1)) (.imm 1#32) (.gpr (.reg .X0)) with
  | some ([⟨.W32, .ANDS_i ..⟩], cl) => cl == maskNZCV
  | _ => false

#guard
  match armTestJccIns true 64 (.reg .X1) (1#64 <<< 5) "L1" with
  | some ([⟨.W64, .TBNZ _ 5 _⟩], cl) => cl == maskNone
  | _ => false

#guard
  match armTestJccIns false 64 (.reg .X1) (BitVec.ofNat 64 0xFFFFFFFF) "L1" with
  | some ([⟨.W32, .CBZ ..⟩], cl) => cl == maskNone
  | _ => false

#guard
  match armTestJccIns true 64 (.reg .X1) (~~~0#64) "L1" with
  | some ([⟨.W64, .CBNZ ..⟩], cl) => cl == maskNone
  | _ => false

#guard armZeroExtOp (.lshr (.bits 8)) (.gpr (.reg .X1), .imm 2#8, ()) (.gpr (.reg .X0), ()) == true
#guard armZeroExtOp (.and (.bits 8)) (.gpr (.reg .X1), .imm 0x0F#8, ())
  (.gpr (.reg .X0), ()) == true
#guard armZeroExtOp (.and .bool) (.gpr (.reg .X1), .imm false, ()) (.gpr (.reg .X0), ()) == true

/-! ## 9. `Arm64.AsmV2` `encodeInstr` / `decodeWord` Soundness Roundtrips (`<= std3`) -/

private def rNoneLbl : String → Except String Int := fun _ => .error "none"
private def rLbl0 : String → Except String Int := fun _ => .ok 0
private def rNonePool : ConstExpr → Except String Int := fun _ => .error "none"

private def gpr (w : RegWidth) (r : XReg) : RegOrZr w := .low (.reg r) w
private def baseReg (r : XReg) : RegOrSp .W64 := .low (.reg r) .W64

private def samplePageAnchorAdd : Instr :=
  ⟨.W64, .ADD_e (baseReg .X16) (baseReg .X1) (.imm { imm := .int64 12, shift := .S12 })⟩

private def sampleSubShiftNegPow2 : Instr :=
  ⟨.W64, .SUB_s (gpr .W64 .X0) (.low .XZR .W64) { reg := gpr .W64 .X1, amount := 3, shift := .LSL }⟩

private def sampleUbfmNarrowLshr : Instr :=
  ⟨.W32, .UBFM (gpr .W32 .X0) (gpr .W32 .X1) 3 7⟩

private def sampleSbfmSelNegPow2 : Instr :=
  ⟨.W64, .SBFM (gpr .W64 .X0) (gpr .W64 .X1) 60 0⟩

private def sampleSubsExtUxtb : Instr :=
  armExtCmpInstrI .W32 .X16 .X2 .uxtb .E0

private def sampleSubsBorrowLsl31 : Instr :=
  ⟨.W32, .SUBS_s (.low .XZR .W32) (.low .XZR .W32)
    { reg := gpr .W32 .X3, amount := 31, shift := .LSL }⟩

private def sampleAndsRangeMask : Instr :=
  ⟨.W64, .ANDS_i (.low .XZR .W64) (gpr .W64 .X1)
    (.int64 (Int64.ofBitVec (~~~((1#64 <<< 16) - 1#64))))⟩

private def sampleCbzLow32 : Instr :=
  ⟨.W32, .CBZ (gpr .W32 .X1) (.label "L1")⟩

private def sampleTbnzBit5 : Instr :=
  ⟨.W64, .TBNZ (gpr .W64 .X1) 5 (.label "L1")⟩

private theorem a8_roundtrip_of_ok (rLbl : String → Except String Int)
    (lblMap : String → Option Nat)
    (hlbl : ∀ l d, rLbl l = .ok d →
      ∃ tgtPc : Nat, lblMap l = some tgtPc ∧ d = (tgtPc : Int) - (0 : Int)) (ins : Instr)
    (hok : (encodeInstr rLbl rNonePool ins).isOk = true) :
    ∃ w, encodeInstr rLbl rNonePool ins = .ok w ∧
      ∃ dec, decodeWord w = some dec ∧
        ArmMatchesKraken dec ins 0 lblMap (fun _ => none) := by
  cases he : encodeInstr rLbl rNonePool ins with
  | error e => rw [he] at hok; cases hok
  | ok w =>
    have ⟨dec, hdec, hm⟩ := encodeInstr_sound rLbl rNonePool 0 lblMap (fun _ => none)
      hlbl (fun _ _ h => nomatch h) ins w he
    exact ⟨w, rfl, dec, hdec, hm⟩

theorem pageAnchorAdd_roundtrip :
    ∃ w, encodeInstr rNoneLbl rNonePool samplePageAnchorAdd = .ok w ∧
      ∃ dec, decodeWord w = some dec ∧
        ArmMatchesKraken dec samplePageAnchorAdd 0 (fun _ => none) (fun _ => none) :=
  a8_roundtrip_of_ok rNoneLbl (fun _ => none) (fun _ _ h => nomatch h) samplePageAnchorAdd
    (by decide)

theorem subShiftNegPow2_roundtrip :
    ∃ w, encodeInstr rNoneLbl rNonePool sampleSubShiftNegPow2 = .ok w ∧
      ∃ dec, decodeWord w = some dec ∧
        ArmMatchesKraken dec sampleSubShiftNegPow2 0 (fun _ => none) (fun _ => none) :=
  a8_roundtrip_of_ok rNoneLbl (fun _ => none) (fun _ _ h => nomatch h) sampleSubShiftNegPow2
    (by decide)

theorem ubfmNarrowLshr_roundtrip :
    ∃ w, encodeInstr rNoneLbl rNonePool sampleUbfmNarrowLshr = .ok w ∧
      ∃ dec, decodeWord w = some dec ∧
        ArmMatchesKraken dec sampleUbfmNarrowLshr 0 (fun _ => none) (fun _ => none) :=
  a8_roundtrip_of_ok rNoneLbl (fun _ => none) (fun _ _ h => nomatch h) sampleUbfmNarrowLshr
    (by decide)

theorem sbfmSelNegPow2_roundtrip :
    ∃ w, encodeInstr rNoneLbl rNonePool sampleSbfmSelNegPow2 = .ok w ∧
      ∃ dec, decodeWord w = some dec ∧
        ArmMatchesKraken dec sampleSbfmSelNegPow2 0 (fun _ => none) (fun _ => none) :=
  a8_roundtrip_of_ok rNoneLbl (fun _ => none) (fun _ _ h => nomatch h) sampleSbfmSelNegPow2
    (by decide)

theorem subsExtUxtb_roundtrip :
    ∃ w, encodeInstr rNoneLbl rNonePool sampleSubsExtUxtb = .ok w ∧
      ∃ dec, decodeWord w = some dec ∧
        ArmMatchesKraken dec sampleSubsExtUxtb 0 (fun _ => none) (fun _ => none) :=
  a8_roundtrip_of_ok rNoneLbl (fun _ => none) (fun _ _ h => nomatch h) sampleSubsExtUxtb
    (by decide)

theorem subsBorrowLsl31_roundtrip :
    ∃ w, encodeInstr rNoneLbl rNonePool sampleSubsBorrowLsl31 = .ok w ∧
      ∃ dec, decodeWord w = some dec ∧
        ArmMatchesKraken dec sampleSubsBorrowLsl31 0 (fun _ => none) (fun _ => none) :=
  a8_roundtrip_of_ok rNoneLbl (fun _ => none) (fun _ _ h => nomatch h) sampleSubsBorrowLsl31
    (by decide)

theorem andsRangeMask_roundtrip :
    ∃ w, encodeInstr rNoneLbl rNonePool sampleAndsRangeMask = .ok w ∧
      ∃ dec, decodeWord w = some dec ∧
        ArmMatchesKraken dec sampleAndsRangeMask 0 (fun _ => none) (fun _ => none) :=
  a8_roundtrip_of_ok rNoneLbl (fun _ => none) (fun _ _ h => nomatch h) sampleAndsRangeMask
    (by decide)

theorem cbzLow32_roundtrip :
    ∃ w, encodeInstr rLbl0 rNonePool sampleCbzLow32 = .ok w ∧
      ∃ dec, decodeWord w = some dec ∧
        ArmMatchesKraken dec sampleCbzLow32 0 (fun _ => some 0) (fun _ => none) :=
  a8_roundtrip_of_ok rLbl0 (fun _ => some 0)
    (fun _ _ h => by cases h; exact ⟨0, rfl, rfl⟩) sampleCbzLow32 (by decide)

theorem tbnzBit5_roundtrip :
    ∃ w, encodeInstr rLbl0 rNonePool sampleTbnzBit5 = .ok w ∧
      ∃ dec, decodeWord w = some dec ∧
        ArmMatchesKraken dec sampleTbnzBit5 0 (fun _ => some 0) (fun _ => none) :=
  a8_roundtrip_of_ok rLbl0 (fun _ => some 0)
    (fun _ _ h => by cases h; exact ⟨0, rfl, rfl⟩) sampleTbnzBit5 (by decide)

/-! ## 10. End-to-End Compile, Flat-Parity, & ELF `decodeWord` Verification -/

private meta def readU32LE (bs : ByteArray) (off : Nat) : BitVec 32 :=
  let b0 := bs[off]!.toNat
  let b1 := bs[off + 1]!.toNat
  let b2 := bs[off + 2]!.toNat
  let b3 := bs[off + 3]!.toNat
  BitVec.ofNat 32 (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24))

/-- Stress function exercising A8 strength-reduced multiplies, bitfield shifts/selects,
power-of-2 range comparisons, and large page-anchored loads. -/
meta def a8ArithBitfieldFn : Fn :=
  ⟨"a8ArithBitfield", [i64, i64, i8, .bool], [i64],
    fun _ _ (p, x, b, c, ()) =>
      .let_ (op2 (.mul i64) (.var x) (.imm (-(1#64 <<< 3)))) fun (m1, ()) =>
      .let_ (op2 (.mul i64) (.var x) (.imm (1#64 - (1#64 <<< 4)))) fun (m2, ()) =>
      .let_ (op2 (.mul i64) (.var x) (.imm 24#64)) fun (m3, ()) =>
      .let_ (op2 (.mul i64) (.var x) (.imm 31#64)) fun (m4, ()) =>
      .let_ (op2 (.lshr i8) (.var b) (.imm 3#8)) fun (s8, ()) =>
      .let_ (op1 (.zext 8 64) (.var s8)) fun (s64, ()) =>
      .let_ (op3 (.select i64) (.var c) (.imm (1#64 <<< 5)) (.imm 0#64)) fun (sel1, ()) =>
      .let_ (op2 (.cmp .uge i64 .bool rfl) (.var x) (.imm (1#64 <<< 63))) fun (hiBit, ()) =>
      .let_ (op1 (.ofBool 64) (.var hiBit)) fun (hi64, ()) =>
      .let_ (op2 (.add i64) (.var p) (.imm 50000)) fun (a0, ()) =>
      .let_ (op2 (.add i64) (.var p) (.imm 50008)) fun (a1, ()) =>
      .load i64 (.var a0) fun l0 =>
      .load i64 (.var a1) fun l1 =>
      .let_ (op2 (.add i64) (.var m1) (.var m2)) fun (t0, ()) =>
      .let_ (op2 (.add i64) (.var m3) (.var m4)) fun (t1, ()) =>
      .let_ (op2 (.add i64) (.var t0) (.var t1)) fun (t2, ()) =>
      .let_ (op2 (.add i64) (.var s64) (.var sel1)) fun (t3, ()) =>
      .let_ (op2 (.add i64) (.var hi64) (.var l0)) fun (t4, ()) =>
      .let_ (op2 (.add i64) (.var t2) (.var t3)) fun (t5, ()) =>
      .let_ (op2 (.add i64) (.var t4) (.var l1)) fun (t6, ()) =>
      .let_ (op2 (.add i64) (.var t5) (.var t6)) fun (tot, ()) =>
      .ret (.var tot, ())⟩

/-- Stress function exercising fused `TBZ`/`TBNZ` and `CBZ`/`CBNZ` low-32 bit-test branches. -/
meta def a8BitBranchFn : Fn :=
  ⟨"a8BitBranch", [i64, i64, i64], [i64],
    fun _ _ (p, x, y, ()) =>
      .group (sig := [[], [], []])
        (fun _ => Blocks.cons (fun () => .store (t := i64) (.imm 44) (.var p) <| .ret (.imm 0, ()))
          (Blocks.cons (fun () => .store (t := i64) (.imm 22) (.var p) <| .ret (.imm 1, ()))
            (Blocks.cons (fun () => .store (t := i64) (.imm 33) (.var p) <| .ret (.imm 2, ()))
              Blocks.nil)))
        fun (j0, j1, j2, ()) =>
          .let_ (op2 (.and i64) (.var x) (.imm (BitVec.ofNat 64 0xFFFFFFFF))) fun (lo32, ()) =>
          .let_ (op2 (.cmp .ne i64 .bool rfl) (.var lo32) (.imm 0#64)) fun (nzLo, ()) =>
          .jnz (.var nzLo)
            (.let_ (op2 (.and i64) (.var y) (.imm (1#64 <<< 5))) fun (b5, ()) =>
             .let_ (op2 (.cmp .ne i64 .bool rfl) (.var b5) (.imm 0#64)) fun (nz5, ()) =>
             .jnz (.var nz5) (.jump j1 ()) (.jump j2 ()))
            (.jump j0 ())⟩

private meta def isUbfmDir : Directive → Bool
  | .instr ⟨_, .UBFM ..⟩ => true
  | _ => false

private meta def isSubShiftDir : Directive → Bool
  | .instr ⟨_, .SUB_s _ _ { amount := a, .. }⟩ => a != 0
  | _ => false

run_meta do
  let stressFns := [a8ArithBitfieldFn, a8BitBranchFn]
  for fn in stressFns do
    let h := Fn.computeHints armIsa armLegalTarget fn
    let fnOut ← match compileFn armIsa armLegalTarget h fn with
      | .ok ds => pure ds
      | .error e => throwError "compileFn failed on {fn.name}: {e}"
    let flatOut ← match compileFlatFn armIsa armLegalTarget h (Driver.toFlatFn fn) with
      | .ok ds => pure ds
      | .error e => throwError "compileFlatFn failed on {fn.name}: {e}"
    if flatOut != fnOut then
      throwError "compileFlatFn disagreed with compileFn on {fn.name}"
    if fn.name == "a8ArithBitfield" then
      if countDirs isUbfmDir fnOut < 3 then
        throwError "expected >= 3 UBFM in a8ArithBitfield, got {countDirs isUbfmDir fnOut}"
      if countDirs isSubShiftDir fnOut < 3 then
        throwError "expected >= 3 shifted SUB_s in a8ArithBitfield, got {countDirs isSubShiftDir
          fnOut}"
    if fn.name == "a8BitBranch" then
      if countDirs isCbzDir fnOut + countDirs isCbnzDir fnOut < 1 then
        throwError "expected CBZ/CBNZ in a8BitBranch"
      if countDirs isTbzDir fnOut + countDirs isTbnzDir fnOut < 1 then
        throwError "expected TBZ/TBNZ in a8BitBranch"
  let fns := LeanQbeTest.T.KissatSrcCorpusCommon.srcCoreModule.fns ++ stressFns
  let compiled := armCode fns
  let globals := fns.map (·.name)
  let lm ← match lowerDirectives globals compiled false true with
    | .ok o => pure o
    | .error e => throwError "lowerDirectives failed on A8 suite: {e}"
  let text := lm.blob.bytes
  let mut off := 0
  while off < lm.blob.codeEnd do
    let w := readU32LE text off
    if (decodeWord w).isNone then
      throwError "decodeWord failed at A8+0x{off}: {w}"
    off := off + 4
  IO.println s!"OK (Arm64A8IselExtTest): {lm.blob.codeEnd / 4} encoded words verified"

/-! ## 11. Axiom Audit (`<= std3`) -/

#assert_std3 LeanQbe.T.Arm64.armGprSpec
#assert_std3 LeanQbe.T.Arm64.armOp_noLab
#assert_std3 LeanQbe.T.Arm64.armTestJcc_spec
#assert_std3 LeanQbeTest.T.Arm64A8IselExtTest.pageAnchorAdd_roundtrip
#assert_std3 LeanQbeTest.T.Arm64A8IselExtTest.subShiftNegPow2_roundtrip
#assert_std3 LeanQbeTest.T.Arm64A8IselExtTest.ubfmNarrowLshr_roundtrip
#assert_std3 LeanQbeTest.T.Arm64A8IselExtTest.sbfmSelNegPow2_roundtrip
#assert_std3 LeanQbeTest.T.Arm64A8IselExtTest.subsExtUxtb_roundtrip
#assert_std3 LeanQbeTest.T.Arm64A8IselExtTest.subsBorrowLsl31_roundtrip
#assert_std3 LeanQbeTest.T.Arm64A8IselExtTest.andsRangeMask_roundtrip
#assert_std3 LeanQbeTest.T.Arm64A8IselExtTest.cbzLow32_roundtrip
#assert_std3 LeanQbeTest.T.Arm64A8IselExtTest.tbnzBit5_roundtrip

end LeanQbeTest.T.Arm64A8IselExtTest
