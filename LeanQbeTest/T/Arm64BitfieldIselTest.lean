module

import LeanQbe.T.Arm64.IselBitfieldLemmas
import LeanQbe.T.Arm64.IselPairLemmas3
meta import LeanQbe.T.Logic.ProofKit
import Kraken.AArch64.Parser

/-!
# Arm64 Bitfield Instruction Selection Tests (`Arm64BitfieldIselTest`)

Comprehensive tests for `UBFX`, `SBFX`, `UBFIZ`, `BFI`, and `BFXIL` at 32-bit and 64-bit widths:
1. Exhaustive positive matrices including edge widths (`1`, `w`), edge shifts (`0`, `w - 1`), and
   all register-aliasing patterns (`rd = rdst`, `rd ≠ rdst ∧ rd ≠ rsrc`, `rd = rsrc ≠ rdst`).
2. Mask recognition and IR pattern matchers (`armLowMaskWidth?`, `armShiftedMask?`,
   `armMatchUbfx?`, `armMatchSbfxExt?`, `armMatchSbfxShift?`, `armMatchUbfiz?`, `armMatchBfi?`,
   `armMatchBfxil?`).
3. Negative boundary and non-matching cases (`width = 0`, `lsb + width > w`, invalid widths,
   `.SP`, `.X17` conflict, non-contiguous masks, mismatched clear masks).
4. Concrete `FallsTo` execution witnesses (32-bit upper-half zeroing, 64-bit sign extension,
   bitfield insert aliasing).
5. `AsmV2` `encodeInstr`/`decodeWord` concrete round-trips and ARMv8-A exact bit-encoding checks.
6. Direct `IselPairLemmas3.PureB` bridge proof and `check_std_axioms!` (`<= std3`).
-/

section

namespace LeanQbeTest.T.Arm64BitfieldIselTest

open LeanQbe.T
open LeanQbe.T.Arm64
open Kraken.AArch64.Parser

/-! ## 1. Positive Selection & Edge-Case Matrices (32-bit and 64-bit) -/

private def okUnary (op : ArmBitfieldOp) (w lsb width : Nat) : Bool :=
  match armBitfield? op w (.reg .X1) lsb width (.reg .X0) with
  | some ([_], clob) => clob == maskNone
  | _ => false

private def okInsertLen (op : ArmBitfieldInsertOp) (w lsb width : Nat)
    (rdst rsrc rd : Reg) (expectedLen : Nat) : Bool :=
  match armBitfieldInsert? op w rdst rsrc lsb width rd with
  | some (dirs, clob) => dirs.length == expectedLen && clob == maskNone
  | _ => false

-- Edge widths (1, w) and edge shifts (0, w - 1) across UBFX, SBFX, UBFIZ at 32 and 64 bits
example :
    okUnary .ubfx  32 0 1  && okUnary .ubfx  32 0 32 && okUnary .ubfx  32 31 1 &&
    okUnary .ubfx  32 1 31 && okUnary .ubfx  32 16 16 &&
    okUnary .ubfx  64 0 1  && okUnary .ubfx  64 0 64 && okUnary .ubfx  64 63 1 &&
    okUnary .ubfx  64 1 63 && okUnary .ubfx  64 32 32 &&
    okUnary .sbfx  32 0 1  && okUnary .sbfx  32 0 32 && okUnary .sbfx  32 31 1 &&
    okUnary .sbfx  32 1 31 && okUnary .sbfx  32 8 8 &&
    okUnary .sbfx  64 0 1  && okUnary .sbfx  64 0 64 && okUnary .sbfx  64 63 1 &&
    okUnary .sbfx  64 1 63 && okUnary .sbfx  64 48 16 &&
    okUnary .ubfiz 32 0 1  && okUnary .ubfiz 32 0 32 && okUnary .ubfiz 32 31 1 &&
    okUnary .ubfiz 32 1 31 && okUnary .ubfiz 32 16 16 &&
    okUnary .ubfiz 64 0 1  && okUnary .ubfiz 64 0 64 && okUnary .ubfiz 64 63 1 &&
    okUnary .ubfiz 64 1 63 && okUnary .ubfiz 64 32 32 = true := by
  rfl

-- BFI & BFXIL edge bounds + all 3 register-aliasing lengths (1 = in-place, 2 = fresh, 3 = rd=src)
example :
    okInsertLen .bfi   32 0  1  (.reg .X0) (.reg .X1) (.reg .X0) 1 &&
    okInsertLen .bfi   32 0  32 (.reg .X0) (.reg .X1) (.reg .X0) 1 &&
    okInsertLen .bfi   32 31 1  (.reg .X0) (.reg .X0) (.reg .X0) 1 &&
    okInsertLen .bfi   32 8  16 (.reg .X1) (.reg .X2) (.reg .X0) 2 &&
    okInsertLen .bfi   32 8  16 (.reg .X1) (.reg .X0) (.reg .X0) 3 &&
    okInsertLen .bfi   64 0  1  (.reg .X0) (.reg .X1) (.reg .X0) 1 &&
    okInsertLen .bfi   64 0  64 (.reg .X0) (.reg .X1) (.reg .X0) 1 &&
    okInsertLen .bfi   64 63 1  (.reg .X0) (.reg .X1) (.reg .X0) 1 &&
    okInsertLen .bfi   64 12 20 (.reg .X3) (.reg .X4) (.reg .X5) 2 &&
    okInsertLen .bfi   64 12 20 (.reg .X3) (.reg .X5) (.reg .X5) 3 &&
    okInsertLen .bfxil 32 0  1  (.reg .X0) (.reg .X1) (.reg .X0) 1 &&
    okInsertLen .bfxil 32 0  32 (.reg .X0) (.reg .X1) (.reg .X0) 1 &&
    okInsertLen .bfxil 32 31 1  (.reg .X0) (.reg .X1) (.reg .X0) 1 &&
    okInsertLen .bfxil 32 4  8  (.reg .X1) (.reg .X2) (.reg .X0) 2 &&
    okInsertLen .bfxil 32 4  8  (.reg .X1) (.reg .X0) (.reg .X0) 3 &&
    okInsertLen .bfxil 64 0  1  (.reg .X0) (.reg .X1) (.reg .X0) 1 &&
    okInsertLen .bfxil 64 0  64 (.reg .X0) (.reg .X1) (.reg .X0) 1 &&
    okInsertLen .bfxil 64 63 1  (.reg .X0) (.reg .X1) (.reg .X0) 1 &&
    okInsertLen .bfxil 64 16 24 (.reg .X6) (.reg .X7) (.reg .X8) 2 &&
    okInsertLen .bfxil 64 16 24 (.reg .X6) (.reg .X8) (.reg .X8) 3 = true := by
  rfl

-- Exact Kraken Parser syntax checks at edge widths/shifts and aliasing
example : armUbfx? 32 (.reg .X4) 31 1 (.reg .X4) =
    some (⸨prog| ubfx w4, w4, #31, #1 ⸩, maskNone) := by rfl

example : armSbfx? 64 (.reg .X5) 0 1 (.reg .X5) =
    some (⸨prog| sbfx x5, x5, #0, #1 ⸩, maskNone) := by rfl

example : armUbfiz? 64 (.reg .X6) 0 64 (.reg .X7) =
    some (⸨prog| ubfiz x7, x6, #0, #64 ⸩, maskNone) := by rfl

example : armBfi? 32 (.reg .X2) (.reg .X2) 0 16 (.reg .X2) =
    some (⸨prog| bfi w2, w2, #0, #16 ⸩, maskNone) := by rfl

example : armBfxil? 64 (.reg .X3) (.reg .X4) 63 1 (.reg .X3) =
    some (⸨prog| bfxil x3, x4, #63, #1 ⸩, maskNone) := by rfl

/-! ## 2. Mask Recognition & IR Pattern Matchers -/

example :
    armLowMaskWidth? (0x1#32) = some 1 ∧
    armLowMaskWidth? (0xFF#32) = some 8 ∧
    armLowMaskWidth? (0x1FFFF#32) = some 17 ∧
    armLowMaskWidth? (0xFFFFFFFF#32) = some 32 ∧
    armLowMaskWidth? (0xFFFFFFFFFFFFFFFF#64) = some 64 ∧
    armLowMaskWidth? (0x0#32) = none ∧
    armLowMaskWidth? (0x5#32) = none ∧
    armLowMaskWidth? (0x10#32) = none ∧
    armLowMaskWidth? (0xFF00#64) = none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example :
    armShiftedMask? (0x0000FF00#32) = some (8, 8) ∧
    armShiftedMask? (0x00FFFF00#64) = some (8, 16) ∧
    armShiftedMask? (0x80000000#32) = some (31, 1) ∧
    armShiftedMask? (0xFFFFFFFF#32) = some (0, 32) ∧
    armShiftedMask? (0x0#32) = none ∧
    armShiftedMask? (0x00F00F00#32) = none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Pattern matchers produce exact Kraken instructions (including clamped over-wide masks)
example : armMatchUbfx? 32 4 (0xFF#32) (.reg .X1) (.reg .X0) =
    some (⸨prog| ubfx w0, w1, #4, #8 ⸩, maskNone) := by rfl

example : armMatchUbfx? 32 28 (0xFF#32) (.reg .X1) (.reg .X0) =
    some (⸨prog| ubfx w0, w1, #28, #4 ⸩, maskNone) := by rfl

example : armMatchSbfxExt? 64 16 8 (.reg .X1) (.reg .X0) =
    some (⸨prog| sbfx x0, x1, #8, #16 ⸩, maskNone) := by rfl

example : armMatchSbfxShift? 64 32 48 (.reg .X2) (.reg .X3) =
    some (⸨prog| sbfx x3, x2, #16, #16 ⸩, maskNone) := by rfl

example : armMatchUbfiz? 64 (0xFFFF#64) 8 (.reg .X1) (.reg .X0) =
    some (⸨prog| ubfiz x0, x1, #8, #16 ⸩, maskNone) := by rfl

example : armMatchUbfiz? 32 (0xFF#32) 28 (.reg .X1) (.reg .X0) =
    some (⸨prog| ubfiz w0, w1, #28, #4 ⸩, maskNone) := by rfl

example : armMatchBfi? 64 (~~~(0xFFFF#64 <<< 8)) (0xFFFF#64) 8 (.reg .X0) (.reg .X2) (.reg .X0) =
    some (⸨prog| bfi x0, x2, #8, #16 ⸩, maskNone) := by rfl

example : armMatchBfxil? 32 (~~~0xFF#32) (0xFF#32) 4 (.reg .X4) (.reg .X2) (.reg .X4) =
    some (⸨prog| bfxil w4, w2, #4, #8 ⸩, maskNone) := by rfl

/-! ## 3. Negative / Non-Matching Boundary Checks -/

example :
    -- width = 0 rejected
    (armUbfx?  32 (.reg .X1) 0 0 (.reg .X0)).isNone &&
    (armSbfx?  64 (.reg .X1) 4 0 (.reg .X0)).isNone &&
    (armUbfiz? 32 (.reg .X1) 2 0 (.reg .X0)).isNone &&
    (armBfi?   64 (.reg .X0) (.reg .X1) 0 0 (.reg .X0)).isNone &&
    (armBfxil? 32 (.reg .X0) (.reg .X1) 0 0 (.reg .X0)).isNone &&
    -- lsb + width > w rejected
    (armUbfx?  32 (.reg .X1) 32 1 (.reg .X0)).isNone &&
    (armUbfx?  32 (.reg .X1) 20 13 (.reg .X0)).isNone &&
    (armSbfx?  64 (.reg .X1) 64 1 (.reg .X0)).isNone &&
    (armSbfx?  64 (.reg .X1) 60 5 (.reg .X0)).isNone &&
    (armUbfiz? 32 (.reg .X1) 16 17 (.reg .X0)).isNone &&
    (armUbfiz? 64 (.reg .X1) 33 32 (.reg .X0)).isNone &&
    (armBfi?   32 (.reg .X0) (.reg .X1) 25 8 (.reg .X0)).isNone &&
    (armBfxil? 64 (.reg .X0) (.reg .X1) 50 15 (.reg .X0)).isNone &&
    -- invalid register widths rejected
    (armUbfx?  8  (.reg .X1) 0 4 (.reg .X0)).isNone &&
    (armSbfx?  16 (.reg .X1) 2 8 (.reg .X0)).isNone &&
    (armUbfiz? 0  (.reg .X1) 0 1 (.reg .X0)).isNone &&
    (armBfi?   16 (.reg .X0) (.reg .X1) 0 8 (.reg .X0)).isNone &&
    (armBfxil? 128 (.reg .X0) (.reg .X1) 0 8 (.reg .X0)).isNone &&
    -- .SP operands rejected
    (armUbfx?  64 .SP 0 8 (.reg .X0)).isNone &&
    (armSbfx?  64 (.reg .X1) 0 8 .SP).isNone &&
    (armUbfiz? 32 .SP 4 8 (.reg .X0)).isNone &&
    (armBfi?   64 .SP (.reg .X1) 4 8 (.reg .X0)).isNone &&
    (armBfi?   64 (.reg .X0) .SP 4 8 (.reg .X0)).isNone &&
    (armBfi?   64 (.reg .X0) (.reg .X1) 4 8 .SP).isNone &&
    (armBfxil? 32 .SP (.reg .X1) 4 8 (.reg .X0)).isNone &&
    -- .X17 scratch conflict in Case 3 (rd ≠ rdst ∧ rd = rsrc) rejected
    (armBfi?   64 (.reg .X17) (.reg .X0) 4 8 (.reg .X0)).isNone &&
    (armBfxil? 32 (.reg .X1) (.reg .X17) 4 8 (.reg .X17)).isNone &&
    -- pattern-matcher negative cases
    (armMatchUbfx? 32 32 (0xFF#32) (.reg .X1) (.reg .X0)).isNone &&
    (armMatchUbfx? 32 4 (0x5#32) (.reg .X1) (.reg .X0)).isNone &&
    (armMatchSbfxShift? 64 20 10 (.reg .X1) (.reg .X0)).isNone &&
    (armMatchSbfxShift? 32 0 32 (.reg .X1) (.reg .X0)).isNone &&
    (armMatchUbfiz? 64 (0xA#64) 4 (.reg .X1) (.reg .X0)).isNone &&
    (armMatchBfi? 64 (0x0#64) (0xFF#64) 8 (.reg .X0) (.reg .X1) (.reg .X0)).isNone &&
    (armMatchBfxil? 32 (0x0#32) (0xFF#32) 4 (.reg .X0) (.reg .X1) (.reg .X0)).isNone = true := by
  rfl

/-! ## 4. Concrete `FallsTo` Execution Witnesses -/

/-- Witness: 32-bit `UBFX` extracts bits `[4..11]` and zeroes upper 32 bits of `X0`. -/
theorem witness_ubfx_w32_zero_upper (h : Host) (s : MachineData)
    (hn : armMach.getGpr s (.reg .X1) = 0xdead_beef_1234_5ab0#64)
    (post : MachineState → Prop) :
    armMach.FallsTo armCondReads h 1
      [armBitfieldDirI .ubfx .W32 .X0 .X1 4 8]
      (.reg .X0 :: armScratch) [] maskNone s
      (fun s' =>
        armMach.getGpr s' (.reg .X0) = 0x0000_0000_0000_00ab#64 ∧
        armMach.mem s' = armMach.mem s)
      post := by
  have hspec := armUbfx_spec (h := h) (k := 1) (w := 32) (lsb := 4) (width := 8)
    (rn := .reg .X1) (rd := .reg .X0) (dirs := [armBitfieldDirI .ubfx .W32 .X0 .X1 4 8])
    (clob := maskNone) (vn := 0x1234_5ab0#32) (s := s) (post := post)
    (by rfl) (by rw [hn]; simp [GprHolds])
  intro hinfix hcont
  refine hspec hinfix (fun s' ⟨_, hz32, hmem⟩ hfr => hcont s' ⟨?_, hmem⟩ hfr)
  simpa [armLowMask] using hz32 rfl rfl

/-- Witness: 64-bit `SBFX` via `armMatchSbfxShift?` sign-extends a negative 16-bit slice. -/
theorem witness_sbfx_w64_negative (h : Host) (s : MachineData)
    (hn : armMach.getGpr s (.reg .X2) = 0x0000_0000_8001_0000#64)
    (post : MachineState → Prop) :
    armMach.FallsTo armCondReads h 1
      [armBitfieldDirI .sbfx .W64 .X3 .X2 16 16]
      (.reg .X3 :: armScratch) [] maskNone s
      (fun s' =>
        GprHolds (armMach.getGpr s' (.reg .X3)) (.bits 64) 0xffff_ffff_ffff_8001#64 ∧
        armMach.mem s' = armMach.mem s)
      post := by
  have hspec := armMatchSbfxShift_spec (h := h) (k := 1) (w := 64) (shlAmt := 32) (ashrAmt := 48)
    (rn := .reg .X2) (rd := .reg .X3) (dirs := [armBitfieldDirI .sbfx .W64 .X3 .X2 16 16])
    (clob := maskNone) (vn := 0x0000_0000_8001_0000#64) (s := s) (post := post)
    (by rfl) (by rw [hn]; simp [GprHolds])
  intro hinfix hcont
  refine hspec hinfix (fun s' ⟨hhold, _, hmem⟩ hfr => hcont s' ⟨?_, hmem⟩ hfr)
  simpa using hhold

/-- Witness: 32-bit `UBFIZ` masks low 8 bits, shifts left by 8, and zeroes upper 32 bits. -/
theorem witness_ubfiz_w32_zero_upper (h : Host) (s : MachineData)
    (hn : armMach.getGpr s (.reg .X4) = 0xaaaa_bbbb_ffff_005a#64)
    (post : MachineState → Prop) :
    armMach.FallsTo armCondReads h 1
      [armBitfieldDirI .ubfiz .W32 .X5 .X4 8 8]
      (.reg .X5 :: armScratch) [] maskNone s
      (fun s' =>
        armMach.getGpr s' (.reg .X5) = 0x0000_0000_0000_5a00#64 ∧
        armMach.mem s' = armMach.mem s)
      post := by
  have hspec := armUbfiz_spec (h := h) (k := 1) (w := 32) (lsb := 8) (width := 8)
    (rn := .reg .X4) (rd := .reg .X5) (dirs := [armBitfieldDirI .ubfiz .W32 .X5 .X4 8 8])
    (clob := maskNone) (vn := 0xffff_005a#32) (s := s) (post := post)
    (by rfl) (by rw [hn]; simp [GprHolds])
  intro hinfix hcont
  refine hspec hinfix (fun s' ⟨_, hz32, hmem⟩ hfr => hcont s' ⟨?_, hmem⟩ hfr)
  simpa [armLowMask] using hz32 rfl rfl

/-- Witness: 64-bit in-place `BFI` inserts bits `[8..23]` while preserving all other bits. -/
theorem witness_bfi_w64_inplace (h : Host) (s : MachineData)
    (hdst : armMach.getGpr s (.reg .X0) = 0x1122_3344_55ff_ff66#64)
    (hsrc : armMach.getGpr s (.reg .X2) = 0xaaaa_bbbb_cccc_abcd#64)
    (post : MachineState → Prop) :
    armMach.FallsTo armCondReads h 1
      [armBitfieldInsertDirI .bfi .W64 .X0 .X2 8 16]
      (.reg .X0 :: armScratch) [] maskNone s
      (fun s' =>
        GprHolds (armMach.getGpr s' (.reg .X0)) (.bits 64) 0x1122_3344_55ab_cd66#64 ∧
        armMach.mem s' = armMach.mem s)
      post := by
  have hspec := armBfi_spec (h := h) (k := 1) (w := 64) (lsb := 8) (width := 16)
    (rdst := .reg .X0) (rsrc := .reg .X2) (rd := .reg .X0)
    (dirs := [armBitfieldInsertDirI .bfi .W64 .X0 .X2 8 16])
    (clob := maskNone) (vdst := 0x1122_3344_55ff_ff66#64) (vsrc := 0xaaaa_bbbb_cccc_abcd#64)
    (s := s) (post := post)
    (by rfl) (by rw [hdst]; simp [GprHolds]) (by rw [hsrc]; simp [GprHolds])
  intro hinfix hcont
  refine hspec hinfix (fun s' ⟨hhold, _, hmem⟩ hfr => hcont s' ⟨?_, hmem⟩ hfr)
  simpa [armLowMask] using hhold

/-- Witness: 32-bit `BFXIL` with `rd = rsrc ≠ rdst` (3-instruction `.X17` sequence) preserves
upper bits of `rdst`, inserts extracted low bits of `rsrc`, zeroes upper 32 bits, and preserves
`.X16`. -/
theorem witness_bfxil_w32_alias_x17 (h : Host) (s : MachineData)
    (hdst : armMach.getGpr s (.reg .X1) = 0xdead_beef_1234_56ff#64)
    (hsrc : armMach.getGpr s (.reg .X0) = 0xcafe_babe_0000_0ab0#64)
    (post : MachineState → Prop) :
    armMach.FallsTo armCondReads h 1
      [.instr (armBfMovInstrI .W32 .X17 .X0),
       .instr (armBfMovInstrI .W32 .X0 .X1),
       armBitfieldInsertDirI .bfxil .W32 .X0 .X17 4 8]
      (.reg .X0 :: armScratch) [] maskNone s
      (fun s' =>
        armMach.getGpr s' (.reg .X0) = 0x0000_0000_1234_56ab#64 ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.getGpr s' (.reg .X16) = armMach.getGpr s (.reg .X16))
      post := by
  have hspec := armBitfieldInsert_scrReg_spec (h := h) (k := 1) (w := 32) (op := .bfxil)
    (rdst := .reg .X1) (rsrc := .reg .X0) (lsb := 4) (width := 8) (rd := .reg .X0)
    (dirs := [.instr (armBfMovInstrI .W32 .X17 .X0),
      .instr (armBfMovInstrI .W32 .X0 .X1),
      armBitfieldInsertDirI .bfxil .W32 .X0 .X17 4 8])
    (clob := maskNone) (vdst := 0x1234_56ff#32) (vsrc := 0x0000_0ab0#32) (s := s) (post := post)
    (by rfl) (by simp [armScratch]) (by rw [hdst]; simp [GprHolds]) (by rw [hsrc]; simp [GprHolds])
  intro hinfix hcont
  refine hspec hinfix (fun s' ⟨_, hz32, hmem, h16⟩ hfr => hcont s' ⟨?_, hmem, h16⟩ hfr)
  simpa [ArmBitfieldInsertOp.eval, armLowMask] using hz32 rfl rfl

/-! ## 5. `AsmV2` Encode/Decode Round-Trip Concrete Checks -/

private def noLbl : String → Except String Int := fun _ => .error "no label"
private def noPool : ConstExpr → Except String Int := fun _ => .error "no pool"

private def checkAsmV2Unary (op : ArmBitfieldOp) (rw : RegWidth) (rd rn : XReg)
    (lsb width : Nat) (expectedOp : AsmV2.ArmXmlOp) (expectedWord? : Option (BitVec 32) := none) :
    Bool :=
  let ins := armBitfieldInstrI op rw rd rn lsb width
  match AsmV2.encodeInstr noLbl noPool ins with
  | .ok w32 =>
    let wordOk := match expectedWord? with | some ew => w32 == ew | none => true
    match AsmV2.decodeWord w32 with
    | some dec =>
      wordOk && dec.op == expectedOp && dec.width == rw &&
      dec.vals.fget .rd == AsmV2.regZrCode (zr rd rw) &&
      dec.vals.fget .rn == AsmV2.regZrCode (zr rn rw)
    | none => false
  | .error _ => false

private def checkBfmPack (rw : RegWidth) (rd rn : XReg) (immr imms : Nat)
    (expectedWord : BitVec 32) : Bool :=
  let row := armBfmXmlRow rw
  let env := armBfmFieldEnv (zr rd rw) (zr rn rw) immr imms
  let w32 := armBfmPackWord (zr rd rw) (zr rn rw) immr imms
  w32 == expectedWord &&
  AsmV2.matchRow row w32 &&
  AsmV2.extractFields row w32 == env &&
  (AsmV2.decodeWord w32).isNone

-- Concrete AsmV2 encodeInstr -> decodeWord round-trips + exact ARMv8-A 32-bit machine words
example :
    checkAsmV2Unary .ubfx  .W32 .X0 .X1 4  8  .ubfm (some 0x53042C20#32) &&
    checkAsmV2Unary .ubfx  .W32 .X0 .X1 0  1  .ubfm &&
    checkAsmV2Unary .ubfx  .W32 .X0 .X1 31 1  .ubfm &&
    checkAsmV2Unary .ubfx  .W32 .X0 .X1 0  32 .ubfm &&
    checkAsmV2Unary .ubfx  .W64 .X0 .X1 12 20 .ubfm &&
    checkAsmV2Unary .ubfx  .W64 .X0 .X1 63 1  .ubfm &&
    checkAsmV2Unary .ubfx  .W64 .X0 .X1 0  64 .ubfm &&
    checkAsmV2Unary .sbfx  .W32 .X3 .X2 2  10 .sbfm &&
    checkAsmV2Unary .sbfx  .W32 .X3 .X2 31 1  .sbfm &&
    checkAsmV2Unary .sbfx  .W64 .X3 .X2 16 16 .sbfm (some 0x93507C43#32) &&
    checkAsmV2Unary .sbfx  .W64 .X3 .X2 0  64 .sbfm &&
    checkAsmV2Unary .ubfiz .W32 .X5 .X4 8  8  .ubfm (some 0x53181C85#32) &&
    checkAsmV2Unary .ubfiz .W32 .X5 .X4 0  1  .ubfm &&
    checkAsmV2Unary .ubfiz .W32 .X5 .X4 31 1  .ubfm &&
    checkAsmV2Unary .ubfiz .W64 .X5 .X4 3  32 .ubfm &&
    checkAsmV2Unary .ubfiz .W64 .X5 .X4 0  64 .ubfm &&
    -- Exact ARMv8-A BFM machine words (BFI & BFXIL) + zero collision with armXmlTable
    checkBfmPack .W64 .X0 .X2 56 15 0xB3783C40#32 &&
    checkBfmPack .W32 .X4 .X2 4  11 0x33042C44#32 &&
    checkBfmPack .W32 .X0 .X1 0  31 0x33007C20#32 &&
    checkBfmPack .W64 .X0 .X1 0  63 0xB340FC20#32 = true := by
  rfl

/-! ## 6. Direct Bridge to `IselPairLemmas3.PureB` & Axiom Audit -/

/-- `isBitfieldPureInstr` implies `IselPairLemmas.isPureInstr` (1-line bridge for `A6-WIRE`). -/
theorem isBitfieldPureInstr_imp_isPureInstr {i : Instr} (h : isBitfieldPureInstr i = true) :
    isPureInstr i = true := by
  rcases i with ⟨w, op⟩
  cases op <;> simp_all [isBitfieldPureInstr, isBitfieldPureOp, isPureInstr, isPureOp]

/-- `BitfieldPureB` implies `IselPairLemmas3.PureB`. -/
theorem BitfieldPureB_imp_PureB {c : List Directive} (h : BitfieldPureB c) : PureB c := by
  refine ⟨h.1, fun d hd => ?_⟩
  have hp := h.2 d hd
  cases d with
  | instr i => exact isBitfieldPureInstr_imp_isPureInstr hp
  | _ => cases hp

/-- Direct `IselPairLemmas3.PureB` proof for `armBitfield?` (`UBFX`/`SBFX`/`UBFIZ`). -/
theorem armBitfield?_pureB_IselPair3 {op : ArmBitfieldOp} {w : Nat} {rn : Reg}
    {lsb width : Nat} {rd : Reg} {dirs : List Directive} {clob : FlagMask}
    (h : armBitfield? op w rn lsb width rd = some (dirs, clob)) : PureB dirs :=
  BitfieldPureB_imp_PureB (armBitfield?_pureB h)

/-- Direct `IselPairLemmas3.PureB` proof for `armBitfieldInsert?` (`BFI`/`BFXIL`). -/
theorem armBitfieldInsert?_pureB_IselPair3 {op : ArmBitfieldInsertOp} {w : Nat}
    {rdst rsrc : Reg} {lsb width : Nat} {rd : Reg} {dirs : List Directive} {clob : FlagMask}
    (h : armBitfieldInsert? op w rdst rsrc lsb width rd = some (dirs, clob)) : PureB dirs :=
  BitfieldPureB_imp_PureB (armBitfieldInsert?_pureB h)

open LeanQbe.T.ProofKit in
check_std_axioms!
  LeanQbe.T.Arm64.evalUBFM_ubfx
  LeanQbe.T.Arm64.evalSBFM_sbfx
  LeanQbe.T.Arm64.sbfx_eq_shl_ashr
  LeanQbe.T.Arm64.evalUBFM_ubfiz
  LeanQbe.T.Arm64.evalBFM_bfi
  LeanQbe.T.Arm64.evalBFM_bfxil
  LeanQbe.T.Arm64.armBitfield_spec
  LeanQbe.T.Arm64.armBitfield_scrReg_spec
  LeanQbe.T.Arm64.armUbfx_spec
  LeanQbe.T.Arm64.armMatchUbfx_spec
  LeanQbe.T.Arm64.armSbfx_spec
  LeanQbe.T.Arm64.armMatchSbfxExt_spec
  LeanQbe.T.Arm64.armMatchSbfxShift_spec
  LeanQbe.T.Arm64.armUbfiz_spec
  LeanQbe.T.Arm64.armMatchUbfiz_spec
  LeanQbe.T.Arm64.armBitfieldInsert_spec
  LeanQbe.T.Arm64.armBitfieldInsert_scrReg_spec
  LeanQbe.T.Arm64.armBfi_spec
  LeanQbe.T.Arm64.armMatchBfi_spec
  LeanQbe.T.Arm64.armBfxil_spec
  LeanQbe.T.Arm64.armMatchBfxil_spec
  LeanQbe.T.Arm64.armBitfield?_pureB
  LeanQbe.T.Arm64.armBitfieldInsert?_pureB
  LeanQbe.T.Arm64.armBitfield?_asmV2_roundtrip
  LeanQbe.T.Arm64.armBfMovInstr_asmV2_roundtrip
  LeanQbe.T.Arm64.armBfmXmlRow_wf
  LeanQbe.T.Arm64.armBfmXmlRow_disjoint_table
  LeanQbe.T.Arm64.armBfmPackWord_roundtrip
  LeanQbe.T.Arm64.armBitfieldInsert?_asmV2_roundtrip
  LeanQbeTest.T.Arm64BitfieldIselTest.witness_ubfx_w32_zero_upper
  LeanQbeTest.T.Arm64BitfieldIselTest.witness_sbfx_w64_negative
  LeanQbeTest.T.Arm64BitfieldIselTest.witness_ubfiz_w32_zero_upper
  LeanQbeTest.T.Arm64BitfieldIselTest.witness_bfi_w64_inplace
  LeanQbeTest.T.Arm64BitfieldIselTest.witness_bfxil_w32_alias_x17
  LeanQbeTest.T.Arm64BitfieldIselTest.armBitfield?_pureB_IselPair3
  LeanQbeTest.T.Arm64BitfieldIselTest.armBitfieldInsert?_pureB_IselPair3

end LeanQbeTest.T.Arm64BitfieldIselTest
