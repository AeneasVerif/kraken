module

import LeanQbe.T.Arm64.IselExtOpsLemmas
meta import LeanQbe.T.Arm64.IselExtOps
meta import LeanQbe.T.Arm64.AsmV2.Sound
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.AArch64.Parser

/-!
# Arm64 Extended Ops Unit Tests (`Arm64ExtOpsTest`)

Tests `LeanQbe.T.Arm64.IselExtOps` and `IselExtOpsLemmas`:
1. Dynamic `CINC`/`CINV`/`CSINC`/`CSINV` across `[8, 16, 32, 64]`, `.imm`/`.flag`/`.gpr` conds,
   aliasing, negative bounds, and concrete `FallsTo` witnesses (with 32-bit upper-half zeroing).
2. Inverted-operand bitwise ops (`BIC`, `ORN`, `EON`) across `{32, 64}` × `{lsl, lsr, asr}`,
   unshifted `armInvBitwise?`, negative bounds, and concrete `FallsTo` witnesses.
3. Shifted `TST` (`ANDS_s`) & shifted/negated/immediate `CMN` (`ADDS_s`/`ADDS_e`), including
   `0` and `intMin` edge cases on `.eq`/`.ne`, `S0`/`S12` immediates, and `FallsTo` witnesses.
4. `AsmV2` `encodeInstr` / `decodeWord` round-trips (kernel theorems + MetaM sweep).
5. `Std3Guard` `#assert_std3` verification (`<= std3`) on all theorems.
-/

section

namespace LeanQbeTest.T.Arm64ExtOpsTest

open Kraken.AArch64
open LeanQbe.T
open LeanQbe.T.Arm64
open LeanQbe.T.Arm64.AsmV2
open Kraken.AArch64.Parser

/-! ## 1. Dynamic `CINC` / `CINV` / `CSINC` / `CSINV` Matrix & Edge Cases -/

private def okSelExt (op : ArmCondSelExtOp) (n : Nat) (pc : PArg Reg Empty ArmCond .bool)
    (ra rb rd : Reg) (opFirst : Bool) (wantLen : Nat) (wantClob : FlagMask) : Bool :=
  match armSelectExt? op n pc ra rb opFirst rd with
  | some (ds, clob) => ds.length == wantLen && clob == wantClob
  | none => false

example :
    -- CINC/CINV/CSINC/CSINV at 8, 16, 32, 64 with .flag, .gpr, and .imm conditions
    okSelExt .inc 8  (.flag .eq) (.reg .X1) (.reg .X1) (.reg .X0) true  1 maskNone &&
    okSelExt .inc 16 (.flag .ne) (.reg .X1) (.reg .X2) (.reg .X0) false 1 maskNone &&
    okSelExt .inc 32 (.flag .lt) (.reg .X1) (.reg .X2) (.reg .X0) true  1 maskNone &&
    okSelExt .inc 64 (.flag .ge) (.reg .X1) (.reg .X2) (.reg .X0) false 1 maskNone &&
    okSelExt .inv 8  (.flag .eq) (.reg .X1) (.reg .X1) (.reg .X0) true  1 maskNone &&
    okSelExt .inv 16 (.flag .hi) (.reg .X1) (.reg .X2) (.reg .X0) false 1 maskNone &&
    okSelExt .inv 32 (.flag .ls) (.reg .X1) (.reg .X2) (.reg .X0) true  1 maskNone &&
    okSelExt .inv 64 (.flag .gt) (.reg .X1) (.reg .X2) (.reg .X0) false 1 maskNone &&
    okSelExt .inc 32 (.gpr (.reg .X3)) (.reg .X1) (.reg .X2) (.reg .X0) true  2 maskNZCV &&
    okSelExt .inv 64 (.gpr (.reg .X3)) (.reg .X1) (.reg .X2) (.reg .X0) false 2 maskNZCV &&
    okSelExt .inc 32 (.imm true)  (.reg .X1) (.reg .X2) (.reg .X0) true  1 maskNone &&
    okSelExt .inc 32 (.imm false) (.reg .X1) (.reg .X2) (.reg .X0) true  1 maskNone &&
    okSelExt .inv 64 (.imm true)  (.reg .X1) (.reg .X2) (.reg .X0) true  1 maskNone &&
    okSelExt .inv 64 (.imm false) (.reg .X1) (.reg .X2) (.reg .X0) true  1 maskNone = true := by
  rfl

-- Exact instruction forms & register aliasing (`rd = ra = rb = rc`)
example :
    armCinc? 64 (.flag .eq) (.reg .X4) true (.reg .X4) =
      some (⸨prog| cinc x4, x4, eq ⸩, maskNone) ∧
    armCinv? 32 (.flag .lt) (.reg .X5) true (.reg .X5) =
      some (⸨prog| cinv w5, w5, lt ⸩, maskNone) ∧
    armSelectInc? 32 (.flag .ne) (.reg .X1) (.reg .X2) false (.reg .X0) =
      some (⸨prog| csinc w0, w1, w2, ne ⸩, maskNone) ∧
    armSelectInv? 64 (.flag .hi) (.reg .X1) (.reg .X2) false (.reg .X0) =
      some (⸨prog| csinv x0, x1, x2, hi ⸩, maskNone) ∧
    armCinc? 32 (.gpr (.reg .X0)) (.reg .X0) true (.reg .X0) =
      some (⸨prog|
        ands wzr, w0, #1
        csinc w0, w0, w0, eq
      ⸩, maskNZCV) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

-- Negative boundary checks for armSelectExt?
example :
    (armSelectExt? .inc 7  (.flag .eq) (.reg .X1) (.reg .X2) true (.reg .X0)).isNone &&
    (armSelectExt? .inv 128 (.flag .eq) (.reg .X1) (.reg .X2) true (.reg .X0)).isNone &&
    (armSelectExt? .inc 64 (.flag .eq) .SP (.reg .X2) true (.reg .X0)).isNone &&
    (armSelectExt? .inc 64 (.flag .eq) (.reg .X1) .SP true (.reg .X0)).isNone &&
    (armSelectExt? .inc 64 (.flag .eq) (.reg .X1) (.reg .X2) true .SP).isNone &&
    (armSelectExt? .inv 32 (.gpr .SP) (.reg .X1) (.reg .X2) false (.reg .X0)).isNone = true := by
  rfl

/-- Concrete 32-bit `CINC` witness: wraparound `0xffffffff + 1 = 0` and upper-32 zeroing. -/
theorem witness_cinc_w32_wrap_zero_upper (h : Host) (s : MachineData)
    (hx : armMach.getGpr s (.reg .X1) = 0xaaaa_bbbb_ffff_ffff#64)
    (hc : ArmCond.eq.interp s.status = true) (post : MachineState → Prop) :
    armMach.FallsTo armCondReads h 1
      [ins (.CSINC (zr .X0 .W32) (zr .X1 .W32) (zr .X1 .W32) ArmCond.ne.toKraken)]
      (.reg .X0 :: armScratch) [] maskNone s
      (fun s' =>
        armMach.getGpr s' (.reg .X0) = 0x0000_0000_0000_0000#64 ∧
        armMach.mem s' = armMach.mem s)
      post := by
  have hspec := armCinc_spec (h := h) (k := 1) (n := 32)
    (pc := .flag .eq) (rx := .reg .X1) (incFirst := true) (rd := .reg .X0)
    (c := [ins (.CSINC (zr .X0 .W32) (zr .X1 .W32) (zr .X1 .W32) ArmCond.ne.toKraken)])
    (clob := maskNone) (vc := true) (vx := 0xffff_ffff#32)
    rfl (by simpa [Machine.PArgHolds, armMach] using hc)
    (by rw [hx]; simp [GprHolds]) (post := post)
  intro hinfix hcont
  refine hspec hinfix (fun s' ⟨_, hz, hmem⟩ hfr => hcont s' ⟨?_, hmem⟩ hfr)
  simpa using hz rfl rfl

/-- Concrete 64-bit `CSINV` witness with `.gpr` boolean condition (`select rc x (~y)`). -/
theorem witness_csinv_w64_gpr_cond (h : Host) (s : MachineData)
    (hc : armMach.getGpr s (.reg .X3) = 0x0000_0000_0000_0000#64)
    (ha : armMach.getGpr s (.reg .X1) = 0x1111_2222_3333_4444#64)
    (hb : armMach.getGpr s (.reg .X2) = 0x0000_ffff_0000_ffff#64)
    (post : MachineState → Prop) :
    armMach.FallsTo armCondReads h 1
      (armSelectInv? 64 (.gpr (.reg .X3)) (.reg .X1) (.reg .X2) false (.reg .X0)).get!.1
      (.reg .X0 :: armScratch) [] maskNZCV s
      (fun s' =>
        GprHolds (armMach.getGpr s' (.reg .X0)) (.bits 64) 0xffff_0000_ffff_0000#64 ∧
        armMach.mem s' = armMach.mem s)
      post := by
  have hspec := armSelectInv_spec (h := h) (k := 1) (n := 64)
    (pc := .gpr (.reg .X3)) (ra := .reg .X1) (rb := .reg .X2) (invFirst := false) (rd := .reg .X0)
    (c := (armSelectInv? 64 (.gpr (.reg .X3)) (.reg .X1) (.reg .X2) false (.reg .X0)).get!.1)
    (clob := maskNZCV) (vc := false) (va := 0x1111_2222_3333_4444#64)
    (vb := 0x0000_ffff_0000_ffff#64) (s := s)
    rfl
    (by simp only [Machine.PArgHolds, GprHolds]
        rw [show Arm64.get s (.reg .X3) = 0#64 from hc]
        decide)
    (by rw [ha]; simp [GprHolds]) (by rw [hb]; simp [GprHolds]) (post := post)
  intro hinfix hcont
  refine hspec hinfix (fun s' ⟨hg, _, hmem⟩ hfr => hcont s' ⟨?_, hmem⟩ hfr)
  simpa using hg

/-! ## 2. Inverted-Operand Bitwise Ops (`BIC` / `ORN` / `EON`) Matrix & Witnesses -/

private def okInvBit (w : Nat) (c : OpCode [.bits w, .bits w] [.bits w])
    (sh : ArmShiftOp) (k : Nat) : Bool :=
  match armShiftedInvBitwise? w c (.reg .X1) (.reg .X2) sh k (.reg .X0) with
  | some ([_], clob) => clob == maskNone
  | _ => false

private def allShiftsInvBit (w : Nat) (c : OpCode [.bits w, .bits w] [.bits w])
    (k1 k2 k3 : Nat) : Bool :=
  okInvBit w c .lsl 0 && okInvBit w c .lsl k1 &&
  okInvBit w c .lsr 0 && okInvBit w c .lsr k2 &&
  okInvBit w c .asr 0 && okInvBit w c .asr k3

-- Exhaustive 18-way matrix (3 opcodes × 2 widths × 3 shifts, k=0 and k=w-1) + unshifted
example :
    allShiftsInvBit 32 (.and _) 31 15 31 &&
    allShiftsInvBit 64 (.and _) 63 29 63 &&
    allShiftsInvBit 32 (.or  _) 31 11 31 &&
    allShiftsInvBit 64 (.or  _) 63 44 63 &&
    allShiftsInvBit 32 (.xor _) 31  7 31 &&
    allShiftsInvBit 64 (.xor _) 63 51 63 &&
    (armInvBitwise? 32 (.and _) (.reg .X1) (.reg .X2) (.reg .X0)).isSome &&
    (armInvBitwise? 64 (.or  _) (.reg .X1) (.reg .X2) (.reg .X0)).isSome &&
    (armInvBitwise? 64 (.xor _) (.reg .X1) (.reg .X2) (.reg .X0)).isSome = true := by
  rfl

-- Exact instructions & negative bounds for BIC/ORN/EON
example :
    armInvBitwise? 32 (.and _) (.reg .X1) (.reg .X2) (.reg .X0) =
      some (⸨prog| bic w0, w1, w2 ⸩, maskNone) ∧
    armInvBitwise? 64 (.or _) (.reg .X1) (.reg .X2) (.reg .X0) =
      some (⸨prog| orn x0, x1, x2 ⸩, maskNone) ∧
    armShiftedInvBitwise? 64 (.xor _) (.reg .X1) (.reg .X2) .asr 9 (.reg .X0) =
      some (⸨prog| eon x0, x1, x2, asr #9 ⸩, maskNone) := by
  exact ⟨rfl, rfl, rfl⟩

example :
    (armShiftedInvBitwise? 32 (.and _) (.reg .X1) (.reg .X2) .lsl 32 (.reg .X0)).isNone &&
    (armShiftedInvBitwise? 64 (.or  _) (.reg .X1) (.reg .X2) .lsr 64 (.reg .X0)).isNone &&
    (armShiftedInvBitwise? 16 (.xor _) (.reg .X1) (.reg .X2) .lsl 1  (.reg .X0)).isNone &&
    (armShiftedInvBitwise? 64 (.add _) (.reg .X1) (.reg .X2) .lsl 1  (.reg .X0)).isNone &&
    (armShiftedInvBitwise? 64 (.and _) .SP (.reg .X2) .lsl 1 (.reg .X0)).isNone &&
    (armShiftedInvBitwise? 64 (.or  _) (.reg .X1) .SP .lsl 1 (.reg .X0)).isNone &&
    (armShiftedInvBitwise? 64 (.xor _) (.reg .X1) (.reg .X2) .lsl 1 .SP).isNone = true := by
  rfl

/-- Concrete 32-bit `BIC` witness proving upper-32 zeroing. -/
theorem witness_bic_w32_zero_upper (h : Host) (s : MachineData)
    (ha : armMach.getGpr s (.reg .X1) = 0xaaaa_bbbb_0000_ff0f#64)
    (hb : armMach.getGpr s (.reg .X2) = 0xcccc_dddd_0000_00ff#64)
    (post : MachineState → Prop) :
    armMach.FallsTo armCondReads h 1
      [armInvBitwiseDirI .bic .W32 .X0 .X1 .X2 .lsl 4]
      (.reg .X0 :: armScratch) [] maskNone s
      (fun s' =>
        armMach.getGpr s' (.reg .X0) = 0x0000_0000_0000_f00f#64 ∧
        armMach.mem s' = armMach.mem s)
      post := by
  have hspec := armShiftedInvBitwise_zero32 h (steps := 1) (.and _) (.reg .X1) (.reg .X2) .lsl 4
    (.reg .X0) [armInvBitwiseDirI .bic .W32 .X0 .X1 .X2 .lsl 4] maskNone rfl s
    0x0000_ff0f#32 0x0000_00ff#32
    (by rw [ha]; simp [GprHolds]) (by rw [hb]; simp [GprHolds]) post
  intro hinfix hcont
  refine hspec hinfix (fun s' ⟨hw, hmem, hfr⟩ hfr' => hcont s' ⟨?_, hmem⟩ hfr')
  dsimp only [OpCode.wp, lift2] at hw
  simpa [ArmShiftOp.eval] using hw

/-- Concrete 64-bit `EON` witness with `asr`. -/
theorem witness_eon_w64_asr (h : Host) (s : MachineData)
    (ha : armMach.getGpr s (.reg .X1) = 0x0000_0000_0000_00ff#64)
    (hb : armMach.getGpr s (.reg .X2) = 0x8000_0000_0000_0000#64)
    (post : MachineState → Prop) :
    armMach.FallsTo armCondReads h 1
      [armInvBitwiseDirI .eon .W64 .X0 .X1 .X2 .asr 63]
      (.reg .X0 :: armScratch) [] maskNone s
      (fun s' =>
        GprHolds (armMach.getGpr s' (.reg .X0)) (.bits 64) 0x0000_0000_0000_00ff#64 ∧
        armMach.mem s' = armMach.mem s)
      post := by
  have hspec := armShiftedInvBitwise_spec h (steps := 1) (.xor _) (.reg .X1) (.reg .X2) .asr 63
    (.reg .X0) [armInvBitwiseDirI .eon .W64 .X0 .X1 .X2 .asr 63] maskNone rfl s
    0x0000_0000_0000_00ff#64 0x8000_0000_0000_0000#64
    (by rw [ha]; simp [GprHolds]) (by rw [hb]; simp [GprHolds]) post
  intro hinfix hcont
  refine hspec hinfix (fun s' ⟨hw, hmem, hfr⟩ hfr' => hcont s' ⟨?_, hmem⟩ hfr')
  dsimp only [OpCode.wp, lift2] at hw
  simpa [ArmShiftOp.eval] using hw

/-! ## 3. Shifted `TST` & Shifted / Negated / Immediate `CMN` Tests -/

example :
    (armShiftedTest? false 32 (.reg .X1) (.reg .X2) .lsl 3 false (.flag .eq)).isSome &&
    (armShiftedTest? true  64 (.reg .X1) (.reg .X2) .lsr 17 true (.gpr (.reg .X0))).isSome &&
    (armShiftedTest? false 64 (.reg .X1) (.reg .X2) .asr 63 false (.gpr (.reg .X0))).isSome &&
    (armShiftedTest? false 32 (.reg .X1) (.reg .X2) .lsl 32 false (.flag .eq)).isNone &&
    (armShiftedTest? false 32 (.reg .X1) (.reg .X2) .lsl 3 false (.flag .ne)).isNone &&
    (armShiftedCmnZero? .eq  64 (.reg .X1) (.reg .X2) .lsl 3 false (.flag .eq)).isSome &&
    (armShiftedCmnZero? .ne  32 (.reg .X1) (.reg .X2) .lsr 5 true  (.gpr (.reg .X0))).isSome &&
    (armShiftedCmnZero? .slt 64 (.reg .X1) (.reg .X2) .asr 9 false (.flag .mi)).isSome &&
    (armShiftedCmnZero? .sge 32 (.reg .X1) (.reg .X2) .lsl 1 false (.flag .pl)).isSome &&
    (armShiftedCmnZero? .ule 64 (.reg .X1) (.reg .X2) .lsl 2 false (.flag .eq)).isSome &&
    (armShiftedCmnZero? .ugt 32 (.reg .X1) (.reg .X2) .lsl 2 false (.flag .ne)).isSome &&
    (armShiftedCmnZero? .ult 64 (.reg .X1) (.reg .X2) .lsl 2 false (.flag .cc)).isNone &&
    (armShiftedCmnNeg? .eq  32 (.reg .X1) (.reg .X2) .lsl 2 false (.flag .eq)).isSome &&
    (armShiftedCmnNeg? .slt 64 (.reg .X1) (.reg .X2) .lsr 4 true  (.gpr (.reg .X0))).isSome &&
    (armCmnNeg? .ne 64 (.reg .X1) (.reg .X2) false (.flag .ne)).isSome &&
    (armCmnImmZero? .eq  64 (.reg .X1) 42#64 (.flag .eq)).isSome &&
    (armCmnImmZero? .slt 32 (.reg .X1) 0x123000#32 (.flag .mi)).isSome &&
    (armCmnImmZero? .eq  32 (.reg .X1) 0x12345#32 (.flag .eq)).isNone &&
    (armCmnImmNeg?  .sgt 64 (.reg .X1) 0xfff#64 false (.gpr (.reg .X0))).isSome = true := by
  rfl

/-- Concrete shifted `TST` witness into `.gpr` (`AbiGprHolds`). -/
theorem witness_shifted_tst_w32 (h : Host) (s : MachineData)
    (ha : armMach.getGpr s (.reg .X1) = 0xaaaa_bbbb_0000_00f0#64)
    (hb : armMach.getGpr s (.reg .X2) = 0xcccc_dddd_0000_000f#64)
    (post : MachineState → Prop) :
    armMach.FallsTo armCondReads h 1
      [.instr (armShiftedTestInstrI .W32 .X1 .X2 .lsl 4), .instr (armCset64I .X0 .ne)]
      ([.reg .X0] ++ armScratch) [] maskNZCV s
      (fun s' =>
        AbiGprHolds (armMach.getGpr s' (.reg .X0)) .bool true ∧
        armMach.mem s' = armMach.mem s)
      post := by
  have hspec := armShiftedTest_spec h (steps := 1) (neg := true) (w := 32)
    (.reg .X1) (.reg .X2) .lsl 4 false (.gpr (.reg .X0))
    [.instr (armShiftedTestInstrI .W32 .X1 .X2 .lsl 4), .instr (armCset64I .X0 .ne)]
    maskNZCV rfl s
    0x0000_00f0#32 0x0000_000f#32
    (by rw [ha]; simp [GprHolds]) (by rw [hb]; simp [GprHolds]) post
  intro hinfix hcont
  refine hspec hinfix (fun s' ⟨_, habi, _, _, hmem⟩ hfr => hcont s' ⟨?_, hmem⟩ hfr)
  simpa [ArmShiftOp.eval, CmpOp.evalBits] using habi (.reg .X0) rfl

/-- Concrete `CMN` edge-case witness with `vb = 0x8000_0000#32` (`intMin 32`) on `.eq`:
`armShiftedCmnNeg_eqNe_spec` holds unconditionally without non-`intMin` hypothesis. -/
theorem witness_cmn_neg_intmin_eq (h : Host) (s : MachineData)
    (ha : armMach.getGpr s (.reg .X1) = 0x0000_0000_8000_0000#64)
    (hb : armMach.getGpr s (.reg .X2) = 0x0000_0000_8000_0000#64)
    (post : MachineState → Prop) :
    armMach.FallsTo armCondReads h 1
      [.instr (armShiftedCmnInstrI .W32 .X1 .X2 .lsl 0), .instr (armCset64I .X0 .eq)]
      ([.reg .X0] ++ armScratch) [] maskNZCV s
      (fun s' =>
        AbiGprHolds (armMach.getGpr s' (.reg .X0)) .bool true ∧
        armMach.mem s' = armMach.mem s)
      post := by
  have hspec := armCmnNeg_eqNe_spec h (steps := 1) (o := .eq) (w := 32) (Or.inl rfl)
    (.reg .X1) (.reg .X2) false (.gpr (.reg .X0))
    [.instr (armShiftedCmnInstrI .W32 .X1 .X2 .lsl 0), .instr (armCset64I .X0 .eq)]
    maskNZCV rfl s
    0x8000_0000#32 0x8000_0000#32
    (by rw [ha]; simp [GprHolds]) (by rw [hb]; simp [GprHolds]) post
  intro hinfix hcont
  refine hspec hinfix (fun s' ⟨_, habi, hmem⟩ hfr => hcont s' ⟨?_, hmem⟩ hfr)
  simpa [CmpOp.evalBits] using habi (.reg .X0) rfl

/-! ## 4. `AsmV2` `encodeInstr` / `decodeWord` Round-Trips -/

theorem roundtrip_cinc64 :
    ∃ w, encodeInstr rNoneLbl rNonePool
        (armSelectExtInstrI .inc .W64 .X0 .X1 .X1 .ne) = .ok w ∧
      ∃ dec, decodeWord w = some dec ∧
        ArmMatchesKraken dec (armSelectExtInstrI .inc .W64 .X0 .X1 .X1 .ne)
          0 (fun _ => none) (fun _ => none) :=
  armSelectExtInstr_asmV2_roundtrip .inc .W64 .X0 .X1 .X1 .ne

theorem roundtrip_csinv32 :
    ∃ w, encodeInstr rNoneLbl rNonePool
        (armSelectExtInstrI .inv .W32 .X2 .X3 .X4 .lt) = .ok w ∧
      ∃ dec, decodeWord w = some dec ∧
        ArmMatchesKraken dec (armSelectExtInstrI .inv .W32 .X2 .X3 .X4 .lt)
          0 (fun _ => none) (fun _ => none) :=
  armSelectExtInstr_asmV2_roundtrip .inv .W32 .X2 .X3 .X4 .lt

theorem roundtrip_orn64_asr :
    ∃ w, encodeInstr rNoneLbl rNonePool
        (armInvBitwiseInstrI .orn .W64 .X0 .X1 .X2 .asr 19) = .ok w ∧
      ∃ dec, decodeWord w = some dec ∧
        ArmMatchesKraken dec (armInvBitwiseInstrI .orn .W64 .X0 .X1 .X2 .asr 19)
          0 (fun _ => none) (fun _ => none) :=
  armOrnInstr_asmV2_roundtrip .W64 .X0 .X1 .X2 .asr 19 (by decide)

theorem roundtrip_shifted_tst32 :
    ∃ w, encodeInstr rNoneLbl rNonePool
        (armShiftedTestInstrI .W32 .X1 .X2 .lsr 31) = .ok w ∧
      ∃ dec, decodeWord w = some dec ∧
        ArmMatchesKraken dec (armShiftedTestInstrI .W32 .X1 .X2 .lsr 31)
          0 (fun _ => none) (fun _ => none) :=
  armShiftedTestInstr_asmV2_roundtrip .W32 .X1 .X2 .lsr 31 (by decide)

theorem roundtrip_shifted_cmn64 :
    ∃ w, encodeInstr rNoneLbl rNonePool
        (armShiftedCmnInstrI .W64 .X3 .X4 .lsl 63) = .ok w ∧
      ∃ dec, decodeWord w = some dec ∧
        ArmMatchesKraken dec (armShiftedCmnInstrI .W64 .X3 .X4 .lsl 63)
          0 (fun _ => none) (fun _ => none) :=
  armShiftedCmnInstr_asmV2_roundtrip .W64 .X3 .X4 .lsl 63 (by decide)

theorem roundtrip_cmn_imm_s12 :
    ∃ w, encodeInstr rNoneLbl rNonePool
        (armCmnImmInstrI .W64 .X5 (.imm { imm := .int64 0x123, shift := .S12 })) = .ok w ∧
      ∃ dec, decodeWord w = some dec ∧
        ArmMatchesKraken dec
          (armCmnImmInstrI .W64 .X5 (.imm { imm := .int64 0x123, shift := .S12 }))
          0 (fun _ => none) (fun _ => none) :=
  armCmnImmInstr_asmV2_roundtrip .W64 .X5 (0x123000#64) _
    (by rfl : armImm12? (0x123000#64) = some (.imm { imm := .int64 0x123, shift := .S12 }))

private meta def checkAsmV2Dirs (tag : String) (dirs : List Directive) : Lean.MetaM Unit := do
  for d in dirs do
    match d with
    | .instr ins =>
      let w ← match encodeInstr (fun _ => .error "none") (fun _ => .error "none") ins with
        | .ok w => pure w
        | .error e => throwError "{tag}: encodeInstr failed for {repr ins}: {e}"
      if (decodeWord w).isNone then
        throwError "{tag}: decodeWord returned none for {w}"
    | _ => pure ()

run_meta do
  let samples : List (String × Option (List Directive × FlagMask)) :=
    [ ("cinc_32_flag", armCinc? 32 (.flag .eq) (.reg .X1) true (.reg .X0))
    , ("cinc_64_gpr",  armCinc? 64 (.gpr (.reg .X3)) (.reg .X1) false (.reg .X0))
    , ("cinv_32_immT", armCinv? 32 (.imm true) (.reg .X1) true (.reg .X0))
    , ("cinv_64_immF", armCinv? 64 (.imm false) (.reg .X1) true (.reg .X0))
    , ("csinc_64_flag", armSelectInc? 64 (.flag .lt) (.reg .X1) (.reg .X2) true (.reg .X0))
    , ("csinv_32_gpr",  armSelectInv? 32 (.gpr (.reg .X4)) (.reg .X1) (.reg .X2) false (.reg .X0))
    , ("orn_32_lsl",   armShiftedInvBitwise? 32 (.or _) (.reg .X1) (.reg .X2) .lsl 31 (.reg .X0))
    , ("orn_64_asr",   armShiftedInvBitwise? 64 (.or _) (.reg .X1) (.reg .X2) .asr 63 (.reg .X0))
    , ("tst_32_lsl",   armShiftedTest? false 32 (.reg .X1) (.reg .X2) .lsl 0 false (.flag .eq))
    , ("tst_64_lsr",
       armShiftedTest? true 64 (.reg .X1) (.reg .X2) .lsr 63 true (.gpr (.reg .X0)))
    , ("cmn_z_32_asr",
       armShiftedCmnZero? .slt 32 (.reg .X1) (.reg .X2) .asr 15 false (.flag .mi))
    , ("cmn_z_64_lsl",
       armShiftedCmnZero? .eq 64 (.reg .X1) (.reg .X2) .lsl 63 true (.gpr (.reg .X0)))
    , ("cmn_n_32_eq",  armShiftedCmnNeg? .eq 32 (.reg .X1) (.reg .X2) .lsl 4 false (.flag .eq))
    , ("cmn_n_64_sgt", armCmnNeg? .sgt 64 (.reg .X1) (.reg .X2) true (.gpr (.reg .X0)))
    , ("cmn_imm_s0",   armCmnImmZero? .ne 32 (.reg .X1) 42#32 (.flag .ne))
    , ("cmn_imm_s12",  armCmnImmNeg? .eq 64 (.reg .X1) 0xabc000#64 false (.gpr (.reg .X0))) ]
  for (tag, res) in samples do
    let some (dirs, _) := res
      | throwError "{tag}: emitter returned none"
    checkAsmV2Dirs tag dirs

/-! ## 5. Standard-Axiom Audit (`<= std3`) -/

#assert_std3 LeanQbe.T.Arm64.armSelectExt_noLab
#assert_std3 LeanQbe.T.Arm64.armSelectExt_spec
#assert_std3 LeanQbe.T.Arm64.armSelectInc_spec
#assert_std3 LeanQbe.T.Arm64.armSelectInv_spec
#assert_std3 LeanQbe.T.Arm64.armCinc_spec
#assert_std3 LeanQbe.T.Arm64.armCinv_spec
#assert_std3 LeanQbe.T.Arm64.armShiftedInvBitwise_noLab
#assert_std3 LeanQbe.T.Arm64.armShiftedInvBitwise_wp
#assert_std3 LeanQbe.T.Arm64.armShiftedInvBitwise_spec
#assert_std3 LeanQbe.T.Arm64.armShiftedInvBitwise_zero32
#assert_std3 LeanQbe.T.Arm64.armInvBitwise_spec
#assert_std3 LeanQbe.T.Arm64.armShiftedTest_noLab
#assert_std3 LeanQbe.T.Arm64.armShiftedTest_wp
#assert_std3 LeanQbe.T.Arm64.armShiftedTest_spec
#assert_std3 LeanQbe.T.Arm64.armCmnZeroCond_adds
#assert_std3 LeanQbe.T.Arm64.adds_eq_subs_neg_exact
#assert_std3 LeanQbe.T.Arm64.armShiftedCmnZero_spec
#assert_std3 LeanQbe.T.Arm64.armShiftedCmnNeg_eqNe_spec
#assert_std3 LeanQbe.T.Arm64.armShiftedCmnNeg_spec
#assert_std3 LeanQbe.T.Arm64.armCmnNeg_eqNe_spec
#assert_std3 LeanQbe.T.Arm64.armCmnNeg_spec
#assert_std3 LeanQbe.T.Arm64.armCmnImmZero_spec
#assert_std3 LeanQbe.T.Arm64.armCmnImmNeg_spec
#assert_std3 LeanQbe.T.Arm64.armSelectExt_pure
#assert_std3 LeanQbe.T.Arm64.armShiftedInvBitwise_pure
#assert_std3 LeanQbe.T.Arm64.armInvBitwise_pure
#assert_std3 LeanQbe.T.Arm64.armShiftedTest_pure
#assert_std3 LeanQbe.T.Arm64.armShiftedCmnZero_pure
#assert_std3 LeanQbe.T.Arm64.armShiftedCmnNeg_pure
#assert_std3 LeanQbe.T.Arm64.armCmnImmZero_pure
#assert_std3 LeanQbe.T.Arm64.armCmnImmNeg_pure
#assert_std3 LeanQbe.T.Arm64.armSelectExtInstr_asmV2_roundtrip
#assert_std3 LeanQbe.T.Arm64.armSelectExtConstTrueInstr_asmV2_roundtrip
#assert_std3 LeanQbe.T.Arm64.armOrnInstr_asmV2_roundtrip
#assert_std3 LeanQbe.T.Arm64.armShiftedTestInstr_asmV2_roundtrip
#assert_std3 LeanQbe.T.Arm64.armShiftedCmnInstr_asmV2_roundtrip
#assert_std3 LeanQbe.T.Arm64.armCmnImmInstr_asmV2_roundtrip
#assert_std3 LeanQbeTest.T.Arm64ExtOpsTest.witness_cinc_w32_wrap_zero_upper
#assert_std3 LeanQbeTest.T.Arm64ExtOpsTest.witness_csinv_w64_gpr_cond
#assert_std3 LeanQbeTest.T.Arm64ExtOpsTest.witness_bic_w32_zero_upper
#assert_std3 LeanQbeTest.T.Arm64ExtOpsTest.witness_eon_w64_asr
#assert_std3 LeanQbeTest.T.Arm64ExtOpsTest.witness_shifted_tst_w32
#assert_std3 LeanQbeTest.T.Arm64ExtOpsTest.witness_cmn_neg_intmin_eq
#assert_std3 LeanQbeTest.T.Arm64ExtOpsTest.roundtrip_cinc64
#assert_std3 LeanQbeTest.T.Arm64ExtOpsTest.roundtrip_csinv32
#assert_std3 LeanQbeTest.T.Arm64ExtOpsTest.roundtrip_orn64_asr
#assert_std3 LeanQbeTest.T.Arm64ExtOpsTest.roundtrip_shifted_tst32
#assert_std3 LeanQbeTest.T.Arm64ExtOpsTest.roundtrip_shifted_cmn64
#assert_std3 LeanQbeTest.T.Arm64ExtOpsTest.roundtrip_cmn_imm_s12

end LeanQbeTest.T.Arm64ExtOpsTest
