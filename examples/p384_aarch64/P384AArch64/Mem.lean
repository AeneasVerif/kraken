import P384AArch64.FieldSpec
import P384AArch64.CurveSpec
import Mathlib.Tactic.LinearCombination
import Kraken.AArch64.OmniSemantics
import Kraken.AArch64.Sep
import Kraken.AArch64.AAPCS64
import Kraken.SeparationTactics

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512

open Std.ExtHashMap
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.AArch64.AAPCS64

namespace P384

abbrev Limbs6At (addr : BitVec 64) (x : Limbs6) : DataMem → Prop :=
  Word64At addr x.l0 ⋆
  Word64At (addr + 8#64) x.l1 ⋆
  Word64At (addr + 16#64) x.l2 ⋆
  Word64At (addr + 24#64) x.l3 ⋆
  Word64At (addr + 32#64) x.l4 ⋆
  Word64At (addr + 40#64) x.l5

abbrev LONE_montAt (addr : BitVec 64) : DataMem → Prop :=
  Limbs6At addr .LONE_mont

abbrev JacAt (addr : BitVec 64) (p : RawJacobianPoint) : DataMem → Prop :=
  Limbs6At addr p.X ⋆
  Limbs6At (addr + 48#64) p.Y ⋆
  Limbs6At (addr + 96#64) p.Z

abbrev AffAt (addr : BitVec 64) (p : RawAffinePoint) : DataMem → Prop :=
  Limbs6At addr p.X ⋆
  Limbs6At (addr + 48#64) p.Y

/-- Callee-saved SIMD/FP registers per AAPCS64 §6.1.2 (v8–v15, full 128-bit preservation is stronger than d8–d15). -/
abbrev SavedVRegs (t s : MachineData) : Prop :=
  s.vregs.V8  = t.vregs.V8  ∧ s.vregs.V9  = t.vregs.V9  ∧
  s.vregs.V10 = t.vregs.V10 ∧ s.vregs.V11 = t.vregs.V11 ∧
  s.vregs.V12 = t.vregs.V12 ∧ s.vregs.V13 = t.vregs.V13 ∧
  s.vregs.V14 = t.vregs.V14 ∧ s.vregs.V15 = t.vregs.V15

/-- Full AAPCS64 return contract including callee-saved SIMD registers `v8`–`v15`. -/
abbrev FullRet (d : Nat) (R : DataMem → Prop) (ra : Int64) (t s : MachineData) : Prop :=
  AAPCS64.Ret d R ra t s ∧ SavedVRegs t s

/-- Primary internal accumulator/result register tuple (`x16, x17, x19, x20, x21, x22`). -/
def RegLimbs (r : Reg64s) : Limbs6 :=
  ⟨r.X16.toBitVec, r.X17.toBitVec, r.X19.toBitVec,
   r.X20.toBitVec, r.X21.toBitVec, r.X22.toBitVec⟩

/-- Secondary input register tuple (`x10, x11, x12, x13, x14, x15`) used by `__ecp_nistz384_add_to`. -/
def AltLimbs (r : Reg64s) : Limbs6 :=
  ⟨r.X10.toBitVec, r.X11.toBitVec, r.X12.toBitVec,
   r.X13.toBitVec, r.X14.toBitVec, r.X15.toBitVec⟩

/-- Multiplicand register tuple (`x4, x5, x6, x7, x8, x9`) used by `__ecp_nistz384_{mul,sqr}_mont`. -/
def ArgLimbs (r : Reg64s) : Limbs6 :=
  ⟨r.X4.toBitVec, r.X5.toBitVec, r.X6.toBitVec,
   r.X7.toBitVec, r.X8.toBitVec, r.X9.toBitVec⟩

namespace InternalCC

/-- Registers preserved by all internal field helpers (`__ecp_nistz384_*`):
    `x0`, `sp`, `x24`–`x30`, and `vregs`. -/
abbrev SavedBase (t s : MachineData) : Prop :=
  s.regs.X0 = t.regs.X0 ∧ s.regs.SP = t.regs.SP ∧
  s.regs.X24 = t.regs.X24 ∧ s.regs.X25 = t.regs.X25 ∧
  s.regs.X26 = t.regs.X26 ∧ s.regs.X27 = t.regs.X27 ∧
  s.regs.X28 = t.regs.X28 ∧ s.regs.X29 = t.regs.X29 ∧
  s.regs.X30 = t.regs.X30 ∧ s.vregs = t.vregs

/-- Registers preserved by `__ecp_nistz384_{add_to,sub_from,sub_morf,div_by_2}`:
    also preserves `x3` and `x4`–`x9` (`ArgLimbs`)! -/
abbrev SavedAddSub (t s : MachineData) : Prop :=
  SavedBase t s ∧
  s.regs.X3 = t.regs.X3 ∧
  s.regs.X4 = t.regs.X4 ∧ s.regs.X5 = t.regs.X5 ∧
  s.regs.X6 = t.regs.X6 ∧ s.regs.X7 = t.regs.X7 ∧
  s.regs.X8 = t.regs.X8 ∧ s.regs.X9 = t.regs.X9

/-- Registers preserved by `__ecp_nistz384_mul_mont`: preserves `SavedBase` and `x2`, `x4`–`x9`?
    Note `__ecp_nistz384_mul_mont` clobbers `x1, x2, x3, x10..x23` and preserves `x0, x4..x9, x24..x30, sp, vregs`. -/
abbrev SavedMul (t s : MachineData) : Prop :=
  SavedBase t s ∧
  s.regs.X4 = t.regs.X4 ∧ s.regs.X5 = t.regs.X5 ∧
  s.regs.X6 = t.regs.X6 ∧ s.regs.X7 = t.regs.X7 ∧
  s.regs.X8 = t.regs.X8 ∧ s.regs.X9 = t.regs.X9

/-- Registers preserved by `__ecp_nistz384_sqr_mont`: clobbers `x1..x17, x19..x23`, preserves `SavedBase`. -/
abbrev SavedSqr (t s : MachineData) : Prop :=
  SavedBase t s

end InternalCC

/-! ### Register and VReg framing lemmas -/

@[simp] theorem getXReg_setXReg_self (regs : Reg64s) (r : XReg) (v : BitVec 64) :
    (regs.setXReg r v).getXReg r = UInt64.ofBitVec v := by
  cases r <;> rfl

theorem getXReg_setXReg_ne (regs : Reg64s) {r r' : XReg} (h : r ≠ r') (v : BitVec 64) :
    (regs.setXReg r v).getXReg r' = regs.getXReg r' := by
  cases r <;> cases r' <;> first | exact absurd rfl h | rfl

@[simp] theorem setXReg_SP (regs : Reg64s) (r : XReg) (v : BitVec 64) :
    (regs.setXReg r v).SP = regs.SP := by
  cases r <;> rfl

@[simp] theorem getRegOrSp64_setXReg_self (regs : Reg64s) (r : XReg) (v : BitVec 64) :
    (regs.setXReg r v).getRegOrSp64 (.reg r) = v := by
  simp [Reg64s.getRegOrSp64]

@[simp] theorem getRegOrZr64_setXReg_self (regs : Reg64s) (r : XReg) (v : BitVec 64) :
    (regs.setXReg r v).getRegOrZr64 (.reg r) = v := by
  simp [Reg64s.getRegOrZr64]

theorem getRegOrZr64_setXReg_ne (regs : Reg64s) {r r' : XReg} (h : r ≠ r') (v : BitVec 64) :
    (regs.setXReg r v).getRegOrZr64 (.reg r') = regs.getRegOrZr64 (.reg r') := by
  simp [Reg64s.getRegOrZr64, getXReg_setXReg_ne regs h v]

@[simp] theorem getRegOrZr64_setRegOrSp64_sp (regs : Reg64s) (r : XRegOrXzr) (v : BitVec 64) :
    (regs.setRegOrSp64 .SP v).getRegOrZr64 r = regs.getRegOrZr64 r := by
  cases r with
  | XZR => rfl
  | reg r => cases r <;> rfl

theorem setRegOrSp64_reg (regs : Reg64s) (r : XReg) (v : BitVec 64) :
    regs.setRegOrSp64 (.reg r) v = regs.setXReg r v := rfl
theorem setRegOrZr64_reg (regs : Reg64s) (r : XReg) (v : BitVec 64) :
    regs.setRegOrZr64 (.reg r) v = regs.setXReg r v := rfl
theorem setRegOrZr64_xzr (regs : Reg64s) (v : BitVec 64) :
    regs.setRegOrZr64 .XZR v = regs := rfl
theorem getRegOrSp64_sp (regs : Reg64s) :
    regs.getRegOrSp64 .SP = regs.SP.toBitVec := rfl
theorem getRegOrSp64_reg (regs : Reg64s) (r : XReg) :
    regs.getRegOrSp64 (.reg r) = (regs.getXReg r).toBitVec := rfl
theorem getRegOrZr64_xzr (regs : Reg64s) :
    regs.getRegOrZr64 .XZR = 0#64 := rfl
theorem getRegOrZr64_reg (regs : Reg64s) (r : XReg) :
    regs.getRegOrZr64 (.reg r) = (regs.getXReg r).toBitVec := rfl
theorem setRegOrSp64_sp_SP (regs : Reg64s) (v : BitVec 64) :
    (regs.setRegOrSp64 .SP v).SP = UInt64.ofBitVec v := rfl
theorem getXReg_setRegOrSp64_sp (regs : Reg64s) (r : XReg) (v : BitVec 64) :
    (regs.setRegOrSp64 .SP v).getXReg r = regs.getXReg r := by
  cases r <;> rfl

theorem setXReg_X0_self  (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X0  v).X0  = UInt64.ofBitVec v := rfl
theorem setXReg_X1_self  (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X1  v).X1  = UInt64.ofBitVec v := rfl
theorem setXReg_X2_self  (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X2  v).X2  = UInt64.ofBitVec v := rfl
theorem setXReg_X3_self  (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X3  v).X3  = UInt64.ofBitVec v := rfl
theorem setXReg_X4_self  (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X4  v).X4  = UInt64.ofBitVec v := rfl
theorem setXReg_X5_self  (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X5  v).X5  = UInt64.ofBitVec v := rfl
theorem setXReg_X6_self  (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X6  v).X6  = UInt64.ofBitVec v := rfl
theorem setXReg_X7_self  (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X7  v).X7  = UInt64.ofBitVec v := rfl
theorem setXReg_X8_self  (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X8  v).X8  = UInt64.ofBitVec v := rfl
theorem setXReg_X9_self  (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X9  v).X9  = UInt64.ofBitVec v := rfl
theorem setXReg_X10_self (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X10 v).X10 = UInt64.ofBitVec v := rfl
theorem setXReg_X11_self (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X11 v).X11 = UInt64.ofBitVec v := rfl
theorem setXReg_X12_self (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X12 v).X12 = UInt64.ofBitVec v := rfl
theorem setXReg_X13_self (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X13 v).X13 = UInt64.ofBitVec v := rfl
theorem setXReg_X14_self (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X14 v).X14 = UInt64.ofBitVec v := rfl
theorem setXReg_X15_self (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X15 v).X15 = UInt64.ofBitVec v := rfl
theorem setXReg_X16_self (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X16 v).X16 = UInt64.ofBitVec v := rfl
theorem setXReg_X17_self (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X17 v).X17 = UInt64.ofBitVec v := rfl
theorem setXReg_X18_self (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X18 v).X18 = UInt64.ofBitVec v := rfl
theorem setXReg_X19_self (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X19 v).X19 = UInt64.ofBitVec v := rfl
theorem setXReg_X20_self (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X20 v).X20 = UInt64.ofBitVec v := rfl
theorem setXReg_X21_self (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X21 v).X21 = UInt64.ofBitVec v := rfl
theorem setXReg_X22_self (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X22 v).X22 = UInt64.ofBitVec v := rfl
theorem setXReg_X23_self (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X23 v).X23 = UInt64.ofBitVec v := rfl
theorem setXReg_X24_self (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X24 v).X24 = UInt64.ofBitVec v := rfl
theorem setXReg_X25_self (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X25 v).X25 = UInt64.ofBitVec v := rfl
theorem setXReg_X26_self (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X26 v).X26 = UInt64.ofBitVec v := rfl
theorem setXReg_X27_self (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X27 v).X27 = UInt64.ofBitVec v := rfl
theorem setXReg_X28_self (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X28 v).X28 = UInt64.ofBitVec v := rfl
theorem setXReg_X29_self (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X29 v).X29 = UInt64.ofBitVec v := rfl
theorem setXReg_X30_self (regs : Reg64s) (v : BitVec 64) : (regs.setXReg .X30 v).X30 = UInt64.ofBitVec v := rfl

theorem setXReg_X0_ne  (regs : Reg64s) {r : XReg} (h : r ≠ .X0)  (v : BitVec 64) : (regs.setXReg r v).X0  = regs.X0  := getXReg_setXReg_ne regs h v
theorem setXReg_X1_ne  (regs : Reg64s) {r : XReg} (h : r ≠ .X1)  (v : BitVec 64) : (regs.setXReg r v).X1  = regs.X1  := getXReg_setXReg_ne regs h v
theorem setXReg_X2_ne  (regs : Reg64s) {r : XReg} (h : r ≠ .X2)  (v : BitVec 64) : (regs.setXReg r v).X2  = regs.X2  := getXReg_setXReg_ne regs h v
theorem setXReg_X3_ne  (regs : Reg64s) {r : XReg} (h : r ≠ .X3)  (v : BitVec 64) : (regs.setXReg r v).X3  = regs.X3  := getXReg_setXReg_ne regs h v
theorem setXReg_X4_ne  (regs : Reg64s) {r : XReg} (h : r ≠ .X4)  (v : BitVec 64) : (regs.setXReg r v).X4  = regs.X4  := getXReg_setXReg_ne regs h v
theorem setXReg_X5_ne  (regs : Reg64s) {r : XReg} (h : r ≠ .X5)  (v : BitVec 64) : (regs.setXReg r v).X5  = regs.X5  := getXReg_setXReg_ne regs h v
theorem setXReg_X6_ne  (regs : Reg64s) {r : XReg} (h : r ≠ .X6)  (v : BitVec 64) : (regs.setXReg r v).X6  = regs.X6  := getXReg_setXReg_ne regs h v
theorem setXReg_X7_ne  (regs : Reg64s) {r : XReg} (h : r ≠ .X7)  (v : BitVec 64) : (regs.setXReg r v).X7  = regs.X7  := getXReg_setXReg_ne regs h v
theorem setXReg_X8_ne  (regs : Reg64s) {r : XReg} (h : r ≠ .X8)  (v : BitVec 64) : (regs.setXReg r v).X8  = regs.X8  := getXReg_setXReg_ne regs h v
theorem setXReg_X9_ne  (regs : Reg64s) {r : XReg} (h : r ≠ .X9)  (v : BitVec 64) : (regs.setXReg r v).X9  = regs.X9  := getXReg_setXReg_ne regs h v
theorem setXReg_X10_ne (regs : Reg64s) {r : XReg} (h : r ≠ .X10) (v : BitVec 64) : (regs.setXReg r v).X10 = regs.X10 := getXReg_setXReg_ne regs h v
theorem setXReg_X11_ne (regs : Reg64s) {r : XReg} (h : r ≠ .X11) (v : BitVec 64) : (regs.setXReg r v).X11 = regs.X11 := getXReg_setXReg_ne regs h v
theorem setXReg_X12_ne (regs : Reg64s) {r : XReg} (h : r ≠ .X12) (v : BitVec 64) : (regs.setXReg r v).X12 = regs.X12 := getXReg_setXReg_ne regs h v
theorem setXReg_X13_ne (regs : Reg64s) {r : XReg} (h : r ≠ .X13) (v : BitVec 64) : (regs.setXReg r v).X13 = regs.X13 := getXReg_setXReg_ne regs h v
theorem setXReg_X14_ne (regs : Reg64s) {r : XReg} (h : r ≠ .X14) (v : BitVec 64) : (regs.setXReg r v).X14 = regs.X14 := getXReg_setXReg_ne regs h v
theorem setXReg_X15_ne (regs : Reg64s) {r : XReg} (h : r ≠ .X15) (v : BitVec 64) : (regs.setXReg r v).X15 = regs.X15 := getXReg_setXReg_ne regs h v
theorem setXReg_X16_ne (regs : Reg64s) {r : XReg} (h : r ≠ .X16) (v : BitVec 64) : (regs.setXReg r v).X16 = regs.X16 := getXReg_setXReg_ne regs h v
theorem setXReg_X17_ne (regs : Reg64s) {r : XReg} (h : r ≠ .X17) (v : BitVec 64) : (regs.setXReg r v).X17 = regs.X17 := getXReg_setXReg_ne regs h v
theorem setXReg_X18_ne (regs : Reg64s) {r : XReg} (h : r ≠ .X18) (v : BitVec 64) : (regs.setXReg r v).X18 = regs.X18 := getXReg_setXReg_ne regs h v
theorem setXReg_X19_ne (regs : Reg64s) {r : XReg} (h : r ≠ .X19) (v : BitVec 64) : (regs.setXReg r v).X19 = regs.X19 := getXReg_setXReg_ne regs h v
theorem setXReg_X20_ne (regs : Reg64s) {r : XReg} (h : r ≠ .X20) (v : BitVec 64) : (regs.setXReg r v).X20 = regs.X20 := getXReg_setXReg_ne regs h v
theorem setXReg_X21_ne (regs : Reg64s) {r : XReg} (h : r ≠ .X21) (v : BitVec 64) : (regs.setXReg r v).X21 = regs.X21 := getXReg_setXReg_ne regs h v
theorem setXReg_X22_ne (regs : Reg64s) {r : XReg} (h : r ≠ .X22) (v : BitVec 64) : (regs.setXReg r v).X22 = regs.X22 := getXReg_setXReg_ne regs h v
theorem setXReg_X23_ne (regs : Reg64s) {r : XReg} (h : r ≠ .X23) (v : BitVec 64) : (regs.setXReg r v).X23 = regs.X23 := getXReg_setXReg_ne regs h v
theorem setXReg_X24_ne (regs : Reg64s) {r : XReg} (h : r ≠ .X24) (v : BitVec 64) : (regs.setXReg r v).X24 = regs.X24 := getXReg_setXReg_ne regs h v
theorem setXReg_X25_ne (regs : Reg64s) {r : XReg} (h : r ≠ .X25) (v : BitVec 64) : (regs.setXReg r v).X25 = regs.X25 := getXReg_setXReg_ne regs h v
theorem setXReg_X26_ne (regs : Reg64s) {r : XReg} (h : r ≠ .X26) (v : BitVec 64) : (regs.setXReg r v).X26 = regs.X26 := getXReg_setXReg_ne regs h v
theorem setXReg_X27_ne (regs : Reg64s) {r : XReg} (h : r ≠ .X27) (v : BitVec 64) : (regs.setXReg r v).X27 = regs.X27 := getXReg_setXReg_ne regs h v
theorem setXReg_X28_ne (regs : Reg64s) {r : XReg} (h : r ≠ .X28) (v : BitVec 64) : (regs.setXReg r v).X28 = regs.X28 := getXReg_setXReg_ne regs h v
theorem setXReg_X29_ne (regs : Reg64s) {r : XReg} (h : r ≠ .X29) (v : BitVec 64) : (regs.setXReg r v).X29 = regs.X29 := getXReg_setXReg_ne regs h v
theorem setXReg_X30_ne (regs : Reg64s) {r : XReg} (h : r ≠ .X30) (v : BitVec 64) : (regs.setXReg r v).X30 = regs.X30 := getXReg_setXReg_ne regs h v

theorem setRegOrSp64_sp_X0  (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X0  = regs.X0  := rfl
theorem setRegOrSp64_sp_X1  (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X1  = regs.X1  := rfl
theorem setRegOrSp64_sp_X2  (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X2  = regs.X2  := rfl
theorem setRegOrSp64_sp_X3  (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X3  = regs.X3  := rfl
theorem setRegOrSp64_sp_X4  (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X4  = regs.X4  := rfl
theorem setRegOrSp64_sp_X5  (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X5  = regs.X5  := rfl
theorem setRegOrSp64_sp_X6  (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X6  = regs.X6  := rfl
theorem setRegOrSp64_sp_X7  (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X7  = regs.X7  := rfl
theorem setRegOrSp64_sp_X8  (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X8  = regs.X8  := rfl
theorem setRegOrSp64_sp_X9  (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X9  = regs.X9  := rfl
theorem setRegOrSp64_sp_X10 (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X10 = regs.X10 := rfl
theorem setRegOrSp64_sp_X11 (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X11 = regs.X11 := rfl
theorem setRegOrSp64_sp_X12 (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X12 = regs.X12 := rfl
theorem setRegOrSp64_sp_X13 (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X13 = regs.X13 := rfl
theorem setRegOrSp64_sp_X14 (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X14 = regs.X14 := rfl
theorem setRegOrSp64_sp_X15 (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X15 = regs.X15 := rfl
theorem setRegOrSp64_sp_X16 (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X16 = regs.X16 := rfl
theorem setRegOrSp64_sp_X17 (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X17 = regs.X17 := rfl
theorem setRegOrSp64_sp_X18 (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X18 = regs.X18 := rfl
theorem setRegOrSp64_sp_X19 (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X19 = regs.X19 := rfl
theorem setRegOrSp64_sp_X20 (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X20 = regs.X20 := rfl
theorem setRegOrSp64_sp_X21 (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X21 = regs.X21 := rfl
theorem setRegOrSp64_sp_X22 (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X22 = regs.X22 := rfl
theorem setRegOrSp64_sp_X23 (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X23 = regs.X23 := rfl
theorem setRegOrSp64_sp_X24 (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X24 = regs.X24 := rfl
theorem setRegOrSp64_sp_X25 (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X25 = regs.X25 := rfl
theorem setRegOrSp64_sp_X26 (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X26 = regs.X26 := rfl
theorem setRegOrSp64_sp_X27 (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X27 = regs.X27 := rfl
theorem setRegOrSp64_sp_X28 (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X28 = regs.X28 := rfl
theorem setRegOrSp64_sp_X29 (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X29 = regs.X29 := rfl
theorem setRegOrSp64_sp_X30 (regs : Reg64s) (v : BitVec 64) : (regs.setRegOrSp64 .SP v).X30 = regs.X30 := rfl

@[simp] theorem getVReg_setVReg_self (vr : VRegs) (r : VReg) (v : BitVec 128) :
    (vr.set r v).get r = v := by
  cases r <;> rfl

theorem getVReg_setVReg_ne (vr : VRegs) {r r' : VReg} (h : r ≠ r') (v : BitVec 128) :
    (vr.set r v).get r' = vr.get r' := by
  cases r <;> cases r' <;> first | exact absurd rfl h | rfl

/-! ### Separation logic & memory helpers -/

theorem sep_mp {m : DataMem} {P Q : DataMem → Prop} (heq : P = Q) (h : P m) : Q m :=
  heq ▸ h

theorem word64_to_owned {m : DataMem} {a v : BitVec 64} {R : DataMem → Prop}
    (h : m =⋆ Word64At a v ⋆ R) : m =⋆ Owned 8 a ⋆ R :=
  Owned.intro h (Int.toBytes_length 8 v.toInt)

theorem owned8_to_word64 {m : DataMem} {a : BitVec 64} {R : DataMem → Prop}
    (h : m =⋆ Owned 8 a ⋆ R) : ∃ v : BitVec 64, m =⋆ Word64At a v ⋆ R := by
  rcases h with ⟨m1, m2, hu, hd, ⟨bs, hlen, rfl⟩, hm2⟩
  refine ⟨BitVec.ofInt 64 (Int.ofBytes bs), bs.At a, m2, hu, hd, ?_, hm2⟩
  dsimp only [Word64At]
  congr 1
  simpa [BitVec.toInt_ofInt] using Int.toBytes_bmod_ofBytes 8 bs hlen

theorem owned48_eq (a : BitVec 64) :
    Owned 48 a =
      Owned 8 a ⋆ Owned 8 (a + 8#64) ⋆ Owned 8 (a + 16#64) ⋆
      Owned 8 (a + 24#64) ⋆ Owned 8 (a + 32#64) ⋆ Owned 8 (a + 40#64) := by
  rw [show (48 : Nat) = 8 + 40 from rfl, Owned.split 8 40 a (by omega)]
  rw [show (40 : Nat) = 8 + 32 from rfl, Owned.split 8 32 _ (by omega)]
  rw [show (32 : Nat) = 8 + 24 from rfl, Owned.split 8 24 _ (by omega)]
  rw [show (24 : Nat) = 8 + 16 from rfl, Owned.split 8 16 _ (by omega)]
  rw [show (16 : Nat) = 8 + 8 from rfl, Owned.split 8 8 _ (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ac_rfl

theorem owned48_to_limbs6 {m : DataMem} {a : BitVec 64} {R : DataMem → Prop}
    (h : m =⋆ Owned 48 a ⋆ R) : ∃ x : Limbs6, m =⋆ Limbs6At a x ⋆ R := by
  rw [owned48_eq] at h
  rcases owned8_to_word64 (by ecancel using h) with ⟨l0, h0⟩
  rcases owned8_to_word64 (a := a + 8#64) (by ecancel using h0) with ⟨l1, h1⟩
  rcases owned8_to_word64 (a := a + 16#64) (by ecancel using h1) with ⟨l2, h2⟩
  rcases owned8_to_word64 (a := a + 24#64) (by ecancel using h2) with ⟨l3, h3⟩
  rcases owned8_to_word64 (a := a + 32#64) (by ecancel using h3) with ⟨l4, h4⟩
  rcases owned8_to_word64 (a := a + 40#64) (by ecancel using h4) with ⟨l5, h5⟩
  exact ⟨⟨l0, l1, l2, l3, l4, l5⟩, by dsimp only [Limbs6At]; ecancel using h5⟩

theorem words6_to_owned48 {m : DataMem} {a : BitVec 64} {x : Limbs6} {R : DataMem → Prop}
    (h : m =⋆ Limbs6At a x ⋆ R) : m =⋆ Owned 48 a ⋆ R := by
  rw [owned48_eq]
  dsimp only [Limbs6At] at h
  have h0 := word64_to_owned (a := a) (v := x.l0) (by ecancel using h)
  have h1 := word64_to_owned (a := a + 8#64) (v := x.l1) (by ecancel using h0)
  have h2 := word64_to_owned (a := a + 16#64) (v := x.l2) (by ecancel using h1)
  have h3 := word64_to_owned (a := a + 24#64) (v := x.l3) (by ecancel using h2)
  have h4 := word64_to_owned (a := a + 32#64) (v := x.l4) (by ecancel using h3)
  have h5 := word64_to_owned (a := a + 40#64) (v := x.l5) (by ecancel using h4)
  ecancel using h5

theorem adrp_add_lo12 (v : BitVec 64) :
    (v &&& ~~~0xFFF#64) + (v &&& 0xFFF#64) = v := by
  have h1 : (v &&& ~~~0xFFF#64).toNat = (v.toNat / 4096) * 4096 := by
    have : ~~~(0xFFF#64 : BitVec 64) = 0xfffffffffffff000#64 := rfl
    rw [this]; grind
  have h2 : (v &&& 0xFFF#64).toNat = v.toNat % 4096 := by grind
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, h1, h2]
  omega

/-! ### AArch64 64-bit carry/borrow arithmetic lemmas -/

theorem adds64_c_eq (a b : BitVec 64) :
    let v := a + b
    let c := (v.unsigned != a.unsigned + b.unsigned)
    (v.toNat : ℤ) + (if c then (2 ^ 64 : ℤ) else 0) = (a.toNat : ℤ) + (b.toNat : ℤ) := by
  grind [BitVec.unsigned]

theorem adcs64_c_eq (a b : BitVec 64) (c_in : Bool) :
    let carry : BitVec 64 := BitVec.ofNat 64 c_in.toNat
    let v := a + b + carry
    let c := (v.unsigned != a.unsigned + b.unsigned + (if c_in then (1 : ℤ) else 0))
    (v.toNat : ℤ) + (if c then (2 ^ 64 : ℤ) else 0) =
      (a.toNat : ℤ) + (b.toNat : ℤ) + (if c_in then 1 else 0) := by
  grind [BitVec.unsigned]

theorem subs64_c_eq (a b : BitVec 64) :
    let v := a - b
    let c := (v.unsigned == a.unsigned - b.unsigned)
    (v.toNat : ℤ) - (if !c then (2 ^ 64 : ℤ) else 0) = (a.toNat : ℤ) - (b.toNat : ℤ) := by
  grind [BitVec.unsigned]

theorem sbcs64_c_eq (a b : BitVec 64) (c_in : Bool) :
    let borrow : BitVec 64 := BitVec.ofNat 64 (!c_in).toNat
    let v := a - b - borrow
    let c := decide (a.unsigned >= b.unsigned + (if c_in then (0 : ℤ) else 1))
    (v.toNat : ℤ) - (if !c then (2 ^ 64 : ℤ) else 0) =
      (a.toNat : ℤ) - (b.toNat : ℤ) - (if !c_in then 1 else 0) := by
  grind [BitVec.unsigned]

/-- AArch64 `adcs` trick for subtracting `p`:
    `adcs dst, s, k` with carry-in `c_in` satisfies the exact borrow relation for subtracting `2^64 - 1 - k`! -/
theorem adcs64_sub_comp_eq (s k : BitVec 64) (c_in : Bool) :
    let v := s + k + BitVec.ofNat 64 c_in.toNat
    let c := (v.unsigned != s.unsigned + k.unsigned + (if c_in then (1 : ℤ) else 0))
    (v.toNat : ℤ) - (if !c then (2 ^ 64 : ℤ) else 0) =
      (s.toNat : ℤ) - ((2 ^ 64 - 1 - k.toNat : ℕ) : ℤ) - (if !c_in then 1 else 0) := by
  have h := adcs64_c_eq s k c_in
  grind [BitVec.unsigned]

/-- AArch64 `sbcs` trick for adding `p`:
    `sbcs dst, s, k` with carry-in `c_in` satisfies the exact carry relation for adding `2^64 - 1 - k`! -/
theorem sbcs64_add_comp_eq (s k : BitVec 64) (c_in : Bool) :
    let v := s - k - BitVec.ofNat 64 (!c_in).toNat
    let c := decide (s.unsigned >= k.unsigned + (if c_in then (0 : ℤ) else 1))
    (v.toNat : ℤ) + (if c then (2 ^ 64 : ℤ) else 0) =
      (s.toNat : ℤ) + ((2 ^ 64 - 1 - k.toNat : ℕ) : ℤ) + (if c_in then 1 else 0) := by
  have h := sbcs64_c_eq s k c_in
  grind [BitVec.unsigned]

theorem ite_pow64 (c : Bool) :
    (if c then (2 ^ 64 : ℤ) else 0) = 2 ^ 64 * (if c then (1 : ℤ) else 0) := by
  cases c <;> decide

private theorem ite_pow384 (c : Bool) :
    (if c then (2 ^ 384 : ℤ) else 0) = 2 ^ 384 * (if c then (1 : ℤ) else 0) := by
  cases c <;> simp

theorem add6_telescope {a b s : Limbs6} {c0 c1 c2 c3 c4 c5 : Bool}
    (h0 : (s.l0.toNat : ℤ) + (if c0 then 2 ^ 64 else 0) = a.l0.toNat + b.l0.toNat)
    (h1 : (s.l1.toNat : ℤ) + (if c1 then 2 ^ 64 else 0) = a.l1.toNat + b.l1.toNat + (if c0 then 1 else 0))
    (h2 : (s.l2.toNat : ℤ) + (if c2 then 2 ^ 64 else 0) = a.l2.toNat + b.l2.toNat + (if c1 then 1 else 0))
    (h3 : (s.l3.toNat : ℤ) + (if c3 then 2 ^ 64 else 0) = a.l3.toNat + b.l3.toNat + (if c2 then 1 else 0))
    (h4 : (s.l4.toNat : ℤ) + (if c4 then 2 ^ 64 else 0) = a.l4.toNat + b.l4.toNat + (if c3 then 1 else 0))
    (h5 : (s.l5.toNat : ℤ) + (if c5 then 2 ^ 64 else 0) = a.l5.toNat + b.l5.toNat + (if c4 then 1 else 0)) :
    (s.toNat : ℤ) + (if c5 then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) + (b.toNat : ℤ) := by
  simp only [Limbs6.toNat, ite_pow64, ite_pow384] at *
  grind (splits := 0)

theorem sub6_telescope {a b d : Limbs6} {b0 b1 b2 b3 b4 b5 : Bool}
    (h0 : (d.l0.toNat : ℤ) - (if b0 then 2 ^ 64 else 0) = a.l0.toNat - b.l0.toNat)
    (h1 : (d.l1.toNat : ℤ) - (if b1 then 2 ^ 64 else 0) = a.l1.toNat - b.l1.toNat - (if b0 then 1 else 0))
    (h2 : (d.l2.toNat : ℤ) - (if b2 then 2 ^ 64 else 0) = a.l2.toNat - b.l2.toNat - (if b1 then 1 else 0))
    (h3 : (d.l3.toNat : ℤ) - (if b3 then 2 ^ 64 else 0) = a.l3.toNat - b.l3.toNat - (if b2 then 1 else 0))
    (h4 : (d.l4.toNat : ℤ) - (if b4 then 2 ^ 64 else 0) = a.l4.toNat - b.l4.toNat - (if b3 then 1 else 0))
    (h5 : (d.l5.toNat : ℤ) - (if b5 then 2 ^ 64 else 0) = a.l5.toNat - b.l5.toNat - (if b4 then 1 else 0)) :
    (d.toNat : ℤ) - (if b5 then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) - (b.toNat : ℤ) := by
  simp only [Limbs6.toNat, ite_pow64, ite_pow384] at *
  grind (splits := 0)

/-- Telescoping for AArch64's `subs #0xffffffff; adcs #0xffffffff; adcs #1; adcs xzr × 3` subtracting `p`. -/
theorem sub_p_aarch64_telescope {s t : Limbs6} {c0 c1 c2 c3 c4 c5 : Bool}
    (h0 : (t.l0.toNat : ℤ) - (if !c0 then 2 ^ 64 else 0) = s.l0.toNat - (0xffffffff#64 : BitVec 64).toNat)
    (h1 : (t.l1.toNat : ℤ) + (if c1 then 2 ^ 64 else 0) = s.l1.toNat + (0xffffffff#64 : BitVec 64).toNat + (if c0 then 1 else 0))
    (h2 : (t.l2.toNat : ℤ) + (if c2 then 2 ^ 64 else 0) = s.l2.toNat + (1#64 : BitVec 64).toNat + (if c1 then 1 else 0))
    (h3 : (t.l3.toNat : ℤ) + (if c3 then 2 ^ 64 else 0) = s.l3.toNat + 0 + (if c2 then 1 else 0))
    (h4 : (t.l4.toNat : ℤ) + (if c4 then 2 ^ 64 else 0) = s.l4.toNat + 0 + (if c3 then 1 else 0))
    (h5 : (t.l5.toNat : ℤ) + (if c5 then 2 ^ 64 else 0) = s.l5.toNat + 0 + (if c4 then 1 else 0)) :
    (t.toNat : ℤ) - (if !c5 then (2 ^ 384 : ℤ) else 0) = (s.toNat : ℤ) - (p : ℤ) := by
  rw [← Limbs6.Lpoly_toNat]
  apply sub6_telescope (b0 := !c0) (b1 := !c1) (b2 := !c2) (b3 := !c3) (b4 := !c4) (b5 := !c5)
  · simpa [Limbs6.Lpoly] using h0
  · have : (Limbs6.Lpoly.l1.toNat : ℤ) = 2 ^ 64 - 1 - (0xffffffff#64 : BitVec 64).toNat := by decide
    grind
  · have : (Limbs6.Lpoly.l2.toNat : ℤ) = 2 ^ 64 - 1 - (1#64 : BitVec 64).toNat := by decide
    grind
  · have : (Limbs6.Lpoly.l3.toNat : ℤ) = 2 ^ 64 - 1 := by decide
    grind
  · have : (Limbs6.Lpoly.l4.toNat : ℤ) = 2 ^ 64 - 1 := by decide
    grind
  · have : (Limbs6.Lpoly.l5.toNat : ℤ) = 2 ^ 64 - 1 := by decide
    grind

/-- Telescoping for AArch64's `adds #0xffffffff; sbcs #0xffffffff; sbcs #1; sbcs xzr × 3` adding `p`. -/
theorem add_p_aarch64_telescope {s t : Limbs6} {c0 c1 c2 c3 c4 c5 : Bool}
    (h0 : (t.l0.toNat : ℤ) + (if c0 then 2 ^ 64 else 0) = s.l0.toNat + (0xffffffff#64 : BitVec 64).toNat)
    (h1 : (t.l1.toNat : ℤ) - (if !c1 then 2 ^ 64 else 0) = s.l1.toNat - (0xffffffff#64 : BitVec 64).toNat - (if !c0 then 1 else 0))
    (h2 : (t.l2.toNat : ℤ) - (if !c2 then 2 ^ 64 else 0) = s.l2.toNat - (1#64 : BitVec 64).toNat - (if !c1 then 1 else 0))
    (h3 : (t.l3.toNat : ℤ) - (if !c3 then 2 ^ 64 else 0) = s.l3.toNat - 0 - (if !c2 then 1 else 0))
    (h4 : (t.l4.toNat : ℤ) - (if !c4 then 2 ^ 64 else 0) = s.l4.toNat - 0 - (if !c3 then 1 else 0))
    (h5 : (t.l5.toNat : ℤ) - (if !c5 then 2 ^ 64 else 0) = s.l5.toNat - 0 - (if !c4 then 1 else 0)) :
    (t.toNat : ℤ) + (if c5 then (2 ^ 384 : ℤ) else 0) = (s.toNat : ℤ) + (p : ℤ) := by
  rw [← Limbs6.Lpoly_toNat]
  apply add6_telescope (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) (c5 := c5)
  · simpa [Limbs6.Lpoly] using h0
  · have : (Limbs6.Lpoly.l1.toNat : ℤ) = 2 ^ 64 - 1 - (0xffffffff#64 : BitVec 64).toNat := by decide
    grind
  · have : (Limbs6.Lpoly.l2.toNat : ℤ) = 2 ^ 64 - 1 - (1#64 : BitVec 64).toNat := by decide
    grind
  · have : (Limbs6.Lpoly.l3.toNat : ℤ) = 2 ^ 64 - 1 := by decide
    grind
  · have : (Limbs6.Lpoly.l4.toNat : ℤ) = 2 ^ 64 - 1 := by decide
    grind
  · have : (Limbs6.Lpoly.l5.toNat : ℤ) = 2 ^ 64 - 1 := by decide
    grind

theorem sub7_of_sub6 {s t : Limbs6} {c1 b5 : Bool}
    (h : (t.toNat : ℤ) - (if b5 then (2 ^ 384 : ℤ) else 0) = (s.toNat : ℤ) - (p : ℤ))
    (hsum : (s.toNat : ℤ) + (if c1 then (2 ^ 384 : ℤ) else 0) < 2 * (p : ℤ)) :
    (t.toNat : ℤ) - (if (!c1 && b5) then (2 ^ 384 : ℤ) else 0) =
      (s.toNat : ℤ) + (if c1 then (2 ^ 384 : ℤ) else 0) - (p : ℤ) := by
  have hpR : p < 2 ^ 384 := p_lt_R
  have ht := t.toNat_lt
  grind

/-- Carry flag of `sbcs xzr, BitVec.ofNat 64 c1.toNat, 0#64` with carry-in `c5`. -/
theorem sbcs_bit_zero_lo (c1 c5 : Bool) :
    (!decide ((BitVec.ofNat 64 c1.toNat).unsigned >= (0#64 : BitVec 64).unsigned + (if c5 then (0 : ℤ) else 1))) =
      (!c1 && !c5) := by
  cases c1 <;> cases c5 <;> decide

/-- 6-limb right-shift-by-1 via AArch64 `extr` (`(hi <<< 63) ||| (lo >>> 1)`). -/
theorem extr6_shr1 (u : Limbs6) (c : Bool) :
    let top : BitVec 64 := if c then 1#64 else 0#64
    let r : Limbs6 :=
      ⟨(u.l1 <<< 63) ||| (u.l0 >>> 1),
       (u.l2 <<< 63) ||| (u.l1 >>> 1),
       (u.l3 <<< 63) ||| (u.l2 >>> 1),
       (u.l4 <<< 63) ||| (u.l3 >>> 1),
       (u.l5 <<< 63) ||| (u.l4 >>> 1),
       (top  <<< 63) ||| (u.l5 >>> 1)⟩
    2 * r.toNat + u.l0.toNat % 2 = u.toNat + if c then 2 ^ 384 else 0 := by
  have hextr (hi lo : BitVec 64) :
      2 * ((hi <<< 63) ||| (lo >>> 1)).toNat + lo.toNat % 2 =
        lo.toNat + 2 ^ 64 * (hi.toNat % 2) := by
    have hdisj : ((hi <<< 63) &&& (lo >>> 1)) = 0#64 := by
      ext i hi'
      by_cases h : i = 63
      · subst h; simp
      · have hlt : i < 63 := by omega
        simp [hlt]
    have hadd : ((hi <<< 63) ||| (lo >>> 1)) = (hi <<< 63) + (lo >>> 1) :=
      (BitVec.add_eq_or_of_and_eq_zero _ _ hdisj).symm
    rw [hadd]
    have hshl : (hi <<< 63).toNat = (hi.toNat % 2) * 2 ^ 63 := by grind
    have hshr : (lo >>> 1).toNat = lo.toNat / 2 := by grind
    have hlt : (hi <<< 63).toNat + (lo >>> 1).toNat < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hlt, hshl, hshr]
    omega
  dsimp only [Limbs6.toNat]
  have h0 := hextr u.l1 u.l0
  have h1 := hextr u.l2 u.l1
  have h2 := hextr u.l3 u.l2
  have h3 := hextr u.l4 u.l3
  have h4 := hextr u.l5 u.l4
  have h5 := hextr (if c then 1#64 else 0#64) u.l5
  have htop : (if c then 1#64 else 0#64).toNat % 2 = if c then 1 else 0 := by cases c <;> decide
  rw [htop] at h5
  grind

end P384
