module

public import Kraken.AArch64.Semantics

/-!
# Lemmas about the AArch64 General-Purpose Register File
-/

set_option autoImplicit false

namespace Kraken.AArch64.Reg64s

variable (regs : Reg64s) (r r' : XReg) (v v' : BitVec 64)

private def xregOfIdx : Nat → XReg
  | 0 => .X0 | 1 => .X1 | 2 => .X2 | 3 => .X3 | 4 => .X4 | 5 => .X5 | 6 => .X6 | 7 => .X7
  | 8 => .X8 | 9 => .X9 | 10 => .X10 | 11 => .X11 | 12 => .X12 | 13 => .X13 | 14 => .X14
  | 15 => .X15 | 16 => .X16 | 17 => .X17 | 18 => .X18 | 19 => .X19 | 20 => .X20 | 21 => .X21
  | 22 => .X22 | 23 => .X23 | 24 => .X24 | 25 => .X25 | 26 => .X26 | 27 => .X27 | 28 => .X28
  | 29 => .X29 | _ => .X30

private theorem xregOfIdx_ctorIdx (x : XReg) : xregOfIdx x.ctorIdx = x := by
  cases x <;> rfl

private theorem xreg_ctorIdx_beq_false {a b : XReg} (h : a ≠ b) :
    (b.ctorIdx == a.ctorIdx) = false := by
  by_cases he : b.ctorIdx = a.ctorIdx
  · exact absurd (by rw [← xregOfIdx_ctorIdx a, ← xregOfIdx_ctorIdx b, he]) h
  · exact beq_false_of_ne he

private def ofFn (f : XReg → UInt64) (sp : UInt64) : Reg64s :=
  { X0 := f .X0, X1 := f .X1, X2 := f .X2, X3 := f .X3, X4 := f .X4, X5 := f .X5,
    X6 := f .X6, X7 := f .X7, X8 := f .X8, X9 := f .X9, X10 := f .X10, X11 := f .X11,
    X12 := f .X12, X13 := f .X13, X14 := f .X14, X15 := f .X15, X16 := f .X16, X17 := f .X17,
    X18 := f .X18, X19 := f .X19, X20 := f .X20, X21 := f .X21, X22 := f .X22, X23 := f .X23,
    X24 := f .X24, X25 := f .X25, X26 := f .X26, X27 := f .X27, X28 := f .X28, X29 := f .X29,
    X30 := f .X30, SP := sp }

private theorem getXReg_ofFn (f : XReg → UInt64) (sp : UInt64) (x : XReg) :
    (ofFn f sp).getXReg x = f x := by
  cases x <;> rfl

private theorem setXReg_eq_ofFn (regs : Reg64s) (r : XReg) (v : BitVec 64) :
    regs.setXReg r v =
      ofFn (fun x => if x.ctorIdx == r.ctorIdx then UInt64.ofBitVec v else regs.getXReg x)
        regs.SP := by
  cases regs; cases r <;> rfl

private theorem ofFn_getXReg (regs : Reg64s) : ofFn regs.getXReg regs.SP = regs := by
  cases regs; rfl

@[simp] public theorem getXReg_setXReg_same : (regs.setXReg r v).getXReg r = UInt64.ofBitVec v := by
  cases r <;> rfl

@[simp] public theorem getXReg_setXReg_of_ne (h : r ≠ r') :
    (regs.setXReg r v).getXReg r' = regs.getXReg r' := by
  rw [setXReg_eq_ofFn, getXReg_ofFn, xreg_ctorIdx_beq_false h]; rfl

public theorem getXReg_setXReg :
    (regs.setXReg r v).getXReg r' = if r = r' then UInt64.ofBitVec v else regs.getXReg r' := by
  split
  · subst r'; exact getXReg_setXReg_same ..
  · exact getXReg_setXReg_of_ne _ _ _ _ ‹_›

@[simp] public theorem setXReg_setXReg_same :
    (regs.setXReg r v).setXReg r v' = regs.setXReg r v' := by
  cases r <;> rfl

@[simp] public theorem SP_setXReg : (regs.setXReg r v).SP = regs.SP := by
  cases r <;> rfl

public theorem setXReg_setXReg_comm (h : r ≠ r') :
    (regs.setXReg r v).setXReg r' v' = (regs.setXReg r' v').setXReg r v := by
  rw [← ofFn_getXReg ((regs.setXReg r v).setXReg r' v'),
      ← ofFn_getXReg ((regs.setXReg r' v').setXReg r v),
      SP_setXReg, SP_setXReg, SP_setXReg, SP_setXReg]
  congr 1; funext x
  by_cases hx1 : r = x
  · subst hx1
    rw [getXReg_setXReg_of_ne _ _ _ _ h.symm, getXReg_setXReg_same, getXReg_setXReg_same]
  · by_cases hx2 : r' = x
    · subst hx2
      rw [getXReg_setXReg_same, getXReg_setXReg_of_ne _ _ _ _ h, getXReg_setXReg_same]
    · rw [getXReg_setXReg_of_ne _ _ _ _ hx2, getXReg_setXReg_of_ne _ _ _ _ hx1,
          getXReg_setXReg_of_ne _ _ _ _ hx1, getXReg_setXReg_of_ne _ _ _ _ hx2]

@[simp] public theorem setXReg_getXReg_self : regs.setXReg r (regs.getXReg r).toBitVec = regs := by
  cases regs; cases r <;> rfl

@[simp] public theorem getRegOrZr_reg64 :
    regs.getRegOrZr (.low (.reg r) .W64) = (regs.getXReg r).toBitVec :=
  BitVec.extractLsb'_eq_self

@[simp] public theorem getRegOrZr_reg32 :
    regs.getRegOrZr (.low (.reg r) .W32) = (regs.getXReg r).toBitVec.setWidth 32 :=
  rfl

@[simp] public theorem getRegOrZr_xzr {w : RegWidth} : regs.getRegOrZr (.low .XZR w) = 0 := by
  cases w <;> rfl

@[simp] public theorem setRegOrZr_reg64 :
    regs.setRegOrZr (.low (.reg r) .W64) v = regs.setXReg r v := rfl

@[simp] public theorem setRegOrZr_reg32 (v : BitVec 32) :
    regs.setRegOrZr (.low (.reg r) .W32) v = regs.setXReg r (v.zeroExtend 64) := rfl

@[simp] public theorem setRegOrZr_xzr {w : RegWidth} (v : w.type) :
    regs.setRegOrZr (.low .XZR w) v = regs := by
  cases w <;> rfl

@[simp] public theorem getRegOrSp_reg64 :
    regs.getRegOrSp (.low (.reg r) .W64) = (regs.getXReg r).toBitVec :=
  BitVec.extractLsb'_eq_self

@[simp] public theorem getRegOrSp_sp64 : regs.getRegOrSp (.low .SP .W64) = regs.SP.toBitVec :=
  BitVec.extractLsb'_eq_self

@[simp] public theorem setRegOrSp_reg64 :
    regs.setRegOrSp (.low (.reg r) .W64) v = regs.setXReg r v := rfl

@[simp] public theorem setRegOrSp_sp64 :
    regs.setRegOrSp (.low .SP .W64) v = { regs with SP := UInt64.ofBitVec v } := rfl

end Kraken.AArch64.Reg64s
