module

public import KrakenASL.Statement

/-! # Kraken's registers

How Kraken's register writes read back, and how a register operand's field in the instruction word
relates to the register Kraken names. -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs

open KrakenASL KrakenASL.Spec KrakenASL.Asl

theorem getXReg_setXReg (regs : Reg64s) (r r' : XReg) (v : BitVec 64) :
    (regs.setXReg r v).getXReg r' = if r' = r then UInt64.ofBitVec v else regs.getXReg r' := by
  cases r <;> cases r' <;> rfl

theorem _root_.Kraken.AArch64.XReg.num_lt (r : XReg) : r.num < 31 := by cases r <;> decide

theorem _root_.Kraken.AArch64.XReg.num_inj {r r' : XReg} : r.num = r'.num ↔ r = r' := by
  cases r <;> cases r' <;> decide

theorem regField_toNat {w} (r : RegOrSp w) :
    (regField r).toNat = match r.base with | .reg x => x.num | .SP => 31 := by
  obtain ⟨r, _⟩ := r
  cases r with
  | reg x => simp [regField, RegOrSp.base, XRegOrSp.num]; have := XReg.num_lt x; omega
  | SP => rfl

theorem setRegOrSp_getXReg {w} (regs : Reg64s) (dst : RegOrSp w) (v : BitVec w.bits) (r : XReg) :
    (regs.setRegOrSp dst v).getXReg r =
      if dst.base = .reg r then UInt64.ofBitVec (v.setWidth 64) else regs.getXReg r := by
  obtain ⟨d, w⟩ := dst
  cases w <;> cases d <;> simp [Reg64s.setRegOrSp, Reg64s.setRegOrSp64, RegOrSp.base, getXReg_setXReg]
  all_goals first | (cases r <;> rfl) | (split <;> split <;> subst_vars <;> first | rfl | (exfalso; simp_all))

theorem setRegOrSp_SP {w} (regs : Reg64s) (dst : RegOrSp w) (v : BitVec w.bits) :
    (regs.setRegOrSp dst v).SP = if dst.base = .SP then UInt64.ofBitVec (v.setWidth 64) else regs.SP := by
  obtain ⟨d, w⟩ := dst
  cases w <;> cases d <;> simp [Reg64s.setRegOrSp, Reg64s.setRegOrSp64, RegOrSp.base]
  all_goals rename_i x; cases x <;> rfl

theorem regField_eq_31_iff {w} (r : RegOrSp w) : (regField r).toNat = 31 ↔ r.base = .SP := by
  obtain ⟨r, _⟩ := r
  cases r with
  | reg x => simp [regField_toNat, RegOrSp.base]; have := XReg.num_lt x; omega
  | SP => simp [regField_toNat, RegOrSp.base]

theorem regField_eq_num {w} (r : RegOrSp w) (x : XReg) : r.base = .reg x → (regField r).toNat = x.num := by
  intro h; rw [regField_toNat, h]

end KrakenASL.Proofs
