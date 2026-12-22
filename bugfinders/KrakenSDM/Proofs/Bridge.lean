module

public import KrakenSDM.Statement
public import KrakenSDM.Lemmas

open Kraken.X64

/-!
# Bridging lemmas: Kraken's vocabulary and the spec model's

Facts that connect Kraken's definitions (`Reg64s`, `StatusFlags.from_result`, `BitVec.cpop`) with
the environment and the relation in `Statement.lean`. Not about any one instruction.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- Kraken's parity computation agrees with the spec library's `Is_Parity_Even`. -/
theorem parity8 (y : BitVec 8) :
    Isa.Is_Parity_Even ⟨8, y⟩ = (y.cpop % 2 == BitVec.zero _) := by
  revert y; decide

/-- Reading the status flags back from `setStatus`. -/
theorem flagsOf_setStatus (r : BitVec 64) (cf pf af zf sf of : Bool) :
    flagsOf (setStatus r cf pf af zf sf of) = ⟨cf, pf, af, zf, sf, of⟩ := by
  cases cf <;> cases pf <;> cases af <;> cases zf <;> cases sf <;> cases of <;>
    simp [flagsOf, setStatus, setFlag]

/-- `setStatus` leaves `DF` alone. -/
@[simp] theorem setStatus_df (r : BitVec 64) (cf pf af zf sf of : Bool) :
    (setStatus r cf pf af zf sf of).getLsbD 10 = r.getLsbD 10 := by
  cases cf <;> cases pf <;> cases af <;> cases zf <;> cases sf <;> cases of <;>
    simp [setStatus, setFlag]

/-- `setStatus` leaves `AC` alone. -/
@[simp] theorem setStatus_ac (r : BitVec 64) (cf pf af zf sf of : Bool) :
    (setStatus r cf pf af zf sf of).getLsbD 18 = r.getLsbD 18 := by
  cases cf <;> cases pf <;> cases af <;> cases zf <;> cases sf <;> cases of <;>
    simp [setStatus, setFlag]

/-- Distinct Kraken registers have distinct spec slots. -/
theorem Reg64.fin_inj (r d : Reg64) : r.fin = d.fin ↔ r = d := by
  cases r <;> cases d <;> decide

theorem Reg64s.get64_set64 (regs : Reg64s) (d r : Reg64) (v : BitVec 64) :
    (regs.set64 d v).get64 r = if r = d then v else regs.get64 r := by
  cases r <;> cases d <;> simp [Reg64s.set64, Reg64s.get64]

theorem Reg64s.get_low64 (regs : Reg64s) (r : Reg64) : regs.get (.low r .W64) = regs.get64 r := by
  simp [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop]

theorem Reg64s.set_low64 (regs : Reg64s) (r : Reg64) (v) : regs.set (.low r .W64) v = regs.set64 r v := rfl

theorem update_fin (g : Fin 32 → BitVec 64) (d r : Reg64) (v : BitVec 64) :
    update g d.fin v r.fin = if r = d then v else g r.fin := by
  simp [update, Reg64.fin_inj]

theorem bne_natCast (x y : Nat) : ((x : Int) != (y : Int)) = (x != y) := by
  simp only [bne]; congr 1
  cases h : x == y <;> simp_all <;> omega

theorem extractLsb'_zero {m n} (x : BitVec m) : BitVec.extractLsb' 0 n x = x.setWidth n := by
  ext i; simp

theorem setWidth_one (x : BitVec 1) : x.setWidth 1 = BitVec.ofBool (x.getLsbD 0) := by revert x; decide

/-- Writing a one-bit field of `RFLAGS` is `setFlag`. -/
theorem setSlice_bit (r : BitVec 64) (i : Nat) (x : BitVec 1) :
    Isa.setSlice (⟨64, r⟩ : Bits) (i : Int) 1 ⟨1, x⟩ = ⟨64, setFlag i (x.getLsbD 0) r⟩ := by
  simp only [Isa.setSlice_mk, setFlag, Int.toNat_natCast, Int.toNat_one, setWidth_one]

/-- Writing a flag the spec computes as `if c then 0 else 1`. -/
theorem setSlice_bit_ite (r : BitVec 64) (i : Nat) (c : Prop) [Decidable c] :
    Isa.setSlice (⟨64, r⟩ : Bits) (i : Int) 1 (if c then Isa.bv 1 0 else Isa.bv 1 1) =
      ⟨64, setFlag i (!decide c) r⟩ := by
  by_cases h : c <;> simp only [h, ite_true, ite_false, Isa.bv] <;> rw [setSlice_bit] <;> rfl

/-- Writing a whole 64-bit register. -/
theorem setSlice_full (r v : BitVec 64) : Isa.setSlice (⟨64, r⟩ : Bits) 0 64 ⟨64, v⟩ = ⟨64, v⟩ := by
  simp [Isa.setSlice_mk]

end KrakenSDM.Spec
