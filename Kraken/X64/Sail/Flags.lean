import Kraken.X64.Sail.Run

/-!
# The Sail model's flag updates

The model keeps the flags in `rflags` and updates them one bit at a time.
-/

open SailX86 (Register)
open SailX86.Functions (update_sign_flag update_zero_flag update_parity_flag update_rflags_add
  update_rflags_sub update_overflow_flag_add update_overflow_flag_sub update_overflow_flag_add_inner
  update_carry_flag_add update_carry_flag_sub update_aux_carry_flag_add update_aux_carry_flag_sub
  flip_bit)

namespace Kraken.X64.Sail

/-- `fl` with bit `i` set to `b`. -/
def setFlag (fl : BitVec 64) (i : Nat) (b : Bool) : BitVec 64 :=
  fl &&& ~~~(1#64 <<< i) ||| (BitVec.ofBool b).zeroExtend 64 <<< i

private theorem run_modify_rflags {σ : State} {fl : BitVec 64}
    (hfl : σ.regs.get? Register.rflags = some fl) (f : BitVec 64 → BitVec 64) :
    run (do SailX86.writeReg Register.rflags (f (← SailX86.readReg Register.rflags))) σ =
      .ok () (setRflags σ (f fl)) := by
  simp [sail_run, run_readReg_rflags hfl, setRflags]

private theorem setRflags_setRflags (σ : State) (a b : BitVec 64) :
    setRflags (setRflags σ a) b = setRflags σ b := by
  simp only [setRflags]
  congr 1
  apply Std.ExtDHashMap.ext_get?
  intro k
  simp only [Std.ExtDHashMap.get?_insert]
  split <;> rfl

private theorem join1_singleton (b : BitVec 1) : _root_.Sail.BitVec.join1 [b] = b := by
  revert b; decide

private theorem flip_bit_ite (b e : BitVec 1) :
    (if b = 1#1 then flip_bit e else e) = e ^^^ b := by
  simp only [flip_bit]
  bv_decide

private theorem signed_add_ne {n : Nat} (x y : BitVec n) :
    ((x + y).signed != x.signed + y.signed) = x.saddOverflow y := by
  rcases n with _ | n
  · simp [BitVec.of_length_zero, BitVec.signed, BitVec.saddOverflow]
  · have := BitVec.le_two_mul_toInt (x := x + y)
    have := BitVec.two_mul_toInt_lt (x := x + y)
    cases h : x.saddOverflow y
    · simp [BitVec.signed, BitVec.toInt_add_of_not_saddOverflow (by simpa using h)]
    · simp [BitVec.saddOverflow] at h
      simp only [BitVec.signed, bne_iff_ne, ne_eq]
      omega

private theorem signed_sub_ne {n : Nat} (x y : BitVec n) :
    ((x - y).signed != x.signed - y.signed) = x.ssubOverflow y := by
  rcases n with _ | n
  · simp [BitVec.of_length_zero, BitVec.signed, BitVec.ssubOverflow]
  · have := BitVec.le_two_mul_toInt (x := x - y)
    have := BitVec.two_mul_toInt_lt (x := x - y)
    cases h : x.ssubOverflow y
    · simp [BitVec.signed, BitVec.toInt_sub_of_not_ssubOverflow (by simpa using h)]
    · simp [BitVec.ssubOverflow] at h
      simp only [BitVec.signed, bne_iff_ne, ne_eq]
      omega

/-- The model sets SF as Kraken's `StatusFlags.from_result` does. -/
theorem run_update_sign_flag {σ : State} {fl : BitVec 64}
    (hfl : σ.regs.get? Register.rflags = some fl) {w : Width} (v : w.type) :
    run (update_sign_flag (operand_size := w.bits) v) σ =
      .ok () (setRflags σ (setFlag fl 7 (StatusFlags.from_result v ⟨false, false, false⟩).sf)) := by
  cases w <;>
    simp [update_sign_flag, run_modify_rflags hfl, setRflags, setFlag, StatusFlags.from_result,
      _root_.Sail.BitVec.updateSubrange, _root_.Sail.BitVec.updateSubrange',
      _root_.Sail.BitVec.access, join1_singleton] <;>
    congr 1 <;> bv_decide

/-- The model sets ZF as Kraken's `StatusFlags.from_result` does. -/
theorem run_update_zero_flag {σ : State} {fl : BitVec 64}
    (hfl : σ.regs.get? Register.rflags = some fl) {w : Width} (v : w.type) :
    run (update_zero_flag (operand_size := w.bits) v) σ =
      .ok () (setRflags σ (setFlag fl 6 (StatusFlags.from_result v ⟨false, false, false⟩).zf)) := by
  cases w <;>
    simp [update_zero_flag, run_modify_rflags hfl, setRflags, setFlag, StatusFlags.from_result,
      _root_.Sail.BitVec.updateSubrange, _root_.Sail.BitVec.updateSubrange',
      _root_.Sail.BitVec.zeroExtend] <;>
    congr 1 <;> bv_decide

/-- The model sets PF as Kraken's `StatusFlags.from_result` does. -/
theorem run_update_parity_flag {σ : State} {fl : BitVec 64}
    (hfl : σ.regs.get? Register.rflags = some fl) {w : Width} (v : w.type) :
    run (update_parity_flag v) σ =
      .ok () (setRflags σ (setFlag fl 2 (StatusFlags.from_result v ⟨false, false, false⟩).pf)) := by
  cases w <;>
    simp [update_parity_flag, sail_run, run_modify_rflags hfl, setRflags, setFlag,
      StatusFlags.from_result, _root_.Sail.BitVec.updateSubrange,
      _root_.Sail.BitVec.updateSubrange', _root_.Sail.BitVec.access, join1_singleton, forIn,
      forIn', IntRange.forIn', IntRange.forIn'.loop, Membership.mem, flip_bit_ite, BitVec.cpop_,
      BitVec.cpopNatRec_, BitVec.take, BitVec.ofNat_add] <;>
    congr 1 <;> bv_decide

/--
After an addition, the model's flags agree with Kraken's on PF, ZF, SF and OF. They do not agree
on CF and AF: the model writes the carry out of bit 3 to CF and never writes AF.
-/
theorem run_update_rflags_add {c : Bool} {s : MachineData} {pc : Int64} {σ : State}
    (h : Rel c ⟨s, pc⟩ σ) {w : Width} (x y : w.type) (r : StatusFlags.from_result.Remaining)
    (hr : r.of = ((x + y).signed != x.signed + y.signed)) :
    ∃ σ', run (update_rflags_add x y (x + y)) σ = .ok () σ' ∧
      Rel false ⟨{ s with status := .from_result (x + y) r }, pc⟩ σ' := by
  obtain ⟨fl, hfl, -⟩ := h.flags
  have get {σ : State} {fl : BitVec 64} : (setRflags σ fl).regs.get? Register.rflags = some fl :=
    Std.ExtDHashMap.get?_insert_self
  simp [update_rflags_add, update_overflow_flag_add, update_overflow_flag_add_inner,
    update_carry_flag_add, update_aux_carry_flag_add, sail_run, run_update_sign_flag hfl,
    run_update_zero_flag get, run_update_parity_flag get, run_modify_rflags get,
    setRflags_setRflags]
  refine h.write_rflags ?_
  cases w <;>
    simp [FlagsRel, setFlag, StatusFlags.from_result, hr, signed_add_ne,
      _root_.Sail.BitVec.updateSubrange, _root_.Sail.BitVec.updateSubrange',
      _root_.Sail.BitVec.access] <;>
    bv_decide

/--
After a subtraction, the model's flags agree with Kraken's on PF, ZF, SF and OF. They do not agree
on CF and AF: the model writes the borrow into bit 3 to CF and never writes AF.
-/
theorem run_update_rflags_sub {c : Bool} {s : MachineData} {pc : Int64} {σ : State}
    (h : Rel c ⟨s, pc⟩ σ) {w : Width} (x y : w.type) (r : StatusFlags.from_result.Remaining)
    (hr : r.of = ((x - y).signed != x.signed - y.signed)) :
    ∃ σ', run (update_rflags_sub x y (x - y)) σ = .ok () σ' ∧
      Rel false ⟨{ s with status := .from_result (x - y) r }, pc⟩ σ' := by
  obtain ⟨fl, hfl, -⟩ := h.flags
  have get {σ : State} {fl : BitVec 64} : (setRflags σ fl).regs.get? Register.rflags = some fl :=
    Std.ExtDHashMap.get?_insert_self
  simp [update_rflags_sub, update_overflow_flag_sub, update_overflow_flag_add_inner,
    update_carry_flag_sub, update_aux_carry_flag_sub, sail_run, run_update_sign_flag hfl,
    run_update_zero_flag get, run_update_parity_flag get, run_modify_rflags get,
    setRflags_setRflags]
  refine h.write_rflags ?_
  cases w <;>
    simp [FlagsRel, setFlag, StatusFlags.from_result, hr, signed_sub_ne,
      _root_.Sail.BitVec.updateSubrange, _root_.Sail.BitVec.updateSubrange',
      _root_.Sail.BitVec.access, flip_bit] <;>
    bv_decide

end Kraken.X64.Sail
