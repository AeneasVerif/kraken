import Kraken.X64.Sail.Flags
import Kraken.X64.Sail.Operand

/-!
# `imul`

Kraken's two-operand `imul` against the Sail model's `IMUL`, at 16, 32 and 64 bits: x86 has no
8-bit two-operand `imul`, and the model rejects it.

Kraken leaves SF, ZF, AF and PF undefined and the model leaves them unchanged, so the final states
agree on every flag whatever the flags were before.
-/

open Sail.ArchSem.PreSail (readReg)
open SailX86 (Register rm_operand)
open SailX86.Functions (execute_IMUL read_GPR write_GPR read_rm_operand_with_lock
  read_rm_operand_without_lock)

namespace Kraken.X64.Sail

private theorem extractLsb'_ofInt {k j : Nat} (h : k ≤ j) (i : Int) :
    BitVec.extractLsb' 0 k (BitVec.ofInt j i) = BitVec.ofInt k i := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, BitVec.toNat_ofInt, Nat.shiftRight_zero,
    ← Int.emod_emod_of_dvd i (Int.natCast_dvd_natCast.2 (Nat.pow_dvd_pow 2 h)),
    Int.toNat_emod (Int.emod_nonneg _ (by have := Nat.two_pow_pos j; omega))
      (Int.natCast_nonneg _),
    Int.toNat_natCast]

private theorem imul_result {n : Nat} (x y : BitVec (n + 1)) {m : Nat} (hm : n + 1 ≤ m) :
    _root_.Sail.BitVec.extractLsb (_root_.Sail.get_slice_int m (x.toInt * y.toInt) 0) n 0 =
      x * y := by
  simp only [_root_.Sail.BitVec.extractLsb, _root_.Sail.get_slice_int, BitVec.extractLsb]
  rw [extractLsb'_ofInt (by omega), extractLsb'_ofInt (by omega), BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt]

private theorem imul_overflow {n : Nat} (x y : BitVec (n + 1)) {m : Nat} (hm : 2 * (n + 1) ≤ m) :
    _root_.Sail.BitVec.signExtend (x * y) m = _root_.Sail.get_slice_int m (x.toInt * y.toInt) 0 ↔
      (x * y).signed = x.signed * y.signed := by
  simp only [_root_.Sail.BitVec.signExtend, _root_.Sail.get_slice_int, BitVec.signExtend,
    BitVec.signed]
  rw [extractLsb'_ofInt (by omega), ← BitVec.toInt_inj]
  have := BitVec.le_toInt_mul_toInt (x := x) (y := y)
  have := BitVec.toInt_mul_toInt_le (x := x) (y := y)
  have := BitVec.le_toInt (x * y)
  have := BitVec.toInt_lt (x := x * y)
  have := Int.pow_lt_pow_of_lt (a := 2) (by omega) (show (n + 1) * 2 - 2 < m - 1 by omega)
  have := Int.pow_lt_pow_of_lt (a := 2) (by omega) (show n + 1 - 1 < m - 1 by omega)
  rw [BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega),
    BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)]

private theorem run_execute_IMUL {σ σ' : State} {w : Width} (hw : w ≠ .W8) {r : Reg64}
    {d : rm_operand} {a b : w.type} {fl : BitVec 64}
    (hrd : run (read_GPR w.bits (.REG_NORMAL (gprIndex r))) σ = .ok a σ)
    (hrs : run (read_rm_operand_with_lock false w.bits d) σ = .ok b σ)
    (hwr : run (write_GPR w.bits (.REG_NORMAL (gprIndex r)) (a * b)) σ = .ok () σ')
    (hfl : σ'.regs.get? Register.rflags = some fl) :
    ∃ fl', run (execute_IMUL w.bits (gprIndex r) d) σ = .ok () (setRflags σ' fl') ∧
      FlagsRel true ⟨(a * b).signed != a.signed * b.signed, fl[2], fl[4], fl[6], fl[7],
        (a * b).signed != a.signed * b.signed⟩ fl' := by
  generalize hcf : ((a * b).signed != a.signed * b.signed) = cf
  refine ⟨_root_.Sail.BitVec.updateSubrange
    (_root_.Sail.BitVec.updateSubrange fl 0 0 (.ofBool cf)) 11 11 (.ofBool cf), ?_, ?_⟩
  · cases cf <;> simp only [bne_eq_false_iff_eq, bne_iff_ne, ne_eq] at hcf <;> cases w <;>
      simp [execute_IMUL, read_rm_operand_without_lock, sail_run, hrd, hrs, imul_result,
        imul_overflow, hcf, hwr, run_readReg_rflags, hfl, setRflags, insert_insert] at hw ⊢
  · simp only [FlagsRel, _root_.Sail.BitVec.updateSubrange, _root_.Sail.BitVec.updateSubrange']
    bv_decide

variable [Labels] [AddressSize] {c : Bool} {s : MachineData} {σ : State} {p : Std.Rco Int64}

/-- The model's `IMUL` simulates Kraken's two-operand `imul`. -/
theorem imul_refines {w : Width} {r : Reg64} {src : Operand w} {l : Loc w}
    (h : Rel c ⟨s, p.upper⟩ σ) (hsrc : SrcDenotes s.regs p src (.loc l)) (hw : w ≠ .W8) :
    Refines true (step (.imul none (.reg (.low r w)) src) p s)
      (execute_IMUL w.bits (gprIndex r) l.rm) σ := by
  intro post hpost
  simp only [step, Operation.interp, All_interp_dst (.reg _), All_interp_src hsrc,
    All_set_dst (.reg _), Effects.All] at hpost
  obtain ⟨_, ⟨rfl⟩, b, hb, -, hpost⟩ := hpost
  obtain ⟨σ', hwr, h'⟩ := run_write_GPR h (.low r w) (s.regs.get (.low r w) * b)
  obtain ⟨fl, hfl, -⟩ := h'.flags
  obtain ⟨fl', hrun, hf⟩ := run_execute_IMUL hw (run_read_GPR h (.low r w))
    (run_read_loc_some h hsrc.noWrap hb) hwr hfl
  exact ⟨_, _, hrun, h'.write_rflags hf, hpost _ _ _ _⟩

/-- Kraken's two-operand `imul` cannot fail when the model's succeeds. -/
theorem imul_safe {w : Width} {r : Reg64} {src : Operand w} {l : Loc w}
    (h : Rel c ⟨s, p.upper⟩ σ) (hsrc : SrcDenotes s.regs p src (.loc l)) (hw : w ≠ .W8) :
    Safe (step (.imul none (.reg (.low r w)) src) p s)
      (execute_IMUL w.bits (gprIndex r) l.rm) σ := by
  intro σ' hrun
  rcases hb : l.read s with _ | b
  · obtain ⟨e, he⟩ := run_read_loc_none h hsrc.noWrap hb
    have hrd := run_read_GPR h (.low r w)
    simp only [reg] at hrd
    cases w <;>
      simp [execute_IMUL, read_rm_operand_without_lock, sail_run, hrd, he] at hw hrun
  simp only [step, Operation.interp, All_interp_dst (.reg _), All_interp_src hsrc,
    All_set_dst (.reg _), Effects.All]
  exact ⟨_, rfl, b, hb, rfl, fun _ _ _ _ => trivial⟩

end Kraken.X64.Sail
