module

public import KrakenSDM.Proofs.AddImm

open Kraken.X64

/-!
# 8-bit registers

The spec's `Read_GPR8` and `Write_GPR8` against Kraken's `Reg64s.get` and `Reg64s.set`, for every
8-bit register Kraken names: `al`..`bl`, `spl`..`dil` (with a REX prefix), `r8b`..`r15b`, and
`ah`..`bh` (without one). The register is given by `regNum`, the number and REX requirements the
encoder uses, so these lemmas are what the 8-bit forms' proofs need from the encoder.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-! The spec's `Read_GPR8` and `Write_GPR8` choose the register by comparing its number and the REX
flag with each of the twenty 8-bit registers in turn. One lemma per register class gives the slot
and byte they access, for every number in the class:
- a low byte that needs no REX prefix (`al`..`bl`, numbers 0..3): byte 0 of slot `n`, whatever
  `rex` is;
- a low byte named only with a REX prefix (`spl`..`dil`, numbers 4..7), or with a number that
  already needs one (`r8b`..`r15b`, 8..15): byte 0 of slot `n`;
- a high byte (`ah`..`bh`, numbers 4..7 without a REX prefix): byte 1 of slot `n - 4`. -/

/-- The register number as the 8-bit forms spell it. -/
theorem gpr8_bits (n : Nat) (hn : n < 16) :
    (Isa.bv 1 0 ++ Isa.bv 1 (n / 8)) ++ Isa.bv 3 (n % 8) = Isa.bv 5 n := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> first | omega | rfl

theorem regNum_lt8 (r : Reg .W8) : (regNum r).1 < 16 := by
  cases r <;> first | exact Reg64.num_lt _ | decide

theorem gprPartRead_run (σ : St) (i : Fin 32) (lo : Nat) :
    (gprPartRead i lo 8).run σ = .ok (Sliceable.slice (⟨64, σ.gpr i⟩ : Bits) lo 8, σ) := rfl

theorem slice_byte (x : BitVec 64) (lo : Nat) (h : lo ≤ 56) :
    Sliceable.slice (⟨64, x⟩ : Bits) (lo : Int) 8 = ⟨8, (x.drop lo).take 8⟩ := by
  simp only [Sliceable.slice, checked_eq, BitVec.take, BitVec.drop]
  congr 1
  ext i hi
  simp [BitVec.getElem_setWidth, BitVec.getLsbD_extractLsb']
  omega

theorem Read_GPR8_low (σ : St) (h64 : In_64Bit_Mode.run σ = .ok (true, σ)) (n : Nat) (hn : n < 4)
    (rex : Bool) :
    (Read_GPR8 (Isa.bv 5 n) rex).run σ = (gprPartRead ⟨n, by omega⟩ 0 8).run σ := by
  rcases n with _ | _ | _ | _ | n <;> try omega
  all_goals
    simp only [Read_GPR8, h64, run_bind, Outcome.bind, ite_true, IsaEq.eq_bits, Isa.bv, Bits.mk_inj] <;>
    simp (config := {decide := true}) only [ite_true, ite_false, decide_false, Bool.false_and] <;>
    rfl

theorem Read_GPR8_rex (σ : St) (h64 : In_64Bit_Mode.run σ = .ok (true, σ)) (n : Nat) (h4 : 4 ≤ n)
    (hn : n < 16) (rex : Bool) (hr : rex = true ∨ 8 ≤ n) :
    (Read_GPR8 (Isa.bv 5 n) rex).run σ = (gprPartRead ⟨n, by omega⟩ 0 8).run σ := by
  rcases hr with rfl | h8 <;>
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> try omega
  all_goals
    simp only [Read_GPR8, h64, run_bind, Outcome.bind, ite_true, IsaEq.eq_bits, Isa.bv, Bits.mk_inj] <;>
    simp (config := {decide := true}) only [ite_true, ite_false, decide_false, Bool.false_and] <;>
    rfl

theorem Read_GPR8_high (σ : St) (h64 : In_64Bit_Mode.run σ = .ok (true, σ)) (n : Nat) (h4 : 4 ≤ n)
    (hn : n < 8) :
    (Read_GPR8 (Isa.bv 5 n) false).run σ = (gprPartRead ⟨n - 4, by omega⟩ 8 8).run σ := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n <;> try omega
  all_goals
    simp only [Read_GPR8, h64, run_bind, Outcome.bind, ite_true, IsaEq.eq_bits, Isa.bv, Bits.mk_inj] <;>
    simp (config := {decide := true}) only [ite_true, ite_false] <;>
    rfl

/-- An 8-bit Kraken register is named by `regNum`'s number and REX flag in the spec's 8-bit
register read: `Read_GPR8` returns Kraken's value. -/
theorem Read_GPR8_run (σ : St) (hlma : σ.efer.getLsbD 10) (hcs : Cs64 σ.cs) (r : Reg .W8) (rex : Bool)
    (hrex : (regNum r).2.1 → rex = true) (hno : (regNum r).2.2 → rex = false) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) :
    (Read_GPR8 ((Isa.bv 1 0 ++ Isa.bv 1 ((regNum r).1 / 8)) ++ Isa.bv 3 ((regNum r).1 % 8)) rex).run σ =
      .ok (⟨8, regs.get r⟩, σ) := by
  have h64 := In64 σ hlma hcs
  rw [gpr8_bits _ (regNum_lt8 r)]
  cases r
  case low q =>
    simp only [regNum] at hrex ⊢
    have hq := Reg64.num_lt q
    have hr : (gprPartRead ⟨q.num, by omega⟩ 0 8).run σ = .ok (⟨8, regs.get (.low q .W8)⟩, σ) := by
      rw [gprPartRead_run, slice_byte _ 0 (by decide)]
      simp only [Reg64s.get, Reg.base, Reg.offset, ← hg]; rfl
    by_cases h4 : q.num < 4
    · rw [Read_GPR8_low σ h64 _ h4, hr]
    · rw [Read_GPR8_rex σ h64 _ (by omega) hq rex (by by_cases h8 : 8 ≤ q.num <;> simp_all <;> omega), hr]
  all_goals
    simp only [regNum] at hno ⊢
    obtain rfl := hno trivial
    rw [Read_GPR8_high σ h64 _ (by decide) (by decide), gprPartRead_run, slice_byte _ 8 (by decide)]
    simp only [Reg64s.get, Reg.base, Reg.offset, ← hg]; rfl

theorem gprPartWrite_run (σ : St) (i : Fin 32) (lo : Nat) (v : BitVec 8) :
    (gprPartWrite i lo 8 ⟨8, v⟩).run σ =
      .ok ((), { σ with gpr := update σ.gpr i (Isa.setSlice ⟨64, σ.gpr i⟩ lo 8 ⟨8, v⟩).v }) := by
  simp [gprPartWrite, gprWrite, gprRead, Bits.as, StateT.run, bind, StateT.bind, liftM, monadLift, MonadLift.monadLift,
    StateT.lift, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, Isa.setSlice_w]

theorem setSlice_low8 (x : BitVec 64) (v : BitVec 8) :
    (Isa.setSlice ⟨64, x⟩ ((0 : Nat) : Int) 8 ⟨8, v⟩).v = x.replaceLow v := by
  simp only [Isa.setSlice_mk]
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_shiftLeft,
    BitVec.getElem_setWidth, BitVec.replaceLow, BitVec.drop, BitVec.append_eq, BitVec.getLsbD_append]
  have hm : ∀ j, (255#8).getLsbD j = decide (j < 8) := by
    intro j; by_cases hj : j < 8
    · simp only [hj, decide_true]; revert j; decide
    · simp [hj, BitVec.getLsbD_of_ge _ _ (by omega : 8 ≤ j)]
  by_cases h : i < 8
  · have hx : (255#8)[i] = true := by rw [← BitVec.getLsbD_eq_getElem]; simp [hm, h]
    simp [h, hx, BitVec.getLsbD_eq_getElem]
  · simp [h, hm, BitVec.getLsbD_of_ge v i (by omega)]
    rw [show 8 + (i - 8) = i by omega]; simp [BitVec.getLsbD_eq_getElem hi]; omega

theorem setSlice_high8 (x : BitVec 64) (v : BitVec 8) :
    (Isa.setSlice ⟨64, x⟩ ((8 : Nat) : Int) 8 ⟨8, v⟩).v =
      x.replaceLow (BitVec.append v ((x.drop 0).take 8)) := by
  simp only [Isa.setSlice_mk]
  have hm : ∀ j, (255#8).getLsbD j = decide (j < 8) := by
    intro j; by_cases hj : j < 8
    · simp only [hj, decide_true]; revert j; decide
    · simp [hj, BitVec.getLsbD_of_ge _ _ (by omega : 8 ≤ j)]
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_shiftLeft,
    BitVec.getElem_setWidth, BitVec.replaceLow, BitVec.drop, BitVec.take, BitVec.append_eq, BitVec.getLsbD_append]
  by_cases h8 : i < 8
  · simp [h8, hm, BitVec.getLsbD_extractLsb', BitVec.getLsbD_eq_getElem hi]; omega
  · by_cases h16 : i < 16
    · simp [h8, h16, hm]; omega
    · simp [h8, h16, hm, BitVec.getLsbD_of_ge v (i - 8) (by omega)]
      rw [show 16 + (i - 16) = i by omega]; simp [BitVec.getLsbD_eq_getElem hi]
      rw [decide_eq_false (by omega : ¬ i - 8 < 8), decide_eq_true (by omega : i - 16 < 48)]; simp

/-- A low byte that needs no REX prefix (`al`..`bl`): byte 0 of slot `n`, whatever `rex` is. -/
theorem Write_GPR8_low (σ : St) (h64 : In_64Bit_Mode.run σ = .ok (true, σ)) (n : Nat) (hn : n < 4)
    (rex : Bool) (v : BitVec 8) :
    (Write_GPR8 (Isa.bv 5 n) rex ⟨8, v⟩).run σ = (gprPartWrite ⟨n, by omega⟩ 0 8 ⟨8, v⟩).run σ := by
  rcases n with _ | _ | _ | _ | n <;> try omega
  all_goals
    simp only [Write_GPR8, h64, run_bind, Outcome.bind, ite_true, IsaEq.eq_bits, Isa.bv, Bits.mk_inj] <;>
    simp (config := {decide := true}) only [ite_true, ite_false, decide_false, Bool.false_and] <;>
    rfl

/-- A low byte named only with a REX prefix (`spl`..`dil`, and `r8b`..`r15b`, whose number already
needs one): byte 0 of slot `n`. -/
theorem Write_GPR8_rex (σ : St) (h64 : In_64Bit_Mode.run σ = .ok (true, σ)) (n : Nat) (h4 : 4 ≤ n)
    (hn : n < 16) (rex : Bool) (hr : rex = true ∨ 8 ≤ n) (v : BitVec 8) :
    (Write_GPR8 (Isa.bv 5 n) rex ⟨8, v⟩).run σ = (gprPartWrite ⟨n, by omega⟩ 0 8 ⟨8, v⟩).run σ := by
  rcases hr with rfl | h8 <;>
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> try omega
  all_goals
    simp only [Write_GPR8, h64, run_bind, Outcome.bind, ite_true, IsaEq.eq_bits, Isa.bv, Bits.mk_inj] <;>
    simp (config := {decide := true}) only [ite_true, ite_false, decide_false, Bool.false_and] <;>
    rfl

/-- A high byte (`ah`..`bh`, numbers 4..7 without a REX prefix): byte 1 of slot `n - 4`. -/
theorem Write_GPR8_high (σ : St) (h64 : In_64Bit_Mode.run σ = .ok (true, σ)) (n : Nat) (h4 : 4 ≤ n)
    (hn : n < 8) (v : BitVec 8) :
    (Write_GPR8 (Isa.bv 5 n) false ⟨8, v⟩).run σ = (gprPartWrite ⟨n - 4, by omega⟩ 8 8 ⟨8, v⟩).run σ := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n <;> try omega
  all_goals
    simp only [Write_GPR8, h64, run_bind, Outcome.bind, ite_true, IsaEq.eq_bits, Isa.bv, Bits.mk_inj] <;>
    simp (config := {decide := true}) only [ite_true, ite_false] <;>
    rfl

/-- `Write_GPR8` writes the byte Kraken's `Reg64s.set` writes, for the register `regNum` names. -/
theorem Write_GPR8_run (σ : St) (hlma : σ.efer.getLsbD 10) (hcs : Cs64 σ.cs) (r : Reg .W8) (rex : Bool)
    (hrex : (regNum r).2.1 → rex = true) (hno : (regNum r).2.2 → rex = false) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (v : BitVec 8) :
    (Write_GPR8 ((Isa.bv 1 0 ++ Isa.bv 1 ((regNum r).1 / 8)) ++ Isa.bv 3 ((regNum r).1 % 8)) rex ⟨8, v⟩).run σ =
      .ok ((), { σ with gpr := update σ.gpr r.base.fin ((regs.set r v).get64 r.base) }) := by
  have h64 := In64 σ hlma hcs
  rw [gpr8_bits _ (regNum_lt8 r)]
  cases r
  case low q =>
    have hk : (regs.set (.low q .W8) v).get64 q = (σ.gpr q.fin).replaceLow v := by
      simp only [Reg64s.set, Reg64s.get64_set64, ite_true, hg]
    simp only [regNum] at hrex ⊢
    have hq := Reg64.num_lt q
    have hw : (gprPartWrite ⟨q.num, by omega⟩ 0 8 ⟨8, v⟩).run σ =
        .ok ((), { σ with gpr := update σ.gpr (Reg.low q .W8).base.fin ((regs.set (.low q .W8) v).get64 (Reg.low q .W8).base) }) := by
      rw [gprPartWrite_run, setSlice_low8]
      simp only [Reg.base, hk]; rfl
    by_cases h4 : q.num < 4
    · rw [Write_GPR8_low σ h64 _ h4, hw]
    · rw [Write_GPR8_rex σ h64 _ (by omega) hq rex (by by_cases h8 : 8 ≤ q.num <;> simp_all <;> omega), hw]
  all_goals
    simp only [regNum] at hno ⊢
    obtain rfl := hno trivial
    rw [Write_GPR8_high σ h64 _ (by decide) (by decide), gprPartWrite_run, setSlice_high8]
    simp only [Reg.base, Reg64s.set, Reg64s.get, Reg.offset, Reg64s.get64_set64, ite_true, ← hg]
    rfl

end KrakenSDM.Spec
