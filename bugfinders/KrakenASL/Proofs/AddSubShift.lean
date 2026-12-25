module

public import KrakenASL.Proofs.AddSubImm
public import KrakenASL.Proofs.Bitmask
public import KrakenASL.Proofs.CondSel

/-! # ADD, ADDS, SUB, SUBS (shifted register): the spec's step in closed form, and Kraken's agreement

`CMN`, `CMP` and `NEG`, `NEGS` (shifted register) are `ADDS`, `SUBS` with `XZR` as the destination
and `SUB`, `SUBS` with `XZR` as the first operand, so they are covered here. The second operand is
the spec's `ShiftReg`, put in closed form from closed forms of `LSL`, `LSR` and `ASR`
(`ShiftReg_run`). The encoder never emits `ROR` (reserved for these classes) or an amount of at least
the operation's width (`addSubShiftFits`), so the spec's decode never ends in `UNDEFINED` for them.
The flags come from `AddWithCarry` in closed form (`AddSubImm.AWC_add`, `AddSubImm.AWC_sub`). -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs.AddSubShift

open KrakenASL KrakenASL.Spec KrakenASL.Asl KrakenASL.Proofs

/-! ## The library functions in closed form -/

theorem LSL_run (σ : St) (N : Nat) (x : BitVec N) (k : Nat) (hk : k < N) :
    (LSL N ⟨N, x⟩ k).run σ = .ok (⟨N, x <<< k⟩, σ) := by
  simp [LSL, Asl.assert, Asl.checkInt, Bits.slice, Bits.concat, «Zeros-1», Asl.Int.slice, hk,
    show (k : Int) ≤ N - 1 by omega, show (-(k : Int) + N) ≤ N by omega, show 0 ≤ -(k : Int) + N by omega]
  refine ⟨by omega, Bitmask.heq_lsb (by omega) (fun i => ?_)⟩
  simp [BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft]
  by_cases h1 : i < k
  · simp [h1]
  · by_cases h2 : i < N
    · simp [h1, h2, show ((i - k : Nat) : Int) < -↑k + ↑N by omega]
    · simp [h1, h2, show ¬ ((i - k : Nat) : Int) < -↑k + ↑N by omega]

theorem LSR_run (σ : St) (N : Nat) (x : BitVec N) (k : Nat) (hk : k < N) :
    (LSR N ⟨N, x⟩ k).run σ = .ok (⟨N, x >>> k⟩, σ) := by
  simp [LSR, Asl.assert, Asl.checkInt, Bits.slice, Bits.concat, «Zeros-1», «ZeroExtend-1», Asl.Int.slice, hk,
    show (k : Int) ≤ N - 1 by omega, show (-(k : Int) + N) ≤ N by omega, show 0 ≤ -(k : Int) + N by omega,
    show (k : Int) + (-(k : Int) + N) ≤ N by omega]
  refine ⟨by omega, Bitmask.heq_lsb (by omega) (fun i => ?_)⟩
  simp [BitVec.getLsbD_append, BitVec.getLsbD_ushiftRight]
  intro h
  have := BitVec.lt_of_getLsbD h
  omega

theorem ASR_run (σ : St) (N : Nat) (x : BitVec N) (k : Nat) (hk : k < N) :
    (ASR N ⟨N, x⟩ k).run σ = .ok (⟨N, x.sshiftRight k⟩, σ) := by
  have hm : (if (k : Int) < (N : Int) - 1 then (k : Int) else (N : Int) - 1) = k := by split <;> omega
  have e1 : (-(k : Int) + N).toNat = N - k := by omega
  have key : ((x.toNat >>> k % 2 ^ (N - k)) >>> ((N - k) - 1) % 2 = 1) ↔ x.msb = true := by
    have h := Nat.testBit_eq_decide_div_mod_eq (x := x.toNat >>> k % 2 ^ (N - k)) (i := N - k - 1)
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show k + (N - k - 1) = N - 1 by omega] at h
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD, Nat.shiftRight_eq_div_pow _ (N - k - 1)]
    simp only [show N - k - 1 < N - k by omega, decide_true, Bool.true_and] at h
    rw [h]; simp
  simp [ASR, «Min-1», Asl.assert, Asl.checkInt, Bits.slice, Bits.concat, «Zeros-1», «SignExtend-1», «Replicate-1»,
    «Ones-1», Asl.Int.slice, Bits.eq, Bits.lit, hm,
    show (k : Int) ≤ N - 1 by omega, show (-(k : Int) + N) ≤ N by omega, show 0 ≤ -(k : Int) + N by omega,
    show (k : Int) + (-(k : Int) + N) ≤ N by omega, show 1 ≤ -(k : Int) + N by omega,
    show -(k : Int) + N ≤ ((N - k : Nat) : Int) by omega, e1]
  simp only [key]
  cases hx : x.msb
  · simp
    refine ⟨by omega, Bitmask.heq_lsb (by omega) (fun i => ?_)⟩
    simp [BitVec.getLsbD_append, BitVec.getLsbD_sshiftRight, hx]
    by_cases h : i + k < N
    · simp [show (i : Int) < -↑k + ↑N by omega, show ¬ N ≤ i by omega, show k + i < N by omega]
    · simp [show ¬ (i : Int) < -↑k + ↑N by omega, show ¬ k + i < N by omega]
  · simp [Bits.not]
    refine ⟨by omega, Bitmask.heq_lsb (by omega) (fun i => ?_)⟩
    simp [BitVec.getLsbD_append, BitVec.getLsbD_sshiftRight, hx]
    by_cases h : i + k < N
    · simp [show (i : Int) < -↑k + ↑N by omega, show ¬ N ≤ i by omega, show k + i < N by omega]
    · by_cases h2 : i < N
      · simp [show ¬ (i : Int) < -↑k + ↑N by omega, show ¬ N ≤ i by omega, show ¬ k + i < N by omega, e1]
        omega
      · simp [show ¬ (i : Int) < -↑k + ↑N by omega, show N ≤ i by omega, e1]
        omega

/-! ## The spec's step in closed form -/

theorem fld (sf op s : BitVec 1) (shift : BitVec 2) (rm : BitVec 5) (imm6 : BitVec 6) (rn rd : BitVec 5) :
    ((addSubShiftWord sf op s shift rm imm6 rn rd : BitVec 32) >>> 31).setWidth 1 = sf ∧
    ((addSubShiftWord sf op s shift rm imm6 rn rd : BitVec 32) >>> 30).setWidth 1 = op ∧
    ((addSubShiftWord sf op s shift rm imm6 rn rd : BitVec 32) >>> 29).setWidth 1 = s ∧
    ((addSubShiftWord sf op s shift rm imm6 rn rd : BitVec 32) >>> 22).setWidth 2 = shift ∧
    ((addSubShiftWord sf op s shift rm imm6 rn rd : BitVec 32) >>> 16).setWidth 5 = rm ∧
    ((addSubShiftWord sf op s shift rm imm6 rn rd : BitVec 32) >>> 10).setWidth 6 = imm6 ∧
    ((addSubShiftWord sf op s shift rm imm6 rn rd : BitVec 32) >>> 5).setWidth 5 = rn ∧
    ((addSubShiftWord sf op s shift rm imm6 rn rd : BitVec 32) >>> 0).setWidth 5 = rd := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [addSubShiftWord, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append] <;>
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

/-- Kraken's shift type as the spec's. -/
def specShift : Kraken.AArch64.ShiftType → Spec.ShiftType
  | .LSL => .ShiftType_LSL
  | .LSR => .ShiftType_LSR
  | .ASR => .ShiftType_ASR
  | .ROR => .ShiftType_ROR

theorem decodeShift_eq (st : Kraken.AArch64.ShiftType) :
    (DecodeShift ⟨2, addSubShiftType st⟩ : M Spec.ShiftType) = pure (specShift st) := by
  cases st <;> rfl

theorem shift_ne3 (st : Kraken.AArch64.ShiftType) (h : st ≠ .ROR) :
    ({ w := 2, v := addSubShiftType st } : Bits).eq (Bits.lit 2 3) = false := by
  cases st <;> first | rfl | exact absurd rfl h

theorem sf_ok (w : RegWidth) (amt : Int64) (h0 : 0 ≤ amt.toInt) (hl : amt.toInt < w.bits) {α : Type}
    (A B : M α) :
    (if ({ w := 1, v := sfBit w } : Bits).eq (Bits.lit 1 0) = true then do
      let x ← Bits.slice ⟨6, BitVec.ofInt 6 amt.toInt⟩ 5 1
      let y ← (pure (x.eq (Bits.lit 1 1)) : M Bool)
      if y = true then A else B
    else do
      let y ← (pure false : M Bool)
      if y = true then A else B) = B := by
  cases w
  · obtain ⟨k, hk, hk32⟩ : ∃ k : Nat, amt.toInt = k ∧ k < 32 :=
      ⟨amt.toInt.toNat, by omega, by simp [RegWidth.bits] at hl; omega⟩
    have hb : ((BitVec.ofInt 6 amt.toInt >>> 5).setWidth 1) = 0 := by
      rw [hk, BitVec.ofInt_natCast]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (show k < 64 by omega)]
      omega
    simp [Bits.slice, Bits.eq, Bits.lit, sfBit, hb]
  · simp [Bits.eq, Bits.lit, sfBit]

theorem ShiftReg_run (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (e : ShiftRegExpr w) (p : Std.Rco Int64) (hne : e.shift ≠ .ROR) (h0 : 0 ≤ e.amount.toInt)
    (hl : e.amount.toInt < w.bits) :
    (ShiftReg (w.bits : Int) ((zrField e.reg).toNat : Int) (specShift e.shift)
      ((BitVec.ofInt 6 e.amount.toInt).toNat : Int)).run σ = .ok (⟨w.bits, e.interp s.regs p⟩, σ) := by
  have hw : w.bits ≤ 64 := by cases w <;> decide
  have hk : (BitVec.ofInt 6 e.amount.toInt).toNat = e.amount.toInt.toNat := by
    rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt h0 (by omega)]
  obtain ⟨r, amt, st⟩ := e
  simp only at hne h0 hl hk ⊢
  rw [hk]
  have hb : amt.toInt.toNat < w.bits := by omega
  have hX := Branch.X_w_run σ s pc hrel r
  cases st
  · simp only [ShiftReg, specShift, bind_run, hX, Outcome.ok_bind']
    simp (config := { decide := true }) only [ite_true, ite_false]
    rw [bind_run, LSL_run _ _ _ _ hb]
    simp only [Outcome.ok_bind', pure_run]
    rfl
  · simp only [ShiftReg, specShift, bind_run, hX, Outcome.ok_bind']
    simp (config := { decide := true }) only [ite_true, ite_false]
    rw [bind_run, LSR_run _ _ _ _ hb]
    simp only [Outcome.ok_bind', pure_run]
    rfl
  · simp only [ShiftReg, specShift, bind_run, hX, Outcome.ok_bind']
    simp (config := { decide := true }) only [ite_true, ite_false]
    rw [bind_run, ASR_run _ _ _ _ hb]
    simp only [Outcome.ok_bind', pure_run]
    rfl
  · exact absurd rfl hne

theorem add_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (d n : RegOrZr w) (e : ShiftRegExpr w) (p : Std.Rco Int64) (hf : addSubShiftFits e = true) :
    (instr_add_addsub_shift ⟨32, addSubShiftWord (sfBit w) 0 0 (addSubShiftType e.shift) (zrField e.reg)
      (BitVec.ofInt 6 e.amount.toInt) (zrField n) (zrField d)⟩).run σ =
      .ok ((), CondSel.wrPost σ (zrField d).toNat ((s.regs.getRegOrZr n + e.interp s.regs p).setWidth 64)) := by
  simp only [addSubShiftFits, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨hne, h0, hl⟩ := hf
  replace hne : e.shift ≠ .ROR := by intro h; rw [h] at hne; exact absurd hne (by decide)
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := fld (sfBit w) 0 0 (addSubShiftType e.shift) (zrField e.reg)
      (BitVec.ofInt 6 e.amount.toInt) (zrField n) (zrField d)
  have hpos : 0 < w.bits := by cases w <;> decide
  have hun : ({ w := 5, v := zrField n } : Bits).UInt = ((zrField n).toNat : Int) := rfl
  have hum : ({ w := 5, v := zrField e.reg } : Bits).UInt = ((zrField e.reg).toNat : Int) := rfl
  have hud : ({ w := 5, v := zrField d } : Bits).UInt = ((zrField d).toNat : Int) := rfl
  have hui : ({ w := 6, v := BitVec.ofInt 6 e.amount.toInt } : Bits).UInt =
    ((BitVec.ofInt 6 e.amount.toInt).toNat : Int) := rfl
  unfold instr_add_addsub_shift
  simp only [bind_run]
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, f8, pure_run, Outcome.ok_bind']
  rw [shift_ne3 _ hne]
  simp only [Bool.false_eq_true, ite_false]
  rw [sf_ok w e.amount h0 hl]
  rw [hun, hum, hud, hui, AddSubImm.shl_sf, decodeShift_eq]
  simp only [bind_run, pure_run, Outcome.ok_bind', Branch.X_w_run σ s pc hrel, ShiftReg_run σ s pc hrel e p hne h0 hl,
    CondSel.slice0, AddSubImm.AWC_add _ _ hpos]
  exact CondSel.Xw_zr_run σ d _

theorem sub_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (d n : RegOrZr w) (e : ShiftRegExpr w) (p : Std.Rco Int64) (hf : addSubShiftFits e = true) :
    (instr_sub_addsub_shift ⟨32, addSubShiftWord (sfBit w) 1 0 (addSubShiftType e.shift) (zrField e.reg)
      (BitVec.ofInt 6 e.amount.toInt) (zrField n) (zrField d)⟩).run σ =
      .ok ((), CondSel.wrPost σ (zrField d).toNat ((s.regs.getRegOrZr n - e.interp s.regs p).setWidth 64)) := by
  simp only [addSubShiftFits, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨hne, h0, hl⟩ := hf
  replace hne : e.shift ≠ .ROR := by intro h; rw [h] at hne; exact absurd hne (by decide)
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := fld (sfBit w) 1 0 (addSubShiftType e.shift) (zrField e.reg)
      (BitVec.ofInt 6 e.amount.toInt) (zrField n) (zrField d)
  have hpos : 0 < w.bits := by cases w <;> decide
  have hun : ({ w := 5, v := zrField n } : Bits).UInt = ((zrField n).toNat : Int) := rfl
  have hum : ({ w := 5, v := zrField e.reg } : Bits).UInt = ((zrField e.reg).toNat : Int) := rfl
  have hud : ({ w := 5, v := zrField d } : Bits).UInt = ((zrField d).toNat : Int) := rfl
  have hui : ({ w := 6, v := BitVec.ofInt 6 e.amount.toInt } : Bits).UInt =
    ((BitVec.ofInt 6 e.amount.toInt).toNat : Int) := rfl
  unfold instr_sub_addsub_shift
  simp only [bind_run]
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, f8, pure_run, Outcome.ok_bind']
  rw [shift_ne3 _ hne]
  simp only [Bool.false_eq_true, ite_false]
  rw [sf_ok w e.amount h0 hl]
  rw [hun, hum, hud, hui, AddSubImm.shl_sf, decodeShift_eq]
  simp only [bind_run, pure_run, Outcome.ok_bind', Branch.X_w_run σ s pc hrel, ShiftReg_run σ s pc hrel e p hne h0 hl,
    CondSel.slice0, AddSubImm.not_mk, AddSubImm.AWC_sub _ _ hpos]
  exact CondSel.Xw_zr_run σ d _

theorem sf_ok' (w : RegWidth) (amt : Int64) (h0 : 0 ≤ amt.toInt) (hl : amt.toInt < w.bits) {α : Type}
    (A B : M α) :
    (if ({ w := 1, v := sfBit w } : Bits).eq (Bits.lit 1 0) = true then do
      let x ← Bits.slice ⟨6, BitVec.ofInt 6 amt.toInt⟩ 5 1
      if x.eq (Bits.lit 1 1) = true then A else B
    else B) = B := by
  have := sf_ok w amt h0 hl A B
  simpa only [pure_bind, Bool.false_eq_true, ite_false] using this

theorem adds_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (d n : RegOrZr w) (e : ShiftRegExpr w) (p : Std.Rco Int64) (hf : addSubShiftFits e = true) :
    (instr_adds_addsub_shift ⟨32, addSubShiftWord (sfBit w) 0 1 (addSubShiftType e.shift) (zrField e.reg)
      (BitVec.ofInt 6 e.amount.toInt) (zrField n) (zrField d)⟩).run σ =
      .ok ((), AddSubImm.flagsPost (AddSubImm.xzrPost σ (zrField d).toNat
        ((s.regs.getRegOrZr n + e.interp s.regs p).setWidth 64))
        (StatusFlags.adds (s.regs.getRegOrZr n + e.interp s.regs p) (s.regs.getRegOrZr n) (e.interp s.regs p))) := by
  simp only [addSubShiftFits, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨hne, h0, hl⟩ := hf
  replace hne : e.shift ≠ .ROR := by intro h; rw [h] at hne; exact absurd hne (by decide)
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := fld (sfBit w) 0 1 (addSubShiftType e.shift) (zrField e.reg)
      (BitVec.ofInt 6 e.amount.toInt) (zrField n) (zrField d)
  have hpos : 0 < w.bits := by cases w <;> decide
  have hun : ({ w := 5, v := zrField n } : Bits).UInt = ((zrField n).toNat : Int) := rfl
  have hum : ({ w := 5, v := zrField e.reg } : Bits).UInt = ((zrField e.reg).toNat : Int) := rfl
  have hud : ({ w := 5, v := zrField d } : Bits).UInt = ((zrField d).toNat : Int) := rfl
  have hui : ({ w := 6, v := BitVec.ofInt 6 e.amount.toInt } : Bits).UInt =
    ((BitVec.ofInt 6 e.amount.toInt).toNat : Int) := rfl
  generalize hW : addSubShiftWord (sfBit w) 0 1 (addSubShiftType e.shift) (zrField e.reg)
      (BitVec.ofInt 6 e.amount.toInt) (zrField n) (zrField d) = W at f1 f2 f3 f4 f5 f6 f7 f8 ⊢
  unfold instr_adds_addsub_shift
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word W 31 1 (by decide), slice_word W 30 1 (by decide), slice_word W 29 1 (by decide),
    slice_word W 22 2 (by decide), slice_word W 16 5 (by decide), slice_word W 10 6 (by decide),
    slice_word W 5 5 (by decide), slice_word W 0 5 (by decide)]
  simp only [Int.reduceToNat, pure_bind, f1, f2, f3, f4, f5, f6, f7, f8]
  rw [shift_ne3 _ hne]
  simp only [Bool.false_eq_true, ite_false]
  rw [sf_ok' w e.amount h0 hl]
  obtain ⟨s1, s2, s3, s4⟩ := AddSubImm.nzcv_slices
    (StatusFlags.adds (s.regs.getRegOrZr n + e.interp s.regs p) (s.regs.getRegOrZr n) (e.interp s.regs p))
  rw [hun, hum, hud, hui, AddSubImm.shl_sf, decodeShift_eq]
  simp only [bind_run, pure_run, Outcome.ok_bind', Branch.X_w_run σ s pc hrel, ShiftReg_run σ s pc hrel e p hne h0 hl,
    CondSel.slice0, AddSubImm.AWC_add _ _ hpos]
  simp only [AddSubImm.xzr_run, Outcome.ok_bind', getThe_run, s1, s2, s3, s4, pure_run, modifyThe_run]
  rfl


theorem subs_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (d n : RegOrZr w) (e : ShiftRegExpr w) (p : Std.Rco Int64) (hf : addSubShiftFits e = true) :
    (instr_subs_addsub_shift ⟨32, addSubShiftWord (sfBit w) 1 1 (addSubShiftType e.shift) (zrField e.reg)
      (BitVec.ofInt 6 e.amount.toInt) (zrField n) (zrField d)⟩).run σ =
      .ok ((), AddSubImm.flagsPost (AddSubImm.xzrPost σ (zrField d).toNat
        ((s.regs.getRegOrZr n - e.interp s.regs p).setWidth 64))
        (StatusFlags.subs (s.regs.getRegOrZr n - e.interp s.regs p) (s.regs.getRegOrZr n) (e.interp s.regs p))) := by
  simp only [addSubShiftFits, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨hne, h0, hl⟩ := hf
  replace hne : e.shift ≠ .ROR := by intro h; rw [h] at hne; exact absurd hne (by decide)
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := fld (sfBit w) 1 1 (addSubShiftType e.shift) (zrField e.reg)
      (BitVec.ofInt 6 e.amount.toInt) (zrField n) (zrField d)
  have hpos : 0 < w.bits := by cases w <;> decide
  have hun : ({ w := 5, v := zrField n } : Bits).UInt = ((zrField n).toNat : Int) := rfl
  have hum : ({ w := 5, v := zrField e.reg } : Bits).UInt = ((zrField e.reg).toNat : Int) := rfl
  have hud : ({ w := 5, v := zrField d } : Bits).UInt = ((zrField d).toNat : Int) := rfl
  have hui : ({ w := 6, v := BitVec.ofInt 6 e.amount.toInt } : Bits).UInt =
    ((BitVec.ofInt 6 e.amount.toInt).toNat : Int) := rfl
  generalize hW : addSubShiftWord (sfBit w) 1 1 (addSubShiftType e.shift) (zrField e.reg)
      (BitVec.ofInt 6 e.amount.toInt) (zrField n) (zrField d) = W at f1 f2 f3 f4 f5 f6 f7 f8 ⊢
  unfold instr_subs_addsub_shift
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word W 31 1 (by decide), slice_word W 30 1 (by decide), slice_word W 29 1 (by decide),
    slice_word W 22 2 (by decide), slice_word W 16 5 (by decide), slice_word W 10 6 (by decide),
    slice_word W 5 5 (by decide), slice_word W 0 5 (by decide)]
  simp only [Int.reduceToNat, pure_bind, f1, f2, f3, f4, f5, f6, f7, f8]
  rw [shift_ne3 _ hne]
  simp only [Bool.false_eq_true, ite_false]
  rw [sf_ok' w e.amount h0 hl]
  obtain ⟨s1, s2, s3, s4⟩ := AddSubImm.nzcv_slices
    (StatusFlags.subs (s.regs.getRegOrZr n - e.interp s.regs p) (s.regs.getRegOrZr n) (e.interp s.regs p))
  rw [hun, hum, hud, hui, AddSubImm.shl_sf, decodeShift_eq]
  simp only [bind_run, pure_run, Outcome.ok_bind', Branch.X_w_run σ s pc hrel, ShiftReg_run σ s pc hrel e p hne h0 hl,
    CondSel.slice0, AddSubImm.not_mk, AddSubImm.AWC_sub _ _ hpos]
  simp only [AddSubImm.xzr_run, Outcome.ok_bind', getThe_run, s1, s2, s3, s4, pure_run, modifyThe_run]
  rfl

/-! ## The step, and agreement with Kraken -/

theorem matches_cls (sf op s : BitVec 1) (shift : BitVec 2) (rm : BitVec 5) (imm6 : BitVec 6) (rn rd : BitVec 5)
    (cls : Cls)
    (hc : cls = .instr_add_addsub_shift ∧ op = 0 ∧ s = 0 ∨ cls = .instr_adds_addsub_shift ∧ op = 0 ∧ s = 1 ∨
      cls = .instr_sub_addsub_shift ∧ op = 1 ∧ s = 0 ∨ cls = .instr_subs_addsub_shift ∧ op = 1 ∧ s = 1) :
    cls.encodings.any (·.matches (addSubShiftWord sf op s shift rm imm6 rn rd)) = true := by
  have hsf : sf = 0 ∨ sf = 1 := by rcases sf with ⟨_|_|_⟩ <;> simp_all <;> omega
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hsf with rfl | rfl <;>
    simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq]
  all_goals first
    | (left; ext i hi; simp only [addSubShiftWord, BitVec.getElem_and, BitVec.getElem_append]
       rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp; done)
    | (right; ext i hi; simp only [addSubShiftWord, BitVec.getElem_and, BitVec.getElem_append]
       rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp)

/-- A non-flag-setting form falls through to `CondSel.csPost`: the register write (dropped for
`XZR`), then the PC advances by 4. -/
theorem arm_wr (e : Enc) (σ : St) (rd : Nat) (v : BitVec 64)
    (hm : e.cls.encodings.any (·.matches e.word) = true)
    (h : (e.cls.run ⟨32, e.word⟩).run { σ with krakenBranched := false } =
      .ok ((), CondSel.wrPost { σ with krakenBranched := false } rd v)) :
    Arm.run e σ = .ok ((), CondSel.csPost σ rd v) := by
  rw [arm_run_of e σ _ hm h]
  rw [ite_eq_right_of_eq_false _ _ (by rw [CondSel.wrPost_kb]; exact eq_false Bool.false_ne_true)]
  rfl

/-- The encoding of a shifted-register add/subtract, and its operand's fit. -/
theorem enc_mem {w : RegWidth} {cls : Cls} {op s : BitVec 1} {d n : RegOrZr w} {e : ShiftRegExpr w} {en : Enc}
    (he : en ∈ addSubShiftEnc cls op s d n e) :
    addSubShiftFits e = true ∧ en = ⟨cls, addSubShiftWord (sfBit w) op s (addSubShiftType e.shift) (zrField e.reg)
      (BitVec.ofInt 6 e.amount.toInt) (zrField n) (zrField d)⟩ := by
  unfold addSubShiftEnc at he
  split at he
  · exact ⟨‹_›, List.mem_singleton.mp he⟩
  · simp at he

theorem kraken_add_run [Kraken.Labels] {w : RegWidth} (d n : RegOrZr w) (e : ShiftRegExpr w) (s : MachineData)
    (p : Std.Rco Int64) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, .ADD_s d n e⟩ s p).All post ↔
      post ⟨{ s with regs := s.regs.setRegOrZr d (s.regs.getRegOrZr n + e.interp s.regs p) }, p.upper⟩ :=
  Iff.rfl

theorem kraken_sub_run [Kraken.Labels] {w : RegWidth} (d n : RegOrZr w) (e : ShiftRegExpr w) (s : MachineData)
    (p : Std.Rco Int64) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, .SUB_s d n e⟩ s p).All post ↔
      post ⟨{ s with regs := s.regs.setRegOrZr d (s.regs.getRegOrZr n - e.interp s.regs p) }, p.upper⟩ :=
  Iff.rfl

theorem kraken_adds_run [Kraken.Labels] {w : RegWidth} (d n : RegOrZr w) (e : ShiftRegExpr w) (s : MachineData)
    (p : Std.Rco Int64) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, .ADDS_s d n e⟩ s p).All post ↔
      post ⟨{ s with
        status := StatusFlags.adds (s.regs.getRegOrZr n + e.interp s.regs p) (s.regs.getRegOrZr n) (e.interp s.regs p),
        regs := s.regs.setRegOrZr d (s.regs.getRegOrZr n + e.interp s.regs p) }, p.upper⟩ :=
  Iff.rfl

theorem kraken_subs_run [Kraken.Labels] {w : RegWidth} (d n : RegOrZr w) (e : ShiftRegExpr w) (s : MachineData)
    (p : Std.Rco Int64) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, .SUBS_s d n e⟩ s p).All post ↔
      post ⟨{ s with
        status := StatusFlags.subs (s.regs.getRegOrZr n - e.interp s.regs p) (s.regs.getRegOrZr n) (e.interp s.regs p),
        regs := s.regs.setRegOrZr d (s.regs.getRegOrZr n - e.interp s.regs p) }, p.upper⟩ :=
  Iff.rfl

theorem add_matches' [Kraken.Labels] {w : RegWidth} (d n : RegOrZr w) (e : ShiftRegExpr w) (p : Std.Rco Int64)
    (en : Enc) (he : en ∈ encode ⟨w, .ADD_s d n e⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .ADD_s d n e⟩ en p ∧ CompleteForAnyPC ⟨w, .ADD_s d n e⟩ en p := by
  have he' : en ∈ addSubShiftEnc .instr_add_addsub_shift 0 0 d n e := by simpa only [encode] using he
  obtain ⟨hf, rfl⟩ := enc_mem he'
  have harm : ∀ s σ, Setting s p σ → Arm.run ⟨.instr_add_addsub_shift, addSubShiftWord (sfBit w) 0 0
      (addSubShiftType e.shift) (zrField e.reg) (BitVec.ofInt 6 e.amount.toInt) (zrField n) (zrField d)⟩ σ =
      .ok ((), CondSel.csPost σ (zrField d).toNat ((s.regs.getRegOrZr n + e.interp s.regs p).setWidth 64)) :=
    fun s σ hs => arm_wr _ σ _ _ (matches_cls _ _ _ _ _ _ _ _ _ (.inl ⟨rfl, rfl, rfl⟩))
      (add_cls { σ with krakenBranched := false } s _ (Branch.rel_kb s _ σ hs.rel) d n e p hf)
  refine ⟨fun s σ post hs hk => ?_, fun s σ post hs ha => ?_⟩
  · rw [kraken_add_run] at hk
    rw [harm s σ hs]
    exact ⟨hs.inv.of_fixed (CondSel.csPost_fixed ..), CondSel.csPost_fixed ..,
      CondSel.csPost_frame .., _,
      CondSel.rel_post s _ _ σ hs.rel d _ (Branch.lr_eq p hs.len).symm, hk⟩
  · rw [harm s σ hs.toSetting] at ha
    rw [kraken_add_run]
    exact ha _ (CondSel.rel_post s _ _ σ hs.rel d _ (Branch.lr_eq p hs.len).symm)

theorem sub_matches' [Kraken.Labels] {w : RegWidth} (d n : RegOrZr w) (e : ShiftRegExpr w) (p : Std.Rco Int64)
    (en : Enc) (he : en ∈ encode ⟨w, .SUB_s d n e⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .SUB_s d n e⟩ en p ∧ CompleteForAnyPC ⟨w, .SUB_s d n e⟩ en p := by
  have he' : en ∈ addSubShiftEnc .instr_sub_addsub_shift 1 0 d n e := by simpa only [encode] using he
  obtain ⟨hf, rfl⟩ := enc_mem he'
  have harm : ∀ s σ, Setting s p σ → Arm.run ⟨.instr_sub_addsub_shift, addSubShiftWord (sfBit w) 1 0
      (addSubShiftType e.shift) (zrField e.reg) (BitVec.ofInt 6 e.amount.toInt) (zrField n) (zrField d)⟩ σ =
      .ok ((), CondSel.csPost σ (zrField d).toNat ((s.regs.getRegOrZr n - e.interp s.regs p).setWidth 64)) :=
    fun s σ hs => arm_wr _ σ _ _ (matches_cls _ _ _ _ _ _ _ _ _ (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))))
      (sub_cls { σ with krakenBranched := false } s _ (Branch.rel_kb s _ σ hs.rel) d n e p hf)
  refine ⟨fun s σ post hs hk => ?_, fun s σ post hs ha => ?_⟩
  · rw [kraken_sub_run] at hk
    rw [harm s σ hs]
    exact ⟨hs.inv.of_fixed (CondSel.csPost_fixed ..), CondSel.csPost_fixed ..,
      CondSel.csPost_frame .., _,
      CondSel.rel_post s _ _ σ hs.rel d _ (Branch.lr_eq p hs.len).symm, hk⟩
  · rw [harm s σ hs.toSetting] at ha
    rw [kraken_sub_run]
    exact ha _ (CondSel.rel_post s _ _ σ hs.rel d _ (Branch.lr_eq p hs.len).symm)

theorem adds_matches' [Kraken.Labels] {w : RegWidth} (d n : RegOrZr w) (e : ShiftRegExpr w) (p : Std.Rco Int64)
    (en : Enc) (he : en ∈ encode ⟨w, .ADDS_s d n e⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .ADDS_s d n e⟩ en p ∧ CompleteForAnyPC ⟨w, .ADDS_s d n e⟩ en p := by
  have he' : en ∈ addSubShiftEnc .instr_adds_addsub_shift 0 1 d n e := by simpa only [encode] using he
  obtain ⟨hf, rfl⟩ := enc_mem he'
  have harm : ∀ s σ, Setting s p σ → Arm.run ⟨.instr_adds_addsub_shift, addSubShiftWord (sfBit w) 0 1
      (addSubShiftType e.shift) (zrField e.reg) (BitVec.ofInt 6 e.amount.toInt) (zrField n) (zrField d)⟩ σ =
      .ok ((), AddSubImm.flagsFinal σ (zrField d).toNat ((s.regs.getRegOrZr n + e.interp s.regs p).setWidth 64)
        (StatusFlags.adds (s.regs.getRegOrZr n + e.interp s.regs p) (s.regs.getRegOrZr n) (e.interp s.regs p))) :=
    fun s σ hs => AddSubImm.arm_flags _ σ _ _ _ (matches_cls _ _ _ _ _ _ _ _ _ (.inr (.inl ⟨rfl, rfl, rfl⟩)))
      (adds_cls { σ with krakenBranched := false } s _ (Branch.rel_kb s _ σ hs.rel) d n e p hf)
  refine ⟨fun s σ post hs hk => ?_, fun s σ post hs ha => ?_⟩
  · rw [kraken_adds_run] at hk
    rw [harm s σ hs]
    exact ⟨hs.inv.of_fixed (AddSubImm.flagsFinal_fixed ..), AddSubImm.flagsFinal_fixed ..,
      AddSubImm.flagsFinal_frame .., _,
      AddSubImm.rel_flags s p.lower p.upper σ hs.rel d _ _ (by rw [hs.len]; simp), hk⟩
  · rw [harm s σ hs.toSetting] at ha
    rw [kraken_adds_run]
    exact ha _ (AddSubImm.rel_flags s p.lower p.upper σ hs.rel d _ _ (by rw [hs.len]; simp))

theorem subs_matches' [Kraken.Labels] {w : RegWidth} (d n : RegOrZr w) (e : ShiftRegExpr w) (p : Std.Rco Int64)
    (en : Enc) (he : en ∈ encode ⟨w, .SUBS_s d n e⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .SUBS_s d n e⟩ en p ∧ CompleteForAnyPC ⟨w, .SUBS_s d n e⟩ en p := by
  have he' : en ∈ addSubShiftEnc .instr_subs_addsub_shift 1 1 d n e := by simpa only [encode] using he
  obtain ⟨hf, rfl⟩ := enc_mem he'
  have harm : ∀ s σ, Setting s p σ → Arm.run ⟨.instr_subs_addsub_shift, addSubShiftWord (sfBit w) 1 1
      (addSubShiftType e.shift) (zrField e.reg) (BitVec.ofInt 6 e.amount.toInt) (zrField n) (zrField d)⟩ σ =
      .ok ((), AddSubImm.flagsFinal σ (zrField d).toNat ((s.regs.getRegOrZr n - e.interp s.regs p).setWidth 64)
        (StatusFlags.subs (s.regs.getRegOrZr n - e.interp s.regs p) (s.regs.getRegOrZr n) (e.interp s.regs p))) :=
    fun s σ hs => AddSubImm.arm_flags _ σ _ _ _ (matches_cls _ _ _ _ _ _ _ _ _ (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩))))
      (subs_cls { σ with krakenBranched := false } s _ (Branch.rel_kb s _ σ hs.rel) d n e p hf)
  refine ⟨fun s σ post hs hk => ?_, fun s σ post hs ha => ?_⟩
  · rw [kraken_subs_run] at hk
    rw [harm s σ hs]
    exact ⟨hs.inv.of_fixed (AddSubImm.flagsFinal_fixed ..), AddSubImm.flagsFinal_fixed ..,
      AddSubImm.flagsFinal_frame .., _,
      AddSubImm.rel_flags s p.lower p.upper σ hs.rel d _ _ (by rw [hs.len]; simp), hk⟩
  · rw [harm s σ hs.toSetting] at ha
    rw [kraken_subs_run]
    exact ha _ (AddSubImm.rel_flags s p.lower p.upper σ hs.rel d _ _ (by rw [hs.len]; simp))

/-! ## The theorems -/

theorem add_shift_matches {w : RegWidth} (d n : RegOrZr w) (e : ShiftRegExpr w) : MatchesASLAnyPC ⟨w, .ADD_s d n e⟩ :=
  CondSel.matches_of _ fun p en he => add_matches' d n e p en he

theorem adds_shift_matches {w : RegWidth} (d n : RegOrZr w) (e : ShiftRegExpr w) : MatchesASLAnyPC ⟨w, .ADDS_s d n e⟩ :=
  CondSel.matches_of _ fun p en he => adds_matches' d n e p en he

theorem sub_shift_matches {w : RegWidth} (d n : RegOrZr w) (e : ShiftRegExpr w) : MatchesASLAnyPC ⟨w, .SUB_s d n e⟩ :=
  CondSel.matches_of _ fun p en he => sub_matches' d n e p en he

theorem subs_shift_matches {w : RegWidth} (d n : RegOrZr w) (e : ShiftRegExpr w) : MatchesASLAnyPC ⟨w, .SUBS_s d n e⟩ :=
  CondSel.matches_of _ fun p en he => subs_matches' d n e p en he

end KrakenASL.Proofs.AddSubShift
