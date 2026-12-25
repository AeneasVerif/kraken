module

public import KrakenASL.Proofs.Logic
public import KrakenASL.Proofs.CondSel

/-! # Logical (shifted register): the spec's step in closed form, and Kraken's agreement with it

`AND`, `BIC`, `ORR`, `ORN`, `EOR`, `EON` (writing a register or `XZR`) and `ANDS`, `BICS` (also
writing the flags), each with register-or-`XZR` operands, the second shifted by `LSL`, `LSR`, `ASR`
or `ROR` by an amount below the operand width (so also their aliases `MOV`, `MVN`, `TST`, which are
these with particular operands). The spec's `ShiftReg` is Kraken's `ShiftRegExpr.interp`
(`shiftReg_run`), from closed forms of the library shifts (`LSL_run`, `LSR_run`, `ASR_run`, and
`Bitmask.ROR_run`). The six classes without flags share one closed form (`ls_cls`) and one
agreement proof (`ls_matches_of`); `ANDS` and `BICS` share another (`lsf_cls`, `lsf_matches_of`),
whose flags are those of `ANDS` (immediate) (`Logic.rel_ands`). -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs.LogShift

open KrakenASL KrakenASL.Spec KrakenASL.Asl KrakenASL.Proofs KrakenASL.Proofs.Branch KrakenASL.Proofs.Bitmask

/-! ## The library shifts -/

theorem LSL_run (σ : St) (N : Nat) (x : BitVec N) (a : Nat) (ha : a < N) :
    (LSL N ⟨N, x⟩ a).run σ = .ok (⟨N, x <<< a⟩, σ) := by
  simp [LSL, Asl.assert, Asl.checkInt, Bits.slice, Bits.concat, «Zeros-1», Asl.Int.slice,
    show (a : Int) < N by omega, show (a : Int) ≤ N - 1 by omega,
    show 0 ≤ -(a : Int) + N ∧ -(a : Int) + N ≤ N by omega]
  refine ⟨by omega, heq_lsb (by omega) (fun i => ?_)⟩
  simp [BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft]
  by_cases h1 : i < a
  · simp [h1]
  · by_cases h2 : i < N
    · simp [h1, h2, show ((i - a : Nat) : Int) < -(a : Int) + N by omega]
    · simp [h1, h2, show ¬ ((i - a : Nat) : Int) < -(a : Int) + N by omega]

theorem LSR_run (σ : St) (N : Nat) (x : BitVec N) (a : Nat) (ha : a < N) :
    (LSR N ⟨N, x⟩ a).run σ = .ok (⟨N, x >>> a⟩, σ) := by
  have e2 : -(a : Int) + N = ((N - a : Nat) : Int) := by omega
  have e3 : (N : Int) - ((N - a : Nat) : Int) = (a : Nat) := by omega
  simp [LSR, Asl.assert, Asl.checkInt, Bits.slice, Bits.concat, «Zeros-1», «ZeroExtend-1», Asl.Int.slice,
    show (a : Int) < N by omega, show (a : Int) ≤ N - 1 by omega, e2, e3,
    show (a : Int) + ((N - a : Nat) : Int) ≤ N by omega]
  refine ⟨by omega, heq_lsb (by omega) (fun i => ?_)⟩
  simp [BitVec.getLsbD_append, BitVec.getLsbD_ushiftRight]
  intro h
  rcases Nat.lt_or_ge i (N - a) with hc | hc
  · omega
  · rw [BitVec.getLsbD_of_ge x _ (by omega)] at h; simp at h

theorem ASR_run (σ : St) (N : Nat) (x : BitVec N) (a : Nat) (ha : a < N) :
    (ASR N ⟨N, x⟩ a).run σ = .ok (⟨N, x.sshiftRight a⟩, σ) := by
  have hm : (if (a : Int) < N - 1 then (a : Int) else N - 1) = a := by split <;> omega
  have e2 : -(a : Int) + N = ((N - a : Nat) : Int) := by omega
  have e3 : (N : Int) - ((N - a : Nat) : Int) = (a : Nat) := by omega
  simp [ASR, «Min-1», Asl.assert, Asl.checkInt, Bits.slice, Bits.concat, «SignExtend-1», «Replicate-1»,
    hm, show (a : Int) ≤ N - 1 by omega, e2, e3,
    show (a : Int) + ((N - a : Nat) : Int) ≤ N by omega,
    show 1 ≤ ((N - a : Nat) : Int) ∧ N ≤ N - a + a by omega]
  generalize hk : (-1 * (a : Int) + N).toNat = k
  obtain rfl : k = N - a := by omega
  have hb : BitVec.setWidth 1 (BitVec.setWidth (N - a) (x >>> a) >>> (N - a - 1)) =
      if x.msb then 1#1 else 0#1 := by
    ext j hj
    obtain rfl : j = 0 := by omega
    rw [BitVec.msb_eq_getLsbD_last]
    cases h : x.getLsbD (N - 1) <;>
      simp [h, show a + (N - a - 1) = N - 1 by omega, show N - a - 1 < N - a by omega]
  rw [hb]
  cases hm : x.msb
  · simp [Bits.eq, «Zeros-1», Asl.Int.slice, Bits.lit]
    refine ⟨by omega, heq_lsb (by omega) (fun i => ?_)⟩
    simp [BitVec.getLsbD_append, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_ushiftRight, hm]
    by_cases h1 : i < N - a
    · simp [h1, show a + i < N by omega, show ¬ N ≤ i by omega]
    · simp [h1, show ¬ a + i < N by omega]
  · simp [Bits.eq, Ones_run, Bits.lit]
    refine ⟨by omega, heq_lsb (by omega) (fun i => ?_)⟩
    simp [BitVec.getLsbD_append, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_ushiftRight, hm]
    by_cases h1 : i < N - a
    · simp [h1, show a + i < N by omega, show ¬ N ≤ i by omega]
    · by_cases h2 : i < N
      · simp [h1, show ¬ a + i < N by omega, show ¬ N ≤ i by omega, show i - (N - a) < a by omega]
      · simp [h1, show N ≤ i by omega, show ¬ i - (N - a) < a by omega]

/-! ## The shifted operand -/

/-- The spec's shift type for Kraken's. -/
def specShift : Kraken.AArch64.ShiftType → Spec.ShiftType
  | .LSL => .ShiftType_LSL
  | .LSR => .ShiftType_LSR
  | .ASR => .ShiftType_ASR
  | .ROR => .ShiftType_ROR

/-- Kraken's shift of `x` by `a` (`ShiftRegExpr.interp`). -/
def kshift {n : Nat} : Kraken.AArch64.ShiftType → BitVec n → Nat → BitVec n
  | .LSL, x, a => x <<< a
  | .LSR, x, a => x.ushiftRight a
  | .ASR, x, a => x.sshiftRight a
  | .ROR, x, a => x.rotateRight a

theorem decodeShift_run (σ : St) (st : Kraken.AArch64.ShiftType) :
    (DecodeShift ⟨2, st.field⟩).run σ = .ok (specShift st, σ) := by
  cases st <;> rfl

theorem shiftReg_run {w : RegWidth} (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ)
    (m : RegOrZr w) (st : Kraken.AArch64.ShiftType) (a : Nat) (ha : a < w.bits) :
    (ShiftReg (w.bits : Int) ((zrField m).toNat : Int) (specShift st) (a : Int)).run σ =
      .ok (⟨w.bits, kshift st (s.regs.getRegOrZr m) a⟩, σ) := by
  have hL := fun σ x => LSL_run σ w.bits x a ha
  have hR := fun σ x => LSR_run σ w.bits x a ha
  have hA := fun σ x => ASR_run σ w.bits x a ha
  have hO := fun σ x => ROR_run σ w.bits x a ha
  cases st <;> simp [ShiftReg, specShift, X_w_run σ s pc hrel m, hL, hR, hA, hO, kshift]

theorem interp_kshift {w : RegWidth} (e : ShiftRegExpr w) (regs : Reg64s) (p : Std.Rco Int64) :
    e.interp regs p = kshift e.shift (regs.getRegOrZr e.reg) e.amount.toInt.toNat := by
  obtain ⟨r, a, st⟩ := e
  cases st <;> rfl

/-! ## The word -/

theorem fld (sf : BitVec 1) (opc sh : BitVec 2) (n : BitVec 1) (rm : BitVec 5) (imm6 : BitVec 6) (rn rd : BitVec 5) :
    ((logShiftWord sf opc sh n rm imm6 rn rd : BitVec 32) >>> 31).setWidth 1 = sf ∧
    ((logShiftWord sf opc sh n rm imm6 rn rd : BitVec 32) >>> 29).setWidth 2 = opc ∧
    ((logShiftWord sf opc sh n rm imm6 rn rd : BitVec 32) >>> 22).setWidth 2 = sh ∧
    ((logShiftWord sf opc sh n rm imm6 rn rd : BitVec 32) >>> 21).setWidth 1 = n ∧
    ((logShiftWord sf opc sh n rm imm6 rn rd : BitVec 32) >>> 16).setWidth 5 = rm ∧
    ((logShiftWord sf opc sh n rm imm6 rn rd : BitVec 32) >>> 10).setWidth 6 = imm6 ∧
    ((logShiftWord sf opc sh n rm imm6 rn rd : BitVec 32) >>> 5).setWidth 5 = rn ∧
    ((logShiftWord sf opc sh n rm imm6 rn rd : BitVec 32) >>> 0).setWidth 5 = rd := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [logShiftWord, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append] <;>
    rcases i with _|_|_|_|_|_|i <;> first | omega | simp

/-- The word's class: its opcode and operand-inversion bit. -/
def LsCls (cls : Cls) (opc : BitVec 2) (n : BitVec 1) : Prop :=
  cls = .instr_and_log_shift ∧ opc = 0 ∧ n = 0 ∨ cls = .instr_bic_log_shift ∧ opc = 0 ∧ n = 1 ∨
  cls = .instr_orr_log_shift ∧ opc = 1 ∧ n = 0 ∨ cls = .instr_orn_log_shift ∧ opc = 1 ∧ n = 1 ∨
  cls = .instr_eor_log_shift ∧ opc = 2 ∧ n = 0 ∨ cls = .instr_eon ∧ opc = 2 ∧ n = 1 ∨
  cls = .instr_ands_log_shift ∧ opc = 3 ∧ n = 0 ∨ cls = .instr_bics ∧ opc = 3 ∧ n = 1

theorem matches_ls (sf : BitVec 1) (opc sh : BitVec 2) (n : BitVec 1) (rm : BitVec 5) (imm6 : BitVec 6)
    (rn rd : BitVec 5) (cls : Cls) (hc : LsCls cls opc n) :
    cls.encodings.any (·.matches (logShiftWord sf opc sh n rm imm6 rn rd)) = true := by
  have hsf : sf = 0 ∨ sf = 1 := by rcases sf with ⟨_|_|_⟩ <;> simp_all <;> omega
  rcases hsf with rfl | rfl
  · rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    · simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, Bool.or_false, Bool.or_eq_true,
        beq_iff_eq]
      left; ext i hi
      simp only [logShiftWord, BitVec.getElem_and, BitVec.getElem_append]
      rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp
  · rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    · simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, Bool.or_false, Bool.or_eq_true,
        beq_iff_eq]
      right; ext i hi
      simp only [logShiftWord, BitVec.getElem_and, BitVec.getElem_append]
      rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

/-! The spec's reserved case, `sf = 0` with `imm6<5>` set, does not arise: at 32 bits the amount is
below 32. -/

theorem sf32 : (⟨1, sfBit .W32⟩ : Bits).eq (Bits.lit 1 0) = true := rfl
theorem sf64 : (⟨1, sfBit .W64⟩ : Bits).eq (Bits.lit 1 0) = false := rfl
theorem eq01 : (⟨1, 0#1⟩ : Bits).eq (Bits.lit 1 1) = false := rfl

theorem slice5 (imm6 : BitVec 6) (ha : imm6.toNat < RegWidth.W32.bits) :
    (Bits.slice (⟨6, imm6⟩ : Bits) 5 1 : M Bits) = pure ⟨1, 0#1⟩ := by
  have h5 : (imm6 >>> 5).setWidth 1 = 0#1 := by
    apply BitVec.eq_of_toNat_eq
    simp only [RegWidth.bits, MemWidth.bits] at ha
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  simp [Bits.slice, h5]

/-- `imm6<5>` is clear where the spec checks it (`sf = 0`). -/
theorem slice5' {w : RegWidth} (imm6 : BitVec 6) (ha : imm6.toNat < w.bits)
    (hc : (⟨1, sfBit w⟩ : Bits).eq (Bits.lit 1 0) = true) :
    (Bits.slice (⟨6, imm6⟩ : Bits) 5 1 : M Bits) = pure ⟨1, 0#1⟩ := by
  cases w
  · exact slice5 imm6 ha
  · exact absurd hc (by rw [sf64]; decide)

/-! ## `AND`, `BIC`, `ORR`, `ORN`, `EOR`, `EON` -/

/-- The six classes without flags, with the operation each computes. -/
def LsOp {k : Nat} (cls : Cls) (opc : BitVec 2) (nb : BitVec 1) (f : BitVec k → BitVec k → BitVec k) : Prop :=
  cls = .instr_and_log_shift ∧ opc = 0 ∧ nb = 0 ∧ f = (fun x y => x &&& y) ∨
  cls = .instr_bic_log_shift ∧ opc = 0 ∧ nb = 1 ∧ f = (fun x y => x &&& ~~~y) ∨
  cls = .instr_orr_log_shift ∧ opc = 1 ∧ nb = 0 ∧ f = (fun x y => x ||| y) ∨
  cls = .instr_orn_log_shift ∧ opc = 1 ∧ nb = 1 ∧ f = (fun x y => x ||| ~~~y) ∨
  cls = .instr_eor_log_shift ∧ opc = 2 ∧ nb = 0 ∧ f = (fun x y => x ^^^ y) ∨
  cls = .instr_eon ∧ opc = 2 ∧ nb = 1 ∧ f = (fun x y => x ^^^ ~~~y)

theorem LsOp.cls {k : Nat} {cls : Cls} {opc : BitVec 2} {nb : BitVec 1} {f : BitVec k → BitVec k → BitVec k}
    (h : LsOp cls opc nb f) : LsCls cls opc nb := by
  rcases h with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩ |
    ⟨h1, h2, h3, -⟩
  · exact .inl ⟨h1, h2, h3⟩
  · exact .inr (.inl ⟨h1, h2, h3⟩)
  · exact .inr (.inr (.inl ⟨h1, h2, h3⟩))
  · exact .inr (.inr (.inr (.inl ⟨h1, h2, h3⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨h1, h2, h3⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨h1, h2, h3⟩)))))

theorem ls_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (d n m : RegOrZr w) (st : Kraken.AArch64.ShiftType) (imm6 : BitVec 6) (ha : imm6.toNat < w.bits)
    (cls : Cls) (opc : BitVec 2) (nb : BitVec 1) (f : BitVec w.bits → BitVec w.bits → BitVec w.bits)
    (hc : LsOp cls opc nb f) :
    (cls.run ⟨32, logShiftWord (sfBit w) opc st.field nb (zrField m) imm6 (zrField n) (zrField d)⟩).run σ =
      .ok ((), CondSel.wrPost σ (zrField d).toNat
        ((f (s.regs.getRegOrZr n) (kshift st (s.regs.getRegOrZr m) imm6.toNat)).setWidth 64)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ :=
    fld (sfBit w) opc st.field nb (zrField m) imm6 (zrField n) (zrField d)
  have hds : ((32 : Int) * 2 ^ (sfBit w).toNat) = (w.bits : Int) := by cases w <;> decide
  have hs : (shl 32 ({ w := 1, v := sfBit w } : Bits).UInt : M Int) = pure (w.bits : Int) := by
    simp [shl, Bits.UInt, hds]
  have hud : ({ w := 5, v := zrField d } : Bits).UInt = ((zrField d).toNat : Int) := rfl
  have hun : ({ w := 5, v := zrField n } : Bits).UInt = ((zrField n).toNat : Int) := rfl
  have hum : ({ w := 5, v := zrField m } : Bits).UInt = ((zrField m).toNat : Int) := rfl
  have hui : ({ w := 6, v := imm6 } : Bits).UInt = ((imm6.toNat : Nat) : Int) := rfl
  have hsr := shiftReg_run σ s pc hrel m st imm6.toNat ha
  have hdec := decodeShift_run σ st
  rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · simp only [Cls.run, instr_and_log_shift, instr_bic_log_shift, instr_orr_log_shift, instr_orn_log_shift,
      instr_eor_log_shift, instr_eon]
    simp only [Int.reduceSub, Int.reduceAdd]
    simp (disch := decide) only [slice_word]
    simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, f8]
    simp (config := { contextual := true }) only [slice5' imm6 ha, pure_bind, eq01, Bool.false_eq_true,
      ite_false, ite_self]
    simp only [hs, hud, hun, hum, hui]
    simp only [bind_run, pure_run, Outcome.ok_bind', hdec, hsr, X_w_run σ s pc hrel]
    simp only [Bits.and, Bits.or, Bits.xor, Bits.not, Bits.like, BitVec.setWidth_eq]
    exact CondSel.Xw_zr_run σ d _

theorem ls_arm (s : MachineData) (pc : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (d n m : RegOrZr w) (st : Kraken.AArch64.ShiftType) (imm6 : BitVec 6) (ha : imm6.toNat < w.bits)
    (cls : Cls) (opc : BitVec 2) (nb : BitVec 1) (f : BitVec w.bits → BitVec w.bits → BitVec w.bits)
    (hc : LsOp cls opc nb f) :
    Arm.run ⟨cls, logShiftWord (sfBit w) opc st.field nb (zrField m) imm6 (zrField n) (zrField d)⟩ σ =
      .ok ((), CondSel.csPost σ (zrField d).toNat
        ((f (s.regs.getRegOrZr n) (kshift st (s.regs.getRegOrZr m) imm6.toNat)).setWidth 64)) := by
  rw [arm_run_of _ σ _ (matches_ls _ _ _ _ _ _ _ _ cls hc.cls)
    (ls_cls _ s pc (rel_kb s pc σ hrel) d n m st imm6 ha cls opc nb f hc)]
  rw [ite_eq_right_of_eq_false _ _ (by rw [CondSel.wrPost_kb]; exact eq_false Bool.false_ne_true)]
  rfl

/-- The encoder's word: the amount fits, and its field is Kraken's amount. -/
theorem encode_ls {w : RegWidth} {cls : Cls} {opc : BitVec 2} {nb : BitVec 1} {d n : RegOrZr w}
    {src2 : ShiftRegExpr w} {e : Enc} (he : e ∈ logShiftEnc cls opc nb d n src2) :
    (BitVec.ofInt 6 src2.amount.toInt).toNat < w.bits ∧
      (BitVec.ofInt 6 src2.amount.toInt).toNat = src2.amount.toInt.toNat ∧
      e = ⟨cls, logShiftWord (sfBit w) opc src2.shift.field nb (zrField src2.reg) (BitVec.ofInt 6 src2.amount.toInt)
        (zrField n) (zrField d)⟩ := by
  unfold logShiftEnc at he
  split at he
  · rename_i hf
    simp only [shiftFits, decide_eq_true_eq] at hf
    have hw : w.bits ≤ 64 := by cases w <;> decide
    have hk : (BitVec.ofInt 6 src2.amount.toInt).toNat = src2.amount.toInt.toNat := by
      simp only [BitVec.toNat_ofInt]
      rw [Int.emod_eq_of_lt (by omega) (by simp; omega)]
    exact ⟨by omega, hk, List.mem_singleton.mp he⟩
  · simp at he

/-- Soundness and completeness of `AND`, `BIC`, `ORR`, `ORN`, `EOR`, `EON` (shifted register), from
Kraken's outcome: it writes `f` of the first operand and the shifted second to `dst`. -/
theorem ls_matches_of [Kraken.Labels] {w : RegWidth} (d n : RegOrZr w) (src2 : ShiftRegExpr w) (cls : Cls)
    (opc : BitVec 2) (nb : BitVec 1) (f : BitVec w.bits → BitVec w.bits → BitVec w.bits) (hc : LsOp cls opc nb f)
    (o : Operation w) (p : Std.Rco Int64)
    (hk : ∀ s (post : MachineState → Prop), (KrakenASL.Kraken.run ⟨w, o⟩ s p).All post ↔
      post ⟨{ s with regs := (s.regs.setRegOrZr d (f (s.regs.getRegOrZr n) (src2.interp s.regs p))) }, p.upper⟩)
    (e : Enc) (he : e ∈ logShiftEnc cls opc nb d n src2) :
    SoundForAnyPC ⟨w, o⟩ e p ∧ CompleteForAnyPC ⟨w, o⟩ e p := by
  obtain ⟨ha, h6, rfl⟩ := encode_ls he
  have hv : ∀ s : MachineData, src2.interp s.regs p =
      kshift src2.shift (s.regs.getRegOrZr src2.reg) (BitVec.ofInt 6 src2.amount.toInt).toNat := by
    intro s; rw [interp_kshift, h6]
  refine ⟨fun s σ post hs hkr => ?_, fun s σ post hs harm => ?_⟩
  · rw [hk, hv] at hkr
    rw [ls_arm s _ σ hs.rel d n src2.reg src2.shift _ ha cls opc nb f hc]
    exact ⟨hs.inv.of_fixed (CondSel.csPost_fixed ..), CondSel.csPost_fixed ..,
      CondSel.csPost_frame .., _,
      CondSel.rel_post s _ _ σ hs.rel d _ (lr_eq p hs.len).symm, hkr⟩
  · rw [ls_arm s _ σ hs.rel d n src2.reg src2.shift _ ha cls opc nb f hc] at harm
    rw [hk, hv]
    exact harm _ (CondSel.rel_post s _ _ σ hs.rel d _ (lr_eq p hs.len).symm)

/-! ## `ANDS`, `BICS` -/

/-- The two classes with flags, with the operation each computes. -/
def LsfOp {k : Nat} (cls : Cls) (opc : BitVec 2) (nb : BitVec 1) (f : BitVec k → BitVec k → BitVec k) : Prop :=
  cls = .instr_ands_log_shift ∧ opc = 3 ∧ nb = 0 ∧ f = (fun x y => x &&& y) ∨
  cls = .instr_bics ∧ opc = 3 ∧ nb = 1 ∧ f = (fun x y => x &&& ~~~y)

theorem LsfOp.cls {k : Nat} {cls : Cls} {opc : BitVec 2} {nb : BitVec 1} {f : BitVec k → BitVec k → BitVec k}
    (h : LsfOp cls opc nb f) : LsCls cls opc nb := by
  rcases h with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h1, h2, h3⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨h1, h2, h3⟩))))))

theorem lsf_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (d n m : RegOrZr w) (st : Kraken.AArch64.ShiftType) (imm6 : BitVec 6) (ha : imm6.toNat < w.bits)
    (cls : Cls) (opc : BitVec 2) (nb : BitVec 1) (f : BitVec w.bits → BitVec w.bits → BitVec w.bits)
    (hc : LsfOp cls opc nb f) :
    (cls.run ⟨32, logShiftWord (sfBit w) opc st.field nb (zrField m) imm6 (zrField n) (zrField d)⟩).run σ =
      .ok ((), Logic.andsPost σ (zrField d).toNat
        ((f (s.regs.getRegOrZr n) (kshift st (s.regs.getRegOrZr m) imm6.toNat)).setWidth 64)
        (f (s.regs.getRegOrZr n) (kshift st (s.regs.getRegOrZr m) imm6.toNat)).msb
        ((f (s.regs.getRegOrZr n) (kshift st (s.regs.getRegOrZr m) imm6.toNat)) == 0)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ :=
    fld (sfBit w) opc st.field nb (zrField m) imm6 (zrField n) (zrField d)
  have hds : ((32 : Int) * 2 ^ (sfBit w).toNat) = (w.bits : Int) ∧ (w.bits = 32 ∨ w.bits = 64) := by
    cases w <;> decide
  have hs : (shl 32 ({ w := 1, v := sfBit w } : Bits).UInt : M Int) = pure (w.bits : Int) := by
    simp [shl, Bits.UInt, hds.1]
  have hud : ({ w := 5, v := zrField d } : Bits).UInt = ((zrField d).toNat : Int) := rfl
  have hun : ({ w := 5, v := zrField n } : Bits).UInt = ((zrField n).toNat : Int) := rfl
  have hum : ({ w := 5, v := zrField m } : Bits).UInt = ((zrField m).toNat : Int) := rfl
  have hui : ({ w := 6, v := imm6 } : Bits).UInt = ((imm6.toNat : Nat) : Int) := rfl
  have hsr := shiftReg_run σ s pc hrel m st imm6.toNat ha
  have hdec := decodeShift_run σ st
  have hw0 : 0 < w.bits := by cases w <;> decide
  have hdl := (zrField d).isLt
  generalize hg : f (s.regs.getRegOrZr n) (kshift st (s.regs.getRegOrZr m) imm6.toNat) = r
  rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · simp only [Cls.run, instr_ands_log_shift, instr_bics]
    simp only [Int.reduceSub, Int.reduceAdd]
    simp (disch := decide) only [slice_word]
    simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, f8]
    simp (config := { contextual := true }) only [slice5' imm6 ha, pure_bind, eq01, Bool.false_eq_true,
      ite_false, ite_self]
    simp only [hs, hud, hun, hum, hui]
    simp only [bind_run, pure_run, Outcome.ok_bind', hdec, hsr, X_w_run σ s pc hrel]
    simp only [Bits.and, Bits.not, Bits.like, BitVec.setWidth_eq]
    simp only at hg
    rw [hg]
    have hz : ∀ σ', (IsZeroBit (w.bits : Int) ⟨w.bits, r⟩).run σ' =
        .ok (⟨1, if r == 0 then 1#1 else 0#1⟩, σ') := by
      intro σ'
      simp only [IsZeroBit, bind_run, isZero_run, Outcome.ok_bind', pure_run]
      cases r == 0 <;> rfl
    by_cases h31 : (zrField d).toNat = 31
    · rw [show (((zrField d).toNat : Nat) : Int) = 31 by omega, Logic.Xw31_run σ _ (by omega)]
      simp only [Outcome.ok_bind', Logic.slice_msb w.bits hw0 r, pure_run, hz]
      have hf := Logic.flags_run σ (if r.msb then 1#1 else 0#1) (if r == 0 then 1#1 else 0#1)
      simp only [bind_run] at hf
      rw [hf]
      simp only [Logic.andsPost, h31, ite_true, bit]
      generalize r.msb = a; generalize (r == 0) = b
      cases a <;> cases b <;> rfl
    · rw [Xw_run σ (zrField d).toNat (by omega) w.bits (by omega) _ rfl]
      simp only [Outcome.ok_bind', Logic.slice_msb w.bits hw0 r, pure_run, hz]
      have hf := Logic.flags_run
        { σ with «_R» := fun j => if j = (zrField d).toNat then ⟨64, r.setWidth 64⟩ else σ._R j }
        (if r.msb then 1#1 else 0#1) (if r == 0 then 1#1 else 0#1)
      simp only [bind_run] at hf
      rw [hf]
      simp only [Logic.andsPost, h31, ite_false, bit, AddImm.St.setX']
      generalize r.msb = a; generalize (r == 0) = b
      cases a <;> cases b <;> rfl

theorem lsf_arm (s : MachineData) (pc : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (d n m : RegOrZr w) (st : Kraken.AArch64.ShiftType) (imm6 : BitVec 6) (ha : imm6.toNat < w.bits)
    (cls : Cls) (opc : BitVec 2) (nb : BitVec 1) (f : BitVec w.bits → BitVec w.bits → BitVec w.bits)
    (hc : LsfOp cls opc nb f) :
    Arm.run ⟨cls, logShiftWord (sfBit w) opc st.field nb (zrField m) imm6 (zrField n) (zrField d)⟩ σ =
      .ok ((), Logic.andsArm σ (zrField d).toNat
        ((f (s.regs.getRegOrZr n) (kshift st (s.regs.getRegOrZr m) imm6.toNat)).setWidth 64)
        (f (s.regs.getRegOrZr n) (kshift st (s.regs.getRegOrZr m) imm6.toNat)).msb
        ((f (s.regs.getRegOrZr n) (kshift st (s.regs.getRegOrZr m) imm6.toNat)) == 0)) := by
  rw [arm_run_of _ σ _ (matches_ls _ _ _ _ _ _ _ _ cls hc.cls)
    (lsf_cls _ s pc (rel_kb s pc σ hrel) d n m st imm6 ha cls opc nb f hc)]
  by_cases h : (zrField d).toNat = 31 <;>
    simp only [Logic.andsArm, Logic.andsPost, h, ite_true, ite_false, AddImm.St.setX', Bool.false_eq_true] <;> rfl

/-- Soundness and completeness of `ANDS`, `BICS` (shifted register), from Kraken's outcome: it writes
`f` of the first operand and the shifted second to `dst`, and sets `N` and `Z` from it (`C`, `V`
clear). -/
theorem lsf_matches_of [Kraken.Labels] {w : RegWidth} (d n : RegOrZr w) (src2 : ShiftRegExpr w) (cls : Cls)
    (opc : BitVec 2) (nb : BitVec 1) (f : BitVec w.bits → BitVec w.bits → BitVec w.bits) (hc : LsfOp cls opc nb f)
    (o : Operation w) (p : Std.Rco Int64)
    (hk : ∀ s (post : MachineState → Prop), (KrakenASL.Kraken.run ⟨w, o⟩ s p).All post ↔
      post ⟨{ s with
        status := StatusFlags.from_result (f (s.regs.getRegOrZr n) (src2.interp s.regs p)) ⟨false, false⟩,
        regs := (s.regs.setRegOrZr d (f (s.regs.getRegOrZr n) (src2.interp s.regs p))) }, p.upper⟩)
    (e : Enc) (he : e ∈ logShiftEnc cls opc nb d n src2) :
    SoundForAnyPC ⟨w, o⟩ e p ∧ CompleteForAnyPC ⟨w, o⟩ e p := by
  obtain ⟨ha, h6, rfl⟩ := encode_ls he
  have hv : ∀ s : MachineData, src2.interp s.regs p =
      kshift src2.shift (s.regs.getRegOrZr src2.reg) (BitVec.ofInt 6 src2.amount.toInt).toNat := by
    intro s; rw [interp_kshift, h6]
  refine ⟨fun s σ post hs hkr => ?_, fun s σ post hs harm => ?_⟩
  · rw [hk, hv] at hkr
    rw [lsf_arm s _ σ hs.rel d n src2.reg src2.shift _ ha cls opc nb f hc]
    exact ⟨hs.inv.of_fixed (by unfold Logic.andsArm Logic.andsPost; split <;> rfl),
      by unfold Logic.andsArm Logic.andsPost; split <;> rfl,
      by unfold Logic.andsArm Logic.andsPost; split <;> rfl, _, Logic.rel_ands s _ _ σ hs.rel d _ (lr_eq p hs.len).symm, hkr⟩
  · rw [lsf_arm s _ σ hs.rel d n src2.reg src2.shift _ ha cls opc nb f hc] at harm
    rw [hk, hv]
    exact harm _ (Logic.rel_ands s _ _ σ hs.rel d _ (lr_eq p hs.len).symm)

/-! ## The theorems -/

theorem and_s_matches {w} (d n : RegOrZr w) (src2 : ShiftRegExpr w) : MatchesASLAnyPC ⟨w, .AND_s d n src2⟩ :=
  CondSel.matches_of _ fun p e he =>
    ls_matches_of d n src2 .instr_and_log_shift 0 0 (fun x y => x &&& y)
      (.inl ⟨rfl, rfl, rfl, rfl⟩) _ p (fun _ _ => Iff.rfl) e he

theorem bic_s_matches {w} (d n : RegOrZr w) (src2 : ShiftRegExpr w) : MatchesASLAnyPC ⟨w, .BIC_s d n src2⟩ :=
  CondSel.matches_of _ fun p e he =>
    ls_matches_of d n src2 .instr_bic_log_shift 0 1 (fun x y => x &&& ~~~y)
      (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩)) _ p (fun _ _ => Iff.rfl) e he

theorem orr_s_matches {w} (d n : RegOrZr w) (src2 : ShiftRegExpr w) : MatchesASLAnyPC ⟨w, .ORR_s d n src2⟩ :=
  CondSel.matches_of _ fun p e he =>
    ls_matches_of d n src2 .instr_orr_log_shift 1 0 (fun x y => x ||| y)
      (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩))) _ p (fun _ _ => Iff.rfl) e he

theorem orn_s_matches {w} (d n : RegOrZr w) (src2 : ShiftRegExpr w) : MatchesASLAnyPC ⟨w, .ORN_s d n src2⟩ :=
  CondSel.matches_of _ fun p e he =>
    ls_matches_of d n src2 .instr_orn_log_shift 1 1 (fun x y => x ||| ~~~y)
      (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩)))) _ p (fun _ _ => Iff.rfl) e he

theorem eor_s_matches {w} (d n : RegOrZr w) (src2 : ShiftRegExpr w) : MatchesASLAnyPC ⟨w, .EOR_s d n src2⟩ :=
  CondSel.matches_of _ fun p e he =>
    ls_matches_of d n src2 .instr_eor_log_shift 2 0 (fun x y => x ^^^ y)
      (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩))))) _ p (fun _ _ => Iff.rfl) e he

theorem eon_s_matches {w} (d n : RegOrZr w) (src2 : ShiftRegExpr w) : MatchesASLAnyPC ⟨w, .EON_s d n src2⟩ :=
  CondSel.matches_of _ fun p e he =>
    ls_matches_of d n src2 .instr_eon 2 1 (fun x y => x ^^^ ~~~y)
      (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl, rfl, rfl⟩))))) _ p (fun _ _ => Iff.rfl) e he

theorem ands_s_matches {w} (d n : RegOrZr w) (src2 : ShiftRegExpr w) : MatchesASLAnyPC ⟨w, .ANDS_s d n src2⟩ :=
  CondSel.matches_of _ fun p e he =>
    lsf_matches_of d n src2 .instr_ands_log_shift 3 0 (fun x y => x &&& y)
      (.inl ⟨rfl, rfl, rfl, rfl⟩) _ p
      (fun _ _ => by simp [KrakenASL.Kraken.run, Instr.interp, Operation.interp, MachineData.setRegOrZr,
        Kraken.Effects.All]) e he

theorem bics_s_matches {w} (d n : RegOrZr w) (src2 : ShiftRegExpr w) : MatchesASLAnyPC ⟨w, .BICS_s d n src2⟩ :=
  CondSel.matches_of _ fun p e he =>
    lsf_matches_of d n src2 .instr_bics 3 1 (fun x y => x &&& ~~~y)
      (.inr ⟨rfl, rfl, rfl, rfl⟩) _ p
      (fun _ _ => by simp [KrakenASL.Kraken.run, Instr.interp, Operation.interp, MachineData.setRegOrZr,
        Kraken.Effects.All]) e he

end KrakenASL.Proofs.LogShift
