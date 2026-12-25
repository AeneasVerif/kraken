module

public import KrakenASL.Proofs.AddSubImm

/-! # ADD, ADDS, SUB, SUBS (extended register): the spec's step in closed form, and Kraken's agreement

`CMN` and `CMP` (extended register) are `ADDS` and `SUBS` with `XZR` as the destination, so they are
covered here. The second operand is the spec's `ExtendReg`, which agrees with Kraken's
`BitVec.apply_extend` cut to the operation's width (`extendReg_run`). The rest follows
`Proofs/AddSubImm.lean`. -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs.AddSubExt
open KrakenASL KrakenASL.Spec KrakenASL.Asl KrakenASL.Proofs KrakenASL.Proofs.AddSubImm

/-! ## The spec's `ExtendReg` -/

theorem LSL_gen (s : St) (N k : Nat) (hk : k < N) (x : BitVec N) :
    (LSL N ⟨N, x⟩ k).run s = .ok (⟨N, x <<< k⟩, s) := by
  have h1 : ((k : Int) < N) := by omega
  simp [LSL, Asl.assert, h1, Asl.checkInt, «Zeros-1», Asl.Int.slice, Bits.slice, Bits.concat,
    show (k : Int) ≤ N - 1 by omega, show (0 : Int) ≤ -k + N by omega, show -(k : Int) + N ≤ N by omega]
  have ea : (-1 * (k : Int) + N).toNat = N - k := by omega
  generalize (-1 * (k : Int) + N).toNat = a at *
  subst ea
  refine ⟨by omega, ?_⟩
  generalize hj : N - k = j
  obtain rfl : N = j + k := by omega
  apply heq_of_eq
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
  split <;> simp_all
  simp [show ¬ i < k by omega, BitVec.getLsbD_eq_getElem (show i - k < j + k by omega)]

theorem ofInt_mul_pow (N k : Nat) (I : Int) : BitVec.ofInt N (I * 2 ^ k) = BitVec.ofInt N I <<< k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofInt, Nat.shiftLeft_eq]
  have hp : (2 : Int) ^ N ≠ 0 := by
    have := Nat.two_pow_pos N; exact_mod_cast Nat.pos_iff_ne_zero.mp this
  apply Int.ofNat_inj.mp
  push_cast
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp), Int.toNat_of_nonneg (Int.emod_nonneg _ hp)]
  rw [Int.mul_emod (I % _), Int.emod_emod, ← Int.mul_emod]

theorem SE_gen (s : St) (N M : Nat) (hM : 0 < M) (hMN : M ≤ N) (x : BitVec M) :
    («SignExtend-1» N M ⟨M, x⟩).run s = .ok (⟨N, x.signExtend N⟩, s) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + M := ⟨N - M, by omega⟩
  have hk1 : (1 : Int) ≤ M := by omega
  have e2 : (M : Int) ≤ k + M := by omega
  simp [«SignExtend-1», «Replicate-1», «Ones-1», «Zeros-1», Asl.assert, hk1, Asl.Int.slice,
    Bits.concat, Bits.eq, Bits.lit, Bits.not]
  have ea : ((k : Int) + M - M).toNat = k := by omega
  generalize ((k : Int) + M - M).toNat = a at *
  subst ea
  cases hm : x.msb <;> simp [Functor.map, e2, msb_shift x hM, hm] <;> ext i hi <;>
    simp only [BitVec.getElem_append, BitVec.getElem_signExtend] <;> split <;>
    simp_all [BitVec.msb_eq_getLsbD_last]

theorem ZE_gen (s : St) (N M : Nat) (hMN : M ≤ N) (x : BitVec M) :
    («ZeroExtend-1» N M ⟨M, x⟩).run s = .ok (⟨N, x.setWidth N⟩, s) := by
  rw [ZE_run' s N M _ rfl (by omega) (by omega)]
  simp

/-- The spec's name for an extension. -/
def extSpec : Kraken.AArch64.ExtendType → Spec.ExtendType
  | .UXTB => .ExtendType_UXTB | .UXTH => .ExtendType_UXTH | .UXTW => .ExtendType_UXTW
  | .UXTX => .ExtendType_UXTX | .SXTB => .ExtendType_SXTB | .SXTH => .ExtendType_SXTH
  | .SXTW => .ExtendType_SXTW | .SXTX => .ExtendType_SXTX

/-- An extension's left shift. -/
def amt : ExtendAmount → Nat
  | .E0 => 0 | .E1 => 1 | .E2 => 2 | .E3 => 3 | .E4 => 4

/-- Kraken's extended operand, before the shift and the cut to the operation's width. -/
def extInt (t : Kraken.AArch64.ExtendType) (v : BitVec 64) : Int :=
  match t with
  | .UXTB => (v.setWidth 8).toNat | .SXTB => (v.setWidth 8).toInt
  | .UXTH => (v.setWidth 16).toNat | .SXTH => (v.setWidth 16).toInt
  | .UXTW => (v.setWidth 32).toNat | .SXTW => (v.setWidth 32).toInt
  | .UXTX => v.toNat | .SXTX => v.toInt

theorem apply_extend_eq (v : BitVec 64) (t : Kraken.AArch64.ExtendType) (a : ExtendAmount) :
    v.apply_extend ⟨t, a⟩ = extInt t v * 2 ^ amt a := by
  have h : ∀ n, v.extractLsb' 0 n = v.setWidth n := by intro n; ext i hi; simp
  cases t <;> cases a <;> simp [BitVec.apply_extend, extInt, amt, Int.shiftLeft_eq, BitVec.take, h,
    BitVec.unsigned, BitVec.signed]

theorem ofInt_toNat {n m : Nat} (x : BitVec n) : BitVec.ofInt m (x.toNat : Int) = x.setWidth m := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]

theorem ofInt_toInt {n m : Nat} (x : BitVec n) : BitVec.ofInt m x.toInt = x.signExtend m := rfl

theorem LSL32 (s : St) (k : Nat) (hk : k < 32) (x : BitVec 32) :
    (LSL 32 ⟨32, x⟩ (k : Int)).run s = .ok (⟨32, x <<< k⟩, s) := LSL_gen s 32 k hk x
theorem LSL64 (s : St) (k : Nat) (hk : k < 64) (x : BitVec 64) :
    (LSL 64 ⟨64, x⟩ (k : Int)).run s = .ok (⟨64, x <<< k⟩, s) := LSL_gen s 64 k hk x
theorem SE32_8 (s : St) (x : BitVec 8) : («SignExtend-1» 32 8 ⟨8, x⟩).run s = .ok (⟨32, x.signExtend 32⟩, s) :=
  SE_gen s 32 8 (by decide) (by decide) x
theorem SE32_16 (s : St) (x : BitVec 16) : («SignExtend-1» 32 16 ⟨16, x⟩).run s = .ok (⟨32, x.signExtend 32⟩, s) :=
  SE_gen s 32 16 (by decide) (by decide) x
theorem SE32_32 (s : St) (x : BitVec 32) : («SignExtend-1» 32 32 ⟨32, x⟩).run s = .ok (⟨32, x.signExtend 32⟩, s) :=
  SE_gen s 32 32 (by decide) (by decide) x
theorem SE64_8 (s : St) (x : BitVec 8) : («SignExtend-1» 64 8 ⟨8, x⟩).run s = .ok (⟨64, x.signExtend 64⟩, s) :=
  SE_gen s 64 8 (by decide) (by decide) x
theorem SE64_16 (s : St) (x : BitVec 16) : («SignExtend-1» 64 16 ⟨16, x⟩).run s = .ok (⟨64, x.signExtend 64⟩, s) :=
  SE_gen s 64 16 (by decide) (by decide) x
theorem SE64_32 (s : St) (x : BitVec 32) : («SignExtend-1» 64 32 ⟨32, x⟩).run s = .ok (⟨64, x.signExtend 64⟩, s) :=
  SE_gen s 64 32 (by decide) (by decide) x
theorem SE64_64 (s : St) (x : BitVec 64) : («SignExtend-1» 64 64 ⟨64, x⟩).run s = .ok (⟨64, x.signExtend 64⟩, s) :=
  SE_gen s 64 64 (by decide) (by decide) x
theorem ZE32_8 (s : St) (x : BitVec 8) : («ZeroExtend-1» 32 8 ⟨8, x⟩).run s = .ok (⟨32, x.setWidth 32⟩, s) :=
  ZE_gen s 32 8 (by decide) x
theorem ZE32_16 (s : St) (x : BitVec 16) : («ZeroExtend-1» 32 16 ⟨16, x⟩).run s = .ok (⟨32, x.setWidth 32⟩, s) :=
  ZE_gen s 32 16 (by decide) x
theorem ZE32_32 (s : St) (x : BitVec 32) : («ZeroExtend-1» 32 32 ⟨32, x⟩).run s = .ok (⟨32, x.setWidth 32⟩, s) :=
  ZE_gen s 32 32 (by decide) x
theorem ZE64_8 (s : St) (x : BitVec 8) : («ZeroExtend-1» 64 8 ⟨8, x⟩).run s = .ok (⟨64, x.setWidth 64⟩, s) :=
  ZE_gen s 64 8 (by decide) x
theorem ZE64_16 (s : St) (x : BitVec 16) : («ZeroExtend-1» 64 16 ⟨16, x⟩).run s = .ok (⟨64, x.setWidth 64⟩, s) :=
  ZE_gen s 64 16 (by decide) x
theorem ZE64_32 (s : St) (x : BitVec 32) : («ZeroExtend-1» 64 32 ⟨32, x⟩).run s = .ok (⟨64, x.setWidth 64⟩, s) :=
  ZE_gen s 64 32 (by decide) x
theorem ZE64_64 (s : St) (x : BitVec 64) : («ZeroExtend-1» 64 64 ⟨64, x⟩).run s = .ok (⟨64, x.setWidth 64⟩, s) :=
  ZE_gen s 64 64 (by decide) x

theorem extendReg_run (σ : St) (w : RegWidth) (m : Int) (v : BitVec 64)
    (hX : (X (w.bits : Int) m).run σ = .ok (⟨w.bits, v.setWidth w.bits⟩, σ))
    (t : Kraken.AArch64.ExtendType) (a : ExtendAmount) :
    (ExtendReg (w.bits : Int) m (extSpec t) (amt a : Int)).run σ =
      .ok (⟨w.bits, BitVec.ofInt w.bits (v.apply_extend ⟨t, a⟩)⟩, σ) := by
  have hk32 : amt a < 32 := by cases a <;> decide
  have hk64 : amt a < 64 := by cases a <;> decide
  unfold ExtendReg
  simp only [bind_run, hX, Outcome.ok_bind']
  rw [apply_extend_eq, ofInt_mul_pow]
  cases w <;> cases t <;>
    simp (config := {decide := true}) only [«Min-1», Asl.checkInt, «Extend-1», bind_run, pure_run,
      Outcome.ok_bind', ite_true, ite_false, RegWidth.bits, MemWidth.bits, Bits.slice,
      Int.reduceToNat, show ((32 : Nat) : Int) = 32 from rfl, show ((64 : Nat) : Int) = 64 from rfl, ZE32_8, ZE32_16, ZE32_32, ZE64_8, ZE64_16, ZE64_32, ZE64_64, SE32_8,
      SE32_16, SE32_32, SE64_8, SE64_16, SE64_32, SE64_64, LSL32 _ _ hk32, LSL64 _ _ hk64, Outcome.ok.injEq,
      Prod.mk.injEq, and_true, Bits.mk.injEq, heq_eq_eq, true_and, BitVec.ushiftRight_zero]
  all_goals
    congr 1 <;> simp only [extInt, ofInt_toNat, ofInt_toInt]
  all_goals
    ext i hi
    simp only [BitVec.getElem_signExtend, BitVec.getElem_setWidth, BitVec.getLsbD_setWidth]
  all_goals
    have h64 : i < 64 := by omega
    simp [hi, h64, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_eq_getElem]

/-! ## The second operand -/

/-- Kraken's extended-register operand at width `w` (`ExtOrImmReg.interp` of `.ext er`, `kext`). -/
def extOf (w : RegWidth) (er : ExtRegExpr) (regs : Reg64s) : BitVec w.bits :=
  BitVec.ofInt w.bits ((regs.getRegOrZr64 er.reg.reg.base).apply_extend er.ext)

theorem kext [Kraken.Labels] (w : RegWidth) (er : ExtRegExpr) (regs : Reg64s) (p : Std.Rco Int64) :
    ExtOrImmReg.interp (w := w) (.ext er) regs p = extOf w er regs := rfl

theorem xval_cut (σ : St) (n N : Nat) (hn : n < 32) (hN : N ≤ 64) (hr : n < 31 → (σ._R n).w = 64) :
    xval σ n N = (xval σ n 64).setWidth N := by
  unfold xval
  split
  · simp
  · rename_i h31
    have := hr (by omega)
    ext i hi
    simp only [BitVec.getElem_setWidth, BitVec.getLsbD_setWidth]
    simp [show i < 64 by omega]

theorem X_ext_run {v : RegWidth} (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) (w : RegWidth)
    (r : RegOrZr v) :
    (X (w.bits : Int) ((zrField r).toNat : Int)).run σ =
      .ok (⟨w.bits, (s.regs.getRegOrZr64 r.base).setWidth w.bits⟩, σ) := by
  have hz := Branch.zr_R _ (Branch.rel_R s pc σ hrel) r
  rw [X_zr_run σ (zrField r) w.bits (by cases w <;> decide) hz]
  simp only [Int.toNat_natCast]
  rw [xval_cut σ _ _ (zrField r).isLt (by cases w <;> decide) hz, Branch.xval_zr s pc σ hrel r]

theorem op2_run (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) (w : RegWidth)
    (er : ExtRegExpr) :
    (ExtendReg (w.bits : Int) ((zrField er.reg.reg).toNat : Int) (extSpec er.ext.type) (amt er.ext.amount : Int)).run σ =
      .ok (⟨w.bits, extOf w er s.regs⟩, σ) :=
  extendReg_run σ w _ _ (X_ext_run σ s pc hrel w er.reg.reg) _ _

/-! ## The word's fields -/

theorem fldE (sf op s : BitVec 1) (rm : BitVec 5) (option imm3 : BitVec 3) (rn rd : BitVec 5) :
    ((addSubExtWord sf op s rm option imm3 rn rd : BitVec 32) >>> 31).setWidth 1 = sf ∧
    ((addSubExtWord sf op s rm option imm3 rn rd : BitVec 32) >>> 30).setWidth 1 = op ∧
    ((addSubExtWord sf op s rm option imm3 rn rd : BitVec 32) >>> 29).setWidth 1 = s ∧
    ((addSubExtWord sf op s rm option imm3 rn rd : BitVec 32) >>> 22).setWidth 2 = 0 ∧
    ((addSubExtWord sf op s rm option imm3 rn rd : BitVec 32) >>> 16).setWidth 5 = rm ∧
    ((addSubExtWord sf op s rm option imm3 rn rd : BitVec 32) >>> 13).setWidth 3 = option ∧
    ((addSubExtWord sf op s rm option imm3 rn rd : BitVec 32) >>> 10).setWidth 3 = imm3 ∧
    ((addSubExtWord sf op s rm option imm3 rn rd : BitVec 32) >>> 5).setWidth 5 = rn ∧
    ((addSubExtWord sf op s rm option imm3 rn rd : BitVec 32) >>> 0).setWidth 5 = rd := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [addSubExtWord, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append] <;>
    rcases i with _|_|_|_|_|i <;> first | omega | simp

theorem decodeExt (t : Kraken.AArch64.ExtendType) : (DecodeRegExtend ⟨3, t.option⟩ : M _) = pure (extSpec t) := by
  cases t <;> rfl

theorem imm3_ok (a : ExtendAmount) :
    (Bits.eq ⟨3, a.imm3⟩ (Bits.lit 3 5) || Bits.eq ⟨3, a.imm3⟩ (Bits.lit 3 6) ||
      Bits.eq ⟨3, a.imm3⟩ (Bits.lit 3 7)) = false := by
  cases a <;> rfl

theorem imm3_uint (a : ExtendAmount) : (⟨3, a.imm3⟩ : Bits).UInt = (amt a : Int) := by
  cases a <;> rfl

theorem checkInt_amt (a : ExtendAmount) :
    (Asl.checkInt (amt a : Int) ((0 : Int) ≤ amt a && (amt a : Int) ≤ 4) : M Int) = pure (amt a : Int) := by
  cases a <;> rfl

/-! ## `ADD` -/

theorem add_cls (σ : St) (h : Inv σ) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (dst src1 : RegOrSp w) (er : ExtRegExpr) :
    (instr_add_addsub_ext ⟨32, addSubExtWord (sfBit w) 0 0 (zrField er.reg.reg) er.ext.type.option
      er.ext.amount.imm3 (regField src1) (regField dst)⟩).run σ =
      .ok ((), spxPost σ (regField dst).toNat ((s.regs.getRegOrSp src1 + extOf w er s.regs).setWidth 64)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := fldE (sfBit w) 0 0 (zrField er.reg.reg) er.ext.type.option
    er.ext.amount.imm3 (regField src1) (regField dst)
  have hop := op1_run σ h s pc hrel src1
  have hop2 := op2_run σ s pc hrel w er
  have hpos : 0 < w.bits := by cases w <;> decide
  have hspx := spx_run σ h dst (s.regs.getRegOrSp src1 + extOf w er s.regs)
  unfold instr_add_addsub_ext
  simp only [bind_run]
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, f8, f9, pure_run, Outcome.ok_bind', imm3_ok,
    Bool.false_eq_true, ite_false]
  have hu : ({ w := 5, v := regField src1 } : Bits).UInt = ((regField src1).toNat : Int) := rfl
  have hd : ({ w := 5, v := regField dst } : Bits).UInt = ((regField dst).toNat : Int) := rfl
  have hm : ({ w := 5, v := zrField er.reg.reg } : Bits).UInt = ((zrField er.reg.reg).toNat : Int) := rfl
  rw [hu, hd, hm, shl_sf, imm3_uint, checkInt_amt, decodeExt]
  obtain ⟨r, wr⟩ := src1
  cases r with
  | reg x =>
    have hx := XReg.num_lt x
    have hf : (regField (RegOrSp.low (.reg x) w)).toNat = x.num := regField_eq_num _ x rfl
    have hne : ((x.num : Int) == 31) = false := by simp; omega
    have hne' : ¬ ((x.num : Int) = 31) := by omega
    rw [hf] at hop ⊢
    simp only [hne', ite_false] at hop
    simp only [hne, Bool.false_eq_true, ite_false, hop, bind_run, pure_run, Outcome.ok_bind', hop2, zero_slice,
      AWC_add _ _ hpos]
    exact hspx
  | SP =>
    have hf : (regField (RegOrSp.low .SP w)).toNat = 31 := rfl
    rw [hf] at hop ⊢
    rw [ite_eq_left_of_eq_true _ _ (by simp)] at hop
    simp only [show ((31 : Nat) : Int) = 31 from rfl, beq_self_eq_true, ite_true, hop, bind_run, pure_run,
      Outcome.ok_bind', hop2, zero_slice, AWC_add _ _ hpos]
    exact hspx

/-! ## `SUB` -/

theorem sub_cls (σ : St) (h : Inv σ) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (dst src1 : RegOrSp w) (er : ExtRegExpr) :
    (instr_sub_addsub_ext ⟨32, addSubExtWord (sfBit w) 1 0 (zrField er.reg.reg) er.ext.type.option
      er.ext.amount.imm3 (regField src1) (regField dst)⟩).run σ =
      .ok ((), spxPost σ (regField dst).toNat ((s.regs.getRegOrSp src1 - extOf w er s.regs).setWidth 64)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := fldE (sfBit w) 1 0 (zrField er.reg.reg) er.ext.type.option
    er.ext.amount.imm3 (regField src1) (regField dst)
  have hop := op1_run σ h s pc hrel src1
  have hop2 := op2_run σ s pc hrel w er
  have hpos : 0 < w.bits := by cases w <;> decide
  have hspx := spx_run σ h dst (s.regs.getRegOrSp src1 - extOf w er s.regs)
  unfold instr_sub_addsub_ext
  simp only [bind_run]
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, f8, f9, pure_run, Outcome.ok_bind', imm3_ok,
    Bool.false_eq_true, ite_false]
  have hu : ({ w := 5, v := regField src1 } : Bits).UInt = ((regField src1).toNat : Int) := rfl
  have hd : ({ w := 5, v := regField dst } : Bits).UInt = ((regField dst).toNat : Int) := rfl
  have hm : ({ w := 5, v := zrField er.reg.reg } : Bits).UInt = ((zrField er.reg.reg).toNat : Int) := rfl
  rw [hu, hd, hm, shl_sf, imm3_uint, checkInt_amt, decodeExt]
  obtain ⟨r, wr⟩ := src1
  cases r with
  | reg x =>
    have hx := XReg.num_lt x
    have hf : (regField (RegOrSp.low (.reg x) w)).toNat = x.num := regField_eq_num _ x rfl
    have hne : ((x.num : Int) == 31) = false := by simp; omega
    have hne' : ¬ ((x.num : Int) = 31) := by omega
    rw [hf] at hop ⊢
    simp only [hne', ite_false] at hop
    simp only [hne, Bool.false_eq_true, ite_false, hop, bind_run, pure_run, Outcome.ok_bind', hop2, zero_slice,
      not_mk, AWC_sub _ _ hpos]
    exact hspx
  | SP =>
    have hf : (regField (RegOrSp.low .SP w)).toNat = 31 := rfl
    rw [hf] at hop ⊢
    rw [ite_eq_left_of_eq_true _ _ (by simp)] at hop
    simp only [show ((31 : Nat) : Int) = 31 from rfl, beq_self_eq_true, ite_true, hop, bind_run, pure_run,
      Outcome.ok_bind', hop2, zero_slice, not_mk, AWC_sub _ _ hpos]
    exact hspx

/-! ## `ADDS` and `SUBS` (and `CMN`, `CMP`) -/

theorem adds_cls (σ : St) (h : Inv σ) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (dst : RegOrZr w) (src1 : RegOrSp w) (er : ExtRegExpr) :
    (instr_adds_addsub_ext ⟨32, addSubExtWord (sfBit w) 0 1 (zrField er.reg.reg) er.ext.type.option
      er.ext.amount.imm3 (regField src1) (zrField dst)⟩).run σ =
      .ok ((), flagsPost (xzrPost σ (zrField dst).toNat
        ((s.regs.getRegOrSp src1 + extOf w er s.regs).setWidth 64))
        (StatusFlags.adds (s.regs.getRegOrSp src1 + extOf w er s.regs) (s.regs.getRegOrSp src1)
          (extOf w er s.regs))) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := fldE (sfBit w) 0 1 (zrField er.reg.reg) er.ext.type.option
    er.ext.amount.imm3 (regField src1) (zrField dst)
  have hop := op1_run σ h s pc hrel src1
  have hop2 := op2_run σ s pc hrel w er
  have hpos : 0 < w.bits := by cases w <;> decide
  obtain ⟨s1, s2, s3, s4⟩ := nzcv_slices
    (StatusFlags.adds (s.regs.getRegOrSp src1 + extOf w er s.regs) (s.regs.getRegOrSp src1) (extOf w er s.regs))
  unfold instr_adds_addsub_ext
  simp only [bind_run]
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, f8, f9, pure_run, Outcome.ok_bind', imm3_ok,
    Bool.false_eq_true, ite_false]
  have hu : ({ w := 5, v := regField src1 } : Bits).UInt = ((regField src1).toNat : Int) := rfl
  have hd : ({ w := 5, v := zrField dst } : Bits).UInt = ((zrField dst).toNat : Int) := rfl
  have hm : ({ w := 5, v := zrField er.reg.reg } : Bits).UInt = ((zrField er.reg.reg).toNat : Int) := rfl
  rw [hu, hd, hm, shl_sf, imm3_uint, checkInt_amt, decodeExt]
  obtain ⟨r, wr⟩ := src1
  cases r with
  | reg x =>
    have hx := XReg.num_lt x
    have hf : (regField (RegOrSp.low (.reg x) w)).toNat = x.num := regField_eq_num _ x rfl
    have hne : ((x.num : Int) == 31) = false := by simp; omega
    have hne' : ¬ ((x.num : Int) = 31) := by omega
    rw [hf] at hop ⊢
    simp only [hne', ite_false] at hop
    simp only [hne, Bool.false_eq_true, ite_false, hop, bind_run, pure_run, Outcome.ok_bind', hop2, zero_slice,
      AWC_add _ _ hpos, xzr_run, getThe_run, s1, s2, s3, s4, modifyThe_run]
    rfl
  | SP =>
    have hf : (regField (RegOrSp.low .SP w)).toNat = 31 := rfl
    rw [hf] at hop ⊢
    rw [ite_eq_left_of_eq_true _ _ (by simp)] at hop
    simp only [show ((31 : Nat) : Int) = 31 from rfl, beq_self_eq_true, ite_true, hop, bind_run, pure_run,
      Outcome.ok_bind', hop2, zero_slice, AWC_add _ _ hpos, xzr_run, getThe_run, s1, s2, s3, s4, modifyThe_run]
    rfl

theorem subs_cls (σ : St) (h : Inv σ) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (dst : RegOrZr w) (src1 : RegOrSp w) (er : ExtRegExpr) :
    (instr_subs_addsub_ext ⟨32, addSubExtWord (sfBit w) 1 1 (zrField er.reg.reg) er.ext.type.option
      er.ext.amount.imm3 (regField src1) (zrField dst)⟩).run σ =
      .ok ((), flagsPost (xzrPost σ (zrField dst).toNat
        ((s.regs.getRegOrSp src1 - extOf w er s.regs).setWidth 64))
        (StatusFlags.subs (s.regs.getRegOrSp src1 - extOf w er s.regs) (s.regs.getRegOrSp src1)
          (extOf w er s.regs))) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := fldE (sfBit w) 1 1 (zrField er.reg.reg) er.ext.type.option
    er.ext.amount.imm3 (regField src1) (zrField dst)
  have hop := op1_run σ h s pc hrel src1
  have hop2 := op2_run σ s pc hrel w er
  have hpos : 0 < w.bits := by cases w <;> decide
  obtain ⟨s1, s2, s3, s4⟩ := nzcv_slices
    (StatusFlags.subs (s.regs.getRegOrSp src1 - extOf w er s.regs) (s.regs.getRegOrSp src1) (extOf w er s.regs))
  unfold instr_subs_addsub_ext
  simp only [bind_run]
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, f8, f9, pure_run, Outcome.ok_bind', imm3_ok,
    Bool.false_eq_true, ite_false]
  have hu : ({ w := 5, v := regField src1 } : Bits).UInt = ((regField src1).toNat : Int) := rfl
  have hd : ({ w := 5, v := zrField dst } : Bits).UInt = ((zrField dst).toNat : Int) := rfl
  have hm : ({ w := 5, v := zrField er.reg.reg } : Bits).UInt = ((zrField er.reg.reg).toNat : Int) := rfl
  rw [hu, hd, hm, shl_sf, imm3_uint, checkInt_amt, decodeExt]
  obtain ⟨r, wr⟩ := src1
  cases r with
  | reg x =>
    have hx := XReg.num_lt x
    have hf : (regField (RegOrSp.low (.reg x) w)).toNat = x.num := regField_eq_num _ x rfl
    have hne : ((x.num : Int) == 31) = false := by simp; omega
    have hne' : ¬ ((x.num : Int) = 31) := by omega
    rw [hf] at hop ⊢
    simp only [hne', ite_false] at hop
    simp only [hne, Bool.false_eq_true, ite_false, hop, bind_run, pure_run, Outcome.ok_bind', hop2, zero_slice,
      not_mk, AWC_sub _ _ hpos, xzr_run, getThe_run, s1, s2, s3, s4, modifyThe_run]
    rfl
  | SP =>
    have hf : (regField (RegOrSp.low .SP w)).toNat = 31 := rfl
    rw [hf] at hop ⊢
    rw [ite_eq_left_of_eq_true _ _ (by simp)] at hop
    simp only [show ((31 : Nat) : Int) = 31 from rfl, beq_self_eq_true, ite_true, hop, bind_run, pure_run,
      Outcome.ok_bind', hop2, zero_slice, not_mk, AWC_sub _ _ hpos, xzr_run, getThe_run, s1, s2, s3, s4,
      modifyThe_run]
    rfl

/-! ## Decoding and the encoder -/

theorem matches_ext (op s sf : BitVec 1) (rm : BitVec 5) (option imm3 : BitVec 3) (rn rd : BitVec 5) (cls : Cls)
    (hc : cls = .instr_add_addsub_ext ∧ op = 0 ∧ s = 0 ∨ cls = .instr_adds_addsub_ext ∧ op = 0 ∧ s = 1 ∨
      cls = .instr_sub_addsub_ext ∧ op = 1 ∧ s = 0 ∨ cls = .instr_subs_addsub_ext ∧ op = 1 ∧ s = 1) :
    cls.encodings.any (·.matches (addSubExtWord sf op s rm option imm3 rn rd)) = true := by
  have hsf : sf = 0 ∨ sf = 1 := by rcases sf with ⟨_|_|_⟩ <;> simp_all <;> omega
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hsf with rfl | rfl <;>
    simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq]
  all_goals first
    | (left; ext i hi; simp only [addSubExtWord, BitVec.getElem_and, BitVec.getElem_append]
       rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp; done)
    | (right; ext i hi; simp only [addSubExtWord, BitVec.getElem_and, BitVec.getElem_append]
       rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp)

/-- The encoder's word for an extended-register form, whatever the operation. -/
theorem enc_mem {w : RegWidth} {cls : Cls} {op s : BitVec 1} {rd rn : BitVec 5} {er : ExtRegExpr} {e : Enc}
    (he : e ∈ addSubExtEnc w cls op s rd rn er) :
    e = ⟨cls, addSubExtWord (sfBit w) op s (zrField er.reg.reg) er.ext.type.option er.ext.amount.imm3 rn rd⟩ := by
  unfold addSubExtEnc at he
  split at he
  · exact List.mem_singleton.mp he
  · simp at he

/-! ## The theorems -/

theorem add_matches [Kraken.Labels] (w : RegWidth) (dst src1 : RegOrSp w) (er : ExtRegExpr)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨w, .ADD_e dst src1 (.ext er)⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .ADD_e dst src1 (.ext er)⟩ e p ∧ CompleteForAnyPC ⟨w, .ADD_e dst src1 (.ext er)⟩ e p := by
  simp only [encode] at he
  obtain rfl := enc_mem he
  have hk : ∀ s (post : MachineState → Prop), (KrakenASL.Kraken.run ⟨w, .ADD_e dst src1 (.ext er)⟩ s p).All post ↔
      post ⟨{ s with regs := s.regs.setRegOrSp dst (s.regs.getRegOrSp src1 + extOf w er s.regs) }, p.upper⟩ :=
    fun _ _ => Iff.rfl
  have harm : ∀ s σ, Setting s p σ → Arm.run ⟨.instr_add_addsub_ext, addSubExtWord (sfBit w) 0 0
      (zrField er.reg.reg) er.ext.type.option er.ext.amount.imm3 (regField src1) (regField dst)⟩ σ =
      .ok ((), AddImm.addPost σ (regField dst).toNat ((s.regs.getRegOrSp src1 + extOf w er s.regs).setWidth 64)) :=
    fun s σ hs => arm_sub _ σ _ _ (matches_ext _ _ _ _ _ _ _ _ _ (.inl ⟨rfl, rfl, rfl⟩))
      (add_cls { σ with krakenBranched := false } (hs.inv.of_fixed rfl) s _ (Branch.rel_kb s _ σ hs.rel) dst src1 er)
  refine ⟨fun s σ post hs hk' => ?_, fun s σ post hs ha => ?_⟩
  · rw [hk] at hk'
    rw [harm s σ hs]
    obtain ⟨hi, hf, hfr⟩ := AddImm.inv_post σ _ _ hs.inv
    exact ⟨hi, hf, hfr, _, AddImm.rel_post s p.lower p.upper σ hs.rel dst _ (by rw [hs.len]; simp), hk'⟩
  · rw [harm s σ hs.toSetting] at ha
    rw [hk]
    exact ha _ (AddImm.rel_post s p.lower p.upper σ hs.rel dst _ (by rw [hs.len]; simp))

theorem sub_matches [Kraken.Labels] (w : RegWidth) (dst src1 : RegOrSp w) (er : ExtRegExpr)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨w, .SUB_e dst src1 (.ext er)⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .SUB_e dst src1 (.ext er)⟩ e p ∧ CompleteForAnyPC ⟨w, .SUB_e dst src1 (.ext er)⟩ e p := by
  simp only [encode] at he
  obtain rfl := enc_mem he
  have hk : ∀ s (post : MachineState → Prop), (KrakenASL.Kraken.run ⟨w, .SUB_e dst src1 (.ext er)⟩ s p).All post ↔
      post ⟨{ s with regs := s.regs.setRegOrSp dst (s.regs.getRegOrSp src1 - extOf w er s.regs) }, p.upper⟩ :=
    fun _ _ => Iff.rfl
  have harm : ∀ s σ, Setting s p σ → Arm.run ⟨.instr_sub_addsub_ext, addSubExtWord (sfBit w) 1 0
      (zrField er.reg.reg) er.ext.type.option er.ext.amount.imm3 (regField src1) (regField dst)⟩ σ =
      .ok ((), AddImm.addPost σ (regField dst).toNat ((s.regs.getRegOrSp src1 - extOf w er s.regs).setWidth 64)) :=
    fun s σ hs => arm_sub _ σ _ _ (matches_ext _ _ _ _ _ _ _ _ _ (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))))
      (sub_cls { σ with krakenBranched := false } (hs.inv.of_fixed rfl) s _ (Branch.rel_kb s _ σ hs.rel) dst src1 er)
  refine ⟨fun s σ post hs hk' => ?_, fun s σ post hs ha => ?_⟩
  · rw [hk] at hk'
    rw [harm s σ hs]
    obtain ⟨hi, hf, hfr⟩ := AddImm.inv_post σ _ _ hs.inv
    exact ⟨hi, hf, hfr, _, AddImm.rel_post s p.lower p.upper σ hs.rel dst _ (by rw [hs.len]; simp), hk'⟩
  · rw [harm s σ hs.toSetting] at ha
    rw [hk]
    exact ha _ (AddImm.rel_post s p.lower p.upper σ hs.rel dst _ (by rw [hs.len]; simp))

theorem adds_matches [Kraken.Labels] (w : RegWidth) (dst : RegOrZr w) (src1 : RegOrSp w) (er : ExtRegExpr)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨w, .ADDS_e dst src1 (.ext er)⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .ADDS_e dst src1 (.ext er)⟩ e p ∧ CompleteForAnyPC ⟨w, .ADDS_e dst src1 (.ext er)⟩ e p := by
  simp only [encode] at he
  obtain rfl := enc_mem he
  have hk : ∀ s (post : MachineState → Prop), (KrakenASL.Kraken.run ⟨w, .ADDS_e dst src1 (.ext er)⟩ s p).All post ↔
      post ⟨{ s with
        status := StatusFlags.adds (s.regs.getRegOrSp src1 + extOf w er s.regs) (s.regs.getRegOrSp src1)
          (extOf w er s.regs),
        regs := s.regs.setRegOrZr dst (s.regs.getRegOrSp src1 + extOf w er s.regs) }, p.upper⟩ :=
    fun _ _ => Iff.rfl
  have harm : ∀ s σ, Setting s p σ → Arm.run ⟨.instr_adds_addsub_ext, addSubExtWord (sfBit w) 0 1
      (zrField er.reg.reg) er.ext.type.option er.ext.amount.imm3 (regField src1) (zrField dst)⟩ σ =
      .ok ((), flagsFinal σ (zrField dst).toNat ((s.regs.getRegOrSp src1 + extOf w er s.regs).setWidth 64)
        (StatusFlags.adds (s.regs.getRegOrSp src1 + extOf w er s.regs) (s.regs.getRegOrSp src1)
          (extOf w er s.regs))) :=
    fun s σ hs => arm_flags _ σ _ _ _ (matches_ext _ _ _ _ _ _ _ _ _ (.inr (.inl ⟨rfl, rfl, rfl⟩)))
      (adds_cls { σ with krakenBranched := false } (hs.inv.of_fixed rfl) s _ (Branch.rel_kb s _ σ hs.rel) dst src1 er)
  refine ⟨fun s σ post hs hk' => ?_, fun s σ post hs ha => ?_⟩
  · rw [hk] at hk'
    rw [harm s σ hs]
    exact ⟨hs.inv.of_fixed (flagsFinal_fixed ..), flagsFinal_fixed .., flagsFinal_frame .., _,
      rel_flags s p.lower p.upper σ hs.rel dst _ _ (by rw [hs.len]; simp), hk'⟩
  · rw [harm s σ hs.toSetting] at ha
    rw [hk]
    exact ha _ (rel_flags s p.lower p.upper σ hs.rel dst _ _ (by rw [hs.len]; simp))

theorem subs_matches [Kraken.Labels] (w : RegWidth) (dst : RegOrZr w) (src1 : RegOrSp w) (er : ExtRegExpr)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨w, .SUBS_e dst src1 (.ext er)⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .SUBS_e dst src1 (.ext er)⟩ e p ∧ CompleteForAnyPC ⟨w, .SUBS_e dst src1 (.ext er)⟩ e p := by
  simp only [encode] at he
  obtain rfl := enc_mem he
  have hk : ∀ s (post : MachineState → Prop), (KrakenASL.Kraken.run ⟨w, .SUBS_e dst src1 (.ext er)⟩ s p).All post ↔
      post ⟨{ s with
        status := StatusFlags.subs (s.regs.getRegOrSp src1 - extOf w er s.regs) (s.regs.getRegOrSp src1)
          (extOf w er s.regs),
        regs := s.regs.setRegOrZr dst (s.regs.getRegOrSp src1 - extOf w er s.regs) }, p.upper⟩ :=
    fun _ _ => Iff.rfl
  have harm : ∀ s σ, Setting s p σ → Arm.run ⟨.instr_subs_addsub_ext, addSubExtWord (sfBit w) 1 1
      (zrField er.reg.reg) er.ext.type.option er.ext.amount.imm3 (regField src1) (zrField dst)⟩ σ =
      .ok ((), flagsFinal σ (zrField dst).toNat ((s.regs.getRegOrSp src1 - extOf w er s.regs).setWidth 64)
        (StatusFlags.subs (s.regs.getRegOrSp src1 - extOf w er s.regs) (s.regs.getRegOrSp src1)
          (extOf w er s.regs))) :=
    fun s σ hs => arm_flags _ σ _ _ _ (matches_ext _ _ _ _ _ _ _ _ _ (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩))))
      (subs_cls { σ with krakenBranched := false } (hs.inv.of_fixed rfl) s _ (Branch.rel_kb s _ σ hs.rel) dst src1 er)
  refine ⟨fun s σ post hs hk' => ?_, fun s σ post hs ha => ?_⟩
  · rw [hk] at hk'
    rw [harm s σ hs]
    exact ⟨hs.inv.of_fixed (flagsFinal_fixed ..), flagsFinal_fixed .., flagsFinal_frame .., _,
      rel_flags s p.lower p.upper σ hs.rel dst _ _ (by rw [hs.len]; simp), hk'⟩
  · rw [harm s σ hs.toSetting] at ha
    rw [hk]
    exact ha _ (rel_flags s p.lower p.upper σ hs.rel dst _ _ (by rw [hs.len]; simp))

theorem add_ext_matches (w : RegWidth) (dst src1 : RegOrSp w) (er : ExtRegExpr) :
    MatchesASLAnyPC ⟨w, .ADD_e dst src1 (.ext er)⟩ :=
  ⟨fun _ p e he => (add_matches w dst src1 er p e he).1, fun _ _ p e he => (add_matches w dst src1 er p e he).2⟩

theorem adds_ext_matches (w : RegWidth) (dst : RegOrZr w) (src1 : RegOrSp w) (er : ExtRegExpr) :
    MatchesASLAnyPC ⟨w, .ADDS_e dst src1 (.ext er)⟩ :=
  ⟨fun _ p e he => (adds_matches w dst src1 er p e he).1, fun _ _ p e he => (adds_matches w dst src1 er p e he).2⟩

theorem sub_ext_matches (w : RegWidth) (dst src1 : RegOrSp w) (er : ExtRegExpr) :
    MatchesASLAnyPC ⟨w, .SUB_e dst src1 (.ext er)⟩ :=
  ⟨fun _ p e he => (sub_matches w dst src1 er p e he).1, fun _ _ p e he => (sub_matches w dst src1 er p e he).2⟩

theorem subs_ext_matches (w : RegWidth) (dst : RegOrZr w) (src1 : RegOrSp w) (er : ExtRegExpr) :
    MatchesASLAnyPC ⟨w, .SUBS_e dst src1 (.ext er)⟩ :=
  ⟨fun _ p e he => (subs_matches w dst src1 er p e he).1, fun _ _ p e he => (subs_matches w dst src1 er p e he).2⟩

end KrakenASL.Proofs.AddSubExt
