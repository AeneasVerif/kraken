module

public import KrakenASL.Proofs.AddImm
public import KrakenASL.Proofs.Branch

/-! # ADDS, SUB, SUBS (immediate): the spec's step in closed form, and Kraken's agreement with it

`CMN` and `CMP` (immediate) are `ADDS` and `SUBS` with `XZR` as the destination, so they are covered
here. The flags come from the spec's `AddWithCarry`, put in closed form in terms of Kraken's
`StatusFlags.adds` and `StatusFlags.subs` (`AWC_add`, `AWC_sub`). -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs.AddSubImm
open KrakenASL KrakenASL.Spec KrakenASL.Asl KrakenASL.Proofs

/-- The `NZCV` bits the spec's `AddWithCarry` returns, from Kraken's flags. -/
def nzcv (f : StatusFlags) : Bits :=
  (((bit f.n).concat (bit f.z)).concat (bit f.c)).concat (bit f.v)

theorem ite_lit (c : Bool) : (if c = true then Bits.lit 1 1 else Bits.lit 1 0) = bit c := by
  cases c <;> rfl

theorem ite_lit' (c : Bool) {h : Decidable (c = true)} :
    @ite _ (c = true) h (Bits.lit 1 0) (Bits.lit 1 1) = bit (!c) := by
  cases c <;> cases h <;> first | rfl | contradiction

theorem msb_lit {n : Nat} (r : BitVec n) (hn : 0 < n) :
    ({ w := Int.toNat 1, v := BitVec.setWidth (Int.toNat 1) (r >>> ((n : Int) - 1).toNat) } : Bits) = bit r.msb := by
  have e : ((n : Int) - 1).toNat = n - 1 := by omega
  have h := msb_bit r hn
  simp only [bit, Int.toNat_one, e, Bits.mk.injEq, heq_eq_eq, true_and]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.setWidth_setWidth_of_le _ (Nat.le_refl 1)] at h
  rw [h]; cases r.msb <;> rfl

/-- The spec's `AddWithCarry` on `n`-bit operands, in closed form. -/
theorem AWC_gen (σ : St) (n : Nat) (hn : 0 < n) (x y : BitVec n) (ci : BitVec 1) :
    (AddWithCarry n ⟨n, x⟩ ⟨n, y⟩ ⟨1, ci⟩).run σ =
      .ok ((⟨n, BitVec.ofInt n (x.toNat + y.toNat + ci.toNat)⟩,
        nzcv ⟨(BitVec.ofInt n (x.toNat + y.toNat + ci.toNat)).msb,
          BitVec.ofInt n (x.toNat + y.toNat + ci.toNat) == 0,
          ((BitVec.ofInt n (x.toNat + y.toNat + ci.toNat)).toNat : Int) != x.toNat + y.toNat + ci.toNat,
          (BitVec.ofInt n (x.toNat + y.toNat + ci.toNat)).toInt != x.toInt + y.toInt + ci.toNat⟩), σ) := by
  unfold AddWithCarry
  simp only [ite_lit, ite_lit']
  generalize hr : BitVec.ofInt n (x.toNat + y.toNat + ci.toNat) = r
  have h1 : (0:Int) ≤ ↑n - 1 ∧ (0:Int) ≤ 1 ∧ (↑n - 1 + 1 : Int) ≤ ↑n := by omega
  have h2 : (0:Int) ≤ 0 ∧ (0:Int) ≤ ↑n := by omega
  simp only [Bits.UInt, Bits.SInt, bind_run, pure_run, Outcome.ok_bind',
    Asl.Int.slice, Bits.slice, IsZero, «Zeros-1», Bits.eq, ite_run, h2, and_self, ite_true, Int.toNat_natCast,
    Int.toNat_zero, Int.shiftRight_zero, hr, h1, hn]
  have hn' : (n == n) = true := beq_self_eq_true n
  have hz : (r.toNat == (BitVec.ofInt n 0).toNat) = (r == 0) := by
    rw [BitVec.ofInt_ofNat]
    cases h : r == 0#n
    · have : r ≠ 0#n := by simpa using h
      have : r.toNat ≠ 0 := fun e => this (BitVec.eq_of_toNat_eq (by simpa using e))
      simpa using this
    · have : r = 0#n := by simpa using h
      subst this; simp
  simp only [hn', Bool.true_and, hz, msb_lit r hn, nzcv, bne]

theorem toInt_not' {n : Nat} (hn : 0 < n) (b : BitVec n) : (~~~b).toInt = -b.toInt - 1 := by
  have he : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hb := b.isLt
  have hnot : (~~~b).toNat = 2 ^ n - 1 - b.toNat := BitVec.toNat_not
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, hnot]
  generalize 2 ^ (n - 1) = M at he
  rw [he] at hb ⊢
  split <;> split <;> omega

theorem AWC_add (σ : St) (n : Nat) (hn : 0 < n) (a b : BitVec n) :
    (AddWithCarry n ⟨n, a⟩ ⟨n, b⟩ (Bits.lit 1 0)).run σ =
      .ok ((⟨n, a + b⟩, nzcv (StatusFlags.adds (a + b) a b)), σ) := by
  have h0 : ((0 : BitVec 1).toNat : Int) = 0 := rfl
  have hr : BitVec.ofInt n ((a.toNat : Int) + b.toNat) = a + b := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofInt]
    rw [← Int.natCast_add, ← Int.natCast_emod, Int.toNat_natCast]
  have := AWC_gen σ n hn a b 0
  rw [h0, Int.add_zero, Int.add_zero, hr] at this
  rw [show Bits.lit 1 0 = ⟨1, (0 : BitVec 1)⟩ from rfl, this]
  rfl

theorem AWC_sub (σ : St) (n : Nat) (hn : 0 < n) (a b : BitVec n) :
    (AddWithCarry n ⟨n, a⟩ ⟨n, ~~~b⟩ (Bits.lit 1 1)).run σ =
      .ok ((⟨n, a - b⟩, nzcv (StatusFlags.subs (a - b) a b)), σ) := by
  have ha := a.isLt
  have hb := b.isLt
  have hnot : (~~~b).toNat = 2 ^ n - 1 - b.toNat := BitVec.toNat_not
  have hnoti : (~~~b).toInt = -b.toInt - 1 := toInt_not' hn b
  have h1 : ((1 : BitVec 1).toNat : Int) = 1 := rfl
  have hp : 0 < 2 ^ n := Nat.two_pow_pos n
  have hr : BitVec.ofInt n ((a.toNat : Int) + (~~~b).toNat + 1) = a - b := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, hnot]
    rw [show ((a.toNat : Int) + ((2 ^ n - 1 - b.toNat : Nat) : Int) + 1) =
      ((2 ^ n - b.toNat + a.toNat : Nat) : Int) by omega]
    rw [← Int.natCast_emod, Int.toNat_natCast, BitVec.toNat_sub]
  have := AWC_gen σ n hn a (~~~b) 1
  rw [h1, hr] at this
  rw [show Bits.lit 1 1 = ⟨1, (1 : BitVec 1)⟩ from rfl, this]
  have hf : (⟨(a - b).msb, a - b == 0, ((a - b).toNat : Int) != a.toNat + (~~~b).toNat + 1,
      (a - b).toInt != a.toInt + (~~~b).toInt + 1⟩ : StatusFlags) = StatusFlags.subs (a - b) a b := by
    simp only [StatusFlags.subs, StatusFlags.from_result, BitVec.unsigned, BitVec.signed, StatusFlags.mk.injEq,
      true_and]
    refine ⟨rfl, ?_⟩
    rw [hnot, hnoti]
    have hb' : b.toNat + 1 ≤ 2 ^ n := hb
    refine ⟨?_, by simp only [show a.toInt + (-b.toInt - 1) + 1 = a.toInt - b.toInt by omega]⟩
    rcases Nat.lt_or_ge a.toNat b.toNat with hab | hab
    · have e : (a - b).toNat = 2 ^ n - b.toNat + a.toNat := by
        rw [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega)]
      rw [e]
      generalize 2 ^ n = N at *
      rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq, beq_iff_eq]; omega
    · have e : (a - b).toNat = a.toNat - b.toNat := by
        rw [BitVec.toNat_sub, show 2 ^ n - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [e]
      generalize 2 ^ n = N at *
      rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq, beq_iff_eq]; omega
  rw [hf]


theorem fld (sf op s sh : BitVec 1) (imm12 : BitVec 12) (rn rd : BitVec 5) :
    ((addSubImmWord sf op s sh imm12 rn rd : BitVec 32) >>> 31).setWidth 1 = sf ∧
    ((addSubImmWord sf op s sh imm12 rn rd : BitVec 32) >>> 30).setWidth 1 = op ∧
    ((addSubImmWord sf op s sh imm12 rn rd : BitVec 32) >>> 29).setWidth 1 = s ∧
    ((addSubImmWord sf op s sh imm12 rn rd : BitVec 32) >>> 22).setWidth 1 = sh ∧
    ((addSubImmWord sf op s sh imm12 rn rd : BitVec 32) >>> 10).setWidth 12 = imm12 ∧
    ((addSubImmWord sf op s sh imm12 rn rd : BitVec 32) >>> 5).setWidth 5 = rn ∧
    ((addSubImmWord sf op s sh imm12 rn rd : BitVec 32) >>> 0).setWidth 5 = rd := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [addSubImmWord, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append] <;>
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

/-- The 24-bit immediate the spec builds from `imm12` and the shift. -/
def immBits (sh : ImmShift) (imm12 : BitVec 12) : BitVec 24 :=
  match sh with
  | .S0 => 0#12 ++ imm12
  | .S12 => imm12 ++ 0#12

/-- The immediate operand at width `w`. -/
def immOf (w : RegWidth) (sh : ImmShift) (imm12 : BitVec 12) : BitVec w.bits :=
  BitVec.ofNat w.bits (immBits sh imm12).toNat

/-- The state after a write of `v` to register `rd`, which is dropped when `rd` is 31 (`XZR`). -/
def xzrPost (σ : St) (rd : Nat) (v : BitVec 64) : St :=
  if rd = 31 then σ else AddImm.St.setX' σ rd v

/-- The state after setting the flags to Kraken's `f`. -/
def flagsPost (σ : St) (f : StatusFlags) : St :=
  { σ with PSTATE := { σ.PSTATE with N := bit f.n, Z := bit f.z, C := bit f.c, V := bit f.v } }

theorem shl_sf (w : RegWidth) :
    (shl 32 ({ w := 1, v := sfBit w } : Bits).UInt : M Int) = pure (w.bits : Int) := by
  cases w <;> rfl

theorem imm_run (σ : St) (sh : ImmShift) (imm12 : BitVec 12) :
    ((if Bits.eq ⟨1, sh.bit⟩ (Bits.lit 1 0) = true then do
        let a ← «Zeros-1» 12
        pure (a.concat ⟨12, imm12⟩)
      else do
        let a ← «Zeros-1» 12
        pure (Bits.concat ⟨12, imm12⟩ a)) : M Bits).run σ = .ok (⟨24, immBits sh imm12⟩, σ) := by
  cases sh <;> rfl

theorem op1_run (σ : St) (h : Inv σ) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (src1 : RegOrSp w) :
    ((if ((regField src1).toNat : Int) = 31 then SP w.bits else X w.bits (regField src1).toNat) : M Bits).run σ =
      .ok (⟨w.bits, s.regs.getRegOrSp src1⟩, σ) := by
  have hw : (w.bits : Int) = 32 ∨ (w.bits : Int) = 64 := by cases w <;> decide
  obtain ⟨r, _⟩ := src1
  cases r with
  | reg x =>
    have hx := XReg.num_lt x
    have hf : (regField (RegOrSp.low (.reg x) w)).toNat = x.num := regField_eq_num _ x rfl
    rw [hf, ite_eq_right_of_eq_false _ _ (by simp; omega), X_run σ x.num hx _ hw (by rw [hrel.gpr x]; rfl), hrel.gpr x]
    simp [bits64, Reg64s.getRegOrSp, Reg64s.getRegOrSp64, RegOrSp.base, BitVec.take]
    ext i hi; simp
  | SP =>
    have hf : (regField (RegOrSp.low .SP w)).toNat = 31 := rfl
    rw [hf, ite_eq_left_of_eq_true _ _ (by simp), SP_run σ _ hw h.el0 (by rw [hrel.sp]; rfl), hrel.sp]
    simp [bits64, Reg64s.getRegOrSp, Reg64s.getRegOrSp64, RegOrSp.base, BitVec.take]
    ext i hi; simp

theorem nzcv_slices (f : StatusFlags) :
    ((nzcv f).slice 3 1 : M Bits) = pure (bit f.n) ∧ ((nzcv f).slice 2 1 : M Bits) = pure (bit f.z) ∧
    ((nzcv f).slice 1 1 : M Bits) = pure (bit f.c) ∧ ((nzcv f).slice 0 1 : M Bits) = pure (bit f.v) := by
  obtain ⟨n, z, c, v⟩ := f
  cases n <;> cases z <;> cases c <;> cases v <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem xzr_run (σ : St) {w : RegWidth} (dst : RegOrZr w) (v : BitVec w.bits) :
    («X-3» (w.bits : Int) ⟨w.bits, v⟩ ((zrField dst).toNat : Int)).run σ =
      .ok ((), xzrPost σ (zrField dst).toNat (v.setWidth 64)) := by
  have hw : (w.bits : Int) = 32 ∨ (w.bits : Int) = 64 := by cases w <;> decide
  by_cases h31 : (zrField dst).toNat = 31
  · rw [h31]
    simp only [xzrPost, ite_true]
    rcases hw with hw | hw <;> rw [hw] <;> rfl
  · have := (zrField dst).isLt
    rw [Xw_run σ _ (by omega) _ hw _ rfl]
    simp only [xzrPost, h31, ite_false, AddImm.St.setX']

theorem zero_slice (n : Nat) : (Asl.Int.slice 0 0 (n : Int) : M Bits) = pure ⟨n, 0⟩ := by
  simp [Asl.Int.slice]

theorem not_mk (n : Nat) (v : BitVec n) : Bits.not ⟨n, v⟩ = ⟨n, ~~~v⟩ := rfl

theorem ze_imm (σ : St) (w : RegWidth) (x : BitVec 24) :
    («ZeroExtend-1» (w.bits : Int) 24 ⟨24, x⟩).run σ = .ok (⟨w.bits, BitVec.ofNat w.bits x.toNat⟩, σ) := by
  rw [ZE_run' σ _ 24 _ rfl (by decide) (by cases w <;> decide)]
  simp

theorem ze_immOf (σ : St) (w : RegWidth) (sh : ImmShift) (imm12 : BitVec 12) :
    («ZeroExtend-1» (w.bits : Int) 24 ⟨24, immBits sh imm12⟩).run σ = .ok (⟨w.bits, immOf w sh imm12⟩, σ) :=
  ze_imm σ w _

theorem cat0 (imm12 : BitVec 12) : (⟨12, 0⟩ : Bits).concat ⟨12, imm12⟩ = ⟨24, immBits .S0 imm12⟩ := rfl
theorem cat12 (imm12 : BitVec 12) : (⟨12, imm12⟩ : Bits).concat ⟨12, 0⟩ = ⟨24, immBits .S12 imm12⟩ := rfl
theorem sh0 : ({ w := 1, v := ImmShift.bit .S0 } : Bits).eq (Bits.lit 1 0) = true := rfl
theorem sh12 : ({ w := 1, v := ImmShift.bit .S12 } : Bits).eq (Bits.lit 1 0) = false := rfl

theorem subs_cls (σ : St) (h : Inv σ) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (dst : RegOrZr w) (src1 : RegOrSp w) (sh : ImmShift) (imm12 : BitVec 12) :
    (instr_subs_addsub_imm ⟨32, addSubImmWord (sfBit w) 1 1 sh.bit imm12 (regField src1) (zrField dst)⟩).run σ =
      .ok ((), flagsPost (xzrPost σ (zrField dst).toNat
        ((s.regs.getRegOrSp src1 - immOf w sh imm12).setWidth 64))
        (StatusFlags.subs (s.regs.getRegOrSp src1 - immOf w sh imm12) (s.regs.getRegOrSp src1) (immOf w sh imm12))) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fld (sfBit w) 1 1 sh.bit imm12 (regField src1) (zrField dst)
  have hop := op1_run σ h s pc hrel src1
  have hpos : 0 < w.bits := by cases w <;> decide
  obtain ⟨s1, s2, s3, s4⟩ := nzcv_slices
    (StatusFlags.subs (s.regs.getRegOrSp src1 - immOf w sh imm12) (s.regs.getRegOrSp src1) (immOf w sh imm12))
  unfold instr_subs_addsub_imm
  simp only [bind_run]
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, pure_run, Outcome.ok_bind']
  have hu : ({ w := 5, v := regField src1 } : Bits).UInt = ((regField src1).toNat : Int) := rfl
  have hd : ({ w := 5, v := zrField dst } : Bits).UInt = ((zrField dst).toNat : Int) := rfl
  have hz : («Zeros-1» 12 : M Bits) = pure ⟨12, 0⟩ := rfl
  rw [hu, hd, shl_sf]
  simp only [pure_run, Outcome.ok_bind', hz]
  obtain ⟨r, wr⟩ := src1
  cases r with
  | reg x =>
    have hx := XReg.num_lt x
    have hf : (regField (RegOrSp.low (.reg x) w)).toNat = x.num := regField_eq_num _ x rfl
    have hne : ((x.num : Int) == 31) = false := by simp; omega
    have hne' : ¬ ((x.num : Int) = 31) := by omega
    rw [hf] at hop ⊢
    simp only [hne', ite_false] at hop
    cases sh <;> simp only [sh0, sh12, hne, cat0, cat12, Bool.false_eq_true, ite_true, ite_false, hop, bind_run, pure_run,
      Outcome.ok_bind', ze_immOf, zero_slice, not_mk, AWC_sub _ _ hpos, xzr_run, getThe_run, s1, s2, s3, s4, modifyThe_run] <;> rfl
  | SP =>
    have hf : (regField (RegOrSp.low .SP w)).toNat = 31 := rfl
    rw [hf] at hop ⊢
    rw [ite_eq_left_of_eq_true _ _ (by simp)] at hop
    cases sh <;> simp only [sh0, sh12, cat0, cat12, Bool.false_eq_true, ite_true, ite_false, hop, bind_run, pure_run,
      Outcome.ok_bind', ze_immOf, zero_slice, not_mk, AWC_sub _ _ hpos, xzr_run, getThe_run, s1, s2, s3, s4, modifyThe_run,
      show ((31 : Nat) : Int) = 31 from rfl, beq_self_eq_true] <;> rfl

/-! ## ADDS and SUB -/

theorem adds_cls (σ : St) (h : Inv σ) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (dst : RegOrZr w) (src1 : RegOrSp w) (sh : ImmShift) (imm12 : BitVec 12) :
    (instr_adds_addsub_imm ⟨32, addSubImmWord (sfBit w) 0 1 sh.bit imm12 (regField src1) (zrField dst)⟩).run σ =
      .ok ((), flagsPost (xzrPost σ (zrField dst).toNat
        ((s.regs.getRegOrSp src1 + immOf w sh imm12).setWidth 64))
        (StatusFlags.adds (s.regs.getRegOrSp src1 + immOf w sh imm12) (s.regs.getRegOrSp src1) (immOf w sh imm12))) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fld (sfBit w) 0 1 sh.bit imm12 (regField src1) (zrField dst)
  have hop := op1_run σ h s pc hrel src1
  have hpos : 0 < w.bits := by cases w <;> decide
  obtain ⟨s1, s2, s3, s4⟩ := nzcv_slices
    (StatusFlags.adds (s.regs.getRegOrSp src1 + immOf w sh imm12) (s.regs.getRegOrSp src1) (immOf w sh imm12))
  unfold instr_adds_addsub_imm
  simp only [bind_run]
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, pure_run, Outcome.ok_bind']
  have hu : ({ w := 5, v := regField src1 } : Bits).UInt = ((regField src1).toNat : Int) := rfl
  have hd : ({ w := 5, v := zrField dst } : Bits).UInt = ((zrField dst).toNat : Int) := rfl
  have hz : («Zeros-1» 12 : M Bits) = pure ⟨12, 0⟩ := rfl
  rw [hu, hd, shl_sf]
  simp only [pure_run, Outcome.ok_bind', hz]
  obtain ⟨r, wr⟩ := src1
  cases r with
  | reg x =>
    have hx := XReg.num_lt x
    have hf : (regField (RegOrSp.low (.reg x) w)).toNat = x.num := regField_eq_num _ x rfl
    have hne : ((x.num : Int) == 31) = false := by simp; omega
    have hne' : ¬ ((x.num : Int) = 31) := by omega
    rw [hf] at hop ⊢
    simp only [hne', ite_false] at hop
    cases sh <;> simp only [sh0, sh12, hne, cat0, cat12, Bool.false_eq_true, ite_true, ite_false, hop, bind_run, pure_run,
      Outcome.ok_bind', ze_immOf, zero_slice, AWC_add _ _ hpos, xzr_run, getThe_run, s1, s2, s3, s4, modifyThe_run] <;> rfl
  | SP =>
    have hf : (regField (RegOrSp.low .SP w)).toNat = 31 := rfl
    rw [hf] at hop ⊢
    rw [ite_eq_left_of_eq_true _ _ (by simp)] at hop
    cases sh <;> simp only [sh0, sh12, cat0, cat12, Bool.false_eq_true, ite_true, ite_false, hop, bind_run, pure_run,
      Outcome.ok_bind', ze_immOf, zero_slice, AWC_add _ _ hpos, xzr_run, getThe_run, s1, s2, s3, s4, modifyThe_run,
      show ((31 : Nat) : Int) = 31 from rfl, beq_self_eq_true] <;> rfl

/-- The state after a write of `v` to register `rd`, `SP` when `rd` is 31. -/
def spxPost (σ : St) (rd : Nat) (v : BitVec 64) : St :=
  if rd = 31 then { σ with «_SP_EL0» := ⟨64, v⟩ } else AddImm.St.setX' σ rd v

theorem spx_run (σ : St) (h : Inv σ) {w : RegWidth} (dst : RegOrSp w) (v : BitVec w.bits) :
    ((if (((regField dst).toNat : Int) == 31) = true then do
        let a ← «ZeroExtend-1» 64 (w.bits : Int) ⟨w.bits, v⟩
        «SP-1» 64 a
      else «X-3» (w.bits : Int) ⟨w.bits, v⟩ ((regField dst).toNat : Int)) : M Unit).run σ =
      .ok ((), spxPost σ (regField dst).toNat (v.setWidth 64)) := by
  have hw : (w.bits : Int) = 32 ∨ (w.bits : Int) = 64 := by cases w <;> decide
  by_cases h31 : (regField dst).toNat = 31
  · rw [h31]
    simp only [show (((31 : Nat) : Int) == 31) = true from rfl, ite_true, bind_run]
    rw [ZE_64 σ (w.bits : Int) ⟨w.bits, v⟩ rfl hw]
    simp only [Outcome.ok_bind']
    rw [SPw_run σ _ h.el0 rfl]
    simp only [spxPost, ite_true]
    congr 3
    refine Bits.ext' rfl ?_
    have := v.isLt
    cases w <;> simp at this ⊢ <;> omega
  · have := (regField dst).isLt
    have hne : (((regField dst).toNat : Int) == 31) = false := by simp; omega
    rw [hne]
    simp only [Bool.false_eq_true, ite_false]
    rw [Xw_run σ _ (by omega) _ hw _ rfl]
    simp only [spxPost, h31, ite_false, AddImm.St.setX']

theorem sub_cls (σ : St) (h : Inv σ) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (dst : RegOrSp w) (src1 : RegOrSp w) (sh : ImmShift) (imm12 : BitVec 12) :
    (instr_sub_addsub_imm ⟨32, addSubImmWord (sfBit w) 1 0 sh.bit imm12 (regField src1) (regField dst)⟩).run σ =
      .ok ((), spxPost σ (regField dst).toNat ((s.regs.getRegOrSp src1 - immOf w sh imm12).setWidth 64)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fld (sfBit w) 1 0 sh.bit imm12 (regField src1) (regField dst)
  have hop := op1_run σ h s pc hrel src1
  have hpos : 0 < w.bits := by cases w <;> decide
  have hspx := spx_run σ h dst (s.regs.getRegOrSp src1 - immOf w sh imm12)
  unfold instr_sub_addsub_imm
  simp only [bind_run]
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, pure_run, Outcome.ok_bind']
  have hu : ({ w := 5, v := regField src1 } : Bits).UInt = ((regField src1).toNat : Int) := rfl
  have hd : ({ w := 5, v := regField dst } : Bits).UInt = ((regField dst).toNat : Int) := rfl
  have hz : («Zeros-1» 12 : M Bits) = pure ⟨12, 0⟩ := rfl
  rw [hu, hd, shl_sf]
  simp only [pure_run, Outcome.ok_bind', hz]
  obtain ⟨r, wr⟩ := src1
  cases r with
  | reg x =>
    have hx := XReg.num_lt x
    have hf : (regField (RegOrSp.low (.reg x) w)).toNat = x.num := regField_eq_num _ x rfl
    have hne : ((x.num : Int) == 31) = false := by simp; omega
    have hne' : ¬ ((x.num : Int) = 31) := by omega
    rw [hf] at hop ⊢
    simp only [hne', ite_false] at hop
    cases sh <;> simp only [sh0, sh12, hne, cat0, cat12, Bool.false_eq_true, ite_true, ite_false, hop, bind_run, pure_run,
      Outcome.ok_bind', ze_immOf, zero_slice, not_mk, AWC_sub _ _ hpos] <;> exact hspx
  | SP =>
    have hf : (regField (RegOrSp.low .SP w)).toNat = 31 := rfl
    rw [hf] at hop ⊢
    rw [ite_eq_left_of_eq_true _ _ (by simp)] at hop
    cases sh <;> simp only [sh0, sh12, cat0, cat12, Bool.false_eq_true, ite_true, ite_false, hop, bind_run, pure_run,
      Outcome.ok_bind', ze_immOf, zero_slice, not_mk, AWC_sub _ _ hpos,
      show ((31 : Nat) : Int) = 31 from rfl, beq_self_eq_true] <;> exact hspx

/-! ## Kraken's side -/

theorem kimm [Kraken.Labels] (w : RegWidth) (c : ConstExpr) (sh : ImmShift) (regs : Reg64s) (p : Std.Rco Int64)
    (hv : 0 ≤ (c.interp! p).toInt ∧ (c.interp! p).toInt < 4096) :
    ExtOrImmReg.interp (w := w) (.imm ⟨c, sh⟩) regs p = immOf w sh (BitVec.ofInt 12 (c.interp! p).toInt) := by
  obtain ⟨k, hk, hk4⟩ : ∃ k : Nat, (c.interp! p).toInt = k ∧ k < 4096 :=
    ⟨(c.interp! p).toInt.toNat, by omega, by omega⟩
  simp only [ExtOrImmReg.interp, immOf, hk]
  rw [BitVec.ofInt_natCast]
  cases sh <;> simp only [immBits] <;> apply BitVec.eq_of_toNat_eq <;>
    simp [BitVec.toNat_append, BitVec.toNat_ofInt, Nat.mod_eq_of_lt hk4, Int.shiftLeft_eq, Nat.shiftLeft_eq]
  all_goals (cases w <;> simp <;> omega)

theorem zrField_toNat {w} (r : RegOrZr w) :
    (zrField r).toNat = match r.base with | .reg x => x.num | .XZR => 31 := by
  obtain ⟨r, _⟩ := r
  cases r with
  | reg x => simp [zrField, RegOrZr.base]; have := XReg.num_lt x; omega
  | XZR => rfl

theorem zrField_eq_31_iff {w} (r : RegOrZr w) : (zrField r).toNat = 31 ↔ r.base = .XZR := by
  obtain ⟨r, _⟩ := r
  cases r with
  | reg x => simp [zrField_toNat, RegOrZr.base]; have := XReg.num_lt x; omega
  | XZR => simp [zrField_toNat, RegOrZr.base]

theorem zrField_eq_num {w} (r : RegOrZr w) (x : XReg) : r.base = .reg x → (zrField r).toNat = x.num := by
  intro h; rw [zrField_toNat, h]

theorem setRegOrZr_getXReg {w} (regs : Reg64s) (dst : RegOrZr w) (v : BitVec w.bits) (r : XReg) :
    (regs.setRegOrZr dst v).getXReg r =
      if dst.base = .reg r then UInt64.ofBitVec (v.setWidth 64) else regs.getXReg r := by
  obtain ⟨d, w⟩ := dst
  cases w <;> cases d <;> simp [Reg64s.setRegOrZr, Reg64s.setRegOrZr64, RegOrZr.base, getXReg_setXReg]
  all_goals first | (split <;> split <;> subst_vars <;> first | rfl | (exfalso; simp_all)) | skip

theorem setRegOrZr_SP {w} (regs : Reg64s) (dst : RegOrZr w) (v : BitVec w.bits) :
    (regs.setRegOrZr dst v).SP = regs.SP := by
  obtain ⟨d, w⟩ := dst
  cases w <;> cases d <;> simp [Reg64s.setRegOrZr, Reg64s.setRegOrZr64]
  all_goals rename_i x; cases x <;> rfl

/-! ## Flag-setting forms: `ADDS`, `SUBS` (and `CMN`, `CMP`) -/

/-- The spec's state after a flag-setting instruction writes `v` to `rd` (dropped for `XZR`), sets the
flags to `f`, and falls through. -/
def flagsFinal (σ : St) (rd : Nat) (v : BitVec 64) (f : StatusFlags) : St :=
  let σ1 := flagsPost (xzrPost { σ with krakenBranched := false } rd v) f
  { σ1 with «_PC» := σ1._PC.add (Bits.lit 64 4) }

theorem arm_flags (e : Enc) (σ : St) (rd : Nat) (v : BitVec 64) (f : StatusFlags)
    (hm : e.cls.encodings.any (·.matches e.word) = true)
    (h : (e.cls.run ⟨32, e.word⟩).run { σ with krakenBranched := false } =
      .ok ((), flagsPost (xzrPost { σ with krakenBranched := false } rd v) f)) :
    Arm.run e σ = .ok ((), flagsFinal σ rd v f) := by
  rw [arm_run_of e σ _ hm h]
  have : (flagsPost (xzrPost { σ with krakenBranched := false } rd v) f).krakenBranched = false := by
    unfold flagsPost xzrPost; split <;> rfl
  rw [ite_eq_right (by rw [this]; exact Bool.false_ne_true)]; rfl

theorem flagsFinal_fixed (σ : St) (rd : Nat) (v : BitVec 64) (f : StatusFlags) :
    (flagsFinal σ rd v f).fixed = σ.fixed := by
  unfold flagsFinal flagsPost xzrPost; split <;> rfl

theorem flagsFinal_frame (σ : St) (rd : Nat) (v : BitVec 64) (f : StatusFlags) :
    (flagsFinal σ rd v f).frame = σ.frame := by
  unfold flagsFinal flagsPost xzrPost; split <;> rfl

theorem flagsFinal_R (σ : St) (rd : Nat) (v : BitVec 64) (f : StatusFlags) :
    (flagsFinal σ rd v f)._R = if rd = 31 then σ._R else fun j => if j = rd then ⟨64, v⟩ else σ._R j := by
  unfold flagsFinal flagsPost xzrPost AddImm.St.setX'; split <;> rfl

theorem flagsFinal_eqs (σ : St) (rd : Nat) (v : BitVec 64) (f : StatusFlags) :
    (flagsFinal σ rd v f)._SP_EL0 = σ._SP_EL0 ∧ (flagsFinal σ rd v f).PSTATE.N = bit f.n ∧
    (flagsFinal σ rd v f).PSTATE.Z = bit f.z ∧ (flagsFinal σ rd v f).PSTATE.C = bit f.c ∧
    (flagsFinal σ rd v f).PSTATE.V = bit f.v ∧ (flagsFinal σ rd v f)._PC = σ._PC.add (Bits.lit 64 4) ∧
    (flagsFinal σ rd v f).mem = σ.mem := by
  unfold flagsFinal flagsPost xzrPost AddImm.St.setX'; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rel_flags {w} (s : MachineData) (pc pc' : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ) (dst : RegOrZr w)
    (v : BitVec w.bits) (f : StatusFlags) (hpc : pc'.toBitVec = pc.toBitVec + 4) :
    Rel ⟨{ s with status := f, regs := s.regs.setRegOrZr dst v }, pc'⟩
      (flagsFinal σ (zrField dst).toNat (v.setWidth 64) f) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := flagsFinal_eqs σ (zrField dst).toNat (v.setWidth 64) f
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrel.memLow⟩
  · intro r
    simp only [flagsFinal_R, setRegOrZr_getXReg]
    by_cases h31 : (zrField dst).toNat = 31
    · have hb := (zrField_eq_31_iff dst).mp h31
      simp only [h31, ite_true, hb, reduceCtorEq, ite_false]
      exact hrel.gpr r
    · simp only [h31, ite_false]
      by_cases hd : dst.base = .reg r
      · simp [hd, zrField_eq_num dst r hd, bits64]
      · have : ((r.num : Nat) : Int) ≠ ((zrField dst).toNat : Int) := by
          intro h
          obtain ⟨d, w⟩ := dst
          cases d with
          | reg y =>
            have := zrField_eq_num (RegOrZr.low (.reg y) w) y rfl
            apply hd; simp only [RegOrZr.base]; congr; exact XReg.num_inj.mp (by omega)
          | XZR => exact h31 ((zrField_eq_31_iff _).mpr rfl)
        simp [hd, this, hrel.gpr r]
  · simp only [e1, setRegOrZr_SP]; exact hrel.sp
  · rw [e2]
  · rw [e3]
  · rw [e4]
  · rw [e5]
  · simp only [e6, Asl.Bits.add, Asl.Bits.lit, Asl.Bits.like, hpc]; rw [hrel.pc]; rfl
  · rw [e7]; exact hrel.mem

theorem matches_cls (op s sf sh : BitVec 1) (imm12 : BitVec 12) (rn rd : BitVec 5) (cls : Cls)
    (hc : cls = .instr_adds_addsub_imm ∧ op = 0 ∧ s = 1 ∨ cls = .instr_sub_addsub_imm ∧ op = 1 ∧ s = 0 ∨
      cls = .instr_subs_addsub_imm ∧ op = 1 ∧ s = 1) :
    cls.encodings.any (·.matches (addSubImmWord sf op s sh imm12 rn rd)) = true := by
  have hsf : sf = 0 ∨ sf = 1 := by rcases sf with ⟨_|_|_⟩ <;> simp_all <;> omega
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rcases hsf with rfl | rfl <;>
    simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq]
  all_goals first
    | (left; ext i hi; simp only [addSubImmWord, BitVec.getElem_and, BitVec.getElem_append]
       rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp; done)
    | (right; ext i hi; simp only [addSubImmWord, BitVec.getElem_and, BitVec.getElem_append]
       rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp)

/-! ### `ADDS` -/

theorem encode_adds [Kraken.Labels] (w : RegWidth) (dst : RegOrZr w) (src1 : RegOrSp w) (c : ConstExpr)
    (sh : ImmShift) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨w, .ADDS_e dst src1 (.imm ⟨c, sh⟩)⟩ (·.interp! p)) :
    (0 ≤ (c.interp! p).toInt ∧ (c.interp! p).toInt < 4096) ∧
    e = ⟨.instr_adds_addsub_imm, addSubImmWord (sfBit w) 0 1 (ImmShift.bit sh)
      (BitVec.ofInt 12 (c.interp! p).toInt) (regField src1) (zrField dst)⟩ := by
  simp only [encode] at he
  split at he
  · exact ⟨‹_›, List.mem_singleton.mp he⟩
  · simp at he

theorem kraken_adds_run [Kraken.Labels] (w : RegWidth) (dst : RegOrZr w) (src1 : RegOrSp w) (c : ConstExpr)
    (sh : ImmShift) (s : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, .ADDS_e dst src1 (.imm ⟨c, sh⟩)⟩ s p).All post ↔
      post ⟨{ s with
        status := StatusFlags.adds (s.regs.getRegOrSp src1 + ExtOrImmReg.interp (w := w) (.imm ⟨c, sh⟩) s.regs p)
          (s.regs.getRegOrSp src1) (ExtOrImmReg.interp (w := w) (.imm ⟨c, sh⟩) s.regs p),
        regs := s.regs.setRegOrZr dst
          (s.regs.getRegOrSp src1 + ExtOrImmReg.interp (w := w) (.imm ⟨c, sh⟩) s.regs p) }, p.upper⟩ :=
  Iff.rfl

theorem adds_matches [Kraken.Labels] (w : RegWidth) (dst : RegOrZr w) (src1 : RegOrSp w) (c : ConstExpr)
    (sh : ImmShift) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨w, .ADDS_e dst src1 (.imm ⟨c, sh⟩)⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .ADDS_e dst src1 (.imm ⟨c, sh⟩)⟩ e p ∧ CompleteForAnyPC ⟨w, .ADDS_e dst src1 (.imm ⟨c, sh⟩)⟩ e p := by
  obtain ⟨hv, rfl⟩ := encode_adds w dst src1 c sh p e he
  have harm : ∀ s σ, Setting s p σ → Arm.run ⟨.instr_adds_addsub_imm, addSubImmWord (sfBit w) 0 1 (ImmShift.bit sh)
      (BitVec.ofInt 12 (c.interp! p).toInt) (regField src1) (zrField dst)⟩ σ =
      .ok ((), flagsFinal σ (zrField dst).toNat
        ((s.regs.getRegOrSp src1 + ExtOrImmReg.interp (w := w) (.imm ⟨c, sh⟩) s.regs p).setWidth 64)
        (StatusFlags.adds (s.regs.getRegOrSp src1 + ExtOrImmReg.interp (w := w) (.imm ⟨c, sh⟩) s.regs p)
          (s.regs.getRegOrSp src1) (ExtOrImmReg.interp (w := w) (.imm ⟨c, sh⟩) s.regs p))) := by
    intro s σ hs
    rw [kimm w c sh s.regs p hv]
    exact arm_flags _ σ _ _ _ (matches_cls _ _ _ _ _ _ _ _ (.inl ⟨rfl, rfl, rfl⟩))
      (adds_cls { σ with krakenBranched := false } (hs.inv.of_fixed rfl) s _ (Branch.rel_kb s _ σ hs.rel) dst src1 sh _)
  refine ⟨fun s σ post hs hk => ?_, fun s σ post hs ha => ?_⟩
  · rw [kraken_adds_run] at hk
    rw [harm s σ hs]
    exact ⟨hs.inv.of_fixed (flagsFinal_fixed ..), flagsFinal_fixed .., flagsFinal_frame .., _,
      rel_flags s p.lower p.upper σ hs.rel dst _ _ (by rw [hs.len]; simp), hk⟩
  · rw [harm s σ hs.toSetting] at ha
    rw [kraken_adds_run]
    exact ha _ (rel_flags s p.lower p.upper σ hs.rel dst _ _ (by rw [hs.len]; simp))

/-! ### `SUBS` -/

theorem encode_subs [Kraken.Labels] (w : RegWidth) (dst : RegOrZr w) (src1 : RegOrSp w) (c : ConstExpr)
    (sh : ImmShift) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨w, .SUBS_e dst src1 (.imm ⟨c, sh⟩)⟩ (·.interp! p)) :
    (0 ≤ (c.interp! p).toInt ∧ (c.interp! p).toInt < 4096) ∧
    e = ⟨.instr_subs_addsub_imm, addSubImmWord (sfBit w) 1 1 (ImmShift.bit sh)
      (BitVec.ofInt 12 (c.interp! p).toInt) (regField src1) (zrField dst)⟩ := by
  simp only [encode] at he
  split at he
  · exact ⟨‹_›, List.mem_singleton.mp he⟩
  · simp at he

theorem kraken_subs_run [Kraken.Labels] (w : RegWidth) (dst : RegOrZr w) (src1 : RegOrSp w) (c : ConstExpr)
    (sh : ImmShift) (s : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, .SUBS_e dst src1 (.imm ⟨c, sh⟩)⟩ s p).All post ↔
      post ⟨{ s with
        status := StatusFlags.subs (s.regs.getRegOrSp src1 - ExtOrImmReg.interp (w := w) (.imm ⟨c, sh⟩) s.regs p)
          (s.regs.getRegOrSp src1) (ExtOrImmReg.interp (w := w) (.imm ⟨c, sh⟩) s.regs p),
        regs := s.regs.setRegOrZr dst
          (s.regs.getRegOrSp src1 - ExtOrImmReg.interp (w := w) (.imm ⟨c, sh⟩) s.regs p) }, p.upper⟩ :=
  Iff.rfl

theorem subs_matches [Kraken.Labels] (w : RegWidth) (dst : RegOrZr w) (src1 : RegOrSp w) (c : ConstExpr)
    (sh : ImmShift) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨w, .SUBS_e dst src1 (.imm ⟨c, sh⟩)⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .SUBS_e dst src1 (.imm ⟨c, sh⟩)⟩ e p ∧ CompleteForAnyPC ⟨w, .SUBS_e dst src1 (.imm ⟨c, sh⟩)⟩ e p := by
  obtain ⟨hv, rfl⟩ := encode_subs w dst src1 c sh p e he
  have harm : ∀ s σ, Setting s p σ → Arm.run ⟨.instr_subs_addsub_imm, addSubImmWord (sfBit w) 1 1 (ImmShift.bit sh)
      (BitVec.ofInt 12 (c.interp! p).toInt) (regField src1) (zrField dst)⟩ σ =
      .ok ((), flagsFinal σ (zrField dst).toNat
        ((s.regs.getRegOrSp src1 - ExtOrImmReg.interp (w := w) (.imm ⟨c, sh⟩) s.regs p).setWidth 64)
        (StatusFlags.subs (s.regs.getRegOrSp src1 - ExtOrImmReg.interp (w := w) (.imm ⟨c, sh⟩) s.regs p)
          (s.regs.getRegOrSp src1) (ExtOrImmReg.interp (w := w) (.imm ⟨c, sh⟩) s.regs p))) := by
    intro s σ hs
    rw [kimm w c sh s.regs p hv]
    exact arm_flags _ σ _ _ _ (matches_cls _ _ _ _ _ _ _ _ (.inr (.inr ⟨rfl, rfl, rfl⟩)))
      (subs_cls { σ with krakenBranched := false } (hs.inv.of_fixed rfl) s _ (Branch.rel_kb s _ σ hs.rel) dst src1 sh _)
  refine ⟨fun s σ post hs hk => ?_, fun s σ post hs ha => ?_⟩
  · rw [kraken_subs_run] at hk
    rw [harm s σ hs]
    exact ⟨hs.inv.of_fixed (flagsFinal_fixed ..), flagsFinal_fixed .., flagsFinal_frame .., _,
      rel_flags s p.lower p.upper σ hs.rel dst _ _ (by rw [hs.len]; simp), hk⟩
  · rw [harm s σ hs.toSetting] at ha
    rw [kraken_subs_run]
    exact ha _ (rel_flags s p.lower p.upper σ hs.rel dst _ _ (by rw [hs.len]; simp))

/-! ### `SUB` -/

theorem encode_sub [Kraken.Labels] (w : RegWidth) (dst src1 : RegOrSp w) (c : ConstExpr)
    (sh : ImmShift) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨w, .SUB_e dst src1 (.imm ⟨c, sh⟩)⟩ (·.interp! p)) :
    (0 ≤ (c.interp! p).toInt ∧ (c.interp! p).toInt < 4096) ∧
    e = ⟨.instr_sub_addsub_imm, addSubImmWord (sfBit w) 1 0 (ImmShift.bit sh)
      (BitVec.ofInt 12 (c.interp! p).toInt) (regField src1) (regField dst)⟩ := by
  simp only [encode] at he
  split at he
  · exact ⟨‹_›, List.mem_singleton.mp he⟩
  · simp at he

theorem kraken_sub_run [Kraken.Labels] (w : RegWidth) (dst src1 : RegOrSp w) (c : ConstExpr)
    (sh : ImmShift) (s : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, .SUB_e dst src1 (.imm ⟨c, sh⟩)⟩ s p).All post ↔
      post ⟨{ s with
        regs := s.regs.setRegOrSp dst
          (s.regs.getRegOrSp src1 - ExtOrImmReg.interp (w := w) (.imm ⟨c, sh⟩) s.regs p) }, p.upper⟩ :=
  Iff.rfl

/-- `SUB` falls through to `AddImm.addPost`, the post-state of `ADD`'s register-or-`SP` write. -/
theorem arm_sub (e : Enc) (σ : St) (rd : Nat) (v : BitVec 64)
    (hm : e.cls.encodings.any (·.matches e.word) = true)
    (h : (e.cls.run ⟨32, e.word⟩).run { σ with krakenBranched := false } =
      .ok ((), spxPost { σ with krakenBranched := false } rd v)) :
    Arm.run e σ = .ok ((), AddImm.addPost σ rd v) := by
  rw [arm_run_of e σ _ hm h]
  have : (spxPost { σ with krakenBranched := false } rd v).krakenBranched = false := by
    unfold spxPost; split <;> rfl
  rw [ite_eq_right (by rw [this]; exact Bool.false_ne_true)]
  unfold spxPost AddImm.addPost; split <;> rfl

theorem sub_matches [Kraken.Labels] (w : RegWidth) (dst src1 : RegOrSp w) (c : ConstExpr)
    (sh : ImmShift) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨w, .SUB_e dst src1 (.imm ⟨c, sh⟩)⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .SUB_e dst src1 (.imm ⟨c, sh⟩)⟩ e p ∧ CompleteForAnyPC ⟨w, .SUB_e dst src1 (.imm ⟨c, sh⟩)⟩ e p := by
  obtain ⟨hv, rfl⟩ := encode_sub w dst src1 c sh p e he
  have harm : ∀ s σ, Setting s p σ → Arm.run ⟨.instr_sub_addsub_imm, addSubImmWord (sfBit w) 1 0 (ImmShift.bit sh)
      (BitVec.ofInt 12 (c.interp! p).toInt) (regField src1) (regField dst)⟩ σ =
      .ok ((), AddImm.addPost σ (regField dst).toNat
        ((s.regs.getRegOrSp src1 - ExtOrImmReg.interp (w := w) (.imm ⟨c, sh⟩) s.regs p).setWidth 64)) := by
    intro s σ hs
    rw [kimm w c sh s.regs p hv]
    exact arm_sub _ σ _ _ (matches_cls _ _ _ _ _ _ _ _ (.inr (.inl ⟨rfl, rfl, rfl⟩)))
      (sub_cls { σ with krakenBranched := false } (hs.inv.of_fixed rfl) s _ (Branch.rel_kb s _ σ hs.rel) dst src1 sh _)
  refine ⟨fun s σ post hs hk => ?_, fun s σ post hs ha => ?_⟩
  · rw [kraken_sub_run] at hk
    rw [harm s σ hs]
    obtain ⟨hi, hf, hfr⟩ := AddImm.inv_post σ _ _ hs.inv
    exact ⟨hi, hf, hfr, _, AddImm.rel_post s p.lower p.upper σ hs.rel dst _ (by rw [hs.len]; simp), hk⟩
  · rw [harm s σ hs.toSetting] at ha
    rw [kraken_sub_run]
    exact ha _ (AddImm.rel_post s p.lower p.upper σ hs.rel dst _ (by rw [hs.len]; simp))

/-! ## The theorems -/

theorem adds_imm_matches (w : RegWidth) (dst : RegOrZr w) (src1 : RegOrSp w) (c : ConstExpr) (sh : ImmShift) :
    MatchesASLAnyPC ⟨w, .ADDS_e dst src1 (.imm ⟨c, sh⟩)⟩ :=
  ⟨fun _ p e he => (adds_matches w dst src1 c sh p e he).1, fun _ _ p e he => (adds_matches w dst src1 c sh p e he).2⟩

theorem sub_imm_matches (w : RegWidth) (dst src1 : RegOrSp w) (c : ConstExpr) (sh : ImmShift) :
    MatchesASLAnyPC ⟨w, .SUB_e dst src1 (.imm ⟨c, sh⟩)⟩ :=
  ⟨fun _ p e he => (sub_matches w dst src1 c sh p e he).1, fun _ _ p e he => (sub_matches w dst src1 c sh p e he).2⟩

theorem subs_imm_matches (w : RegWidth) (dst : RegOrZr w) (src1 : RegOrSp w) (c : ConstExpr) (sh : ImmShift) :
    MatchesASLAnyPC ⟨w, .SUBS_e dst src1 (.imm ⟨c, sh⟩)⟩ :=
  ⟨fun _ p e he => (subs_matches w dst src1 c sh p e he).1, fun _ _ p e he => (subs_matches w dst src1 c sh p e he).2⟩

end KrakenASL.Proofs.AddSubImm
