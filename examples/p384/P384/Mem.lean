import P384.FieldSpec
import Mathlib.Tactic.LinearCombination
import Kraken.X64.OmniSemantics
import Kraken.X64.Sep
import Kraken.X64.SysV

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512

open Std
open Std.ExtHashMap
open Kraken (WellFormedLayout)
open Kraken.X64.Stack

namespace P384

abbrev Limbs6At (addr : BitVec 64) (x : Limbs6) : DataMem → Prop :=
  Word64At addr x.l0 ⋆
  Word64At (addr + 8#64) x.l1 ⋆
  Word64At (addr + 16#64) x.l2 ⋆
  Word64At (addr + 24#64) x.l3 ⋆
  Word64At (addr + 32#64) x.l4 ⋆
  Word64At (addr + 40#64) x.l5

abbrev LpolyAt (addr : BitVec 64) : DataMem → Prop :=
  Limbs6At addr .Lpoly

abbrev LONE_montAt (addr : BitVec 64) : DataMem → Prop :=
  Limbs6At addr .LONE_mont

def RegLimbs (r : Reg64s) : Limbs6 :=
  ⟨r.r14.toBitVec, r.r15.toBitVec, r.r8.toBitVec,
   r.r9.toBitVec, r.r10.toBitVec, r.r11.toBitVec⟩

namespace InternalCC

abbrev SavedAddRegs (t s : MachineData) : Prop :=
  s.regs.rdi = t.regs.rdi ∧ s.regs.rbp = t.regs.rbp ∧
  s.df = t.df ∧ s.zmms = t.zmms

abbrev SavedSubRegs (t s : MachineData) : Prop :=
  SavedAddRegs t s ∧
  s.regs.rbx = t.regs.rbx ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.r13 = t.regs.r13

abbrev Call (a : Limbs6) (R : DataMem → Prop) (ra : Int64) (t : MachineData) : Prop :=
  a.Canonical ∧ RegLimbs t.regs = a ∧
  (t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ R)

abbrev CallMul (b0Reg : Reg64) (b0 : BitVec 64) (R : DataMem → Prop) (ra : Int64) (t : MachineData) : Prop :=
  t.regs.get64 b0Reg = b0 ∧
  (t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ Owned 48 (t.regs.rsp.toBitVec + 8#64) ⋆ R)

abbrev RetAdd (res : Limbs6) (R : DataMem → Prop) (ra : Int64) (t s : MachineData) : Prop :=
  res.Canonical ∧ RegLimbs s.regs = res ∧
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
  SavedAddRegs t s ∧
  (s.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ R)

abbrev RetSub (res : Limbs6) (R : DataMem → Prop) (ra : Int64) (t s : MachineData) : Prop :=
  res.Canonical ∧ RegLimbs s.regs = res ∧
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
  SavedSubRegs t s ∧
  (s.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ R)

end InternalCC

theorem reserve16_eq (r : BitVec 64) :
    Reserve 16 r = Owned 8 (r - 8#64 - 8#64) ⋆ Owned 8 (r - 8#64) := by
  rw [Reserve, show (16 : Nat) = 8 + 8 from rfl, Owned.split 8 8 _ (by omega)]
  congr 2 <;> bv_omega

theorem word64_to_owned {m : DataMem} {a v : BitVec 64} {R : DataMem → Prop}
    (h : m =⋆ Word64At a v ⋆ R) : m =⋆ Owned 8 a ⋆ R :=
  Owned.intro h (Int.toBytes_length 8 v.toInt)

theorem retcell_to_owned {m : DataMem} {ra : Int64} {a : BitVec 64} {R : DataMem → Prop}
    (h : m =⋆ RetCell ra a ⋆ R) : m =⋆ Owned 8 a ⋆ R :=
  Owned.intro h (Int.toBytes_length 8 ra.toBitVec.toInt)

theorem add64_cf_eq (a b : BitVec 64) :
    let v := a + b
    let cf := (v.unsigned != a.unsigned + b.unsigned)
    (v.toNat : ℤ) + (if cf then (2 ^ 64 : ℤ) else 0) = (a.toNat : ℤ) + (b.toNat : ℤ) := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [BitVec.unsigned, BitVec.toNat_add, bne_iff_ne]
  split_ifs <;> omega

theorem adc64_cf_eq (a b : BitVec 64) (c : Bool) :
    let cb : BitVec 64 := BitVec.ofNat 64 c.toNat
    let v := a + b + cb
    let cf := (v.unsigned != a.unsigned + b.unsigned + (c.toNat : ℤ))
    (v.toNat : ℤ) + (if cf then (2 ^ 64 : ℤ) else 0) =
      (a.toNat : ℤ) + (b.toNat : ℤ) + (if c then 1 else 0) := by
  have ha := a.isLt
  have hb := b.isLt
  cases c <;> simp only [BitVec.unsigned, Bool.toNat_false, Bool.toNat_true,
    BitVec.toNat_add, BitVec.toNat_ofNat, bne_iff_ne, Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> omega

theorem sub64_cf_eq (b a : BitVec 64) :
    let v := b - a
    let cf := (v.unsigned != b.unsigned - a.unsigned)
    (v.toNat : ℤ) - (if cf then (2 ^ 64 : ℤ) else 0) = (b.toNat : ℤ) - (a.toNat : ℤ) := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [BitVec.unsigned, BitVec.toNat_sub, bne_iff_ne]
  split_ifs <;> omega

theorem sbb64_cf_eq (b a : BitVec 64) (c : Bool) :
    let cb : BitVec 64 := BitVec.ofNat 64 c.toNat
    let v := b - a - cb
    let cf := (v.unsigned != b.unsigned - a.unsigned - (c.toNat : ℤ))
    (v.toNat : ℤ) - (if cf then (2 ^ 64 : ℤ) else 0) =
      (b.toNat : ℤ) - (a.toNat : ℤ) - (if c then 1 else 0) := by
  have ha := a.isLt
  have hb := b.isLt
  cases c <;> simp only [BitVec.unsigned, Bool.toNat_false, Bool.toNat_true,
    BitVec.toNat_sub, BitVec.toNat_ofNat, bne_iff_ne, Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> omega

theorem sbb64_self_mask (x : BitVec 64) (c : Bool) :
    x - x - BitVec.ofNat 64 c.toNat = if c then 0xffffffffffffffff#64 else 0#64 := by
  cases c <;> simp

theorem sbb64_bit_zero_cf (c1 b5 : Bool) :
    let v : BitVec 64 := BitVec.ofNat 64 c1.toNat - 0#64 - BitVec.ofNat 64 b5.toNat
    (v.unsigned != (BitVec.ofNat 64 c1.toNat).unsigned - (0#64).unsigned - (b5.toNat : ℤ)) =
      (!c1 && b5) := by
  cases c1 <;> cases b5 <;> decide

theorem ite_pow64 (c : Bool) :
    (if c then (2 ^ 64 : ℤ) else 0) = 2 ^ 64 * (if c then (1 : ℤ) else 0) := by
  cases c <;> decide

private theorem ite_pow384 (c : Bool) :
    (if c then (2 ^ 384 : ℤ) else 0) = 2 ^ 384 * (if c then (1 : ℤ) else 0) := by
  cases c <;> simp

theorem add6_telescope {a b s : Limbs6} {c0 c1 c2 c3 c4 c5 : Bool}
    (h0 : (s.l0.toNat : ℤ) + (if c0 then 2 ^ 64 else 0) = a.l0.toNat + b.l0.toNat)
    (h1 : (s.l1.toNat : ℤ) + (if c1 then 2 ^ 64 else 0) = a.l1.toNat + b.l1.toNat + (if c0 then 1 else 0))
    (h2 : (s.l2.toNat : ℤ) + (if c2 then 2 ^ 64 else 0) = a.l2.toNat + b.l2.toNat + (if c1 then 1 else 0))
    (h3 : (s.l3.toNat : ℤ) + (if c3 then 2 ^ 64 else 0) = a.l3.toNat + b.l3.toNat + (if c2 then 1 else 0))
    (h4 : (s.l4.toNat : ℤ) + (if c4 then 2 ^ 64 else 0) = a.l4.toNat + b.l4.toNat + (if c3 then 1 else 0))
    (h5 : (s.l5.toNat : ℤ) + (if c5 then 2 ^ 64 else 0) = a.l5.toNat + b.l5.toNat + (if c4 then 1 else 0)) :
    (s.toNat : ℤ) + (if c5 then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) + (b.toNat : ℤ) := by
  rw [ite_pow384 c5]
  unfold Limbs6.toNat
  push_cast
  rw [ite_pow64 c0] at h0
  rw [ite_pow64 c1] at h1
  rw [ite_pow64 c2] at h2
  rw [ite_pow64 c3] at h3
  rw [ite_pow64 c4] at h4
  rw [ite_pow64 c5] at h5
  linear_combination h0 + 2 ^ 64 * h1 + 2 ^ 128 * h2 + 2 ^ 192 * h3 + 2 ^ 256 * h4 + 2 ^ 320 * h5

theorem sub6_telescope {a b d : Limbs6} {b0 b1 b2 b3 b4 b5 : Bool}
    (h0 : (d.l0.toNat : ℤ) - (if b0 then 2 ^ 64 else 0) = a.l0.toNat - b.l0.toNat)
    (h1 : (d.l1.toNat : ℤ) - (if b1 then 2 ^ 64 else 0) = a.l1.toNat - b.l1.toNat - (if b0 then 1 else 0))
    (h2 : (d.l2.toNat : ℤ) - (if b2 then 2 ^ 64 else 0) = a.l2.toNat - b.l2.toNat - (if b1 then 1 else 0))
    (h3 : (d.l3.toNat : ℤ) - (if b3 then 2 ^ 64 else 0) = a.l3.toNat - b.l3.toNat - (if b2 then 1 else 0))
    (h4 : (d.l4.toNat : ℤ) - (if b4 then 2 ^ 64 else 0) = a.l4.toNat - b.l4.toNat - (if b3 then 1 else 0))
    (h5 : (d.l5.toNat : ℤ) - (if b5 then 2 ^ 64 else 0) = a.l5.toNat - b.l5.toNat - (if b4 then 1 else 0)) :
    (d.toNat : ℤ) - (if b5 then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) - (b.toNat : ℤ) := by
  rw [ite_pow384 b5]
  unfold Limbs6.toNat
  push_cast
  rw [ite_pow64 b0] at h0
  rw [ite_pow64 b1] at h1
  rw [ite_pow64 b2] at h2
  rw [ite_pow64 b3] at h3
  rw [ite_pow64 b4] at h4
  rw [ite_pow64 b5] at h5
  linear_combination h0 + 2 ^ 64 * h1 + 2 ^ 128 * h2 + 2 ^ 192 * h3 + 2 ^ 256 * h4 + 2 ^ 320 * h5

theorem sub7_of_sub6 {s t : Limbs6} {c1 b5 : Bool}
    (h : (t.toNat : ℤ) - (if b5 then (2 ^ 384 : ℤ) else 0) = (s.toNat : ℤ) - (p : ℤ))
    (hsum : (s.toNat : ℤ) + (if c1 then (2 ^ 384 : ℤ) else 0) < 2 * (p : ℤ)) :
    (t.toNat : ℤ) - (if (!c1 && b5) then (2 ^ 384 : ℤ) else 0) =
      (s.toNat : ℤ) + (if c1 then (2 ^ 384 : ℤ) else 0) - (p : ℤ) := by
  have hpR : p < 2 ^ 384 := p_lt_R
  have ht := t.toNat_lt
  cases c1 <;> cases b5 <;> simp_all <;> omega

end P384
