module

public import Kraken.RISCV.Semantics
public import Kraken.RISCV.Stack
import Kraken.Attribute
public import Kraken.SeparationMem

@[expose] public section

namespace Kraken.RISCV

open Kraken (require_access)
open Std
open Std.ExtHashMap
open List

/-! ## Alignment Automation (`isAligned`) -/

@[simp, grind =]
theorem isAligned_iff_mod {w : Nat} (mw : MemWidth) (addr : BitVec w) :
    isAligned mw addr = true ↔ addr.toNat % mw.bytes = 0 := by
  cases mw with
  | W8 => simp [isAligned, MemWidth.bytes, Nat.mod_one]
  | W16 =>
    simp only [isAligned, MemWidth.bytes, Bool.not_eq_true', BitVec.getLsbD, Nat.testBit_zero,
      decide_eq_false_iff_not]
    omega
  | W32 =>
    simp only [isAligned, MemWidth.bytes, beq_iff_eq]
    constructor
    · intro h
      have h0 := congrArg BitVec.toNat h
      simpa [BitVec.extractLsb'] using h0
    · intro h
      apply BitVec.eq_of_toNat_eq
      simpa [BitVec.extractLsb'] using h
  | W64 =>
    simp only [isAligned, MemWidth.bytes, beq_iff_eq]
    constructor
    · intro h
      have h0 := congrArg BitVec.toNat h
      simpa [BitVec.extractLsb'] using h0
    · intro h
      apply BitVec.eq_of_toNat_eq
      simpa [BitVec.extractLsb'] using h

private theorem dvd_two_pow_of_le (mw : MemWidth) {w : Nat} (hle : mw.bytes ≤ 2 ^ w) :
    mw.bytes ∣ 2 ^ w := by
  cases mw with
  | W8 => exact Nat.one_dvd _
  | W16 =>
    cases w with
    | zero => simp [MemWidth.bytes] at hle
    | succ w' => exact ⟨2 ^ w', by rw [Nat.pow_succ, Nat.mul_comm]⟩
  | W32 =>
    match w with
    | 0 | 1 => simp [MemWidth.bytes] at hle
    | w' + 2 => exact ⟨2 ^ w', by rw [Nat.pow_add, Nat.mul_comm]⟩
  | W64 =>
    match w with
    | 0 | 1 | 2 => simp [MemWidth.bytes] at hle
    | w' + 3 => exact ⟨2 ^ w', by rw [Nat.pow_add, Nat.mul_comm]⟩

@[simp, grind .]
theorem isAligned_add_of_aligned {w : Nat} {mw : MemWidth} {a b : BitVec w}
    (ha : isAligned mw a = true) (hb : isAligned mw b = true) :
    isAligned mw (a + b) = true := by
  rw [isAligned_iff_mod] at ha hb ⊢
  rw [BitVec.toNat_add]
  by_cases hle : mw.bytes ≤ 2 ^ w
  · obtain ⟨k, hk⟩ := dvd_two_pow_of_le mw hle
    rw [hk, Nat.mod_mul_right_mod]
    cases mw <;> dsimp only [MemWidth.bytes] at ha hb ⊢ <;> omega
  · have ha0 : a.toNat = 0 := by
      have := a.isLt; cases mw <;> dsimp only [MemWidth.bytes] at ha hle <;> omega
    have hb0 : b.toNat = 0 := by
      have := b.isLt; cases mw <;> dsimp only [MemWidth.bytes] at hb hle <;> omega
    simp [ha0, hb0]

@[simp, grind .]
theorem isAligned_sub_of_aligned {w : Nat} {mw : MemWidth} {a b : BitVec w}
    (ha : isAligned mw a = true) (hb : isAligned mw b = true) :
    isAligned mw (a - b) = true := by
  rw [isAligned_iff_mod] at ha hb ⊢
  rw [BitVec.toNat_sub]
  by_cases hle : mw.bytes ≤ 2 ^ w
  · obtain ⟨k, hk⟩ := dvd_two_pow_of_le mw hle
    have hlt := b.isLt
    rw [hk, Nat.mod_mul_right_mod]
    cases mw <;> dsimp only [MemWidth.bytes] at ha hb ⊢ <;> omega
  · have ha0 : a.toNat = 0 := by
      have := a.isLt; cases mw <;> dsimp only [MemWidth.bytes] at ha hle <;> omega
    have hb0 : b.toNat = 0 := by
      have := b.isLt; cases mw <;> dsimp only [MemWidth.bytes] at hb hle <;> omega
    simp [ha0, hb0]

@[simp, grind .]
theorem isAligned_of_entryAligned {w : Nat} {t : MachineData w} (mw : MemWidth)
    (h : Stack.EntryAligned t) :
    isAligned mw (t.regs.get .sp) = true := by
  rw [isAligned_iff_mod]
  dsimp only [Stack.EntryAligned] at h
  cases mw <;> dsimp only [MemWidth.bytes] <;> omega

/-! ## Separation-Logic Memory Lemmas -/

theorem store_sep {w : Nat} (s : MachineData w) (addr : BitVec w) (mw : MemWidth) (v : mw.type)
    (ret : MachineData w → Effects w)
    (bs : List UInt8) (R : Mem w → Prop)
    (h_mem : s.dmem =⋆ Eq (bs.At addr) ⋆ R)
    (h_len : bs.length = mw.bytes)
    (h_align : isAligned mw addr = true)
    (h_w : mw.bytes ≤ 2 ^ w) :
    have mem' := Mem.storeInt s.dmem addr mw.bytes v.toInt
    MachineData.store s addr v ret =
      require_access .require_write_access addr (BitVec.ofNat w mw.bytes) (fun _ =>
        ret { s with dmem := mem' }) := by
  have h_load : Mem.loadInt s.dmem addr mw.bytes = some (Int.ofBytes bs) :=
    Mem.loadInt_sep bs addr mw.bytes R s.dmem h_mem h_len h_w
  simp only [MachineData.store, h_align, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h_load]

theorem load_sep {w : Nat} (s : MachineData w) (addr : BitVec w) (mw : MemWidth)
    (ret : mw.type → MachineData w → Effects w)
    (bs : List UInt8) (R : Mem w → Prop)
    (h_mem : s.dmem =⋆ Eq (bs.At addr) ⋆ R)
    (h_len : bs.length = mw.bytes)
    (h_align : isAligned mw addr = true)
    (h_w : mw.bytes ≤ 2 ^ w) :
    MachineData.load s addr mw ret =
      require_access .require_read_access addr (BitVec.ofNat w mw.bytes) (fun _ =>
        ret (.ofInt mw.bits (Int.ofBytes bs)) s) := by
  simp only [MachineData.load, h_align, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Mem.loadInt_sep bs addr mw.bytes R s.dmem h_mem h_len h_w]

@[kspec]
theorem store_sep32 (s : MachineData 32) (addr : BitVec 32) (mw : MemWidth) (v : mw.type)
    (ret : MachineData 32 → Effects 32)
    (bs : List UInt8) (R : Mem 32 → Prop)
    (h_mem : s.dmem =⋆ Eq (bs.At addr) ⋆ R)
    (h_len : bs.length = mw.bytes)
    (h_align : isAligned mw addr = true) :
    have mem' := Mem.storeInt s.dmem addr mw.bytes v.toInt
    MachineData.store s addr v ret =
      require_access .require_write_access addr (BitVec.ofNat 32 mw.bytes) (fun _ =>
        ret { s with dmem := mem' }) :=
  store_sep s addr mw v ret bs R h_mem h_len h_align (by cases mw <;> decide)

@[kspec]
theorem store_sep64 (s : MachineData 64) (addr : BitVec 64) (mw : MemWidth) (v : mw.type)
    (ret : MachineData 64 → Effects 64)
    (bs : List UInt8) (R : Mem 64 → Prop)
    (h_mem : s.dmem =⋆ Eq (bs.At addr) ⋆ R)
    (h_len : bs.length = mw.bytes)
    (h_align : isAligned mw addr = true) :
    have mem' := Mem.storeInt s.dmem addr mw.bytes v.toInt
    MachineData.store s addr v ret =
      require_access .require_write_access addr (BitVec.ofNat 64 mw.bytes) (fun _ =>
        ret { s with dmem := mem' }) :=
  store_sep s addr mw v ret bs R h_mem h_len h_align (by cases mw <;> decide)

@[kspec]
theorem load_sep32 (s : MachineData 32) (addr : BitVec 32) (mw : MemWidth)
    (ret : mw.type → MachineData 32 → Effects 32)
    (bs : List UInt8) (R : Mem 32 → Prop)
    (h_mem : s.dmem =⋆ Eq (bs.At addr) ⋆ R)
    (h_len : bs.length = mw.bytes)
    (h_align : isAligned mw addr = true) :
    MachineData.load s addr mw ret =
      require_access .require_read_access addr (BitVec.ofNat 32 mw.bytes) (fun _ =>
        ret (.ofInt mw.bits (Int.ofBytes bs)) s) :=
  load_sep s addr mw ret bs R h_mem h_len h_align (by cases mw <;> decide)

@[kspec]
theorem load_sep64 (s : MachineData 64) (addr : BitVec 64) (mw : MemWidth)
    (ret : mw.type → MachineData 64 → Effects 64)
    (bs : List UInt8) (R : Mem 64 → Prop)
    (h_mem : s.dmem =⋆ Eq (bs.At addr) ⋆ R)
    (h_len : bs.length = mw.bytes)
    (h_align : isAligned mw addr = true) :
    MachineData.load s addr mw ret =
      require_access .require_read_access addr (BitVec.ofNat 64 mw.bytes) (fun _ =>
        ret (.ofInt mw.bits (Int.ofBytes bs)) s) :=
  load_sep s addr mw ret bs R h_mem h_len h_align (by cases mw <;> decide)

/-- Byte-store specialization of `store_sep`: byte accesses are always aligned and fit in any
address width `w`, requiring neither an alignment nor a width side condition. -/
theorem store_sep_byte {w : Nat} (s : MachineData w) (addr : BitVec w) (v : BitVec 8)
    (ret : MachineData w → Effects w)
    (bs : List UInt8) (R : Mem w → Prop)
    (h_mem : s.dmem =⋆ Eq (bs.At addr) ⋆ R)
    (h_len : bs.length = 1) :
    have mem' := Mem.storeInt s.dmem addr 1 v.toInt
    MachineData.store s addr (mw := .W8) v ret =
      require_access .require_write_access addr (BitVec.ofNat w 1) (fun _ =>
        ret { s with dmem := mem' }) :=
  store_sep s addr .W8 v ret bs R h_mem h_len rfl Nat.one_le_two_pow

/-- Byte-load specialization of `load_sep`: byte accesses are always aligned and fit in any
address width `w`, requiring neither an alignment nor a width side condition. -/
theorem load_sep_byte {w : Nat} (s : MachineData w) (addr : BitVec w)
    (ret : BitVec 8 → MachineData w → Effects w)
    (bs : List UInt8) (R : Mem w → Prop)
    (h_mem : s.dmem =⋆ Eq (bs.At addr) ⋆ R)
    (h_len : bs.length = 1) :
    MachineData.load s addr .W8 ret =
      require_access .require_read_access addr (BitVec.ofNat w 1) (fun _ =>
        ret (.ofInt 8 (Int.ofBytes bs)) s) :=
  load_sep s addr .W8 ret bs R h_mem h_len rfl Nat.one_le_two_pow

end Kraken.RISCV
