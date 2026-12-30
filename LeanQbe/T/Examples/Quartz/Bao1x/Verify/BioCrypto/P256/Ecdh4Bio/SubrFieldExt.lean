/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SLRun
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256FieldMath

/-!
# Alias-Safe `fe_cneg_p` & `fe_dbl` Subroutines (`Ecdh4Bio.SubrFieldExt`)

Zero-Kraken-signature `CoreObsIoExec` proofs via `SLRun` for the two alias-safe straight-line
P-256 field routines not already covered by `SubrField`:
1. `feCnegP_exec` (`c1@0x06a8`, `c2@0x0338`): `out = neg ? (p256 - x) : x`, alias-safe (`out = x`
   or disjoint), preserving all registers outside `[.s0, .a2, .a3, .a4, .a5]`.
2. `feDbl_exec` (`c0@0x0604`, `c1@0x05f4`): `out ≡ 2 * x (mod p256)`, `out < 2^256`, alias-safe
   (`out = x` or disjoint), preserving all registers outside
   `[.tp, .t0, .t1, .s0, .s1, .a2, .a3, .a4, .a5]`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr
open LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath (p256)

@[expose] public section

/-! ## 1. Shared 8-Limb Memory & BitVec Arithmetic Helpers -/

/-- Alias-safe address condition for 8-word field operations (`out = x` or disjoint 8-word slots).
-/
def Fe8AliasOrDisj (outPtr xPtr : BitVec 32) : Prop :=
  outPtr = xPtr ∨
  outPtr.toNat / 4 + 8 ≤ xPtr.toNat / 4 ∨
  xPtr.toNat / 4 + 8 ≤ outPtr.toNat / 4

theorem writeWord_readWord_ne_off (im : Imem) {a b : BitVec 32} {v : BitVec 32}
    (ha : a.toNat < 0x1000) (hb : b.toNat < 0x1000) (hne : a.toNat / 4 ≠ b.toNat / 4) :
    (im.writeWord (a.extractLsb' 2 10) v).readWord (b.extractLsb' 2 10) =
      im.readWord (b.extractLsb' 2 10) := by
  rw [extractLsb_wordIdx ha, extractLsb_wordIdx hb]
  apply imemReadWord_writeWord_ne
  intro h
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at h1
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  exact hne h1

theorem isCoreStackAddr_off {cid : CoreId} {base : BitVec 32} {k : Nat}
    (hstk : isCoreStackAddr cid base) (hfit : base.toNat + 4 * (k + 1) ≤ 0x1000) :
    isCoreStackAddr cid (base + BitVec.ofNat 32 (4 * k)) := by
  have ht := bv32_add_const_toNat (a := base) (k := 4 * k) (by omega)
  exact ⟨by have := hstk.1; omega, by omega, by have := hstk.2.2; omega⟩

theorem isLocalWordAddr_off {base : BitVec 32} {k : Nat}
    (hal : isLocalWordAddr base) (hfit : base.toNat + 4 * (k + 1) ≤ 0x1000) :
    isLocalWordAddr (base + BitVec.ofNat 32 (4 * k)) := by
  have ht := bv32_add_const_toNat (a := base) (k := 4 * k) (by omega)
  exact ⟨by omega, by have := hal.2; omega⟩

theorem fe8AliasOrDisj_ne {outPtr xPtr : BitVec 32} {i j : Nat}
    (h : Fe8AliasOrDisj outPtr xPtr) (ho : outPtr.toNat % 4 = 0) (hx : xPtr.toNat % 4 = 0)
    (hof : outPtr.toNat + 32 ≤ 0x1000) (hxf : xPtr.toNat + 32 ≤ 0x1000)
    (hi : i < 8) (hj : j < 8) (hij : i ≠ j) :
    (outPtr + BitVec.ofNat 32 (4 * i)).toNat / 4 ≠ (xPtr + BitVec.ofNat 32 (4 * j)).toNat / 4 := by
  have h1 := bv32_add_const_toNat (a := outPtr) (k := 4 * i) (by omega)
  have h2 := bv32_add_const_toNat (a := xPtr) (k := 4 * j) (by omega)
  rcases h with rfl | h12 | h21 <;> omega

/-- Sequential write of 8 words `(r0..r7)` at `base + 0..28`. -/
def imemWrite8 (im : Imem) (base : BitVec 32) (r0 r1 r2 r3 r4 r5 r6 r7 : BitVec 32) : Imem :=
  (((((((im.writeWord (base.extractLsb' 2 10) r0)
    |>.writeWord ((base + 4#32).extractLsb' 2 10) r1)
    |>.writeWord ((base + 8#32).extractLsb' 2 10) r2)
    |>.writeWord ((base + 12#32).extractLsb' 2 10) r3)
    |>.writeWord ((base + 16#32).extractLsb' 2 10) r4)
    |>.writeWord ((base + 20#32).extractLsb' 2 10) r5)
    |>.writeWord ((base + 24#32).extractLsb' 2 10) r6)
    |>.writeWord ((base + 28#32).extractLsb' 2 10) r7

theorem imemWrite8_agreeOutside (im : Imem) {base : BitVec 32}
    (hal : base.toNat % 4 = 0) (hfit : base.toNat + 32 ≤ 0x1000)
    (r0 r1 r2 r3 r4 r5 r6 r7 : BitVec 32) :
    imemAgreeOutside im (imemWrite8 im base r0 r1 r2 r3 r4 r5 r6 r7)
      (base.toNat / 4) (base.toNat / 4 + 8) := by
  have step : ∀ (imA : Imem) (k : Nat) (v : BitVec 32), k < 8 →
      imemAgreeOutside imA (imA.writeWord ((base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) v)
        (base.toNat / 4) (base.toNat / 4 + 8) := fun imA k v hk => by
    have ht := bv32_add_const_toNat (a := base) (k := 4 * k) (by omega)
    exact imemAgreeOutside_writeWord_in (by omega) (by omega)
  have step0 : imemAgreeOutside im (im.writeWord (base.extractLsb' 2 10) r0)
      (base.toNat / 4) (base.toNat / 4 + 8) :=
    imemAgreeOutside_writeWord_in (by omega) (by omega)
  unfold imemWrite8
  exact imemAgreeOutside_trans' step0 <|
    imemAgreeOutside_trans' (step _ 1 r1 (by decide)) <|
    imemAgreeOutside_trans' (step _ 2 r2 (by decide)) <|
    imemAgreeOutside_trans' (step _ 3 r3 (by decide)) <|
    imemAgreeOutside_trans' (step _ 4 r4 (by decide)) <|
    imemAgreeOutside_trans' (step _ 5 r5 (by decide)) <|
    imemAgreeOutside_trans' (step _ 6 r6 (by decide)) (step _ 7 r7 (by decide))

theorem imemReadFe8_write8 (im : Imem) {base : BitVec 32}
    (hal : base.toNat % 4 = 0) (hfit : base.toNat + 32 ≤ 0x1000)
    (r0 r1 r2 r3 r4 r5 r6 r7 : BitVec 32) :
    imemReadFe8 (imemWrite8 im base r0 r1 r2 r3 r4 r5 r6 r7) base =
      ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ := by
  have hr : ∀ (k : Nat), k < 8 →
      (imemWrite8 im base r0 r1 r2 r3 r4 r5 r6 r7).readWord
        (BitVec.ofNat 10 ((base + BitVec.ofNat 32 (4 * k)).toNat / 4)) =
      match k with
      | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3
      | 4 => r4 | 5 => r5 | 6 => r6 | _ => r7 := by
    intro k hk
    have hlt : ∀ j : Nat, j < 8 → (base + BitVec.ofNat 32 (4 * j)).toNat < 0x1000 := fun j hj => by
      have := bv32_add_const_toNat (a := base) (k := 4 * j) (by omega); omega
    have hne : ∀ j : Nat, j < 8 → j ≠ k →
        BitVec.ofNat 10 ((base + BitVec.ofNat 32 (4 * j)).toNat / 4) ≠
        BitVec.ofNat 10 ((base + BitVec.ofNat 32 (4 * k)).toNat / 4) := fun j hj hjk h => by
      have h1 := congrArg BitVec.toNat h
      have hjT := bv32_add_const_toNat (a := base) (k := 4 * j) (by omega)
      have hkT := bv32_add_const_toNat (a := base) (k := 4 * k) (by omega)
      simp only [BitVec.toNat_ofNat] at h1
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      omega
    unfold imemWrite8
    rw [extractLsb_wordIdx (hlt 7 (by decide)), extractLsb_wordIdx (hlt 6 (by decide)),
      extractLsb_wordIdx (hlt 5 (by decide)), extractLsb_wordIdx (hlt 4 (by decide)),
      extractLsb_wordIdx (hlt 3 (by decide)), extractLsb_wordIdx (hlt 2 (by decide)),
      extractLsb_wordIdx (hlt 1 (by decide)), extractLsb_wordIdx (by omega : base.toNat < 0x1000)]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · repeat rw [imemReadWord_writeWord_ne _ (hne _ (by decide) (by decide))]
      simp only [Nat.mul_zero, BitVec.add_zero]
      exact imemReadWord_writeWord_same _ _ _
    · repeat rw [imemReadWord_writeWord_ne _ (hne _ (by decide) (by decide))]
      exact imemReadWord_writeWord_same _ _ _
    · repeat rw [imemReadWord_writeWord_ne _ (hne _ (by decide) (by decide))]
      exact imemReadWord_writeWord_same _ _ _
    · repeat rw [imemReadWord_writeWord_ne _ (hne _ (by decide) (by decide))]
      exact imemReadWord_writeWord_same _ _ _
    · repeat rw [imemReadWord_writeWord_ne _ (hne _ (by decide) (by decide))]
      exact imemReadWord_writeWord_same _ _ _
    · repeat rw [imemReadWord_writeWord_ne _ (hne _ (by decide) (by decide))]
      exact imemReadWord_writeWord_same _ _ _
    · rw [imemReadWord_writeWord_ne _ (hne 7 (by decide) (by decide))]
      exact imemReadWord_writeWord_same _ _ _
    · exact imemReadWord_writeWord_same _ _ _
  have h0 : (imemWrite8 im base r0 r1 r2 r3 r4 r5 r6 r7).readWord
      (BitVec.ofNat 10 (base.toNat / 4)) = r0 := by
    simpa only [Nat.mul_zero, BitVec.add_zero] using hr 0 (by decide)
  have h1 := hr 1 (by decide); have h2 := hr 2 (by decide); have h3 := hr 3 (by decide)
  have h4 := hr 4 (by decide); have h5 := hr 5 (by decide); have h6 := hr 6 (by decide)
  have h7 := hr 7 (by decide)
  unfold imemReadFe8
  simp only [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem fe8_limb_read (im : Imem) {base : BitVec 32} {k : Nat}
    (hfit : base.toNat + 32 ≤ 0x1000) (hk : k < 8) :
    im.readWord ((base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
      match k with
      | 0 => (imemReadFe8 im base).l0 | 1 => (imemReadFe8 im base).l1
      | 2 => (imemReadFe8 im base).l2 | 3 => (imemReadFe8 im base).l3
      | 4 => (imemReadFe8 im base).l4 | 5 => (imemReadFe8 im base).l5
      | 6 => (imemReadFe8 im base).l6 | _ => (imemReadFe8 im base).l7 := by
  have ht := bv32_add_const_toNat (a := base) (k := 4 * k) (by omega)
  rw [extractLsb_wordIdx (by omega)]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Nat.mul_zero, BitVec.add_zero]; rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

private theorem bv32_xor_allones_toNat (x : BitVec 32) :
    (x ^^^ 0xffffffff#32).toNat = 2 ^ 32 - 1 - x.toNat := by
  have h1 : x ^^^ 0xffffffff#32 = ~~~x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hff : (0xffffffff#32 : BitVec 32).getLsbD i = true := by
      have : ∀ k : Fin 32, (0xffffffff#32 : BitVec 32).getLsbD k.val = true := by decide
      exact this ⟨i, hi⟩
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, hff, decide_true, Bool.true_and]
    cases x.getLsbD i <;> rfl
  rw [h1, BitVec.toNat_not]

private theorem bv32_ushiftRight_toNat (x : BitVec 32) (n : Nat) :
    (x.ushiftRight n).toNat = x.toNat / 2 ^ n := by
  change (x >>> n).toNat = x.toNat / 2 ^ n
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv32_shift_pair_toNat (x : BitVec 32) :
    (x <<< 1).toNat + 2 ^ 32 * (x.ushiftRight 31).toNat = 2 * x.toNat := by
  have h1 : (x <<< 1).toNat = (x.toNat * 2) % 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
  have h2 := bv32_ushiftRight_toNat x 31
  have hlt := x.isLt
  omega

private theorem bv32_shl1_or_bit_toNat (x b : BitVec 32) (hb : b.toNat ≤ 1) :
    ((x <<< 1) ||| b).toNat = (x <<< 1).toNat + b.toNat := by
  have h1 : (x <<< 1).toNat % 2 = 0 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]; omega
  rw [BitVec.toNat_or]
  rcases (by omega : b.toNat = 0 ∨ b.toNat = 1) with h0 | h1b
  · rw [h0, Nat.or_zero, Nat.add_zero]
  · rw [h1b]
    have hlo : ∀ m : Nat, (2 * m) ||| 1 = 2 * m + 1 := fun m => by
      apply Nat.eq_of_testBit_eq; intro i
      cases i with
      | zero =>
        rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
        have hm0 : (2 * m) % 2 = 0 := by omega
        have hm1 : (2 * m + 1) % 2 = 1 := by omega
        rw [hm0, hm1]; rfl
      | succ k =>
        have h1z : Nat.testBit 1 (k + 1) = false :=
          Nat.testBit_lt_two_pow (by have : 2 ^ (k + 1) ≥ 2 := Nat.le_self_pow (by omega) 2; omega)
        rw [Nat.testBit_or, h1z, Bool.or_false, Nat.testBit_succ, Nat.testBit_succ,
          show (2 * m + 1) / 2 = m by omega, show (2 * m) / 2 = m by omega]
    have hmod : (x <<< 1).toNat = 2 * ((x <<< 1).toNat / 2) := by omega
    rw [hmod, hlo]

private theorem bv32_ult_toNat (a b : BitVec 32) :
    (if a.ult b then 1#32 else 0#32).toNat = if a.toNat < b.toNat then 1 else 0 := by
  unfold BitVec.ult
  by_cases h : a.toNat < b.toNat
  · simp [h]
  · simp [h]

private theorem bv32_ult_le1 (a b : BitVec 32) :
    (if a.ult b then 1#32 else 0#32).toNat ≤ 1 := by
  rw [bv32_ult_toNat]; split <;> decide

private theorem bv32_add_carry_eq (a b : BitVec 32) :
    (a + b).toNat + 2 ^ 32 * (if (a + b).ult b then 1#32 else 0#32).toNat = a.toNat + b.toNat := by
  rw [bv32_ult_toNat, BitVec.toNat_add]
  have ha := a.isLt; have hb := b.isLt
  by_cases h : a.toNat + b.toNat < 2 ^ 32
  · rw [Nat.mod_eq_of_lt h, ite_eq_right_iff.mpr (by omega)]; omega
  · have hmod : (a.toNat + b.toNat) % 2 ^ 32 = a.toNat + b.toNat - 2 ^ 32 := by omega
    rw [hmod, ite_eq_left_iff.mpr (by omega)]; omega

private theorem bv32_sub_borrow_eq (a b : BitVec 32) :
    (a - b).toNat + b.toNat = a.toNat + 2 ^ 32 * (if a.ult b then 1#32 else 0#32).toNat := by
  rw [bv32_ult_toNat, BitVec.toNat_sub]
  have ha := a.isLt; have hb := b.isLt
  by_cases h : a.toNat < b.toNat
  · simp only [h, ↓reduceIte]; omega
  · simp only [h, ↓reduceIte]; omega

private theorem fe8_val_eq (x : Fe8) :
    x.val = x.l0.toNat + 2 ^ 32 * x.l1.toNat + 2 ^ 64 * x.l2.toNat + 2 ^ 96 * x.l3.toNat +
      2 ^ 128 * x.l4.toNat + 2 ^ 160 * x.l5.toNat + 2 ^ 192 * x.l6.toNat + 2 ^ 224 *
        x.l7.toNat := by
  unfold Fe8.val; omega

/-! ## 2. Alias-Safe `fe_cneg_p` (`c1@0x06a8`, `c2@0x0338`) -/

def feCnegPBlock1 (basePc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(basePc,      .bin .sub .s0 .x0 .a2, 4),
   (basePc + 4,  .lw .a3 .a1 0, 2),  (basePc + 6,  .bin .xor .a3 .a3 .s0, 2),
     (basePc + 8,  .sw .a3 .a0 0, 2),
   (basePc + 10, .lw .a3 .a1 4, 2),  (basePc + 12, .bin .xor .a3 .a3 .s0, 2),
     (basePc + 14, .sw .a3 .a0 4, 2),
   (basePc + 16, .lw .a3 .a1 8, 2),  (basePc + 18, .bin .xor .a3 .a3 .s0, 2),
     (basePc + 20, .sw .a3 .a0 8, 2),
   (basePc + 22, .lw .a3 .a1 12, 2), (basePc + 24, .bin .xor .a3 .a3 .s0, 2),
   (basePc + 26, .bin .add .a3 .a3 .a2, 2), (basePc + 28, .sw .a3 .a0 12, 2)]

def feCnegPBlock2 (basePc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(basePc + 30, .lw .a5 .a1 16, 2), (basePc + 32, .bin .sltu .a4 .a3 .a2, 4),
   (basePc + 36, .bin .xor .a5 .a5 .s0, 2), (basePc + 38, .bin .add .a5 .a5 .a4, 2),
   (basePc + 40, .sw .a5 .a0 16, 2),
   (basePc + 42, .lw .a3 .a1 20, 2), (basePc + 44, .bin .sltu .a4 .a5 .a4, 4),
   (basePc + 48, .bin .xor .a3 .a3 .s0, 2), (basePc + 50, .bin .add .a3 .a3 .a4, 2),
   (basePc + 52, .sw .a3 .a0 20, 2)]

noncomputable def feCnegPBlock3 (basePc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(basePc + 54, .lw .a5 .a1 24, 2), (basePc + 56, .bin .sltu .a4 .a3 .a4, 4),
   (basePc + 60, .bin .add .a4 .a4 .a2, 2), (basePc + 62, .bin .xor .a5 .a5 .s0, 2),
   (basePc + 64, .bin .add .a5 .a5 .a4, 2), (basePc + 66, .sw .a5 .a0 24, 2),
   (basePc + 68, .bin .sltu .a4 .a5 .a4, 4), (basePc + 72, .lw .a3 .a1 28, 2),
   (basePc + 74, .bin .sub .a2 .a2 .a4, 2), (basePc + 76, .bin .xor .a3 .a3 .s0, 2),
   (basePc + 78, .bin .sub .a3 .a3 .a2, 2), (basePc + 80, .sw .a3 .a0 28, 2)]

abbrev FeCnegPCert (cid : CoreId) (basePc : Nat) : Prop :=
  decodeSLBlock4 cid basePc 14 = some (feCnegPBlock1 basePc) ∧
  decodeSLBlock4 cid (basePc + 30) 10 = some (feCnegPBlock2 basePc) ∧
  decodeSLBlock4 cid (basePc + 54) 12 = some (feCnegPBlock3 basePc) ∧
  checkRetAt cid (basePc + 82) 2 = true

def feCnegPTrace1 (basePc : Nat) (outPtr xPtr : BitVec 32) : List CoreStepSpec :=
  [(BitVec.ofNat 32 basePc, none, .pure),
   (BitVec.ofNat 32 (basePc + 4),  some (false, xPtr, 4), .pure),
   (BitVec.ofNat 32 (basePc + 6),  none, .pure),
   (BitVec.ofNat 32 (basePc + 8),  some (true, outPtr, 4), .pure),
   (BitVec.ofNat 32 (basePc + 10), some (false, xPtr + 4#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 12), none, .pure),
   (BitVec.ofNat 32 (basePc + 14), some (true, outPtr + 4#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 16), some (false, xPtr + 8#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 18), none, .pure),
   (BitVec.ofNat 32 (basePc + 20), some (true, outPtr + 8#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 22), some (false, xPtr + 12#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 24), none, .pure),
   (BitVec.ofNat 32 (basePc + 26), none, .pure),
   (BitVec.ofNat 32 (basePc + 28), some (true, outPtr + 12#32, 4), .pure)]

def feCnegPTrace2 (basePc : Nat) (outPtr xPtr : BitVec 32) : List CoreStepSpec :=
  [(BitVec.ofNat 32 (basePc + 30), some (false, xPtr + 16#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 32), none, .pure),
   (BitVec.ofNat 32 (basePc + 36), none, .pure),
   (BitVec.ofNat 32 (basePc + 38), none, .pure),
   (BitVec.ofNat 32 (basePc + 40), some (true, outPtr + 16#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 42), some (false, xPtr + 20#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 44), none, .pure),
   (BitVec.ofNat 32 (basePc + 48), none, .pure),
   (BitVec.ofNat 32 (basePc + 50), none, .pure),
   (BitVec.ofNat 32 (basePc + 52), some (true, outPtr + 20#32, 4), .pure)]

def feCnegPTrace3 (basePc : Nat) (outPtr xPtr : BitVec 32) : List CoreStepSpec :=
  [(BitVec.ofNat 32 (basePc + 54), some (false, xPtr + 24#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 56), none, .pure),
   (BitVec.ofNat 32 (basePc + 60), none, .pure),
   (BitVec.ofNat 32 (basePc + 62), none, .pure),
   (BitVec.ofNat 32 (basePc + 64), none, .pure),
   (BitVec.ofNat 32 (basePc + 66), some (true, outPtr + 24#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 68), none, .pure),
   (BitVec.ofNat 32 (basePc + 72), some (false, xPtr + 28#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 74), none, .pure),
   (BitVec.ofNat 32 (basePc + 76), none, .pure),
   (BitVec.ofNat 32 (basePc + 78), none, .pure),
   (BitVec.ofNat 32 (basePc + 80), some (true, outPtr + 28#32, 4), .pure)]

def feCnegPTrace (basePc : Nat) (outPtr xPtr : BitVec 32) : List CoreStepSpec :=
  feCnegPTrace1 basePc outPtr xPtr ++ feCnegPTrace2 basePc outPtr xPtr ++
  feCnegPTrace3 basePc outPtr xPtr ++ [(BitVec.ofNat 32 (basePc + 82), none, .pure)]

private theorem horner_add_int (B a b c d : Int) :
    (a + B * b) + (c + B * d) = (a + c) + B * (b + d) := by grind

private theorem horner_step_int (B a b c d e : Int) (h1 : a + B * c = d) (h2 : b = e + c) :
    a + B * b = d + B * e := by grind

private theorem horner_cneg_poly (X : Int) :
    (X - 1) + X * ((X - 1) + X *
      ((X - 1) + X * (X + X * (X - 1 + X * (X - 1 + X * (X + X * (X - 2))))))) =
    (X - 1) + X * ((X - 1) + X *
      ((X - 1) + X * (0 + X * (0 + X * (0 + X * (1 + X * (X - 1))))))) := by
  have hinner : X + X * (X - 1 + X * (X - 1 + X * (X + X * (X - 2)))) =
      0 + X * (0 + X * (0 + X * (1 + X * (X - 1)))) := by
    have h2 : ∀ a : Int, a * 2 = a + a := fun a => by omega
    simp only [Int.mul_add, Int.mul_sub, Int.mul_one, Int.zero_add, h2]
    omega
  rw [hinner]

private theorem horner_p256_eq :
    ((p256 : Nat) : Int) =
    let B : Int := 2 ^ 32
    (B - 1) + B * ((B - 1) + B *
      ((B - 1) + B * (0 + B * (0 + B * (0 + B * (1 + B * (B - 1))))))) := by
  decide

private theorem fe8_val_horner_int (x0 x1 x2 x3 x4 x5 x6 x7 : Nat) :
    ((x0 + 2 ^ 32 * x1 + 2 ^ 64 * x2 + 2 ^ 96 * x3 +
      2 ^ 128 * x4 + 2 ^ 160 * x5 + 2 ^ 192 * x6 + 2 ^ 224 * x7 : Nat) : Int) =
    let B : Int := 2 ^ 32
    (x0 : Int) + B * ((x1 : Int) + B * ((x2 : Int) + B * ((x3 : Int) +
      B * ((x4 : Int) + B * ((x5 : Int) + B * ((x6 : Int) + B * (x7 : Int))))))) := by
  simp only [Int.natCast_add, Int.natCast_mul]
  have h0 : ((2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) := rfl
  have h1 : ((2 ^ 64 : Nat) : Int) = (2 ^ 32 : Int) * (2 ^ 32 : Int) := by decide
  have h2 : ((2 ^ 96 : Nat) : Int) = (2 ^ 32 : Int) * ((2 ^ 32 : Int) * (2 ^ 32 : Int)) := by decide
  have h3 : ((2 ^ 128 : Nat) : Int) = (2 ^ 32 : Int) *
    ((2 ^ 32 : Int) * ((2 ^ 32 : Int) * (2 ^ 32 : Int))) := by decide
  have h4 : ((2 ^ 160 : Nat) : Int) = (2 ^ 32 : Int) *
    ((2 ^ 32 : Int) * ((2 ^ 32 : Int) * ((2 ^ 32 : Int) * (2 ^ 32 : Int)))) := by decide
  have h5 : ((2 ^ 192 : Nat) : Int) = (2 ^ 32 : Int) *
    ((2 ^ 32 : Int) * ((2 ^ 32 : Int) * ((2 ^ 32 : Int) * ((2 ^ 32 : Int) * (2 ^ 32 : Int))))) := by
      decide
  have h6 : ((2 ^ 224 : Nat) : Int) = (2 ^ 32 : Int) *
    ((2 ^ 32 : Int) *
      ((2 ^ 32 : Int) *
        ((2 ^ 32 : Int) * ((2 ^ 32 : Int) * ((2 ^ 32 : Int) * (2 ^ 32 : Int)))))) := by decide
  rw [h0, h1, h2, h3, h4, h5, h6]
  simp only [Int.mul_add, Int.mul_assoc, Int.add_assoc]

private theorem feCnegP_arith_sym
    (B x0 x1 x2 x3 x4 x5 x6 x7 r0 r1 r2 r3 r4 r5 r6 r7 c4 c5 c5o c7 b7 n7 : Int)
    (hs0 : r0 + x0 = B - 1) (hs1 : r1 + x1 = B - 1) (hs2 : r2 + x2 = B - 1)
    (hs3 : (r3 + x3) + B * c4 = B) (hs4 : (r4 + x4) + B * c5 = B - 1 + c4)
    (hs5 : (r5 + x5) + B * c5o = B - 1 + c5) (hs6 : (r6 + x6) + B * c7 = B + c5o)
    (hs7 : n7 + x7 = B - 1) (hb7 : b7 = 1 - c7) (hr7 : r7 + b7 = n7) :
    (r0 + B * (r1 + B * (r2 + B * (r3 + B * (r4 + B * (r5 + B * (r6 + B * r7))))))) +
    (x0 + B * (x1 + B * (x2 + B * (x3 + B * (x4 + B * (x5 + B * (x6 + B * x7))))))) =
    (B - 1) + B * ((B - 1) + B *
      ((B - 1) + B * (0 + B * (0 + B * (0 + B * (1 + B * (B - 1))))))) := by
  have h7 : r7 + x7 = (B - 2) + c7 := by omega
  have h6 := horner_step_int B (r6 + x6) (r7 + x7) c7 (B + c5o) (B - 2) hs6 h7
  have h5 := horner_step_int B (r5 + x5) (r6 + x6 + B * (r7 + x7))
    c5o (B - 1 + c5) (B + B * (B - 2)) hs5 (by rw [h6, Int.add_right_comm])
  have h4 := horner_step_int B (r4 + x4) (r5 + x5 + B * (r6 + x6 + B * (r7 + x7)))
    c5 (B - 1 + c4) (B - 1 + B * (B + B * (B - 2))) hs4 (by rw [h5, Int.add_right_comm])
  have h3 := horner_step_int B (r3 + x3) (r4 + x4 + B * (r5 + x5 + B * (r6 + x6 + B * (r7 + x7))))
    c4 B (B - 1 + B * (B - 1 + B * (B + B * (B - 2)))) hs3 (by rw [h4, Int.add_right_comm])
  rw [horner_add_int, horner_add_int, horner_add_int, horner_add_int,
    horner_add_int, horner_add_int, horner_add_int, h3, hs2, hs1, hs0]
  exact horner_cneg_poly B

private theorem feCnegP_lo4_sym (B x3 x4 x5 x6 r3 r4 r5 r6 c4 c5 c5o : Int)
    (hs3 : (r3 + x3) + B * c4 = B) (hs4 : (r4 + x4) + B * c5 = B - 1 + c4)
    (hs5 : (r5 + x5) + B * c5o = B - 1 + c5) (hs6 : r6 + x6 = B + c5o) :
    (r3 + B * (r4 + B * (r5 + B * r6))) + (x3 + B * (x4 + B * (x5 + B * x6))) =
    B * (B * (B * (B + 1))) := by
  have h5 := horner_step_int B (r5 + x5) (r6 + x6) c5o (B - 1 + c5) B hs5 (by rw [hs6])
  have h4 := horner_step_int B (r4 + x4) (r5 + x5 + B * (r6 + x6))
    c5 (B - 1 + c4) (B - 1 + B * B) hs4 (by rw [h5, Int.add_right_comm])
  have h3 := horner_step_int B (r3 + x3) (r4 + x4 + B * (r5 + x5 + B * (r6 + x6)))
    c4 B (B - 1 + B * (B - 1 + B * B)) hs3 (by rw [h4, Int.add_right_comm])
  rw [horner_add_int, horner_add_int, horner_add_int, h3]
  simp only [Int.mul_add, Int.mul_sub, Int.mul_one]
  omega

private theorem feCnegP_arith_nat
    (x0 x1 x2 x3 x4 x5 x6 x7 n3 n4 n5 n6 n7 r0 r1 r2 r3 r4 r5 r6 r7 c4 c5 c5o c6 c7 b7 : Nat)
    (hx0 : x0 < 2 ^ 32) (hx1 : x1 < 2 ^ 32) (hx2 : x2 < 2 ^ 32) (hx3 : x3 < 2 ^ 32)
    (hx4 : x4 < 2 ^ 32) (hx5 : x5 < 2 ^ 32) (hx6 : x6 < 2 ^ 32) (hx7 : x7 < 2 ^ 32)
    (hr3lt : r3 < 2 ^ 32) (hr4lt : r4 < 2 ^ 32) (hr5lt : r5 < 2 ^ 32) (hr6lt : r6 < 2 ^ 32)
    (hn0 : r0 = 2 ^ 32 - 1 - x0) (hn1 : r1 = 2 ^ 32 - 1 - x1) (hn2 : r2 = 2 ^ 32 - 1 - x2)
    (hn3 : n3 = 2 ^ 32 - 1 - x3) (hn4 : n4 = 2 ^ 32 - 1 - x4) (hn5 : n5 = 2 ^ 32 - 1 - x5)
    (hn6 : n6 = 2 ^ 32 - 1 - x6) (hn7 : n7 = 2 ^ 32 - 1 - x7)
    (ha3 : r3 + 2 ^ 32 * c4 = n3 + 1) (ha4 : r4 + 2 ^ 32 * c5 = n4 + c4)
    (ha5 : r5 + 2 ^ 32 * c5o = n5 + c5) (hc6 : c6 = c5o + 1)
    (ha6 : r6 + 2 ^ 32 * c7 = n6 + c6) (hb7 : b7 = 1 - c7) (hc7 : c7 ≤ 1)
    (hx : x0 + 2 ^ 32 * x1 + 2 ^ 64 * x2 + 2 ^ 96 * x3 +
      2 ^ 128 * x4 + 2 ^ 160 * x5 + 2 ^ 192 * x6 + 2 ^ 224 * x7 ≤ p256) :
    ¬ (n7 < b7) ∧
    (r7 + b7 = n7 →
      r0 + 2 ^ 32 * r1 + 2 ^ 64 * r2 + 2 ^ 96 * r3 +
      2 ^ 128 * r4 + 2 ^ 160 * r5 + 2 ^ 192 * r6 + 2 ^ 224 * r7 =
      p256 - (x0 + 2 ^ 32 * x1 + 2 ^ 64 * x2 + 2 ^ 96 * x3 +
        2 ^ 128 * x4 + 2 ^ 160 * x5 + 2 ^ 192 * x6 + 2 ^ 224 * x7)) := by
  have hs0 : (r0 : Int) + x0 = (2 ^ 32 : Int) - 1 := by clear hx; omega
  have hs1 : (r1 : Int) + x1 = (2 ^ 32 : Int) - 1 := by clear hx; omega
  have hs2 : (r2 : Int) + x2 = (2 ^ 32 : Int) - 1 := by clear hx; omega
  have hs3 : ((r3 : Int) + x3) + (2 ^ 32 : Int) * c4 = (2 ^ 32 : Int) := by clear hx; omega
  have hs4 : ((r4 : Int) + x4) + (2 ^ 32 : Int) * c5 = (2 ^ 32 : Int) - 1 + c4 := by clear hx; omega
  have hs5 : ((r5 : Int) + x5) + (2 ^ 32 : Int) * c5o = (2 ^ 32 : Int) - 1 + c5 := by
    clear hx; omega
  have hs6 : ((r6 : Int) + x6) + (2 ^ 32 : Int) * c7 = (2 ^ 32 : Int) + c5o := by clear hx; omega
  have hs7 : (n7 : Int) + x7 = (2 ^ 32 : Int) - 1 := by clear hx; omega
  constructor
  · intro hlt
    have hb7_1 : b7 = 1 := by clear hx; omega
    have hn7_0 : n7 = 0 := by clear hx; omega
    have hx7_m : x7 = 2 ^ 32 - 1 := by clear hx; omega
    have hc7_0 : c7 = 0 := by clear hx; omega
    have hxLe : x3 + 2 ^ 32 * (x4 + 2 ^ 32 * (x5 + 2 ^ 32 * x6)) ≤ 2 ^ 96 := by
      have hp : p256 = (2 ^ 32 - 1) + 2 ^ 32 * (2 ^ 32 - 1) + 2 ^ 64 * (2 ^ 32 - 1) +
          2 ^ 192 + 2 ^ 224 * (2 ^ 32 - 1) := by decide
      have h96 : 2 ^ 96 * x3 + 2 ^ 128 * x4 + 2 ^ 160 * x5 + 2 ^ 192 * x6 =
          2 ^ 96 * (x3 + 2 ^ 32 * (x4 + 2 ^ 32 * (x5 + 2 ^ 32 * x6))) := by
        have hpow : 2 ^ 128 = 2 ^ 96 * 2 ^ 32 ∧ 2 ^ 160 = 2 ^ 96 * (2 ^ 32 * 2 ^ 32) ∧
            2 ^ 192 = 2 ^ 96 * (2 ^ 32 * (2 ^ 32 * 2 ^ 32)) := by decide
        rw [hpow.1, hpow.2.1, hpow.2.2]
        simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
      have hstep1 : 2 ^ 96 * x3 + 2 ^ 128 * x4 + 2 ^ 160 * x5 + 2 ^ 192 * x6 + 2 ^ 224 *
        x7 ≤ p256 := by
        have hlo0 : 0 ≤ x0 + 2 ^ 32 * x1 + 2 ^ 64 * x2 := Nat.zero_le _
        have hle := Nat.add_le_add_right hlo0
          (2 ^ 96 * x3 + 2 ^ 128 * x4 + 2 ^ 160 * x5 + 2 ^ 192 * x6 + 2 ^ 224 * x7)
        rw [Nat.zero_add] at hle
        exact Nat.le_trans hle (by simpa only [Nat.add_assoc] using hx)
      rw [hp, hx7_m, h96] at hstep1
      have hstep2 : 2 ^ 96 * (x3 + 2 ^ 32 * (x4 + 2 ^ 32 * (x5 + 2 ^ 32 * x6))) ≤
          (2 ^ 32 - 1) + 2 ^ 32 * (2 ^ 32 - 1) + 2 ^ 64 * (2 ^ 32 - 1) + 2 ^ 192 :=
        Nat.le_of_add_le_add_right hstep1
      have hlt96 : (2 ^ 32 - 1) + 2 ^ 32 * (2 ^ 32 - 1) + 2 ^ 64 * (2 ^ 32 - 1) + 2 ^ 192 <
          2 ^ 96 * (2 ^ 96 + 1) := by decide
      exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hstep2 hlt96))
    have hs6' : (r6 : Int) + x6 = (2 ^ 32 : Int) + c5o := by
      rw [hc7_0] at hs6
      rw [show ((0 : Nat) : Int) = 0 from rfl, Int.mul_zero, Int.add_zero] at hs6
      exact hs6
    have hlo4Int := feCnegP_lo4_sym (2 ^ 32) x3 x4 x5 x6 r3 r4 r5 r6 c4 c5 c5o hs3 hs4 hs5 hs6'
    have hlo4Nat : (r3 + 2 ^ 32 * (r4 + 2 ^ 32 * (r5 + 2 ^ 32 * r6))) +
        (x3 + 2 ^ 32 * (x4 + 2 ^ 32 * (x5 + 2 ^ 32 * x6))) = 2 ^ 128 + 2 ^ 96 := by
      have hpow : ((2 ^ 32 : Int) * ((2 ^ 32 : Int) * ((2 ^ 32 : Int) * ((2 ^ 32 : Int) + 1)))) =
          ((2 ^ 128 + 2 ^ 96 : Nat) : Int) := by decide
      rw [hpow] at hlo4Int
      exact_mod_cast hlo4Int
    have hrLt : r3 + 2 ^ 32 * (r4 + 2 ^ 32 * (r5 + 2 ^ 32 * r6)) < 2 ^ 128 := by
      have hA : r5 + 2 ^ 32 * r6 < 2 ^ 64 :=
        Nat.lt_of_le_of_lt
          (Nat.add_le_add (Nat.le_sub_one_of_lt hr5lt)
            (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt hr6lt)))
          (by decide)
      have hB : r4 + 2 ^ 32 * (r5 + 2 ^ 32 * r6) < 2 ^ 96 :=
        Nat.lt_of_le_of_lt
          (Nat.add_le_add (Nat.le_sub_one_of_lt hr4lt)
            (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt hA)))
          (by decide)
      exact Nat.lt_of_le_of_lt
        (Nat.add_le_add (Nat.le_sub_one_of_lt hr3lt)
          (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt hB)))
        (by decide)
    have hSumLt := Nat.add_lt_add_of_lt_of_le hrLt hxLe
    rw [hlo4Nat] at hSumLt
    exact Nat.lt_irrefl _ hSumLt
  · intro hr7
    have hSumInt :
        ((r0 + 2 ^ 32 * r1 + 2 ^ 64 * r2 + 2 ^ 96 * r3 +
          2 ^ 128 * r4 + 2 ^ 160 * r5 + 2 ^ 192 * r6 + 2 ^ 224 * r7 : Nat) : Int) +
        ((x0 + 2 ^ 32 * x1 + 2 ^ 64 * x2 + 2 ^ 96 * x3 +
          2 ^ 128 * x4 + 2 ^ 160 * x5 + 2 ^ 192 * x6 + 2 ^ 224 * x7 : Nat) : Int) =
        ((p256 : Nat) : Int) := by
      rw [fe8_val_horner_int, fe8_val_horner_int, horner_p256_eq]
      dsimp only
      exact feCnegP_arith_sym (2 ^ 32) x0 x1 x2 x3 x4 x5 x6 x7 r0 r1 r2 r3 r4 r5 r6 r7
        c4 c5 c5o c7 b7 n7 hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 (by clear hx; omega) (by clear hx; omega)
    have hSumNat :
        (r0 + 2 ^ 32 * r1 + 2 ^ 64 * r2 + 2 ^ 96 * r3 +
          2 ^ 128 * r4 + 2 ^ 160 * r5 + 2 ^ 192 * r6 + 2 ^ 224 * r7) +
        (x0 + 2 ^ 32 * x1 + 2 ^ 64 * x2 + 2 ^ 96 * x3 +
          2 ^ 128 * x4 + 2 ^ 160 * x5 + 2 ^ 192 * x6 + 2 ^ 224 * x7) = p256 := by
      exact_mod_cast hSumInt
    exact Nat.eq_sub_of_add_eq hSumNat

/-- Linear-size relational arithmetic lemma for `fe_cneg_p` (zero `let` blowup!). -/
private theorem feCnegP_arith (x : Fe8)
    (neg mask r0 r1 r2 r3 c4 r4 c5 r5 c5o c6 r6 c7 b7 r7 : BitVec 32)
    (hneg : neg = 0#32 ∨ neg = 1#32) (hx : x.val ≤ p256)
    (hm : mask = 0#32 - neg)
    (hr0 : r0 = x.l0 ^^^ mask) (hr1 : r1 = x.l1 ^^^ mask) (hr2 : r2 = x.l2 ^^^ mask)
    (hr3 : r3 = (x.l3 ^^^ mask) + neg)
    (hc4 : c4 = if r3.ult neg then 1#32 else 0#32)
    (hr4 : r4 = (x.l4 ^^^ mask) + c4)
    (hc5 : c5 = if r4.ult c4 then 1#32 else 0#32)
    (hr5 : r5 = (x.l5 ^^^ mask) + c5)
    (hc5o : c5o = if r5.ult c5 then 1#32 else 0#32)
    (hc6 : c6 = c5o + neg)
    (hr6 : r6 = (x.l6 ^^^ mask) + c6)
    (hc7 : c7 = if r6.ult c6 then 1#32 else 0#32)
    (hb7 : b7 = neg - c7)
    (hr7 : r7 = (x.l7 ^^^ mask) - b7) :
    (Fe8.mk r0 r1 r2 r3 r4 r5 r6 r7).val = if neg = 1#32 then p256 - x.val else x.val := by
  rcases hneg with rfl | rfl
  · have hult0 : ∀ a : BitVec 32, a.ult 0#32 = false := fun a => by unfold BitVec.ult; simp
    have hmask : mask = 0#32 := hm
    subst hmask hr0 hr1 hr2 hr3
    have hc4z : c4 = 0#32 := by rw [hc4, hult0]; rfl
    subst hc4z hr4
    have hc5z : c5 = 0#32 := by rw [hc5, hult0]; rfl
    subst hc5z hr5
    have hc5oz : c5o = 0#32 := by rw [hc5o, hult0]; rfl
    have hc6z : c6 = 0#32 := by rw [hc6, hc5oz]; rfl
    subst hc6z hr6
    have hc7z : c7 = 0#32 := by rw [hc7, hult0]; rfl
    have hb7z : b7 = 0#32 := by rw [hb7, hc7z]; rfl
    subst hb7z hr7
    simp only [show (0#32 : BitVec 32) ≠ 1#32 by decide, ↓reduceIte,
      BitVec.xor_zero, BitVec.add_zero, BitVec.sub_zero]
  · have hmask : mask = 0xffffffff#32 := hm
    subst hmask
    have hn0 := bv32_xor_allones_toNat x.l0; rw [← hr0] at hn0
    have hn1 := bv32_xor_allones_toNat x.l1; rw [← hr1] at hn1
    have hn2 := bv32_xor_allones_toNat x.l2; rw [← hr2] at hn2
    have hn3 := bv32_xor_allones_toNat x.l3
    have hn4 := bv32_xor_allones_toNat x.l4
    have hn5 := bv32_xor_allones_toNat x.l5
    have hn6 := bv32_xor_allones_toNat x.l6
    have hn7 := bv32_xor_allones_toNat x.l7
    have ha3 := bv32_add_carry_eq (x.l3 ^^^ 0xffffffff#32) 1#32
    rw [← hr3, ← hc4, show (1#32 : BitVec 32).toNat = 1 from rfl] at ha3
    have ha4 := bv32_add_carry_eq (x.l4 ^^^ 0xffffffff#32) c4
    rw [← hr4, ← hc5] at ha4
    have ha5 := bv32_add_carry_eq (x.l5 ^^^ 0xffffffff#32) c5
    rw [← hr5, ← hc5o] at ha5
    have hc5oLe : c5o.toNat ≤ 1 := by rw [hc5o]; exact bv32_ult_le1 _ _
    have hc6t : c6.toNat = c5o.toNat + 1 := by
      rw [hc6, BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl]; omega
    have ha6 := bv32_add_carry_eq (x.l6 ^^^ 0xffffffff#32) c6
    rw [← hr6, ← hc7] at ha6
    have hc7Le : c7.toNat ≤ 1 := by rw [hc7]; exact bv32_ult_le1 _ _
    have hb7t : b7.toNat = 1 - c7.toNat := by
      rw [hb7, BitVec.toNat_sub, show (1#32 : BitVec 32).toNat = 1 from rfl]; omega
    have hsub7 := bv32_sub_borrow_eq (x.l7 ^^^ 0xffffffff#32) b7
    rw [← hr7] at hsub7
    have hxv := fe8_val_eq x
    have hrv := fe8_val_eq (Fe8.mk r0 r1 r2 r3 r4 r5 r6 r7)
    dsimp only at hrv
    have ⟨hnb7, heqNat⟩ := feCnegP_arith_nat x.l0.toNat x.l1.toNat x.l2.toNat x.l3.toNat
      x.l4.toNat x.l5.toNat x.l6.toNat x.l7.toNat
      (x.l3 ^^^ 0xffffffff#32).toNat (x.l4 ^^^ 0xffffffff#32).toNat
      (x.l5 ^^^ 0xffffffff#32).toNat (x.l6 ^^^ 0xffffffff#32).toNat (x.l7 ^^^ 0xffffffff#32).toNat
      r0.toNat r1.toNat r2.toNat r3.toNat r4.toNat r5.toNat r6.toNat r7.toNat
      c4.toNat c5.toNat c5o.toNat c6.toNat c7.toNat b7.toNat
      x.l0.isLt x.l1.isLt x.l2.isLt x.l3.isLt x.l4.isLt x.l5.isLt x.l6.isLt x.l7.isLt
      r3.isLt r4.isLt r5.isLt r6.isLt
      hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 ha3 ha4 ha5 hc6t ha6 hb7t hc7Le (hxv ▸ hx)
    have hu7 : (if (x.l7 ^^^ 0xffffffff#32).ult b7 then 1#32 else 0#32).toNat = 0 := by
      rw [bv32_ult_toNat]; simp only [hnb7, ↓reduceIte]
    rw [hu7, Nat.mul_zero, Nat.add_zero] at hsub7
    simp only [↓reduceIte, hrv, hxv]
    exact heqNat hsub7

theorem feCnegP_exec {cid : CoreId} {basePc : Nat} (hc : FeCnegPCert cid basePc)
    {c₀ : BioCoreState} {im₀ : Imem} {outPtr xPtr neg ra : BitVec 32}
    (hload : coreImemLoaded cid im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = BitVec.ofNat 32 basePc)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = xPtr)
    (ha2 : c₀.regs.get .a2 = neg) (hra : c₀.regs.get .ra = ra)
    (hneg : neg = 0#32 ∨ neg = 1#32)
    (hout : isCoreStackAddr cid outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (hx : isLocalWordAddr xPtr ∧ xPtr.toNat + 32 ≤ 0x1000)
    (hal : Fe8AliasOrDisj outPtr xPtr)
    (hxLe : (imemReadFe8 im₀ xPtr).val ≤ p256) :
    CoreObsIoExec cid (feCnegPTrace basePc outPtr xPtr)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.s0, .a2, .a3, .a4, .a5] ∧
        (imemReadFe8 im' outPtr).val =
          (if neg = 1#32 then p256 - (imemReadFe8 im₀ xPtr).val else (imemReadFe8 im₀ xPtr).val) ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) := by
  let x := imemReadFe8 im₀ xPtr
  let r₀ := SRegs.ofCore c₀
  have hc0Eq : r₀.toCore (BitVec.ofNat 32 basePc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have ha0' : r₀.a0 = outPtr := ha0
  have ha1' : r₀.a1 = xPtr := ha1
  have ha2' : r₀.a2 = neg := ha2
  have hra' : r₀.ra = ra := hra
  have hzero : ∀ p : BitVec 32, p + (0 : Int64).toBitVec.setWidth 32 = p := fun p => by
    rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
  have ho4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
  have ho8 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := rfl
  have ho12 : (12 : Int64).toBitVec.setWidth 32 = 12#32 := rfl
  have ho16 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := rfl
  have ho20 : (20 : Int64).toBitVec.setWidth 32 = 20#32 := rfl
  have ho24 : (24 : Int64).toBitVec.setWidth 32 = 24#32 := rfl
  have ho28 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := rfl
  have hltO : ∀ i : Nat, i < 8 → (outPtr + BitVec.ofNat 32 (4 * i)).toNat < 0x1000 := fun i hi => by
    have := bv32_add_const_toNat (a := outPtr) (k := 4 * i) (by omega); omega
  have hltX : ∀ j : Nat, j < 8 → (xPtr + BitVec.ofNat 32 (4 * j)).toNat < 0x1000 := fun j hj => by
    have := bv32_add_const_toNat (a := xPtr) (k := 4 * j) (by omega); omega
  have hneOX : ∀ i j : Nat, i < 8 → j < 8 → i ≠ j →
      (outPtr + BitVec.ofNat 32 (4 * i)).toNat / 4 ≠ (xPtr + BitVec.ofNat 32 (4 * j)).toNat / 4 :=
    fun i j hi hj hij => fe8AliasOrDisj_ne hal hout.1.2.2 hx.1.2 hout.2 hx.2 hi hj hij
  have hskip : ∀ (imA : Imem) (i j : Nat) (val : BitVec 32), i < 8 → j < 8 → i ≠ j →
      (imA.writeWord ((outPtr + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10) val).readWord
        ((xPtr + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) =
      imA.readWord ((xPtr + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) :=
    fun imA i j val hi hj hij =>
      writeWord_readWord_ne_off imA (hltO i hi) (hltX j hj) (hneOX i j hi hj hij)
  have hskip0 : ∀ (imA : Imem) (j : Nat) (val : BitVec 32), 0 < j → j < 8 →
      (imA.writeWord (outPtr.extractLsb' 2 10) val).readWord
        ((xPtr + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) =
      imA.readWord ((xPtr + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) := by
    intro imA j val hj0 hj8
    simpa only [Nat.mul_zero, BitVec.add_zero] using hskip imA 0 j val (by decide) hj8 (by omega)
  have h0r : im₀.readWord (xPtr.extractLsb' 2 10) = x.l0 := by
    have h : im₀.readWord ((xPtr + BitVec.ofNat 32 (4 * 0)).extractLsb' 2 10) = x.l0 :=
      fe8_limb_read im₀ hx.2 (k := 0) (by decide)
    simpa only [Nat.mul_zero, BitVec.add_zero] using h
  have h1r : im₀.readWord ((xPtr + 4#32).extractLsb' 2 10) = x.l1 :=
    fe8_limb_read im₀ hx.2 (k := 1) (by decide)
  have h2r : im₀.readWord ((xPtr + 8#32).extractLsb' 2 10) = x.l2 :=
    fe8_limb_read im₀ hx.2 (k := 2) (by decide)
  have h3r : im₀.readWord ((xPtr + 12#32).extractLsb' 2 10) = x.l3 :=
    fe8_limb_read im₀ hx.2 (k := 3) (by decide)
  have h4r : im₀.readWord ((xPtr + 16#32).extractLsb' 2 10) = x.l4 :=
    fe8_limb_read im₀ hx.2 (k := 4) (by decide)
  have h5r : im₀.readWord ((xPtr + 20#32).extractLsb' 2 10) = x.l5 :=
    fe8_limb_read im₀ hx.2 (k := 5) (by decide)
  have h6r : im₀.readWord ((xPtr + 24#32).extractLsb' 2 10) = x.l6 :=
    fe8_limb_read im₀ hx.2 (k := 6) (by decide)
  have h7r : im₀.readWord ((xPtr + 28#32).extractLsb' 2 10) = x.l7 :=
    fe8_limb_read im₀ hx.2 (k := 7) (by decide)
  -- Abstract all intermediate values as opaque existentials so ZERO `let` duplication ever happens!
  obtain ⟨mask, hmask⟩ : ∃ v, v = 0#32 - neg := ⟨_, rfl⟩
  obtain ⟨r0, hr0⟩ : ∃ v, v = x.l0 ^^^ mask := ⟨_, rfl⟩
  obtain ⟨r1, hr1⟩ : ∃ v, v = x.l1 ^^^ mask := ⟨_, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ v, v = x.l2 ^^^ mask := ⟨_, rfl⟩
  obtain ⟨r3, hr3⟩ : ∃ v, v = (x.l3 ^^^ mask) + neg := ⟨_, rfl⟩
  obtain ⟨c4, hc4⟩ : ∃ v, v = if r3.ult neg then 1#32 else 0#32 := ⟨_, rfl⟩
  obtain ⟨r4, hr4⟩ : ∃ v, v = (x.l4 ^^^ mask) + c4 := ⟨_, rfl⟩
  obtain ⟨c5, hc5⟩ : ∃ v, v = if r4.ult c4 then 1#32 else 0#32 := ⟨_, rfl⟩
  obtain ⟨r5, hr5⟩ : ∃ v, v = (x.l5 ^^^ mask) + c5 := ⟨_, rfl⟩
  obtain ⟨c5o, hc5o⟩ : ∃ v, v = if r5.ult c5 then 1#32 else 0#32 := ⟨_, rfl⟩
  obtain ⟨c6, hc6⟩ : ∃ v, v = c5o + neg := ⟨_, rfl⟩
  obtain ⟨r6, hr6⟩ : ∃ v, v = (x.l6 ^^^ mask) + c6 := ⟨_, rfl⟩
  obtain ⟨c7, hc7⟩ : ∃ v, v = if r6.ult c6 then 1#32 else 0#32 := ⟨_, rfl⟩
  obtain ⟨b7, hb7⟩ : ∃ v, v = neg - c7 := ⟨_, rfl⟩
  obtain ⟨r7, hr7⟩ : ∃ v, v = (x.l7 ^^^ mask) - b7 := ⟨_, rfl⟩
  let im1 := (((im₀.writeWord (outPtr.extractLsb' 2 10) r0)
    |>.writeWord ((outPtr + 4#32).extractLsb' 2 10) r1)
    |>.writeWord ((outPtr + 8#32).extractLsb' 2 10) r2)
    |>.writeWord ((outPtr + 12#32).extractLsb' 2 10) r3
  let im2 := (im1.writeWord ((outPtr + 16#32).extractLsb' 2 10) r4)
    |>.writeWord ((outPtr + 20#32).extractLsb' 2 10) r5
  let im3 := (im2.writeWord ((outPtr + 24#32).extractLsb' 2 10) r6)
    |>.writeWord ((outPtr + 28#32).extractLsb' 2 10) r7
  have him3Eq : im3 = imemWrite8 im₀ outPtr r0 r1 r2 r3 r4 r5 r6 r7 := rfl
  let r1s := { r₀ with s0 := mask, a3 := r3 }
  let r2s := { r1s with a3 := r5, a4 := c5, a5 := r4 }
  let r3s := { r2s with a2 := b7, a3 := r7, a4 := c7, a5 := r6 }
  -- Chunk 1 (14 ops): basePc .. basePc + 30
  have hb1 := slBlock4S_exec hc.1 (r := r₀) (r' := r1s) (im := im₀) (im' := im1)
    (pops := []) (pops' := []) (tr := feCnegPTrace1 basePc outPtr xPtr) hload
    (by
      simp only [feCnegPBlock1, SLBlock4PreS, Mini4PreS, execMini4S, SRegs.get, SRegs.set,
        ha0', ha1', ha2', hzero, ho4, ho8, ho12]
      exact ⟨trivial, hx.1, trivial, hout.1,
        isLocalWordAddr_off hx.1 (k := 1) (by omega), trivial,
          isCoreStackAddr_off hout.1 (k := 1) (by omega),
        isLocalWordAddr_off hx.1 (k := 2) (by omega), trivial,
          isCoreStackAddr_off hout.1 (k := 2) (by omega),
        isLocalWordAddr_off hx.1 (k := 3) (by omega), trivial, trivial,
          isCoreStackAddr_off hout.1 (k := 3) (by omega),
        trivial⟩)
    (by
      simp only [feCnegPBlock1, feCnegPTrace1, evalSLBlock4S, execMini4S, evalBinOp4,
        SRegs.get, SRegs.set, ha0', ha1', ha2', hzero, ho4, ho8, ho12,
        h0r, hskip0 _ 1 _ (by decide) (by decide), h1r,
        hskip _ 1 2 _ (by decide) (by decide) (by decide), hskip0 _ 2 _ (by decide) (by decide),
          h2r,
        hskip _ 2 3 _ (by decide) (by decide) (by decide),
          hskip _ 1 3 _ (by decide) (by decide) (by decide),
        hskip0 _ 3 _ (by decide) (by decide), h3r,
        ← hmask, ← hr0, ← hr1, ← hr2, ← hr3, r1s, im1])
  -- Chunk 2 (10 ops): basePc + 30 .. basePc + 54
  have h1r4 : im1.readWord ((xPtr + 16#32).extractLsb' 2 10) = x.l4 := by
    simp only [im1, hskip _ 3 4 _ (by decide) (by decide) (by decide),
      hskip _ 2 4 _ (by decide) (by decide) (by decide),
        hskip _ 1 4 _ (by decide) (by decide) (by decide),
      hskip0 _ 4 _ (by decide) (by decide), h4r]
  have h1r5 : (im1.writeWord ((outPtr + 16#32).extractLsb' 2 10) r4).readWord
      ((xPtr + 20#32).extractLsb' 2 10) = x.l5 := by
    simp only [im1, hskip _ 4 5 _ (by decide) (by decide) (by decide),
      hskip _ 3 5 _ (by decide) (by decide) (by decide),
        hskip _ 2 5 _ (by decide) (by decide) (by decide),
      hskip _ 1 5 _ (by decide) (by decide) (by decide), hskip0 _ 5 _ (by decide) (by decide), h5r]
  have hb2 := slBlock4S_exec hc.2.1 (r := r1s) (r' := r2s) (im := im1) (im' := im2)
    (pops := []) (pops' := []) (tr := feCnegPTrace2 basePc outPtr xPtr) hb1.2
    (by
      simp only [feCnegPBlock2, SLBlock4PreS, Mini4PreS, execMini4S, SRegs.get, SRegs.set,
        r1s, ha0', ha1', ho16, ho20]
      exact ⟨isLocalWordAddr_off hx.1 (k := 4) (by omega), trivial, trivial, trivial,
        isCoreStackAddr_off hout.1 (k := 4) (by omega),
        isLocalWordAddr_off hx.1 (k := 5) (by omega), trivial, trivial, trivial,
        isCoreStackAddr_off hout.1 (k := 5) (by omega), trivial⟩)
    (by
      simp only [feCnegPBlock2, feCnegPTrace2, evalSLBlock4S, execMini4S, evalBinOp4,
        SRegs.get, SRegs.set, r1s, r2s, im2, ha0', ha1', ha2', ho16, ho20,
        h1r4, ← hc4, ← hr4, h1r5, ← hc5, ← hr5])
  -- Chunk 3 (12 ops): basePc + 54 .. basePc + 82
  have h2r6 : im2.readWord ((xPtr + 24#32).extractLsb' 2 10) = x.l6 := by
    simp only [im2, im1, hskip _ 5 6 _ (by decide) (by decide) (by decide),
      hskip _ 4 6 _ (by decide) (by decide) (by decide),
        hskip _ 3 6 _ (by decide) (by decide) (by decide),
      hskip _ 2 6 _ (by decide) (by decide) (by decide),
        hskip _ 1 6 _ (by decide) (by decide) (by decide),
      hskip0 _ 6 _ (by decide) (by decide), h6r]
  have h2r7 : (im2.writeWord ((outPtr + 24#32).extractLsb' 2 10) r6).readWord
      ((xPtr + 28#32).extractLsb' 2 10) = x.l7 := by
    simp only [im2, im1, hskip _ 6 7 _ (by decide) (by decide) (by decide),
      hskip _ 5 7 _ (by decide) (by decide) (by decide),
        hskip _ 4 7 _ (by decide) (by decide) (by decide),
      hskip _ 3 7 _ (by decide) (by decide) (by decide),
        hskip _ 2 7 _ (by decide) (by decide) (by decide),
      hskip _ 1 7 _ (by decide) (by decide) (by decide), hskip0 _ 7 _ (by decide) (by decide), h7r]
  have hb3 := slBlock4S_exec hc.2.2.1 (r := r2s) (r' := r3s) (im := im2) (im' := im3)
    (pops := []) (pops' := []) (tr := feCnegPTrace3 basePc outPtr xPtr) hb2.2
    (by
      simp only [feCnegPBlock3, SLBlock4PreS, Mini4PreS, execMini4S, SRegs.get, SRegs.set,
        r2s, r1s, ha0', ha1', ho24, ho28]
      exact ⟨isLocalWordAddr_off hx.1 (k := 6) (by omega), trivial, trivial, trivial, trivial,
        isCoreStackAddr_off hout.1 (k := 6) (by omega), trivial,
        isLocalWordAddr_off hx.1 (k := 7) (by omega), trivial, trivial, trivial,
        isCoreStackAddr_off hout.1 (k := 7) (by omega), trivial⟩)
    (by
      simp only [feCnegPBlock3, feCnegPTrace3, evalSLBlock4S, execMini4S, evalBinOp4,
        SRegs.get, SRegs.set, r2s, r1s, r3s, im3, ha0', ha1', ha2', ho24, ho28,
        h2r6, ← hc5o, ← hc6, ← hr6, ← hc7, h2r7, ← hb7, ← hr7])
  have hret := retS_exec hc.2.2.2 r3s im3 hb3.2
  have he1 : slBlockEndPc basePc (feCnegPBlock1 basePc) = basePc + 30 := by
    simp only [feCnegPBlock1, slBlockEndPc]
  have he2 : slBlockEndPc (basePc + 30) (feCnegPBlock2 basePc) = basePc + 54 := by
    simp only [feCnegPBlock2, slBlockEndPc]
  have he3 : slBlockEndPc (basePc + 54) (feCnegPBlock3 basePc) = basePc + 82 := by
    simp only [feCnegPBlock3, slBlockEndPc]
  rw [he1] at hb1; rw [he2] at hb2; rw [he3] at hb3
  have hall := ((hb1.1.trans hb2.1).trans hb3.1).trans hret
  refine hall.conseq (fun c im ⟨hc, him⟩ => ⟨hc.trans hc0Eq.symm, him⟩) fun c' im' ⟨hc', him'⟩ => ?_
  subst hc' him'
  refine ⟨hb3.2, rfl, rfl, by show r3s.ra &&& ~~~1#32 = ra &&& ~~~1#32; rw [hra'], ?_, ?_, ?_⟩
  · have hp := regsPreservedExcept_toCore r₀ r3s (BitVec.ofNat 32 basePc)
      (r3s.ra &&& ~~~1#32) [.s0, .a2, .a3, .a4, .a5] fun reg hr hni => by
      cases reg <;> first | rfl | (simp only [Reg.toNat] at hr; omega) |
        (simp only [Reg.s0, Reg.a2, Reg.a3, Reg.a4, Reg.a5, List.mem_cons, true_or, or_true,
          not_true_eq_false] at hni)
    rwa [hc0Eq] at hp
  · rw [him3Eq, imemReadFe8_write8 im₀ hout.1.2.2 hout.2]
    exact feCnegP_arith x neg mask r0 r1 r2 r3 c4 r4 c5 r5 c5o c6 r6 c7 b7 r7
      hneg hxLe hmask hr0 hr1 hr2 hr3 hc4 hr4 hc5 hr5 hc5o hc6 hr6 hc7 hb7 hr7
  · rw [him3Eq]
    exact imemWrite8_agreeOutside im₀ hout.1.2.2 hout.2 _ _ _ _ _ _ _ _

theorem c1_feCnegP_cert : FeCnegPCert 1 0x06a8 := by decide +kernel
theorem c2_feCnegP_cert : FeCnegPCert 2 0x0338 := by decide +kernel

/-! ## 3. Alias-Safe `fe_dbl` (`c0@0x0604`, `c1@0x05f4`) -/

noncomputable def feDblBlock1 (basePc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(basePc,       .lw .a2 .a1 28, 2),
   (basePc + 2,   .lw .a3 .a1 24, 2),
   (basePc + 4,   .imm .addi .tp .a3 0, 4),
   (basePc + 8,   .imm .srli .a5 .a2 31, 4),
   (basePc + 12,  .imm .srli .a3 .a3 31, 4),
   (basePc + 16,  .imm .slli .a2 .a2 1, 2),
   (basePc + 18,  .bin .or .a2 .a2 .a3, 2),
   (basePc + 20,  .bin .add .a3 .a2 .a5, 4),
   (basePc + 24,  .bin .sltu .a4 .a3 .a5, 4),
   (basePc + 28,  .bin .add .a5 .a5 .a4, 2),
   (basePc + 30,  .lw .a3 .a1 0, 2),
   (basePc + 32,  .imm .srli .s0 .a3 31, 4),
   (basePc + 36,  .imm .slli .a3 .a3 1, 2),
   (basePc + 38,  .bin .add .a3 .a3 .a5, 2),
   (basePc + 40,  .sw .a3 .a0 0, 2)]

noncomputable def feDblBlock2 (basePc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(basePc + 42,  .lw .a4 .a1 4, 2),
   (basePc + 44,  .bin .sltu .t0 .a3 .a5, 4),
   (basePc + 48,  .imm .srli .s1 .a4 31, 4),
   (basePc + 52,  .imm .slli .a4 .a4 1, 2),
   (basePc + 54,  .bin .or .a4 .a4 .s0, 2),
   (basePc + 56,  .bin .add .a4 .a4 .t0, 2),
   (basePc + 58,  .sw .a4 .a0 4, 2),
   (basePc + 60,  .bin .sltu .t0 .a4 .t0, 4),
   (basePc + 64,  .lw .a3 .a1 8, 4),
   (basePc + 68,  .imm .srli .s0 .a3 31, 4),
   (basePc + 72,  .imm .slli .a3 .a3 1, 2),
   (basePc + 74,  .bin .or .a3 .a3 .s1, 2),
   (basePc + 76,  .bin .add .a3 .a3 .t0, 2),
   (basePc + 78,  .sw .a3 .a0 8, 2)]

noncomputable def feDblBlock3 (basePc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(basePc + 80,  .bin .sltu .t0 .a3 .t0, 4),
   (basePc + 84,  .bin .sub .t0 .a5 .t0, 4),
   (basePc + 88,  .lw .a4 .a1 12, 4),
   (basePc + 92,  .imm .srli .s1 .a4 31, 4),
   (basePc + 96,  .imm .slli .a4 .a4 1, 2),
   (basePc + 98,  .bin .or .a4 .a4 .s0, 2),
   (basePc + 100, .bin .sltu .t1 .a4 .t0, 4),
   (basePc + 104, .bin .sub .a4 .a4 .t0, 4),
   (basePc + 108, .sw .a4 .a0 12, 2),
   (basePc + 110, .lw .a4 .a1 16, 2),
   (basePc + 112, .imm .srli .s0 .a4 31, 4),
   (basePc + 116, .imm .slli .a4 .a4 1, 2),
   (basePc + 118, .bin .or .a4 .a4 .s1, 2),
   (basePc + 120, .bin .sltu .t0 .a4 .t1, 4),
   (basePc + 124, .bin .sub .a4 .a4 .t1, 4),
   (basePc + 128, .sw .a4 .a0 16, 2)]

noncomputable def feDblBlock4 (basePc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(basePc + 130, .lw .a4 .a1 20, 2),
   (basePc + 132, .imm .srli .s1 .a4 31, 4),
   (basePc + 136, .imm .slli .a4 .a4 1, 2),
   (basePc + 138, .bin .or .a4 .a4 .s0, 2),
   (basePc + 140, .bin .sltu .a3 .a4 .t0, 4),
   (basePc + 144, .bin .sub .a4 .a4 .t0, 4),
   (basePc + 148, .sw .a4 .a0 20, 2),
   (basePc + 150, .bin .add .a3 .a3 .a5, 2),
   (basePc + 152, .bin .add .a4 .x0 .tp, 2),
   (basePc + 154, .imm .slli .a4 .a4 1, 2),
   (basePc + 156, .bin .or .a4 .a4 .s1, 4),
   (basePc + 160, .bin .sltu .t0 .a4 .a3, 4),
   (basePc + 164, .bin .sub .a4 .a4 .a3, 4),
   (basePc + 168, .bin .sub .a5 .a5 .t0, 4),
   (basePc + 172, .sw .a4 .a0 24, 2),
   (basePc + 174, .bin .add .a2 .a2 .a5, 2),
   (basePc + 176, .sw .a2 .a0 28, 2)]

abbrev FeDblCert (cid : CoreId) (basePc : Nat) : Prop :=
  decodeSLBlock4 cid basePc 15 = some (feDblBlock1 basePc) ∧
  decodeSLBlock4 cid (basePc + 42) 14 = some (feDblBlock2 basePc) ∧
  decodeSLBlock4 cid (basePc + 80) 16 = some (feDblBlock3 basePc) ∧
  decodeSLBlock4 cid (basePc + 130) 17 = some (feDblBlock4 basePc) ∧
  checkRetAt cid (basePc + 178) 2 = true

def feDblTrace1 (basePc : Nat) (outPtr xPtr : BitVec 32) : List CoreStepSpec :=
  [(BitVec.ofNat 32 basePc,       some (false, xPtr + 28#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 2), some (false, xPtr + 24#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 4), none, .pure), (BitVec.ofNat 32 (basePc + 8), none, .pure),
   (BitVec.ofNat 32 (basePc + 12), none, .pure), (BitVec.ofNat 32 (basePc + 16), none, .pure),
   (BitVec.ofNat 32 (basePc + 18), none, .pure), (BitVec.ofNat 32 (basePc + 20), none, .pure),
   (BitVec.ofNat 32 (basePc + 24), none, .pure), (BitVec.ofNat 32 (basePc + 28), none, .pure),
   (BitVec.ofNat 32 (basePc + 30), some (false, xPtr, 4), .pure),
   (BitVec.ofNat 32 (basePc + 32), none, .pure), (BitVec.ofNat 32 (basePc + 36), none, .pure),
   (BitVec.ofNat 32 (basePc + 38), none, .pure),
   (BitVec.ofNat 32 (basePc + 40), some (true, outPtr, 4), .pure)]

def feDblTrace2 (basePc : Nat) (outPtr xPtr : BitVec 32) : List CoreStepSpec :=
  [(BitVec.ofNat 32 (basePc + 42), some (false, xPtr + 4#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 44), none, .pure), (BitVec.ofNat 32 (basePc + 48), none, .pure),
   (BitVec.ofNat 32 (basePc + 52), none, .pure), (BitVec.ofNat 32 (basePc + 54), none, .pure),
   (BitVec.ofNat 32 (basePc + 56), none, .pure),
   (BitVec.ofNat 32 (basePc + 58), some (true, outPtr + 4#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 60), none, .pure),
   (BitVec.ofNat 32 (basePc + 64), some (false, xPtr + 8#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 68), none, .pure), (BitVec.ofNat 32 (basePc + 72), none, .pure),
   (BitVec.ofNat 32 (basePc + 74), none, .pure), (BitVec.ofNat 32 (basePc + 76), none, .pure),
   (BitVec.ofNat 32 (basePc + 78), some (true, outPtr + 8#32, 4), .pure)]

def feDblTrace3 (basePc : Nat) (outPtr xPtr : BitVec 32) : List CoreStepSpec :=
  [(BitVec.ofNat 32 (basePc + 80), none, .pure), (BitVec.ofNat 32 (basePc + 84), none, .pure),
   (BitVec.ofNat 32 (basePc + 88), some (false, xPtr + 12#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 92), none, .pure), (BitVec.ofNat 32 (basePc + 96), none, .pure),
   (BitVec.ofNat 32 (basePc + 98), none, .pure), (BitVec.ofNat 32 (basePc + 100), none, .pure),
   (BitVec.ofNat 32 (basePc + 104), none, .pure),
   (BitVec.ofNat 32 (basePc + 108), some (true, outPtr + 12#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 110), some (false, xPtr + 16#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 112), none, .pure), (BitVec.ofNat 32 (basePc + 116), none, .pure),
   (BitVec.ofNat 32 (basePc + 118), none, .pure), (BitVec.ofNat 32 (basePc + 120), none, .pure),
   (BitVec.ofNat 32 (basePc + 124), none, .pure),
   (BitVec.ofNat 32 (basePc + 128), some (true, outPtr + 16#32, 4), .pure)]

def feDblTrace4 (basePc : Nat) (outPtr xPtr : BitVec 32) : List CoreStepSpec :=
  [(BitVec.ofNat 32 (basePc + 130), some (false, xPtr + 20#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 132), none, .pure), (BitVec.ofNat 32 (basePc + 136), none, .pure),
   (BitVec.ofNat 32 (basePc + 138), none, .pure), (BitVec.ofNat 32 (basePc + 140), none, .pure),
   (BitVec.ofNat 32 (basePc + 144), none, .pure),
   (BitVec.ofNat 32 (basePc + 148), some (true, outPtr + 20#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 150), none, .pure), (BitVec.ofNat 32 (basePc + 152), none, .pure),
   (BitVec.ofNat 32 (basePc + 154), none, .pure), (BitVec.ofNat 32 (basePc + 156), none, .pure),
   (BitVec.ofNat 32 (basePc + 160), none, .pure), (BitVec.ofNat 32 (basePc + 164), none, .pure),
   (BitVec.ofNat 32 (basePc + 168), none, .pure),
   (BitVec.ofNat 32 (basePc + 172), some (true, outPtr + 24#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 174), none, .pure),
   (BitVec.ofNat 32 (basePc + 176), some (true, outPtr + 28#32, 4), .pure)]

def feDblTrace (basePc : Nat) (outPtr xPtr : BitVec 32) : List CoreStepSpec :=
  feDblTrace1 basePc outPtr xPtr ++ feDblTrace2 basePc outPtr xPtr ++
  feDblTrace3 basePc outPtr xPtr ++ feDblTrace4 basePc outPtr xPtr ++
  [(BitVec.ofNat 32 (basePc + 178), none, .pure)]

private theorem horner_dbl_comb (B r x tail xtail c_in c_out rem : Int)
    (h1 : r + B * c_out = 2 * x + c_in) (h2 : tail + rem = 2 * xtail + c_out) :
    (r + B * tail) + B * rem = 2 * (x + B * xtail) + c_in := by grind

private theorem horner_shift1 (B a b d e : Int) (h : a + B * b = d) :
    a + B * (b - e) = d - B * e := by grind

private theorem horner_shift2 (B a b d e f : Int) (h : a + B * b = d) :
    a + B * (b - e - f) = d - B * e - B * f := by grind

private theorem horner_dbl_poly (X K R T : Int)
    (h : R + X * (X * (X * (X * (X * (X * (X * (X * K - K))))))) =
      T + (K - X * (X * (X * K)) - X * (X * (X * (X * (X * (X * K))))))) :
    R + K * ((X - 1) + X *
      ((X - 1) + X * ((X - 1) + X * (0 + X * (0 + X * (0 + X * (1 + X * (X - 1)))))))) = T := by
  have hX : (X - 1) + X *
    ((X - 1) + X * ((X - 1) + X * (0 + X * (0 + X * (0 + X * (1 + X * (X - 1))))))) =
      X * (X * (X * (X * (X * (X * (X * (X - 1))))))) + X * (X * (X * (X * (X * X)))) + X *
        (X * X) - 1 := by
    simp only [Int.mul_add, Int.mul_sub, Int.mul_one, Int.zero_add]
    omega
  have hK : ∀ Y : Int, K * (X * Y) = X * (K * Y) := fun Y => by
    rw [← Int.mul_assoc, Int.mul_comm K X, Int.mul_assoc]
  have hK1 : K * X = X * K := Int.mul_comm K X
  have h1 : K * ((X - 1) + X *
    ((X - 1) + X * ((X - 1) + X * (0 + X * (0 + X * (0 + X * (1 + X * (X - 1)))))))) =
      X * (X * (X * (X * (X * (X * (X * (X * K - K))))))) -
      (K - X * (X * (X * K)) - X * (X * (X * (X * (X * (X * K)))))) := by
    rw [hX]
    simp only [Int.mul_sub, Int.mul_add, Int.mul_one, hK, hK1]
    omega
  omega

private theorem feDbl_arith_sym (B x0 x1 x2 x3 x4 x5 x6 x7 b0 b1 b2 b3b b4b b5b b6b : Int)
    (k r0 c1 r1 c2 r2 c3 b4 r3 b5 r4 b6 r5 b7 r6 r7 : Int)
    (q7 : r7 + (B * k - k) = 2 * x7 + (b6b - b7))
    (l6 : r6 + B * (b6b - b7) = 2 * x6 + (b5b - b6 - k))
    (l5 : r5 + B * (b5b - b6) = 2 * x5 + (b4b - b5))
    (l4 : r4 + B * (b4b - b5) = 2 * x4 + (b3b - b4))
    (l3 : r3 + B * (b3b - b4) = 2 * x3 + (b2 + c3 - k))
    (l2 : r2 + B * (b2 + c3) = 2 * x2 + (b1 + c2))
    (l1 : r1 + B * (b1 + c2) = 2 * x1 + (b0 + c1))
    (l0 : r0 + B * (b0 + c1) = 2 * x0 + k) :
    (r0 + B * (r1 + B * (r2 + B * (r3 + B * (r4 + B * (r5 + B * (r6 + B * r7))))))) +
    k * ((B - 1) + B *
      ((B - 1) + B * ((B - 1) + B * (0 + B * (0 + B * (0 + B * (1 + B * (B - 1)))))))) =
    2 * (x0 + B * (x1 + B * (x2 + B * (x3 + B * (x4 + B * (x5 + B * (x6 + B * x7))))))) := by
  have q6 := horner_dbl_comb B r6 x6 r7 x7 (b5b - b6 - k) (b6b - b7) (B * k - k) l6 q7
  have l5' : r5 + B * (b5b - b6 - k) = 2 * x5 + (b4b - b5 - B * k) := by
    have := horner_shift1 B r5 (b5b - b6) (2 * x5 + (b4b - b5)) k l5; omega
  have q5 := horner_dbl_comb B r5 x5 _ _ (b4b - b5 - B * k) (b5b - b6 - k) _ l5' q6
  have l4' : r4 + B * (b4b - b5 - B * k) = 2 * x4 + (b3b - b4 - B * (B * k)) := by
    have := horner_shift1 B r4 _ _ (B * k) l4; omega
  have q4 := horner_dbl_comb B r4 x4 _ _ (b3b - b4 - B * (B * k)) (b4b - b5 - B * k) _ l4' q5
  have l3' : r3 + B * (b3b - b4 - B * (B * k)) = 2 * x3 + (b2 + c3 - k - B * (B * (B * k))) := by
    have := horner_shift1 B r3 _ _ (B * (B * k)) l3; omega
  have q3 := horner_dbl_comb B r3 x3 _ _ (b2 + c3 - k - B * (B * (B * k))) (b3b - b4 - B *
    (B * k)) _ l3' q4
  have l2' : r2 + B * (b2 + c3 - k - B * (B * (B * k))) = 2 * x2 +
    (b1 + c2 - B * k - B * (B * (B * (B * k)))) := by
    have := horner_shift2 B r2 _ _ k (B * (B * (B * k))) l2; omega
  have q2 := horner_dbl_comb B r2 x2 _ _ (b1 + c2 - B * k - B * (B * (B * (B * k)))) (b2 + c3 - k -
    B * (B * (B * k))) _ l2' q3
  have l1' : r1 + B * (b1 + c2 - B * k - B * (B * (B * (B * k)))) = 2 * x1 +
    (b0 + c1 - B * (B * k) - B * (B * (B * (B * (B * k))))) := by
    have := horner_shift2 B r1 _ _ (B * k) (B * (B * (B * (B * k)))) l1; omega
  have q1 := horner_dbl_comb B r1 x1 _ _ (b0 + c1 - B * (B * k) - B *
    (B * (B * (B * (B * k))))) (b1 + c2 - B * k - B * (B * (B * (B * k)))) _ l1' q2
  have l0' : r0 + B * (b0 + c1 - B * (B * k) - B * (B * (B * (B * (B * k))))) = 2 * x0 +
    (k - B * (B * (B * k)) - B * (B * (B * (B * (B * (B * k)))))) := by
    have := horner_shift2 B r0 _ _ (B * (B * k)) (B * (B * (B * (B * (B * k))))) l0; omega
  have q0 := horner_dbl_comb B r0 x0 _ _ (k - B * (B * (B * k)) - B *
    (B * (B * (B * (B * (B * k)))))) (b0 + c1 - B * (B * k) - B *
      (B * (B * (B * (B * k))))) _ l0' q1
  exact horner_dbl_poly B k _ _ q0

private theorem feDbl_l7 (x7 s7 b6b c u7 h k b7 k7 r7 : Nat)
    (hs7 : s7 + 2 ^ 32 * c = 2 * x7) (ho7 : u7 = s7 + b6b) (hk : k = c + h)
    (hb7k : b7 ≤ k) (hk7t : k7 = k - b7) (hr7t : r7 + 2 ^ 32 * h = u7 + k7) :
    (r7 : Int) + (2 ^ 32 * (k : Int) - k) = 2 * x7 + ((b6b : Int) - b7) := by omega

private theorem feDbl_l6 (x6 s6 b5b b6b b6 k d6 u6 b7 r6 : Nat)
    (hs6 : s6 + 2 ^ 32 * b6b = 2 * x6) (ho6 : u6 = s6 + b5b)
    (hd6t : d6 = b6 + k) (hsb6 : r6 + d6 = u6 + 2 ^ 32 * b7) :
    (r6 : Int) + 2 ^ 32 * ((b6b : Int) - b7) = 2 * x6 + ((b5b : Int) - b6 - k) := by omega

private theorem feDbl_lSub (xi si biPrev bi bIn bOut ui ri : Nat)
    (hsi : si + 2 ^ 32 * bi = 2 * xi) (hoi : ui = si + biPrev)
    (hsbi : ri + bIn = ui + 2 ^ 32 * bOut) :
    (ri : Int) + 2 ^ 32 * ((bi : Int) - bOut) = 2 * xi + ((biPrev : Int) - bIn) := by omega

private theorem feDbl_l3 (x3 s3 b2 b3b k c3 b3 u3 b4 r3 : Nat)
    (hs3 : s3 + 2 ^ 32 * b3b = 2 * x3) (ho3 : u3 = s3 + b2)
    (hc3k : c3 ≤ k) (hb3t : b3 = k - c3) (hsb3 : r3 + b3 = u3 + 2 ^ 32 * b4) :
    (r3 : Int) + 2 ^ 32 * ((b3b : Int) - b4) = 2 * x3 + ((b2 : Int) + c3 - k) := by omega

private theorem feDbl_lAdd (xi si biPrev bi cIn cOut ui ri : Nat)
    (hsi : si + 2 ^ 32 * bi = 2 * xi) (hoi : ui = si + biPrev)
    (hai : ri + 2 ^ 32 * cOut = ui + cIn) :
    (ri : Int) + 2 ^ 32 * ((bi : Int) + cOut) = 2 * xi + ((biPrev : Int) + cIn) := by omega

private theorem feDbl_l0 (x0 s0 b0 k r0 c1 : Nat)
    (hs0 : s0 + 2 ^ 32 * b0 = 2 * x0) (ha0 : r0 + 2 ^ 32 * c1 = s0 + k) :
    (r0 : Int) + 2 ^ 32 * ((b0 : Int) + c1) = 2 * x0 + k := by omega

private theorem feDbl_arith_nat
    (x0 x1 x2 x3 x4 x5 x6 x7 s0 s1 s2 s3 s4 s5 s6 s7 b0 b1 b2 b3b b4b b5b b6b : Nat)
    (c u7 h k r0 c1 u1 r1 c2 u2 r2 c3 b3 u3 b4 r3 u4 b5 r4 u5 b6 r5 d6 u6 b7 r6 k7 r7 : Nat)
    (hs0 : s0 + 2 ^ 32 * b0 = 2 * x0) (hs1 : s1 + 2 ^ 32 * b1 = 2 * x1)
    (hs2 : s2 + 2 ^ 32 * b2 = 2 * x2) (hs3 : s3 + 2 ^ 32 * b3b = 2 * x3)
    (hs4 : s4 + 2 ^ 32 * b4b = 2 * x4) (hs5 : s5 + 2 ^ 32 * b5b = 2 * x5)
    (hs6 : s6 + 2 ^ 32 * b6b = 2 * x6) (hs7 : s7 + 2 ^ 32 * c = 2 * x7)
    (ho1 : u1 = s1 + b0) (ho2 : u2 = s2 + b1) (ho3 : u3 = s3 + b2) (ho4 : u4 = s4 + b3b)
    (ho5 : u5 = s5 + b4b) (ho6 : u6 = s6 + b5b) (ho7 : u7 = s7 + b6b)
    (hk : k = c + h) (_hk2 : k ≤ 2) (hc3k : c3 ≤ k) (hb7k : b7 ≤ k)
    (ha0 : r0 + 2 ^ 32 * c1 = s0 + k) (ha1 : r1 + 2 ^ 32 * c2 = u1 + c1)
    (ha2 : r2 + 2 ^ 32 * c3 = u2 + c2) (hb3t : b3 = k - c3)
    (hsb3 : r3 + b3 = u3 + 2 ^ 32 * b4) (hsb4 : r4 + b4 = u4 + 2 ^ 32 * b5)
    (hsb5 : r5 + b5 = u5 + 2 ^ 32 * b6) (hd6t : d6 = b6 + k)
    (hsb6 : r6 + d6 = u6 + 2 ^ 32 * b7) (hk7t : k7 = k - b7)
    (hr7t : r7 + 2 ^ 32 * h = u7 + k7) :
    (r0 + 2 ^ 32 * r1 + 2 ^ 64 * r2 + 2 ^ 96 * r3 +
      2 ^ 128 * r4 + 2 ^ 160 * r5 + 2 ^ 192 * r6 + 2 ^ 224 * r7) + k * p256 =
    2 * (x0 + 2 ^ 32 * x1 + 2 ^ 64 * x2 + 2 ^ 96 * x3 +
      2 ^ 128 * x4 + 2 ^ 160 * x5 + 2 ^ 192 * x6 + 2 ^ 224 * x7) := by
  have hFinalInt :
      ((r0 + 2 ^ 32 * r1 + 2 ^ 64 * r2 + 2 ^ 96 * r3 +
        2 ^ 128 * r4 + 2 ^ 160 * r5 + 2 ^ 192 * r6 + 2 ^ 224 * r7 : Nat) : Int) +
      ((k : Nat) : Int) * ((p256 : Nat) : Int) =
      2 * ((x0 + 2 ^ 32 * x1 + 2 ^ 64 * x2 + 2 ^ 96 * x3 +
        2 ^ 128 * x4 + 2 ^ 160 * x5 + 2 ^ 192 * x6 + 2 ^ 224 * x7 : Nat) : Int) := by
    rw [fe8_val_horner_int, fe8_val_horner_int, horner_p256_eq]
    dsimp only
    exact feDbl_arith_sym (2 ^ 32) x0 x1 x2 x3 x4 x5 x6 x7 b0 b1 b2 b3b b4b b5b b6b
      k r0 c1 r1 c2 r2 c3 b4 r3 b5 r4 b6 r5 b7 r6 r7
      (feDbl_l7 x7 s7 b6b c u7 h k b7 k7 r7 hs7 ho7 hk hb7k hk7t hr7t)
      (feDbl_l6 x6 s6 b5b b6b b6 k d6 u6 b7 r6 hs6 ho6 hd6t hsb6)
      (feDbl_lSub x5 s5 b4b b5b b5 b6 u5 r5 hs5 ho5 hsb5)
      (feDbl_lSub x4 s4 b3b b4b b4 b5 u4 r4 hs4 ho4 hsb4)
      (feDbl_l3 x3 s3 b2 b3b k c3 b3 u3 b4 r3 hs3 ho3 hc3k hb3t hsb3)
      (feDbl_lAdd x2 s2 b1 b2 c2 c3 u2 r2 hs2 ho2 ha2)
      (feDbl_lAdd x1 s1 b0 b1 c1 c2 u1 r1 hs1 ho1 ha1)
      (feDbl_l0 x0 s0 b0 k r0 c1 hs0 ha0)
  exact_mod_cast hFinalInt

private theorem feDbl_hc3LeK {s0 u1 u2 k r0 c1 r1 c2 r2 c3 : Nat}
    (hs0 : s0 < 2 ^ 32) (hu1 : u1 < 2 ^ 32) (hu2 : u2 < 2 ^ 32)
    (ha0 : r0 + 2 ^ 32 * c1 = s0 + k) (ha1 : r1 + 2 ^ 32 * c2 = u1 + c1)
    (ha2 : r2 + 2 ^ 32 * c3 = u2 + c2) (_hc1 : c1 ≤ 1) (_hc2 : c2 ≤ 1) (hc3 : c3 ≤ 1) :
    c3 ≤ k := by omega

private theorem feDbl_hb7LeK {r3 r4 r5 r6 k c3 b3 b4 u3 b5 u4 b6 u5 d6 b7 u6 : Nat}
    (hr3 : r3 < 2 ^ 32) (hr4 : r4 < 2 ^ 32) (hr5 : r5 < 2 ^ 32) (hr6 : r6 < 2 ^ 32)
    (hc3k : c3 ≤ k) (hb3 : b3 = k - c3)
    (hsb3 : r3 + b3 = u3 + 2 ^ 32 * b4) (hsb4 : r4 + b4 = u4 + 2 ^ 32 * b5)
    (hsb5 : r5 + b5 = u5 + 2 ^ 32 * b6) (hd6 : d6 = b6 + k)
    (hsb6 : r6 + d6 = u6 + 2 ^ 32 * b7)
    (_hb4 : b4 ≤ 1) (_hb5 : b5 ≤ 1) (_hb6 : b6 ≤ 1) (hb7 : b7 ≤ 1) :
    b7 ≤ k := by omega

private theorem feDbl_hr7T {u7 c h k b7 k7 r7 : BitVec 32}
    (hr7 : r7 = u7 + k7) (hhEq : (u7 + c).toNat + 2 ^ 32 * h.toNat = u7.toNat + c.toNat)
    (_hcLe : c.toNat ≤ 1) (_hhLe : h.toNat ≤ 1) (hb7Le : b7.toNat ≤ 1)
    (hkT : k.toNat = c.toNat + h.toNat)
    (hb7k : b7.toNat ≤ k.toNat) (hk7T : k7.toNat = k.toNat - b7.toNat) :
    r7.toNat + 2 ^ 32 * h.toNat = u7.toNat + k7.toNat := by
  rw [hr7, BitVec.toNat_add]
  have hu7Lt := u7.isLt; have := (u7 + c).isLt
  omega

private theorem bv32_sub_no_underflow {a b : Nat} (hle : b ≤ a) (hlt : a < 2 ^ 32) :
    (2 ^ 32 - b + a) % 2 ^ 32 = a - b := by omega

/-- Linear-size relational arithmetic lemma for `fe_dbl` (zero `let` blowup!). -/
private theorem feDbl_k_eq_feLazyAddK {xv lo6 l6s l6h l7s u7 c h k : Nat}
    (hxEq : xv = lo6 + 2 ^ 192 * (l6s / 2 + 2 ^ 31 * l6h) + 2 ^ 224 * (l7s / 2 + 2 ^ 31 * c))
    (hlo6 : lo6 < 2 ^ 192) (hl6s : l6s < 2 ^ 32) (hl6ev : l6s % 2 = 0) (hl7ev : l7s % 2 = 0)
    (hu7 : u7 = l7s + l6h) (hu7lt : u7 < 2 ^ 32)
    (_hc : c ≤ 1) (hh : h = if 2 ^ 32 ≤ u7 + c then 1 else 0) (hk : k = c + h) :
    k = feLazyAddK xv xv := by
  have h2x : xv + xv = 2 * xv := (Nat.two_mul xv).symm
  have hlowEq : 2 * xv = (2 * lo6 + 2 ^ 192 * l6s) + 2 ^ 224 * u7 + 2 ^ 256 * c := by
    have h6 : 2 * (l6s / 2 + 2 ^ 31 * l6h) = l6s + 2 ^ 32 * l6h := by omega
    have h7 : 2 * (l7s / 2 + 2 ^ 31 * c) = l7s + 2 ^ 32 * c := by omega
    rw [hxEq, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm 2 (2 ^ 192), h6,
      Nat.mul_left_comm 2 (2 ^ 224), h7, Nat.mul_add, Nat.mul_add]
    have hp1 : 2 ^ 192 * (2 ^ 32 * l6h) = 2 ^ 224 * l6h := by
      rw [← Nat.mul_assoc]
    have hp2 : 2 ^ 224 * (2 ^ 32 * c) = 2 ^ 256 * c := by
      rw [← Nat.mul_assoc]
    rw [hp1, hp2, hu7, Nat.mul_add]
    ac_rfl
  have hremLt : 2 * lo6 + 2 ^ 192 * l6s < 2 ^ 224 := by
    have h1 : 2 ^ 192 * l6s ≤ 2 ^ 192 * (2 ^ 32 - 2) := Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 * lo6 + 2 ≤ 2 * 2 ^ 192 := by omega
    have h3 : 2 * 2 ^ 192 + 2 ^ 192 * (2 ^ 32 - 2) = 2 ^ 224 := by decide
    omega
  have hmidLt : (2 * lo6 + 2 ^ 192 * l6s) + 2 ^ 224 * u7 < 2 ^ 256 := by
    have h1 : 2 ^ 224 * u7 ≤ 2 ^ 224 * (2 ^ 32 - 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 ^ 224 + 2 ^ 224 * (2 ^ 32 - 1) = 2 ^ 256 := by decide
    omega
  have hdiv256 : (2 * xv) / 2 ^ 256 = c := by
    rw [hlowEq, Nat.mul_comm (2 ^ 256) c,
      Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 256), Nat.div_eq_of_lt hmidLt, Nat.zero_add]
  have hmod256 : (2 * xv) % 2 ^ 256 = (2 * lo6 + 2 ^ 192 * l6s) + 2 ^ 224 * u7 := by
    rw [hlowEq, Nat.mul_comm (2 ^ 256) c, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmidLt]
  have hdiv224 : ((2 * xv) % 2 ^ 256) / 2 ^ 224 = u7 := by
    rw [hmod256, Nat.mul_comm (2 ^ 224) u7,
      Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 224), Nat.div_eq_of_lt hremLt, Nat.zero_add]
  dsimp only [feLazyAddK]
  simp only [h2x, hdiv256, hdiv224, hk, hh]

private theorem feDbl_shift_half {w a b : Nat} (h : 2 * w = a + 2 ^ 32 * b) :
    w = a / 2 + 2 ^ 31 * b ∧ a % 2 = 0 :=
  ⟨by omega, by omega⟩

private theorem feDbl_hhCond {u7 c h : BitVec 32} (hc : c.toNat ≤ 1) (hhLe : h.toNat ≤ 1)
    (hhEq : (u7 + c).toNat + 2 ^ 32 * h.toNat = u7.toNat + c.toNat) :
    h.toNat = if 2 ^ 32 ≤ u7.toNat + c.toNat then 1 else 0 := by
  have hu := u7.isLt
  have hs := (u7 + c).isLt
  by_cases hge : 2 ^ 32 ≤ u7.toNat + c.toNat <;> simp only [hge, ↓reduceIte] <;> omega

private theorem feDbl_lo6_lt {a0 a1 a2 a3 a4 a5 : Nat}
    (h0 : a0 < 2 ^ 32) (h1 : a1 < 2 ^ 32) (h2 : a2 < 2 ^ 32)
    (h3 : a3 < 2 ^ 32) (h4 : a4 < 2 ^ 32) (h5 : a5 < 2 ^ 32) :
    a0 + 2 ^ 32 * a1 + 2 ^ 64 * a2 + 2 ^ 96 * a3 + 2 ^ 128 * a4 + 2 ^ 160 * a5 < 2 ^ 192 := by
  have b1 : a0 + 2 ^ 32 * a1 < 2 ^ 64 := by
    have : 2 ^ 32 * a1 ≤ 2 ^ 32 * (2 ^ 32 - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have b2 : (a0 + 2 ^ 32 * a1) + 2 ^ 64 * a2 < 2 ^ 96 := by
    have : 2 ^ 64 * a2 ≤ 2 ^ 64 * (2 ^ 32 - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have b3 : (a0 + 2 ^ 32 * a1 + 2 ^ 64 * a2) + 2 ^ 96 * a3 < 2 ^ 128 := by
    have : 2 ^ 96 * a3 ≤ 2 ^ 96 * (2 ^ 32 - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have b4 : (a0 + 2 ^ 32 * a1 + 2 ^ 64 * a2 + 2 ^ 96 * a3) + 2 ^ 128 * a4 < 2 ^ 160 := by
    have : 2 ^ 128 * a4 ≤ 2 ^ 128 * (2 ^ 32 - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have b5 : 2 ^ 160 * a5 ≤ 2 ^ 160 * (2 ^ 32 - 1) := Nat.mul_le_mul_left _ (by omega)
  have h192 : 2 ^ 160 + 2 ^ 160 * (2 ^ 32 - 1) = 2 ^ 192 := by decide
  omega

private theorem feDbl_arith (x : Fe8)
    (c u7 h k r0 c1 u1 r1 c2 u2 r2 c3 b3 u3 b4 r3 u4 b5 r4 u5 b6 r5 d6 u6 b7 r6 k7 r7 : BitVec 32)
    (hc : c = x.l7.ushiftRight 31)
    (hu7 : u7 = (x.l7 <<< 1) ||| (x.l6.ushiftRight 31))
    (hh : h = if (u7 + c).ult c then 1#32 else 0#32)
    (hk : k = c + h)
    (hr0 : r0 = (x.l0 <<< 1) + k)
    (hc1 : c1 = if r0.ult k then 1#32 else 0#32)
    (hu1 : u1 = (x.l1 <<< 1) ||| (x.l0.ushiftRight 31))
    (hr1 : r1 = u1 + c1)
    (hc2 : c2 = if r1.ult c1 then 1#32 else 0#32)
    (hu2 : u2 = (x.l2 <<< 1) ||| (x.l1.ushiftRight 31))
    (hr2 : r2 = u2 + c2)
    (hc3 : c3 = if r2.ult c2 then 1#32 else 0#32)
    (hb3 : b3 = k - c3)
    (hu3 : u3 = (x.l3 <<< 1) ||| (x.l2.ushiftRight 31))
    (hb4 : b4 = if u3.ult b3 then 1#32 else 0#32)
    (hr3 : r3 = u3 - b3)
    (hu4 : u4 = (x.l4 <<< 1) ||| (x.l3.ushiftRight 31))
    (hb5 : b5 = if u4.ult b4 then 1#32 else 0#32)
    (hr4 : r4 = u4 - b4)
    (hu5 : u5 = (x.l5 <<< 1) ||| (x.l4.ushiftRight 31))
    (hb6 : b6 = if u5.ult b5 then 1#32 else 0#32)
    (hr5 : r5 = u5 - b5)
    (hd6 : d6 = b6 + k)
    (hu6 : u6 = (x.l6 <<< 1) ||| (x.l5.ushiftRight 31))
    (hb7 : b7 = if u6.ult d6 then 1#32 else 0#32)
    (hr6 : r6 = u6 - d6)
    (hk7 : k7 = k - b7)
    (hr7 : r7 = u7 + k7) :
    (Fe8.mk r0 r1 r2 r3 r4 r5 r6 r7).val = feLazyAdd x.val x.val ∧
    (Fe8.mk r0 r1 r2 r3 r4 r5 r6 r7).val % p256 = (2 * x.val) % p256 := by
  have hs0 := bv32_shift_pair_toNat x.l0; have hs1 := bv32_shift_pair_toNat x.l1
  have hs2 := bv32_shift_pair_toNat x.l2; have hs3 := bv32_shift_pair_toNat x.l3
  have hs4 := bv32_shift_pair_toNat x.l4; have hs5 := bv32_shift_pair_toNat x.l5
  have hs6 := bv32_shift_pair_toNat x.l6; have hs7 := bv32_shift_pair_toNat x.l7
  rw [← hc] at hs7
  have hbit : ∀ w : BitVec 32, (w.ushiftRight 31).toNat ≤ 1 := fun w => by
    rw [bv32_ushiftRight_toNat]; have := w.isLt; omega
  have ho1 := bv32_shl1_or_bit_toNat x.l1 (x.l0.ushiftRight 31) (hbit x.l0); rw [← hu1] at ho1
  have ho2 := bv32_shl1_or_bit_toNat x.l2 (x.l1.ushiftRight 31) (hbit x.l1); rw [← hu2] at ho2
  have ho3 := bv32_shl1_or_bit_toNat x.l3 (x.l2.ushiftRight 31) (hbit x.l2); rw [← hu3] at ho3
  have ho4 := bv32_shl1_or_bit_toNat x.l4 (x.l3.ushiftRight 31) (hbit x.l3); rw [← hu4] at ho4
  have ho5 := bv32_shl1_or_bit_toNat x.l5 (x.l4.ushiftRight 31) (hbit x.l4); rw [← hu5] at ho5
  have ho6 := bv32_shl1_or_bit_toNat x.l6 (x.l5.ushiftRight 31) (hbit x.l5); rw [← hu6] at ho6
  have ho7 := bv32_shl1_or_bit_toNat x.l7 (x.l6.ushiftRight 31) (hbit x.l6); rw [← hu7] at ho7
  have hcLe : c.toNat ≤ 1 := by rw [hc]; exact hbit x.l7
  have hhLe : h.toNat ≤ 1 := by rw [hh]; exact bv32_ult_le1 _ _
  have hhEq := bv32_add_carry_eq u7 c; rw [← hh] at hhEq
  have hkT : k.toNat = c.toNat + h.toNat := by
    rw [hk, BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add hcLe hhLe) (by decide))
  have ha0 := bv32_add_carry_eq (x.l0 <<< 1) k; rw [← hr0, ← hc1] at ha0
  have ha1 := bv32_add_carry_eq u1 c1; rw [← hr1, ← hc2] at ha1
  have ha2 := bv32_add_carry_eq u2 c2; rw [← hr2, ← hc3] at ha2
  have hc1Le : c1.toNat ≤ 1 := by rw [hc1]; exact bv32_ult_le1 _ _
  have hc2Le : c2.toNat ≤ 1 := by rw [hc2]; exact bv32_ult_le1 _ _
  have hc3Le : c3.toNat ≤ 1 := by rw [hc3]; exact bv32_ult_le1 _ _
  have hc3LeK : c3.toNat ≤ k.toNat :=
    feDbl_hc3LeK (x.l0 <<< 1).isLt u1.isLt u2.isLt ha0 ha1 ha2 hc1Le hc2Le hc3Le
  have hkLe2 : k.toNat ≤ 2 := by rw [hkT]; exact Nat.add_le_add hcLe hhLe
  have hb3T : b3.toNat = k.toNat - c3.toNat := by
    rw [hb3, BitVec.toNat_sub]
    exact bv32_sub_no_underflow hc3LeK (Nat.lt_of_le_of_lt hkLe2 (by decide))
  have hsb3 := bv32_sub_borrow_eq u3 b3; rw [← hr3, ← hb4] at hsb3
  have hsb4 := bv32_sub_borrow_eq u4 b4; rw [← hr4, ← hb5] at hsb4
  have hsb5 := bv32_sub_borrow_eq u5 b5; rw [← hr5, ← hb6] at hsb5
  have hb4Le : b4.toNat ≤ 1 := by rw [hb4]; exact bv32_ult_le1 _ _
  have hb5Le : b5.toNat ≤ 1 := by rw [hb5]; exact bv32_ult_le1 _ _
  have hb6Le : b6.toNat ≤ 1 := by rw [hb6]; exact bv32_ult_le1 _ _
  have hd6T : d6.toNat = b6.toNat + k.toNat := by
    rw [hd6, BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add hb6Le hkLe2) (by decide))
  have hsb6 := bv32_sub_borrow_eq u6 d6; rw [← hr6, ← hb7] at hsb6
  have hb7Le : b7.toNat ≤ 1 := by rw [hb7]; exact bv32_ult_le1 _ _
  have hb7LeK : b7.toNat ≤ k.toNat :=
    feDbl_hb7LeK r3.isLt r4.isLt r5.isLt r6.isLt hc3LeK hb3T hsb3 hsb4 hsb5 hd6T hsb6 hb4Le hb5Le
      hb6Le hb7Le
  have hk7T : k7.toNat = k.toNat - b7.toNat := by
    rw [hk7, BitVec.toNat_sub]
    exact bv32_sub_no_underflow hb7LeK (Nat.lt_of_le_of_lt hkLe2 (by decide))
  have hr7T : r7.toNat + 2 ^ 32 * h.toNat = u7.toNat + k7.toNat :=
    feDbl_hr7T hr7 hhEq hcLe hhLe hb7Le hkT hb7LeK hk7T
  have hxv := fe8_val_eq x
  have hrv := fe8_val_eq (Fe8.mk r0 r1 r2 r3 r4 r5 r6 r7)
  dsimp only at hrv
  have hEq : (Fe8.mk r0 r1 r2 r3 r4 r5 r6 r7).val + k.toNat * p256 = 2 * x.val := by
    rw [hrv, hxv]
    exact feDbl_arith_nat x.l0.toNat x.l1.toNat x.l2.toNat x.l3.toNat x.l4.toNat x.l5.toNat
      x.l6.toNat x.l7.toNat (x.l0 <<< 1).toNat (x.l1 <<< 1).toNat (x.l2 <<< 1).toNat
      (x.l3 <<< 1).toNat (x.l4 <<< 1).toNat (x.l5 <<< 1).toNat (x.l6 <<< 1).toNat
      (x.l7 <<< 1).toNat (x.l0.ushiftRight 31).toNat (x.l1.ushiftRight 31).toNat
      (x.l2.ushiftRight 31).toNat (x.l3.ushiftRight 31).toNat (x.l4.ushiftRight 31).toNat
      (x.l5.ushiftRight 31).toNat (x.l6.ushiftRight 31).toNat
      c.toNat u7.toNat h.toNat k.toNat r0.toNat c1.toNat u1.toNat r1.toNat c2.toNat u2.toNat
      r2.toNat c3.toNat b3.toNat u3.toNat b4.toNat r3.toNat u4.toNat b5.toNat r4.toNat
      u5.toNat b6.toNat r5.toNat d6.toNat u6.toNat b7.toNat r6.toNat k7.toNat r7.toNat
      hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 ho1 ho2 ho3 ho4 ho5 ho6 ho7 hkT (by omega) hc3LeK hb7LeK
      ha0 ha1 ha2 hb3T hsb3 hsb4 hsb5 hd6T hsb6 hk7T hr7T
  have h6s := feDbl_shift_half hs6.symm
  have h7s := feDbl_shift_half hs7.symm
  have hkLazy : k.toNat = feLazyAddK x.val x.val :=
    feDbl_k_eq_feLazyAddK
      (by rw [hxv, h6s.1, h7s.1])
      (feDbl_lo6_lt x.l0.isLt x.l1.isLt x.l2.isLt x.l3.isLt x.l4.isLt x.l5.isLt)
      (x.l6 <<< 1).isLt h6s.2 h7s.2 ho7 u7.isLt hcLe (feDbl_hhCond hcLe hhLe hhEq) hkT
  have hfl := (feLazyAdd_spec x.val_lt x.val_lt).2.2.1
  have hValEq : (Fe8.mk r0 r1 r2 r3 r4 r5 r6 r7).val = feLazyAdd x.val x.val := by
    rw [hkLazy] at hEq
    exact Nat.add_right_cancel (hEq.trans (by rw [Nat.two_mul, ← hfl]))
  exact ⟨hValEq, by rw [← hEq, Nat.add_mul_mod_self_right]⟩

theorem feDbl_exec {cid : CoreId} {basePc : Nat} (hc : FeDblCert cid basePc)
    {c₀ : BioCoreState} {im₀ : Imem} {outPtr xPtr ra : BitVec 32}
    (hload : coreImemLoaded cid im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = BitVec.ofNat 32 basePc)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = xPtr)
    (hra : c₀.regs.get .ra = ra)
    (hout : isCoreStackAddr cid outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (hx : isLocalWordAddr xPtr ∧ xPtr.toNat + 32 ≤ 0x1000)
    (hal : Fe8AliasOrDisj outPtr xPtr) :
    CoreObsIoExec cid (feDblTrace basePc outPtr xPtr)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧
        RegsPreservedExcept c₀ c' [.tp, .t0, .t1, .s0, .s1, .a2, .a3, .a4, .a5] ∧
        (imemReadFe8 im' outPtr).val =
          feLazyAdd (imemReadFe8 im₀ xPtr).val (imemReadFe8 im₀ xPtr).val ∧
        (imemReadFe8 im' outPtr).val % p256 = (2 * (imemReadFe8 im₀ xPtr).val) % p256 ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) := by
  let x := imemReadFe8 im₀ xPtr
  let r₀ := SRegs.ofCore c₀
  have hc0Eq : r₀.toCore (BitVec.ofNat 32 basePc) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have ha0' : r₀.a0 = outPtr := ha0
  have ha1' : r₀.a1 = xPtr := ha1
  have hra' : r₀.ra = ra := hra
  have hzero : ∀ p : BitVec 32, p + (0 : Int64).toBitVec.setWidth 32 = p := fun p => by
    rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
  have ho4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
  have ho8 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := rfl
  have ho12 : (12 : Int64).toBitVec.setWidth 32 = 12#32 := rfl
  have ho16 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := rfl
  have ho20 : (20 : Int64).toBitVec.setWidth 32 = 20#32 := rfl
  have ho24 : (24 : Int64).toBitVec.setWidth 32 = 24#32 := rfl
  have ho28 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := rfl
  have hs31 : (31 : Int64).toBitVec.toNat = 31 := rfl
  have hs1 : (1 : Int64).toBitVec.toNat = 1 := rfl
  have hltO : ∀ i : Nat, i < 8 → (outPtr + BitVec.ofNat 32 (4 * i)).toNat < 0x1000 := fun i hi => by
    have := bv32_add_const_toNat (a := outPtr) (k := 4 * i) (by omega); omega
  have hltX : ∀ j : Nat, j < 8 → (xPtr + BitVec.ofNat 32 (4 * j)).toNat < 0x1000 := fun j hj => by
    have := bv32_add_const_toNat (a := xPtr) (k := 4 * j) (by omega); omega
  have hneOX : ∀ i j : Nat, i < 8 → j < 8 → i ≠ j →
      (outPtr + BitVec.ofNat 32 (4 * i)).toNat / 4 ≠ (xPtr + BitVec.ofNat 32 (4 * j)).toNat / 4 :=
    fun i j hi hj hij => fe8AliasOrDisj_ne hal hout.1.2.2 hx.1.2 hout.2 hx.2 hi hj hij
  have hskip : ∀ (imA : Imem) (i j : Nat) (val : BitVec 32), i < 8 → j < 8 → i ≠ j →
      (imA.writeWord ((outPtr + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10) val).readWord
        ((xPtr + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) =
      imA.readWord ((xPtr + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) :=
    fun imA i j val hi hj hij =>
      writeWord_readWord_ne_off imA (hltO i hi) (hltX j hj) (hneOX i j hi hj hij)
  have hskip0 : ∀ (imA : Imem) (j : Nat) (val : BitVec 32), 0 < j → j < 8 →
      (imA.writeWord (outPtr.extractLsb' 2 10) val).readWord
        ((xPtr + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) =
      imA.readWord ((xPtr + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) := by
    intro imA j val hj0 hj8
    simpa only [Nat.mul_zero, BitVec.add_zero] using hskip imA 0 j val (by decide) hj8 (by omega)
  have h0r : im₀.readWord (xPtr.extractLsb' 2 10) = x.l0 := by
    have h : im₀.readWord ((xPtr + BitVec.ofNat 32 (4 * 0)).extractLsb' 2 10) = x.l0 :=
      fe8_limb_read im₀ hx.2 (k := 0) (by decide)
    simpa only [Nat.mul_zero, BitVec.add_zero] using h
  have h1r : im₀.readWord ((xPtr + 4#32).extractLsb' 2 10) = x.l1 :=
    fe8_limb_read im₀ hx.2 (k := 1) (by decide)
  have h2r : im₀.readWord ((xPtr + 8#32).extractLsb' 2 10) = x.l2 :=
    fe8_limb_read im₀ hx.2 (k := 2) (by decide)
  have h3r : im₀.readWord ((xPtr + 12#32).extractLsb' 2 10) = x.l3 :=
    fe8_limb_read im₀ hx.2 (k := 3) (by decide)
  have h4r : im₀.readWord ((xPtr + 16#32).extractLsb' 2 10) = x.l4 :=
    fe8_limb_read im₀ hx.2 (k := 4) (by decide)
  have h5r : im₀.readWord ((xPtr + 20#32).extractLsb' 2 10) = x.l5 :=
    fe8_limb_read im₀ hx.2 (k := 5) (by decide)
  have h6r : im₀.readWord ((xPtr + 24#32).extractLsb' 2 10) = x.l6 :=
    fe8_limb_read im₀ hx.2 (k := 6) (by decide)
  have h7r : im₀.readWord ((xPtr + 28#32).extractLsb' 2 10) = x.l7 :=
    fe8_limb_read im₀ hx.2 (k := 7) (by decide)
  -- Opaque existentials for EVERY intermediate word (zero term blowup!)
  obtain ⟨c, hcc⟩ : ∃ v, v = x.l7.ushiftRight 31 := ⟨_, rfl⟩
  obtain ⟨u7, hu7⟩ : ∃ v, v = (x.l7 <<< 1) ||| (x.l6.ushiftRight 31) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ v, v = if (u7 + c).ult c then 1#32 else 0#32 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ v, v = c + h := ⟨_, rfl⟩
  obtain ⟨r0, hr0⟩ : ∃ v, v = (x.l0 <<< 1) + k := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ v, v = if r0.ult k then 1#32 else 0#32 := ⟨_, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ v, v = (x.l1 <<< 1) ||| (x.l0.ushiftRight 31) := ⟨_, rfl⟩
  obtain ⟨r1, hr1⟩ : ∃ v, v = u1 + c1 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ v, v = if r1.ult c1 then 1#32 else 0#32 := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ v, v = (x.l2 <<< 1) ||| (x.l1.ushiftRight 31) := ⟨_, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ v, v = u2 + c2 := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ v, v = if r2.ult c2 then 1#32 else 0#32 := ⟨_, rfl⟩
  obtain ⟨b3, hb3⟩ : ∃ v, v = k - c3 := ⟨_, rfl⟩
  obtain ⟨u3, hu3⟩ : ∃ v, v = (x.l3 <<< 1) ||| (x.l2.ushiftRight 31) := ⟨_, rfl⟩
  obtain ⟨b4, hb4⟩ : ∃ v, v = if u3.ult b3 then 1#32 else 0#32 := ⟨_, rfl⟩
  obtain ⟨r3, hr3⟩ : ∃ v, v = u3 - b3 := ⟨_, rfl⟩
  obtain ⟨u4, hu4⟩ : ∃ v, v = (x.l4 <<< 1) ||| (x.l3.ushiftRight 31) := ⟨_, rfl⟩
  obtain ⟨b5, hb5⟩ : ∃ v, v = if u4.ult b4 then 1#32 else 0#32 := ⟨_, rfl⟩
  obtain ⟨r4, hr4⟩ : ∃ v, v = u4 - b4 := ⟨_, rfl⟩
  obtain ⟨u5, hu5⟩ : ∃ v, v = (x.l5 <<< 1) ||| (x.l4.ushiftRight 31) := ⟨_, rfl⟩
  obtain ⟨b6, hb6⟩ : ∃ v, v = if u5.ult b5 then 1#32 else 0#32 := ⟨_, rfl⟩
  obtain ⟨r5, hr5⟩ : ∃ v, v = u5 - b5 := ⟨_, rfl⟩
  obtain ⟨d6, hd6⟩ : ∃ v, v = b6 + k := ⟨_, rfl⟩
  obtain ⟨u6, hu6⟩ : ∃ v, v = (x.l6 <<< 1) ||| (x.l5.ushiftRight 31) := ⟨_, rfl⟩
  obtain ⟨b7, hb7⟩ : ∃ v, v = if u6.ult d6 then 1#32 else 0#32 := ⟨_, rfl⟩
  obtain ⟨r6, hr6⟩ : ∃ v, v = u6 - d6 := ⟨_, rfl⟩
  obtain ⟨k7, hk7⟩ : ∃ v, v = k - b7 := ⟨_, rfl⟩
  obtain ⟨r7, hr7⟩ : ∃ v, v = u7 + k7 := ⟨_, rfl⟩
  let im1 := im₀.writeWord (outPtr.extractLsb' 2 10) r0
  let im2 := (im1.writeWord ((outPtr + 4#32).extractLsb' 2 10) r1)
    |>.writeWord ((outPtr + 8#32).extractLsb' 2 10) r2
  let im3 := (im2.writeWord ((outPtr + 12#32).extractLsb' 2 10) r3)
    |>.writeWord ((outPtr + 16#32).extractLsb' 2 10) r4
  let im4 := ((im3.writeWord ((outPtr + 20#32).extractLsb' 2 10) r5)
    |>.writeWord ((outPtr + 24#32).extractLsb' 2 10) r6)
    |>.writeWord ((outPtr + 28#32).extractLsb' 2 10) r7
  have him4Eq : im4 = imemWrite8 im₀ outPtr r0 r1 r2 r3 r4 r5 r6 r7 := rfl
  let r1s := { r₀ with tp := x.l6, s0 := x.l0.ushiftRight 31, a2 := u7, a3 := r0, a4 := h, a5 := k }
  let r2s :=
    { r1s with
      t0 := c2, s0 := x.l2.ushiftRight 31, s1 := x.l1.ushiftRight 31, a3 := r2,
      a4 := r1 }
  let r3s :=
    { r2s with
      t0 := b5, t1 := b4, s0 := x.l4.ushiftRight 31, s1 := x.l3.ushiftRight 31,
      a4 := r4 }
  let r4s :=
    { r3s with
      t0 := b7, s1 := x.l5.ushiftRight 31, a2 := r7, a3 := d6, a4 := r6,
      a5 := k7 }
  -- Chunk 1 (15 ops): basePc .. basePc + 42
  have hchk1 := slBlock4S_exec hc.1 (r := r₀) (r' := r1s) (im := im₀) (im' := im1)
    (pops := []) (pops' := []) (tr := feDblTrace1 basePc outPtr xPtr) hload
    (by
      simp only [feDblBlock1, SLBlock4PreS, Mini4PreS, execMini4S, SRegs.get, SRegs.set,
        ha0', ha1', hzero, ho24, ho28]
      exact ⟨isLocalWordAddr_off hx.1 (k := 7) (by omega),
        isLocalWordAddr_off hx.1 (k := 6) (by omega),
        trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        hx.1, trivial, trivial, trivial, hout.1, trivial⟩)
    (by
      simp only [feDblBlock1, feDblTrace1, evalSLBlock4S, execMini4S, evalBinOp4, evalImmOp4,
        SRegs.get, SRegs.set, r1s, im1, ha0', ha1', hzero, ho24, ho28, hs31, hs1,
        h7r, h6r, h0r, ← hcc, ← hu7, ← hh, ← hk, ← hr0])
  -- Chunk 2 (14 ops): basePc + 42 .. basePc + 80
  have h1r1 : im1.readWord ((xPtr + 4#32).extractLsb' 2 10) = x.l1 := by
    simp only [im1, hskip0 _ 1 _ (by decide) (by decide), h1r]
  have h1r2 : (im1.writeWord ((outPtr + 4#32).extractLsb' 2 10) r1).readWord
      ((xPtr + 8#32).extractLsb' 2 10) = x.l2 := by
    simp only [im1, hskip _ 1 2 _ (by decide) (by decide) (by decide),
      hskip0 _ 2 _ (by decide) (by decide), h2r]
  have hchk2 := slBlock4S_exec hc.2.1 (r := r1s) (r' := r2s) (im := im1) (im' := im2)
    (pops := []) (pops' := []) (tr := feDblTrace2 basePc outPtr xPtr) hchk1.2
    (by
      simp only [feDblBlock2, SLBlock4PreS, Mini4PreS, execMini4S, SRegs.get, SRegs.set,
        r1s, ha0', ha1', ho4, ho8]
      exact ⟨isLocalWordAddr_off hx.1 (k := 1) (by omega), trivial, trivial, trivial, trivial,
        trivial,
        isCoreStackAddr_off hout.1 (k := 1) (by omega), trivial,
        isLocalWordAddr_off hx.1 (k := 2) (by omega), trivial, trivial, trivial, trivial,
        isCoreStackAddr_off hout.1 (k := 2) (by omega), trivial⟩)
    (by
      simp only [feDblBlock2, feDblTrace2, evalSLBlock4S, execMini4S, evalBinOp4, evalImmOp4,
        SRegs.get, SRegs.set, r1s, r2s, im2, ha0', ha1', ho4, ho8, hs31, hs1,
        h1r1, ← hc1, ← hu1, ← hr1, ← hc2, h1r2, ← hu2, ← hr2])
  -- Chunk 3 (16 ops): basePc + 80 .. basePc + 130
  have h2r3 : im2.readWord ((xPtr + 12#32).extractLsb' 2 10) = x.l3 := by
    simp only [im2, im1, hskip _ 2 3 _ (by decide) (by decide) (by decide),
      hskip _ 1 3 _ (by decide) (by decide) (by decide), hskip0 _ 3 _ (by decide) (by decide), h3r]
  have h2r4 : (im2.writeWord ((outPtr + 12#32).extractLsb' 2 10) r3).readWord
      ((xPtr + 16#32).extractLsb' 2 10) = x.l4 := by
    simp only [im2, im1, hskip _ 3 4 _ (by decide) (by decide) (by decide),
      hskip _ 2 4 _ (by decide) (by decide) (by decide),
        hskip _ 1 4 _ (by decide) (by decide) (by decide),
      hskip0 _ 4 _ (by decide) (by decide), h4r]
  have hchk3 := slBlock4S_exec hc.2.2.1 (r := r2s) (r' := r3s) (im := im2) (im' := im3)
    (pops := []) (pops' := []) (tr := feDblTrace3 basePc outPtr xPtr) hchk2.2
    (by
      simp only [feDblBlock3, SLBlock4PreS, Mini4PreS, execMini4S, SRegs.get, SRegs.set,
        r2s, r1s, ha0', ha1', ho12, ho16]
      exact ⟨trivial, trivial, isLocalWordAddr_off hx.1 (k := 3) (by omega), trivial, trivial,
        trivial,
        trivial, trivial, isCoreStackAddr_off hout.1 (k := 3) (by omega),
        isLocalWordAddr_off hx.1 (k := 4) (by omega), trivial, trivial, trivial, trivial, trivial,
        isCoreStackAddr_off hout.1 (k := 4) (by omega), trivial⟩)
    (by
      dsimp only [feDblBlock3, feDblTrace3, evalSLBlock4S, execMini4S, evalBinOp4, evalImmOp4,
        SRegs.get, SRegs.set, r2s, r1s, r3s, im3]
      simp only [ha0', ha1', ho12, ho16, hs31, hs1]
      rw [← hc3, ← hb3, h2r3, ← hu3, ← hb4, ← hr3, h2r4, ← hu4, ← hb5, ← hr4])
  -- Chunk 4 (17 ops): basePc + 130 .. basePc + 178
  have h3r5 : im3.readWord ((xPtr + 20#32).extractLsb' 2 10) = x.l5 := by
    simp only [im3, im2, im1, hskip _ 4 5 _ (by decide) (by decide) (by decide),
      hskip _ 3 5 _ (by decide) (by decide) (by decide),
        hskip _ 2 5 _ (by decide) (by decide) (by decide),
      hskip _ 1 5 _ (by decide) (by decide) (by decide), hskip0 _ 5 _ (by decide) (by decide), h5r]
  have hchk4 := slBlock4S_exec hc.2.2.2.1 (r := r3s) (r' := r4s) (im := im3) (im' := im4)
    (pops := []) (pops' := []) (tr := feDblTrace4 basePc outPtr xPtr) hchk3.2
    (by
      simp only [feDblBlock4, SLBlock4PreS, Mini4PreS, execMini4S, SRegs.get, SRegs.set,
        r3s, r2s, r1s, ha0', ha1', ho20, ho24, ho28]
      exact ⟨isLocalWordAddr_off hx.1 (k := 5) (by omega), trivial, trivial, trivial, trivial,
        trivial,
        isCoreStackAddr_off hout.1 (k := 5) (by omega), trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, isCoreStackAddr_off hout.1 (k := 6) (by omega), trivial,
        isCoreStackAddr_off hout.1 (k := 7) (by omega), trivial⟩)
    (by
      simp only [feDblBlock4, feDblTrace4, evalSLBlock4S, execMini4S, evalBinOp4, evalImmOp4,
        SRegs.get, SRegs.set, r3s, r2s, r1s, r4s, im4, ha0', ha1', ho20, ho24, ho28, hs31, hs1,
        BitVec.zero_add, h3r5, ← hu5, ← hb6, ← hr5, ← hd6, ← hu6, ← hb7, ← hr6, ← hk7, ← hr7])
  have hret := retS_exec hc.2.2.2.2 r4s im4 hchk4.2
  have he1 : slBlockEndPc basePc (feDblBlock1 basePc) = basePc + 42 := by
    simp only [feDblBlock1, slBlockEndPc]
  have he2 : slBlockEndPc (basePc + 42) (feDblBlock2 basePc) = basePc + 80 := by
    simp only [feDblBlock2, slBlockEndPc]
  have he3 : slBlockEndPc (basePc + 80) (feDblBlock3 basePc) = basePc + 130 := by
    simp only [feDblBlock3, slBlockEndPc]
  have he4 : slBlockEndPc (basePc + 130) (feDblBlock4 basePc) = basePc + 178 := by
    simp only [feDblBlock4, slBlockEndPc]
  rw [he1] at hchk1; rw [he2] at hchk2; rw [he3] at hchk3; rw [he4] at hchk4
  have hall := (((hchk1.1.trans hchk2.1).trans hchk3.1).trans hchk4.1).trans hret
  refine hall.conseq (fun c im ⟨hc, him⟩ => ⟨hc.trans hc0Eq.symm, him⟩) fun c' im' ⟨hc', him'⟩ => ?_
  subst hc' him'
  have harith :=
    feDbl_arith x c u7 h k r0 c1 u1 r1 c2 u2 r2 c3 b3 u3 b4 r3 u4 b5 r4 u5 b6 r5 d6 u6 b7 r6 k7 r7
    hcc hu7 hh hk hr0 hc1 hu1 hr1 hc2 hu2 hr2 hc3 hb3 hu3 hb4 hr3 hu4 hb5 hr4 hu5 hb6 hr5 hd6 hu6
      hb7 hr6 hk7 hr7
  refine ⟨hchk4.2, rfl, rfl, by show r4s.ra &&& ~~~1#32 = ra &&& ~~~1#32; rw [hra'], ?_, ?_, ?_, ?_⟩
  · have hp := regsPreservedExcept_toCore r₀ r4s (BitVec.ofNat 32 basePc)
      (r4s.ra &&& ~~~1#32) [.tp, .t0, .t1, .s0, .s1, .a2, .a3, .a4, .a5] fun reg hr hni => by
      cases reg <;> first | rfl | (simp only [Reg.toNat] at hr; omega) |
        (simp only [Reg.tp, Reg.t0, Reg.t1, Reg.s0, Reg.s1, Reg.a2, Reg.a3, Reg.a4, Reg.a5,
          List.mem_cons, true_or, or_true, not_true_eq_false] at hni)
    rwa [hc0Eq] at hp
  · rw [him4Eq, imemReadFe8_write8 im₀ hout.1.2.2 hout.2]
    exact harith.1
  · rw [him4Eq, imemReadFe8_write8 im₀ hout.1.2.2 hout.2]
    exact harith.2
  · rw [him4Eq]
    exact imemWrite8_agreeOutside im₀ hout.1.2.2 hout.2 _ _ _ _ _ _ _ _

theorem c0_feDbl_cert : FeDblCert 0 0x0604 := by decide +kernel
theorem c1_feDbl_cert : FeDblCert 1 0x05f4 := by decide +kernel

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
