/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.PointMadd
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.CurveBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.SafeGcdMac

/-!
# Verified Phase-1 Odd-Adjusted Signed `2×4` Comb Scalar Multiplication (`0x064c..0x06bc`)

Exact `854,642`-step constant-time `XyzzRun` specification for Phase 0 odd-adjust + `B` shift +
Phase 1 signed `2×4` comb (`0x064c..0x06bc`):
1. Odd-adjust `k' = oddAdjustN256 k` into `B[0..7]` (`1016..1023`) via `cneg_n` (`140` steps).
2. Right-shift `B = (k' >> 1) | 2^255 = combBits 256 k'` (`75` steps).
3. Comb init at `j = 31` (`9,514` steps) + 31-iteration `.Lcomb_lp` (`844,913` steps):
   unconditionally exception-free for EVERY `1 ≤ k < n256` (`comb1Core_exception_free`),
   producing `(X_mont, ZZ_mont)` at `955..962` and `971..978` with `ZZ_mont % p256 ≠ 0` and
   `X_mont * ZZ_mont⁻¹ ≡ (k · G).x (mod p256)`, while preserving `sp = 0x0eec#32`,
   `f0.entries = []`, `F123Eq`, `FsRodataLoaded`, and `240(sp)` (`start_cycle`, word `1015`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

@[expose] public section

/-! ## 1. Pure Montgomery XYZZ & `B`-Shift Arithmetic Lemmas -/

private theorem toMont_one_words :
    xyzzWordsVal [1#32, 0#32, 0#32, 0xffffffff#32, 0xffffffff#32, 0xffffffff#32, 0xfffffffe#32,
      0#32] = toMont 1 := by
  decide +kernel

private theorem combBits_256_eq (k' : Nat) :
    combBits 256 k' = k' / 2 + 2 ^ 255 := by
  unfold combBits
  have : 256 - 1 = 255 := rfl
  rw [this, Nat.add_comm]

private theorem getColNeg_j31_hi (bVal : Nat) (hge : 2 ^ 255 ≤ bVal) (hlt : bVal < 2 ^ 256) :
    getColNeg bVal true 31 = false := by
  unfold getColNeg getColRaw natBit
  have hbit : bVal / 2 ^ (32 + 31 + 192) % 2 = 1 := by
    have h255 : 32 + 31 + 192 = 255 := by decide
    rw [h255]
    omega
  simp only [↓reduceIte, hbit, decide_eq_false_iff_not]
  omega

private theorem memReadWords_congr_cl {m₁ m₂ : BitVec 10 → BitVec 32} {b n : Nat}
    (h : ∀ j, j < n → m₁ (BitVec.ofNat 10 (b + j)) = m₂ (BitVec.ofNat 10 (b + j))) :
    memReadWords m₁ b n = memReadWords m₂ b n := by
  induction n generalizing b with
  | zero => rfl
  | succ k ih =>
    simp only [memReadWords]
    congr 1
    · simpa using h 0 (Nat.zero_lt_succ k)
    · exact ih fun j hj => by rw [Nat.add_right_comm]; exact h (j + 1) (Nat.succ_lt_succ hj)

private theorem fsReadWords_roTbl2x4X {fs : XyzzFastState} (hro : FsRodataLoaded fs.mem)
    (isHi : Bool) (idx : Nat) (hidx : idx < 8) :
    fsReadWords fs (695 + (if isHi then 128 else 0) + 16 * idx) 8 = roTbl2x4XWords isHi idx := by
  have h := fsReadWords_rodata_slice hro (28 + (if isHi then 128 else 0) + 16 * idx) 8
    (by rw [xyzzRodataWords_length]; cases isHi <;> simp <;> omega)
  rwa [show 667 + (28 + (if isHi then 128 else 0) + 16 * idx) =
    695 + (if isHi then 128 else 0) + 16 * idx by omega] at h

private theorem fsReadWords_roTbl2x4Y {fs : XyzzFastState} (hro : FsRodataLoaded fs.mem)
    (isHi : Bool) (idx : Nat) (hidx : idx < 8) :
    fsReadWords fs (695 + (if isHi then 128 else 0) + 16 * idx + 8) 8 = roTbl2x4YWords isHi idx :=
      by
  have h := fsReadWords_rodata_slice hro (28 + (if isHi then 128 else 0) + 16 * idx + 8) 8
    (by rw [xyzzRodataWords_length]; cases isHi <;> simp <;> omega)
  rwa [show 667 + (28 + (if isHi then 128 else 0) + 16 * idx + 8) =
    695 + (if isHi then 128 else 0) + 16 * idx + 8 by omega] at h

private theorem fromMont_mod_eq {a b : Nat} (h : a % p256 = b % p256) :
    fromMont a = fromMont b := by
  unfold fromMont; rw [Nat.mul_mod, h, ← Nat.mul_mod]

private theorem fromMont_montSqr (a : Nat) : fromMont (montSqr a) = fpSqr (fromMont a) :=
  fromMont_montMul a a

private theorem xyzzPt_fromMont_modEq {P Q : XyzzPt} (h : XyzzPtModEq P Q) :
    XyzzPtModEq (xyzzFromMont P) (xyzzFromMont Q) := by
  unfold XyzzPtModEq at h ⊢
  unfold xyzzFromMont
  dsimp only
  rw [fromMont_mod_eq h.1, fromMont_mod_eq h.2.1, fromMont_mod_eq h.2.2.1,
    fromMont_mod_eq h.2.2.2]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem xyzzDblMont_fromMont (P : XyzzPt) :
    XyzzPtModEq (xyzzFromMont (xyzzDblMont P)) (xyzzDbl (xyzzFromMont P)) := by
  have h : xyzzFromMont (xyzzDblMont P) = xyzzDbl (xyzzFromMont P) := by
    simp only [xyzzFromMont, xyzzDblMont, xyzzDbl, fromMont_fpAdd, fromMont_fpSub,
      fromMont_montMul, fromMont_montSqr]
  rw [h]; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem xyzzMaddMont_fromMont_eq (P : XyzzPt) {x2m y2m x2 y2 : Nat}
    (hx : x2m % p256 = toMont x2 % p256) (hy : y2m % p256 = toMont y2) :
    XyzzPtModEq (xyzzFromMont (xyzzMaddMont P x2m y2m)) (xyzzMadd (xyzzFromMont P) x2 y2) := by
  have hx' : fromMont x2m = x2 % p256 := (fromMont_mod_eq hx).trans (fromMont_toMont x2)
  have hy' : fromMont y2m = y2 % p256 := by
    have h1 : fromMont y2m = fromMont (toMont y2) := by
      unfold fromMont; rw [Nat.mul_mod, hy, Nat.mul_mod_mod]
    exact h1.trans (fromMont_toMont y2)
  have h1 : xyzzFromMont (xyzzMaddMont P x2m y2m) =
      xyzzMadd (xyzzFromMont P) (x2 % p256) (y2 % p256) := by
    simp only [xyzzFromMont, xyzzMaddMont, xyzzMadd, fromMont_fpAdd, fromMont_fpSub,
      fromMont_montMul, fromMont_montSqr, hx', hy']
  have h2 : xyzzMadd (xyzzFromMont P) (x2 % p256) (y2 % p256) = xyzzMadd (xyzzFromMont P) x2 y2 :=
    by
    simp only [xyzzMadd, fpMul, Nat.mod_mul_mod]
  rw [h1, h2]; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem xyzzRep_of_modEq {P Q : XyzzPt} {x y : Nat}
    (h : XyzzPtModEq P Q) (hQ : Q.representsAff x y) : P.representsAff x y := by
  unfold XyzzPt.representsAff at hQ ⊢
  rcases hQ with ⟨hzz, hcube, hx, hy⟩
  have hsq : ∀ a b, a % p256 = b % p256 → a * a % p256 = b * b % p256 := fun a b hab => by
    rw [Nat.mul_mod, hab, ← Nat.mul_mod]
  refine ⟨by rw [h.2.2.1]; exact hzz, ?_, ?_, ?_⟩
  · unfold fpMul fpSqr at hcube ⊢
    rw [Nat.mul_mod, hsq P.ZZ Q.ZZ h.2.2.1, h.2.2.1, ← Nat.mul_mod, hsq P.ZZZ Q.ZZZ h.2.2.2]
    exact hcube
  · unfold fpMul at hx ⊢
    rw [h.1, Nat.mul_mod, h.2.2.1, ← Nat.mul_mod]; exact hx
  · unfold fpMul at hy ⊢
    rw [h.2.1, Nat.mul_mod, h.2.2.2, ← Nat.mul_mod]; exact hy

private theorem testBit_add_two_pow_lt (x n k : Nat) (hk : k < n) :
    (x + 2 ^ n).testBit k = x.testBit k := by
  have hpow : 2 ^ n = 2 ^ k * (2 * 2 ^ (n - 1 - k)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  rw [hpow, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.add_mul_mod_self_left]

private theorem shr_word_val (w carry : BitVec 32) :
    ((w >>> 1) ||| (carry <<< 31)).toNat = w.toNat / 2 + 2 ^ 31 * (carry.toNat % 2) := by
  have hw := w.isLt
  have h1 : (w >>> 1).toNat = w.toNat / 2 := by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h2 : (carry <<< 31).toNat = 2 ^ 31 * (carry.toNat % 2) := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hc := carry.isLt
    omega
  rw [BitVec.toNat_or, h1, h2]
  rcases (show carry.toNat % 2 = 0 ∨ carry.toNat % 2 = 1 by omega) with hc0 | hc1
  · simp [hc0]
  · rw [hc1, Nat.mul_one]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hk : k = 31
    · subst hk
      have hlt : w.toNat / 2 < 2 ^ 31 := by omega
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.add_div_right _ (by decide : 0 < 2 ^ 31), Nat.div_eq_of_lt hlt]
    · by_cases hk31 : k < 31
      · have hne : decide (31 = k) = false := by simp [Ne.symm hk]
        rw [hne, Bool.or_false, testBit_add_two_pow_lt (w.toNat / 2) 31 k hk31]
      · have hne : decide (31 = k) = false := by simp [Ne.symm hk]
        rw [hne, Bool.or_false]
        have hlt1 : w.toNat / 2 < 2 ^ k :=
          Nat.lt_of_lt_of_le (show w.toNat / 2 < 2 ^ 32 by omega)
            (Nat.pow_le_pow_right (by decide) (by omega))
        have hlt2 : w.toNat / 2 + 2 ^ 31 < 2 ^ k :=
          Nat.lt_of_lt_of_le (show w.toNat / 2 + 2 ^ 31 < 2 ^ 32 by omega)
            (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

private theorem combSlice_acc_abs_le (b n : Nat) :
    ((combSliceAccAux b 0 32 n).natAbs : Int) ≤
      ((2 ^ n - 1 : Nat) : Int) * (2 ^ 224 + 2 ^ 192 + 2 ^ 160 + 2 ^ 128 + 2 ^ 96 + 2 ^ 64 +
        2 ^ 32 + 1) := by
  let S : Int := 2 ^ 224 + 2 ^ 192 + 2 ^ 160 + 2 ^ 128 + 2 ^ 96 + 2 ^ 64 + 2 ^ 32 + 1
  have hTooth : ∀ B j, ((combTooth4 b B 64 j).natAbs : Int) ≤ 2 ^ 192 + 2 ^ 128 + 2 ^ 64 + 1 :=
    fun B j => by
    unfold combTooth4
    have hsb : ∀ m, ((signedBit b m).natAbs : Int) = 1 := fun m => by
      unfold signedBit natBit; omega
    have h1 := Int.natAbs_add_le (signedBit b (B + j)) (signedBit b (B + j + 64) * 2 ^ 64)
    have h2 := Int.natAbs_add_le (signedBit b (B + j) + signedBit b (B + j + 64) * 2 ^ 64)
      (signedBit b (B + j + 2 * 64) * 2 ^ (2 * 64))
    have h3 := Int.natAbs_add_le
      (signedBit b (B + j) + signedBit b (B + j + 64) * 2 ^ 64 +
        signedBit b (B + j + 2 * 64) * 2 ^ (2 * 64))
      (signedBit b (B + j + 3 * 64) * 2 ^ (3 * 64))
    have hm : ∀ (m e : Nat), ((signedBit b m * (2 : Int) ^ e).natAbs : Int) = (2 : Int) ^ e :=
      fun m e => by
      rw [Int.natAbs_mul, Int.natCast_mul, hsb m, Int.one_mul,
        show ((2 : Int) ^ e).natAbs = 2 ^ e by exact_mod_cast Int.natAbs_natCast (2 ^ e)]
      rfl
    have h0 := hsb (B + j)
    have h64 := hm (B + j + 64) 64
    have h128 := hm (B + j + 2 * 64) (2 * 64)
    have h192 := hm (B + j + 3 * 64) (3 * 64)
    omega
  have hStep : ∀ j, ((combSliceHi b 0 32 j + combSliceLo b 0 32 j).natAbs : Int) ≤ S := fun j => by
    have hhi : ((combSliceHi b 0 32 j).natAbs : Int) ≤ 2 ^ 224 + 2 ^ 160 + 2 ^ 96 + 2 ^ 32 := by
      unfold combSliceHi
      rw [Int.natAbs_mul, Int.natCast_mul,
        show ((2 : Int) ^ (0 + 32)).natAbs = 2 ^ 32 by decide]
      have ht : ((combTooth4 b (0 + 32) (2 * 32) j).natAbs : Int) ≤ 2 ^ 192 + 2 ^ 128 + 2 ^ 64 +
        1 :=
        hTooth (0 + 32) j
      have h32 : ((2 ^ 32 : Nat) : Int) = 2 ^ 32 := by decide
      rw [h32]
      have hmul := Int.mul_le_mul_of_nonneg_left ht (by decide : (0 : Int) ≤ 2 ^ 32)
      have hmul' : ((combTooth4 b (0 + 32) (2 * 32) j).natAbs : Int) * (2 ^ 32 : Int) ≤
          (2 ^ 32 : Int) * (2 ^ 192 + 2 ^ 128 + 2 ^ 64 + 1) := by
        rw [Int.mul_comm]; exact hmul
      exact Int.le_trans hmul' (by decide +kernel)
    have hlo : ((combSliceLo b 0 32 j).natAbs : Int) ≤ 2 ^ 192 + 2 ^ 128 + 2 ^ 64 + 1 := by
      unfold combSliceLo
      rw [Int.natAbs_mul, Int.natCast_mul, show ((2 : Int) ^ 0).natAbs = 1 by decide]
      have ht : ((combTooth4 b 0 (2 * 32) j).natAbs : Int) ≤ 2 ^ 192 + 2 ^ 128 + 2 ^ 64 + 1 :=
        hTooth 0 j
      have h1 : ((1 : Nat) : Int) = 1 := rfl
      rw [h1, Int.mul_one]
      exact ht
    have htri := Int.natAbs_add_le (combSliceHi b 0 32 j) (combSliceLo b 0 32 j)
    dsimp only [S]; omega
  induction n with
  | zero => simp [combSliceAccAux]
  | succ k ih =>
    simp only [combSliceAccAux]
    have h1 := Int.natAbs_add_le (2 * combSliceAccAux b 0 32 k)
      (combSliceHi b 0 32 (32 - 1 - k) + combSliceLo b 0 32 (32 - 1 - k))
    have h2 : (2 * combSliceAccAux b 0 32 k).natAbs = 2 * (combSliceAccAux b 0 32 k).natAbs := by
      rw [Int.natAbs_mul]; rfl
    have h3 := hStep (32 - 1 - k)
    have hpow : ((2 ^ (k + 1) - 1 : Nat) : Int) = 2 * ((2 ^ k - 1 : Nat) : Int) + 1 := by
      have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega
    rw [Int.add_assoc] at *
    have hle : ((2 * combSliceAccAux b 0 32 k +
        (combSliceHi b 0 32 (32 - 1 - k) + combSliceLo b 0 32 (32 - 1 - k))).natAbs : Int) ≤
        2 * ((combSliceAccAux b 0 32 k).natAbs : Int) +
        ((combSliceHi b 0 32 (32 - 1 - k) + combSliceLo b 0 32 (32 - 1 - k)).natAbs : Int) := by
      omega
    have hmul : 2 * ((combSliceAccAux b 0 32 k).natAbs : Int) ≤
        2 * (((2 ^ k - 1 : Nat) : Int) * S) := Int.mul_le_mul_of_nonneg_left ih (by decide)
    rw [hpow, Int.add_mul, Int.one_mul, Int.mul_assoc]
    exact Int.le_trans hle (Int.add_le_add hmul h3)

/-! ## 2. Instruction Sequence (`0x064c..0x06ba`), Static Certificate & Traces -/

noncomputable def combOddAdjPreSteps : List (Nat × XyzzFastOp) :=
  [ (2, .lw .x13 .x2 0#32), (2, .andi .x13 .x13 1#32), (4, .addi .x9 .x13 0xffffffff#32)
  , (2, .addi .x10 .x2 0xf4#32), (2, .add .x11 .x0 .x2) ]

noncomputable def combShrPreSteps : List (Nat × XyzzFastOp) :=
  [(2, .addi .x10 .x2 0x110#32), (2, .addi .x14 .x0 1#32), (2, .addi .x11 .x0 8#32)]

noncomputable def combShrBodySteps : List (Nat × XyzzFastOp) :=
  [ (2, .lw .x13 .x10 0#32), (2, .slli .x14 .x14 31), (4, .srli .x15 .x13 1)
  , (2, .or_ .x15 .x15 .x14), (2, .sw .x15 .x10 0#32), (2, .add .x14 .x0 .x13)
  , (2, .addi .x10 .x10 0xfffffffc#32), (2, .addi .x11 .x11 0xffffffff#32) ]

noncomputable def combInitASteps : List (Nat × XyzzFastOp) :=
  [(2, .addi .x13 .x0 0x1f#32), (2, .sw .x13 .x2 0xe0#32), (2, .addi .x10 .x0 1#32)]

noncomputable def combInitBSteps : List (Nat × XyzzFastOp) :=
  [(2, .add .x10 .x0 .x2), (2, .add .x11 .x0 .x14), (2, .addi .x12 .x0 0x10#32)]

noncomputable def combInitZ1Steps : List (Nat × XyzzFastOp) :=
  [ (2, .addi .x10 .x2 0x40#32), (2, .addi .x15 .x0 0#32), (2, .addi .x13 .x0 1#32)
  , (2, .sw .x13 .x10 0#32), (2, .sw .x15 .x10 4#32), (2, .sw .x15 .x10 8#32)
  , (2, .addi .x13 .x0 0xffffffff#32), (2, .sw .x13 .x10 0xc#32) ]

noncomputable def combInitZ2Steps : List (Nat × XyzzFastOp) :=
  [ (2, .sw .x13 .x10 0x10#32), (2, .sw .x13 .x10 0x14#32), (2, .addi .x13 .x0 0xfffffffe#32)
  , (2, .sw .x13 .x10 0x18#32), (2, .sw .x15 .x10 0x1c#32)
  , (2, .addi .x11 .x2 0x40#32), (2, .addi .x10 .x2 0x60#32) ]

noncomputable def combLpDecSteps : List (Nat × XyzzFastOp) :=
  [(2, .addi .x13 .x13 0xffffffff#32), (2, .sw .x13 .x2 0xe0#32)]

noncomputable def combAllSeq : List (Nat × XyzzFastOp) :=
  combOddAdjPreSteps ++ [(2, .jal .x1 0xfffffeaa#32)] ++
  combShrPreSteps ++ combShrBodySteps ++ [(2, .bne .x11 .x0 0xffffffee#32)] ++
  combInitASteps ++ [(2, .jal .x1 0xfffff98e#32)] ++
  combInitBSteps ++ [(2, .jal .x1 0xfffffad6#32)] ++
  combInitZ1Steps ++ combInitZ2Steps ++ [(2, .jal .x1 0xfffffab4#32)] ++
  [(2, .addi .x10 .x0 0#32), (2, .jal .x1 0xfffffa2c#32),
   (2, .lw .x13 .x2 0xe0#32), (2, .beq .x13 .x0 0x12#32)] ++
  combLpDecSteps ++
  [(2, .jal .x1 0xfffff9a4#32), (2, .addi .x10 .x0 1#32), (2, .jal .x1 0xfffffa1e#32),
   (2, .addi .x10 .x0 0#32), (2, .jal .x1 0xfffffa1a#32), (2, .jal .x0 0xffffffee#32)]

private theorem combAllSeq_chk : checkXyzzSeq 0x064c combAllSeq = true := by decide +kernel

private theorem comb_certs :
    checkXyzzBlock 0x064c combOddAdjPreSteps = true ∧
    checkXyzzStep 0x0658 2 (.jal .x1 0xfffffeaa#32) = true ∧
    checkXyzzBlock 0x065a combShrPreSteps = true ∧
    checkXyzzBlock 0x0660 combShrBodySteps = true ∧
    checkXyzzStep 0x0672 2 (.bne .x11 .x0 0xffffffee#32) = true ∧
    checkXyzzBlock 0x0674 combInitASteps = true ∧
    checkXyzzStep 0x067a 2 (.jal .x1 0xfffff98e#32) = true ∧
    checkXyzzBlock 0x067c combInitBSteps = true ∧
    checkXyzzStep 0x0682 2 (.jal .x1 0xfffffad6#32) = true ∧
    checkXyzzBlock 0x0684 combInitZ1Steps = true ∧
    checkXyzzBlock 0x0694 combInitZ2Steps = true ∧
    checkXyzzStep 0x06a2 2 (.jal .x1 0xfffffab4#32) = true ∧
    checkXyzzStep 0x06a4 2 (.addi .x10 .x0 0#32) = true ∧
    checkXyzzStep 0x06a6 2 (.jal .x1 0xfffffa2c#32) = true ∧
    checkXyzzStep 0x06a8 2 (.lw .x13 .x2 0xe0#32) = true ∧
    checkXyzzStep 0x06aa 2 (.beq .x13 .x0 0x12#32) = true ∧
    checkXyzzBlock 0x06ac combLpDecSteps = true ∧
    checkXyzzStep 0x06b0 2 (.jal .x1 0xfffff9a4#32) = true ∧
    checkXyzzStep 0x06b2 2 (.addi .x10 .x0 1#32) = true ∧
    checkXyzzStep 0x06b4 2 (.jal .x1 0xfffffa1e#32) = true ∧
    checkXyzzStep 0x06b6 2 (.addi .x10 .x0 0#32) = true ∧
    checkXyzzStep 0x06b8 2 (.jal .x1 0xfffffa1a#32) = true ∧
    checkXyzzStep 0x06ba 2 (.jal .x0 0xffffffee#32) = true := by
  have h0 : checkXyzzSeq 0x064c (combAllSeq.drop 0) = true := combAllSeq_chk
  have ⟨bOA, r⟩ := checkXyzzSeq_split_drop (n := 5) (pc' := 0x0658) h0 rfl
  have ⟨jCn, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0xfffffeaa#32) (pc' :=
    0x065a) r rfl rfl
  have ⟨bSP, r⟩ := checkXyzzSeq_split_drop (n := 3) (pc' := 0x0660) r rfl
  have ⟨bSB, r⟩ := checkXyzzSeq_split_drop (n := 8) (pc' := 0x0672) r rfl
  have ⟨sSB, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .bne .x11 .x0 0xffffffee#32) (pc' :=
    0x0674) r rfl rfl
  have ⟨bIA, r⟩ := checkXyzzSeq_split_drop (n := 3) (pc' := 0x067a) r rfl
  have ⟨jGC, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0xfffff98e#32) (pc' :=
    0x067c) r rfl rfl
  have ⟨bIB, r⟩ := checkXyzzSeq_split_drop (n := 3) (pc' := 0x0682) r rfl
  have ⟨jCW, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0xfffffad6#32) (pc' :=
    0x0684) r rfl rfl
  have ⟨bZ1, r⟩ := checkXyzzSeq_split_drop (n := 8) (pc' := 0x0694) r rfl
  have ⟨bZ2, r⟩ := checkXyzzSeq_split_drop (n := 7) (pc' := 0x06a2) r rfl
  have ⟨jC8, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0xfffffab4#32) (pc' :=
    0x06a4) r rfl rfl
  have ⟨sL0, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .addi .x10 .x0 0#32) (pc' :=
    0x06a6) r rfl rfl
  have ⟨jM0, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0xfffffa2c#32) (pc' :=
    0x06a8) r rfl rfl
  have ⟨sLw, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .lw .x13 .x2 0xe0#32) (pc' :=
    0x06aa) r rfl rfl
  have ⟨sBq, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .beq .x13 .x0 0x12#32) (pc' :=
    0x06ac) r rfl rfl
  have ⟨bDc, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x06b0) r rfl
  have ⟨jDb, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0xfffff9a4#32) (pc' :=
    0x06b2) r rfl rfl
  have ⟨sL1, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .addi .x10 .x0 1#32) (pc' :=
    0x06b4) r rfl rfl
  have ⟨jMH, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0xfffffa1e#32) (pc' :=
    0x06b6) r rfl rfl
  have ⟨sL2, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .addi .x10 .x0 0#32) (pc' :=
    0x06b8) r rfl rfl
  have ⟨jML, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0xfffffa1a#32) (pc' :=
    0x06ba) r rfl rfl
  have ⟨sJL, _⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x0 0xffffffee#32) (pc' :=
    0x06bc) r rfl rfl
  exact ⟨checkXyzzBlock_of_seq bOA (by decide), jCn, checkXyzzBlock_of_seq bSP (by decide),
    checkXyzzBlock_of_seq bSB (by decide), sSB, checkXyzzBlock_of_seq bIA (by decide), jGC,
    checkXyzzBlock_of_seq bIB (by decide), jCW, checkXyzzBlock_of_seq bZ1 (by decide),
    checkXyzzBlock_of_seq bZ2 (by decide), jC8, sL0, jM0, sLw, sBq,
    checkXyzzBlock_of_seq bDc (by decide), jDb, sL1, jMH, sL2, jML, sJL⟩

private theorem combRetPcs_ok :
    checkValidRetPcs [0x065a, 0x067c, 0x0684, 0x06a4, 0x06a8, 0x06b2, 0x06b6, 0x06ba] = true := by
  decide +kernel

noncomputable def cNsObs (pc : BitVec 32) : XyzzObsStepClass :=
  { pc := pc, memClass := .none, status := some .stepped }

noncomputable def cLdObs (pc addr : BitVec 32) : XyzzObsStepClass :=
  { pc := pc, memClass := classifyXyzzMemAccess (some (false, addr, 4)), status := some .stepped }

noncomputable def cStObs (pc addr : BitVec 32) : XyzzObsStepClass :=
  { pc := pc, memClass := .exact true addr 4, status := some .stepped }

noncomputable def combShrIterPcs : List (BitVec 32) :=
  blockPcs 0x0660 combShrBodySteps ++ [0x0672#32]

noncomputable def combShrIterObs (i : Nat) : List XyzzObsStepClass :=
  let addr := BitVec.ofNat 32 (4 * (1023 - i))
  [ cLdObs 0x0660#32 addr, cNsObs 0x0662#32, cNsObs 0x0664#32, cNsObs 0x0668#32
  , cStObs 0x066a#32 addr, cNsObs 0x066c#32, cNsObs 0x066e#32, cNsObs 0x0670#32
  , cNsObs 0x0672#32 ]

noncomputable def combPrepPcs : List (BitVec 32) :=
  blockPcs 0x064c combOddAdjPreSteps ++ [0x0658#32] ++ cnegNPcs ++
  blockPcs 0x065a combShrPreSteps ++ (List.range 8).flatMap (fun _ => combShrIterPcs)

noncomputable def combPrepObs : List XyzzObsStepClass :=
  [ cLdObs 0x064c#32 0x0eec#32, cNsObs 0x064e#32, cNsObs 0x0650#32
  , cNsObs 0x0654#32, cNsObs 0x0656#32, cNsObs 0x0658#32 ] ++
  cnegNObs 0x0fe0#32 0x0eec#32 ++
  [ cNsObs 0x065a#32, cNsObs 0x065c#32, cNsObs 0x065e#32 ] ++
  (List.range 8).flatMap combShrIterObs

noncomputable def combInitCopyObs : List XyzzObsStepClass :=
  (List.range 16).flatMap (fun i =>
    [ { pc := 0x0158#32, memClass := .privCombTblRead, status := some .stepped }
    , cStObs 0x015a#32 (0x0eec#32 + BitVec.ofNat 32 (4 * i))
    , cNsObs 0x015c#32, cNsObs 0x015e#32, cNsObs 0x0160#32, cNsObs 0x0162#32 ]) ++
  [cNsObs 0x0164#32]

noncomputable def combInitPrePcs : List (BitVec 32) :=
  blockPcs 0x0674 combInitASteps ++ [0x067a#32] ++ getColPcs ++
  blockPcs 0x067c combInitBSteps ++ [0x0682#32] ++ copyWPcs 16 ++
  blockPcs 0x0684 combInitZ1Steps ++ blockPcs 0x0694 combInitZ2Steps ++ [0x06a2#32] ++
  copyW8Pcs ++ [0x06a4#32, 0x06a6#32]

noncomputable def combInitPreObs : List XyzzObsStepClass :=
  [ cNsObs 0x0674#32, cStObs 0x0676#32 (0x0eec#32 + 224#32), cNsObs 0x0678#32
  , cNsObs 0x067a#32 ] ++ getColObs true ++
  [ cNsObs 0x067c#32, cNsObs 0x067e#32, cNsObs 0x0680#32, cNsObs 0x0682#32 ] ++
  combInitCopyObs ++
  [ cNsObs 0x0684#32, cNsObs 0x0686#32, cNsObs 0x0688#32
  , cStObs 0x068a#32 (0x0eec#32 + 64#32), cStObs 0x068c#32 (0x0eec#32 + 64#32 + 4#32)
  , cStObs 0x068e#32 (0x0eec#32 + 64#32 + 8#32), cNsObs 0x0690#32
  , cStObs 0x0692#32 (0x0eec#32 + 64#32 + 12#32)
  , cStObs 0x0694#32 (0x0eec#32 + 64#32 + 16#32), cStObs 0x0696#32 (0x0eec#32 + 64#32 + 20#32)
  , cNsObs 0x0698#32, cStObs 0x069a#32 (0x0eec#32 + 64#32 + 24#32)
  , cStObs 0x069c#32 (0x0eec#32 + 64#32 + 28#32), cNsObs 0x069e#32, cNsObs 0x06a0#32
  , cNsObs 0x06a2#32 ] ++
  copyW8Obs (0x0eec#32 + 96#32) (0x0eec#32 + 64#32) ++
  [cNsObs 0x06a4#32, cNsObs 0x06a6#32]

noncomputable def combInitPcs : List (BitVec 32) :=
  combInitPrePcs ++ xyzzMaddPcs false

noncomputable def combInitObs : List XyzzObsStepClass :=
  combInitPreObs ++ xyzzMaddObs false false

noncomputable def combLpIterPcs (isLast : Bool) : List (BitVec 32) :=
  [0x06a8#32, 0x06aa#32, 0x06ac#32, 0x06ae#32, 0x06b0#32] ++ xyzzDblPcs ++
  [0x06b2#32, 0x06b4#32] ++ xyzzMaddPcs false ++
  [0x06b6#32, 0x06b8#32] ++ xyzzMaddPcs isLast ++ [0x06ba#32]

noncomputable def combLpIterObs (isLast : Bool) : List XyzzObsStepClass :=
  [ cLdObs 0x06a8#32 (0x0eec#32 + 224#32), cNsObs 0x06aa#32, cNsObs 0x06ac#32
  , cStObs 0x06ae#32 (0x0eec#32 + 224#32), cNsObs 0x06b0#32 ] ++ xyzzDblObs ++
  [cNsObs 0x06b2#32, cNsObs 0x06b4#32] ++ xyzzMaddObs true false ++
  [cNsObs 0x06b6#32, cNsObs 0x06b8#32] ++ xyzzMaddObs false isLast ++ [cNsObs 0x06ba#32]

/-- Exact constant-time PC trace of `0x064c..0x06bc` (`854,642` steps). -/
noncomputable def combFullPcs : List (BitVec 32) :=
  combPrepPcs ++ combInitPcs ++
  (List.range 30).flatMap (fun _ => combLpIterPcs false) ++
  combLpIterPcs true ++ [0x06a8#32, 0x06aa#32]

/-- Exact constant-time observation trace of `0x064c..0x06bc` (`854,642` steps, 0 secret dep). -/
noncomputable def combFullObs : List XyzzObsStepClass :=
  combPrepObs ++ combInitObs ++
  (List.range 30).flatMap (fun _ => combLpIterObs false) ++
  combLpIterObs true ++ [cLdObs 0x06a8#32 (0x0eec#32 + 224#32), cNsObs 0x06aa#32]

/-! ## 3. Odd-Adjust & `B = (k' >> 1) | 2^255` (`0x064c..0x0674`, `215` steps) -/

private theorem comb_shr_iter {fs : XyzzFastState} {carry : BitVec 32} {i : Nat}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0660#32)
    (hx10 : fs.getR .x10 = BitVec.ofNat 32 (4 * (1023 - i)))
    (hx14 : fs.getR .x14 = carry) (hx11 : fs.getR .x11 = BitVec.ofNat 32 (8 - i))
    (hi : i < 8) (hclks : clks.length = 9) :
    let wOld := fs.mem (BitVec.ofNat 10 (1023 - i))
    let wNew := (wOld >>> 1) ||| (carry <<< 31)
    ∃ fs' : XyzzFastState,
      XyzzRun combShrIterPcs (combShrIterObs i) fs clks fs' ∧
      fs'.pc = (if i + 1 = 8 then 0x0674#32 else 0x0660#32) ∧
      fs'.getR .x10 = BitVec.ofNat 32 (4 * (1023 - (i + 1))) ∧
      fs'.getR .x14 = wOld ∧ fs'.getR .x11 = BitVec.ofNat 32 (8 - (i + 1)) ∧
      fs'.getR .x2 = fs.getR .x2 ∧ FifosEq fs' fs ∧
      fs'.mem = fun a => if a == BitVec.ofNat 10 (1023 - i) then wNew else fs.mem a := by
  dsimp only
  let cB := clks.take 8
  let cBr := clks[8]'(by omega)
  have hSplit : clks = cB ++ [cBr] := by
    rw [← List.take_append_drop 8 clks, xyzz_drop_split1 clks 8 (by omega),
      List.drop_eq_nil_of_le (by omega), List.append_nil]
  have hC := comb_certs
  have haN : (BitVec.ofNat 32 (4 * (1023 - i))).toNat = 4 * (1023 - i) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hEx := bv32_aligned_extract
    (show (BitVec.ofNat 32 (4 * (1023 - i))).toNat % 4 = 0 by rw [haN]; omega)
    (off := 0) (by decide) (by rw [haN]; omega)
  simp only [BitVec.add_zero] at hEx
  have hLoEx : 0x0edc ≤ (BitVec.ofNat 32 (4 * (1023 - i))).toNat := by rw [haN]; omega
  have rB := xyzzRun_block_anyClks 0x0660 combShrBodySteps cB fs hpc
    (by simp [cB, combShrBodySteps, hclks]) rfl hC.2.2.2.1 (by
      rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx10
      simp only [blockReady0, blockReady, combShrBodySteps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
        SReg.toReg, BioRegs.get, BioRegs.set, hx10, BitVec.add_zero]
      exact ⟨⟨hEx.1, hEx.2.1⟩, trivial, trivial, trivial,
        ⟨hLoEx, hEx.1, hEx.2.1⟩, trivial, trivial, trivial, trivial⟩)
  obtain ⟨f1, hf1Eq⟩ : ∃ s, execXyzzBlock0 combShrBodySteps fs = s := ⟨_, rfl⟩
  rw [hf1Eq] at rB
  have pc1 : f1.pc = 0x0672#32 := by
    rw [← hf1Eq]; exact execXyzzBlock0_pc combShrBodySteps 0x0660 fs hpc (by decide) (by decide)
  have hObsB : blockObs0 0x0660 combShrBodySteps fs = (combShrIterObs i).take 8 := by
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx10
    simp only [blockObs0, blockObs, combShrIterObs, combShrBodySteps, List.length_cons,
      List.length_nil, List.replicate, List.take_succ_cons, List.take_zero, execXyzzOp, fastOpObs,
      XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hx10, BitVec.add_zero, cLdObs, cNsObs, cStObs]
  have hdec10 : BitVec.ofNat 32 (4 * (1023 - i)) + 0xfffffffc#32 =
      BitVec.ofNat 32 (4 * (1023 - (i + 1))) := by
    apply BitVec.eq_of_toNat_eq
    have hfc : (0xfffffffc#32 : BitVec 32).toNat = 2 ^ 32 - 4 := by decide +kernel
    rw [BitVec.toNat_add, haN, hfc, BitVec.toNat_ofNat]; omega
  have hdec11 : BitVec.ofNat 32 (8 - i) + 0xffffffff#32 = BitVec.ofNat 32 (8 - (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    have hff : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide +kernel
    rw [BitVec.toNat_add, hff, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hidx : (BitVec.ofNat 32 (4 * (1023 - i))).toNat / 4 = 1023 - i := by rw [haN]; omega
  have hf1 : f1.getR .x10 = BitVec.ofNat 32 (4 * (1023 - (i + 1))) ∧
      f1.getR .x14 = fs.mem (BitVec.ofNat 10 (1023 - i)) ∧
      f1.getR .x11 = BitVec.ofNat 32 (8 - (i + 1)) ∧ f1.getR .x2 = fs.getR .x2 ∧
      FifosEq f1 fs ∧
      f1.mem = fun a => if a == BitVec.ofNat 10 (1023 - i) then
        (fs.mem (BitVec.ofNat 10 (1023 - i)) >>> 1) ||| (carry <<< 31) else fs.mem a := by
    rw [← hf1Eq]
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx10 hx14 hx11
    simp only [execXyzzBlock0, execXyzzBlock, combShrBodySteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.writeMem,
      SReg.toReg, BioRegs.get, BioRegs.set, hx10, hx14, hx11, BitVec.add_zero, BitVec.zero_add,
      hEx.2.2, hidx, Nat.zero_div, Nat.add_zero, hdec10, hdec11, FifosEq]
    exact ⟨trivial, trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf1Eq
  rcases hf1 with ⟨x10_1, x14_1, x11_1, x2_1, ff1, m1⟩
  have rBr := xyzzRun_step1 0x0672 2 (.bne .x11 .x0 0xffffffee#32) cBr f1 pc1
    hC.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  have hBrEq : execXyzzOp cBr (.bne .x11 .x0 0xffffffee#32) 2 f1 =
      { f1 with pc := if i + 1 = 8 then 0x0674#32 else 0x0660#32 } := by
    have hx11' : f1.regs.X11 = BitVec.ofNat 32 (8 - (i + 1)) := x11_1
    simp only [execXyzzOp, pc1, hx11', XyzzFastState.getR, SReg.toReg, BioRegs.get]
    by_cases h8 : i + 1 = 8
    · simp [h8]
    · have hne : BitVec.ofNat 32 (7 - i) ≠ 0#32 := by
        intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
      simp [h8, hne]
  rw [hBrEq] at rBr
  have hfull : XyzzRun combShrIterPcs (combShrIterObs i) fs clks
      { f1 with pc := if i + 1 = 8 then 0x0674#32 else 0x0660#32 } :=
    xyzzRun_cast (rB.trans rBr) (by simp only [combShrIterPcs])
      (by rw [hObsB]; simp only [combShrIterObs, fastOpObs, cLdObs, cNsObs, cStObs,
            List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append])
      hSplit.symm
  exact ⟨{ f1 with pc := if i + 1 = 8 then 0x0674#32 else 0x0660#32 }, hfull, rfl,
    x10_1, x14_1, x11_1, x2_1, ff1, m1⟩

private theorem comb_prep_spec {fs : XyzzFastState} {k : Nat} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x064c#32) (hsp : fs.getR .x2 = 0x0eec#32)
    (hro : FsRodataLoaded fs.mem)
    (hkVal : xyzzWordsVal (fsReadWords fs 955 8) = k)
    (hk1 : 1 ≤ k) (hkLt : k < n256) (hclks : clks.length = 215) :
    ∃ fs' : XyzzFastState,
      XyzzRun combPrepPcs combPrepObs fs clks fs' ∧
      fs'.pc = 0x0674#32 ∧ fs'.getR .x2 = 0x0eec#32 ∧
      xyzzWordsVal (fsReadWords fs' 1016 8) = combBits 256 (oddAdjustN256 k) ∧
      FifosEq fs' fs ∧ MemPresOutside 1016 1024 fs'.mem fs.mem := by
  let cOA := clks.take 5
  let cJCn := clks[5]'(by omega)
  let cCn := (clks.drop 6).take 134
  let cSP := (clks.drop 140).take 3
  let cSh := clks.drop 143
  have hSplit : clks = cOA ++ [cJCn] ++ cCn ++ cSP ++ cSh := by
    calc clks = cOA ++ clks.drop 5 := (List.take_append_drop 5 clks).symm
      _ = cOA ++ [cJCn] ++ clks.drop 6 := by rw [xyzz_drop_split1 clks 5 (by omega)]; simp [cJCn]
      _ = cOA ++ [cJCn] ++ cCn ++ clks.drop 140 := by rw [xyzz_drop_cut clks 6 134]; simp [cCn]
      _ = cOA ++ [cJCn] ++ cCn ++ cSP ++ cSh := by rw [xyzz_drop_cut clks 140 3]; simp [cSP, cSh]
  have hC := comb_certs
  -- 1. Odd-adjust pre + jal cneg_n
  have rOA := xyzzRun_block_anyClks 0x064c combOddAdjPreSteps cOA fs hpc
    (by simp [cOA, combOddAdjPreSteps, hclks]) rfl hC.1 (by
      rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
      simp only [blockReady0, blockReady, combOddAdjPreSteps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, XyzzFastState.getR, SReg.toReg, BioRegs.get, hsp,
        BitVec.add_zero]
      exact ⟨by decide, trivial, trivial, trivial, trivial, trivial⟩)
  obtain ⟨f1, hf1Eq⟩ : ∃ s, execXyzzBlock0 combOddAdjPreSteps fs = s := ⟨_, rfl⟩
  rw [hf1Eq] at rOA
  have pc1 : f1.pc = 0x0658#32 := by
    rw [← hf1Eq]; exact execXyzzBlock0_pc combOddAdjPreSteps 0x064c fs hpc (by decide) (by decide)
  have hObsOA : blockObs0 0x064c combOddAdjPreSteps fs =
      [ cLdObs 0x064c#32 0x0eec#32, cNsObs 0x064e#32, cNsObs 0x0650#32
      , cNsObs 0x0654#32, cNsObs 0x0656#32 ] := by
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
    simp only [blockObs0, blockObs, combOddAdjPreSteps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, XyzzFastState.getR, SReg.toReg, BioRegs.get, hsp, BitVec.add_zero,
      cLdObs, cNsObs]
  let mask : BitVec 32 := if k % 2 = 1 then 0#32 else 0xffffffff#32
  have hk0Mod : (fs.mem 955#10).toNat % 2 = k % 2 := by
    have hsp955 : xyzzWordsVal (fsReadWords fs 955 8) =
        (fs.mem 955#10).toNat + 2 ^ 32 * xyzzWordsVal (fsReadWords fs 956 7) := rfl
    rw [← hkVal, hsp955, show 2 ^ 32 * xyzzWordsVal (fsReadWords fs 956 7) =
      2 * (2 ^ 31 * xyzzWordsVal (fsReadWords fs 956 7)) by omega, Nat.add_mul_mod_self_left]
  have hMaskEq : ((fs.mem 955#10 &&& 1#32) + 0xffffffff#32) = mask := by
    have h1 : (fs.mem 955#10 &&& 1#32).toNat = (fs.mem 955#10).toNat % 2 := by
      rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
    rw [hk0Mod] at h1
    dsimp only [mask]
    by_cases hodd : k % 2 = 1
    · have hbe : fs.mem 955#10 &&& 1#32 = 1#32 := BitVec.eq_of_toNat_eq (by rw [h1, hodd]; rfl)
      simp [hodd, hbe]
    · have h0 : k % 2 = 0 := by omega
      have hbe : fs.mem 955#10 &&& 1#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [h1, h0]; rfl)
      simp [hodd, hbe]
  have hf1 : f1.getR .x2 = 0x0eec#32 ∧ f1.getR .x10 = 0x0fe0#32 ∧ f1.getR .x11 = 0x0eec#32 ∧
      f1.getR .x9 = mask ∧ FifosEq f1 fs ∧ f1.mem = fs.mem := by
    rw [← hf1Eq]
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
    dsimp only at hMaskEq
    simp only [execXyzzBlock0, execXyzzBlock, combOddAdjPreSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hsp, BitVec.add_zero, BitVec.zero_add,
      show (0x0eec#32 : BitVec 32).extractLsb' 2 10 = 955#10 by decide, hMaskEq, FifosEq]
    exact ⟨trivial, by decide, trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf1Eq
  rcases hf1 with ⟨x2_1, x10_1, x11_1, x9_1, ff1, m1⟩
  have rJCn := xyzzRun_step1 0x0658 2 (.jal .x1 0xfffffeaa#32) cJCn f1 pc1
    hC.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f2, hf2Eq⟩ : ∃ s, execXyzzOp cJCn (.jal .x1 0xfffffeaa#32) 2 f1 = s := ⟨_, rfl⟩
  rw [hf2Eq] at rJCn
  have hf2 : f2.pc = 0x0502#32 ∧ f2.getR .x1 = 0x065a#32 ∧ f2.getR .x2 = 0x0eec#32 ∧
      f2.getR .x10 = 0x0fe0#32 ∧ f2.getR .x11 = 0x0eec#32 ∧ f2.getR .x9 = mask ∧
      FifosEq f2 f1 ∧ f2.mem = fs.mem := by
    rw [← hf2Eq]
    rcases f1 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at m1
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_1 x10_1 x11_1 x9_1
    dsimp only at pc1; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, x2_1, x10_1, x11_1, x9_1, m1, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf2Eq
  rcases hf2 with ⟨pc2, x1_2, x2_2, x10_2, x11_2, x9_2, ff2, m2⟩
  have hconstN : fsReadWords f2 675 8 = roConstNWords :=
    fsReadWords_rodata_slice (fs := f2) (m2 ▸ hro) 8 8 (by rw [xyzzRodataWords_length]; decide)
  obtain ⟨f3, k'Ws, rCn, hk'Len, hk'Val, pc3, _, x2_3, _, _, _, ff3, m3⟩ :=
    xyzz_cneg_n_spec (fs := f2) (clks := cCn) pc2 x10_2 x11_2 x9_2 x1_2
      (by dsimp only [mask]; split <;> simp) hconstN (by decide) (by decide) (by decide)
      (by decide) (by decide) (Or.inr (Or.inr (by decide)))
      (by rw [show (0x0eec#32 : BitVec 32).toNat / 4 = 955 by decide,
            ← memReadWords_eq_fsReadWords, m2, memReadWords_eq_fsReadWords, hkVal]; omega)
      (validRetPc_of_check combRetPcs_ok (by simp)) (by simp [cCn, hclks])
  have hk'Eq : xyzzWordsVal (memReadWords f3.mem 1016 8) = oddAdjustN256 k := by
    have hRd : memReadWords f3.mem 1016 8 = k'Ws := by
      rw [m3, show (0x0fe0#32 : BitVec 32).toNat / 4 = 1016 by decide, ← hk'Len]
      exact (memReadWords_eq_fsReadWords
        { f2 with mem := memWriteWords f2.mem 1016 k'Ws } 1016 k'Ws.length).trans
        (fsReadWords_memWriteWords_same f2 1016 k'Ws (by rw [hk'Len]; omega))
    rw [hRd, hk'Val, show (0x0eec#32 : BitVec 32).toNat / 4 = 955 by decide,
      ← memReadWords_eq_fsReadWords, m2, memReadWords_eq_fsReadWords, hkVal]
    unfold oddAdjustN256
    dsimp only [mask]
    by_cases hodd : k % 2 = 1 <;> simp [hodd]
  -- 2. Right-shift pre + 8-iter loop
  have rSP := xyzzRun_block_anyClks 0x065a combShrPreSteps cSP f3 pc3
    (by simp [cSP, combShrPreSteps, hclks]) rfl hC.2.2.1
    (by simp [blockReady0, blockReady, combShrPreSteps, fastOpReady])
  obtain ⟨f4, hf4Eq⟩ : ∃ s, execXyzzBlock0 combShrPreSteps f3 = s := ⟨_, rfl⟩
  rw [hf4Eq] at rSP
  have pc4 : f4.pc = 0x0660#32 := by
    rw [← hf4Eq]; exact execXyzzBlock0_pc combShrPreSteps 0x065a f3 pc3 (by decide) (by decide)
  have hObsSP : blockObs0 0x065a combShrPreSteps f3 =
      [cNsObs 0x065a#32, cNsObs 0x065c#32, cNsObs 0x065e#32] := by
    simp only [blockObs0, blockObs, combShrPreSteps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, cNsObs]
  have hf4 : f4.getR .x10 = BitVec.ofNat 32 (4 * 1023) ∧ f4.getR .x14 = 1#32 ∧
      f4.getR .x11 = 8#32 ∧ f4.getR .x2 = 0x0eec#32 ∧ FifosEq f4 f3 ∧ f4.mem = f3.mem := by
    rw [← hf4Eq]
    have hsp3 := x2_3.trans x2_2
    rcases f3 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp3
    simp only [execXyzzBlock0, execXyzzBlock, combShrPreSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hsp3, FifosEq]
    exact ⟨by decide +kernel, by decide, by decide, trivial, ⟨trivial, trivial, trivial, trivial⟩,
      trivial⟩
  clear hf4Eq
  rcases hf4 with ⟨x10_4, x14_4, x11_4, x2_4, ff4, m4⟩
  -- 8-iter descending shift loop
  have hShLoop : ∀ n : Nat, n ≤ 8 →
      ∀ {cs : List (BitVec 30)}, cs.length = 9 * n →
      ∃ fn : XyzzFastState,
        XyzzRun ((List.range n).flatMap fun _ => combShrIterPcs)
          ((List.range n).flatMap combShrIterObs) f4 cs fn ∧
        fn.pc = (if n = 8 then 0x0674#32 else 0x0660#32) ∧
        fn.getR .x10 = BitVec.ofNat 32 (4 * (1023 - n)) ∧
        fn.getR .x11 = BitVec.ofNat 32 (8 - n) ∧
        fn.getR .x14 = (if n = 0 then 1#32 else f3.mem (BitVec.ofNat 10 (1024 - n))) ∧
        fn.getR .x2 = 0x0eec#32 ∧
        (2 * xyzzWordsVal (memReadWords fn.mem (1024 - n) n) +
          (if n = 0 then 1 else (f3.mem (BitVec.ofNat 10 (1024 - n))).toNat % 2) =
          xyzzWordsVal (memReadWords f3.mem (1024 - n) n) + 2 ^ (32 * n)) ∧
        FifosEq fn f4 ∧ MemPresOutside (1024 - n) 1024 fn.mem f3.mem := by
    intro n hn
    induction n with
    | zero =>
      intro cs hL
      cases cs with
      | cons _ _ => simp at hL
      | nil =>
        exact ⟨f4, XyzzRun.refl f4, by simpa using pc4, x10_4, x11_4, by simpa using x14_4, x2_4,
          by simp [memReadWords, xyzzWordsVal], ⟨rfl, rfl, rfl, rfl⟩,
          m4 ▸ MemPresOutside.refl _ _ _⟩
    | succ k ih =>
      intro cs hL
      let c0 := cs.take (9 * k)
      let c1 := cs.drop (9 * k)
      have hSp : cs = c0 ++ c1 := (List.take_append_drop (9 * k) cs).symm
      obtain ⟨fk, rk, pck, x10k, x11k, x14k, x2k, hInvK, ffk, hprK⟩ :=
        ih (by omega) (cs := c0) (by dsimp only [c0]; rw [List.length_take, hL]; omega)
      have hk8 : k ≠ 8 := by omega
      simp only [hk8, ↓reduceIte] at pck
      obtain ⟨fn, rn, pcn, x10n, x14n, x11n, x2n, ffn, mn⟩ :=
        comb_shr_iter (fs := fk) (i := k) (clks := c1) pck x10k x14k x11k (by omega)
          (by dsimp only [c1]; rw [List.length_drop, hL]; omega)
      have hOldEq : fk.mem (BitVec.ofNat 10 (1023 - k)) = f3.mem (BitVec.ofNat 10 (1023 - k)) :=
        hprK _ (by rw [BitVec.toNat_ofNat]; omega)
      have hrun : XyzzRun ((List.range (k + 1)).flatMap fun _ => combShrIterPcs)
          ((List.range (k + 1)).flatMap combShrIterObs) f4 cs fn :=
        xyzzRun_cast (rk.trans rn)
          (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil])
          (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil])
          hSp.symm
      have hInvN : 2 * xyzzWordsVal (memReadWords fn.mem (1024 - (k + 1)) (k + 1)) +
          (f3.mem (BitVec.ofNat 10 (1024 - (k + 1)))).toNat % 2 =
          xyzzWordsVal (memReadWords f3.mem (1024 - (k + 1)) (k + 1)) + 2 ^ (32 * (k + 1)) := by
        have hSub : 1024 - (k + 1) = 1023 - k := by omega
        have hSub1 : (1023 - k) + 1 = 1024 - k := by omega
        rw [hSub, memReadWords, xyzzWordsVal, memReadWords, xyzzWordsVal, hSub1]
        have hTail : memReadWords fn.mem (1024 - k) k = memReadWords fk.mem (1024 - k) k :=
          memReadWords_congr_cl fun j hj => by
            rw [mn]
            have hne : BitVec.ofNat 10 (1024 - k + j) ≠ BitVec.ofNat 10 (1023 - k) := by
              intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this
              omega
            simp [beq_false_of_ne hne]
        rw [hTail, mn]
        simp only [beq_self_eq_true, ↓reduceIte, hOldEq, shr_word_val]
        have hCar : (if k = 0 then (1#32 : BitVec 32) else f3.mem (BitVec.ofNat 10 (1024 -
          k))).toNat % 2 =
            (if k = 0 then 1 else (f3.mem (BitVec.ofNat 10 (1024 - k))).toNat % 2) := by
          cases k <;> rfl
        rw [hCar]
        have hpow : 2 ^ (32 * (k + 1)) = 2 ^ 32 * 2 ^ (32 * k) := by
          rw [show 32 * (k + 1) = 32 + 32 * k by omega, Nat.pow_add]
        rw [hpow]
        have h32 : 2 * 2 ^ 31 = 2 ^ 32 := by decide
        have hdiv := Nat.div_add_mod (f3.mem (BitVec.ofNat 10 (1023 - k))).toNat 2
        omega
      refine ⟨fn, hrun, pcn, x10n, x11n, by rw [x14n, hOldEq]; simp [show 1024 - (k + 1) = 1023 -
        k by omega],
        x2n.trans x2k, by simpa using hInvN,
        ⟨ffn.1.trans ffk.1, ffn.2.1.trans ffk.2.1, ffn.2.2.1.trans ffk.2.2.1,
         ffn.2.2.2.trans ffk.2.2.2⟩, fun a ha => ?_⟩
      have hne : a ≠ BitVec.ofNat 10 (1023 - k) := by
        intro h; subst h; rw [BitVec.toNat_ofNat] at ha; omega
      rw [mn]; simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact hprK a (by omega)
  obtain ⟨f5, rSh, pc5, _, _, _, x2_5, hInv8, ff5, hpr5⟩ :=
    hShLoop 8 (by decide) (cs := cSh) (by dsimp only [cSh]; rw [List.length_drop, hclks])
  simp only [↓reduceIte] at pc5 hInv8
  have hBVal : xyzzWordsVal (fsReadWords f5 1016 8) = combBits 256 (oddAdjustN256 k) := by
    rw [← memReadWords_eq_fsReadWords]
    have ⟨hodd, _, _, _⟩ := oddAdjustN256_spec hk1 hkLt
    rw [combBits_256_eq]
    have hbit0 : (f3.mem 1016#10).toNat % 2 = 1 := by
      have hsp : xyzzWordsVal (memReadWords f3.mem 1016 8) =
          (f3.mem 1016#10).toNat + 2 ^ 32 * xyzzWordsVal (memReadWords f3.mem 1017 7) := rfl
      rw [← hk'Eq, hsp, show 2 ^ 32 * xyzzWordsVal (memReadWords f3.mem 1017 7) =
        2 * (2 ^ 31 * xyzzWordsVal (memReadWords f3.mem 1017 7)) by omega,
        Nat.add_mul_mod_self_left] at hodd
      exact hodd
    have hInv8' : 2 * xyzzWordsVal (memReadWords f5.mem 1016 8) + (f3.mem 1016#10).toNat % 2 =
        xyzzWordsVal (memReadWords f3.mem 1016 8) + 2 ^ (32 * 8) := hInv8
    rw [hk'Eq, hbit0] at hInv8'
    have h256 : 2 ^ (32 * 8) = 2 * 2 ^ 255 := by decide
    have hdiv := Nat.div_add_mod (oddAdjustN256 k) 2
    omega
  have hfull : XyzzRun combPrepPcs combPrepObs fs clks f5 :=
    xyzzRun_cast ((((rOA.trans rJCn).trans rCn).trans rSP).trans rSh)
      (by simp only [combPrepPcs, List.append_assoc])
      (by rw [hObsOA, hObsSP]
          simp only [combPrepObs, fastOpObs, cLdObs, cNsObs, List.append_assoc, List.cons_append,
            List.nil_append])
      hSplit.symm
  refine ⟨f5, hfull, pc5, x2_5, hBVal,
    ⟨ff5.1.trans (ff4.1.trans (ff3.1.trans (ff2.1.trans ff1.1))),
     ff5.2.1.trans (ff4.2.1.trans (ff3.2.1.trans (ff2.2.1.trans ff1.2.1))),
     ff5.2.2.1.trans (ff4.2.2.1.trans (ff3.2.2.1.trans (ff2.2.2.1.trans ff1.2.2.1))),
     ff5.2.2.2.trans (ff4.2.2.2.trans (ff3.2.2.2.trans (ff2.2.2.2.trans ff1.2.2.2)))⟩,
    fun a ha => ?_⟩
  rw [hpr5 a ha, m3, show (0x0fe0#32 : BitVec 32).toNat / 4 = 1016 by decide,
    memWriteWords_out (by rw [hk'Len]; omega) (by rw [hk'Len]; omega), m2]

/-! ## 4. Comb Init (`0x0674..0x06a8`, `9,514` steps) & Comb Loop (`0x06a8..0x06bc`, `844,913`
steps) -/

private theorem comb_init_setup {fs : XyzzFastState} {k : Nat} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0674#32) (hsp : fs.getR .x2 = 0x0eec#32)
    (hro : FsRodataLoaded fs.mem)
    (hB : xyzzWordsVal (fsReadWords fs 1016 8) = combBits 256 (oddAdjustN256 k))
    (hclks : clks.length = 225) :
    let bVal := combBits 256 (oddAdjustN256 k)
    let idx0 := getColIdx bVal true 31
    ∃ f12 : XyzzFastState,
      XyzzRun combInitPrePcs combInitPreObs fs clks f12 ∧
      f12.pc = 0x00d2#32 ∧ f12.getR .x1 = 0x06a8#32 ∧ f12.getR .x2 = 0x0eec#32 ∧
      f12.getR .x10 = 0#32 ∧ FifosEq f12 fs ∧ f12.mem 1011#10 = 31#32 ∧
      fsReadWords f12 955 8 = roTbl2x4XWords true idx0 ∧
      fsReadWords f12 963 8 = roTbl2x4YWords true idx0 ∧
      slotVal f12 971 = toMont 1 ∧ slotVal f12 979 = toMont 1 ∧
      (∀ a : BitVec 10, a.toNat < 955 ∨ (987 ≤ a.toNat ∧ a ≠ 1011#10) →
        f12.mem a = fs.mem a) := by
  intro bVal idx0
  let cIA := clks.take 3
  let cJGC := clks[3]'(by omega)
  let cGC := (clks.drop 4).take 52
  let cIB := (clks.drop 56).take 3
  let cJCW := clks[59]'(by omega)
  let cCW := (clks.drop 60).take 97
  let cZ1 := (clks.drop 157).take 8
  let cZ2 := (clks.drop 165).take 7
  let cJC8 := clks[172]'(by omega)
  let cC8 := (clks.drop 173).take 50
  let cL0 := clks[223]'(by omega)
  let cJM0 := clks[224]'(by omega)
  have hSplit : clks = cIA ++ [cJGC] ++ cGC ++ cIB ++ [cJCW] ++ cCW ++ cZ1 ++ cZ2 ++
      [cJC8] ++ cC8 ++ [cL0] ++ [cJM0] := by
    calc clks = cIA ++ clks.drop 3 := (List.take_append_drop 3 clks).symm
      _ = cIA ++ [cJGC] ++ clks.drop 4 := by
          rw [xyzz_drop_split1 clks 3 (by omega)]; simp [cJGC]
      _ = cIA ++ [cJGC] ++ cGC ++ clks.drop 56 := by
          rw [xyzz_drop_cut clks 4 52]; simp [cGC]
      _ = cIA ++ [cJGC] ++ cGC ++ cIB ++ clks.drop 59 := by
          rw [xyzz_drop_cut clks 56 3]; simp [cIB]
      _ = cIA ++ [cJGC] ++ cGC ++ cIB ++ [cJCW] ++ clks.drop 60 := by
          rw [xyzz_drop_split1 clks 59 (by omega)]; simp [cJCW]
      _ = cIA ++ [cJGC] ++ cGC ++ cIB ++ [cJCW] ++ cCW ++ clks.drop 157 := by
          rw [xyzz_drop_cut clks 60 97]; simp [cCW]
      _ = cIA ++ [cJGC] ++ cGC ++ cIB ++ [cJCW] ++ cCW ++ cZ1 ++ clks.drop 165 := by
          rw [xyzz_drop_cut clks 157 8]; simp [cZ1]
      _ = cIA ++ [cJGC] ++ cGC ++ cIB ++ [cJCW] ++ cCW ++ cZ1 ++ cZ2 ++ clks.drop 172 := by
          rw [xyzz_drop_cut clks 165 7]; simp [cZ2]
      _ = cIA ++ [cJGC] ++ cGC ++ cIB ++ [cJCW] ++ cCW ++ cZ1 ++ cZ2 ++ [cJC8] ++
          clks.drop 173 := by
          rw [xyzz_drop_split1 clks 172 (by omega)]; simp [cJC8]
      _ = cIA ++ [cJGC] ++ cGC ++ cIB ++ [cJCW] ++ cCW ++ cZ1 ++ cZ2 ++ [cJC8] ++ cC8 ++
          clks.drop 223 := by
          rw [xyzz_drop_cut clks 173 50]; simp [cC8]
      _ = cIA ++ [cJGC] ++ cGC ++ cIB ++ [cJCW] ++ cCW ++ cZ1 ++ cZ2 ++ [cJC8] ++ cC8 ++
          [cL0] ++ clks.drop 224 := by
          rw [xyzz_drop_split1 clks 223 (by omega)]; simp [cL0]
      _ = _ := by
          rw [xyzz_drop_split1 clks 224 (by omega), List.drop_eq_nil_of_le (by omega),
            List.append_nil]
  have hC := comb_certs
  -- 1. InitA + jal get_col(1)
  have rIA := xyzzRun_block_anyClks 0x0674 combInitASteps cIA fs hpc
    (by simp [cIA, combInitASteps, hclks]) rfl hC.2.2.2.2.2.1 (by
      rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
      simp only [blockReady0, blockReady, combInitASteps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
        SReg.toReg, BioRegs.get, BioRegs.set, hsp]
      exact ⟨trivial, by decide, trivial, trivial⟩)
  obtain ⟨f1, hf1Eq⟩ : ∃ s, execXyzzBlock0 combInitASteps fs = s := ⟨_, rfl⟩
  rw [hf1Eq] at rIA
  have pc1 : f1.pc = 0x067a#32 := by
    rw [← hf1Eq]; exact execXyzzBlock0_pc combInitASteps 0x0674 fs hpc (by decide) (by decide)
  have hObsIA : blockObs0 0x0674 combInitASteps fs =
      [cNsObs 0x0674#32, cStObs 0x0676#32 (0x0eec#32 + 224#32), cNsObs 0x0678#32] := by
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
    simp only [blockObs0, blockObs, combInitASteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, fastOpObs, XyzzFastState.getR, XyzzFastState.setR,
      SReg.toReg, BioRegs.get, BioRegs.set, hsp, cNsObs, cStObs]
  have hf1 : f1.getR .x2 = 0x0eec#32 ∧ f1.getR .x10 = 1#32 ∧ FifosEq f1 fs ∧
      f1.mem = fun a => if a == 1011#10 then 31#32 else fs.mem a := by
    rw [← hf1Eq]
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
    simp only [execXyzzBlock0, execXyzzBlock, combInitASteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.writeMem,
      SReg.toReg, BioRegs.get, BioRegs.set, hsp, BitVec.zero_add,
      show (0x0eec#32 + 0xe0#32 : BitVec 32).extractLsb' 2 10 = 1011#10 by decide, FifosEq]
    exact ⟨trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf1Eq
  rcases hf1 with ⟨x2_1, x10_1, ff1, m1⟩
  have rJGC := xyzzRun_step1 0x067a 2 (.jal .x1 0xfffff98e#32) cJGC f1 pc1
    hC.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f2, hf2Eq⟩ : ∃ s, execXyzzOp cJGC (.jal .x1 0xfffff98e#32) 2 f1 = s := ⟨_, rfl⟩
  rw [hf2Eq] at rJGC
  have hf2 : f2.pc = 0x0008#32 ∧ f2.getR .x1 = 0x067c#32 ∧ f2.getR .x2 = 0x0eec#32 ∧
      f2.getR .x10 = 1#32 ∧ FifosEq f2 f1 ∧ f2.mem = f1.mem := by
    rw [← hf2Eq]
    rcases f1 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_1 x10_1
    dsimp only at pc1; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, x2_1, x10_1, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf2Eq
  rcases hf2 with ⟨pc2, x1_2, x2_2, x10_2, ff2, m2⟩
  have hB2 : xyzzWordsVal (fsReadWords f2 1016 8) = bVal := by
    dsimp only [bVal]
    rw [← hB, ← memReadWords_eq_fsReadWords, ← memReadWords_eq_fsReadWords]
    exact congrArg xyzzWordsVal (memReadWords_congr_cl fun j hj => by
      rw [m2, m1]
      have hne : BitVec.ofNat 10 (1016 + j) ≠ 1011#10 := by
        intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
      simp [beq_false_of_ne hne])
  obtain ⟨f3, rGC, pc3, _, x2_3, x14_3, _, _, ff3, m3⟩ :=
    xyzz_get_col_spec (fs := f2) (isHi := true) (j := 31) (clks := cGC) pc2 x2_2 x10_2 x1_2
      (by rw [m2, m1]; simp) (by decide) (validRetPc_of_check combRetPcs_ok (by simp))
      (by simp [cGC, hclks])
  change f3.getR .x14 = BitVec.ofNat 32 (0x0adc + 512 + 64 *
    getColIdx (xyzzWordsVal (fsReadWords f2 1016 8)) true 31) at x14_3
  rw [hB2] at x14_3
  have hidx0Lt : idx0 < 8 := getColIdx_lt bVal true 31
  -- 2. InitB + jal copy_w(sp, tbl_hi[idx0], 16)
  have rIB := xyzzRun_block_anyClks 0x067c combInitBSteps cIB f3 pc3
    (by simp [cIB, combInitBSteps, hclks]) rfl hC.2.2.2.2.2.2.2.1
    (by simp [blockReady0, blockReady, combInitBSteps, fastOpReady])
  obtain ⟨f4, hf4Eq⟩ : ∃ s, execXyzzBlock0 combInitBSteps f3 = s := ⟨_, rfl⟩
  rw [hf4Eq] at rIB
  have pc4 : f4.pc = 0x0682#32 := by
    rw [← hf4Eq]; exact execXyzzBlock0_pc combInitBSteps 0x067c f3 pc3 (by decide) (by decide)
  have hObsIB : blockObs0 0x067c combInitBSteps f3 =
      [cNsObs 0x067c#32, cNsObs 0x067e#32, cNsObs 0x0680#32] := by
    simp only [blockObs0, blockObs, combInitBSteps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, cNsObs]
  let tblAddr := BitVec.ofNat 32 (0x0adc + 512 + 64 * idx0)
  have hf4 : f4.getR .x2 = 0x0eec#32 ∧ f4.getR .x10 = 0x0eec#32 ∧ f4.getR .x11 = tblAddr ∧
      f4.getR .x12 = 16#32 ∧ FifosEq f4 f3 ∧ f4.mem = f1.mem := by
    rw [← hf4Eq]
    have hm3' : f3.mem = f1.mem := m3.trans m2
    rcases f3 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at hm3'
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_3 x14_3
    simp only [execXyzzBlock0, execXyzzBlock, combInitBSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, x2_3, x14_3, BitVec.zero_add, hm3', FifosEq, tblAddr, idx0]
    exact ⟨trivial, trivial, by simp, by decide, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf4Eq
  rcases hf4 with ⟨x2_4, x10_4, x11_4, x12_4, ff4, m4⟩
  have rJCW := xyzzRun_step1 0x0682 2 (.jal .x1 0xfffffad6#32) cJCW f4 pc4
    hC.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f5, hf5Eq⟩ : ∃ s, execXyzzOp cJCW (.jal .x1 0xfffffad6#32) 2 f4 = s := ⟨_, rfl⟩
  rw [hf5Eq] at rJCW
  have hf5 : f5.pc = 0x0158#32 ∧ f5.getR .x1 = 0x0684#32 ∧ f5.getR .x2 = 0x0eec#32 ∧
      f5.getR .x10 = 0x0eec#32 ∧ f5.getR .x11 = tblAddr ∧ f5.getR .x12 = 16#32 ∧
      FifosEq f5 f4 ∧ f5.mem = f1.mem := by
    rw [← hf5Eq]
    rcases f4 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at m4
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_4 x10_4 x11_4 x12_4
    dsimp only at pc4; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, x2_4, x10_4, x11_4, x12_4, m4, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf5Eq
  rcases hf5 with ⟨pc5, x1_5, x2_5, x10_5, x11_5, x12_5, ff5, m5⟩
  have hTblNat : tblAddr.toNat = 0x0adc + 512 + 64 * idx0 := by
    dsimp only [tblAddr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨f6, rCW, pc6, _, x2_6, _, _, _, _, _, _, ff6, m6⟩ :=
    xyzz_copy_w_spec (fs := f5) (n := 16) (clks := cCW) pc5 x10_5 x11_5 x12_5 x1_5 (by decide)
      (by decide) (by decide) (by decide) (by rw [hTblNat]; omega) (by rw [hTblNat]; omega)
      (Or.inr (by rw [hTblNat, show (0x0eec#32 : BitVec 32).toNat = 3820 by decide]; omega))
      (validRetPc_of_check combRetPcs_ok (by simp)) (by simp [cCW, hclks])
  have hCopyObs : copyWObs 0x0eec#32 tblAddr 16 = combInitCopyObs := by
    have hCongr : ∀ (l : List Nat) (f g : Nat → List XyzzObsStepClass),
        (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g := by
      intro l f g h
      induction l with
      | nil => rfl
      | cons a tl ih =>
        simp only [List.flatMap_cons]
        rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    have hF := hCongr (List.range 16)
      (fun i =>
        [ { pc := 0x0158#32
            memClass := classifyXyzzMemAccess (some (false, tblAddr + BitVec.ofNat 32 (4 * i), 4))
            status := some .stepped }
        , { pc := 0x015a#32, memClass := .exact true (0x0eec#32 + BitVec.ofNat 32 (4 * i)) 4
            status := some .stepped }
        , { pc := 0x015c#32, memClass := .none, status := some .stepped }
        , { pc := 0x015e#32, memClass := .none, status := some .stepped }
        , { pc := 0x0160#32, memClass := .none, status := some .stepped }
        , { pc := 0x0162#32, memClass := .none, status := some .stepped } ])
      (fun i =>
        [ { pc := 0x0158#32, memClass := .privCombTblRead, status := some .stepped }
        , { pc := 0x015a#32, memClass := .exact true (0x0eec#32 + BitVec.ofNat 32 (4 * i)) 4
            status := some .stepped }
        , { pc := 0x015c#32, memClass := .none, status := some .stepped }
        , { pc := 0x015e#32, memClass := .none, status := some .stepped }
        , { pc := 0x0160#32, memClass := .none, status := some .stepped }
        , { pc := 0x0162#32, memClass := .none, status := some .stepped } ])
      (fun j hj => by
        simp only [List.mem_range] at hj
        have hIn : 0x0adc ≤ (tblAddr + BitVec.ofNat 32 (4 * j)).toNat ∧
            (tblAddr + BitVec.ofNat 32 (4 * j)).toNat < 0x0edc := by
          rw [BitVec.toNat_add, hTblNat, BitVec.toNat_ofNat]; omega
        simp only [classifyXyzzMemAccess]; rw [ite_eq_left_iff.mpr fun h => absurd hIn h])
    simp only [copyWObs, combInitCopyObs, cNsObs, cStObs]
    exact congrArg (fun xs => xs ++ [
      { pc := 0x0164#32, memClass := .none, status := some .stepped }]) hF
  rw [hCopyObs] at rCW
  -- 3. InitZ1 + InitZ2 + jal copy_w8(ZZ -> ZZZ)
  have rZ1 := xyzzRun_block_anyClks 0x0684 combInitZ1Steps cZ1 f6 pc6
    (by simp [cZ1, combInitZ1Steps, hclks]) rfl hC.2.2.2.2.2.2.2.2.2.1 (by
      have hsp6 := x2_6.trans x2_5
      rcases f6 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp6
      simp only [blockReady0, blockReady, combInitZ1Steps, List.length_cons, List.length_nil,
        List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getR, XyzzFastState.setR,
        XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set, hsp6]
      exact ⟨trivial, trivial, trivial, by decide, by decide, by decide, trivial, by decide,
        trivial⟩)
  obtain ⟨f7, hf7Eq⟩ : ∃ s, execXyzzBlock0 combInitZ1Steps f6 = s := ⟨_, rfl⟩
  rw [hf7Eq] at rZ1
  have pc7 : f7.pc = 0x0694#32 := by
    rw [← hf7Eq]; exact execXyzzBlock0_pc combInitZ1Steps 0x0684 f6 pc6 (by decide) (by decide)
  have hObsZ1 : blockObs0 0x0684 combInitZ1Steps f6 =
      [ cNsObs 0x0684#32, cNsObs 0x0686#32, cNsObs 0x0688#32
      , cStObs 0x068a#32 (0x0eec#32 + 64#32), cStObs 0x068c#32 (0x0eec#32 + 64#32 + 4#32)
      , cStObs 0x068e#32 (0x0eec#32 + 64#32 + 8#32), cNsObs 0x0690#32
      , cStObs 0x0692#32 (0x0eec#32 + 64#32 + 12#32) ] := by
    have hsp6 := x2_6.trans x2_5
    rcases f6 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp6
    simp only [blockObs0, blockObs, combInitZ1Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, fastOpObs, XyzzFastState.getR, XyzzFastState.setR,
      XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set, hsp6, BitVec.add_zero,
      cNsObs, cStObs]
  have hf7 : f7.getR .x2 = 0x0eec#32 ∧ f7.getR .x10 = 0x0eec#32 + 64#32 ∧
      f7.getR .x13 = 0xffffffff#32 ∧ f7.getR .x15 = 0#32 ∧ FifosEq f7 f6 ∧
      f7.mem = memWriteWords f6.mem 971 [1#32, 0#32, 0#32, 0xffffffff#32] := by
    rw [← hf7Eq]
    have hsp6 := x2_6.trans x2_5
    rcases f6 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp6
    simp only [execXyzzBlock0, execXyzzBlock, combInitZ1Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.writeMem,
      SReg.toReg, BioRegs.get, BioRegs.set, hsp6, memWriteWords, FifosEq]
    refine ⟨trivial, trivial, by decide, by decide, ⟨trivial, trivial, trivial, trivial⟩, ?_⟩
    funext a
    simp
  clear hf7Eq
  rcases hf7 with ⟨x2_7, x10_7, x13_7, x15_7, ff7, m7⟩
  have rZ2 := xyzzRun_block_anyClks 0x0694 combInitZ2Steps cZ2 f7 pc7
    (by simp [cZ2, combInitZ2Steps, hclks]) rfl hC.2.2.2.2.2.2.2.2.2.2.1 (by
      rcases f7 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x10_7
      simp only [blockReady0, blockReady, combInitZ2Steps, List.length_cons, List.length_nil,
        List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getR, XyzzFastState.setR,
        XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set, x10_7]
      exact ⟨by decide, by decide, trivial, by decide, by decide, trivial, trivial, trivial⟩)
  obtain ⟨f8, hf8Eq⟩ : ∃ s, execXyzzBlock0 combInitZ2Steps f7 = s := ⟨_, rfl⟩
  rw [hf8Eq] at rZ2
  have pc8 : f8.pc = 0x06a2#32 := by
    rw [← hf8Eq]; exact execXyzzBlock0_pc combInitZ2Steps 0x0694 f7 pc7 (by decide) (by decide)
  have hObsZ2 : blockObs0 0x0694 combInitZ2Steps f7 =
      [ cStObs 0x0694#32 (0x0eec#32 + 64#32 + 16#32), cStObs 0x0696#32 (0x0eec#32 + 64#32 + 20#32)
      , cNsObs 0x0698#32, cStObs 0x069a#32 (0x0eec#32 + 64#32 + 24#32)
      , cStObs 0x069c#32 (0x0eec#32 + 64#32 + 28#32), cNsObs 0x069e#32, cNsObs 0x06a0#32 ] := by
    rcases f7 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x10_7
    simp only [blockObs0, blockObs, combInitZ2Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, fastOpObs, XyzzFastState.getR, XyzzFastState.setR,
      XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set, x10_7, cNsObs, cStObs]
  let oneMontWs : List (BitVec 32) :=
    [1#32, 0#32, 0#32, 0xffffffff#32, 0xffffffff#32, 0xffffffff#32, 0xfffffffe#32, 0#32]
  have hf8 : f8.getR .x2 = 0x0eec#32 ∧ f8.getR .x10 = 0x0eec#32 + 96#32 ∧
      f8.getR .x11 = 0x0eec#32 + 64#32 ∧ FifosEq f8 f7 ∧
      f8.mem = memWriteWords f6.mem 971 oneMontWs := by
    rw [← hf8Eq]
    rcases f7 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at m7
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_7 x10_7 x13_7 x15_7
    simp only [execXyzzBlock0, execXyzzBlock, combInitZ2Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.writeMem,
      SReg.toReg, BioRegs.get, BioRegs.set, x2_7, x10_7, x13_7, x15_7, m7, FifosEq]
    refine ⟨trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, ?_⟩
    funext a
    simp [oneMontWs, memWriteWords]
  clear hf8Eq
  rcases hf8 with ⟨x2_8, x10_8, x11_8, ff8, m8⟩
  have rJC8 := xyzzRun_step1 0x06a2 2 (.jal .x1 0xfffffab4#32) cJC8 f8 pc8
    hC.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f9, hf9Eq⟩ : ∃ s, execXyzzOp cJC8 (.jal .x1 0xfffffab4#32) 2 f8 = s := ⟨_, rfl⟩
  rw [hf9Eq] at rJC8
  have hf9 : f9.pc = 0x0156#32 ∧ f9.getR .x1 = 0x06a4#32 ∧ f9.getR .x2 = 0x0eec#32 ∧
      f9.getR .x10 = 0x0eec#32 + 96#32 ∧ f9.getR .x11 = 0x0eec#32 + 64#32 ∧
      FifosEq f9 f8 ∧ f9.mem = f8.mem := by
    rw [← hf9Eq]
    rcases f8 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_8 x10_8 x11_8
    dsimp only at pc8; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, x2_8, x10_8, x11_8, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf9Eq
  rcases hf9 with ⟨pc9, x1_9, x2_9, x10_9, x11_9, ff9, m9⟩
  obtain ⟨f10, rC8, pc10, _, x2_10, _, _, _, _, _, _, ff10, m10⟩ :=
    xyzz_copy_w8_spec (fs := f9) (clks := cC8) pc9 x10_9 x11_9 x1_9
      (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))
      (validRetPc_of_check combRetPcs_ok (by simp)) (by simp [cC8, hclks])
  -- 4. li a0, 0; jal xyzz_madd(isHi=false, j=31, skipYz=false)
  have rL0 := xyzzRun_step1 0x06a4 2 (.addi .x10 .x0 0#32) cL0 f10 pc10
    hC.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f11, hf11Eq⟩ : ∃ s, execXyzzOp cL0 (.addi .x10 .x0 0#32) 2 f10 = s := ⟨_, rfl⟩
  rw [hf11Eq] at rL0
  have rJM0 := xyzzRun_step1 0x06a6 2 (.jal .x1 0xfffffa2c#32) cJM0 f11
    (by rw [← hf11Eq]; simp [execXyzzOp, pc10])
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f12, hf12Eq⟩ : ∃ s, execXyzzOp cJM0 (.jal .x1 0xfffffa2c#32) 2 f11 = s := ⟨_, rfl⟩
  rw [hf12Eq] at rJM0
  have hf12 : f12.pc = 0x00d2#32 ∧ f12.getR .x1 = 0x06a8#32 ∧ f12.getR .x2 = 0x0eec#32 ∧
      f12.getR .x10 = 0#32 ∧ FifosEq f12 f10 ∧ f12.mem = f10.mem := by
    rw [← hf12Eq, ← hf11Eq]
    have hsp10 := x2_10.trans x2_9
    rcases f10 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp10
    dsimp only at pc10; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hsp10, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, by decide,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf11Eq hf12Eq
  rcases hf12 with ⟨pc12, x1_12, x2_12, x10_12, ff12, m12⟩
  -- Establish f12's initial XYZZ point & framing!
  have hf12Out : ∀ a : BitVec 10, a.toNat < 955 ∨ 987 ≤ a.toNat → f12.mem a = f1.mem a := by
    intro a ha
    rw [m12, m10, show (0x0eec#32 + 96#32 : BitVec 32).toNat / 4 = 979 by decide,
      memWriteWords_out (by rw [fsReadWords_length]; omega)
        (by rw [fsReadWords_length]; omega), m9, m8,
      memWriteWords_out (by decide) (by simp [oneMontWs]; omega), m6,
      show (0x0eec#32 : BitVec 32).toNat / 4 = 955 by decide,
      memWriteWords_out (by rw [fsReadWords_length]; omega)
        (by rw [fsReadWords_length]; omega), m5]
  have hf12J : f12.mem 1011#10 = 31#32 := by
    rw [hf12Out 1011#10 (by decide), m1]; simp
  have hPre : XyzzRun combInitPrePcs combInitPreObs fs clks f12 :=
    xyzzRun_cast (((((((((((rIA.trans rJGC).trans rGC).trans rIB).trans rJCW).trans rCW).trans
      rZ1).trans rZ2).trans rJC8).trans rC8).trans rL0).trans rJM0)
      (by simp only [combInitPrePcs, List.append_assoc, List.cons_append, List.nil_append])
      (by rw [hObsIA, hObsIB, hObsZ1, hObsZ2,
            show fastOpObs 0x067a#32 (.jal .x1 0xfffff98e#32) f1 = cNsObs 0x067a#32 from rfl,
            show fastOpObs 0x0682#32 (.jal .x1 0xfffffad6#32) f4 = cNsObs 0x0682#32 from rfl,
            show fastOpObs 0x06a2#32 (.jal .x1 0xfffffab4#32) f8 = cNsObs 0x06a2#32 from rfl,
            show fastOpObs 0x06a4#32 (.addi .x10 .x0 0#32) f10 = cNsObs 0x06a4#32 from rfl,
            show fastOpObs 0x06a6#32 (.jal .x1 0xfffffa2c#32) f11 = cNsObs 0x06a6#32 from rfl]
          simp only [combInitPreObs, List.append_assoc, List.cons_append, List.nil_append])
      hSplit.symm
  have hRo5 : FsRodataLoaded f5.mem := fun i hi => by
    have hrl : i < 284 := by simpa [xyzzRodataWords_length] using hi
    rw [m5, m1]
    have hne : BitVec.ofNat 10 (667 + i) ≠ 1011#10 := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact hro i hi
  have h16 := (memReadWords_eq_fsReadWords
    { f5 with mem :=
      memWriteWords f5.mem 955 (fsReadWords f5 (tblAddr.toNat / 4) 16) } 955 16).trans
    (fsReadWords_memWriteWords_same f5 955 _ (by rw [fsReadWords_length]; omega))
  have h12to6 : ∀ b, 955 ≤ b → b + 8 ≤ 971 → memReadWords f12.mem b 8 = memReadWords f6.mem b 8 :=
    fun b hb1 hb2 => memReadWords_congr_cl fun j hj => by
      rw [m12, m10, show (0x0eec#32 + 96#32 : BitVec 32).toNat / 4 = 979 by decide,
        memWriteWords_out (by rw [fsReadWords_length]; omega)
          (Or.inl (by rw [BitVec.toNat_ofNat]; omega)),
        m9, m8, memWriteWords_out (by decide) (Or.inl (by rw [BitVec.toNat_ofNat]; omega))]
  have hRdX : fsReadWords f12 955 8 = roTbl2x4XWords true idx0 := by
    rw [← memReadWords_eq_fsReadWords, h12to6 955 (by decide) (by decide), m6,
      show (0x0eec#32 : BitVec 32).toNat / 4 = 955 by decide]
    have hT := congrArg (List.take 8) h16
    change memReadWords (memWriteWords f5.mem 955 (fsReadWords f5 (tblAddr.toNat / 4) 16)) 955 8 =
      fsReadWords f5 (tblAddr.toNat / 4) 8 at hT
    rw [hT, show tblAddr.toNat / 4 = 695 + 128 + 16 * idx0 by rw [hTblNat]; omega]
    exact fsReadWords_roTbl2x4X hRo5 true idx0 hidx0Lt
  have hRdY : fsReadWords f12 963 8 = roTbl2x4YWords true idx0 := by
    rw [← memReadWords_eq_fsReadWords, h12to6 963 (by decide) (by decide), m6,
      show (0x0eec#32 : BitVec 32).toNat / 4 = 955 by decide]
    have hD := congrArg (List.drop 8) h16
    change memReadWords (memWriteWords f5.mem 955 (fsReadWords f5 (tblAddr.toNat / 4) 16)) 963 8 =
      fsReadWords f5 (tblAddr.toNat / 4 + 8) 8 at hD
    rw [hD, show tblAddr.toNat / 4 + 8 = 695 + 128 + 16 * idx0 + 8 by rw [hTblNat]; omega]
    exact fsReadWords_roTbl2x4Y hRo5 true idx0 hidx0Lt
  have hZZ12 : slotVal f12 971 = toMont 1 := by
    unfold slotVal
    have h1 : fsReadWords f12 971 8 = oneMontWs := by
      rw [← memReadWords_eq_fsReadWords]
      have hEq : memReadWords f12.mem 971 8 = memReadWords f8.mem 971 8 :=
        memReadWords_congr_cl fun j hj => by
          rw [m12, m10, show (0x0eec#32 + 96#32 : BitVec 32).toNat / 4 = 979 by decide,
            memWriteWords_out (by rw [fsReadWords_length]; omega)
              (Or.inl (by rw [BitVec.toNat_ofNat]; omega)), m9]
      rw [hEq, m8]
      exact (memReadWords_eq_fsReadWords
        { f6 with mem := memWriteWords f6.mem 971 oneMontWs } 971 8).trans
        (fsReadWords_memWriteWords_same f6 971 oneMontWs (by decide))
    rw [h1]; exact toMont_one_words
  have hZZZ12 : slotVal f12 979 = toMont 1 := by
    unfold slotVal
    have h1 : fsReadWords f12 979 8 = oneMontWs := by
      rw [← memReadWords_eq_fsReadWords, m12, m10,
        show (0x0eec#32 + 96#32 : BitVec 32).toNat / 4 = 979 by decide,
        show (0x0eec#32 + 64#32 : BitVec 32).toNat / 4 = 971 by decide]
      have h9 : fsReadWords f9 971 8 = oneMontWs := by
        rw [← memReadWords_eq_fsReadWords, m9, m8]
        exact (memReadWords_eq_fsReadWords
          { f6 with mem := memWriteWords f6.mem 971 oneMontWs } 971 8).trans
          (fsReadWords_memWriteWords_same f6 971 oneMontWs (by decide))
      rw [h9]
      exact (memReadWords_eq_fsReadWords
        { f9 with mem := memWriteWords f9.mem 979 oneMontWs } 979 8).trans
        (fsReadWords_memWriteWords_same f9 979 oneMontWs (by decide))
    rw [h1]; exact toMont_one_words
  refine ⟨f12, hPre, pc12, x1_12, x2_12, x10_12,
    ⟨ff12.1.trans (ff10.1.trans (ff9.1.trans (ff8.1.trans (ff7.1.trans
       (ff6.1.trans (ff5.1.trans (ff4.1.trans (ff3.1.trans (ff2.1.trans ff1.1))))))))),
     ff12.2.1.trans (ff10.2.1.trans (ff9.2.1.trans (ff8.2.1.trans (ff7.2.1.trans
       (ff6.2.1.trans (ff5.2.1.trans (ff4.2.1.trans (ff3.2.1.trans (ff2.2.1.trans ff1.2.1))))))))),
     ff12.2.2.1.trans (ff10.2.2.1.trans (ff9.2.2.1.trans (ff8.2.2.1.trans (ff7.2.2.1.trans
       (ff6.2.2.1.trans (ff5.2.2.1.trans (ff4.2.2.1.trans (ff3.2.2.1.trans
       (ff2.2.2.1.trans ff1.2.2.1))))))))),
     ff12.2.2.2.trans (ff10.2.2.2.trans (ff9.2.2.2.trans (ff8.2.2.2.trans (ff7.2.2.2.trans
       (ff6.2.2.2.trans (ff5.2.2.2.trans (ff4.2.2.2.trans (ff3.2.2.2.trans
       (ff2.2.2.2.trans ff1.2.2.2)))))))))⟩,
    hf12J, hRdX, hRdY, hZZ12, hZZZ12, fun a ha => ?_⟩
  rcases ha with hlt | ⟨hge, hne⟩
  · rw [hf12Out a (Or.inl hlt), m1]
    have hne1 : a ≠ 1011#10 := by intro h; subst h; simp at hlt
    simp [beq_false_of_ne hne1]
  · rw [hf12Out a (Or.inr hge), m1]
    simp [beq_false_of_ne hne]

private theorem comb_init_spec {fs : XyzzFastState} {k : Nat} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0674#32) (hsp : fs.getR .x2 = 0x0eec#32)
    (hf0 : fs.f0.entries = []) (hro : FsRodataLoaded fs.mem)
    (hB : xyzzWordsVal (fsReadWords fs 1016 8) = combBits 256 (oddAdjustN256 k))
    (hk1 : 1 ≤ k) (hkLt : k < n256) (hclks : clks.length = 9514) :
    let bVal := combBits 256 (oddAdjustN256 k)
    ∃ (fs' : XyzzFastState) (x1 y1 : Nat),
      XyzzRun combInitPcs combInitObs fs clks fs' ∧
      fs'.pc = 0x06a8#32 ∧ fs'.getR .x2 = 0x0eec#32 ∧ fs'.f0.entries = [] ∧
      fs'.mem 1011#10 = 31#32 ∧
      affZMul (combSliceAccAux bVal 0 32 1) p256GAff = .pt x1 y1 ∧
      (xyzzFromMont (fsXyzzPt fs')).representsAff x1 y1 ∧
      F123Eq fs' fs ∧
      (∀ a : BitVec 10, a.toNat < 952 ∨ 1015 ≤ a.toNat → fs'.mem a = fs.mem a) := by
  intro bVal
  let cPre := clks.take 225
  let cM0 := clks.drop 225
  have hSplit : clks = cPre ++ cM0 := (List.take_append_drop 225 clks).symm
  obtain ⟨f12, rPre, pc12, x1_12, x2_12, x10_12, ff12, hf12J, hRdX, hRdY, hZZ12, hZZZ12,
      hf12Out⟩ :=
    comb_init_setup (clks := cPre) hpc hsp hro hB
      (by dsimp only [cPre]; rw [List.length_take, hclks]; decide)
  have hf12Ro : FsRodataLoaded f12.mem := fun i hi => by
    have hrl : i < 284 := by simpa [xyzzRodataWords_length] using hi
    rw [hf12Out _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega))]; exact hro i hi
  have hf12F0 : f12.f0.entries = [] := by rw [ff12.1]; exact hf0
  obtain ⟨fEnd, rM0, _, _, hModEq, pcEnd, _, x2End, hf0End, f123End, hFrM0⟩ :=
    xyzz_madd_spec (fs := f12) (isHi := false) (j := 31) (clks := cM0) pc12 x2_12 x10_12 x1_12
      hf12F0 hf12Ro hf12J (by decide) (validRetPc_of_check combRetPcs_ok (by simp))
      (by dsimp only [cM0]; rw [List.length_drop, hclks]; decide)
  have hSkM0 : (!false && (31 == 0)) = false := by decide
  rw [hSkM0] at rM0 hModEq
  have hfull : XyzzRun combInitPcs combInitObs fs clks fEnd :=
    xyzzRun_cast (rPre.trans rM0) rfl rfl hSplit.symm
  have hbValB : 2 ^ 255 ≤ bVal ∧ bVal < 2 ^ 256 := by
    have ⟨_, _, hk'Lt, _⟩ := oddAdjustN256_spec hk1 hkLt
    have hk'256 : oddAdjustN256 k < 2 ^ 256 := Nat.lt_trans hk'Lt n256_lt_pow256
    dsimp only [bVal]; rw [combBits_256_eq]; omega
  have hNegHi : getColNeg bVal true 31 = false := getColNeg_j31_hi bVal hbValB.1 hbValB.2
  obtain ⟨rxH, ryH, _, _, hxHM, hyHM, _, _, _, hPtH⟩ := getCol_aff_point bVal true 31
  rw [hNegHi] at hPtH
  simp only [↓reduceIte, Bool.false_eq_true] at hPtH
  have hF12Pt : (xyzzFromMont (fsXyzzPt f12)).representsAff rxH ryH := by
    have hX12 : slotVal f12 955 = toMont rxH := by unfold slotVal; rw [hRdX, hxHM]
    have hY12 : slotVal f12 963 = toMont ryH := by unfold slotVal; rw [hRdY, hyHM]
    have hFM : ∀ u, fromMont (toMont u) % p256 = u % p256 := fun u => by
      rw [fromMont_toMont, Nat.mod_mod]
    have hQ : (⟨rxH, ryH, 1, 1⟩ : XyzzPt).representsAff rxH ryH := by
      unfold XyzzPt.representsAff fpMul fpSqr; dsimp only
      have h1p : 1 < p256 := by decide +kernel
      have h1m : 1 % p256 = 1 := Nat.mod_eq_of_lt h1p
      refine ⟨by rw [h1m]; decide, by simp [h1m], by simp, by simp⟩
    exact xyzzRep_of_modEq (Q := ⟨rxH, ryH, 1, 1⟩)
      (by unfold XyzzPtModEq xyzzFromMont fsXyzzPt; dsimp only; rw [hX12, hY12, hZZ12, hZZZ12]
          exact ⟨hFM rxH, hFM ryH, hFM 1, hFM 1⟩) hQ
  have hB12 : xyzzWordsVal (fsReadWords f12 1016 8) = bVal := by
    dsimp only [bVal]
    rw [← hB, ← memReadWords_eq_fsReadWords, ← memReadWords_eq_fsReadWords]
    exact congrArg xyzzWordsVal (memReadWords_congr_cl fun j hj => by
      have hne : BitVec.ofNat 10 (1016 + j) ≠ 1011#10 := by
        intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
      exact hf12Out _ (Or.inr ⟨by rw [BitVec.toNat_ofNat]; omega, hne⟩))
  obtain ⟨rxL, ryL, _, _, hxLM, hyLM, _, _, hNegL, hPtL⟩ := getCol_aff_point bVal false 31
  simp only [Bool.false_eq_true, ↓reduceIte] at hPtL
  have hExFree := (comb1Core_exception_free hk1 hkLt).1
  change (combSliceHi bVal 0 32 31 + combSliceLo bVal 0 32 31) % (n256 : Int) ≠ 0 ∧
      (combSliceHi bVal 0 32 31 - combSliceLo bVal 0 32 31) % (n256 : Int) ≠ 0 at hExFree
  obtain ⟨x1, y1, _, _, hPt1, hRep1⟩ :=
    xyzzMadd_aff_step hF12Pt hPtH hPtL hExFree.1 hExFree.2
  have hAcc1 : combSliceAccAux bVal 0 32 1 =
      combSliceHi bVal 0 32 31 + combSliceLo bVal 0 32 31 := by
    simp [combSliceAccAux]
  rw [← hAcc1] at hPt1
  have hMod1 := hModEq rfl
  have hX2Eq : slotVal f12 (695 + 0 + 16 * getColIdx bVal false 31) = toMont rxL := by
    unfold slotVal
    have hSl :=
      fsReadWords_roTbl2x4X hf12Ro false (getColIdx bVal false 31) (getColIdx_lt bVal false 31)
    simp only [Bool.false_eq_true, ↓reduceIte] at hSl; rw [hSl]; exact hxLM
  have hY2Eq : slotVal f12 (695 + 0 + 16 * getColIdx bVal false 31 + 8) = toMont ryL := by
    unfold slotVal
    have hSl :=
      fsReadWords_roTbl2x4Y hf12Ro false (getColIdx bVal false 31) (getColIdx_lt bVal false 31)
    simp only [Bool.false_eq_true, ↓reduceIte] at hSl; rw [hSl]; exact hyLM
  change XyzzPtModEq (fsXyzzPt fEnd)
    (xyzzMaddMont (fsXyzzPt f12)
      (slotVal f12 (695 + 0 + 16 * getColIdx (xyzzWordsVal (fsReadWords f12 1016 8)) false 31))
      (if getColNeg (xyzzWordsVal (fsReadWords f12 1016 8)) false 31 then
        p256 - slotVal f12
          (695 + 0 + 16 * getColIdx (xyzzWordsVal (fsReadWords f12 1016 8)) false 31 + 8)
       else slotVal f12
          (695 + 0 + 16 * getColIdx (xyzzWordsVal (fsReadWords f12 1016 8)) false 31 + 8))) at hMod1
  rw [hB12, hX2Eq, hY2Eq] at hMod1
  have hEndMod : XyzzPtModEq (xyzzFromMont (fsXyzzPt fEnd))
      (xyzzMadd (xyzzFromMont (fsXyzzPt f12)) rxL
        (if getColNeg bVal false 31 then fpOpp ryL else ryL)) := by
    have h1 := xyzzPt_fromMont_modEq hMod1
    have h2 := xyzzMaddMont_fromMont_eq (fsXyzzPt f12) (x2 := rxL) rfl hNegL
    exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩
  refine ⟨fEnd, x1, y1, hfull, pcEnd, x2End, hf0End,
    by rw [hFrM0 1011#10 (by decide)]; exact hf12J,
    hPt1, xyzzRep_of_modEq hEndMod hRep1,
    ⟨f123End.1.trans ff12.2.1, f123End.2.1.trans ff12.2.2.1, f123End.2.2.trans ff12.2.2.2⟩,
    fun a ha => ?_⟩
  rw [hFrM0 a (by omega)]
  rcases ha with hlt | hge
  · exact hf12Out a (Or.inl (by omega))
  · have hne : a ≠ 1011#10 := by intro h; subst h; simp at hge
    exact hf12Out a (Or.inr ⟨by omega, hne⟩)

private theorem comb_lp_iter_spec {fs : XyzzFastState} {k n x0 y0 : Nat} {isLast : Bool}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x06a8#32) (hsp : fs.getR .x2 = 0x0eec#32) (hf0 : fs.f0.entries = [])
    (hro : FsRodataLoaded fs.mem)
    (hB : xyzzWordsVal (fsReadWords fs 1016 8) = combBits 256 (oddAdjustN256 k))
    (hjMem : fs.mem 1011#10 = BitVec.ofNat 32 (32 - n))
    (hn1 : 1 ≤ n) (hn32 : n < 32) (hisLast : isLast = decide (n = 31))
    (hk1 : 1 ≤ k) (hkLt : k < n256)
    (hPt0 : affZMul (combSliceAccAux (combBits 256 (oddAdjustN256 k)) 0 32 n) p256GAff = .pt x0 y0)
    (hRep0 : (xyzzFromMont (fsXyzzPt fs)).representsAff x0 y0)
    (hclks : clks.length = if n = 31 then 24561 else 27345) :
    let bVal := combBits 256 (oddAdjustN256 k)
    ∃ (fs' : XyzzFastState) (x1 y1 : Nat),
      XyzzRun (combLpIterPcs isLast) (combLpIterObs isLast) fs clks fs' ∧
      fs'.pc = 0x06a8#32 ∧ fs'.getR .x2 = 0x0eec#32 ∧ fs'.f0.entries = [] ∧
      fs'.mem 1011#10 = BitVec.ofNat 32 (31 - n) ∧
      affZMul (combSliceAccAux bVal 0 32 (n + 1)) p256GAff = .pt x1 y1 ∧
      (fromMont (slotVal fs' 971) % p256 ≠ 0 ∧
       fromMont (slotVal fs' 955) % p256 = (x1 * fromMont (slotVal fs' 971)) % p256) ∧
      (n < 31 → (xyzzFromMont (fsXyzzPt fs')).representsAff x1 y1) ∧
      F123Eq fs' fs ∧
      (∀ a : BitVec 10, a.toNat < 952 ∨ 1015 ≤ a.toNat → fs'.mem a = fs.mem a) := by
  intro bVal
  let cLw := clks[0]'(by split at hclks <;> omega)
  let cBq := clks[1]'(by split at hclks <;> omega)
  let cDc := (clks.drop 2).take 2
  let cJDb := clks[4]'(by split at hclks <;> omega)
  let cDb := (clks.drop 5).take 8757
  let cL1 := clks[8762]'(by split at hclks <;> omega)
  let cJMH := clks[8763]'(by split at hclks <;> omega)
  let cMH := (clks.drop 8764).take 9289
  let cL2 := clks[18053]'(by split at hclks <;> omega)
  let cJML := clks[18054]'(by split at hclks <;> omega)
  let nML := if n = 31 then 6505 else 9289
  let cML := (clks.drop 18055).take nML
  let cJL := clks[18055 + nML]'(by by_cases h31 : n = 31 <;> simp [nML, h31] at hclks ⊢ <;> omega)
  have hLenAll : clks.length = 18056 + nML := by
    by_cases h31 : n = 31 <;> simp [nML, h31] at hclks ⊢ <;> omega
  have hSplit : clks = [cLw] ++ [cBq] ++ cDc ++ [cJDb] ++ cDb ++ [cL1] ++ [cJMH] ++ cMH ++
      [cL2] ++ [cJML] ++ cML ++ [cJL] := by
    calc clks = [cLw] ++ clks.drop 1 := by
          have h0 := xyzz_drop_split1 clks 0 (by omega); simpa [cLw] using h0
      _ = [cLw] ++ [cBq] ++ clks.drop 2 := by rw [xyzz_drop_split1 clks 1 (by omega)]; simp [cBq]
      _ = [cLw] ++ [cBq] ++ cDc ++ clks.drop 4 := by rw [xyzz_drop_cut clks 2 2]; simp [cDc]
      _ = [cLw] ++ [cBq] ++ cDc ++ [cJDb] ++ clks.drop 5 := by
          rw [xyzz_drop_split1 clks 4 (by omega)]; simp [cJDb]
      _ = [cLw] ++ [cBq] ++ cDc ++ [cJDb] ++ cDb ++ clks.drop 8762 := by
          rw [xyzz_drop_cut clks 5 8757]; simp [cDb]
      _ = [cLw] ++ [cBq] ++ cDc ++ [cJDb] ++ cDb ++ [cL1] ++ clks.drop 8763 := by
          rw [xyzz_drop_split1 clks 8762 (by omega)]; simp [cL1]
      _ = [cLw] ++ [cBq] ++ cDc ++ [cJDb] ++ cDb ++ [cL1] ++ [cJMH] ++ clks.drop 8764 := by
          rw [xyzz_drop_split1 clks 8763 (by omega)]; simp [cJMH]
      _ = [cLw] ++ [cBq] ++ cDc ++ [cJDb] ++ cDb ++ [cL1] ++ [cJMH] ++ cMH ++ clks.drop 18053 := by
          rw [xyzz_drop_cut clks 8764 9289]; simp [cMH]
      _ = [cLw] ++ [cBq] ++ cDc ++ [cJDb] ++ cDb ++ [cL1] ++ [cJMH] ++ cMH ++ [cL2] ++
          clks.drop 18054 := by
          rw [xyzz_drop_split1 clks 18053 (by omega)]; simp [cL2]
      _ = [cLw] ++ [cBq] ++ cDc ++ [cJDb] ++ cDb ++ [cL1] ++ [cJMH] ++ cMH ++ [cL2] ++ [cJML] ++
          clks.drop 18055 := by
          rw [xyzz_drop_split1 clks 18054 (by omega)]; simp [cJML]
      _ = [cLw] ++ [cBq] ++ cDc ++ [cJDb] ++ cDb ++ [cL1] ++ [cJMH] ++ cMH ++ [cL2] ++ [cJML] ++
          cML ++
            clks.drop (18055 + nML) := by
          rw [xyzz_drop_cut clks 18055 nML]; simp [cML]
      _ = _ := by
          rw [xyzz_drop_split1 clks (18055 + nML) (by omega),
            List.drop_eq_nil_of_le (by omega), List.append_nil]
  have hC := comb_certs
  -- 1. lw j, beq (not taken since 32 - n > 0), dec & store j := 31 - n, jal xyzz_dbl
  have rLw := xyzzRun_step1 0x06a8 2 (.lw .x13 .x2 0xe0#32) cLw fs hpc
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h)
    (by simp [fastOpReady, hsp])
  obtain ⟨f1, hf1Eq⟩ : ∃ s, execXyzzOp cLw (.lw .x13 .x2 0xe0#32) 2 fs = s := ⟨_, rfl⟩
  rw [hf1Eq] at rLw
  have hObsLw : fastOpObs 0x06a8#32 (.lw .x13 .x2 0xe0#32) fs =
      cLdObs 0x06a8#32 (0x0eec#32 + 224#32) := by
    simp [fastOpObs, hsp, cLdObs]
  have hf1 : f1.pc = 0x06aa#32 ∧ f1.getR .x2 = 0x0eec#32 ∧ f1.getR .x13 = BitVec.ofNat 32 (32 - n) ∧
      FifosEq f1 fs ∧ f1.mem = fs.mem := by
    rw [← hf1Eq]
    rcases fs with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at hjMem
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
    dsimp only at hpc; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hsp, show (0x0eec#32 + 0xe0#32 : BitVec 32).extractLsb' 2 10 = 1011#10 by decide,
      hjMem, FifosEq]
    exact ⟨by decide, trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf1Eq
  rcases hf1 with ⟨pc1, x2_1, x13_1, ff1, m1⟩
  have hneJ : BitVec.ofNat 32 (32 - n) ≠ 0#32 := by
    intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
  have rBq := xyzzRun_step1 0x06aa 2 (.beq .x13 .x0 0x12#32) cBq f1 pc1
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  have hBqEq : execXyzzOp cBq (.beq .x13 .x0 0x12#32) 2 f1 = { f1 with pc := 0x06ac#32 } := by
    have hx13' : f1.regs.X13 = BitVec.ofNat 32 (32 - n) := x13_1
    simp [execXyzzOp, pc1, hx13', XyzzFastState.getR, SReg.toReg, BioRegs.get, hneJ]
  rw [hBqEq] at rBq
  have rDc := xyzzRun_block_anyClks 0x06ac combLpDecSteps cDc { f1 with pc := 0x06ac#32 } rfl
    (by
      dsimp only [cDc]; rw [List.length_take, List.length_drop, hLenAll]; simp [combLpDecSteps]
      omega)
    rfl hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by
      rcases f1 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_1
      simp only [blockReady0, blockReady, combLpDecSteps, List.length_cons, List.length_nil,
        List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getR, XyzzFastState.setR,
        SReg.toReg, BioRegs.get, BioRegs.set, x2_1]
      exact ⟨trivial, by decide, trivial⟩)
  obtain ⟨f2, hf2Eq⟩ : ∃ s, execXyzzBlock0 combLpDecSteps { f1 with pc := 0x06ac#32 } = s :=
    ⟨_, rfl⟩
  rw [hf2Eq] at rDc
  have pc2 : f2.pc = 0x06b0#32 := by
    rw [← hf2Eq]; exact execXyzzBlock0_pc combLpDecSteps 0x06ac _ rfl (by decide) (by decide)
  have hObsDc : blockObs0 0x06ac combLpDecSteps { f1 with pc := 0x06ac#32 } =
      [cNsObs 0x06ac#32, cStObs 0x06ae#32 (0x0eec#32 + 224#32)] := by
    rcases f1 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_1
    simp only [blockObs0, blockObs, combLpDecSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, fastOpObs, XyzzFastState.getR, XyzzFastState.setR,
      SReg.toReg, BioRegs.get, BioRegs.set, x2_1, cNsObs, cStObs]
  have hdecJ : BitVec.ofNat 32 (32 - n) + 0xffffffff#32 = BitVec.ofNat 32 (31 - n) := by
    apply BitVec.eq_of_toNat_eq
    have hff : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide +kernel
    rw [BitVec.toNat_add, hff, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hf2 : f2.getR .x2 = 0x0eec#32 ∧ FifosEq f2 f1 ∧
      f2.mem = fun a => if a == 1011#10 then BitVec.ofNat 32 (31 - n) else fs.mem a := by
    rw [← hf2Eq]
    rcases f1 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at m1
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_1 x13_1
    simp only [execXyzzBlock0, execXyzzBlock, combLpDecSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.writeMem,
      SReg.toReg, BioRegs.get, BioRegs.set, x2_1, x13_1,
      show (0x0eec#32 + 0xe0#32 : BitVec 32).extractLsb' 2 10 = 1011#10 by decide, hdecJ, m1,
        FifosEq]
    exact ⟨trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf2Eq
  rcases hf2 with ⟨x2_2, ff2, m2⟩
  have rJDb := xyzzRun_step1 0x06b0 2 (.jal .x1 0xfffff9a4#32) cJDb f2 pc2
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f3, hf3Eq⟩ : ∃ s, execXyzzOp cJDb (.jal .x1 0xfffff9a4#32) 2 f2 = s := ⟨_, rfl⟩
  rw [hf3Eq] at rJDb
  have hf3 : f3.pc = 0x0054#32 ∧ f3.getR .x1 = 0x06b2#32 ∧ f3.getR .x2 = 0x0eec#32 ∧
      FifosEq f3 f2 ∧ f3.mem = f2.mem := by
    rw [← hf3Eq]
    rcases f2 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_2
    dsimp only at pc2; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, x2_2, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, ⟨trivial, trivial, trivial, trivial⟩,
      trivial⟩
  clear hf3Eq
  rcases hf3 with ⟨pc3, x1_3, x2_3, ff3, m3⟩
  have hf3F0 : f3.f0.entries = [] := by rw [ff3.1, ff2.1, ff1.1]; exact hf0
  obtain ⟨f4, rDb, hDbMod, pc4, _, x2_4, hf0_4, f123_4, hFr4⟩ :=
    xyzz_dbl_spec (fs := f3) (clks := cDb) pc3 x2_3 x1_3 hf3F0
      (validRetPc_of_check combRetPcs_ok (by simp))
      (by dsimp only [cDb]; rw [List.length_take, List.length_drop, hLenAll]; omega)
  -- 2. li a0, 1; jal xyzz_madd(true, 31 - n)
  have rL1 := xyzzRun_step1 0x06b2 2 (.addi .x10 .x0 1#32) cL1 f4 pc4
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f5, hf5Eq⟩ : ∃ s, execXyzzOp cL1 (.addi .x10 .x0 1#32) 2 f4 = s := ⟨_, rfl⟩
  rw [hf5Eq] at rL1
  have rJMH := xyzzRun_step1 0x06b4 2 (.jal .x1 0xfffffa1e#32) cJMH f5
    (by rw [← hf5Eq]; simp [execXyzzOp, pc4])
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f6, hf6Eq⟩ : ∃ s, execXyzzOp cJMH (.jal .x1 0xfffffa1e#32) 2 f5 = s := ⟨_, rfl⟩
  rw [hf6Eq] at rJMH
  have hf6 : f6.pc = 0x00d2#32 ∧ f6.getR .x1 = 0x06b6#32 ∧ f6.getR .x2 = 0x0eec#32 ∧
      f6.getR .x10 = 1#32 ∧ FifosEq f6 f4 ∧ f6.mem = f4.mem := by
    rw [← hf6Eq, ← hf5Eq]
    rcases f4 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_4
    dsimp only at pc4; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, x2_4, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, by decide,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf5Eq hf6Eq
  rcases hf6 with ⟨pc6, x1_6, x2_6, x10_6, ff6, m6⟩
  have hRo6 : FsRodataLoaded f6.mem := fun i hi => by
    have hrl : i < 284 := by simpa [xyzzRodataWords_length] using hi
    rw [m6, hFr4 _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega)), m3, m2]
    have hne : BitVec.ofNat 10 (667 + i) ≠ 1011#10 := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact hro i hi
  have hj6 : f6.mem 1011#10 = BitVec.ofNat 32 (31 - n) := by
    rw [m6, hFr4 1011#10 (by decide), m3, m2]; simp
  obtain ⟨f7, rMH, _, _, hMHMod, pc7, _, x2_7, hf0_7, f123_7, hFr7⟩ :=
    xyzz_madd_spec (fs := f6) (isHi := true) (j := 31 - n) (clks := cMH) pc6 x2_6 x10_6 x1_6
      (by rw [ff6.1]; exact hf0_4) hRo6 hj6 (by omega)
      (validRetPc_of_check combRetPcs_ok (by simp))
      (by dsimp only [cMH]; rw [List.length_take, List.length_drop, hLenAll]; simp; omega)
  simp only [Bool.not_true, Bool.false_and] at rMH hMHMod
  -- 3. li a0, 0; jal xyzz_madd(false, 31 - n); j 0x06a8
  have rL2 := xyzzRun_step1 0x06b6 2 (.addi .x10 .x0 0#32) cL2 f7 pc7
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f8, hf8Eq⟩ : ∃ s, execXyzzOp cL2 (.addi .x10 .x0 0#32) 2 f7 = s := ⟨_, rfl⟩
  rw [hf8Eq] at rL2
  have rJML := xyzzRun_step1 0x06b8 2 (.jal .x1 0xfffffa1a#32) cJML f8
    (by rw [← hf8Eq]; simp [execXyzzOp, pc7])
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f9, hf9Eq⟩ : ∃ s, execXyzzOp cJML (.jal .x1 0xfffffa1a#32) 2 f8 = s := ⟨_, rfl⟩
  rw [hf9Eq] at rJML
  have hf9 : f9.pc = 0x00d2#32 ∧ f9.getR .x1 = 0x06ba#32 ∧ f9.getR .x2 = 0x0eec#32 ∧
      f9.getR .x10 = 0#32 ∧ FifosEq f9 f7 ∧ f9.mem = f7.mem := by
    rw [← hf9Eq, ← hf8Eq]
    rcases f7 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_7
    dsimp only at pc7; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, x2_7, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, by decide,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf8Eq hf9Eq
  rcases hf9 with ⟨pc9, x1_9, x2_9, x10_9, ff9, m9⟩
  have hRo9 : FsRodataLoaded f9.mem := fun i hi => by
    have hrl : i < 284 := by simpa [xyzzRodataWords_length] using hi
    rw [m9, hFr7 _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega))]; exact hRo6 i hi
  have hj9 : f9.mem 1011#10 = BitVec.ofNat 32 (31 - n) := by
    rw [m9, hFr7 1011#10 (by decide)]; exact hj6
  have hSkipEq : ((!false && (31 - n == 0)) : Bool) = isLast := by
    rw [hisLast]
    by_cases h31 : n = 31
    · subst h31; decide
    · have hne0 : 31 - n ≠ 0 := by omega
      simp [h31, hne0]
  obtain ⟨f10, rML, hMLX, hMLZZ, hMLMod, pc10, _, x2_10, hf0_10, f123_10, hFr10⟩ :=
    xyzz_madd_spec (fs := f9) (isHi := false) (j := 31 - n) (clks := cML) pc9 x2_9 x10_9 x1_9
      (by rw [ff9.1]; exact hf0_7) hRo9 hj9 (by omega)
      (validRetPc_of_check combRetPcs_ok (by simp))
      (by rw [hSkipEq, hisLast]
          dsimp only [cML, nML] at hLenAll ⊢
          rw [List.length_take, List.length_drop, hLenAll]
          by_cases h31 : n = 31 <;> simp [h31])
  rw [hSkipEq] at rML hMLMod
  have rJL := xyzzRun_step1 0x06ba 2 (.jal .x0 0xffffffee#32) cJL f10 pc10
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (fun _ _ _ h => by cases h) trivial
  have hJLEq : execXyzzOp cJL (.jal .x0 0xffffffee#32) 2 f10 = { f10 with pc := 0x06a8#32 } := by
    simp [execXyzzOp, XyzzFastState.setR, pc10]
  rw [hJLEq] at rJL
  have hPcsDc : blockPcs 0x06ac combLpDecSteps = [0x06ac#32, 0x06ae#32] := by decide
  have hfull : XyzzRun (combLpIterPcs isLast) (combLpIterObs isLast) fs clks
      { f10 with pc := 0x06a8#32 } :=
    xyzzRun_cast (((((((((((rLw.trans rBq).trans rDc).trans rJDb).trans rDb).trans rL1).trans
      rJMH).trans rMH).trans rL2).trans rJML).trans rML).trans rJL)
      (by rw [hPcsDc]
          simp only [combLpIterPcs, List.append_assoc, List.cons_append, List.nil_append])
      (by rw [hObsLw, hObsDc,
            show fastOpObs 0x06aa#32 (.beq .x13 .x0 0x12#32) f1 = cNsObs 0x06aa#32 from rfl,
            show fastOpObs 0x06b0#32 (.jal .x1 0xfffff9a4#32) f2 = cNsObs 0x06b0#32 from rfl,
            show fastOpObs 0x06b2#32 (.addi .x10 .x0 1#32) f4 = cNsObs 0x06b2#32 from rfl,
            show fastOpObs 0x06b4#32 (.jal .x1 0xfffffa1e#32) f5 = cNsObs 0x06b4#32 from rfl,
            show fastOpObs 0x06b6#32 (.addi .x10 .x0 0#32) f7 = cNsObs 0x06b6#32 from rfl,
            show fastOpObs 0x06b8#32 (.jal .x1 0xfffffa1a#32) f8 = cNsObs 0x06b8#32 from rfl,
            show fastOpObs 0x06ba#32 (.jal .x0 0xffffffee#32) f10 = cNsObs 0x06ba#32 from rfl]
          simp only [combLpIterObs, List.append_assoc, List.cons_append, List.nil_append])
      hSplit.symm
  -- Curve math: Dbl -> Madd(Hi) -> Madd(Lo)!
  have hEx := (comb1Core_exception_free hk1 hkLt).2 n hn1 hn32
  change (2 * combSliceAccAux bVal 0 32 n + combSliceHi bVal 0 32 (31 - n)) % (n256 : Int) ≠ 0 ∧
      (2 * combSliceAccAux bVal 0 32 n - combSliceHi bVal 0 32 (31 - n)) % (n256 : Int) ≠ 0 ∧
      (2 * combSliceAccAux bVal 0 32 n + combSliceHi bVal 0 32 (31 - n) +
        combSliceLo bVal 0 32 (31 - n)) % (n256 : Int) ≠ 0 ∧
      (2 * combSliceAccAux bVal 0 32 n + combSliceHi bVal 0 32 (31 - n) -
        combSliceLo bVal 0 32 (31 - n)) % (n256 : Int) ≠ 0 at hEx
  have h2aNz : (2 * combSliceAccAux bVal 0 32 n) % (n256 : Int) ≠ 0 := by
    have ⟨_, _, haccV⟩ := combSlice_val2 bVal 0 32 (by decide)
    have hv := hasVal2_mul2 (haccV n hn1 (Nat.le_of_lt hn32))
    have habs := combSlice_acc_abs_le bVal n
    have hpow : 2 ^ n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
    have hS : (2 ^ 224 + 2 ^ 192 + 2 ^ 160 + 2 ^ 128 + 2 ^ 96 + 2 ^ 64 + 2 ^ 32 + 1 : Int) > 0 := by
      decide +kernel
    have hle1 : ((2 ^ n - 1 : Nat) : Int) ≤ ((2 ^ 31 - 1 : Nat) : Int) := by omega
    have hle2 := Int.mul_le_mul_of_nonneg_right hle1 (Int.le_of_lt hS)
    have h2n : 2 * (((2 ^ 31 - 1 : Nat) : Int) *
        (2 ^ 224 + 2 ^ 192 + 2 ^ 160 + 2 ^ 128 + 2 ^ 96 + 2 ^ 64 + 2 ^ 32 + 1)) <
        2 * (n256 : Int) := by
      exact_mod_cast (by decide +kernel :
        2 * ((2 ^ 31 - 1) * (2 ^ 224 + 2 ^ 192 + 2 ^ 160 + 2 ^ 128 + 2 ^ 96 + 2 ^ 64 + 2 ^ 32 +
          1)) <
        2 * n256)
    have h2abs : (2 * combSliceAccAux bVal 0 32 n).natAbs =
        2 * (combSliceAccAux bVal 0 32 n).natAbs := by rw [Int.natAbs_mul]; rfl
    exact hasVal2_not_dvd_n256 hv (by
      have : (2 ^ (0 + 1) : Int) * (n256 : Int) = 2 * (n256 : Int) := by rw [Int.pow_one]
      omega)
  obtain ⟨xD, yD, _, _, hPtD, hRepD⟩ :=
    xyzzDbl_aff_step hRep0 (show affZMul (combSliceAccAux bVal 0 32 n) p256GAff =
      .pt x0 y0 from hPt0) h2aNz
  have hF3Pt : fsXyzzPt f3 = fsXyzzPt fs := by
    have hEq : ∀ base, base = 955 ∨ base = 963 ∨ base = 971 ∨ base = 979 →
        slotVal f3 base = slotVal fs base := fun base hb => by
      unfold slotVal
      rw [← memReadWords_eq_fsReadWords, ← memReadWords_eq_fsReadWords]
      exact congrArg xyzzWordsVal (memReadWords_congr_cl fun j hj => by
        rw [m3, m2]
        have hne : BitVec.ofNat 10 (base + j) ≠ 1011#10 := by
          intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this
          rcases hb with rfl | rfl | rfl | rfl <;> omega
        simp [beq_false_of_ne hne])
    simp only [fsXyzzPt, hEq 955 (by simp), hEq 963 (by simp), hEq 971 (by simp), hEq 979 (by simp)]
  have hRepF6 : (xyzzFromMont (fsXyzzPt f6)).representsAff xD yD := by
    have hEq6 : fsXyzzPt f6 = fsXyzzPt f4 := by
      simp only [fsXyzzPt, slotVal, ← memReadWords_eq_fsReadWords, m6]
    rw [hEq6]
    have h1 := xyzzPt_fromMont_modEq hDbMod
    have h2 := xyzzDblMont_fromMont (fsXyzzPt f3)
    rw [hF3Pt] at h1 h2
    exact xyzzRep_of_modEq ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1,
      h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩ hRepD
  have hB6 : xyzzWordsVal (fsReadWords f6 1016 8) = bVal := by
    dsimp only [bVal]
    rw [← hB, ← memReadWords_eq_fsReadWords, ← memReadWords_eq_fsReadWords]
    exact congrArg xyzzWordsVal (memReadWords_congr_cl fun j hj => by
      rw [m6, hFr4 _ (Or.inr (by rw [BitVec.toNat_ofNat]; omega)), m3, m2]
      have hne : BitVec.ofNat 10 (1016 + j) ≠ 1011#10 := by
        intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
      simp [beq_false_of_ne hne])
  obtain ⟨rxH, ryH, _, _, hxHM, hyHM, _, _, hNegH, hPtH⟩ := getCol_aff_point bVal true (31 - n)
  simp only [↓reduceIte] at hPtH
  obtain ⟨xM, yM, _, _, hPtM, hRepM⟩ := xyzzMadd_aff_step hRepF6 hPtD hPtH hEx.1 hEx.2.1
  have hRepF9 : (xyzzFromMont (fsXyzzPt f9)).representsAff xM yM := by
    have hEq9 : fsXyzzPt f9 = fsXyzzPt f7 := by
      simp only [fsXyzzPt, slotVal, ← memReadWords_eq_fsReadWords, m9]
    rw [hEq9]
    have hMH1 := hMHMod
    simp only [↓reduceIte, hB6] at hMH1
    have hX2 : slotVal f6 (695 + 128 + 16 * getColIdx bVal true (31 - n)) = toMont rxH := by
      unfold slotVal
      have hSl :=
        fsReadWords_roTbl2x4X hRo6 true (getColIdx bVal true (31 -
          n)) (getColIdx_lt bVal true (31 - n))
      simp only [↓reduceIte] at hSl; rw [hSl]; exact hxHM
    have hY2 : slotVal f6 (695 + 128 + 16 * getColIdx bVal true (31 - n) + 8) = toMont ryH := by
      unfold slotVal
      have hSl :=
        fsReadWords_roTbl2x4Y hRo6 true (getColIdx bVal true (31 -
          n)) (getColIdx_lt bVal true (31 - n))
      simp only [↓reduceIte] at hSl; rw [hSl]; exact hyHM
    rw [hX2, hY2] at hMH1
    have h1 := xyzzPt_fromMont_modEq (hMH1 trivial)
    have h2 := xyzzMaddMont_fromMont_eq (fsXyzzPt f6) (x2 := rxH) rfl hNegH
    exact xyzzRep_of_modEq ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1,
      h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩ hRepM
  have hB9 : xyzzWordsVal (fsReadWords f9 1016 8) = bVal := by
    rw [← hB6, ← memReadWords_eq_fsReadWords, ← memReadWords_eq_fsReadWords]
    exact congrArg xyzzWordsVal (memReadWords_congr_cl fun j hj => by
      rw [m9, hFr7 _ (Or.inr (by rw [BitVec.toNat_ofNat]; omega))])
  obtain ⟨rxL, ryL, _, _, hxLM, hyLM, _, _, hNegL, hPtL⟩ := getCol_aff_point bVal false (31 - n)
  simp only [Bool.false_eq_true, ↓reduceIte] at hPtL
  obtain ⟨x1, y1, _, _, hPt1, hRep1⟩ := xyzzMadd_aff_step hRepF9 hPtM hPtL hEx.2.2.1 hEx.2.2.2
  have hAccSucc : combSliceAccAux bVal 0 32 (n + 1) =
      2 * combSliceAccAux bVal 0 32 n + combSliceHi bVal 0 32 (31 - n) +
        combSliceLo bVal 0 32 (31 - n) := by
    simp [combSliceAccAux]
  rw [← hAccSucc] at hPt1
  have hX2L : slotVal f9 (695 + 0 + 16 * getColIdx bVal false (31 - n)) = toMont rxL := by
    unfold slotVal
    have hSl :=
      fsReadWords_roTbl2x4X hRo9 false (getColIdx bVal false (31 -
        n)) (getColIdx_lt bVal false (31 - n))
    simp only [Bool.false_eq_true, ↓reduceIte] at hSl; rw [hSl]; exact hxLM
  have hY2L : slotVal f9 (695 + 0 + 16 * getColIdx bVal false (31 - n) + 8) = toMont ryL := by
    unfold slotVal
    have hSl :=
      fsReadWords_roTbl2x4Y hRo9 false (getColIdx bVal false (31 -
        n)) (getColIdx_lt bVal false (31 - n))
    simp only [Bool.false_eq_true, ↓reduceIte] at hSl; rw [hSl]; exact hyLM
  simp only [Bool.false_eq_true, ↓reduceIte, hB9] at hMLX hMLZZ hMLMod
  rw [hX2L, hY2L] at hMLX hMLZZ hMLMod
  have hFM2 := xyzzMaddMont_fromMont_eq (fsXyzzPt f9) (x2 := rxL) rfl hNegL
  have hX10Eq : fromMont (slotVal f10 955) % p256 =
      (xyzzMadd (xyzzFromMont (fsXyzzPt f9)) rxL
        (if getColNeg bVal false (31 - n) then fpOpp ryL else ryL)).X % p256 := by
    have h1 : fromMont (slotVal f10 955) % p256 =
        fromMont (xyzzMaddMont (fsXyzzPt f9) (toMont rxL)
          (if getColNeg bVal false (31 - n) then p256 - toMont ryL else toMont ryL)).X % p256 := by
      rw [fromMont_mod_eq hMLX]
    exact h1.trans hFM2.1
  have hZZ10Eq : fromMont (slotVal f10 971) % p256 =
      (xyzzMadd (xyzzFromMont (fsXyzzPt f9)) rxL
        (if getColNeg bVal false (31 - n) then fpOpp ryL else ryL)).ZZ % p256 := by
    have h1 : fromMont (slotVal f10 971) % p256 =
        fromMont (xyzzMaddMont (fsXyzzPt f9) (toMont rxL)
          (if getColNeg bVal false (31 - n) then p256 - toMont ryL else toMont ryL)).ZZ % p256 := by
      rw [fromMont_mod_eq hMLZZ]
    exact h1.trans hFM2.2.2.1
  refine ⟨{ f10 with pc := 0x06a8#32 }, x1, y1, hfull, rfl, x2_10, hf0_10,
    by change f10.mem 1011#10 = _; rw [hFr10 1011#10 (by decide)]; exact hj9,
    hPt1,
    ⟨by change fromMont (slotVal f10 971) % p256 ≠ 0; rw [hZZ10Eq]; exact hRep1.1,
     by change fromMont (slotVal f10 955) % p256 = (x1 * fromMont (slotVal f10 971)) % p256
        rw [hX10Eq, Nat.mul_mod, hZZ10Eq, ← Nat.mul_mod]; exact hRep1.2.2.1⟩,
    fun hn31 => by
      have hisF : isLast = false := by rw [hisLast]; simp [Nat.ne_of_lt hn31]
      have hM := hMLMod hisF
      have h1 := xyzzPt_fromMont_modEq hM
      exact xyzzRep_of_modEq ⟨h1.1.trans hFM2.1, h1.2.1.trans hFM2.2.1,
        h1.2.2.1.trans hFM2.2.2.1, h1.2.2.2.trans hFM2.2.2.2⟩ hRep1,
    ⟨f123_10.1.trans (ff9.2.1.trans (f123_7.1.trans (ff6.2.1.trans (f123_4.1.trans (ff3.2.1.trans
       (ff2.2.1.trans ff1.2.1)))))),
     f123_10.2.1.trans (ff9.2.2.1.trans (f123_7.2.1.trans (ff6.2.2.1.trans (f123_4.2.1.trans
       (ff3.2.2.1.trans (ff2.2.2.1.trans ff1.2.2.1)))))),
     f123_10.2.2.trans (ff9.2.2.2.trans (f123_7.2.2.trans (ff6.2.2.2.trans (f123_4.2.2.trans
       (ff3.2.2.2.trans (ff2.2.2.2.trans ff1.2.2.2))))))⟩,
    fun a ha => by
      change f10.mem a = fs.mem a
      rw [hFr10 a (by omega), m9, hFr7 a (by omega), m6, hFr4 a (by omega), m3, m2]
      have hne : a ≠ 1011#10 := by intro h; subst h; simp at ha
      simp [beq_false_of_ne hne]⟩

/-- **Exact Phase-1 Comb Scalar-Mul (`0x064c..0x06bc`, `854,642` steps) Contract:**
Computes `(X_mont, ZZ_mont)` at `955..962` and `971..978` representing `oddAdjustN256 k · G`
with `ZZ_mont % p256 ≠ 0` and `fromMont X_mont ≡ (k · G).x * fromMont ZZ_mont (mod p256)`,
preserving `sp = 0x0eec#32`, `f0.entries = []`, `F123Eq`, `FsRodataLoaded`, and `240(sp)`
(`start_cycle`, word `1015`). -/
theorem xyzz_comb_full_spec {fs : XyzzFastState} {k : Nat} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x064c#32) (hsp : fs.getR .x2 = 0x0eec#32) (hf0 : fs.f0.entries = [])
    (hro : FsRodataLoaded fs.mem)
    (hkVal : xyzzWordsVal (fsReadWords fs 955 8) = k)
    (hk1 : 1 ≤ k) (hkLt : k < n256) (hclks : clks.length = 854642) :
    let xAff := (jacToAffPair (ecdsaJacScalarMul k (ecdsaJacOfAff Gx Gy))).1
    ∃ fs' : XyzzFastState,
      XyzzRun combFullPcs combFullObs fs clks fs' ∧
      fs'.pc = 0x06bc#32 ∧ fs'.getR .x2 = 0x0eec#32 ∧ fs'.f0.entries = [] ∧
      fromMont (slotVal fs' 971) % p256 ≠ 0 ∧
      fromMont (slotVal fs' 955) % p256 = (xAff * fromMont (slotVal fs' 971)) % p256 ∧
      fs'.mem 1015#10 = fs.mem 1015#10 ∧
      FsRodataLoaded fs'.mem ∧ F123Eq fs' fs ∧
      (∀ a : BitVec 10, a.toNat < 952 → fs'.mem a = fs.mem a) := by
  intro xAff
  let cPr := clks.take 215
  let cIn := (clks.drop 215).take 9514
  let cL30 := (clks.drop 9729).take (30 * 27345)
  let cLast := (clks.drop (9729 + 30 * 27345)).take 24561
  let cEx := clks.drop (9729 + 30 * 27345 + 24561)
  have hSplit : clks = cPr ++ cIn ++ cL30 ++ cLast ++ cEx := by
    calc clks = cPr ++ clks.drop 215 := (List.take_append_drop 215 clks).symm
      _ = cPr ++ cIn ++ clks.drop 9729 := by rw [xyzz_drop_cut clks 215 9514]; simp [cIn]
      _ = cPr ++ cIn ++ cL30 ++ clks.drop (9729 + 30 * 27345) := by
          rw [xyzz_drop_cut clks 9729 (30 * 27345)]; simp [cL30]
      _ = _ := by rw [xyzz_drop_cut clks (9729 + 30 * 27345) 24561]; simp [cLast, cEx]
  obtain ⟨f1, rPr, pc1, sp1, hB1, ff1, hpr1⟩ :=
    comb_prep_spec (clks := cPr) hpc hsp hro hkVal hk1 hkLt (by simp [cPr, hclks])
  have hro1 : FsRodataLoaded f1.mem := fun i hi => by
    have hrl : i < 284 := by simpa [xyzzRodataWords_length] using hi
    rw [hpr1 _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega))]; exact hro i hi
  obtain ⟨f2, x1, y1, rIn, pc2, sp2, hf0_2, hj2, hPt2, hRep2, f123_2, hpr2⟩ :=
    comb_init_spec (fs := f1) (clks := cIn) pc1 sp1 (by rw [ff1.1]; exact hf0) hro1 hB1 hk1 hkLt
      (by simp [cIn, hclks])
  have hB2 : xyzzWordsVal (fsReadWords f2 1016 8) = combBits 256 (oddAdjustN256 k) := by
    rw [← hB1, ← memReadWords_eq_fsReadWords, ← memReadWords_eq_fsReadWords]
    exact congrArg xyzzWordsVal (memReadWords_congr_cl fun j hj =>
      hpr2 _ (Or.inr (by rw [BitVec.toNat_ofNat]; omega)))
  have hro2 : FsRodataLoaded f2.mem := fun i hi => by
    have hrl : i < 284 := by simpa [xyzzRodataWords_length] using hi
    rw [hpr2 _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega))]; exact hro1 i hi
  -- 30 iterations (n = 1..30)
  have hLoop30 : ∀ m : Nat, m ≤ 30 →
      ∀ {cs : List (BitVec 30)}, cs.length = 27345 * m →
      ∃ (fm : XyzzFastState) (xm ym : Nat),
        XyzzRun ((List.range m).flatMap fun _ => combLpIterPcs false)
          ((List.range m).flatMap fun _ => combLpIterObs false) f2 cs fm ∧
        fm.pc = 0x06a8#32 ∧ fm.getR .x2 = 0x0eec#32 ∧ fm.f0.entries = [] ∧
        fm.mem 1011#10 = BitVec.ofNat 32 (31 - m) ∧
        affZMul (combSliceAccAux (combBits 256 (oddAdjustN256 k)) 0 32 (m + 1)) p256GAff =
          .pt xm ym ∧
        (xyzzFromMont (fsXyzzPt fm)).representsAff xm ym ∧
        F123Eq fm f2 ∧
        (∀ a : BitVec 10, a.toNat < 952 ∨ 1015 ≤ a.toNat → fm.mem a = f2.mem a) := by
    intro m hm
    induction m with
    | zero =>
      intro cs hL
      cases cs with
      | cons _ _ => simp at hL
      | nil =>
        exact ⟨f2, x1, y1, XyzzRun.refl f2, pc2, sp2, hf0_2, hj2, hPt2, hRep2,
          ⟨rfl, rfl, rfl⟩, fun _ _ => rfl⟩
    | succ m ih =>
      intro cs hL
      let c0 := cs.take (27345 * m)
      let c1 := cs.drop (27345 * m)
      have hSp : cs = c0 ++ c1 := (List.take_append_drop (27345 * m) cs).symm
      obtain ⟨fm, xm, ym, r0, pcm, spm, hf0m, hjm, hPtm, hRepm, f123m, hprm⟩ :=
        ih (by omega) (cs := c0) (by dsimp only [c0]; rw [List.length_take, hL]; omega)
      have hrom : FsRodataLoaded fm.mem := fun i hi => by
        have hrl : i < 284 := by simpa [xyzzRodataWords_length] using hi
        rw [hprm _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega))]; exact hro2 i hi
      have hBm : xyzzWordsVal (fsReadWords fm 1016 8) = combBits 256 (oddAdjustN256 k) := by
        rw [← hB2, ← memReadWords_eq_fsReadWords, ← memReadWords_eq_fsReadWords]
        exact congrArg xyzzWordsVal (memReadWords_congr_cl fun j hj => hprm _
          (Or.inr (by rw [BitVec.toNat_ofNat]; omega)))
      have hmNe31 : m + 1 ≠ 31 := by omega
      obtain ⟨fm', xm', ym', r1, pcm', spm', hf0m', hjm', hPtm', _, hRepm', f123m', hprm'⟩ :=
        comb_lp_iter_spec (fs := fm) (k := k) (n := m + 1) (isLast := false) (clks :=
          c1) pcm spm hf0m hrom hBm
          (by rw [hjm, show 31 - m = 32 - (m +
            1) by omega]) (by omega) (by omega) (by simp [hmNe31]) hk1 hkLt hPtm hRepm
          (by simp only [hmNe31, ↓reduceIte]; dsimp only [c1]; rw [List.length_drop, hL]; omega)
      have hfullM : XyzzRun ((List.range (m + 1)).flatMap fun _ => combLpIterPcs false)
          ((List.range (m + 1)).flatMap fun _ => combLpIterObs false) f2 cs fm' :=
        xyzzRun_cast (r0.trans r1)
          (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil])
          (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil])
          hSp.symm
      exact ⟨fm', xm', ym', hfullM, pcm', spm', hf0m',
        by rw [hjm', show 31 - (m + 1) = 31 - (m + 1) from rfl], hPtm', hRepm' (by omega),
        ⟨f123m'.1.trans f123m.1, f123m'.2.1.trans f123m.2.1, f123m'.2.2.trans f123m.2.2⟩,
        fun a ha => (hprm' a ha).trans (hprm a ha)⟩
  obtain ⟨f3, x30, y30, rL30, pc3, sp3, hf0_3, hj3, hPt3, hRep3, f123_3, hpr3⟩ :=
    hLoop30 30 (by decide) (cs := cL30)
      (by dsimp only [cL30]; rw [List.length_take, List.length_drop, hclks]; decide)
  have hro3 : FsRodataLoaded f3.mem := fun i hi => by
    have hrl : i < 284 := by simpa [xyzzRodataWords_length] using hi
    rw [hpr3 _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega))]; exact hro2 i hi
  have hB3 : xyzzWordsVal (fsReadWords f3 1016 8) = combBits 256 (oddAdjustN256 k) := by
    rw [← hB2, ← memReadWords_eq_fsReadWords, ← memReadWords_eq_fsReadWords]
    exact congrArg xyzzWordsVal (memReadWords_congr_cl fun j hj => hpr3 _
      (Or.inr (by rw [BitVec.toNat_ofNat]; omega)))
  -- Final iteration n = 31 (j = 0, skipYz = true)
  obtain ⟨f4, x32, y32, rLast, pc4, sp4, hf0_4, hj4, hPt4, hXZ4, _, f123_4, hpr4⟩ :=
    comb_lp_iter_spec (fs := f3) (k := k) (n := 31) (isLast := true) (clks :=
      cLast) pc3 sp3 hf0_3 hro3 hB3
      hj3 (by decide) (by decide) rfl hk1 hkLt hPt3 hRep3
      (by dsimp only [cLast]; rw [List.length_take, List.length_drop, hclks]; decide)
  -- Exit check: lw x13, 224(sp) (= 0), beqz x13, 0x06bc (taken!)
  have hcExL : cEx.length = 2 := by dsimp only [cEx]; rw [List.length_drop, hclks]
  let cEx0 := cEx[0]'(by omega)
  let cEx1 := cEx[1]'(by omega)
  have hExSp : cEx = [cEx0, cEx1] := by
    match h : cEx, hcExL with
    | [a, b], _ => simp [cEx0, cEx1, h]
  have hC := comb_certs
  have rEx0 := xyzzRun_step1 0x06a8 2 (.lw .x13 .x2 0xe0#32) cEx0 f4 pc4
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h)
    (by simp [fastOpReady, sp4])
  obtain ⟨f5, hf5Eq⟩ : ∃ s, execXyzzOp cEx0 (.lw .x13 .x2 0xe0#32) 2 f4 = s := ⟨_, rfl⟩
  rw [hf5Eq] at rEx0
  have hObsEx0 : fastOpObs 0x06a8#32 (.lw .x13 .x2 0xe0#32) f4 =
      cLdObs 0x06a8#32 (0x0eec#32 + 224#32) := by
    simp [fastOpObs, sp4, cLdObs]
  have hf5 : f5.pc = 0x06aa#32 ∧ f5.getR .x2 = 0x0eec#32 ∧ f5.getR .x13 = 0#32 ∧
      FifosEq f5 f4 ∧ f5.mem = f4.mem := by
    rw [← hf5Eq]
    rcases f4 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at hj4
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at sp4
    dsimp only at pc4; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, sp4, show (0x0eec#32 + 0xe0#32 : BitVec 32).extractLsb' 2 10 = 1011#10 by decide,
      hj4, FifosEq]
    exact ⟨by decide, trivial, by decide, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf5Eq
  rcases hf5 with ⟨pc5, x2_5, x13_5, ff5, m5⟩
  have rEx1 := xyzzRun_step1 0x06aa 2 (.beq .x13 .x0 0x12#32) cEx1 f5 pc5
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  have hEx1Eq : execXyzzOp cEx1 (.beq .x13 .x0 0x12#32) 2 f5 = { f5 with pc := 0x06bc#32 } := by
    have hx13' : f5.regs.X13 = 0#32 := x13_5
    simp [execXyzzOp, pc5, hx13', XyzzFastState.getR, SReg.toReg, BioRegs.get]
  rw [hEx1Eq] at rEx1
  have rEx : XyzzRun [0x06a8#32, 0x06aa#32]
      [cLdObs 0x06a8#32 (0x0eec#32 + 224#32), cNsObs 0x06aa#32] f4 cEx
      { f5 with pc := 0x06bc#32 } :=
    xyzzRun_cast (rEx0.trans rEx1) rfl
      (by rw [hObsEx0]; simp [fastOpObs, cNsObs]) hExSp.symm
  have hfull : XyzzRun combFullPcs combFullObs fs clks { f5 with pc := 0x06bc#32 } :=
    xyzzRun_cast ((((rPr.trans rIn).trans rL30).trans rLast).trans rEx)
      (by simp only [combFullPcs, List.append_assoc])
      (by simp only [combFullObs, List.append_assoc])
      hSplit.symm
  -- Connect x32 = xAff via `comb1Core_reconstruct` and `affZMul_oddAdjust_x`!
  have hRec : combSliceAccAux (combBits 256 (oddAdjustN256 k)) 0 32 32 =
      (oddAdjustN256 k : Int) := comb1Core_reconstruct hk1 hkLt
  obtain ⟨xo, yo, _, _, hPtO, hxoEq⟩ := affZMul_oddAdjust_x hk1 hkLt
  rw [hRec, hPtO] at hPt4
  have hx32Eq : x32 = xAff := (AffPt.pt.inj hPt4).1.symm.trans hxoEq
  rw [hx32Eq] at hXZ4
  have hSlot5 : ∀ b, slotVal { f5 with pc := 0x06bc#32 } b = slotVal f4 b := fun b => by
    simp only [slotVal, ← memReadWords_eq_fsReadWords, m5]
  refine ⟨{ f5 with pc := 0x06bc#32 }, hfull, rfl, x2_5, by rw [ff5.1]; exact hf0_4,
    by rw [hSlot5]; exact hXZ4.1, by rw [hSlot5, hSlot5]; exact hXZ4.2,
    by change f5.mem 1015#10 = fs.mem 1015#10
       rw [m5, hpr4 1015#10 (by decide), hpr3 1015#10 (by decide), hpr2 1015#10 (by decide),
         hpr1 1015#10 (by decide)],
    fun i hi => by
      have hrl : i < 284 := by simpa [xyzzRodataWords_length] using hi
      change f5.mem _ = _
      rw [m5, hpr4 _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega)),
        hpr3 _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega)),
        hpr2 _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega)),
        hpr1 _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega))]
      exact hro i hi,
    ⟨ff5.2.1.trans (f123_4.1.trans (f123_3.1.trans (f123_2.1.trans ff1.2.1))),
     ff5.2.2.1.trans (f123_4.2.1.trans (f123_3.2.1.trans (f123_2.2.1.trans ff1.2.2.1))),
     ff5.2.2.2.trans (f123_4.2.2.trans (f123_3.2.2.trans (f123_2.2.2.trans ff1.2.2.2)))⟩,
    fun a ha => by
      change f5.mem a = fs.mem a
      rw [m5, hpr4 a (Or.inl ha), hpr3 a (Or.inl ha), hpr2 a (Or.inl ha),
        hpr1 a (Or.inl (by omega))]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
