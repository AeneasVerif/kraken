module

public import JasminRISCV.ArchSem
public import Kraken.RISCV.Semantics
import all Kraken.Mem

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Word-Level and Memory-Level Equivalence (`JasminRISCV.Word` ↔ `Kraken.RISCV`)

Proves exact correspondence between Jasmin's Coq-style word/memory primitives and
Kraken's `BitVec` / `Kraken.Mem` primitives, and proves counterexample witnesses
for genuine semantic discrepancies (notably `REMU` on divisor `0`).
-/

@[expose] public section

namespace JasminRISCV.Equiv

open Kraken.RISCV

/-! ## Basic BitVec / Word Correspondence -/

@[simp] theorem wrepr_u32_toNat (x : BitVec 32) :
    Word.wrepr .u32 (x.toNat : Int) = x := by
  apply BitVec.eq_of_toNat_eq
  simp [Word.wrepr]

@[simp] theorem wrepr_u32_toInt (x : BitVec 32) :
    Word.wrepr .u32 x.toInt = x := by
  simp [Word.wrepr]

@[simp] theorem wlt_signed_iff_slt (x y : BitVec 32) :
    Word.wlt .signed x y = x.slt y := by
  simp only [Word.wlt, Word.wsigned, BitVec.slt]
  rfl

@[simp] theorem wlt_unsigned_iff_ult (x y : BitVec 32) :
    Word.wlt .unsigned x y = x.ult y := by
  simp [Word.wlt, BitVec.ult]

@[simp] theorem wle_signed_iff_sle (x y : BitVec 32) :
    Word.wle .signed x y = x.sle y := by
  simp only [Word.wle, Word.wsigned, BitVec.sle]
  rfl

@[simp] theorem wle_unsigned_iff_ule (x y : BitVec 32) :
    Word.wle .unsigned x y = x.ule y := by
  simp [Word.wle, BitVec.ule]

@[simp] theorem wnot_eq_complement (x : BitVec 32) :
    Word.wnot x = ~~~x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Word.wnot, BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, BitVec.getLsbD_not, hi,
    decide_true, Bool.xor_true, Bool.true_and]

theorem signExtend_u32_of_u8 (w : BitVec 8) :
    Word.signExtend .u32 w = w.signExtend 32 := by
  simp [Word.signExtend, Word.wrepr, BitVec.signExtend]

theorem signExtend_u32_of_u16 (w : BitVec 16) :
    Word.signExtend .u32 w = w.signExtend 32 := by
  simp [Word.signExtend, Word.wrepr, BitVec.signExtend]

theorem signExtend_u32_of_u32 (w : BitVec 32) :
    Word.signExtend .u32 w = w := by
  simp [Word.signExtend]

theorem zeroExtend_u32_of_u8 (w : BitVec 8) :
    Word.zeroExtend .u32 w = w.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  simp [Word.zeroExtend, Word.wrepr]

theorem zeroExtend_u32_of_u16 (w : BitVec 16) :
    Word.zeroExtend .u32 w = w.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  simp [Word.zeroExtend, Word.wrepr]

theorem zeroExtend_u8_of_u32 (w : BitVec 32) :
    Word.zeroExtend .u8 w = w.setWidth 8 := by
  apply BitVec.eq_of_toNat_eq
  simp [Word.zeroExtend, Word.wrepr]

theorem zeroExtend_u16_of_u32 (w : BitVec 32) :
    Word.zeroExtend .u16 w = w.setWidth 16 := by
  apply BitVec.eq_of_toNat_eq
  simp [Word.zeroExtend, Word.wrepr]

theorem zeroExtend_u32_of_u32 (w : BitVec 32) :
    Word.zeroExtend .u32 w = w := by
  apply BitVec.eq_of_toNat_eq
  simp [Word.zeroExtend, Word.wrepr]

/-! ## Shift Operations -/

theorem shiftMask_eq_mod32 (w : BitVec 32) :
    Word.wunsigned (Word.zeroExtend .u8 w &&& Word.wrepr .u8 31) =
    ((w.toNat % 32 : Nat) : Int) := by
  have h1 : (Word.zeroExtend .u8 w &&& Word.wrepr .u8 31).toNat = w.toNat % 256 &&& 31 := by
    simp [Word.zeroExtend, Word.wrepr]
  have h2 : (w.toNat % 256 &&& 31) = (w.toNat % 256) % 32 := by
    rw [Nat.and_two_pow_sub_one_eq_mod _ 5]
  rw [Word.wunsigned, h1, h2]
  have hmod : (w.toNat % 256) % 32 = w.toNat % 32 := by omega
  rw [hmod]

theorem wshl_eq_shiftLeft (x : BitVec 32) {n : Nat} (hn : n < 32) :
    Word.wshl x (n : Int) = x <<< n := by
  unfold Word.wshl
  dsimp only [WSize.bits]
  have hmin : min ((32 : Nat) : Int) (n : Int) = (n : Int) := by omega
  rw [hmin]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hpos : ¬ ((n : Int) ≤ 0) := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hpos)]
    apply BitVec.eq_of_toNat_eq
    simp only [Word.wrepr, Word.wunsigned, Int.toNat_natCast, BitVec.toNat_ofInt,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hmul : (x.toNat : Int) * (2 : Int) ^ n = ((x.toNat * 2 ^ n : Nat) : Int) := by
      simp [Int.natCast_mul, Int.natCast_pow]
    rw [hmul, ← Int.natCast_emod, Int.toNat_natCast]

theorem wshr_eq_ushiftRight (x : BitVec 32) {n : Nat} (hn : n < 32) :
    Word.wshr x (n : Int) = x.ushiftRight n := by
  unfold Word.wshr
  dsimp only [WSize.bits]
  have hmin : min ((32 : Nat) : Int) (n : Int) = (n : Int) := by omega
  rw [hmin]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hpos : ¬ ((n : Int) ≤ 0) := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hpos)]
    apply BitVec.eq_of_toNat_eq
    simp only [Word.wrepr, Word.wunsigned, Int.toNat_natCast, BitVec.toNat_ofInt]
    have hdiv : (x.toNat : Int) / (2 : Int) ^ n = ((x.toNat / 2 ^ n : Nat) : Int) := by
      rw [show (2 : Int) ^ n = ((2 ^ n : Nat) : Int) from (Int.natCast_pow 2 n).symm,
        ← Int.natCast_ediv]
    rw [hdiv, ← Int.natCast_emod, Int.toNat_natCast]
    have hlt : x.toNat / 2 ^ n < 2 ^ 32 := Nat.div_lt_of_lt_mul (by
      have := x.isLt
      have : (1 : Nat) ≤ 2 ^ n := Nat.one_le_two_pow
      omega)
    rw [Nat.mod_eq_of_lt hlt]
    simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]

theorem wsar_eq_sshiftRight (x : BitVec 32) {n : Nat} (hn : n < 32) :
    Word.wsar x (n : Int) = x.sshiftRight n := by
  unfold Word.wsar
  dsimp only [WSize.bits]
  have hmin : min ((32 : Nat) : Int) (n : Int) = (n : Int) := by omega
  rw [hmin]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hpos : ¬ ((n : Int) ≤ 0) := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hpos)]
    apply BitVec.eq_of_toInt_eq
    have hshift : (x.sshiftRight n).toInt = x.toInt >>> n := BitVec.toInt_sshiftRight
    have hpNat : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hp : (1 : Int) ≤ (2 : Int) ^ n := by exact_mod_cast hpNat
    have hp0 : (0 : Int) < (2 : Int) ^ n := by omega
    have hfdiv : Int.fdiv x.toInt ((2 : Int) ^ n) = x.toInt >>> n := by
      rw [Int.shiftRight_eq_div_pow, Int.fdiv_eq_ediv_of_nonneg x.toInt (by omega)]
      simp [Int.natCast_pow]
    rw [hshift, ← hfdiv, Word.wrepr, Word.wsigned, Int.toNat_natCast, BitVec.toInt_ofInt]
    have hx := x.toInt_lt
    have hxmin := x.le_toInt
    have heq : Int.fdiv x.toInt ((2 : Int) ^ n) = x.toInt / ((2 : Int) ^ n) :=
      Int.fdiv_eq_ediv_of_nonneg x.toInt (by omega)
    rw [heq]
    have hlo : -(2 ^ 31 : Int) ≤ x.toInt / ((2 : Int) ^ n) := by
      rw [Int.le_ediv_iff_mul_le hp0]
      have hmul : (-(2 ^ 31 : Int)) * ((2 : Int) ^ n) ≤ (-(2 ^ 31 : Int)) * 1 :=
        Int.mul_le_mul_of_nonpos_left (by decide) hp
      omega
    have hhi : x.toInt / ((2 : Int) ^ n) < (2 ^ 31 : Int) := by
      rw [Int.ediv_lt_iff_lt_mul hp0]
      have hmul : (2 ^ 31 : Int) * 1 ≤ (2 ^ 31 : Int) * ((2 : Int) ^ n) :=
        Int.mul_le_mul_of_nonneg_left hp (by decide)
      omega
    dsimp only [WSize.bits]
    exact Int.bmod_eq_of_le (by omega) (by omega)

theorem riscvSllSemi_eq (x y : BitVec 32) :
    riscvSllSemi x (Word.zeroExtend .u8 y) = x <<< (y.toNat % 32) := by
  unfold riscvSllSemi
  rw [shiftMask_eq_mod32, wshl_eq_shiftLeft x (Nat.mod_lt _ (by decide))]

theorem riscvSrlSemi_eq (x y : BitVec 32) :
    riscvSrlSemi x (Word.zeroExtend .u8 y) = x.ushiftRight (y.toNat % 32) := by
  unfold riscvSrlSemi
  rw [shiftMask_eq_mod32, wshr_eq_ushiftRight x (Nat.mod_lt _ (by decide))]

theorem riscvSraSemi_eq (x y : BitVec 32) :
    riscvSraSemi x (Word.zeroExtend .u8 y) = x.sshiftRight (y.toNat % 32) := by
  unfold riscvSraSemi
  rw [shiftMask_eq_mod32, wsar_eq_sshiftRight x (Nat.mod_lt _ (by decide))]

/-! ## M-Extension Multiply Equivalence (`MUL`, `MULH`, `MULHU`, `MULHSU`) -/

private theorem highBits_u32_eq_extract (z : Int) :
    Word.highBits .u32 z = (BitVec.ofInt 64 z).extractLsb' 32 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Word.highBits, Word.wrepr, BitVec.toNat_ofInt, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow, WSize.bits]
  have hfdiv : Int.fdiv z ((2 : Int) ^ 32) = z / ((2 : Int) ^ 32) :=
    Int.fdiv_eq_ediv_of_nonneg z (by decide)
  rw [hfdiv]
  have h1 : (z % ((2 ^ 64 : Nat) : Int)).toNat / 2 ^ 32 =
      ((z % ((2 : Int) ^ 32 * (2 : Int) ^ 32)) / (2 : Int) ^ 32).toNat := by
    have hpow : ((2 ^ 64 : Nat) : Int) = (2 : Int) ^ 32 * (2 : Int) ^ 32 := by decide
    rw [hpow]
    let r := z % ((2 : Int) ^ 32 * (2 : Int) ^ 32)
    change r.toNat / 2 ^ 32 = (r / (2 : Int) ^ 32).toNat
    have hnn : 0 ≤ r := Int.emod_nonneg z (by decide)
    have hdiv : ((r.toNat / 2 ^ 32 : Nat) : Int) = r / (2 : Int) ^ 32 := by
      have h32 : ((2 ^ 32 : Nat) : Int) = (2 : Int) ^ 32 := by decide
      rw [← h32, Int.natCast_ediv, Int.toNat_of_nonneg hnn]
    omega
  have h2 : (z % ((2 : Int) ^ 32 * (2 : Int) ^ 32)) / (2 : Int) ^ 32 =
      (z / (2 : Int) ^ 32) % (2 : Int) ^ 32 := by
    have hmul : z = (2 : Int) ^ 32 * (z / (2 : Int) ^ 32) + z % (2 : Int) ^ 32 :=
      (Int.mul_ediv_add_emod z ((2 : Int) ^ 32)).symm
    have hmod_lt : 0 ≤ z % (2 : Int) ^ 32 ∧ z % (2 : Int) ^ 32 < (2 : Int) ^ 32 :=
      ⟨Int.emod_nonneg z (by decide), Int.emod_lt_of_pos z (by decide)⟩
    have hq_lt : 0 ≤ (z / (2 : Int) ^ 32) % (2 : Int) ^ 32 ∧
        (z / (2 : Int) ^ 32) % (2 : Int) ^ 32 < (2 : Int) ^ 32 :=
      ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    have hdecomp : z % ((2 : Int) ^ 32 * (2 : Int) ^ 32) =
        (2 : Int) ^ 32 * ((z / (2 : Int) ^ 32) % (2 : Int) ^ 32) + z % (2 : Int) ^ 32 := by
      have hq : z / (2 : Int) ^ 32 =
          (2 : Int) ^ 32 * ((z / (2 : Int) ^ 32) / (2 : Int) ^ 32) +
          (z / (2 : Int) ^ 32) % (2 : Int) ^ 32 :=
        (Int.mul_ediv_add_emod _ ((2 : Int) ^ 32)).symm
      have hz' : z =
          ((2 : Int) ^ 32 * (2 : Int) ^ 32) * ((z / (2 : Int) ^ 32) / (2 : Int) ^ 32) +
          ((2 : Int) ^ 32 * ((z / (2 : Int) ^ 32) % (2 : Int) ^ 32) + z % (2 : Int) ^ 32) := by
        calc z = (2 : Int) ^ 32 * (z / (2 : Int) ^ 32) + z % (2 : Int) ^ 32 := hmul
          _ = (2 : Int) ^ 32 *
              ((2 : Int) ^ 32 * ((z / (2 : Int) ^ 32) / (2 : Int) ^ 32) +
               (z / (2 : Int) ^ 32) % (2 : Int) ^ 32) + z % (2 : Int) ^ 32 := by rw [← hq]
          _ = _ := by
              rw [Int.mul_add, ← Int.mul_assoc, Int.add_assoc]
      calc z % ((2 : Int) ^ 32 * (2 : Int) ^ 32)
          = (((2 : Int) ^ 32 * (2 : Int) ^ 32) * ((z / (2 : Int) ^ 32) / (2 : Int) ^ 32) +
             ((2 : Int) ^ 32 * ((z / (2 : Int) ^ 32) % (2 : Int) ^ 32) +
              z % (2 : Int) ^ 32)) % ((2 : Int) ^ 32 * (2 : Int) ^ 32) := by rw [← hz']
        _ = ((2 : Int) ^ 32 * ((z / (2 : Int) ^ 32) % (2 : Int) ^ 32) +
             z % (2 : Int) ^ 32) % ((2 : Int) ^ 32 * (2 : Int) ^ 32) := by
            rw [Int.mul_add_emod_self_left]
        _ = (2 : Int) ^ 32 * ((z / (2 : Int) ^ 32) % (2 : Int) ^ 32) + z % (2 : Int) ^ 32 := by
            exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hdecomp, Int.mul_add_ediv_left _ _ (by decide),
      Int.ediv_eq_zero_of_lt hmod_lt.1 hmod_lt.2, Int.add_zero]
  rw [h1, h2]
  have h32 : ((2 ^ 32 : Nat) : Int) = (2 : Int) ^ 32 := by decide
  rw [h32]
  have hlt : ((z / (2 : Int) ^ 32) % (2 : Int) ^ 32).toNat < 2 ^ 32 := by
    have := Int.emod_lt_of_pos (z / (2 : Int) ^ 32) (show (0 : Int) < (2 : Int) ^ 32 by decide)
    omega
  exact (Nat.mod_eq_of_lt hlt).symm

theorem riscvMulhSemi_eq (x y : BitVec 32) :
    riscvMulhSemi x y = rvMulh x y := by
  unfold riscvMulhSemi Word.wmulhs rvMulh
  rw [highBits_u32_eq_extract]
  congr 1
  simp [Word.wsigned, BitVec.ofInt_mul, BitVec.signExtend]

theorem riscvMulhuSemi_eq (x y : BitVec 32) :
    riscvMulhuSemi x y = rvMulhu x y := by
  unfold riscvMulhuSemi Word.wmulhu rvMulhu
  rw [highBits_u32_eq_extract]
  congr 1

theorem riscvMulhsuSemi_eq (x y : BitVec 32) :
    riscvMulhsuSemi x y = rvMulhsu x y := by
  unfold riscvMulhsuSemi Word.wmulhsu rvMulhsu
  rw [highBits_u32_eq_extract]
  congr 1
  simp [Word.wsigned, Word.wunsigned, BitVec.ofInt_mul, BitVec.signExtend]

/-! ## M-Extension Division & Remainder Equivalence (and `REMU` Discrepancy) -/

theorem riscvDivuSemi_eq (x y : BitVec 32) :
    riscvDivuSemi x y = rvDivu x y := by
  unfold riscvDivuSemi rvDivu
  by_cases hy : y == 0#32
  · simp [hy]
  · simp only [hy, Bool.false_eq_true, ↓reduceIte, Word.wdiv, Word.zDiv]
    have hy0 : Word.wunsigned y ≠ 0 := by
      intro h
      apply hy
      have h0 : y.toNat = 0 := by simpa [Word.wunsigned] using h
      exact beq_iff_eq.mpr (BitVec.eq_of_toNat_eq h0)
    rw [ite_eq_right_iff.mpr (fun h => absurd h hy0)]
    apply BitVec.eq_of_toNat_eq
    have hfdiv : Int.fdiv (x.toNat : Int) (y.toNat : Int) = (x.toNat : Int) / (y.toNat : Int) :=
      Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _)
    have hdiv : (x.toNat : Int) / (y.toNat : Int) = ((x.toNat / y.toNat : Nat) : Int) :=
      (Int.natCast_ediv x.toNat y.toNat).symm
    simp only [Word.wrepr, Word.wunsigned, BitVec.toNat_ofInt, BitVec.toNat_udiv]
    rw [hfdiv]
    change ((x.toNat : Int) / (y.toNat : Int) % ((2 ^ 32 : Nat) : Int)).toNat = x.toNat / y.toNat
    rw [hdiv, ← Int.natCast_emod, Int.toNat_natCast]
    have hlt : x.toNat / y.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt
    exact Nat.mod_eq_of_lt hlt

theorem riscvDivSemi_eq (x y : BitVec 32) :
    riscvDivSemi x y = rvDiv x y := by
  unfold riscvDivSemi rvDiv
  by_cases hy : y == 0#32
  · simp [hy]
  · simp only [hy, Bool.false_eq_true, ↓reduceIte, Word.wdivi, Word.zQuot]
    have hy0 : Word.wsigned y ≠ 0 := by
      intro h
      apply hy
      have h0 : y.toInt = 0 := by simpa [Word.wsigned] using h
      exact beq_iff_eq.mpr (BitVec.eq_of_toInt_eq (by simpa using h0))
    rw [ite_eq_right_iff.mpr (fun h => absurd h hy0)]
    by_cases hovf : x == BitVec.intMin 32 && y == BitVec.allOnes 32
    · simp only [hovf, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hovf
      rcases hovf with ⟨rfl, rfl⟩
      decide
    · simp only [hovf, Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toInt_eq
      simp only [Word.wrepr, Word.wsigned, BitVec.toInt_ofInt, BitVec.toInt_sdiv]

theorem riscvRemSemi_eq (x y : BitVec 32) :
    riscvRemSemi x y = rvRem x y := by
  unfold riscvRemSemi rvRem Word.wmodi Word.zRem
  by_cases hy : y == 0#32
  · have hy' : y = 0#32 := eq_of_beq hy
    subst hy'
    simp [Word.wrepr]
  · have hy0 : Word.wsigned y ≠ 0 := by
      intro h
      apply hy
      have h0 : y.toInt = 0 := by simpa [Word.wsigned] using h
      exact beq_iff_eq.mpr (BitVec.eq_of_toInt_eq (by simpa using h0))
    simp only [hy, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_right_iff.mpr (fun h => absurd h hy0)]
    by_cases hovf : x == BitVec.intMin 32 && y == BitVec.allOnes 32
    · simp only [hovf, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hovf
      rcases hovf with ⟨rfl, rfl⟩
      decide
    · simp only [hovf, Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toInt_eq
      simp only [Word.wrepr, Word.wsigned, BitVec.toInt_ofInt, BitVec.toInt_srem]
      have hne : y.toInt ≠ 0 := by simpa [Word.wsigned] using hy0
      have hrem_lt : (x.toInt.tmod y.toInt).natAbs < y.toInt.natAbs := by
        rw [Int.natAbs_tmod]
        exact Nat.mod_lt _ (Int.natAbs_pos.mpr hne)
      have hy_min := y.le_toInt
      have hy_max := y.toInt_lt
      dsimp only [WSize.bits]
      exact Int.bmod_eq_of_le (by omega) (by omega)

/-- `REMU` agrees with Kraken when the divisor is non-zero. -/
theorem riscvRemuSemi_eq_of_ne_zero (x y : BitVec 32) (hy : y ≠ 0#32) :
    riscvRemuSemi x y = rvRemu x y := by
  unfold riscvRemuSemi rvRemu Word.wmod Word.zModulo
  have hyb : (y == 0#32) = false := beq_false_of_ne hy
  have hy0 : Word.wunsigned y ≠ 0 := by
    intro h
    apply hy
    have h0 : y.toNat = 0 := by simpa [Word.wunsigned] using h
    exact BitVec.eq_of_toNat_eq h0
  simp only [hyb, Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_right_iff.mpr (fun h => absurd h hy0)]
  apply BitVec.eq_of_toNat_eq
  have hfmod : Int.fmod (x.toNat : Int) (y.toNat : Int) = (x.toNat : Int) % (y.toNat : Int) :=
    Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg _)
  have hmod : (x.toNat : Int) % (y.toNat : Int) = ((x.toNat % y.toNat : Nat) : Int) :=
    (Int.natCast_emod x.toNat y.toNat).symm
  simp only [Word.wrepr, Word.wunsigned, BitVec.toNat_ofInt, BitVec.toNat_umod]
  rw [hfmod]
  change ((x.toNat : Int) % (y.toNat : Int) % ((2 ^ 32 : Nat) : Int)).toNat = x.toNat % y.toNat
  rw [hmod, ← Int.natCast_emod, Int.toNat_natCast]
  have hlt : x.toNat % y.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt
  exact Nat.mod_eq_of_lt hlt

/-- **Genuine Semantic Discrepancy #1 (`REMU` division by zero)**:
In upstream jasmin-lang (`riscv_instr_decl.v:617`), `riscv_remu_semi` is `wmod wn wm`,
which uses Coq's `Z.modulo`, where `a mod 0 = 0`.
In RISC-V ISA (Unprivileged Spec §7.2 Table 7.1) and Kraken (`rvRemu`), `REMU(x, 0) = x`.
Thus for every `x ≠ 0`, `riscvRemuSemi x 0 = 0 ≠ x = rvRemu x 0`. -/
theorem riscvRemuSemi_div_zero_discrepancy (x : BitVec 32) (hx : x ≠ 0#32) :
    riscvRemuSemi x 0#32 = 0#32 ∧ rvRemu x 0#32 = x ∧ riscvRemuSemi x 0#32 ≠ rvRemu x 0#32 := by
  have h1 : riscvRemuSemi x 0#32 = 0#32 := by
    simp [riscvRemuSemi, Word.wmod, Word.zModulo, Word.wrepr]
  have h2 : rvRemu x 0#32 = x := by
    simp [rvRemu]
  exact ⟨h1, h2, by rw [h1, h2]; exact hx.symm⟩

/-! ## Memory Read/Write Correspondence (`CoreMem` ↔ `Kraken.Mem`) -/

theorem isAlign_iff_isAligned_u8 (addr : BitVec 32) :
    isAlign addr .u8 = Kraken.RISCV.isAligned .W8 addr := by
  simp [isAlign, Kraken.RISCV.isAligned, Nat.mod_one]

theorem isAlign_iff_isAligned_u16 (addr : BitVec 32) :
    isAlign addr .u16 = Kraken.RISCV.isAligned .W16 addr := by
  simp only [isAlign, WSize.bytes, Kraken.RISCV.isAligned, BitVec.getLsbD, Nat.testBit_zero]
  by_cases h : addr.toNat % 2 = 0 <;> simp [h] <;> omega

theorem isAlign_iff_isAligned_u32 (addr : BitVec 32) :
    isAlign addr .u32 = Kraken.RISCV.isAligned .W32 addr := by
  apply Bool.eq_iff_iff.mpr
  simp only [isAlign, WSize.bytes, Kraken.RISCV.isAligned, decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb'_toNat, h]
  · intro h
    have := congrArg BitVec.toNat h
    simpa [BitVec.extractLsb'_toNat] using this

theorem leDecode_eq_ofInt_ofBytes (ws : WSize) (bs : List UInt8) :
    Word.leDecode ws (bs.map UInt8.toBitVec) = BitVec.ofInt ws.bits (Int.ofBytes bs) := by
  unfold Word.leDecode Word.makeVec Word.wcatR Word.wrepr
  congr 1
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.foldr_cons, Int.ofBytes_cons]
    rw [ih]
    rfl

private theorem toInt_eq_toNat_or_sub {n : Nat} (w : BitVec n) :
    w.toInt = (w.toNat : Int) ∨ w.toInt = (w.toNat : Int) - (2 : Int) ^ n := by
  rw [BitVec.toInt_eq_msb_cond]
  split
  · right; rfl
  · left; rfl

private theorem byte_extract_toInt {ws : WSize} (w : BitVec ws.bits) (k : Nat)
    (hk : (k + 1) * 8 ≤ ws.bits) :
    (w.toNat : Int) / (2 : Int) ^ (k * 8) % 256 =
    (w.toInt / (2 : Int) ^ (k * 8)) % 256 := by
  rcases toInt_eq_toNat_or_sub w with h | h
  · rw [h]
  · rw [h]
    have hp : (2 : Int) ^ (k * 8) > 0 := Int.pow_pos (by decide)
    have hdvd : (2 : Int) ^ ws.bits =
        (2 : Int) ^ (k * 8) * (256 * (2 : Int) ^ (ws.bits - (k + 1) * 8)) := by
      have h256 : (256 : Int) = (2 : Int) ^ 8 := by decide
      rw [h256, ← Int.pow_add, ← Int.pow_add]
      congr 1; omega
    have hsub : ((w.toNat : Int) - (2 : Int) ^ ws.bits) / (2 : Int) ^ (k * 8) =
        (w.toNat : Int) / (2 : Int) ^ (k * 8) - 256 * (2 : Int) ^ (ws.bits - (k + 1) * 8) := by
      rw [hdvd, Int.sub_eq_add_neg, ← Int.mul_neg, Int.add_mul_ediv_left _ _ (by omega)]
      omega
    rw [hsub, Int.sub_eq_add_neg, ← Int.mul_neg, Int.add_mul_emod_self_left]

private theorem subword_u8_eq_toBytes_byte {ws : WSize} (w : BitVec ws.bits) (k : Nat)
    (hk : (k + 1) * 8 ≤ ws.bits) :
    UInt8.ofBitVec (Word.subword (k * 8) .u8 w) =
    (((w.toInt / (2 : Int) ^ (k * 8)).take 8).toNat.toUInt8) := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp only [Word.subword, Word.wrepr, Word.wunsigned, WSize.bits, BitVec.toNat_ofInt, Int.take]
  have h256 : ((2 ^ 8 : Nat) : Int) = 256 := by decide
  have h256' : (2 : Int) ^ 8 = 256 := by decide
  rw [h256, h256', byte_extract_toInt w k hk]
  have hnn : 0 ≤ (w.toInt / (2 : Int) ^ (k * 8)) % 256 := Int.emod_nonneg _ (by decide)
  have hlt : (w.toInt / (2 : Int) ^ (k * 8)) % 256 < 256 := Int.emod_lt_of_pos _ (by decide)
  change ((w.toInt / (2 : Int) ^ (k * 8)) % 256).toNat =
    ((w.toInt / (2 : Int) ^ (k * 8)) % 256).toNat % 256
  omega

theorem leEncode_u8_eq_toBytes (w : BitVec 8) :
    (Word.leEncode (ws := .u8) w).map UInt8.ofBitVec = Int.toBytes 1 w.toInt := by
  simp only [Word.leEncode, Word.splitVec, WSize.bits, List.range, List.range.loop,
    List.map_cons, List.map_nil, Int.toBytes, List.cons.injEq, and_true]
  simpa using subword_u8_eq_toBytes_byte (ws := .u8) w 0 (by decide)

theorem leEncode_u16_eq_toBytes (w : BitVec 16) :
    (Word.leEncode (ws := .u16) w).map UInt8.ofBitVec = Int.toBytes 2 w.toInt := by
  simp only [Word.leEncode, Word.splitVec, WSize.bits, List.range, List.range.loop,
    List.map_cons, List.map_nil, Int.toBytes, List.cons.injEq, and_true]
  refine ⟨?_, ?_⟩
  · simpa using subword_u8_eq_toBytes_byte (ws := .u16) w 0 (by decide)
  · simpa using subword_u8_eq_toBytes_byte (ws := .u16) w 1 (by decide)

theorem leEncode_u32_eq_toBytes (w : BitVec 32) :
    (Word.leEncode (ws := .u32) w).map UInt8.ofBitVec = Int.toBytes 4 w.toInt := by
  simp only [Word.leEncode, Word.splitVec, WSize.bits, List.range, List.range.loop,
    List.map_cons, List.map_nil, Int.toBytes, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using subword_u8_eq_toBytes_byte (ws := .u32) w 0 (by decide)
  · simpa using subword_u8_eq_toBytes_byte (ws := .u32) w 1 (by decide)
  · have h2 := subword_u8_eq_toBytes_byte (ws := .u32) w 2 (by decide)
    rw [show (2 : Int) ^ (2 * 8) = 256 * 256 by decide,
      ← Int.ediv_ediv_of_nonneg (by decide)] at h2
    simpa using h2
  · have h3 := subword_u8_eq_toBytes_byte (ws := .u32) w 3 (by decide)
    rw [show (2 : Int) ^ (3 * 8) = (256 * 256) * 256 by decide,
      ← Int.ediv_ediv_of_nonneg (by decide),
      ← Int.ediv_ediv_of_nonneg (by decide)] at h3
    simpa using h3

/-- Helper connecting `CoreMem.read` on `Mem 32` to `Mem.loadInt`. -/
private theorem mapM_get_eq_loadBytes (m : Mem 32) (ptr : BitVec 32) (n : Nat) :
    (CoreMem.listRangeInt n).mapM (fun k => CoreMem.get m (ptrAdd ptr k)) =
    match Mem.loadBytes m ptr n with
    | some bs => .ok (bs.map UInt8.toBitVec)
    | none => .error .errAddrInvalid := by
  unfold CoreMem.listRangeInt Mem.loadBytes
  have hgen : ∀ (ks : List Nat),
      (ks.map (fun k : Nat => (k : Int))).mapM (fun k => CoreMem.get m (ptrAdd ptr k)) =
      match (ks.map (fun i => m.get? (ptr + BitVec.ofNat 32 i))).mapM id with
      | some bs => .ok (bs.map UInt8.toBitVec)
      | none => .error .errAddrInvalid := by
    intro ks
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      simp only [List.map_cons, List.mapM_cons, id_eq]
      have haddr : ptrAdd ptr (k : Int) = ptr + BitVec.ofNat 32 k := by
        simp [ptrAdd]
      rw [haddr]
      change (match m[ptr + BitVec.ofNat 32 k]? with
        | some b => .ok b.toBitVec
        | none => .error .errAddrInvalid) >>= (fun b =>
          (ks.map (fun k : Nat => (k : Int))).mapM (fun k => CoreMem.get m (ptrAdd ptr k)) >>=
          fun bs => .ok (b :: bs)) = _
      rw [Std.ExtHashMap.get?_eq_getElem?]
      cases hget : m[ptr + BitVec.ofNat 32 k]? with
      | none => rfl
      | some b =>
        change ((ks.map (fun k : Nat => (k : Int))).mapM (fun k => CoreMem.get m (ptrAdd ptr k)) >>=
          fun bs => .ok (b.toBitVec :: bs)) =
          match (ks.map (fun i => m.get? (ptr + BitVec.ofNat 32 i))).mapM id >>=
            fun bs => some (b :: bs) with
          | some bs => .ok (bs.map UInt8.toBitVec)
          | none => .error .errAddrInvalid
        rw [ih]
        cases hrest : (ks.map (fun i => m.get? (ptr + BitVec.ofNat 32 i))).mapM id with
        | none => rfl
        | some bs => rfl
  exact hgen (List.range n)

/-- `CoreMem.read` (unaligned) on `Mem 32` matches `Mem.loadInt` exactly. -/
theorem coreMem_read_unaligned_eq_loadInt (m : Mem 32) (ptr : BitVec 32) (sz : WSize) :
    CoreMem.read m .unaligned ptr sz =
    match Mem.loadInt m ptr sz.bytes with
    | some i => .ok (BitVec.ofInt sz.bits i)
    | none => .error .errAddrInvalid := by
  unfold CoreMem.read Mem.loadInt
  simp only [isAlignedIf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [mapM_get_eq_loadBytes]
  cases Mem.loadBytes m ptr sz.bytes with
  | none => rfl
  | some bs =>
    change Except.ok (Word.leDecode sz (bs.map UInt8.toBitVec)) =
      Except.ok (BitVec.ofInt sz.bits (Int.ofBytes bs))
    rw [leDecode_eq_ofInt_ofBytes]

private theorem ptrAdd_natCast (ptr : BitVec 32) (k : Nat) :
    ptrAdd ptr (k : Int) = ptr + BitVec.ofNat 32 k := by
  simp [ptrAdd]

private theorem eq_add_of_sub_eq {a b c : BitVec 32} (h : a - b = c) : a = b + c := by
  have h1 := congrArg (· + b) h
  rw [BitVec.sub_add_cancel, BitVec.add_comm] at h1
  exact h1

private theorem foldlM_set_eq_union (m : Mem 32) (ptr : BitVec 32)
    (bs : List (BitVec 8)) (hlen : bs.length = 1 ∨ bs.length = 2 ∨ bs.length = 4) :
    (CoreMem.listRangeInt bs.length).foldlM
      (fun acc k => CoreMem.set acc (ptrAdd ptr k) (bs.getD k.toNat 0#8)) m =
    match Mem.loadBytes m ptr bs.length with
    | some _ => .ok (Mem.storeBytes m ptr (bs.map UInt8.ofBitVec))
    | none => .error .errAddrInvalid := by
  have hne : ∀ i j : Nat, i < 4 → j < 4 → i ≠ j →
      ptr + BitVec.ofNat 32 i ≠ ptr + BitVec.ofNat 32 j := by
    intro i j hi hj hij h
    have hsub := congrArg (fun x => (x - ptr).toNat) h
    simp [BitVec.add_comm ptr, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 32)] at hsub
    omega
  cases bs with
  | nil => exfalso; simp at hlen
  | cons b0 bs1 =>
    cases bs1 with
    | nil =>
      simp only [List.length_cons, List.length_nil, Nat.zero_add, CoreMem.listRangeInt,
        List.range, List.range.loop, List.map_cons, List.map_nil, List.foldlM_cons,
        List.foldlM_nil, Mem.loadBytes, List.mapM_cons, List.mapM_nil, id_eq,
        Std.ExtHashMap.get?_eq_getElem?, ptrAdd_natCast, bind_pure, List.getD]
      change (match m[ptr + BitVec.ofNat 32 0]? with
        | some _ => Except.ok (m.insert (ptr + BitVec.ofNat 32 0) (UInt8.ofBitVec b0))
        | none => Except.error JasminError.errAddrInvalid) = _
      cases hget0 : m[ptr + BitVec.ofNat 32 0]? with
      | none => rfl
      | some _ =>
        simp only [Mem.storeBytes]
        congr 1
        apply Std.ExtHashMap.ext_getElem?
        intro k
        rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
          get?_At _ _ _ (by simp), Std.ExtHashMap.getElem?_insert]
        by_cases hk : ptr = k
        · subst hk; simp
        · have hne0 : (k - ptr).toNat ≠ 0 := by
            intro h0
            apply hk
            have := eq_add_of_sub_eq (c := 0#32) (BitVec.eq_of_toNat_eq (by simpa using h0))
            simpa using this.symm
          have hnone : ([UInt8.ofBitVec b0])[(k - ptr).toNat]? = none :=
            List.getElem?_eq_none (show ([UInt8.ofBitVec b0]).length ≤ (k - ptr).toNat by
              simp only [List.length_cons, List.length_nil]; omega)
          rw [hnone]
          simp [hk]
    | cons b1 bs2 =>
      cases bs2 with
      | nil =>
        simp only [List.length_cons, List.length_nil, CoreMem.listRangeInt,
          List.range, List.range.loop, List.map_cons, List.map_nil, List.foldlM_cons,
          List.foldlM_nil, Mem.loadBytes, List.mapM_cons, List.mapM_nil, id_eq,
          Std.ExtHashMap.get?_eq_getElem?, ptrAdd_natCast, bind_pure]
        change ((match m[ptr + BitVec.ofNat 32 0]? with
          | some _ => Except.ok (m.insert (ptr + BitVec.ofNat 32 0) (UInt8.ofBitVec b0))
          | none => Except.error JasminError.errAddrInvalid) >>= fun m1 =>
          match m1[ptr + BitVec.ofNat 32 1]? with
          | some _ => Except.ok (m1.insert (ptr + BitVec.ofNat 32 1) (UInt8.ofBitVec b1))
          | none => Except.error JasminError.errAddrInvalid) = _
        cases hget0 : m[ptr + BitVec.ofNat 32 0]? with
        | none => rfl
        | some _ =>
          have hne01 := hne 0 1 (by decide) (by decide) (by decide)
          let m1 := m.insert (ptr + BitVec.ofNat 32 0) (UInt8.ofBitVec b0)
          change (match m1[ptr + BitVec.ofNat 32 1]? with
            | some _ => Except.ok (m1.insert (ptr + BitVec.ofNat 32 1) (UInt8.ofBitVec b1))
            | none => Except.error JasminError.errAddrInvalid) = _
          simp only [m1, Std.ExtHashMap.getElem?_insert, beq_iff_eq, hne01, ↓reduceIte]
          cases hget1 : m[ptr + BitVec.ofNat 32 1]? with
          | none => rfl
          | some _ =>
            simp only [Mem.storeBytes]
            congr 1
            apply Std.ExtHashMap.ext_getElem?
            intro k
            rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
              get?_At _ _ _ (by simp), Std.ExtHashMap.getElem?_insert,
              Std.ExtHashMap.getElem?_insert]
            by_cases hk1 : ptr + BitVec.ofNat 32 1 = k
            · subst hk1
              simp [BitVec.add_comm ptr, BitVec.add_sub_cancel]
            · by_cases hk0 : ptr = k
              · subst hk0
                simp
              · have hge : 2 ≤ (k - ptr).toNat := by
                  apply Classical.byContradiction
                  intro hlt
                  have hlt' : (k - ptr).toNat = 0 ∨ (k - ptr).toNat = 1 := by omega
                  rcases hlt' with h0 | h1
                  · apply hk0
                    have := eq_add_of_sub_eq (c := 0#32) (BitVec.eq_of_toNat_eq (by simpa using h0))
                    simpa using this.symm
                  · apply hk1
                    exact (eq_add_of_sub_eq (BitVec.eq_of_toNat_eq (by simpa using h1))).symm
                have hnone : ([UInt8.ofBitVec b0, UInt8.ofBitVec b1])[(k - ptr).toNat]? = none :=
                  List.getElem?_eq_none (show ([UInt8.ofBitVec b0, UInt8.ofBitVec b1]).length ≤
                    (k - ptr).toNat by simp only [List.length_cons, List.length_nil]; omega)
                rw [hnone]
                simp [hk1, hk0]
      | cons b2 bs3 =>
        cases bs3 with
        | nil => exfalso; simp at hlen
        | cons b3 bs4 =>
          cases bs4 with
          | nil =>
            simp only [List.length_cons, List.length_nil, CoreMem.listRangeInt,
              List.range, List.range.loop, List.map_cons, List.map_nil, List.foldlM_cons,
              List.foldlM_nil, Mem.loadBytes, List.mapM_cons, List.mapM_nil, id_eq,
              Std.ExtHashMap.get?_eq_getElem?, ptrAdd_natCast, bind_pure]
            change ((match m[ptr + BitVec.ofNat 32 0]? with
              | some _ => Except.ok (m.insert (ptr + BitVec.ofNat 32 0) (UInt8.ofBitVec b0))
              | none => Except.error JasminError.errAddrInvalid) >>= fun m1 =>
              (match m1[ptr + BitVec.ofNat 32 1]? with
              | some _ => Except.ok (m1.insert (ptr + BitVec.ofNat 32 1) (UInt8.ofBitVec b1))
              | none => Except.error JasminError.errAddrInvalid) >>= fun m2 =>
              (match m2[ptr + BitVec.ofNat 32 2]? with
              | some _ => Except.ok (m2.insert (ptr + BitVec.ofNat 32 2) (UInt8.ofBitVec b2))
              | none => Except.error JasminError.errAddrInvalid) >>= fun m3 =>
              match m3[ptr + BitVec.ofNat 32 3]? with
              | some _ => Except.ok (m3.insert (ptr + BitVec.ofNat 32 3) (UInt8.ofBitVec b3))
              | none => Except.error JasminError.errAddrInvalid) = _
            cases hget0 : m[ptr + BitVec.ofNat 32 0]? with
            | none => rfl
            | some _ =>
              let m1 := m.insert (ptr + BitVec.ofNat 32 0) (UInt8.ofBitVec b0)
              have hm1 : m1[ptr + BitVec.ofNat 32 1]? = m[ptr + BitVec.ofNat 32 1]? := by
                simp [m1, Std.ExtHashMap.getElem?_insert]
              change ((match m1[ptr + BitVec.ofNat 32 1]? with
                | some _ => Except.ok (m1.insert (ptr + BitVec.ofNat 32 1) (UInt8.ofBitVec b1))
                | none => Except.error JasminError.errAddrInvalid) >>= fun m2 =>
                (match m2[ptr + BitVec.ofNat 32 2]? with
                | some _ => Except.ok (m2.insert (ptr + BitVec.ofNat 32 2) (UInt8.ofBitVec b2))
                | none => Except.error JasminError.errAddrInvalid) >>= fun m3 =>
                match m3[ptr + BitVec.ofNat 32 3]? with
                | some _ => Except.ok (m3.insert (ptr + BitVec.ofNat 32 3) (UInt8.ofBitVec b3))
                | none => Except.error JasminError.errAddrInvalid) = _
              rw [hm1]
              cases hget1 : m[ptr + BitVec.ofNat 32 1]? with
              | none => rfl
              | some _ =>
                let m2 := m1.insert (ptr + BitVec.ofNat 32 1) (UInt8.ofBitVec b1)
                have hm2 : m2[ptr + BitVec.ofNat 32 2]? = m[ptr + BitVec.ofNat 32 2]? := by
                  simp [m2, m1, Std.ExtHashMap.getElem?_insert,
                    hne 1 2 (by decide) (by decide) (by decide)]
                change ((match m2[ptr + BitVec.ofNat 32 2]? with
                  | some _ => Except.ok (m2.insert (ptr + BitVec.ofNat 32 2) (UInt8.ofBitVec b2))
                  | none => Except.error JasminError.errAddrInvalid) >>= fun m3 =>
                  match m3[ptr + BitVec.ofNat 32 3]? with
                  | some _ => Except.ok (m3.insert (ptr + BitVec.ofNat 32 3) (UInt8.ofBitVec b3))
                  | none => Except.error JasminError.errAddrInvalid) = _
                rw [hm2]
                cases hget2 : m[ptr + BitVec.ofNat 32 2]? with
                | none => rfl
                | some _ =>
                  let m3 := m2.insert (ptr + BitVec.ofNat 32 2) (UInt8.ofBitVec b2)
                  have hm3 : m3[ptr + BitVec.ofNat 32 3]? = m[ptr + BitVec.ofNat 32 3]? := by
                    simp [m3, m2, m1, Std.ExtHashMap.getElem?_insert,
                      hne 2 3 (by decide) (by decide) (by decide),
                      hne 1 3 (by decide) (by decide) (by decide)]
                  change (match m3[ptr + BitVec.ofNat 32 3]? with
                    | some _ => Except.ok (m3.insert (ptr + BitVec.ofNat 32 3) (UInt8.ofBitVec b3))
                    | none => Except.error JasminError.errAddrInvalid) = _
                  rw [hm3]
                  cases hget3 : m[ptr + BitVec.ofNat 32 3]? with
                  | none => rfl
                  | some _ =>
                    simp only [Mem.storeBytes]
                    congr 1
                    apply Std.ExtHashMap.ext_getElem?
                    intro k
                    rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
                      get?_At _ _ _ (by simp)]
                    simp only [m3, m2, m1, Std.ExtHashMap.getElem?_insert]
                    by_cases hk3 : ptr + BitVec.ofNat 32 3 = k
                    · subst hk3
                      simp [BitVec.add_comm ptr, BitVec.add_sub_cancel]
                    · by_cases hk2 : ptr + BitVec.ofNat 32 2 = k
                      · subst hk2
                        simp [BitVec.add_comm ptr, BitVec.add_sub_cancel]
                      · by_cases hk1 : ptr + BitVec.ofNat 32 1 = k
                        · subst hk1
                          simp [BitVec.add_comm ptr, BitVec.add_sub_cancel]
                        · by_cases hk0 : ptr = k
                          · subst hk0
                            simp
                          · have hge : 4 ≤ (k - ptr).toNat := by
                              apply Classical.byContradiction
                              intro hlt
                              have hlt' : (k - ptr).toNat = 0 ∨ (k - ptr).toNat = 1 ∨
                                  (k - ptr).toNat = 2 ∨ (k - ptr).toNat = 3 := by omega
                              rcases hlt' with h0 | h1 | h2 | h3
                              · apply hk0
                                have := eq_add_of_sub_eq (c := 0#32)
                                  (BitVec.eq_of_toNat_eq (by simpa using h0))
                                simpa using this.symm
                              · apply hk1
                                exact (eq_add_of_sub_eq
                                  (BitVec.eq_of_toNat_eq (by simpa using h1))).symm
                              · apply hk2
                                exact (eq_add_of_sub_eq
                                  (BitVec.eq_of_toNat_eq (by simpa using h2))).symm
                              · apply hk3
                                exact (eq_add_of_sub_eq
                                  (BitVec.eq_of_toNat_eq (by simpa using h3))).symm
                            have hnone : ([UInt8.ofBitVec b0, UInt8.ofBitVec b1,
                                UInt8.ofBitVec b2, UInt8.ofBitVec b3])[(k - ptr).toNat]? = none :=
                              List.getElem?_eq_none (show ([UInt8.ofBitVec b0, UInt8.ofBitVec b1,
                                UInt8.ofBitVec b2, UInt8.ofBitVec b3]).length ≤ (k - ptr).toNat by
                                simp only [List.length_cons, List.length_nil]; omega)
                            rw [hnone]
                            simp [hk3, hk2, hk1, hk0]
          | cons _ _ => exfalso; simp at hlen

theorem coreMem_write_unaligned_u8 (m : Mem 32) (ptr : BitVec 32) (w : BitVec 8) :
    CoreMem.write m .unaligned ptr .u8 w =
    match Mem.loadInt m ptr 1 with
    | some _ => .ok (Mem.storeInt m ptr 1 w.toInt)
    | none => .error .errAddrInvalid := by
  unfold CoreMem.write Mem.loadInt Mem.storeInt
  simp only [isAlignedIf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, WSize.bytes]
  have hlen : (Word.leEncode (ws := .u8) w).length = 1 := rfl
  have h := foldlM_set_eq_union m ptr (Word.leEncode (ws := .u8) w) (Or.inl hlen)
  rw [hlen] at h
  rw [h, leEncode_u8_eq_toBytes]
  cases Mem.loadBytes m ptr 1 <;> rfl

theorem coreMem_write_unaligned_u16 (m : Mem 32) (ptr : BitVec 32) (w : BitVec 16) :
    CoreMem.write m .unaligned ptr .u16 w =
    match Mem.loadInt m ptr 2 with
    | some _ => .ok (Mem.storeInt m ptr 2 w.toInt)
    | none => .error .errAddrInvalid := by
  unfold CoreMem.write Mem.loadInt Mem.storeInt
  simp only [isAlignedIf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, WSize.bytes]
  have hlen : (Word.leEncode (ws := .u16) w).length = 2 := rfl
  have h := foldlM_set_eq_union m ptr (Word.leEncode (ws := .u16) w) (Or.inr (Or.inl hlen))
  rw [hlen] at h
  rw [h, leEncode_u16_eq_toBytes]
  cases Mem.loadBytes m ptr 2 <;> rfl

theorem coreMem_write_unaligned_u32 (m : Mem 32) (ptr : BitVec 32) (w : BitVec 32) :
    CoreMem.write m .unaligned ptr .u32 w =
    match Mem.loadInt m ptr 4 with
    | some _ => .ok (Mem.storeInt m ptr 4 w.toInt)
    | none => .error .errAddrInvalid := by
  unfold CoreMem.write Mem.loadInt Mem.storeInt
  simp only [isAlignedIf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, WSize.bytes]
  have hlen : (Word.leEncode (ws := .u32) w).length = 4 := rfl
  have h := foldlM_set_eq_union m ptr (Word.leEncode (ws := .u32) w) (Or.inr (Or.inr hlen))
  rw [hlen] at h
  rw [h, leEncode_u32_eq_toBytes]
  cases Mem.loadBytes m ptr 4 <;> rfl

end JasminRISCV.Equiv
