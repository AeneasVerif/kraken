/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.EdwardsMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SwarDivstepMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SgUpdateDeMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SafeGcdConvergence

/-!
# SafeGCD Pure-BitVec Evaluators & Arithmetic Proofs (`Ed25519_3Bio.SafeGcdMath`)

Pure `BitVec 32` reference models and exact arithmetic proofs (`<= std3`, zero Kraken) for the
3-core SafeGCD subroutines:
1. `sgLimb0` (C1 `sg_limb0_reg`: register-resident 30-bit shifted low-limb predictor).
2. `divstepsN_bv32` (C2 `divsteps_n` for `nBlocks ∈ {2, 3}`, i.e. 20 or 30 divsteps) bridging
   directly to `SwarDivstepMath.mDivstep2N` and `Concurrency.divstep2Iter`.
3. `limbsSigned` & `sgUpdateFg` (C1 `sg_update_fg` / `sg_update_fg8` for arbitrary `n ≥ 1`),
   plus `limbsSigned_take_of_bounds` justifying progressive limb-count shrinking.
4. `sgUpdateDeBv` (C0 single-pass `b30`-centered `sg_update_de`), bridging directly to
   `SgUpdateDeMath.sgUpdateDe` and `sgDeBound`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Crypto.Ed25519 (p25519)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio (bv32_add_carry_eq)

@[expose] public section

/-! ## 1. Signed-Unsigned / Signed Multiply-High & C1 `sg_limb0_reg` (`sgLimb0`) -/

theorem bv32Mulhsu_exact (a b : BitVec 32) :
    ((a * b).toNat : Int) + 2 ^ 32 * (bv32Mulhsu a b).toInt = a.toInt * (b.toNat : Int) := by
  have ha := a.le_toInt
  have ha' := a.toInt_lt
  have hb := b.isLt
  have hmul : ((a.signExtend 64 * b.zeroExtend 64) : BitVec 64).toInt =
      a.toInt * (b.toNat : Int) := by
    rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64)]
    have hz : (b.zeroExtend 64).toInt = (b.toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64)]
      split <;> omega
    rw [hz]
    have h1 : -(2 ^ 63 : Int) ≤ a.toInt * (b.toNat : Int) := by
      have h1a := Int.mul_le_mul_of_nonneg_right (by omega : -(2 ^ 31 : Int) ≤ a.toInt)
        (by omega : (0 : Int) ≤ (b.toNat : Int))
      have h1b := Int.mul_le_mul_of_nonneg_left (by omega : (b.toNat : Int) ≤ 2 ^ 32 - 1)
        (by decide : (0 : Int) ≤ (2 ^ 31 : Int))
      rw [Int.neg_mul] at h1a
      exact Int.le_trans (by omega : -(2 ^ 63 : Int) ≤ -((2 ^ 31 : Int) * (b.toNat : Int))) h1a
    have h2 : a.toInt * (b.toNat : Int) < (2 ^ 63 : Int) := by
      have h2a := Int.mul_le_mul_of_nonneg_right (by omega : a.toInt ≤ 2 ^ 31 - 1)
        (by omega : (0 : Int) ≤ (b.toNat : Int))
      have h2b := Int.mul_le_mul_of_nonneg_left (by omega : (b.toNat : Int) ≤ 2 ^ 32 - 1)
        (by decide : (0 : Int) ≤ (2 ^ 31 - 1 : Int))
      exact Int.lt_of_le_of_lt (Int.le_trans h2a h2b) (by decide)
    exact Int.bmod_eq_of_le h1 h2
  have hsplit : ∀ p : BitVec 64,
      ((p.toNat % 2 ^ 32 : Nat) : Int) + 2 ^ 32 * (p.extractLsb' 32 32).toInt = p.toInt := by
    intro p
    have hp := p.isLt
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.extractLsb', BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : p.toNat / 2 ^ 32 < 2 ^ 32)]
    split <;> split <;> omega
  have hlo : (a * b).toNat = (a.signExtend 64 * b.zeroExtend 64).toNat % 2 ^ 32 := by
    have hse : (a.signExtend 64).toNat % 2 ^ 32 = a.toNat := by
      have h1 : (a.signExtend 64).setWidth 32 = a := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
        simp [hi, show i < 64 by omega]
      have h2 := congrArg BitVec.toNat h1
      simpa [BitVec.toNat_setWidth] using h2
    simp only [BitVec.toNat_mul, BitVec.zeroExtend, BitVec.toNat_setWidth]
    rw [Nat.mod_mod_of_dvd _ ⟨2 ^ 32, by decide⟩,
      Nat.mul_mod (a.signExtend 64).toNat _ (2 ^ 32), hse,
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64), Nat.mod_eq_of_lt hb,
      Nat.mul_mod a.toNat b.toNat (2 ^ 32), Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt hb]
  unfold bv32Mulhsu
  rw [hlo, hsplit, hmul]

theorem bv32Mulh_exact (a b : BitVec 32) :
    ((a * b).toNat : Int) + 2 ^ 32 * (bv32Mulh a b).toInt = a.toInt * b.toInt := by
  have ha := a.le_toInt
  have ha' := a.toInt_lt
  have hb := b.le_toInt
  have hb' := b.toInt_lt
  have hmul : ((a.signExtend 64 * b.signExtend 64) : BitVec 64).toInt = a.toInt * b.toInt := by
    rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64),
      BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64)]
    have h1 : -(2 ^ 63 : Int) ≤ a.toInt * b.toInt := by
      have haa : a.toInt.natAbs ≤ 2 ^ 31 := by omega
      have hba : b.toInt.natAbs ≤ 2 ^ 31 := by omega
      have hm := Nat.mul_le_mul haa hba
      have habs : (a.toInt * b.toInt).natAbs = a.toInt.natAbs * b.toInt.natAbs := Int.natAbs_mul _ _
      omega
    have h2 : a.toInt * b.toInt < (2 ^ 63 : Int) := by
      by_cases hneg : a.toInt = -(2 ^ 31 : Int) ∧ b.toInt = -(2 ^ 31 : Int)
      · rw [hneg.1, hneg.2]
        decide
      · have haa : a.toInt.natAbs ≤ 2 ^ 31 := by omega
        have hba : b.toInt.natAbs ≤ 2 ^ 31 := by omega
        have hm := Nat.mul_le_mul haa hba
        have habs : (a.toInt * b.toInt).natAbs = a.toInt.natAbs * b.toInt.natAbs :=
          Int.natAbs_mul _ _
        omega
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hsplit : ∀ p : BitVec 64,
      ((p.toNat % 2 ^ 32 : Nat) : Int) + 2 ^ 32 * (p.extractLsb' 32 32).toInt = p.toInt := by
    intro p
    have hp := p.isLt
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.extractLsb', BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : p.toNat / 2 ^ 32 < 2 ^ 32)]
    split <;> split <;> omega
  have hse : ∀ x : BitVec 32, (x.signExtend 64).toNat % 2 ^ 32 = x.toNat := by
    intro x
    have h1 : (x.signExtend 64).setWidth 32 = x := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
      simp [hi, show i < 64 by omega]
    have h2 := congrArg BitVec.toNat h1
    simpa [BitVec.toNat_setWidth] using h2
  have hlo : (a * b).toNat = (a.signExtend 64 * b.signExtend 64).toNat % 2 ^ 32 := by
    simp only [BitVec.toNat_mul]
    rw [Nat.mod_mod_of_dvd _ ⟨2 ^ 32, by decide⟩, Nat.mul_mod (a.signExtend 64).toNat, hse a, hse b,
      Nat.mul_mod a.toNat b.toNat, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]
  unfold bv32Mulh
  rw [hlo, hsplit, hmul]

/-- Exact BitVec model of C1's `sg_limb0_reg`. -/
def sgLimb0 (u v f0 f1 g0 g1 : BitVec 32) : BitVec 32 :=
  let a5a := u * f0
  let gpa := bv32Mulhsu u f0
  let a3a := v * g0
  let tpa := bv32Mulhsu v g0
  let a5b := a5a + a3a
  let gpb := gpa + tpa
  let c : BitVec 32 := if a5b.ult a3a then 1#32 else 0#32
  let lo := a5b.ushiftRight 30
  let gpc := gpb + c
  let hi := u * f1 + v * g1 + gpc
  (hi <<< 2) ||| lo

private theorem sgLimb0_hS {u v f0 f1 g0 g1 p1 p2 h1 h2 lo c : Int}
    (hm1 : p1 + 2 ^ 32 * h1 = u * f0) (hm2 : p2 + 2 ^ 32 * h2 = v * g0)
    (hc : p1 + p2 = lo + 2 ^ 32 * c) :
    u * (f0 + 2 ^ 32 * f1) + v * (g0 + 2 ^ 32 * g1) =
      lo + 2 ^ 32 * (u * f1 + v * g1 + h1 + h2 + c) := by grind

private theorem sgLimb0_div62 {lo H : Int} (hlo0 : 0 ≤ lo) (hloLt : lo < 2 ^ 32)
    (hmod : lo % (2 ^ 30 : Int) = 0) :
    (lo + 2 ^ 32 * H) % (2 ^ 62 : Int) =
      (2 ^ 30 : Int) * (lo / (2 ^ 30 : Int) + 4 * (H % (2 ^ 30 : Int))) := by
  have hlo : lo = 2 ^ 30 * (lo / 2 ^ 30) := by
    have := Int.mul_ediv_add_emod lo (2 ^ 30)
    omega
  have hH : H = 2 ^ 30 * (H / 2 ^ 30) + H % 2 ^ 30 := (Int.mul_ediv_add_emod H (2 ^ 30)).symm
  have hrew : lo + 2 ^ 32 * H =
      2 ^ 30 * (lo / 2 ^ 30 + 4 * (H % 2 ^ 30)) + 2 ^ 62 * (H / 2 ^ 30) := by
    conv =>
      lhs
      rw [hlo, hH]
    rw [Int.mul_add, ← Int.mul_assoc, show (2 ^ 32 : Int) * 2 ^ 30 = 2 ^ 62 by decide,
      show (2 ^ 32 : Int) = 2 ^ 30 * 4 by decide, Int.mul_assoc (2 ^ 30 : Int) 4,
      Int.add_comm (2 ^ 62 * _), ← Int.add_assoc, ← Int.mul_add]
  rw [hrew, Int.add_mul_emod_self_left]
  have h1 : 0 ≤ H % (2 ^ 30 : Int) := Int.emod_nonneg H (by decide)
  have h2 : H % (2 ^ 30 : Int) < 2 ^ 30 := Int.emod_lt_of_pos H (by decide)
  have h3 : 0 ≤ lo / (2 ^ 30 : Int) := Int.ediv_nonneg hlo0 (by decide)
  have h4 : lo / (2 ^ 30 : Int) < 4 := by
    have : 2 ^ 30 * (lo / 2 ^ 30) < 2 ^ 30 * 4 := by
      rw [← hlo]
      exact hloLt
    exact Int.lt_of_mul_lt_mul_left this (by decide)
  have hb1 : 0 ≤ (2 ^ 30 : Int) * (lo / 2 ^ 30 + 4 * (H % 2 ^ 30)) :=
    Int.mul_nonneg (by decide) (by omega)
  have hb2 : (2 ^ 30 : Int) * (lo / 2 ^ 30 + 4 * (H % 2 ^ 30)) < 2 ^ 62 := by
    have : lo / (2 ^ 30 : Int) + 4 * (H % (2 ^ 30 : Int)) < 2 ^ 32 := by omega
    calc (2 ^ 30 : Int) * (lo / 2 ^ 30 + 4 * (H % 2 ^ 30))
        < 2 ^ 30 * 2 ^ 32 := Int.mul_lt_mul_of_pos_left this (by decide)
      _ = 2 ^ 62 := by decide
  exact Int.emod_eq_of_lt hb1 hb2

private theorem sgLimb0_mul_emod (q : Int) :
    ((2 ^ 30 : Int) * q) % (2 ^ 62 : Int) = (2 ^ 30 : Int) * (q % (2 ^ 32 : Int)) := by
  have hq : q = 2 ^ 32 * (q / 2 ^ 32) + q % 2 ^ 32 := (Int.mul_ediv_add_emod q (2 ^ 32)).symm
  have hrew : (2 ^ 30 : Int) * q = 2 ^ 30 * (q % 2 ^ 32) + 2 ^ 62 * (q / 2 ^ 32) := by
    conv =>
      lhs
      rw [hq]
    rw [Int.mul_add, ← Int.mul_assoc, show (2 ^ 30 : Int) * 2 ^ 32 = 2 ^ 62 by decide, Int.add_comm]
  rw [hrew, Int.add_mul_emod_self_left]
  have h1 : 0 ≤ q % (2 ^ 32 : Int) := Int.emod_nonneg q (by decide)
  have h2 : q % (2 ^ 32 : Int) < 2 ^ 32 := Int.emod_lt_of_pos q (by decide)
  have hb1 : 0 ≤ (2 ^ 30 : Int) * (q % 2 ^ 32) := Int.mul_nonneg (by decide) h1
  have hb2 : (2 ^ 30 : Int) * (q % 2 ^ 32) < 2 ^ 62 :=
    calc (2 ^ 30 : Int) * (q % 2 ^ 32)
        < 2 ^ 30 * 2 ^ 32 := Int.mul_lt_mul_of_pos_left h2 (by decide)
      _ = 2 ^ 62 := by decide
  exact Int.emod_eq_of_lt hb1 hb2

private theorem bv32_splice_lo4 (hi lo : BitVec 32) (hlo : lo.toNat < 4) :
    ((hi <<< 2) ||| lo).toNat = (hi.toNat % 2 ^ 30) * 4 + lo.toNat := by
  have hand : (hi <<< 2) &&& lo = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    by_cases h2 : i < 2
    · simp [h2]
    · have hpow : 4 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ i)
        omega
      have hdiv0 : lo.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      have h0 : lo.getLsbD i = false := by
        rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv0]
        rfl
      rw [h0]
      simp
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]
  have hhiLt := hi.isLt
  omega

/-- Exact mod-`2^32` correctness of `sgLimb0`: matches `((u*f + v*g) / 2^30) % 2^32`. -/
theorem sgLimb0_exact (u v f0 f1 g0 g1 : BitVec 32) (f g : Int)
    (hf : f % (2 ^ 62 : Int) = ((f0.toNat + 2 ^ 32 * f1.toNat : Nat) : Int) % (2 ^ 62 : Int))
    (hg : g % (2 ^ 62 : Int) = ((g0.toNat + 2 ^ 32 * g1.toNat : Nat) : Int) % (2 ^ 62 : Int))
    (hdvd : (2 ^ 30 : Int) ∣ (u.toInt * f + v.toInt * g)) :
    ((sgLimb0 u v f0 f1 g0 g1).toNat : Int) =
      ((u.toInt * f + v.toInt * g) / (2 ^ 30 : Int)) % (2 ^ 32 : Int) := by
  unfold sgLimb0
  dsimp only
  have hm1 := bv32Mulhsu_exact u f0
  have hm2 := bv32Mulhsu_exact v g0
  have hc := bv32_add_carry_eq (u * f0) (v * g0)
  have hloN : ((u * f0 + v * g0).ushiftRight 30).toNat = (u * f0 + v * g0).toNat / 2 ^ 30 := by
    simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
  have hloLt : ((u * f0 + v * g0).ushiftRight 30).toNat < 4 := by
    rw [hloN]
    have := (u * f0 + v * g0).isLt
    omega
  rw [bv32_splice_lo4 _ _ hloLt, hloN]
  have hmod62 : (u.toInt * f + v.toInt * g) % (2 ^ 62 : Int) =
      (u.toInt * (f0.toNat + 2 ^ 32 * f1.toNat : Int) +
        v.toInt * (g0.toNat + 2 ^ 32 * g1.toNat : Int)) % (2 ^ 62 : Int) := by
    rw [Int.add_emod, Int.mul_emod u.toInt f, hf, ← Int.mul_emod u.toInt,
      Int.mul_emod v.toInt g, hg, ← Int.mul_emod v.toInt, ← Int.add_emod]
    simp [Int.natCast_add, Int.natCast_mul]
  have hhiMod : ((u * f1 + v * g1 + (bv32Mulhsu u f0 + bv32Mulhsu v g0 +
      if (u * f0 + v * g0).ult (v * g0) then 1#32 else 0#32)).toNat : Int) % (2 ^ 30 : Int) =
      (u.toInt * (f1.toNat : Int) + v.toInt * (g1.toNat : Int) +
        (bv32Mulhsu u f0).toInt + (bv32Mulhsu v g0).toInt +
        (if (u * f0 + v * g0).ult (v * g0) then 1 else 0 : Int)) % (2 ^ 30 : Int) := by
    have hbv : ∀ x : BitVec 32, (x.toNat : Int) % (2 ^ 30 : Int) = x.toInt % (2 ^ 30 : Int) := by
      intro x
      rw [BitVec.toInt_eq_toNat_cond]
      split
      · rfl
      · have : (x.toNat : Int) - (2 ^ 32 : Int) = (x.toNat : Int) + (2 ^ 30 : Int) * (-4) := by
          omega
        rw [show ((2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) from rfl, this, Int.add_mul_emod_self_left]
    have hmulMod : ∀ x y : BitVec 32,
        ((x * y).toNat : Int) % (2 ^ 30 : Int) = (x.toInt * (y.toNat : Int)) % (2 ^ 30 : Int) := by
      intro x y
      have h1 : ((x * y).toNat : Int) % (2 ^ 30 : Int) =
          ((x.toNat * y.toNat : Nat) : Int) % (2 ^ 30 : Int) := by
        simp only [BitVec.toNat_mul, Int.natCast_emod]
        exact Int.emod_emod_of_dvd _ ⟨4, by decide⟩
      rw [h1, Int.natCast_mul, Int.mul_emod, hbv x, ← Int.mul_emod]
    have haddMod : ∀ x y : BitVec 32,
        ((x + y).toNat : Int) % (2 ^ 30 : Int) =
          ((x.toNat : Int) + (y.toNat : Int)) % (2 ^ 30 : Int) := by
      intro x y
      simp only [BitVec.toNat_add, Int.natCast_emod, Int.natCast_add]
      exact Int.emod_emod_of_dvd _ ⟨4, by decide⟩
    have hcMod : ((if (u * f0 +
      v * g0).ult (v * g0) then (1#32 : BitVec 32) else 0#32).toNat : Int) =
        if (u * f0 + v * g0).ult (v * g0) then 1 else 0 := by split <;> rfl
    have hstep1 := haddMod (u * f1 + v * g1) (bv32Mulhsu u f0 + bv32Mulhsu v g0 +
      if (u * f0 + v * g0).ult (v * g0) then 1#32 else 0#32)
    have hstep2 := haddMod (u * f1) (v * g1)
    have hstep3 := haddMod (bv32Mulhsu u f0 + bv32Mulhsu v g0)
      (if (u * f0 + v * g0).ult (v * g0) then 1#32 else 0#32)
    have hstep4 := haddMod (bv32Mulhsu u f0) (bv32Mulhsu v g0)
    have hm1' := hmulMod u f1
    have hm2' := hmulMod v g1
    have hbv1 := hbv (bv32Mulhsu u f0)
    have hbv2 := hbv (bv32Mulhsu v g0)
    have hpart1 : ((u * f1 + v * g1).toNat : Int) % (2 ^ 30 : Int) =
        (u.toInt * (f1.toNat : Int) + v.toInt * (g1.toNat : Int)) % (2 ^ 30 : Int) := by
      rw [hstep2, Int.add_emod, hm1', hm2', ← Int.add_emod]
    have hpart2 : ((bv32Mulhsu u f0 + bv32Mulhsu v g0).toNat : Int) % (2 ^ 30 : Int) =
        ((bv32Mulhsu u f0).toInt + (bv32Mulhsu v g0).toInt) % (2 ^ 30 : Int) := by
      rw [hstep4, Int.add_emod, hbv1, hbv2, ← Int.add_emod]
    have hpart3 : ((bv32Mulhsu u f0 + bv32Mulhsu v g0 +
        if (u * f0 + v * g0).ult (v * g0) then 1#32 else 0#32).toNat : Int) % (2 ^ 30 : Int) =
        ((bv32Mulhsu u f0).toInt + (bv32Mulhsu v g0).toInt +
          (if (u * f0 + v * g0).ult (v * g0) then 1 else 0 : Int)) % (2 ^ 30 : Int) := by
      rw [hstep3, Int.add_emod, hpart2, hcMod, ← Int.add_emod]
    rw [hstep1, Int.add_emod, hpart1, hpart3, ← Int.add_emod]
    congr 1
    rw [← Int.add_assoc, ← Int.add_assoc]
  have hS : u.toInt * (f0.toNat + 2 ^ 32 * f1.toNat : Int) +
      v.toInt * (g0.toNat + 2 ^ 32 * g1.toNat : Int) =
      ((u * f0 + v * g0).toNat : Int) +
      2 ^ 32 * (u.toInt * (f1.toNat : Int) + v.toInt * (g1.toNat : Int) +
        (bv32Mulhsu u f0).toInt + (bv32Mulhsu v g0).toInt +
        (if (u * f0 + v * g0).ult (v * g0) then 1 else 0 : Int)) := by
    have hcarry : ((u * f0).toNat : Int) + ((v * g0).toNat : Int) =
        ((u * f0 + v * g0).toNat : Int) +
          2 ^ 32 * (if (u * f0 + v * g0).ult (v * g0) then 1 else 0 : Int) := by
      have hc' := congrArg Int.ofNat hc.symm
      simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at hc'
      by_cases hult : (u * f0 + v * g0).ult (v * g0) = true <;>
        simpa only [hult, ↓reduceIte, Bool.false_eq_true, Int.natCast_pow,
          show ((2 : Nat) : Int) = 2 from rfl, Int.natCast_one, Int.natCast_zero] using hc'
    exact sgLimb0_hS hm1 hm2 hcarry
  rcases hdvd with ⟨q, hq⟩
  have hdiv : (u.toInt * f + v.toInt * g) / (2 ^ 30 : Int) = q := by
    rw [hq, Int.mul_ediv_cancel_left _ (by decide)]
  rw [hdiv]
  have hqMod := sgLimb0_mul_emod q
  rw [hq, hqMod, hS] at hmod62
  have hmod30 : ((u * f0 + v * g0).toNat : Int) % (2 ^ 30 : Int) = 0 := by
    have h1 := congrArg (· % (2 ^ 30 : Int)) hmod62
    rw [Int.mul_emod_right, Int.emod_emod_of_dvd _ ⟨2 ^ 32, by decide⟩] at h1
    rw [Int.add_emod, show (2 ^ 32 : Int) = 2 ^ 30 * 4 by decide, Int.mul_assoc,
      Int.mul_emod_right, Int.add_zero, Int.emod_emod] at h1
    exact h1.symm
  have hhiQ : (((u * f1 + v * g1 + (bv32Mulhsu u f0 + bv32Mulhsu v g0 +
      if (u * f0 + v * g0).ult (v * g0) then 1#32 else 0#32)).toNat % 2 ^ 30 : Nat) : Int) =
      (u.toInt * (f1.toNat : Int) + v.toInt * (g1.toNat : Int) +
        (bv32Mulhsu u f0).toInt + (bv32Mulhsu v g0).toInt +
        (if (u * f0 + v * g0).ult (v * g0) then 1 else 0 : Int)) % (2 ^ 30 : Int) := by
    simpa [Int.natCast_emod] using hhiMod
  have hdiv62 := sgLimb0_div62
    (lo := ((u * f0 + v * g0).toNat : Int))
    (H := u.toInt * (f1.toNat : Int) + v.toInt * (g1.toNat : Int) +
      (bv32Mulhsu u f0).toInt + (bv32Mulhsu v g0).toInt +
      (if (u * f0 + v * g0).ult (v * g0) then 1 else 0 : Int))
    (Int.natCast_nonneg _) (by exact_mod_cast (u * f0 + v * g0).isLt) hmod30
  rw [hdiv62] at hmod62
  have hcancel : q % (2 ^ 32 : Int) =
      ((u * f0 + v * g0).toNat : Int) / (2 ^ 30 : Int) +
        4 * ((u.toInt * (f1.toNat : Int) + v.toInt * (g1.toNat : Int) +
          (bv32Mulhsu u f0).toInt + (bv32Mulhsu v g0).toInt +
          (if (u * f0 + v * g0).ult (v * g0) then 1 else 0 : Int)) % (2 ^ 30 : Int)) :=
    Int.eq_of_mul_eq_mul_left (by decide : (2 ^ 30 : Int) ≠ 0) hmod62
  have hdivNat : ((u * f0 + v * g0).toNat : Int) / (2 ^ 30 : Int) =
      (((u * f0 + v * g0).toNat / 2 ^ 30 : Nat) : Int) := by
    rw [show (2 ^ 30 : Int) = ((2 ^ 30 : Nat) : Int) from rfl, Int.natCast_ediv]
  rw [hcancel, hdivNat, ← hhiQ]
  simp only [Int.natCast_add, Int.natCast_mul, show ((4 : Nat) : Int) = 4 from rfl]
  rw [Int.add_comm, Int.mul_comm]

/-! ## 2. C2 `divsteps_n` (`divstepsN_bv32`) & Bridge to `divstep2Iter` -/

/-- Exact `BitVec 32` model of C2's `divsteps_n` (two `5 * nBlocks`-step SWAR halves + 2×2 mul). -/
def divstepsN_bv32 (nBlocks : Nat) (m f0 g0 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let h1 := divstepsSwarHalf (5 * nBlocks) m f0 g0
  let h2 := divstepsSwarHalf (5 * nBlocks) h1.m h1.f0 h1.g0
  let u := h2.u * h1.u + h2.v * h1.q
  let v := h2.u * h1.v + h2.v * h1.r
  let q := h2.q * h1.u + h2.r * h1.q
  let r := h2.q * h1.v + h2.r * h1.r
  (h2.m, u, v, q, r)

private theorem divstepMat_mul_assoc (A B C : DivstepMat) :
    (A.mul B).mul C = A.mul (B.mul C) := by
  cases A
  cases B
  cases C
  simp only [DivstepMat.mul, DivstepMat.mk.injEq]
  grind

/-- Exact correspondence between `SwarDivstepMath.byDivstep2N` and `Concurrency.divstep2Iter`. -/
theorem byDivstep2N_eq_divstep2Iter (k : Nat) (d f g : Int) :
    let s := byDivstep2N k ⟨d, f, g, SwarMat.id⟩
    let (dk, fk, gk, m) := divstep2Iter k d f g
    s.m = dk ∧ s.f = fk ∧ s.g = gk ∧
    s.mat.u = m.u ∧ s.mat.v = m.v ∧ s.mat.q = m.q ∧ s.mat.r = m.r := by
  suffices h : ∀ (A : SwarMat) (B : DivstepMat),
      A.u = B.u → A.v = B.v → A.q = B.q → A.r = B.r →
      let s := byDivstep2N k ⟨d, f, g, A⟩
      let (dk, fk, gk, m) := divstep2Iter k d f g
      let m' := m.mul B
      s.m = dk ∧ s.f = fk ∧ s.g = gk ∧
      s.mat.u = m'.u ∧ s.mat.v = m'.v ∧ s.mat.q = m'.q ∧ s.mat.r = m'.r by
    have h0 := h SwarMat.id DivstepMat.id rfl rfl rfl rfl
    rcases hit : divstep2Iter k d f g with ⟨dk, fk, gk, m⟩
    rw [hit] at h0
    simpa [DivstepMat.mul, DivstepMat.id] using h0
  induction k generalizing d f g with
  | zero =>
    intro A B hu hv hq hr
    simp [byDivstep2N, divstep2Iter, DivstepMat.mul, DivstepMat.id, hu, hv, hq, hr]
  | succ k ih =>
    intro A B hu hv hq hr
    have hstep : byDivstep2N (k + 1) ⟨d, f, g, A⟩ = byDivstep2N k (byDivstep2Step ⟨d, f, g, A⟩) :=
      rfl
    have hfront : ∀ (n : Nat) (d0 f0 g0 : Int),
        let (d1, f1, g1) := divstep2Spec d0 f0 g0
        let m0 := divstep2MatStep d0 f0 g0
        let (dn, fn, gn, mn) := divstep2Iter n d1 f1 g1
        divstep2Iter (n + 1) d0 f0 g0 = (dn, fn, gn, mn.mul m0) := by
      intro n
      induction n with
      | zero =>
        intro d0 f0 g0
        simp [divstep2Iter, DivstepMat.mul, DivstepMat.id]
      | succ n ihn =>
        intro d0 f0 g0
        have h1 := ihn d0 f0 g0
        rcases hs0 : divstep2Spec d0 f0 g0 with ⟨d1, f1, g1⟩
        rw [hs0] at h1
        dsimp only at h1 ⊢
        rcases hit : divstep2Iter n d1 f1 g1 with ⟨dn, fn, gn, mn⟩
        rw [hit] at h1
        dsimp only at h1
        have hL : divstep2Iter (n + 2) d0 f0 g0 =
            let (d', f', g') := divstep2Spec dn fn gn
            (d', f', g', (divstep2MatStep dn fn gn).mul (mn.mul (divstep2MatStep d0 f0 g0))) := by
          change let (d, f, g, m) := divstep2Iter (n + 1) d0 f0 g0
            let (d', f', g') := divstep2Spec d f g
            (d', f', g', (divstep2MatStep d f g).mul m) = _
          rw [h1]
        have hR : divstep2Iter (n + 1) d1 f1 g1 =
            let (d', f', g') := divstep2Spec dn fn gn
            (d', f', g', (divstep2MatStep dn fn gn).mul mn) := by
          change let (d, f, g, m) := divstep2Iter n d1 f1 g1
            let (d', f', g') := divstep2Spec d f g
            (d', f', g', (divstep2MatStep d f g).mul m) = _
          rw [hit]
        rw [hL, hR]
        rcases hsn : divstep2Spec dn fn gn with ⟨d', f', g'⟩
        dsimp only
        rw [divstepMat_mul_assoc]
    have hfr := hfront k d f g
    rcases hs0 : divstep2Spec d f g with ⟨d1, f1, g1⟩
    rw [hs0] at hfr
    have hstepEq : (byDivstep2Step ⟨d, f, g, A⟩).m = d1 ∧
        (byDivstep2Step ⟨d, f, g, A⟩).f = f1 ∧
        (byDivstep2Step ⟨d, f, g, A⟩).g = g1 ∧
        (byDivstep2Step ⟨d, f, g, A⟩).mat.u = ((divstep2MatStep d f g).mul B).u ∧
        (byDivstep2Step ⟨d, f, g, A⟩).mat.v = ((divstep2MatStep d f g).mul B).v ∧
        (byDivstep2Step ⟨d, f, g, A⟩).mat.q = ((divstep2MatStep d f g).mul B).q ∧
        (byDivstep2Step ⟨d, f, g, A⟩).mat.r = ((divstep2MatStep d f g).mul B).r := by
      unfold byDivstep2Step
      unfold divstep2Spec at hs0
      unfold divstep2MatStep DivstepMat.mul
      by_cases h1 : d > 0 ∧ g % 2 ≠ 0
      · have h1' : 0 < d ∧ g % 2 = 1 := by omega
        simp only [h1, h1', ↓reduceIte] at hs0 ⊢
        rcases hs0 with ⟨rfl, rfl, rfl⟩
        grind
      · have h1' : ¬(0 < d ∧ g % 2 = 1) := by omega
        simp only [h1, h1', ↓reduceIte] at hs0 ⊢
        rcases hs0 with ⟨rfl, rfl, rfl⟩
        by_cases h2 : g % 2 ≠ 0
        · have h2' : g % 2 = 1 := by omega
          simp only [h2', ↓reduceIte]
          grind
        · have h2' : g % 2 = 0 := by omega
          simp only [h2', Int.zero_mul, Int.add_zero]
          grind
    rcases hst : byDivstep2Step ⟨d, f, g, A⟩ with ⟨dm, fm, gm, matm⟩
    rw [hst] at hstepEq
    rcases hstepEq with ⟨hdm, hfm, hgm, hu1, hv1, hq1, hr1⟩
    dsimp only at hdm hfm hgm hu1 hv1 hq1 hr1
    subst hdm
    subst hfm
    subst hgm
    have hrec := ih dm fm gm matm ((divstep2MatStep d f g).mul B) hu1 hv1 hq1 hr1
    rw [hstep, hst]
    dsimp only at hfr
    rcases hit : divstep2Iter k dm fm gm with ⟨dk, fk, gk, mk⟩
    rw [hit] at hrec hfr
    dsimp only at hrec hfr
    rw [hfr]
    dsimp only
    rw [divstepMat_mul_assoc]
    exact hrec

/-- Soundness of `divstepsN_bv32` for `nBlocks ∈ {1, 2, 3}` (covers 30-step & 20-step rounds). -/
theorem divstepsN_bv32_sound (nBlocks : Nat) (hb1 : 1 ≤ nBlocks) (hb3 : nBlocks ≤ 3)
    (m f g : Int) (hm_lo : -(2 ^ 29 : Int) ≤ m) (hm_hi : m ≤ (2 ^ 29 : Int))
    (f0 g0 : BitVec 32)
    (hf0 : (f0.toNat : Int) % (2 ^ (10 * nBlocks) : Int) = f % (2 ^ (10 * nBlocks) : Int))
    (hg0 : (g0.toNat : Int) % (2 ^ (10 * nBlocks) : Int) = g % (2 ^ (10 * nBlocks) : Int)) :
    let s' := mDivstep2N (10 * nBlocks) ⟨m, f, g, SwarMat.id⟩
    let (m', u, v, q, r) := divstepsN_bv32 nBlocks (BitVec.ofInt 32 m) f0 g0
    m' = BitVec.ofInt 32 s'.m ∧
    u = BitVec.ofInt 32 s'.mat.u ∧ v = BitVec.ofInt 32 s'.mat.v ∧
    q = BitVec.ofInt 32 s'.mat.q ∧ r = BitVec.ofInt 32 s'.mat.r ∧
    u.toInt = s'.mat.u ∧ v.toInt = s'.mat.v ∧ q.toInt = s'.mat.q ∧ r.toInt = s'.mat.r ∧
    s'.mat.l1Row1 ≤ 2 ^ (10 * nBlocks) ∧ s'.mat.l1Row2 ≤ 2 ^ (10 * nBlocks) := by
  have hk1 : 1 ≤ 5 * nBlocks := by omega
  have hk15 : 5 * nBlocks ≤ 15 := by omega
  have h2k : 5 * nBlocks + 5 * nBlocks = 10 * nBlocks := by omega
  have hpow_le : ∀ (a b : Nat) (x : BitVec 32) (z : Int), a ≤ b →
      (x.toNat : Int) % (2 ^ b : Int) = z % (2 ^ b : Int) →
      (x.toNat : Int) % (2 ^ a : Int) = z % (2 ^ a : Int) := by
    intro a b x z hab h
    have hdvd : (2 ^ a : Int) ∣ (2 ^ b : Int) := Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 hab)
    rw [← Int.emod_emod_of_dvd _ hdvd, h, Int.emod_emod_of_dvd _ hdvd]
  have hswar_fg : ∀ (k d : Nat) (s : DivstepState) (f_ g_ : BitVec 32),
      k + d ≤ 30 →
      -(2 ^ 30 : Int) + ((k + d : Nat) : Int) ≤ s.m →
      s.m ≤ (2 ^ 30 : Int) - ((k + d : Nat) : Int) →
      (f_.toNat : Int) % (2 ^ (k + d) : Int) = s.f % (2 ^ (k + d) : Int) →
      (g_.toNat : Int) % (2 ^ (k + d) : Int) = s.g % (2 ^ (k + d) : Int) →
      let s1 := mDivstep2N k s
      let st1 := divstep2SwarN k ⟨BitVec.ofInt 32 s.m, f_, g_,
        packUV s.mat.u s.mat.v, packQR s.mat.q s.mat.r⟩
      (st1.f0.toNat : Int) % (2 ^ d : Int) = s1.f % (2 ^ d : Int) ∧
      (st1.g0.toNat : Int) % (2 ^ d : Int) = s1.g % (2 ^ d : Int) := by
    intro k
    induction k with
    | zero =>
      intro d s f_ g_ _ _ _ hf_ hg_
      exact ⟨by simpa [mDivstep2N, divstep2SwarN] using hf_,
        by simpa [mDivstep2N, divstep2SwarN] using hg_⟩
    | succ k ih =>
      intro d s f_ g_ hkd hml hmh hf_ hg_
      have hstep := divstep2SwarStep_preserves_pack s (k + 1 + d) (by omega) (by omega)
        (by omega) (by omega) f_ g_ hf_ hg_
      rcases hst : divstep2SwarStep ⟨BitVec.ofInt 32 s.m, f_, g_,
        packUV s.mat.u s.mat.v, packQR s.mat.q s.mat.r⟩ with ⟨m1, f1, g1, uv1, qr1⟩
      rw [hst] at hstep
      rcases hstep with ⟨hm1, hf1, hg1, huv1, hqr1⟩
      dsimp only at hm1 hf1 hg1 huv1 hqr1
      have hm1b : -(2 ^ 30 : Int) + ((k + d : Nat) : Int) ≤ (mDivstep2Step s).m ∧
          (mDivstep2Step s).m ≤ (2 ^ 30 : Int) - ((k + d : Nat) : Int) := by
        grind [mDivstep2Step]
      rw [mDivstep2N, divstep2SwarN, hst, hm1, huv1, hqr1]
      have hkdEq : k + 1 + d - 1 = k + d := by omega
      rw [hkdEq] at hf1 hg1
      exact ih d (mDivstep2Step s) f1 g1 (by omega) hm1b.1 hm1b.2 hf1 hg1
  have h1s := divstepsSwarHalf_sound (5 * nBlocks) hk1 hk15 m f g (by omega) (by omega) f0 g0
    (hpow_le _ _ f0 f (by omega) hf0) (hpow_le _ _ g0 g (by omega) hg0)
  have h1fg := hswar_fg (5 * nBlocks) (5 * nBlocks) ⟨m, f, g, SwarMat.id⟩ f0 g0
    (by omega) (by
      dsimp only
      omega) (by
      dsimp only
      omega)
    (by simpa [h2k] using hf0) (by simpa [h2k] using hg0)
  have hid1 : packUV SwarMat.id.u SwarMat.id.v = 0x00000001#32 := rfl
  have hid2 : packQR SwarMat.id.q SwarMat.id.r = 0x00010000#32 := rfl
  dsimp only at h1fg
  rw [hid1, hid2] at h1fg
  let s1 := mDivstep2N (5 * nBlocks) ⟨m, f, g, SwarMat.id⟩
  have hm1_b : -(2 ^ 30 : Int) + ((5 * nBlocks : Nat) : Int) ≤ s1.m ∧
      s1.m ≤ (2 ^ 30 : Int) - ((5 * nBlocks : Nat) : Int) := by
    have hstepB : ∀ (n : Nat) (t : DivstepState) (B : Int),
        -B ≤ t.m → t.m ≤ B →
        -B - (n : Int) ≤ (mDivstep2N n t).m ∧ (mDivstep2N n t).m ≤ B + (n : Int) := by
      intro n
      induction n with
      | zero =>
        intro t B h1' h2'
        simp [mDivstep2N]
        omega
      | succ n ihn =>
        intro t B h1' h2'
        have h1s' : -(B + 1) ≤ (mDivstep2Step t).m ∧ (mDivstep2Step t).m ≤ B + 1 := by
          grind [mDivstep2Step]
        have hrec := ihn (mDivstep2Step t) (B + 1) h1s'.1 h1s'.2
        simp only [mDivstep2N]
        omega
    have h := hstepB (5 * nBlocks) ⟨m, f, g, SwarMat.id⟩ (2 ^ 29) hm_lo hm_hi
    dsimp only [s1]
    omega
  let h1 := divstepsSwarHalf (5 * nBlocks) (BitVec.ofInt 32 m) f0 g0
  have hh1_f0 : h1.f0 = (divstep2SwarN (5 * nBlocks)
      ⟨BitVec.ofInt 32 m, f0, g0, 0x00000001#32, 0x00010000#32⟩).f0 := rfl
  have hh1_g0 : h1.g0 = (divstep2SwarN (5 * nBlocks)
      ⟨BitVec.ofInt 32 m, f0, g0, 0x00000001#32, 0x00010000#32⟩).g0 := rfl
  have h2s := divstepsSwarHalf_sound (5 * nBlocks) hk1 hk15 s1.m s1.f s1.g hm1_b.1 hm1_b.2
    h1.f0 h1.g0 (by simpa [hh1_f0] using h1fg.1) (by simpa [hh1_g0] using h1fg.2)
  have hcomp := mDivstep2N_compose (5 * nBlocks) (5 * nBlocks) m f g
  rw [h2k] at hcomp
  have hmul := swarMatMul_bv32_exact
    (mDivstep2N (5 * nBlocks) ⟨s1.m, s1.f, s1.g, SwarMat.id⟩).mat s1.mat
  have hs32 := divsteps_s32_exact (10 * nBlocks) (by omega) m f g
  unfold divstepsN_bv32
  dsimp only at h1s h2s hcomp hmul hs32 ⊢
  rw [h1s.1]
  rw [h2s.1, h1s.2.1, h1s.2.2.1, h1s.2.2.2.1, h1s.2.2.2.2,
    h2s.2.1, h2s.2.2.1, h2s.2.2.2.1, h2s.2.2.2.2,
    hmul.1, hmul.2.1, hmul.2.2.1, hmul.2.2.2]
  rw [hcomp] at hs32 ⊢
  exact ⟨rfl, rfl, rfl, rfl, rfl, hs32.2.2.1, hs32.2.2.2.1, hs32.2.2.2.2.1, hs32.2.2.2.2.2,
    hs32.1, hs32.2.1⟩

/-! ## 3. Signed `(n+1)`-Limb Representation & C1 `sg_update_fg` (`sgUpdateFg`) -/

/-- Exact signed two's-complement integer value of a non-empty `BitVec 32` limb list
(limbs `0..n-1` unsigned u32, top limb `n` signed s32). -/
def limbsSigned : List (BitVec 32) → Int
  | [] => 0
  | [x] => x.toInt
  | x :: rest => (x.toNat : Int) + 2 ^ 32 * limbsSigned rest

theorem limbsSigned_eq_limbs9Signed {xs : List (BitVec 32)} (h : xs.length = 9) :
    limbsSigned xs = X25519_1Bio.limbs9Signed xs := by
  rcases xs with
    _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ |
      ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | ⟨x8, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases h
  simp [limbsSigned, X25519_1Bio.limbs9Signed, limbs32Val]
  omega

theorem limbsSigned_range : ∀ {xs : List (BitVec 32)}, xs ≠ [] →
    -(2 ^ (32 * (xs.length - 1) + 31) : Int) ≤ limbsSigned xs ∧
    limbsSigned xs < (2 ^ (32 * (xs.length - 1) + 31) : Int)
  | [], h => absurd rfl h
  | [x], _ => by
    have h1 := x.le_toInt
    have h2 := x.toInt_lt
    simpa [limbsSigned] using ⟨h1, h2⟩
  | x :: y :: rest, _ => by
    have ih := limbsSigned_range (xs := y :: rest) (by simp)
    have hx := x.isLt
    simp only [limbsSigned, List.length_cons, Nat.add_sub_cancel] at ih ⊢
    have hpow : (2 ^ (32 * (rest.length + 1) + 31) : Int) =
        2 ^ 32 * 2 ^ (32 * rest.length + 31) := by
      rw [← Int.pow_add]
      congr 1
      omega
    rw [hpow]
    omega

theorem limbsSigned_take_of_bounds : ∀ {xs : List (BitVec 32)} {m : Nat},
    1 ≤ m → m ≤ xs.length →
    -(2 ^ (32 * (m - 1) + 31) : Int) ≤ limbsSigned xs →
    limbsSigned xs < (2 ^ (32 * (m - 1) + 31) : Int) →
    limbsSigned (xs.take m) = limbsSigned xs := by
  intro xs
  induction xs with
  | nil =>
    intro m hm1 hmle
    simp at hmle
    omega
  | cons x rest ih =>
    intro m hm1 hmle hlo hhi
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero =>
        simp only [List.take_succ_cons, List.take_zero, limbsSigned]
        cases rest with
        | nil => rfl
        | cons y ys =>
          simp only [limbsSigned] at hlo hhi ⊢
          have hx := x.isLt
          have h0 : limbsSigned (y :: ys) = 0 ∨ limbsSigned (y :: ys) = -1 := by omega
          rcases h0 with h0 | h0
          · rw [h0] at hlo hhi ⊢
            rw [BitVec.toInt_eq_toNat_cond]
            split <;> omega
          · rw [h0] at hlo hhi ⊢
            rw [BitVec.toInt_eq_toNat_cond]
            split <;> omega
      | succ k =>
        cases rest with
        | nil => simp at hmle
        | cons y ys =>
          simp only [List.take_succ_cons, limbsSigned, Nat.add_sub_cancel] at hlo hhi ⊢
          have hx := x.isLt
          have hpow : (2 ^ (32 * (k + 1) + 31) : Int) = 2 ^ 32 * 2 ^ (32 * k + 31) := by
            rw [← Int.pow_add]
            congr 1
            omega
          rw [hpow] at hlo hhi
          have hrec := ih (m := k + 1) (by omega) (by simpa using hmle)
            (by
              rw [Nat.add_sub_cancel]
              omega) (by
                rw [Nat.add_sub_cancel]
                omega)
          have htake : (y :: ys).take (k + 1) = y :: ys.take k := rfl
          rw [htake] at hrec
          rw [hrec]

theorem limbsSigned_append_zero (xs : List (BitVec 32)) :
    limbsSigned (xs ++ [0#32]) = (limbs32Val xs : Int) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, limbsSigned, limbs32Val,
        show (0#32 : BitVec 32).toInt = 0 from rfl, Int.mul_zero, Int.add_zero,
        Nat.mul_zero, Nat.add_zero]
    | cons y ys =>
      simp only [List.cons_append, limbsSigned, limbs32Val, Int.natCast_add,
        Int.natCast_mul] at ih ⊢
      rw [ih, show ((2 ^ 32 : Nat) : Int) = 2 ^ 32 from rfl]

theorem limbsSigned_mod_two_pow_62 {xs : List (BitVec 32)} {x0 x1 : BitVec 32}
    {rest : List (BitVec 32)} (h : xs = x0 :: x1 :: rest) :
    limbsSigned xs % (2 ^ 62 : Int) =
      ((x0.toNat + 2 ^ 32 * x1.toNat : Nat) : Int) % (2 ^ 62 : Int) := by
  subst h
  cases rest with
  | nil =>
    simp only [limbsSigned, Int.natCast_add, Int.natCast_mul,
      show ((2 ^ 32 : Nat) : Int) = 2 ^ 32 from rfl]
    rw [BitVec.toInt_eq_toNat_cond]
    split
    · rfl
    · have : (x0.toNat : Int) + 2 ^ 32 * ((x1.toNat : Int) - (2 ^ 32 : Int)) =
          ((x0.toNat : Int) + 2 ^ 32 * (x1.toNat : Int)) + (2 ^ 62 : Int) * (-4) := by omega
      rw [show ((2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) from rfl, this, Int.add_mul_emod_self_left]
  | cons x2 xs' =>
    simp only [limbsSigned, Int.natCast_add, Int.natCast_mul,
      show ((2 ^ 32 : Nat) : Int) = 2 ^ 32 from rfl]
    have : (x0.toNat : Int) + 2 ^ 32 * ((x1.toNat : Int) + 2 ^ 32 * limbsSigned (x2 :: xs')) =
        ((x0.toNat : Int) + 2 ^ 32 * (x1.toNat : Int)) +
          (2 ^ 62 : Int) * (4 * limbsSigned (x2 :: xs')) := by omega
    rw [this, Int.add_mul_emod_self_left]

/-- Unsigned-limb MAC step shared by `sg_update_fg` (limbs `1..n-1`) and `sg_update_de` (`0..7`). -/
def sgMacU (u v fi gi acc : BitVec 32) : BitVec 32 × BitVec 32 :=
  let a5a := u * fi
  let gp := bv32Mulhsu u fi
  let a3a := v * gi
  let tp := bv32Mulhsu v gi
  let a5b := a5a + a3a
  let c1 : BitVec 32 := if a5b.ult a3a then 1#32 else 0#32
  let a5c := a5b + acc
  let c2 : BitVec 32 := if a5c.ult acc then 1#32 else 0#32
  let acc' := acc.sshiftRight 31 + (gp + tp) + c1 + c2
  (a5c, acc')

/-- Top signed-limb MAC step of `sg_update_fg` (limb `n`). -/
def sgMacS (u v fn gn acc : BitVec 32) : BitVec 32 × BitVec 32 :=
  let a5a := u * fn
  let gp := bv32Mulh u fn
  let a3a := v * gn
  let tp := bv32Mulh v gn
  let a5b := a5a + a3a
  let c1 : BitVec 32 := if a5b.ult a3a then 1#32 else 0#32
  let a5c := a5b + acc
  let c2 : BitVec 32 := if a5c.ult acc then 1#32 else 0#32
  let acc' := acc.sshiftRight 31 + (gp + tp) + c1 + c2
  (a5c, acc')

theorem bv32_srai31_add_toNat (x : BitVec 32) :
    (x.toNat : Int) + 2 ^ 32 * (x.sshiftRight 31).toInt = x.toInt := by
  have hx := x.isLt
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toInt_eq_toNat_cond]
  split <;> omega

private theorem bv32_carry_int (a b : BitVec 32) :
    (a.toNat : Int) + (b.toNat : Int) =
      ((a + b).toNat : Int) + 2 ^ 32 * (if (a + b).ult b then 1 else 0 : Int) := by
  have hc := congrArg Int.ofNat (bv32_add_carry_eq a b).symm
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at hc
  by_cases hult : (a + b).ult b = true <;>
    simpa only [hult, ↓reduceIte, Bool.false_eq_true, Int.natCast_pow,
      show ((2 : Nat) : Int) = 2 from rfl, Int.natCast_one, Int.natCast_zero] using hc

private theorem sgMac_sum_int {p1 p2 h1 h2 lo1 lo2 sr c1 c2 u_f v_g acc acc' : Int}
    (hm1 : p1 + 2 ^ 32 * h1 = u_f) (hm2 : p2 + 2 ^ 32 * h2 = v_g)
    (hc1 : p1 + p2 = lo1 + 2 ^ 32 * c1) (hc2 : lo1 + acc = lo2 + 2 ^ 32 * c2)
    (hsr : acc + 2 ^ 32 * sr = acc') :
    lo2 + 2 ^ 32 * (sr + h1 + h2 + c1 + c2) = u_f + v_g + acc' := by grind

theorem sgMacU_exact (u v fi gi acc : BitVec 32)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hacc : acc.toInt.natAbs ≤ 2 ^ 30) :
    let (lo, acc') := sgMacU u v fi gi acc
    acc'.toInt.natAbs ≤ 2 ^ 30 ∧
    (lo.toNat : Int) + 2 ^ 32 * acc'.toInt =
      u.toInt * (fi.toNat : Int) + v.toInt * (gi.toNat : Int) + acc.toInt := by
  unfold sgMacU
  dsimp only
  have hm1 := bv32Mulhsu_exact u fi
  have hm2 := bv32Mulhsu_exact v gi
  have h1 := bv32_carry_int (u * fi) (v * gi)
  have h2 := bv32_carry_int (u * fi + v * gi) acc
  have hsr := bv32_srai31_add_toNat acc
  have hb1 : ((if (u * fi + v * gi).ult (v * gi) then (1#32 : BitVec 32) else 0#32).toInt) =
      if (u * fi + v * gi).ult (v * gi) then 1 else 0 := by split <;> rfl
  have hb2 : ((if (u * fi + v * gi + acc).ult acc then (1#32 : BitVec 32) else 0#32).toInt) =
      if (u * fi + v * gi + acc).ult acc then 1 else 0 := by split <;> rfl
  have hsumInt := sgMac_sum_int hm1 hm2 h1 h2 hsr
  have hbd : -(2 ^ 30 : Int) ≤ (acc.sshiftRight 31).toInt + (bv32Mulhsu u fi).toInt +
      (bv32Mulhsu v gi).toInt + (if (u * fi + v * gi).ult (v * gi) then 1 else 0 : Int) +
      (if (u * fi + v * gi + acc).ult acc then 1 else 0 : Int) ∧
      (acc.sshiftRight 31).toInt + (bv32Mulhsu u fi).toInt + (bv32Mulhsu v gi).toInt +
      (if (u * fi + v * gi).ult (v * gi) then 1 else 0 : Int) +
      (if (u * fi + v * gi + acc).ult acc then 1 else 0 : Int) ≤ (2 ^ 30 : Int) := by
    have hfi := fi.isLt
    have hgi := gi.isLt
    have hlo := (u * fi + v * gi + acc).isLt
    have hmul1 : (u.toInt * (fi.toNat : Int)).natAbs ≤ u.toInt.natAbs * (2 ^ 32 - 1) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ (by omega)
    have hmul2 : (v.toInt * (gi.toNat : Int)).natAbs ≤ v.toInt.natAbs * (2 ^ 32 - 1) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ (by omega)
    have htot := Nat.mul_le_mul_right (2 ^ 32 - 1) huv
    omega
  have hsrB : (acc.sshiftRight 31).toInt = 0 ∨ (acc.sshiftRight 31).toInt = -1 := by
    have := acc.le_toInt
    have := acc.toInt_lt
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    omega
  have hadd : ∀ x y : BitVec 32,
      -(2 ^ 31 : Int) ≤ x.toInt + y.toInt → x.toInt + y.toInt < 2 ^ 31 →
      (x + y).toInt = x.toInt + y.toInt := by
    intro x y h1' h2'
    rw [BitVec.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]
  have hgp1 : (bv32Mulhsu u fi).toInt.natAbs ≤ u.toInt.natAbs + 1 := by
    have := fi.isLt
    have := (u * fi).isLt
    have hm := Nat.mul_le_mul_left u.toInt.natAbs (by omega : fi.toNat ≤ 2 ^ 32 - 1)
    rw [← Int.natAbs_natCast fi.toNat, ← Int.natAbs_mul] at hm
    omega
  have htp1 : (bv32Mulhsu v gi).toInt.natAbs ≤ v.toInt.natAbs + 1 := by
    have := gi.isLt
    have := (v * gi).isLt
    have hm := Nat.mul_le_mul_left v.toInt.natAbs (by omega : gi.toNat ≤ 2 ^ 32 - 1)
    rw [← Int.natAbs_natCast gi.toNat, ← Int.natAbs_mul] at hm
    omega
  have hgp_tp : (bv32Mulhsu u fi + bv32Mulhsu v gi).toInt =
      (bv32Mulhsu u fi).toInt + (bv32Mulhsu v gi).toInt :=
    hadd _ _ (by omega) (by omega)
  have ha1 : (acc.sshiftRight 31 + (bv32Mulhsu u fi + bv32Mulhsu v gi)).toInt =
      (acc.sshiftRight 31).toInt + (bv32Mulhsu u fi).toInt + (bv32Mulhsu v gi).toInt := by
    rw [hadd _ _ (by
      rw [hgp_tp]
      omega) (by
      rw [hgp_tp]
      omega), hgp_tp]
    omega
  have ha2 : (acc.sshiftRight 31 + (bv32Mulhsu u fi + bv32Mulhsu v gi) +
      if (u * fi + v * gi).ult (v * gi) then 1#32 else 0#32).toInt =
      (acc.sshiftRight 31).toInt + (bv32Mulhsu u fi).toInt + (bv32Mulhsu v gi).toInt +
      (if (u * fi + v * gi).ult (v * gi) then 1 else 0 : Int) := by
    rw [hadd _ _ (by
      rw [ha1, hb1]
      split <;> omega) (by
      rw [ha1, hb1]
      split <;> omega), ha1, hb1]
  have ha3 : (acc.sshiftRight 31 + (bv32Mulhsu u fi + bv32Mulhsu v gi) +
      (if (u * fi + v * gi).ult (v * gi) then 1#32 else 0#32) +
      if (u * fi + v * gi + acc).ult acc then 1#32 else 0#32).toInt =
      (acc.sshiftRight 31).toInt + (bv32Mulhsu u fi).toInt + (bv32Mulhsu v gi).toInt +
      (if (u * fi + v * gi).ult (v * gi) then 1 else 0 : Int) +
      (if (u * fi + v * gi + acc).ult acc then 1 else 0 : Int) := by
    rw [hadd _ _ (by
      rw [ha2, hb2]
      split <;> omega) (by
      rw [ha2, hb2]
      split <;> omega), ha2, hb2]
  rw [ha3]
  exact ⟨by omega, hsumInt⟩

theorem sgMacS_exact (u v fn gn acc : BitVec 32)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hacc : acc.toInt.natAbs ≤ 2 ^ 30) :
    let (lo, acc') := sgMacS u v fn gn acc
    acc'.toInt.natAbs ≤ 2 ^ 30 ∧
    (lo.toNat : Int) + 2 ^ 32 * acc'.toInt =
      u.toInt * fn.toInt + v.toInt * gn.toInt + acc.toInt := by
  unfold sgMacS
  dsimp only
  have hm1 := bv32Mulh_exact u fn
  have hm2 := bv32Mulh_exact v gn
  have h1 := bv32_carry_int (u * fn) (v * gn)
  have h2 := bv32_carry_int (u * fn + v * gn) acc
  have hsr := bv32_srai31_add_toNat acc
  have hb1 : ((if (u * fn + v * gn).ult (v * gn) then (1#32 : BitVec 32) else 0#32).toInt) =
      if (u * fn + v * gn).ult (v * gn) then 1 else 0 := by split <;> rfl
  have hb2 : ((if (u * fn + v * gn + acc).ult acc then (1#32 : BitVec 32) else 0#32).toInt) =
      if (u * fn + v * gn + acc).ult acc then 1 else 0 := by split <;> rfl
  have hsumInt := sgMac_sum_int hm1 hm2 h1 h2 hsr
  have hfn := fn.le_toInt
  have hfn' := fn.toInt_lt
  have hgn := gn.le_toInt
  have hgn' := gn.toInt_lt
  have hlo := (u * fn + v * gn + acc).isLt
  have hmul1 : (u.toInt * fn.toInt).natAbs ≤ u.toInt.natAbs * 2 ^ 31 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (by omega)
  have hmul2 : (v.toInt * gn.toInt).natAbs ≤ v.toInt.natAbs * 2 ^ 31 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (by omega)
  have htot := Nat.mul_le_mul_right (2 ^ 31) huv
  have hbd : -(2 ^ 30 : Int) ≤ (acc.sshiftRight 31).toInt + (bv32Mulh u fn).toInt +
      (bv32Mulh v gn).toInt + (if (u * fn + v * gn).ult (v * gn) then 1 else 0 : Int) +
      (if (u * fn + v * gn + acc).ult acc then 1 else 0 : Int) ∧
      (acc.sshiftRight 31).toInt + (bv32Mulh u fn).toInt + (bv32Mulh v gn).toInt +
      (if (u * fn + v * gn).ult (v * gn) then 1 else 0 : Int) +
      (if (u * fn + v * gn + acc).ult acc then 1 else 0 : Int) ≤ (2 ^ 30 : Int) := by
    omega
  have hsrB : (acc.sshiftRight 31).toInt = 0 ∨ (acc.sshiftRight 31).toInt = -1 := by
    have := acc.le_toInt
    have := acc.toInt_lt
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    omega
  have hadd : ∀ x y : BitVec 32,
      -(2 ^ 31 : Int) ≤ x.toInt + y.toInt → x.toInt + y.toInt < 2 ^ 31 →
      (x + y).toInt = x.toInt + y.toInt := by
    intro x y h1' h2'
    rw [BitVec.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]
  have hgp1 : (bv32Mulh u fn).toInt.natAbs ≤ u.toInt.natAbs + 1 := by
    have := (u * fn).isLt
    omega
  have htp1 : (bv32Mulh v gn).toInt.natAbs ≤ v.toInt.natAbs + 1 := by
    have := (v * gn).isLt
    omega
  have hgp_tp : (bv32Mulh u fn + bv32Mulh v gn).toInt =
      (bv32Mulh u fn).toInt + (bv32Mulh v gn).toInt :=
    hadd _ _ (by omega) (by omega)
  have ha1 : (acc.sshiftRight 31 + (bv32Mulh u fn + bv32Mulh v gn)).toInt =
      (acc.sshiftRight 31).toInt + (bv32Mulh u fn).toInt + (bv32Mulh v gn).toInt := by
    rw [hadd _ _ (by
      rw [hgp_tp]
      omega) (by
      rw [hgp_tp]
      omega), hgp_tp]
    omega
  have ha2 : (acc.sshiftRight 31 + (bv32Mulh u fn + bv32Mulh v gn) +
      if (u * fn + v * gn).ult (v * gn) then 1#32 else 0#32).toInt =
      (acc.sshiftRight 31).toInt + (bv32Mulh u fn).toInt + (bv32Mulh v gn).toInt +
      (if (u * fn + v * gn).ult (v * gn) then 1 else 0 : Int) := by
    rw [hadd _ _ (by
      rw [ha1, hb1]
      split <;> omega) (by
      rw [ha1, hb1]
      split <;> omega), ha1, hb1]
  have ha3 : (acc.sshiftRight 31 + (bv32Mulh u fn + bv32Mulh v gn) +
      (if (u * fn + v * gn).ult (v * gn) then 1#32 else 0#32) +
      if (u * fn + v * gn + acc).ult acc then 1#32 else 0#32).toInt =
      (acc.sshiftRight 31).toInt + (bv32Mulh u fn).toInt + (bv32Mulh v gn).toInt +
      (if (u * fn + v * gn).ult (v * gn) then 1 else 0 : Int) +
      (if (u * fn + v * gn + acc).ult acc then 1 else 0 : Int) := by
    rw [hadd _ _ (by
      rw [ha2, hb2]
      split <;> omega) (by
      rw [ha2, hb2]
      split <;> omega), ha2, hb2]
  rw [ha3]
  exact ⟨by omega, hsumInt⟩

/-- Exact BitVec model of `sg_update_fg`'s on-the-fly right-shift-by-30 loop (limbs `1..n`). -/
def sgFgLoop (u v : BitVec 32) :
    List (BitVec 32) → List (BitVec 32) → BitVec 32 → BitVec 32 → List (BitVec 32)
  | [], _, prev, acc => [(prev.ushiftRight 30) ||| (acc <<< 2)]
  | [fn], [gn], prev, acc =>
    let (a5, acc') := sgMacS u v fn gn acc
    let w := (prev.ushiftRight 30) ||| (a5 <<< 2)
    [w, (a5.ushiftRight 30) ||| (acc' <<< 2)]
  | fi :: fs, gi :: gs, prev, acc =>
    let (a5, acc') := sgMacU u v fi gi acc
    let w := (prev.ushiftRight 30) ||| (a5 <<< 2)
    w :: sgFgLoop u v fs gs a5 acc'
  | _, _, _, _ => []

/-- Exact BitVec model of C1's `sg_update_fg` (`out = (u*f + v*g) >> 30`, length `n + 1`). -/
def sgUpdateFg (u v : BitVec 32) (f g : List (BitVec 32)) : List (BitVec 32) :=
  match f, g with
  | f0 :: fs, g0 :: gs =>
    let p0 := u * f0
    let gp := bv32Mulhsu u f0
    let q0 := v * g0
    let tp := bv32Mulhsu v g0
    let t2 := p0 + q0
    let c : BitVec 32 := if t2.ult q0 then 1#32 else 0#32
    let t0 := (gp + tp) + c
    sgFgLoop u v fs gs t2 t0
  | _, _ => []

private theorem bv32_splice30_u_toNat (prev a5 : BitVec 32) :
    ((prev.ushiftRight 30 ||| (a5 <<< 2)).toNat : Int) +
      2 ^ 32 * ((a5.ushiftRight 30).toNat : Int) =
    ((prev.ushiftRight 30).toNat : Int) + 4 * (a5.toNat : Int) := by
  have hp := prev.isLt
  have ha := a5.isLt
  have hpr : (prev.ushiftRight 30).toNat = prev.toNat / 2 ^ 30 := by
    simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
  have har : (a5.ushiftRight 30).toNat = a5.toNat / 2 ^ 30 := by
    simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
  have hand : (prev.ushiftRight 30) &&& (a5 <<< 2) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    by_cases h2 : i < 2
    · simp [h2]
    · have hpow : 4 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ i)
        omega
      have hdiv0 : (prev.ushiftRight 30).toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      have h0 : (prev.ushiftRight 30).getLsbD i = false := by
        rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv0]
        rfl
      rw [h0]
      simp
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]
  have hmod : (prev.ushiftRight 30).toNat + a5.toNat * 4 % 2 ^ 32 < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt hmod]
  omega

private theorem bv32_splice30_s_toInt (prev acc : BitVec 32)
    (hacc : -(2 ^ 29 : Int) ≤ acc.toInt ∧ acc.toInt < 2 ^ 29) :
    ((prev.ushiftRight 30) ||| (acc <<< 2)).toInt =
      ((prev.ushiftRight 30).toNat : Int) + 4 * acc.toInt := by
  have hp := prev.isLt
  have hpr : (prev.ushiftRight 30).toNat = prev.toNat / 2 ^ 30 := by
    simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
  have hand : (prev.ushiftRight 30) &&& (acc <<< 2) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    by_cases h2 : i < 2
    · simp [h2]
    · have hpow : 4 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ i)
        omega
      have hdiv0 : (prev.ushiftRight 30).toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      have h0 : (prev.ushiftRight 30).getLsbD i = false := by
        rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv0]
        rfl
      rw [h0]
      simp
  have hsh : (acc <<< 2).toInt = 4 * acc.toInt := by
    have h1 : acc <<< 2 = (acc + acc) + (acc + acc) := by grind
    have h2 : (acc + acc).toInt = 2 * acc.toInt := by
      rw [BitVec.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]
      omega
    rw [h1, BitVec.toInt_add, h2, Int.bmod_eq_of_le (by omega) (by omega)]
    omega
  have hprI : (prev.ushiftRight 30).toInt = (prev.ushiftRight 30).toNat := by
    rw [BitVec.toInt_eq_toNat_cond]
    split <;> omega
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toInt_add, hprI, hsh,
    Int.bmod_eq_of_le (by omega) (by omega)]

private theorem sgFgLoop_exact (u v : BitVec 32)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) :
    ∀ (fs gs : List (BitVec 32)) (prev acc : BitVec 32),
      fs.length = gs.length → 1 ≤ fs.length → acc.toInt.natAbs ≤ 2 ^ 30 →
      -(2 ^ (32 * fs.length + 31) : Int) ≤
        ((prev.ushiftRight 30).toNat : Int) +
          4 * (acc.toInt + u.toInt * limbsSigned fs + v.toInt * limbsSigned gs) →
      ((prev.ushiftRight 30).toNat : Int) +
          4 * (acc.toInt + u.toInt * limbsSigned fs + v.toInt * limbsSigned gs) <
        (2 ^ (32 * fs.length + 31) : Int) →
      (sgFgLoop u v fs gs prev acc).length = fs.length + 1 ∧
      limbsSigned (sgFgLoop u v fs gs prev acc) =
        ((prev.ushiftRight 30).toNat : Int) +
          4 * (acc.toInt + u.toInt * limbsSigned fs + v.toInt * limbsSigned gs) := by
  intro fs
  induction fs with
  | nil =>
    intro gs _ _ _ h1
    simp at h1
  | cons fi fs ih =>
    intro gs prev acc hlen h1 hacc hlo hhi
    cases gs with
    | nil => simp at hlen
    | cons gi gs =>
      cases fs with
      | nil =>
        cases gs with
        | cons _ _ => simp at hlen
        | nil =>
          simp only [sgFgLoop, List.length_cons, List.length_nil] at hlo hhi ⊢
          have hm := sgMacS_exact u v fi gi acc huv hacc
          rcases hms : sgMacS u v fi gi acc with ⟨a5, acc'⟩
          rw [hms] at hm
          have hspU := bv32_splice30_u_toNat prev a5
          have hacc'B : -(2 ^ 29 : Int) ≤ acc'.toInt ∧ acc'.toInt < 2 ^ 29 := by
            have := (a5.ushiftRight 30).isLt
            have := prev.isLt
            have := a5.isLt
            have ha := hm.2
            simp only [limbsSigned] at hlo hhi
            have : ((prev.ushiftRight 30).toNat : Int) +
                4 * (acc.toInt + u.toInt * fi.toInt + v.toInt * gi.toInt) =
                ((prev.ushiftRight 30 ||| (a5 <<< 2)).toNat : Int) +
                  2 ^ 32 * (((a5.ushiftRight 30).toNat : Int) + 4 * acc'.toInt) := by
              omega
            have hlt1 := (prev.ushiftRight 30 ||| (a5 <<< 2)).isLt
            have hlt2 : ((a5.ushiftRight 30).toNat : Int) < 4 := by
              have : (a5.ushiftRight 30).toNat = a5.toNat / 2 ^ 30 := by
                simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
              omega
            omega
          have hspS := bv32_splice30_s_toInt a5 acc' hacc'B
          refine ⟨trivial, ?_⟩
          simp only [limbsSigned] at hlo hhi ⊢
          rw [hspS]
          have := hm.2
          omega
      | cons f2 fs' =>
        cases gs with
        | nil => simp at hlen
        | cons g2 gs' =>
          simp only [sgFgLoop]
          have hm := sgMacU_exact u v fi gi acc huv hacc
          rcases hmu : sgMacU u v fi gi acc with ⟨a5, acc'⟩
          rw [hmu] at hm
          have hspU := bv32_splice30_u_toNat prev a5
          have hSsplit : ((prev.ushiftRight 30).toNat : Int) +
              (4 : Int) * (acc.toInt + u.toInt * limbsSigned (fi :: f2 :: fs') +
                v.toInt * limbsSigned (gi :: g2 :: gs')) =
              ((prev.ushiftRight 30 ||| (a5 <<< 2)).toNat : Int) +
                2 ^ 32 * (((a5.ushiftRight 30).toNat : Int) +
                  (4 : Int) * (acc'.toInt + u.toInt * limbsSigned (f2 :: fs') +
                    v.toInt * limbsSigned (g2 :: gs'))) := by
            simp only [limbsSigned]
            have := hm.2
            grind
          have hpow : (2 ^ (32 * (fi :: f2 :: fs').length + 31) : Int) =
              2 ^ 32 * 2 ^ (32 * (f2 :: fs').length + 31) := by
            simp only [List.length_cons]
            rw [← Int.pow_add]
            congr 1
            omega
          have hwLt := (prev.ushiftRight 30 ||| (a5 <<< 2)).isLt
          have hrec := ih (g2 :: gs') a5 acc' (by simpa using hlen) (by simp) hm.1
            (by
              rw [hSsplit, hpow] at hlo
              omega) (by
                rw [hSsplit, hpow] at hhi
                omega)
          have hne : sgFgLoop u v (f2 :: fs') (g2 :: gs') a5 acc' ≠ [] := by
            intro h
            rw [h] at hrec
            simp at hrec
          refine ⟨by simp [hrec.1], ?_⟩
          cases hloop : sgFgLoop u v (f2 :: fs') (g2 :: gs') a5 acc' with
          | nil => exact absurd hloop hne
          | cons hd tl =>
            rw [hloop] at hrec
            simp only [limbsSigned, hrec.2]
            exact hSsplit.symm

/-- Exact Euclidean floor-division correctness of C1's `sg_update_fg` for ANY limb count `n ≥ 1`
    (`f.length = g.length = n + 1`), WITHOUT requiring `2^30` divisibility (final round 19). -/
theorem sgUpdateFg_ediv (u v : BitVec 32) (f g : List (BitVec 32))
    (hlen : f.length = g.length) (h2 : 2 ≤ f.length)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hlo : -(2 ^ (32 * (f.length - 1) + 31) : Int) ≤
      (u.toInt * limbsSigned f + v.toInt * limbsSigned g) / (2 ^ 30 : Int))
    (hhi : (u.toInt * limbsSigned f + v.toInt * limbsSigned g) / (2 ^ 30 : Int) <
      (2 ^ (32 * (f.length - 1) + 31) : Int)) :
    (sgUpdateFg u v f g).length = f.length ∧
    limbsSigned (sgUpdateFg u v f g) =
      (u.toInt * limbsSigned f + v.toInt * limbsSigned g) / (2 ^ 30 : Int) := by
  rcases f with _ | ⟨f0, fs⟩
  · simp at h2
  rcases g with _ | ⟨g0, gs⟩
  · simp at hlen
  have hfs1 : 1 ≤ fs.length := by
    simp at h2
    omega
  have hfslen : fs.length = gs.length := by simpa using hlen
  unfold sgUpdateFg
  dsimp only
  have hm0 := sgMacU_exact u v f0 g0 0#32 huv (by decide)
  have h0eq : sgMacU u v f0 g0 0#32 =
      (u * f0 + v * g0,
        (bv32Mulhsu u f0 + bv32Mulhsu v g0) +
          if (u * f0 + v * g0).ult (v * g0) then 1#32 else 0#32) := by
    unfold sgMacU
    have hult0 : ∀ x : BitVec 32, x.ult 0#32 = false := fun x => by simp [BitVec.ult]
    simp [hult0, show (0#32 : BitVec 32).sshiftRight 31 = 0#32 by decide]
  rw [h0eq] at hm0
  dsimp only at hm0
  let t2 := u * f0 + v * g0
  let t0 := (bv32Mulhsu u f0 + bv32Mulhsu v g0) + if t2.ult (v * g0) then 1#32 else 0#32
  have hfsNe : fs ≠ [] := by
    intro h
    rw [h] at hfs1
    simp at hfs1
  have hgsNe : gs ≠ [] := by
    intro h
    have : fs.length = 0 := by simpa [h] using hfslen
    omega
  have hS0 : u.toInt * limbsSigned (f0 :: fs) + v.toInt * limbsSigned (g0 :: gs) =
      (t2.toNat : Int) +
        2 ^ 32 * (t0.toInt + u.toInt * limbsSigned fs + v.toInt * limbsSigned gs) := by
    cases fs with
    | nil => exact absurd rfl hfsNe
    | cons _ _ =>
      cases gs with
      | nil => exact absurd rfl hgsNe
      | cons _ _ =>
        simp only [limbsSigned]
        have h0 := hm0.2
        rw [show (0#32 : BitVec 32).toInt = 0 from rfl, Int.add_zero] at h0
        grind
  have ht2div : (t2.toNat : Int) =
      2 ^ 30 * ((t2.ushiftRight 30).toNat : Int) + ((t2.toNat % 2 ^ 30 : Nat) : Int) := by
    have hsr : (t2.ushiftRight 30).toNat = t2.toNat / 2 ^ 30 := by
      simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [hsr]
    omega
  have hremLt : (t2.toNat % 2 ^ 30 : Nat) < 2 ^ 30 := Nat.mod_lt _ (by decide)
  have hquot :
      (u.toInt * limbsSigned (f0 :: fs) + v.toInt * limbsSigned (g0 :: gs)) / (2 ^ 30 : Int) =
      ((t2.ushiftRight 30).toNat : Int) +
        4 * (t0.toInt + u.toInt * limbsSigned fs + v.toInt * limbsSigned gs) := by
    rw [hS0, ht2div, show (2 ^ 32 : Int) = 2 ^ 30 * 4 by decide, Int.mul_assoc,
      Int.add_right_comm, ← Int.mul_add]
    have : ((t2.toNat % 2 ^ 30 : Nat) : Int) < 2 ^ 30 := by exact_mod_cast hremLt
    omega
  simp only [List.length_cons, Nat.add_sub_cancel] at hlo hhi
  rw [hquot] at hlo hhi ⊢
  exact sgFgLoop_exact u v huv fs gs t2 t0 hfslen hfs1 hm0.1 hlo hhi

/-- Exact correctness of C1's `sg_update_fg` for ANY limb count `n ≥ 1` (`len = n + 1`). -/
theorem sgUpdateFg_exact (u v : BitVec 32) (f g : List (BitVec 32))
    (hlen : f.length = g.length) (h2 : 2 ≤ f.length)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (_hdvd : (2 ^ 30 : Int) ∣ u.toInt * limbsSigned f + v.toInt * limbsSigned g)
    (hlo : -(2 ^ (32 * (f.length - 1) + 31) : Int) ≤
      (u.toInt * limbsSigned f + v.toInt * limbsSigned g) / (2 ^ 30 : Int))
    (hhi : (u.toInt * limbsSigned f + v.toInt * limbsSigned g) / (2 ^ 30 : Int) <
      (2 ^ (32 * (f.length - 1) + 31) : Int)) :
    (sgUpdateFg u v f g).length = f.length ∧
    limbsSigned (sgUpdateFg u v f g) =
      (u.toInt * limbsSigned f + v.toInt * limbsSigned g) / (2 ^ 30 : Int) :=
  sgUpdateFg_ediv u v f g hlen h2 huv hlo hhi

/-! ## 4. C0 Single-Pass `b30`-Centered `sg_update_de` (`sgUpdateDeBv`) -/

/-- Pass-1 8-limb signed-by-unsigned MAC loop of `sg_update_de`. -/
def sgDePass1 (u v : BitVec 32) :
    List (BitVec 32) → List (BitVec 32) → BitVec 32 → List (BitVec 32) × BitVec 32
  | [], _, acc => ([], acc)
  | di :: ds, ei :: es, acc =>
    let (a5, acc') := sgMacU u v di ei acc
    let (rs, t0) := sgDePass1 u v ds es acc'
    (a5 :: rs, t0)
  | _, _, acc => ([], acc)

/-- Pass-2 8-limb carry-propagating addition of `[m0, m1, sg, sg, sg, sg, sg, sg]` to `a'`. -/
def sgDeAdd (xs ys : List (BitVec 32)) (cin : BitVec 32) : List (BitVec 32) :=
  match xs, ys with
  | [], _ => []
  | x :: xr, y :: yr =>
    let s1 := x + y
    let c1 : BitVec 32 := if s1.ult y then 1#32 else 0#32
    let s2 := s1 + cin
    let c2 : BitVec 32 := if s2.ult cin then 1#32 else 0#32
    s2 :: sgDeAdd xr yr (c1 + c2)
  | _, _ => []

/-- Exact BitVec model of C0's single-pass `b30`-centered `sg_update_de`. -/
def sgUpdateDeBv (u v : BitVec 32) (d e : List (BitVec 32)) : List (BitVec 32) :=
  let (aRaw, t0) := sgDePass1 u v d e 0#32
  match aRaw with
  | [a0, a1, a2, a3, a4, a5, a6, a7] =>
    let q0 := (t0 <<< 1) ||| (a7.ushiftRight 31)
    let b30 := (a7 <<< 1).ushiftRight 31
    let addP := b30 ^^^ 1#32
    let q := q0 - addP
    let a7' := ((a7 <<< 1).ushiftRight 1) ||| (addP <<< 31)
    let m0 := q * 19#32
    let m1 := bv32Mulh q 19#32
    let sg := m1.sshiftRight 31
    sgDeAdd [a0, a1, a2, a3, a4, a5, a6, a7'] [m0, m1, sg, sg, sg, sg, sg, sg] 0#32
  | _ => []

private theorem sgDePass1_exact (u v : BitVec 32)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) :
    ∀ (ds es : List (BitVec 32)) (acc : BitVec 32),
      ds.length = es.length → acc.toInt.natAbs ≤ 2 ^ 30 →
      let (rs, t0) := sgDePass1 u v ds es acc
      rs.length = ds.length ∧ t0.toInt.natAbs ≤ 2 ^ 30 ∧
      (limbs32Val rs : Int) + 2 ^ (32 * ds.length) * t0.toInt =
        u.toInt * (limbs32Val ds : Int) + v.toInt * (limbs32Val es : Int) + acc.toInt := by
  intro ds
  induction ds with
  | nil =>
    intro es acc hlen hacc
    cases es with
    | nil => simp [sgDePass1, limbs32Val, hacc]
    | cons _ _ => simp at hlen
  | cons di ds ih =>
    intro es acc hlen hacc
    cases es with
    | nil => simp at hlen
    | cons ei es =>
      simp only [sgDePass1]
      have hm := sgMacU_exact u v di ei acc huv hacc
      rcases hmu : sgMacU u v di ei acc with ⟨a5, acc'⟩
      rw [hmu] at hm
      have hrec := ih es acc' (by simpa using hlen) hm.1
      rcases hp : sgDePass1 u v ds es acc' with ⟨rs, t0⟩
      rw [hp] at hrec
      refine ⟨by simp [hrec.1], hrec.2.1, ?_⟩
      simp only [limbs32Val, List.length_cons, Int.natCast_add, Int.natCast_mul,
        show ((2 ^ 32 : Nat) : Int) = 2 ^ 32 from rfl]
      rw [show 32 * (ds.length + 1) = 32 + 32 * ds.length by omega, Int.pow_add]
      have h1 := hm.2
      have h2 := hrec.2.2
      grind

private theorem sgDeAdd_mod_2pow : ∀ (xs ys : List (BitVec 32)) (cin : BitVec 32),
    xs.length = ys.length → cin.toNat ≤ 2 →
    (sgDeAdd xs ys cin).length = xs.length ∧
    (limbs32Val (sgDeAdd xs ys cin) : Int) % (2 ^ (32 * xs.length) : Int) =
      ((limbs32Val xs : Int) + (limbs32Val ys : Int) + (cin.toNat : Int)) %
        (2 ^ (32 * xs.length) : Int) := by
  intro xs
  induction xs with
  | nil =>
    intro ys cin hlen _
    cases ys <;> simp [sgDeAdd, limbs32Val] at hlen ⊢
  | cons x xr ih =>
    intro ys cin hlen hcin
    cases ys with
    | nil => simp at hlen
    | cons y yr =>
      simp only [sgDeAdd]
      have hc1 := bv32_add_carry_eq x y
      have hc2 := bv32_add_carry_eq (x + y) cin
      have hb1 : (if (x + y).ult y then (1#32 : BitVec 32) else 0#32).toNat =
          if (x + y).ult y then 1 else 0 := by split <;> rfl
      have hb2 : (if (x + y + cin).ult cin then (1#32 : BitVec 32) else 0#32).toNat =
          if (x + y + cin).ult cin then 1 else 0 := by split <;> rfl
      let c' : BitVec 32 := (if (x + y).ult y then 1#32 else 0#32) +
        if (x + y + cin).ult cin then 1#32 else 0#32
      have hcSum : c'.toNat =
          (if (x + y).ult y then 1 else 0) + (if (x + y + cin).ult cin then 1 else 0) := by
        rw [BitVec.toNat_add, hb1, hb2]
        split <;> split <;> omega
      have hrec := ih yr c' (by simpa using hlen) (by
        rw [hcSum]
        split <;> split <;> omega)
      refine ⟨by simpa [c'] using hrec.1, ?_⟩
      simp only [limbs32Val, List.length_cons, Int.natCast_add, Int.natCast_mul,
        show ((2 ^ 32 : Nat) : Int) = 2 ^ 32 from rfl]
      rw [show 32 * (xr.length + 1) = 32 + 32 * xr.length by omega, Int.pow_add]
      let N : Int := 2 ^ (32 * xr.length)
      have hstep : ((x + y + cin).toNat : Int) + 2 ^ 32 * (c'.toNat : Int) =
          (x.toNat : Int) + (y.toNat : Int) + (cin.toNat : Int) := by
        rw [hcSum]
        omega
      have hdvd : N ∣ ((limbs32Val (sgDeAdd xr yr c') : Int) -
          ((limbs32Val xr : Int) + (limbs32Val yr : Int) + (c'.toNat : Int))) := by
        apply Int.dvd_of_emod_eq_zero
        rw [Int.sub_emod, hrec.2, Int.sub_self, Int.zero_emod]
      rcases hdvd with ⟨k, hk⟩
      have hdiff : ((x + y + cin).toNat : Int) + 2 ^ 32 * (limbs32Val (sgDeAdd xr yr c') : Int) =
          ((x.toNat : Int) + 2 ^ 32 * (limbs32Val xr : Int) +
            ((y.toNat : Int) + 2 ^ 32 * (limbs32Val yr : Int)) + (cin.toNat : Int)) +
            (2 ^ 32 * N) * k := by
        grind
      rw [hdiff, Int.add_mul_emod_self_left]

/-- Exact correctness of C0's single-pass `b30`-centered `sg_update_de`. -/
theorem sgUpdateDeBv_exact (u v : BitVec 32) (d e : List (BitVec 32))
    (hdLen : d.length = 8) (heLen : e.length = 8)
    (hdBd : sgDeBound (limbs32Val d)) (heBd : sgDeBound (limbs32Val e))
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) :
    (sgUpdateDeBv u v d e).length = 8 ∧
    limbs32Val (sgUpdateDeBv u v d e) =
      (sgUpdateDe u.toInt v.toInt (limbs32Val d) (limbs32Val e)).toNat ∧
    sgDeBound (limbs32Val (sgUpdateDeBv u v d e)) ∧
    ((limbs32Val (sgUpdateDeBv u v d e) : Int) % (p25519 : Int)) =
      (u.toInt * (limbs32Val d : Int) + v.toInt * (limbs32Val e : Int)) % (p25519 : Int) := by
  have hp1 := sgDePass1_exact u v huv d e 0#32 (hdLen.trans heLen.symm) (by decide)
  rcases h1 : sgDePass1 u v d e 0#32 with ⟨aRaw, t0⟩
  rw [h1] at hp1
  rcases aRaw with
    _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try
      simp [hdLen] at hp1
      done
  unfold sgUpdateDeBv
  rw [h1]
  dsimp only
  have hS : (limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] : Int) + 2 ^ 256 * t0.toInt =
      u.toInt * (limbs32Val d : Int) + v.toInt * (limbs32Val e : Int) := by
    have h := hp1.2.2
    rw [hdLen, show (0#32 : BitVec 32).toInt = 0 from rfl, Int.add_zero] at h
    exact h
  have hnoOv := sgUpdateDe_no_overflow_and_preserves_bound u.toInt v.toInt
    (limbs32Val d) (limbs32Val e) hdBd heBd huv
  have h256 := sgUpdateDe_twos_comp_256 u.toInt v.toInt
    (limbs32Val d) (limbs32Val e) hdBd heBd huv
  have hmodP := sgUpdateDe_mod_p25519 u.toInt v.toInt (limbs32Val d) (limbs32Val e)
  have ha7 := a7.isLt
  have hlo7Lt : limbs32Val [a0, a1, a2, a3, a4, a5, a6] < 2 ^ 224 := by
    simpa using X25519_1Bio.limbs32Val_lt_pow [a0, a1, a2, a3, a4, a5, a6]
  have haSplit : limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] =
      limbs32Val [a0, a1, a2, a3, a4, a5, a6] + 2 ^ 224 * a7.toNat := by
    simp [limbs32Val]
    omega
  have ht0_tight : -(7 * 2 ^ 27 + 1 : Int) ≤ t0.toInt ∧ t0.toInt ≤ 7 * 2 ^ 27 := by
    have hlo8 : limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] < 2 ^ 256 := by
      simpa using X25519_1Bio.limbs32Val_lt_pow [a0, a1, a2, a3, a4, a5, a6, a7]
    have hd1 := Nat.mul_le_mul_left u.toInt.natAbs (Nat.le_sub_one_of_lt hdBd)
    have he1 := Nat.mul_le_mul_left v.toInt.natAbs (Nat.le_sub_one_of_lt heBd)
    have huv1 := Nat.mul_le_mul_right (7 * 2 ^ 253 - 1) huv
    have habs1 : (u.toInt * (limbs32Val d : Int)).natAbs = u.toInt.natAbs * limbs32Val d := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    have habs2 : (v.toInt * (limbs32Val e : Int)).natAbs = v.toInt.natAbs * limbs32Val e := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    omega
  have hq0_int : ((t0 <<< 1) ||| (a7.ushiftRight 31)).toInt =
      2 * t0.toInt + ((a7.toNat / 2 ^ 31 : Nat) : Int) := by
    have hsr : (a7.ushiftRight 31).toNat = a7.toNat / 2 ^ 31 := by
      simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
    have hand : (t0 <<< 1) &&& (a7.ushiftRight 31) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
      by_cases h0 : i = 0
      · subst h0
        simp
      · have hpow : 2 ≤ 2 ^ i := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ i)
          omega
        have hdiv0 : (a7.ushiftRight 31).toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
        have hbit : (a7.ushiftRight 31).getLsbD i = false := by
          rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv0]
          rfl
        rw [hbit]
        simp
    have hsh : (t0 <<< 1).toInt = 2 * t0.toInt := by
      have : t0 <<< 1 = t0 + t0 := by grind
      rw [this, BitVec.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]
      omega
    have hsrI : (a7.ushiftRight 31).toInt = (a7.toNat / 2 ^ 31 : Nat) := by
      rw [BitVec.toInt_eq_toNat_cond, hsr]
      split <;> omega
    rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toInt_add, hsh, hsrI,
      Int.bmod_eq_of_le (by omega) (by omega)]
  have hb30_nat : ((a7 <<< 1).ushiftRight 31).toNat = (a7.toNat % 2 ^ 31) / 2 ^ 30 := by
    have h1 : (a7 <<< 1).toNat = (a7.toNat * 2) % 2 ^ 32 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rw [show ((a7 <<< 1).ushiftRight 31).toNat = (a7 <<< 1).toNat / 2 ^ 31 by
      simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow], h1]
    omega
  have haddP_nat : (((a7 <<< 1).ushiftRight 31) ^^^ 1#32).toNat =
      1 - (a7.toNat % 2 ^ 31) / 2 ^ 30 := by
    have hb : (a7 <<< 1).ushiftRight 31 = 0#32 ∨ (a7 <<< 1).ushiftRight 31 = 1#32 := by
      have : ((a7 <<< 1).ushiftRight 31).toNat < 2 := by omega
      rcases (by omega : ((a7 <<< 1).ushiftRight 31).toNat = 0 ∨
          ((a7 <<< 1).ushiftRight 31).toNat = 1) with hz | ho
      · left
        apply BitVec.eq_of_toNat_eq
        exact hz
      · right
        apply BitVec.eq_of_toNat_eq
        exact ho
    rcases hb with hz | ho
    · rw [hz] at hb30_nat ⊢
      have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
      have hx : ((0#32 : BitVec 32) ^^^ 1#32).toNat = 1 := rfl
      rw [h0] at hb30_nat
      rw [hx]
      omega
    · rw [ho] at hb30_nat ⊢
      have h1' : (1#32 : BitVec 32).toNat = 1 := rfl
      have hx : ((1#32 : BitVec 32) ^^^ 1#32).toNat = 0 := rfl
      rw [h1'] at hb30_nat
      rw [hx]
      omega
  have ha7'_nat :
      (((a7 <<< 1).ushiftRight 1) ||| ((((a7 <<< 1).ushiftRight 31) ^^^ 1#32) <<< 31)).toNat =
      a7.toNat % 2 ^ 31 + (1 - (a7.toNat % 2 ^ 31) / 2 ^ 30) * 2 ^ 31 := by
    have hstrip : ((a7 <<< 1).ushiftRight 1).toNat = a7.toNat % 2 ^ 31 := by
      have h1 : (a7 <<< 1).toNat = (a7.toNat * 2) % 2 ^ 32 := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      rw [show ((a7 <<< 1).ushiftRight 1).toNat = (a7 <<< 1).toNat / 2 by
        simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow], h1]
      omega
    have hand :
        ((a7 <<< 1).ushiftRight 1) &&& ((((a7 <<< 1).ushiftRight 31) ^^^ 1#32) <<< 31) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
      by_cases h31 : i < 31
      · simp [h31]
      · have hi31 : i = 31 := by omega
        subst hi31
        have hdiv0 : ((a7 <<< 1).ushiftRight 1).toNat / 2 ^ 31 = 0 := Nat.div_eq_of_lt (by omega)
        have hbit : ((a7 <<< 1).ushiftRight 1).getLsbD 31 = false := by
          rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv0]
          rfl
        rw [hbit]
        simp
    rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add, hstrip,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, haddP_nat]
    omega
  let q := ((t0 <<< 1) ||| (a7.ushiftRight 31)) - (((a7 <<< 1).ushiftRight 31) ^^^ 1#32)
  let a7' := ((a7 <<< 1).ushiftRight 1) ||| ((((a7 <<< 1).ushiftRight 31) ^^^ 1#32) <<< 31)
  have hcentEq : sgUpdateDeCenter u.toInt v.toInt (limbs32Val d) (limbs32Val e) =
      ((limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7'] : Int), q.toInt) := by
    have ha'Split : limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7'] =
        limbs32Val [a0, a1, a2, a3, a4, a5, a6] + 2 ^ 224 * a7'.toNat := by
      simp [limbs32Val]
      omega
    have hq_toInt : q.toInt = 2 * t0.toInt + ((a7.toNat / 2 ^ 31 : Nat) : Int) -
        ((1 - (a7.toNat % 2 ^ 31) / 2 ^ 30 : Nat) : Int) := by
      have haddPI : ((((a7 <<< 1).ushiftRight 31) ^^^ 1#32)).toInt =
          ((1 - (a7.toNat % 2 ^ 31) / 2 ^ 30 : Nat) : Int) := by
        rw [BitVec.toInt_eq_toNat_cond, haddP_nat]
        split <;> omega
      rw [BitVec.toInt_sub, hq0_int, haddPI, Int.bmod_eq_of_le (by omega) (by omega)]
    unfold sgUpdateDeCenter
    rw [← hS, haSplit, ha'Split, ha7'_nat, hq_toInt]
    dsimp only
    have hSdiv : ((limbs32Val [a0, a1, a2, a3, a4, a5, a6] + 2 ^ 224 * a7.toNat : Nat) : Int) +
        2 ^ 256 * t0.toInt =
        2 ^ 255 * (2 * t0.toInt + ((a7.toNat / 2 ^ 31 : Nat) : Int)) +
        (((limbs32Val [a0, a1, a2, a3, a4, a5, a6] +
          2 ^ 224 * (a7.toNat % 2 ^ 31) : Nat) : Int)) := by
      omega
    have hq0eq : (((limbs32Val [a0, a1, a2, a3, a4, a5, a6] + 2 ^ 224 * a7.toNat : Nat) : Int) +
        2 ^ 256 * t0.toInt) / (2 ^ 255 : Int) =
        2 * t0.toInt + ((a7.toNat / 2 ^ 31 : Nat) : Int) := by
      rw [hSdiv]
      omega
    have hreq : (((limbs32Val [a0, a1, a2, a3, a4, a5, a6] + 2 ^ 224 * a7.toNat : Nat) : Int) +
        2 ^ 256 * t0.toInt) % (2 ^ 255 : Int) =
        ((limbs32Val [a0, a1, a2, a3, a4, a5, a6] +
          2 ^ 224 * (a7.toNat % 2 ^ 31) : Nat) : Int) := by
      rw [hSdiv]
      omega
    have hb30eq : ((limbs32Val [a0, a1, a2, a3, a4, a5, a6] +
        2 ^ 224 * (a7.toNat % 2 ^ 31) : Nat) : Int) /
        (2 ^ 254 : Int) = ((a7.toNat % 2 ^ 31 / 2 ^ 30 : Nat) : Int) := by omega
    rw [hq0eq, hreq, hb30eq]
    refine Prod.ext ?_ ?_ <;> omega
  let m0 := q * 19#32
  let m1 := bv32Mulh q 19#32
  let sg := m1.sshiftRight 31
  have hm19 : (limbs32Val [m0, m1, sg, sg, sg, sg, sg, sg] : Int) % (2 ^ 256 : Int) =
      (19 * q.toInt) % (2 ^ 256 : Int) := by
    have hmul : (m0.toNat : Int) + 2 ^ 32 * m1.toInt = q.toInt * 19 := by
      simpa [m0, m1, show (19#32 : BitVec 32).toInt = 19 from rfl] using bv32Mulh_exact q 19#32
    have hsr := bv32_srai31_add_toNat m1
    have hsgCase : sg = 0#32 ∨ sg = 0xffffffff#32 := by
      have := m1.le_toInt
      have := m1.toInt_lt
      have h1 : sg.toInt = if m1.toInt < 0 then -1 else 0 := by
        rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
        split <;> omega
      split at h1
      · right
        apply BitVec.eq_of_toInt_eq
        exact h1
      · left
        apply BitVec.eq_of_toInt_eq
        exact h1
    rcases hsgCase with hsg0 | hsg1
    · have hm1nn : (m1.toNat : Int) = m1.toInt := by
        have h0' : sg.toInt = 0 := by
          rw [hsg0]
          rfl
        rw [h0'] at hsr
        omega
      rw [hsg0]
      simp only [limbs32Val, show (0#32 : BitVec 32).toNat = 0 from rfl,
        Nat.mul_zero, Nat.add_zero, Int.natCast_add, Int.natCast_mul,
        show ((2 ^ 32 : Nat) : Int) = 2 ^ 32 from rfl]
      rw [hm1nn]
      have : (m0.toNat : Int) + 2 ^ 32 * m1.toInt = 19 * q.toInt := by omega
      rw [this]
    · have hm1neg : (m1.toNat : Int) = m1.toInt + 2 ^ 32 := by
        have h1' : sg.toInt = -1 := by
          rw [hsg1]
          rfl
        rw [h1'] at hsr
        omega
      rw [hsg1]
      simp only [limbs32Val, show (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 from rfl,
        Int.natCast_add, Int.natCast_mul, show ((2 ^ 32 : Nat) : Int) = 2 ^ 32 from rfl,
        Int.natCast_zero]
      have hrew : (m0.toNat : Int) + 2 ^ 32 * ((m1.toNat : Int) + 2 ^ 32 * ((2 ^ 32 - 1 : Nat) +
          2 ^ 32 * ((2 ^ 32 - 1 : Nat) + 2 ^ 32 * ((2 ^ 32 - 1 : Nat) +
          2 ^ 32 * ((2 ^ 32 - 1 : Nat) + 2 ^ 32 * ((2 ^ 32 - 1 : Nat) +
          2 ^ 32 * ((2 ^ 32 - 1 : Nat) + 2 ^ 32 * 0))))))) =
          19 * q.toInt + 2 ^ 256 * 1 := by
        omega
      rw [hrew, Int.add_mul_emod_self_left]
  have hadd := sgDeAdd_mod_2pow [a0, a1, a2, a3, a4, a5, a6, a7']
    [m0, m1, sg, sg, sg, sg, sg, sg] 0#32 rfl (by decide)
  rw [hcentEq] at h256
  dsimp only at h256
  have hresLt : limbs32Val (sgDeAdd [a0, a1, a2, a3, a4, a5, a6, a7']
      [m0, m1, sg, sg, sg, sg, sg, sg] 0#32) < 2 ^ 256 := by
    simpa [hadd.1] using X25519_1Bio.limbs32Val_lt_pow
      (sgDeAdd [a0, a1, a2, a3, a4, a5, a6, a7'] [m0, m1, sg, sg, sg, sg, sg, sg] 0#32)
  have hvalInt : (limbs32Val (sgDeAdd [a0, a1, a2, a3, a4, a5, a6, a7']
      [m0, m1, sg, sg, sg, sg, sg, sg] 0#32) : Int) =
      sgUpdateDe u.toInt v.toInt (limbs32Val d) (limbs32Val e) := by
    have hmod : (limbs32Val (sgDeAdd [a0, a1, a2, a3, a4, a5, a6, a7']
        [m0, m1, sg, sg, sg, sg, sg, sg] 0#32) : Int) % (2 ^ 256 : Int) =
        ((limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7'] : Int) +
          (limbs32Val [m0, m1, sg, sg, sg, sg, sg, sg] : Int)) % (2 ^ 256 : Int) := by
      simpa only [List.length_cons, List.length_nil, show (0#32 : BitVec 32).toNat = 0 from rfl,
        Int.natCast_zero, Int.add_zero] using hadd.2
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hresLt), Int.add_emod, hm19,
      ← Int.add_emod] at hmod
    rw [hmod]
    simpa [Int.mul_comm] using h256
  have hvalNat : limbs32Val (sgDeAdd [a0, a1, a2, a3, a4, a5, a6, a7']
      [m0, m1, sg, sg, sg, sg, sg, sg] 0#32) =
      (sgUpdateDe u.toInt v.toInt (limbs32Val d) (limbs32Val e)).toNat := by
    omega
  refine ⟨hadd.1, hvalNat, ?_, ?_⟩
  · rw [hvalNat]
    exact hnoOv.2.2
  · rw [hvalInt]
    exact hmodP

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
