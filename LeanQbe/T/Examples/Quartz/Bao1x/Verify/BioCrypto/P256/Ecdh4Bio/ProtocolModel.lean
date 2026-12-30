/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.ObsTrace
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.PrecompMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SafeGcdBoundsP256
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SwarDivstepMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.P256GenOrder
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.FpField

/-!
# Zero-Kraken-TCB Exact Word-Level 10-Stage Protocol Model (`Ecdh4Bio.ProtocolModel`)

Pure `Nat` / `BitVec 32` deterministic model of every lazy `[0, 2^256)` field element,
helper-multiplication stream, and SafeGCD batch exchanged across all 4 Baochip-1x BIO cores
in `p256_ecdh_4core_c{0,1,2,3}` (ZERO `Kraken.RISCV.*` imports):
1. Exact lazy field operators (`ecdh4Add`, `ecdh4Sub`, `ecdh4Dbl`, `ecdh4Mul`, `ecdh4Sqr`,
   `ecdh4Freeze`, `ecdh4Cneg`) matching the verified firmware subroutines bit-for-bit.
2. Complete 10-stage protocol record `ecdh4Model k px py` recording every FIFO message across
   all 470 epoch blocks.
3. Unconditional homomorphism theorem `ecdh4Model_out_eq_expected` connecting `ecdh4Model`
   directly to `FiatCrypto.P256Ecc.p256ScalarMul` (`ecdh4ExpectedOutWords`), plus Diffie-Hellman
   commutativity `ecdh4_dh_symmetry` and concrete generator non-vacuity witness.
-/

set_option autoImplicit false
set_option maxRecDepth 2048

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0 (IsPrime)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. Exact Lazy Montgomery Operators & Word-Stream Helpers -/

section FieldArith
set_option exponentiation.threshold 600

/-- Unique `-p256⁻¹ mod 2^256` used by `.Lmont_red8_lazy`. -/
def ecdh4NegInv256 : Nat :=
  0xffffffff00000002000000000000000000000001000000000000000000000001

/-- Exact deterministic `[0, 2^256)` output of `.Lmont_red8_lazy` on 512-bit product `T`. -/
def ecdh4MontRedVal (T : Nat) : Nat :=
  let M := (T * ecdh4NegInv256) % 2 ^ 256
  let U := (T + M * p256) / 2 ^ 256
  (U % 2 ^ 256 + (U / 2 ^ 256) * p256Delta) % 2 ^ 256

/-- Constant `R = 2^256 mod p256` (`const_r_mod_p`). -/
def ecdh4R : Nat := p256Delta

/-- Constant `R² = 2^512 mod p256` (`const_r2_mod_p`). -/
def ecdh4R2 : Nat :=
  0x00000004fffffffdfffffffffffffffefffffffbffffffff0000000000000003

def ecdh4Add (a b : Nat) : Nat := feLazyAdd a b
def ecdh4Sub (a b : Nat) : Nat := feLazySub a b
def ecdh4Dbl (a : Nat) : Nat := feLazyAdd a a
def ecdh4Mul (a b : Nat) : Nat := ecdh4MontRedVal (a * b)
def ecdh4Sqr (a : Nat) : Nat := ecdh4MontRedVal (a * a)
def ecdh4Freeze (a : Nat) : Nat := a % p256
def ecdh4Cneg (a : Nat) (neg : Bool) : Nat := if neg then p256 - a else a

/-- 8-word little-endian 32-bit encoding of a 256-bit natural number. -/
def w8OfNat (x : Nat) : List (BitVec 32) := ecdh4NatToWords32 8 x

/-- Extract the `i`-th 32-bit limb (`i ∈ 0..7`) of natural number `x`. -/
def limb32 (x i : Nat) : BitVec 32 := BitVec.ofNat 32 (x / 2 ^ (32 * i))

/-- Exact 12-word `fe_mul2_helper` response stream for `fe_mul2(a, b)`. -/
def mul2HWords (a b : Nat) : List (BitVec 32) :=
  ecdh4NatToWords32 12 ((a / 2 ^ 128) * b)

theorem ecdh4MontRedVal_lt (T : Nat) : ecdh4MontRedVal T < 2 ^ 256 :=
  Nat.mod_lt _ (by decide)

theorem ecdh4Add_lt (a b : Nat) : ecdh4Add a b < 2 ^ 256 :=
  Nat.mod_lt _ (by decide)

theorem ecdh4Sub_lt (a b : Nat) : ecdh4Sub a b < 2 ^ 256 :=
  Nat.mod_lt _ (by decide)

theorem ecdh4Dbl_lt (a : Nat) : ecdh4Dbl a < 2 ^ 256 :=
  Nat.mod_lt _ (by decide)

theorem ecdh4Mul_lt (a b : Nat) : ecdh4Mul a b < 2 ^ 256 :=
  ecdh4MontRedVal_lt _

theorem ecdh4Sqr_lt (a : Nat) : ecdh4Sqr a < 2 ^ 256 :=
  ecdh4MontRedVal_lt _

theorem ecdh4Freeze_lt (a : Nat) : ecdh4Freeze a < p256 :=
  Nat.mod_lt _ p256_pos

private theorem p256_lt_pow256 : p256 < 2 ^ 256 := by decide
private theorem zero_lt_pow256 : 0 < 2 ^ 256 := by decide

theorem ecdh4Freeze_lt_pow (a : Nat) : ecdh4Freeze a < 2 ^ 256 :=
  Nat.lt_trans (ecdh4Freeze_lt a) p256_lt_pow256

theorem ecdh4Cneg_lt_pow {a : Nat} (ha : a ≤ p256) (neg : Bool) : ecdh4Cneg a neg < 2 ^ 256 := by
  have hp : p256 < 2 ^ 256 := p256_lt_pow256
  unfold ecdh4Cneg
  split <;> omega

theorem ecdh4R_lt : ecdh4R < 2 ^ 256 := by decide
theorem ecdh4R2_lt : ecdh4R2 < 2 ^ 256 := by decide

theorem ecdh4R_mod : ecdh4R % p256 = toMont 1 := by decide
theorem ecdh4R2_mod : ecdh4R2 % p256 = (2 ^ 512) % p256 := by decide

theorem ecdh4MontRedVal_mod {T : Nat} (hT : T ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1)) :
    (ecdh4MontRedVal T * 2 ^ 256) % p256 = T % p256 := by
  have hinv : (p256 * ecdh4NegInv256 + 1) % 2 ^ 256 = 0 := by decide
  let M := (T * ecdh4NegInv256) % 2 ^ 256
  have hMlt : M < 2 ^ 256 := Nat.mod_lt _ (by decide)
  have hdvd : (T + M * p256) % 2 ^ 256 = 0 := by
    have h1 : (T + M * p256) % 2 ^ 256 = (T + (T * ecdh4NegInv256) * p256) % 2 ^ 256 := by
      rw [Nat.add_mod, Nat.mul_mod M p256, show M % 2 ^ 256 = (T * ecdh4NegInv256) % 2 ^ 256 from
        Nat.mod_mod _ _, ← Nat.mul_mod, ← Nat.add_mod]
    have h2 : T + (T * ecdh4NegInv256) * p256 = T * (p256 * ecdh4NegInv256 + 1) := by grind
    rw [h1, h2, Nat.mul_mod, hinv, Nat.mul_zero]
  let U := (T + M * p256) / 2 ^ 256
  have hUeq : 2 ^ 256 * U = T + M * p256 := by
    have h := Nat.div_add_mod (T + M * p256) (2 ^ 256)
    rw [hdvd, Nat.add_zero] at h
    exact h
  have hMbound : M * p256 ≤ (2 ^ 256 - 1) * p256 := Nat.mul_le_mul_right p256 (by omega)
  have hmax : (2 ^ 256 - 1) * (2 ^ 256 - 1) + (2 ^ 256 - 1) * p256 <
      2 ^ 256 * (2 ^ 256 + p256) := by
    have h1 : (2 ^ 256 - 1) * (2 ^ 256 - 1) < 2 ^ 256 * 2 ^ 256 :=
      Nat.mul_lt_mul'' (by decide) (by decide)
    have h2 : (2 ^ 256 - 1) * p256 < 2 ^ 256 * p256 :=
      Nat.mul_lt_mul_of_pos_right (by decide) p256_pos
    have h3 : 2 ^ 256 * 2 ^ 256 + 2 ^ 256 * p256 = 2 ^ 256 * (2 ^ 256 + p256) :=
      (Nat.mul_add ..).symm
    omega
  have hUbound : U < 2 ^ 256 + p256 := by
    have : 2 ^ 256 * U < 2 ^ 256 * (2 ^ 256 + p256) := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hdel : p256 + p256Delta = 2 ^ 256 := p256_add_delta
  have hUdivLe : U / 2 ^ 256 ≤ 1 := by
    have hp : p256 < 2 ^ 256 := by decide
    omega
  have hnoWrap : U % 2 ^ 256 + (U / 2 ^ 256) * p256Delta < 2 ^ 256 := by
    have hmod := Nat.div_add_mod U (2 ^ 256)
    rcases (by omega : U / 2 ^ 256 = 0 ∨ U / 2 ^ 256 = 1) with h0 | h1
    · rw [h0]
      have := Nat.mod_lt U (by decide : 0 < 2 ^ 256)
      omega
    · rw [h1] at hmod ⊢
      omega
  have houtEq : ecdh4MontRedVal T = U % 2 ^ 256 + (U / 2 ^ 256) * p256Delta := by
    unfold ecdh4MontRedVal
    exact Nat.mod_eq_of_lt hnoWrap
  have hmul : (U / 2 ^ 256) * p256 + (U / 2 ^ 256) * p256Delta = (U / 2 ^ 256) * 2 ^ 256 := by
    rw [← Nat.mul_add, hdel]
  have h1 : ecdh4MontRedVal T + (U / 2 ^ 256) * p256 = U := by
    have hdm := Nat.div_add_mod U (2 ^ 256)
    rw [houtEq]
    omega
  have h2 : ecdh4MontRedVal T * 2 ^ 256 + ((U / 2 ^ 256) * 2 ^ 256) * p256 = T + M * p256 := by
    calc ecdh4MontRedVal T * 2 ^ 256 + ((U / 2 ^ 256) * 2 ^ 256) * p256
        = ecdh4MontRedVal T * 2 ^ 256 + ((U / 2 ^ 256) * p256) * 2 ^ 256 := by
            rw [Nat.mul_right_comm (U / 2 ^ 256) (2 ^ 256) p256]
      _ = (ecdh4MontRedVal T + (U / 2 ^ 256) * p256) * 2 ^ 256 := (Nat.add_mul ..).symm
      _ = 2 ^ 256 * U := by rw [h1, Nat.mul_comm]
      _ = T + M * p256 := hUeq
  have hm := congrArg (· % p256) h2
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at hm
  exact hm

theorem ecdh4Mul_mod {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    ecdh4Mul a b % p256 = montMul a b := by
  have hT : a * b ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hcong := ecdh4MontRedVal_mod hT
  unfold ecdh4Mul montMul LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath.p256MontMul
  have hR : (p256RInv * 2 ^ 256) % p256 = 1 := by decide
  have h1 : (ecdh4MontRedVal (a * b) * 2 ^ 256 * p256RInv) % p256 = (a * b * p256RInv) % p256 := by
    rw [Nat.mul_mod, hcong, ← Nat.mul_mod]
  have h2 : (ecdh4MontRedVal (a * b) * (2 ^ 256 * p256RInv)) % p256 =
      ecdh4MontRedVal (a * b) % p256 := by
    rw [Nat.mul_mod, Nat.mul_comm (2 ^ 256) p256RInv, hR, Nat.mul_one, Nat.mod_mod]
  rw [Nat.mul_assoc] at h1
  rw [← h2, h1]

theorem ecdh4Sqr_mod {a : Nat} (ha : a < 2 ^ 256) :
    ecdh4Sqr a % p256 = montSqr a :=
  ecdh4Mul_mod ha ha

theorem ecdh4Mul_toMont {a b x y : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256)
    (hax : a % p256 = toMont x) (hby : b % p256 = toMont y) :
    ecdh4Mul a b % p256 = toMont (fpMul x y) := by
  rw [ecdh4Mul_mod ha hb]
  have hf : Fp.ofNat (montMul a b) = Fp.ofNat (toMont (fpMul x y)) := by
    have hmul : ∀ u v, Fp.ofNat (u * v) = Fp.ofNat u * Fp.ofNat v := fun u v =>
      Fp.ext (by simp [Fp.val_mul, Fp.val_ofNat, Nat.mul_mod])
    have hR : Fp.ofNat p256R * Fp.ofNat p256RInv = 1 := by
      rw [← hmul]
      exact Fp.ofNat_eq_iff.mpr (by decide)
    have haF : Fp.ofNat a = Fp.ofNat x * Fp.ofNat p256R := by
      rw [← hmul]
      exact Fp.ofNat_eq_iff.mpr hax
    have hbF : Fp.ofNat b = Fp.ofNat y * Fp.ofNat p256R := by
      rw [← hmul]
      exact Fp.ofNat_eq_iff.mpr hby
    have hL : Fp.ofNat (montMul a b) = Fp.ofNat a * Fp.ofNat b * Fp.ofNat p256RInv := by
      rw [← hmul, ← hmul]
      exact Fp.ofNat_eq_iff.mpr (Nat.mod_mod _ _)
    have hRt : Fp.ofNat (toMont (fpMul x y)) = Fp.ofNat x * Fp.ofNat y * Fp.ofNat p256R := by
      rw [← Fp.ofNat_fpMul, ← hmul]
      exact Fp.ofNat_eq_iff.mpr (Nat.mod_mod _ _)
    rw [hL, hRt, haF, hbF]
    grobner
  have hm := Fp.ofNat_eq_iff.mp hf
  have hmlt : montMul a b < p256 := by
    unfold montMul LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath.p256MontMul
    exact Nat.mod_lt _ p256_pos
  rwa [Nat.mod_eq_of_lt hmlt, Nat.mod_eq_of_lt (toMont_lt _)] at hm

theorem ecdh4Sqr_toMont {a x : Nat} (ha : a < 2 ^ 256) (hax : a % p256 = toMont x) :
    ecdh4Sqr a % p256 = toMont (fpSqr x) :=
  ecdh4Mul_toMont ha ha hax hax

theorem ecdh4ToMont_mulR2 {a : Nat} (ha : a < 2 ^ 256) :
    ecdh4Mul a ecdh4R2 % p256 = toMont a := by
  rw [ecdh4Mul_mod ha ecdh4R2_lt]
  unfold montMul LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath.p256MontMul toMont
  have hR2 : (ecdh4R2 * p256RInv) % p256 = p256R % p256 := by decide
  rw [Nat.mul_assoc, Nat.mul_mod a, hR2, ← Nat.mul_mod]

theorem ecdh4Add_toMont {a b x y : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256)
    (hax : a % p256 = toMont x) (hby : b % p256 = toMont y) :
    ecdh4Add a b % p256 = toMont (fpAdd x y) := by
  rw [ecdh4Add, (feLazyAdd_spec ha hb).2.2.2, Nat.add_mod, hax, hby]
  unfold toMont fpAdd
  rw [← Nat.add_mod, ← Nat.add_mul, Nat.mul_mod ((x + y) % p256), Nat.mod_mod, ← Nat.mul_mod]

theorem ecdh4Dbl_toMont {a x : Nat} (ha : a < 2 ^ 256) (hax : a % p256 = toMont x) :
    ecdh4Dbl a % p256 = toMont (fpAdd x x) :=
  ecdh4Add_toMont ha ha hax hax

theorem ecdh4Sub_toMont {a b x y : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256)
    (hax : a % p256 = toMont x) (hby : b % p256 = toMont y) :
    ecdh4Sub a b % p256 = toMont (fpSub x y) := by
  have hI := (feLazySub_spec ha hb).2.2.2
  have hEq : Fp.ofNat (ecdh4Sub a b) = Fp.ofNat (toMont (fpSub x y)) := by
    have hmul : ∀ u v, Fp.ofNat (u * v) = Fp.ofNat u * Fp.ofNat v := fun u v =>
      Fp.ext (by simp [Fp.val_mul, Fp.val_ofNat, Nat.mul_mod])
    have haF : Fp.ofNat a = Fp.ofNat x * Fp.ofNat p256R := by
      rw [← hmul]; exact Fp.ofNat_eq_iff.mpr hax
    have hbF : Fp.ofNat b = Fp.ofNat y * Fp.ofNat p256R := by
      rw [← hmul]; exact Fp.ofNat_eq_iff.mpr hby
    have hL : Fp.ofNat (ecdh4Sub a b) = Fp.ofNat a - Fp.ofNat b := by
      apply Fp.ext
      rw [Fp.val_ofNat, Fp.val_sub, Fp.val_ofNat, Fp.val_ofNat]
      unfold fpSub ecdh4Sub
      have h1 : b % p256 < p256 := Nat.mod_lt _ p256_pos
      have h2 : (((a % p256 + p256 - b % p256) % p256 : Nat) : Int) =
          ((a : Int) - (b : Int)) % (p256 : Int) := by
        have hc : ((a % p256 + p256 - b % p256 : Nat) : Int) =
            ((a % p256 : Nat) - (b % p256 : Nat)) + (p256 : Int) := by omega
        rw [Int.natCast_emod, hc, Int.add_emod_right, Int.sub_emod, Int.natCast_emod,
          Int.natCast_emod, Int.emod_emod, Int.emod_emod, ← Int.sub_emod]
      have h3 : ((feLazySub a b % p256 : Nat) : Int) =
        ((feLazySub a b : Nat) : Int) % (p256 : Int) :=
        Int.natCast_emod ..
      have h4 : ((feLazySub a b % p256 : Nat) : Int) =
          (((a % p256 + p256 - b % p256) % p256 : Nat) : Int) := by rw [h3, hI, h2]
      rw [Nat.mod_mod, Nat.mod_mod, ← Nat.add_sub_assoc (Nat.le_of_lt h1)]
      exact Int.ofNat_inj.mp h4
    have hRt : Fp.ofNat (toMont (fpSub x y)) = (Fp.ofNat x - Fp.ofNat y) * Fp.ofNat p256R := by
      rw [← Fp.ofNat_fpSub, ← hmul]
      exact Fp.ofNat_eq_iff.mpr (Nat.mod_mod _ _)
    rw [hL, hRt, haF, hbF]
    grobner
  have hm := Fp.ofNat_eq_iff.mp hEq
  rwa [Nat.mod_eq_of_lt (toMont_lt _)] at hm

theorem ecdh4Cneg_toMont {a x : Nat} (ha : a < p256) (hax : a % p256 = toMont x) (neg : Bool) :
    ecdh4Cneg a neg % p256 = toMont (if neg then fpSub 0 x else x) := by
  cases neg
  · simpa [ecdh4Cneg] using hax
  · simp only [ecdh4Cneg, ↓reduceIte]
    have haEq : a = toMont x := by rwa [Nat.mod_eq_of_lt ha] at hax
    have h0 : (0 : Nat) < 2 ^ 256 := by decide
    have hsub := ecdh4Sub_toMont h0 (Nat.lt_trans ha (by decide)) (by decide : 0 % p256 = toMont 0)
      hax
    have hI := (feLazySub_spec h0 (Nat.lt_trans ha (by decide))).2.2.2
    have hI2 : ((p256 - a : Nat) : Int) % (p256 : Int) =
        ((ecdh4Sub 0 a : Nat) : Int) % (p256 : Int) := by
      unfold ecdh4Sub
      rw [hI]
      have hcast : ((p256 - a : Nat) : Int) = (p256 : Int) - (a : Int) := by omega
      rw [hcast]
      simp
    have hN : (p256 - a) % p256 = ecdh4Sub 0 a % p256 := by exact_mod_cast hI2
    exact hN.trans hsub

private theorem zero_mod_toMont : 0 % p256 = toMont 0 := by decide

end FieldArith

/-! ## 2. SafeGCD 20-Batch Correspondence (`mDivstep2N` ↔ `divstep2Iter`) -/

private theorem divstepMat_mul_assoc (A B C : DivstepMat) :
    A.mul (B.mul C) = (A.mul B).mul C := by
  rcases A with ⟨u1, v1, q1, r1⟩
  rcases B with ⟨u2, v2, q2, r2⟩
  rcases C with ⟨u3, v3, q3, r3⟩
  simp only [DivstepMat.mul, DivstepMat.mk.injEq]
  refine ⟨by simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]; omega,
    by simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]; omega,
    by simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]; omega,
    by simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]; omega⟩

private theorem byDivstep2Step_eq (d f g : Int) (A : SwarMat) :
    let (d1, f1, g1) := divstep2Spec d f g
    let m0 := divstep2MatStep d f g
    byDivstep2Step ⟨d, f, g, A⟩ = ⟨d1, f1, g1, (⟨m0.u, m0.v, m0.q, m0.r⟩ : SwarMat).mul A⟩ := by
  rcases A with ⟨au, av, aq, ar⟩
  by_cases hg : g % 2 = 1
  · by_cases hd : 0 < d
    · have h1 : divstep2Spec d f g = (2 - d, g, (g - f) / 2) := by
        unfold divstep2Spec
        rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hd, hg⟩ h)]
      have h2 : divstep2MatStep d f g = ⟨0, 2, -1, 1⟩ := by
        unfold divstep2MatStep
        rw [ite_eq_left_iff.mpr (fun h => absurd hg h), ite_eq_left_iff.mpr (fun h => absurd hd h)]
      have h3 : byDivstep2Step ⟨d, f, g, ⟨au, av, aq, ar⟩⟩ =
          ⟨2 - d, g, (g - f) / 2, ⟨2 * aq, 2 * ar, aq - au, ar - av⟩⟩ := by
        unfold byDivstep2Step
        dsimp only
        rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hd, by omega⟩ h)]
      rw [h1, h2, h3]
      dsimp only [SwarMat.mul]
      congr 1
      simp only [SwarMat.mk.injEq]
      exact ⟨by omega, by omega, by omega, by omega⟩
    · have h1 : divstep2Spec d f g = (d + 2, f, (g + f) / 2) := by
        unfold divstep2Spec
        rw [ite_eq_right_iff.mpr (fun h => absurd h.1 hd), hg, Int.one_mul]
      have h2 : divstep2MatStep d f g = ⟨2, 0, 1, 1⟩ := by
        unfold divstep2MatStep
        rw [ite_eq_left_iff.mpr (fun h => absurd hg h), ite_eq_right_iff.mpr (fun h => absurd h hd)]
      have h3 : byDivstep2Step ⟨d, f, g, ⟨au, av, aq, ar⟩⟩ =
          ⟨d + 2, f, (g + f) / 2, ⟨2 * au, 2 * av, aq + au, ar + av⟩⟩ := by
        unfold byDivstep2Step
        dsimp only
        rw [ite_eq_right_iff.mpr (fun h => absurd h.1 hd),
          ite_eq_left_iff.mpr (fun h => absurd (by omega) h)]
      rw [h1, h2, h3]
      dsimp only [SwarMat.mul]
      congr 1
      simp only [SwarMat.mk.injEq]
      exact ⟨by omega, by omega, by omega, by omega⟩
  · have hg0 : g % 2 = 0 := by omega
    have h1 : divstep2Spec d f g = (d + 2, f, g / 2) := by
      unfold divstep2Spec
      rw [ite_eq_right_iff.mpr (fun h => absurd h.2 hg), hg0, Int.zero_mul, Int.add_zero]
    have h2 : divstep2MatStep d f g = ⟨2, 0, 0, 1⟩ := by
      unfold divstep2MatStep
      rw [ite_eq_right_iff.mpr (fun h => absurd h hg)]
    have h3 : byDivstep2Step ⟨d, f, g, ⟨au, av, aq, ar⟩⟩ =
        ⟨d + 2, f, g / 2, ⟨2 * au, 2 * av, aq, ar⟩⟩ := by
      unfold byDivstep2Step
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h => absurd hg0 h.2),
        ite_eq_right_iff.mpr (fun h => absurd hg0 h)]
    rw [h1, h2, h3]
    dsimp only [SwarMat.mul]
    congr 1
    simp only [SwarMat.mk.injEq]
    exact ⟨by omega, by omega, by omega, by omega⟩

theorem byDivstep2N_eq_divstep2Iter (k : Nat) (d f g : Int) :
    let s := byDivstep2N k ⟨d, f, g, SwarMat.id⟩
    divstep2Iter k d f g = (s.m, s.f, s.g, ⟨s.mat.u, s.mat.v, s.mat.q, s.mat.r⟩) := by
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
      change let (d, f, g, m) := divstep2Iter (n + 1) d0 f0 g0
        let (d', f', g') := divstep2Spec d f g
        (d', f', g', (divstep2MatStep d f g).mul m) =
        let (d, f, g, m) := divstep2Iter n d1 f1 g1
        let (d', f', g') := divstep2Spec d f g
        (d', f', g', ((divstep2MatStep d f g).mul m).mul (divstep2MatStep d0 f0 g0))
      rw [h1, hit]
      dsimp only
      rcases hsp : divstep2Spec dn fn gn with ⟨d', f', g'⟩
      simp only [Prod.mk.injEq, true_and]
      exact divstepMat_mul_assoc _ _ _
  have hgen : ∀ (k : Nat) (d f g : Int) (A : SwarMat) (B : DivstepMat),
      A.u = B.u → A.v = B.v → A.q = B.q → A.r = B.r →
      let s := byDivstep2N k ⟨d, f, g, A⟩
      let (dk, fk, gk, m) := divstep2Iter k d f g
      let m' := m.mul B
      s.m = dk ∧ s.f = fk ∧ s.g = gk ∧
      s.mat.u = m'.u ∧ s.mat.v = m'.v ∧ s.mat.q = m'.q ∧ s.mat.r = m'.r := by
    intro k
    induction k with
    | zero =>
      intro d f g A B hu hv hq hr
      simp [byDivstep2N, divstep2Iter, DivstepMat.mul, DivstepMat.id, hu, hv, hq, hr]
    | succ k ih =>
      intro d f g A B hu hv hq hr
      have hf := hfront k d f g
      rcases hs0 : divstep2Spec d f g with ⟨d1, f1, g1⟩
      rw [hs0] at hf
      dsimp only at hf
      rcases hit : divstep2Iter k d1 f1 g1 with ⟨dk, fk, gk, mk⟩
      rw [hit] at hf
      dsimp only at hf
      have hstep := byDivstep2Step_eq d f g A
      rw [hs0] at hstep
      dsimp only at hstep
      dsimp only [byDivstep2N]
      rw [hstep, hf]
      have hmat : ((⟨(divstep2MatStep d f g).u, (divstep2MatStep d f g).v,
          (divstep2MatStep d f g).q, (divstep2MatStep d f g).r⟩ : SwarMat).mul A) =
          ⟨((divstep2MatStep d f g).mul B).u, ((divstep2MatStep d f g).mul B).v,
           ((divstep2MatStep d f g).mul B).q, ((divstep2MatStep d f g).mul B).r⟩ := by
        simp [SwarMat.mul, DivstepMat.mul, hu, hv, hq, hr]
      have hrec := ih d1 f1 g1 _ ((divstep2MatStep d f g).mul B)
        (congrArg SwarMat.u hmat) (congrArg SwarMat.v hmat)
        (congrArg SwarMat.q hmat) (congrArg SwarMat.r hmat)
      rw [hit] at hrec
      dsimp only at hrec ⊢
      rcases hrec with ⟨hm, hff, hgg, hu', hv', hq', hr'⟩
      have hassoc := divstepMat_mul_assoc mk (divstep2MatStep d f g) B
      exact ⟨hm, hff, hgg, hu'.trans (congrArg DivstepMat.u hassoc),
        hv'.trans (congrArg DivstepMat.v hassoc),
        hq'.trans (congrArg DivstepMat.q hassoc),
        hr'.trans (congrArg DivstepMat.r hassoc)⟩
  have h0 := hgen k d f g SwarMat.id DivstepMat.id rfl rfl rfl rfl
  rcases hit : divstep2Iter k d f g with ⟨dk, fk, gk, mk⟩
  rw [hit] at h0
  dsimp only [DivstepMat.mul, DivstepMat.id] at h0
  rcases h0 with ⟨hm, hff, hgg, hu, hv, hq, hr⟩
  cases mk
  simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add] at hu hv hq hr
  simp only [Prod.mk.injEq, DivstepMat.mk.injEq]
  exact ⟨hm.symm, hff.symm, hgg.symm, hu.symm, hv.symm, hq.symm, hr.symm⟩

/-- Exact single SafeGCD 30-step batch trace between C1 and C2. -/
structure Ecdh4SgBatch where
  mIn   : Int
  fIn   : Int
  gIn   : Int
  mOut  : Int
  fOut  : Int
  gOut  : Int
  u     : BitVec 32
  v     : BitVec 32
  q     : BitVec 32
  r     : BitVec 32
  f0Out : BitVec 32
  g0Out : BitVec 32

/-- Exact 20-batch SafeGCD run on lazy input `zRaw < 2^256` with `e0 ∈ {constE0Mont, constE0Fin}`.
-/
structure Ecdh4SgRun where
  zFr      : Nat
  g0Init   : BitVec 32
  batches  : Nat → Ecdh4SgBatch
  fFinal   : Int
  fSignW   : BitVec 32
  dOut     : Nat

/-- Cumulative `30 * b`-step `mDivstep2N` state starting from `(-1, p256, zFr)`. -/
@[irreducible] def sgStateAt (zFr : Nat) (b : Nat) : DivstepState :=
  mDivstep2N (30 * b) ⟨-1, (p256 : Int), (zFr : Int), SwarMat.id⟩

theorem sgStateAt_zero (zFr : Nat) :
    sgStateAt zFr 0 = ⟨-1, (p256 : Int), (zFr : Int), SwarMat.id⟩ := by
  unfold sgStateAt
  rfl

/-- Generalized `b`-batch SafeGCD run model (keeps `b` symbolic so `dOut` projection never unfolds
`mDivstep2N 600`!). -/
def mkSgRunAux (nBatches zRaw e0 : Nat) : Ecdh4SgRun :=
  let zFr := ecdh4Freeze zRaw
  let sEnd := sgStateAt zFr nBatches
  let dOut := ((sEnd.f * sEnd.mat.v * (e0 : Int)).emod (p256 : Int)).toNat
  { zFr := zFr
    g0Init := limb32 zFr 0
    batches := fun b =>
      let sb := sgStateAt zFr b
      let s30 := mDivstep2N 30 ⟨sb.m, sb.f, sb.g, SwarMat.id⟩
      { mIn := sb.m, fIn := sb.f, gIn := sb.g,
        mOut := s30.m, fOut := s30.f, gOut := s30.g,
        u := BitVec.ofInt 32 s30.mat.u, v := BitVec.ofInt 32 s30.mat.v,
        q := BitVec.ofInt 32 s30.mat.q, r := BitVec.ofInt 32 s30.mat.r,
        f0Out := BitVec.ofInt 32 s30.f, g0Out := BitVec.ofInt 32 s30.g }
    fFinal := sEnd.f
    fSignW := if sEnd.f < 0 then 0xffffffff#32 else 0#32
    dOut := dOut }

/-- Exact SafeGCD run model matching `safegcd_fg_c1` and `safegcd_de_c2` bit-for-bit. -/
def mkSgRun (zRaw e0 : Nat) : Ecdh4SgRun := mkSgRunAux 20 zRaw e0

theorem mkSgRunAux_dOut (b zRaw e0 : Nat) :
    (mkSgRunAux b zRaw e0).dOut =
      (((sgStateAt (ecdh4Freeze zRaw) b).f * (sgStateAt (ecdh4Freeze zRaw) b).mat.v *
        (e0 : Int)).emod (p256 : Int)).toNat := rfl

theorem mkSgRun_dOut (zRaw e0 : Nat) :
    (mkSgRun zRaw e0).dOut =
      (((sgStateAt (ecdh4Freeze zRaw) 20).f * (sgStateAt (ecdh4Freeze zRaw) 20).mat.v *
        (e0 : Int)).emod (p256 : Int)).toNat := mkSgRunAux_dOut 20 zRaw e0

theorem sgStateAt_succ (zFr b : Nat) :
    let sb := sgStateAt zFr b
    let s30 := mDivstep2N 30 ⟨sb.m, sb.f, sb.g, SwarMat.id⟩
    sgStateAt zFr (b + 1) = ⟨s30.m, s30.f, s30.g, s30.mat.mul sb.mat⟩ := by
  unfold sgStateAt
  rw [show 30 * (b + 1) = 30 * b + 30 by omega]
  exact mDivstep2N_compose (30 * b) 30 (-1) (p256 : Int) (zFr : Int)

theorem sgStateAt_to_divstep2Iter (zFr b : Nat) :
    let s := sgStateAt zFr b
    divstep2Iter (30 * b) 1 (p256 : Int) (zFr : Int) =
      (-(2 * s.m + 1), s.f, s.g, ⟨s.mat.u, s.mat.v, s.mat.q, s.mat.r⟩) := by
  have h1 := mDivstep2N_equiv_byDivstep2N (30 * b) ⟨-1, (p256 : Int), (zFr : Int), SwarMat.id⟩
  have h2 := byDivstep2N_eq_divstep2Iter (30 * b) 1 (p256 : Int) (zFr : Int)
  have htoBY : (⟨-1, (p256 : Int), (zFr : Int), SwarMat.id⟩ : DivstepState).toBY =
      ⟨1, (p256 : Int), (zFr : Int), SwarMat.id⟩ := by
    simp [DivstepState.toBY]
  rw [htoBY] at h1
  unfold sgStateAt
  dsimp only
  rw [h1] at h2
  exact h2

theorem sgStateAt_20_to_divstep2Iter (zFr : Nat) :
    divstep2Iter safeGcdSteps600 1 (p256 : Int) (zFr : Int) =
      (-(2 * (sgStateAt zFr 20).m + 1), (sgStateAt zFr 20).f, (sgStateAt zFr 20).g,
       ⟨(sgStateAt zFr 20).mat.u, (sgStateAt zFr 20).mat.v,
        (sgStateAt zFr 20).mat.q, (sgStateAt zFr 20).mat.r⟩) := by
  have h := sgStateAt_to_divstep2Iter zFr 20
  rw [show 30 * 20 = safeGcdSteps600 from rfl] at h
  exact h

/-! ## 3. Exact 10-Stage Protocol Records -/

/-- Stage 1: `to_mont(Px)`, `to_mont(Py)`, `2*Py_m`, frozen `tbl_y2'[0]`. -/
structure Ecdh4Stage1 where
  pxM   : Nat
  pyM   : Nat
  y2M   : Nat
  tblY0 : Nat

def mkStage1 (px py : Nat) : Ecdh4Stage1 :=
  let pxM := ecdh4Mul px ecdh4R2
  let pyM := ecdh4Mul py ecdh4R2
  let y2M := ecdh4Add pyM pyM
  { pxM := pxM, pyM := pyM, y2M := y2M, tblY0 := ecdh4Freeze y2M }

/-- Stage 2: 2Y-CoZ `DBLU` (`1P → (1P', 2P)`). -/
structure Ecdh4Stage2 where
  x2     : Nat
  sVal   : Nat
  negS   : Nat
  twoS   : Nat
  mm     : Nat
  mm2    : Nat
  dVal   : Nat
  y1p    : Nat
  x1p    : Nat
  twoX1p : Nat
  x2Out  : Nat
  dX     : Nat
  pVal   : Nat
  twoP   : Nat
  y2p    : Nat

def mkStage2 (s1 : Ecdh4Stage1) : Ecdh4Stage2 :=
  let x2 := ecdh4Sqr s1.pxM
  let sVal := ecdh4Sub x2 ecdh4R
  let negS := ecdh4Sub 0 sVal
  let twoS := ecdh4Dbl sVal
  let mm := ecdh4Sub twoS negS
  let mm2 := ecdh4Sqr mm
  let dVal := ecdh4Sqr s1.y2M
  let y1p := ecdh4Sqr dVal
  let x1p := ecdh4Mul s1.pxM dVal
  let twoX1p := ecdh4Dbl x1p
  let x2Out := ecdh4Sub mm2 twoX1p
  let dX := ecdh4Sub x1p x2Out
  let pVal := ecdh4Mul mm dX
  let twoP := ecdh4Dbl pVal
  let y2p := ecdh4Sub twoP y1p
  { x2, sVal, negS, twoS, mm, mm2, dVal, y1p, x1p, twoX1p, x2Out, dX, pVal, twoP, y2p }

/-- One Stage 3 2Y-CoZ `ZADDU` iteration (`i = 2..7`). -/
structure Ecdh4ZadduStep where
  xIn   : Nat
  aIn   : Nat
  yIn   : Nat
  qyIn  : Nat
  zIn   : Nat
  h     : Nat
  h2    : Nat
  cVal  : Nat
  zNew  : Nat
  w2    : Nat
  w1    : Nat
  dVal  : Nat
  rp    : Nat
  rp2   : Nat
  x3    : Nat
  dW    : Nat
  uVal  : Nat
  tVal  : Nat
  qyNew : Nat
  y3    : Nat

def mkZadduStep (xIn aIn yIn qyIn zIn : Nat) : Ecdh4ZadduStep :=
  let h := ecdh4Sub xIn aIn
  let h2 := ecdh4Dbl h
  let cVal := ecdh4Sqr h2
  let zNew := ecdh4Mul zIn h2
  let w2 := ecdh4Mul aIn cVal
  let w1 := ecdh4Mul xIn cVal
  let dVal := ecdh4Sub w1 w2
  let rp := ecdh4Sub yIn qyIn
  let rp2 := ecdh4Sqr rp
  let x3 := ecdh4Sub (ecdh4Sub rp2 w2) w1
  let dW := ecdh4Sub w2 x3
  let uVal := ecdh4Mul rp dW
  let tVal := ecdh4Mul qyIn dVal
  let qyNew := ecdh4Add tVal tVal
  let y3 := ecdh4Dbl (ecdh4Sub uVal tVal)
  { xIn, aIn, yIn, qyIn, zIn, h, h2, cVal, zNew, w2, w1, dVal, rp, rp2, x3, dW, uVal, tVal, qyNew,
    y3 }

/-- Accumulated forward precomp state after `d ∈ 0..6` ZADDU iterations. -/
structure Ecdh4FwdState where
  xCur  : Nat
  aCur  : Nat
  yCur  : Nat
  qyCur : Nat
  zCur  : Nat
  tblX  : Nat → Nat
  tblY  : Nat → Nat
  h2s   : Nat → Nat

def ecdh4FwdInit (s1 : Ecdh4Stage1) (s2 : Ecdh4Stage2) : Ecdh4FwdState :=
  { xCur := s2.x2Out
    aCur := s2.x1p
    yCur := s2.y2p
    qyCur := s2.y1p
    zCur := s1.y2M
    tblX := fun i => if i = 0 then s1.pxM else if i = 1 then s2.x2Out else 0
    tblY := fun i => if i = 0 then s1.tblY0 else if i = 1 then s2.y2p else 0
    h2s := fun _ => 0 }

def ecdh4FwdRun (s1 : Ecdh4Stage1) (s2 : Ecdh4Stage2) : Nat → Ecdh4FwdState
  | 0 => ecdh4FwdInit s1 s2
  | d + 1 =>
    let st := ecdh4FwdRun s1 s2 d
    let zs := mkZadduStep st.xCur st.aCur st.yCur st.qyCur st.zCur
    { xCur := zs.x3
      aCur := zs.w2
      yCur := zs.y3
      qyCur := zs.qyNew
      zCur := zs.zNew
      tblX := fun j => if j = d + 2 then zs.x3 else st.tblX j
      tblY := fun j => if j = d + 2 then zs.y3 else st.tblY j
      h2s := fun j => if j = d then zs.h2 else st.h2s j }

/-- One Stage 5 backward affine normalization step (`i = 7..1`). -/
structure Ecdh4BwdStep where
  invZIn   : Nat
  invZ2    : Nat
  invZ3    : Nat
  xIn      : Nat
  xOut     : Nat
  yIn      : Nat
  yRaw     : Nat
  yOut     : Nat
  invZNext : Nat

structure Ecdh4BwdState where
  invZ : Nat
  tblX : Nat → Nat
  tblY : Nat → Nat

/-- Run `d ∈ 0..7` backward steps (`i = 7, 6, ..., 8 - d`). -/
def ecdh4BwdRun (fwd : Ecdh4FwdState) (invZ8 : Nat) : Nat → Ecdh4BwdState
  | 0 => { invZ := invZ8, tblX := fwd.tblX, tblY := fwd.tblY }
  | d + 1 =>
    let st := ecdh4BwdRun fwd invZ8 d
    let idx := 7 - d
    let invZ2 := ecdh4Sqr st.invZ
    let invZ3 := ecdh4Mul invZ2 st.invZ
    let xOut := ecdh4Mul (st.tblX idx) invZ2
    let yRaw := ecdh4Mul (st.tblY idx) invZ3
    let yOut := ecdh4Freeze yRaw
    let invZNext := if idx ≥ 2 then ecdh4Mul st.invZ (fwd.h2s (idx - 2)) else st.invZ
    { invZ := invZNext
      tblX := fun j => if j = idx then xOut else st.tblX j
      tblY := fun j => if j = idx then yOut else st.tblY j }

def ecdh4BwdStepAt (fwd : Ecdh4FwdState) (invZ8 d : Nat) : Ecdh4BwdStep :=
  let st := ecdh4BwdRun fwd invZ8 d
  let idx := 7 - d
  let invZ2 := ecdh4Sqr st.invZ
  let invZ3 := ecdh4Mul invZ2 st.invZ
  let xIn := st.tblX idx
  let yIn := st.tblY idx
  let xOut := ecdh4Mul xIn invZ2
  let yRaw := ecdh4Mul yIn invZ3
  let yOut := ecdh4Freeze yRaw
  let invZNext := if idx ≥ 2 then ecdh4Mul st.invZ (fwd.h2s (idx - 2)) else st.invZ
  { invZIn := st.invZ, invZ2, invZ3, xIn, xOut, yIn, yRaw, yOut, invZNext }

/-- Stage 6: Window 64 initialization from top bit of `k`. -/
structure Ecdh4Acc where
  x   : Nat
  y   : Nat
  z   : Nat
  zsq : Nat

def mkWin64Acc (k : Nat) (tblX tblY : Nat → Nat) : Ecdh4Acc :=
  if (k / 2 ^ 255) % 2 = 1 then
    { x := tblX 0, y := tblY 0, z := ecdh4R, zsq := ecdh4R }
  else
    { x := 0, y := 0, z := 0, zsq := 0 }

/-- `calc_A_pre_c3(X, Zsq)` on Core 3: `(X + Zsq, 3*(X - Zsq))`. -/
def calcAPre (x zsq : Nat) : Nat × Nat :=
  let a := ecdh4Add x zsq
  let d := ecdh4Sub x zsq
  let d2 := ecdh4Add d d
  let d3 := ecdh4Add d d2
  (a, d3)

/-- Single doubling iteration inside `do_dbl_n`. -/
structure Ecdh4DblStep where
  xIn   : Nat
  yIn   : Nat
  zIn   : Nat
  zsqIn : Nat
  aIn   : Nat
  a2    : Nat
  dVal  : Nat
  zNew  : Nat
  zsqNew : Nat
  spVal : Nat
  twoSp : Nat
  xNew  : Nat
  y4    : Nat
  dX    : Nat
  pVal  : Nat
  twoP  : Nat
  yNew  : Nat
  aPreA : Nat
  aPreT : Nat
  aNext : Nat

def mkDblStep (acc : Ecdh4Acc) (aIn : Nat) (doNextA : Bool) : Ecdh4DblStep :=
  let a2 := ecdh4Sqr aIn
  let dVal := ecdh4Sqr acc.y
  let zNew := ecdh4Mul acc.y acc.z
  let zsqNew := ecdh4Sqr zNew
  let spVal := ecdh4Mul dVal acc.x
  let twoSp := ecdh4Dbl spVal
  let xNew := ecdh4Sub a2 twoSp
  let y4 := ecdh4Sqr dVal
  let dX := ecdh4Sub spVal xNew
  let pVal := ecdh4Mul aIn dX
  let twoP := ecdh4Dbl pVal
  let yNew := ecdh4Sub twoP y4
  let (aPreA, aPreT) := calcAPre xNew zsqNew
  let aNext := if doNextA then ecdh4Mul aPreA aPreT else aIn
  { xIn := acc.x, yIn := acc.y, zIn := acc.z, zsqIn := acc.zsq, aIn,
    a2, dVal, zNew, zsqNew, spVal, twoSp, xNew, y4, dX, pVal, twoP, yNew, aPreA, aPreT, aNext }

def dblStepAcc (s : Ecdh4DblStep) : Ecdh4Acc :=
  { x := s.xNew, y := s.yNew, z := s.zNew, zsq := s.zsqNew }

/-- Full `do_dbl_n` (4 iters with scan in main loop, or 1 iter no-scan in Stage 8). -/
structure Ecdh4Dbl4 where
  mag   : Nat
  sgn   : Nat
  zeroQ : Bool
  qx    : Nat
  qy    : Nat
  a0    : Nat
  s0    : Ecdh4DblStep
  s1    : Ecdh4DblStep
  s2    : Ecdh4DblStep
  s3    : Ecdh4DblStep
  accOut : Ecdh4Acc

def mkDbl4 (k win : Nat) (tblX tblY : Nat → Nat) (acc : Ecdh4Acc) : Ecdh4Dbl4 :=
  let w5 := boothWin5 k win
  let sgn := boothSign w5
  let mag := boothMag w5
  let zeroQ := decide (mag = 0)
  let qx := if mag = 0 then 0 else tblX (mag - 1)
  let qyRaw := if mag = 0 then 0 else tblY (mag - 1)
  let qy := ecdh4Cneg qyRaw (decide (sgn = 1))
  let (pA, pT) := calcAPre acc.x acc.zsq
  let a0 := ecdh4Mul pA pT
  let s0 := mkDblStep acc a0 true
  let s1 := mkDblStep (dblStepAcc s0) s0.aNext true
  let s2 := mkDblStep (dblStepAcc s1) s1.aNext true
  let s3 := mkDblStep (dblStepAcc s2) s2.aNext false
  { mag, sgn, zeroQ, qx, qy, a0, s0, s1, s2, s3, accOut := dblStepAcc s3 }

/-- Full `do_madd_2y` wave record (Waves 1–5 + conditional selects). -/
structure Ecdh4Madd where
  accIn  : Ecdh4Acc
  qx     : Nat
  qy     : Nat
  zeroQ  : Bool
  zFr    : Nat
  zeroP  : Bool
  u2     : Nat
  h      : Nat
  h2     : Nat
  z1_3   : Nat
  s2p    : Nat
  iVal   : Nat
  rVal   : Nat
  r2     : Nat
  z3     : Nat
  zsqOut : Nat
  jVal   : Nat
  vVal   : Nat
  twoV   : Nat
  x3     : Nat
  dV     : Nat
  p1     : Nat
  p2     : Nat
  y3     : Nat
  accOut : Ecdh4Acc

def mkMadd (acc : Ecdh4Acc) (qx qy : Nat) (zeroQ : Bool) : Ecdh4Madd :=
  let zFr := ecdh4Freeze acc.z
  let zeroP := decide (zFr = 0)
  let u2 := ecdh4Mul qx acc.zsq
  let h := ecdh4Sub u2 acc.x
  let h2 := ecdh4Dbl h
  let z1_3 := ecdh4Mul acc.z acc.zsq
  let s2p := ecdh4Mul qy z1_3
  let iVal := ecdh4Sqr h2
  let rVal := ecdh4Sub s2p acc.y
  let r2 := ecdh4Sqr rVal
  let z3 := ecdh4Mul h2 acc.z
  let zsqOut := ecdh4Sqr z3
  let jVal := ecdh4Mul h iVal
  let vVal := ecdh4Mul acc.x iVal
  let twoV := ecdh4Dbl vVal
  let x3 := ecdh4Sub (ecdh4Sub r2 jVal) twoV
  let dV := ecdh4Sub vVal x3
  let p1 := ecdh4Mul rVal dV
  let p2 := ecdh4Mul jVal acc.y
  let y3 := ecdh4Dbl (ecdh4Sub p1 p2)
  let acc1 : Ecdh4Acc :=
    if zeroP && !zeroQ then { x := qx, y := qy, z := ecdh4R, zsq := ecdh4R }
    else { x := x3, y := y3, z := z3, zsq := zsqOut }
  let accOut : Ecdh4Acc := if zeroQ then acc else acc1
  { accIn := acc, qx, qy, zeroQ, zFr, zeroP, u2, h, h2, z1_3, s2p, iVal, rVal, r2,
    z3, zsqOut, jVal, vVal, twoV, x3, dV, p1, p2, y3, accOut }

/-- Main loop accumulator after `d ∈ 0..64` windows (`win = 63` down to `64 - d`). -/
def ecdh4MainAcc (k : Nat) (tblX tblY : Nat → Nat) : Nat → Ecdh4Acc
  | 0 => mkWin64Acc k tblX tblY
  | d + 1 =>
    let prev := ecdh4MainAcc k tblX tblY d
    let d4 := mkDbl4 k (63 - d) tblX tblY prev
    (mkMadd d4.accOut d4.qx d4.qy d4.zeroQ).accOut

/-- Full 10-stage deterministic protocol trace record for `(k, px, py)`. -/
structure Ecdh4Model where
  k         : Nat
  px        : Nat
  py        : Nat
  st1       : Ecdh4Stage1
  st2       : Ecdh4Stage2
  fwd6      : Ecdh4FwdState
  sg1       : Ecdh4SgRun
  bwd7      : Ecdh4BwdState
  win64     : Ecdh4Acc
  win0Dbl4  : Ecdh4Dbl4
  win0Madd  : Ecdh4Madd
  rFr       : Nat
  rZero     : Bool
  z3Fr      : Nat
  z3Zero    : Bool
  eqFlag    : Bool
  dbl1A0    : Nat
  dbl1Step  : Ecdh4DblStep
  xFin      : Nat
  zFin      : Nat
  sg2       : Ecdh4SgRun
  d2        : Nat
  sharedRaw : Nat
  sharedOut : Nat

def mkEcdh4ModelAux (dMain : Nat) (k px py : Nat) : Ecdh4Model :=
  let st1 := mkStage1 px py
  let st2 := mkStage2 st1
  let fwd6 := ecdh4FwdRun st1 st2 6
  let sg1 := mkSgRun fwd6.zCur constE0Mont
  let bwd7 := ecdh4BwdRun fwd6 sg1.dOut 7
  let win64 := mkWin64Acc k bwd7.tblX bwd7.tblY
  let acc63 := ecdh4MainAcc k bwd7.tblX bwd7.tblY dMain
  let win0Dbl4 := mkDbl4 k 0 bwd7.tblX bwd7.tblY acc63
  let win0Madd := mkMadd win0Dbl4.accOut win0Dbl4.qx win0Dbl4.qy win0Dbl4.zeroQ
  let rFr := ecdh4Freeze win0Madd.rVal
  let rZero := decide (rFr = 0)
  let z3Fr := ecdh4Freeze win0Madd.z3
  let z3Zero := decide (z3Fr = 0)
  let eqFlag := z3Zero && rZero && !win0Madd.zeroP && !win0Madd.zeroQ
  let origAcc := win0Dbl4.accOut
  let (pA, pT) := calcAPre origAcc.x origAcc.zsq
  let dbl1A0 := ecdh4Mul pA pT
  let dbl1Step := mkDblStep origAcc dbl1A0 false
  let xFin := if eqFlag then dbl1Step.xNew else win0Madd.accOut.x
  let zFin := if eqFlag then dbl1Step.zNew else win0Madd.accOut.z
  let sg2 := mkSgRun zFin constE0Fin
  let d2 := ecdh4Sqr sg2.dOut
  let sharedRaw := ecdh4Mul xFin d2
  let sharedOut := ecdh4Freeze sharedRaw
  { k, px, py, st1, st2, fwd6, sg1, bwd7, win64, win0Dbl4, win0Madd,
    rFr, rZero, z3Fr, z3Zero, eqFlag, dbl1A0, dbl1Step, xFin, zFin,
    sg2, d2, sharedRaw, sharedOut }

def mkEcdh4Model (k px py : Nat) : Ecdh4Model :=
  mkEcdh4ModelAux 63 k px py

/-! ## 4. Montgomery Homomorphism Proofs (Word Model → `PrecompMath` & `Math`) -/

private theorem toMont_mod_eq (x : Nat) : toMont (x % p256) = toMont x := by
  unfold toMont
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem toMont_inj_mod {a b : Nat} (h : toMont a = toMont b) : a % p256 = b % p256 := by
  have h1 := congrArg fromMont h
  rw [fromMont_toMont, fromMont_toMont] at h1
  exact h1

private theorem fpAdd_lt (a b : Nat) : fpAdd a b < p256 := Nat.mod_lt _ p256_pos
private theorem fpSub_lt (a b : Nat) : fpSub a b < p256 := Nat.mod_lt _ p256_pos
private theorem fpMul_lt (a b : Nat) : fpMul a b < p256 := Nat.mod_lt _ p256_pos

private theorem fpMul_3_eq (s : Nat) :
    fpSub (fpAdd s s) (fpSub 0 s) = fpMul 3 s := by
  have h1 : Fp.ofNat (fpSub (fpAdd s s) (fpSub 0 s)) = Fp.ofNat (fpMul 3 s) := by
    rw [Fp.ofNat_fpSub, Fp.ofNat_fpAdd, Fp.ofNat_fpSub, Fp.ofNat_fpMul]
    have h0 : Fp.ofNat 0 = (0 : Fp) := by apply Fp.ext; decide
    have h3 : Fp.ofNat 3 = (1 : Fp) + 1 + 1 := by apply Fp.ext; decide
    rw [h0, h3]
    grobner
  have hm := Fp.ofNat_eq_iff.mp h1
  rwa [Nat.mod_eq_of_lt (fpSub_lt _ _), Nat.mod_eq_of_lt (fpMul_lt _ _)] at hm

private theorem fpMul_3_toMont_eq {s a : Nat} (ha : a < 2 ^ 256) (hs : a % p256 = toMont s) :
    ecdh4Sub (ecdh4Dbl a) (ecdh4Sub 0 a) % p256 = toMont (fpMul 3 s) := by
  have hneg := ecdh4Sub_toMont zero_lt_pow256 ha zero_mod_toMont hs
  have hdbl := ecdh4Dbl_toMont ha hs
  have hsub := ecdh4Sub_toMont (ecdh4Dbl_lt a) (ecdh4Sub_lt 0 a) hdbl hneg
  rwa [fpMul_3_eq] at hsub

private theorem fpMul_3_add_eq (s : Nat) :
    fpAdd s (fpAdd s s) = fpMul 3 s := by
  have h1 : Fp.ofNat (fpAdd s (fpAdd s s)) = Fp.ofNat (fpMul 3 s) := by
    rw [Fp.ofNat_fpAdd, Fp.ofNat_fpAdd, Fp.ofNat_fpMul]
    have h3 : Fp.ofNat 3 = (1 : Fp) + 1 + 1 := by apply Fp.ext; decide
    rw [h3]
    grobner
  have hm := Fp.ofNat_eq_iff.mp h1
  rwa [Nat.mod_eq_of_lt (fpAdd_lt _ _), Nat.mod_eq_of_lt (fpMul_lt _ _)] at hm

private theorem mkStage2_hom_aux {px py pxM y2M : Nat}
    (hpxLt : pxM < 2 ^ 256) (hy2Lt : y2M < 2 ^ 256)
    (hpxM : pxM % p256 = toMont px) (hy2M : y2M % p256 = toMont (fpAdd py py))
    {s1 : Ecdh4Stage1} (hs1x : s1.pxM = pxM) (hs1y2 : s1.y2M = y2M) :
    let s2 := mkStage2 s1
    let (q1, q2) := dblu2y px py
    s2.x2Out < 2 ^ 256 ∧ s2.x1p < 2 ^ 256 ∧ s2.y2p < 2 ^ 256 ∧ s2.y1p < 2 ^ 256 ∧
    s2.x2Out % p256 = toMont q2.X ∧ s2.x1p % p256 = toMont q1.X ∧
    s2.y2p % p256 = toMont q2.Y2 ∧ s2.y1p % p256 = toMont q1.Y2 := by
  dsimp only [mkStage2, dblu2y]
  rw [hs1x, hs1y2]
  generalize hx2 : ecdh4Sqr pxM = x2
  generalize hsV : ecdh4Sub x2 ecdh4R = sVal
  generalize hnegS : ecdh4Sub 0 sVal = negS
  generalize htwoS : ecdh4Dbl sVal = twoS
  generalize hmm : ecdh4Sub twoS negS = mm
  generalize hmm2 : ecdh4Sqr mm = mm2
  generalize hdV : ecdh4Sqr y2M = dVal
  generalize hy1p : ecdh4Sqr dVal = y1p
  generalize hx1p : ecdh4Mul pxM dVal = x1p
  generalize h2x1p : ecdh4Dbl x1p = twoX1p
  generalize hx2o : ecdh4Sub mm2 twoX1p = x2Out
  generalize hdx : ecdh4Sub x1p x2Out = dX
  generalize hpV : ecdh4Mul mm dX = pVal
  generalize h2p : ecdh4Dbl pVal = twoP
  generalize hy2p : ecdh4Sub twoP y1p = y2p
  generalize hz2f : fpAdd py py = z2f at hy2M ⊢
  generalize hsf : fpSub (fpSqr px) 1 = sf
  generalize hmmf : fpSub (fpAdd sf sf) (fpSub 0 sf) = mmf
  generalize hmm2f : fpSqr mmf = mm2f
  generalize hdf : fpSqr z2f = df
  generalize hy1pf : fpSqr df = y1pf
  generalize hx1pf : fpMul px df = x1pf
  generalize hx2f : fpSub mm2f (fpAdd x1pf x1pf) = x2f
  generalize hdxf : fpSub x1pf x2f = dxf
  generalize hpf : fpMul mmf dxf = pf
  generalize hy2pf : fpSub (fpAdd pf pf) y1pf = y2pf
  have hx2Lt : x2 < 2 ^ 256 := hx2 ▸ ecdh4Sqr_lt _
  have hsLt : sVal < 2 ^ 256 := hsV ▸ ecdh4Sub_lt _ _
  have hnegSLt : negS < 2 ^ 256 := hnegS ▸ ecdh4Sub_lt _ _
  have htwoSLt : twoS < 2 ^ 256 := htwoS ▸ ecdh4Dbl_lt _
  have hmmLt : mm < 2 ^ 256 := hmm ▸ ecdh4Sub_lt _ _
  have hmm2Lt : mm2 < 2 ^ 256 := hmm2 ▸ ecdh4Sqr_lt _
  have hdLt : dVal < 2 ^ 256 := hdV ▸ ecdh4Sqr_lt _
  have hy1pLt : y1p < 2 ^ 256 := hy1p ▸ ecdh4Sqr_lt _
  have hx1pLt : x1p < 2 ^ 256 := hx1p ▸ ecdh4Mul_lt _ _
  have h2x1pLt : twoX1p < 2 ^ 256 := h2x1p ▸ ecdh4Dbl_lt _
  have hx2oLt : x2Out < 2 ^ 256 := hx2o ▸ ecdh4Sub_lt _ _
  have hdxLt : dX < 2 ^ 256 := hdx ▸ ecdh4Sub_lt _ _
  have hpLt : pVal < 2 ^ 256 := hpV ▸ ecdh4Mul_lt _ _
  have h2pLt : twoP < 2 ^ 256 := h2p ▸ ecdh4Dbl_lt _
  have hy2pLt : y2p < 2 ^ 256 := hy2p ▸ ecdh4Sub_lt _ _
  have hx2M : x2 % p256 = toMont (fpSqr px) := hx2 ▸ ecdh4Sqr_toMont hpxLt hpxM
  have hSM : sVal % p256 = toMont sf := hsV ▸ hsf ▸ ecdh4Sub_toMont hx2Lt ecdh4R_lt hx2M ecdh4R_mod
  have hnegSM : negS % p256 = toMont (fpSub 0 sf) :=
    hnegS ▸ ecdh4Sub_toMont zero_lt_pow256 hsLt (show 0 % p256 =
      toMont 0 by unfold toMont; simp) hSM
  have htwoSM : twoS % p256 = toMont (fpAdd sf sf) := htwoS ▸ ecdh4Dbl_toMont hsLt hSM
  have hMmM : mm % p256 = toMont mmf := hmm ▸ hmmf ▸ ecdh4Sub_toMont htwoSLt hnegSLt htwoSM hnegSM
  have hMm2M : mm2 % p256 = toMont mm2f := hmm2 ▸ hmm2f ▸ ecdh4Sqr_toMont hmmLt hMmM
  have hDM : dVal % p256 = toMont df := hdV ▸ hdf ▸ ecdh4Sqr_toMont hy2Lt hy2M
  have hY1pM : y1p % p256 = toMont y1pf := hy1p ▸ hy1pf ▸ ecdh4Sqr_toMont hdLt hDM
  have hX1pM : x1p % p256 = toMont x1pf := hx1p ▸ hx1pf ▸ ecdh4Mul_toMont hpxLt hdLt hpxM hDM
  have h2X1pM : twoX1p % p256 = toMont (fpAdd x1pf x1pf) := h2x1p ▸ ecdh4Dbl_toMont hx1pLt hX1pM
  have hX2M : x2Out % p256 = toMont x2f := hx2o ▸ hx2f ▸ ecdh4Sub_toMont hmm2Lt h2x1pLt hMm2M h2X1pM
  have hdXM : dX % p256 = toMont dxf := hdx ▸ hdxf ▸ ecdh4Sub_toMont hx1pLt hx2oLt hX1pM hX2M
  have hPM : pVal % p256 = toMont pf := hpV ▸ hpf ▸ ecdh4Mul_toMont hmmLt hdxLt hMmM hdXM
  have h2PM : twoP % p256 = toMont (fpAdd pf pf) := h2p ▸ ecdh4Dbl_toMont hpLt hPM
  have hY2pM : y2p % p256 = toMont y2pf := hy2p ▸ hy2pf ▸ ecdh4Sub_toMont h2pLt hy1pLt h2PM hY1pM
  exact ⟨hx2oLt, hx1pLt, hy2pLt, hy1pLt, hX2M, hX1pM, hY2pM, hY1pM⟩

private theorem mkZadduStep_hom_aux {xIn aIn yIn qyIn zIn X Y2 Qx Qy2 Z : Nat}
    (hxLt : xIn < 2 ^ 256) (haLt : aIn < 2 ^ 256) (hyLt : yIn < 2 ^ 256)
    (hqyLt : qyIn < 2 ^ 256) (hzLt : zIn < 2 ^ 256)
    (hxM : xIn % p256 = toMont X) (haM : aIn % p256 = toMont Qx)
    (hyM : yIn % p256 = toMont Y2) (hqyM : qyIn % p256 = toMont Qy2)
    (hzM : zIn % p256 = toMont Z) :
    let zs := mkZadduStep xIn aIn yIn qyIn zIn
    let (pn, qn, h2v) := zaddu2y X Y2 Qx Qy2 Z
    zs.x3 < 2 ^ 256 ∧ zs.w2 < 2 ^ 256 ∧ zs.y3 < 2 ^ 256 ∧ zs.qyNew < 2 ^ 256 ∧
    zs.zNew < 2 ^ 256 ∧ zs.h2 < 2 ^ 256 ∧
    zs.x3 % p256 = toMont pn.X ∧ zs.w2 % p256 = toMont qn.X ∧
    zs.y3 % p256 = toMont pn.Y2 ∧ zs.qyNew % p256 = toMont qn.Y2 ∧
    zs.zNew % p256 = toMont pn.Z ∧ zs.h2 % p256 = toMont h2v := by
  dsimp only [mkZadduStep, zaddu2y]
  generalize hh : ecdh4Sub xIn aIn = h
  generalize hh2 : ecdh4Dbl h = h2
  generalize hcV : ecdh4Sqr h2 = cVal
  generalize hzn : ecdh4Mul zIn h2 = zNew
  generalize hw2 : ecdh4Mul aIn cVal = w2
  generalize hw1 : ecdh4Mul xIn cVal = w1
  generalize hdV : ecdh4Sub w1 w2 = dVal
  generalize hrp : ecdh4Sub yIn qyIn = rp
  generalize hrp2 : ecdh4Sqr rp = rp2
  generalize hx3a : ecdh4Sub rp2 w2 = x3a
  generalize hx3 : ecdh4Sub x3a w1 = x3
  generalize hdW : ecdh4Sub w2 x3 = dW
  generalize huV : ecdh4Mul rp dW = uVal
  generalize htV : ecdh4Mul qyIn dVal = tVal
  generalize hqyn : ecdh4Add tVal tVal = qyNew
  generalize hut : ecdh4Sub uVal tVal = ut
  generalize hy3 : ecdh4Dbl ut = y3
  generalize hhf : fpSub X Qx = hf
  generalize hh2f : fpAdd hf hf = h2f
  generalize hcf : fpSqr h2f = cf
  generalize hw1f : fpMul X cf = w1f
  generalize hw2f : fpMul Qx cf = w2f
  generalize hdf : fpSub w1f w2f = df
  generalize hrpf : fpSub Y2 Qy2 = rpf
  generalize hrp2f : fpSqr rpf = rp2f
  generalize hx3af : fpSub rp2f w2f = x3af
  generalize hx3f : fpSub x3af w1f = x3f
  generalize hdwf : fpSub w2f x3f = dwf
  generalize huf : fpMul rpf dwf = uf
  generalize htf : fpMul Qy2 df = tf
  generalize hutf : fpSub uf tf = utf
  generalize hy3f : fpAdd utf utf = y3f
  generalize hqynf : fpAdd tf tf = qynf
  generalize hznf : fpMul Z h2f = znf
  have hhLt : h < 2 ^ 256 := hh ▸ ecdh4Sub_lt _ _
  have hh2Lt : h2 < 2 ^ 256 := hh2 ▸ ecdh4Dbl_lt _
  have hcLt : cVal < 2 ^ 256 := hcV ▸ ecdh4Sqr_lt _
  have hznLt : zNew < 2 ^ 256 := hzn ▸ ecdh4Mul_lt _ _
  have hw2Lt : w2 < 2 ^ 256 := hw2 ▸ ecdh4Mul_lt _ _
  have hw1Lt : w1 < 2 ^ 256 := hw1 ▸ ecdh4Mul_lt _ _
  have hdLt : dVal < 2 ^ 256 := hdV ▸ ecdh4Sub_lt _ _
  have hrpLt : rp < 2 ^ 256 := hrp ▸ ecdh4Sub_lt _ _
  have hrp2Lt : rp2 < 2 ^ 256 := hrp2 ▸ ecdh4Sqr_lt _
  have hx3aLt : x3a < 2 ^ 256 := hx3a ▸ ecdh4Sub_lt _ _
  have hx3Lt : x3 < 2 ^ 256 := hx3 ▸ ecdh4Sub_lt _ _
  have hdWLt : dW < 2 ^ 256 := hdW ▸ ecdh4Sub_lt _ _
  have huLt : uVal < 2 ^ 256 := huV ▸ ecdh4Mul_lt _ _
  have htLt : tVal < 2 ^ 256 := htV ▸ ecdh4Mul_lt _ _
  have hqynLt : qyNew < 2 ^ 256 := hqyn ▸ ecdh4Add_lt _ _
  have hutLt : ut < 2 ^ 256 := hut ▸ ecdh4Sub_lt _ _
  have hy3Lt : y3 < 2 ^ 256 := hy3 ▸ ecdh4Dbl_lt _
  have hhM : h % p256 = toMont hf := hh ▸ hhf ▸ ecdh4Sub_toMont hxLt haLt hxM haM
  have hh2M : h2 % p256 = toMont h2f := hh2 ▸ hh2f ▸ ecdh4Dbl_toMont hhLt hhM
  have hCM : cVal % p256 = toMont cf := hcV ▸ hcf ▸ ecdh4Sqr_toMont hh2Lt hh2M
  have hZnM : zNew % p256 = toMont znf := hzn ▸ hznf ▸ ecdh4Mul_toMont hzLt hh2Lt hzM hh2M
  have hW2M : w2 % p256 = toMont w2f := hw2 ▸ hw2f ▸ ecdh4Mul_toMont haLt hcLt haM hCM
  have hW1M : w1 % p256 = toMont w1f := hw1 ▸ hw1f ▸ ecdh4Mul_toMont hxLt hcLt hxM hCM
  have hDM : dVal % p256 = toMont df := hdV ▸ hdf ▸ ecdh4Sub_toMont hw1Lt hw2Lt hW1M hW2M
  have hRpM : rp % p256 = toMont rpf := hrp ▸ hrpf ▸ ecdh4Sub_toMont hyLt hqyLt hyM hqyM
  have hRp2M : rp2 % p256 = toMont rp2f := hrp2 ▸ hrp2f ▸ ecdh4Sqr_toMont hrpLt hRpM
  have hX3aM : x3a % p256 = toMont x3af := hx3a ▸ hx3af ▸ ecdh4Sub_toMont hrp2Lt hw2Lt hRp2M hW2M
  have hX3M : x3 % p256 = toMont x3f := hx3 ▸ hx3f ▸ ecdh4Sub_toMont hx3aLt hw1Lt hX3aM hW1M
  have hdWM : dW % p256 = toMont dwf := hdW ▸ hdwf ▸ ecdh4Sub_toMont hw2Lt hx3Lt hW2M hX3M
  have hUM : uVal % p256 = toMont uf := huV ▸ huf ▸ ecdh4Mul_toMont hrpLt hdWLt hRpM hdWM
  have hTM : tVal % p256 = toMont tf := htV ▸ htf ▸ ecdh4Mul_toMont hqyLt hdLt hqyM hDM
  have hQyNM : qyNew % p256 = toMont qynf := hqyn ▸ hqynf ▸ ecdh4Add_toMont htLt htLt hTM hTM
  have hUTM : ut % p256 = toMont utf := hut ▸ hutf ▸ ecdh4Sub_toMont huLt htLt hUM hTM
  have hY3M : y3 % p256 = toMont y3f := hy3 ▸ hy3f ▸ ecdh4Dbl_toMont hutLt hUTM
  exact ⟨hx3Lt, hw2Lt, hy3Lt, hqynLt, hznLt, hh2Lt, hX3M, hW2M, hY3M, hQyNM, hZnM, hh2M⟩

private theorem ecdh4Fwd_hom {px py : Nat} (hpx : px < 2 ^ 256) (hpy : py < 2 ^ 256) :
    ∀ d : Nat, d ≤ 6 →
      let s1 := mkStage1 px py
      let s2 := mkStage2 s1
      let fm := ecdh4FwdRun s1 s2 d
      let fs := precompForward px py d
      fm.xCur < 2 ^ 256 ∧ fm.aCur < 2 ^ 256 ∧ fm.yCur < 2 ^ 256 ∧
      fm.qyCur < 2 ^ 256 ∧ fm.zCur < 2 ^ 256 ∧
      fm.xCur % p256 = toMont fs.pCur.X ∧
      fm.aCur % p256 = toMont fs.qCur.X ∧
      fm.yCur % p256 = toMont fs.pCur.Y2 ∧
      fm.qyCur % p256 = toMont fs.qCur.Y2 ∧
      fm.zCur % p256 = toMont fs.pCur.Z ∧
      (∀ j ≤ d + 1, fm.tblX j < 2 ^ 256 ∧ fm.tblY j < 2 ^ 256 ∧
        fm.tblX j % p256 = toMont (fs.xs j) ∧
        fm.tblY j % p256 = toMont (fs.y2s j)) ∧
      fm.tblY 0 < p256 ∧
      (∀ j < d, fm.h2s j < 2 ^ 256 ∧ fm.h2s j % p256 = toMont (fs.h2s j)) := by
  intro d
  induction d with
  | zero =>
    intro _
    have hpxLt : (mkStage1 px py).pxM < 2 ^ 256 := ecdh4Mul_lt _ _
    have hpyLt : (mkStage1 px py).pyM < 2 ^ 256 := ecdh4Mul_lt _ _
    have hy2Lt : (mkStage1 px py).y2M < 2 ^ 256 := ecdh4Add_lt _ _
    have hpxM : (mkStage1 px py).pxM % p256 = toMont px := ecdh4ToMont_mulR2 hpx
    have hpyM : (mkStage1 px py).pyM % p256 = toMont py := ecdh4ToMont_mulR2 hpy
    have hy2M : (mkStage1 px py).y2M % p256 = toMont (fpAdd py py) :=
      ecdh4Add_toMont hpyLt hpyLt hpyM hpyM
    have hFrY0 : (mkStage1 px py).tblY0 % p256 = toMont (fpAdd py py) := by
      show ecdh4Freeze (mkStage1 px py).y2M % p256 = toMont (fpAdd py py)
      unfold ecdh4Freeze
      rw [Nat.mod_mod]
      exact hy2M
    have hs2 := mkStage2_hom_aux hpxLt hy2Lt hpxM hy2M (s1 := mkStage1 px py) rfl rfl
    rcases hdbl : dblu2y px py with ⟨q1, q2⟩
    have hq2Z : q2.Z = fpAdd py py := by
      have := congrArg (fun p : J2yPt × J2yPt => p.2.Z) hdbl
      exact this.symm
    rw [hdbl] at hs2
    dsimp only at hs2
    rcases hs2 with ⟨hx2oLt, hx1pLt, hy2pLt, hy1pLt, hX2M, hX1pM, hY2pM, hY1pM⟩
    dsimp only [ecdh4FwdRun, ecdh4FwdInit, precompForward, precompInit]
    rw [hdbl]
    dsimp only
    refine ⟨hx2oLt, hx1pLt, hy2pLt, hy1pLt, hy2Lt,
      hX2M, hX1pM, hY2pM, hY1pM, hq2Z ▸ hy2M, ?_,
      by simp only [↓reduceIte]; exact ecdh4Freeze_lt _, fun _ hj => nomatch hj⟩
    intro j hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · simp only [↓reduceIte]
      exact ⟨hpxLt, ecdh4Freeze_lt_pow _, hpxM, hFrY0⟩
    · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      exact ⟨hx2oLt, hy2pLt, hX2M, hY2pM⟩
  | succ m ih =>
    intro hm
    have hPrev := ih (Nat.le_of_succ_le hm)
    dsimp only at hPrev
    rcases hPrev with ⟨hxLt, haLt, hyLt, hqyLt, hzLt, hxM, haM, hyM, hqyM, hzM, hTbl, hY0Lt, hH2⟩
    have hZ := mkZadduStep_hom_aux hxLt haLt hyLt hqyLt hzLt hxM haM hyM hqyM hzM
    rcases hzd : zaddu2y (precompForward px py m).pCur.X (precompForward px py m).pCur.Y2
        (precompForward px py m).qCur.X (precompForward px py m).qCur.Y2
        (precompForward px py m).pCur.Z with ⟨pn, qn, h2v⟩
    rw [hzd] at hZ
    dsimp only at hZ
    rcases hZ with ⟨hx3Lt, hw2Lt, hy3Lt, hqynLt, hznLt, hh2Lt, hX3M, hW2M, hY3M, hQyNM, hZnM, hh2M⟩
    dsimp only [ecdh4FwdRun, precompForward, precompZadduStep]
    rw [hzd]
    dsimp only
    refine ⟨hx3Lt, hw2Lt, hy3Lt, hqynLt, hznLt, hX3M, hW2M, hY3M, hQyNM, hZnM, ?_,
      by simp only [Nat.zero_ne_add_one, ↓reduceIte]; exact hY0Lt, ?_⟩
    · intro j hj
      by_cases hje : j = m + 2
      · subst hje
        simp only [↓reduceIte]
        exact ⟨hx3Lt, hy3Lt, hX3M, hY3M⟩
      · simp only [hje, ↓reduceIte]
        exact hTbl j (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hj hje))
    · intro j hj
      by_cases hje : j = m
      · rw [hje, Nat.add_sub_cancel]
        simp only [↓reduceIte]
        exact ⟨hh2Lt, hh2M⟩
      · simp only [hje, Nat.add_sub_cancel, ↓reduceIte]
        exact hH2 j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hje)

private def invZStdSeq (fs : PrecompState) (invZ8 : Nat) : Nat → Nat
  | 0 => invZ8
  | d + 1 =>
    let prev := invZStdSeq fs invZ8 d
    if 7 - d ≥ 2 then fpMul prev (fs.h2s (7 - d - 2)) else prev

private theorem precompBwdAux_step_eq (fs : PrecompState) (invZ8 : Nat) :
    ∀ d : Nat, d ≤ 7 →
      ∀ j : Nat,
        (j < 8 - d →
          precompBwdAux fs 7 invZ8 j = precompBwdAux fs (7 - d) (invZStdSeq fs invZ8 d) j) ∧
        (d < 7 →
          precompBwdAux fs (7 - d) (invZStdSeq fs invZ8 d) (7 - d) =
            let iz := invZStdSeq fs invZ8 d
            let iz2 := fpSqr iz
            let iz3 := fpMul iz2 iz
            (fpMul (fs.xs (7 - d)) iz2, fpMul (fs.y2s (7 - d)) iz3)) := by
  intro d
  induction d with
  | zero =>
    intro _ j
    refine ⟨fun _ => rfl, fun _ => ?_⟩
    simp [precompBwdAux, invZStdSeq]
  | succ k ih =>
    intro hk j
    have hPrev := ih (by omega) j
    have h7k : 7 - k = (7 - (k + 1)) + 1 := by omega
    refine ⟨fun hj => ?_, fun hlt => ?_⟩
    · have h1 := hPrev.1 (by omega)
      rw [h1, h7k]
      simp only [precompBwdAux]
      have hne : j ≠ 7 - (k + 1) + 1 := by omega
      simp only [hne, ↓reduceIte]
      have hiz : (if 7 - (k + 1) = 0 then invZStdSeq fs invZ8 k
          else fpMul (invZStdSeq fs invZ8 k) (fs.h2s (7 - (k + 1) - 1))) =
          invZStdSeq fs invZ8 (k + 1) := by
        change _ = if 7 - k ≥ 2 then fpMul (invZStdSeq fs invZ8 k) (fs.h2s (7 - k - 2))
          else invZStdSeq fs invZ8 k
        by_cases h0 : 7 - (k + 1) = 0
        · have hge : ¬ (7 - k ≥ 2) := by omega
          simp only [h0, hge, ↓reduceIte]
        · have hge : 7 - k ≥ 2 := by omega
          have hsub : 7 - (k + 1) - 1 = 7 - k - 2 := by omega
          simp only [h0, hge, hsub, ↓reduceIte]
      rw [hiz]
    · have hpos : 7 - (k + 1) = (6 - (k + 1)) + 1 := by omega
      rw [hpos]
      simp only [precompBwdAux, ↓reduceIte]

private theorem ecdh4Bwd_loop_hom (fm : Ecdh4FwdState) (fs : PrecompState)
    (hTbl : ∀ j ≤ 7, fm.tblX j < 2 ^ 256 ∧ fm.tblY j < 2 ^ 256 ∧
      fm.tblX j % p256 = toMont (fs.xs j) ∧ fm.tblY j % p256 = toMont (fs.y2s j))
    (hH2 : ∀ j < 6, fm.h2s j < 2 ^ 256 ∧ fm.h2s j % p256 = toMont (fs.h2s j))
    (invZ8 invZ8S : Nat) (hIz0Lt : invZ8 < p256) (hIz0M : invZ8 % p256 = toMont invZ8S) :
    ∀ d : Nat, d ≤ 7 →
      let bw := ecdh4BwdRun fm invZ8 d
      bw.invZ < 2 ^ 256 ∧
      bw.invZ % p256 = toMont (invZStdSeq fs invZ8S d) ∧
      (∀ j, 8 - d ≤ j → j < 8 →
        bw.tblX j < 2 ^ 256 ∧ bw.tblY j < p256 ∧
        bw.tblX j % p256 = toMont (precompBwdAux fs 7 invZ8S j).1 ∧
        bw.tblY j % p256 = toMont (precompBwdAux fs 7 invZ8S j).2) ∧
      (∀ j, j < 8 - d → bw.tblX j = fm.tblX j ∧ bw.tblY j = fm.tblY j) := by
  intro d
  induction d with
  | zero =>
    intro _
    refine ⟨Nat.lt_trans hIz0Lt p256_lt_pow256, hIz0M,
      fun _ h1 h2 => absurd h2 (Nat.not_lt_of_ge h1), fun _ _ => ⟨rfl, rfl⟩⟩
  | succ k ih =>
    intro hk
    have hPrev := ih (Nat.le_of_succ_le hk)
    dsimp only at hPrev
    rcases hPrev with ⟨hIzLt, hIzM, hDone, hUntouch⟩
    let idx := 7 - k
    have hIdxLt : idx < 8 - k := by
      change 7 - k < 8 - k
      have hk7 : k ≤ 6 := Nat.le_of_succ_le_succ hk
      omega
    have hUnIdx := hUntouch idx hIdxLt
    have hTblIdx := hTbl idx (Nat.sub_le 7 k)
    have hxInLt : (ecdh4BwdRun fm invZ8 k).tblX idx < 2 ^ 256 := hUnIdx.1 ▸ hTblIdx.1
    have hyInLt : (ecdh4BwdRun fm invZ8 k).tblY idx < 2 ^ 256 := hUnIdx.2 ▸ hTblIdx.2.1
    have hxInM : (ecdh4BwdRun fm invZ8 k).tblX idx % p256 = toMont (fs.xs idx) :=
      hUnIdx.1 ▸ hTblIdx.2.2.1
    have hyInM : (ecdh4BwdRun fm invZ8 k).tblY idx % p256 = toMont (fs.y2s idx) :=
      hUnIdx.2 ▸ hTblIdx.2.2.2
    have hIz2M := ecdh4Sqr_toMont hIzLt hIzM
    have hIz3M := ecdh4Mul_toMont (ecdh4Sqr_lt _) hIzLt hIz2M hIzM
    have hxOutM := ecdh4Mul_toMont hxInLt (ecdh4Sqr_lt _) hxInM hIz2M
    have hyRawM := ecdh4Mul_toMont hyInLt (ecdh4Mul_lt _ _) hyInM hIz3M
    have hyOutM : ecdh4Freeze (ecdh4Mul ((ecdh4BwdRun fm invZ8 k).tblY idx)
        (ecdh4Mul (ecdh4Sqr (ecdh4BwdRun fm invZ8 k).invZ)
          (ecdh4BwdRun fm invZ8 k).invZ)) % p256 =
        toMont (fpMul (fs.y2s idx) (fpMul (fpSqr (invZStdSeq fs invZ8S k))
          (invZStdSeq fs invZ8S k))) := by
      unfold ecdh4Freeze
      rw [Nat.mod_mod]
      exact hyRawM
    have hPreAt := precompBwdAux_step_eq fs invZ8S k (Nat.le_of_succ_le hk) idx
    have hPreIdx : precompBwdAux fs 7 invZ8S idx =
        (fpMul (fs.xs idx) (fpSqr (invZStdSeq fs invZ8S k)),
         fpMul (fs.y2s idx) (fpMul (fpSqr (invZStdSeq fs invZ8S k))
          (invZStdSeq fs invZ8S k))) := by
      rw [hPreAt.1 hIdxLt]
      exact hPreAt.2 (Nat.lt_of_succ_le hk)
    dsimp only [ecdh4BwdRun, invZStdSeq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases hge : idx ≥ 2
      · simp only [show 7 - k ≥ 2 from hge, ↓reduceIte]
        exact ecdh4Mul_lt _ _
      · simp only [show ¬ (7 - k ≥ 2) from hge, ↓reduceIte]
        exact hIzLt
    · by_cases hge : idx ≥ 2
      · simp only [show 7 - k ≥ 2 from hge, ↓reduceIte]
        have hh := hH2 (idx - 2) (by
          change 7 - k - 2 < 6
          have hk7 : k ≤ 6 := Nat.le_of_succ_le_succ hk
          omega)
        exact ecdh4Mul_toMont hIzLt hh.1 hIzM hh.2
      · simp only [show ¬ (7 - k ≥ 2) from hge, ↓reduceIte]
        exact hIzM
    · intro j hj1 hj2
      by_cases hje : j = idx
      · subst hje
        dsimp only [idx]
        simp only [↓reduceIte]
        change _ < 2 ^ 256 ∧ _ < p256 ∧ _ % p256 = toMont (precompBwdAux fs 7 invZ8S idx).1 ∧
          _ % p256 = toMont (precompBwdAux fs 7 invZ8S idx).2
        rw [hPreIdx]
        exact ⟨ecdh4Mul_lt _ _, ecdh4Freeze_lt _, hxOutM, hyOutM⟩
      · simp only [show j ≠ 7 - k from hje, ↓reduceIte]
        have hj8 : 8 - k ≤ j := by
          have hne' : j ≠ 7 - k := hje
          have hk7 : k ≤ 6 := Nat.le_of_succ_le_succ hk
          clear hIzLt hIzM hDone hUntouch hUnIdx hTblIdx hxInLt hyInLt hxInM hyInM
            hIz2M hIz3M hxOutM hyRawM hyOutM hPreAt hPreIdx hTbl hH2 hIz0Lt hIz0M
          omega
        exact hDone j hj8 hj2
    · intro j hj
      have hne : j ≠ 7 - k := by
        have hk7 : k ≤ 6 := Nat.le_of_succ_le_succ hk
        clear hIzLt hIzM hDone hUntouch hUnIdx hTblIdx hxInLt hyInLt hxInM hyInM
          hIz2M hIz3M hxOutM hyRawM hyOutM hPreAt hPreIdx hTbl hH2 hIz0Lt hIz0M
        omega
      simp only [hne, ↓reduceIte]
      have hj' : j < 8 - k := Nat.lt_of_lt_of_le hj (Nat.sub_le_sub_left (Nat.le_succ k) 8)
      exact hUntouch j hj'

private theorem ecdh4Bwd_sg1_aux (zStd dOut : Nat) (s : DivstepState)
    (hZnz : zStd % p256 ≠ 0)
    (hiter : divstep2Iter safeGcdSteps600 1 (p256 : Int) ((toMont zStd : Nat) : Int) =
      (-(2 * s.m + 1), s.f, s.g, ⟨s.mat.u, s.mat.v, s.mat.q, s.mat.r⟩))
    (hd : dOut = ((s.f * s.mat.v * (constE0Mont : Int)).emod (p256 : Int)).toNat) :
    dOut < p256 ∧ (fromMont dOut * zStd) % p256 = 1 := by
  have hsg := safegcd_600_e0_mont zStd hZnz (-(2 * s.m + 1)) s.f s.g
    ⟨s.mat.u, s.mat.v, s.mat.q, s.mat.r⟩ hiter
  rw [hd]
  exact ⟨hsg.2.2.1, hsg.2.2.2⟩

private theorem ecdh4Bwd_sg1_spec (zCur zStd : Nat) (hZnz : zStd % p256 ≠ 0)
    (hzM : zCur % p256 = toMont zStd) :
    let dOut := (mkSgRun zCur constE0Mont).dOut
    dOut < p256 ∧ (fromMont dOut * zStd) % p256 = 1 :=
  ecdh4Bwd_sg1_aux zStd (mkSgRun zCur constE0Mont).dOut (sgStateAt (toMont zStd) 20) hZnz
    (sgStateAt_20_to_divstep2Iter (toMont zStd))
    (by
      rw [mkSgRun_dOut zCur constE0Mont]; exact congrArg (fun x =>
        (((sgStateAt x 20).f * (sgStateAt x 20).mat.v *
        (constE0Mont : Int)).emod (p256 : Int)).toNat) hzM)

private theorem ecdh4Bwd_hom_gen (fm : Ecdh4FwdState) (fs : PrecompState)
    (hZnz : fs.pCur.Z % p256 ≠ 0)
    (hzM : fm.zCur % p256 = toMont fs.pCur.Z)
    (hTbl : ∀ j ≤ 7, fm.tblX j < 2 ^ 256 ∧ fm.tblY j < 2 ^ 256 ∧
      fm.tblX j % p256 = toMont (fs.xs j) ∧ fm.tblY j % p256 = toMont (fs.y2s j))
    (hY0Lt : fm.tblY 0 < p256)
    (hH2 : ∀ j < 6, fm.h2s j < 2 ^ 256 ∧ fm.h2s j % p256 = toMont (fs.h2s j)) :
    let sg1 := mkSgRun fm.zCur constE0Mont
    let bw := ecdh4BwdRun fm sg1.dOut 7
    let invZ8Std := fromMont sg1.dOut
    (invZ8Std * fs.pCur.Z) % p256 = 1 ∧
    (∀ j < 8, bw.tblX j < 2 ^ 256 ∧ bw.tblY j < p256 ∧
      bw.tblX j % p256 = toMont (precompBwdAux fs 7 invZ8Std j).1 ∧
      bw.tblY j % p256 = toMont (precompBwdAux fs 7 invZ8Std j).2) := by
  have ⟨hInvLt0, hInvOk⟩ := ecdh4Bwd_sg1_spec fm.zCur fs.pCur.Z hZnz hzM
  let dOut := (mkSgRun fm.zCur constE0Mont).dOut
  let invZ8Std := fromMont dOut
  have hInvMont0 : dOut % p256 = toMont invZ8Std := by
    show dOut % p256 = toMont (fromMont dOut)
    rw [toMont_fromMont]
  have h7 := ecdh4Bwd_loop_hom fm fs hTbl hH2 dOut invZ8Std hInvLt0 hInvMont0 7 (Nat.le_refl 7)
  rcases h7 with ⟨_, _, hDone7, hUnt7⟩
  refine ⟨hInvOk, fun j hj => ?_⟩
  by_cases hj0 : j = 0
  · subst hj0
    have hu0 := hUnt7 0 (by decide)
    have ht0 := hTbl 0 (by decide)
    have hp0 : precompBwdAux fs 7 invZ8Std 0 = (fs.xs 0, fs.y2s 0) := by
      have h := (precompBwdAux_step_eq fs invZ8Std 7 (Nat.le_refl 7) 0).1 (by decide)
      rw [h]
      simp [precompBwdAux]
    rw [hu0.1, hu0.2, hp0]
    exact ⟨ht0.1, hY0Lt, ht0.2.2.1, ht0.2.2.2⟩
  · exact hDone7 j (Nat.pos_of_ne_zero hj0) hj

private theorem ecdh4Bwd_hom {px py : Nat} (hPO : P256PrimeOrder (.pt px py))
    (hpx : px < 2 ^ 256) (hpy : py < 2 ^ 256) :
    let s1 := mkStage1 px py
    let s2 := mkStage2 s1
    let fm := ecdh4FwdRun s1 s2 6
    let sg1 := mkSgRun fm.zCur constE0Mont
    let bw := ecdh4BwdRun fm sg1.dOut 7
    let invZ8Std := fromMont sg1.dOut
    (invZ8Std * (precompForward px py 6).pCur.Z) % p256 = 1 ∧
    (∀ j < 8, bw.tblX j < 2 ^ 256 ∧ bw.tblY j < p256 ∧
      bw.tblX j % p256 = toMont (ecdh4PrecompTbl px py invZ8Std j).1 ∧
      bw.tblY j % p256 = toMont (ecdh4PrecompTbl px py invZ8Std j).2) := by
  have hFwd := ecdh4Fwd_hom hpx hpy 6 (Nat.le_refl 6)
  rcases hFwd with ⟨_, _, _, _, _, _, _, _, _, hzM, hTbl, hY0Lt, hH2⟩
  have hP0 := ecdh4PrecompTbl_ok hPO
  dsimp only at hP0
  exact ecdh4Bwd_hom_gen (ecdh4FwdRun (mkStage1 px py) (mkStage2 (mkStage1 px py)) 6)
    (precompForward px py 6) hP0.1 hzM hTbl hY0Lt hH2

/-- Account representation predicate: Montgomery-domain `Ecdh4Acc` represents standard-domain
`J2yPt`. -/
def AccMontRep (a : Ecdh4Acc) (q : J2yPt) : Prop :=
  a.x < 2 ^ 256 ∧ a.y < 2 ^ 256 ∧ a.z < 2 ^ 256 ∧ a.zsq < 2 ^ 256 ∧
  a.x % p256 = toMont q.X ∧ a.y % p256 = toMont q.Y2 ∧
  a.z % p256 = toMont q.Z ∧ a.zsq % p256 = toMont (fpSqr q.Z)

private theorem calcAPre_hom {a : Ecdh4Acc} {q : J2yPt} (h : AccMontRep a q) :
    let (pA, pT) := calcAPre a.x a.zsq
    let s1 := fpAdd q.X (fpSqr q.Z)
    let s2 := fpSub q.X (fpSqr q.Z)
    let t3 := fpAdd (fpAdd s2 s2) s2
    pA < 2 ^ 256 ∧ pT < 2 ^ 256 ∧
    pA % p256 = toMont s1 ∧ pT % p256 = toMont t3 ∧
    ecdh4Mul pA pT % p256 = toMont (fpMul s1 t3) := by
  dsimp only [calcAPre]
  have hA := ecdh4Add_toMont h.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.2.2
  have hD := ecdh4Sub_toMont h.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.2.2
  have hD2 := ecdh4Add_toMont (ecdh4Sub_lt _ _) (ecdh4Sub_lt _ _) hD hD
  have hD3 := ecdh4Add_toMont (ecdh4Sub_lt _ _) (ecdh4Add_lt _ _) hD hD2
  have hComm : fpAdd (fpSub q.X (fpSqr q.Z))
    (fpAdd (fpSub q.X (fpSqr q.Z)) (fpSub q.X (fpSqr q.Z))) =
      fpAdd (fpAdd (fpSub q.X (fpSqr q.Z)) (fpSub q.X (fpSqr q.Z))) (fpSub q.X (fpSqr q.Z)) := by
    unfold fpAdd; rw [Nat.add_comm]
  rw [hComm] at hD3
  have hMul := ecdh4Mul_toMont (ecdh4Add_lt _ _) (ecdh4Add_lt _ _) hA hD3
  exact ⟨ecdh4Add_lt _ _, ecdh4Add_lt _ _, hA, hD3, hMul⟩

private theorem mkDblStep_hom {a : Ecdh4Acc} {q : J2yPt} {aIn : Nat} (doNextA : Bool)
    (h : AccMontRep a q) (haLt : aIn < 2 ^ 256)
    (haM : aIn % p256 =
      toMont (fpMul (fpAdd q.X (fpSqr q.Z))
        (fpAdd (fpAdd (fpSub q.X (fpSqr q.Z)) (fpSub q.X (fpSqr q.Z))) (fpSub q.X (fpSqr q.Z))))) :
    let st := mkDblStep a aIn doNextA
    AccMontRep (dblStepAcc st) (dbl2y q) ∧
    (doNextA = true →
      st.aNext < 2 ^ 256 ∧
      st.aNext % p256 =
        toMont (fpMul (fpAdd (dbl2y q).X (fpSqr (dbl2y q).Z))
          (fpAdd (fpAdd (fpSub (dbl2y q).X (fpSqr (dbl2y q).Z))
            (fpSub (dbl2y q).X (fpSqr (dbl2y q).Z)))
            (fpSub (dbl2y q).X (fpSqr (dbl2y q).Z))))) := by
  dsimp only [mkDblStep, dblStepAcc, dbl2y]
  have hA2 := ecdh4Sqr_toMont haLt haM
  have hD := ecdh4Sqr_toMont h.2.1 h.2.2.2.2.2.1
  have hZn := ecdh4Mul_toMont h.2.1 h.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
  have hZsqN := ecdh4Sqr_toMont (ecdh4Mul_lt _ _) hZn
  have hSp := ecdh4Mul_toMont (ecdh4Sqr_lt _) h.1 hD h.2.2.2.2.1
  have h2Sp := ecdh4Dbl_toMont (ecdh4Mul_lt _ _) hSp
  have hXn := ecdh4Sub_toMont (ecdh4Sqr_lt _) (ecdh4Dbl_lt _) hA2 h2Sp
  have hY4 := ecdh4Sqr_toMont (ecdh4Sqr_lt _) hD
  have hdX := ecdh4Sub_toMont (ecdh4Mul_lt _ _) (ecdh4Sub_lt _ _) hSp hXn
  have hP := ecdh4Mul_toMont haLt (ecdh4Sub_lt _ _) haM hdX
  have h2P := ecdh4Dbl_toMont (ecdh4Mul_lt _ _) hP
  have hYn := ecdh4Sub_toMont (ecdh4Dbl_lt _) (ecdh4Sqr_lt _) h2P hY4
  have hAcc : AccMontRep (dblStepAcc (mkDblStep a aIn doNextA)) (dbl2y q) :=
    ⟨ecdh4Sub_lt _ _, ecdh4Sub_lt _ _, ecdh4Mul_lt _ _, ecdh4Sqr_lt _, hXn, hYn, hZn, hZsqN⟩
  refine ⟨hAcc, fun hdo => ?_⟩
  subst hdo
  simp only [↓reduceIte]
  have hPre := calcAPre_hom hAcc
  exact ⟨ecdh4Mul_lt _ _, hPre.2.2.2.2⟩

private theorem mkDbl4_hom {k win : Nat} {tblX tblY : Nat → Nat} {tbl : Nat → Nat × Nat}
    {a : Ecdh4Acc} {q : J2yPt}
    (hTbl : ∀ j < 8, tblX j < 2 ^ 256 ∧ tblY j < p256 ∧
      tblX j % p256 = toMont (tbl j).1 ∧ tblY j % p256 = toMont (tbl j).2)
    (hAcc : AccMontRep a q) :
    let d4 := mkDbl4 k win tblX tblY a
    let w5 := boothWin5 k win
    let mag := boothMag w5
    let sgn := boothSign w5
    let qxStd := if mag = 0 then 0 else (tbl (mag - 1)).1
    let qyRawStd := if mag = 0 then 0 else (tbl (mag - 1)).2
    let qyStd := if sgn = 1 then fpSub 0 qyRawStd else qyRawStd
    AccMontRep d4.accOut (dbl2y (dbl2y (dbl2y (dbl2y q)))) ∧
    d4.qx < 2 ^ 256 ∧ d4.qy < 2 ^ 256 ∧
    d4.qx % p256 = toMont qxStd ∧ d4.qy % p256 = toMont qyStd := by
  dsimp only [mkDbl4]
  have hPre := calcAPre_hom hAcc
  have hs0 := mkDblStep_hom true hAcc (ecdh4Mul_lt _ _) hPre.2.2.2.2
  have hs1 := mkDblStep_hom true hs0.1 (hs0.2 rfl).1 (hs0.2 rfl).2
  have hs2 := mkDblStep_hom true hs1.1 (hs1.2 rfl).1 (hs1.2 rfl).2
  have hs3 := mkDblStep_hom false hs2.1 (hs2.2 rfl).1 (hs2.2 rfl).2
  have hw5 : boothWin5 k win < 32 := by
    unfold boothWin5; split <;> exact Nat.mod_lt _ (by decide)
  have hmagLe : boothMag (boothWin5 k win) ≤ 8 := boothMag_le_8 _ hw5
  refine ⟨hs3.1, ?_, ?_, ?_, ?_⟩
  · by_cases hm : boothMag (boothWin5 k win) = 0
    · simp only [hm, ↓reduceIte]; exact zero_lt_pow256
    · simp only [hm, ↓reduceIte]; exact (hTbl _ (by omega)).1
  · by_cases hm : boothMag (boothWin5 k win) = 0
    · simp only [hm, ↓reduceIte]; exact ecdh4Cneg_lt_pow (Nat.zero_le _) _
    · simp only [hm, ↓reduceIte]
      exact ecdh4Cneg_lt_pow (Nat.le_of_lt (hTbl _ (by omega)).2.1) _
  · by_cases hm : boothMag (boothWin5 k win) = 0
    · simp only [hm, ↓reduceIte]; decide
    · simp only [hm, ↓reduceIte]; exact (hTbl _ (by omega)).2.2.1
  · by_cases hm : boothMag (boothWin5 k win) = 0
    · simp only [hm, ↓reduceIte]
      have h0 := ecdh4Cneg_toMont p256_pos (by decide : 0 % p256 = toMont 0)
        (decide (boothSign (boothWin5 k win) = 1))
      by_cases hs : boothSign (boothWin5 k win) = 1
      · simpa [hs] using h0
      · simpa [hs] using h0
    · simp only [hm, ↓reduceIte]
      have ht := hTbl (boothMag (boothWin5 k win) - 1) (by omega)
      have hc := ecdh4Cneg_toMont ht.2.1 ht.2.2.2 (decide (boothSign (boothWin5 k win) = 1))
      by_cases hs : boothSign (boothWin5 k win) = 1
      · simpa [hs] using hc
      · simpa [hs] using hc

private theorem mkMadd_hom {a : Ecdh4Acc} {q : J2yPt} {qx qy qxStd qyStd : Nat} {zeroQ : Bool}
    (hAcc : AccMontRep a q)
    (hqxLt : qx < 2 ^ 256) (hqyLt : qy < 2 ^ 256)
    (hqxM : qx % p256 = toMont qxStd) (hqyM : qy % p256 = toMont qyStd) :
    let m := mkMadd a qx qy zeroQ
    let ms := madd2y q qxStd qyStd zeroQ
    AccMontRep m.accOut ms.1 ∧
    m.zeroP = decide (q.Z % p256 = 0) ∧
    m.z3 < 2 ^ 256 ∧ m.rVal < 2 ^ 256 ∧
    m.z3 % p256 = toMont ms.2.1 ∧ m.rVal % p256 = toMont ms.2.2 := by
  dsimp only [mkMadd, madd2y]
  have hZpEq : decide (ecdh4Freeze a.z = 0) = decide (q.Z % p256 = 0) := by
    have hiff : ecdh4Freeze a.z = 0 ↔ q.Z % p256 = 0 := by
      unfold ecdh4Freeze
      rw [hAcc.2.2.2.2.2.2.1]
      constructor
      · intro h0
        have := (fromMont_eq_zero_iff (toMont q.Z)).mpr
          (by rw [Nat.mod_eq_of_lt (toMont_lt _)]; exact h0)
        rwa [fromMont_toMont] at this
      · intro h0
        rw [← toMont_mod_eq q.Z, h0]
        decide
    by_cases h : q.Z % p256 = 0
    · simp [h, hiff.mpr h]
    · simp [h, mt hiff.mp h]
  have hU2 := ecdh4Mul_toMont hqxLt hAcc.2.2.2.1 hqxM hAcc.2.2.2.2.2.2.2
  have hH := ecdh4Sub_toMont (ecdh4Mul_lt _ _) hAcc.1 hU2 hAcc.2.2.2.2.1
  have hH2 := ecdh4Dbl_toMont (ecdh4Sub_lt _ _) hH
  have hZ1_3 := ecdh4Mul_toMont hAcc.2.2.1 hAcc.2.2.2.1 hAcc.2.2.2.2.2.2.1 hAcc.2.2.2.2.2.2.2
  have hS2p := ecdh4Mul_toMont hqyLt (ecdh4Mul_lt _ _) hqyM hZ1_3
  have hI := ecdh4Sqr_toMont (ecdh4Dbl_lt _) hH2
  have hR := ecdh4Sub_toMont (ecdh4Mul_lt _ _) hAcc.2.1 hS2p hAcc.2.2.2.2.2.1
  have hR2 := ecdh4Sqr_toMont (ecdh4Sub_lt _ _) hR
  have hZ3 := ecdh4Mul_toMont (ecdh4Dbl_lt _) hAcc.2.2.1 hH2 hAcc.2.2.2.2.2.2.1
  have hZsqOut := ecdh4Sqr_toMont (ecdh4Mul_lt _ _) hZ3
  have hJ := ecdh4Mul_toMont (ecdh4Sub_lt _ _) (ecdh4Sqr_lt _) hH hI
  have hV := ecdh4Mul_toMont hAcc.1 (ecdh4Sqr_lt _) hAcc.2.2.2.2.1 hI
  have h2V := ecdh4Dbl_toMont (ecdh4Mul_lt _ _) hV
  have hX3a := ecdh4Sub_toMont (ecdh4Sqr_lt _) (ecdh4Mul_lt _ _) hR2 hJ
  have hX3 := ecdh4Sub_toMont (ecdh4Sub_lt _ _) (ecdh4Dbl_lt _) hX3a h2V
  have hdV := ecdh4Sub_toMont (ecdh4Mul_lt _ _) (ecdh4Sub_lt _ _) hV hX3
  have hP1 := ecdh4Mul_toMont (ecdh4Sub_lt _ _) (ecdh4Sub_lt _ _) hR hdV
  have hP2 := ecdh4Mul_toMont (ecdh4Mul_lt _ _) hAcc.2.1 hJ hAcc.2.2.2.2.2.1
  have hP12 := ecdh4Sub_toMont (ecdh4Mul_lt _ _) (ecdh4Mul_lt _ _) hP1 hP2
  have hY3 := ecdh4Dbl_toMont (ecdh4Sub_lt _ _) hP12
  refine ⟨?_, hZpEq, ecdh4Mul_lt _ _, ecdh4Sub_lt _ _, hZ3, hR⟩
  cases zeroQ
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true, hZpEq, madd2yCore]
    by_cases hZ0 : q.Z % p256 = 0
    · simp only [hZ0, decide_true, beq_self_eq_true, ↓reduceIte]
      have h1sq : fpSqr 1 = 1 := by decide
      exact ⟨hqxLt, hqyLt, ecdh4R_lt, ecdh4R_lt, hqxM, hqyM, ecdh4R_mod, h1sq.symm ▸ ecdh4R_mod⟩
    · simp only [hZ0, decide_false, beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
      exact ⟨ecdh4Sub_lt _ _, ecdh4Dbl_lt _, ecdh4Mul_lt _ _, ecdh4Sqr_lt _,
        hX3, hY3, hZ3, hZsqOut⟩
  · simp only [↓reduceIte]
    exact hAcc

private theorem ecdh4MainAcc_hom {k : Nat} {tblX tblY : Nat → Nat} {tbl : Nat → Nat × Nat}
    {px py : Nat}
    (hTbl : ∀ j < 8, tblX j < 2 ^ 256 ∧ tblY j < p256 ∧
      tblX j % p256 = toMont (tbl j).1 ∧ tblY j % p256 = toMont (tbl j).2)
    (hTbl0X : tblX 0 % p256 = toMont px) (hTbl0Y : tblY 0 % p256 = toMont (fpAdd py py)) :
    ∀ d : Nat, d ≤ 63 →
      AccMontRep (ecdh4MainAcc k tblX tblY d) (ecdh4LoopAux tbl px py k d) := by
  intro d
  induction d with
  | zero =>
    intro _
    simp only [ecdh4MainAcc, mkWin64Acc, ecdh4LoopAux, ecdh4Win64Init]
    by_cases hb : (k / 2 ^ 255) % 2 = 1
    · simp only [hb, ↓reduceIte]
      have h0 := hTbl 0 (by decide)
      have h1sq : fpSqr 1 = 1 := by decide
      exact ⟨h0.1, Nat.lt_trans h0.2.1 p256_lt_pow256, ecdh4R_lt, ecdh4R_lt,
        hTbl0X, hTbl0Y, ecdh4R_mod, h1sq.symm ▸ ecdh4R_mod⟩
    · simp only [hb, ↓reduceIte]
      have h0sq : fpSqr 0 = 0 := by decide
      exact ⟨zero_lt_pow256, zero_lt_pow256, zero_lt_pow256, zero_lt_pow256,
        by decide, by decide, by decide, by rw [h0sq]; decide⟩
  | succ m ih =>
    intro hm
    have hPrev := ih (by omega)
    simp only [ecdh4MainAcc, ecdh4LoopAux, ecdh4WinStep]
    have h64 : 64 - (m + 1) = 63 - m := by omega
    rw [h64]
    have hd4 := mkDbl4_hom (k := k) (win := 63 - m) hTbl hPrev
    exact (mkMadd_hom hd4.1 hd4.2.1 hd4.2.2.1 hd4.2.2.2.1 hd4.2.2.2.2).1

private theorem ecdh4Stage8_hom {k : Nat} {tblX tblY : Nat → Nat} {tbl : Nat → Nat × Nat}
    {acc : Ecdh4Acc} {q : J2yPt}
    (hTbl : ∀ j < 8, tblX j < 2 ^ 256 ∧ tblY j < p256 ∧
      tblX j % p256 = toMont (tbl j).1 ∧ tblY j % p256 = toMont (tbl j).2)
    (hAcc : AccMontRep acc q) :
    let d4 := mkDbl4 k 0 tblX tblY acc
    let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
    let eqFlag := decide (ecdh4Freeze m.z3 = 0) && decide (ecdh4Freeze m.rVal = 0) &&
      !m.zeroP && !m.zeroQ
    let (pA, pT) := calcAPre d4.accOut.x d4.accOut.zsq
    let dbl1 := mkDblStep d4.accOut (ecdh4Mul pA pT) false
    let xFin := if eqFlag then dbl1.xNew else m.accOut.x
    let zFin := if eqFlag then dbl1.zNew else m.accOut.z
    let Q := ecdh4Win0Body tbl k q
    xFin < 2 ^ 256 ∧ zFin < 2 ^ 256 ∧
    xFin % p256 = toMont Q.X ∧ zFin % p256 = toMont Q.Z := by
  dsimp only
  have hWin0D4 := mkDbl4_hom (k := k) (win := 0) hTbl hAcc
  have hWin0M := mkMadd_hom (zeroQ := decide (boothMag (boothWin5 k 0) = 0))
    hWin0D4.1 hWin0D4.2.1 hWin0D4.2.2.1 hWin0D4.2.2.2.1 hWin0D4.2.2.2.2
  have hPreDbl1 := calcAPre_hom hWin0D4.1
  have hDbl1 := mkDblStep_hom false hWin0D4.1 (ecdh4Mul_lt _ _) hPreDbl1.2.2.2.2
  let d4 := mkDbl4 k 0 tblX tblY acc
  let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
  let r4 := dbl2y (dbl2y (dbl2y (dbl2y q)))
  let mag := boothMag (boothWin5 k 0)
  let sgn := boothSign (boothWin5 k 0)
  let qxStd := if mag = 0 then 0 else (tbl (mag - 1)).1
  let qyRawStd := if mag = 0 then 0 else (tbl (mag - 1)).2
  let qyStd := if sgn = 1 then fpSub 0 qyRawStd else qyRawStd
  let ms := madd2y r4 qxStd qyStd (decide (mag = 0))
  have hzm : m.z3 % p256 = toMont ms.2.1 := hWin0M.2.2.2.2.1
  have hrm : m.rVal % p256 = toMont ms.2.2 := hWin0M.2.2.2.2.2
  have hZ3Iff : ecdh4Freeze m.z3 = 0 ↔ ms.2.1 % p256 = 0 := by
    unfold ecdh4Freeze
    rw [hzm]
    constructor
    · intro h0
      have := (fromMont_eq_zero_iff _).mpr (by rw [Nat.mod_eq_of_lt (toMont_lt _)]; exact h0)
      rwa [fromMont_toMont] at this
    · intro h0
      rw [← toMont_mod_eq ms.2.1, h0]
      exact zero_mod_toMont.symm
  have hRIff : ecdh4Freeze m.rVal = 0 ↔ ms.2.2 % p256 = 0 := by
    unfold ecdh4Freeze
    rw [hrm]
    constructor
    · intro h0
      have := (fromMont_eq_zero_iff _).mpr (by rw [Nat.mod_eq_of_lt (toMont_lt _)]; exact h0)
      rwa [fromMont_toMont] at this
    · intro h0
      rw [← toMont_mod_eq ms.2.2, h0]
      exact zero_mod_toMont.symm
  have hEqMatch :
      (decide (ecdh4Freeze m.z3 = 0) && decide (ecdh4Freeze m.rVal = 0) &&
        !m.zeroP && !m.zeroQ) =
      decide (ms.2.1 % p256 = 0 ∧ ms.2.2 % p256 = 0 ∧
        !(decide (r4.Z % p256 = 0)) ∧ !(decide (mag = 0))) := by
    have hZp : m.zeroP = decide (r4.Z % p256 = 0) := hWin0M.2.1
    have hZq : m.zeroQ = decide (mag = 0) := rfl
    rw [hZp, hZq]
    by_cases h1 : ecdh4Freeze m.z3 = 0 <;>
    by_cases h2 : ecdh4Freeze m.rVal = 0 <;>
    simp [h1, h2, hZ3Iff.mp, mt hZ3Iff.mpr, hRIff.mp, mt hRIff.mpr]
  have hQeq : ecdh4Win0Body tbl k q =
      if (decide (ecdh4Freeze m.z3 = 0) && decide (ecdh4Freeze m.rVal = 0) &&
          !m.zeroP && !m.zeroQ)
      then dbl2y r4 else ms.1 := by
    unfold ecdh4Win0Body ecdh4WinStep
    dsimp only
    rw [← hEqMatch]
  rw [hQeq]
  change (if (decide (ecdh4Freeze m.z3 = 0) && decide (ecdh4Freeze m.rVal = 0) &&
      !m.zeroP && !m.zeroQ) then _ else _) < 2 ^ 256 ∧ _
  split
  · exact ⟨hDbl1.1.1, hDbl1.1.2.2.1, hDbl1.1.2.2.2.2.1, hDbl1.1.2.2.2.2.2.2.1⟩
  · exact ⟨hWin0M.1.1, hWin0M.1.2.2.1, hWin0M.1.2.2.2.2.1, hWin0M.1.2.2.2.2.2.2.1⟩

/-- **End-to-End Word-Model Equivalence Theorem (`ecdh4Model_out_eq_expected`):**
For every valid NIST P-256 ECDH input `inp = (kW, pxW, pyW)`, the exact 10-stage deterministic
word-level model `mkEcdh4Model` produces `sharedOut` whose 8 LE words equal
`ecdh4ExpectedOutWords inp` (directly over `FiatCrypto.P256Ecc.p256ScalarMul`)! -/
private theorem ecdh4Sg2_out_aux {k px py xFin zFin dOut d2 sharedOut : Nat}
    {tbl : Nat → Nat × Nat} (s : DivstepState)
    (hPO : P256PrimeOrder (.pt px py)) (hTblOk : Ecdh4TableOk (.pt px py) tbl)
    (hk1 : 1 ≤ k) (hkLt : k < n256)
    (hxLt : xFin < 2 ^ 256)
    (hxM : xFin % p256 = toMont (ecdh4ScalarMulJ2y tbl px py k).X)
    (hzFr : ecdh4Freeze zFin = toMont (ecdh4ScalarMulJ2y tbl px py k).Z)
    (hiter : divstep2Iter safeGcdSteps600 1 (p256 : Int)
      ((toMont (ecdh4ScalarMulJ2y tbl px py k).Z : Nat) : Int) =
      (-(2 * s.m + 1), s.f, s.g, ⟨s.mat.u, s.mat.v, s.mat.q, s.mat.r⟩))
    (hdOut : dOut = ((s.f * s.mat.v * (constE0Fin : Int)).emod (p256 : Int)).toNat)
    (hd2 : d2 = ecdh4Sqr dOut) (hsh : sharedOut = ecdh4Freeze (ecdh4Mul xFin d2)) :
    ecdh4Freeze zFin ≠ 0 ∧ sharedOut = (p256ScalarMul k px py).1 := by
  have hProto := ecdh4Protocol_eq_p256ScalarMul hPO hTblOk hk1 hkLt
  dsimp only at hProto
  have hSg2Nz : ecdh4Freeze zFin ≠ 0 := by
    rw [hzFr]
    intro h0
    have := (fromMont_eq_zero_iff (toMont (ecdh4ScalarMulJ2y tbl px py k).Z)).mpr
      (by rw [Nat.mod_eq_of_lt (toMont_lt _)]; exact h0)
    rw [fromMont_toMont] at this
    exact hProto.1 this
  have hOutEq := hProto.2 (-(2 * s.m + 1)) s.f s.g
    ⟨s.mat.u, s.mat.v, s.mat.q, s.mat.r⟩ hiter
  have hdOutLt : dOut < 2 ^ 256 := by
    have hpPos : (0 : Int) < (p256 : Int) := by exact_mod_cast p256_pos
    have h1 := Int.emod_lt_of_pos (s.f * s.mat.v * (constE0Fin : Int)) hpPos
    have hlt : dOut < p256 := by
      rw [hdOut]
      exact (Int.toNat_lt' (by exact_mod_cast p256_pos)).mpr h1
    exact Nat.lt_trans hlt p256_lt_pow256
  have hd2M : d2 % p256 = montSqr dOut := hd2 ▸ ecdh4Sqr_mod hdOutLt
  have hShEq : sharedOut = (p256ScalarMul k px py).1 := by
    rw [hsh]
    unfold ecdh4Freeze
    rw [ecdh4Mul_mod hxLt (hd2 ▸ ecdh4Sqr_lt _)]
    have hm : montMul xFin d2 =
        montMul (toMont (ecdh4ScalarMulJ2y tbl px py k).X) (montSqr dOut) := by
      unfold montMul LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath.p256MontMul
      rw [Nat.mul_mod, Nat.mul_mod xFin d2, hxM, hd2M, ← Nat.mul_mod]
    rw [hm, hdOut]
    exact hOutEq
  exact ⟨hSg2Nz, hShEq⟩

theorem ecdh4Model_out_eq_expected {inp : P256Ecdh4Input} (hV : P256Ecdh4ValidInput inp) :
    let k := ecdh4WordsVal inp.1
    let px := ecdh4WordsVal inp.2.1
    let py := ecdh4WordsVal inp.2.2
    let M := mkEcdh4Model k px py
    M.sg1.zFr ≠ 0 ∧ M.sg2.zFr ≠ 0 ∧
    w8OfNat M.sharedOut = ecdh4ExpectedOutWords inp := by
  rcases hV with ⟨hkL, hxL, hyL, hk1, hkLt, hPO⟩
  let k := ecdh4WordsVal inp.1
  let px := ecdh4WordsVal inp.2.1
  let py := ecdh4WordsVal inp.2.2
  have hpxLt : px < 2 ^ 256 := by
    have := ecdh4WordsVal_lt inp.2.1
    rwa [hxL] at this
  have hpyLt : py < 2 ^ 256 := by
    have := ecdh4WordsVal_lt inp.2.2
    rwa [hyL] at this
  have hBw := ecdh4Bwd_hom hPO hpxLt hpyLt
  rcases hBw with ⟨hInv8Ok, hTblM⟩
  let st1 := mkStage1 px py
  let st2 := mkStage2 st1
  let fwd6 := ecdh4FwdRun st1 st2 6
  let sg1 := mkSgRun fwd6.zCur constE0Mont
  let bwd7 := ecdh4BwdRun fwd6 sg1.dOut 7
  let invZ8Std := fromMont sg1.dOut
  let tbl := ecdh4PrecompTbl px py invZ8Std
  have hTblOk : Ecdh4TableOk (.pt px py) tbl := (ecdh4PrecompTbl_ok hPO).2 invZ8Std hInv8Ok
  have hFwd6 := ecdh4Fwd_hom hpxLt hpyLt 6 (Nat.le_refl 6)
  have hSg1Nz : sg1.zFr ≠ 0 := by
    change ecdh4Freeze fwd6.zCur ≠ 0
    unfold ecdh4Freeze
    rw [hFwd6.2.2.2.2.2.2.2.2.2.1]
    intro h0
    have := (fromMont_eq_zero_iff (toMont (precompForward px py 6).pCur.Z)).mpr
      (by rw [Nat.mod_eq_of_lt (toMont_lt _)]; exact h0)
    rw [fromMont_toMont] at this
    exact (ecdh4PrecompTbl_ok hPO).1 this
  have hTbl0X : bwd7.tblX 0 % p256 = toMont px := by
    have h0 : bwd7.tblX 0 % p256 = toMont (tbl 0).1 := (hTblM 0 (by decide)).2.2.1
    have hOk0 := hTblOk 0 (by decide)
    dsimp only [affMulNat] at hOk0
    rw [h0, ← toMont_mod_eq (tbl 0).1, hOk0.1, toMont_mod_eq]
  have hTbl0Y : bwd7.tblY 0 % p256 = toMont (fpAdd py py) := by
    have h0 : bwd7.tblY 0 % p256 = toMont (tbl 0).2 := (hTblM 0 (by decide)).2.2.2
    have hOk0 := hTblOk 0 (by decide)
    dsimp only [affMulNat] at hOk0
    rw [h0, ← toMont_mod_eq (tbl 0).2, hOk0.2]
  have hMain : ∀ dMain : Nat, dMain = 63 →
      let M := mkEcdh4ModelAux dMain k px py
      M.sg1.zFr ≠ 0 ∧ M.sg2.zFr ≠ 0 ∧
      w8OfNat M.sharedOut = ecdh4ExpectedOutWords inp := by
    intro dMain hdMain
    have hAcc := ecdh4MainAcc_hom (k := k) hTblM hTbl0X hTbl0Y dMain (hdMain ▸ Nat.le_refl 63)
    let M := mkEcdh4ModelAux dMain k px py
    let Q := ecdh4Win0Body tbl k (ecdh4LoopAux tbl px py k dMain)
    have hFinRep : M.xFin < 2 ^ 256 ∧ M.zFin < 2 ^ 256 ∧
        M.xFin % p256 = toMont Q.X ∧ M.zFin % p256 = toMont Q.Z :=
      ecdh4Stage8_hom hTblM hAcc
    have hQeq : Q = ecdh4ScalarMulJ2y tbl px py k := by
      subst hdMain; rfl
    rw [hQeq] at hFinRep
    have hSg2Fr : ecdh4Freeze M.zFin = toMont (ecdh4ScalarMulJ2y tbl px py k).Z := hFinRep.2.2.2
    have hRes := ecdh4Sg2_out_aux (dOut := M.sg2.dOut) (d2 := M.d2) (sharedOut := M.sharedOut)
      (sgStateAt (toMont (ecdh4ScalarMulJ2y tbl px py k).Z) 20)
      hPO hTblOk hk1 hkLt hFinRep.1 hFinRep.2.2.1 hSg2Fr
      (sgStateAt_20_to_divstep2Iter (toMont (ecdh4ScalarMulJ2y tbl px py k).Z))
      (by
        have h1 : M.sg2.dOut = (mkSgRun M.zFin constE0Fin).dOut := rfl
        rw [h1, mkSgRun_dOut M.zFin constE0Fin]
        exact congrArg (fun x =>
          (((sgStateAt x 20).f * (sgStateAt x 20).mat.v *
            (constE0Fin : Int)).emod (p256 : Int)).toNat) hSg2Fr)
      rfl rfl
    refine ⟨hSg1Nz, hRes.1, ?_⟩
    unfold w8OfNat ecdh4ExpectedOutWords
    rw [hRes.2]
  exact hMain 63 rfl

/-! ## 5. Diffie-Hellman Shared-Secret Symmetry & Constructive Generator Witness -/

/-- Exact prime-order subgroup membership predicate: `P` is on NIST P-256, `P ≠ inf`, and
`n256 · P = inf`. -/
def P256OrderN (P : AffPt) : Prop :=
  P.onCurve ∧ P ≠ .inf ∧ affMulNat n256 P = .inf

private theorem affMulInt_eq_inf_of_mul_nat {P : AffPt} (hP : P.onCurve)
    {q : Nat} (hq : affMulNat q P = .inf) (z : Int) :
    affMulInt (z * (q : Int)) P = .inf := by
  have h1 : affMulInt ((q : Int) * z) P = affMulNat q (affMulInt z P) := by
    rw [affMulInt_mul_nat hP q z]
  have h2 : affMulNat q (affMulInt z P) = affMulInt z (affMulNat q P) := by
    cases z with
    | ofNat a =>
      change affMulNat q (affMulNat a P) = affMulNat a (affMulNat q P)
      rw [← affMulNat_mul hP, ← affMulNat_mul hP, Nat.mul_comm]
    | negSucc a =>
      have hNegMul : ∀ (n : Nat) (Q : AffPt), Q.onCurve →
          affMulNat n (affNeg Q) = affNeg (affMulNat n Q) := by
        intro n Q hQ
        induction n with
        | zero => rfl
        | succ k ih =>
          simp only [affMulNat, ih]
          exact (affNeg_add (affMulNat_onCurve hQ k) hQ).symm
      change affMulNat q (affNeg (affMulNat (a + 1) P)) = affNeg (affMulNat (a + 1) (affMulNat q P))
      rw [hNegMul q _ (affMulNat_onCurve hP _), ← affMulNat_mul hP, ← affMulNat_mul hP,
        Nat.mul_comm]
  rw [Int.mul_comm z (q : Int), h1, h2, hq]
  have hInf : ∀ n : Nat, affMulNat n .inf = .inf := fun n => by
    induction n with
    | zero => rfl
    | succ k ih => simp [affMulNat, ih, affAdd]
  cases z with
  | ofNat a => exact hInf a
  | negSucc a => change affNeg (affMulNat (a + 1) .inf) = .inf; rw [hInf]; rfl

private theorem affMulNat_gcd_inf {P : AffPt} (hP : P.onCurve) :
    ∀ (b a : Nat), affMulNat a P = .inf → affMulNat b P = .inf →
      affMulNat (Nat.gcd a b) P = .inf := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a ha hb
    by_cases hb0 : b = 0
    · subst hb0
      simpa using ha
    · have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb0)
      have hrem : affMulNat (a % b) P = .inf := by
        have hdmN : b * (a / b) + a % b = a := Nat.div_add_mod a b
        have hdmI : (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) = (a : Int) := by
          exact_mod_cast hdmN
        have hdm : ((a % b : Nat) : Int) = (a : Int) + (-((a / b : Nat) : Int)) * (b : Int) := by
          grind
        have h1 : affMulInt ((a % b : Nat) : Int) P = affMulNat (a % b) P := rfl
        rw [← h1, hdm, affMulInt_add hP, affMulInt_eq_inf_of_mul_nat hP hb]
        change affAdd (affMulNat a P) .inf = .inf
        rw [ha]
        rfl
      have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm a b, Nat.gcd_rec, Nat.gcd_comm]
      rw [hgcd]
      exact ih (a % b) hlt b hb hrem

private theorem p256OrderN_implies_primeOrder_aux (q : Nat) (hq : IsPrime q)
    {P : AffPt} (hOn : P.onCurve) (hNe : P ≠ .inf) (hOrd : affMulNat q P = .inf) :
    ∀ m : Nat, 1 ≤ m → m < q → affMulNat m P ≠ .inf := by
  intro m hm1 hmLt hInf
  have hcop : Nat.gcd q m = 1 := by
    have hd : Nat.gcd q m ∣ q := Nat.gcd_dvd_left q m
    rcases hq.2 _ hd with h1 | hqEq
    · exact h1
    · exfalso
      have hqm : q ∣ m := hqEq ▸ Nat.gcd_dvd_right q m
      have := Nat.le_of_dvd (by omega) hqm
      omega
  have h1 := affMulNat_gcd_inf hOn m q hOrd hInf
  rw [hcop] at h1
  exact hNe h1

theorem p256OrderN_implies_primeOrder {P : AffPt} (h : P256OrderN P) : P256PrimeOrder P :=
  ⟨h.1, h.2.1, p256OrderN_implies_primeOrder_aux n256 n256_isPrime h.1 h.2.1 h.2.2⟩

/-- **Diffie-Hellman Commutativity (`ecdh4_dh_symmetry`):**
For any order-`n256` NIST P-256 base point `P = (px, py)` (such as the official generator `G`)
and any valid secret scalars `1 ≤ kA, kB < n256`:
1. Both public keys `pA = kA · P` and `pB = kB · P` satisfy `P256PrimeOrder`, and
2. Alice's shared secret `x(kA · pB)` equals Bob's shared secret `x(kB · pA)`! -/
theorem ecdh4_dh_symmetry {kA kB px py : Nat}
    (hkA1 : 1 ≤ kA) (hkA : kA < n256) (hkB1 : 1 ≤ kB) (hkB : kB < n256)
    (hOrd : P256OrderN (.pt px py)) :
    let pA := p256ScalarMul kA px py
    let pB := p256ScalarMul kB px py
    P256PrimeOrder (.pt pA.1 pA.2) ∧ P256PrimeOrder (.pt pB.1 pB.2) ∧
    (p256ScalarMul kA pB.1 pB.2).1 = (p256ScalarMul kB pA.1 pA.2).1 := by
  have hPO := p256OrderN_implies_primeOrder hOrd
  have hMulOrd : ∀ {s : Nat}, 1 ≤ s → s < n256 →
      ∃ ox oy, affMulNat s (.pt px py) = .pt ox oy ∧
        p256ScalarMul s px py = (ox, oy) ∧
        P256OrderN (.pt ox oy) := by
    intro s hs1 hsLt
    have hNe : affMulNat s (.pt px py) ≠ .inf := hPO.2.2 s hs1 hsLt
    have hOc : (affMulNat s (.pt px py)).onCurve := affMulNat_onCurve hOrd.1 s
    cases hPt : affMulNat s (.pt px py) with
    | inf => exact absurd hPt hNe
    | pt ox oy =>
      rw [hPt] at hOc
      have hSc := p256ScalarMul_eq_affMulNat (Nat.lt_trans hsLt n256_lt_pow256) hOrd.1 hPt
      refine ⟨ox, oy, rfl, hSc, hOc, by simp, ?_⟩
      rw [← hPt, ← affMulNat_mul hOrd.1, Nat.mul_comm, affMulNat_mul hOrd.1, hOrd.2.2]
      have hInf : ∀ n : Nat, affMulNat n .inf = .inf := fun n => by
        induction n with
        | zero => rfl
        | succ k ih => simp [affMulNat, ih, affAdd]
      exact hInf s
  obtain ⟨ax, ay, hA_aff, hA_sc, hA_ord⟩ := hMulOrd hkA1 hkA
  obtain ⟨bx, by_, hB_aff, hB_sc, hB_ord⟩ := hMulOrd hkB1 hkB
  have hA_po := p256OrderN_implies_primeOrder hA_ord
  have hB_po := p256OrderN_implies_primeOrder hB_ord
  have hAB_eq : affMulNat kA (.pt bx by_) = affMulNat kB (.pt ax ay) := by
    rw [← hB_aff, ← hA_aff, ← affMulNat_mul hOrd.1, ← affMulNat_mul hOrd.1, Nat.mul_comm]
  have hAB_ne : affMulNat kA (.pt bx by_) ≠ .inf := hB_po.2.2 kA hkA1 hkA
  cases hShared : affMulNat kA (.pt bx by_) with
  | inf => exact absurd hShared hAB_ne
  | pt sx sy =>
    have hBA_sh : affMulNat kB (.pt ax ay) = .pt sx sy := hAB_eq.symm.trans hShared
    have hScA := p256ScalarMul_eq_affMulNat (Nat.lt_trans hkA n256_lt_pow256) hB_ord.1 hShared
    have hScB := p256ScalarMul_eq_affMulNat (Nat.lt_trans hkB n256_lt_pow256) hA_ord.1 hBA_sh
    dsimp only
    rw [hA_sc, hB_sc]
    exact ⟨hA_po, hB_po, (congrArg Prod.fst hScA).trans (congrArg Prod.fst hScB).symm⟩

section SampleWitness
set_option exponentiation.threshold 600

/-- Constructive proof that the official NIST P-256 generator `G = (Gx, Gy)` has exact prime
order `n256` (`P256OrderN (.pt Gx Gy)`). -/
theorem p256G_orderN : P256OrderN (.pt Gx Gy) :=
  ⟨⟨by decide, by decide, by decide⟩, by simp, p256G_mul_n256_eq_inf⟩

theorem p256G_primeOrder : P256PrimeOrder (.pt Gx Gy) :=
  p256OrderN_implies_primeOrder p256G_orderN

/-- Concrete valid NIST P-256 ECDH input `(k = 1, P = G)` witnessing non-vacuity. -/
def ecdh4SampleInput : P256Ecdh4Input :=
  (w8OfNat 1, w8OfNat Gx, w8OfNat Gy)

theorem ecdh4SampleInput_valid : P256Ecdh4ValidInput ecdh4SampleInput := by
  have h1 : ecdh4WordsVal (w8OfNat 1) = 1 :=
    ecdh4WordsVal_natToWords32 8 1 (by decide)
  have hGx : ecdh4WordsVal (w8OfNat Gx) = Gx :=
    ecdh4WordsVal_natToWords32 8 Gx (by decide)
  have hGy : ecdh4WordsVal (w8OfNat Gy) = Gy :=
    ecdh4WordsVal_natToWords32 8 Gy (by decide)
  refine ⟨ecdh4NatToWords32_length 8 1, ecdh4NatToWords32_length 8 Gx,
    ecdh4NatToWords32_length 8 Gy, ?_, ?_, ?_⟩
  · dsimp only [ecdh4SampleInput]; rw [h1]; decide
  · dsimp only [ecdh4SampleInput]; rw [h1]; decide
  · dsimp only [ecdh4SampleInput]; rw [hGx, hGy]; exact p256G_primeOrder

end SampleWitness

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio


