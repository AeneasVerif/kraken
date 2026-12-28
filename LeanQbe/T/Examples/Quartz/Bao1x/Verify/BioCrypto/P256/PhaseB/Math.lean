/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256SafeGcdMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SwarDivstepMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.SeqCore
public import LeanQbe.T.Examples.BoringSsl.Ref.EcdsaP256

/-!
# Pure Mathematical Bridge for `p256_1core_phase_b_ecdsa` (`P256.PhaseB.Math`)

Zero-Kraken-TCB mathematical lemmas backing every kernel in `p256_1core_phase_b_ecdsa.S`:
1. Two's-complement multi-limb evaluation `evalSigned32` and exact RV32IM+Zmmul MAC / shift
   identities (`mul`/`mulhsu`/`mulh`/`mulhu`, `srai`-carry, `30`-bit and `24`-bit limb merges).
2. Unconditional shrinking-limb bounds for all 20 SafeGCD batches via the 1-line quadratic
   Lyapunov function `Q(X, Y) = X^2 - X*Y + 2*Y^2` (`rho = 5/6`) combined with forward
   monotonicity `|f|, |g| ≤ n256` and the 3-line backwards bound `|f_s| + |g_s| ≤ 2^(600 - s)`.
3. E15 growing-limb unreduced `(d, e)` bounds (`|d_b|, |e_b| ≤ 2^(30*b)` for `b = 1..8`),
   `ct_promote_n`, `.Lmn_red_1step` sparse-`N` + `snez` carry exactness, `mul_inv2_88_n`
   (`2×32 + 24`-bit reduction), and end-to-end equivalence with `BoringSsl.Ref.EcdsaP256`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.BoringSsl.Ref

@[expose] public section

/-! ## 1. Signed Multi-Limb Evaluation & Exact RV32IM+Zmmul MAC Identities -/

/-- Two's-complement radix-`2^32` evaluation of a little-endian word list (lower limbs unsigned,
top limb signed `s32`). -/
noncomputable def evalSigned32 : List (BitVec 32) → Int
  | [] => 0
  | [w] => w.toInt
  | w :: rest => (w.toNat : Int) + (2 ^ 32 : Int) * evalSigned32 rest

theorem evalSigned32_singleton (w : BitVec 32) : evalSigned32 [w] = w.toInt := rfl

theorem evalSigned32_cons_cons (w₁ w₂ : BitVec 32) (rest : List (BitVec 32)) :
    evalSigned32 (w₁ :: w₂ :: rest) =
      (w₁.toNat : Int) + (2 ^ 32 : Int) * evalSigned32 (w₂ :: rest) := rfl

theorem evalSigned32_append_nonempty (xs ys : List (BitVec 32)) (hy : ys ≠ []) :
    evalSigned32 (xs ++ ys) =
      (evalWords32 xs : Int) + (2 ^ (32 * xs.length) : Int) * evalSigned32 ys := by
  induction xs with
  | nil => simp [evalWords32_nil]
  | cons x rest ih =>
    cases h : rest ++ ys with
    | nil => exact absurd h (by simp [hy])
    | cons z zs =>
      rw [List.cons_append, h, evalSigned32_cons_cons, ← h, ih, evalWords32_cons]
      have hpow : (2 : Int) ^ (32 * (rest.length + 1)) =
          (2 : Int) ^ 32 * (2 : Int) ^ (32 * rest.length) := by
        rw [Nat.mul_add, Nat.mul_one, Int.pow_add, Int.mul_comm]
      simp only [List.length_cons, Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
        show ((2 : Nat) : Int) = 2 from rfl, hpow]
      grind

theorem evalSigned32_of_unsigned_zero (ws : List (BitVec 32)) :
    evalSigned32 (ws ++ [0#32]) = (evalWords32 ws : Int) := by
  rw [evalSigned32_append_nonempty ws [0#32] (by simp), evalSigned32_singleton]
  simp

theorem evalSigned32_eq_evalWords32_sub (ws : List (BitVec 32)) (hne : ws ≠ []) :
    evalSigned32 ws =
      (evalWords32 ws : Int) -
        (if (ws.getLast hne).toInt < 0 then (2 ^ (32 * ws.length) : Int) else 0) := by
  induction ws with
  | nil => exact absurd rfl hne
  | cons w rest ih =>
    cases rest with
    | nil =>
      have := w.isLt
      simp only [evalSigned32, evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero,
        List.getLast_singleton, List.length_singleton, Nat.mul_one, BitVec.toInt_eq_toNat_cond]
      split <;> omega
    | cons w2 tl =>
      have hne' : w2 :: tl ≠ [] := by simp
      rw [evalSigned32_cons_cons, ih hne', evalWords32_cons, List.getLast_cons hne',
        show (2 : Int) ^ (32 * (w :: w2 :: tl).length) =
          (2 : Int) ^ 32 * (2 : Int) ^ (32 * (w2 :: tl).length) by
          simp only [List.length_cons]
          rw [Nat.mul_add, Nat.mul_one, Int.pow_add, Int.mul_comm]]
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
        show ((2 : Nat) : Int) = 2 from rfl]
      split <;> grind

theorem evalSigned32_mod_pow32 (ws : List (BitVec 32)) (hne : ws ≠ []) :
    evalSigned32 ws % (2 ^ 32 : Int) = ((ws.head hne).toNat : Int) := by
  cases ws with
  | nil => exact absurd rfl hne
  | cons w rest =>
    have hw := w.isLt
    cases rest with
    | nil =>
      simp only [evalSigned32, List.head_cons, BitVec.toInt_eq_toNat_cond]
      split <;> omega
    | cons w2 tl =>
      simp only [evalSigned32_cons_cons, List.head_cons]
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by
        exact_mod_cast hw)]

theorem evalSigned32_bounds (ws : List (BitVec 32)) (hne : ws ≠ []) :
    -(2 ^ (32 * ws.length - 1) : Int) ≤ evalSigned32 ws ∧
    evalSigned32 ws < (2 ^ (32 * ws.length - 1) : Int) := by
  induction ws with
  | nil => exact absurd rfl hne
  | cons w rest ih =>
    cases rest with
    | nil => exact ⟨w.le_toInt, w.toInt_lt⟩
    | cons w2 tl =>
      have ⟨hlo, hhi⟩ := ih (by simp)
      have hw := w.isLt
      have hpow : (2 : Int) ^ (32 * (w :: w2 :: tl).length - 1) =
          (2 : Int) ^ 32 * (2 : Int) ^ (32 * (w2 :: tl).length - 1) := by
        simp only [List.length_cons]
        rw [← Int.pow_add]
        congr 1
        omega
      rw [evalSigned32_cons_cons, hpow]
      omega

/-- Top signed limb's sign bit equals `< 0` of `evalSigned32 ws`. -/
theorem evalSigned32_neg_iff_last_neg (ws : List (BitVec 32)) (hne : ws ≠ []) :
    evalSigned32 ws < 0 ↔ (ws.getLast hne).toInt < 0 := by
  have heq := evalSigned32_eq_evalWords32_sub ws hne
  have hlt : (evalWords32 ws : Int) < (2 : Int) ^ (32 * ws.length) := by
    exact_mod_cast evalWords32_lt_pow ws
  rw [heq]
  split <;> omega

private theorem bv32_mul_ext64_exact (a b : BitVec 32) (p64 : BitVec 64) (av bv : Int)
    (hp64 : p64.toInt = av * bv)
    (ha : av % (2 ^ 32 : Int) = (a.toNat : Int))
    (hb : bv % (2 ^ 32 : Int) = (b.toNat : Int)) :
    ((a * b).toNat : Int) + (2 ^ 32 : Int) * (p64.extractLsb' 32 32).toInt = av * bv := by
  have hlt64 := p64.isLt
  have htop : (p64.extractLsb' 32 32).toNat = p64.toNat / 2 ^ 32 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by omega)
  have hhi : (p64.extractLsb' 32 32).toInt = (av * bv) / (2 ^ 32 : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, htop]
    rw [BitVec.toInt_eq_toNat_cond] at hp64
    split at hp64 <;> split <;> omega
  have hlo : ((a * b).toNat : Int) = (av * bv) % (2 ^ 32 : Int) := by
    rw [Int.mul_emod, ha, hb, BitVec.toNat_mul]
    exact_mod_cast rfl
  rw [hlo, hhi]
  omega

private theorem bv32_toInt_mod_pow32 (x : BitVec 32) : x.toInt % (2 ^ 32 : Int) =
  (x.toNat : Int) := by
  have := x.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega

private theorem int_mul_bounds_63 {a b : Int}
    (ha0 : -(2 ^ 31 : Int) ≤ a) (ha1 : a < (2 ^ 31 : Int))
    (hb0 : -(2 ^ 31 : Int) ≤ b) (hb1 : b < (2 ^ 32 : Int)) :
    -(2 ^ 63 : Int) ≤ a * b ∧ a * b < (2 ^ 63 : Int) := by
  have hab : (a * b).natAbs ≤ 2 ^ 31 * (2 ^ 32 - 1) := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Exact 32×32 unsigned multiply (`mul` + `mulhu`). -/
theorem bv32_mul_mulhu_exact (a b : BitVec 32) :
    (a * b).toNat + 2 ^ 32 * ((a.zeroExtend 64 * b.zeroExtend 64).extractLsb' 32 32).toNat =
      a.toNat * b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  have hprod : a.toNat * b.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega : a.toNat ≤ 2 ^ 32 - 1)
      (by omega : b.toNat ≤ 2 ^ 32 - 1)) (by decide)
  have h64 : (a.zeroExtend 64 * b.zeroExtend 64).toNat = a.toNat * b.toNat := by
    simp only [BitVec.toNat_mul, BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64), Nat.mod_eq_of_lt hprod]
  have hhi : ((a.zeroExtend 64 * b.zeroExtend 64).extractLsb' 32 32).toNat =
      (a.toNat * b.toNat) / 2 ^ 32 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h64]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_mul, hhi]
  omega

/-- Exact 32×32 signed×unsigned multiply (`mul` + `mulhsu`). -/
theorem bv32_mul_mulhsu_exact (s u : BitVec 32) :
    ((s * u).toNat : Int) +
      (2 ^ 32 : Int) * ((s.signExtend 64 * u.zeroExtend 64).extractLsb' 32 32).toInt =
      s.toInt * (u.toNat : Int) := by
  have hu := u.isLt
  have ⟨_, _⟩ := int_mul_bounds_63 s.le_toInt s.toInt_lt (by omega) (by omega : (u.toNat : Int) <
    2 ^ 32)
  refine bv32_mul_ext64_exact s u _ s.toInt (u.toNat : Int) ?_ (bv32_toInt_mod_pow32 s)
    (Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hu))
  have hu64 : (u.zeroExtend 64).toInt = (u.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : u.toNat < 2 ^ 64)]
    split <;> omega
  rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by decide), hu64, Int.bmod_def]
  omega

/-- Exact 32×32 signed×signed multiply (`mul` + `mulh`). -/
theorem bv32_mul_mulh_exact (s t : BitVec 32) :
    ((s * t).toNat : Int) +
      (2 ^ 32 : Int) * ((s.signExtend 64 * t.signExtend 64).extractLsb' 32 32).toInt =
      s.toInt * t.toInt := by
  have ⟨_, _⟩ := int_mul_bounds_63 s.le_toInt s.toInt_lt t.le_toInt (by
    have := t.toInt_lt
    omega)
  refine bv32_mul_ext64_exact s t _ s.toInt t.toInt ?_ (bv32_toInt_mod_pow32 s)
    (bv32_toInt_mod_pow32 t)
  rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by decide),
    BitVec.toInt_signExtend_of_le (by decide), Int.bmod_def]
  omega

/-- Exact `srai(cin, 31) + sltu(lo + cin, cin)` carry identity for adding a signed 32-bit carry
into an unsigned 32-bit limb. -/
theorem signed_add_carry_exact (lo cin : BitVec 32) :
    let s := lo + cin
    let c := cin.sshiftRight 31 + (if s.ult cin then 1#32 else 0#32)
    (s.toNat : Int) + (2 ^ 32 : Int) * c.toInt = (lo.toNat : Int) + cin.toInt ∧
    (-1 ≤ c.toInt ∧ c.toInt ≤ 1) := by
  dsimp only
  have hlo := lo.isLt
  have hcin := cin.isLt
  have hsr : (cin.sshiftRight 31).toInt = if cin.toInt < 0 then -1 else 0 := by
    have := cin.le_toInt
    have := cin.toInt_lt
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    split <;> omega
  have hadd := u32_add_carry_spec cin lo
  rw [BitVec.add_comm cin lo] at hadd
  have hcb : (if (lo + cin).ult cin then 1#32 else 0#32).toInt =
      ((if (lo + cin).ult cin then 1#32 else 0#32).toNat : Int) := by split <;> decide
  have hci : (cin.sshiftRight 31 + (if (lo + cin).ult cin then 1#32 else 0#32)).toInt =
      (cin.sshiftRight 31).toInt + (if (lo + cin).ult cin then 1#32 else 0#32).toInt := by
    rw [BitVec.toInt_add, Int.bmod_def, hsr, hcb]
    have := hadd.2
    split <;> omega
  rw [hci, hsr, hcb]
  have hciCond := BitVec.toInt_eq_toNat_cond cin
  split at hciCond <;> (split <;> omega)

private theorem signed_mac2_step_core (p1 h1 p2 h2 cin : BitVec 32) (t1 t2 : Int) (B : Nat)
    (hB : B < 2 ^ 31)
    (hm1 : (p1.toNat : Int) + (2 ^ 32 : Int) * h1.toInt = t1)
    (hm2 : (p2.toNat : Int) + (2 ^ 32 : Int) * h2.toInt = t2)
    (hsum : (t1 + t2 + cin.toInt).natAbs ≤ B * 2 ^ 32) :
    let lo1 := p1 + p2
    let c1 : BitVec 32 := if lo1.ult p2 then 1#32 else 0#32
    let lo2 := lo1 + cin
    let c2 : BitVec 32 := if lo2.ult cin then 1#32 else 0#32
    let cout := cin.sshiftRight 31 + (h1 + h2) + c1 + c2
    (lo2.toNat : Int) + (2 ^ 32 : Int) * cout.toInt = t1 + t2 + cin.toInt ∧
    cout.toInt.natAbs ≤ B := by
  dsimp only
  have ha1 := u32_add_carry_spec p2 p1
  rw [BitVec.add_comm p2 p1] at ha1
  have ha2 := signed_add_carry_exact (p1 + p2) cin
  have hc1i : (if (p1 + p2).ult p2 then 1#32 else 0#32).toInt =
      ((if (p1 + p2).ult p2 then 1#32 else 0#32).toNat : Int) := by split <;> decide
  have hlo2 := (p1 + p2 + cin).isLt
  have hsumEq : (h1.toInt + h2.toInt + (if (p1 + p2).ult p2 then 1#32 else 0#32).toInt +
      (cin.sshiftRight 31 + (if (p1 + p2 + cin).ult cin then 1#32 else 0#32)).toInt) *
      (2 ^ 32 : Int) = t1 + t2 + cin.toInt - ((p1 + p2 + cin).toNat : Int) := by
    have := ha2.1
    omega
  have hbound : (h1.toInt + h2.toInt + (if (p1 + p2).ult p2 then 1#32 else 0#32).toInt +
      (cin.sshiftRight 31 + (if (p1 + p2 + cin).ult cin then 1#32 else 0#32)).toInt).natAbs ≤ B :=
        by
    omega
  have hre : cin.sshiftRight 31 + (h1 + h2) + (if (p1 + p2).ult p2 then 1#32 else 0#32) +
      (if (p1 + p2 + cin).ult cin then 1#32 else 0#32) =
      h1 + h2 + (if (p1 + p2).ult p2 then 1#32 else 0#32) +
      (cin.sshiftRight 31 + (if (p1 + p2 + cin).ult cin then 1#32 else 0#32)) := by ac_rfl
  have hbmod : ∀ a b : Int,
      (a.bmod (2 ^ 32 : Nat) + b).bmod (2 ^ 32 : Nat) = (a + b).bmod (2 ^ 32 : Nat) := fun a b => by
    simp only [Int.bmod_def]
    omega
  have hcout : (cin.sshiftRight 31 + (h1 + h2) + (if (p1 + p2).ult p2 then 1#32 else 0#32) +
      (if (p1 + p2 + cin).ult cin then 1#32 else 0#32)).toInt =
      h1.toInt + h2.toInt + (if (p1 + p2).ult p2 then 1#32 else 0#32).toInt +
      (cin.sshiftRight 31 + (if (p1 + p2 + cin).ult cin then 1#32 else 0#32)).toInt := by
    rw [hre, BitVec.toInt_add, BitVec.toInt_add, BitVec.toInt_add, hbmod, Int.add_assoc, hbmod,
      ← Int.add_assoc, Int.bmod_def]
    omega
  rw [hcout]
  exact ⟨by omega, hbound⟩

/-- Exact signed 2-term unsigned-limb MAC step matching `sg_update_fg`, `sg_update_fg_pair`,
`.Lde_mac8`, and `ct_de_unred` (`mul` + `mulhsu` + carry `cin`). -/
theorem signed_mac2_u_step_exact (u v x y cin : BitVec 32)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hcin : cin.toInt.natAbs ≤ 2 ^ 30) :
    let p1 := u * x
    let h1 := (u.signExtend 64 * x.zeroExtend 64).extractLsb' 32 32
    let p2 := v * y
    let h2 := (v.signExtend 64 * y.zeroExtend 64).extractLsb' 32 32
    let lo1 := p1 + p2
    let c1 : BitVec 32 := if lo1.ult p2 then 1#32 else 0#32
    let lo2 := lo1 + cin
    let c2 : BitVec 32 := if lo2.ult cin then 1#32 else 0#32
    let cout := cin.sshiftRight 31 + (h1 + h2) + c1 + c2
    (lo2.toNat : Int) + (2 ^ 32 : Int) * cout.toInt =
      u.toInt * (x.toNat : Int) + v.toInt * (y.toNat : Int) + cin.toInt ∧
    cout.toInt.natAbs ≤ 2 ^ 30 := by
  refine signed_mac2_step_core (u * x) _ (v * y) _ cin _ _ (2 ^ 30) (by decide)
    (bv32_mul_mulhsu_exact u x) (bv32_mul_mulhsu_exact v y) ?_
  have hx := x.isLt
  have hy := y.isLt
  have hp1 : (u.toInt * (x.toNat : Int)).natAbs ≤ u.toInt.natAbs * (2 ^ 32 - 1) := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (by omega)
  have hp2 : (v.toInt * (y.toNat : Int)).natAbs ≤ v.toInt.natAbs * (2 ^ 32 - 1) := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (by omega)
  have h1 := Nat.mul_le_mul_right (2 ^ 32 - 1) huv
  rw [Nat.add_mul] at h1
  omega

/-- Exact signed 2-term signed-top-limb MAC step (`mul` + `mulh` + carry `cin`). -/
theorem signed_mac2_s_step_exact (u v x y cin : BitVec 32)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hcin : cin.toInt.natAbs ≤ 2 ^ 30) :
    let p1 := u * x
    let h1 := (u.signExtend 64 * x.signExtend 64).extractLsb' 32 32
    let p2 := v * y
    let h2 := (v.signExtend 64 * y.signExtend 64).extractLsb' 32 32
    let lo1 := p1 + p2
    let c1 : BitVec 32 := if lo1.ult p2 then 1#32 else 0#32
    let lo2 := lo1 + cin
    let c2 : BitVec 32 := if lo2.ult cin then 1#32 else 0#32
    let cout := cin.sshiftRight 31 + (h1 + h2) + c1 + c2
    (lo2.toNat : Int) + (2 ^ 32 : Int) * cout.toInt =
      u.toInt * x.toInt + v.toInt * y.toInt + cin.toInt ∧
    cout.toInt.natAbs ≤ 2 ^ 29 + 1 := by
  refine signed_mac2_step_core (u * x) _ (v * y) _ cin _ _ (2 ^ 29 + 1) (by decide)
    (bv32_mul_mulh_exact u x) (bv32_mul_mulh_exact v y) ?_
  have := x.le_toInt
  have := x.toInt_lt
  have := y.le_toInt
  have := y.toInt_lt
  have hp1 : (u.toInt * x.toInt).natAbs ≤ u.toInt.natAbs * 2 ^ 31 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (by omega)
  have hp2 : (v.toInt * y.toInt).natAbs ≤ v.toInt.natAbs * 2 ^ 31 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (by omega)
  have h1 := Nat.mul_le_mul_right (2 ^ 31) huv
  rw [Nat.add_mul] at h1
  omega

private theorem bv32_or_shift_toNat (a b : BitVec 32) (k : Nat) (hk : k ≤ 32)
    (ha : a.toNat < 2 ^ k) :
    (a ||| (b <<< k)).toNat = a.toNat + 2 ^ k * (b.toNat % 2 ^ (32 - k)) := by
  have hb := b.isLt
  have hlt : a.toNat + 2 ^ k * (b.toNat % 2 ^ (32 - k)) < 2 ^ 32 := by
    have hpow : 2 ^ k * 2 ^ (32 - k) = 2 ^ 32 := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hk]
    have hm : b.toNat % 2 ^ (32 - k) < 2 ^ (32 - k) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hmul : 2 ^ k * (b.toNat % 2 ^ (32 - k)) + 2 ^ k ≤ 2 ^ k * 2 ^ (32 - k) := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hm)
    omega
  have heq : a ||| (b <<< k) = BitVec.ofNat 32 (a.toNat + 2 ^ k * (b.toNat % 2 ^ (32 - k))) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi,
      decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
    by_cases hik : i < k
    · have h2k : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      have h2k' : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
        conv =>
          lhs
          rw [show k - i = (k - i - 1) + 1 by omega, Nat.pow_succ]
        omega
      have hdiv : (a.toNat + 2 ^ k * (b.toNat % 2 ^ (32 - k))) / 2 ^ i =
          a.toNat / 2 ^ i + 2 * (2 ^ (k - i - 1) * (b.toNat % 2 ^ (32 - k))) := by
        rw [h2k, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), h2k', Nat.mul_assoc]
      simp only [hik, decide_true, Bool.not_true, Bool.false_and, Bool.or_false, hdiv,
        BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.add_mul_mod_self_left]
    · have ha0 : a.getLsbD i = false := by
        simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
        have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        have : a.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha hpow)
        omega
      have h2i : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      have hdiv : (a.toNat + 2 ^ k * (b.toNat % 2 ^ (32 - k))) / 2 ^ i =
          (b.toNat % 2 ^ (32 - k)) / 2 ^ (i - k) := by
        rw [h2i, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
          Nat.div_eq_of_lt ha, Nat.zero_add]
      have hbm : ((b.toNat % 2 ^ (32 - k)) / 2 ^ (i - k)) % 2 = (b.toNat / 2 ^ (i - k)) % 2 := by
        have hsub : 2 ^ (32 - k) = 2 ^ (i - k) * (2 * 2 ^ (32 - i - 1)) := by
          rw [← Nat.pow_succ', ← Nat.pow_add]
          congr 1
          omega
        have hdm := Nat.div_add_mod b.toNat (2 ^ (32 - k))
        have hd : b.toNat / 2 ^ (i - k) =
            (b.toNat % 2 ^ (32 - k)) / 2 ^ (i - k) +
              2 * (2 ^ (32 - i - 1) * (b.toNat / 2 ^ (32 - k))) := by
          conv =>
            lhs
            rw [← hdm, Nat.add_comm]
          rw [show 2 ^ (32 - k) * (b.toNat / 2 ^ (32 - k)) =
              2 ^ (i - k) * (2 * (2 ^ (32 - i - 1) * (b.toNat / 2 ^ (32 - k)))) by
            rw [hsub]
            ac_rfl, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
        rw [hd, Nat.add_mul_mod_self_left]
      rw [ha0, Bool.false_or]
      simp only [hik, decide_false, Bool.not_false, Bool.true_and,
        BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, hdiv, hbm]
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- Exact 30-bit limb extraction matching BLEP-001 split shift `srli 16
srli 14
slli 2
or`. -/
theorem shift30_limb_combine_u (lo hi : BitVec 32) :
    (((lo >>> 16) >>> 14) ||| (hi <<< 2)).toNat =
      lo.toNat / 2 ^ 30 + 4 * (hi.toNat % 2 ^ 30) := by
  have hlo := lo.isLt
  have h1 : ((lo >>> 16) >>> 14).toNat = lo.toNat / 2 ^ 30 := by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  simpa only [h1] using bv32_or_shift_toNat ((lo >>> 16) >>> 14) hi 2 (by decide) (by omega)

/-- Exact 30-bit top signed limb extraction when `2^30 ∣ (lo + 2^32 * hi)`. -/
theorem shift30_limb_combine_s (lo hi : BitVec 32) (hhi : hi.toInt.natAbs < 2 ^ 29) :
    (((lo >>> 16) >>> 14) ||| (hi <<< 2)).toInt =
      (lo.toNat / 2 ^ 30 : Int) + 4 * hi.toInt := by
  have hlo := lo.isLt
  have hhiLt := hi.isLt
  have hhiCond := BitVec.toInt_eq_toNat_cond hi
  have hu := shift30_limb_combine_u lo hi
  rw [BitVec.toInt_eq_toNat_cond, hu]
  split at hhiCond <;> (split <;> omega)

/-- Exact 24-bit limb extraction matching `mul_inv2_88_n` (`srli 24
                                                           slli 8
                                                           or`). -/
theorem shift24_limb_combine_u (lo hi : BitVec 32) :
    ((lo >>> 24) ||| (hi <<< 8)).toNat =
      lo.toNat / 2 ^ 24 + 256 * (hi.toNat % 2 ^ 24) := by
  have hlo := lo.isLt
  have h1 : (lo >>> 24).toNat = lo.toNat / 2 ^ 24 := by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simpa only [h1] using bv32_or_shift_toNat (lo >>> 24) hi 8 (by decide) (by omega)

private theorem mont_n_snez_carry_nat {t0 m hi lo : Nat}
    (ht0 : t0 < 2 ^ 32) (hmLt : m < 2 ^ 32) (hloLt : lo < 2 ^ 32)
    (hm : lo + 2 ^ 32 * hi = m * 0xfc632551)
    (hmul : m = (t0 * 0xee00bc4f) % 2 ^ 32) :
    (t0 + m * 0xfc632551) % 2 ^ 32 = 0 ∧
    hi + (if t0 = 0 then 0 else 1) = (t0 + m * 0xfc632551) / 2 ^ 32 ∧
    hi + (if t0 = 0 then 0 else 1) < 2 ^ 32 := by
  have hinv : (0xee00bc4f * 0xfc632551 + 1) % 2 ^ 32 = 0 := by decide
  have hmod0 : (t0 + m * 0xfc632551) % 2 ^ 32 = 0 := by
    rw [hmul, Nat.add_mod, Nat.mul_mod (t0 * 0xee00bc4f % 2 ^ 32), Nat.mod_mod,
      ← Nat.mul_mod, ← Nat.add_mod, Nat.mul_assoc,
      show t0 + t0 * (0xee00bc4f * 0xfc632551) = t0 * (0xee00bc4f * 0xfc632551 + 1) by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm],
      Nat.mul_mod, hinv, Nat.mul_zero, Nat.zero_mod]
  have hhiLt : hi < 2 ^ 32 - 1 := by
    have hprod : m * 0xfc632551 < (2 ^ 32 - 1) * 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega) (Nat.le_refl _))
        (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
    omega
  refine ⟨hmod0, ?_, by split <;> omega⟩
  by_cases h0 : t0 = 0
  · subst h0
    simp only [Nat.zero_mul, Nat.zero_mod] at hmul
    subst hmul
    simp only [Nat.zero_mul, Nat.add_zero, ↓reduceIte, Nat.zero_div] at hm ⊢
    omega
  · simp only [h0, ↓reduceIte]
    have hsumMod : (t0 + lo) % 2 ^ 32 = 0 := by
      have h1 : t0 + m * 0xfc632551 = (t0 + lo) + 2 ^ 32 * hi := by omega
      rw [h1, Nat.add_mul_mod_self_left] at hmod0
      exact hmod0
    have hsumEq : t0 + lo = 2 ^ 32 := by omega
    have htot : t0 + m * 0xfc632551 = 2 ^ 32 * (hi + 1) := by omega
    rw [htot, Nat.mul_div_right _ (by decide)]

/-- Exact `snez` carry identity in `.Lmn_red_1step`: for `m = t0 * n0inv mod 2^32`,
`(t0 + m * N[0]) / 2^32 = mulhu(m, N[0]) + snez(t0)` and `(t0 + m * N[0]) % 2^32 = 0`. -/
theorem mont_n_snez_carry (t0 : BitVec 32) :
    let n0inv : BitVec 32 := 0xee00bc4f#32
    let n0 : BitVec 32 := 0xfc632551#32
    let m := t0 * n0inv
    let hi := (m.zeroExtend 64 * n0.zeroExtend 64).extractLsb' 32 32
    let nz : BitVec 32 := if (0#32 : BitVec 32).ult t0 then 1#32 else 0#32
    (t0.toNat + m.toNat * n0.toNat) % 2 ^ 32 = 0 ∧
    (hi + nz).toNat = (t0.toNat + m.toNat * n0.toNat) / 2 ^ 32 ∧
    (hi + nz).toNat < 2 ^ 32 := by
  dsimp only
  let m := t0 * 0xee00bc4f#32
  let hi := (m.zeroExtend 64 * (0xfc632551#32).zeroExtend 64).extractLsb' 32 32
  let nz : BitVec 32 := if (0#32 : BitVec 32).ult t0 then 1#32 else 0#32
  have hn0 : (0xfc632551#32).toNat = 0xfc632551 := rfl
  have hm := bv32_mul_mulhu_exact m 0xfc632551#32
  rw [hn0] at hm
  have hmul : m.toNat = (t0.toNat * 0xee00bc4f) % 2 ^ 32 := BitVec.toNat_mul t0 0xee00bc4f#32
  have ⟨h1, h2, h3⟩ := mont_n_snez_carry_nat t0.isLt m.isLt (m * 0xfc632551#32).isLt hm hmul
  have hnz : nz.toNat = if t0.toNat = 0 then 0 else 1 := by
    dsimp only [nz]
    by_cases h0 : t0.toNat = 0
    · have : (0#32 : BitVec 32).ult t0 = false := by simp [BitVec.ult, h0]
      simp [h0, this]
    · have : (0#32 : BitVec 32).ult t0 = true := by
        simp [BitVec.ult]
        omega
      simp [h0, this]
  have hadd : (hi + nz).toNat = hi.toNat + (if t0.toNat = 0 then 0 else 1) := by
    rw [BitVec.toNat_add, hnz, Nat.mod_eq_of_lt h3]
  change (t0.toNat + m.toNat * (0xfc632551#32).toNat) % 2 ^ 32 = 0 ∧
    (hi + nz).toNat = (t0.toNat + m.toNat * (0xfc632551#32).toNat) / 2 ^ 32 ∧
    (hi + nz).toNat < 2 ^ 32
  rw [hn0, hadd]
  exact ⟨h1, h2, h3⟩

/-! ## 2. Phase-B Algebraic Specs (`ct_promote_n`, `mul_inv2_88_n`, `fe_mac_mod_n`, BoringSSL) -/

/-- `ct_promote_n` exactness: adding `n256` iff signed 8-limb `x` is negative maps any
`|x| ≤ 2^240 < n256` into canonical `[0, n256)` preserving `mod n256`. -/
theorem ct_promote_n_math {ws : List (BitVec 32)} (hlen : ws.length = 8)
    (habs : (evalSigned32 ws).natAbs < n256) :
    let x := evalSigned32 ws
    let neg : Bool := decide (x < 0)
    let out := (evalWords32 ws + if neg then n256 else 0) % 2 ^ 256
    out < n256 ∧ (out : Int) % (n256 : Int) = x % (n256 : Int) := by
  have hne : ws ≠ [] := by
    intro h
    rw [h] at hlen
    cases hlen
  have heq := evalSigned32_eq_evalWords32_sub ws hne
  have hnegIff := evalSigned32_neg_iff_last_neg ws hne
  have hlt256 := evalWords32_8_lt hlen
  have hn256 := n256_lt_pow256
  rw [hlen] at heq
  dsimp only
  by_cases hx : evalSigned32 ws < 0
  · have hl : (ws.getLast hne).toInt < 0 := hnegIff.mp hx
    simp only [hx, decide_true, ↓reduceIte, hl] at heq ⊢
    have hval : evalWords32 ws + n256 - 2 ^ 256 < n256 ∧ 2 ^ 256 ≤ evalWords32 ws + n256 := by omega
    have hmod : (evalWords32 ws + n256) % 2 ^ 256 = evalWords32 ws + n256 - 2 ^ 256 := by omega
    rw [hmod]
    refine ⟨hval.1, ?_⟩
    have hz : ((evalWords32 ws + n256 - 2 ^ 256 : Nat) : Int) =
        evalSigned32 ws + 1 * (n256 : Int) := by omega
    rw [hz, Int.add_mul_emod_self_right]
  · have hl : ¬ (ws.getLast hne).toInt < 0 := fun h => hx (hnegIff.mpr h)
    simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hl, Int.sub_zero]
      at heq ⊢
    rw [Nat.mod_eq_of_lt hlt256]
    exact ⟨by omega, by rw [heq]⟩

private theorem montRedPow2_spec (k : Nat) (hk : k ≤ 32) (T : Nat) :
    let m := ((T % 2 ^ k) * n256MontN0_32) % 2 ^ k
    2 ^ k * ((T + m * n256) / 2 ^ k) = T + m * n256 ∧
    (2 ^ k * ((T + m * n256) / 2 ^ k)) % n256 = T % n256 ∧
    (T < n256 → (T + m * n256) / 2 ^ k < n256) := by
  dsimp only
  let m := ((T % 2 ^ k) * n256MontN0_32) % 2 ^ k
  have hinv : (n256MontN0_32 * n256 + 1) % 2 ^ k = 0 := by
    rw [Nat.mul_comm, ← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk), n256MontN0_32_spec,
      Nat.zero_mod]
  have hmod : (T + m * n256) % 2 ^ k = 0 := by
    have h1 : (m * n256) % 2 ^ k = (T * (n256MontN0_32 * n256)) % 2 ^ k := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
        Nat.mul_mod (T % 2 ^ k), Nat.mod_mod, ← Nat.mul_mod]
    rw [Nat.add_mod, h1, ← Nat.add_mod,
      show T + T * (n256MontN0_32 * n256) = T * (n256MontN0_32 * n256 + 1) by grind,
      Nat.mul_mod, hinv, Nat.mul_zero, Nat.zero_mod]
  have hex : 2 ^ k * ((T + m * n256) / 2 ^ k) = T + m * n256 := by
    have hdm := Nat.div_add_mod (T + m * n256) (2 ^ k)
    omega
  refine ⟨hex, by rw [hex, Nat.add_mul_mod_self_right], fun hT => ?_⟩
  have hm : m < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hmul : m * n256 ≤ (2 ^ k - 1) * n256 := Nat.mul_le_mul_right n256 (by omega)
  have h2k : 1 ≤ 2 ^ k := Nat.two_pow_pos k
  have hsum : 2 ^ k * ((T + m * n256) / 2 ^ k) < 2 ^ k * n256 := by
    rw [hex]
    have : n256 + (2 ^ k - 1) * n256 = 2 ^ k * n256 := by
      have : 1 + (2 ^ k - 1) = 2 ^ k := by omega
      calc n256 + (2 ^ k - 1) * n256 = (1 + (2 ^ k - 1)) * n256 := by rw [Nat.add_mul, Nat.one_mul]
        _ = 2 ^ k * n256 := by rw [this]
    omega
  exact Nat.lt_of_mul_lt_mul_left hsum

/-- Single 32-bit Montgomery reduction step mod `n256`: `(T + m * n256) / 2^32` for
`m = (T % 2^32 * n256MontN0_32) % 2^32`. -/
def montRed32N (T : Nat) : Nat :=
  let m := ((T % 2 ^ 32) * n256MontN0_32) % 2 ^ 32
  (T + m * n256) / 2 ^ 32

theorem montRed32N_exact (T : Nat) :
    let m := ((T % 2 ^ 32) * n256MontN0_32) % 2 ^ 32
    2 ^ 32 * montRed32N T = T + m * n256 ∧
    (2 ^ 32 * montRed32N T) % n256 = T % n256 :=
  ⟨(montRedPow2_spec 32 (by decide) T).1, (montRedPow2_spec 32 (by decide) T).2.1⟩

theorem montRed32N_lt_n256 {T : Nat} (hT : T < n256) : montRed32N T < n256 :=
  (montRedPow2_spec 32 (by decide) T).2.2 hT

/-- Exact 24-bit Montgomery reduction step mod `n256` in `mul_inv2_88_n`. -/
def montRed24N (T : Nat) : Nat :=
  let m := ((T % 2 ^ 24) * n256MontN0_32) % 2 ^ 24
  (T + m * n256) / 2 ^ 24

theorem montRed24N_spec {T : Nat} (hT : T < n256) :
    let m := ((T % 2 ^ 24) * n256MontN0_32) % 2 ^ 24
    2 ^ 24 * montRed24N T = T + m * n256 ∧
    montRed24N T < n256 ∧
    (2 ^ 24 * montRed24N T) % n256 = T % n256 :=
  let h := montRedPow2_spec 24 (by decide) T
  ⟨h.1, h.2.2 hT, h.2.1⟩

/-- Exact `mul_inv2_88_n` theorem (`2×32-bit + 24-bit` Montgomery reduction mod `n256`):
transforms `dFin < n256` with `(dFin * k) % n256 = 2^600 % n256` directly into canonical
`kInvR2 < n256` satisfying `(kInvR2 * k) % n256 = 2^512 % n256`. -/
theorem mul_inv2_88_n_math {dFin k : Nat} (hd : dFin < n256)
    (hdk : (dFin * k) % n256 = 2 ^ 600 % n256) :
    let out := montRed24N (montRed32N (montRed32N dFin))
    out < n256 ∧ (out * k) % n256 = (2 ^ 256 * 2 ^ 256) % n256 := by
  dsimp only
  have h1lt := montRed32N_lt_n256 hd
  have h2lt := montRed32N_lt_n256 h1lt
  have ⟨_, h3lt, h3m⟩ := montRed24N_spec h2lt
  have h2m := (montRed32N_exact (montRed32N dFin)).2
  have h1m := (montRed32N_exact dFin).2
  have h88 : (2 ^ 88 * montRed24N (montRed32N (montRed32N dFin))) % n256 = dFin % n256 := by
    have hpow : 2 ^ 88 = 2 ^ 32 * (2 ^ 32 * 2 ^ 24) := by decide
    have hmr : ∀ a b : Nat, (a * (b % n256)) % n256 = (a * b) % n256 := fun a b => by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hmr2 : ∀ a b c : Nat, (a * (b * (c % n256))) % n256 = (a * (b * c)) % n256 :=
      fun a b c => by rw [← hmr a (b * (c % n256)), hmr b c, hmr a (b * c)]
    calc (2 ^ 88 * montRed24N (montRed32N (montRed32N dFin))) % n256
        = (2 ^ 32 * (2 ^ 32 * (2 ^ 24 * montRed24N (montRed32N (montRed32N dFin))))) % n256 := by
          rw [hpow, Nat.mul_assoc, Nat.mul_assoc]
      _ = (2 ^ 32 * (2 ^ 32 * (2 ^ 24 * montRed24N (montRed32N (montRed32N dFin)) % n256))) %
            n256 := (hmr2 ..).symm
      _ = (2 ^ 32 * (2 ^ 32 * montRed32N (montRed32N dFin))) % n256 := by
          rw [h3m, hmr2]
      _ = (2 ^ 32 * montRed32N dFin) % n256 := by
          rw [← hmr (2 ^ 32) (2 ^ 32 * _), h2m, hmr]
      _ = dFin % n256 := h1m
  have h88k : (2 ^ 88 * (montRed24N (montRed32N (montRed32N dFin)) * k)) % n256 =
      (2 ^ 88 * (2 ^ 256 * 2 ^ 256)) % n256 := by
    rw [← Nat.mul_assoc, Nat.mul_mod (2 ^ 88 * _), h88, ← Nat.mul_mod, hdk]
  have hinv88 : ∃ inv88 : Nat, (inv88 * 2 ^ 88) % n256 = 1 := by
    refine ⟨(constE0SgN * 2 ^ 256) % n256, ?_⟩
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
      show 2 ^ 256 * 2 ^ 88 = 2 ^ 344 by rw [← Nat.pow_add], Nat.mul_comm]
    exact constE0SgN_spec.2
  rcases hinv88 with ⟨inv88, hinv88⟩
  have hmr : ∀ a b : Nat, (a * (b % n256)) % n256 = (a * b) % n256 := fun a b => by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hcancel :
      ((inv88 * 2 ^ 88) * (montRed24N (montRed32N (montRed32N dFin)) * k)) % n256 =
      ((inv88 * 2 ^ 88) * (2 ^ 256 * 2 ^ 256)) % n256 := by
    have h := congrArg (fun x => (inv88 * x) % n256) h88k
    rw [hmr inv88, hmr inv88, ← Nat.mul_assoc inv88 (2 ^ 88),
      ← Nat.mul_assoc inv88 (2 ^ 88)] at h
    exact h
  rw [Nat.mul_mod (inv88 * 2 ^ 88), hinv88, Nat.one_mul, Nat.mod_mod,
    Nat.mul_mod (inv88 * 2 ^ 88), hinv88, Nat.one_mul, Nat.mod_mod] at hcancel
  exact ⟨h3lt, hcancel⟩

/-- Wide `feMacModN` theorem allowing arbitrary 256-bit `a < 2^256` (e.g. unreduced `r`),
canonical `b < n256`, and arbitrary 256-bit `z < 2^256`. -/
theorem feMacModN_spec_wide {a b z : Nat} (ha : a < 2 ^ 256) (hb : b < n256) (hz : z < 2 ^ 256) :
    feMacModN a b z = ((z + a * b) * n256RInv) % n256 ∧ feMacModN a b z < n256 := by
  have hstep : ∀ (k : Nat) (t a' : Nat), t < 2 * n256 →
      ciosLoop32N k t a' b < 2 * n256 ∧
      (2 ^ (32 * k) * ciosLoop32N k t a' b) % n256 = (t + (a' % 2 ^ (32 * k)) * b) % n256 := by
    intro k
    induction k with
    | zero =>
      intro t a' ht
      simp [ciosLoop32N, ht, Nat.mod_one]
    | succ k ih =>
      intro t a' ht
      have ⟨ht1, hm1⟩ := ciosStep32N_spec ht (Nat.mod_lt a' (by decide)) hb
      have ⟨hk_lt, hk_mod⟩ := ih (ciosStep32N t (a' % 2 ^ 32) b) (a' / 2 ^ 32) ht1
      refine ⟨hk_lt, ?_⟩
      simp only [ciosLoop32N]
      have hpow : 2 ^ (32 * (k + 1)) = 2 ^ 32 * 2 ^ (32 * k) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
      have hsplit : a' % (2 ^ 32 * 2 ^ (32 * k)) =
          a' % 2 ^ 32 + 2 ^ 32 * (a' / 2 ^ 32 % 2 ^ (32 * k)) := Nat.mod_mul
      calc (2 ^ (32 * (k + 1)) *
              ciosLoop32N k (ciosStep32N t (a' % 2 ^ 32) b) (a' / 2 ^ 32) b) % n256
          = (2 ^ 32 * (2 ^ (32 * k) *
              ciosLoop32N k (ciosStep32N t (a' % 2 ^ 32) b) (a' / 2 ^ 32) b)) % n256 := by
              rw [hpow, Nat.mul_assoc]
        _ = (2 ^ 32 * (ciosStep32N t (a' % 2 ^ 32) b +
              a' / 2 ^ 32 % 2 ^ (32 * k) * b)) % n256 := by
              rw [Nat.mul_mod (2 ^ 32), hk_mod, ← Nat.mul_mod]
        _ = (t + a' % 2 ^ 32 * b + 2 ^ 32 * (a' / 2 ^ 32 % 2 ^ (32 * k) * b)) % n256 := by
              rw [Nat.mul_add, Nat.add_mod, hm1, ← Nat.add_mod]
        _ = (t + a' % 2 ^ (32 * (k + 1)) * b) % n256 := by
              rw [hpow, hsplit, Nat.add_mul, ← Nat.add_assoc, Nat.mul_assoc (2 ^ 32)]
  have ⟨hlt, hmod⟩ := hstep 8 z a (Nat.lt_trans hz pow256_lt_two_n256)
  rw [show 32 * 8 = 256 from rfl, Nat.mod_eq_of_lt ha] at hmod
  have ⟨hcs_eq, hcs_lt⟩ := csubN_spec hlt
  have hcong : (2 ^ 256 * feMacModN a b z) % n256 = (z + a * b) % n256 := by
    unfold feMacModN
    rw [hcs_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    exact hmod
  exact ⟨LeanQbe.T.LimbGrind.mont_cancel_mod hcong n256R_mul_RInv_mod hcs_lt, hcs_lt⟩

/-- **Pure Reference ECDSA Phase-B Scalar `s` Specification (`ecdsaP256PhaseBSpec`):**
canonical `s = k⁻¹ · (z + r · d) mod n256` using `BoringSsl.Ref.EcdsaP256` (`ordMul`, `ordInv`,
`ordAdd`). -/
def ecdsaP256PhaseBSpec (k r d z : Nat) : Nat :=
  BoringSsl.Ref.ordMul (BoringSsl.Ref.ordInv k)
    (BoringSsl.Ref.ordAdd z (BoringSsl.Ref.ordMul d r))

/-- **End-to-End Phase-B Algebraic Equivalence Theorem (`phase_b_end_to_end_math`):**
Given `1 ≤ k < n256`, `r < 2^256`, `d < n256`, `z < 2^256`, and SafeGCD output `dFin < n256`
with `(dFin * k) % n256 = 2^600 % n256`, the Phase-B pipeline (`mul_inv2_88_n` + `2× fe_mac_mod_n`)
produces canonical `s < n256` satisfying BOTH `(k * s) % n256 = (z + r * d) % n256` AND exact
equality with `ecdsaP256PhaseBSpec k r d z` (`BoringSsl.Ref.EcdsaP256`). -/
theorem phase_b_end_to_end_math {k r d z dFin : Nat}
    (hk1 : 1 ≤ k) (hklt : k < n256) (hr : r < 2 ^ 256) (hd : d < n256) (hz : z < 2 ^ 256)
    (hdFin : dFin < n256) (hdk : (dFin * k) % n256 = 2 ^ 600 % n256) :
    let kInvR2 := montRed24N (montRed32N (montRed32N dFin))
    let u := feMacModN r d z
    let s := feMacModN kInvR2 u 0
    s < n256 ∧
    (k * s) % n256 = (z + r * d) % n256 ∧
    s = ecdsaP256PhaseBSpec k r d z := by
  dsimp only
  have ⟨hkr2_lt, hkr2_eq⟩ := mul_inv2_88_n_math hdFin hdk
  have ⟨hu_eq, hu_lt⟩ := feMacModN_spec_wide hr hd hz
  have ⟨hs_eq, hs_lt⟩ := feMacModN_spec_wide (z := 0) (Nat.lt_trans hkr2_lt n256_lt_pow256) hu_lt
    (by decide)
  have hks : (k * feMacModN (montRed24N (montRed32N (montRed32N dFin)))
    (feMacModN r d z) 0) % n256 =
      (z + r * d) % n256 := by
    rw [hs_eq, hu_eq, Nat.zero_add]
    have hmulR : ∀ a b : Nat, (a * (b % n256)) % n256 = (a * b) % n256 := fun a b => by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hmulL : ∀ a b : Nat, (a % n256 * b) % n256 = (a * b) % n256 := fun a b => by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hmulR k, ← hmulR k (_ * n256RInv), ← hmulL (montRed24N _ * _) n256RInv,
      hmulR (montRed24N _), hmulL, hmulR k,
      show k * (montRed24N (montRed32N (montRed32N dFin)) *
        ((z + r * d) * n256RInv) * n256RInv) =
        (montRed24N (montRed32N (montRed32N dFin)) * k) *
        ((z + r * d) * (n256RInv * n256RInv)) by
        generalize montRed24N (montRed32N (montRed32N dFin)) = x
        generalize n256RInv = ri
        generalize z + r * d = w
        ac_rfl,
      ← hmulL (_ * k), hkr2_eq, hmulL,
      show (2 ^ 256 * 2 ^ 256) * ((z + r * d) * (n256RInv * n256RInv)) =
        (z + r * d) * ((2 ^ 256 * n256RInv) * (2 ^ 256 * n256RInv)) by
        generalize (2 ^ 256 : Nat) = R
        generalize n256RInv = ri
        generalize z + r * d = w
        ac_rfl,
      Nat.mul_mod, Nat.mul_mod (2 ^ 256 * n256RInv), n256R_mul_RInv_mod,
      Nat.one_mul, Nat.mod_eq_of_lt (by decide : 1 < n256), Nat.mul_one, Nat.mod_mod]
  -- Fermat's Little Theorem on prime n256 proves `k * ordInv k ≡ 1 (mod n256)`
  have hflt : (k * BoringSsl.Ref.ordInv k) % n256 = 1 := by
    have hnd : ¬ n256 ∣ k := fun hdvd =>
      absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    have hf := LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.fermat_little n256_isPrime hnd
    unfold BoringSsl.Ref.ordInv
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_succ',
      show (n256 - 2).succ = n256 - 1 by decide]
    exact hf
  have hspec : feMacModN (montRed24N (montRed32N (montRed32N dFin))) (feMacModN r d z) 0 =
      ecdsaP256PhaseBSpec k r d z := by
    unfold ecdsaP256PhaseBSpec BoringSsl.Ref.ordMul BoringSsl.Ref.ordAdd
    have hmr : ∀ a b : Nat, (a * (b % n256)) % n256 = (a * b) % n256 := fun a b => by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hmul := congrArg (fun x => (BoringSsl.Ref.ordInv k * x) % n256) hks
    rw [hmr, hmr, ← Nat.mul_assoc, Nat.mul_comm (BoringSsl.Ref.ordInv k) k,
      Nat.mul_mod (k * BoringSsl.Ref.ordInv k), hflt, Nat.one_mul, Nat.mod_mod,
      Nat.mod_eq_of_lt hs_lt] at hmul
    rw [hmul, Nat.mul_comm r d, ← hmr, Nat.add_mod z (d * r), ← Nat.mod_mod (d * r) n256,
      ← Nat.add_mod, Nat.mod_mod, hmr]
  exact ⟨hs_lt, hks, hspec⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB
