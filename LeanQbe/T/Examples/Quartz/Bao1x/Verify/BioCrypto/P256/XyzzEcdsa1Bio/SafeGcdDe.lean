/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.SafeGcdMac
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.RodataCert

/-!
# Verified SafeGCD `(d, e)` Modular Updates `sg_update_de_p` & `sg_update_de_n`

Exact `XyzzRun` specifications for `.Le14_de_mac` (`0x08ec..0x0906`, `190` steps),
`sg_update_de_p` (`0x0908..0x0914` + `.Lde_p_fold` at `0x0916..0x0966`, `560` steps), and
`sg_update_de_n` (`0x0968..0x0974` + `.Lde_n_fold` at `0x0976..0x09b6`, `528` steps).

For `dstW ∈ {990 (e_sg = sp+140), 998 (d_new = sp+172)}` and `|u| + |v| ≤ 2^30`:
- `sg_update_de_p` writes `out ∈ [0, 2^256)` with `out ≡ u * d + v * e (mod p256)` (carry `= 0`),
- `sg_update_de_n` writes `out ∈ [0, 2^256)` with `out ≡ u * d + v * e (mod n256)` (carry `= 0`),
preserving `ra`, `sp`, all four FIFOs, and all memory outside `[dstW, dstW + 8)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. Exact Signed Fold & Double-Fold Arithmetic Lemmas -/

private theorem bv32_carry_add_nat (a b : BitVec 32) :
    ((a + b).toNat : Int) +
      (2 ^ 32 : Int) * ((if BitVec.ult (a + b) b then (1#32 : BitVec 32) else 0#32).toNat : Int) =
    (a.toNat : Int) + (b.toNat : Int) := by
  have ha := a.isLt
  have hb := b.isLt
  have hadd : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 32 := BitVec.toNat_add a b
  by_cases hov : a.toNat + b.toNat < 2 ^ 32
  · have hult : BitVec.ult (a + b) b = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not, hadd, Nat.mod_eq_of_lt hov]
      omega
    simp only [hult, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
    rw [hadd, Nat.mod_eq_of_lt hov]
    omega
  · have hult : BitVec.ult (a + b) b = true := by
      simp only [BitVec.ult, decide_eq_true_eq, hadd]
      omega
    simp only [hult, ↓reduceIte, BitVec.toNat_ofNat]
    rw [hadd]
    omega

private theorem bv32_sshift31_split (c : BitVec 32) :
    (c.toNat : Int) + (2 ^ 32 : Int) * (c.sshiftRight 31).toInt = c.toInt := by
  have hci := c.toInt_eq_toNat_cond
  have hclt := c.isLt
  have hsh : (c.sshiftRight 31).toInt = c.toInt / 2 ^ 31 := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    rfl
  have hcr : -(2 ^ 31 : Int) ≤ c.toInt ∧ c.toInt < (2 ^ 31 : Int) := ⟨c.le_toInt, c.toInt_lt⟩
  rw [hsh]
  omega

private theorem bv32_toInt_add4_exact (a b c d : BitVec 32) (q : Int)
    (hq : a.toInt + b.toInt + c.toInt + d.toInt = q)
    (hlo : -(2 ^ 31 : Int) ≤ q) (hhi : q < (2 ^ 31 : Int)) :
    (a + b + c + d).toInt = q := by
  have hb : ∀ x y : Int, (x.bmod (2 ^ 32) + y).bmod (2 ^ 32) = (x + y).bmod (2 ^ 32) := by
    intro x y
    unfold Int.bmod
    dsimp only
    split <;> omega
  rw [BitVec.toInt_add, BitVec.toInt_add, BitVec.toInt_add, hb, Int.add_assoc, hb,
    ← Int.add_assoc, hq]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem sgDeFold_mask_coeff (t0 m n : BitVec 32)
    (htLo : -(2 ^ 30 : Int) ≤ t0.toInt) (htHi : t0.toInt < (2 ^ 30 : Int)) :
    let negMask := 0#32 - (n &&& 1#32)
    let actMask := 0#32 - (m &&& 1#32)
    let a4 := ((t0 ^^^ negMask) - negMask) &&& actMask
    let coeff : Int :=
      if (m &&& 1#32) = 0#32 then 0 else if (n &&& 1#32) = 0#32 then 1 else -1
    a4.toInt = coeff * t0.toInt ∧
      -(2 ^ 30 : Int) ≤ a4.toInt ∧ a4.toInt ≤ (2 ^ 30 : Int) := by
  dsimp only
  have hm01 : (m &&& 1#32) = 0#32 ∨ (m &&& 1#32) = 1#32 := by
    have h1n : (1#32 : BitVec 32).toNat = 1 := rfl
    have hlt : (m &&& 1#32).toNat < 2 := by
      rw [BitVec.toNat_and, h1n]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    by_cases h0 : (m &&& 1#32).toNat = 0
    · exact Or.inl (BitVec.eq_of_toNat_eq h0)
    · exact Or.inr (BitVec.eq_of_toNat_eq (by omega))
  have hn01 : (n &&& 1#32) = 0#32 ∨ (n &&& 1#32) = 1#32 := by
    have h1n : (1#32 : BitVec 32).toNat = 1 := rfl
    have hlt : (n &&& 1#32).toNat < 2 := by
      rw [BitVec.toNat_and, h1n]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    by_cases h0 : (n &&& 1#32).toNat = 0
    · exact Or.inl (BitVec.eq_of_toNat_eq h0)
    · exact Or.inr (BitVec.eq_of_toNat_eq (by omega))
  have hall : (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 := by decide
  have hneg : ((t0 ^^^ 0xffffffff#32) - 0xffffffff#32).toInt = -t0.toInt := by
    have heq : (t0 ^^^ 0xffffffff#32) - 0xffffffff#32 = -t0 := by
      have h1 : (t0 ^^^ 0xffffffff#32) = ~~~t0 := by rw [hall, BitVec.xor_allOnes]
      have h2 : (~~~t0) - 0xffffffff#32 = ~~~t0 + 1#32 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_add]
        have : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
        have : (1#32 : BitVec 32).toNat = 1 := rfl
        have := (~~~t0).isLt
        omega
      rw [h1, h2, ← BitVec.neg_eq_not_add]
    rw [heq, BitVec.toInt_neg, Int.bmod_eq_of_le (by omega) (by omega)]
  have h2 : ∀ x : BitVec 32, x &&& 0xffffffff#32 = x := fun x => by
    rw [hall, BitVec.and_allOnes]
  have h1 : (0#32 : BitVec 32) - 1#32 = 0xffffffff#32 := by decide
  rcases hm01 with hm0 | hm1 <;> rcases hn01 with hn0 | hn1
  · simp [hm0, hn0]
  · simp [hm0, hn1]
  · simp only [hm1, hn0, show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte,
      BitVec.sub_zero, BitVec.xor_zero, h1, h2]
    omega
  · simp only [hm1, hn1, show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte, h1, h2, hneg]
    omega

/-- Exact single-limb signed addition step in `.Ldpf_l`. -/
theorem sgDpf_step_exact (x s1 a4 : BitVec 32)
    (hsLo : -(2 ^ 30 : Int) ≤ s1.toInt) (hsHi : s1.toInt ≤ (2 ^ 30 : Int))
    (haLo : -(2 ^ 30 : Int) ≤ a4.toInt) (haHi : a4.toInt ≤ (2 ^ 30 : Int)) :
    let x1 := x + s1
    let k1 : BitVec 32 := if BitVec.ult x1 s1 then 1#32 else 0#32
    let x2 := x1 + a4
    let k2 : BitVec 32 := if BitVec.ult x2 a4 then 1#32 else 0#32
    let s1' := s1.sshiftRight 31 + k1 + a4.sshiftRight 31 + k2
    (x2.toNat : Int) + (2 ^ 32 : Int) * s1'.toInt = (x.toNat : Int) + s1.toInt + a4.toInt ∧
    -(1 : Int) ≤ s1'.toInt ∧ s1'.toInt ≤ 1 := by
  dsimp only
  let x1 := x + s1
  let k1 : BitVec 32 := if BitVec.ult x1 s1 then 1#32 else 0#32
  let x2 := x1 + a4
  let k2 : BitVec 32 := if BitVec.ult x2 a4 then 1#32 else 0#32
  have h1 := bv32_carry_add_nat x s1
  have h2 := bv32_carry_add_nat x1 a4
  have hs := bv32_sshift31_split s1
  have ha := bv32_sshift31_split a4
  have hk1 : k1.toInt = (k1.toNat : Int) := by dsimp only [k1]; split <;> decide
  have hk2 : k2.toInt = (k2.toNat : Int) := by dsimp only [k2]; split <;> decide
  let q : Int := (s1.sshiftRight 31).toInt + k1.toInt + (a4.sshiftRight 31).toInt + k2.toInt
  have hqEq : (x2.toNat : Int) + (2 ^ 32 : Int) * q = (x.toNat : Int) + s1.toInt + a4.toInt := by
    dsimp only [q, x2, k2, x1, k1] at h1 h2 hk1 hk2 ⊢
    omega
  have hxLt := x.isLt
  have hx2Lt := x2.isLt
  have hqB : -(1 : Int) ≤ q ∧ q ≤ 1 := by omega
  have hs1' : (s1.sshiftRight 31 + k1 + a4.sshiftRight 31 + k2).toInt = q :=
    bv32_toInt_add4_exact _ _ _ _ q rfl (by omega) (by omega)
  rw [hs1']
  exact ⟨hqEq, hqB.1, hqB.2⟩

/-- Exact single-limb signed MAC-add step in `.Ldnf_lo`. -/
theorem sgDnf_step_exact (x k s1 t0 : BitVec 32)
    (htLo : -(2 ^ 30 : Int) ≤ t0.toInt) (htHi : t0.toInt < (2 ^ 30 : Int))
    (hsLo : -(2 ^ 30 : Int) ≤ s1.toInt) (hsHi : s1.toInt < (2 ^ 30 : Int)) :
    let pLo := t0 * k
    let pHi := BitVec.extractLsb' 32 32 (t0.signExtend 64 * k.zeroExtend 64)
    let x1 := x + pLo
    let k1 : BitVec 32 := if BitVec.ult x1 pLo then 1#32 else 0#32
    let x2 := x1 + s1
    let k2 : BitVec 32 := if BitVec.ult x2 s1 then 1#32 else 0#32
    let s1' := s1.sshiftRight 31 + pHi + k1 + k2
    (x2.toNat : Int) + (2 ^ 32 : Int) * s1'.toInt =
      (x.toNat : Int) + t0.toInt * (k.toNat : Int) + s1.toInt ∧
    -(2 ^ 30 : Int) ≤ s1'.toInt ∧ s1'.toInt < (2 ^ 30 : Int) := by
  dsimp only
  let pLo := t0 * k
  let pHi := BitVec.extractLsb' 32 32 (t0.signExtend 64 * k.zeroExtend 64)
  let x1 := x + pLo
  let k1 : BitVec 32 := if BitVec.ult x1 pLo then 1#32 else 0#32
  let x2 := x1 + s1
  let k2 : BitVec 32 := if BitVec.ult x2 s1 then 1#32 else 0#32
  have hm := mul_mulhsu_exact t0 k
  have h1 := bv32_carry_add_nat x pLo
  have h2 := bv32_carry_add_nat x1 s1
  have hs := bv32_sshift31_split s1
  have hk1 : k1.toInt = (k1.toNat : Int) := by dsimp only [k1]; split <;> decide
  have hk2 : k2.toInt = (k2.toNat : Int) := by dsimp only [k2]; split <;> decide
  let q : Int := (s1.sshiftRight 31).toInt + pHi.toInt + k1.toInt + k2.toInt
  have hqEq : (x2.toNat : Int) + (2 ^ 32 : Int) * q =
      (x.toNat : Int) + t0.toInt * (k.toNat : Int) + s1.toInt := by
    dsimp only [q, x2, k2, x1, k1, pLo, pHi] at hm h1 h2 hk1 hk2 ⊢
    omega
  have htkB : -(2 ^ 30 : Int) * (2 ^ 32 - 1 : Int) ≤ t0.toInt * (k.toNat : Int) ∧
      t0.toInt * (k.toNat : Int) ≤ (2 ^ 30 - 1 : Int) * (2 ^ 32 - 1 : Int) := by
    have hkLt : (0 : Int) ≤ (k.toNat : Int) ∧ (k.toNat : Int) ≤ 2 ^ 32 - 1 := by
      have := k.isLt
      omega
    constructor
    · have h1' := Int.mul_le_mul_of_nonneg_right htLo hkLt.1
      have h2' := Int.mul_le_mul_of_nonpos_left (by decide : -(2 ^ 30 : Int) ≤ 0) hkLt.2
      omega
    · have h1' := Int.mul_le_mul_of_nonneg_right (show t0.toInt ≤ 2 ^ 30 - 1 by omega) hkLt.1
      have h2' := Int.mul_le_mul_of_nonneg_left hkLt.2 (by decide : (0 : Int) ≤ 2 ^ 30 - 1)
      omega
  have hxLt := x.isLt
  have hx2Lt := x2.isLt
  have hqB : -(2 ^ 30 : Int) ≤ q ∧ q < (2 ^ 30 : Int) := by omega
  have hs1' : (s1.sshiftRight 31 + pHi + k1 + k2).toInt = q :=
    bv32_toInt_add4_exact _ _ _ _ q rfl (by omega) (by omega)
  rw [hs1']
  exact ⟨hqEq, hqB.1, hqB.2⟩

/-- Double-fold elimination lemma (works uniformly for both `M = p256` and `M = n256` since
`0 < 2^256 - M < 2^224`): after two folds of `V + 2^256 * t0` (`|t0| ≤ 2^30`), the carry
vanishes identically (`t2 = 0`) and `V2 ≡ V + 2^256 * t0 (mod M)`. -/
theorem sgDe_double_fold_exact (M : Nat) (hMlo : (2 ^ 256 : Int) - (M : Int) > 0)
    (hMhi : (2 ^ 256 : Int) - (M : Int) < (2 ^ 224 : Int))
    {V V1 V2 : Nat} {t0 t1 t2 : Int}
    (hV : V < 2 ^ 256) (hV1 : V1 < 2 ^ 256) (hV2 : V2 < 2 ^ 256)
    (ht0Lo : -(2 ^ 30 : Int) ≤ t0) (ht0Hi : t0 < (2 ^ 30 : Int))
    (hF1 : (V1 : Int) + (2 ^ 256 : Int) * t1 = (V : Int) + t0 * ((2 ^ 256 : Int) - (M : Int)))
    (hF2 : (V2 : Int) + (2 ^ 256 : Int) * t2 = (V1 : Int) + t1 * ((2 ^ 256 : Int) - (M : Int))) :
    t2 = 0 ∧
    (V2 : Int) % (M : Int) = ((V : Int) + (2 ^ 256 : Int) * t0) % (M : Int) := by
  let K : Int := (2 ^ 256 : Int) - (M : Int)
  have hKB : 0 < K ∧ K < 2 ^ 224 := ⟨hMlo, hMhi⟩
  have ht0K : -(2 ^ 254 : Int) ≤ t0 * K ∧ t0 * K ≤ (2 ^ 254 : Int) := by
    have h1 := Int.mul_le_mul_of_nonneg_right ht0Lo (Int.le_of_lt hKB.1)
    have h2 := Int.mul_le_mul_of_nonpos_left (by decide : -(2 ^ 30 : Int) ≤ 0) (Int.le_of_lt hKB.2)
    have h3 := Int.mul_le_mul_of_nonneg_right (show t0 ≤ 2 ^ 30 by omega) (Int.le_of_lt hKB.1)
    have h4 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hKB.2) (by decide : (0 : Int) ≤ 2 ^ 30)
    omega
  have hBound1 : -(2 ^ 254 : Int) ≤ (V1 : Int) + (2 ^ 256 : Int) * t1 ∧
      (V1 : Int) + (2 ^ 256 : Int) * t1 < (2 ^ 256 : Int) + (2 ^ 254 : Int) := by
    change -(2 ^ 254 : Int) ≤ (V1 : Int) + (2 ^ 256 : Int) * t1 ∧ _
    have : (V1 : Int) + (2 ^ 256 : Int) * t1 = (V : Int) + t0 * K := hF1
    omega
  have ht1Cases : t1 = -1 ∨ t1 = 0 ∨ t1 = 1 := by omega
  have hF2Bound : 0 ≤ (V1 : Int) + t1 * K ∧ (V1 : Int) + t1 * K < (2 ^ 256 : Int) := by
    rcases ht1Cases with rfl | rfl | rfl <;> omega
  have ht2 : t2 = 0 := by
    have : (V2 : Int) + (2 ^ 256 : Int) * t2 = (V1 : Int) + t1 * K := hF2
    omega
  refine ⟨ht2, ?_⟩
  have hMod : (V2 : Int) = ((V : Int) + (2 ^ 256 : Int) * t0) + (-(t0 + t1)) * (M : Int) := by
    have h1 : (V1 : Int) + (2 ^ 256 : Int) * t1 = (V : Int) + (2 ^ 256 : Int) * t0 - t0 *
      (M : Int) := by
      rw [hF1]; grobner
    have h2 : (V2 : Int) = (V1 : Int) + (2 ^ 256 : Int) * t1 - t1 * (M : Int) := by
      rw [ht2, Int.mul_zero, Int.add_zero] at hF2
      rw [hF2]; grobner
    rw [h2, h1]; grobner
  rw [hMod, Int.add_mul_emod_self_right]

/-- Weighted sum of bitmask coefficients for `.Ldpf_l`. -/
noncomputable def dpfWeight : Nat → BitVec 32 → BitVec 32 → Int
  | 0, _, _ => 0
  | k + 1, m, n =>
    let c : Int := if (m &&& 1#32) = 0#32 then 0 else if (n &&& 1#32) = 0#32 then 1 else -1
    c + (2 ^ 32 : Int) * dpfWeight k (m >>> 1) (n >>> 1)

theorem dpfWeight_p256 : dpfWeight 8 0xc9#32 0x48#32 = (2 ^ 256 : Int) - (p256 : Int) := by
  decide

theorem dpfWeight_n256_hi :
    dpfWeight 4 0xc#32 0x4#32 = (2 ^ 96 : Int) - (2 ^ 64 : Int) := by
  decide

theorem n256_compl_split :
    (xyzzWordsVal roConstKNLo4Words : Int) + (2 ^ 128 : Int) * dpfWeight 4 0xc#32 0x4#32 =
      (2 ^ 256 : Int) - (n256 : Int) := by
  rw [roConst_values_cert.2.2.1, dpfWeight_n256_hi]
  decide

/-! ## 2. Instruction Sequences (`0x08ec..0x09b6`), Static Certificates & Traces -/

noncomputable def sgDeMacPreSteps : List (Nat × XyzzFastOp) :=
  [ (2, .addi .x11 .x2 0x6c#32), (2, .addi .x12 .x2 0x8c#32)
  , (2, .addi .x5 .x0 0#32), (2, .addi .x6 .x0 8#32), (2, .add .x27 .x0 .x10) ]

noncomputable def sgDeMacPostSteps : List (Nat × XyzzFastOp) :=
  [ (4, .sw .x15 .x27 0#32), (2, .addi .x27 .x27 4#32), (2, .addi .x6 .x6 0xffffffff#32) ]

noncomputable def sgDePFoldPreSteps : List (Nat × XyzzFastOp) :=
  [ (4, .addi .x11 .x0 0xc9#32), (4, .addi .x12 .x0 0x48#32)
  , (2, .addi .x9 .x0 0#32), (2, .add .x26 .x0 .x10) ]

noncomputable def sgDpfASteps : List (Nat × XyzzFastOp) :=
  [ (4, .andi .x13 .x12 1#32), (4, .sub .x13 .x0 .x13), (4, .xor_ .x14 .x5 .x13)
  , (2, .sub .x14 .x14 .x13), (4, .andi .x13 .x11 1#32), (4, .sub .x13 .x0 .x13)
  , (2, .and_ .x14 .x14 .x13), (4, .srai .x3 .x14 31) ]

noncomputable def sgDpfBSteps : List (Nat × XyzzFastOp) :=
  [ (2, .lw .x13 .x10 0#32), (4, .srai .x4 .x9 31), (2, .add .x13 .x13 .x9)
  , (4, .sltu .x27 .x13 .x9), (4, .add .x9 .x4 .x27), (2, .add .x13 .x13 .x14)
  , (4, .sltu .x14 .x13 .x14), (2, .add .x9 .x9 .x3), (2, .add .x9 .x9 .x14) ]

noncomputable def sgDpfCSteps : List (Nat × XyzzFastOp) :=
  [ (2, .sw .x13 .x10 0#32), (2, .srli .x12 .x12 1)
  , (2, .addi .x10 .x10 4#32), (2, .srli .x11 .x11 1) ]

noncomputable def sgDpfEpilSteps : List (Nat × XyzzFastOp) :=
  [ (2, .add .x10 .x0 .x26), (2, .add .x5 .x0 .x9) ]

noncomputable def sgDePSeq : List (Nat × XyzzFastOp) :=
  sgDeMacPreSteps ++ [(4, .jal .x26 0xffffff6c#32)] ++ sgDeMacPostSteps ++
  [(4, .bne .x6 .x0 0xfffffff4#32), (2, .jalr .x0 .x7 0#32),
   (4, .jal .x7 0xffffffe4#32), (4, .jal .x7 0xa#32), (4, .jal .x7 0x6#32),
   (2, .jalr .x0 .x1 0#32)] ++
  sgDePFoldPreSteps ++ sgDpfASteps ++ sgDpfBSteps ++ sgDpfCSteps ++
  [(2, .bne .x11 .x0 0xffffffc2#32)] ++ sgDpfEpilSteps ++ [(2, .jalr .x0 .x7 0#32)]

noncomputable def sgDeNFoldPreSteps : List (Nat × XyzzFastOp) :=
  [ (4, .lui .x11 1#32), (4, .addi .x11 .x11 0xfffffaac#32)
  , (2, .add .x26 .x0 .x10), (2, .addi .x9 .x0 0#32), (2, .addi .x8 .x0 4#32) ]

noncomputable def sgDnfASteps : List (Nat × XyzzFastOp) :=
  [ (2, .lw .x14 .x11 0#32), (4, .mul .x15 .x5 .x14), (4, .mulhsu .x3 .x5 .x14)
  , (4, .srai .x4 .x9 31), (2, .lw .x13 .x10 0#32), (2, .add .x13 .x13 .x15)
  , (4, .sltu .x14 .x13 .x15), (2, .add .x13 .x13 .x9) ]

noncomputable def sgDnfBSteps : List (Nat × XyzzFastOp) :=
  [ (2, .sw .x13 .x10 0#32), (4, .sltu .x15 .x13 .x9), (4, .add .x9 .x4 .x3)
  , (2, .add .x9 .x9 .x14), (2, .add .x9 .x9 .x15), (2, .addi .x11 .x11 4#32)
  , (2, .addi .x10 .x10 4#32), (2, .addi .x8 .x8 0xffffffff#32) ]

noncomputable def sgDnfTailSteps : List (Nat × XyzzFastOp) :=
  [ (2, .addi .x11 .x0 0xc#32), (2, .addi .x12 .x0 0x4#32) ]

noncomputable def sgDeNSeq : List (Nat × XyzzFastOp) :=
  [(4, .jal .x7 0xffffff84#32), (4, .jal .x7 0xa#32), (4, .jal .x7 0x6#32),
   (2, .jalr .x0 .x1 0#32)] ++
  sgDeNFoldPreSteps ++ sgDnfASteps ++ sgDnfBSteps ++
  [(2, .bne .x8 .x0 0xffffffd4#32)] ++ sgDnfTailSteps ++ [(2, .jal .x0 0xffffff6c#32)]

private theorem sgDePSeq_chk : checkXyzzSeq 0x08ec sgDePSeq = true := by decide +kernel
private theorem sgDeNSeq_chk : checkXyzzSeq 0x0968 sgDeNSeq = true := by decide +kernel

private theorem sgDeP_certs :
    checkXyzzBlock 0x08ec sgDeMacPreSteps = true ∧
    checkXyzzStep 0x08f6 4 (.jal .x26 0xffffff6c#32) = true ∧
    checkXyzzBlock 0x08fa sgDeMacPostSteps = true ∧
    checkXyzzStep 0x0902 4 (.bne .x6 .x0 0xfffffff4#32) = true ∧
    checkXyzzStep 0x0906 2 (.jalr .x0 .x7 0#32) = true ∧
    checkXyzzStep 0x0908 4 (.jal .x7 0xffffffe4#32) = true ∧
    checkXyzzStep 0x090c 4 (.jal .x7 0xa#32) = true ∧
    checkXyzzStep 0x0910 4 (.jal .x7 0x6#32) = true ∧
    checkXyzzStep 0x0914 2 (.jalr .x0 .x1 0#32) = true ∧
    checkXyzzBlock 0x0916 sgDePFoldPreSteps = true ∧
    checkXyzzBlock 0x0922 sgDpfASteps = true ∧
    checkXyzzBlock 0x093e sgDpfBSteps = true ∧
    checkXyzzBlock 0x0958 sgDpfCSteps = true ∧
    checkXyzzStep 0x0960 2 (.bne .x11 .x0 0xffffffc2#32) = true ∧
    checkXyzzBlock 0x0962 sgDpfEpilSteps = true ∧
    checkXyzzStep 0x0966 2 (.jalr .x0 .x7 0#32) = true := by
  have h0 : checkXyzzSeq 0x08ec (sgDePSeq.drop 0) = true := sgDePSeq_chk
  have ⟨bMPre, r⟩ := checkXyzzSeq_split_drop (n := 5) (pc' := 0x08f6) h0 rfl
  have ⟨sJM, r⟩ := checkXyzzSeq_step_drop (sz := 4) (op := .jal .x26 0xffffff6c#32) (pc' :=
    0x08fa) r rfl rfl
  have ⟨bMPost, r⟩ := checkXyzzSeq_split_drop (n := 3) (pc' := 0x0902) r rfl
  have ⟨sMBne, r⟩ := checkXyzzSeq_step_drop (sz := 4) (op := .bne .x6 .x0 0xfffffff4#32) (pc' :=
    0x0906) r rfl rfl
  have ⟨sMRt, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jalr .x0 .x7 0#32) (pc' :=
    0x0908) r rfl rfl
  have ⟨sPJ1, r⟩ := checkXyzzSeq_step_drop (sz := 4) (op := .jal .x7 0xffffffe4#32) (pc' :=
    0x090c) r rfl rfl
  have ⟨sPJ2, r⟩ := checkXyzzSeq_step_drop (sz := 4) (op := .jal .x7 0xa#32) (pc' :=
    0x0910) r rfl rfl
  have ⟨sPJ3, r⟩ := checkXyzzSeq_step_drop (sz := 4) (op := .jal .x7 0x6#32) (pc' :=
    0x0914) r rfl rfl
  have ⟨sPRt, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jalr .x0 .x1 0#32) (pc' :=
    0x0916) r rfl rfl
  have ⟨bPPre, r⟩ := checkXyzzSeq_split_drop (n := 4) (pc' := 0x0922) r rfl
  have ⟨bDA, r⟩ := checkXyzzSeq_split_drop (n := 8) (pc' := 0x093e) r rfl
  have ⟨bDB, r⟩ := checkXyzzSeq_split_drop (n := 9) (pc' := 0x0958) r rfl
  have ⟨bDC, r⟩ := checkXyzzSeq_split_drop (n := 4) (pc' := 0x0960) r rfl
  have ⟨sDBne, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .bne .x11 .x0 0xffffffc2#32) (pc' :=
    0x0962) r rfl rfl
  have ⟨bDEp, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x0966) r rfl
  have ⟨sDRt, _⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jalr .x0 .x7 0#32) (pc' :=
    0x0968) r rfl rfl
  exact ⟨checkXyzzBlock_of_seq bMPre (by decide), sJM, checkXyzzBlock_of_seq bMPost (by decide),
    sMBne, sMRt, sPJ1, sPJ2, sPJ3, sPRt, checkXyzzBlock_of_seq bPPre (by decide),
    checkXyzzBlock_of_seq bDA (by decide), checkXyzzBlock_of_seq bDB (by decide),
    checkXyzzBlock_of_seq bDC (by decide), sDBne, checkXyzzBlock_of_seq bDEp (by decide), sDRt⟩

private theorem sgDeN_certs :
    checkXyzzStep 0x0968 4 (.jal .x7 0xffffff84#32) = true ∧
    checkXyzzStep 0x096c 4 (.jal .x7 0xa#32) = true ∧
    checkXyzzStep 0x0970 4 (.jal .x7 0x6#32) = true ∧
    checkXyzzStep 0x0974 2 (.jalr .x0 .x1 0#32) = true ∧
    checkXyzzBlock 0x0976 sgDeNFoldPreSteps = true ∧
    checkXyzzBlock 0x0984 sgDnfASteps = true ∧
    checkXyzzBlock 0x099c sgDnfBSteps = true ∧
    checkXyzzStep 0x09b0 2 (.bne .x8 .x0 0xffffffd4#32) = true ∧
    checkXyzzBlock 0x09b2 sgDnfTailSteps = true ∧
    checkXyzzStep 0x09b6 2 (.jal .x0 0xffffff6c#32) = true := by
  have h0 : checkXyzzSeq 0x0968 (sgDeNSeq.drop 0) = true := sgDeNSeq_chk
  have ⟨sNJ1, r⟩ := checkXyzzSeq_step_drop (sz := 4) (op := .jal .x7 0xffffff84#32) (pc' :=
    0x096c) h0 rfl rfl
  have ⟨sNJ2, r⟩ := checkXyzzSeq_step_drop (sz := 4) (op := .jal .x7 0xa#32) (pc' :=
    0x0970) r rfl rfl
  have ⟨sNJ3, r⟩ := checkXyzzSeq_step_drop (sz := 4) (op := .jal .x7 0x6#32) (pc' :=
    0x0974) r rfl rfl
  have ⟨sNRt, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jalr .x0 .x1 0#32) (pc' :=
    0x0976) r rfl rfl
  have ⟨bNPre, r⟩ := checkXyzzSeq_split_drop (n := 5) (pc' := 0x0984) r rfl
  have ⟨bNA, r⟩ := checkXyzzSeq_split_drop (n := 8) (pc' := 0x099c) r rfl
  have ⟨bNB, r⟩ := checkXyzzSeq_split_drop (n := 8) (pc' := 0x09b0) r rfl
  have ⟨sNBne, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .bne .x8 .x0 0xffffffd4#32) (pc' :=
    0x09b2) r rfl rfl
  have ⟨bNTl, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x09b6) r rfl
  have ⟨sNJmp, _⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x0 0xffffff6c#32) (pc' :=
    0x09b8) r rfl rfl
  exact ⟨sNJ1, sNJ2, sNJ3, sNRt, checkXyzzBlock_of_seq bNPre (by decide),
    checkXyzzBlock_of_seq bNA (by decide), checkXyzzBlock_of_seq bNB (by decide),
    sNBne, checkXyzzBlock_of_seq bNTl (by decide), sNJmp⟩

private theorem sgDeRetPcs_ok :
    checkValidRetPcs [0x08fa, 0x090c, 0x0910, 0x0914, 0x096c, 0x0970, 0x0974] = true := by
  decide +kernel

noncomputable def nsObs (pc : BitVec 32) : XyzzObsStepClass :=
  { pc := pc, memClass := .none, status := some .stepped }

noncomputable def pureObsDe (pcs : List (BitVec 32)) : List XyzzObsStepClass :=
  pcs.map nsObs

noncomputable def sgDeMacIterPcs : List (BitVec 32) :=
  [0x08f6#32] ++ sgMacStepPcs ++ blockPcs 0x08fa sgDeMacPostSteps ++ [0x0902#32]

noncomputable def sgDeMacPcs : List (BitVec 32) :=
  blockPcs 0x08ec sgDeMacPreSteps ++
  (List.range 8).flatMap (fun _ => sgDeMacIterPcs) ++ [0x0906#32]

noncomputable def sgDeMacIterObs (dst sp : BitVec 32) (i : Nat) : List XyzzObsStepClass :=
  [nsObs 0x08f6#32] ++
  sgMacStepObs (sp + 108#32 + BitVec.ofNat 32 (4 * i)) (sp + 140#32 + BitVec.ofNat 32 (4 * i)) ++
  [ { pc := 0x08fa#32, memClass := .exact true (dst + BitVec.ofNat 32 (4 * i)) 4
      status := some .stepped }
  , nsObs 0x08fe#32, nsObs 0x0900#32, nsObs 0x0902#32 ]

noncomputable def sgDeMacObs (dst sp : BitVec 32) : List XyzzObsStepClass :=
  pureObsDe (blockPcs 0x08ec sgDeMacPreSteps) ++
  (List.range 8).flatMap (sgDeMacIterObs dst sp) ++ [nsObs 0x0906#32]

noncomputable def sgDpfIterPcs : List (BitVec 32) :=
  blockPcs 0x0922 sgDpfASteps ++ blockPcs 0x093e sgDpfBSteps ++
  blockPcs 0x0958 sgDpfCSteps ++ [0x0960#32]

noncomputable def sgDpfIterObs (addr : BitVec 32) : List XyzzObsStepClass :=
  pureObsDe (blockPcs 0x0922 sgDpfASteps) ++
  [{ pc := 0x093e#32, memClass := classifyXyzzMemAccess (some (false, addr, 4))
     status := some .stepped }] ++
  pureObsDe (blockPcs 0x0940 sgDpfBSteps.tail) ++
  [{ pc := 0x0958#32, memClass := .exact true addr 4, status := some .stepped }
  , nsObs 0x095a#32, nsObs 0x095c#32, nsObs 0x095e#32, nsObs 0x0960#32]

noncomputable def sgDePFoldPcs : List (BitVec 32) :=
  blockPcs 0x0916 sgDePFoldPreSteps ++
  (List.range 8).flatMap (fun _ => sgDpfIterPcs) ++
  blockPcs 0x0962 sgDpfEpilSteps ++ [0x0966#32]

noncomputable def sgDePFoldObs (dst : BitVec 32) : List XyzzObsStepClass :=
  pureObsDe (blockPcs 0x0916 sgDePFoldPreSteps) ++
  (List.range 8).flatMap (fun i => sgDpfIterObs (dst + BitVec.ofNat 32 (4 * i))) ++
  pureObsDe (blockPcs 0x0962 sgDpfEpilSteps) ++ [nsObs 0x0966#32]

/-- Exact constant-time PC trace of `sg_update_de_p` (`0x0908..0x0914`, `560` steps). -/
noncomputable def sgUpdateDePPcs : List (BitVec 32) :=
  [0x0908#32] ++ sgDeMacPcs ++ [0x090c#32] ++ sgDePFoldPcs ++
  [0x0910#32] ++ sgDePFoldPcs ++ [0x0914#32]

/-- Exact constant-time observation trace of `sg_update_de_p` (`560` steps). -/
noncomputable def sgUpdateDePObs (dst sp : BitVec 32) : List XyzzObsStepClass :=
  [nsObs 0x0908#32] ++ sgDeMacObs dst sp ++ [nsObs 0x090c#32] ++ sgDePFoldObs dst ++
  [nsObs 0x0910#32] ++ sgDePFoldObs dst ++ [nsObs 0x0914#32]

noncomputable def sgDnfIterPcs : List (BitVec 32) :=
  blockPcs 0x0984 sgDnfASteps ++ blockPcs 0x099c sgDnfBSteps ++ [0x09b0#32]

noncomputable def sgDnfIterObs (dst : BitVec 32) (i : Nat) : List XyzzObsStepClass :=
  [ { pc := 0x0984#32
      memClass := classifyXyzzMemAccess (some (false, 0x0aac#32 + BitVec.ofNat 32 (4 * i), 4))
      status := some .stepped }
  , nsObs 0x0986#32, nsObs 0x098a#32, nsObs 0x098e#32
  , { pc := 0x0992#32
      memClass := classifyXyzzMemAccess (some (false, dst + BitVec.ofNat 32 (4 * i), 4))
      status := some .stepped }
  , nsObs 0x0994#32, nsObs 0x0996#32, nsObs 0x099a#32
  , { pc := 0x099c#32, memClass := .exact true (dst + BitVec.ofNat 32 (4 * i)) 4
      status := some .stepped }
  , nsObs 0x099e#32, nsObs 0x09a2#32, nsObs 0x09a6#32, nsObs 0x09a8#32
  , nsObs 0x09aa#32, nsObs 0x09ac#32, nsObs 0x09ae#32, nsObs 0x09b0#32 ]

noncomputable def sgDeNFoldPcs : List (BitVec 32) :=
  blockPcs 0x0976 sgDeNFoldPreSteps ++
  (List.range 4).flatMap (fun _ => sgDnfIterPcs) ++
  blockPcs 0x09b2 sgDnfTailSteps ++ [0x09b6#32] ++
  (List.range 4).flatMap (fun _ => sgDpfIterPcs) ++
  blockPcs 0x0962 sgDpfEpilSteps ++ [0x0966#32]

noncomputable def sgDeNFoldObs (dst : BitVec 32) : List XyzzObsStepClass :=
  pureObsDe (blockPcs 0x0976 sgDeNFoldPreSteps) ++
  (List.range 4).flatMap (sgDnfIterObs dst) ++
  pureObsDe (blockPcs 0x09b2 sgDnfTailSteps) ++ [nsObs 0x09b6#32] ++
  (List.range 4).flatMap (fun i => sgDpfIterObs (dst + BitVec.ofNat 32 (4 * (4 + i)))) ++
  pureObsDe (blockPcs 0x0962 sgDpfEpilSteps) ++ [nsObs 0x0966#32]

/-- Exact constant-time PC trace of `sg_update_de_n` (`0x0968..0x0974`, `528` steps). -/
noncomputable def sgUpdateDeNPcs : List (BitVec 32) :=
  [0x0968#32] ++ sgDeMacPcs ++ [0x096c#32] ++ sgDeNFoldPcs ++
  [0x0970#32] ++ sgDeNFoldPcs ++ [0x0974#32]

/-- Exact constant-time observation trace of `sg_update_de_n` (`528` steps). -/
noncomputable def sgUpdateDeNObs (dst sp : BitVec 32) : List XyzzObsStepClass :=
  [nsObs 0x0968#32] ++ sgDeMacObs dst sp ++ [nsObs 0x096c#32] ++ sgDeNFoldObs dst ++
  [nsObs 0x0970#32] ++ sgDeNFoldObs dst ++ [nsObs 0x0974#32]

/-! ## 3. Verified `.Le14_de_mac` (`0x08ec..0x0906`, `190` steps) -/

private theorem memReadWords_succ_val (m : BitVec 10 → BitVec 32) (base n : Nat) :
    xyzzWordsVal (memReadWords m base (n + 1)) =
      xyzzWordsVal (memReadWords m base n) +
        2 ^ (32 * n) * (m (BitVec.ofNat 10 (base + n))).toNat := by
  induction n generalizing base with
  | zero => simp [memReadWords, xyzzWordsVal]
  | succ k ih =>
    have h1 : xyzzWordsVal (memReadWords m base (k + 2)) =
        (m (BitVec.ofNat 10 base)).toNat + 2 ^ 32 * xyzzWordsVal (memReadWords m (base + 1) (k +
          1)) := rfl
    have h2 : xyzzWordsVal (memReadWords m base (k + 1)) =
        (m (BitVec.ofNat 10 base)).toNat + 2 ^ 32 * xyzzWordsVal (memReadWords m (base + 1) k) :=
          rfl
    rw [h1, h2, ih (base + 1), Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc, ← Nat.pow_add,
      show 32 + 32 * k = 32 * (k + 1) by omega, show base + 1 + k = base + (k + 1) by omega]

private theorem flatMap_congr_de {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem memReadWords_congr {m₁ m₂ : BitVec 10 → BitVec 32} {b l : Nat}
    (h : ∀ k < l, m₁ (BitVec.ofNat 10 (b + k)) = m₂ (BitVec.ofNat 10 (b + k))) :
    memReadWords m₁ b l = memReadWords m₂ b l := by
  induction l generalizing b with
  | zero => rfl
  | succ k ih =>
    simp only [memReadWords]
    congr 1
    · exact h 0 (by omega)
    · exact ih fun j hj => by
        rw [show b + 1 + j = b + (j + 1) by omega]
        exact h (j + 1) (by omega)

private theorem fifosEq_trans {a b c : XyzzFastState}
    (h1 : FifosEq a b) (h2 : FifosEq b c) : FifosEq a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

private theorem exec_bne_pc_de {clk : BitVec 30} {r1 r2 : SReg} {off : BitVec 32} {sz : Nat}
    {fs : XyzzFastState} :
    (execXyzzOp clk (.bne r1 r2 off) sz fs).pc =
      if fs.getR r1 != fs.getR r2 then (fs.pc + off) &&& ~~~1#32
      else (fs.pc + BitVec.ofNat 32 sz) &&& ~~~1#32 := rfl

private theorem exec_bne_eq_de {clk : BitVec 30} {r1 r2 : SReg} {off : BitVec 32} {sz : Nat}
    {fs : XyzzFastState} :
    execXyzzOp clk (.bne r1 r2 off) sz fs =
      { fs with pc := (execXyzzOp clk (.bne r1 r2 off) sz fs).pc } := rfl

private theorem xyzzFastState_eq {a b : XyzzFastState}
    (hpc : a.pc = b.pc) (hr : a.regs = b.regs) (hx26 : a.x26 = b.x26) (hx27 : a.x27 = b.x27)
    (hm : a.mem = b.mem) (hf0 : a.f0 = b.f0) (hf1 : a.f1 = b.f1) (hf2 : a.f2 = b.f2)
    (hf3 : a.f3 = b.f3) : a = b := by
  cases a; cases b; simp only at hpc hr hx26 hx27 hm hf0 hf1 hf2 hf3
  subst hpc hr hx26 hx27 hm hf0 hf1 hf2 hf3; rfl

private theorem jal_x7_step {fs : XyzzFastState} {pc : Nat} {off tgt ret : BitVec 32}
    {clk : BitVec 30}
    (hpc : fs.pc = BitVec.ofNat 32 pc)
    (hchk : checkXyzzStep pc 4 (.jal .x7 off) = true)
    (htgt : (BitVec.ofNat 32 pc + off) &&& ~~~1#32 = tgt)
    (hret : (BitVec.ofNat 32 pc + 4#32) &&& ~~~1#32 = ret) :
    ∃ f1 : XyzzFastState,
      XyzzRun [BitVec.ofNat 32 pc] [nsObs (BitVec.ofNat 32 pc)] fs [clk] f1 ∧
      f1.pc = tgt ∧ f1.getR .x7 = ret ∧
      f1.getR .x1 = fs.getR .x1 ∧ f1.getR .x2 = fs.getR .x2 ∧
      f1.getR .x5 = fs.getR .x5 ∧ f1.getR .x8 = fs.getR .x8 ∧
      f1.getR .x9 = fs.getR .x9 ∧ f1.getR .x10 = fs.getR .x10 ∧
      FifosEq f1 fs ∧ f1.mem = fs.mem := by
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, bf0, bf1, bf2, bf3⟩
  change pc0 = BitVec.ofNat 32 pc at hpc; subst pc0
  let fs0 : XyzzFastState :=
    ⟨BitVec.ofNat 32 pc, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, m0, bf0, bf1, bf2, bf3⟩
  have hrun :=
    xyzzRun_step1 pc 4 (.jal .x7 off) clk fs0 rfl hchk (fun _ _ _ h => by cases h) trivial
  let f1 := execXyzzOp clk (.jal .x7 off) 4 fs0
  exact ⟨f1, hrun, htgt, hret,
    (rfl : f1.getR .x1 = r1), (rfl : f1.getR .x2 = r2), (rfl : f1.getR .x5 = r5),
    (rfl : f1.getR .x8 = r8), (rfl : f1.getR .x9 = r9), (rfl : f1.getR .x10 = r10),
    ⟨(rfl : f1.f0 = bf0), (rfl : f1.f1 = bf1), (rfl : f1.f2 = bf2), (rfl : f1.f3 = bf3)⟩,
    (rfl : f1.mem = m0)⟩

private theorem sg_de_mac_iter {fs : XyzzFastState} {u v c : BitVec 32}
    {dstW i : Nat} {m0 : BitVec 10 → BitVec 32} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x08f6#32)
    (hx8 : fs.getR .x8 = u) (hx9 : fs.getR .x9 = v) (hx5 : fs.getR .x5 = c)
    (hx6 : fs.getR .x6 = BitVec.ofNat 32 (8 - i))
    (hx11 : fs.getR .x11 = 0x0eec#32 + 108#32 + BitVec.ofNat 32 (4 * i))
    (hx12 : fs.getR .x12 = 0x0eec#32 + 140#32 + BitVec.ofNat 32 (4 * i))
    (hx27 : fs.getR .x27 = BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i))
    (hi : i < 8) (hdst : dstW = 990 ∨ dstW = 998)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hcLo : -(2 ^ 30 : Int) ≤ c.toInt) (hcHi : c.toInt < (2 ^ 30 : Int))
    (hpres : MemPresOutside dstW (dstW + i) fs.mem m0)
    (hInv : (xyzzWordsVal (memReadWords fs.mem dstW i) : Int) + (2 ^ (32 * i) : Int) * c.toInt =
      u.toInt * (xyzzWordsVal (memReadWords m0 982 i) : Int) +
      v.toInt * (xyzzWordsVal (memReadWords m0 990 i) : Int))
    (hclks : clks.length = 23) :
    ∃ (fs' : XyzzFastState) (c' : BitVec 32),
      XyzzRun sgDeMacIterPcs (sgDeMacIterObs (BitVec.ofNat 32 (4 * dstW)) 0x0eec#32 i)
        fs clks fs' ∧
      fs'.pc = (if i + 1 = 8 then 0x0906#32 else 0x08f6#32) ∧
      fs'.getR .x8 = u ∧ fs'.getR .x9 = v ∧ fs'.getR .x5 = c' ∧
      fs'.getR .x6 = BitVec.ofNat 32 (8 - (i + 1)) ∧
      fs'.getR .x11 = 0x0eec#32 + 108#32 + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs'.getR .x12 = 0x0eec#32 + 140#32 + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs'.getR .x27 = BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x7 = fs.getR .x7 ∧ fs'.getR .x10 = fs.getR .x10 ∧
      -(2 ^ 30 : Int) ≤ c'.toInt ∧ c'.toInt < (2 ^ 30 : Int) ∧
      (xyzzWordsVal (memReadWords fs'.mem dstW (i + 1)) : Int) +
        (2 ^ (32 * (i + 1)) : Int) * c'.toInt =
        u.toInt * (xyzzWordsVal (memReadWords m0 982 (i + 1)) : Int) +
        v.toInt * (xyzzWordsVal (memReadWords m0 990 (i + 1)) : Int) ∧
      FifosEq fs' fs ∧ MemPresOutside dstW (dstW + (i + 1)) fs'.mem m0 := by
  let cJ := clks[0]'(by omega); let cMac := (clks.drop 1).take 18
  let cPost := (clks.drop 19).take 3; let cBne := clks[22]'(by omega)
  have hSplit : clks = [cJ] ++ cMac ++ cPost ++ [cBne] := by
    calc clks = [cJ] ++ clks.drop 1 := by simpa [cJ] using xyzz_drop_split1 clks 0 (by omega)
      _ = _ := by
        rw [xyzz_drop_cut clks 1 18, xyzz_drop_cut clks 19 3, xyzz_drop_split1 clks 22 (by omega),
          show clks.drop (22 + 1) = [] from List.drop_eq_nil_of_le (by omega), List.append_nil]
        simp [cMac, cPost, cBne]
  have hp1Nat : (0x0eec#32 + 108#32 + BitVec.ofNat 32 (4 * i) : BitVec 32).toNat = 4 * (982 + i) :=
    by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      show (0x0eec#32 + 108#32 : BitVec 32).toNat = 3928 by decide]; omega
  have hp2Nat : (0x0eec#32 + 140#32 + BitVec.ofNat 32 (4 * i) : BitVec 32).toNat = 4 * (990 + i) :=
    by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      show (0x0eec#32 + 140#32 : BitVec 32).toNat = 3960 by decide]; omega
  have hdNat : (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) : BitVec 32).toNat =
      4 * (dstW + i) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rcases hdst with rfl | rfl <;> omega
  have hExD := bv32_aligned_extract
    (show (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) : BitVec 32).toNat % 4 = 0 by
      rw [hdNat]; omega)
    (off := 0) (by decide) (by rw [hdNat]; rcases hdst with rfl | rfl <;> omega)
  have hloD : 0x0edc ≤ (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) + 0#32).toNat := by
    rw [BitVec.add_zero, hdNat]; rcases hdst with rfl | rfl <;> omega
  have eD : (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10 =
      BitVec.ofNat 10 (dstW + i) := by
    rw [hExD.2.2, hdNat, show 4 * (dstW + i) / 4 + 0 / 4 = dstW + i by omega]
  have hdec6 : BitVec.ofNat 32 (8 - i) + 0xffffffff#32 = BitVec.ofNat 32 (8 - (i + 1)) := by
    rw [show 8 - i = (8 - (i + 1)) + 1 by omega, bv32_sub1_ofNat]
  have hdNxt : BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) + 4#32 =
      BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hdNat, show (4#32 : BitVec 32).toNat = 4 from rfl, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]; rcases hdst with rfl | rfl <;> omega
  have hp1Nxt : 0x0eec#32 + 108#32 + BitVec.ofNat 32 (4 * i) + 4#32 =
      0x0eec#32 + 108#32 + BitVec.ofNat 32 (4 * (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hp1Nat, show (4#32 : BitVec 32).toNat = 4 from rfl, BitVec.toNat_add,
      show (0x0eec#32 + 108#32 : BitVec 32).toNat = 3928 by decide, BitVec.toNat_ofNat]; omega
  have hp2Nxt : 0x0eec#32 + 140#32 + BitVec.ofNat 32 (4 * i) + 4#32 =
      0x0eec#32 + 140#32 + BitVec.ofNat 32 (4 * (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hp2Nat, show (4#32 : BitVec 32).toNat = 4 from rfl, BitVec.toNat_add,
      show (0x0eec#32 + 140#32 : BitVec 32).toNat = 3960 by decide, BitVec.toNat_ofNat]; omega
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, mf, bf0, bf1, bf2, bf3⟩
  change pc0 = 0x08f6#32 at hpc; change r8 = u at hx8; change r9 = v at hx9; change r5 = c at hx5
  change r6 = BitVec.ofNat 32 (8 - i) at hx6
  change r11 = 0x0eec#32 + 108#32 + BitVec.ofNat 32 (4 * i) at hx11
  change r12 = 0x0eec#32 + 140#32 + BitVec.ofNat 32 (4 * i) at hx12
  change r27 = BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) at hx27
  subst pc0 r8 r9 r5 r6 r11 r12 r27
  let fs0 : XyzzFastState :=
    ⟨0x08f6#32, ⟨r1, r2, r3, r4, c, BitVec.ofNat 32 (8 - i), r7, u, v, r10,
      0x0eec#32 + 108#32 + BitVec.ofNat 32 (4 * i), 0x0eec#32 + 140#32 + BitVec.ofNat 32 (4 * i),
      r13, r14, r15⟩, r26, BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i),
      mf, bf0, bf1, bf2, bf3⟩
  have rJ := xyzzRun_step1 0x08f6 4 (.jal .x26 0xffffff6c#32) cJ fs0 rfl
    sgDeP_certs.2.1 (fun _ _ _ h => by cases h) trivial
  let f1 := execXyzzOp cJ (.jal .x26 0xffffff6c#32) 4 fs0
  obtain ⟨f2, rMac, pc2, hSum, hcLo', hcHi', hp1', hp2', r1_2, r2_2, r6_2, r7_2, r8_2, r9_2,
    r10_2, _, r27_2, ff2, m2⟩ :=
    xyzz_sg_mac_step_spec (fs := f1) (u := u) (v := v) (c := c)
      (p1 := 0x0eec#32 + 108#32 + BitVec.ofNat 32 (4 * i))
      (p2 := 0x0eec#32 + 140#32 + BitVec.ofNat 32 (4 * i)) (tgt := 0x08fa#32) (clks := cMac)
      (by change (0x08f6#32 + 0xffffff6c#32) &&& ~~~1#32 = 0x0862#32; decide)
      rfl rfl rfl rfl rfl (by change (0x08f6#32 + 4#32) &&& ~~~1#32 = 0x08fa#32; decide)
      (by rw [hp1Nat]; omega) (by rw [hp1Nat]; omega) (by rw [hp2Nat]; omega) (by rw [hp2Nat];
                                                                                  omega)
      huv hcLo hcHi (validRetPc_of_check sgDeRetPcs_ok (by simp)) (by simp [cMac, hclks])
  have r1_2' : f2.getR .x1 = r1 := r1_2.trans (rfl : f1.getR .x1 = r1)
  have r2_2' : f2.getR .x2 = r2 := r2_2.trans (rfl : f1.getR .x2 = r2)
  have r6_2' : f2.getR .x6 = BitVec.ofNat 32 (8 - i) := r6_2.trans (rfl : f1.getR .x6 = _)
  have r7_2' : f2.getR .x7 = r7 := r7_2.trans (rfl : f1.getR .x7 = r7)
  have r10_2' : f2.getR .x10 = r10 := r10_2.trans (rfl : f1.getR .x10 = r10)
  have r27_2' : f2.getR .x27 = BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) :=
    r27_2.trans (rfl : f1.getR .x27 = _)
  have m2' : f2.mem = mf := m2.trans (rfl : f1.mem = mf)
  have h1f0 : f1.f0 = bf0 := rfl; have h1f1 : f1.f1 = bf1 := rfl
  have h1f2 : f1.f2 = bf2 := rfl; have h1f3 : f1.f3 = bf3 := rfl
  dsimp only [FifosEq] at ff2; rw [h1f0, h1f1, h1f2, h1f3] at ff2
  obtain ⟨wOut, hwOut⟩ : ∃ x, f2.getR .x15 = x := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ x, f2.getR .x5 = x := ⟨_, rfl⟩
  rw [hwOut, hc2] at hSum; rw [hc2] at hcLo' hcHi'
  rcases f2 with ⟨pc2_, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
    q26, q27, mq, qf0, qf1, qf2, qf3⟩
  change pc2_ = 0x08fa#32 at pc2; change q1 = r1 at r1_2'; change q2 = r2 at r2_2'
  change q5 = c2 at hc2; change q6 = BitVec.ofNat 32 (8 - i) at r6_2'; change q7 = r7 at r7_2'
  change q8 = u at r8_2; change q9 = v at r9_2; change q10 = r10 at r10_2'
  change q11 = 0x0eec#32 + 108#32 + BitVec.ofNat 32 (4 * i) + 4#32 at hp1'
  change q12 = 0x0eec#32 + 140#32 + BitVec.ofNat 32 (4 * i) + 4#32 at hp2'
  change q15 = wOut at hwOut
  change q27 = BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) at r27_2'; change mq = mf at m2'
  subst pc2_ q1 q2 q5 q6 q7 q8 q9 q10 q11 q12 q15 q27 mq
  let f2' : XyzzFastState :=
    ⟨0x08fa#32, ⟨r1, r2, q3, q4, c2, BitVec.ofNat 32 (8 - i), r7, u, v, r10,
      0x0eec#32 + 108#32 + BitVec.ofNat 32 (4 * i) + 4#32,
      0x0eec#32 + 140#32 + BitVec.ofNat 32 (4 * i) + 4#32, q13, q14, wOut⟩,
      q26, BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i), mf, qf0, qf1, qf2, qf3⟩
  have rPost := xyzzRun_block_anyClks 0x08fa sgDeMacPostSteps cPost f2' rfl
    (by simp [cPost, sgDeMacPostSteps, hclks]) rfl sgDeP_certs.2.2.1
    ⟨⟨hloD, hExD.1, hExD.2.1⟩, trivial, trivial, trivial⟩
  let f3 := execXyzzBlock0 sgDeMacPostSteps f2'
  have pc3 : f3.pc = 0x0902#32 :=
    execXyzzBlock0_pc sgDeMacPostSteps 0x08fa f2' rfl (by decide) (by decide)
  have rBne := xyzzRun_step1 0x0902 4 (.bne .x6 .x0 0xfffffff4#32) cBne f3 pc3
    sgDeP_certs.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  have h4eq : execXyzzOp cBne (.bne .x6 .x0 0xfffffff4#32) 4 f3 =
      { f3 with pc := if i + 1 = 8 then 0x0906#32 else 0x08f6#32 } := by
    rw [exec_bne_eq_de, exec_bne_pc_de, pc3,
      show f3.getR .x6 = BitVec.ofNat 32 (8 - i) + 0xffffffff#32 from rfl,
      show f3.getR .x0 = 0#32 from rfl, hdec6]
    by_cases h8 : i + 1 = 8
    · rw [show 8 - (i + 1) = 0 by omega]; simp [h8]
    · rw [bne_iff_ne.mpr (bv32_ofNat_ne_zero (by omega) (by omega))]; simp [h8]
  rw [h4eq] at rBne
  let f4 : XyzzFastState := { f3 with pc := if i + 1 = 8 then 0x0906#32 else 0x08f6#32 }
  have hm3 : f3.mem = fun a => if a == BitVec.ofNat 10 (dstW + i) then wOut else mf a := by
    funext a
    change (if a == (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10
      then wOut else mf a) = _
    rw [eD]
  have hObsPost : blockObs0 0x08fa sgDeMacPostSteps f2' =
      [ { pc := 0x08fa#32
          memClass := .exact true (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i)) 4
          status := some .stepped }, nsObs 0x08fe#32, nsObs 0x0900#32 ] := by
    change [XyzzObsStepClass.mk 0x08fa#32
      (.exact true (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) + 0#32) 4) _, _, _] = _
    rw [BitVec.add_zero]; rfl
  have hJO : fastOpObs 0x08f6#32 (.jal .x26 0xffffff6c#32) fs0 = nsObs 0x08f6#32 := rfl
  have hBO : fastOpObs 0x0902#32 (.bne .x6 .x0 0xfffffff4#32) f3 = nsObs 0x0902#32 := rfl
  rw [hJO] at rJ; rw [hObsPost] at rPost; rw [hBO] at rBne
  have hfull : XyzzRun sgDeMacIterPcs
      (sgDeMacIterObs (BitVec.ofNat 32 (4 * dstW)) 0x0eec#32 i) fs0 clks f4 :=
    xyzzRun_cast (((rJ.trans rMac).trans rPost).trans rBne)
      (by simp only [sgDeMacIterPcs, List.append_assoc, List.cons_append, List.nil_append])
      (by simp only [sgDeMacIterObs, List.append_assoc, List.cons_append, List.nil_append])
      hSplit.symm
  have hInvNext : (xyzzWordsVal (memReadWords f3.mem dstW (i + 1)) : Int) +
      (2 ^ (32 * (i + 1)) : Int) * c2.toInt =
      u.toInt * (xyzzWordsVal (memReadWords m0 982 (i + 1)) : Int) +
      v.toInt * (xyzzWordsVal (memReadWords m0 990 (i + 1)) : Int) := by
    have hPreEq : memReadWords f3.mem dstW i = memReadWords mf dstW i :=
      memReadWords_congr fun k hk => by
        rw [hm3]
        have hne : BitVec.ofNat 10 (dstW + k) ≠ BitVec.ofNat 10 (dstW + i) := fun h => by
          have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this
          rcases hdst with rfl | rfl <;> omega
        simp [beq_false_of_ne hne]
    rw [memReadWords_succ_val, hPreEq, hm3]; simp only [beq_self_eq_true, ↓reduceIte]
    rw [memReadWords_succ_val m0 982 i, memReadWords_succ_val m0 990 i]
    have hxEq : f1.mem (BitVec.ofNat 10 ((0x0eec#32 + 108#32 +
      BitVec.ofNat 32 (4 * i)).toNat / 4)) =
        m0 (BitVec.ofNat 10 (982 + i)) := by
      change mf _ = _; rw [hp1Nat, show 4 * (982 + i) / 4 = 982 + i by omega]
      exact hpres _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                        rcases hdst with rfl | rfl <;> omega)
    have hyEq : f1.mem (BitVec.ofNat 10 ((0x0eec#32 + 140#32 +
      BitVec.ofNat 32 (4 * i)).toNat / 4)) =
        m0 (BitVec.ofNat 10 (990 + i)) := by
      change mf _ = _; rw [hp2Nat, show 4 * (990 + i) / 4 = 990 + i by omega]
      exact hpres _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                        rcases hdst with rfl | rfl <;> omega)
    rw [hxEq, hyEq] at hSum
    have hpow : (2 ^ (32 * (i + 1)) : Int) = (2 ^ (32 * i) : Int) * (2 ^ 32 : Int) := by
      rw [show 32 * (i + 1) = 32 * i + 32 by omega, Int.pow_add]
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_add, Int.natCast_mul,
      Int.natCast_pow, Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
      show ((2 : Nat) : Int) = 2 from rfl, hpow]
    generalize (2 ^ (32 * i) : Int) = P at hInv ⊢
    grobner
  have h3x6 : f3.getR .x6 = BitVec.ofNat 32 (8 - i) + 0xffffffff#32 := rfl
  have h3x11 : f3.getR .x11 = 0x0eec#32 + 108#32 + BitVec.ofNat 32 (4 * i) + 4#32 := rfl
  have h3x12 : f3.getR .x12 = 0x0eec#32 + 140#32 + BitVec.ofNat 32 (4 * i) + 4#32 := rfl
  have h3x27 : f3.getR .x27 = BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) + 4#32 := rfl
  have h3x8 : f3.getR .x8 = u := rfl; have h3x9 : f3.getR .x9 = v := rfl
  have h3x5 : f3.getR .x5 = c2 := rfl; have h3x1 : f3.getR .x1 = r1 := rfl
  have h3x2 : f3.getR .x2 = r2 := rfl; have h3x7 : f3.getR .x7 = r7 := rfl
  have h3x10 : f3.getR .x10 = r10 := rfl
  have h3f : FifosEq f3 fs0 :=
    ⟨(rfl : f3.f0 = qf0).trans ff2.1, (rfl : f3.f1 = qf1).trans ff2.2.1,
     (rfl : f3.f2 = qf2).trans ff2.2.2.1, (rfl : f3.f3 = qf3).trans ff2.2.2.2⟩
  refine ⟨f4, c2, hfull, rfl, h3x8, h3x9, h3x5, h3x6.trans hdec6, h3x11.trans hp1Nxt,
    h3x12.trans hp2Nxt, h3x27.trans hdNxt, h3x1, h3x2, h3x7, h3x10, hcLo', hcHi', hInvNext, h3f,
    fun a ha => ?_⟩
  have hne : a ≠ BitVec.ofNat 10 (dstW + i) := fun h => by
    subst h; rw [BitVec.toNat_ofNat] at ha; rcases hdst with rfl | rfl <;> omega
  change f3.mem a = m0 a; rw [hm3]; simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  exact hpres a (by omega)

private theorem sg_de_mac_loop {dstW : Nat} (hdst : dstW = 990 ∨ dstW = 998)
    (m0 : BitVec 10 → BitVec 32) :
    ∀ k : Nat, k ≤ 8 →
    ∀ {fs : XyzzFastState} {u v : BitVec 32} {clks : List (BitVec 30)},
      fs.pc = 0x08f6#32 →
      fs.getR .x8 = u → fs.getR .x9 = v → fs.getR .x5 = 0#32 →
      fs.getR .x6 = 8#32 →
      fs.getR .x11 = 0x0eec#32 + 108#32 →
      fs.getR .x12 = 0x0eec#32 + 140#32 →
      fs.getR .x27 = BitVec.ofNat 32 (4 * dstW) →
      u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30 →
      fs.mem = m0 → clks.length = 23 * k →
      ∃ (fs' : XyzzFastState) (c' : BitVec 32),
        XyzzRun ((List.range k).flatMap fun _ => sgDeMacIterPcs)
          ((List.range k).flatMap (sgDeMacIterObs (BitVec.ofNat 32 (4 * dstW)) 0x0eec#32))
          fs clks fs' ∧
        fs'.pc = (if k = 8 then 0x0906#32 else 0x08f6#32) ∧
        fs'.getR .x8 = u ∧ fs'.getR .x9 = v ∧ fs'.getR .x5 = c' ∧
        fs'.getR .x6 = BitVec.ofNat 32 (8 - k) ∧
        fs'.getR .x11 = 0x0eec#32 + 108#32 + BitVec.ofNat 32 (4 * k) ∧
        fs'.getR .x12 = 0x0eec#32 + 140#32 + BitVec.ofNat 32 (4 * k) ∧
        fs'.getR .x27 = BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * k) ∧
        fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
        fs'.getR .x7 = fs.getR .x7 ∧ fs'.getR .x10 = fs.getR .x10 ∧
        -(2 ^ 30 : Int) ≤ c'.toInt ∧ c'.toInt < (2 ^ 30 : Int) ∧
        (xyzzWordsVal (memReadWords fs'.mem dstW k) : Int) + (2 ^ (32 * k) : Int) * c'.toInt =
          u.toInt * (xyzzWordsVal (memReadWords m0 982 k) : Int) +
          v.toInt * (xyzzWordsVal (memReadWords m0 990 k) : Int) ∧
        FifosEq fs' fs ∧ MemPresOutside dstW (dstW + k) fs'.mem m0 := by
  intro k hk
  induction k with
  | zero =>
    intro fs u v clks hpc hx8 hx9 hx5 hx6 hx11 hx12 hx27 huv hm0 hclks
    cases clks with
    | cons _ _ => simp at hclks
    | nil =>
      refine ⟨fs, 0#32, XyzzRun.refl fs, by simpa using hpc, hx8, hx9, hx5, hx6,
        by simpa using hx11, by simpa using hx12, by simpa using hx27,
        rfl, rfl, rfl, rfl, by decide, by decide,
        by simp [memReadWords, xyzzWordsVal],
        ⟨rfl, rfl, rfl, rfl⟩, hm0 ▸ MemPresOutside.refl _ _ _⟩
  | succ k ih =>
    intro fs u v clks hpc hx8 hx9 hx5 hx6 hx11 hx12 hx27 huv hm0 hclks
    let c0 := clks.take (23 * k)
    let c1 := clks.drop (23 * k)
    have hSplit : clks = c0 ++ c1 := (List.take_append_drop (23 * k) clks).symm
    obtain ⟨f1, c1v, r0, pc1, r8_1, r9_1, r5_1, r6_1, r11_1, r12_1, r27_1, r1_1, r2_1, r7_1,
      r10_1, hcLo1, hcHi1, hInv1, ff1, hpres1⟩ :=
      ih (by omega) (clks := c0) hpc hx8 hx9 hx5 hx6 hx11 hx12 hx27 huv hm0
        (by dsimp only [c0]; rw [List.length_take, hclks]; omega)
    have hk8 : k ≠ 8 := by omega
    simp only [hk8, ↓reduceIte] at pc1
    obtain ⟨f2, c2v, r1, pc2, r8_2, r9_2, r5_2, r6_2, r11_2, r12_2, r27_2, r1_2, r2_2, r7_2,
      r10_2, hcLo2, hcHi2, hInv2, ff2, hpres2⟩ :=
      sg_de_mac_iter (fs := f1) (dstW := dstW) (i := k) (m0 := m0) (clks := c1)
        pc1 r8_1 r9_1 r5_1 r6_1 r11_1 r12_1 r27_1 (by omega) hdst huv hcLo1 hcHi1 hpres1 hInv1
        (by dsimp only [c1]; rw [List.length_drop, hclks]; omega)
    have hfull : XyzzRun ((List.range (k + 1)).flatMap fun _ => sgDeMacIterPcs)
        ((List.range (k + 1)).flatMap (sgDeMacIterObs (BitVec.ofNat 32 (4 * dstW)) 0x0eec#32))
        fs clks f2 :=
      xyzzRun_cast (r0.trans r1)
        (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil])
        (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil])
        hSplit.symm
    exact ⟨f2, c2v, hfull, pc2, r8_2, r9_2, r5_2, r6_2, r11_2, r12_2, r27_2,
      r1_2.trans r1_1, r2_2.trans r2_1, r7_2.trans r7_1, r10_2.trans r10_1,
      hcLo2, hcHi2, hInv2,
      ⟨ff2.1.trans ff1.1, ff2.2.1.trans ff1.2.1, ff2.2.2.1.trans ff1.2.2.1,
       ff2.2.2.2.trans ff1.2.2.2⟩, hpres2⟩

/-- Exact `190`-step specification for `.Le14_de_mac` (`0x08ec..0x0906`). -/
theorem xyzz_de_mac_spec {fs : XyzzFastState} {u v t2 : BitVec 32} {dstW : Nat}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x08ec#32) (hsp : fs.getR .x2 = 0x0eec#32)
    (hx10 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (hx8 : fs.getR .x8 = u) (hx9 : fs.getR .x9 = v) (hx7 : fs.getR .x7 = t2)
    (hdst : dstW = 990 ∨ dstW = 998)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hret : ValidRetPc t2) (hclks : clks.length = 190) :
    ∃ (fs' : XyzzFastState) (c' : BitVec 32),
      XyzzRun sgDeMacPcs (sgDeMacObs (BitVec.ofNat 32 (4 * dstW)) 0x0eec#32) fs clks fs' ∧
      fs'.pc = t2 ∧ fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = 0x0eec#32 ∧
      fs'.getR .x10 = BitVec.ofNat 32 (4 * dstW) ∧ fs'.getR .x5 = c' ∧
      -(2 ^ 30 : Int) ≤ c'.toInt ∧ c'.toInt < (2 ^ 30 : Int) ∧
      (xyzzWordsVal (memReadWords fs'.mem dstW 8) : Int) + (2 ^ 256 : Int) * c'.toInt =
        u.toInt * (xyzzWordsVal (memReadWords fs.mem 982 8) : Int) +
        v.toInt * (xyzzWordsVal (memReadWords fs.mem 990 8) : Int) ∧
      FifosEq fs' fs ∧ MemPresOutside dstW (dstW + 8) fs'.mem fs.mem := by
  let cPre := clks.take 5; let cLp := (clks.drop 5).take 184; let cRt := clks[189]'(by omega)
  have hSplit : clks = cPre ++ cLp ++ [cRt] := by
    calc clks = cPre ++ clks.drop 5 := (List.take_append_drop 5 clks).symm
      _ = _ := by
        rw [xyzz_drop_cut clks 5 184, xyzz_drop_split1 clks 189 (by omega),
          show clks.drop (189 + 1) = [] from List.drop_eq_nil_of_le (by omega), List.append_nil]
        simp [cLp, cRt]
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, bf0, bf1, bf2, bf3⟩
  change pc0 = 0x08ec#32 at hpc; change r2 = 0x0eec#32 at hsp
  change r10 = BitVec.ofNat 32 (4 * dstW) at hx10; change r8 = u at hx8; change r9 = v at hx9
  change r7 = t2 at hx7; subst pc0 r2 r10 r8 r9 r7
  let fs0 : XyzzFastState :=
    ⟨0x08ec#32, ⟨r1, 0x0eec#32, r3, r4, r5, r6, t2, u, v, BitVec.ofNat 32 (4 * dstW),
      r11, r12, r13, r14, r15⟩, r26, r27, m0, bf0, bf1, bf2, bf3⟩
  have rPre := xyzzRun_block_anyClks 0x08ec sgDeMacPreSteps cPre fs0 rfl
    (by simp [cPre, sgDeMacPreSteps, hclks]) rfl sgDeP_certs.1
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  let f1 := execXyzzBlock0 sgDeMacPreSteps fs0
  obtain ⟨f2, c', rLp, pc2, _, _, x5_2, _, _, _, _, x1_2, x2_2, x7_2, x10_2, hcLo', hcHi',
    hInv, ff2, hpres⟩ :=
    sg_de_mac_loop hdst m0 8 (by decide) (fs := f1) (u := u) (v := v) (clks := cLp)
      (execXyzzBlock0_pc sgDeMacPreSteps 0x08ec fs0 rfl (by decide) (by decide))
      rfl rfl (BitVec.zero_add 0#32) (BitVec.zero_add 8#32) rfl rfl (BitVec.zero_add _) huv rfl
      (by simp [cLp, hclks])
  simp only [↓reduceIte] at pc2
  have x1_2' : f2.getR .x1 = r1 := x1_2.trans (rfl : f1.getR .x1 = r1)
  have x2_2' : f2.getR .x2 = 0x0eec#32 := x2_2.trans (rfl : f1.getR .x2 = 0x0eec#32)
  have x7_2' : f2.getR .x7 = t2 := x7_2.trans (rfl : f1.getR .x7 = t2)
  have x10_2' : f2.getR .x10 = BitVec.ofNat 32 (4 * dstW) := x10_2.trans (rfl : f1.getR .x10 = _)
  have h1f0 : f1.f0 = bf0 := rfl; have h1f1 : f1.f1 = bf1 := rfl
  have h1f2 : f1.f2 = bf2 := rfl; have h1f3 : f1.f3 = bf3 := rfl
  dsimp only [FifosEq] at ff2; rw [h1f0, h1f1, h1f2, h1f3] at ff2
  have rRt := xyzzRun_jr_eq (r := .x7) (tgt := t2) (clk := cRt) pc2 x7_2' hret
    sgDeP_certs.2.2.2.2.1
  have hObsPre : blockObs0 0x08ec sgDeMacPreSteps fs0 =
      pureObsDe (blockPcs 0x08ec sgDeMacPreSteps) := rfl
  have hfull : XyzzRun sgDeMacPcs (sgDeMacObs (BitVec.ofNat 32 (4 * dstW)) 0x0eec#32) fs0 clks
      { f2 with pc := t2 } :=
    xyzzRun_cast ((rPre.trans rLp).trans rRt)
      (by simp only [sgDeMacPcs, List.append_assoc])
      (by rw [hObsPre]; simp only [sgDeMacObs, nsObs, List.append_assoc]) hSplit.symm
  exact ⟨{ f2 with pc := t2 }, c', hfull, rfl, x1_2', x2_2', x10_2', x5_2, hcLo', hcHi',
    hInv, ff2, hpres⟩

/-! ## 4. Shared `.Ldpf_l` Loop, `.Lde_p_fold` & `sg_update_de_p` (`560` steps) -/

private theorem sg_dpf_iter {fs : XyzzFastState} {t0 s1 m n : BitVec 32} {wIdx : Nat}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0922#32)
    (hx5 : fs.getR .x5 = t0) (hx9 : fs.getR .x9 = s1)
    (hx10 : fs.getR .x10 = BitVec.ofNat 32 (4 * wIdx))
    (hx11 : fs.getR .x11 = m) (hx12 : fs.getR .x12 = n)
    (hwLo : 951 ≤ wIdx) (hwHi : wIdx < 1024)
    (htLo : -(2 ^ 30 : Int) ≤ t0.toInt) (htHi : t0.toInt < (2 ^ 30 : Int))
    (hsLo : -(2 ^ 30 : Int) ≤ s1.toInt) (hsHi : s1.toInt ≤ (2 ^ 30 : Int))
    (hclks : clks.length = 22) :
    let coeff : Int :=
      if (m &&& 1#32) = 0#32 then 0 else if (n &&& 1#32) = 0#32 then 1 else -1
    ∃ (fs' : XyzzFastState) (s1' : BitVec 32),
      XyzzRun sgDpfIterPcs (sgDpfIterObs (BitVec.ofNat 32 (4 * wIdx))) fs clks fs' ∧
      fs'.pc = (if (m >>> 1) = 0#32 then 0x0962#32 else 0x0922#32) ∧
      fs'.getR .x5 = t0 ∧ fs'.getR .x9 = s1' ∧
      fs'.getR .x10 = BitVec.ofNat 32 (4 * (wIdx + 1)) ∧
      fs'.getR .x11 = m >>> 1 ∧ fs'.getR .x12 = n >>> 1 ∧
      fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x7 = fs.getR .x7 ∧ fs'.getR .x26 = fs.getR .x26 ∧
      -(1 : Int) ≤ s1'.toInt ∧ s1'.toInt ≤ 1 ∧
      ((fs'.mem (BitVec.ofNat 10 wIdx)).toNat : Int) + (2 ^ 32 : Int) * s1'.toInt =
        ((fs.mem (BitVec.ofNat 10 wIdx)).toNat : Int) + s1.toInt + coeff * t0.toInt ∧
      FifosEq fs' fs ∧
      (∀ a : BitVec 10, a ≠ BitVec.ofNat 10 wIdx → fs'.mem a = fs.mem a) := by
  dsimp only
  let cA := clks.take 8; let cB := (clks.drop 8).take 9
  let cC := (clks.drop 17).take 4; let cBr := clks[21]'(by omega)
  have hSplit : clks = cA ++ cB ++ cC ++ [cBr] := by
    calc clks = cA ++ clks.drop 8 := (List.take_append_drop 8 clks).symm
      _ = _ := by
        rw [xyzz_drop_cut clks 8 9, xyzz_drop_cut clks 17 4, xyzz_drop_split1 clks 21 (by omega),
          show clks.drop (21 + 1) = [] from List.drop_eq_nil_of_le (by omega), List.append_nil]
        simp [cB, cC, cBr]
  have hwNat : (BitVec.ofNat 32 (4 * wIdx)).toNat = 4 * wIdx := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hEx := bv32_aligned_extract
    (show (BitVec.ofNat 32 (4 * wIdx)).toNat % 4 = 0 by rw [hwNat]; omega)
    (off := 0) (by decide) (by rw [hwNat]; omega)
  have hloW : 0x0edc ≤ (BitVec.ofNat 32 (4 * wIdx) + 0#32).toNat := by
    rw [BitVec.add_zero, hwNat]; omega
  have eW : (BitVec.ofNat 32 (4 * wIdx) + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 wIdx := by
    rw [hEx.2.2, hwNat, show 4 * wIdx / 4 + 0 / 4 = wIdx by omega]
  have hwNxt : BitVec.ofNat 32 (4 * wIdx) + 4#32 = BitVec.ofNat 32 (4 * (wIdx + 1)) := by
    rw [show (4#32 : BitVec 32) = BitVec.ofNat 32 4 from rfl, ← BitVec.ofNat_add]; congr 1
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, bf0, bf1, bf2, bf3⟩
  change pc0 = 0x0922#32 at hpc; change r5 = t0 at hx5; change r9 = s1 at hx9
  change r10 = BitVec.ofNat 32 (4 * wIdx) at hx10; change r11 = m at hx11; change r12 = n at hx12
  subst pc0 r5 r9 r10 r11 r12
  let fs0 : XyzzFastState :=
    ⟨0x0922#32, ⟨r1, r2, r3, r4, t0, r6, r7, r8, s1, BitVec.ofNat 32 (4 * wIdx), m, n,
      r13, r14, r15⟩, r26, r27, m0, bf0, bf1, bf2, bf3⟩
  have hCert := sgDeP_certs
  let negMask := 0#32 - (n &&& 1#32); let actMask := 0#32 - (m &&& 1#32)
  let a4 := ((t0 ^^^ negMask) - negMask) &&& actMask
  have rA := xyzzRun_block_anyClks 0x0922 sgDpfASteps cA fs0 rfl
    (by simp [cA, sgDpfASteps, hclks]) rfl hCert.2.2.2.2.2.2.2.2.2.2.1
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  let fsA : XyzzFastState :=
    ⟨0x093e#32, ⟨r1, r2, a4.sshiftRight 31, r4, t0, r6, r7, r8, s1, BitVec.ofNat 32 (4 * wIdx),
      m, n, actMask, a4, r15⟩, r26, r27, m0, bf0, bf1, bf2, bf3⟩
  have hAeq : execXyzzBlock0 sgDpfASteps fs0 = fsA :=
    xyzzFastState_eq (execXyzzBlock0_pc sgDpfASteps 0x0922 fs0 rfl (by decide) (by decide))
      rfl rfl rfl rfl rfl rfl rfl rfl
  rw [hAeq] at rA
  have rB := xyzzRun_block_anyClks 0x093e sgDpfBSteps cB fsA rfl
    (by simp [cB, sgDpfBSteps, hclks]) rfl hCert.2.2.2.2.2.2.2.2.2.2.2.1
    ⟨⟨hEx.1, hEx.2.1⟩, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial⟩
  let x := m0 (BitVec.ofNat 10 wIdx); let x1 := x + s1
  let k1 : BitVec 32 := if BitVec.ult x1 s1 then 1#32 else 0#32
  let x2 := x1 + a4; let k2 : BitVec 32 := if BitVec.ult x2 a4 then 1#32 else 0#32
  let s1' := s1.sshiftRight 31 + k1 + a4.sshiftRight 31 + k2
  let fsB : XyzzFastState :=
    ⟨0x0958#32, ⟨r1, r2, a4.sshiftRight 31, s1.sshiftRight 31, t0, r6, r7, r8, s1',
      BitVec.ofNat 32 (4 * wIdx), m, n, x2, k2, r15⟩, r26, k1, m0, bf0, bf1, bf2, bf3⟩
  have hBeq : execXyzzBlock0 sgDpfBSteps fsA = fsB :=
    xyzzFastState_eq (execXyzzBlock0_pc sgDpfBSteps 0x093e fsA rfl (by decide) (by decide))
      (by have hraw : (execXyzzBlock0 sgDpfBSteps fsA).regs =
            BioRegs.mk r1 r2 (a4.sshiftRight 31) (s1.sshiftRight 31) t0 r6 r7 r8
              (s1.sshiftRight 31 +
                (if (m0 ((BitVec.ofNat 32 (4 * wIdx) + 0#32).extractLsb' 2 10) + s1) < s1
                  then 1#32 else 0#32) + a4.sshiftRight 31 +
                (if (m0 ((BitVec.ofNat 32 (4 * wIdx) + 0#32).extractLsb' 2 10) + s1 + a4) < a4
                  then 1#32 else 0#32))
              (BitVec.ofNat 32 (4 * wIdx)) m n
              (m0 ((BitVec.ofNat 32 (4 * wIdx) + 0#32).extractLsb' 2 10) + s1 + a4)
              (if (m0 ((BitVec.ofNat 32 (4 * wIdx) + 0#32).extractLsb' 2 10) + s1 + a4) < a4
                then 1#32 else 0#32) r15 := rfl
          rw [hraw, eW]; simp only [fsB, s1', k1, k2, x2, x1, x, BitVec.ult_iff_lt])
      rfl
      (by have hraw : (execXyzzBlock0 sgDpfBSteps fsA).x27 =
            (if (m0 ((BitVec.ofNat 32 (4 * wIdx) + 0#32).extractLsb' 2 10) + s1) < s1
              then 1#32 else 0#32) := rfl
          rw [hraw, eW]; simp only [fsB, k1, x1, x, BitVec.ult_iff_lt])
      rfl rfl rfl rfl rfl
  rw [hBeq] at rB
  have rC := xyzzRun_block_anyClks 0x0958 sgDpfCSteps cC fsB rfl
    (by simp [cC, sgDpfCSteps, hclks]) rfl hCert.2.2.2.2.2.2.2.2.2.2.2.2.1
    ⟨⟨hloW, hEx.1, hEx.2.1⟩, trivial, trivial, trivial, trivial⟩
  let fC := execXyzzBlock0 sgDpfCSteps fsB
  have pcC : fC.pc = 0x0960#32 :=
    execXyzzBlock0_pc sgDpfCSteps 0x0958 fsB rfl (by decide) (by decide)
  have rBr := xyzzRun_step1 0x0960 2 (.bne .x11 .x0 0xffffffc2#32) cBr fC pcC
    hCert.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  let fEnd := execXyzzOp cBr (.bne .x11 .x0 0xffffffc2#32) 2 fC
  have pcEnd : fEnd.pc = if (m >>> 1) = 0#32 then 0x0962#32 else 0x0922#32 := by
    have h1 : fEnd.pc = if fC.getR .x11 != 0#32 then (fC.pc + 0xffffffc2#32) &&& ~~~1#32
      else (fC.pc + 2#32) &&& ~~~1#32 := rfl
    have hx11' : fC.getR .x11 = m >>> 1 := rfl
    rw [h1, pcC, hx11']; by_cases h0 : (m >>> 1) = 0#32 <;> simp [h0]
  have hmC : fC.mem = fun a => if a == BitVec.ofNat 10 wIdx then x2 else m0 a := by
    have hraw : fC.mem = fun a =>
        if a == (BitVec.ofNat 32 (4 * wIdx) + 0#32).extractLsb' 2 10 then x2 else m0 a := rfl
    rw [hraw, eW]
  have hObsA : blockObs0 0x0922 sgDpfASteps fs0 = pureObsDe (blockPcs 0x0922 sgDpfASteps) := rfl
  have hObsB : blockObs0 0x093e sgDpfBSteps fsA =
      [{ pc := 0x093e#32
         memClass := classifyXyzzMemAccess (some (false, BitVec.ofNat 32 (4 * wIdx), 4))
         status := some .stepped }] ++
      pureObsDe (blockPcs 0x0940 sgDpfBSteps.tail) := by
    have hraw : blockObs0 0x093e sgDpfBSteps fsA =
        [{ pc := 0x093e#32
           memClass := classifyXyzzMemAccess (some (false, BitVec.ofNat 32 (4 * wIdx) + 0#32, 4))
           status := some .stepped }] ++
        pureObsDe (blockPcs 0x0940 sgDpfBSteps.tail) := rfl
    rw [hraw, BitVec.add_zero]
  have hObsC : blockObs0 0x0958 sgDpfCSteps fsB =
      [ { pc := 0x0958#32, memClass := .exact true (BitVec.ofNat 32 (4 * wIdx)) 4
          status := some .stepped }
      , nsObs 0x095a#32, nsObs 0x095c#32, nsObs 0x095e#32 ] := by
    have hraw : blockObs0 0x0958 sgDpfCSteps fsB =
        [ { pc := 0x0958#32, memClass := .exact true (BitVec.ofNat 32 (4 * wIdx) + 0#32) 4
            status := some .stepped }
        , nsObs 0x095a#32, nsObs 0x095c#32, nsObs 0x095e#32 ] := rfl
    rw [hraw, BitVec.add_zero]
  have hObsBr : fastOpObs 0x0960#32 (.bne .x11 .x0 0xffffffc2#32) fC = nsObs 0x0960#32 := rfl
  rw [hObsA] at rA; rw [hObsB] at rB; rw [hObsC] at rC; rw [hObsBr] at rBr
  have hfull : XyzzRun sgDpfIterPcs (sgDpfIterObs (BitVec.ofNat 32 (4 * wIdx))) fs0 clks fEnd :=
    xyzzRun_cast (((rA.trans rB).trans rC).trans rBr)
      (by simp only [sgDpfIterPcs, List.append_assoc])
      (by simp only [sgDpfIterObs, List.append_assoc, List.cons_append, List.nil_append])
      hSplit.symm
  have hmc := sgDeFold_mask_coeff t0 m n htLo htHi
  have hst := sgDpf_step_exact x s1 a4 hsLo hsHi hmc.2.1 hmc.2.2
  refine ⟨fEnd, s1', hfull, pcEnd, (rfl : fEnd.getR .x5 = t0), (rfl : fEnd.getR .x9 = s1'),
    hwNxt, (rfl : fEnd.getR .x11 = m >>> 1), (rfl : fEnd.getR .x12 = n >>> 1),
    (rfl : fEnd.getR .x1 = r1), (rfl : fEnd.getR .x2 = r2), (rfl : fEnd.getR .x7 = r7),
    (rfl : fEnd.getR .x26 = r26), hst.2.1, hst.2.2, ?_,
    ⟨(rfl : fEnd.f0 = bf0), (rfl : fEnd.f1 = bf1), (rfl : fEnd.f2 = bf2), (rfl : fEnd.f3 = bf3)⟩,
    fun a hne => by change fC.mem a = m0 a; rw [hmC]; simp [beq_false_of_ne hne]⟩
  change ((fC.mem (BitVec.ofNat 10 wIdx)).toNat : Int) + (2 ^ 32 : Int) * s1'.toInt = _
  rw [hmC]; simp only [beq_self_eq_true, ↓reduceIte]; rw [hst.1, hmc.1]

private theorem sg_dpf_loop :
    ∀ (k : Nat), 1 ≤ k →
    ∀ {fs : XyzzFastState} {t0 s1 m n : BitVec 32} {baseW : Nat} {clks : List (BitVec 30)},
      fs.pc = 0x0922#32 →
      fs.getR .x5 = t0 → fs.getR .x9 = s1 →
      fs.getR .x10 = BitVec.ofNat 32 (4 * baseW) →
      fs.getR .x11 = m → fs.getR .x12 = n →
      (∀ j < k - 1, (m >>> (j + 1)) ≠ 0#32) → (m >>> k) = 0#32 →
      951 ≤ baseW → baseW + k ≤ 1024 →
      -(2 ^ 30 : Int) ≤ t0.toInt → t0.toInt < (2 ^ 30 : Int) →
      -(2 ^ 30 : Int) ≤ s1.toInt → s1.toInt ≤ (2 ^ 30 : Int) →
      clks.length = 22 * k →
      ∃ (fs' : XyzzFastState) (s1' : BitVec 32),
        XyzzRun ((List.range k).flatMap fun _ => sgDpfIterPcs)
          ((List.range k).flatMap fun i =>
            sgDpfIterObs (BitVec.ofNat 32 (4 * baseW) + BitVec.ofNat 32 (4 * i)))
          fs clks fs' ∧
        fs'.pc = 0x0962#32 ∧ fs'.getR .x5 = t0 ∧ fs'.getR .x9 = s1' ∧
        fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
        fs'.getR .x7 = fs.getR .x7 ∧ fs'.getR .x26 = fs.getR .x26 ∧
        -(1 : Int) ≤ s1'.toInt ∧ s1'.toInt ≤ 1 ∧
        (xyzzWordsVal (memReadWords fs'.mem baseW k) : Int) + (2 ^ (32 * k) : Int) * s1'.toInt =
          (xyzzWordsVal (memReadWords fs.mem baseW k) : Int) + s1.toInt +
            dpfWeight k m n * t0.toInt ∧
        FifosEq fs' fs ∧ MemPresOutside baseW (baseW + k) fs'.mem fs.mem := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro fs t0 s1 m n baseW clks hpc hx5 hx9 hx10 hx11 hx12 hne hz hwLo hwHi htLo htHi
      hsLo hsHi hclks
    let c0 := clks.take 22
    let cr := clks.drop 22
    have hSplit : clks = c0 ++ cr := (List.take_append_drop 22 clks).symm
    obtain ⟨f1, s1_1, r1, pc1, x5_1, x9_1, x10_1, x11_1, x12_1, x1_1, x2_1, x7_1, x26_1,
      hsLo1, hsHi1, hEq1, ff1, hm1⟩ :=
      sg_dpf_iter (clks := c0) hpc hx5 hx9 hx10 hx11 hx12 hwLo (by omega) htLo htHi hsLo hsHi
        (by dsimp only [c0]; rw [List.length_take, hclks]; omega)
    cases k with
    | zero =>
      have hcr : cr = [] := List.drop_eq_nil_of_le (by omega)
      have hEq : clks = c0 := by rw [hSplit, hcr, List.append_nil]
      simp only [hz, ↓reduceIte] at pc1
      have hfull : XyzzRun ((List.range 1).flatMap fun _ => sgDpfIterPcs)
          ((List.range 1).flatMap fun i =>
            sgDpfIterObs (BitVec.ofNat 32 (4 * baseW) + BitVec.ofNat 32 (4 * i)))
          fs clks f1 :=
        xyzzRun_cast r1 (by simp) (by simp) hEq.symm
      refine ⟨f1, s1_1, hfull, pc1, x5_1, x9_1, x1_1, x2_1, x7_1, x26_1, hsLo1, hsHi1, ?_, ff1,
        fun a ha => hm1 a (by
          intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega)⟩
      simp only [memReadWords, xyzzWordsVal, dpfWeight, Nat.mul_zero, Nat.add_zero,
        Int.mul_zero, Int.add_zero]
      exact hEq1
    | succ k' =>
      have hne1 : (m >>> 1) ≠ 0#32 := hne 0 (by omega)
      simp only [hne1, ↓reduceIte] at pc1
      have hsh : ∀ a : BitVec 32, ∀ j : Nat, (a >>> 1) >>> j = a >>> (j + 1) := by
        intro a j
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
          ← Nat.pow_add, Nat.add_comm 1 j]
      obtain ⟨f2, s1_2, r2, pc2, x5_2, x9_2, x1_2, x2_2, x7_2, x26_2, hsLo2, hsHi2, hEq2,
        ff2, hm2⟩ :=
        ih (by omega) (fs := f1) (t0 := t0) (s1 := s1_1) (m := m >>> 1) (n := n >>> 1)
          (baseW := baseW + 1) (clks := cr) pc1 x5_1 x9_1 x10_1 x11_1 x12_1
          (fun j hj => by rw [hsh]; exact hne (j + 1) (by omega))
          (by rw [hsh]; exact hz) (by omega) (by omega) htLo htHi
          (by omega) (by omega) (by dsimp only [cr]; rw [List.length_drop, hclks]; omega)
      have hPcs : sgDpfIterPcs ++ (List.range (k' + 1)).flatMap (fun _ => sgDpfIterPcs) =
          (List.range (k' + 2)).flatMap (fun _ => sgDpfIterPcs) := by
        symm
        rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      have hObs : sgDpfIterObs (BitVec.ofNat 32 (4 * baseW)) ++
          (List.range (k' + 1)).flatMap (fun i =>
            sgDpfIterObs (BitVec.ofNat 32 (4 * (baseW + 1)) + BitVec.ofNat 32 (4 * i))) =
          (List.range (k' + 2)).flatMap (fun i =>
            sgDpfIterObs (BitVec.ofNat 32 (4 * baseW) + BitVec.ofNat 32 (4 * i))) := by
        symm
        rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        congr 1
        · simp
        · apply flatMap_congr_de
          intro j hj
          simp only [List.mem_range] at hj
          congr 1
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          omega
      have hfull : XyzzRun ((List.range (k' + 2)).flatMap fun _ => sgDpfIterPcs)
          ((List.range (k' + 2)).flatMap fun i =>
            sgDpfIterObs (BitVec.ofNat 32 (4 * baseW) + BitVec.ofNat 32 (4 * i)))
          fs clks f2 :=
        xyzzRun_cast (r1.trans r2) hPcs hObs hSplit.symm
      have hF1Rd : memReadWords f1.mem (baseW + 1) (k' + 1) =
          memReadWords fs.mem (baseW + 1) (k' + 1) :=
        memReadWords_congr fun j hj => hm1 _ (by
          intro h
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          omega)
      have hF2W0 : f2.mem (BitVec.ofNat 10 baseW) = f1.mem (BitVec.ofNat 10 baseW) :=
        hm2 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
      have hVal : (xyzzWordsVal (memReadWords f2.mem baseW (k' + 2)) : Int) +
          (2 ^ (32 * (k' + 2)) : Int) * s1_2.toInt =
          (xyzzWordsVal (memReadWords fs.mem baseW (k' + 2)) : Int) + s1.toInt +
            dpfWeight (k' + 2) m n * t0.toInt := by
        have hW : dpfWeight (k' + 2) m n =
            (if (m &&& 1#32) = 0#32 then 0 else if (n &&& 1#32) = 0#32 then 1 else -1) +
              (2 ^ 32 : Int) * dpfWeight (k' + 1) (m >>> 1) (n >>> 1) := rfl
        have hF2Split : (xyzzWordsVal (memReadWords f2.mem baseW (k' + 2)) : Int) =
            ((f1.mem (BitVec.ofNat 10 baseW)).toNat : Int) +
              (2 ^ 32 : Int) * (xyzzWordsVal (memReadWords f2.mem (baseW + 1) (k' + 1)) : Int) := by
          rw [memReadWords, xyzzWordsVal, hF2W0, Int.natCast_add, Int.natCast_mul]
          rfl
        have hFsSplit : (xyzzWordsVal (memReadWords fs.mem baseW (k' + 2)) : Int) =
            ((fs.mem (BitVec.ofNat 10 baseW)).toNat : Int) +
              (2 ^ 32 : Int) * (xyzzWordsVal (memReadWords fs.mem (baseW + 1) (k' + 1)) : Int) := by
          rw [memReadWords, xyzzWordsVal, Int.natCast_add, Int.natCast_mul]
          rfl
        rw [hF2Split, hFsSplit, hW]
        rw [hF1Rd] at hEq2
        have hpow : (2 ^ (32 * (k' + 2)) : Int) = (2 ^ 32 : Int) * (2 ^ (32 * (k' + 1)) : Int) := by
          rw [show 32 * (k' + 2) = 32 + 32 * (k' + 1) by omega, Int.pow_add]
        rw [hpow]
        generalize hP : (2 ^ (32 * (k' + 1)) : Int) = P at hEq2 ⊢
        grobner
      refine ⟨f2, s1_2, hfull, pc2, x5_2, x9_2, x1_2.trans x1_1, x2_2.trans x2_1,
        x7_2.trans x7_1, x26_2.trans x26_1, hsLo2, hsHi2, hVal,
        ⟨ff2.1.trans ff1.1, ff2.2.1.trans ff1.2.1, ff2.2.2.1.trans ff1.2.2.1,
         ff2.2.2.2.trans ff1.2.2.2⟩, fun a ha => ?_⟩
      have hne0 : a ≠ BitVec.ofNat 10 baseW := by
        intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
      exact (hm2 a (by omega)).trans (hm1 a hne0)

private theorem xyzz_de_p_fold_spec {fs : XyzzFastState} {t0 t2 : BitVec 32} {dstW : Nat}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0916#32)
    (hx10 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (hx5 : fs.getR .x5 = t0) (hx7 : fs.getR .x7 = t2)
    (hdst : dstW = 990 ∨ dstW = 998)
    (htLo : -(2 ^ 30 : Int) ≤ t0.toInt) (htHi : t0.toInt < (2 ^ 30 : Int))
    (hret : ValidRetPc t2) (hclks : clks.length = 183) :
    ∃ (fs' : XyzzFastState) (t1 : BitVec 32),
      XyzzRun sgDePFoldPcs (sgDePFoldObs (BitVec.ofNat 32 (4 * dstW))) fs clks fs' ∧
      fs'.pc = t2 ∧ fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x10 = BitVec.ofNat 32 (4 * dstW) ∧ fs'.getR .x5 = t1 ∧
      -(1 : Int) ≤ t1.toInt ∧ t1.toInt ≤ 1 ∧
      (xyzzWordsVal (memReadWords fs'.mem dstW 8) : Int) + (2 ^ 256 : Int) * t1.toInt =
        (xyzzWordsVal (memReadWords fs.mem dstW 8) : Int) +
          t0.toInt * ((2 ^ 256 : Int) - (p256 : Int)) ∧
      FifosEq fs' fs ∧ MemPresOutside dstW (dstW + 8) fs'.mem fs.mem := by
  let cPre := clks.take 4; let cLp := (clks.drop 4).take 176
  let cEp := (clks.drop 180).take 2; let cRt := clks[182]'(by omega)
  have hSplit : clks = cPre ++ cLp ++ cEp ++ [cRt] := by
    calc clks = cPre ++ clks.drop 4 := (List.take_append_drop 4 clks).symm
      _ = _ := by
        rw [xyzz_drop_cut clks 4 176, xyzz_drop_cut clks 180 2,
          xyzz_drop_split1 clks 182 (by omega),
          show clks.drop (182 + 1) = [] from List.drop_eq_nil_of_le (by omega), List.append_nil]
        simp [cLp, cEp, cRt]
  have hCert := sgDeP_certs
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, bf0, bf1, bf2, bf3⟩
  change pc0 = 0x0916#32 at hpc; change r10 = BitVec.ofNat 32 (4 * dstW) at hx10
  change r5 = t0 at hx5; change r7 = t2 at hx7; subst pc0 r10 r5 r7
  let fs0 : XyzzFastState :=
    ⟨0x0916#32, ⟨r1, r2, r3, r4, t0, r6, t2, r8, r9, BitVec.ofNat 32 (4 * dstW),
      r11, r12, r13, r14, r15⟩, r26, r27, m0, bf0, bf1, bf2, bf3⟩
  have rPre := xyzzRun_block_anyClks 0x0916 sgDePFoldPreSteps cPre fs0 rfl
    (by simp [cPre, sgDePFoldPreSteps, hclks]) rfl hCert.2.2.2.2.2.2.2.2.2.1
    ⟨trivial, trivial, trivial, trivial, trivial⟩
  let f1 := execXyzzBlock0 sgDePFoldPreSteps fs0
  have hneC9 : ∀ j < 7, ((0xc9#32 : BitVec 32) >>> (j + 1)) ≠ 0#32 := fun j hj => by
    match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide
  obtain ⟨f2, t1, rLp, pc2, _, x9_2, x1_2, x2_2, x7_2, x26_2, htLo1, htHi1, hVal, ff2, hpres⟩ :=
    sg_dpf_loop 8 (by decide) (fs := f1) (t0 := t0) (s1 := 0#32)
      (baseW := dstW) (m := 0xc9#32) (n := 0x48#32) (clks := cLp)
      (execXyzzBlock0_pc sgDePFoldPreSteps 0x0916 fs0 rfl (by decide) (by decide))
      rfl (BitVec.zero_add 0#32) rfl (BitVec.zero_add 0xc9#32) (BitVec.zero_add 0x48#32)
      hneC9 (by decide)
      (by rcases hdst with rfl | rfl <;> omega) (by rcases hdst with rfl | rfl <;> omega)
      htLo htHi (by decide) (by decide) (by simp [cLp, hclks])
  have x1_2' : f2.getR .x1 = r1 := x1_2.trans (rfl : f1.getR .x1 = r1)
  have x2_2' : f2.getR .x2 = r2 := x2_2.trans (rfl : f1.getR .x2 = r2)
  have x7_2' : f2.getR .x7 = t2 := x7_2.trans (rfl : f1.getR .x7 = t2)
  have x26_2' : f2.getR .x26 = BitVec.ofNat 32 (4 * dstW) := x26_2.trans (BitVec.zero_add _)
  have h1f0 : f1.f0 = bf0 := rfl; have h1f1 : f1.f1 = bf1 := rfl
  have h1f2 : f1.f2 = bf2 := rfl; have h1f3 : f1.f3 = bf3 := rfl
  dsimp only [FifosEq] at ff2; rw [h1f0, h1f1, h1f2, h1f3] at ff2
  rcases f2 with ⟨pc2_, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
    q26, q27, mq, qf0, qf1, qf2, qf3⟩
  change pc2_ = 0x0962#32 at pc2; change q1 = r1 at x1_2'; change q2 = r2 at x2_2'
  change q7 = t2 at x7_2'; change q9 = t1 at x9_2; change q26 = BitVec.ofNat 32 (4 * dstW) at x26_2'
  subst pc2_ q1 q2 q7 q9 q26
  let f2' : XyzzFastState :=
    ⟨0x0962#32, ⟨r1, r2, q3, q4, q5, q6, t2, q8, t1, q10, q11, q12, q13, q14, q15⟩,
      BitVec.ofNat 32 (4 * dstW), q27, mq, qf0, qf1, qf2, qf3⟩
  have rEp := xyzzRun_block_anyClks 0x0962 sgDpfEpilSteps cEp f2' rfl
    (by simp [cEp, sgDpfEpilSteps, hclks]) rfl hCert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ⟨trivial, trivial, trivial⟩
  let f3 := execXyzzBlock0 sgDpfEpilSteps f2'
  have pc3 : f3.pc = 0x0966#32 :=
    execXyzzBlock0_pc sgDpfEpilSteps 0x0962 f2' rfl (by decide) (by decide)
  have rRt := xyzzRun_jr_eq (fs := f3) (r := .x7) (tgt := t2) (clk := cRt) pc3 rfl hret
    hCert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hObsPre : blockObs0 0x0916 sgDePFoldPreSteps fs0 =
      pureObsDe (blockPcs 0x0916 sgDePFoldPreSteps) := rfl
  have hObsEp : blockObs0 0x0962 sgDpfEpilSteps f2' =
      pureObsDe (blockPcs 0x0962 sgDpfEpilSteps) := rfl
  have hfull : XyzzRun sgDePFoldPcs (sgDePFoldObs (BitVec.ofNat 32 (4 * dstW))) fs0 clks
      { f3 with pc := t2 } :=
    xyzzRun_cast (((rPre.trans rLp).trans rEp).trans rRt)
      (by simp only [sgDePFoldPcs, List.append_assoc])
      (by rw [hObsPre, hObsEp]; simp only [sgDePFoldObs, nsObs, List.append_assoc]) hSplit.symm
  rw [dpfWeight_p256, BitVec.toInt_zero, Int.add_zero,
    Int.mul_comm ((2 ^ 256 : Int) - (p256 : Int)) t0.toInt] at hVal
  exact ⟨{ f3 with pc := t2 }, t1, hfull, rfl, (rfl : f3.getR .x1 = r1), (rfl : f3.getR .x2 = r2),
    BitVec.zero_add _, BitVec.zero_add t1, htLo1, htHi1, hVal, ff2, hpres⟩

/-- **Exact `sg_update_de_p` (`0x0908..0x0914`, `560` steps) Contract:**
Computes `out ∈ [0, 2^256)` at `dstW ∈ {990, 998}` with
`out ≡ u * d + v * e (mod p256)` and exact zero final carry, preserving `ra`, `sp`, all FIFOs,
and all memory outside `[dstW, dstW + 8)`. -/
theorem xyzz_sg_update_de_p_spec {fs : XyzzFastState} {u v ra : BitVec 32} {dstW : Nat}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0908#32) (hsp : fs.getR .x2 = 0x0eec#32) (hra : fs.getR .x1 = ra)
    (hx10 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (hx8 : fs.getR .x8 = u) (hx9 : fs.getR .x9 = v)
    (hdst : dstW = 990 ∨ dstW = 998)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hret : ValidRetPc ra) (hclks : clks.length = 560) :
    ∃ fs' : XyzzFastState,
      XyzzRun sgUpdateDePPcs (sgUpdateDePObs (BitVec.ofNat 32 (4 * dstW)) 0x0eec#32) fs clks fs' ∧
      fs'.pc = ra ∧ fs'.getR .x1 = ra ∧ fs'.getR .x2 = 0x0eec#32 ∧
      (xyzzWordsVal (memReadWords fs'.mem dstW 8) : Int) % (p256 : Int) =
        (u.toInt * (xyzzWordsVal (memReadWords fs.mem 982 8) : Int) +
         v.toInt * (xyzzWordsVal (memReadWords fs.mem 990 8) : Int)) % (p256 : Int) ∧
      FifosEq fs' fs ∧ MemPresOutside dstW (dstW + 8) fs'.mem fs.mem := by
  let cJ1 := clks[0]'(by omega); let cMac := (clks.drop 1).take 190
  let cJ2 := clks[191]'(by omega); let cF1 := (clks.drop 192).take 183
  let cJ3 := clks[375]'(by omega); let cF2 := (clks.drop 376).take 183; let cRt :=
    clks[559]'(by omega)
  have hSplit : clks = [cJ1] ++ cMac ++ [cJ2] ++ cF1 ++ [cJ3] ++ cF2 ++ [cRt] := by
    calc clks = [cJ1] ++ clks.drop 1 := by simpa [cJ1] using xyzz_drop_split1 clks 0 (by omega)
      _ = _ := by
        rw [xyzz_drop_cut clks 1 190, xyzz_drop_split1 clks 191 (by omega),
          xyzz_drop_cut clks 192 183, xyzz_drop_split1 clks 375 (by omega),
          xyzz_drop_cut clks 376 183, xyzz_drop_split1 clks 559 (by omega),
          show clks.drop (559 + 1) = [] from List.drop_eq_nil_of_le (by omega), List.append_nil]
        simp [cMac, cJ2, cF1, cJ3, cF2, cRt]
  have hC := sgDeP_certs
  obtain ⟨f1, rJ1, pc1, x7_1, x1_1, x2_1, _, x8_1, x9_1, x10_1, ff1, m1⟩ :=
    jal_x7_step (tgt := 0x08ec#32) (ret := 0x090c#32) (clk := cJ1) hpc hC.2.2.2.2.2.1
      (by decide) (by decide)
  obtain ⟨f2, t0, rMac, pc2, x1_2, x2_2, x10_2, x5_2, ht0Lo, ht0Hi, hMac, ff2, hpr2⟩ :=
    xyzz_de_mac_spec (fs := f1) (clks := cMac) pc1 (x2_1.trans hsp) (x10_1.trans hx10)
      (x8_1.trans hx8) (x9_1.trans hx9) x7_1 hdst huv
      (validRetPc_of_check sgDeRetPcs_ok (by simp)) (by simp [cMac, hclks])
  obtain ⟨f3, rJ2, pc3, x7_3, x1_3, x2_3, x5_3, _, _, x10_3, ff3, m3⟩ :=
    jal_x7_step (fs := f2) (tgt := 0x0916#32) (ret := 0x0910#32) (clk := cJ2) pc2
      hC.2.2.2.2.2.2.1 (by decide) (by decide)
  obtain ⟨f4, t1, rF1, pc4, x1_4, x2_4, x10_4, x5_4, ht1Lo, ht1Hi, hF1, ff4, hpr4⟩ :=
    xyzz_de_p_fold_spec (fs := f3) (clks := cF1) pc3 (x10_3.trans x10_2) (x5_3.trans x5_2) x7_3
      hdst ht0Lo ht0Hi (validRetPc_of_check sgDeRetPcs_ok (by simp)) (by simp [cF1, hclks])
  obtain ⟨f5, rJ3, pc5, x7_5, x1_5, x2_5, x5_5, _, _, x10_5, ff5, m5⟩ :=
    jal_x7_step (fs := f4) (tgt := 0x0916#32) (ret := 0x0914#32) (clk := cJ3) pc4
      hC.2.2.2.2.2.2.2.1 (by decide) (by decide)
  obtain ⟨f6, t2, rF2, pc6, x1_6, x2_6, _, _, _, _, hF2, ff6, hpr6⟩ :=
    xyzz_de_p_fold_spec (fs := f5) (clks := cF2) pc5 (x10_5.trans x10_4) (x5_5.trans x5_4) x7_5
      hdst (by omega) (by omega) (validRetPc_of_check sgDeRetPcs_ok (by simp)) (by simp [cF2,
                                                                                   hclks])
  have hx1_6 : f6.getR .x1 = ra :=
    x1_6.trans (x1_5.trans (x1_4.trans (x1_3.trans (x1_2.trans (x1_1.trans hra)))))
  have hx2_6 : f6.getR .x2 = 0x0eec#32 :=
    x2_6.trans (x2_5.trans (x2_4.trans (x2_3.trans x2_2)))
  have rRt := xyzzRun_jr_eq (r := .x1) (tgt := ra) (clk := cRt) pc6 hx1_6 hret
    hC.2.2.2.2.2.2.2.2.1
  have hfull : XyzzRun sgUpdateDePPcs (sgUpdateDePObs (BitVec.ofNat 32 (4 * dstW)) 0x0eec#32)
      fs clks { f6 with pc := ra } :=
    xyzzRun_cast ((((((rJ1.trans rMac).trans rJ2).trans rF1).trans rJ3).trans rF2).trans rRt)
      (by simp only [sgUpdateDePPcs, List.append_assoc])
      (by simp only [sgUpdateDePObs, nsObs, List.append_assoc, List.cons_append, List.nil_append])
      hSplit.symm
  rw [m1] at hMac hpr2; rw [m3] at hF1 hpr4; rw [m5] at hF2 hpr6
  have hDbl := sgDe_double_fold_exact p256 (by decide) (by decide)
    (by have := xyzzWordsVal_lt (memReadWords f2.mem dstW 8); rwa [memReadWords_length] at this)
    (by have := xyzzWordsVal_lt (memReadWords f4.mem dstW 8); rwa [memReadWords_length] at this)
    (by have := xyzzWordsVal_lt (memReadWords f6.mem dstW 8); rwa [memReadWords_length] at this)
    ht0Lo ht0Hi hF1 hF2
  exact ⟨{ f6 with pc := ra }, hfull, rfl, hx1_6, hx2_6,
    by change (xyzzWordsVal (memReadWords f6.mem dstW 8) : Int) % (p256 : Int) = _
       rw [hDbl.2, hMac],
    fifosEq_trans ff6 (fifosEq_trans ff5 (fifosEq_trans ff4
      (fifosEq_trans ff3 (fifosEq_trans ff2 ff1)))),
    hpr6.trans (hpr4.trans hpr2)⟩

/-! ## 5. `.Ldnf_lo` Loop, `.Lde_n_fold` & `sg_update_de_n` (`528` steps) -/

private theorem sg_dnf_iter {fs : XyzzFastState} {t0 s1 : BitVec 32} {dstW i : Nat}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0984#32)
    (hx5 : fs.getR .x5 = t0) (hx9 : fs.getR .x9 = s1) (hx8 : fs.getR .x8 = BitVec.ofNat 32 (4 - i))
    (hx10 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i))
    (hx11 : fs.getR .x11 = 0x0aac#32 + BitVec.ofNat 32 (4 * i))
    (hkn : fs.mem (BitVec.ofNat 10 (683 + i)) = roConstKNLo4Words.getD i 0#32)
    (hi : i < 4) (hdst : dstW = 990 ∨ dstW = 998)
    (htLo : -(2 ^ 30 : Int) ≤ t0.toInt) (htHi : t0.toInt < (2 ^ 30 : Int))
    (hsLo : -(2 ^ 30 : Int) ≤ s1.toInt) (hsHi : s1.toInt < (2 ^ 30 : Int))
    (hclks : clks.length = 17) :
    ∃ (fs' : XyzzFastState) (s1' : BitVec 32),
      XyzzRun sgDnfIterPcs (sgDnfIterObs (BitVec.ofNat 32 (4 * dstW)) i) fs clks fs' ∧
      fs'.pc = (if i + 1 = 4 then 0x09b2#32 else 0x0984#32) ∧
      fs'.getR .x5 = t0 ∧ fs'.getR .x9 = s1' ∧
      fs'.getR .x8 = BitVec.ofNat 32 (4 - (i + 1)) ∧
      fs'.getR .x10 = BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs'.getR .x11 = 0x0aac#32 + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x7 = fs.getR .x7 ∧ fs'.getR .x26 = fs.getR .x26 ∧
      -(2 ^ 30 : Int) ≤ s1'.toInt ∧ s1'.toInt < (2 ^ 30 : Int) ∧
      ((fs'.mem (BitVec.ofNat 10 (dstW + i))).toNat : Int) + (2 ^ 32 : Int) * s1'.toInt =
        ((fs.mem (BitVec.ofNat 10 (dstW + i))).toNat : Int) +
          t0.toInt * ((roConstKNLo4Words.getD i 0#32).toNat : Int) + s1.toInt ∧
      FifosEq fs' fs ∧
      (∀ a : BitVec 10, a ≠ BitVec.ofNat 10 (dstW + i) → fs'.mem a = fs.mem a) := by
  let cA := clks.take 8; let cB := (clks.drop 8).take 8; let cBr := clks[16]'(by omega)
  have hSplit : clks = cA ++ cB ++ [cBr] := by
    calc clks = cA ++ clks.drop 8 := (List.take_append_drop 8 clks).symm
      _ = _ := by
        rw [xyzz_drop_cut clks 8 8, xyzz_drop_split1 clks 16 (by omega),
          show clks.drop (16 + 1) = [] from List.drop_eq_nil_of_le (by omega), List.append_nil]
        simp [cB, cBr]
  have hC := sgDeN_certs
  have hknNat : (0x0aac#32 + BitVec.ofNat 32 (4 * i) : BitVec 32).toNat = 4 * (683 + i) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hdNat : (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) : BitVec 32).toNat =
      4 * (dstW + i) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rcases hdst with rfl | rfl <;> omega
  have hExK := bv32_aligned_extract
    (show (0x0aac#32 + BitVec.ofNat 32 (4 * i) : BitVec 32).toNat % 4 = 0 by rw [hknNat]; omega)
    (off := 0) (by decide) (by rw [hknNat]; omega)
  have hExD := bv32_aligned_extract
    (show (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) : BitVec 32).toNat % 4 = 0 by
      rw [hdNat]; omega)
    (off := 0) (by decide) (by rw [hdNat]; rcases hdst with rfl | rfl <;> omega)
  have hloD : 0x0edc ≤ (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) + 0#32).toNat := by
    rw [BitVec.add_zero, hdNat]; rcases hdst with rfl | rfl <;> omega
  have eK : (0x0aac#32 + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10 =
      BitVec.ofNat 10 (683 + i) := by
    rw [hExK.2.2, hknNat, show 4 * (683 + i) / 4 + 0 / 4 = 683 + i by omega]
  have eD : (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10 =
      BitVec.ofNat 10 (dstW + i) := by
    rw [hExD.2.2, hdNat, show 4 * (dstW + i) / 4 + 0 / 4 = dstW + i by omega]
  have hdec8 : BitVec.ofNat 32 (4 - i) + 0xffffffff#32 = BitVec.ofNat 32 (4 - (i + 1)) := by
    rw [show 4 - i = (4 - (i + 1)) + 1 by omega, bv32_sub1_ofNat]
  have hdNxt : BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) + 4#32 =
      BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hdNat, show (4#32 : BitVec 32).toNat = 4 from rfl, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]; rcases hdst with rfl | rfl <;> omega
  have hknNxt : 0x0aac#32 + BitVec.ofNat 32 (4 * i) + 4#32 =
      0x0aac#32 + BitVec.ofNat 32 (4 * (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hknNat, show (4#32 : BitVec 32).toNat = 4 from rfl, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, bf0, bf1, bf2, bf3⟩
  change pc0 = 0x0984#32 at hpc; change r5 = t0 at hx5; change r9 = s1 at hx9
  change r8 = BitVec.ofNat 32 (4 - i) at hx8
  change r10 = BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) at hx10
  change r11 = 0x0aac#32 + BitVec.ofNat 32 (4 * i) at hx11
  subst pc0 r5 r9 r8 r10 r11
  let fs0 : XyzzFastState :=
    ⟨0x0984#32, ⟨r1, r2, r3, r4, t0, r6, r7, BitVec.ofNat 32 (4 - i), s1,
      BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i),
      0x0aac#32 + BitVec.ofNat 32 (4 * i), r12, r13, r14, r15⟩, r26, r27, m0, bf0, bf1, bf2, bf3⟩
  have rA := xyzzRun_block_anyClks 0x0984 sgDnfASteps cA fs0 rfl
    (by simp [cA, sgDnfASteps, hclks]) rfl hC.2.2.2.2.2.1
    ⟨⟨hExK.1, hExK.2.1⟩, trivial, trivial, trivial, ⟨hExD.1, hExD.2.1⟩, trivial, trivial, trivial,
      trivial⟩
  let k := roConstKNLo4Words.getD i 0#32; let x := m0 (BitVec.ofNat 10 (dstW + i))
  let pLo := t0 * k; let pHi := BitVec.extractLsb' 32 32 (t0.signExtend 64 * k.zeroExtend 64)
  let x1 := x + pLo; let k1 : BitVec 32 := if BitVec.ult x1 pLo then 1#32 else 0#32; let x2 :=
    x1 + s1
  let fsA : XyzzFastState :=
    ⟨0x099c#32, ⟨r1, r2, pHi, s1.sshiftRight 31, t0, r6, r7, BitVec.ofNat 32 (4 - i), s1,
      BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i),
      0x0aac#32 + BitVec.ofNat 32 (4 * i), r12, x2, k1, pLo⟩, r26, r27, m0, bf0, bf1, bf2, bf3⟩
  have hAeq : execXyzzBlock0 sgDnfASteps fs0 = fsA :=
    xyzzFastState_eq (execXyzzBlock0_pc sgDnfASteps 0x0984 fs0 rfl (by decide) (by decide))
      (by have hraw : (execXyzzBlock0 sgDnfASteps fs0).regs =
            BioRegs.mk r1 r2
              (Kraken.RISCV.rvMulhsu t0 (m0 ((0x0aac#32 + BitVec.ofNat 32 (4 * i) +
                0#32).extractLsb' 2 10)))
              (s1.sshiftRight 31) t0 r6 r7 (BitVec.ofNat 32 (4 - i)) s1
              (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i))
              (0x0aac#32 + BitVec.ofNat 32 (4 * i)) r12
              (m0 ((BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10) +
                t0 * m0 ((0x0aac#32 + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10) + s1)
              (if (m0 ((BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) +
                0#32).extractLsb' 2 10) +
                t0 * m0 ((0x0aac#32 + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10)) <
                (t0 * m0 ((0x0aac#32 + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10))
                then 1#32 else 0#32)
              (t0 * m0 ((0x0aac#32 + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10)) := rfl
          have hkn' : m0 (BitVec.ofNat 10 (683 + i)) = k := hkn
          rw [hraw, eK, eD, hkn']; simp only [fsA, k1, x2, x1, x, pLo, pHi, BitVec.ult_iff_lt]
          rfl)
      rfl rfl rfl rfl rfl rfl rfl
  rw [hAeq] at rA
  have rB := xyzzRun_block_anyClks 0x099c sgDnfBSteps cB fsA rfl
    (by simp [cB, sgDnfBSteps, hclks]) rfl hC.2.2.2.2.2.2.1
    ⟨⟨hloD, hExD.1, hExD.2.1⟩, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial⟩
  let fB := execXyzzBlock0 sgDnfBSteps fsA
  have pcB : fB.pc = 0x09b0#32 :=
    execXyzzBlock0_pc sgDnfBSteps 0x099c fsA rfl (by decide) (by decide)
  let k2 : BitVec 32 := if BitVec.ult x2 s1 then 1#32 else 0#32
  let s1' := s1.sshiftRight 31 + pHi + k1 + k2
  have rBr := xyzzRun_step1 0x09b0 2 (.bne .x8 .x0 0xffffffd4#32) cBr fB pcB
    hC.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  have hEndEq : execXyzzOp cBr (.bne .x8 .x0 0xffffffd4#32) 2 fB =
      { fB with pc := if i + 1 = 4 then 0x09b2#32 else 0x0984#32 } := by
    rw [exec_bne_eq_de, exec_bne_pc_de, pcB,
      show fB.getR .x8 = BitVec.ofNat 32 (4 - i) + 0xffffffff#32 from rfl,
      show fB.getR .x0 = 0#32 from rfl, hdec8]
    by_cases h4 : i + 1 = 4
    · rw [show 4 - (i + 1) = 0 by omega]; simp [h4]
    · rw [bne_iff_ne.mpr (bv32_ofNat_ne_zero (by omega) (by omega))]; simp [h4]
  rw [hEndEq] at rBr
  let fEnd : XyzzFastState := { fB with pc := if i + 1 = 4 then 0x09b2#32 else 0x0984#32 }
  have hmB : fB.mem = fun a => if a == BitVec.ofNat 10 (dstW + i) then x2 else m0 a := by
    have hraw : fB.mem = fun a =>
        if a == (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10
        then x2 else m0 a := rfl
    rw [hraw, eD]
  have hObsA : blockObs0 0x0984 sgDnfASteps fs0 =
      (sgDnfIterObs (BitVec.ofNat 32 (4 * dstW)) i).take 8 := by
    have hraw : blockObs0 0x0984 sgDnfASteps fs0 =
        [ { pc := 0x0984#32, memClass :=
              classifyXyzzMemAccess (some (false, 0x0aac#32 + BitVec.ofNat 32 (4 * i) + 0#32, 4)),
            status := some .stepped }
        , nsObs 0x0986#32, nsObs 0x098a#32, nsObs 0x098e#32
        , { pc := 0x0992#32, memClass :=
              classifyXyzzMemAccess (some (false, BitVec.ofNat 32 (4 * dstW) +
                BitVec.ofNat 32 (4 * i) + 0#32, 4)),
            status := some .stepped }
        , nsObs 0x0994#32, nsObs 0x0996#32, nsObs 0x099a#32 ] := rfl
    rw [hraw, BitVec.add_zero, BitVec.add_zero]; rfl
  have hObsB : blockObs0 0x099c sgDnfBSteps fsA =
      ((sgDnfIterObs (BitVec.ofNat 32 (4 * dstW)) i).drop 8).take 8 := by
    have hraw : blockObs0 0x099c sgDnfBSteps fsA =
        [ { pc := 0x099c#32, memClass :=
              .exact true (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) + 0#32) 4,
            status := some .stepped }
        , nsObs 0x099e#32, nsObs 0x09a2#32, nsObs 0x09a6#32, nsObs 0x09a8#32
        , nsObs 0x09aa#32, nsObs 0x09ac#32, nsObs 0x09ae#32 ] := rfl
    rw [hraw, BitVec.add_zero]; rfl
  have hObsBr : fastOpObs 0x09b0#32 (.bne .x8 .x0 0xffffffd4#32) fB = nsObs 0x09b0#32 := rfl
  rw [hObsA] at rA; rw [hObsB] at rB; rw [hObsBr] at rBr
  have hfull : XyzzRun sgDnfIterPcs (sgDnfIterObs (BitVec.ofNat 32 (4 * dstW)) i) fs0 clks fEnd :=
    xyzzRun_cast ((rA.trans rB).trans rBr)
      (by simp only [sgDnfIterPcs, List.append_assoc])
      (by simp only [sgDnfIterObs, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
            List.drop_zero, List.cons_append, List.nil_append])
      hSplit.symm
  have hst := sgDnf_step_exact x k s1 t0 htLo htHi hsLo hsHi
  have hEx8 : fB.getR .x8 = BitVec.ofNat 32 (4 - i) + 0xffffffff#32 := rfl
  have hEx10 : fB.getR .x10 = BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) + 4#32 := rfl
  have hEx11 : fB.getR .x11 = 0x0aac#32 + BitVec.ofNat 32 (4 * i) + 4#32 := rfl
  have hEx9 : fB.getR .x9 = s1' := by
    have hraw : fB.getR .x9 = s1.sshiftRight 31 + pHi + k1 + (if x2 < s1 then 1#32 else 0#32) := rfl
    rw [hraw]; simp only [s1', k2, BitVec.ult_iff_lt]
  have hEx5 : fB.getR .x5 = t0 := rfl; have hEx1 : fB.getR .x1 = r1 := rfl
  have hEx2 : fB.getR .x2 = r2 := rfl; have hEx7 : fB.getR .x7 = r7 := rfl
  have hEx26 : fB.getR .x26 = r26 := rfl
  have hExf0 : fB.f0 = bf0 := rfl; have hExf1 : fB.f1 = bf1 := rfl
  have hExf2 : fB.f2 = bf2 := rfl; have hExf3 : fB.f3 = bf3 := rfl
  refine ⟨fEnd, s1', hfull, rfl, hEx5, hEx9,
    hEx8.trans hdec8, hEx10.trans hdNxt, hEx11.trans hknNxt, hEx1, hEx2, hEx7, hEx26,
    hst.2.1, hst.2.2, ?_, ⟨hExf0, hExf1, hExf2, hExf3⟩,
    fun a hne => by change fB.mem a = m0 a; rw [hmB]; simp [beq_false_of_ne hne]⟩
  change ((fB.mem (BitVec.ofNat 10 (dstW + i))).toNat : Int) + (2 ^ 32 : Int) * s1'.toInt = _
  rw [hmB]; simp only [beq_self_eq_true, ↓reduceIte]; exact hst.1

private theorem sg_dnf_loop {dstW : Nat} (hdst : dstW = 990 ∨ dstW = 998) :
    ∀ (k : Nat), k ≤ 4 →
    ∀ {fs : XyzzFastState} {t0 : BitVec 32} {clks : List (BitVec 30)},
      fs.pc = 0x0984#32 →
      fs.getR .x5 = t0 → fs.getR .x9 = 0#32 → fs.getR .x8 = 4#32 →
      fs.getR .x10 = BitVec.ofNat 32 (4 * dstW) → fs.getR .x11 = 0x0aac#32 →
      (∀ j < 4, fs.mem (BitVec.ofNat 10 (683 + j)) = roConstKNLo4Words.getD j 0#32) →
      -(2 ^ 30 : Int) ≤ t0.toInt → t0.toInt < (2 ^ 30 : Int) →
      clks.length = 17 * k →
      ∃ (fs' : XyzzFastState) (s1' : BitVec 32),
        XyzzRun ((List.range k).flatMap fun _ => sgDnfIterPcs)
          ((List.range k).flatMap (sgDnfIterObs (BitVec.ofNat 32 (4 * dstW)))) fs clks fs' ∧
        fs'.pc = (if k = 4 then 0x09b2#32 else 0x0984#32) ∧
        fs'.getR .x5 = t0 ∧ fs'.getR .x9 = s1' ∧ fs'.getR .x8 = BitVec.ofNat 32 (4 - k) ∧
        fs'.getR .x10 = BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * k) ∧
        fs'.getR .x11 = 0x0aac#32 + BitVec.ofNat 32 (4 * k) ∧
        fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
        fs'.getR .x7 = fs.getR .x7 ∧ fs'.getR .x26 = fs.getR .x26 ∧
        -(2 ^ 30 : Int) ≤ s1'.toInt ∧ s1'.toInt < (2 ^ 30 : Int) ∧
        (xyzzWordsVal (memReadWords fs'.mem dstW k) : Int) + (2 ^ (32 * k) : Int) * s1'.toInt =
          (xyzzWordsVal (memReadWords fs.mem dstW k) : Int) +
            t0.toInt * (xyzzWordsVal (memReadWords fs.mem 683 k) : Int) ∧
        FifosEq fs' fs ∧ MemPresOutside dstW (dstW + k) fs'.mem fs.mem := by
  intro k hk
  induction k with
  | zero =>
    intro fs t0 clks hpc hx5 hx9 hx8 hx10 hx11 hkn htLo htHi hclks
    cases clks with
    | cons _ _ => simp at hclks
    | nil =>
      refine ⟨fs, 0#32, XyzzRun.refl fs, by simpa using hpc, hx5, hx9, hx8,
        by simpa using hx10, by simpa using hx11, rfl, rfl, rfl, rfl, by decide, by decide,
        by simp [memReadWords, xyzzWordsVal],
        ⟨rfl, rfl, rfl, rfl⟩, MemPresOutside.refl _ _ _⟩
  | succ k ih =>
    intro fs t0 clks hpc hx5 hx9 hx8 hx10 hx11 hkn htLo htHi hclks
    let c0 := clks.take (17 * k)
    let c1 := clks.drop (17 * k)
    have hSplit : clks = c0 ++ c1 := (List.take_append_drop (17 * k) clks).symm
    obtain ⟨f1, s1_1, r0, pc1, x5_1, x9_1, x8_1, x10_1, x11_1, x1_1, x2_1, x7_1, x26_1,
      hsLo1, hsHi1, hInv1, ff1, hpres1⟩ :=
      ih (by omega) (clks := c0) hpc hx5 hx9 hx8 hx10 hx11 hkn htLo htHi
        (by dsimp only [c0]; rw [List.length_take, hclks]; omega)
    have hk4 : k ≠ 4 := by omega
    simp only [hk4, ↓reduceIte] at pc1
    have hkn1 : f1.mem (BitVec.ofNat 10 (683 + k)) = roConstKNLo4Words.getD k 0#32 := by
      rw [hpres1 _ (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rcases hdst with rfl | rfl <;> omega)]
      exact hkn k (by omega)
    obtain ⟨f2, s1_2, r1, pc2, x5_2, x9_2, x8_2, x10_2, x11_2, x1_2, x2_2, x7_2, x26_2,
      hsLo2, hsHi2, hEq1, ff2, hm2⟩ :=
      sg_dnf_iter (fs := f1) (dstW := dstW) (i := k) (clks := c1) pc1 x5_1 x9_1 x8_1 x10_1 x11_1
        hkn1 (by omega) hdst htLo htHi hsLo1 hsHi1
        (by dsimp only [c1]; rw [List.length_drop, hclks]; omega)
    have hfull : XyzzRun ((List.range (k + 1)).flatMap fun _ => sgDnfIterPcs)
        ((List.range (k + 1)).flatMap (sgDnfIterObs (BitVec.ofNat 32 (4 * dstW)))) fs clks f2 :=
      xyzzRun_cast (r0.trans r1)
        (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil])
        (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil])
        hSplit.symm
    have hInv2 : (xyzzWordsVal (memReadWords f2.mem dstW (k + 1)) : Int) +
        (2 ^ (32 * (k + 1)) : Int) * s1_2.toInt =
        (xyzzWordsVal (memReadWords fs.mem dstW (k + 1)) : Int) +
          t0.toInt * (xyzzWordsVal (memReadWords fs.mem 683 (k + 1)) : Int) := by
      have hPreEq : memReadWords f2.mem dstW k = memReadWords f1.mem dstW k :=
        memReadWords_congr fun j hj => hm2 _ (by
          intro h
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          rcases hdst with rfl | rfl <;> omega)
      have hW1Eq : f1.mem (BitVec.ofNat 10 (dstW + k)) = fs.mem (BitVec.ofNat 10 (dstW + k)) :=
        hpres1 _ (by rw [BitVec.toNat_ofNat]; rcases hdst with rfl | rfl <;> omega)
      rw [memReadWords_succ_val, hPreEq, memReadWords_succ_val fs.mem dstW k,
        memReadWords_succ_val fs.mem 683 k]
      rw [hW1Eq, ← hkn k (by omega)] at hEq1
      have hpow : (2 ^ (32 * (k + 1)) : Int) = (2 ^ (32 * k) : Int) * (2 ^ 32 : Int) := by
        rw [show 32 * (k + 1) = 32 * k + 32 by omega, Int.pow_add]
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_add, Int.natCast_mul,
        Int.natCast_pow, Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
        show ((2 : Nat) : Int) = 2 from rfl, hpow]
      generalize hP : (2 ^ (32 * k) : Int) = P at hInv1 ⊢
      grobner
    refine ⟨f2, s1_2, hfull, pc2, x5_2, x9_2, x8_2, x10_2, x11_2, x1_2.trans x1_1,
      x2_2.trans x2_1, x7_2.trans x7_1, x26_2.trans x26_1, hsLo2, hsHi2, hInv2,
      ⟨ff2.1.trans ff1.1, ff2.2.1.trans ff1.2.1, ff2.2.2.1.trans ff1.2.2.1,
       ff2.2.2.2.trans ff1.2.2.2⟩, fun a ha => ?_⟩
    have hne : a ≠ BitVec.ofNat 10 (dstW + k) := by
      intro h; subst h; rw [BitVec.toNat_ofNat] at ha; rcases hdst with rfl | rfl <;> omega
    exact (hm2 a hne).trans (hpres1 a (by omega))

private theorem xyzz_de_n_fold_spec {fs : XyzzFastState} {t0 t2 : BitVec 32} {dstW : Nat}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0976#32)
    (hx10 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (hx5 : fs.getR .x5 = t0) (hx7 : fs.getR .x7 = t2)
    (hkn : fsReadWords fs 683 4 = roConstKNLo4Words)
    (hdst : dstW = 990 ∨ dstW = 998)
    (htLo : -(2 ^ 30 : Int) ≤ t0.toInt) (htHi : t0.toInt < (2 ^ 30 : Int))
    (hret : ValidRetPc t2) (hclks : clks.length = 167) :
    ∃ (fs' : XyzzFastState) (t1 : BitVec 32),
      XyzzRun sgDeNFoldPcs (sgDeNFoldObs (BitVec.ofNat 32 (4 * dstW))) fs clks fs' ∧
      fs'.pc = t2 ∧ fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x10 = BitVec.ofNat 32 (4 * dstW) ∧ fs'.getR .x5 = t1 ∧
      -(1 : Int) ≤ t1.toInt ∧ t1.toInt ≤ 1 ∧
      (xyzzWordsVal (memReadWords fs'.mem dstW 8) : Int) + (2 ^ 256 : Int) * t1.toInt =
        (xyzzWordsVal (memReadWords fs.mem dstW 8) : Int) +
          t0.toInt * ((2 ^ 256 : Int) - (n256 : Int)) ∧
      FifosEq fs' fs ∧ MemPresOutside dstW (dstW + 8) fs'.mem fs.mem := by
  let cPre := clks.take 5; let cLo := (clks.drop 5).take 68
  let cTl := (clks.drop 73).take 2; let cJ := clks[75]'(by omega)
  let cHi := (clks.drop 76).take 88; let cEp := (clks.drop 164).take 2; let cRt :=
    clks[166]'(by omega)
  have hSplit : clks = cPre ++ cLo ++ cTl ++ [cJ] ++ cHi ++ cEp ++ [cRt] := by
    calc clks = cPre ++ clks.drop 5 := (List.take_append_drop 5 clks).symm
      _ = _ := by
        rw [xyzz_drop_cut clks 5 68, xyzz_drop_cut clks 73 2, xyzz_drop_split1 clks 75 (by omega),
          xyzz_drop_cut clks 76 88, xyzz_drop_cut clks 164 2, xyzz_drop_split1 clks 166 (by omega),
          show clks.drop (166 + 1) = [] from List.drop_eq_nil_of_le (by omega), List.append_nil]
        simp [cLo, cTl, cJ, cHi, cEp, cRt]
  have hCN := sgDeN_certs; have hCP := sgDeP_certs
  have hknAt : ∀ j < 4, fs.mem (BitVec.ofNat 10 (683 + j)) = roConstKNLo4Words.getD j 0#32 := by
    intro j hj
    have hmem : memReadWords fs.mem 683 4 = roConstKNLo4Words := by
      rw [memReadWords_eq_fsReadWords]; exact hkn
    have hget := congrArg (fun l => l.getD j 0#32) hmem
    rw [← hget]
    match j, hj with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | _ + 4, hj => omega
  have hd4Eq : BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * 4) =
      BitVec.ofNat 32 (4 * (dstW + 4)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rcases hdst with rfl | rfl <;> omega
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, bf0, bf1, bf2, bf3⟩
  change pc0 = 0x0976#32 at hpc; change r10 = BitVec.ofNat 32 (4 * dstW) at hx10
  change r5 = t0 at hx5; change r7 = t2 at hx7; subst pc0 r10 r5 r7
  let fs0 : XyzzFastState :=
    ⟨0x0976#32, ⟨r1, r2, r3, r4, t0, r6, t2, r8, r9, BitVec.ofNat 32 (4 * dstW),
      r11, r12, r13, r14, r15⟩, r26, r27, m0, bf0, bf1, bf2, bf3⟩
  have rPre := xyzzRun_block_anyClks 0x0976 sgDeNFoldPreSteps cPre fs0 rfl
    (by simp [cPre, sgDeNFoldPreSteps, hclks]) rfl hCN.2.2.2.2.1
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  obtain ⟨f1, hf1⟩ : ∃ s, execXyzzBlock0 sgDeNFoldPreSteps fs0 = s := ⟨_, rfl⟩
  rw [hf1] at rPre
  have h1pc : f1.pc = 0x0984#32 := by
    rw [← hf1]; exact execXyzzBlock0_pc sgDeNFoldPreSteps 0x0976 fs0 rfl (by decide) (by decide)
  have h1x5 : f1.getR .x5 = t0 := by rw [← hf1]; rfl
  have h1x9 : f1.getR .x9 = 0#32 := by rw [← hf1]; exact BitVec.zero_add 0#32
  have h1x8 : f1.getR .x8 = 4#32 := by rw [← hf1]; exact BitVec.zero_add 4#32
  have h1x10 : f1.getR .x10 = BitVec.ofNat 32 (4 * dstW) := by rw [← hf1]; rfl
  have h1x11 : f1.getR .x11 = 0x0aac#32 := by
    rw [← hf1]; change (1#32 <<< 12) + 0xfffffaac#32 = 0x0aac#32; decide
  have h1x1 : f1.getR .x1 = r1 := by rw [← hf1]; rfl
  have h1x2 : f1.getR .x2 = r2 := by rw [← hf1]; rfl
  have h1x7 : f1.getR .x7 = t2 := by rw [← hf1]; rfl
  have h1x26 : f1.getR .x26 = BitVec.ofNat 32 (4 * dstW) := by rw [← hf1]; exact BitVec.zero_add _
  have h1m : f1.mem = m0 := by rw [← hf1]; rfl
  have h1f0 : f1.f0 = bf0 := by rw [← hf1]; rfl
  have h1f1 : f1.f1 = bf1 := by rw [← hf1]; rfl
  have h1f2 : f1.f2 = bf2 := by rw [← hf1]; rfl
  have h1f3 : f1.f3 = bf3 := by rw [← hf1]; rfl
  clear hf1
  obtain ⟨f2, s1_lo, rLo, pc2, x5_2, x9_2, _, x10_2, _, x1_2, x2_2, x7_2, x26_2,
    hsLo1, hsHi1, hValLo, ff2, hprLo⟩ :=
    sg_dnf_loop hdst 4 (by decide) (fs := f1) (t0 := t0) (clks := cLo)
      h1pc h1x5 h1x9 h1x8 h1x10 h1x11 (by intro j hj; rw [h1m]; exact hknAt j hj)
      htLo htHi (by simp [cLo, hclks])
  simp only [↓reduceIte] at pc2
  rw [h1m] at hValLo hprLo
  have x1_2' : f2.getR .x1 = r1 := x1_2.trans h1x1
  have x2_2' : f2.getR .x2 = r2 := x2_2.trans h1x2
  have x7_2' : f2.getR .x7 = t2 := x7_2.trans h1x7
  have x26_2' : f2.getR .x26 = BitVec.ofNat 32 (4 * dstW) := x26_2.trans h1x26
  dsimp only [FifosEq] at ff2; rw [h1f0, h1f1, h1f2, h1f3] at ff2
  rw [hd4Eq] at x10_2
  rcases f2 with ⟨pc2_, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
    q26, q27, mq2, qf0, qf1, qf2, qf3⟩
  change pc2_ = 0x09b2#32 at pc2; change q1 = r1 at x1_2'; change q2 = r2 at x2_2'
  change q5 = t0 at x5_2; change q7 = t2 at x7_2'; change q9 = s1_lo at x9_2
  change q10 = BitVec.ofNat 32 (4 * (dstW + 4)) at x10_2
  change q26 = BitVec.ofNat 32 (4 * dstW) at x26_2'
  subst pc2_ q1 q2 q5 q7 q9 q10 q26
  let f2' : XyzzFastState :=
    ⟨0x09b2#32, ⟨r1, r2, q3, q4, t0, q6, t2, q8, s1_lo, BitVec.ofNat 32 (4 * (dstW + 4)),
      q11, q12, q13, q14, q15⟩, BitVec.ofNat 32 (4 * dstW), q27, mq2, qf0, qf1, qf2, qf3⟩
  have rTl := xyzzRun_block_anyClks 0x09b2 sgDnfTailSteps cTl f2' rfl
    (by simp [cTl, sgDnfTailSteps, hclks]) rfl hCN.2.2.2.2.2.2.2.2.1 ⟨trivial, trivial, trivial⟩
  obtain ⟨f3, hf3⟩ : ∃ s, execXyzzBlock0 sgDnfTailSteps f2' = s := ⟨_, rfl⟩
  rw [hf3] at rTl
  have pc3 : f3.pc = 0x09b6#32 := by
    rw [← hf3]; exact execXyzzBlock0_pc sgDnfTailSteps 0x09b2 f2' rfl (by decide) (by decide)
  have rJ := xyzzRun_step1 0x09b6 2 (.jal .x0 0xffffff6c#32) cJ f3 pc3
    hCN.2.2.2.2.2.2.2.2.2 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f4, hf4⟩ : ∃ s, execXyzzOp cJ (.jal .x0 0xffffff6c#32) 2 f3 = s := ⟨_, rfl⟩
  rw [hf4] at rJ
  have h4pc : f4.pc = 0x0922#32 := by
    rw [← hf4]; change (f3.pc + 0xffffff6c#32) &&& ~~~1#32 = 0x0922#32; rw [pc3]; decide
  have h4x5 : f4.getR .x5 = t0 := by rw [← hf4, ← hf3]; rfl
  have h4x9 : f4.getR .x9 = s1_lo := by rw [← hf4, ← hf3]; rfl
  have h4x10 : f4.getR .x10 = BitVec.ofNat 32 (4 * (dstW + 4)) := by rw [← hf4, ← hf3]; rfl
  have h4x11 : f4.getR .x11 = 0xc#32 := by rw [← hf4, ← hf3]; exact BitVec.zero_add 0xc#32
  have h4x12 : f4.getR .x12 = 0x4#32 := by rw [← hf4, ← hf3]; exact BitVec.zero_add 0x4#32
  have h4x1 : f4.getR .x1 = r1 := by rw [← hf4, ← hf3]; rfl
  have h4x2 : f4.getR .x2 = r2 := by rw [← hf4, ← hf3]; rfl
  have h4x7 : f4.getR .x7 = t2 := by rw [← hf4, ← hf3]; rfl
  have h4x26 : f4.getR .x26 = BitVec.ofNat 32 (4 * dstW) := by rw [← hf4, ← hf3]; rfl
  have h4m : f4.mem = mq2 := by rw [← hf4, ← hf3]; rfl
  have h4f0 : f4.f0 = qf0 := by rw [← hf4, ← hf3]; rfl
  have h4f1 : f4.f1 = qf1 := by rw [← hf4, ← hf3]; rfl
  have h4f2 : f4.f2 = qf2 := by rw [← hf4, ← hf3]; rfl
  have h4f3 : f4.f3 = qf3 := by rw [← hf4, ← hf3]; rfl
  clear hf3 hf4
  have hneC : ∀ j < 3, ((0xc#32 : BitVec 32) >>> (j + 1)) ≠ 0#32 := fun j hj => by
    match j with | 0 | 1 | 2 => decide
  obtain ⟨f5, t1, rHi, pc5, _, x9_5, x1_5, x2_5, x7_5, x26_5, htLo1, htHi1, hValHi, ff5, hprHi⟩ :=
    sg_dpf_loop 4 (by decide) (fs := f4) (t0 := t0) (s1 := s1_lo)
      (baseW := dstW + 4) (m := 0xc#32) (n := 0x4#32) (clks := cHi)
      h4pc h4x5 h4x9 h4x10 h4x11 h4x12 hneC (by decide)
      (by rcases hdst with rfl | rfl <;> omega) (by rcases hdst with rfl | rfl <;> omega)
      htLo htHi hsLo1 (by omega) (by simp [cHi, hclks])
  rw [h4m] at hValHi hprHi
  have x1_5' : f5.getR .x1 = r1 := x1_5.trans h4x1
  have x2_5' : f5.getR .x2 = r2 := x2_5.trans h4x2
  have x7_5' : f5.getR .x7 = t2 := x7_5.trans h4x7
  have x26_5' : f5.getR .x26 = BitVec.ofNat 32 (4 * dstW) := x26_5.trans h4x26
  dsimp only [FifosEq] at ff5; rw [h4f0, h4f1, h4f2, h4f3] at ff5
  rcases f5 with ⟨pc5_, ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15⟩,
    p26, p27, mp5, pf0, pf1, pf2, pf3⟩
  change pc5_ = 0x0962#32 at pc5; change p1 = r1 at x1_5'; change p2 = r2 at x2_5'
  change p7 = t2 at x7_5'; change p9 = t1 at x9_5; change p26 = BitVec.ofNat 32 (4 * dstW) at x26_5'
  subst pc5_ p1 p2 p7 p9 p26
  let f5' : XyzzFastState :=
    ⟨0x0962#32, ⟨r1, r2, p3, p4, p5, p6, t2, p8, t1, p10, p11, p12, p13, p14, p15⟩,
      BitVec.ofNat 32 (4 * dstW), p27, mp5, pf0, pf1, pf2, pf3⟩
  have rEp := xyzzRun_block_anyClks 0x0962 sgDpfEpilSteps cEp f5' rfl
    (by simp [cEp, sgDpfEpilSteps, hclks]) rfl hCP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ⟨trivial, trivial, trivial⟩
  obtain ⟨f6, hf6⟩ : ∃ s, execXyzzBlock0 sgDpfEpilSteps f5' = s := ⟨_, rfl⟩
  rw [hf6] at rEp
  have pc6 : f6.pc = 0x0966#32 := by
    rw [← hf6]; exact execXyzzBlock0_pc sgDpfEpilSteps 0x0962 f5' rfl (by decide) (by decide)
  have h6x7 : f6.getR .x7 = t2 := by rw [← hf6]; rfl
  have h6x1 : f6.getR .x1 = r1 := by rw [← hf6]; rfl
  have h6x2 : f6.getR .x2 = r2 := by rw [← hf6]; rfl
  have h6x10 : f6.getR .x10 = BitVec.ofNat 32 (4 * dstW) := by rw [← hf6]; exact BitVec.zero_add _
  have h6x5 : f6.getR .x5 = t1 := by rw [← hf6]; exact BitVec.zero_add t1
  have h6m : f6.mem = mp5 := by rw [← hf6]; rfl
  have h6f : FifosEq f6 f5' := by rw [← hf6]; exact ⟨rfl, rfl, rfl, rfl⟩
  clear hf6
  have rRt := xyzzRun_jr_eq (fs := f6) (r := .x7) (tgt := t2) (clk := cRt) pc6 h6x7 hret
    hCP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hObsHiEq : (List.range 4).flatMap (fun i =>
      sgDpfIterObs (BitVec.ofNat 32 (4 * (dstW + 4)) + BitVec.ofNat 32 (4 * i))) =
      (List.range 4).flatMap (fun i =>
        sgDpfIterObs (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * (4 + i)))) := by
    apply flatMap_congr_de; intro j hj; simp only [List.mem_range] at hj
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]; rcases hdst with rfl | rfl <;> omega
  have hObsPre : blockObs0 0x0976 sgDeNFoldPreSteps fs0 =
      pureObsDe (blockPcs 0x0976 sgDeNFoldPreSteps) := rfl
  have hObsTl : blockObs0 0x09b2 sgDnfTailSteps f2' =
      pureObsDe (blockPcs 0x09b2 sgDnfTailSteps) := rfl
  have hObsJ : fastOpObs 0x09b6#32 (.jal .x0 0xffffff6c#32) f3 = nsObs 0x09b6#32 := rfl
  have hObsEp : blockObs0 0x0962 sgDpfEpilSteps f5' =
      pureObsDe (blockPcs 0x0962 sgDpfEpilSteps) := rfl
  have hfull : XyzzRun sgDeNFoldPcs (sgDeNFoldObs (BitVec.ofNat 32 (4 * dstW))) fs0 clks
      { f6 with pc := t2 } :=
    xyzzRun_cast ((((((rPre.trans rLo).trans rTl).trans rJ).trans rHi).trans rEp).trans rRt)
      (by simp only [sgDeNFoldPcs, List.append_assoc])
      (by rw [hObsPre, hObsTl, hObsJ, hObsHiEq, hObsEp]
          simp only [sgDeNFoldObs, nsObs, List.append_assoc, List.cons_append, List.nil_append])
      hSplit.symm
  have hValAll : (xyzzWordsVal (memReadWords mp5 dstW 8) : Int) + (2 ^ 256 : Int) * t1.toInt =
      (xyzzWordsVal (memReadWords m0 dstW 8) : Int) +
        t0.toInt * ((2 ^ 256 : Int) - (n256 : Int)) := by
    have hSplit8 : ∀ m : BitVec 10 → BitVec 32,
        memReadWords m dstW 8 = memReadWords m dstW 4 ++ memReadWords m (dstW + 4) 4 := fun m => by
      simp [memReadWords]
    have hLoSame : memReadWords mp5 dstW 4 = memReadWords mq2 dstW 4 :=
      memReadWords_congr fun j hj =>
        hprHi _ (by rw [BitVec.toNat_ofNat]; rcases hdst with rfl | rfl <;> omega)
    have hHiPre : memReadWords mq2 (dstW + 4) 4 = memReadWords m0 (dstW + 4) 4 :=
      memReadWords_congr fun j hj =>
        hprLo _ (by rw [BitVec.toNat_ofNat]; rcases hdst with rfl | rfl <;> omega)
    have hKN : memReadWords m0 683 4 = roConstKNLo4Words :=
      (memReadWords_eq_fsReadWords fs0 683 4).trans hkn
    rw [hSplit8 mp5, hSplit8 m0, xyzzWordsVal_append, xyzzWordsVal_append,
      memReadWords_length, memReadWords_length, hLoSame]
    have hValLo' : (xyzzWordsVal (memReadWords mq2 dstW 4) : Int) +
      (2 ^ (32 * 4) : Int) * s1_lo.toInt =
        (xyzzWordsVal (memReadWords m0 dstW 4) : Int) +
          t0.toInt * (xyzzWordsVal (memReadWords m0 683 4) : Int) := hValLo
    have hValHi' : (xyzzWordsVal (memReadWords mp5 (dstW + 4) 4) : Int) +
      (2 ^ (32 * 4) : Int) * t1.toInt =
        (xyzzWordsVal (memReadWords mq2 (dstW + 4) 4) : Int) + s1_lo.toInt +
          dpfWeight 4 0xc#32 0x4#32 * t0.toInt := hValHi
    rw [hKN] at hValLo'; rw [hHiPre] at hValHi'
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_add, Int.natCast_mul]
    have h128 : ((2 ^ (32 * 4) : Nat) : Int) = (2 ^ 128 : Int) := rfl
    rw [h128, ← n256_compl_split]; grobner
  have hPresAll : MemPresOutside dstW (dstW + 8) mp5 m0 :=
    (hprHi.mono (lo := dstW) (hi := dstW + 8) (by omega) (by omega)).trans
      (hprLo.mono (lo := dstW) (hi := dstW + 8) (by omega) (by omega))
  exact ⟨{ f6 with pc := t2 }, t1, hfull, rfl, h6x1, h6x2, h6x10, h6x5, htLo1, htHi1,
    h6m.symm ▸ hValAll, fifosEq_trans h6f (fifosEq_trans ff5 ff2),
    fun a ha => (congrFun h6m a).trans (hPresAll a ha)⟩

/-- **Exact `sg_update_de_n` (`0x0968..0x0974`, `528` steps) Contract:**
Computes `out ∈ [0, 2^256)` at `dstW ∈ {990, 998}` with
`out ≡ u * d + v * e (mod n256)` and exact zero final carry, preserving `ra`, `sp`, all FIFOs,
and all memory outside `[dstW, dstW + 8)`. -/
theorem xyzz_sg_update_de_n_spec {fs : XyzzFastState} {u v ra : BitVec 32} {dstW : Nat}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0968#32) (hsp : fs.getR .x2 = 0x0eec#32) (hra : fs.getR .x1 = ra)
    (hx10 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (hx8 : fs.getR .x8 = u) (hx9 : fs.getR .x9 = v)
    (hkn : fsReadWords fs 683 4 = roConstKNLo4Words)
    (hdst : dstW = 990 ∨ dstW = 998)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hret : ValidRetPc ra) (hclks : clks.length = 528) :
    ∃ fs' : XyzzFastState,
      XyzzRun sgUpdateDeNPcs (sgUpdateDeNObs (BitVec.ofNat 32 (4 * dstW)) 0x0eec#32) fs clks fs' ∧
      fs'.pc = ra ∧ fs'.getR .x1 = ra ∧ fs'.getR .x2 = 0x0eec#32 ∧
      (xyzzWordsVal (memReadWords fs'.mem dstW 8) : Int) % (n256 : Int) =
        (u.toInt * (xyzzWordsVal (memReadWords fs.mem 982 8) : Int) +
         v.toInt * (xyzzWordsVal (memReadWords fs.mem 990 8) : Int)) % (n256 : Int) ∧
      FifosEq fs' fs ∧ MemPresOutside dstW (dstW + 8) fs'.mem fs.mem := by
  let cJ1 := clks[0]'(by omega); let cMac := (clks.drop 1).take 190
  let cJ2 := clks[191]'(by omega); let cF1 := (clks.drop 192).take 167
  let cJ3 := clks[359]'(by omega); let cF2 := (clks.drop 360).take 167; let cRt :=
    clks[527]'(by omega)
  have hSplit : clks = [cJ1] ++ cMac ++ [cJ2] ++ cF1 ++ [cJ3] ++ cF2 ++ [cRt] := by
    calc clks = [cJ1] ++ clks.drop 1 := by simpa [cJ1] using xyzz_drop_split1 clks 0 (by omega)
      _ = _ := by
        rw [xyzz_drop_cut clks 1 190, xyzz_drop_split1 clks 191 (by omega),
          xyzz_drop_cut clks 192 167, xyzz_drop_split1 clks 359 (by omega),
          xyzz_drop_cut clks 360 167, xyzz_drop_split1 clks 527 (by omega),
          show clks.drop (527 + 1) = [] from List.drop_eq_nil_of_le (by omega), List.append_nil]
        simp [cMac, cJ2, cF1, cJ3, cF2, cRt]
  have hC := sgDeN_certs
  obtain ⟨f1, rJ1, pc1, x7_1, x1_1, x2_1, _, x8_1, x9_1, x10_1, ff1, m1⟩ :=
    jal_x7_step (tgt := 0x08ec#32) (ret := 0x096c#32) (clk := cJ1) hpc hC.1 (by decide) (by decide)
  obtain ⟨f2, t0, rMac, pc2, x1_2, x2_2, x10_2, x5_2, ht0Lo, ht0Hi, hMac, ff2, hpr2⟩ :=
    xyzz_de_mac_spec (fs := f1) (clks := cMac) pc1 (x2_1.trans hsp) (x10_1.trans hx10)
      (x8_1.trans hx8) (x9_1.trans hx9) x7_1 hdst huv
      (validRetPc_of_check sgDeRetPcs_ok (by simp)) (by simp [cMac, hclks])
  obtain ⟨f3, rJ2, pc3, x7_3, x1_3, x2_3, x5_3, _, _, x10_3, ff3, m3⟩ :=
    jal_x7_step (fs := f2) (tgt := 0x0976#32) (ret := 0x0970#32) (clk := cJ2) pc2 hC.2.1
      (by decide) (by decide)
  have hkn3 : fsReadWords f3 683 4 = roConstKNLo4Words := by
    rw [← memReadWords_eq_fsReadWords, memReadWords_congr fun j hj => by
      rw [m3, hpr2 _ (by rw [BitVec.toNat_ofNat]; rcases hdst with rfl | rfl <;> omega), m1],
      memReadWords_eq_fsReadWords]; exact hkn
  obtain ⟨f4, t1, rF1, pc4, x1_4, x2_4, x10_4, x5_4, ht1Lo, ht1Hi, hF1, ff4, hpr4⟩ :=
    xyzz_de_n_fold_spec (fs := f3) (clks := cF1) pc3 (x10_3.trans x10_2) (x5_3.trans x5_2) x7_3
      hkn3 hdst ht0Lo ht0Hi (validRetPc_of_check sgDeRetPcs_ok (by simp)) (by simp [cF1, hclks])
  obtain ⟨f5, rJ3, pc5, x7_5, x1_5, x2_5, x5_5, _, _, x10_5, ff5, m5⟩ :=
    jal_x7_step (fs := f4) (tgt := 0x0976#32) (ret := 0x0974#32) (clk := cJ3) pc4 hC.2.2.1
      (by decide) (by decide)
  have hkn5 : fsReadWords f5 683 4 = roConstKNLo4Words := by
    rw [← memReadWords_eq_fsReadWords, memReadWords_congr fun j hj => by
      rw [m5, hpr4 _ (by rw [BitVec.toNat_ofNat]; rcases hdst with rfl | rfl <;> omega),
        m3, hpr2 _ (by rw [BitVec.toNat_ofNat]; rcases hdst with rfl | rfl <;> omega), m1],
      memReadWords_eq_fsReadWords]; exact hkn
  obtain ⟨f6, t2, rF2, pc6, x1_6, x2_6, _, _, _, _, hF2, ff6, hpr6⟩ :=
    xyzz_de_n_fold_spec (fs := f5) (clks := cF2) pc5 (x10_5.trans x10_4) (x5_5.trans x5_4) x7_5
      hkn5 hdst (by omega) (by omega) (validRetPc_of_check sgDeRetPcs_ok (by simp))
      (by simp [cF2, hclks])
  have hx1_6 : f6.getR .x1 = ra :=
    x1_6.trans (x1_5.trans (x1_4.trans (x1_3.trans (x1_2.trans (x1_1.trans hra)))))
  have hx2_6 : f6.getR .x2 = 0x0eec#32 :=
    x2_6.trans (x2_5.trans (x2_4.trans (x2_3.trans x2_2)))
  have rRt := xyzzRun_jr_eq (r := .x1) (tgt := ra) (clk := cRt) pc6 hx1_6 hret hC.2.2.2.1
  have hfull : XyzzRun sgUpdateDeNPcs (sgUpdateDeNObs (BitVec.ofNat 32 (4 * dstW)) 0x0eec#32)
      fs clks { f6 with pc := ra } :=
    xyzzRun_cast ((((((rJ1.trans rMac).trans rJ2).trans rF1).trans rJ3).trans rF2).trans rRt)
      (by simp only [sgUpdateDeNPcs, List.append_assoc])
      (by simp only [sgUpdateDeNObs, nsObs, List.append_assoc, List.cons_append, List.nil_append])
      hSplit.symm
  rw [m1] at hMac hpr2; rw [m3] at hF1 hpr4; rw [m5] at hF2 hpr6
  have hDbl := sgDe_double_fold_exact n256 (by decide) (by decide)
    (by have := xyzzWordsVal_lt (memReadWords f2.mem dstW 8); rwa [memReadWords_length] at this)
    (by have := xyzzWordsVal_lt (memReadWords f4.mem dstW 8); rwa [memReadWords_length] at this)
    (by have := xyzzWordsVal_lt (memReadWords f6.mem dstW 8); rwa [memReadWords_length] at this)
    ht0Lo ht0Hi hF1 hF2
  exact ⟨{ f6 with pc := ra }, hfull, rfl, hx1_6, hx2_6,
    by change (xyzzWordsVal (memReadWords f6.mem dstW 8) : Int) % (n256 : Int) = _
       rw [hDbl.2, hMac],
    fifosEq_trans ff6 (fifosEq_trans ff5 (fifosEq_trans ff4
      (fifosEq_trans ff3 (fifosEq_trans ff2 ff1)))),
    hpr6.trans (hpr4.trans hpr2)⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
