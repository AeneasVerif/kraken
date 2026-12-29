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
  let cJ := clks[0]'(by omega)
  let cMac := (clks.drop 1).take 18
  let cPost := (clks.drop 19).take 3
  let cBne := clks[22]'(by omega)
  have hSplit : clks = [cJ] ++ cMac ++ cPost ++ [cBne] := by
    calc clks = [cJ] ++ clks.drop 1 := by
          have h0 := xyzz_drop_split1 clks 0 (by omega)
          simpa [cJ] using h0
      _ = [cJ] ++ cMac ++ clks.drop 19 := by rw [xyzz_drop_cut clks 1 18]; simp [cMac]
      _ = [cJ] ++ cMac ++ cPost ++ clks.drop 22 := by rw [xyzz_drop_cut clks 19 3]; simp [cPost]
      _ = _ := by
          rw [xyzz_drop_split1 clks 22 (by omega), List.drop_eq_nil_of_le (by omega),
            List.append_nil]
  have rJ := xyzzRun_step1 0x08f6 4 (.jal .x26 0xffffff6c#32) cJ fs hpc
    sgDeP_certs.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f1, hf1Eq⟩ : ∃ s, execXyzzOp cJ (.jal .x26 0xffffff6c#32) 4 fs = s := ⟨_, rfl⟩
  rw [hf1Eq] at rJ
  have hf1 : f1.pc = 0x0862#32 ∧ f1.getR .x26 = 0x08fa#32 ∧
      f1.getR .x8 = u ∧ f1.getR .x9 = v ∧ f1.getR .x5 = c ∧
      f1.getR .x6 = BitVec.ofNat 32 (8 - i) ∧
      f1.getR .x11 = 0x0eec#32 + 108#32 + BitVec.ofNat 32 (4 * i) ∧
      f1.getR .x12 = 0x0eec#32 + 140#32 + BitVec.ofNat 32 (4 * i) ∧
      f1.getR .x27 = BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) ∧
      f1.getR .x1 = fs.getR .x1 ∧ f1.getR .x2 = fs.getR .x2 ∧
      f1.getR .x7 = fs.getR .x7 ∧ f1.getR .x10 = fs.getR .x10 ∧
      FifosEq f1 fs ∧ f1.mem = fs.mem := by
    rw [← hf1Eq]
    rcases fs with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx8 hx9 hx5 hx6 hx11 hx12 hx27
    dsimp only at hpc
    subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      hx8, hx9, hx5, hx6, hx11, hx12, hx27, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩,
      trivial⟩
  clear hf1Eq
  rcases hf1 with ⟨pc1, x26_1, x8_1, x9_1, x5_1, x6_1, x11_1, x12_1, x27_1, x1_1, x2_1, x7_1,
    x10_1, ff1, m1⟩
  have hp1Nat : (0x0eec#32 + 108#32 + BitVec.ofNat 32 (4 * i) : BitVec 32).toNat = 4 * (982 + i) :=
    by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      show (0x0eec#32 + 108#32 : BitVec 32).toNat = 3928 by decide]
    omega
  have hp2Nat : (0x0eec#32 + 140#32 + BitVec.ofNat 32 (4 * i) : BitVec 32).toNat = 4 * (990 + i) :=
    by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      show (0x0eec#32 + 140#32 : BitVec 32).toNat = 3960 by decide]
    omega
  obtain ⟨f2, rMac, pc2, hSum, hcLo', hcHi', hp1', hp2', r1_2, r2_2, r6_2, r7_2, r8_2, r9_2,
    r10_2, _, r27_2, ff2, m2⟩ :=
    xyzz_sg_mac_step_spec (fs := f1) (clks := cMac) pc1 x8_1 x9_1 x5_1 x11_1 x12_1 x26_1
      (by rw [hp1Nat]; omega) (by rw [hp1Nat]; omega) (by rw [hp2Nat]; omega)
      (by rw [hp2Nat]; omega)
      huv hcLo hcHi (validRetPc_of_check sgDeRetPcs_ok (by simp)) (by simp [cMac, hclks])
  have hdNat : (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) : BitVec 32).toNat =
      4 * (dstW + i) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rcases hdst with rfl | rfl <;> omega
  have hExD := bv32_aligned_extract
    (show (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) : BitVec 32).toNat % 4 = 0 by
      rw [hdNat]; omega)
    (off := 0) (by decide) (by rw [hdNat]; rcases hdst with rfl | rfl <;> omega)
  simp only [BitVec.add_zero] at hExD
  have hr27_2' : f2.getR .x27 = BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) :=
    r27_2.trans x27_1
  have hr6_2' : f2.getR .x6 = BitVec.ofNat 32 (8 - i) := r6_2.trans x6_1
  have rPost := xyzzRun_block_anyClks 0x08fa sgDeMacPostSteps cPost f2 pc2
    (by simp [cPost, sgDeMacPostSteps, hclks]) rfl sgDeP_certs.2.2.1 (by
      rcases f2 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR] at hr27_2'
      simp only [blockReady0, blockReady, sgDeMacPostSteps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, XyzzFastState.getR, hr27_2', BitVec.add_zero]
      exact ⟨⟨by rw [hdNat]; rcases hdst with rfl | rfl <;> omega, hExD.1, hExD.2.1⟩,
        trivial, trivial, trivial⟩)
  obtain ⟨f3, hf3Eq⟩ : ∃ s, execXyzzBlock0 sgDeMacPostSteps f2 = s := ⟨_, rfl⟩
  rw [hf3Eq] at rPost
  have pc3 : f3.pc = 0x0902#32 := by
    rw [← hf3Eq]
    exact execXyzzBlock0_pc sgDeMacPostSteps 0x08fa f2 pc2 (by decide) (by decide)
  have hObsPost : blockObs0 0x08fa sgDeMacPostSteps f2 =
      [ { pc := 0x08fa#32
          memClass := .exact true (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i)) 4
          status := some .stepped }
      , nsObs 0x08fe#32, nsObs 0x0900#32 ] := by
    rcases f2 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR] at hr27_2'
    simp only [blockObs0, blockObs, sgDeMacPostSteps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, XyzzFastState.getR, hr27_2', BitVec.add_zero, nsObs]
  have hdec6 : BitVec.ofNat 32 (8 - i) + 0xffffffff#32 = BitVec.ofNat 32 (8 - (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    have hff : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide +kernel
    rw [BitVec.toNat_add, hff, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hdNxt : BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) + 4#32 =
      BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hdNat, show (4#32 : BitVec 32).toNat = 4 from rfl, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rcases hdst with rfl | rfl <;> omega
  have hp1Nxt : 0x0eec#32 + 108#32 + BitVec.ofNat 32 (4 * i) + 4#32 =
      0x0eec#32 + 108#32 + BitVec.ofNat 32 (4 * (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hp1Nat, show (4#32 : BitVec 32).toNat = 4 from rfl, BitVec.toNat_add,
      show (0x0eec#32 + 108#32 : BitVec 32).toNat = 3928 by decide, BitVec.toNat_ofNat]
    omega
  have hp2Nxt : 0x0eec#32 + 140#32 + BitVec.ofNat 32 (4 * i) + 4#32 =
      0x0eec#32 + 140#32 + BitVec.ofNat 32 (4 * (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hp2Nat, show (4#32 : BitVec 32).toNat = 4 from rfl, BitVec.toNat_add,
      show (0x0eec#32 + 140#32 : BitVec 32).toNat = 3960 by decide, BitVec.toNat_ofNat]
    omega
  have hidxD : (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) : BitVec 32).toNat / 4 =
      dstW + i := by
    rw [hdNat]
    omega
  have hf3 : f3.getR .x8 = u ∧ f3.getR .x9 = v ∧ f3.getR .x5 = f2.getR .x5 ∧
      f3.getR .x6 = BitVec.ofNat 32 (8 - (i + 1)) ∧
      f3.getR .x11 = 0x0eec#32 + 108#32 + BitVec.ofNat 32 (4 * (i + 1)) ∧
      f3.getR .x12 = 0x0eec#32 + 140#32 + BitVec.ofNat 32 (4 * (i + 1)) ∧
      f3.getR .x27 = BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * (i + 1)) ∧
      f3.getR .x1 = fs.getR .x1 ∧ f3.getR .x2 = fs.getR .x2 ∧
      f3.getR .x7 = fs.getR .x7 ∧ f3.getR .x10 = fs.getR .x10 ∧
      FifosEq f3 f2 ∧
      f3.mem = fun a => if a == BitVec.ofNat 10 (dstW + i) then f2.getR .x15 else fs.mem a := by
    rw [← hf3Eq]
    have hr1 := r1_2.trans x1_1
    have hr2 := r2_2.trans x2_1
    have hr7 := r7_2.trans x7_1
    have hr10 := r10_2.trans x10_1
    have hr8 := r8_2
    have hr9 := r9_2
    have hm2' := m2.trans m1
    rcases f2 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at hm2'
    simp only [XyzzFastState.getR, SReg.toReg,
      BioRegs.get] at hr1 hr2 hr6_2' hr7 hr8 hr9 hr10 hp1' hp2' hr27_2'
    simp only [execXyzzBlock0, execXyzzBlock, sgDeMacPostSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.writeMem,
      SReg.toReg, BioRegs.get, BioRegs.set, hr1, hr2, hr6_2', hr7, hr8, hr9, hr10, hp1', hp2',
      hr27_2', BitVec.add_zero, hExD.2.2, hidxD, Nat.zero_div, Nat.add_zero, hdec6, hdNxt,
      hp1Nxt, hp2Nxt, hm2', FifosEq]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf3Eq
  rcases hf3 with ⟨x8_3, x9_3, x5_3, x6_3, x11_3, x12_3, x27_3, x1_3, x2_3, x7_3, x10_3, ff3, m3⟩
  have rBne := xyzzRun_step1 0x0902 4 (.bne .x6 .x0 0xfffffff4#32) cBne f3 pc3
    sgDeP_certs.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  let f4 := execXyzzOp cBne (.bne .x6 .x0 0xfffffff4#32) 4 f3
  have pc4 : f4.pc = if i + 1 = 8 then 0x0906#32 else 0x08f6#32 := by
    have hx6' : f3.regs.X6 = BitVec.ofNat 32 (8 - (i + 1)) := x6_3
    simp only [f4, execXyzzOp, pc3, hx6', XyzzFastState.getR, SReg.toReg, BioRegs.get]
    by_cases h8 : i + 1 = 8
    · simp [h8]
    · have hne : BitVec.ofNat 32 (7 - i) ≠ 0#32 := by
        intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        omega
      simp [h8, hne]
  have hfull : XyzzRun sgDeMacIterPcs
      (sgDeMacIterObs (BitVec.ofNat 32 (4 * dstW)) 0x0eec#32 i) fs clks f4 :=
    xyzzRun_cast (((rJ.trans rMac).trans rPost).trans rBne)
      (by simp only [sgDeMacIterPcs, List.append_assoc, List.cons_append, List.nil_append])
      (by rw [hObsPost]
          simp only [sgDeMacIterObs, fastOpObs, nsObs, List.append_assoc, List.cons_append,
            List.nil_append])
      hSplit.symm
  have hInvNext : (xyzzWordsVal (memReadWords f3.mem dstW (i + 1)) : Int) +
      (2 ^ (32 * (i + 1)) : Int) * (f2.getR .x5).toInt =
      u.toInt * (xyzzWordsVal (memReadWords m0 982 (i + 1)) : Int) +
      v.toInt * (xyzzWordsVal (memReadWords m0 990 (i + 1)) : Int) := by
    have hPreEq : memReadWords f3.mem dstW i = memReadWords fs.mem dstW i := by
      refine memReadWords_congr fun k hk => ?_
      rw [m3]
      have hne : BitVec.ofNat 10 (dstW + k) ≠ BitVec.ofNat 10 (dstW + i) := by
        intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        rcases hdst with rfl | rfl <;> omega
      simp [beq_false_of_ne hne]
    rw [memReadWords_succ_val, hPreEq, m3]
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [memReadWords_succ_val m0 982 i, memReadWords_succ_val m0 990 i]
    have hxEq : f1.mem (BitVec.ofNat 10 ((0x0eec#32 + 108#32 + BitVec.ofNat 32 (4 *
      i)).toNat / 4)) =
        m0 (BitVec.ofNat 10 (982 + i)) := by
      rw [m1, hp1Nat, show 4 * (982 + i) / 4 = 982 + i by omega]
      exact hpres _ (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rcases hdst with rfl | rfl <;> omega)
    have hyEq : f1.mem (BitVec.ofNat 10 ((0x0eec#32 + 140#32 + BitVec.ofNat 32 (4 *
      i)).toNat / 4)) =
        m0 (BitVec.ofNat 10 (990 + i)) := by
      rw [m1, hp2Nat, show 4 * (990 + i) / 4 = 990 + i by omega]
      exact hpres _ (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rcases hdst with rfl | rfl <;> omega)
    rw [hxEq, hyEq] at hSum
    have hpow : (2 ^ (32 * (i + 1)) : Int) = (2 ^ (32 * i) : Int) * (2 ^ 32 : Int) := by
      rw [show 32 * (i + 1) = 32 * i + 32 by omega, Int.pow_add]
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_add, Int.natCast_mul,
      Int.natCast_pow, Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
      show ((2 : Nat) : Int) = 2 from rfl, hpow]
    generalize hP : (2 ^ (32 * i) : Int) = P at hInv ⊢
    grobner
  refine ⟨f4, f2.getR .x5, hfull, pc4, x8_3, x9_3, x5_3, x6_3, x11_3, x12_3, x27_3,
    x1_3, x2_3, x7_3, x10_3, hcLo', hcHi', hInvNext,
    ⟨ff3.1.trans (ff2.1.trans ff1.1), ff3.2.1.trans (ff2.2.1.trans ff1.2.1),
     ff3.2.2.1.trans (ff2.2.2.1.trans ff1.2.2.1), ff3.2.2.2.trans (ff2.2.2.2.trans ff1.2.2.2)⟩,
    fun a ha => ?_⟩
  have hne : a ≠ BitVec.ofNat 10 (dstW + i) := by
    intro h
    subst h
    rw [BitVec.toNat_ofNat] at ha
    rcases hdst with rfl | rfl <;> omega
  change f3.mem a = m0 a
  rw [m3]
  simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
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
  let cPre := clks.take 5
  let cLp := (clks.drop 5).take 184
  let cRt := clks[189]'(by omega)
  have hSplit : clks = cPre ++ cLp ++ [cRt] := by
    calc clks = cPre ++ clks.drop 5 := (List.take_append_drop 5 clks).symm
      _ = cPre ++ cLp ++ clks.drop 189 := by rw [xyzz_drop_cut clks 5 184]; simp [cLp]
      _ = _ := by
          rw [xyzz_drop_split1 clks 189 (by omega), List.drop_eq_nil_of_le (by omega),
            List.append_nil]
  have rPre := xyzzRun_block_anyClks 0x08ec sgDeMacPreSteps cPre fs hpc
    (by simp [cPre, sgDeMacPreSteps, hclks]) rfl sgDeP_certs.1
    (by simp [blockReady0, blockReady, sgDeMacPreSteps, fastOpReady])
  obtain ⟨f1, hf1Eq⟩ : ∃ s, execXyzzBlock0 sgDeMacPreSteps fs = s := ⟨_, rfl⟩
  rw [hf1Eq] at rPre
  have pc1 : f1.pc = 0x08f6#32 := by
    rw [← hf1Eq]
    exact execXyzzBlock0_pc sgDeMacPreSteps 0x08ec fs hpc (by decide) (by decide)
  have hObsPre : blockObs0 0x08ec sgDeMacPreSteps fs =
      pureObsDe (blockPcs 0x08ec sgDeMacPreSteps) := by
    simp only [blockObs0, blockObs, blockPcs, sgDeMacPreSteps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, pureObsDe, nsObs, List.map_cons, List.map_nil]
  have hf1 : f1.getR .x8 = u ∧ f1.getR .x9 = v ∧ f1.getR .x5 = 0#32 ∧ f1.getR .x6 = 8#32 ∧
      f1.getR .x11 = 0x0eec#32 + 108#32 ∧ f1.getR .x12 = 0x0eec#32 + 140#32 ∧
      f1.getR .x27 = BitVec.ofNat 32 (4 * dstW) ∧ f1.getR .x1 = fs.getR .x1 ∧
      f1.getR .x2 = 0x0eec#32 ∧ f1.getR .x7 = t2 ∧
      f1.getR .x10 = BitVec.ofNat 32 (4 * dstW) ∧ FifosEq f1 fs ∧ f1.mem = fs.mem := by
    rw [← hf1Eq]
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp hx10 hx8 hx9 hx7
    simp only [execXyzzBlock0, execXyzzBlock, sgDeMacPreSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hsp, hx10, hx8, hx9, hx7, BitVec.zero_add, FifosEq]
    exact ⟨trivial, trivial, by decide, by decide, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf1Eq
  rcases hf1 with ⟨x8_1, x9_1, x5_1, x6_1, x11_1, x12_1, x27_1, x1_1, x2_1, x7_1, x10_1, ff1, m1⟩
  obtain ⟨f2, c', rLp, pc2, _, _, x5_2, _, _, _, _, x1_2, x2_2, x7_2, x10_2, hcLo', hcHi',
    hInv, ff2, hpres⟩ :=
    sg_de_mac_loop hdst fs.mem 8 (by decide) (fs := f1) (clks := cLp)
      pc1 x8_1 x9_1 x5_1 x6_1 x11_1 x12_1 x27_1 huv m1 (by simp [cLp, hclks])
  simp only [↓reduceIte] at pc2
  have rRt := xyzzRun_jr_eq (r := .x7) (tgt := t2) (clk := cRt) pc2 (x7_2.trans x7_1) hret
    sgDeP_certs.2.2.2.2.1
  have hfull : XyzzRun sgDeMacPcs (sgDeMacObs (BitVec.ofNat 32 (4 * dstW)) 0x0eec#32) fs clks
      { f2 with pc := t2 } :=
    xyzzRun_cast ((rPre.trans rLp).trans rRt)
      (by simp only [sgDeMacPcs, List.append_assoc])
      (by rw [hObsPre]; simp only [sgDeMacObs, nsObs, List.append_assoc])
      hSplit.symm
  exact ⟨{ f2 with pc := t2 }, c', hfull, rfl, x1_2.trans x1_1, x2_2.trans x2_1,
    x10_2.trans x10_1, x5_2, hcLo', hcHi', hInv,
    ⟨ff2.1.trans ff1.1, ff2.2.1.trans ff1.2.1, ff2.2.2.1.trans ff1.2.2.1,
     ff2.2.2.2.trans ff1.2.2.2⟩, hpres⟩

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
  let cA := clks.take 8
  let cB := (clks.drop 8).take 9
  let cC := (clks.drop 17).take 4
  let cBr := clks[21]'(by omega)
  have hSplit : clks = cA ++ cB ++ cC ++ [cBr] := by
    calc clks = cA ++ clks.drop 8 := (List.take_append_drop 8 clks).symm
      _ = cA ++ cB ++ clks.drop 17 := by rw [xyzz_drop_cut clks 8 9]; simp [cB]
      _ = cA ++ cB ++ cC ++ clks.drop 21 := by rw [xyzz_drop_cut clks 17 4]; simp [cC]
      _ = _ := by
          rw [xyzz_drop_split1 clks 21 (by omega), List.drop_eq_nil_of_le (by omega),
            List.append_nil]
  have hCert := sgDeP_certs
  -- Chunk A: compute `a4` and `gp = a4 >>>s 31`
  have rA := xyzzRun_block_anyClks 0x0922 sgDpfASteps cA fs hpc
    (by simp [cA, sgDpfASteps, hclks]) rfl hCert.2.2.2.2.2.2.2.2.2.2.1
    (by simp [blockReady0, blockReady, sgDpfASteps, fastOpReady])
  obtain ⟨fA, hfAEq⟩ : ∃ s, execXyzzBlock0 sgDpfASteps fs = s := ⟨_, rfl⟩
  rw [hfAEq] at rA
  have pcA : fA.pc = 0x093e#32 := by
    rw [← hfAEq]
    exact execXyzzBlock0_pc sgDpfASteps 0x0922 fs hpc (by decide) (by decide)
  have hObsA : blockObs0 0x0922 sgDpfASteps fs = pureObsDe (blockPcs 0x0922 sgDpfASteps) := by
    simp only [blockObs0, blockObs, blockPcs, sgDpfASteps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, pureObsDe, nsObs, List.map_cons, List.map_nil]
  let negMask := 0#32 - (n &&& 1#32)
  let actMask := 0#32 - (m &&& 1#32)
  let a4 := ((t0 ^^^ negMask) - negMask) &&& actMask
  have hfA : fA.getR .x14 = a4 ∧ fA.getR .x3 = a4.sshiftRight 31 ∧
      fA.getR .x5 = t0 ∧ fA.getR .x9 = s1 ∧ fA.getR .x10 = BitVec.ofNat 32 (4 * wIdx) ∧
      fA.getR .x11 = m ∧ fA.getR .x12 = n ∧ fA.getR .x1 = fs.getR .x1 ∧
      fA.getR .x2 = fs.getR .x2 ∧ fA.getR .x7 = fs.getR .x7 ∧ fA.getR .x26 = fs.getR .x26 ∧
      FifosEq fA fs ∧ fA.mem = fs.mem := by
    rw [← hfAEq]
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx5 hx9 hx10 hx11 hx12
    simp only [execXyzzBlock0, execXyzzBlock, sgDpfASteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hx5, hx9, hx10, hx11, hx12, FifosEq, a4, negMask, actMask]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hfAEq
  rcases hfA with ⟨x14_A, x3_A, x5_A, x9_A, x10_A, x11_A, x12_A, x1_A, x2_A, x7_A, x26_A, ffA, mA⟩
  -- Chunk B: load `x`, signed-add `s1` and `a4`, update carry `x9`
  have hwNat : (BitVec.ofNat 32 (4 * wIdx)).toNat = 4 * wIdx := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hEx := bv32_aligned_extract
    (show (BitVec.ofNat 32 (4 * wIdx)).toNat % 4 = 0 by rw [hwNat]; omega)
    (off := 0) (by decide) (by rw [hwNat]; omega)
  simp only [BitVec.add_zero] at hEx
  have rB := xyzzRun_block_anyClks 0x093e sgDpfBSteps cB fA pcA
    (by simp [cB, sgDpfBSteps, hclks]) rfl hCert.2.2.2.2.2.2.2.2.2.2.2.1 (by
      rcases fA with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x10_A
      simp only [blockReady0, blockReady, sgDpfBSteps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, XyzzFastState.getR, SReg.toReg, BioRegs.get, x10_A,
        BitVec.add_zero]
      exact ⟨⟨hEx.1, hEx.2.1⟩, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial⟩)
  obtain ⟨fB, hfBEq⟩ : ∃ s, execXyzzBlock0 sgDpfBSteps fA = s := ⟨_, rfl⟩
  rw [hfBEq] at rB
  have pcB : fB.pc = 0x0958#32 := by
    rw [← hfBEq]
    exact execXyzzBlock0_pc sgDpfBSteps 0x093e fA pcA (by decide) (by decide)
  have hObsB : blockObs0 0x093e sgDpfBSteps fA =
      [{ pc := 0x093e#32
         memClass := classifyXyzzMemAccess (some (false, BitVec.ofNat 32 (4 * wIdx), 4))
         status := some .stepped }] ++
      pureObsDe (blockPcs 0x0940 sgDpfBSteps.tail) := by
    rcases fA with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x10_A
    simp only [blockObs0, blockObs, blockPcs, sgDpfBSteps, List.tail_cons, List.length_cons,
      List.length_nil, List.replicate, fastOpObs, XyzzFastState.getR, SReg.toReg, BioRegs.get,
      x10_A, BitVec.add_zero, pureObsDe, nsObs, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append]
  let x := fs.mem (BitVec.ofNat 10 wIdx)
  let x1 := x + s1
  let k1 : BitVec 32 := if BitVec.ult x1 s1 then 1#32 else 0#32
  let x2 := x1 + a4
  let k2 : BitVec 32 := if BitVec.ult x2 a4 then 1#32 else 0#32
  let s1' := s1.sshiftRight 31 + k1 + a4.sshiftRight 31 + k2
  have hidxW : (BitVec.ofNat 32 (4 * wIdx)).toNat / 4 = wIdx := by rw [hwNat]; omega
  have hfB : fB.getR .x13 = x2 ∧ fB.getR .x9 = s1' ∧
      fB.getR .x5 = t0 ∧ fB.getR .x10 = BitVec.ofNat 32 (4 * wIdx) ∧
      fB.getR .x11 = m ∧ fB.getR .x12 = n ∧ fB.getR .x1 = fs.getR .x1 ∧
      fB.getR .x2 = fs.getR .x2 ∧ fB.getR .x7 = fs.getR .x7 ∧ fB.getR .x26 = fs.getR .x26 ∧
      FifosEq fB fA ∧ fB.mem = fs.mem := by
    rw [← hfBEq]
    rcases fA with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at mA
    simp only [XyzzFastState.getR, SReg.toReg,
      BioRegs.get] at x14_A x3_A x5_A x9_A x10_A x11_A x12_A x1_A x2_A x7_A x26_A
    simp only [execXyzzBlock0, execXyzzBlock, sgDpfBSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, x14_A, x3_A, x5_A, x9_A, x10_A, x11_A, x12_A, x1_A, x2_A, x7_A, x26_A,
      BitVec.add_zero, hEx.2.2, hidxW, Nat.zero_div, Nat.add_zero, mA, FifosEq, BitVec.ult_iff_lt,
      x2, x1, x, s1', k1, k2]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hfBEq
  rcases hfB with ⟨x13_B, x9_B, x5_B, x10_B, x11_B, x12_B, x1_B, x2_B, x7_B, x26_B, ffB, mB⟩
  -- Chunk C: store `x2`, shift `m, n`, advance `x10 += 4`
  have rC := xyzzRun_block_anyClks 0x0958 sgDpfCSteps cC fB pcB
    (by simp [cC, sgDpfCSteps, hclks]) rfl hCert.2.2.2.2.2.2.2.2.2.2.2.2.1 (by
      rcases fB with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x10_B
      simp only [blockReady0, blockReady, sgDpfCSteps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, XyzzFastState.getR, SReg.toReg, BioRegs.get, x10_B,
        BitVec.add_zero]
      exact ⟨⟨by rw [hwNat]; omega, hEx.1, hEx.2.1⟩, trivial, trivial, trivial, trivial⟩)
  obtain ⟨fC, hfCEq⟩ : ∃ s, execXyzzBlock0 sgDpfCSteps fB = s := ⟨_, rfl⟩
  rw [hfCEq] at rC
  have pcC : fC.pc = 0x0960#32 := by
    rw [← hfCEq]
    exact execXyzzBlock0_pc sgDpfCSteps 0x0958 fB pcB (by decide) (by decide)
  have hObsC : blockObs0 0x0958 sgDpfCSteps fB =
      [ { pc := 0x0958#32, memClass := .exact true (BitVec.ofNat 32 (4 * wIdx)) 4
          status := some .stepped }
      , nsObs 0x095a#32, nsObs 0x095c#32, nsObs 0x095e#32 ] := by
    rcases fB with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x10_B
    simp only [blockObs0, blockObs, sgDpfCSteps, List.length_cons, List.length_nil, List.replicate,
      fastOpObs, XyzzFastState.getR, SReg.toReg, BioRegs.get, x10_B, BitVec.add_zero, nsObs]
  have hwNxt : BitVec.ofNat 32 (4 * wIdx) + 4#32 = BitVec.ofNat 32 (4 * (wIdx + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hwNat, show (4#32 : BitVec 32).toNat = 4 from rfl, BitVec.toNat_ofNat]
    omega
  have hfC : fC.getR .x5 = t0 ∧ fC.getR .x9 = s1' ∧
      fC.getR .x10 = BitVec.ofNat 32 (4 * (wIdx + 1)) ∧
      fC.getR .x11 = m >>> 1 ∧ fC.getR .x12 = n >>> 1 ∧
      fC.getR .x1 = fs.getR .x1 ∧ fC.getR .x2 = fs.getR .x2 ∧
      fC.getR .x7 = fs.getR .x7 ∧ fC.getR .x26 = fs.getR .x26 ∧
      FifosEq fC fB ∧
      fC.mem = fun a => if a == BitVec.ofNat 10 wIdx then x2 else fs.mem a := by
    rw [← hfCEq]
    rcases fB with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at mB
    simp only [XyzzFastState.getR, SReg.toReg,
      BioRegs.get] at x13_B x9_B x5_B x10_B x11_B x12_B x1_B x2_B x7_B x26_B
    simp only [execXyzzBlock0, execXyzzBlock, sgDpfCSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.writeMem,
      SReg.toReg, BioRegs.get, BioRegs.set, x13_B, x9_B, x5_B, x10_B, x11_B, x12_B, x1_B, x2_B,
      x7_B, x26_B, BitVec.add_zero, hEx.2.2, hidxW, Nat.zero_div, Nat.add_zero, hwNxt, mB, FifosEq]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hfCEq
  rcases hfC with ⟨x5_C, x9_C, x10_C, x11_C, x12_C, x1_C, x2_C, x7_C, x26_C, ffC, mC⟩
  have rBr := xyzzRun_step1 0x0960 2 (.bne .x11 .x0 0xffffffc2#32) cBr fC pcC
    hCert.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  let fEnd := execXyzzOp cBr (.bne .x11 .x0 0xffffffc2#32) 2 fC
  have pcEnd : fEnd.pc = if (m >>> 1) = 0#32 then 0x0962#32 else 0x0922#32 := by
    have hx11' : fC.regs.X11 = m >>> 1 := x11_C
    simp only [fEnd, execXyzzOp, pcC, hx11', XyzzFastState.getR, SReg.toReg, BioRegs.get]
    by_cases h0 : (m >>> 1) = 0#32 <;> simp [h0]
  have hfull : XyzzRun sgDpfIterPcs (sgDpfIterObs (BitVec.ofNat 32 (4 * wIdx))) fs clks fEnd :=
    xyzzRun_cast (((rA.trans rB).trans rC).trans rBr)
      (by simp only [sgDpfIterPcs, List.append_assoc])
      (by rw [hObsA, hObsB, hObsC]
          simp only [sgDpfIterObs, fastOpObs, nsObs, List.append_assoc, List.cons_append,
            List.nil_append])
      hSplit.symm
  have hmc := sgDeFold_mask_coeff t0 m n htLo htHi
  have hst := sgDpf_step_exact x s1 a4 hsLo hsHi hmc.2.1 hmc.2.2
  refine ⟨fEnd, s1', hfull, pcEnd, x5_C, x9_C, x10_C, x11_C, x12_C, x1_C, x2_C, x7_C, x26_C,
    hst.2.1, hst.2.2, ?_,
    ⟨ffC.1.trans (ffB.1.trans ffA.1), ffC.2.1.trans (ffB.2.1.trans ffA.2.1),
     ffC.2.2.1.trans (ffB.2.2.1.trans ffA.2.2.1), ffC.2.2.2.trans (ffB.2.2.2.trans ffA.2.2.2)⟩,
    fun a hne => by change fC.mem a = fs.mem a; rw [mC]; simp [beq_false_of_ne hne]⟩
  change ((fC.mem (BitVec.ofNat 10 wIdx)).toNat : Int) + (2 ^ 32 : Int) * s1'.toInt = _
  rw [mC]
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [hst.1, hmc.1]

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
  let cPre := clks.take 4
  let cLp := (clks.drop 4).take 176
  let cEp := (clks.drop 180).take 2
  let cRt := clks[182]'(by omega)
  have hSplit : clks = cPre ++ cLp ++ cEp ++ [cRt] := by
    calc clks = cPre ++ clks.drop 4 := (List.take_append_drop 4 clks).symm
      _ = cPre ++ cLp ++ clks.drop 180 := by rw [xyzz_drop_cut clks 4 176]; simp [cLp]
      _ = cPre ++ cLp ++ cEp ++ clks.drop 182 := by rw [xyzz_drop_cut clks 180 2]; simp [cEp]
      _ = _ := by
          rw [xyzz_drop_split1 clks 182 (by omega), List.drop_eq_nil_of_le (by omega),
            List.append_nil]
  have hCert := sgDeP_certs
  have rPre := xyzzRun_block_anyClks 0x0916 sgDePFoldPreSteps cPre fs hpc
    (by simp [cPre, sgDePFoldPreSteps, hclks]) rfl hCert.2.2.2.2.2.2.2.2.2.1
    (by simp [blockReady0, blockReady, sgDePFoldPreSteps, fastOpReady])
  obtain ⟨f1, hf1Eq⟩ : ∃ s, execXyzzBlock0 sgDePFoldPreSteps fs = s := ⟨_, rfl⟩
  rw [hf1Eq] at rPre
  have pc1 : f1.pc = 0x0922#32 := by
    rw [← hf1Eq]
    exact execXyzzBlock0_pc sgDePFoldPreSteps 0x0916 fs hpc (by decide) (by decide)
  have hObsPre : blockObs0 0x0916 sgDePFoldPreSteps fs =
      pureObsDe (blockPcs 0x0916 sgDePFoldPreSteps) := by
    simp only [blockObs0, blockObs, blockPcs, sgDePFoldPreSteps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, pureObsDe, nsObs, List.map_cons, List.map_nil]
  have hf1 : f1.getR .x5 = t0 ∧ f1.getR .x9 = 0#32 ∧
      f1.getR .x10 = BitVec.ofNat 32 (4 * dstW) ∧ f1.getR .x11 = 0xc9#32 ∧
      f1.getR .x12 = 0x48#32 ∧ f1.getR .x1 = fs.getR .x1 ∧ f1.getR .x2 = fs.getR .x2 ∧
      f1.getR .x7 = t2 ∧ f1.getR .x26 = BitVec.ofNat 32 (4 * dstW) ∧
      FifosEq f1 fs ∧ f1.mem = fs.mem := by
    rw [← hf1Eq]
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx10 hx5 hx7
    simp only [execXyzzBlock0, execXyzzBlock, sgDePFoldPreSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hx10, hx5, hx7, BitVec.zero_add, FifosEq]
    exact ⟨trivial, by decide, trivial, by decide, by decide, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf1Eq
  rcases hf1 with ⟨x5_1, x9_1, x10_1, x11_1, x12_1, x1_1, x2_1, x7_1, x26_1, ff1, m1⟩
  have hneC9 : ∀ j < 7, ((0xc9#32 : BitVec 32) >>> (j + 1)) ≠ 0#32 := by
    intro j hj
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide
  obtain ⟨f2, t1, rLp, pc2, _, x9_2, x1_2, x2_2, x7_2, x26_2, htLo1, htHi1, hVal, ff2, hpres⟩ :=
    sg_dpf_loop 8 (by decide) (fs := f1) (clks := cLp) pc1 x5_1 x9_1 x10_1 x11_1 x12_1
      hneC9 (by decide) (by rcases hdst with rfl | rfl <;> omega)
      (by rcases hdst with rfl | rfl <;> omega) htLo htHi (by decide) (by decide)
      (by simp [cLp, hclks])
  have rEp := xyzzRun_block_anyClks 0x0962 sgDpfEpilSteps cEp f2 pc2
    (by simp [cEp, sgDpfEpilSteps, hclks]) rfl hCert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by simp [blockReady0, blockReady, sgDpfEpilSteps, fastOpReady])
  obtain ⟨f3, hf3Eq⟩ : ∃ s, execXyzzBlock0 sgDpfEpilSteps f2 = s := ⟨_, rfl⟩
  rw [hf3Eq] at rEp
  have pc3 : f3.pc = 0x0966#32 := by
    rw [← hf3Eq]
    exact execXyzzBlock0_pc sgDpfEpilSteps 0x0962 f2 pc2 (by decide) (by decide)
  have hObsEp : blockObs0 0x0962 sgDpfEpilSteps f2 =
      pureObsDe (blockPcs 0x0962 sgDpfEpilSteps) := by
    simp only [blockObs0, blockObs, blockPcs, sgDpfEpilSteps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, pureObsDe, nsObs, List.map_cons, List.map_nil]
  have hf3 : f3.getR .x1 = fs.getR .x1 ∧ f3.getR .x2 = fs.getR .x2 ∧
      f3.getR .x7 = t2 ∧ f3.getR .x10 = BitVec.ofNat 32 (4 * dstW) ∧ f3.getR .x5 = t1 ∧
      FifosEq f3 f2 ∧ f3.mem = f2.mem := by
    rw [← hf3Eq]
    have hr1 := x1_2.trans x1_1
    have hr2 := x2_2.trans x2_1
    have hr7 := x7_2.trans x7_1
    have hr26 := x26_2.trans x26_1
    rcases f2 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hr1 hr2 hr7 hr26 x9_2
    simp only [execXyzzBlock0, execXyzzBlock, sgDpfEpilSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hr1, hr2, hr7, hr26, x9_2, BitVec.zero_add, FifosEq]
    exact ⟨trivial, trivial, trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩,
      trivial⟩
  clear hf3Eq
  rcases hf3 with ⟨x1_3, x2_3, x7_3, x10_3, x5_3, ff3, m3⟩
  have rRt := xyzzRun_jr_eq (r := .x7) (tgt := t2) (clk := cRt) pc3 x7_3 hret
    hCert.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hfull : XyzzRun sgDePFoldPcs (sgDePFoldObs (BitVec.ofNat 32 (4 * dstW))) fs clks
      { f3 with pc := t2 } :=
    xyzzRun_cast (((rPre.trans rLp).trans rEp).trans rRt)
      (by simp only [sgDePFoldPcs, List.append_assoc])
      (by rw [hObsPre, hObsEp]; simp only [sgDePFoldObs, nsObs, List.append_assoc])
      hSplit.symm
  rw [m1, dpfWeight_p256, BitVec.toInt_zero, Int.add_zero,
    Int.mul_comm ((2 ^ 256 : Int) - (p256 : Int)) t0.toInt] at hVal
  exact ⟨{ f3 with pc := t2 }, t1, hfull, rfl, x1_3, x2_3, x10_3, x5_3, htLo1, htHi1,
    by change (xyzzWordsVal (memReadWords f3.mem dstW 8) : Int) + _ = _; rw [m3]; exact hVal,
    ⟨ff3.1.trans (ff2.1.trans ff1.1), ff3.2.1.trans (ff2.2.1.trans ff1.2.1),
     ff3.2.2.1.trans (ff2.2.2.1.trans ff1.2.2.1), ff3.2.2.2.trans (ff2.2.2.2.trans ff1.2.2.2)⟩,
    by change MemPresOutside dstW (dstW + 8) f3.mem fs.mem; rw [m3, ← m1]; exact hpres⟩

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
  let cJ1 := clks[0]'(by omega)
  let cMac := (clks.drop 1).take 190
  let cJ2 := clks[191]'(by omega)
  let cF1 := (clks.drop 192).take 183
  let cJ3 := clks[375]'(by omega)
  let cF2 := (clks.drop 376).take 183
  let cRt := clks[559]'(by omega)
  have hSplit : clks = [cJ1] ++ cMac ++ [cJ2] ++ cF1 ++ [cJ3] ++ cF2 ++ [cRt] := by
    calc clks = [cJ1] ++ clks.drop 1 := by
          have h0 := xyzz_drop_split1 clks 0 (by omega); simpa [cJ1] using h0
      _ = [cJ1] ++ cMac ++ clks.drop 191 := by rw [xyzz_drop_cut clks 1 190]; simp [cMac]
      _ = [cJ1] ++ cMac ++ [cJ2] ++ clks.drop 192 := by
          rw [xyzz_drop_split1 clks 191 (by omega)]; simp [cJ2]
      _ = [cJ1] ++ cMac ++ [cJ2] ++ cF1 ++ clks.drop 375 := by
          rw [xyzz_drop_cut clks 192 183]; simp [cF1]
      _ = [cJ1] ++ cMac ++ [cJ2] ++ cF1 ++ [cJ3] ++ clks.drop 376 := by
          rw [xyzz_drop_split1 clks 375 (by omega)]; simp [cJ3]
      _ = [cJ1] ++ cMac ++ [cJ2] ++ cF1 ++ [cJ3] ++ cF2 ++ clks.drop 559 := by
          rw [xyzz_drop_cut clks 376 183]; simp [cF2]
      _ = _ := by
          rw [xyzz_drop_split1 clks 559 (by omega), List.drop_eq_nil_of_le (by omega),
            List.append_nil]
  have hC := sgDeP_certs
  -- 1. jal x7, .Le14_de_mac
  have rJ1 := xyzzRun_step1 0x0908 4 (.jal .x7 0xffffffe4#32) cJ1 fs hpc
    hC.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f1, hf1Eq⟩ : ∃ s, execXyzzOp cJ1 (.jal .x7 0xffffffe4#32) 4 fs = s := ⟨_, rfl⟩
  rw [hf1Eq] at rJ1
  have hf1 : f1.pc = 0x08ec#32 ∧ f1.getR .x7 = 0x090c#32 ∧ f1.getR .x1 = ra ∧
      f1.getR .x2 = 0x0eec#32 ∧ f1.getR .x10 = BitVec.ofNat 32 (4 * dstW) ∧
      f1.getR .x8 = u ∧ f1.getR .x9 = v ∧ FifosEq f1 fs ∧ f1.mem = fs.mem := by
    rw [← hf1Eq]
    rcases fs with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp hra hx10 hx8 hx9
    dsimp only at hpc; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hsp, hra, hx10, hx8, hx9, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf1Eq
  rcases hf1 with ⟨pc1, x7_1, x1_1, x2_1, x10_1, x8_1, x9_1, ff1, m1⟩
  obtain ⟨f2, t0, rMac, pc2, x1_2, x2_2, x10_2, x5_2, ht0Lo, ht0Hi, hMac, ff2, hpr2⟩ :=
    xyzz_de_mac_spec (fs := f1) (clks := cMac) pc1 x2_1 x10_1 x8_1 x9_1 x7_1 hdst huv
      (validRetPc_of_check sgDeRetPcs_ok (by simp)) (by simp [cMac, hclks])
  -- 2. jal x7, .Lde_p_fold (1st fold)
  have rJ2 := xyzzRun_step1 0x090c 4 (.jal .x7 0xa#32) cJ2 f2 pc2
    hC.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f3, hf3Eq⟩ : ∃ s, execXyzzOp cJ2 (.jal .x7 0xa#32) 4 f2 = s := ⟨_, rfl⟩
  rw [hf3Eq] at rJ2
  have hf3 : f3.pc = 0x0916#32 ∧ f3.getR .x7 = 0x0910#32 ∧ f3.getR .x1 = ra ∧
      f3.getR .x2 = 0x0eec#32 ∧ f3.getR .x10 = BitVec.ofNat 32 (4 * dstW) ∧
      f3.getR .x5 = t0 ∧ FifosEq f3 f2 ∧ f3.mem = f2.mem := by
    rw [← hf3Eq]
    have hx1 := x1_2.trans x1_1
    rcases f2 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx1 x2_2 x10_2 x5_2
    dsimp only at pc2; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hx1, x2_2, x10_2, x5_2, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf3Eq
  rcases hf3 with ⟨pc3, x7_3, x1_3, x2_3, x10_3, x5_3, ff3, m3⟩
  obtain ⟨f4, t1, rF1, pc4, x1_4, x2_4, x10_4, x5_4, ht1Lo, ht1Hi, hF1, ff4, hpr4⟩ :=
    xyzz_de_p_fold_spec (fs := f3) (clks := cF1) pc3 x10_3 x5_3 x7_3 hdst ht0Lo ht0Hi
      (validRetPc_of_check sgDeRetPcs_ok (by simp)) (by simp [cF1, hclks])
  -- 3. jal x7, .Lde_p_fold (2nd fold)
  have rJ3 := xyzzRun_step1 0x0910 4 (.jal .x7 0x6#32) cJ3 f4 pc4
    hC.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f5, hf5Eq⟩ : ∃ s, execXyzzOp cJ3 (.jal .x7 0x6#32) 4 f4 = s := ⟨_, rfl⟩
  rw [hf5Eq] at rJ3
  have hf5 : f5.pc = 0x0916#32 ∧ f5.getR .x7 = 0x0914#32 ∧ f5.getR .x1 = ra ∧
      f5.getR .x2 = 0x0eec#32 ∧ f5.getR .x10 = BitVec.ofNat 32 (4 * dstW) ∧
      f5.getR .x5 = t1 ∧ FifosEq f5 f4 ∧ f5.mem = f4.mem := by
    rw [← hf5Eq]
    have hx1 := x1_4.trans x1_3
    have hx2 := x2_4.trans x2_3
    rcases f4 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx1 hx2 x10_4 x5_4
    dsimp only at pc4; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hx1, hx2, x10_4, x5_4, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf5Eq
  rcases hf5 with ⟨pc5, x7_5, x1_5, x2_5, x10_5, x5_5, ff5, m5⟩
  obtain ⟨f6, t2, rF2, pc6, x1_6, x2_6, _, _, _, _, hF2, ff6, hpr6⟩ :=
    xyzz_de_p_fold_spec (fs := f5) (clks := cF2) pc5 x10_5 x5_5 x7_5 hdst (by omega) (by omega)
      (validRetPc_of_check sgDeRetPcs_ok (by simp)) (by simp [cF2, hclks])
  have rRt := xyzzRun_jr_eq (r := .x1) (tgt := ra) (clk := cRt) pc6 (x1_6.trans x1_5) hret
    hC.2.2.2.2.2.2.2.2.1
  have hfull : XyzzRun sgUpdateDePPcs (sgUpdateDePObs (BitVec.ofNat 32 (4 * dstW)) 0x0eec#32)
      fs clks { f6 with pc := ra } :=
    xyzzRun_cast ((((((rJ1.trans rMac).trans rJ2).trans rF1).trans rJ3).trans rF2).trans rRt)
      (by simp only [sgUpdateDePPcs, List.append_assoc])
      (by simp only [sgUpdateDePObs, fastOpObs, nsObs, List.append_assoc, List.cons_append,
            List.nil_append])
      hSplit.symm
  rw [m1] at hMac
  rw [m3] at hF1
  rw [m5] at hF2
  have hDbl := sgDe_double_fold_exact p256 (by decide) (by decide)
    (by
      have := xyzzWordsVal_lt (memReadWords f2.mem dstW 8); rw [memReadWords_length] at this
      exact this)
    (by
      have := xyzzWordsVal_lt (memReadWords f4.mem dstW 8); rw [memReadWords_length] at this
      exact this)
    (by
      have := xyzzWordsVal_lt (memReadWords f6.mem dstW 8); rw [memReadWords_length] at this
      exact this)
    ht0Lo ht0Hi hF1 hF2
  refine ⟨{ f6 with pc := ra }, hfull, rfl, x1_6.trans x1_5, x2_6.trans x2_5, ?_,
    ⟨ff6.1.trans (ff5.1.trans (ff4.1.trans (ff3.1.trans (ff2.1.trans ff1.1)))),
     ff6.2.1.trans (ff5.2.1.trans (ff4.2.1.trans (ff3.2.1.trans (ff2.2.1.trans ff1.2.1)))),
     ff6.2.2.1.trans (ff5.2.2.1.trans (ff4.2.2.1.trans (ff3.2.2.1.trans
       (ff2.2.2.1.trans ff1.2.2.1)))),
     ff6.2.2.2.trans (ff5.2.2.2.trans (ff4.2.2.2.trans (ff3.2.2.2.trans
       (ff2.2.2.2.trans ff1.2.2.2))))⟩,
    (by rw [m5] at hpr6; rw [m3] at hpr4; rw [m1] at hpr2
        exact hpr6.trans (hpr4.trans hpr2))⟩
  change (xyzzWordsVal (memReadWords f6.mem dstW 8) : Int) % (p256 : Int) = _
  rw [hDbl.2, hMac]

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
  let cA := clks.take 8
  let cB := (clks.drop 8).take 8
  let cBr := clks[16]'(by omega)
  have hSplit : clks = cA ++ cB ++ [cBr] := by
    calc clks = cA ++ clks.drop 8 := (List.take_append_drop 8 clks).symm
      _ = cA ++ cB ++ clks.drop 16 := by rw [xyzz_drop_cut clks 8 8]; simp [cB]
      _ = _ := by
          rw [xyzz_drop_split1 clks 16 (by omega), List.drop_eq_nil_of_le (by omega),
            List.append_nil]
  have hC := sgDeN_certs
  have hknNat : (0x0aac#32 + BitVec.ofNat 32 (4 * i) : BitVec 32).toNat = 4 * (683 + i) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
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
  simp only [BitVec.add_zero] at hExK hExD
  have rA := xyzzRun_block_anyClks 0x0984 sgDnfASteps cA fs hpc
    (by simp [cA, sgDnfASteps, hclks]) rfl hC.2.2.2.2.2.1 (by
      rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx10 hx11
      simp only [blockReady0, blockReady, sgDnfASteps, List.length_cons, List.length_nil,
        List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getR, XyzzFastState.setR,
        SReg.toReg, BioRegs.get, BioRegs.set, hx10, hx11, BitVec.add_zero]
      exact ⟨⟨hExK.1, hExK.2.1⟩, trivial, trivial, trivial, ⟨hExD.1, hExD.2.1⟩, trivial, trivial,
        trivial, trivial⟩)
  obtain ⟨fA, hfAEq⟩ : ∃ s, execXyzzBlock0 sgDnfASteps fs = s := ⟨_, rfl⟩
  rw [hfAEq] at rA
  have pcA : fA.pc = 0x099c#32 := by
    rw [← hfAEq]
    exact execXyzzBlock0_pc sgDnfASteps 0x0984 fs hpc (by decide) (by decide)
  have hObsA : blockObs0 0x0984 sgDnfASteps fs =
      (sgDnfIterObs (BitVec.ofNat 32 (4 * dstW)) i).take 8 := by
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx10 hx11
    simp only [blockObs0, blockObs, sgDnfIterObs, sgDnfASteps, List.length_cons, List.length_nil,
      List.replicate, List.take_succ_cons, List.take_zero, execXyzzOp, fastOpObs,
      XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set, hx10, hx11,
      BitVec.add_zero, nsObs]
  let k := roConstKNLo4Words.getD i 0#32
  let x := fs.mem (BitVec.ofNat 10 (dstW + i))
  let pLo := t0 * k
  let pHi := BitVec.extractLsb' 32 32 (t0.signExtend 64 * k.zeroExtend 64)
  let x1 := x + pLo
  let k1 : BitVec 32 := if BitVec.ult x1 pLo then 1#32 else 0#32
  let x2 := x1 + s1
  have hidxK : (0x0aac#32 + BitVec.ofNat 32 (4 * i) : BitVec 32).toNat / 4 = 683 + i := by
    rw [hknNat]; omega
  have hidxD : (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) : BitVec 32).toNat / 4 =
      dstW + i := by
    rw [hdNat]; omega
  have hfA : fA.getR .x13 = x2 ∧ fA.getR .x14 = k1 ∧ fA.getR .x3 = pHi ∧
      fA.getR .x4 = s1.sshiftRight 31 ∧ fA.getR .x5 = t0 ∧ fA.getR .x9 = s1 ∧
      fA.getR .x8 = BitVec.ofNat 32 (4 - i) ∧
      fA.getR .x10 = BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) ∧
      fA.getR .x11 = 0x0aac#32 + BitVec.ofNat 32 (4 * i) ∧
      fA.getR .x1 = fs.getR .x1 ∧ fA.getR .x2 = fs.getR .x2 ∧
      fA.getR .x7 = fs.getR .x7 ∧ fA.getR .x26 = fs.getR .x26 ∧
      FifosEq fA fs ∧ fA.mem = fs.mem := by
    rw [← hfAEq]
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx5 hx9 hx8 hx10 hx11
    dsimp only at hkn
    simp only [execXyzzBlock0, execXyzzBlock, sgDnfASteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hx5, hx9, hx8, hx10, hx11, BitVec.add_zero, hExK.2.2, hExD.2.2, hidxK, hidxD,
      Nat.zero_div, Nat.add_zero, hkn, BitVec.ult_iff_lt, FifosEq, x2, x1, x, k1, pLo, pHi, k]
    exact ⟨trivial, trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial,
      trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hfAEq
  rcases hfA with ⟨x13_A, x14_A, x3_A, x4_A, x5_A, x9_A, x8_A, x10_A, x11_A, x1_A, x2_A, x7_A,
    x26_A, ffA, mA⟩
  have rB := xyzzRun_block_anyClks 0x099c sgDnfBSteps cB fA pcA
    (by simp [cB, sgDnfBSteps, hclks]) rfl hC.2.2.2.2.2.2.1 (by
      rcases fA with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x10_A
      simp only [blockReady0, blockReady, sgDnfBSteps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, XyzzFastState.getR, SReg.toReg, BioRegs.get, x10_A,
        BitVec.add_zero]
      exact ⟨⟨by rw [hdNat]; rcases hdst with rfl | rfl <;> omega, hExD.1, hExD.2.1⟩,
        trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  obtain ⟨fB, hfBEq⟩ : ∃ s, execXyzzBlock0 sgDnfBSteps fA = s := ⟨_, rfl⟩
  rw [hfBEq] at rB
  have pcB : fB.pc = 0x09b0#32 := by
    rw [← hfBEq]
    exact execXyzzBlock0_pc sgDnfBSteps 0x099c fA pcA (by decide) (by decide)
  have hObsB : blockObs0 0x099c sgDnfBSteps fA =
      ((sgDnfIterObs (BitVec.ofNat 32 (4 * dstW)) i).drop 8).take 8 := by
    rcases fA with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x10_A
    simp only [blockObs0, blockObs, sgDnfIterObs, sgDnfBSteps, List.length_cons, List.length_nil,
      List.replicate, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
      fastOpObs, XyzzFastState.getR, SReg.toReg, BioRegs.get, x10_A, BitVec.add_zero, nsObs]
  have hdec8 : BitVec.ofNat 32 (4 - i) + 0xffffffff#32 = BitVec.ofNat 32 (4 - (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    have hff : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide +kernel
    rw [BitVec.toNat_add, hff, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hdNxt : BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * i) + 4#32 =
      BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hdNat, show (4#32 : BitVec 32).toNat = 4 from rfl, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rcases hdst with rfl | rfl <;> omega
  have hknNxt : 0x0aac#32 + BitVec.ofNat 32 (4 * i) + 4#32 =
      0x0aac#32 + BitVec.ofNat 32 (4 * (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hknNat, show (4#32 : BitVec 32).toNat = 4 from rfl, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  let k2 : BitVec 32 := if BitVec.ult x2 s1 then 1#32 else 0#32
  let s1' := s1.sshiftRight 31 + pHi + k1 + k2
  have hfB : fB.getR .x5 = t0 ∧ fB.getR .x9 = s1' ∧
      fB.getR .x8 = BitVec.ofNat 32 (4 - (i + 1)) ∧
      fB.getR .x10 = BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fB.getR .x11 = 0x0aac#32 + BitVec.ofNat 32 (4 * (i + 1)) ∧
      fB.getR .x1 = fs.getR .x1 ∧ fB.getR .x2 = fs.getR .x2 ∧
      fB.getR .x7 = fs.getR .x7 ∧ fB.getR .x26 = fs.getR .x26 ∧
      FifosEq fB fA ∧
      fB.mem = fun a => if a == BitVec.ofNat 10 (dstW + i) then x2 else fs.mem a := by
    rw [← hfBEq]
    rcases fA with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at mA
    simp only [XyzzFastState.getR, SReg.toReg,
      BioRegs.get] at x13_A x14_A x3_A x4_A x5_A x9_A x8_A x10_A x11_A x1_A x2_A x7_A x26_A
    simp only [execXyzzBlock0, execXyzzBlock, sgDnfBSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.writeMem,
      SReg.toReg, BioRegs.get, BioRegs.set, x13_A, x14_A, x3_A, x4_A, x5_A, x9_A, x8_A, x10_A,
      x11_A, x1_A, x2_A, x7_A, x26_A, BitVec.add_zero, hExD.2.2, hidxD, Nat.zero_div, Nat.add_zero,
      hdec8, hdNxt, hknNxt, mA, BitVec.ult_iff_lt, FifosEq, s1', k2]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hfBEq
  rcases hfB with ⟨x5_B, x9_B, x8_B, x10_B, x11_B, x1_B, x2_B, x7_B, x26_B, ffB, mB⟩
  have rBr := xyzzRun_step1 0x09b0 2 (.bne .x8 .x0 0xffffffd4#32) cBr fB pcB
    hC.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  let fEnd := execXyzzOp cBr (.bne .x8 .x0 0xffffffd4#32) 2 fB
  have pcEnd : fEnd.pc = if i + 1 = 4 then 0x09b2#32 else 0x0984#32 := by
    have hx8' : fB.regs.X8 = BitVec.ofNat 32 (4 - (i + 1)) := x8_B
    simp only [fEnd, execXyzzOp, pcB, hx8', XyzzFastState.getR, SReg.toReg, BioRegs.get]
    by_cases h4 : i + 1 = 4
    · simp [h4]
    · have hne : BitVec.ofNat 32 (3 - i) ≠ 0#32 := by
        intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        omega
      simp [h4, hne]
  have hfull : XyzzRun sgDnfIterPcs (sgDnfIterObs (BitVec.ofNat 32 (4 * dstW)) i) fs clks fEnd :=
    xyzzRun_cast ((rA.trans rB).trans rBr)
      (by simp only [sgDnfIterPcs, List.append_assoc])
      (by rw [hObsA, hObsB]; simp only [sgDnfIterObs, fastOpObs, nsObs, List.take_succ_cons,
            List.take_zero, List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append])
      hSplit.symm
  have hst := sgDnf_step_exact x k s1 t0 htLo htHi hsLo hsHi
  refine ⟨fEnd, s1', hfull, pcEnd, x5_B, x9_B, x8_B, x10_B, x11_B, x1_B, x2_B, x7_B, x26_B,
    hst.2.1, hst.2.2, ?_,
    ⟨ffB.1.trans ffA.1, ffB.2.1.trans ffA.2.1, ffB.2.2.1.trans ffA.2.2.1,
     ffB.2.2.2.trans ffA.2.2.2⟩,
    fun a hne => by change fB.mem a = fs.mem a; rw [mB]; simp [beq_false_of_ne hne]⟩
  change ((fB.mem (BitVec.ofNat 10 (dstW + i))).toNat : Int) + (2 ^ 32 : Int) * s1'.toInt = _
  rw [mB]
  simp only [beq_self_eq_true, ↓reduceIte]
  exact hst.1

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
  let cPre := clks.take 5
  let cLo := (clks.drop 5).take 68
  let cTl := (clks.drop 73).take 2
  let cJ := clks[75]'(by omega)
  let cHi := (clks.drop 76).take 88
  let cEp := (clks.drop 164).take 2
  let cRt := clks[166]'(by omega)
  have hSplit : clks = cPre ++ cLo ++ cTl ++ [cJ] ++ cHi ++ cEp ++ [cRt] := by
    calc clks = cPre ++ clks.drop 5 := (List.take_append_drop 5 clks).symm
      _ = cPre ++ cLo ++ clks.drop 73 := by rw [xyzz_drop_cut clks 5 68]; simp [cLo]
      _ = cPre ++ cLo ++ cTl ++ clks.drop 75 := by rw [xyzz_drop_cut clks 73 2]; simp [cTl]
      _ = cPre ++ cLo ++ cTl ++ [cJ] ++ clks.drop 76 := by
          rw [xyzz_drop_split1 clks 75 (by omega)]; simp [cJ]
      _ = cPre ++ cLo ++ cTl ++ [cJ] ++ cHi ++ clks.drop 164 := by
          rw [xyzz_drop_cut clks 76 88]; simp [cHi]
      _ = cPre ++ cLo ++ cTl ++ [cJ] ++ cHi ++ cEp ++ clks.drop 166 := by
          rw [xyzz_drop_cut clks 164 2]; simp [cEp]
      _ = _ := by
          rw [xyzz_drop_split1 clks 166 (by omega), List.drop_eq_nil_of_le (by omega),
            List.append_nil]
  have hCN := sgDeN_certs
  have hCP := sgDeP_certs
  have hknAt : ∀ j < 4, fs.mem (BitVec.ofNat 10 (683 + j)) = roConstKNLo4Words.getD j 0#32 := by
    intro j hj
    have hmem : memReadWords fs.mem 683 4 = roConstKNLo4Words := by
      rw [memReadWords_eq_fsReadWords]; exact hkn
    have hget : (memReadWords fs.mem 683 4).getD j 0#32 = roConstKNLo4Words.getD j 0#32 :=
      congrArg (fun l => l.getD j 0#32) hmem
    rw [← hget]
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
  -- 1. Pre
  have rPre := xyzzRun_block_anyClks 0x0976 sgDeNFoldPreSteps cPre fs hpc
    (by simp [cPre, sgDeNFoldPreSteps, hclks]) rfl hCN.2.2.2.2.1
    (by simp [blockReady0, blockReady, sgDeNFoldPreSteps, fastOpReady])
  obtain ⟨f1, hf1Eq⟩ : ∃ s, execXyzzBlock0 sgDeNFoldPreSteps fs = s := ⟨_, rfl⟩
  rw [hf1Eq] at rPre
  have pc1 : f1.pc = 0x0984#32 := by
    rw [← hf1Eq]
    exact execXyzzBlock0_pc sgDeNFoldPreSteps 0x0976 fs hpc (by decide) (by decide)
  have hObsPre : blockObs0 0x0976 sgDeNFoldPreSteps fs =
      pureObsDe (blockPcs 0x0976 sgDeNFoldPreSteps) := by
    simp only [blockObs0, blockObs, blockPcs, sgDeNFoldPreSteps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, pureObsDe, nsObs, List.map_cons, List.map_nil]
  have hf1 : f1.getR .x5 = t0 ∧ f1.getR .x9 = 0#32 ∧ f1.getR .x8 = 4#32 ∧
      f1.getR .x10 = BitVec.ofNat 32 (4 * dstW) ∧ f1.getR .x11 = 0x0aac#32 ∧
      f1.getR .x1 = fs.getR .x1 ∧ f1.getR .x2 = fs.getR .x2 ∧ f1.getR .x7 = t2 ∧
      f1.getR .x26 = BitVec.ofNat 32 (4 * dstW) ∧ FifosEq f1 fs ∧ f1.mem = fs.mem := by
    rw [← hf1Eq]
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx10 hx5 hx7
    simp only [execXyzzBlock0, execXyzzBlock, sgDeNFoldPreSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hx10, hx5, hx7, BitVec.zero_add, FifosEq]
    exact ⟨trivial, by decide, by decide, trivial, by decide +kernel, trivial, trivial, trivial,
      trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf1Eq
  rcases hf1 with ⟨x5_1, x9_1, x8_1, x10_1, x11_1, x1_1, x2_1, x7_1, x26_1, ff1, m1⟩
  -- 2. Low 4 limbs (`.Ldnf_lo`)
  obtain ⟨f2, s1_lo, rLo, pc2, x5_2, x9_2, _, x10_2, _, x1_2, x2_2, x7_2, x26_2,
    hsLo1, hsHi1, hValLo, ff2, hprLo⟩ :=
    sg_dnf_loop hdst 4 (by decide) (fs := f1) (clks := cLo) pc1 x5_1 x9_1 x8_1 x10_1 x11_1
      (by rw [m1]; exact hknAt) htLo htHi (by simp [cLo, hclks])
  simp only [↓reduceIte] at pc2
  -- 3. Tail + jump to `.Ldpf_l` (`a1 = 0xc, a2 = 0x4`)
  have rTl := xyzzRun_block_anyClks 0x09b2 sgDnfTailSteps cTl f2 pc2
    (by simp [cTl, sgDnfTailSteps, hclks]) rfl hCN.2.2.2.2.2.2.2.2.1
    (by simp [blockReady0, blockReady, sgDnfTailSteps, fastOpReady])
  obtain ⟨f3, hf3Eq⟩ : ∃ s, execXyzzBlock0 sgDnfTailSteps f2 = s := ⟨_, rfl⟩
  rw [hf3Eq] at rTl
  have pc3 : f3.pc = 0x09b6#32 := by
    rw [← hf3Eq]
    exact execXyzzBlock0_pc sgDnfTailSteps 0x09b2 f2 pc2 (by decide) (by decide)
  have hObsTl : blockObs0 0x09b2 sgDnfTailSteps f2 =
      pureObsDe (blockPcs 0x09b2 sgDnfTailSteps) := by
    simp only [blockObs0, blockObs, blockPcs, sgDnfTailSteps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, pureObsDe, nsObs, List.map_cons, List.map_nil]
  have rJ := xyzzRun_step1 0x09b6 2 (.jal .x0 0xffffff6c#32) cJ f3 pc3
    hCN.2.2.2.2.2.2.2.2.2 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f4, hf4Eq⟩ : ∃ s, execXyzzOp cJ (.jal .x0 0xffffff6c#32) 2 f3 = s := ⟨_, rfl⟩
  rw [hf4Eq] at rJ
  have hd4Eq : BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * 4) =
      BitVec.ofNat 32 (4 * (dstW + 4)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rcases hdst with rfl | rfl <;> omega
  have hf4 : f4.pc = 0x0922#32 ∧ f4.getR .x5 = t0 ∧ f4.getR .x9 = s1_lo ∧
      f4.getR .x10 = BitVec.ofNat 32 (4 * (dstW + 4)) ∧ f4.getR .x11 = 0xc#32 ∧
      f4.getR .x12 = 0x4#32 ∧ f4.getR .x1 = fs.getR .x1 ∧ f4.getR .x2 = fs.getR .x2 ∧
      f4.getR .x7 = t2 ∧ f4.getR .x26 = BitVec.ofNat 32 (4 * dstW) ∧
      FifosEq f4 f2 ∧ f4.mem = f2.mem := by
    rw [← hf4Eq, ← hf3Eq]
    have hx1 := x1_2.trans x1_1
    have hx2 := x2_2.trans x2_1
    have hx7 := x7_2.trans x7_1
    have hx26 := x26_2.trans x26_1
    rw [hd4Eq] at x10_2
    rcases f2 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x5_2 x9_2 x10_2 hx1 hx2 hx7 hx26
    dsimp only at pc2; subst pc_
    simp only [execXyzzOp, execXyzzBlock0, execXyzzBlock, sgDnfTailSteps, List.length_cons,
      List.length_nil, List.replicate, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg,
      BioRegs.get, BioRegs.set, x5_2, x9_2, x10_2, hx1, hx2, hx7, hx26, FifosEq]
    exact ⟨by decide +kernel, trivial, trivial, trivial, by decide, by decide, trivial, trivial,
      trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf3Eq hf4Eq
  rcases hf4 with ⟨pc4, x5_4, x9_4, x10_4, x11_4, x12_4, x1_4, x2_4, x7_4, x26_4, ff4, m4⟩
  -- 4. High 4 limbs (`.Ldpf_l` with `0xc, 0x4`)
  have hneC : ∀ j < 3, ((0xc#32 : BitVec 32) >>> (j + 1)) ≠ 0#32 := by
    intro j hj
    match j with
    | 0 | 1 | 2 => decide
  obtain ⟨f5, t1, rHi, pc5, _, x9_5, x1_5, x2_5, x7_5, x26_5, htLo1, htHi1, hValHi, ff5, hprHi⟩ :=
    sg_dpf_loop 4 (by decide) (fs := f4) (clks := cHi) pc4 x5_4 x9_4 x10_4 x11_4 x12_4
      hneC (by decide) (by rcases hdst with rfl | rfl <;> omega)
      (by rcases hdst with rfl | rfl <;> omega) htLo htHi hsLo1 (by omega)
      (by simp [cHi, hclks])
  -- 5. Shared `.Ldpf_l` epilogue + return
  have rEp := xyzzRun_block_anyClks 0x0962 sgDpfEpilSteps cEp f5 pc5
    (by simp [cEp, sgDpfEpilSteps, hclks]) rfl hCP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by simp [blockReady0, blockReady, sgDpfEpilSteps, fastOpReady])
  obtain ⟨f6, hf6Eq⟩ : ∃ s, execXyzzBlock0 sgDpfEpilSteps f5 = s := ⟨_, rfl⟩
  rw [hf6Eq] at rEp
  have pc6 : f6.pc = 0x0966#32 := by
    rw [← hf6Eq]
    exact execXyzzBlock0_pc sgDpfEpilSteps 0x0962 f5 pc5 (by decide) (by decide)
  have hObsEp : blockObs0 0x0962 sgDpfEpilSteps f5 =
      pureObsDe (blockPcs 0x0962 sgDpfEpilSteps) := by
    simp only [blockObs0, blockObs, blockPcs, sgDpfEpilSteps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, pureObsDe, nsObs, List.map_cons, List.map_nil]
  have hf6 : f6.getR .x1 = fs.getR .x1 ∧ f6.getR .x2 = fs.getR .x2 ∧
      f6.getR .x7 = t2 ∧ f6.getR .x10 = BitVec.ofNat 32 (4 * dstW) ∧ f6.getR .x5 = t1 ∧
      FifosEq f6 f5 ∧ f6.mem = f5.mem := by
    rw [← hf6Eq]
    have hr1 := x1_5.trans x1_4
    have hr2 := x2_5.trans x2_4
    have hr7 := x7_5.trans x7_4
    have hr26 := x26_5.trans x26_4
    rcases f5 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hr1 hr2 hr7 hr26 x9_5
    simp only [execXyzzBlock0, execXyzzBlock, sgDpfEpilSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hr1, hr2, hr7, hr26, x9_5, BitVec.zero_add, FifosEq]
    exact ⟨trivial, trivial, trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩,
      trivial⟩
  clear hf6Eq
  rcases hf6 with ⟨x1_6, x2_6, x7_6, x10_6, x5_6, ff6, m6⟩
  have rRt := xyzzRun_jr_eq (r := .x7) (tgt := t2) (clk := cRt) pc6 x7_6 hret
    hCP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hObsHiEq : (List.range 4).flatMap (fun i =>
      sgDpfIterObs (BitVec.ofNat 32 (4 * (dstW + 4)) + BitVec.ofNat 32 (4 * i))) =
      (List.range 4).flatMap (fun i =>
        sgDpfIterObs (BitVec.ofNat 32 (4 * dstW) + BitVec.ofNat 32 (4 * (4 + i)))) := by
    apply flatMap_congr_de
    intro j hj
    simp only [List.mem_range] at hj
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rcases hdst with rfl | rfl <;> omega
  have hfull : XyzzRun sgDeNFoldPcs (sgDeNFoldObs (BitVec.ofNat 32 (4 * dstW))) fs clks
      { f6 with pc := t2 } :=
    xyzzRun_cast ((((((rPre.trans rLo).trans rTl).trans rJ).trans rHi).trans rEp).trans rRt)
      (by simp only [sgDeNFoldPcs, List.append_assoc])
      (by rw [hObsPre, hObsTl, hObsHiEq, hObsEp]
          simp only [sgDeNFoldObs, fastOpObs, nsObs, List.append_assoc, List.cons_append,
            List.nil_append])
      hSplit.symm
  -- Combine low 4 + high 4 limbs!
  have hValAll : (xyzzWordsVal (memReadWords f6.mem dstW 8) : Int) + (2 ^ 256 : Int) * t1.toInt =
      (xyzzWordsVal (memReadWords fs.mem dstW 8) : Int) +
        t0.toInt * ((2 ^ 256 : Int) - (n256 : Int)) := by
    have hSplit8 : ∀ m : BitVec 10 → BitVec 32,
        memReadWords m dstW 8 = memReadWords m dstW 4 ++ memReadWords m (dstW + 4) 4 := fun m => by
      simp [memReadWords]
    have hLoSame : memReadWords f5.mem dstW 4 = memReadWords f2.mem dstW 4 :=
      memReadWords_congr fun j hj => by
        rw [hprHi _ (by rw [BitVec.toNat_ofNat]; rcases hdst with rfl | rfl <;> omega), m4]
    have hHiPre : memReadWords f4.mem (dstW + 4) 4 = memReadWords fs.mem (dstW + 4) 4 :=
      memReadWords_congr fun j hj => by
        rw [m4, hprLo _ (by rw [BitVec.toNat_ofNat]; rcases hdst with rfl | rfl <;> omega), m1]
    have hKN : memReadWords fs.mem 683 4 = roConstKNLo4Words := by
      rw [memReadWords_eq_fsReadWords]; exact hkn
    rw [m6, hSplit8 f5.mem, hSplit8 fs.mem, xyzzWordsVal_append, xyzzWordsVal_append,
      memReadWords_length, memReadWords_length, hLoSame]
    rw [m1, hKN] at hValLo
    rw [hHiPre] at hValHi
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_add, Int.natCast_mul]
    have h128 : ((2 ^ (32 * 4) : Nat) : Int) = (2 ^ 128 : Int) := rfl
    rw [h128, ← n256_compl_split]
    grobner
  have hPresAll : MemPresOutside dstW (dstW + 8) f6.mem fs.mem := by
    rw [m6]
    have h1 := hprHi.mono (lo := dstW) (hi := dstW + 8) (by omega) (by omega)
    have h2 := hprLo.mono (lo := dstW) (hi := dstW + 8) (by omega) (by omega)
    rw [m4] at h1
    rw [m1] at h2
    exact h1.trans h2
  exact ⟨{ f6 with pc := t2 }, t1, hfull, rfl, x1_6, x2_6, x10_6, x5_6, htLo1, htHi1, hValAll,
    ⟨ff6.1.trans (ff5.1.trans (ff4.1.trans (ff2.1.trans ff1.1))),
     ff6.2.1.trans (ff5.2.1.trans (ff4.2.1.trans (ff2.2.1.trans ff1.2.1))),
     ff6.2.2.1.trans (ff5.2.2.1.trans (ff4.2.2.1.trans (ff2.2.2.1.trans ff1.2.2.1))),
     ff6.2.2.2.trans (ff5.2.2.2.trans (ff4.2.2.2.trans (ff2.2.2.2.trans ff1.2.2.2)))⟩,
    hPresAll⟩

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
  let cJ1 := clks[0]'(by omega)
  let cMac := (clks.drop 1).take 190
  let cJ2 := clks[191]'(by omega)
  let cF1 := (clks.drop 192).take 167
  let cJ3 := clks[359]'(by omega)
  let cF2 := (clks.drop 360).take 167
  let cRt := clks[527]'(by omega)
  have hSplit : clks = [cJ1] ++ cMac ++ [cJ2] ++ cF1 ++ [cJ3] ++ cF2 ++ [cRt] := by
    calc clks = [cJ1] ++ clks.drop 1 := by
          have h0 := xyzz_drop_split1 clks 0 (by omega); simpa [cJ1] using h0
      _ = [cJ1] ++ cMac ++ clks.drop 191 := by rw [xyzz_drop_cut clks 1 190]; simp [cMac]
      _ = [cJ1] ++ cMac ++ [cJ2] ++ clks.drop 192 := by
          rw [xyzz_drop_split1 clks 191 (by omega)]; simp [cJ2]
      _ = [cJ1] ++ cMac ++ [cJ2] ++ cF1 ++ clks.drop 359 := by
          rw [xyzz_drop_cut clks 192 167]; simp [cF1]
      _ = [cJ1] ++ cMac ++ [cJ2] ++ cF1 ++ [cJ3] ++ clks.drop 360 := by
          rw [xyzz_drop_split1 clks 359 (by omega)]; simp [cJ3]
      _ = [cJ1] ++ cMac ++ [cJ2] ++ cF1 ++ [cJ3] ++ cF2 ++ clks.drop 527 := by
          rw [xyzz_drop_cut clks 360 167]; simp [cF2]
      _ = _ := by
          rw [xyzz_drop_split1 clks 527 (by omega), List.drop_eq_nil_of_le (by omega),
            List.append_nil]
  have hC := sgDeN_certs
  have rJ1 := xyzzRun_step1 0x0968 4 (.jal .x7 0xffffff84#32) cJ1 fs hpc
    hC.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f1, hf1Eq⟩ : ∃ s, execXyzzOp cJ1 (.jal .x7 0xffffff84#32) 4 fs = s := ⟨_, rfl⟩
  rw [hf1Eq] at rJ1
  have hf1 : f1.pc = 0x08ec#32 ∧ f1.getR .x7 = 0x096c#32 ∧ f1.getR .x1 = ra ∧
      f1.getR .x2 = 0x0eec#32 ∧ f1.getR .x10 = BitVec.ofNat 32 (4 * dstW) ∧
      f1.getR .x8 = u ∧ f1.getR .x9 = v ∧ FifosEq f1 fs ∧ f1.mem = fs.mem := by
    rw [← hf1Eq]
    rcases fs with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp hra hx10 hx8 hx9
    dsimp only at hpc; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hsp, hra, hx10, hx8, hx9, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf1Eq
  rcases hf1 with ⟨pc1, x7_1, x1_1, x2_1, x10_1, x8_1, x9_1, ff1, m1⟩
  obtain ⟨f2, t0, rMac, pc2, x1_2, x2_2, x10_2, x5_2, ht0Lo, ht0Hi, hMac, ff2, hpr2⟩ :=
    xyzz_de_mac_spec (fs := f1) (clks := cMac) pc1 x2_1 x10_1 x8_1 x9_1 x7_1 hdst huv
      (validRetPc_of_check sgDeRetPcs_ok (by simp)) (by simp [cMac, hclks])
  have rJ2 := xyzzRun_step1 0x096c 4 (.jal .x7 0xa#32) cJ2 f2 pc2
    hC.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f3, hf3Eq⟩ : ∃ s, execXyzzOp cJ2 (.jal .x7 0xa#32) 4 f2 = s := ⟨_, rfl⟩
  rw [hf3Eq] at rJ2
  have hf3 : f3.pc = 0x0976#32 ∧ f3.getR .x7 = 0x0970#32 ∧ f3.getR .x1 = ra ∧
      f3.getR .x2 = 0x0eec#32 ∧ f3.getR .x10 = BitVec.ofNat 32 (4 * dstW) ∧
      f3.getR .x5 = t0 ∧ FifosEq f3 f2 ∧ f3.mem = f2.mem := by
    rw [← hf3Eq]
    have hx1 := x1_2.trans x1_1
    rcases f2 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx1 x2_2 x10_2 x5_2
    dsimp only at pc2; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hx1, x2_2, x10_2, x5_2, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf3Eq
  rcases hf3 with ⟨pc3, x7_3, x1_3, x2_3, x10_3, x5_3, ff3, m3⟩
  have hkn3 : fsReadWords f3 683 4 = roConstKNLo4Words := by
    rw [← memReadWords_eq_fsReadWords]
    rw [memReadWords_congr fun j hj => by
      rw [m3, hpr2 _ (by rw [BitVec.toNat_ofNat]; rcases hdst with rfl | rfl <;> omega), m1]]
    rw [memReadWords_eq_fsReadWords]; exact hkn
  obtain ⟨f4, t1, rF1, pc4, x1_4, x2_4, x10_4, x5_4, ht1Lo, ht1Hi, hF1, ff4, hpr4⟩ :=
    xyzz_de_n_fold_spec (fs := f3) (clks := cF1) pc3 x10_3 x5_3 x7_3 hkn3 hdst ht0Lo ht0Hi
      (validRetPc_of_check sgDeRetPcs_ok (by simp)) (by simp [cF1, hclks])
  have rJ3 := xyzzRun_step1 0x0970 4 (.jal .x7 0x6#32) cJ3 f4 pc4
    hC.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f5, hf5Eq⟩ : ∃ s, execXyzzOp cJ3 (.jal .x7 0x6#32) 4 f4 = s := ⟨_, rfl⟩
  rw [hf5Eq] at rJ3
  have hf5 : f5.pc = 0x0976#32 ∧ f5.getR .x7 = 0x0974#32 ∧ f5.getR .x1 = ra ∧
      f5.getR .x2 = 0x0eec#32 ∧ f5.getR .x10 = BitVec.ofNat 32 (4 * dstW) ∧
      f5.getR .x5 = t1 ∧ FifosEq f5 f4 ∧ f5.mem = f4.mem := by
    rw [← hf5Eq]
    have hx1 := x1_4.trans x1_3
    have hx2 := x2_4.trans x2_3
    rcases f4 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx1 hx2 x10_4 x5_4
    dsimp only at pc4; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hx1, hx2, x10_4, x5_4, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf5Eq
  rcases hf5 with ⟨pc5, x7_5, x1_5, x2_5, x10_5, x5_5, ff5, m5⟩
  have hkn5 : fsReadWords f5 683 4 = roConstKNLo4Words := by
    rw [← memReadWords_eq_fsReadWords]
    rw [memReadWords_congr fun j hj => by
      rw [m5, hpr4 _ (by rw [BitVec.toNat_ofNat]; rcases hdst with rfl | rfl <;> omega),
        m3, hpr2 _ (by rw [BitVec.toNat_ofNat]; rcases hdst with rfl | rfl <;> omega), m1]]
    rw [memReadWords_eq_fsReadWords]; exact hkn
  obtain ⟨f6, t2, rF2, pc6, x1_6, x2_6, _, _, _, _, hF2, ff6, hpr6⟩ :=
    xyzz_de_n_fold_spec (fs := f5) (clks := cF2) pc5 x10_5 x5_5 x7_5 hkn5 hdst
      (by omega) (by omega)
      (validRetPc_of_check sgDeRetPcs_ok (by simp)) (by simp [cF2, hclks])
  have rRt := xyzzRun_jr_eq (r := .x1) (tgt := ra) (clk := cRt) pc6 (x1_6.trans x1_5) hret
    hC.2.2.2.1
  have hfull : XyzzRun sgUpdateDeNPcs (sgUpdateDeNObs (BitVec.ofNat 32 (4 * dstW)) 0x0eec#32)
      fs clks { f6 with pc := ra } :=
    xyzzRun_cast ((((((rJ1.trans rMac).trans rJ2).trans rF1).trans rJ3).trans rF2).trans rRt)
      (by simp only [sgUpdateDeNPcs, List.append_assoc])
      (by simp only [sgUpdateDeNObs, fastOpObs, nsObs, List.append_assoc, List.cons_append,
            List.nil_append])
      hSplit.symm
  rw [m1] at hMac
  rw [m3] at hF1
  rw [m5] at hF2
  have hDbl := sgDe_double_fold_exact n256 (by decide) (by decide)
    (by
      have := xyzzWordsVal_lt (memReadWords f2.mem dstW 8); rw [memReadWords_length] at this
      exact this)
    (by
      have := xyzzWordsVal_lt (memReadWords f4.mem dstW 8); rw [memReadWords_length] at this
      exact this)
    (by
      have := xyzzWordsVal_lt (memReadWords f6.mem dstW 8); rw [memReadWords_length] at this
      exact this)
    ht0Lo ht0Hi hF1 hF2
  refine ⟨{ f6 with pc := ra }, hfull, rfl, x1_6.trans x1_5, x2_6.trans x2_5, ?_,
    ⟨ff6.1.trans (ff5.1.trans (ff4.1.trans (ff3.1.trans (ff2.1.trans ff1.1)))),
     ff6.2.1.trans (ff5.2.1.trans (ff4.2.1.trans (ff3.2.1.trans (ff2.2.1.trans ff1.2.1)))),
     ff6.2.2.1.trans (ff5.2.2.1.trans (ff4.2.2.1.trans (ff3.2.2.1.trans
       (ff2.2.2.1.trans ff1.2.2.1)))),
     ff6.2.2.2.trans (ff5.2.2.2.trans (ff4.2.2.2.trans (ff3.2.2.2.trans
       (ff2.2.2.2.trans ff1.2.2.2))))⟩,
    (by rw [m5] at hpr6; rw [m3] at hpr4; rw [m1] at hpr2
        exact hpr6.trans (hpr4.trans hpr2))⟩
  change (xyzzWordsVal (memReadWords f6.mem dstW 8) : Int) % (n256 : Int) = _
  rw [hDbl.2, hMac]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
