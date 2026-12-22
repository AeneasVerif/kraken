/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CurveProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Tier1MemProof

/-!
# Phase-2B Tier 3B Base: Ed25519 Width-5 NAF (`non_adjacent_form(5)`) & Table Algebra
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519NafBase`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` RV32IMAC machine-code proofs directly over `Boot0Steps` on `bao1x-boot0.img`:

1. `bao1xBoot0_scalar_naf5_correct` & `bao1xBoot0_scalar_naf5_canonical`
   (`0x6001_1882..0x6001_19ba`, 95 insns, **100% ZERO ASSUMPTIONS**):
   proves digit validity (`d_i = 0` or odd `-15 ≤ d_i ≤ 15`, discharging the ONLY panic edge
   `0x6001_3804 → 0x6000_ddec` in `verify_raw`) AND exact reconstruction
   `∑_{i=0}^{255} d_i * 2^i = leBytesToNat s`.
2. Public specs & Edwards odd-multiple algebra (`edOddMul`, `edPointAdd_scale_pm1_left`,
   `nafEntryAt`, `CompletedAsExtWideContract`) for `Boot0Ed25519NafProof`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

public section

/-! ## 1. Public Specifications & Pure NAF / Edwards Table Algebra -/

@[expose] def PC_SCALAR_NAF5 : BitVec 32 := 0x6001_1882#32
@[expose] def PC_NAF_TABLE5_FROM : BitVec 32 := 0x6001_19ba#32

/-- Signed two's-complement `i8` value of a byte (`-128 .. 127`). -/
@[expose] def i8Val (b : UInt8) : Int := b.toBitVec.toInt

/-- Width-5 NAF digit validity: either `0`, or odd in `[-15, 15]`. -/
@[expose] def naf5ValidDigit (b : UInt8) : Prop :=
  i8Val b = 0 ∨ (i8Val b % 2 ≠ 0 ∧ -15 ≤ i8Val b ∧ i8Val b ≤ 15)

/-- Prefix value `∑_{j=0}^{n-1} i8Val (naf j) * 2^j`. -/
@[expose] def nafSumPrefix (naf : Nat → UInt8) : Nat → Int
  | 0 => 0
  | n + 1 => nafSumPrefix naf n + i8Val (naf n) * (2 : Int) ^ n

/-- Full 256-digit signed NAF value `∑_{j=0}^{255} i8Val (naf j) * 2^j`. -/
@[expose] def nafSum (naf : Nat → UInt8) : Int := nafSumPrefix naf 256

/-- Pack a byte array into little-endian 32-bit words. -/
@[expose] def leBytesToWord (b : Nat → UInt8) (i : Nat) : BitVec 32 :=
  BitVec.ofNat 32
    ((b (4 * i)).toNat + (b (4 * i + 1)).toNat * 256 +
     (b (4 * i + 2)).toNat * 65536 + (b (4 * i + 3)).toNat * 16777216)

/-- Odd-multiple chain `[P, 3P, 5P, 7P, 9P, 11P, 13P, 15P]` via `P + 2P + 2P + ...`. -/
@[expose] def edOddMul (P : ExtPoint) : Nat → ExtPoint
  | 0 => P
  | j + 1 => edPointAdd (edPointDouble P) (edOddMul P j)

/-- Extract the `k`-th 10-limb field element (`0..3` = `YpX, YmX, Z, T2d`) of entry `j < 8`
from a flat 320-word `NafLookupTable5` buffer. -/
@[expose] def nafEntryAt (w : Nat → BitVec 32) (j k : Nat) : Nat → BitVec 32 :=
  fun i => w (40 * j + 10 * k + i)

/-- Wide-input `CompletedPoint::as_extended` contract (`0x6001_0f6a`) accepting unreduced limb
bounds `(2^26, 2^27, 3*2^26, 2^26)` produced by `ProjectivePoint::double` and
`EdwardsPoint::add(ProjectiveNielsPoint)`. -/
structure CompletedAsExtWideContract (env : MmioEnv 32) where
  stackWords : Nat
  hPos : 0 < stackWords
  sound : ∀ (st : MmioState 32) (frame : Mem 32 → Prop)
      (spBase pOut pIn : BitVec 32) (stackW o0 o1 o2 o3 xW yW zW tW : Nat → BitVec 32)
      (ra : BitVec 32),
    st.mach.pc = pc64 PC_COMPLETED_AS_EXT →
    st.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * stackWords) →
    st.mach.data.regs.get .a0 = pOut → st.mach.data.regs.get .a1 = pIn →
    st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
    (CryptoRegionV2.word spBase stackWords stackW).Valid →
    ExtPointValid pOut → ExtPointValid pIn →
    Fe2625Bnd (2 ^ 26) xW → Fe2625Bnd (2 ^ 27) yW →
    Fe2625Bnd (3 * 2 ^ 26) zW → Fe2625Bnd (2 ^ 26) tW →
    (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase stackWords stackW).asSep ⋆
      ExtPointRegion pOut o0 o1 o2 o3 ⋆ ExtPointRegion pIn xW yW zW tW ⋆ frame) →
    ∃ (k : Nat) (st' : MmioState 32) (stackW' exW eyW ezW etW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * stackWords) ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase stackWords stackW').asSep ⋆
        ExtPointRegion pOut exW eyW ezW etW ⋆ ExtPointRegion pIn xW yW zW tW ⋆ frame) ∧
      feVal exW % p25519 = feMul (feVal xW) (feVal tW) ∧
      feVal eyW % p25519 = feMul (feVal yW) (feVal zW) ∧
      feVal ezW % p25519 = feMul (feVal zW) (feVal tW) ∧
      feVal etW % p25519 = feMul (feVal xW) (feVal yW) ∧
      Fe2625Bnd (2 ^ 26) exW ∧ Fe2625Bnd (2 ^ 26) eyW ∧
      Fe2625Bnd (2 ^ 26) ezW ∧ Fe2625Bnd (2 ^ 26) etW

/-- Any nonzero valid width-5 NAF digit has table index `(|d| - 1) / 2 < 8` (discharges the
ONLY panic edge `0x6001_3804 → 0x6000_ddec` in `verify_raw`). -/
theorem naf5ValidDigit_index_lt_8 {b : UInt8} (h : naf5ValidDigit b) (hne : i8Val b ≠ 0) :
    ((i8Val b).natAbs - 1) / 2 < 8 ∧ (i8Val b).natAbs % 2 = 1 ∧ 1 ≤ (i8Val b).natAbs := by
  rcases h with h0 | ⟨hodd, hlo, hhi⟩
  · exact absurd h0 hne
  · have hPos : 1 ≤ (i8Val b).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne)
    have hLe15 : (i8Val b).natAbs ≤ 15 := by
      cases hz : i8Val b with
      | ofNat n => rw [hz] at hhi; exact Int.ofNat_le.mp hhi
      | negSucc n =>
        rw [hz] at hlo
        exact Int.ofNat_le.mp (Int.neg_le_neg hlo)
    have hOddN : (i8Val b).natAbs % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one (i8Val b).natAbs with h0 | h1
      · exact absurd (Int.emod_eq_zero_of_dvd (Int.ofNat_dvd_left.mpr (Nat.dvd_of_mod_eq_zero h0)))
          hodd
      · exact h1
    exact ⟨Nat.div_lt_of_lt_mul (Nat.lt_of_le_of_lt (Nat.sub_le _ 1)
      (Nat.lt_of_le_of_lt hLe15 (by decide))), hOddN, hPos⟩

theorem edL_lt_pow255 : edL < 2 ^ 255 := by decide
theorem edOddMul_onCurve {P : ExtPoint} (hP : P.OnCurve) : ∀ j, (edOddMul P j).OnCurve
  | 0 => hP | j + 1 => edPointAdd_onCurve (edPointDouble_onCurve hP) (edOddMul_onCurve hP j)
theorem edOddMul_zero (P : ExtPoint) : edOddMul P 0 = P := rfl
theorem edOddMul_succ (P : ExtPoint) (j : Nat) :
    edOddMul P (j + 1) = edPointAdd (edPointDouble P) (edOddMul P j) := rfl

/-! ### Pure Word/Byte & Bit-Extraction Lemmas -/

private theorem nat_mul_add_lt {a b k m : Nat} (ha : a < k) (hb : b < m) : a + k * b < k * m := by
  have h1 : a + k * b < k + k * b := Nat.add_lt_add_right ha (k * b)
  have h2 : k + k * b = k * (b + 1) := by rw [Nat.mul_succ, Nat.add_comm]
  exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_left k hb)

private theorem nat_lt3_cases {n : Nat} (h : n < 3) : n = 0 ∨ n = 1 ∨ n = 2 := by
  match n with
  | 0 => exact Or.inl rfl | 1 => exact Or.inr (Or.inl rfl) | 2 => exact Or.inr (Or.inr rfl)
  | _ + 3 => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 _))
private theorem nat_lt4_cases {n : Nat} (h : n < 4) : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by
  match n with
  | 0 => exact Or.inl rfl | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl)) | 3 => exact Or.inr (Or.inr (Or.inr rfl))
  | _ + 4 => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 4 _))
private theorem nat_lt5_cases {n : Nat} (h : n < 5) : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by
  match n with
  | 0 => exact Or.inl rfl | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl)) | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | _ + 5 => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 5 _))

private theorem byte4_horner (b0 b1 b2 b3 : Nat) :
    b0 + b1 * 256 + b2 * 65536 + b3 * 16777216 =
      b0 + 256 * (b1 + 256 * (b2 + 256 * b3)) := by
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc,
      Nat.add_assoc, Nat.add_assoc, Nat.mul_comm b1 256, Nat.mul_comm b2 65536,
      Nat.mul_comm b3 16777216]

private theorem int_toBytes4_leBytesToWord (b : Nat → UInt8) (i : Nat) :
    Int.toBytes 4 (leBytesToWord b i).toInt =
      [b (4 * i), b (4 * i + 1), b (4 * i + 2), b (4 * i + 3)] := by
  have hb0 : (b (4 * i)).toNat < 256 := (b (4 * i)).toBitVec.isLt
  have hb1 : (b (4 * i + 1)).toNat < 256 := (b (4 * i + 1)).toBitVec.isLt
  have hb2 : (b (4 * i + 2)).toNat < 256 := (b (4 * i + 2)).toBitVec.isLt
  have hb3 : (b (4 * i + 3)).toNat < 256 := (b (4 * i + 3)).toBitVec.isLt
  have hPackLt : (b (4 * i)).toNat + 256 * ((b (4 * i + 1)).toNat +
      256 * ((b (4 * i + 2)).toNat + 256 * (b (4 * i + 3)).toNat)) < 2 ^ 32 :=
    nat_mul_add_lt hb0 (nat_mul_add_lt hb1 (nat_mul_add_lt hb2 hb3))
  have hToNat : (leBytesToWord b i).toNat =
      (b (4 * i)).toNat + 256 * ((b (4 * i + 1)).toNat +
      256 * ((b (4 * i + 2)).toNat + 256 * (b (4 * i + 3)).toNat)) := by
    unfold leBytesToWord; rw [byte4_horner, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hPackLt]
  let v3 : Int := if (b (4 * i + 3)).toNat < 128 then (b (4 * i + 3)).toNat
                  else ((b (4 * i + 3)).toNat : Int) - 256
  have hToInt : (leBytesToWord b i).toInt =
      (b (4 * i)).toNat + 256 * ((b (4 * i + 1)).toNat +
      256 * ((b (4 * i + 2)).toNat + 256 * v3)) := by
    rw [BitVec.toInt_eq_toNat_cond, hToNat]; dsimp only [v3]
    by_cases h128 : (b (4 * i + 3)).toNat < 128
    · have hLt : 2 * ((b (4 * i)).toNat + 256 * ((b (4 * i + 1)).toNat +
          256 * ((b (4 * i + 2)).toNat + 256 * (b (4 * i + 3)).toNat))) < 2 ^ 32 :=
        Nat.mul_lt_mul_of_pos_left
          (nat_mul_add_lt hb0 (nat_mul_add_lt hb1 (nat_mul_add_lt hb2 h128))) (by decide)
      simp only [h128, hLt, ↓reduceIte, Int.natCast_add, Int.natCast_mul]; rfl
    · have hGe31 : 2 ^ 31 ≤ (b (4 * i)).toNat + 256 * ((b (4 * i + 1)).toNat +
          256 * ((b (4 * i + 2)).toNat + 256 * (b (4 * i + 3)).toNat)) :=
        Nat.le_trans (Nat.mul_le_mul_left 256 (Nat.mul_le_mul_left 256
          (Nat.mul_le_mul_left 256 (Nat.le_of_not_lt h128))))
          (Nat.le_trans (Nat.mul_le_mul_left 256 (Nat.mul_le_mul_left 256 (Nat.le_add_left _ _)))
            (Nat.le_trans (Nat.mul_le_mul_left 256 (Nat.le_add_left _ _)) (Nat.le_add_left _ _)))
      have hGe : ¬ (2 * ((b (4 * i)).toNat + 256 * ((b (4 * i + 1)).toNat +
          256 * ((b (4 * i + 2)).toNat + 256 * (b (4 * i + 3)).toNat))) < 2 ^ 32) :=
        Nat.not_lt.mpr (Nat.mul_le_mul_left 2 hGe31)
      simp only [h128, hGe, ↓reduceIte, Int.natCast_add, Int.natCast_mul]
      rw [show ((2 ^ 32 : Nat) : Int) = 256 * (256 * (256 * 256)) by decide,
          show ((256 : Nat) : Int) = 256 from rfl, Int.add_sub_assoc, ← Int.mul_sub,
          Int.add_sub_assoc, ← Int.mul_sub, Int.add_sub_assoc, ← Int.mul_sub]
  have hG := fun (a : Nat) (q : Int) (ha : a < 256) =>
    (⟨by rw [Int.add_mul_emod_self_left, show (256 : Int) = ((256 : Nat) : Int) from rfl,
            ← Int.natCast_emod, Nat.mod_eq_of_lt ha],
     by rw [Int.add_mul_ediv_left _ _ (by decide), show (256 : Int) = ((256 : Nat) : Int) from rfl,
            ← Int.natCast_ediv, Nat.div_eq_of_lt ha, Int.natCast_zero, Int.zero_add]⟩ :
      ((a : Int) + 256 * q) % 256 = (a : Int) ∧ ((a : Int) + 256 * q) / 256 = q)
  have hMk : ∀ (x : UInt8) (t : Int), t % 256 = (x.toNat : Int) →
      UInt8.ofNat (t % 256).toNat = x := fun x t ht => by
    rw [ht, Int.toNat_natCast]; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change x.toNat % 256 = x.toNat; exact Nat.mod_eq_of_lt x.toBitVec.isLt
  have h0 := hG (b (4 * i)).toNat
    ((b (4 * i + 1)).toNat + 256 * ((b (4 * i + 2)).toNat + 256 * v3)) hb0
  have h1 := hG (b (4 * i + 1)).toNat ((b (4 * i + 2)).toNat + 256 * v3) hb1
  have h2 := hG (b (4 * i + 2)).toNat v3 hb2
  have h3 : v3 % 256 = ((b (4 * i + 3)).toNat : Int) := by
    dsimp only [v3]; by_cases h128 : (b (4 * i + 3)).toNat < 128
    · simp only [h128, ↓reduceIte]
      rw [show (256 : Int) = ((256 : Nat) : Int) from rfl, ← Int.natCast_emod, Nat.mod_eq_of_lt hb3]
    · simp only [h128, ↓reduceIte, Int.sub_emod_right]
      rw [show (256 : Int) = ((256 : Nat) : Int) from rfl, ← Int.natCast_emod, Nat.mod_eq_of_lt hb3]
  rw [hToInt]; dsimp only [Int.toBytes, Int.take]; simp only [List.cons.injEq, and_true]
  exact ⟨hMk _ _ h0.1, by rw [h0.2]; exact hMk _ _ h1.1,
    by rw [h0.2, h1.2]; exact hMk _ _ h2.1, by rw [h0.2, h1.2, h2.2]; exact hMk _ _ h3⟩

theorem wordRegionV2_leBytesToWord_eq_byte (base : BitVec 32) (nWords : Nat)
    (b : Nat → UInt8) :
    (CryptoRegionV2.word base nWords (leBytesToWord b)).asSep =
      (CryptoRegionV2.byte base (4 * nWords) b).asSep := by
  unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes CryptoRegionV2.base; dsimp only
  congr 2
  induction nWords with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih,
        int_toBytes4_leBytesToWord, Nat.mul_succ, List.range_add, List.map_append]
    simp only [List.range, List.range.loop, List.map, Nat.add_zero]

private theorem leBytesToWord_zero : leBytesToWord (fun _ => 0) = fun _ => 0#32 := by
  funext i; unfold leBytesToWord; simp only [UInt8.toNat_zero, Nat.zero_mul, Nat.add_zero]

private theorem leBytesToNat_map_range (b : Nat → UInt8) (n : Nat) :
    leBytesToNat ((List.range n).map b) < 2 ^ (8 * n) := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, leBytesToNat_append]
    simp only [List.length_map, List.length_range, leBytesToNat, Nat.mul_zero, Nat.add_zero]
    rw [Nat.mul_succ, Nat.pow_add]
    exact nat_mul_add_lt ih (b n).toBitVec.isLt

private theorem leBytesToNat_map_range_div_word (b : Nat → UInt8) (m i : Nat) (hi : i < m) :
    (leBytesToNat ((List.range (4 * m)).map b) / 2 ^ (32 * i)) % 2 ^ 32 =
      (leBytesToWord b i).toNat := by
  have hSp : 4 * m = 4 * i + (4 + 4 * (m - i - 1)) := by
    have h1 : i + (1 + (m - i - 1)) = m := by
      rw [← Nat.add_assoc, Nat.sub_sub, Nat.add_sub_cancel' hi]
    conv => lhs; rw [← h1, Nat.mul_add, Nat.mul_add, Nat.mul_one]
  rw [hSp, List.range_add, List.map_append, leBytesToNat_append]
  rw [List.range_add, List.map_append, List.map_append, leBytesToNat_append]
  simp only [List.length_map, List.length_range]
  have h84 : 8 * (4 * i) = 32 * i := by rw [← Nat.mul_assoc]
  have hLo : leBytesToNat ((List.range (4 * i)).map b) < 2 ^ (32 * i) :=
    h84 ▸ leBytesToNat_map_range b (4 * i)
  rw [h84, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hLo, Nat.zero_add, show 8 * 4 = 32 by decide,
      Nat.add_mul_mod_self_left]
  have hMid : leBytesToNat (List.map b (List.map (fun x => 4 * i + x) (List.range 4))) =
      (leBytesToWord b i).toNat := by
    have hb0 : (b (4 * i)).toNat < 256 := (b (4 * i)).toBitVec.isLt
    have hb1 : (b (4 * i + 1)).toNat < 256 := (b (4 * i + 1)).toBitVec.isLt
    have hb2 : (b (4 * i + 2)).toNat < 256 := (b (4 * i + 2)).toBitVec.isLt
    have hb3 : (b (4 * i + 3)).toNat < 256 := (b (4 * i + 3)).toBitVec.isLt
    unfold leBytesToWord
    rw [byte4_horner, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (nat_mul_add_lt hb0 (nat_mul_add_lt hb1 (nat_mul_add_lt hb2 hb3)))]
    simp only [List.range, List.range.loop, List.map, leBytesToNat, Nat.add_zero, Nat.mul_zero]
  rw [hMid, Nat.mod_eq_of_lt (leBytesToWord b i).isLt]

private theorem testBit_div_pow_mod_pow (n s w k : Nat) (hk : k < w) :
    ((n / 2 ^ s) % 2 ^ w).testBit k = n.testBit (s + k) := by
  rw [Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and, Nat.testBit_div_two_pow,
      Nat.add_comm]

private theorem bitvec32_getLsbD_31 (k : Nat) :
    (31#32 : BitVec 32).getLsbD k = decide (k < 5) := by
  by_cases h5 : k < 5
  · rw [decide_eq_true h5]
    rcases nat_lt5_cases h5 with rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [decide_eq_false h5, BitVec.getLsbD_ofNat]
    have hPow : 32 ≤ 2 ^ k := Nat.le_trans (by decide : 32 ≤ 2 ^ 5)
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h5))
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 31 < 32) hPow), Bool.and_false]

private theorem testBit_mod32_ge5 (n k : Nat) (hk : ¬ k < 5) :
    (n % 32).testBit k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt n (by decide : 0 < 32))
    (Nat.le_trans (by decide : 32 ≤ 2 ^ 5)
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk))))

private theorem naf_win_lt32 (sNat u64Idx bitIdx : Nat) (lo hi : BitVec 32)
    (hB : bitIdx < 32)
    (hLo : lo.toNat = (sNat / 2 ^ (64 * u64Idx)) % 2 ^ 32)
    (hHi : hi.toNat = (sNat / 2 ^ (64 * u64Idx + 32)) % 2 ^ 32) :
    let pos := 64 * u64Idx + bitIdx
    let s1 := BitVec.ofNat 32 bitIdx
    let s0 := s1 ^^^ (-1 : Int64).toBitVec.setWidth 32
    let a1 := lo.ushiftRight ((BitVec.ofNat 32 pos).toNat % 32)
    let a4 := ((hi <<< 1) <<< (s0.toNat % 32)) ||| a1
    a4 &&& (31 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 ((sNat / 2 ^ pos) % 32) := by
  intro pos s1 s0 a1 a4
  have hB31 : bitIdx ≤ 31 := Nat.le_of_lt_succ hB
  have hPosMod : (BitVec.ofNat 32 pos).toNat % 32 = bitIdx := by
    rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd pos (by decide)]
    dsimp only [pos]
    rw [show 64 * u64Idx = 32 * (2 * u64Idx) by rw [← Nat.mul_assoc], Nat.mul_add_mod,
        Nat.mod_eq_of_lt hB]
  have hS0Mod : s0.toNat % 32 = 31 - bitIdx := by
    have hXorNot : s0 = ~~~s1 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      dsimp only [s0]
      rw [show (-1 : Int64).toBitVec.setWidth 32 = BitVec.allOnes 32 from rfl,
          BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, BitVec.getLsbD_not,
          decide_eq_true hk, Bool.xor_true, Bool.true_and]
    rw [hXorNot, BitVec.toNat_not]
    have hs1 : s1.toNat = bitIdx := by
      dsimp only [s1]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hB (by decide : 32 < 2 ^ 32))]
    rw [hs1, show (2 ^ 32 - 1 : Nat) = 32 * (2 ^ 27 - 1) + 31 by decide,
        Nat.add_sub_assoc hB31, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le 31 bitIdx) (by decide))]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [show (31 : Int64).toBitVec.setWidth 32 = 31#32 from rfl,
      BitVec.getLsbD_and, bitvec32_getLsbD_31, BitVec.getLsbD_ofNat, decide_eq_true hk,
      Bool.true_and]
  by_cases hk5 : k < 5
  · rw [decide_eq_true hk5, Bool.and_true, testBit_div_pow_mod_pow _ _ 5 k hk5]
    dsimp only [a4, a1]
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft,
        show lo.ushiftRight ((BitVec.ofNat 32 pos).toNat % 32) =
          lo >>> ((BitVec.ofNat 32 pos).toNat % 32) from rfl,
        BitVec.getLsbD_ushiftRight, hPosMod, hS0Mod]
    by_cases hlt : bitIdx + k < 32
    · have hHiZ : (decide (k < 32) && !decide (k < 31 - bitIdx) &&
          (decide (k - (31 - bitIdx) < 32) && !decide (k - (31 - bitIdx) < 1) &&
            hi.getLsbD (k - (31 - bitIdx) - 1))) = false := by
        by_cases h1 : k < 31 - bitIdx
        · simp only [h1, decide_true, Bool.not_true, Bool.and_false, Bool.false_and]
        · have hLe : k ≤ 31 - bitIdx :=
            Nat.le_sub_of_add_le' (Nat.add_comm k bitIdx ▸ Nat.le_pred_of_lt hlt)
          have h0 : k - (31 - bitIdx) = 0 := Nat.sub_eq_zero_of_le hLe
          rw [h0]; simp only [Nat.zero_lt_one, decide_true, Bool.not_true, Bool.and_false,
            Bool.false_and]
      rw [hHiZ, Bool.false_or]
      change lo.toNat.testBit (bitIdx + k) = sNat.testBit (pos + k)
      rw [hLo, testBit_div_pow_mod_pow _ _ 32 _ hlt]; congr 1; dsimp only [pos]; rw [Nat.add_assoc]
    · have hGe32 : 32 ≤ bitIdx + k := Nat.le_of_not_lt hlt
      have hGt : 31 - bitIdx < k := by
        have h1 : 31 < bitIdx + k := Nat.lt_of_lt_of_le (by decide) hGe32
        have h2 : bitIdx + (31 - bitIdx) = 31 := Nat.add_sub_of_le hB31
        exact Nat.lt_of_add_lt_add_left (h2.symm ▸ h1)
      have hGe1 : ¬ (k < 31 - bitIdx) := Nat.not_lt.mpr (Nat.le_of_lt hGt)
      have hGe2 : ¬ (k - (31 - bitIdx) < 1) := Nat.not_lt.mpr (Nat.sub_pos_of_lt hGt)
      have hLoZero : lo.getLsbD (bitIdx + k) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lo.isLt
          (Nat.pow_le_pow_right (by decide) hGe32))
      have hSub32 : k - (31 - bitIdx) < 32 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk
      simp only [hGe1, hGe2, decide_false, Bool.not_false, Bool.true_and, hk,
        hSub32, decide_true, hLoZero, Bool.or_false]
      have hIdx : k - (31 - bitIdx) - 1 < 32 := Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hSub32
      change hi.toNat.testBit (k - (31 - bitIdx) - 1) = sNat.testBit (pos + k)
      rw [hHi, testBit_div_pow_mod_pow _ _ 32 _ hIdx]; congr 1; dsimp only [pos]
      rw [Nat.add_assoc, Nat.add_assoc]; congr 1
      have hAdd : 32 + (k - (31 - bitIdx) - 1) = 31 + (k - (31 - bitIdx)) := by
        rw [show (32 : Nat) = 31 + 1 from rfl, Nat.add_assoc, Nat.add_comm 1,
            Nat.sub_add_cancel (Nat.sub_pos_of_lt hGt)]
      rw [hAdd]; conv => lhs; arg 1; rw [← Nat.add_sub_of_le hB31]
      rw [Nat.add_assoc, Nat.add_sub_cancel' (Nat.le_of_lt hGt)]
  · rw [decide_eq_false hk5, Bool.and_false, testBit_mod32_ge5 _ _ hk5]

private theorem naf_win_32_59 (sNat u64Idx bitIdx : Nat) (hi : BitVec 32)
    (hLo : 32 ≤ bitIdx) (hHiB : bitIdx < 59)
    (hHi : hi.toNat = (sNat / 2 ^ (64 * u64Idx + 32)) % 2 ^ 32) :
    let pos := 64 * u64Idx + bitIdx
    let s1 := BitVec.ofNat 32 bitIdx
    (hi.ushiftRight (s1.toNat % 32)) &&& (31 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 ((sNat / 2 ^ pos) % 32) := by
  intro pos s1
  have hS1 : s1.toNat % 32 = bitIdx - 32 := by
    dsimp only [s1]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hHiB (by decide : 59 < 2 ^ 32)),
        Nat.mod_eq_sub_mod hLo,
        Nat.mod_eq_of_lt (Nat.sub_lt_left_of_lt_add hLo (Nat.lt_trans hHiB (by decide)))]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [show (31 : Int64).toBitVec.setWidth 32 = 31#32 from rfl,
      BitVec.getLsbD_and, bitvec32_getLsbD_31, BitVec.getLsbD_ofNat, decide_eq_true hk,
      Bool.true_and]
  by_cases hk5 : k < 5
  · rw [decide_eq_true hk5, Bool.and_true, testBit_div_pow_mod_pow _ _ 5 k hk5,
        show hi.ushiftRight (s1.toNat % 32) = hi >>> (s1.toNat % 32) from rfl,
        BitVec.getLsbD_ushiftRight, hS1]
    have hlt : bitIdx - 32 + k < 32 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add
        (Nat.sub_lt_left_of_lt_add hLo (show bitIdx < 32 + 27 from hHiB)) hk5) (by decide)
    change hi.toNat.testBit (bitIdx - 32 + k) = sNat.testBit (pos + k)
    rw [hHi, testBit_div_pow_mod_pow _ _ 32 _ hlt]; congr 1; dsimp only [pos]
    rw [Nat.add_assoc, ← Nat.add_assoc 32, Nat.add_sub_of_le hLo, Nat.add_assoc]
  · rw [decide_eq_false hk5, Bool.and_false, testBit_mod32_ge5 _ _ hk5]

private theorem nat_59_63_cases {n : Nat} (h1 : 59 ≤ n) (h2 : n < 64) :
    n = 59 ∨ n = 60 ∨ n = 61 ∨ n = 62 ∨ n = 63 := by
  have hd : n - 59 < 5 := Nat.sub_lt_left_of_lt_add h1 h2
  have heq : 59 + (n - 59) = n := Nat.add_sub_of_le h1
  rcases nat_lt5_cases hd with h | h | h | h | h <;> rw [h] at heq <;> subst heq
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private theorem naf_win_ge59 (sNat u64Idx bitIdx : Nat) (hi nxt : BitVec 32)
    (hLo : 59 ≤ bitIdx) (hHiB : bitIdx < 64)
    (hHi : hi.toNat = (sNat / 2 ^ (64 * u64Idx + 32)) % 2 ^ 32)
    (hNxt : nxt.toNat = (sNat / 2 ^ (64 * u64Idx + 64)) % 2 ^ 32) :
    let pos := 64 * u64Idx + bitIdx
    let s1 := BitVec.ofNat 32 bitIdx
    let s0 := (32#32 - s1).sshiftRight 31
    let a5 := 0#32 - s1
    let a4 := (hi.ushiftRight (s1.toNat % 32)) ||| ((nxt <<< (a5.toNat % 32)) &&& s0)
    a4 &&& (31 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 ((sNat / 2 ^ pos) % 32) := by
  intro pos s1 s0 a5 a4
  have h32 : 32 ≤ bitIdx := Nat.le_trans (by decide) hLo
  have hS1 : s1.toNat % 32 = bitIdx - 32 := by
    dsimp only [s1]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hHiB (by decide : 64 < 2 ^ 32)),
        Nat.mod_eq_sub_mod h32, Nat.mod_eq_of_lt (Nat.sub_lt_left_of_lt_add h32 hHiB)]
  have hMask : s0 = BitVec.allOnes 32 := by
    dsimp only [s0, s1]
    rcases nat_59_63_cases hLo hHiB with rfl | rfl | rfl | rfl | rfl <;> decide
  have hA5 : a5.toNat % 32 = 64 - bitIdx := by
    dsimp only [a5, s1]
    rcases nat_59_63_cases hLo hHiB with rfl | rfl | rfl | rfl | rfl <;> decide
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [show (31 : Int64).toBitVec.setWidth 32 = 31#32 from rfl,
      BitVec.getLsbD_and, bitvec32_getLsbD_31, BitVec.getLsbD_ofNat, decide_eq_true hk,
      Bool.true_and]
  by_cases hk5 : k < 5
  · rw [decide_eq_true hk5, Bool.and_true, testBit_div_pow_mod_pow _ _ 5 k hk5]
    dsimp only [a4]
    rw [hMask, BitVec.and_allOnes, BitVec.getLsbD_or,
        show hi.ushiftRight (s1.toNat % 32) = hi >>> (s1.toNat % 32) from rfl,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hS1, hA5]
    have hSum64 : bitIdx + (64 - bitIdx) = 64 := Nat.add_sub_of_le (Nat.le_of_lt hHiB)
    by_cases hlt : bitIdx - 32 + k < 32
    · have hB64 : bitIdx + k < 64 := by
        have := Nat.add_lt_add_left hlt 32
        rwa [← Nat.add_assoc, Nat.add_sub_of_le h32] at this
      have hLt : k < 64 - bitIdx := Nat.lt_of_add_lt_add_left (hSum64.symm ▸ hB64)
      simp only [hLt, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]
      change hi.toNat.testBit (bitIdx - 32 + k) = sNat.testBit (pos + k)
      rw [hHi, testBit_div_pow_mod_pow _ _ 32 _ hlt]; congr 1; dsimp only [pos]
      rw [Nat.add_assoc, ← Nat.add_assoc 32, Nat.add_sub_of_le h32, Nat.add_assoc]
    · have hGe32 : 32 ≤ bitIdx - 32 + k := Nat.le_of_not_lt hlt
      have hGe64 : 64 ≤ bitIdx + k := by
        have := Nat.add_le_add_left hGe32 32
        rwa [← Nat.add_assoc, Nat.add_sub_of_le h32] at this
      have hLe : 64 - bitIdx ≤ k := Nat.le_of_add_le_add_left (hSum64.symm ▸ hGe64)
      have hNlt : ¬ (k < 64 - bitIdx) := Nat.not_lt.mpr hLe
      have hHiZero : hi.getLsbD (bitIdx - 32 + k) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hi.isLt
          (Nat.pow_le_pow_right (by decide) hGe32))
      simp only [hNlt, decide_false, Bool.not_false, Bool.true_and, hk, decide_true,
        hHiZero, Bool.false_or]
      have hIdx : k - (64 - bitIdx) < 32 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk
      change nxt.toNat.testBit (k - (64 - bitIdx)) = sNat.testBit (pos + k)
      rw [hNxt, testBit_div_pow_mod_pow _ _ 32 _ hIdx]; congr 1; dsimp only [pos]
      rw [Nat.add_assoc, Nat.add_assoc]; congr 1
      conv => lhs; arg 1; rw [← hSum64]
      rw [Nat.add_assoc, Nat.add_sub_cancel' hLe]
  · rw [decide_eq_false hk5, Bool.and_false, testBit_mod32_ge5 _ _ hk5]

/-- Exact algebraic verification of the RV32 odd-digit & carry block (`0x6001_1952..0x6001_196e`)
for all `w < 32`, `c ≤ 1` with `(w + c) % 2 = 1`. -/
private theorem naf_odd_block (w c : Nat) (hw : w < 32) (hc : c ≤ 1) (hOdd : (w + c) % 2 = 1) :
    let a4 := BitVec.ofNat 32 w
    let a1_0 := a4 + BitVec.ofNat 32 c
    let c1 := if a1_0.ult a4 then 1#32 else 0#32
    let c2 := c1 + 0#32
    let ge16 := (if a1_0.ult ((16 : Int64).toBitVec.setWidth 32) then 1#32 else 0#32) ^^^
      (1 : Int64).toBitVec.setWidth 32
    let nc := (if (0#32 : BitVec 32).ult c2 then 1#32 else 0#32) ||| ge16
    let a1_1 := a1_0 + ((0#32 - nc) &&& (224 : Int64).toBitVec.setWidth 32)
    let dByte := UInt8.ofBitVec (a1_1.setWidth 8)
    let cNat := if w + c < 16 then 0 else 1
    nc = BitVec.ofNat 32 cNat ∧
    i8Val dByte = (if w + c < 16 then (w + c : Int) else (w + c : Int) - 32) ∧
    (i8Val dByte % 2 ≠ 0 ∧ -15 ≤ i8Val dByte ∧ i8Val dByte ≤ 15) := by
  intro a4 a1_0 c1 c2 ge16 nc a1_1 dByte cNat
  have hLe32 : w + c ≤ 32 := Nat.add_le_add (Nat.le_of_lt_succ hw) hc
  have hNe32 : w + c ≠ 32 := fun h => by rw [h] at hOdd; cases hOdd
  have hLt32 : w + c < 32 := Nat.lt_of_le_of_ne hLe32 hNe32
  have hA1 : a1_0 = BitVec.ofNat 32 (w + c) := by dsimp only [a1_0, a4]; rw [← BitVec.ofNat_add]
  have hA1Nat : a1_0.toNat = w + c := by
    rw [hA1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hLt32 (by decide : 32 < 2 ^ 32))]
  have hA4Nat : a4.toNat = w := by
    dsimp only [a4]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hw (by decide))]
  have hNoOv : a1_0.ult a4 = false := by
    change decide (a1_0.toNat < a4.toNat) = false
    rw [hA1Nat, hA4Nat, decide_eq_false_iff_not]; exact Nat.not_lt.mpr (Nat.le_add_right w c)
  have hC1 : c1 = 0#32 := by dsimp only [c1]; rw [hNoOv]; rfl
  have hC2 : c2 = 0#32 := by dsimp only [c2]; rw [hC1]; rfl
  have hUlt16 : a1_0.ult ((16 : Int64).toBitVec.setWidth 32) = decide (w + c < 16) := by
    change decide (a1_0.toNat < ((16 : Int64).toBitVec.setWidth 32).toNat) = decide (w + c < 16)
    rw [hA1Nat]; rfl
  have hI8 : ∀ n : Nat, n < 256 →
      i8Val (UInt8.ofBitVec ((BitVec.ofNat 32 n).setWidth 8)) =
        if n < 128 then (n : Int) else (n : Int) - 256 := fun n hn => by
    have hEq : (UInt8.ofBitVec ((BitVec.ofNat 32 n).setWidth 8)).toBitVec = BitVec.ofNat 8 n := by
      apply BitVec.eq_of_toNat_eq
      change ((BitVec.ofNat 32 n).setWidth 8).toNat = (BitVec.ofNat 8 n).toNat
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide : 256 < 2 ^ 32)), Nat.mod_eq_of_lt hn]
    unfold i8Val; rw [hEq, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    by_cases h128 : n < 128
    · have h2 : 2 * n < 2 ^ 8 := Nat.mul_lt_mul_of_pos_left h128 (by decide)
      simp only [h128, h2, ↓reduceIte]
    · simp only [h128, Nat.not_lt.mpr (Nat.mul_le_mul_left 2 (Nat.le_of_not_lt h128)), ↓reduceIte]
      rfl
  have hOddI : ((w + c : Nat) : Int) % 2 ≠ 0 := by
    rw [show (2 : Int) = ((2 : Nat) : Int) from rfl, ← Int.natCast_emod, hOdd]; decide
  by_cases h16 : w + c < 16
  · have hGe : ge16 = 0#32 := by dsimp only [ge16]; rw [hUlt16, decide_eq_true h16]; decide
    have hNc : nc = 0#32 := by dsimp only [nc]; rw [hC2, hGe]; decide
    have hA11 : a1_1 = BitVec.ofNat 32 (w + c) := by
      dsimp only [a1_1]; rw [hNc, hA1]
      rw [show (0#32 - 0#32) &&& (224 : Int64).toBitVec.setWidth 32 = 0#32 by decide,
          BitVec.add_zero]
    have hVal : i8Val dByte = (w + c : Int) := by
      dsimp only [dByte]
      rw [hA11, hI8 (w + c) (Nat.lt_trans h16 (by decide))]
      simp only [Nat.lt_trans h16 (by decide : 16 < 128), ↓reduceIte, Int.natCast_add]
    have hCn : cNat = 0 := by dsimp only [cNat]; simp only [h16, ↓reduceIte]
    rw [hCn, hNc, hVal]; simp only [h16, ↓reduceIte]
    exact ⟨trivial, trivial, Int.natCast_add w c ▸ hOddI,
      Int.le_trans (by decide : (-15 : Int) ≤ 0) (Int.natCast_nonneg _),
      Int.natCast_add w c ▸ Int.ofNat_le.mpr (Nat.le_of_lt_succ h16)⟩
  · have hGe : ge16 = 1#32 := by dsimp only [ge16]; rw [hUlt16, decide_eq_false h16]; decide
    have hNc : nc = 1#32 := by dsimp only [nc]; rw [hC2, hGe]; decide
    have hA11 : a1_1 = BitVec.ofNat 32 (w + c + 224) := by
      dsimp only [a1_1]; rw [hNc, hA1]
      rw [show (0#32 - 1#32) &&& (224 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 224 by decide,
          ← BitVec.ofNat_add]
    have hLt256 : w + c + 224 < 256 := Nat.add_lt_add_right hLt32 224
    have hGe128 : ¬ (w + c + 224 < 128) :=
      Nat.not_lt.mpr (Nat.le_trans (by decide : 128 ≤ 224) (Nat.le_add_left 224 _))
    have hVal : i8Val dByte = (w + c : Int) - 32 := by
      dsimp only [dByte]; rw [hA11, hI8 (w + c + 224) hLt256]
      simp only [hGe128, ↓reduceIte, Int.natCast_add]
      rw [Int.add_sub_assoc]; rfl
    have hCn : cNat = 1 := by dsimp only [cNat]; simp only [h16, ↓reduceIte]
    have hNe16 : w + c ≠ 16 := fun h => by rw [h] at hOdd; cases hOdd
    have hGe17 : (17 : Int) ≤ ((w + c : Nat) : Int) :=
      Int.ofNat_le.mpr (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h16) (Ne.symm hNe16))
    have hLe31 : ((w + c : Nat) : Int) ≤ 31 := Int.ofNat_le.mpr (Nat.le_of_lt_succ hLt32)
    have hOddS : ((w + c : Nat) - 32 : Int) % 2 ≠ 0 := by
      rw [show (32 : Int) = 2 * 16 by decide, Int.sub_eq_add_neg, ← Int.mul_neg,
          Int.add_mul_emod_self_left]; exact hOddI
    rw [hCn, hNc, hVal]; simp only [h16, ↓reduceIte]
    exact ⟨trivial, trivial, Int.natCast_add w c ▸ hOddS,
      Int.natCast_add w c ▸ Int.le_trans (by decide : (-15 : Int) ≤ 17 - 32)
        (Int.sub_le_sub_right hGe17 32),
      Int.natCast_add w c ▸ Int.le_trans (Int.sub_le_sub_right hLe31 32)
        (by decide : (31 - 32 : Int) ≤ 15)⟩

private theorem nafSumPrefix_congr {f g : Nat → UInt8} :
    ∀ n, (∀ j < n, f j = g j) → nafSumPrefix f n = nafSumPrefix g n
  | 0, _ => rfl
  | n + 1, h => by
    dsimp only [nafSumPrefix]
    rw [nafSumPrefix_congr n (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

private theorem nafSumPrefix_zeros {f : Nat → UInt8} (k : Nat) :
    ∀ m, (∀ j, k ≤ j → j < k + m → f j = 0) → nafSumPrefix f (k + m) = nafSumPrefix f k
  | 0, _ => rfl
  | m + 1, h => by
    rw [← Nat.add_assoc, nafSumPrefix,
        nafSumPrefix_zeros k m (fun j h1 h2 => h j h1 (Nat.lt_succ_of_lt h2)),
        h (k + m) (Nat.le_add_right k m) (Nat.lt_succ_self _)]
    change _ + (0 : Int) * _ = _
    rw [Int.zero_mul, Int.add_zero]

/-- Exact left `-1`-scaling invariance of `edPointAdd`: `(-1) · P1 + Q = P1 + Q` coordinatewise! -/
theorem edPointAdd_scale_pm1_left (P1 P1' Q : ExtPoint)
    (hX : P1'.X % p25519 = feMul (p25519 - 1) P1.X)
    (hY : P1'.Y % p25519 = feMul (p25519 - 1) P1.Y)
    (hZ : P1'.Z % p25519 = feMul (p25519 - 1) P1.Z)
    (hT : P1'.T % p25519 = feMul (p25519 - 1) P1.T) :
    edPointAdd P1' Q = edPointAdd P1 Q := by
  have hXm := hX.trans (feMul_mod_p _ _).symm; have hYm := hY.trans (feMul_mod_p _ _).symm
  have hZm := hZ.trans (feMul_mod_p _ _).symm; have hTm := hT.trans (feMul_mod_p _ _).symm
  have hp := p25519_pos
  have hSubLt : ∀ {x : Nat}, x ≠ 0 → x < p25519 → p25519 - x < p25519 :=
    fun hx _ => Nat.sub_lt hp (Nat.pos_of_ne_zero hx)
  have hPm1 : ∀ x : Nat, feMul (p25519 - 1) x = (p25519 - x % p25519) % p25519 := by
    intro x; unfold feMul
    have hx := Nat.mod_lt x hp
    rw [Nat.mul_mod, Nat.mod_eq_of_lt (Nat.sub_lt hp (by decide))]
    by_cases h0 : x % p25519 = 0
    · rw [h0, Nat.mul_zero, Nat.sub_zero, Nat.zero_mod, Nat.mod_self]
    · have h1 : 0 < x % p25519 := Nat.pos_of_ne_zero h0
      have hL : (p25519 - 1) * (x % p25519) + (x % p25519) = p25519 * (x % p25519) := by
        rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp)]
      have hR : (x % p25519 - 1) * p25519 + (p25519 - x % p25519) + (x % p25519) =
          p25519 * (x % p25519) := by
        rw [Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hx),
            Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ h1),
            Nat.mul_comm]
      rw [Nat.add_right_cancel (hL.trans hR.symm), Nat.mul_add_mod_self_right]
  have hSubPm1 : ∀ a b : Nat,
      feSub (feMul (p25519 - 1) a) (feMul (p25519 - 1) b) = feMul (p25519 - 1) (feSub a b) := by
    intro a b; rw [hPm1, hPm1, hPm1]; unfold feSub
    have ha := Nat.mod_lt a hp; have hb := Nat.mod_lt b hp
    have hFeMod : ∀ x y : Nat, (x + p25519 - y % p25519) % p25519 =
        (x % p25519 + (p25519 - y % p25519)) % p25519 := by
      intro x y
      conv => rhs; rw [Nat.add_mod, Nat.mod_mod]
      rw [Nat.add_sub_assoc (Nat.le_of_lt (Nat.mod_lt y hp)), Nat.add_mod]
    rw [hFeMod, hFeMod, Nat.mod_mod, Nat.mod_mod]
    by_cases ha0 : a % p25519 = 0 <;> by_cases hb0 : b % p25519 = 0
    · simp only [ha0, hb0, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.zero_mod]
    · simp only [ha0, Nat.sub_zero, Nat.mod_self, Nat.zero_add,
        Nat.mod_eq_of_lt (hSubLt hb0 hb), Nat.sub_sub_self (Nat.le_of_lt hb),
        Nat.mod_eq_of_lt hb]
    · simp only [hb0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (hSubLt ha0 ha),
        Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    · rw [Nat.mod_eq_of_lt (hSubLt ha0 ha), Nat.mod_eq_of_lt (hSubLt hb0 hb),
          Nat.sub_sub_self (Nat.le_of_lt hb)]
      by_cases hab : a % p25519 = b % p25519
      · rw [hab, Nat.add_sub_of_le (Nat.le_of_lt hb), Nat.sub_add_cancel (Nat.le_of_lt hb),
            Nat.mod_self, Nat.zero_mod, Nat.sub_zero, Nat.mod_self]
      · by_cases hlt : a % p25519 < b % p25519
        · have hSumLt : a % p25519 + (p25519 - b % p25519) < p25519 := by
            rw [← Nat.add_sub_assoc (Nat.le_of_lt hb)]
            exact Nat.sub_lt_left_of_lt_add (Nat.le_trans (Nat.le_of_lt hb) (Nat.le_add_left _ _))
              (Nat.add_lt_add_right hlt p25519)
          have hSumNe : a % p25519 + (p25519 - b % p25519) ≠ 0 :=
            Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero ha0) (Nat.le_add_right _ _))
          have hDiffLt : b % p25519 - a % p25519 < p25519 :=
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb
          have h2 : p25519 - a % p25519 + b % p25519 = p25519 + (b % p25519 - a % p25519) := by
            rw [← Nat.sub_add_comm (Nat.le_of_lt ha), Nat.add_sub_assoc (Nat.le_of_lt hlt)]
          rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt hDiffLt, Nat.mod_mod,
              Nat.mod_eq_of_lt hSumLt, Nat.mod_eq_of_lt (hSubLt hSumNe hSumLt), ← Nat.sub_sub]
          have hStep : p25519 - a % p25519 - (p25519 - b % p25519) = b % p25519 - a % p25519 := by
            have hGe : p25519 - b % p25519 ≤ p25519 - a % p25519 :=
              Nat.sub_le_sub_left (Nat.le_of_lt hlt) p25519
            apply Nat.add_right_cancel (m := p25519 - b % p25519)
            rw [Nat.sub_add_cancel hGe, ← Nat.sub_add_comm (Nat.le_of_lt hlt),
                Nat.add_sub_of_le (Nat.le_of_lt hb)]
          exact hStep.symm
        · have hGt : b % p25519 < a % p25519 :=
            Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hab)
          have h1 : a % p25519 + (p25519 - b % p25519) = p25519 + (a % p25519 - b % p25519) := by
            rw [Nat.add_comm (a % p25519), ← Nat.sub_add_comm (Nat.le_of_lt hb),
                Nat.add_sub_assoc (Nat.le_of_lt hGt)]
          have hDiffLt : a % p25519 - b % p25519 < p25519 :=
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
          have hDiffNe : a % p25519 - b % p25519 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hGt)
          have hLhsEq : p25519 - a % p25519 + b % p25519 =
              p25519 - (a % p25519 - b % p25519) := by
            apply Nat.add_right_cancel (m := a % p25519 - b % p25519)
            rw [Nat.sub_add_cancel (Nat.le_of_lt hDiffLt), Nat.add_assoc,
                Nat.add_sub_of_le (Nat.le_of_lt hGt), Nat.sub_add_cancel (Nat.le_of_lt ha)]
          rw [h1, Nat.add_mod_left, Nat.mod_mod, Nat.mod_eq_of_lt hDiffLt, hLhsEq,
              Nat.mod_eq_of_lt (hSubLt hDiffNe hDiffLt)]
  have hAddPm1 : ∀ a b : Nat,
      feAdd (feMul (p25519 - 1) a) (feMul (p25519 - 1) b) = feMul (p25519 - 1) (feAdd a b) := by
    intro a b; unfold feAdd feMul
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_add, Nat.mul_mod_mod]
  have hMulPm1L : ∀ a b : Nat, feMul (feMul (p25519 - 1) a) b = feMul (p25519 - 1) (feMul a b) := by
    intro a b; unfold feMul; rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  have hMulPm1R : ∀ a b : Nat, feMul a (feMul (p25519 - 1) b) = feMul (p25519 - 1) (feMul a b) := by
    intro a b; rw [show feMul a (feMul (p25519 - 1) b) = feMul (feMul (p25519 - 1) b) a by
      unfold feMul; rw [Nat.mul_comm], hMulPm1L]; unfold feMul; rw [Nat.mul_comm b a]
  have hPm1Sq : ∀ a b : Nat,
      feMul (feMul (p25519 - 1) a) (feMul (p25519 - 1) b) = feMul a b := by
    intro a b; rw [hMulPm1L, hMulPm1R]
    have h1 : feMul (p25519 - 1) (feMul (p25519 - 1) (feMul a b)) = feMul a b := by
      rw [hPm1, hPm1]
      have hm := Nat.mod_lt (a * b) hp
      change (p25519 - (p25519 - (a * b % p25519) % p25519) % p25519 % p25519) % p25519 =
        a * b % p25519
      rw [Nat.mod_mod, Nat.mod_mod]
      by_cases h0 : a * b % p25519 = 0
      · simp only [h0, Nat.sub_zero, Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (hSubLt h0 hm), Nat.sub_sub_self (Nat.le_of_lt hm),
            Nat.mod_eq_of_lt hm]
    exact h1
  unfold edPointAdd
  have hA : feMul (feSub P1'.Y P1'.X) (feSub Q.Y Q.X) =
      feMul (p25519 - 1) (feMul (feSub P1.Y P1.X) (feSub Q.Y Q.X)) := by
    rw [feSub_mod_congr hYm hXm, hSubPm1, hMulPm1L]
  have hB : feMul (feAdd P1'.Y P1'.X) (feAdd Q.Y Q.X) =
      feMul (p25519 - 1) (feMul (feAdd P1.Y P1.X) (feAdd Q.Y Q.X)) := by
    rw [feAdd_mod_congr hYm hXm, hAddPm1, hMulPm1L]
  have hC : feMul (feMul ed2D P1'.T) Q.T =
      feMul (p25519 - 1) (feMul (feMul ed2D P1.T) Q.T) := by
    rw [feMul_mod_congr rfl hTm, hMulPm1R, hMulPm1L]
  have hD : feAdd (feMul P1'.Z Q.Z) (feMul P1'.Z Q.Z) =
      feMul (p25519 - 1) (feAdd (feMul P1.Z Q.Z) (feMul P1.Z Q.Z)) := by
    rw [feMul_mod_congr hZm rfl, hMulPm1L, hAddPm1]
  dsimp only; rw [hA, hB, hC, hD, hSubPm1, hSubPm1, hAddPm1, hAddPm1,
                  hPm1Sq, hPm1Sq, hPm1Sq, hPm1Sq]

/-! ## 2. Low-Level Branch, Dynamic Memory, & Stack-Frame Combinators -/

private theorem sep_assoc_mem {A B C : Mem 32 → Prop} : (A ⋆ B ⋆ C) = (A ⋆ (B ⋆ C)) :=
  Std.ExtHashMap.sep_assoc A B C

private theorem sep_ab_c_to_b_ac {A B C : Mem 32 → Prop} : (A ⋆ B ⋆ C) = (B ⋆ (A ⋆ C)) := by
  rw [sep_assoc_mem, Std.ExtHashMap.sep_comm_l]
private theorem sep_pull2 {A B R : Mem 32 → Prop} : (A ⋆ (B ⋆ R)) = (B ⋆ (A ⋆ R)) :=
  Std.ExtHashMap.sep_comm_l A B R
private theorem sep_pull3 {A B C R : Mem 32 → Prop} :
    (A ⋆ (B ⋆ (C ⋆ R))) = (C ⋆ (A ⋆ (B ⋆ R))) := by rw [sep_pull2 (A := B), sep_pull2]
private theorem sep_pull4 {A B C D R : Mem 32 → Prop} :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) = (D ⋆ (A ⋆ (B ⋆ (C ⋆ R)))) := by rw [sep_pull3 (A := B), sep_pull2]
private theorem sep_pull5 {A B C D E R : Mem 32 → Prop} :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R))))) = (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ R))))) := by
  rw [sep_pull4 (A := B), sep_pull2]
private theorem sep_pull6 {A B C D E F R : Mem 32 → Prop} :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ R)))))) = (F ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R)))))) := by
  rw [sep_pull5 (A := B), sep_pull2]
private theorem sep_push3 {A B C R : Mem 32 → Prop} :
    (A ⋆ (B ⋆ (C ⋆ R))) = (B ⋆ (C ⋆ (A ⋆ R))) := sep_pull3.symm
private theorem sep_push4 {A B C D R : Mem 32 → Prop} :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) = (B ⋆ (C ⋆ (D ⋆ (A ⋆ R)))) := sep_pull4.symm
private theorem sep_push5 {A B C D E R : Mem 32 → Prop} :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R))))) = (B ⋆ (C ⋆ (D ⋆ (E ⋆ (A ⋆ R))))) := sep_pull5.symm

private theorem boot0Step_blt (env : MmioEnv 32) {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {rs1 rs2 : Reg} {imm : Int64} (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.BLT rs1 rs2 (.int64 imm)⟩))
    (hAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0) :
    let nextPc := if (st.mach.data.regs.get rs1).slt (st.mach.data.regs.get rs2)
      then pc + imm.toBitVec.setWidth 32 else pc + BitVec.ofNat 32 sz
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 nextPc ∧
      st'.mach.data.regs = st.mach.data.regs ∧ st'.mach.data.dmem = st.mach.data.dmem := by
  refine ⟨mkNextState env st st.mach.data.regs st.mach.data.dmem
    (if (st.mach.data.regs.get rs1).slt (st.mach.data.regs.get rs2)
     then pc + imm.toBitVec.setWidth 32 else pc + BitVec.ofNat 32 sz) st.mmioLog,
    ?_, rfl, rfl, rfl, rfl⟩
  apply boot0Step_of_eval hPc hDec; intro uCause
  unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
  dsimp only [Config.bits, Config.ialign, bao1xCfg]
  by_cases hCmp : (st.mach.data.regs.get rs1).slt (st.mach.data.regs.get rs2) = true
  · simp only [hCmp, ↓reduceIte]; rw [pc64_add_int64]; simp only [hAl, ↓reduceIte]; rfl
  · simp only [hCmp, Bool.false_eq_true, ↓reduceIte]; rw [pc64_add_nat]; rfl
private theorem regsV2_get_set_same_naf (cr : CryptoRegsV2) (r : Reg) (v : RVal) (hx : r ≠ .x0) :
    (cr.set r v).get r = v := by
  rw [CryptoRegsV2.get_set, ite_eq_left_iff]; intro h; exact absurd ⟨rfl, hx⟩ h
private theorem regsV2_get_set_ne_naf (cr : CryptoRegsV2) {r1 r2 : Reg} (v : RVal)
    (hne : r1 ≠ r2) : (cr.set r1 v).get r2 = cr.get r2 := by
  rw [CryptoRegsV2.get_set, ite_eq_right_iff]; intro h; exact absurd h.1 hne
private theorem memV2_withSet0_naf {α : Type} (m : CryptoMemV2) (r : CryptoRegionV2)
    (k : CryptoMemV2 → α) : m.withSet 0 r k = k (m.set 0 r) := by cases m; rfl

private theorem boot0Step_lw_word (env : MmioEnv 32) {st : MmioState 32}
    {pc pBase off : BitVec 32} {sz nW : Nat} {rd base : Reg} {imm : Int64}
    {w : Nat → BitVec 32} {fr : Mem 32 → Prop}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.LW rd ⟨base, .int64 imm⟩⟩))
    (hBx : base ≠ .x0) (hRx : rd ≠ .x0)
    (hBase : st.mach.data.regs.get base = pBase + off)
    (hAl : (off + imm.toBitVec.setWidth 32).toNat % 4 = 0)
    (hLe : (off + imm.toBitVec.setWidth 32).toNat + 4 ≤ 4 * nW)
    (hV : (CryptoRegionV2.word pBase nW w).Valid)
    (hM : st.mach.data.dmem =⋆ (CryptoRegionV2.word pBase nW w).asSep ⋆ fr) :
    ∃ st', Boot0Steps env 1 st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs.get rd = w ((off + imm.toBitVec.setWidth 32).toNat / 4) ∧
      (∀ r : Reg, r ≠ rd → st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.word pBase nW w).asSep ⋆ fr) := by
  let m0 : CryptoMemV2 := ⟨.word pBase nW w, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st.mach.data.regs [(base, .ptr 0 pBase off)]
  let r1 := r0.set rd (.val (w ((off + imm.toBitVec.setWidth 32).toNat / 4)))
  have hChk : boot0CheckTrace [(pc, sz, .LW rd ⟨base, .int64 imm⟩)] := ⟨hDec, trivial⟩
  have hAg0 : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    exact ⟨hBx, hBase, rfl⟩
  have hCond : (((off + imm.toBitVec.setWidth 32).toNat % 4 == 0) &&
      Nat.ble ((off + imm.toBitVec.setWidth 32).toNat + 4) (4 * nW)) = true := by
    rw [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq]; exact ⟨hAl, hLe⟩
  have hOp : cryptoSymOpV2 sz (.LW rd ⟨base, .int64 imm⟩) ⟨pc, r0, m0⟩ =
      some ⟨pc + BitVec.ofNat 32 sz, r1, m0⟩ := by
    unfold cryptoSymOpV2 cryptoSymAluV2 cryptoSymMemV2; dsimp only [m0]
    rw [show r0.get base = .ptr 0 pBase off from regsV2_get_set_same_naf _ _ _ hBx]
    simp only [CryptoMemV2.get, hCond, ↓reduceIte, CryptoRegsV2.withSet_eq]; rfl
  have hTr : cryptoSymTraceV2 [(pc, sz, .LW rd ⟨base, .int64 imm⟩)] ⟨pc, r0, m0⟩ =
      some ⟨pc + BitVec.ofNat 32 sz, r1, m0⟩ := by
    unfold cryptoSymTraceV2; simp only [beq_self_eq_true, ↓reduceIte, hOp]; rfl
  obtain ⟨st1, hB, hL, hPc1, hAg1, hM1⟩ := cryptoSymTraceV2_sound env
    [(pc, sz, .LW rd ⟨base, .int64 imm⟩)] hChk
    ⟨hPc, hAg0, cryptoMemV2_mk1_matches hV hM⟩ hTr
  refine ⟨st1, hB, hL, hPc1, ?_, ?_, (cryptoMemV2_mk1_unmatch hM1).2⟩
  · exact (hAg1 rd).1.trans (by dsimp only [r1]; rw [regsV2_get_set_same_naf _ _ _ hRx]; rfl)
  · intro r hne
    have h1 := (hAg1 r).1
    dsimp only [r1] at h1; rw [regsV2_get_set_ne_naf _ _ hne.symm] at h1
    exact h1.trans (hAg0 r).1.symm

private theorem boot0Step_sb_byte (env : MmioEnv 32) {st : MmioState 32}
    {pc pBase off : BitVec 32} {sz nB : Nat} {rs base : Reg} {imm : Int64}
    {b : Nat → UInt8} {fr : Mem 32 → Prop}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.SB rs ⟨base, .int64 imm⟩⟩))
    (hBx : base ≠ .x0) (hNe : rs ≠ base)
    (hBase : st.mach.data.regs.get base = pBase + off)
    (hLt : (off + imm.toBitVec.setWidth 32).toNat < nB)
    (hV : (CryptoRegionV2.byte pBase nB b).Valid)
    (hM : st.mach.data.dmem =⋆ (CryptoRegionV2.byte pBase nB b).asSep ⋆ fr) :
    let idx := (off + imm.toBitVec.setWidth 32).toNat
    let bv := UInt8.ofBitVec ((st.mach.data.regs.get rs).setWidth 8)
    ∃ st', Boot0Steps env 1 st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      (∀ r : Reg, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.byte pBase nB (fun j => if j == idx then bv else b j)).asSep ⋆ fr) := by
  intro idx bv
  let m0 : CryptoMemV2 := ⟨.byte pBase nB b, .empty, .empty, .empty, .empty, .empty⟩
  let m1 : CryptoMemV2 :=
    ⟨.byte pBase nB (fun j => if j == idx then bv else b j),
     .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st.mach.data.regs [(base, .ptr 0 pBase off)]
  have hChk : boot0CheckTrace [(pc, sz, .SB rs ⟨base, .int64 imm⟩)] := ⟨hDec, trivial⟩
  have hAg0 : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    exact ⟨hBx, hBase, rfl⟩
  have hRs0 : r0.get rs = .val (st.mach.data.regs.get rs) := by
    dsimp only [r0, mkCryptoRegsV2]; rw [regsV2_get_set_ne_naf _ _ hNe.symm]
    cases rs <;> rfl
  have hCond : Nat.blt (off + imm.toBitVec.setWidth 32).toNat nB = true := Nat.blt_eq.mpr hLt
  have hOp : cryptoSymOpV2 sz (.SB rs ⟨base, .int64 imm⟩) ⟨pc, r0, m0⟩ =
      some ⟨pc + BitVec.ofNat 32 sz, r0, m1⟩ := by
    unfold cryptoSymOpV2 cryptoSymAluV2 cryptoSymMemV2; dsimp only [m0]
    rw [show r0.get base = .ptr 0 pBase off from regsV2_get_set_same_naf _ _ _ hBx]
    simp only [CryptoMemV2.get, hCond, ↓reduceIte, hRs0, withVal1, memV2_withSet0_naf]; rfl
  have hTr : cryptoSymTraceV2 [(pc, sz, .SB rs ⟨base, .int64 imm⟩)] ⟨pc, r0, m0⟩ =
      some ⟨pc + BitVec.ofNat 32 sz, r0, m1⟩ := by
    unfold cryptoSymTraceV2; simp only [beq_self_eq_true, ↓reduceIte, hOp]; rfl
  obtain ⟨st1, hB, hL, hPc1, hAg1, hM1⟩ := cryptoSymTraceV2_sound env
    [(pc, sz, .SB rs ⟨base, .int64 imm⟩)] hChk
    ⟨hPc, hAg0, cryptoMemV2_mk1_matches hV hM⟩ hTr
  exact ⟨st1, hB, hL, hPc1, fun r => (hAg1 r).1.trans (hAg0 r).1.symm,
    (cryptoMemV2_mk1_unmatch hM1).2⟩

private theorem boot0Step_alu_regs {α : Type} (env : MmioEnv 32) {st : MmioState 32}
    {pc0 : BitVec 32} (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (pc1 : BitVec 32) (proj : CryptoRegsV2 → α) (out : α) (hPc : st.mach.pc = pc64 pc0)
    (hRun : (cryptoSymTraceV2 tr ⟨pc0, CryptoRegsV2.ofRegFile st.mach.data.regs,
      ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩⟩).map
      (fun cs => (cs.pc, cs.mem, proj cs.regs)) =
      some (pc1, ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩, out)) :
    ∃ (st1 : MmioState 32) (r1 : CryptoRegsV2),
      Boot0Steps env tr.length st st1 ∧ st1.mmioLog = st.mmioLog ∧ st1.mach.pc = pc64 pc1 ∧
      (∀ r : Reg, st1.mach.data.regs.get r = (r1.get r).eval) ∧ proj r1 = out ∧
      st1.mach.data.dmem = st.mach.data.dmem := by
  let m0 : CryptoMemV2 := ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩
  have hM0 : m0.Matches (fun m => m = st.mach.data.dmem) st.mach.data.dmem :=
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, by
      dsimp only [m0]; unfold CryptoMemV2.asSep CryptoRegionV2.asSep
      simp only [Std.ExtHashMap.sep_emp, Std.ExtHashMap.emp_sep]⟩
  have hAg0 : (CryptoRegsV2.ofRegFile st.mach.data.regs).agrees m0 st.mach.data.regs :=
    mkCryptoRegsV2_agrees (m := m0) (rf := st.mach.data.regs) (ovs := []) (fun _ h => nomatch h)
  obtain ⟨⟨pc', r1, m1⟩, st1, hB, hL, ⟨hPc1, hAg1, hM1⟩, hCk⟩ :=
    cryptoSymTraceV2_checkpoint env tr hChk ⟨pc0, CryptoRegsV2.ofRegFile st.mach.data.regs, m0⟩
      (fun m => m = st.mach.data.dmem) st (fun cs => (cs.pc, cs.mem, proj cs.regs))
      (pc1, m0, out) ⟨hPc, hAg0, hM0⟩ hRun
  have hPcE : pc' = pc1 := congrArg Prod.fst hCk
  have hME : m1 = m0 := congrArg (fun x => x.2.1) hCk
  subst hPcE hME
  have hDm : st1.mach.data.dmem = st.mach.data.dmem := by
    have hS := hM1.2.2.2.2.2.2; dsimp only [m0] at hS
    unfold CryptoMemV2.asSep CryptoRegionV2.asSep at hS
    simp only [Std.ExtHashMap.sep_emp, Std.ExtHashMap.emp_sep] at hS; exact hS
  exact ⟨st1, r1, hB, hL, hPc1, fun r => (hAg1 r).1, congrArg (fun x => x.2.2) hCk, hDm⟩

/-! ## 3. `Scalar::non_adjacent_form(5)` (`0x6001_1882..0x6001_19ba`, 95 insns, ZERO assumptions) -/

private noncomputable def tr_naf_pro1 : List (BitVec 32 × Nat × Operation) := [
  (0x60011882#32, 2, .ADDI .sp .sp (.int64 (-336))),
  (0x60011884#32, 4, .SW .ra ⟨.sp, (.int64 332)⟩), (0x60011888#32, 4, .SW .s0 ⟨.sp, (.int64 328)⟩),
  (0x6001188c#32, 4, .SW .s1 ⟨.sp, (.int64 324)⟩), (0x60011890#32, 4, .SW .s2 ⟨.sp, (.int64 320)⟩),
  (0x60011894#32, 4, .SW .s3 ⟨.sp, (.int64 316)⟩), (0x60011898#32, 4, .SW .s4 ⟨.sp, (.int64 312)⟩),
  (0x6001189c#32, 4, .SW .s5 ⟨.sp, (.int64 308)⟩), (0x600118a0#32, 4, .SW .s6 ⟨.sp, (.int64 304)⟩),
  (0x600118a4#32, 4, .SW .s7 ⟨.sp, (.int64 300)⟩)]
private noncomputable def tr_naf_pro2 : List (BitVec 32 × Nat × Operation) := [
  (0x600118a8#32, 2, .ADD .s4 .x0 .a1), (0x600118aa#32, 2, .ADD .s3 .x0 .a0),
  (0x600118ac#32, 2, .ADD .s2 .x0 .sp), (0x600118ae#32, 2, .ADD .a0 .x0 .sp),
  (0x600118b0#32, 4, .ADDI .a2 .x0 (.int64 256)), (0x600118b4#32, 4, .ADDI .s6 .x0 (.int64 256)),
  (0x600118b8#32, 2, .ADDI .a1 .x0 (.int64 0)), (0x600118ba#32, 4, .AUIPC .ra (.int64 0x2)),
  (0x600118be#32, 4, .JALR .ra .ra (.int64 1346))]
private noncomputable def tr_naf_buf1 : List (BitVec 32 × Nat × Operation) := [
  (0x600118c2#32, 4, .SW .x0 ⟨.sp, (.int64 288)⟩), (0x600118c6#32, 4, .SW .x0 ⟨.sp, (.int64 292)⟩)]
private noncomputable def tr_naf_buf2 : List (BitVec 32 × Nat × Operation) := [
  (0x600118ca#32, 4, .ADDI .s7 .sp (.int64 256)), (0x600118ce#32, 2, .ADDI .a0 .sp (.int64 256)),
  (0x600118d0#32, 4, .ADDI .a2 .x0 (.int64 32)), (0x600118d4#32, 4, .ADDI .s5 .x0 (.int64 32)),
  (0x600118d8#32, 2, .ADD .a1 .x0 .s4), (0x600118da#32, 4, .AUIPC .ra (.int64 0x2)),
  (0x600118de#32, 4, .JALR .ra .ra (.int64 1306))]
private noncomputable def tr_naf_init : List (BitVec 32 × Nat × Operation) := [
  (0x600118e2#32, 2, .ADDI .a1 .x0 (.int64 0)), (0x600118e4#32, 2, .ADDI .a2 .x0 (.int64 0)),
  (0x600118e6#32, 2, .ADDI .a7 .x0 (.int64 0)), (0x600118e8#32, 4, .ADDI .a0 .x0 (.int64 59)),
  (0x600118ec#32, 4, .ADDI .a6 .x0 (.int64 251)), (0x600118f0#32, 2, .ADD .a3 .x0 .a1)]
private noncomputable def tr_naf_hd1 : List (BitVec 32 × Nat × Operation) := [
  (0x600118f2#32, 4, .SRLI .a1 .a3 3), (0x600118f6#32, 2, .ANDI .a1 .a1 (.int64 (-8))),
  (0x600118f8#32, 4, .ADD .a5 .s7 .a1)]
private noncomputable def tr_naf_hd2 : List (BitVec 32 × Nat × Operation) := [
  (0x600118fe#32, 4, .ANDI .s1 .a3 (.int64 63)), (0x60011902#32, 4, .ADDI .a1 .s1 (.int64 (-32)))]
private noncomputable def tr_naf_ge32 : List (BitVec 32 × Nat × Operation) :=
  [(0x6001190a#32, 4, .SRL .a4 .a4 .s1)]
private noncomputable def tr_naf_ge32_j : List (BitVec 32 × Nat × Operation) :=
  [(0x60011912#32, 2, .JAL .x0 (.int64 44))]
private noncomputable def tr_naf_lt32 : List (BitVec 32 × Nat × Operation) := [
  (0x60011916#32, 2, .SLLI .a4 .a4 1), (0x60011918#32, 4, .XORI .s0 .s1 (.int64 (-1))),
  (0x6001191c#32, 4, .SRL .a1 .a1 .a3), (0x60011920#32, 4, .SLL .a4 .a4 .s0),
  (0x60011924#32, 2, .OR .a4 .a4 .a1)]
private noncomputable def tr_naf_str1 : List (BitVec 32 × Nat × Operation) :=
  [(0x6001192a#32, 4, .SUB .s0 .s5 .s1)]
private noncomputable def tr_naf_str2 : List (BitVec 32 × Nat × Operation) := [
  (0x60011930#32, 4, .SUB .a5 .x0 .s1), (0x60011934#32, 4, .SLL .a1 .a1 .a5),
  (0x60011938#32, 2, .SRAI .s0 .s0 31), (0x6001193a#32, 2, .AND .a1 .a1 .s0),
  (0x6001193c#32, 2, .OR .a4 .a4 .a1)]
private noncomputable def tr_naf_mrg : List (BitVec 32 × Nat × Operation) := [
  (0x6001193e#32, 2, .ANDI .a4 .a4 (.int64 31)), (0x60011940#32, 4, .ADD .a1 .a4 .a2),
  (0x60011944#32, 4, .ANDI .a5 .a1 (.int64 1))]
private noncomputable def tr_naf_ev : List (BitVec 32 × Nat × Operation) :=
  [(0x6001194a#32, 2, .ADDI .a3 .a3 (.int64 1))]
private noncomputable def tr_naf_ev_j : List (BitVec 32 × Nat × Operation) :=
  [(0x60011950#32, 2, .JAL .x0 (.int64 50))]
private noncomputable def tr_naf_od1 : List (BitVec 32 × Nat × Operation) := [
  (0x60011952#32, 4, .SLTU .a2 .a1 .a4), (0x60011956#32, 2, .ADD .a2 .a2 .a7),
  (0x60011958#32, 4, .SLTIU .a4 .a1 (.int64 16)), (0x6001195c#32, 4, .XORI .a4 .a4 (.int64 1)),
  (0x60011960#32, 4, .SLTU .a2 .x0 .a2), (0x60011964#32, 2, .OR .a2 .a2 .a4),
  (0x60011966#32, 4, .SUB .a4 .x0 .a2), (0x6001196a#32, 4, .ANDI .a4 .a4 (.int64 224)),
  (0x6001196e#32, 2, .ADD .a1 .a1 .a4), (0x60011970#32, 4, .ADD .a4 .s2 .a3)]
private noncomputable def tr_naf_od2 : List (BitVec 32 × Nat × Operation) := [
  (0x60011978#32, 4, .ADDI .a1 .a3 (.int64 5)), (0x6001197c#32, 2, .ADDI .a7 .x0 (.int64 0))]
private noncomputable def tr_naf_od_back : List (BitVec 32 × Nat × Operation) :=
  [(0x600118f0#32, 2, .ADD .a3 .x0 .a1)]
private noncomputable def tr_naf_cp : List (BitVec 32 × Nat × Operation) := [
  (0x60011982#32, 2, .ADD .a1 .x0 .sp), (0x60011984#32, 4, .ADDI .a2 .x0 (.int64 256)),
  (0x60011988#32, 2, .ADD .a0 .x0 .s3), (0x6001198a#32, 4, .AUIPC .ra (.int64 0x2)),
  (0x6001198e#32, 4, .JALR .ra .ra (.int64 1130))]
private noncomputable def tr_naf_epi : List (BitVec 32 × Nat × Operation) := [
  (0x60011992#32, 4, .LW .ra ⟨.sp, (.int64 332)⟩), (0x60011996#32, 4, .LW .s0 ⟨.sp, (.int64 328)⟩),
  (0x6001199a#32, 4, .LW .s1 ⟨.sp, (.int64 324)⟩), (0x6001199e#32, 4, .LW .s2 ⟨.sp, (.int64 320)⟩),
  (0x600119a2#32, 4, .LW .s3 ⟨.sp, (.int64 316)⟩), (0x600119a6#32, 4, .LW .s4 ⟨.sp, (.int64 312)⟩),
  (0x600119aa#32, 4, .LW .s5 ⟨.sp, (.int64 308)⟩), (0x600119ae#32, 4, .LW .s6 ⟨.sp, (.int64 304)⟩),
  (0x600119b2#32, 4, .LW .s7 ⟨.sp, (.int64 300)⟩), (0x600119b6#32, 2, .ADDI .sp .sp (.int64 336))]

private theorem chk_naf_all :
    boot0CheckTrace tr_naf_pro1 ∧ boot0CheckTrace tr_naf_pro2 ∧ boot0CheckTrace tr_naf_buf1 ∧
    boot0CheckTrace tr_naf_buf2 ∧ boot0CheckTrace tr_naf_init ∧ boot0CheckTrace tr_naf_hd1 ∧
    boot0CheckTrace tr_naf_hd2 ∧ boot0CheckTrace tr_naf_ge32 ∧ boot0CheckTrace tr_naf_ge32_j ∧
    boot0CheckTrace tr_naf_lt32 ∧ boot0CheckTrace tr_naf_str1 ∧ boot0CheckTrace tr_naf_str2 ∧
    boot0CheckTrace tr_naf_mrg ∧ boot0CheckTrace tr_naf_ev ∧ boot0CheckTrace tr_naf_ev_j ∧
    boot0CheckTrace tr_naf_od1 ∧ boot0CheckTrace tr_naf_od2 ∧ boot0CheckTrace tr_naf_od_back ∧
    boot0CheckTrace tr_naf_cp ∧ boot0CheckTrace tr_naf_epi ∧
    boot0FetchDecode 0x600118fc#32 = some (2, ⟨.LW .a4 ⟨.a5, (.int64 4)⟩⟩) ∧
    boot0FetchDecode 0x60011906#32 = some (4, ⟨.BLT .a1 .x0 (.int64 14)⟩) ∧
    boot0FetchDecode 0x6001190e#32 = some (4, ⟨.BGEU .s1 .a0 (.int64 28)⟩) ∧
    boot0FetchDecode 0x60011914#32 = some (2, ⟨.LW .a1 ⟨.a5, (.int64 0)⟩⟩) ∧
    boot0FetchDecode 0x60011926#32 = some (4, ⟨.BLTU .s1 .a0 (.int64 24)⟩) ∧
    boot0FetchDecode 0x6001192e#32 = some (2, ⟨.LW .a1 ⟨.a5, (.int64 8)⟩⟩) ∧
    boot0FetchDecode 0x60011948#32 = some (2, ⟨.BNE .a5 .x0 (.int64 10)⟩) ∧
    boot0FetchDecode 0x6001194c#32 = some (4, ⟨.BNE .a3 .s6 (.int64 (-90))⟩) ∧
    boot0FetchDecode 0x60011974#32 = some (4, ⟨.SB .a1 ⟨.a4, (.int64 0)⟩⟩) ∧
    boot0FetchDecode 0x6001197e#32 = some (4, ⟨.BLTU .a3 .a6 (.int64 (-142))⟩) ∧
    boot0FetchDecode 0x600119b8#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

private def nafFixedOfRf (rf : RegFile 32) :=
  ((rf.get .sp, rf.get .a0, rf.get .a6, rf.get .a7),
   ((rf.get .s2, rf.get .s3, rf.get .s4), (rf.get .s5, rf.get .s6, rf.get .s7)),
   ((rf.get .s8, rf.get .s9), (rf.get .s10, rf.get .s11)))
private def nafFixedOfSym (r : CryptoRegsV2) :=
  (((r.get .sp).eval, (r.get .a0).eval, (r.get .a6).eval, (r.get .a7).eval),
   (((r.get .s2).eval, (r.get .s3).eval, (r.get .s4).eval),
    ((r.get .s5).eval, (r.get .s6).eval, (r.get .s7).eval)),
   (((r.get .s8).eval, (r.get .s9).eval), ((r.get .s10).eval, (r.get .s11).eval)))
private theorem nafFixedOfRf_eq_of_agrees {rf : RegFile 32} {r : CryptoRegsV2}
    (h : ∀ reg : Reg, rf.get reg = (r.get reg).eval) : nafFixedOfRf rf = nafFixedOfSym r := by
  unfold nafFixedOfRf nafFixedOfSym
  rw [h .sp, h .a0, h .a6, h .a7, h .s2, h .s3, h .s4, h .s5, h .s6, h .s7,
      h .s8, h .s9, h .s10, h .s11]
private theorem nafFixedOfRf_eq_of_ne {rf1 rf2 : RegFile 32} {rd : Reg}
    (h : ∀ r : Reg, r ≠ rd → rf1.get r = rf2.get r)
    (hSp : .sp ≠ rd) (hA0 : .a0 ≠ rd) (hA6 : .a6 ≠ rd) (hA7 : .a7 ≠ rd)
    (hS2 : .s2 ≠ rd) (hS3 : .s3 ≠ rd) (hS4 : .s4 ≠ rd) (hS5 : .s5 ≠ rd)
    (hS6 : .s6 ≠ rd) (hS7 : .s7 ≠ rd) (hS8 : .s8 ≠ rd) (hS9 : .s9 ≠ rd)
    (hS10 : .s10 ≠ rd) (hS11 : .s11 ≠ rd) : nafFixedOfRf rf1 = nafFixedOfRf rf2 := by
  unfold nafFixedOfRf
  rw [h .sp hSp, h .a0 hA0, h .a6 hA6, h .a7 hA7, h .s2 hS2, h .s3 hS3, h .s4 hS4,
      h .s5 hS5, h .s6 hS6, h .s7 hS7, h .s8 hS8, h .s9 hS9, h .s10 hS10, h .s11 hS11]

private theorem naf_u64_byte_off (pos : Nat) (hp : pos < 256) :
    ((BitVec.ofNat 32 pos).ushiftRight 3) &&& (-8 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (8 * (pos / 64)) := by
  have hQ4 : pos / 64 < 4 := Nat.div_lt_of_lt_mul hp
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_and,
      show (BitVec.ofNat 32 pos).ushiftRight 3 = (BitVec.ofNat 32 pos) >>> 3 from rfl,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
      decide_eq_true hk, Bool.true_and]
  by_cases h3 : k < 3
  · have hM : ((-8 : Int64).toBitVec.setWidth 32).getLsbD k = false := by
      rcases nat_lt3_cases h3 with rfl | rfl | rfl <;> decide
    have hR : (8 * (pos / 64)).testBit k = false := by
      rcases nat_lt4_cases hQ4 with hq | hq | hq | hq <;>
        rcases nat_lt3_cases h3 with rfl | rfl | rfl <;> rw [hq] <;> decide
    rw [hM, Bool.and_false, hR]
  · have hGe3 : 3 ≤ k := Nat.le_of_not_lt h3
    have hM : ((-8 : Int64).toBitVec.setWidth 32).getLsbD k = true := by
      rw [show (-8 : Int64).toBitVec.setWidth 32 = ~~~(7#32 : BitVec 32) by decide,
          BitVec.getLsbD_not, decide_eq_true hk, Bool.true_and, BitVec.getLsbD_ofNat]
      have hPow : 8 ≤ 2 ^ k := Nat.le_trans (by decide : 8 ≤ 2 ^ 3)
        (Nat.pow_le_pow_right (by decide) hGe3)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 7 < 8) hPow),
          Bool.and_false, Bool.not_false]
    rw [hM, Bool.and_true]
    by_cases h32 : 3 + k < 32
    · rw [decide_eq_true h32, Bool.true_and, Nat.mul_comm 8 (pos / 64),
          show (8 : Nat) = 2 ^ 3 by decide, ← Nat.add_sub_of_le hGe3, Nat.testBit_mul_two_pow,
          decide_eq_true (Nat.le_add_right 3 _), Bool.true_and, Nat.add_sub_cancel_left,
          show (64 : Nat) = 2 ^ 6 by decide, Nat.testBit_div_two_pow, Nat.add_comm (k - 3) 6,
          show 6 + (k - 3) = 3 + (3 + (k - 3)) by rw [← Nat.add_assoc]]
    · rw [decide_eq_false h32, Bool.false_and]
      have hGe5 : 5 ≤ k := by
        have h29 : 32 ≤ 3 + k := Nat.le_of_not_lt h32
        exact Nat.le_trans (by decide : 5 ≤ 29)
          (Nat.le_of_add_le_add_left (a := 3) (Nat.le_trans (by decide : 3 + 29 ≤ 32) h29))
      have hPow : 32 ≤ 2 ^ k := Nat.le_trans (by decide : 32 ≤ 2 ^ 5)
        (Nat.pow_le_pow_right (by decide) hGe5)
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hQ4 (by decide))
        hPow)).symm

private theorem naf_bitIdx_and63 (pos : Nat) (hp : pos < 256) :
    BitVec.ofNat 32 pos &&& (63 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (pos % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show ((63 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 6 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hp (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt pos (by decide)) (by decide))]

private theorem naf_sub32_slt0 (bitIdx : Nat) (hb : bitIdx < 64) :
    (BitVec.ofNat 32 bitIdx + (-32 : Int64).toBitVec.setWidth 32).slt 0#32 =
      decide (bitIdx < 32) := by
  have hSlt : ∀ x : BitVec 32, x.slt 0#32 = decide (x.toInt < 0) := fun _ => rfl
  rw [hSlt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_add,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hb (by decide)),
      show ((-32 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 32 by decide]
  by_cases h32 : bitIdx < 32
  · have hSumLt : bitIdx + (2 ^ 32 - 32) < 2 ^ 32 := by
      rw [Nat.add_comm, ← Nat.sub_add_comm (by decide : 32 ≤ 2 ^ 32)]
      exact Nat.sub_lt_left_of_lt_add
        (Nat.le_trans (by decide : 32 ≤ 2 ^ 32) (Nat.le_add_right _ _))
        (Nat.add_lt_add_left h32 (2 ^ 32))
    have hGe31 : 2 ^ 31 ≤ bitIdx + (2 ^ 32 - 32) :=
      Nat.le_trans (by decide : 2 ^ 31 ≤ 2 ^ 32 - 32) (Nat.le_add_left _ _)
    have hNotLt : ¬ (2 * (bitIdx + (2 ^ 32 - 32)) < 2 ^ 32) :=
      Nat.not_lt.mpr (Nat.mul_le_mul_left 2 hGe31)
    rw [Nat.mod_eq_of_lt hSumLt, decide_eq_true h32]
    simp only [hNotLt, ↓reduceIte, decide_eq_true_eq]
    rw [Int.sub_eq_add_neg, ← Int.add_right_neg (2 ^ 32 : Int)]
    exact Int.add_lt_add_right (Int.ofNat_lt.mpr hSumLt) _
  · have hGe32 : 32 ≤ bitIdx := Nat.le_of_not_lt h32
    have hSum : bitIdx + (2 ^ 32 - 32) = 2 ^ 32 + (bitIdx - 32) := by
      rw [Nat.add_comm, ← Nat.sub_add_comm (by decide : 32 ≤ 2 ^ 32), Nat.add_sub_assoc hGe32]
    have hDiffLt : bitIdx - 32 < 32 := Nat.sub_lt_left_of_lt_add hGe32 hb
    have h2Lt : 2 * (bitIdx - 32) < 2 ^ 32 :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hDiffLt (by decide)) (by decide)
    rw [hSum, Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_trans hDiffLt (by decide)),
        decide_eq_false h32]
    simp only [h2Lt, ↓reduceIte, decide_eq_false_iff_not]
    exact Int.not_lt.mpr (Int.natCast_nonneg _)

private theorem naf_u64_off_lt (u64Idx c : Nat) (hQ : u64Idx < 4) (hc : c ≤ 8) :
    8 * u64Idx + c < 2 ^ 32 :=
  Nat.lt_of_le_of_lt
    (Nat.add_le_add (Nat.le_of_lt (Nat.mul_lt_mul_of_pos_left hQ (by decide : 0 < 8))) hc)
    (by decide)

private theorem naf_u64_off_le40 (u64Idx c : Nat) (hQ : u64Idx < 4) (hc : c ≤ 8) :
    8 * u64Idx + c + 4 ≤ 4 * 10 := by
  have h3 : u64Idx ≤ 3 := Nat.le_of_lt_succ hQ
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 8 h3) hc) 4)
    (by decide)

private theorem naf_u64_div4 (u64Idx : Nat) :
    (8 * u64Idx) / 4 = 2 * u64Idx ∧ (8 * u64Idx + 4) / 4 = 2 * u64Idx + 1 ∧
    (8 * u64Idx + 8) / 4 = 2 * u64Idx + 2 := by
  have h8 : 8 * u64Idx = 4 * (2 * u64Idx) := by rw [← Nat.mul_assoc]
  exact ⟨by rw [h8, Nat.mul_div_right _ (by decide)],
    by rw [h8, ← Nat.mul_succ, Nat.mul_div_right _ (by decide)],
    by rw [h8, show 4 * (2 * u64Idx) + 8 = 4 * (2 * u64Idx + 2) by rw [Nat.mul_add],
           Nat.mul_div_right _ (by decide)]⟩
private theorem naf_u64_mod4 (u64Idx : Nat) :
    (8 * u64Idx) % 4 = 0 ∧ (8 * u64Idx + 4) % 4 = 0 ∧ (8 * u64Idx + 8) % 4 = 0 := by
  have h8 : 8 * u64Idx = 4 * (2 * u64Idx) := by rw [← Nat.mul_assoc]
  exact ⟨by rw [h8, Nat.mul_mod_right], by rw [h8, ← Nat.mul_succ, Nat.mul_mod_right],
    by rw [h8, show 4 * (2 * u64Idx) + 8 = 4 * (2 * u64Idx + 2) by rw [Nat.mul_add],
           Nat.mul_mod_right]⟩
private theorem naf_ult_const {n k : Nat} (hn : n < 2 ^ 32) (hk : k < 2 ^ 32) :
    (BitVec.ofNat 32 n).ult (BitVec.ofNat 32 k) = decide (n < k) := by
  change decide ((BitVec.ofNat 32 n).toNat < (BitVec.ofNat 32 k).toNat) = decide (n < k)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hk]

/-- Window extraction step (`0x6001_18f2 → 0x6001_1948`): computes `a4 = (sNat / 2^pos) % 32`,
`a1 = a4 + carry`, `a5 = a1 &&& 1` while preserving all fixed loop regs & memory. -/
private theorem naf5_extract_win (env : MmioEnv 32) {st : MmioState 32}
    {spF pOut pScalar s8 s9 s10 s11 : BitVec 32} {pos carry sNat : Nat}
    {nafB : Nat → UInt8} {bitBufW : Nat → BitVec 32} {loopFr : Mem 32 → Prop}
    (hPos : pos < 256) (hCarry : carry ≤ 1)
    (hBuf : ∀ i < 10, (bitBufW i).toNat = (sNat / 2 ^ (32 * i)) % 2 ^ 32)
    (hVBuf : (CryptoRegionV2.word (spF + 256#32) 10 bitBufW).Valid)
    (hPc : st.mach.pc = pc64 0x6001_18f2#32)
    (hFix : nafFixedOfRf st.mach.data.regs =
      ((spF, 59#32, 251#32, 0#32), ((spF, pOut, pScalar), (32#32, 256#32, spF + 256#32)),
       ((s8, s9), (s10, s11))))
    (hA2 : st.mach.data.regs.get .a2 = BitVec.ofNat 32 carry)
    (hA3 : st.mach.data.regs.get .a3 = BitVec.ofNat 32 pos)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.byte spF 256 nafB).asSep ⋆
      (CryptoRegionV2.word (spF + 256#32) 10 bitBufW).asSep ⋆ loopFr) :
    let w := (sNat / 2 ^ pos) % 32
    ∃ (k : Nat) (st' : MmioState 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 0x6001_1948#32 ∧
      nafFixedOfRf st'.mach.data.regs =
        ((spF, 59#32, 251#32, 0#32), ((spF, pOut, pScalar), (32#32, 256#32, spF + 256#32)),
         ((s8, s9), (s10, s11))) ∧
      st'.mach.data.regs.get .a2 = BitVec.ofNat 32 carry ∧
      st'.mach.data.regs.get .a3 = BitVec.ofNat 32 pos ∧
      st'.mach.data.regs.get .a4 = BitVec.ofNat 32 w ∧
      st'.mach.data.regs.get .a1 = BitVec.ofNat 32 (w + carry) ∧
      st'.mach.data.regs.get .a5 = BitVec.ofNat 32 ((w + carry) % 2) ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.byte spF 256 nafB).asSep ⋆
        (CryptoRegionV2.word (spF + 256#32) 10 bitBufW).asSep ⋆ loopFr) := by
  intro w
  obtain ⟨_, _, _, _, _, hcHd1, hcHd2, hcGe32, hcGe32J, hcLt32, hcStr1, hcStr2, hcMrg,
          _, _, _, _, _, _, _, hDecLw4, hDecBlt, hDecBgeu, hDecLw0, hDecBltu, hDecLw8, _⟩ :=
    chk_naf_all
  let fix0 := ((spF, 59#32, 251#32, 0#32), ((spF, pOut, pScalar), (32#32, 256#32, spF + 256#32)),
    ((s8, s9), (s10, s11)))
  let u64Idx := pos / 64; let bitIdx := pos % 64
  have hQ4 : u64Idx < 4 := Nat.div_lt_of_lt_mul hPos
  have hBit64 : bitIdx < 64 := Nat.mod_lt pos (by decide)
  have hPosEq : 64 * u64Idx + bitIdx = pos := Nat.div_add_mod pos 64
  -- 1. tr_naf_hd1: 0x6001_18f2 -> 0x6001_18fc
  obtain ⟨st1, r1, hB1, hL1, hPc1, hR1, hO1, hD1⟩ := boot0Step_alu_regs env tr_naf_hd1 hcHd1
    0x6001_18fc#32
    (fun r => (nafFixedOfSym r, (r.get .a2).eval, (r.get .a3).eval, (r.get .a5).eval))
    (nafFixedOfRf st.mach.data.regs, st.mach.data.regs.get .a2, st.mach.data.regs.get .a3,
     st.mach.data.regs.get .s7 +
       (((st.mach.data.regs.get .a3).ushiftRight 3) &&& (-8 : Int64).toBitVec.setWidth 32))
    hPc rfl
  have hFix1 := (nafFixedOfRf_eq_of_agrees hR1).trans ((congrArg Prod.fst hO1).trans hFix)
  have hA2_1 := (hR1 .a2).trans ((congrArg (fun x => x.2.1) hO1).trans hA2)
  have hA3_1 := (hR1 .a3).trans ((congrArg (fun x => x.2.2.1) hO1).trans hA3)
  have hA5_1 : st1.mach.data.regs.get .a5 = (spF + 256#32) + BitVec.ofNat 32 (8 * u64Idx) := by
    rw [(hR1 .a5).trans (congrArg (fun x => x.2.2.2) hO1),
        show st.mach.data.regs.get .s7 = spF + 256#32 from congrArg (fun x => x.2.1.2.2.2) hFix,
        hA3, naf_u64_byte_off pos hPos]
  -- 2. LW a4, 4(a5) at 0x6001_18fc -> 0x6001_18fe
  have hOff4 : (BitVec.ofNat 32 (8 * u64Idx) + (4 : Int64).toBitVec.setWidth 32).toNat =
      8 * u64Idx + 4 := by
    rw [show (4 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 4 from rfl, ← BitVec.ofNat_add,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (naf_u64_off_lt u64Idx 4 hQ4 (by decide))]
  have hM1 : st1.mach.data.dmem =⋆ (CryptoRegionV2.word (spF + 256#32) 10 bitBufW).asSep ⋆
      ((CryptoRegionV2.byte spF 256 nafB).asSep ⋆ loopFr) := by
    rw [hD1]; exact sep_ab_c_to_b_ac ▸ hMem
  obtain ⟨st2, hB2, hL2, hPc2, hA4_2, hR2, hM2'⟩ := boot0Step_lw_word env hPc1 hDecLw4
    (by decide) (by decide) hA5_1 (by rw [hOff4]; exact (naf_u64_mod4 u64Idx).2.1)
    (by rw [hOff4]; exact naf_u64_off_le40 u64Idx 4 hQ4 (by decide)) hVBuf hM1
  rw [show (0x6001_18fc#32 : BitVec 32) + BitVec.ofNat 32 2 = 0x6001_18fe#32 from rfl] at hPc2
  rw [hOff4, (naf_u64_div4 u64Idx).2.1] at hA4_2
  have hFix2 := (nafFixedOfRf_eq_of_ne hR2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans hFix1
  have hA2_2 := (hR2 .a2 (by decide)).trans hA2_1; have hA3_2 := (hR2 .a3 (by decide)).trans hA3_1
  have hA5_2 := (hR2 .a5 (by decide)).trans hA5_1
  -- 3. tr_naf_hd2: 0x6001_18fe -> 0x6001_1906
  obtain ⟨st3, r3, hB3, hL3, hPc3, hR3, hO3, hD3⟩ := boot0Step_alu_regs env tr_naf_hd2 hcHd2
    0x6001_1906#32
    (fun r => (nafFixedOfSym r, (r.get .a2).eval, (r.get .a3).eval, (r.get .a4).eval,
      (r.get .a5).eval, (r.get .s1).eval, (r.get .a1).eval))
    (nafFixedOfRf st2.mach.data.regs, st2.mach.data.regs.get .a2, st2.mach.data.regs.get .a3,
     st2.mach.data.regs.get .a4, st2.mach.data.regs.get .a5,
     st2.mach.data.regs.get .a3 &&& (63 : Int64).toBitVec.setWidth 32,
     (st2.mach.data.regs.get .a3 &&& (63 : Int64).toBitVec.setWidth 32) +
       (-32 : Int64).toBitVec.setWidth 32)
    hPc2 rfl
  have hFix3 := (nafFixedOfRf_eq_of_agrees hR3).trans ((congrArg Prod.fst hO3).trans hFix2)
  have hA2_3 := (hR3 .a2).trans ((congrArg (fun x => x.2.1) hO3).trans hA2_2)
  have hA3_3 := (hR3 .a3).trans ((congrArg (fun x => x.2.2.1) hO3).trans hA3_2)
  have hA4_3 := (hR3 .a4).trans ((congrArg (fun x => x.2.2.2.1) hO3).trans hA4_2)
  have hA5_3 := (hR3 .a5).trans ((congrArg (fun x => x.2.2.2.2.1) hO3).trans hA5_2)
  have hS1_3 : st3.mach.data.regs.get .s1 = BitVec.ofNat 32 bitIdx := by
    rw [(hR3 .s1).trans (congrArg (fun x => x.2.2.2.2.2.1) hO3), hA3_2, naf_bitIdx_and63 pos hPos]
  have hA1_3 : st3.mach.data.regs.get .a1 =
      BitVec.ofNat 32 bitIdx + (-32 : Int64).toBitVec.setWidth 32 := by
    rw [(hR3 .a1).trans (congrArg (fun x => x.2.2.2.2.2.2) hO3), hA3_2, naf_bitIdx_and63 pos hPos]
  -- 4. BLT a1, x0, 14 at 0x6001_1906 -> converge at 0x6001_193e
  obtain ⟨st4, hS4, hL4, hPc4, hR4, hD4⟩ := boot0Step_blt env hPc3 hDecBlt (by decide)
  rw [hA1_3, show st3.mach.data.regs.get .x0 = 0#32 from rfl, naf_sub32_slt0 bitIdx hBit64] at hPc4
  have hB14 : Boot0Steps env (3 + 1 + 2 + 1) st st4 :=
    hB1.trans (hB2.trans (hB3.trans (boot0Steps_one hS4)))
  have hL14 : st4.mmioLog = st.mmioLog := by rw [hL4, hL3, hL2, hL1]
  have hM4 : st4.mach.data.dmem =⋆ (CryptoRegionV2.word (spF + 256#32) 10 bitBufW).asSep ⋆
      ((CryptoRegionV2.byte spF 256 nafB).asSep ⋆ loopFr) := by rw [hD4, hD3]; exact hM2'
  have h2QLt8 : 2 * u64Idx < 8 := Nat.mul_lt_mul_of_pos_left hQ4 (by decide)
  have h32x2 : 32 * (2 * u64Idx) = 64 * u64Idx := by rw [← Nat.mul_assoc]
  have hLoW : (bitBufW (2 * u64Idx)).toNat = (sNat / 2 ^ (64 * u64Idx)) % 2 ^ 32 :=
    h32x2 ▸ hBuf (2 * u64Idx) (Nat.lt_trans h2QLt8 (by decide))
  have hHiW : (bitBufW (2 * u64Idx + 1)).toNat = (sNat / 2 ^ (64 * u64Idx + 32)) % 2 ^ 32 := by
    have h := hBuf (2 * u64Idx + 1) (Nat.lt_trans (Nat.succ_lt_succ h2QLt8) (by decide))
    rwa [Nat.mul_succ, h32x2] at h
  have hNxtW : (bitBufW (2 * u64Idx + 2)).toNat = (sNat / 2 ^ (64 * u64Idx + 64)) % 2 ^ 32 := by
    have h := hBuf (2 * u64Idx + 2) (Nat.add_lt_add_right h2QLt8 2)
    rwa [Nat.mul_add, h32x2] at h
  -- Converge all 3 branches at 0x6001_193e with a4 &&& 31 = BitVec.ofNat 32 w
  have hToMerge : ∃ (km : Nat) (stM : MmioState 32),
      Boot0Steps env km st4 stM ∧ stM.mmioLog = st4.mmioLog ∧ stM.mach.pc = pc64 0x6001_193e#32 ∧
      nafFixedOfRf stM.mach.data.regs = fix0 ∧
      stM.mach.data.regs.get .a2 = BitVec.ofNat 32 carry ∧
      stM.mach.data.regs.get .a3 = BitVec.ofNat 32 pos ∧
      stM.mach.data.regs.get .a4 &&& (31 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 w ∧
      (stM.mach.data.dmem =⋆ (CryptoRegionV2.byte spF 256 nafB).asSep ⋆
        (CryptoRegionV2.word (spF + 256#32) 10 bitBufW).asSep ⋆ loopFr) := by
    by_cases hLt32 : bitIdx < 32
    · -- Branch B: bitIdx < 32 (0x6001_1914 -> 0x6001_193e)
      simp only [hLt32, decide_true, ↓reduceIte] at hPc4
      rw [show (0x6001_1906#32 : BitVec 32) + (14 : Int64).toBitVec.setWidth 32 =
          0x6001_1914#32 from rfl] at hPc4
      have hOff0 : (BitVec.ofNat 32 (8 * u64Idx) + (0 : Int64).toBitVec.setWidth 32).toNat =
          8 * u64Idx := by
        rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt
              (Nat.add_zero (8 * u64Idx) ▸ naf_u64_off_lt u64Idx 0 hQ4 (by decide))]
      obtain ⟨st5, hB5, hL5, hPc5, hA1_5, hR5, hM5⟩ := boot0Step_lw_word env hPc4 hDecLw0
        (by decide) (by decide) (by rw [hR4]; exact hA5_3)
        (by rw [hOff0]; exact (naf_u64_mod4 u64Idx).1)
        (by rw [hOff0]; exact naf_u64_off_le40 u64Idx 0 hQ4 (by decide)) hVBuf hM4
      rw [show (0x6001_1914#32 : BitVec 32) + BitVec.ofNat 32 2 = 0x6001_1916#32 from rfl] at hPc5
      rw [hOff0, (naf_u64_div4 u64Idx).1] at hA1_5
      have hFix5 : nafFixedOfRf st5.mach.data.regs = fix0 :=
        (nafFixedOfRf_eq_of_ne hR5 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans (by rw [hR4]; exact hFix3)
      obtain ⟨st6, r6, hB6, hL6, hPc6, hR6, hO6, hD6⟩ := boot0Step_alu_regs env tr_naf_lt32 hcLt32
        0x6001_1926#32
        (fun r => (nafFixedOfSym r, (r.get .a2).eval, (r.get .a3).eval, (r.get .s1).eval,
          (r.get .a4).eval))
        (nafFixedOfRf st5.mach.data.regs, st5.mach.data.regs.get .a2, st5.mach.data.regs.get .a3,
         st5.mach.data.regs.get .s1,
         ((st5.mach.data.regs.get .a4 <<< 1) <<<
           ((st5.mach.data.regs.get .s1 ^^^ (-1 : Int64).toBitVec.setWidth 32).toNat % 32)) |||
           (st5.mach.data.regs.get .a1).ushiftRight ((st5.mach.data.regs.get .a3).toNat % 32))
        hPc5 rfl
      have hFix6 : nafFixedOfRf st6.mach.data.regs = fix0 :=
        (nafFixedOfRf_eq_of_agrees hR6).trans ((congrArg Prod.fst hO6).trans hFix5)
      have hA2_6 : st6.mach.data.regs.get .a2 = BitVec.ofNat 32 carry :=
        (hR6 .a2).trans ((congrArg (fun x => x.2.1) hO6).trans
          ((hR5 .a2 (by decide)).trans (by rw [hR4]; exact hA2_3)))
      have hA3_6 : st6.mach.data.regs.get .a3 = BitVec.ofNat 32 pos :=
        (hR6 .a3).trans ((congrArg (fun x => x.2.2.1) hO6).trans
          ((hR5 .a3 (by decide)).trans (by rw [hR4]; exact hA3_3)))
      have hS1_6 : st6.mach.data.regs.get .s1 = BitVec.ofNat 32 bitIdx :=
        (hR6 .s1).trans ((congrArg (fun x => x.2.2.2.1) hO6).trans
          ((hR5 .s1 (by decide)).trans (by rw [hR4]; exact hS1_3)))
      have hA4_6 : st6.mach.data.regs.get .a4 &&& (31 : Int64).toBitVec.setWidth 32 =
          BitVec.ofNat 32 w := by
        have hA4_5 : st5.mach.data.regs.get .a4 = bitBufW (2 * u64Idx + 1) :=
          (hR5 .a4 (by decide)).trans (by rw [hR4]; exact hA4_3)
        have hS1_5 : st5.mach.data.regs.get .s1 = BitVec.ofNat 32 bitIdx :=
          (hR5 .s1 (by decide)).trans (by rw [hR4]; exact hS1_3)
        have hA3_5 : st5.mach.data.regs.get .a3 = BitVec.ofNat 32 pos :=
          (hR5 .a3 (by decide)).trans (by rw [hR4]; exact hA3_3)
        rw [(hR6 .a4).trans (congrArg (fun x => x.2.2.2.2) hO6), hA1_5, hA4_5, hS1_5, hA3_5]
        simpa only [hPosEq, w] using naf_win_lt32 sNat u64Idx bitIdx
          (bitBufW (2 * u64Idx)) (bitBufW (2 * u64Idx + 1)) hLt32 hLoW hHiW
      obtain ⟨st7, hS7, hL7, hPc7, hR7, hD7⟩ := boot0Step_bltu env hPc6 hDecBltu (by decide)
      have hUlt : (st6.mach.data.regs.get .s1).ult (st6.mach.data.regs.get .a0) = true := by
        rw [hS1_6, show st6.mach.data.regs.get .a0 = 59#32 from congrArg (fun x => x.1.2.1) hFix6,
            naf_ult_const (Nat.lt_trans hBit64 (by decide)) (by decide),
            decide_eq_true (Nat.lt_trans hLt32 (by decide))]
      simp only [hUlt, ↓reduceIte] at hPc7
      rw [show (0x6001_1926#32 : BitVec 32) + (24 : Int64).toBitVec.setWidth 32 =
          0x6001_193e#32 from rfl] at hPc7
      refine ⟨_, st7, hB5.trans (hB6.trans (boot0Steps_one hS7)), by rw [hL7, hL6, hL5], hPc7,
        by rw [hR7]; exact hFix6, by rw [hR7]; exact hA2_6, by rw [hR7]; exact hA3_6,
        by rw [hR7]; exact hA4_6, ?_⟩
      rw [hD7, hD6]; exact sep_ab_c_to_b_ac.symm ▸ hM5
    · -- Branch A: bitIdx ≥ 32 (0x6001_190a)
      simp only [hLt32, decide_false, Bool.false_eq_true, ↓reduceIte] at hPc4
      rw [show (0x6001_1906#32 : BitVec 32) + BitVec.ofNat 32 4 = 0x6001_190a#32 from rfl] at hPc4
      obtain ⟨st5, r5, hB5, hL5, hPc5, hR5, hO5, hD5⟩ := boot0Step_alu_regs env tr_naf_ge32 hcGe32
        0x6001_190e#32
        (fun r => (nafFixedOfSym r, (r.get .a2).eval, (r.get .a3).eval, (r.get .a5).eval,
          (r.get .s1).eval, (r.get .a4).eval))
        (nafFixedOfRf st4.mach.data.regs, st4.mach.data.regs.get .a2, st4.mach.data.regs.get .a3,
         st4.mach.data.regs.get .a5, st4.mach.data.regs.get .s1,
         (st4.mach.data.regs.get .a4).ushiftRight ((st4.mach.data.regs.get .s1).toNat % 32))
        hPc4 rfl
      have hFix5 : nafFixedOfRf st5.mach.data.regs = fix0 :=
        (nafFixedOfRf_eq_of_agrees hR5).trans
          ((congrArg Prod.fst hO5).trans (by rw [hR4]; exact hFix3))
      have hA2_5 : st5.mach.data.regs.get .a2 = BitVec.ofNat 32 carry :=
        (hR5 .a2).trans ((congrArg (fun x => x.2.1) hO5).trans (by rw [hR4]; exact hA2_3))
      have hA3_5 : st5.mach.data.regs.get .a3 = BitVec.ofNat 32 pos :=
        (hR5 .a3).trans ((congrArg (fun x => x.2.2.1) hO5).trans (by rw [hR4]; exact hA3_3))
      have hA5_5 : st5.mach.data.regs.get .a5 = (spF + 256#32) + BitVec.ofNat 32 (8 * u64Idx) :=
        (hR5 .a5).trans ((congrArg (fun x => x.2.2.2.1) hO5).trans (by rw [hR4]; exact hA5_3))
      have hS1_5 : st5.mach.data.regs.get .s1 = BitVec.ofNat 32 bitIdx :=
        (hR5 .s1).trans ((congrArg (fun x => x.2.2.2.2.1) hO5).trans (by rw [hR4]; exact hS1_3))
      have hA4_5 : st5.mach.data.regs.get .a4 =
          (bitBufW (2 * u64Idx + 1)).ushiftRight ((BitVec.ofNat 32 bitIdx).toNat % 32) := by
        rw [(hR5 .a4).trans (congrArg (fun x => x.2.2.2.2.2) hO5), hR4, hA4_3, hS1_3]
      obtain ⟨st6, hS6, hL6, hPc6, hR6, hD6⟩ := boot0Step_bgeu env hPc5 hDecBgeu (by decide)
      by_cases hLt59 : bitIdx < 59
      · -- Subcase A1: 32 ≤ bitIdx < 59 -> fallthrough JAL 0x6001_193e
        have hUlt : (st5.mach.data.regs.get .s1).ult (st5.mach.data.regs.get .a0) = true := by
          rw [hS1_5, show st5.mach.data.regs.get .a0 = 59#32 from congrArg (fun x => x.1.2.1) hFix5,
              naf_ult_const (Nat.lt_trans hBit64 (by decide)) (by decide), decide_eq_true hLt59]
        simp only [hUlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hPc6
        rw [show (0x6001_190e#32 : BitVec 32) + BitVec.ofNat 32 4 = 0x6001_1912#32 from rfl] at hPc6
        obtain ⟨st7, r7, hB7, hL7, hPc7, hR7, hO7, hD7⟩ := boot0Step_alu_regs env tr_naf_ge32_j
          hcGe32J 0x6001_193e#32
          (fun r => (nafFixedOfSym r, (r.get .a2).eval, (r.get .a3).eval, (r.get .a4).eval))
          (nafFixedOfRf st6.mach.data.regs, st6.mach.data.regs.get .a2, st6.mach.data.regs.get .a3,
           st6.mach.data.regs.get .a4) hPc6 rfl
        refine ⟨_, st7, hB5.trans ((boot0Steps_one hS6).trans hB7), by rw [hL7, hL6, hL5], hPc7,
          (nafFixedOfRf_eq_of_agrees hR7).trans ((congrArg Prod.fst hO7).trans
            (by rw [hR6]; exact hFix5)),
          (hR7 .a2).trans ((congrArg (fun x => x.2.1) hO7).trans (by rw [hR6]; exact hA2_5)),
          (hR7 .a3).trans ((congrArg (fun x => x.2.2.1) hO7).trans (by rw [hR6]; exact hA3_5)),
          by rw [(hR7 .a4).trans (congrArg (fun x => x.2.2.2) hO7), hR6, hA4_5]
             simpa only [hPosEq, w] using naf_win_32_59 sNat u64Idx bitIdx
               (bitBufW (2 * u64Idx + 1)) (Nat.le_of_not_lt hLt32) hLt59 hHiW,
          ?_⟩
        rw [hD7, hD6, hD5]; exact sep_ab_c_to_b_ac.symm ▸ hM4
      · -- Subcase A2: 59 ≤ bitIdx < 64 -> straddle 0x6001_192a..0x6001_193c
        have hUlt : (st5.mach.data.regs.get .s1).ult (st5.mach.data.regs.get .a0) = false := by
          rw [hS1_5, show st5.mach.data.regs.get .a0 = 59#32 from congrArg (fun x => x.1.2.1) hFix5,
              naf_ult_const (Nat.lt_trans hBit64 (by decide)) (by decide), decide_eq_false hLt59]
        simp only [hUlt, Bool.not_false, ↓reduceIte] at hPc6
        rw [show (0x6001_190e#32 : BitVec 32) + (28 : Int64).toBitVec.setWidth 32 =
            0x6001_192a#32 from rfl] at hPc6
        obtain ⟨st7, r7, hB7, hL7, hPc7, hR7, hO7, hD7⟩ := boot0Step_alu_regs env tr_naf_str1 hcStr1
          0x6001_192e#32
          (fun r => (nafFixedOfSym r, (r.get .a2).eval, (r.get .a3).eval, (r.get .a4).eval,
            (r.get .a5).eval, (r.get .s1).eval, (r.get .s0).eval))
          (nafFixedOfRf st6.mach.data.regs, st6.mach.data.regs.get .a2, st6.mach.data.regs.get .a3,
           st6.mach.data.regs.get .a4, st6.mach.data.regs.get .a5, st6.mach.data.regs.get .s1,
           st6.mach.data.regs.get .s5 - st6.mach.data.regs.get .s1) hPc6 rfl
        have hFix7 : nafFixedOfRf st7.mach.data.regs = fix0 :=
          (nafFixedOfRf_eq_of_agrees hR7).trans ((congrArg Prod.fst hO7).trans
            (by rw [hR6]; exact hFix5))
        have hOff8 : (BitVec.ofNat 32 (8 * u64Idx) + (8 : Int64).toBitVec.setWidth 32).toNat =
            8 * u64Idx + 8 := by
          rw [show (8 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 8 from rfl,
              ← BitVec.ofNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (naf_u64_off_lt u64Idx 8 hQ4 (by decide))]
        obtain ⟨st8, hB8, hL8, hPc8, hA1_8, hR8, hM8⟩ := boot0Step_lw_word env hPc7 hDecLw8
          (by decide) (by decide)
          ((hR7 .a5).trans ((congrArg (fun x => x.2.2.2.2.1) hO7).trans (by rw [hR6]; exact hA5_5)))
          (by rw [hOff8]; exact (naf_u64_mod4 u64Idx).2.2)
          (by rw [hOff8]; exact naf_u64_off_le40 u64Idx 8 hQ4 (by decide)) hVBuf
          (by rw [hD7, hD6, hD5]; exact hM4)
        rw [show (0x6001_192e#32 : BitVec 32) + BitVec.ofNat 32 2 = 0x6001_1930#32 from rfl] at hPc8
        rw [hOff8, (naf_u64_div4 u64Idx).2.2] at hA1_8
        have hFix8 : nafFixedOfRf st8.mach.data.regs = fix0 :=
          (nafFixedOfRf_eq_of_ne hR8 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hFix7
        obtain ⟨st9, r9, hB9, hL9, hPc9, hR9, hO9, hD9⟩ := boot0Step_alu_regs env tr_naf_str2 hcStr2
          0x6001_193e#32
          (fun r => (nafFixedOfSym r, (r.get .a2).eval, (r.get .a3).eval, (r.get .a4).eval))
          (nafFixedOfRf st8.mach.data.regs, st8.mach.data.regs.get .a2, st8.mach.data.regs.get .a3,
           st8.mach.data.regs.get .a4 |||
             ((st8.mach.data.regs.get .a1 <<< ((0#32 - st8.mach.data.regs.get .s1).toNat % 32)) &&&
               (st8.mach.data.regs.get .s0).sshiftRight 31))
          hPc8 rfl
        have hS0_8 : st8.mach.data.regs.get .s0 = 32#32 - BitVec.ofNat 32 bitIdx := by
          rw [hR8 .s0 (by decide), (hR7 .s0).trans (congrArg (fun x => x.2.2.2.2.2.2) hO7), hR6,
              show st5.mach.data.regs.get .s5 = 32#32 from congrArg (fun x => x.2.1.2.1) hFix5,
              hS1_5]
        have hS1_8 : st8.mach.data.regs.get .s1 = BitVec.ofNat 32 bitIdx :=
          (hR8 .s1 (by decide)).trans ((hR7 .s1).trans
            ((congrArg (fun x => x.2.2.2.2.2.1) hO7).trans (by rw [hR6]; exact hS1_5)))
        have hA4_8 : st8.mach.data.regs.get .a4 =
            (bitBufW (2 * u64Idx + 1)).ushiftRight ((BitVec.ofNat 32 bitIdx).toNat % 32) :=
          (hR8 .a4 (by decide)).trans ((hR7 .a4).trans
            ((congrArg (fun x => x.2.2.2.1) hO7).trans (by rw [hR6]; exact hA4_5)))
        refine ⟨_, st9, hB5.trans ((boot0Steps_one hS6).trans (hB7.trans (hB8.trans hB9))),
          by rw [hL9, hL8, hL7, hL6, hL5], hPc9,
          (nafFixedOfRf_eq_of_agrees hR9).trans ((congrArg Prod.fst hO9).trans hFix8),
          (hR9 .a2).trans ((congrArg (fun x => x.2.1) hO9).trans
            ((hR8 .a2 (by decide)).trans ((hR7 .a2).trans
              ((congrArg (fun x => x.2.1) hO7).trans (by rw [hR6]; exact hA2_5))))),
          (hR9 .a3).trans ((congrArg (fun x => x.2.2.1) hO9).trans
            ((hR8 .a3 (by decide)).trans ((hR7 .a3).trans
              ((congrArg (fun x => x.2.2.1) hO7).trans (by rw [hR6]; exact hA3_5))))),
          by rw [(hR9 .a4).trans (congrArg (fun x => x.2.2.2) hO9), hA4_8, hA1_8, hS1_8, hS0_8]
             simpa only [hPosEq, w] using naf_win_ge59 sNat u64Idx bitIdx
               (bitBufW (2 * u64Idx + 1)) (bitBufW (2 * u64Idx + 2))
               (Nat.le_of_not_lt hLt59) hBit64 hHiW hNxtW,
          ?_⟩
        rw [hD9]; exact sep_ab_c_to_b_ac.symm ▸ hM8
  obtain ⟨km, stM, hBM, hLM, hPcM, hFixM, hA2M, hA3M, hA4M, hMemM⟩ := hToMerge
  -- 5. tr_naf_mrg: 0x6001_193e -> 0x6001_1948
  obtain ⟨stF, rF, hBF, hLF, hPcF, hRF, hOF, hDF⟩ := boot0Step_alu_regs env tr_naf_mrg hcMrg
    0x6001_1948#32
    (fun r => (nafFixedOfSym r, (r.get .a2).eval, (r.get .a3).eval, (r.get .a4).eval,
      (r.get .a1).eval, (r.get .a5).eval))
    (nafFixedOfRf stM.mach.data.regs, stM.mach.data.regs.get .a2, stM.mach.data.regs.get .a3,
     stM.mach.data.regs.get .a4 &&& (31 : Int64).toBitVec.setWidth 32,
     (stM.mach.data.regs.get .a4 &&& (31 : Int64).toBitVec.setWidth 32) +
       stM.mach.data.regs.get .a2,
     ((stM.mach.data.regs.get .a4 &&& (31 : Int64).toBitVec.setWidth 32) +
       stM.mach.data.regs.get .a2) &&& (1 : Int64).toBitVec.setWidth 32)
    hPcM rfl
  have hA4F : stF.mach.data.regs.get .a4 = BitVec.ofNat 32 w :=
    (hRF .a4).trans ((congrArg (fun x => x.2.2.2.1) hOF).trans hA4M)
  have hA1F : stF.mach.data.regs.get .a1 = BitVec.ofNat 32 (w + carry) := by
    rw [(hRF .a1).trans (congrArg (fun x => x.2.2.2.2.1) hOF), hA4M, hA2M, ← BitVec.ofNat_add]
  have hA5F : stF.mach.data.regs.get .a5 = BitVec.ofNat 32 ((w + carry) % 2) := by
    rw [(hRF .a5).trans (congrArg (fun x => x.2.2.2.2.2) hOF), hA4M, hA2M, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show ((1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 1 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hw : w < 32 := Nat.mod_lt _ (by decide)
    rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_of_lt_of_le hw hCarry) (by decide)),
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  exact ⟨_, stF, hB14.trans (hBM.trans hBF), by rw [hLF, hLM, hL14], hPcF,
    (nafFixedOfRf_eq_of_agrees hRF).trans ((congrArg Prod.fst hOF).trans hFixM),
    (hRF .a2).trans ((congrArg (fun x => x.2.1) hOF).trans hA2M),
    (hRF .a3).trans ((congrArg (fun x => x.2.2.1) hOF).trans hA3M),
    hA4F, hA1F, hA5F, by rw [hDF]; exact hMemM⟩

private theorem sub_succ_le_of_le_succ {a b r : Nat} (h1 : b < a) (h2 : a - b ≤ r + 1) :
    a - (b + 1) ≤ r :=
  Nat.le_of_succ_le_succ
    (by rw [Nat.sub_succ, Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt h1)]; exact h2)

/-- Full NAF loop correctness (`0x6001_18f2 → 0x6001_1982`) by induction on `rem ≥ 256 - pos`. -/
private theorem naf5_loop_sound (env : MmioEnv 32)
    {spF pOut pScalar s8 s9 s10 s11 : BitVec 32} {sNat : Nat}
    {bitBufW : Nat → BitVec 32} {loopFr : Mem 32 → Prop}
    (hSNat : sNat < 2 ^ 255)
    (hBuf : ∀ i < 10, (bitBufW i).toNat = (sNat / 2 ^ (32 * i)) % 2 ^ 32)
    (hVNaf : (CryptoRegionV2.byte spF 256 (fun _ => 0)).Valid)
    (hVBuf : (CryptoRegionV2.word (spF + 256#32) 10 bitBufW).Valid) :
    ∀ (rem pos carry : Nat) (st : MmioState 32) (nafB : Nat → UInt8),
      pos < 256 → 256 - pos ≤ rem → carry ≤ 1 →
      st.mach.pc = pc64 0x6001_18f2#32 →
      nafFixedOfRf st.mach.data.regs =
        ((spF, 59#32, 251#32, 0#32), ((spF, pOut, pScalar), (32#32, 256#32, spF + 256#32)),
         ((s8, s9), (s10, s11))) →
      st.mach.data.regs.get .a2 = BitVec.ofNat 32 carry →
      st.mach.data.regs.get .a3 = BitVec.ofNat 32 pos →
      (st.mach.data.dmem =⋆ (CryptoRegionV2.byte spF 256 nafB).asSep ⋆
        (CryptoRegionV2.word (spF + 256#32) 10 bitBufW).asSep ⋆ loopFr) →
      (∀ j < pos, naf5ValidDigit (nafB j)) →
      (∀ j, pos ≤ j → j < 256 → nafB j = 0) →
      nafSumPrefix nafB pos + ((sNat / 2 ^ pos : Nat) + carry : Int) * (2 : Int) ^ pos =
        (sNat : Int) →
      ∃ (k : Nat) (st' : MmioState 32) (nafOut : Nat → UInt8),
        Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 0x6001_1982#32 ∧
        nafFixedOfRf st'.mach.data.regs =
          ((spF, 59#32, 251#32, 0#32), ((spF, pOut, pScalar), (32#32, 256#32, spF + 256#32)),
           ((s8, s9), (s10, s11))) ∧
        (st'.mach.data.dmem =⋆ (CryptoRegionV2.byte spF 256 nafOut).asSep ⋆
          (CryptoRegionV2.word (spF + 256#32) 10 bitBufW).asSep ⋆ loopFr) ∧
        (∀ j < 256, naf5ValidDigit (nafOut j)) ∧ nafSum nafOut = (sNat : Int) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hcEv, hcEvJ, hcOd1, hcOd2, hcOdBack, _, _,
          _, _, _, _, _, _, hDecBnePar, hDecBne256, hDecSb, hDecBltu251, _⟩ := chk_naf_all
  let fix0 := ((spF, 59#32, 251#32, 0#32), ((spF, pOut, pScalar), (32#32, 256#32, spF + 256#32)),
    ((s8, s9), (s10, s11)))
  intro rem
  induction rem with
  | zero => intro pos _ _ _ hP hR; exact absurd hR (Nat.not_le.mpr (Nat.sub_pos_of_lt hP))
  | succ rem ih =>
    intro pos carry st nafB hPos hRem hCarry hPc hFix hA2 hA3 hMem hDig hZero hSum
    obtain ⟨kw, st1, hBW, hLW, hPc1, hFix1, hA2_1, hA3_1, hA4_1, hA1_1, hA5_1, hMem1⟩ :=
      naf5_extract_win env hPos hCarry hBuf hVBuf hPc hFix hA2 hA3 hMem
    let w := (sNat / 2 ^ pos) % 32
    have hwLt : w < 32 := Nat.mod_lt _ (by decide)
    obtain ⟨st2, hS2, hL2, hPc2, hR2, hD2⟩ := boot0Step_bne env hPc1 hDecBnePar (by decide)
    by_cases hPar : (w + carry) % 2 = 0
    · -- Even path: naf[pos] remains 0, pos' = pos + 1, carry unchanged
      have hNe : (st1.mach.data.regs.get .a5 != st1.mach.data.regs.get .x0) = false := by
        rw [hA5_1, hPar]; rfl
      simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hPc2
      rw [show (0x6001_1948#32 : BitVec 32) + BitVec.ofNat 32 2 = 0x6001_194a#32 from rfl] at hPc2
      obtain ⟨st3, r3, hB3, hL3, hPc3, hR3, hO3, hD3⟩ := boot0Step_alu_regs env tr_naf_ev hcEv
        0x6001_194c#32
        (fun r => (nafFixedOfSym r, (r.get .a2).eval, (r.get .a3).eval))
        (nafFixedOfRf st2.mach.data.regs, st2.mach.data.regs.get .a2,
         st2.mach.data.regs.get .a3 + (1 : Int64).toBitVec.setWidth 32) hPc2 rfl
      have hFix3 : nafFixedOfRf st3.mach.data.regs = fix0 :=
        (nafFixedOfRf_eq_of_agrees hR3).trans
          ((congrArg Prod.fst hO3).trans (by rw [hR2]; exact hFix1))
      have hA2_3 : st3.mach.data.regs.get .a2 = BitVec.ofNat 32 carry :=
        (hR3 .a2).trans ((congrArg (fun x => x.2.1) hO3).trans (by rw [hR2]; exact hA2_1))
      have hA3_3 : st3.mach.data.regs.get .a3 = BitVec.ofNat 32 (pos + 1) := by
        rw [(hR3 .a3).trans (congrArg (fun x => x.2.2) hO3), hR2, hA3_1,
            show (1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 1 from rfl, ← BitVec.ofNat_add]
      have hDiv2 : sNat / 2 ^ pos = 2 * (sNat / 2 ^ (pos + 1)) + (sNat / 2 ^ pos) % 2 := by
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; exact (Nat.div_add_mod _ 2).symm
      have hBitEq : (sNat / 2 ^ pos) % 2 = w % 2 := by
        dsimp only [w]; exact (Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 32)).symm
      have hEvNat : sNat / 2 ^ pos + carry = 2 * (sNat / 2 ^ (pos + 1) + carry) := by
        rw [hDiv2, hBitEq, Nat.mul_add]
        cases carry with
        | zero => rw [Nat.add_zero] at hPar; rw [hPar, Nat.add_zero, Nat.add_zero]
        | succ c =>
          cases c with
          | zero =>
            have hw1 : w % 2 = 1 := by
              rcases Nat.mod_two_eq_zero_or_one w with h0 | h1
              · rw [Nat.add_mod, h0] at hPar; cases hPar
              · exact h1
            rw [hw1, Nat.add_assoc]
          | succ _ => exact absurd hCarry (Nat.not_le.mpr (Nat.succ_lt_succ (Nat.succ_pos _)))
      have hEvStep : ((sNat / 2 ^ pos : Nat) + carry : Int) =
          2 * ((sNat / 2 ^ (pos + 1) : Nat) + carry : Int) := by exact_mod_cast hEvNat
      have hSumNext : nafSumPrefix nafB (pos + 1) +
          ((sNat / 2 ^ (pos + 1) : Nat) + carry : Int) * (2 : Int) ^ (pos + 1) = (sNat : Int) := by
        rw [nafSumPrefix, hZero pos (Nat.le_refl _) hPos]
        change nafSumPrefix nafB pos + (0 : Int) * _ + _ = _
        rw [Int.zero_mul, Int.add_zero, show (2 : Int) ^ (pos + 1) = 2 * (2 : Int) ^ pos by
              rw [Int.pow_succ, Int.mul_comm], ← Int.mul_assoc,
            show ((sNat / 2 ^ (pos + 1) : Nat) + carry : Int) * 2 =
              2 * ((sNat / 2 ^ (pos + 1) : Nat) + carry : Int) by rw [Int.mul_comm], ← hEvStep]
        exact hSum
      have hDigNext : ∀ j < pos + 1, naf5ValidDigit (nafB j) := fun j hj => by
        by_cases hlt : j < pos
        · exact hDig j hlt
        · have heq : j = pos := Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.le_of_not_lt hlt)
          subst heq; left; rw [hZero j (Nat.le_refl _) hPos]; rfl
      obtain ⟨st4, hS4, hL4, hPc4, hR4, hD4⟩ := boot0Step_bne env hPc3 hDecBne256 (by decide)
      by_cases hEnd : pos + 1 < 256
      · have hNe256 : (st3.mach.data.regs.get .a3 != st3.mach.data.regs.get .s6) = true := by
          rw [hA3_3, show st3.mach.data.regs.get .s6 = 256#32 from
            congrArg (fun x => x.2.1.2.2.1) hFix3]
          simp only [bne_iff_ne, ne_eq]; intro hEq; have hT := congrArg BitVec.toNat hEq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hEnd (by decide))] at hT
          exact Nat.ne_of_lt hEnd hT
        simp only [hNe256, ↓reduceIte] at hPc4
        rw [show (0x6001_194c#32 : BitVec 32) + (-90 : Int64).toBitVec.setWidth 32 =
            0x6001_18f2#32 from rfl] at hPc4
        obtain ⟨kr, stR, nafOut, hBR, hLR, hPcR, hFixR, hMemR, hDigR, hSumR⟩ :=
          ih (pos + 1) carry st4 nafB hEnd (sub_succ_le_of_le_succ hPos hRem) hCarry hPc4
            (by rw [hR4]; exact hFix3) (by rw [hR4]; exact hA2_3) (by rw [hR4]; exact hA3_3)
            (by rw [hD4, hD3, hD2]; exact hMem1) hDigNext
            (fun j h1 h2 => hZero j (Nat.le_trans (Nat.le_succ pos) h1) h2) hSumNext
        exact ⟨_, stR, nafOut,
          hBW.trans ((boot0Steps_one hS2).trans (hB3.trans ((boot0Steps_one hS4).trans hBR))),
          by rw [hLR, hL4, hL3, hL2, hLW], hPcR, hFixR, hMemR, hDigR, hSumR⟩
      · have hPos255 : pos = 255 :=
          Nat.le_antisymm (Nat.le_of_lt_succ hPos) (Nat.le_of_succ_le_succ (Nat.le_of_not_lt hEnd))
        have hEq256 : (st3.mach.data.regs.get .a3 != st3.mach.data.regs.get .s6) = false := by
          rw [hA3_3, hPos255, show st3.mach.data.regs.get .s6 = 256#32 from
            congrArg (fun x => x.2.1.2.2.1) hFix3]; decide
        simp only [hEq256, Bool.false_eq_true, ↓reduceIte] at hPc4
        rw [show (0x6001_194c#32 : BitVec 32) + BitVec.ofNat 32 4 = 0x6001_1950#32 from rfl] at hPc4
        obtain ⟨st5, r5, hB5, hL5, hPc5, hR5, hO5, hD5⟩ := boot0Step_alu_regs env tr_naf_ev_j hcEvJ
          0x6001_1982#32 nafFixedOfSym (nafFixedOfRf st4.mach.data.regs) hPc4 rfl
        have hC0 : carry = 0 := by
          have hw0 : w = 0 := by dsimp only [w]; rw [hPos255, Nat.div_eq_of_lt hSNat]
          rw [hw0, Nat.zero_add] at hPar
          cases carry with
          | zero => rfl
          | succ c => cases c with
            | zero => cases hPar
            | succ _ => exact absurd hCarry (Nat.not_le.mpr (Nat.succ_lt_succ (Nat.succ_pos _)))
        have hDiv256 : sNat / 2 ^ 256 = 0 :=
          Nat.div_eq_of_lt (Nat.lt_trans hSNat (Nat.pow_lt_pow_right (by decide) (by decide)))
        have hSumFin : nafSum nafB = (sNat : Int) := by
          unfold nafSum; rw [hPos255, hC0, hDiv256] at hSumNext; simpa using hSumNext
        exact ⟨_, st5, nafB,
          hBW.trans ((boot0Steps_one hS2).trans (hB3.trans ((boot0Steps_one hS4).trans hB5))),
          by rw [hL5, hL4, hL3, hL2, hLW], hPc5,
          (nafFixedOfRf_eq_of_agrees hR5).trans (hO5.trans (by rw [hR4]; exact hFix3)),
          by rw [hD5, hD4, hD3, hD2]; exact hMem1,
          by simpa [hPos255] using hDigNext, hSumFin⟩
    · -- Odd path: write signed digit to naf[pos], pos' = pos + 5
      have hOdd : (w + carry) % 2 = 1 :=
        (Nat.mod_two_eq_zero_or_one (w + carry)).elim (fun h0 => absurd h0 hPar) id
      have hNe : (st1.mach.data.regs.get .a5 != st1.mach.data.regs.get .x0) = true := by
        rw [hA5_1, hOdd, show st1.mach.data.regs.get .x0 = 0#32 from rfl]; decide
      simp only [hNe, ↓reduceIte] at hPc2
      rw [show (0x6001_1948#32 : BitVec 32) + (10 : Int64).toBitVec.setWidth 32 =
          0x6001_1952#32 from rfl] at hPc2
      obtain ⟨st3, r3, hB3, hL3, hPc3, hR3, hO3, hD3⟩ := boot0Step_alu_regs env tr_naf_od1 hcOd1
        0x6001_1974#32
        (fun r => (nafFixedOfSym r, (r.get .a2).eval, (r.get .a3).eval, (r.get .a1).eval,
          (r.get .a4).eval))
        (nafFixedOfRf st2.mach.data.regs,
         let c1 := if (st2.mach.data.regs.get .a1).ult (st2.mach.data.regs.get .a4)
                   then 1#32 else 0#32
         let c2 := c1 + st2.mach.data.regs.get .a7
         let g := (if (st2.mach.data.regs.get .a1).ult ((16 : Int64).toBitVec.setWidth 32)
                   then 1#32 else 0#32) ^^^ (1 : Int64).toBitVec.setWidth 32
         (if (0#32 : BitVec 32).ult c2 then 1#32 else 0#32) ||| g,
         st2.mach.data.regs.get .a3,
         let c1 := if (st2.mach.data.regs.get .a1).ult (st2.mach.data.regs.get .a4)
                   then 1#32 else 0#32
         let c2 := c1 + st2.mach.data.regs.get .a7
         let g := (if (st2.mach.data.regs.get .a1).ult ((16 : Int64).toBitVec.setWidth 32)
                   then 1#32 else 0#32) ^^^ (1 : Int64).toBitVec.setWidth 32
         let nc := (if (0#32 : BitVec 32).ult c2 then 1#32 else 0#32) ||| g
         st2.mach.data.regs.get .a1 + ((0#32 - nc) &&& (224 : Int64).toBitVec.setWidth 32),
         st2.mach.data.regs.get .s2 + st2.mach.data.regs.get .a3)
        hPc2 rfl
      have hFix3 : nafFixedOfRf st3.mach.data.regs = fix0 :=
        (nafFixedOfRf_eq_of_agrees hR3).trans
          ((congrArg Prod.fst hO3).trans (by rw [hR2]; exact hFix1))
      have hA3_3 : st3.mach.data.regs.get .a3 = BitVec.ofNat 32 pos :=
        (hR3 .a3).trans ((congrArg (fun x => x.2.2.1) hO3).trans (by rw [hR2]; exact hA3_1))
      have hA4_3 : st3.mach.data.regs.get .a4 = spF + BitVec.ofNat 32 pos := by
        rw [(hR3 .a4).trans (congrArg (fun x => x.2.2.2.2) hO3), hR2,
            show st1.mach.data.regs.get .s2 = spF from congrArg (fun x => x.2.1.1.1) hFix1, hA3_1]
      have hBlk := naf_odd_block w carry hwLt hCarry hOdd
      let newC := if w + carry < 16 then 0 else 1
      have hA2_3 : st3.mach.data.regs.get .a2 = BitVec.ofNat 32 newC := by
        have hRaw := (hR3 .a2).trans (congrArg (fun x => x.2.1) hO3)
        dsimp only at hRaw
        rw [hR2, hA1_1, hA4_1, show st1.mach.data.regs.get .a7 = 0#32 from
            congrArg (fun x => x.1.2.2.2) hFix1] at hRaw
        rw [hRaw, BitVec.ofNat_add]; exact hBlk.1
      let dByte := UInt8.ofBitVec ((st3.mach.data.regs.get .a1).setWidth 8)
      have hDByteEq : dByte = UInt8.ofBitVec
          ((BitVec.ofNat 32 w + BitVec.ofNat 32 carry +
            ((0#32 - ((if (0#32 : BitVec 32).ult
              ((if (BitVec.ofNat 32 w + BitVec.ofNat 32 carry).ult (BitVec.ofNat 32 w)
                then 1#32 else 0#32) + 0#32) then 1#32 else 0#32) |||
              ((if (BitVec.ofNat 32 w + BitVec.ofNat 32 carry).ult
                ((16 : Int64).toBitVec.setWidth 32) then 1#32 else 0#32) ^^^
                (1 : Int64).toBitVec.setWidth 32))) &&&
              (224 : Int64).toBitVec.setWidth 32)).setWidth 8) := by
        dsimp only [dByte]; congr 2
        have hRaw := (hR3 .a1).trans (congrArg (fun x => x.2.2.2.1) hO3)
        dsimp only at hRaw
        rw [hRaw, hR2, hA1_1, hA4_1,
            show st1.mach.data.regs.get .a7 = 0#32 from congrArg (fun x => x.1.2.2.2) hFix1,
            BitVec.ofNat_add]
      have hDVal : i8Val dByte =
          (if w + carry < 16 then (w + carry : Int) else (w + carry : Int) - 32) := by
        rw [hDByteEq]; exact hBlk.2.1
      have hDDig : naf5ValidDigit dByte := Or.inr (by rw [hDByteEq]; exact hBlk.2.2)
      -- SB a1, 0(a4) at 0x6001_1974 -> 0x6001_1978
      have hOffPos : (BitVec.ofNat 32 pos + (0 : Int64).toBitVec.setWidth 32).toNat = pos := by
        rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hPos (by decide))]
      have hVNafCur : (CryptoRegionV2.byte spF 256 nafB).Valid := hVNaf
      obtain ⟨st4, hB4, hL4, hPc4, hR4, hM4⟩ := boot0Step_sb_byte env
        (fr := (CryptoRegionV2.word (spF + 256#32) 10 bitBufW).asSep ⋆ loopFr)
        hPc3 hDecSb (by decide) (by decide) hA4_3 (by rw [hOffPos]; exact hPos) hVNafCur
        (by rw [hD3, hD2]; exact sep_assoc_mem ▸ hMem1)
      rw [show (0x6001_1974#32 : BitVec 32) + BitVec.ofNat 32 4 = 0x6001_1978#32 from rfl] at hPc4
      let nafB' : Nat → UInt8 := fun j => if j == pos then dByte else nafB j
      have hM4' : st4.mach.data.dmem =⋆ (CryptoRegionV2.byte spF 256 nafB').asSep ⋆
          (CryptoRegionV2.word (spF + 256#32) 10 bitBufW).asSep ⋆ loopFr := by
        rw [hOffPos] at hM4; exact sep_assoc_mem.symm ▸ hM4
      -- tr_naf_od2: 0x6001_1978 -> 0x6001_197e
      obtain ⟨st5, r5, hB5, hL5, hPc5, hR5, hO5, hD5⟩ := boot0Step_alu_regs env tr_naf_od2 hcOd2
        0x6001_197e#32
        (fun r => (nafFixedOfSym r, (r.get .a2).eval, (r.get .a3).eval, (r.get .a1).eval))
        (((st4.mach.data.regs.get .sp, st4.mach.data.regs.get .a0, st4.mach.data.regs.get .a6,
           0#32), (nafFixedOfRf st4.mach.data.regs).2), st4.mach.data.regs.get .a2,
         st4.mach.data.regs.get .a3,
         st4.mach.data.regs.get .a3 + (5 : Int64).toBitVec.setWidth 32) hPc4 rfl
      have hFix4 : nafFixedOfRf st4.mach.data.regs = fix0 := by
        unfold nafFixedOfRf at hFix3 ⊢
        rw [hR4 .sp, hR4 .a0, hR4 .a6, hR4 .a7, hR4 .s2, hR4 .s3, hR4 .s4, hR4 .s5,
            hR4 .s6, hR4 .s7, hR4 .s8, hR4 .s9, hR4 .s10, hR4 .s11]; exact hFix3
      have hFix5 : nafFixedOfRf st5.mach.data.regs = fix0 := by
        have hF := (nafFixedOfRf_eq_of_agrees hR5).trans (congrArg Prod.fst hO5)
        dsimp only at hF
        rw [hF, congrArg Prod.snd hFix4,
            show st4.mach.data.regs.get .sp = spF from congrArg (fun x => x.1.1) hFix4,
            show st4.mach.data.regs.get .a0 = 59#32 from congrArg (fun x => x.1.2.1) hFix4,
            show st4.mach.data.regs.get .a6 = 251#32 from congrArg (fun x => x.1.2.2.1) hFix4]
      have hA2_5 : st5.mach.data.regs.get .a2 = BitVec.ofNat 32 newC :=
        (hR5 .a2).trans ((congrArg (fun x => x.2.1) hO5).trans ((hR4 .a2).trans hA2_3))
      have hA3_5 : st5.mach.data.regs.get .a3 = BitVec.ofNat 32 pos :=
        (hR5 .a3).trans ((congrArg (fun x => x.2.2.1) hO5).trans ((hR4 .a3).trans hA3_3))
      have hA1_5 : st5.mach.data.regs.get .a1 = BitVec.ofNat 32 (pos + 5) := by
        rw [(hR5 .a1).trans (congrArg (fun x => x.2.2.2) hO5), hR4 .a3, hA3_3,
            show (5 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 5 from rfl, ← BitVec.ofNat_add]
      -- Value identity for the odd step
      have hStepVal : i8Val dByte + 32 * (newC : Int) = (w : Int) + (carry : Int) := by
        rw [hDVal]; dsimp only [newC]
        by_cases h16 : w + carry < 16
        · simp only [h16, ↓reduceIte, Int.natCast_zero, Int.mul_zero, Int.add_zero]
        · simp only [h16, ↓reduceIte, Int.natCast_one, Int.mul_one, Int.sub_add_cancel]
      have hDiv32 : sNat / 2 ^ pos = 32 * (sNat / 2 ^ (pos + 5)) + w := by
        dsimp only [w]; rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
        exact (Nat.div_add_mod _ 32).symm
      have hSumPos1 : nafSumPrefix nafB' (pos + 1) +
          ((sNat / 2 ^ (pos + 5) : Nat) + newC : Int) * (2 : Int) ^ (pos + 5) = (sNat : Int) := by
        rw [nafSumPrefix, nafSumPrefix_congr (g := nafB) pos (fun j hj => by
          dsimp only [nafB']
          simp only [beq_false_of_ne (Nat.ne_of_lt hj), Bool.false_eq_true, ↓reduceIte])]
        have hAt : nafB' pos = dByte := by
          dsimp only [nafB']; simp only [beq_self_eq_true, ↓reduceIte]
        rw [hAt, show (2 : Int) ^ (pos + 5) = 32 * (2 : Int) ^ pos by
              rw [Int.pow_add, show (2 : Int) ^ 5 = 32 by decide, Int.mul_comm],
            ← Int.mul_assoc]
        have hDiv32I : ((sNat / 2 ^ pos : Nat) : Int) =
            32 * ((sNat / 2 ^ (pos + 5) : Nat) : Int) + (w : Int) := by
          exact_mod_cast hDiv32
        have hLin : i8Val dByte * (2 : Int) ^ pos +
            ((sNat / 2 ^ (pos + 5) : Nat) + newC : Int) * 32 * (2 : Int) ^ pos =
            ((sNat / 2 ^ pos : Nat) + carry : Int) * (2 : Int) ^ pos := by
          rw [← Int.add_mul]; congr 1
          rw [Int.add_mul, Int.mul_comm ((sNat / 2 ^ (pos + 5) : Nat) : Int) 32,
              Int.mul_comm (newC : Int) 32, Int.add_left_comm, hStepVal, ← Int.add_assoc, ← hDiv32I]
        rw [Int.add_assoc, hLin]; exact hSum
      have hDigPos1 : ∀ j < pos + 1, naf5ValidDigit (nafB' j) := by
        intro j hj; dsimp only [nafB']
        by_cases hlt : j < pos
        · simp only [beq_false_of_ne (Nat.ne_of_lt hlt), Bool.false_eq_true, ↓reduceIte]
          exact hDig j hlt
        · have heq : j = pos := Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.le_of_not_lt hlt)
          subst heq; simp only [beq_self_eq_true, ↓reduceIte]; exact hDDig
      have hZeroAfter : ∀ j, pos + 1 ≤ j → j < 256 → nafB' j = 0 := by
        intro j h1 h2; dsimp only [nafB']
        simp only [beq_false_of_ne (Nat.ne_of_gt h1), Bool.false_eq_true, ↓reduceIte]
        exact hZero j (Nat.le_trans (Nat.le_succ pos) h1) h2
      -- BLTU a3, a6 (251) at 0x6001_197e
      obtain ⟨st6, hS6, hL6, hPc6, hR6, hD6⟩ := boot0Step_bltu env hPc5 hDecBltu251 (by decide)
      by_cases hLt251 : pos < 251
      · have hUlt : (st5.mach.data.regs.get .a3).ult (st5.mach.data.regs.get .a6) = true := by
          rw [hA3_5, show st5.mach.data.regs.get .a6 = 251#32 from
                congrArg (fun x => x.1.2.2.1) hFix5,
              naf_ult_const (Nat.lt_trans hPos (by decide)) (by decide), decide_eq_true hLt251]
        simp only [hUlt, ↓reduceIte] at hPc6
        rw [show (0x6001_197e#32 : BitVec 32) + (-142 : Int64).toBitVec.setWidth 32 =
            0x6001_18f0#32 from rfl] at hPc6
        obtain ⟨st7, r7, hB7, hL7, hPc7, hR7, hO7, hD7⟩ := boot0Step_alu_regs env tr_naf_od_back
          hcOdBack 0x6001_18f2#32
          (fun r => (nafFixedOfSym r, (r.get .a2).eval, (r.get .a3).eval))
          (nafFixedOfRf st6.mach.data.regs, st6.mach.data.regs.get .a2,
           0#32 + st6.mach.data.regs.get .a1) hPc6 rfl
        have hPos5Lt : pos + 5 < 256 := Nat.add_lt_add_right hLt251 5
        have hSum5 : nafSumPrefix nafB' (pos + 5) +
            ((sNat / 2 ^ (pos + 5) : Nat) + newC : Int) * (2 : Int) ^ (pos + 5) = (sNat : Int) := by
          have hZ4 : nafSumPrefix nafB' ((pos + 1) + 4) = nafSumPrefix nafB' (pos + 1) :=
            nafSumPrefix_zeros (pos + 1) 4 (fun j h1 h2 => hZeroAfter j h1
              (Nat.lt_trans h2 (Nat.add_assoc pos 1 4 ▸ hPos5Lt)))
          rw [show pos + 5 = (pos + 1) + 4 by rw [Nat.add_assoc], hZ4]; exact hSumPos1
        have hDig5 : ∀ j < pos + 5, naf5ValidDigit (nafB' j) := by
          intro j hj
          by_cases h1 : j < pos + 1
          · exact hDigPos1 j h1
          · left; rw [hZeroAfter j (Nat.le_of_not_lt h1) (Nat.lt_trans hj hPos5Lt)]; rfl
        have hRem5 : 256 - (pos + 5) ≤ rem :=
          Nat.le_trans (Nat.sub_le_sub_left (Nat.add_le_add_left (by decide : 1 ≤ 5) pos) 256)
            (sub_succ_le_of_le_succ hPos hRem)
        have hNCLe : newC ≤ 1 := by
          dsimp only [newC]
          by_cases h16 : w + carry < 16 <;> simp only [h16, ↓reduceIte] <;> decide
        obtain ⟨kr, stR, nafOut, hBR, hLR, hPcR, hFixR, hMemR, hDigR, hSumR⟩ :=
          ih (pos + 5) newC st7 nafB' hPos5Lt hRem5 hNCLe hPc7
            ((nafFixedOfRf_eq_of_agrees hR7).trans ((congrArg Prod.fst hO7).trans
              (by rw [hR6]; exact hFix5)))
            ((hR7 .a2).trans ((congrArg (fun x => x.2.1) hO7).trans (by rw [hR6]; exact hA2_5)))
            (by rw [(hR7 .a3).trans (congrArg (fun x => x.2.2) hO7), hR6, hA1_5, BitVec.zero_add])
            (by rw [hD7, hD6, hD5]; exact hM4') hDig5
            (fun j h1 h2 => hZeroAfter j (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 5) pos)
              h1) h2) hSum5
        exact ⟨_, stR, nafOut,
          hBW.trans ((boot0Steps_one hS2).trans (hB3.trans (hB4.trans (hB5.trans
            ((boot0Steps_one hS6).trans (hB7.trans hBR)))))),
          by rw [hLR, hL7, hL6, hL5, hL4, hL3, hL2, hLW], hPcR, hFixR, hMemR, hDigR, hSumR⟩
      · have hUlt : (st5.mach.data.regs.get .a3).ult (st5.mach.data.regs.get .a6) = false := by
          rw [hA3_5, show st5.mach.data.regs.get .a6 = 251#32 from
                congrArg (fun x => x.1.2.2.1) hFix5,
              naf_ult_const (Nat.lt_trans hPos (by decide)) (by decide), decide_eq_false hLt251]
        simp only [hUlt, Bool.false_eq_true, ↓reduceIte] at hPc6
        rw [show (0x6001_197e#32 : BitVec 32) + BitVec.ofNat 32 4 = 0x6001_1982#32 from rfl] at hPc6
        have hGe251 : 251 ≤ pos := Nat.le_of_not_lt hLt251
        have hDivLt16 : sNat / 2 ^ pos < 16 := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
          have hP : (2 : Nat) ^ 255 ≤ 16 * 2 ^ pos := by
            rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_add]
            exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hGe251 4)
          exact Nat.lt_of_lt_of_le hSNat hP
        have hNC0 : newC = 0 := by
          have hwEq : w = sNat / 2 ^ pos := Nat.mod_eq_of_lt (Nat.lt_trans hDivLt16 (by decide))
          have hLe16 : w + carry ≤ 16 :=
            Nat.add_le_add (Nat.le_of_lt_succ (hwEq ▸ hDivLt16)) hCarry
          have hNe16 : w + carry ≠ 16 := fun h => by rw [h] at hOdd; cases hOdd
          dsimp only [newC]; simp only [Nat.lt_of_le_of_ne hLe16 hNe16, ↓reduceIte]
        have hDiv5 : sNat / 2 ^ (pos + 5) = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hSNat
          (Nat.pow_le_pow_right (by decide)
            (Nat.le_trans (by decide : 255 ≤ 251 + 5) (Nat.add_le_add_right hGe251 5))))
        have hSumFin : nafSum nafB' = (sNat : Int) := by
          unfold nafSum
          have h256 : 256 = (pos + 1) + (255 - pos) := by
            rw [Nat.add_right_comm, Nat.add_sub_of_le (Nat.le_of_lt_succ hPos)]
          have hZ : nafSumPrefix nafB' ((pos + 1) + (255 - pos)) = nafSumPrefix nafB' (pos + 1) :=
            nafSumPrefix_zeros (pos + 1) (255 - pos) (fun j h1 h2 => hZeroAfter j h1 (h256 ▸ h2))
          rw [h256, hZ]
          rw [hNC0, hDiv5] at hSumPos1; simpa using hSumPos1
        have hDigFin : ∀ j < 256, naf5ValidDigit (nafB' j) := by
          intro j hj
          by_cases h1 : j < pos + 1
          · exact hDigPos1 j h1
          · left; rw [hZeroAfter j (Nat.le_of_not_lt h1) hj]; rfl
        exact ⟨_, st6, nafB',
          hBW.trans ((boot0Steps_one hS2).trans (hB3.trans (hB4.trans (hB5.trans
            (boot0Steps_one hS6))))),
          by rw [hL6, hL5, hL4, hL3, hL2, hLW], hPc6, by rw [hR6]; exact hFix5,
          by rw [hD6, hD5]; exact hM4', hDigFin, hSumFin⟩

private theorem cal_top4_nw {spCal : BitVec 32} {calWords : Nat} (hCal : 4 ≤ calWords)
    (hCalNW : spCal.toNat + 4 * calWords < 2 ^ 32) :
    (spCal + BitVec.ofNat 32 (4 * (calWords - 4))).toNat + 16 < 2 ^ 32 := by
  have h4 : 4 * (calWords - 4) + 16 = 4 * calWords := by
    rw [show (16 : Nat) = 4 * 4 from rfl, ← Nat.mul_add, Nat.sub_add_cancel hCal]
  have hL1 : 4 * (calWords - 4) < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 16) (h4 ▸ Nat.le_add_left _ _)) hCalNW
  have hL2 : spCal.toNat + 4 * (calWords - 4) < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 16))
      (by rw [Nat.add_assoc, h4]; exact Nat.le_of_lt hCalNW)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL1, Nat.mod_eq_of_lt hL2,
      Nat.add_assoc, h4]
  exact hCalNW

private theorem rvCal_mem :
    .s2 ∈ rvCalleeSaved ∧ .s3 ∈ rvCalleeSaved ∧ .s4 ∈ rvCalleeSaved ∧ .s5 ∈ rvCalleeSaved ∧
    .s6 ∈ rvCalleeSaved ∧ .s7 ∈ rvCalleeSaved ∧ .s8 ∈ rvCalleeSaved ∧ .s9 ∈ rvCalleeSaved ∧
    .s10 ∈ rvCalleeSaved ∧ .s11 ∈ rvCalleeSaved := by
  simp only [rvCalleeSaved, List.mem_cons, or_true, true_or, and_self]

private theorem naf5_setup (env : MmioEnv 32)
    (calWords : Nat) (hCal : 4 ≤ calWords)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spCal pOut pScalar : BitVec 32) (calW stkW : Nat → BitVec 32)
    (outInit sB : Nat → UInt8) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_SCALAR_NAF5)
    (hSp : st.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 84)))
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pScalar)
    (hRa : st.mach.data.regs.get .ra = ra)
    (hVCal : (CryptoRegionV2.word spCal calWords calW).Valid)
    (hCalNW : spCal.toNat + 4 * calWords < 2 ^ 32)
    (hVStk : (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 84 stkW).Valid)
    (hScAl : pScalar.toNat % 4 = 0) (hScNW : pScalar.toNat + 32 < 2 ^ 32)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal calWords calW).asSep ⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 84 stkW).asSep ⋆
      (CryptoRegionV2.byte pOut 256 outInit).asSep ⋆
      (CryptoRegionV2.byte pScalar 32 sB).asSep ⋆ frame) :
    let spF : BitVec 32 := spCal + BitVec.ofNat 32 (4 * calWords)
    let bitBufW : Nat → BitVec 32 := fun i => if i < 8 then leBytesToWord sB i else 0#32
    ∃ (k : Nat) (st5 : MmioState 32) (cW1 svW : Nat → BitVec 32),
      Boot0Steps env k st st5 ∧ st5.mmioLog = st.mmioLog ∧ st5.mach.pc = pc64 0x6001_18f2#32 ∧
      nafFixedOfRf st5.mach.data.regs =
        ((spF, 59#32, 251#32, 0#32), ((spF, pOut, pScalar), (32#32, 256#32, spF + 256#32)),
         ((st.mach.data.regs.X24, st.mach.data.regs.X25),
          (st.mach.data.regs.X26, st.mach.data.regs.X27))) ∧
      st5.mach.data.regs.get .a2 = 0#32 ∧ st5.mach.data.regs.get .a3 = 0#32 ∧
      svW 0 = st.mach.data.regs.X23 ∧ svW 1 = st.mach.data.regs.X22 ∧
      svW 2 = st.mach.data.regs.X21 ∧ svW 3 = st.mach.data.regs.X20 ∧
      svW 4 = st.mach.data.regs.X19 ∧ svW 5 = st.mach.data.regs.X18 ∧
      svW 6 = st.mach.data.regs.X9 ∧ svW 7 = st.mach.data.regs.X8 ∧ svW 8 = ra ∧
      (st5.mach.data.dmem =⋆
        (CryptoRegionV2.byte spF 256 (fun _ => 0)).asSep ⋆
        (CryptoRegionV2.word (spF + 256#32) 10 bitBufW).asSep ⋆
        ((CryptoRegionV2.word spCal calWords cW1).asSep ⋆
         (CryptoRegionV2.word (spF + 296#32) 1 (fun i => stkW (74 + i))).asSep ⋆
         (CryptoRegionV2.word (spF + 300#32) 9 svW).asSep ⋆
         (CryptoRegionV2.byte pOut 256 outInit).asSep ⋆
         (CryptoRegionV2.byte pScalar 32 sB).asSep ⋆ frame)) := by
  intro spF bitBufW
  obtain ⟨hcPro1, hcPro2, hcBuf1, hcBuf2, hcInit, _⟩ := chk_naf_all
  have hSpF : (spF + 300#32) + 36#32 = spCal + BitVec.ofNat 32 (4 * (calWords + 84)) := by
    dsimp only [spF]
    rw [BitVec.add_assoc, BitVec.add_assoc,
        show (300#32 : BitVec 32) + 36#32 = BitVec.ofNat 32 (4 * 84) from rfl,
        ← BitVec.ofNat_add, ← Nat.mul_add]
  have hVSl : ∀ o m w, 0 < m → o + m ≤ 84 →
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * o)) m w).Valid := fun o m _ hm ho =>
    wordRegionV2_valid_offset (off := o) (m := m) hVStk hm ho
  have hSplitStk : (CryptoRegionV2.word spF 84 stkW).asSep =
      (CryptoRegionV2.word spF 64 stkW).asSep ⋆
      (CryptoRegionV2.word (spF + 256#32) 8 (fun i => stkW (64 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 288#32) 2 (fun i => stkW (72 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 296#32) 1 (fun i => stkW (74 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 300#32) 9 (fun i => stkW (75 + i))).asSep := by
    have h0 := wordRegionV2_split_at spF 64 20 stkW (by decide)
    have h1 := wordRegionV2_split_at (spF + 256#32) 8 12 (fun i => stkW (64 + i)) (by decide)
    have h2 := wordRegionV2_split_at (spF + 288#32) 2 10 (fun i => stkW (72 + i)) (by decide)
    have h3 := wordRegionV2_split_at (spF + 296#32) 1 9 (fun i => stkW (74 + i)) (by decide)
    rw [show (spF + 256#32) + BitVec.ofNat 32 (4 * 8) = spF + 288#32 by
      rw [BitVec.add_assoc]; rfl] at h1
    rw [show (spF + 288#32) + BitVec.ofNat 32 (4 * 2) = spF + 296#32 by
      rw [BitVec.add_assoc]; rfl] at h2
    rw [show (spF + 296#32) + BitVec.ofNat 32 (4 * 1) = spF + 300#32 by
      rw [BitVec.add_assoc]; rfl] at h3
    rw [h0, show BitVec.ofNat 32 (4 * 64) = 256#32 from rfl, h1,
        wordRegionV2_congr _ 12 _ (fun i => stkW (72 + i)) (fun i _ => by rw [← Nat.add_assoc]), h2,
        wordRegionV2_congr _ 10 _ (fun i => stkW (74 + i)) (fun i _ => by rw [← Nat.add_assoc]), h3,
        wordRegionV2_congr _ 9 _ (fun i => stkW (75 + i)) (fun i _ => by rw [← Nat.add_assoc])]
    simp only [Std.ExtHashMap.sep_assoc]
  let rC w := (CryptoRegionV2.word spCal calWords w).asSep
  let rPad := (CryptoRegionV2.word (spF + 296#32) 1 (fun i => stkW (74 + i))).asSep
  let rOut b := (CryptoRegionV2.byte pOut 256 b).asSep
  let rSc := (CryptoRegionV2.byte pScalar 32 sB).asSep
  let frPro := rC calW ⋆ (CryptoRegionV2.word spF 64 stkW).asSep ⋆
    (CryptoRegionV2.word (spF + 256#32) 8 (fun i => stkW (64 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 288#32) 2 (fun i => stkW (72 + i))).asSep ⋆
    rPad ⋆ rOut outInit ⋆ rSc ⋆ frame
  have hM0 : st.mach.data.dmem =⋆
      (CryptoRegionV2.word (spF + 300#32) 9 (fun i => stkW (75 + i))).asSep ⋆ frPro := by
    rw [hSplitStk] at hMem; dsimp only [frPro, rC, rPad, rOut, rSc] at hMem ⊢
    simp only [Std.ExtHashMap.sep_assoc] at hMem ⊢
    rw [sep_pull6] at hMem; exact hMem
  let rf0 := st.mach.data.regs
  let r0P := mkCryptoRegsV2 rf0 [(.sp, .ptr 0 (spF + 300#32) 36#32), (.a0, .val pOut),
    (.a1, .val pScalar), (.ra, .val ra)]
  let m0P : CryptoMemV2 :=
    ⟨.word (spF + 300#32) 9 (fun i => stkW (75 + i)), .empty, .empty, .empty, .empty, .empty⟩
  let sumPro1 (cs : CryptoSymStateV2) :=
    match cs with
    | ⟨pc, r, ⟨reg0, r1, r2, r3, r4, r5⟩⟩ =>
      let sw := match reg0 with | .word _ _ w => w | _ => fun _ => 0#32
      (wordRegMeta reg0, r1, r2, r3, r4, r5, pc, (r.get .sp).eval,
       (r.get .a0).eval, (r.get .a1).eval,
       (r.get .s8).eval, (r.get .s9).eval, (r.get .s10).eval, (r.get .s11).eval,
       sw 0, sw 1, sw 2, sw 3, sw 4, sw 5, sw 6, sw 7, sw 8)
  have hSpNeg : (spF + 300#32) + (36#32 + (-336 : Int64).toBitVec.setWidth 32) = spF := by
    rw [BitVec.add_assoc]; exact BitVec.add_zero spF
  obtain ⟨⟨_, rP0, ⟨regP0, rP1m, rP2m, rP3m, rP4m, rP5m⟩⟩, st1a, hB1a, hL1a, ⟨hPc1a, hAg1a, hM1a⟩,
          hCk1a⟩ :=
    cryptoSymTraceV2_checkpoint env tr_naf_pro1 hcPro1 ⟨PC_SCALAR_NAF5, r0P, m0P⟩ frPro st sumPro1
      (some (spF + 300#32, 9), .empty, .empty, .empty, .empty, .empty,
       0x6001_18a8#32, (spF + 300#32) + (36#32 + (-336 : Int64).toBitVec.setWidth 32),
       pOut, pScalar, rf0.X24, rf0.X25, rf0.X26, rf0.X27,
       rf0.X23, rf0.X22, rf0.X21, rf0.X20, rf0.X19, rf0.X18, rf0.X9, rf0.X8, ra)
      ⟨hPc, by
        apply mkCryptoRegsV2_agrees; intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact ⟨by dsimp only; decide, hSp.trans hSpF.symm, rfl⟩
        · exact ⟨by dsimp only; decide, hA0, trivial⟩
        · exact ⟨by dsimp only; decide, hA1, trivial⟩
        · exact ⟨by dsimp only; decide, hRa, trivial⟩,
       cryptoMemV2_mk1_matches (hVSl 75 9 _ (by decide) (by decide)) hM0⟩ rfl
  obtain ⟨svW, hRegP0⟩ := exists_word_of_meta (congrArg Prod.fst hCk1a); subst hRegP0
  have hTa := congrArg (fun x => x.2.2.2.2.2.2) hCk1a; dsimp only at hTa
  have hE1 : rP1m = .empty := congrArg (fun x => x.2.1) hCk1a
  have hE2 : rP2m = .empty := congrArg (fun x => x.2.2.1) hCk1a
  have hE3 : rP3m = .empty := congrArg (fun x => x.2.2.2.1) hCk1a
  have hE4 : rP4m = .empty := congrArg (fun x => x.2.2.2.2.1) hCk1a
  have hE5 : rP5m = .empty := congrArg (fun x => x.2.2.2.2.2.1) hCk1a
  subst hE1 hE2 hE3 hE4 hE5
  have hPc1a' : st1a.mach.pc = pc64 0x6001_18a8#32 :=
    hPc1a.trans (congrArg pc64 (congrArg Prod.fst hTa))
  have hSp1a := ((hAg1a .sp).1.trans (congrArg (fun x => x.2.1) hTa)).trans hSpNeg
  have hA0_1a := (hAg1a .a0).1.trans (congrArg (fun x => x.2.2.1) hTa)
  have hA1_1a := (hAg1a .a1).1.trans (congrArg (fun x => x.2.2.2.1) hTa)
  have hS8_1a := (hAg1a .s8).1.trans (congrArg (fun x => x.2.2.2.2.1) hTa)
  have hS9_1a := (hAg1a .s9).1.trans (congrArg (fun x => x.2.2.2.2.2.1) hTa)
  have hS10_1a := (hAg1a .s10).1.trans (congrArg (fun x => x.2.2.2.2.2.2.1) hTa)
  have hS11_1a := (hAg1a .s11).1.trans (congrArg (fun x => x.2.2.2.2.2.2.2.1) hTa)
  have hSvT := congrArg (fun x => x.2.2.2.2.2.2.2.2) hTa; dsimp only at hSvT
  obtain ⟨st1, rP1, hB1b, hL1b, hPc1', hR1b, hO1b, hD1b⟩ := boot0Step_alu_regs env tr_naf_pro2
    hcPro2 PC_MEMSET
    (fun r => ((r.get .sp).eval, (r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval,
      (r.get .a2).eval, (r.get .s2).eval, (r.get .s3).eval, (r.get .s4).eval, (r.get .s6).eval,
      (r.get .s8).eval, (r.get .s9).eval, (r.get .s10).eval, (r.get .s11).eval))
    (st1a.mach.data.regs.get .sp, 0x6001_18c2#32, 0#32 + st1a.mach.data.regs.get .sp, 0#32, 256#32,
     0#32 + st1a.mach.data.regs.get .sp, 0#32 + st1a.mach.data.regs.get .a0,
     0#32 + st1a.mach.data.regs.get .a1, 256#32, st1a.mach.data.regs.get .s8,
     st1a.mach.data.regs.get .s9, st1a.mach.data.regs.get .s10, st1a.mach.data.regs.get .s11)
    hPc1a' rfl
  have hB1 := hB1a.trans hB1b; have hL1 := hL1b.trans hL1a
  have hSp1 := (hR1b .sp).trans ((congrArg Prod.fst hO1b).trans hSp1a)
  have hRa1 := (hR1b .ra).trans (congrArg (fun x => x.2.1) hO1b)
  have hA0_1 : st1.mach.data.regs.get .a0 = spF := by
    rw [(hR1b .a0).trans (congrArg (fun x => x.2.2.1) hO1b), hSp1a, BitVec.zero_add]
  have hA1_1 := (hR1b .a1).trans (congrArg (fun x => x.2.2.2.1) hO1b)
  have hA2_1 : st1.mach.data.regs.get .a2 = BitVec.ofNat 32 (4 * 64) :=
    (hR1b .a2).trans (congrArg (fun x => x.2.2.2.2.1) hO1b)
  have hS2_1 : st1.mach.data.regs.get .s2 = spF := by
    rw [(hR1b .s2).trans (congrArg (fun x => x.2.2.2.2.2.1) hO1b), hSp1a, BitVec.zero_add]
  have hS3_1 : st1.mach.data.regs.get .s3 = pOut := by
    have h := (hR1b .s3).trans (congrArg (fun x => x.2.2.2.2.2.2.1) hO1b)
    dsimp only at h; rw [h, hA0_1a, BitVec.zero_add]
  have hS4_1 : st1.mach.data.regs.get .s4 = pScalar := by
    have h := (hR1b .s4).trans (congrArg (fun x => x.2.2.2.2.2.2.2.1) hO1b)
    dsimp only at h; rw [h, hA1_1a, BitVec.zero_add]
  have hS6_1 := (hR1b .s6).trans (congrArg (fun x => x.2.2.2.2.2.2.2.2.1) hO1b)
  have hS8_1 := (hR1b .s8).trans ((congrArg (fun x => x.2.2.2.2.2.2.2.2.2.1) hO1b).trans hS8_1a)
  have hS9_1 := (hR1b .s9).trans ((congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.1) hO1b).trans hS9_1a)
  have hS10_1 :=
    (hR1b .s10).trans ((congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2.1) hO1b).trans hS10_1a)
  have hS11_1 :=
    (hR1b .s11).trans ((congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2.2) hO1b).trans hS11_1a)
  let rSv := (CryptoRegionV2.word (spF + 300#32) 9 svW).asSep
  -- 2. ZERO-ASSUMPTION memset(spF, 0, 256)
  let frMs := rC calW ⋆ (CryptoRegionV2.word (spF + 256#32) 8 (fun i => stkW (64 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 288#32) 2 (fun i => stkW (72 + i))).asSep ⋆
    rPad ⋆ rSv ⋆ rOut outInit ⋆ rSc ⋆ frame
  have hSpV256 : spF.toNat + 4 * 64 < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 4 * 64 < 4 * 84) spF.toNat) hVStk.2
  obtain ⟨k2, st2, hB2, hL2, hPc2, _, hSp2, hCal2, hM2⟩ :=
    bao1xBoot0_memset_aligned_correct env st1 frMs spF 0#32 0x6001_18c2#32 64 stkW
      hPc1' hA0_1 hA1_1 hA2_1 hRa1 (by decide) (by decide) hVStk.1 hSpV256
      (by rw [hD1b]; have h := (cryptoMemV2_mk1_unmatch hM1a).2
          dsimp only [frPro, frMs, rSv] at h ⊢; simp only [Std.ExtHashMap.sep_assoc] at h ⊢
          rw [sep_pull3, sep_push5 (A := (CryptoRegionV2.word (spF + 300#32) 9 svW).asSep)] at h
          exact h)
  -- 3. tr_naf_buf1 + tr_naf_buf2 (0x6001_18c2 -> PC_MEMCPY): zero bit_buf[4], setup memcpy
  let frBuf := rC calW ⋆ (CryptoRegionV2.word spF 64 (fun _ => 0#32)).asSep ⋆
    (CryptoRegionV2.word (spF + 256#32) 8 (fun i => stkW (64 + i))).asSep ⋆
    rPad ⋆ rSv ⋆ rOut outInit ⋆ rSc ⋆ frame
  have hM2' : st2.mach.data.dmem =⋆
      (CryptoRegionV2.word (spF + 288#32) 2 (fun i => stkW (72 + i))).asSep ⋆ frBuf := by
    have hZ0 : ((0#32 : BitVec 32) &&& 255#32) * 0x01010101#32 = 0#32 := by decide
    rw [hZ0] at hM2; dsimp only [frMs, frBuf] at hM2 ⊢
    simp only [Std.ExtHashMap.sep_assoc] at hM2 ⊢
    rw [sep_pull4, sep_pull2 (A := (CryptoRegionV2.word spF 64 (fun _ => 0#32)).asSep)] at hM2
    exact hM2
  let r0B := mkCryptoRegsV2 st2.mach.data.regs
    [(.sp, .ptr 0 (spF + 288#32) ((-288 : Int64).toBitVec.setWidth 32))]
  let m0B : CryptoMemV2 :=
    ⟨.word (spF + 288#32) 2 (fun i => stkW (72 + i)), .empty, .empty, .empty, .empty, .empty⟩
  let sumBuf1 (cs : CryptoSymStateV2) :=
    match cs with
    | ⟨pc, r, ⟨reg0, r1, r2, r3, r4, r5⟩⟩ =>
      let sw := match reg0 with | .word _ _ w => w | _ => fun _ => 0#32
      (wordRegMeta reg0, r1, r2, r3, r4, r5, pc, (r.get .sp).eval,
       (r.get .s2).eval, (r.get .s3).eval, (r.get .s4).eval, (r.get .s6).eval,
       (r.get .s8).eval, (r.get .s9).eval, (r.get .s10).eval, (r.get .s11).eval, sw 0, sw 1)
  have hSp288 : (spF + 288#32) + (-288 : Int64).toBitVec.setWidth 32 = spF := by
    rw [BitVec.add_assoc]; exact BitVec.add_zero spF
  obtain ⟨⟨_, rB0, ⟨regB0, rB1m, rB2m, rB3m, rB4m, rB5m⟩⟩, st3a, hB3a, hL3a, ⟨hPc3a, hAg3a, hM3a⟩,
          hCk3a⟩ :=
    cryptoSymTraceV2_checkpoint env tr_naf_buf1 hcBuf1 ⟨0x6001_18c2#32, r0B, m0B⟩ frBuf st2 sumBuf1
      (some (spF + 288#32, 2), .empty, .empty, .empty, .empty, .empty,
       0x6001_18ca#32, (spF + 288#32) + (-288 : Int64).toBitVec.setWidth 32,
       st2.mach.data.regs.X18, st2.mach.data.regs.X19, st2.mach.data.regs.X20,
       st2.mach.data.regs.X22, st2.mach.data.regs.X24, st2.mach.data.regs.X25,
       st2.mach.data.regs.X26, st2.mach.data.regs.X27, 0#32, 0#32)
      ⟨hPc2, by
        apply mkCryptoRegsV2_agrees; intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
        exact ⟨by dsimp only; decide, (hSp2.trans hSp1).trans hSp288.symm, rfl⟩,
       cryptoMemV2_mk1_matches (hVSl 72 2 _ (by decide) (by decide)) hM2'⟩ rfl
  obtain ⟨hiW, hRegB0⟩ := exists_word_of_meta (congrArg Prod.fst hCk3a); subst hRegB0
  have hBE1 : rB1m = .empty := congrArg (fun x => x.2.1) hCk3a
  have hBE2 : rB2m = .empty := congrArg (fun x => x.2.2.1) hCk3a
  have hBE3 : rB3m = .empty := congrArg (fun x => x.2.2.2.1) hCk3a
  have hBE4 : rB4m = .empty := congrArg (fun x => x.2.2.2.2.1) hCk3a
  have hBE5 : rB5m = .empty := congrArg (fun x => x.2.2.2.2.2.1) hCk3a
  subst hBE1 hBE2 hBE3 hBE4 hBE5
  have hTBa := congrArg (fun x => x.2.2.2.2.2.2) hCk3a; dsimp only at hTBa; have hCM := rvCal_mem
  have hPc3a' : st3a.mach.pc = pc64 0x6001_18ca#32 :=
    hPc3a.trans (congrArg pc64 (congrArg Prod.fst hTBa))
  have hSp3a := ((hAg3a .sp).1.trans (congrArg (fun x => x.2.1) hTBa)).trans hSp288
  have hS3a : ∀ (r : Reg) (v : BitVec 32), r ∈ rvCalleeSaved →
      (rB0.get r).eval = st2.mach.data.regs.get r → st1.mach.data.regs.get r = v →
      st3a.mach.data.regs.get r = v := fun r _ hr h1 h2 =>
    (hAg3a r).1.trans (h1.trans ((hCal2 r hr).trans h2))
  have hS2_3a := hS3a .s2 _ hCM.1 (congrArg (fun x => x.2.2.1) hTBa) hS2_1
  have hS3_3a := hS3a .s3 _ hCM.2.1 (congrArg (fun x => x.2.2.2.1) hTBa) hS3_1
  have hS4_3a := hS3a .s4 _ hCM.2.2.1 (congrArg (fun x => x.2.2.2.2.1) hTBa) hS4_1
  have hS6_3a := hS3a .s6 _ hCM.2.2.2.2.1 (congrArg (fun x => x.2.2.2.2.2.1) hTBa) hS6_1
  have hS8_3a := hS3a .s8 _ hCM.2.2.2.2.2.2.1 (congrArg (fun x => x.2.2.2.2.2.2.1) hTBa) hS8_1
  have hS9_3a := hS3a .s9 _ hCM.2.2.2.2.2.2.2.1 (congrArg (fun x => x.2.2.2.2.2.2.2.1) hTBa) hS9_1
  have hS10_3a :=
    hS3a .s10 _ hCM.2.2.2.2.2.2.2.2.1 (congrArg (fun x => x.2.2.2.2.2.2.2.2.1) hTBa) hS10_1
  have hS11_3a :=
    hS3a .s11 _ hCM.2.2.2.2.2.2.2.2.2 (congrArg (fun x => x.2.2.2.2.2.2.2.2.2.1) hTBa) hS11_1
  have hHi0 : hiW 0 = 0#32 := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.1) hTBa
  have hHi1 : hiW 1 = 0#32 := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2) hTBa
  obtain ⟨st3, rB1, hB3b, hL3b, hPc3, hR3b, hO3b, hD3b⟩ := boot0Step_alu_regs env tr_naf_buf2
    hcBuf2 PC_MEMCPY
    (fun r => ((r.get .sp).eval, (r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval,
      (r.get .a2).eval, (r.get .s2).eval, (r.get .s3).eval, (r.get .s4).eval, (r.get .s5).eval,
      (r.get .s6).eval, (r.get .s7).eval, (r.get .s8).eval, (r.get .s9).eval,
      (r.get .s10).eval, (r.get .s11).eval))
    (st3a.mach.data.regs.get .sp, 0x6001_18e2#32, st3a.mach.data.regs.get .sp + 256#32,
     0#32 + st3a.mach.data.regs.get .s4, 32#32, st3a.mach.data.regs.get .s2,
     st3a.mach.data.regs.get .s3, st3a.mach.data.regs.get .s4, 32#32, st3a.mach.data.regs.get .s6,
     st3a.mach.data.regs.get .sp + 256#32, st3a.mach.data.regs.get .s8,
     st3a.mach.data.regs.get .s9, st3a.mach.data.regs.get .s10, st3a.mach.data.regs.get .s11)
    hPc3a' rfl
  have hB3 := hB3a.trans hB3b; have hL3 := hL3b.trans hL3a
  -- 4. ZERO-ASSUMPTION memcpy(spF + 256, pScalar, 32)
  obtain ⟨_, hVT4, hSpT4, hSpEq4⟩ := carve_top_stack (by decide : 0 < 4) (calW := calW) hCal hVCal
  let frMc1 := (CryptoRegionV2.word spCal (calWords - 4) calW).asSep ⋆
    (CryptoRegionV2.word spF 64 (fun _ => 0#32)).asSep ⋆
    (CryptoRegionV2.word (spF + 288#32) 2 hiW).asSep ⋆ rPad ⋆ rSv ⋆ rOut outInit ⋆ frame
  have hM3' : st3.mach.data.dmem =⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * (calWords - 4))) 4
        (fun i => calW (calWords - 4 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 256#32) 8 (fun i => stkW (64 + i))).asSep ⋆
      (CryptoRegionV2.word pScalar 8 (leBytesToWord sB)).asSep ⋆ frMc1 := by
    rw [hD3b]; have h := (cryptoMemV2_mk1_unmatch hM3a).2
    dsimp only [frBuf, rC, rSc] at h
    rw [hSpEq4, ← wordRegionV2_leBytesToWord_eq_byte pScalar 8 sB] at h
    dsimp only [frMc1]; simp only [Std.ExtHashMap.sep_assoc] at h ⊢
    rw [sep_pull3, sep_pull4 (A := (CryptoRegionV2.word (spF + 288#32) 2 hiW).asSep),
        sep_push3 (A := (CryptoRegionV2.word (spF + 288#32) 2 hiW).asSep),
        sep_pull4 (A := rPad),
        sep_pull4 (A := (CryptoRegionV2.word spCal (calWords - 4) calW).asSep)] at h
    exact h
  have hSp3 : st3.mach.data.regs.get .sp =
      (spCal + BitVec.ofNat 32 (4 * (calWords - 4))) + 16#32 :=
    ((hR3b .sp).trans ((congrArg Prod.fst hO3b).trans hSp3a)).trans hSpT4.symm
  have hA0_3 : st3.mach.data.regs.get .a0 = spF + 256#32 := by
    have h := (hR3b .a0).trans (congrArg (fun x => x.2.2.1) hO3b); dsimp only at h; rw [h, hSp3a]
  have hA1_3 : st3.mach.data.regs.get .a1 = pScalar := by
    have h := (hR3b .a1).trans (congrArg (fun x => x.2.2.2.1) hO3b)
    dsimp only at h; rw [h, hS4_3a, BitVec.zero_add]
  have hVBuf8 := hVSl 64 8 (fun i => stkW (64 + i)) (by decide) (by decide)
  have hVBuf8Lt : (spF + 256#32).toNat + 32 < 2 ^ 32 := by
    rw [BitVec.toNat_add, show (256#32 : BitVec 32).toNat = 256 from rfl,
        Nat.mod_eq_of_lt hSpV256, Nat.add_assoc]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 256 + 32 < 4 * 84) spF.toNat) hVStk.2
  obtain ⟨k4, st4, tW1, hB4, hL4, hPc4, _, hSp4, hCal4, hM4⟩ :=
    bao1xBoot0_memcpy_aligned_correct env st3 frMc1
      (spCal + BitVec.ofNat 32 (4 * (calWords - 4))) (spF + 256#32) pScalar 0x6001_18e2#32 8
      (fun i => calW (calWords - 4 + i)) (fun i => stkW (64 + i)) (leBytesToWord sB)
      hPc3 hSp3 hA0_3 hA1_3
      ((hR3b .a2).trans (congrArg (fun x => x.2.2.2.2.1) hO3b))
      ((hR3b .ra).trans (congrArg (fun x => x.2.1) hO3b)) (by decide) (by decide)
      hVT4.1 (cal_top4_nw hCal hCalNW) hVBuf8.1 hVBuf8Lt hScAl hScNW hM3'
  let cW1 : Nat → BitVec 32 :=
    fun i => if i < calWords - 4 then calW i else tW1 (i - (calWords - 4))
  have hBufGlue : (CryptoRegionV2.word (spF + 256#32) 8 (leBytesToWord sB)).asSep ⋆
      (CryptoRegionV2.word (spF + 288#32) 2 hiW).asSep =
      (CryptoRegionV2.word (spF + 256#32) 10 bitBufW).asSep := by
    rw [wordRegionV2_split_at (spF + 256#32) 8 2 bitBufW (by decide),
        show (spF + 256#32) + BitVec.ofNat 32 (4 * 8) = spF + 288#32 by rw [BitVec.add_assoc]; rfl,
        wordRegionV2_congr (spF + 256#32) 8 (leBytesToWord sB) bitBufW
          (fun i hi => by dsimp only [bitBufW]; simp only [hi, ↓reduceIte]),
        wordRegionV2_congr (spF + 288#32) 2 hiW (fun i => bitBufW (8 + i)) (fun i hi => by
          dsimp only [bitBufW]
          simp only [Nat.not_lt.mpr (Nat.le_add_right 8 i), ↓reduceIte]
          match i with
          | 0 => exact hHi0
          | 1 => exact hHi1
          | _ + 2 => exact absurd hi (Nat.not_lt.mpr (Nat.le_add_left 2 _)))]
  -- 5. tr_naf_init (0x6001_18e2 -> 0x6001_18f2)
  obtain ⟨st5, r5, hB5, hL5, hPc5, hR5, hO5, hD5⟩ := boot0Step_alu_regs env tr_naf_init hcInit
    0x6001_18f2#32
    (fun r => (nafFixedOfSym r, (r.get .a2).eval, (r.get .a3).eval))
    (((st4.mach.data.regs.get .sp, 59#32, 251#32, 0#32),
      ((st4.mach.data.regs.get .s2, st4.mach.data.regs.get .s3, st4.mach.data.regs.get .s4),
       (st4.mach.data.regs.get .s5, st4.mach.data.regs.get .s6, st4.mach.data.regs.get .s7)),
      ((st4.mach.data.regs.get .s8, st4.mach.data.regs.get .s9),
       (st4.mach.data.regs.get .s10, st4.mach.data.regs.get .s11))),
     0#32, 0#32 + 0#32) hPc4 rfl
  have hFix5 : nafFixedOfRf st5.mach.data.regs =
      ((spF, 59#32, 251#32, 0#32), ((spF, pOut, pScalar), (32#32, 256#32, spF + 256#32)),
       ((rf0.X24, rf0.X25), (rf0.X26, rf0.X27))) := by
    have hF5 := congrArg Prod.fst hO5; dsimp only at hF5
    rw [nafFixedOfRf_eq_of_agrees hR5, hF5]
    have hB := congrArg (fun x => x.2.2.2.2.2) hO3b; dsimp only at hB
    have hG : ∀ (r : Reg) (v : BitVec 32), r ∈ rvCalleeSaved → (rB1.get r).eval = v →
        st4.mach.data.regs.get r = v := fun r _ hr h => (hCal4 r hr).trans ((hR3b r).trans h)
    refine Prod.ext (Prod.ext (hSp4.trans hSpT4) rfl) (Prod.ext (Prod.ext (Prod.ext
      (hG .s2 _ hCM.1 ((congrArg Prod.fst hB).trans hS2_3a))
      (Prod.ext (hG .s3 _ hCM.2.1 ((congrArg (fun x => x.2.1) hB).trans hS3_3a))
        (hG .s4 _ hCM.2.2.1 ((congrArg (fun x => x.2.2.1) hB).trans hS4_3a))))
      (Prod.ext (hG .s5 _ hCM.2.2.2.1 (congrArg (fun x => x.2.2.2.1) hB))
        (Prod.ext (hG .s6 _ hCM.2.2.2.2.1 ((congrArg (fun x => x.2.2.2.2.1) hB).trans hS6_3a))
          (by have h := (hR3b .s7).trans (congrArg (fun x => x.2.2.2.2.2.1) hB)
              dsimp only at h; rw [hCal4 .s7 hCM.2.2.2.2.2.1, h, hSp3a]))))
      (Prod.ext (Prod.ext
        (hG .s8 _ hCM.2.2.2.2.2.2.1 ((congrArg (fun x => x.2.2.2.2.2.2.1) hB).trans hS8_3a))
        (hG .s9 _ hCM.2.2.2.2.2.2.2.1 ((congrArg (fun x => x.2.2.2.2.2.2.2.1) hB).trans hS9_3a)))
       (Prod.ext
        (hG .s10 _ hCM.2.2.2.2.2.2.2.2.1
          ((congrArg (fun x => x.2.2.2.2.2.2.2.2.1) hB).trans hS10_3a))
        (hG .s11 _ hCM.2.2.2.2.2.2.2.2.2
          ((congrArg (fun x => x.2.2.2.2.2.2.2.2.2) hB).trans hS11_3a)))))
  let loopFr := rC cW1 ⋆ rPad ⋆ rSv ⋆ rOut outInit ⋆ rSc ⋆ frame
  have hM5 : st5.mach.data.dmem =⋆ (CryptoRegionV2.byte spF 256 (fun _ => 0)).asSep ⋆
      (CryptoRegionV2.word (spF + 256#32) 10 bitBufW).asSep ⋆ loopFr := by
    rw [hD5]; dsimp only [frMc1] at hM4
    have hG := glue_top_stack (spCal := spCal) calW tW1 hCal
      (Nat.le_trans (Nat.le_add_left _ _) hVCal.2)
    have hZ : (CryptoRegionV2.word spF 64 (fun _ => 0#32)).asSep =
        (CryptoRegionV2.byte spF 256 (fun _ => 0)).asSep := by
      rw [← leBytesToWord_zero, wordRegionV2_leBytesToWord_eq_byte]
    rw [wordRegionV2_leBytesToWord_eq_byte pScalar 8 sB] at hM4
    dsimp only [loopFr, rC, rSc]; rw [← hG, ← hBufGlue, ← hZ]
    simp only [Std.ExtHashMap.sep_assoc] at hM4 ⊢
    let rTop := (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * (calWords - 4))) 4 tW1).asSep
    change (rTop ⋆ _) _ at hM4
    rw [sep_pull5, sep_pull2 (A := rTop), sep_pull4 (A := rTop), sep_pull3 (A := rTop),
        sep_push4 (A := (CryptoRegionV2.byte pScalar 32 sB).asSep)] at hM4
    exact hM4
  exact ⟨_, st5, cW1, svW, hB1.trans (hB2.trans (hB3.trans (hB4.trans hB5))),
    by rw [hL5, hL4, hL3, hL2, hL1], hPc5, hFix5,
    (hR5 .a2).trans (congrArg (fun x => x.2.1) hO5),
    (hR5 .a3).trans (congrArg (fun x => x.2.2) hO5),
    congrArg Prod.fst hSvT, congrArg (fun x => x.2.1) hSvT, congrArg (fun x => x.2.2.1) hSvT,
    congrArg (fun x => x.2.2.2.1) hSvT, congrArg (fun x => x.2.2.2.2.1) hSvT,
    congrArg (fun x => x.2.2.2.2.2.1) hSvT, congrArg (fun x => x.2.2.2.2.2.2.1) hSvT,
    congrArg (fun x => x.2.2.2.2.2.2.2.1) hSvT, congrArg (fun x => x.2.2.2.2.2.2.2.2) hSvT, hM5⟩

/-- **ZERO-ASSUMPTION** universal RV32IMAC machine-code proof of `Scalar::non_adjacent_form(5)`
(`0x6001_1882..0x6001_19ba`, 95 insns) directly over `Boot0Steps` on `bao1x-boot0.img`.
For any 32-byte scalar `sB` with `leBytesToNat < 2^255`, terminates cleanly, preserves all 12
callee-saved registers and arbitrary frame, and writes 256 signed digits `nafOut` satisfying both
width-5 digit validity (`d_i = 0` or odd `-15 ≤ d_i ≤ 15`) and exact value reconstruction
`∑_{i=0}^{255} d_i * 2^i = leBytesToNat sB`. -/
theorem bao1xBoot0_scalar_naf5_correct (env : MmioEnv 32)
    (calWords : Nat) (hCal : 4 ≤ calWords)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spCal pOut pScalar : BitVec 32) (calW stkW : Nat → BitVec 32)
    (outInit sB : Nat → UInt8) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_SCALAR_NAF5)
    (hSp : st.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 84)))
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pScalar)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hVCal : (CryptoRegionV2.word spCal calWords calW).Valid)
    (hCalNW : spCal.toNat + 4 * calWords < 2 ^ 32)
    (hVStk : (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 84 stkW).Valid)
    (hOutAl : pOut.toNat % 4 = 0) (hOutNW : pOut.toNat + 256 < 2 ^ 32)
    (hScAl : pScalar.toNat % 4 = 0) (hScNW : pScalar.toNat + 32 < 2 ^ 32)
    (hSBnd : leBytesToNat ((List.range 32).map sB) < 2 ^ 255)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal calWords calW).asSep ⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 84 stkW).asSep ⋆
      (CryptoRegionV2.byte pOut 256 outInit).asSep ⋆
      (CryptoRegionV2.byte pScalar 32 sB).asSep ⋆ frame) :
    ∃ (k : Nat) (st' : MmioState 32) (calW' stkW' : Nat → BitVec 32) (nafOut : Nat → UInt8),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 84)) ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW').asSep ⋆
        (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 84 stkW').asSep ⋆
        (CryptoRegionV2.byte pOut 256 nafOut).asSep ⋆
        (CryptoRegionV2.byte pScalar 32 sB).asSep ⋆ frame) ∧
      (∀ j < 256, naf5ValidDigit (nafOut j)) ∧
      nafSum nafOut = (leBytesToNat ((List.range 32).map sB) : Int) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcCp, hcEpi,
          _, _, _, _, _, _, _, _, _, _, hDecRet⟩ := chk_naf_all
  let spF : BitVec 32 := spCal + BitVec.ofNat 32 (4 * calWords)
  let sNat := leBytesToNat ((List.range 32).map sB)
  let rf0 := st.mach.data.regs
  let bitBufW : Nat → BitVec 32 := fun i => if i < 8 then leBytesToWord sB i else 0#32
  have hSpF : (spF + 300#32) + 36#32 = spCal + BitVec.ofNat 32 (4 * (calWords + 84)) := by
    dsimp only [spF]
    rw [BitVec.add_assoc, BitVec.add_assoc,
        show (300#32 : BitVec 32) + 36#32 = BitVec.ofNat 32 (4 * 84) from rfl,
        ← BitVec.ofNat_add, ← Nat.mul_add]
  have hVSl : ∀ o m w, 0 < m → o + m ≤ 84 →
      (CryptoRegionV2.word (spF + BitVec.ofNat 32 (4 * o)) m w).Valid := fun o m _ hm ho =>
    wordRegionV2_valid_offset (off := o) (m := m) hVStk hm ho
  let rC w := (CryptoRegionV2.word spCal calWords w).asSep
  let rPad := (CryptoRegionV2.word (spF + 296#32) 1 (fun i => stkW (74 + i))).asSep
  let rOut b := (CryptoRegionV2.byte pOut 256 b).asSep
  let rSc := (CryptoRegionV2.byte pScalar 32 sB).asSep
  obtain ⟨k5, st5, cW1, svW, hB5, hL5, hPc5, hFix5, hA2_5, hA3_5,
          hsv0, hsv1, hsv2, hsv3, hsv4, hsv5, hsv6, hsv7, hsv8, hM5⟩ :=
    naf5_setup env calWords hCal st frame spCal pOut pScalar calW stkW outInit sB ra
      hPc hSp hA0 hA1 hRa hVCal hCalNW hVStk hScAl hScNW hMem
  let rSv := (CryptoRegionV2.word (spF + 300#32) 9 svW).asSep
  -- 6. NAF loop (0x6001_18f2 -> 0x6001_1982)
  have hBufProp : ∀ i < 10, (bitBufW i).toNat = (sNat / 2 ^ (32 * i)) % 2 ^ 32 := by
    intro i hi; dsimp only [bitBufW]
    by_cases h8 : i < 8
    · simp only [h8, ↓reduceIte]
      exact (leBytesToNat_map_range_div_word sB 8 i h8).symm
    · simp only [h8, ↓reduceIte, BitVec.toNat_zero]
      have hDiv0 : sNat / 2 ^ (32 * i) = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hSBnd
        (Nat.pow_le_pow_right (by decide)
          (Nat.le_trans (by decide : 255 ≤ 32 * 8) (Nat.mul_le_mul_left 32 (Nat.le_of_not_lt h8)))))
      rw [hDiv0]
  have hSpV256 : spF.toNat + 256 < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 256 < 4 * 84) spF.toNat) hVStk.2
  have hVNafB : (CryptoRegionV2.byte spF 256 (fun _ => 0)).Valid := Nat.le_of_lt hSpV256
  obtain ⟨k6, st6, nafOut, hB6, hL6, hPc6, hFix6, hM6, hDigOut, hSumOut⟩ :=
    naf5_loop_sound env hSBnd hBufProp hVNafB (hVSl 64 10 bitBufW (by decide) (by decide))
      256 0 0 st5 (fun _ => 0) (by decide) (by decide) (by decide) hPc5 hFix5
      hA2_5 hA3_5 hM5
      (fun _ hj => absurd hj (Nat.not_lt_zero _)) (fun _ _ _ => rfl) (by simp [nafSumPrefix])
  -- 7. tr_naf_cp (0x6001_1982 -> PC_MEMCPY) + memcpy(pOut, spF, 256)
  obtain ⟨st7, r7, hB7, hL7, hPc7, hR7, hO7, hD7⟩ := boot0Step_alu_regs env tr_naf_cp hcCp
    PC_MEMCPY
    (fun r => ((r.get .sp).eval, (r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval,
      (r.get .a2).eval, (r.get .s8).eval, (r.get .s9).eval, (r.get .s10).eval, (r.get .s11).eval))
    (st6.mach.data.regs.get .sp, 0x6001_1992#32, 0#32 + st6.mach.data.regs.get .s3,
     0#32 + st6.mach.data.regs.get .sp, 256#32, st6.mach.data.regs.get .s8,
     st6.mach.data.regs.get .s9, st6.mach.data.regs.get .s10, st6.mach.data.regs.get .s11)
    hPc6 rfl
  obtain ⟨_, hVT8, hSpT8, hSpEq8⟩ :=
    carve_top_stack (by decide : 0 < 4) (calW := cW1) hCal ⟨hVCal.1, hVCal.2⟩
  let frMc2 := (CryptoRegionV2.word spCal (calWords - 4) cW1).asSep ⋆
    (CryptoRegionV2.word (spF + 256#32) 10 bitBufW).asSep ⋆ rPad ⋆ rSv ⋆ rSc ⋆ frame
  have hM7' : st7.mach.data.dmem =⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * (calWords - 4))) 4
        (fun i => cW1 (calWords - 4 + i))).asSep ⋆
      (CryptoRegionV2.word pOut 64 (leBytesToWord outInit)).asSep ⋆
      (CryptoRegionV2.word spF 64 (leBytesToWord nafOut)).asSep ⋆ frMc2 := by
    rw [hD7]
    rw [hSpEq8, ← wordRegionV2_leBytesToWord_eq_byte pOut 64 outInit,
        ← wordRegionV2_leBytesToWord_eq_byte spF 64 nafOut] at hM6
    dsimp only [spF, frMc2, rPad, rSv, rSc] at hM6 ⊢
    simp only [Std.ExtHashMap.sep_assoc] at hM6 ⊢
    rw [sep_pull4,
        sep_pull6 (A := (CryptoRegionV2.word spF 64 (leBytesToWord nafOut)).asSep),
        sep_pull2 (A := (CryptoRegionV2.word (spF + 256#32) 10 bitBufW).asSep)] at hM6
    exact hM6
  obtain ⟨k8, st8, tW2, hB8, hL8, hPc8, _, hSp8, hCal8, hM8⟩ :=
    bao1xBoot0_memcpy_aligned_correct env st7 frMc2
      (spCal + BitVec.ofNat 32 (4 * (calWords - 4))) pOut spF 0x6001_1992#32 64
      (fun i => cW1 (calWords - 4 + i)) (leBytesToWord outInit) (leBytesToWord nafOut)
      hPc7 (((hR7 .sp).trans ((congrArg Prod.fst hO7).trans
        (congrArg (fun x => x.1.1) hFix6))).trans hSpT8.symm)
      (by have h := (hR7 .a0).trans (congrArg (fun x => x.2.2.1) hO7); dsimp only at h
          rw [h, show st6.mach.data.regs.get .s3 = pOut from congrArg (fun x => x.2.1.1.2.1) hFix6,
              BitVec.zero_add])
      (by have h := (hR7 .a1).trans (congrArg (fun x => x.2.2.2.1) hO7); dsimp only at h
          rw [h, show st6.mach.data.regs.get .sp = spF from congrArg (fun x => x.1.1) hFix6,
              BitVec.zero_add])
      ((hR7 .a2).trans (congrArg (fun x => x.2.2.2.2.1) hO7))
      ((hR7 .ra).trans (congrArg (fun x => x.2.1) hO7)) (by decide) (by decide)
      hVT8.1 (cal_top4_nw hCal hCalNW) hOutAl hOutNW hVStk.1 hSpV256 hM7'
  let cW2 : Nat → BitVec 32 :=
    fun i => if i < calWords - 4 then cW1 i else tW2 (i - (calWords - 4))
  -- 8. Epilogue (0x6001_1992 -> 0x6001_19b8) + ret
  let frEpi := rC cW2 ⋆ (CryptoRegionV2.word spF 64 (leBytesToWord nafOut)).asSep ⋆
    (CryptoRegionV2.word (spF + 256#32) 10 bitBufW).asSep ⋆ rPad ⋆ rOut nafOut ⋆ rSc ⋆ frame
  have hM8' : st8.mach.data.dmem =⋆ rSv ⋆ frEpi := by
    have hG := glue_top_stack (spCal := spCal) cW1 tW2 hCal
      (Nat.le_trans (Nat.le_add_left _ _) hVCal.2)
    rw [wordRegionV2_leBytesToWord_eq_byte pOut 64 nafOut] at hM8
    dsimp only [frMc2] at hM8; dsimp only [frEpi, rC, rOut]
    rw [← hG]; simp only [Std.ExtHashMap.sep_assoc] at hM8 ⊢
    let rTop := (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * (calWords - 4))) 4 tW2).asSep
    change (rTop ⋆ _) _ at hM8
    rw [sep_pull4 (A := (CryptoRegionV2.word spCal (calWords - 4) cW1).asSep), sep_pull4,
        sep_pull4 (A := rTop), sep_push4 (A := (CryptoRegionV2.byte pOut 256 nafOut).asSep)] at hM8
    exact hM8
  let r0E := mkCryptoRegsV2 st8.mach.data.regs
    [(.sp, .ptr 0 (spF + 300#32) ((-300 : Int64).toBitVec.setWidth 32))]
  let m0E : CryptoMemV2 :=
    ⟨.word (spF + 300#32) 9 svW, .empty, .empty, .empty, .empty, .empty⟩
  have hSp300 : (spF + 300#32) + (-300 : Int64).toBitVec.setWidth 32 = spF := by
    rw [BitVec.add_assoc]; exact BitVec.add_zero spF
  obtain ⟨⟨_, rE1, memE⟩, st9, hB9, hL9, ⟨hPc9, hAg9, hM9⟩, hCk9⟩ :=
    cryptoSymTraceV2_checkpoint env tr_naf_epi hcEpi ⟨0x6001_1992#32, r0E, m0E⟩ frEpi st8
      (fun cs => (cs.mem, cs.pc, (cs.regs.get .sp).eval, (cs.regs.get .ra).eval,
        cal12OfSym cs.regs))
      (m0E, 0x6001_19b8#32, (spF + 300#32) + ((-300 : Int64).toBitVec.setWidth 32 + 336#32),
       svW 8,
       { cal12OfRf st8.mach.data.regs with
         s0 := svW 7, s1 := svW 6, s2 := svW 5, s3 := svW 4,
         s4 := svW 3, s5 := svW 2, s6 := svW 1, s7 := svW 0 })
      ⟨hPc8, by
        apply mkCryptoRegsV2_agrees; intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
        exact ⟨by dsimp only; decide, (hSp8.trans hSpT8).trans hSp300.symm, rfl⟩,
       cryptoMemV2_mk1_matches (hVSl 75 9 svW (by decide) (by decide)) hM8'⟩ rfl
  have hMe : memE = m0E := congrArg Prod.fst hCk9; subst hMe
  have hPc9' : st9.mach.pc = pc64 0x6001_19b8#32 :=
    hPc9.trans (congrArg pc64 (congrArg (fun x => x.2.1) hCk9))
  have hRa9 := ((hAg9 .ra).1.trans (congrArg (fun x => x.2.2.2.1) hCk9)).trans hsv8
  obtain ⟨stF, hRet, hLRet, hPcF, hRF, hDF⟩ := boot0Step_ret env hPc9' hRa9 hRaAl hDecRet
  have hCal9 := (cal12_of_agrees hAg9).trans (congrArg (fun x => x.2.2.2.2) hCk9)
  dsimp only at hCal9
  have hCM := rvCal_mem
  have hO7s := congrArg (fun x => x.2.2.2.2.2) hO7; dsimp only at hO7s
  have hS8_8 : st8.mach.data.regs.X24 = rf0.X24 := (hCal8 .s8 hCM.2.2.2.2.2.2.1).trans
    ((hR7 .s8).trans ((congrArg Prod.fst hO7s).trans (congrArg (fun x => x.2.2.1.1) hFix6)))
  have hS9_8 : st8.mach.data.regs.X25 = rf0.X25 := (hCal8 .s9 hCM.2.2.2.2.2.2.2.1).trans
    ((hR7 .s9).trans ((congrArg (fun x => x.2.1) hO7s).trans (congrArg (fun x => x.2.2.1.2) hFix6)))
  have hS10_8 : st8.mach.data.regs.X26 = rf0.X26 := (hCal8 .s10 hCM.2.2.2.2.2.2.2.2.1).trans
    ((hR7 .s10).trans
      ((congrArg (fun x => x.2.2.1) hO7s).trans (congrArg (fun x => x.2.2.2.1) hFix6)))
  have hS11_8 : st8.mach.data.regs.X27 = rf0.X27 := (hCal8 .s11 hCM.2.2.2.2.2.2.2.2.2).trans
    ((hR7 .s11).trans
      ((congrArg (fun x => x.2.2.2) hO7s).trans (congrArg (fun x => x.2.2.2.2) hFix6)))
  obtain ⟨w1, hw1⟩ := glue2 (b := spF) (n1 := 64) (n2 := 10) (leBytesToWord nafOut) bitBufW
    (by decide)
  obtain ⟨w2, hw2⟩ := glue2 (b := spF) (n1 := 74) (n2 := 1) w1 (fun i => stkW (74 + i)) (by decide)
  obtain ⟨stkW', hw3⟩ := glue2 (b := spF) (n1 := 75) (n2 := 9) w2 svW (by decide)
  refine ⟨_, stF, cW2, stkW', nafOut,
    hB5.trans (hB6.trans (hB7.trans (hB8.trans (hB9.trans (boot0Steps_one hRet))))),
    by rw [hLRet, hL9, hL8, hL7, hL6, hL5], hPcF,
    by rw [hRF, (hAg9 .sp).1.trans (congrArg (fun x => x.2.2.1) hCk9),
           show (spF + 300#32) + ((-300 : Int64).toBitVec.setWidth 32 + 336#32) =
             (spF + 300#32) + 36#32 by congr 1, hSpF],
    curveCalleeRegs_of_cal12_eq (by
      rw [hRF, hCal9, hsv7, hsv6, hsv5, hsv4, hsv3, hsv2, hsv1, hsv0]
      unfold cal12OfRf; rw [hS8_8, hS9_8, hS10_8, hS11_8]),
    ?_, hDigOut, hSumOut⟩
  have hM9' := (cryptoMemV2_mk1_unmatch hM9).2
  rw [hDF]; dsimp only [frEpi, rC, rPad, rSv, rOut, rSc] at hM9'
  rw [← hw3, ← hw2, ← hw1,
      show BitVec.ofNat 32 (4 * 64) = 256#32 from rfl,
      show BitVec.ofNat 32 (4 * 74) = 296#32 from rfl,
      show BitVec.ofNat 32 (4 * 75) = 300#32 from rfl]
  simp only [Std.ExtHashMap.sep_assoc] at hM9' ⊢
  rw [sep_push5] at hM9'; exact hM9'

/-- Canonical scalar corollary (`leBytesToNat s < edL`): directly discharges the ONLY panic edge
(`0x6001_3804 → 0x6000_ddec`) in `verify_raw` (`(|d_i| - 1) / 2 < 8` for all nonzero digits). -/
theorem bao1xBoot0_scalar_naf5_canonical (env : MmioEnv 32)
    (calWords : Nat) (hCal : 4 ≤ calWords)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spCal pOut pScalar : BitVec 32) (calW stkW : Nat → BitVec 32)
    (outInit sB : Nat → UInt8) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_SCALAR_NAF5)
    (hSp : st.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 84)))
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pScalar)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hVCal : (CryptoRegionV2.word spCal calWords calW).Valid)
    (hCalNW : spCal.toNat + 4 * calWords < 2 ^ 32)
    (hVStk : (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 84 stkW).Valid)
    (hOutAl : pOut.toNat % 4 = 0) (hOutNW : pOut.toNat + 256 < 2 ^ 32)
    (hScAl : pScalar.toNat % 4 = 0) (hScNW : pScalar.toNat + 32 < 2 ^ 32)
    (hCanon : leBytesToNat ((List.range 32).map sB) < edL)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal calWords calW).asSep ⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 84 stkW).asSep ⋆
      (CryptoRegionV2.byte pOut 256 outInit).asSep ⋆
      (CryptoRegionV2.byte pScalar 32 sB).asSep ⋆ frame) :
    ∃ (k : Nat) (st' : MmioState 32) (calW' stkW' : Nat → BitVec 32) (nafOut : Nat → UInt8),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 84)) ∧
      (∀ r ∈ curveCalleeRegs, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW').asSep ⋆
        (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 84 stkW').asSep ⋆
        (CryptoRegionV2.byte pOut 256 nafOut).asSep ⋆
        (CryptoRegionV2.byte pScalar 32 sB).asSep ⋆ frame) ∧
      (∀ j < 256, naf5ValidDigit (nafOut j)) ∧
      (∀ j < 256, i8Val (nafOut j) ≠ 0 → ((i8Val (nafOut j)).natAbs - 1) / 2 < 8) ∧
      nafSum nafOut = (leBytesToNat ((List.range 32).map sB) : Int) := by
  obtain ⟨k, st', cW', sW', nafOut, hB, hL, hP, hS, hC, hM, hD, hV⟩ :=
    bao1xBoot0_scalar_naf5_correct env calWords hCal st frame spCal pOut pScalar calW stkW
      outInit sB ra hPc hSp hA0 hA1 hRa hRaAl hVCal hCalNW hVStk hOutAl hOutNW hScAl hScNW
      (Nat.lt_trans hCanon edL_lt_pow255) hMem
  exact ⟨k, st', cW', sW', nafOut, hB, hL, hP, hS, hC, hM, hD,
    fun j hj hne => (naf5ValidDigit_index_lt_8 (hD j hj) hne).1, hV⟩

end

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_scalar_naf5_correct'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_scalar_naf5_correct

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_scalar_naf5_canonical'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_scalar_naf5_canonical

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
