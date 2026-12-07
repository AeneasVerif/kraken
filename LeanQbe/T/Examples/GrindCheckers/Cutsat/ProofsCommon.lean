/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.Spec
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Examples.Native.Curve25519Limbs

/-!
# Shared Arithmetic, Memory-Slicing & Decoder Lemmas (`GrindCheckers.Cutsat.ProofsCommon`)

Reusable pure proof helpers (`<= std3`, zero `sorry`) for both Mode 0 (`i64`/`i128`) and Mode 1
(`LcnfC0BigNum`) WP proofs:
- Signed-magnitude `BitVec 64` arithmetic (`bv64_signed_mag`, `bv64_neg_toInt`,
  `bv64_add_no_ovf_toInt`, `bv64_umul128_nat`, `bv64_addc_nat`, `bv64_subb_nat`,
  `bv64_emod_of_neg_mag`)
- `array64` slicing, single-cell extraction, and `bytes`/`region` ↔ `array64` conversions
- `decodeFastFact`, `decodeFastFacts`, `decodeBnFact`, `sbnSlotWf` preservation lemmas
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Native.Curve25519Limbs
open Int.Internal.Linear (Context)

/-! ## 1. Signed-Magnitude `BitVec 64` Arithmetic Lemmas -/

/-- For any `x : BitVec 64` with `x ≠ 0x8000000000000000#64`, extracting `neg = x >>> 63` and
`mag = if neg ≠ 0 then 0 - x else x` yields `mag.toNat < 2^63` and exact `x.toInt`. -/
public theorem bv64_signed_mag (x : BitVec 64) (hne : x ≠ 0x8000000000000000#64) :
    let neg := x >>> 63#64
    let mag := if neg ≠ 0#64 then 0#64 - x else x
    (neg = 0#64 ∨ neg = 1#64) ∧
    mag.toNat < 2 ^ 63 ∧
    x.toInt = (if neg = 0#64 then Int.ofNat mag.toNat else -Int.ofNat mag.toNat) := by
  dsimp only
  have hlt := x.isLt
  have hneNat : x.toNat ≠ 2 ^ 63 := by
    intro hc; apply hne; apply BitVec.eq_of_toNat_eq; simpa using hc
  have hshr : (x >>> 63#64).toNat = x.toNat / 2 ^ 63 := by
    change (x >>> (63 : Nat)).toNat = x.toNat / 2 ^ 63
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [BitVec.toInt_eq_toNat_cond]
  by_cases hx : x.toNat < 2 ^ 63
  · have hneg0 : x >>> 63#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [hshr]; simp [Nat.div_eq_of_lt hx]
    have h2 : 2 * x.toNat < 2 ^ 64 := by omega
    simp [hneg0, hx, h2]
  · have hneg1 : x >>> 63#64 = 1#64 := by
      apply BitVec.eq_of_toNat_eq; rw [hshr]; simp; omega
    have h2 : ¬ 2 * x.toNat < 2 ^ 64 := by omega
    have hsub : (0#64 - x).toNat = 2 ^ 64 - x.toNat := by bv_omega
    rw [hneg1]
    have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
    have hite : (if (1#64 : BitVec 64) ≠ 0#64 then 0#64 - x else x) = 0#64 - x := by
      simp [h10]
    have hite2 : (if (1#64 : BitVec 64) = 0#64 then Int.ofNat (0#64 - x).toNat
        else -Int.ofNat (0#64 - x).toNat) = -Int.ofNat (0#64 - x).toNat := by
      simp [h10]
    rw [hite, hite2, hsub]
    refine ⟨Or.inr rfl, by omega, ?_⟩
    simp only [h2, ↓reduceIte]
    change (x.toNat : Int) - (2 ^ 64 : Nat) = -((2 ^ 64 - x.toNat : Nat) : Int)
    omega

/-- Signed addition without overflow: if `(((a ^^^ s) &&& (b ^^^ s)) >>> 63#64) = 0#64` where
`s = a + b`, then `s.toInt = a.toInt + b.toInt`. -/
public theorem bv64_add_no_ovf_toInt (a b : BitVec 64)
    (h : (((a ^^^ (a + b)) &&& (b ^^^ (a + b))) >>> 63#64) = 0#64) :
    (a + b).toInt = a.toInt + b.toInt := by
  have hmsb : ((a ^^^ (a + b)) &&& (b ^^^ (a + b))).msb = false := by
    let z := (a ^^^ (a + b)) &&& (b ^^^ (a + b))
    have h63 : (z >>> (63 : Nat)).toNat = 0 := by
      change (z >>> 63#64).toNat = 0
      rw [show z >>> 63#64 = 0#64 from h]; rfl
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h63
    have hlt : z.toNat < 2 ^ 63 := by
      have := z.isLt
      have : 2 ^ 63 = 9223372036854775808 := by decide
      omega
    rw [BitVec.msb_eq_toNat]
    simp only [decide_eq_false_iff_not, Nat.not_le]
    exact hlt
  rw [BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor] at hmsb
  have ha := a.isLt; have hb := b.isLt
  have hadd : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := BitVec.toNat_add a b
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  rw [BitVec.msb_eq_toNat, BitVec.msb_eq_toNat, BitVec.msb_eq_toNat] at hmsb
  by_cases ha' : 2 ^ 63 ≤ a.toNat <;> by_cases hb' : 2 ^ 63 ≤ b.toNat <;>
    by_cases hs' : 2 ^ 63 ≤ (a + b).toNat <;>
    simp_all <;> omega

/-- Negation of a symmetric `BitVec 64` (`≠ INT64_MIN`) negates `.toInt`. -/
public theorem bv64_neg_toInt (x : BitVec 64) (hne : x ≠ 0x8000000000000000#64) :
    (0#64 - x).toInt = -x.toInt := by
  have hlt := x.isLt
  have hneNat : x.toNat ≠ 2 ^ 63 := by
    intro hc; apply hne; apply BitVec.eq_of_toNat_eq; simpa using hc
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  by_cases hx0 : x.toNat = 0
  · have hx : x = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hx0)
    subst hx; rfl
  · have hsub : (0#64 - x).toNat = 2 ^ 64 - x.toNat := by
      rw [BitVec.toNat_sub]; simp; omega
    rw [hsub]
    by_cases hx : 2 * x.toNat < 2 ^ 64 <;> simp [hx] <;> omega

/-- Nonnegative `u64` `< 2^63` has `.toInt = Int.ofNat .toNat`. -/
public theorem bv64_toInt_of_lt_pow63 (x : BitVec 64) (h : x.toNat < 2 ^ 63) :
    x.toInt = Int.ofNat x.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]
  have h2 : 2 * x.toNat < 2 ^ 64 := by omega
  simp [h2]

/-- Negative `0 - mag` with `mag < 2^63` has `.toInt = -Int.ofNat mag.toNat`. -/
public theorem bv64_neg_mag_toInt (m : BitVec 64) (h : m.toNat < 2 ^ 63) :
    (0#64 - m).toInt = -Int.ofNat m.toNat := by
  have hne : m ≠ 0x8000000000000000#64 := by
    intro hc; subst hc; simp at h
  rw [bv64_neg_toInt m hne, bv64_toInt_of_lt_pow63 m h]

/-- `(-c) + 1` in `BitVec 64` for `c ≠ INT64_MIN` and `c ≠ INT64_MIN + 1`. -/
public theorem bv64_neg_add_one_toInt (c : BitVec 64)
    (hneMin : c ≠ 0x8000000000000000#64) (hneMin1 : c ≠ 0x8000000000000001#64) :
    ((0#64 - c) + 1#64).toInt = -c.toInt + 1 := by
  have hlt := c.isLt
  have hneMinN : c.toNat ≠ 2 ^ 63 := by
    intro hc; apply hneMin; apply BitVec.eq_of_toNat_eq; simpa using hc
  have hneMin1N : c.toNat ≠ 2 ^ 63 + 1 := by
    intro hc; apply hneMin1; apply BitVec.eq_of_toNat_eq; simpa using hc
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  by_cases hc0 : c.toNat = 0
  · have hc : c = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hc0)
    subst hc; decide
  · have hsub : (0#64 - c).toNat = 2 ^ 64 - c.toNat := by
      rw [BitVec.toNat_sub]; simp; omega
    have hadd : ((0#64 - c) + 1#64).toNat = (2 ^ 64 - c.toNat + 1) % 2 ^ 64 := by
      rw [BitVec.toNat_add, hsub]; rfl
    rw [hadd]
    by_cases hc1 : c.toNat = 1
    · have : (2 ^ 64 - c.toNat + 1) % 2 ^ 64 = 0 := by omega
      rw [this]; simp [hc1]
    · have hmod : (2 ^ 64 - c.toNat + 1) % 2 ^ 64 = 2 ^ 64 - c.toNat + 1 := by omega
      rw [hmod]
      by_cases hlo : 2 * c.toNat < 2 ^ 64
      · have hhi : ¬ 2 * (2 ^ 64 - c.toNat + 1) < 2 ^ 64 := by omega
        simp only [hlo, hhi, ↓reduceIte]
        change ((2 ^ 64 - c.toNat + 1 : Nat) : Int) - (2 ^ 64 : Nat) = -(c.toNat : Int) + 1
        omega
      · have hhi : 2 * (2 ^ 64 - c.toNat + 1) < 2 ^ 64 := by omega
        simp only [hlo, hhi, ↓reduceIte]
        change ((2 ^ 64 - c.toNat + 1 : Nat) : Int) = -((c.toNat : Int) - (2 ^ 64 : Nat)) + 1
        omega

/-- Exact 128-bit unsigned product equation for `BitVec 64` `umulw` (`lo, hi`). -/
public theorem bv64_umul128_eq (a b : BitVec 64) :
    (a * b).toNat + 2 ^ 64 * ((a.setWidth 128 * b.setWidth 128) >>> 64).toNat =
      a.toNat * b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  have hmulLt : a.toNat * b.toNat < 2 ^ 128 := by
    have h1 : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
    simpa [← Nat.pow_add] using h1
  have ha128 : (a.setWidth 128).toNat = a.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hb128 : (b.setWidth 128).toNat = b.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hprod : (a.setWidth 128 * b.setWidth 128).toNat = a.toNat * b.toNat := by
    rw [BitVec.toNat_mul, ha128, hb128, Nat.mod_eq_of_lt hmulLt]
  have hhi : ((a.setWidth 128 * b.setWidth 128) >>> 64).toNat =
      (a.toNat * b.toNat) / 2 ^ 64 := by
    rw [BitVec.toNat_ushiftRight, hprod, Nat.shiftRight_eq_div_pow]
  have hlo : (a * b).toNat = (a.toNat * b.toNat) % 2 ^ 64 := BitVec.toNat_mul a b
  rw [hlo, hhi]
  have := Nat.mod_add_div (a.toNat * b.toNat) (2 ^ 64)
  omega

/-- Euclidean `emod` for negative magnitude `-m` modulo `d > 0`:
`(-Int.ofNat m).emod (Int.ofNat d) = if m % d = 0 then 0 else Int.ofNat (d - m % d)`. -/
public theorem neg_emod_eq (m d : Nat) (hd : 0 < d) :
    (-Int.ofNat m).emod (Int.ofNat d) =
      if m % d = 0 then 0 else Int.ofNat (d - m % d) := by
  have hmd : m = d * (m / d) + m % d := (Nat.div_add_mod m d).symm
  have hrlt : m % d < d := Nat.mod_lt m hd
  split
  · rename_i hr0
    have hdiv : Int.ofNat d ∣ (-Int.ofNat m) := by
      refine ⟨-Int.ofNat (m / d), ?_⟩
      change -(m : Int) = (d : Int) * -((m / d : Nat) : Int)
      rw [Int.mul_neg, ← Int.natCast_mul]
      omega
    exact Int.emod_eq_zero_of_dvd hdiv
  · rename_i hrne
    have h1 : -(m : Int) = (d : Int) * -((m / d + 1 : Nat) : Int) + ((d - m % d : Nat) : Int) := by
      rw [Int.mul_neg, ← Int.natCast_mul, Nat.mul_add, Nat.mul_one]
      omega
    change (-(m : Int)) % (d : Int) = ((d - m % d : Nat) : Int)
    rw [h1, Int.mul_add_emod_self_left,
      Int.emod_eq_of_lt (by omega) (by omega)]

/-! ## 2. `array64` Slicing, Single-Cell Extraction & `bytes`/`region` Bridges -/

/-- Split an `array64` at index `k ≤ xs.length`. -/
public theorem array64_split_at (a : BitVec 64) (xs : List (BitVec 64)) (k : Nat)
    (hk : k ≤ xs.length) :
    array64 a xs =
      (array64 a (xs.take k) ⋆ array64 (a + BitVec.ofNat 64 (8 * k)) (xs.drop k)) := by
  conv => lhs; rw [← List.take_append_drop k xs]
  rw [array64_append, List.length_take_of_le hk]

/-- Extract a contiguous slice `[off, off + len)` out of an `array64` as
`array64 (a + 8 * off) slice ⋆ frame`. -/
public theorem array64_slice_out (a : BitVec 64) (xs : List (BitVec 64)) (off len : Nat)
    (hb : off + len ≤ xs.length) :
    array64 a xs =
      (array64 (a + BitVec.ofNat 64 (8 * off)) ((xs.drop off).take len) ⋆
        (array64 a (xs.take off) ⋆
          array64 (a + BitVec.ofNat 64 (8 * (off + len))) (xs.drop (off + len)))) := by
  rw [array64_split_at a xs off (by omega)]
  have hlen : len ≤ (xs.drop off).length := by simp; omega
  rw [array64_split_at (a + BitVec.ofNat 64 (8 * off)) (xs.drop off) len hlen]
  rw [List.drop_drop, show off + len = len + off by omega]
  have haddr : a + BitVec.ofNat 64 (8 * off) + BitVec.ofNat 64 (8 * len) =
      a + BitVec.ofNat 64 (8 * (len + off)) := by
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [← Nat.add_mod, Nat.mul_add, Nat.add_comm (8 * off)]
  rw [haddr, ← sep_assoc, sep_comm (array64 a (xs.take off)), sep_assoc]

/-- Reassemble an `array64` after updating a contiguous slice `[off, off + len)` with `ys`
(`ys.length = len`). -/
public theorem array64_slice_in (a : BitVec 64) (xs ys : List (BitVec 64)) (off len : Nat)
    (hb : off + len ≤ xs.length) (hy : ys.length = len) :
    (array64 (a + BitVec.ofNat 64 (8 * off)) ys ⋆
      (array64 a (xs.take off) ⋆
        array64 (a + BitVec.ofNat 64 (8 * (off + len))) (xs.drop (off + len)))) =
      array64 a (xs.take off ++ ys ++ xs.drop (off + len)) := by
  have hlen1 : (xs.take off).length = off := List.length_take_of_le (by omega)
  have hlen12 : (xs.take off ++ ys).length = off + len := by simp [hlen1, hy]
  rw [array64_append a (xs.take off ++ ys) (xs.drop (off + len)), hlen12]
  rw [array64_append a (xs.take off) ys, hlen1]
  ac_rfl

/-- Extract a single `cell64` at index `idx < xs.length` out of an `array64`. -/
public theorem array64_cell_out (a : BitVec 64) (xs : List (BitVec 64)) (idx : Nat)
    (hi : idx < xs.length) :
    array64 a xs =
      (cell64 (a + BitVec.ofNat 64 (8 * idx)) (xs[idx]'hi) ⋆
        (array64 a (xs.take idx) ⋆
          array64 (a + BitVec.ofNat 64 (8 * (idx + 1))) (xs.drop (idx + 1)))) := by
  have h := array64_slice_out a xs idx 1 (by omega)
  have htake : (xs.drop idx).take 1 = [xs[idx]'hi] := by
    rw [List.drop_eq_getElem_cons hi]; rfl
  rw [htake] at h
  simpa [array64, Std.ExtHashMap.sep_emp] using h

/-- Reassemble an `array64` after updating a single `cell64` at index `idx < xs.length`. -/
public theorem array64_cell_in (a : BitVec 64) (xs : List (BitVec 64)) (idx : Nat) (v : BitVec 64)
    (hi : idx < xs.length) :
    (cell64 (a + BitVec.ofNat 64 (8 * idx)) v ⋆
      (array64 a (xs.take idx) ⋆
        array64 (a + BitVec.ofNat 64 (8 * (idx + 1))) (xs.drop (idx + 1)))) =
      array64 a (xs.set idx v) := by
  have h := array64_slice_in a xs [v] idx 1 (by omega) rfl
  have hset : xs.take idx ++ [v] ++ xs.drop (idx + 1) = xs.set idx v := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      by_cases hlt : k < idx
      · rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_take,
          List.getElem_set_ne (by omega)]
      · by_cases heq : k = idx
        · subst heq
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp [List.length_take_of_le (show k ≤ xs.length by omega)]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_drop,
            List.getElem_set_ne (by omega)]
          congr 1; simp [List.length_take_of_le (show idx ≤ xs.length by omega)]; omega
  rw [← hset]
  simpa [array64, Std.ExtHashMap.sep_emp] using h

private theorem toBytes_ofInt64_eq (x : Int) :
    Int.toBytes 8 (BitVec.ofInt 64 x).toInt = Int.toBytes 8 x := by
  rw [← Int.toBytes_emod 8, ← Int.toBytes_emod 8 x]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ 64 := Int.pow_pos (by decide)
  have hx : ((BitVec.ofInt 64 x).toNat : Int) = x % (2 ^ 64 : Int) := by
    rw [BitVec.toNat_ofInt]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]
  cases (BitVec.ofInt 64 x).msb
  · simp
  · simp only [↓reduceIte]
    rw [show (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) from rfl, Int.sub_emod_right, Int.emod_emod]

/-- Every list of `8 * k` bytes equals `bytes64 ws` for some `k`-word list `ws`. -/
public theorem exists_words64 :
    ∀ (k : Nat) (bs : List UInt8),
      bs.length = 8 * k → ∃ ws : List (BitVec 64), ws.length = k ∧ bytes64 ws = bs
  | 0, bs, hlen => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; exact ⟨[], rfl, rfl⟩
  | k + 1, bs, hlen => by
    have h8 : 8 ≤ bs.length := by omega
    have hlen1 : (bs.take 8).length = 8 := List.length_take_of_le h8
    have hlen2 : (bs.drop 8).length = 8 * k := by rw [List.length_drop, hlen]; omega
    obtain ⟨ws, hws, hbw⟩ := exists_words64 k (bs.drop 8) hlen2
    refine ⟨BitVec.ofInt 64 (Int.ofBytes (bs.take 8)) :: ws, by simp [hws], ?_⟩
    change Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes (bs.take 8))).toInt ++ bytes64 ws = bs
    rw [hbw, toBytes_ofInt64_eq]
    have htb := Int.toBytes_ofBytes_all (bs.take 8)
    rw [hlen1] at htb
    rw [htb]
    exact List.take_append_drop 8 bs

private theorem bytesOf_i64_eq_bytes64 (ws : List (BitVec 64)) :
    bytesOf (t := i64) ws = bytes64 ws := by
  induction ws with
  | nil => rfl
  | cons w t ih =>
    change Int.toBytes 8 ((toBits i64 w).setWidth 64).toInt ++ bytesOf (t := i64) t =
      Int.toBytes 8 w.toInt ++ bytes64 t
    rw [ih]; rfl

/-- `array64 p ws` equals `bytes p (bytes64 ws)`. -/
public theorem array64_eq_bytes_lia (p : BitVec 64) (ws : List (BitVec 64))
    (h : 8 * ws.length ≤ 2 ^ 64) : array64 p ws = bytes p (bytes64 ws) := by
  funext m
  apply propext
  constructor
  · intro hm
    rw [array64_eq_array] at hm
    exact ((array_eq_bytesOf (t := i64) p ws h hm).trans
      (congrArg (·.At p) (bytesOf_i64_eq_bytes64 ws))).symm
  · intro hm
    rw [← hm]
    exact array64_bytes p ws h

/-- Split a `region work wlen` into `array64 work ws ⋆ bytes tail ⋆ R` where `ws.length = wlen / 8`.
-/
public theorem region_to_array64_tail (p : BitVec 64) (wlen : Nat) (hw : wlen < 2 ^ 60)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region p wlen ⋆ R) m) :
    ∃ (ws : List (BitVec 64)) (tail : List UInt8),
      ws.length = wlen / 8 ∧ tail.length = wlen % 8 ∧
      ((array64 p ws ⋆ bytes (p + BitVec.ofNat 64 (8 * (wlen / 8))) tail) ⋆ R) m := by
  have h1 : ((fun m1 => ∃ (ws : List (BitVec 64)) (tail : List UInt8),
      ws.length = wlen / 8 ∧ tail.length = wlen % 8 ∧
      (array64 p ws ⋆ bytes (p + BitVec.ofNat 64 (8 * (wlen / 8))) tail) m1) ⋆ R) m := by
    refine sep_mono (fun m1 ⟨bs, hblen, hbe⟩ => ?_) hm
    have h8 : 8 * (wlen / 8) ≤ bs.length := by omega
    have htakeLen : (bs.take (8 * (wlen / 8))).length = 8 * (wlen / 8) :=
      List.length_take_of_le h8
    obtain ⟨ws, hwslen, hbw⟩ := exists_words64 (wlen / 8) (bs.take (8 * (wlen / 8))) htakeLen
    refine ⟨ws, bs.drop (8 * (wlen / 8)), hwslen, by simp [hblen]; omega, ?_⟩
    have hsplit : bytes p bs =
        (bytes p (bs.take (8 * (wlen / 8))) ⋆
          bytes (p + BitVec.ofNat 64 (8 * (wlen / 8))) (bs.drop (8 * (wlen / 8)))) := by
      have heq := eq_append_At p (bs.take (8 * (wlen / 8))) (bs.drop (8 * (wlen / 8))) (by
        simp; omega)
      rw [List.take_append_drop, htakeLen] at heq
      exact heq
    have h0 : bytes p bs m1 := hbe.symm
    rw [hsplit, ← hbw, ← array64_eq_bytes_lia p ws (by omega)] at h0
    exact h0
  rw [sep_ex_l] at h1
  rcases h1 with ⟨ws, h2⟩
  rw [sep_ex_l] at h2
  rcases h2 with ⟨tail, h3⟩
  rw [sep_pure_l] at h3
  rcases h3 with ⟨hwslen, h4⟩
  rw [sep_pure_l] at h4
  rcases h4 with ⟨htlen, h5⟩
  exact ⟨ws, tail, hwslen, htlen, h5⟩

/-- Recombine `(array64 p ws' ⋆ bytes (p + 8 * k) tail) ⋆ R` back into `region p wlen ⋆ R`. -/
public theorem array64_tail_to_region (p : BitVec 64) (wlen : Nat) (hw : wlen < 2 ^ 60)
    (ws' : List (BitVec 64)) (tail : List UInt8)
    (hwslen : ws'.length = wlen / 8) (htlen : tail.length = wlen % 8)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((array64 p ws' ⋆ bytes (p + BitVec.ofNat 64 (8 * (wlen / 8))) tail) ⋆ R) m) :
    (region p wlen ⋆ R) m := by
  rw [array64_eq_bytes_lia p ws' (by omega)] at hm
  have hbwLen : (bytes64 ws').length = 8 * (wlen / 8) := by
    rw [bytes64_length, hwslen]
  have hcomb : (bytes p (bytes64 ws') ⋆
      bytes (p + BitVec.ofNat 64 (8 * (wlen / 8))) tail) =
      bytes p (bytes64 ws' ++ tail) := by
    rw [← hbwLen]
    exact (eq_append_At p (bytes64 ws') tail (by rw [hbwLen, htlen]; omega)).symm
  rw [hcomb] at hm
  exact sep_mono (fun _ hf => ⟨bytes64 ws' ++ tail,
    by rw [List.length_append, hbwLen, htlen]; omega, hf.symm⟩) hm

/-! ## 3. Decoder Preservation Lemmas -/

public theorem decodeFastFact_coeffs_length (fs : List (BitVec 64)) (nVars stride idx : Nat) :
    (decodeFastFact fs nVars stride idx).coeffs.length = nVars := by
  simp [decodeFastFact]

public theorem decodeFastFact_eq_of_region (fs fs' : List (BitVec 64)) (nVars stride idx : Nat)
    (h : ∀ k, k < stride → fs'.getD (idx * stride + k) 0#64 = fs.getD (idx * stride + k) 0#64)
    (hs : stride = nVars + 3) :
    decodeFastFact fs' nVars stride idx = decodeFastFact fs nVars stride idx := by
  unfold decodeFastFact
  dsimp only
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2]
  congr 1
  apply List.map_congr_left
  intro v hv
  have hvlt : v < nVars := List.mem_range.mp hv
  have hk := h (3 + v) (by omega)
  exact congrArg BitVec.toInt (by simpa [Nat.add_assoc] using hk)

public theorem decodeFastFacts_getD (fs : List (BitVec 64)) (nVars stride maxFacts i : Nat)
    (hi : i < maxFacts) :
    (decodeFastFacts fs nVars stride maxFacts).getD i ⟨99, 0, 0, []⟩ =
      decodeFastFact fs nVars stride i := by
  unfold decodeFastFacts
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

public theorem decodeFastBStack_getD (bs : List (BitVec 64)) (nVars stride maxDepth j : Nat)
    (hj : j < maxDepth) :
    (decodeFastBStack bs nVars stride maxDepth).getD j ⟨0, ⟨99, 0, 0, []⟩⟩ =
      decodeFastFrame bs nVars stride j := by
  unfold decodeFastBStack
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

public theorem decodeFastBStack_length (bs : List (BitVec 64)) (nVars stride maxDepth : Nat) :
    (decodeFastBStack bs nVars stride maxDepth).length = maxDepth := by
  simp [decodeFastBStack]

public theorem decodeBnFact_coeffs_length (fs : List (BitVec 64)) (nVars ss fstr idx : Nat) :
    (decodeBnFact fs nVars ss fstr idx).coeffs.length = nVars := by
  simp [decodeBnFact]

public theorem decodeBnFacts_getD (fs : List (BitVec 64)) (nVars ss fstr maxFacts i : Nat)
    (hi : i < maxFacts) :
    (decodeBnFacts fs nVars ss fstr maxFacts).getD i ⟨99, 0, 0, []⟩ =
      decodeBnFact fs nVars ss fstr i := by
  unfold decodeBnFacts
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

public theorem decodeBnBStack_getD (bs : List (BitVec 64)) (nVars ss fstr maxDepth j : Nat)
    (hj : j < maxDepth) :
    (decodeBnBStack bs nVars ss fstr maxDepth).getD j ⟨0, ⟨99, 0, 0, []⟩⟩ =
      decodeBnFrame bs nVars ss fstr j := by
  unfold decodeBnBStack
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

public theorem decodeBnBStack_length (bs : List (BitVec 64)) (nVars ss fstr maxDepth : Nat) :
    (decodeBnBStack bs nVars ss fstr maxDepth).length = maxDepth := by
  simp [decodeBnBStack]

end LeanQbe.T.Examples.GrindCheckers.Cutsat
