/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Exec.Abi
public import LeanQbe.T.Examples.GrindCheckers.Common.Wire32
public import LeanQbe.T.Examples.GrindCheckers.Common.Wire64
import LeanQbe.T.Examples.Native.Curve25519Limbs
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# `GrindCheckers.Common.ProofKit`: Shared `List`, `BitVec`, `array64`, & `QbeCallSpec` Lemmas

Arch-free, `FastInterp`-free (`<= std3`, zero tactic `public import`) proof helpers shared across
all 7 `GrindCheckers` suites and `WasmHost`:
1. `BitVec 64` / `BitVec 32` index & signed-magnitude arithmetic (`idx32_*`, `bv64_mul8_div8`,
   `bv64_signed_mag`, `bv64_add_no_ovf_toInt`, `bv64_neg_toInt`, `bv64_umul128_eq`, `neg_emod_eq`).
2. Polymorphic `List` `getD`/`getElem`/`take`/`drop`/`set`/`slice32` lemmas.
3. `array64` / `region` / `bytes` slicing & reassembly (`array64_split_at`, `array64_split_add`,
   `array64_slice_out`, `array64_slice_in`, `array64_cell_out`, `array64_cell_in`,
   `array64_split5`/`join5`, `array64_split6`/`join6`, `region_to_array64_tail`,
   `array64_tail_to_region`).
4. One-call `QbeCallSpec` checker bridges over `Exec.Abi` (`callSpec_of_bytes3_wp`,
   `callSpec_of_region_wp`, `callSpec_buf2Out_of_bytes3_wp`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Common

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Native.Curve25519Limbs

public section

/-! ## 1. `BitVec` Index & Signed-Magnitude Arithmetic -/

theorem toNat_ofNat_lt64 {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem bv64_add_toNat (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

theorem bv64_add1_toNat (a : BitVec 64) (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1).toNat = a.toNat + 1 :=
  bv64_add_toNat a 1#64 h

theorem bv64_add1_lt60 {a : BitVec 64} (h : a.toNat < 2 ^ 60) :
    (a + 1#64).toNat = a.toNat + 1 :=
  bv64_add1_toNat a (by omega)

theorem bv64_sub1_pos {x : BitVec 64} (hx : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 :=
  BitVec.toNat_sub_of_le (show (1#64 : BitVec 64) ≤ x from hx)

theorem toNat_shr3_nat (x : BitVec 64) : (x >>> (3 : Nat)).toNat = x.toNat / 8 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem toNat_shr3 (x : BitVec 64) : (x >>> (3 : BitVec 64)).toNat = x.toNat / 8 :=
  toNat_shr3_nat x

theorem idx32_nat (i : Nat) (h : i < 2 ^ 60) :
    i * (4 % 2 ^ 64) % 2 ^ 64 / 4 = i := by omega

theorem idx32_bv (i : BitVec 64) (h : i.toNat < 2 ^ 60) :
    (i * 4#64).toNat / 4 = i.toNat := by
  rw [BitVec.toNat_mul]; exact idx32_nat i.toNat h

theorem idx32_add_bv (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 60) :
    ((a + b) * 4#64).toNat / 4 = a.toNat + b.toNat := by
  have hab : (a + b).toNat = a.toNat + b.toNat := bv64_add_toNat a b (by omega)
  rw [idx32_bv (a + b) (hab ▸ h), hab]

theorem idx32_add3_bv (a b c : BitVec 64) (h : a.toNat + b.toNat + c.toNat < 2 ^ 60) :
    ((a + b + c) * 4#64).toNat / 4 = a.toNat + b.toNat + c.toNat := by
  have hab : (a + b).toNat = a.toNat + b.toNat := bv64_add_toNat a b (by omega)
  rw [idx32_add_bv (a + b) c (hab ▸ h), hab]

theorem setWidth64_toNat_32 (x : BitVec 32) :
    (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

theorem nat_mul8_div8 (x : Nat) (hx : x < 2 ^ 60) :
    x * (8 % 2 ^ 64) % 2 ^ 64 / 8 = x := by omega

theorem bv64_mul8_div8 (x : BitVec 64) (hx : x.toNat < 2 ^ 60) :
    (x * 8#64).toNat / 8 = x.toNat := by
  rw [BitVec.toNat_mul]; exact nat_mul8_div8 x.toNat hx

theorem addr_mul4 (a idx : BitVec 64) :
    a + idx * 4#64 = a + BitVec.ofNat 64 (4 * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
    Nat.mul_comm]

theorem addr_add_mul4 (a off idx : BitVec 64) (h : off.toNat + idx.toNat < 2 ^ 60) :
    a + (off + idx) * 4#64 = a + BitVec.ofNat 64 (4 * (off.toNat + idx.toNat)) := by
  rw [addr_mul4, bv64_add_toNat off idx (by omega)]

theorem bv64_add_mul8_div8 (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 60) :
    ((a + b) * 8#64).toNat / 8 = a.toNat + b.toNat := by
  rw [bv64_mul8_div8 (a + b) (by rw [bv64_add_toNat a b (by omega)]; omega),
    bv64_add_toNat a b (by omega)]

theorem bv64_add3_mul8_div8 (a b c : BitVec 64) (h : a.toNat + b.toNat + c.toNat < 2 ^ 60) :
    ((a + b + c) * 8#64).toNat / 8 = a.toNat + b.toNat + c.toNat := by
  have hab : (a + b).toNat = a.toNat + b.toNat := bv64_add_toNat a b (by omega)
  rw [bv64_add_mul8_div8 (a + b) c (by omega), hab]

theorem addr_mul8 (p : BitVec 64) (x : BitVec 64) (a : Nat) (hx : x.toNat = a) :
    p + x * 8 = p + BitVec.ofNat 64 (8 * a) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, hx, show (8 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mul_comm]

theorem addr_mul8_add (p : BitVec 64) (a : Nat) (x : BitVec 64) (b : Nat)
    (ha : a < 2 ^ 58) (hx : x.toNat = b) (hb : b < 2 ^ 58) :
    p + BitVec.ofNat 64 (8 * a) + x * 8 = p + BitVec.ofNat 64 (8 * (a + b)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_mul, hx,
    show (8 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem bv_shr63_eq (x : BitVec 64) :
    x >>> (63 : BitVec 64) = 0#64 ∨ x >>> (63 : BitVec 64) = 1#64 := by
  have h : (x >>> (63 : BitVec 64)).toNat = x.toNat / 2 ^ 63 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hlt := x.isLt
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (show (x >>> (63 : BitVec 64)).toNat ≤ 1 by omega) with
    h0 | h1
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (BitVec.eq_of_toNat_eq h1)

theorem bv64_signed_mag (x : BitVec 64) (hne : x ≠ 0x8000000000000000#64) :
    let neg := x >>> 63#64
    let mag := if neg ≠ 0#64 then 0#64 - x else x
    (neg = 0#64 ∨ neg = 1#64) ∧
    mag.toNat < 2 ^ 63 ∧
    x.toInt = (if neg = 0#64 then Int.ofNat mag.toNat else -Int.ofNat mag.toNat) := by
  dsimp only
  have hlt := x.isLt
  have hneNat : x.toNat ≠ 2 ^ 63 := fun hc => hne (BitVec.eq_of_toNat_eq (by simpa using hc))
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
    have hsub : (0#64 - x).toNat = 2 ^ 64 - x.toNat := by rw [BitVec.toNat_sub]; simp; omega
    rw [hneg1]
    have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
    have hite : (if (1#64 : BitVec 64) ≠ 0#64 then 0#64 - x else x) = 0#64 - x := by simp [h10]
    have hite2 : (if (1#64 : BitVec 64) = 0#64 then Int.ofNat (0#64 - x).toNat
        else -Int.ofNat (0#64 - x).toNat) = -Int.ofNat (0#64 - x).toNat := by simp [h10]
    rw [hite, hite2, hsub]
    refine ⟨Or.inr rfl, by omega, ?_⟩
    simp only [h2, ↓reduceIte]
    change (x.toNat : Int) - (2 ^ 64 : Nat) = -((2 ^ 64 - x.toNat : Nat) : Int)
    omega

theorem bv64_add_no_ovf_toInt (a b : BitVec 64)
    (h : (((a ^^^ (a + b)) &&& (b ^^^ (a + b))) >>> 63#64) = 0#64) :
    (a + b).toInt = a.toInt + b.toInt := by
  have hmsb : ((a ^^^ (a + b)) &&& (b ^^^ (a + b))).msb = false := by
    let z := (a ^^^ (a + b)) &&& (b ^^^ (a + b))
    have h63 : (z >>> (63 : Nat)).toNat = 0 := by
      change (z >>> 63#64).toNat = 0; rw [show z >>> 63#64 = 0#64 from h]; rfl
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h63
    have hlt : z.toNat < 2 ^ 63 := by
      have := z.isLt
      have : 2 ^ 63 = 9223372036854775808 := by decide
      omega
    rw [BitVec.msb_eq_toNat]
    simp only [decide_eq_false_iff_not, Nat.not_le]; exact hlt
  rw [BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor] at hmsb
  have ha := a.isLt; have hb := b.isLt
  have hadd : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := BitVec.toNat_add a b
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  rw [BitVec.msb_eq_toNat, BitVec.msb_eq_toNat, BitVec.msb_eq_toNat] at hmsb
  by_cases ha' : 2 ^ 63 ≤ a.toNat <;> by_cases hb' : 2 ^ 63 ≤ b.toNat <;>
    by_cases hs' : 2 ^ 63 ≤ (a + b).toNat <;> simp_all <;> omega

theorem bv64_neg_toInt (x : BitVec 64) (hne : x ≠ 0x8000000000000000#64) :
    (0#64 - x).toInt = -x.toInt := by
  have hlt := x.isLt
  have hneNat : x.toNat ≠ 2 ^ 63 := fun hc => hne (BitVec.eq_of_toNat_eq (by simpa using hc))
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  by_cases hx0 : x.toNat = 0
  · subst_vars; have hx : x = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hx0); subst hx; rfl
  · have hsub : (0#64 - x).toNat = 2 ^ 64 - x.toNat := by rw [BitVec.toNat_sub]; simp; omega
    rw [hsub]
    by_cases hx : 2 * x.toNat < 2 ^ 64 <;> simp [hx] <;> omega

theorem bv64_toInt_of_lt_pow63 (x : BitVec 64) (h : x.toNat < 2 ^ 63) :
    x.toInt = Int.ofNat x.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]
  have h2 : 2 * x.toNat < 2 ^ 64 := by omega
  simp [h2]

theorem bv64_neg_mag_toInt (m : BitVec 64) (h : m.toNat < 2 ^ 63) :
    (0#64 - m).toInt = -Int.ofNat m.toNat := by
  have hne : m ≠ 0x8000000000000000#64 := by intro hc; subst hc; simp at h
  rw [bv64_neg_toInt m hne, bv64_toInt_of_lt_pow63 m h]

theorem bv64_neg_add_one_toInt (c : BitVec 64)
    (hneMin : c ≠ 0x8000000000000000#64) (hneMin1 : c ≠ 0x8000000000000001#64) :
    ((0#64 - c) + 1#64).toInt = -c.toInt + 1 := by
  have hlt := c.isLt
  have hneMinN : c.toNat ≠ 2 ^ 63 := fun hc => hneMin (BitVec.eq_of_toNat_eq (by simpa using hc))
  have hneMin1N : c.toNat ≠ 2 ^ 63 + 1 :=
    fun hc => hneMin1 (BitVec.eq_of_toNat_eq (by simpa using hc))
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  by_cases hc0 : c.toNat = 0
  · have hc : c = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hc0); subst hc; decide
  · have hsub : (0#64 - c).toNat = 2 ^ 64 - c.toNat := by rw [BitVec.toNat_sub]; simp; omega
    have hadd : ((0#64 - c) + 1#64).toNat = (2 ^ 64 - c.toNat + 1) % 2 ^ 64 := by
      rw [BitVec.toNat_add, hsub]; rfl
    rw [hadd]
    by_cases hc1 : c.toNat = 1
    · rw [show (2 ^ 64 - c.toNat + 1) % 2 ^ 64 = 0 by omega]; simp [hc1]
    · rw [show (2 ^ 64 - c.toNat + 1) % 2 ^ 64 = 2 ^ 64 - c.toNat + 1 by omega]
      by_cases hlo : 2 * c.toNat < 2 ^ 64
      · have hhi : ¬ 2 * (2 ^ 64 - c.toNat + 1) < 2 ^ 64 := by omega
        simp only [hlo, hhi, ↓reduceIte]
        change ((2 ^ 64 - c.toNat + 1 : Nat) : Int) - (2 ^ 64 : Nat) = -(c.toNat : Int) + 1; omega
      · have hhi : 2 * (2 ^ 64 - c.toNat + 1) < 2 ^ 64 := by omega
        simp only [hlo, hhi, ↓reduceIte]
        change ((2 ^ 64 - c.toNat + 1 : Nat) : Int) = -((c.toNat : Int) - (2 ^ 64 : Nat)) + 1; omega

theorem bv64_umul128_eq (a b : BitVec 64) :
    (a * b).toNat + 2 ^ 64 * ((a.setWidth 128 * b.setWidth 128) >>> 64).toNat =
      a.toNat * b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  have hmulLt : a.toNat * b.toNat < 2 ^ 128 := by
    simpa [← Nat.pow_add] using Nat.mul_lt_mul'' ha hb
  have ha128 : (a.setWidth 128).toNat = a.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hb128 : (b.setWidth 128).toNat = b.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hprod : (a.setWidth 128 * b.setWidth 128).toNat = a.toNat * b.toNat := by
    rw [BitVec.toNat_mul, ha128, hb128, Nat.mod_eq_of_lt hmulLt]
  rw [BitVec.toNat_mul a b, BitVec.toNat_ushiftRight, hprod, Nat.shiftRight_eq_div_pow]
  have := Nat.mod_add_div (a.toNat * b.toNat) (2 ^ 64); omega

theorem neg_emod_eq (m d : Nat) (hd : 0 < d) :
    (-Int.ofNat m).emod (Int.ofNat d) =
      if m % d = 0 then 0 else Int.ofNat (d - m % d) := by
  have hmd : m = d * (m / d) + m % d := (Nat.div_add_mod m d).symm
  have hrlt : m % d < d := Nat.mod_lt m hd
  split
  · rename_i hr0
    exact Int.emod_eq_zero_of_dvd ⟨-Int.ofNat (m / d), by
      change -(m : Int) = (d : Int) * -((m / d : Nat) : Int)
      rw [Int.mul_neg, ← Int.natCast_mul]; omega⟩
  · rename_i hrne
    have h1 : -(m : Int) = (d : Int) * -((m / d + 1 : Nat) : Int) + ((d - m % d : Nat) : Int) := by
      rw [Int.mul_neg, ← Int.natCast_mul, Nat.mul_add, Nat.mul_one]; omega
    change (-(m : Int)) % (d : Int) = ((d - m % d : Nat) : Int)
    rw [h1, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

/-! ## 2. Polymorphic `List` `getD`/`take`/`drop`/`set` & `slice32` Helpers -/

theorem getD_set_self {α : Type} (ws : List α) (k : Nat) (v dflt : α) (hk : k < ws.length) :
    (ws.set k v).getD k dflt = v := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem getD0_set_self (ws : List (BitVec 64)) (k : Nat) (v : BitVec 64)
    (hk : k < ws.length) : (ws.set k v).getD k 0#64 = v :=
  getD_set_self ws k v 0#64 hk

theorem getD_set_ne {α : Type} (ws : List α) (k j : Nat) (v dflt : α) (hne : j ≠ k) :
    (ws.set k v).getD j dflt = ws.getD j dflt := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]

theorem getD_eq_getElem {α : Type} (ws : List α) (k : Nat) (dflt : α) (hk : k < ws.length) :
    ws.getD k dflt = ws[k] := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem getElem_eq_getD {α : Type} (ws : List α) (dflt : α) {i j : Nat}
    (hi : i < ws.length) (hij : i = j) : ws[i] = ws.getD j dflt := by
  subst hij; exact (getD_eq_getElem ws i dflt hi).symm

theorem take_set_ge {α : Type} (l : List α) (n i : Nat) (v : α) (h : n ≤ i) :
    (l.set i v).take n = l.take n :=
  List.take_set_of_le h

theorem take_set_succ {α : Type} (xs : List α) (w : Nat) (v : α) (hw : w < xs.length) :
    (xs.set w v).take (w + 1) = xs.take w ++ [v] := by
  rw [List.take_add_one, List.getElem?_set_self hw, Option.toList_some,
    List.take_set_of_le (Nat.le_refl _)]

theorem drop_set_of_lt {α : Type} (xs : List α) (w i : Nat) (v : α) (hw : w < i) :
    (xs.set w v).drop i = xs.drop i := by
  induction xs generalizing w i with
  | nil => simp
  | cons _ rest ih =>
    cases i with
    | zero => omega
    | succ i =>
      cases w with
      | zero => simp
      | succ w => simp [ih w i (by omega)]

theorem drop_take_set_succ {α : Type} (l : List α) (base k : Nat) (v : α)
    (hk : base + k < l.length) :
    ((l.set (base + k) v).drop base).take (k + 1) = ((l.drop base).take k) ++ [v] := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro j hj1 _
    have hjk : j < k + 1 := by
      have : j < min (k + 1) (l.length - base) := by
        simpa [List.length_take, List.length_drop, List.length_set] using hj1
      omega
    have hlen : ((l.drop base).take k).length = k := by
      simp [List.length_take, List.length_drop]; omega
    simp only [List.getElem_take, List.getElem_drop]
    by_cases hlt : j < k
    · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by rw [hlen]; exact hlt)]
      simp
    · have hjeq : j = k := by omega
      subst hjeq
      rw [List.getElem_set_self (by simp; omega), List.getElem_append_right (by rw [hlen]; omega)]
      simp [hlen]

theorem drop_take_set_succ' {α : Type} (l : List α) (base o : Nat) (v : α)
    (hbo : base ≤ o) (ho : o < l.length) :
    ((l.set o v).drop base).take (o + 1 - base) = ((l.drop base).take (o - base)) ++ [v] := by
  have h := drop_take_set_succ l base (o - base) v (by omega)
  rwa [show base + (o - base) = o by omega, show o - base + 1 = o + 1 - base by omega] at h

theorem drop_take_set_lt {α : Type} (l : List α) (base k idx : Nat) (v : α) (h : idx < base) :
    ((l.set idx v).drop base).take k = (l.drop base).take k := by
  rw [drop_set_of_lt l idx base v h]

theorem drop_take_succ_cons {α : Type} (l : List α) (a len i : Nat)
    (hi : i < len) (hlen : a + len ≤ l.length) :
    ((l.drop a).take len).drop i =
      l[a + i]'(by omega) :: ((l.drop a).take len).drop (i + 1) := by
  apply List.ext_getElem
  · simp [List.length_drop, List.length_take]; omega
  · intro j hj1 _
    cases j with
    | zero => simp
    | succ _ =>
      simp only [List.getElem_drop, List.getElem_take, List.getElem_cons_succ]; congr 1; omega

theorem drop_take_split {α : Type} (l : List α) (a b c : Nat)
    (hab : a ≤ b) (hbc : b ≤ c) (_hc : c ≤ l.length := by omega) :
    (l.drop a).take (b - a) ++ (l.drop b).take (c - b) = (l.drop a).take (c - a) := by
  have hsum : c - a = (b - a) + (c - b) := by omega
  rw [hsum, List.take_add, List.drop_drop, show a + (b - a) = b by omega]

theorem drop_take_cons_left {α : Type} (l : List α) (p mid : Nat)
    (hp : p < mid) (hm : mid ≤ l.length) :
    (l.drop p).take (mid - p) = l[p]'(by omega) :: (l.drop (p + 1)).take (mid - (p + 1)) := by
  rw [List.drop_eq_getElem_cons (show p < l.length by omega),
    show mid - p = (mid - (p + 1)) + 1 by omega, List.take_succ_cons]

theorem take_drop_len {α : Type} {xs : List α} {off len : Nat} (hb : off + len ≤ xs.length) :
    ((xs.drop off).take len).length = len := by
  rw [List.length_take, List.length_drop]; omega

theorem slice32_zero (xs : List (BitVec 32)) (lo : Nat) : slice32 xs lo 0 = [] := by
  simp [slice32]

theorem slice32_snoc (xs : List (BitVec 32)) (off i : Nat) (hi : off + i < xs.length) :
    slice32 xs off (i + 1) = slice32 xs off i ++ [xs[off + i]] := by
  simp only [slice32]; rw [List.take_add_one]
  have hlt : i < (xs.drop off).length := by rw [List.length_drop]; omega
  rw [List.getElem?_eq_getElem hlt, Option.toList_some, List.getElem_drop]

theorem slice32_set_snoc (xs : List (BitVec 32)) (lo o : Nat) (v : BitVec 32)
    (hlo : lo ≤ o) (ho : o < xs.length) :
    slice32 (xs.set o v) lo (o + 1 - lo) = slice32 xs lo (o - lo) ++ [v] :=
  drop_take_set_succ' xs lo o v hlo ho

/-! ## 3. `array64` / `region` Slicing & Reassembly -/

theorem array64_split_at (a : BitVec 64) (xs : List (BitVec 64)) (k : Nat)
    (hk : k ≤ xs.length) :
    array64 a xs =
      (array64 a (xs.take k) ⋆ array64 (a + BitVec.ofNat 64 (8 * k)) (xs.drop k)) := by
  conv => lhs; rw [← List.take_append_drop k xs]
  rw [array64_append, List.length_take_of_le hk]

theorem array64_split_add (p : BitVec 64) (ws : List (BitVec 64)) (a k : Nat)
    (hk : k ≤ ws.length) :
    array64 (p + BitVec.ofNat 64 (8 * a)) ws =
      (array64 (p + BitVec.ofNat 64 (8 * a)) (ws.take k) ⋆
       array64 (p + BitVec.ofNat 64 (8 * (a + k))) (ws.drop k)) := by
  have h1 := array64_split_at (p + BitVec.ofNat 64 (8 * a)) ws k hk
  have haddr : p + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 (8 * k) =
      p + BitVec.ofNat 64 (8 * (a + k)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [← Nat.add_mod, Nat.mul_add]
  rwa [haddr] at h1

theorem array64_slice_out (a : BitVec 64) (xs : List (BitVec 64)) (off len : Nat)
    (hb : off + len ≤ xs.length) :
    array64 a xs =
      (array64 (a + BitVec.ofNat 64 (8 * off)) ((xs.drop off).take len) ⋆
        (array64 a (xs.take off) ⋆
          array64 (a + BitVec.ofNat 64 (8 * (off + len))) (xs.drop (off + len)))) := by
  rw [array64_split_at a xs off (by omega),
    array64_split_add a (xs.drop off) off len (by simp; omega), List.drop_drop,
    show off + len = len + off by omega, show len + off = off + len by omega]
  rw [← sep_assoc, sep_comm (array64 a (xs.take off)), sep_assoc]

theorem array64_slice_in (a : BitVec 64) (xs ys : List (BitVec 64)) (off len : Nat)
    (hb : off + len ≤ xs.length) (hy : ys.length = len) :
    (array64 (a + BitVec.ofNat 64 (8 * off)) ys ⋆
      (array64 a (xs.take off) ⋆
        array64 (a + BitVec.ofNat 64 (8 * (off + len))) (xs.drop (off + len)))) =
      array64 a (xs.take off ++ ys ++ xs.drop (off + len)) := by
  have hlen1 : (xs.take off).length = off := List.length_take_of_le (by omega)
  have hlen12 : (xs.take off ++ ys).length = off + len := by simp [hlen1, hy]
  rw [array64_append a (xs.take off ++ ys) (xs.drop (off + len)), hlen12,
    array64_append a (xs.take off) ys, hlen1]
  sep_perm

theorem array64_cell_out (a : BitVec 64) (xs : List (BitVec 64)) (idx : Nat)
    (hi : idx < xs.length) :
    array64 a xs =
      (cell64 (a + BitVec.ofNat 64 (8 * idx)) (xs[idx]'hi) ⋆
        (array64 a (xs.take idx) ⋆
          array64 (a + BitVec.ofNat 64 (8 * (idx + 1))) (xs.drop (idx + 1)))) := by
  have h := array64_slice_out a xs idx 1 (by omega)
  have htake : (xs.drop idx).take 1 = [xs[idx]'hi] := by rw [List.drop_eq_getElem_cons hi]; rfl
  rw [htake] at h; simpa [array64, Std.ExtHashMap.sep_emp] using h

theorem array64_cell_in (a : BitVec 64) (xs : List (BitVec 64)) (idx : Nat) (v : BitVec 64)
    (hi : idx < xs.length) :
    (cell64 (a + BitVec.ofNat 64 (8 * idx)) v ⋆
      (array64 a (xs.take idx) ⋆
        array64 (a + BitVec.ofNat 64 (8 * (idx + 1))) (xs.drop (idx + 1)))) =
      array64 a (xs.set idx v) := by
  have h := array64_slice_in a xs [v] idx 1 (by omega) rfl
  have hset : xs.take idx ++ [v] ++ xs.drop (idx + 1) = xs.set idx v := by
    apply List.ext_getElem (by simp; omega)
    intro k _ _
    by_cases hlt : k < idx
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_take, List.getElem_set_ne (by omega)]
    · by_cases heq : k = idx
      · subst heq
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp [List.length_take_of_le (show k ≤ xs.length by omega)]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_drop,
          List.getElem_set_ne (by omega)]
        congr 1; simp [List.length_take_of_le (show idx ≤ xs.length by omega)]; omega
  rw [← hset]; simpa [array64, Std.ExtHashMap.sep_emp] using h

theorem array64_split5 (w : BitVec 64) (ws : List (BitVec 64))
    (n0 n1 n2 n3 : Nat) (hsum : n0 + n1 + n2 + n3 ≤ ws.length) :
    array64 w ws =
      (array64 w (ws.take n0) ⋆
        array64 (w + BitVec.ofNat 64 (8 * n0)) ((ws.drop n0).take n1) ⋆
        array64 (w + BitVec.ofNat 64 (8 * (n0 + n1))) ((ws.drop (n0 + n1)).take n2) ⋆
        array64 (w + BitVec.ofNat 64 (8 * (n0 + n1 + n2))) ((ws.drop (n0 + n1 + n2)).take n3) ⋆
        array64 (w + BitVec.ofNat 64 (8 * (n0 + n1 + n2 + n3)))
          (ws.drop (n0 + n1 + n2 + n3))) := by
  rw [array64_split_at w ws n0 (by omega),
    array64_split_add w (ws.drop n0) n0 n1 (by simp; omega), List.drop_drop,
    array64_split_add w (ws.drop (n0 + n1)) (n0 + n1) n2 (by simp; omega), List.drop_drop,
    array64_split_add w (ws.drop (n0 + n1 + n2)) (n0 + n1 + n2) n3 (by simp; omega),
    List.drop_drop]
  sep_perm

theorem array64_join5 (w : BitVec 64) {n0 n1 n2 n3 : Nat}
    (l0 l1 l2 l3 l4 : List (BitVec 64))
    (h0 : l0.length = n0) (h1 : l1.length = n1) (h2 : l2.length = n2) (h3 : l3.length = n3) :
    (array64 w l0 ⋆
      array64 (w + BitVec.ofNat 64 (8 * n0)) l1 ⋆
      array64 (w + BitVec.ofNat 64 (8 * (n0 + n1))) l2 ⋆
      array64 (w + BitVec.ofNat 64 (8 * (n0 + n1 + n2))) l3 ⋆
      array64 (w + BitVec.ofNat 64 (8 * (n0 + n1 + n2 + n3))) l4) =
      array64 w (l0 ++ l1 ++ l2 ++ l3 ++ l4) := by
  rw [array64_append, array64_append, array64_append, array64_append]
  simp only [List.length_append, h0, h1, h2, h3, sep_assoc]

theorem array64_split6 (w : BitVec 64) (ws : List (BitVec 64))
    (n0 n1 n2 n3 n4 : Nat) (hsum : n0 + n1 + n2 + n3 + n4 ≤ ws.length) :
    array64 w ws =
      (array64 w (ws.take n0) ⋆
        array64 (w + BitVec.ofNat 64 (8 * n0)) ((ws.drop n0).take n1) ⋆
        array64 (w + BitVec.ofNat 64 (8 * (n0 + n1))) ((ws.drop (n0 + n1)).take n2) ⋆
        array64 (w + BitVec.ofNat 64 (8 * (n0 + n1 + n2))) ((ws.drop (n0 + n1 + n2)).take n3) ⋆
        array64 (w + BitVec.ofNat 64 (8 * (n0 + n1 + n2 + n3)))
          ((ws.drop (n0 + n1 + n2 + n3)).take n4) ⋆
        array64 (w + BitVec.ofNat 64 (8 * (n0 + n1 + n2 + n3 + n4)))
          (ws.drop (n0 + n1 + n2 + n3 + n4))) := by
  rw [array64_split5 w ws n0 n1 n2 n3 (by omega),
    array64_split_add w (ws.drop (n0 + n1 + n2 + n3)) (n0 + n1 + n2 + n3) n4 (by simp; omega),
    List.drop_drop]
  sep_perm

theorem array64_join6 (w : BitVec 64) {n0 n1 n2 n3 n4 : Nat}
    (l0 l1 l2 l3 l4 l5 : List (BitVec 64))
    (h0 : l0.length = n0) (h1 : l1.length = n1) (h2 : l2.length = n2)
    (h3 : l3.length = n3) (h4 : l4.length = n4) :
    (array64 w l0 ⋆
      array64 (w + BitVec.ofNat 64 (8 * n0)) l1 ⋆
      array64 (w + BitVec.ofNat 64 (8 * (n0 + n1))) l2 ⋆
      array64 (w + BitVec.ofNat 64 (8 * (n0 + n1 + n2))) l3 ⋆
      array64 (w + BitVec.ofNat 64 (8 * (n0 + n1 + n2 + n3))) l4 ⋆
      array64 (w + BitVec.ofNat 64 (8 * (n0 + n1 + n2 + n3 + n4))) l5) =
      array64 w (l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5) := by
  rw [array64_append, array64_append, array64_append, array64_append, array64_append]
  simp only [List.length_append, h0, h1, h2, h3, h4, sep_assoc]

theorem region_to_array64_tail (p : BitVec 64) (wlen : Nat) (hw : wlen < 2 ^ 60)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region p wlen ⋆ R) m) :
    ∃ (ws : List (BitVec 64)) (tail : List UInt8),
      ws.length = wlen / 8 ∧ tail.length = wlen % 8 ∧
      ((array64 p ws ⋆ bytes (p + BitVec.ofNat 64 (8 * (wlen / 8))) tail) ⋆ R) m := by
  have h1 : ((fun m1 => ∃ (ws : List (BitVec 64)) (tail : List UInt8),
      ws.length = wlen / 8 ∧ tail.length = wlen % 8 ∧
      (array64 p ws ⋆ bytes (p + BitVec.ofNat 64 (8 * (wlen / 8))) tail) m1) ⋆ R) m := by
    refine sep_mono (fun m1 ⟨bs, hblen, hbe⟩ => ?_) hm
    have htakeLen : (bs.take (8 * (wlen / 8))).length = 8 * (wlen / 8) :=
      List.length_take_of_le (by omega)
    obtain ⟨ws, hwslen, hbw⟩ := exists_words64 (wlen / 8) (bs.take (8 * (wlen / 8))) htakeLen
    refine ⟨ws, bs.drop (8 * (wlen / 8)), hwslen, by simp [hblen]; omega, ?_⟩
    have hsplit : bytes p bs =
        (bytes p (bs.take (8 * (wlen / 8))) ⋆
          bytes (p + BitVec.ofNat 64 (8 * (wlen / 8))) (bs.drop (8 * (wlen / 8)))) := by
      have heq := eq_append_At p (bs.take (8 * (wlen / 8))) (bs.drop (8 * (wlen / 8)))
        (by simp; omega)
      rwa [List.take_append_drop, htakeLen] at heq
    have h0 : bytes p bs m1 := hbe.symm
    rwa [hsplit, ← hbw, ← array64_eq_bytes p ws (by omega)] at h0
  rw [sep_ex_l] at h1; rcases h1 with ⟨ws, h2⟩
  rw [sep_ex_l] at h2; rcases h2 with ⟨tail, h3⟩
  rw [sep_pure_l] at h3; rcases h3 with ⟨hwslen, h4⟩
  rw [sep_pure_l] at h4; rcases h4 with ⟨htlen, h5⟩
  exact ⟨ws, tail, hwslen, htlen, h5⟩

theorem array64_tail_to_region (p : BitVec 64) (wlen : Nat) (hw : wlen < 2 ^ 60)
    (ws' : List (BitVec 64)) (tail : List UInt8)
    (hwslen : ws'.length = wlen / 8) (htlen : tail.length = wlen % 8)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((array64 p ws' ⋆ bytes (p + BitVec.ofNat 64 (8 * (wlen / 8))) tail) ⋆ R) m) :
    (region p wlen ⋆ R) m := by
  rw [array64_eq_bytes p ws' (by omega)] at hm
  have hbwLen : (bytes64 ws').length = 8 * (wlen / 8) := by rw [bytes64_length_eq, hwslen]
  have hcomb : (bytes p (bytes64 ws') ⋆
      bytes (p + BitVec.ofNat 64 (8 * (wlen / 8))) tail) =
      bytes p (bytes64 ws' ++ tail) := by
    rw [← hbwLen]
    exact (eq_append_At p (bytes64 ws') tail (by rw [hbwLen, htlen]; omega)).symm
  rw [hcomb] at hm
  exact sep_mono (fun _ hf => ⟨bytes64 ws' ++ tail,
    by rw [List.length_append, hbwLen, htlen]; omega, hf.symm⟩) hm

theorem bytes3_align8_unpack {prob plen cert clen work wlen : BitVec 64}
    {pb cb wb : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : (bytes prob pb ⋆ bytes cert cb ⋆ bytes work wb ⋆ R) mem)
    (hpl : plen.toNat = pb.length) (hcl : clen.toNat = cb.length) (hwl : wlen.toNat = wb.length)
    (hpb60 : pb.length < 2 ^ 60) (hcb60 : cb.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hcP : plen &&& 7#64 = 0#64) (hcC : clen &&& 7#64 = 0#64) (hcW : wlen &&& 7#64 = 0#64) :
    ∃ ps cs ws : List (BitVec 64),
      ps.length = (plen >>> (3 : Nat)).toNat ∧
      cs.length = (clen >>> (3 : Nat)).toNat ∧
      ws.length = (wlen >>> (3 : Nat)).toNat ∧
      ps.length = pb.length / 8 ∧ cs.length = cb.length / 8 ∧ ws.length = wb.length / 8 ∧
      bytes64 ps = pb ∧ bytes64 cs = cb ∧ bytes64 ws = wb ∧
      (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ws ⋆ R) mem := by
  have hmod8 : ∀ x : BitVec 64, (x &&& 7#64) = 0#64 → x.toNat % 8 = 0 := fun x hx => by
    have h1 : (x &&& 7#64).toNat = 0 := by rw [hx]; rfl
    rw [BitVec.toNat_and] at h1
    change x.toNat &&& (2 ^ 3 - 1) = 0 at h1
    rwa [Nat.and_two_pow_sub_one_eq_mod] at h1
  obtain ⟨ps, hpsL, hpsB⟩ := exists_words64 (pb.length / 8) pb
    (by have := hmod8 plen hcP; omega)
  obtain ⟨cs, hcsL, hcsB⟩ := exists_words64 (cb.length / 8) cb
    (by have := hmod8 clen hcC; omega)
  obtain ⟨ws, hwsL, hwsB⟩ := exists_words64 (wb.length / 8) wb
    (by have := hmod8 wlen hcW; omega)
  refine ⟨ps, cs, ws,
    by rw [toNat_shr3_nat, hpl, hpsL], by rw [toNat_shr3_nat, hcl, hcsL],
    by rw [toNat_shr3_nat, hwl, hwsL],
    hpsL, hcsL, hwsL, hpsB, hcsB, hwsB, ?_⟩
  rw [array64_eq_bytes prob ps (by omega), array64_eq_bytes cert cs (by omega),
    array64_eq_bytes work ws (by omega), hpsB, hcsB, hwsB]
  exact hm

/-! ## 4. One-Call `QbeCallSpec` Bridges Over `Exec.Abi` -/

/-- Build a zero-output `NativeAbi.buf2Work workLen` `QbeCallSpec` directly from a 3-buffer
`(bytes p0 b0 ⋆ bytes p1 b1 ⋆ bytes ps wb ⋆ R)` WP proof. -/
theorem callSpec_of_bytes3_wp {U : QbeUnit} {fn : Sym} {workLen : Nat}
    {dom : NativeDom} {post : NativePost}
    {body : Func [i64, i64, i64, i64, i64, i64] [i64]}
    (hmem : (⟨fn, [i64, i64, i64, i64, i64, i64], [i64], body⟩ : Fn) ∈ U.mod.fns)
    (hdomImp : ∀ ins, dom ins = true →
      nativeArenaDom (NativeAbi.buf2Work workLen) maxNativeArenaBytes ins = true)
    (hwp : ∀ {ins : NativeInputs}, dom ins = true →
      ∀ (hi : 1 < ins.size) (p0 p1 ps : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64),
        (BitVec.ofNat 64 (ins[0]).length).toNat = (ins[0]).length →
        (BitVec.ofNat 64 (ins[1]).length).toNat = (ins[1]).length →
        (BitVec.ofNat 64 workLen).toNat =
          (List.replicate workLen (0 : UInt8)).length →
        (ins[0]).length ≤ 2 ^ 40 →
        (ins[1]).length ≤ 2 ^ 40 →
        (List.replicate workLen (0 : UInt8)).length ≤ 2 ^ 40 →
        (bytes p0 ins[0] ⋆ bytes p1 ins[1] ⋆ bytes ps (List.replicate workLen 0) ⋆ R) m →
        Func.wp U.env body
          ⟨p0, BitVec.ofNat 64 (ins[0]).length,
            p1, BitVec.ofNat 64 (ins[1]).length,
            ps, BitVec.ofNat 64 workLen, ()⟩ m
          (fun vs _ => post ins ⟨vs.1, #[]⟩)
          (fun _ _ _ _ => False)) :
    QbeCallSpec U fn (NativeAbi.buf2Work workLen) dom post := by
  refine QbeCallSpec.ofBuf2Work (body := body) hmem hdomImp ?_
  intro ins hdom hi p0 p1 ps R m h0 h1 hw hm
  unfold maxNativeArenaBytes at h0 h1 hw
  exact hwp hdom hi p0 p1 ps R m
    (toNat_ofNat_lt64 (by omega))
    (toNat_ofNat_lt64 (by omega))
    (by rw [List.length_replicate]; exact toNat_ofNat_lt64 (by omega))
    (by omega) (by omega) (by rw [List.length_replicate]; omega) hm

/-- Build a zero-output `NativeAbi.buf2Work workLen` `QbeCallSpec` directly from a 2-buffer +
`region ps workLen` WP proof (`Cutsat`, `Field`). -/
theorem callSpec_of_region_wp {U : QbeUnit} {fn : Sym} {workLen : Nat}
    {dom : NativeDom} {post : NativePost}
    {body : Func [i64, i64, i64, i64, i64, i64] [i64]}
    (hmem : (⟨fn, [i64, i64, i64, i64, i64, i64], [i64], body⟩ : Fn) ∈ U.mod.fns)
    (hdomImp : ∀ ins, dom ins = true →
      nativeArenaDom (NativeAbi.buf2Work workLen) maxNativeArenaBytes ins = true)
    (hwp : ∀ {ins : NativeInputs}, dom ins = true →
      ∀ (hi : 1 < ins.size) (p0 p1 ps : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64),
        (BitVec.ofNat 64 (ins[0]).length).toNat = (ins[0]).length →
        (BitVec.ofNat 64 (ins[1]).length).toNat = (ins[1]).length →
        (BitVec.ofNat 64 workLen).toNat = workLen →
        (ins[0]).length ≤ 2 ^ 40 →
        (ins[1]).length ≤ 2 ^ 40 →
        workLen ≤ 2 ^ 40 →
        (bytes p0 ins[0] ⋆ bytes p1 ins[1] ⋆ region ps workLen ⋆ R) m →
        Func.wp U.env body
          ⟨p0, BitVec.ofNat 64 (ins[0]).length,
            p1, BitVec.ofNat 64 (ins[1]).length,
            ps, BitVec.ofNat 64 workLen, ()⟩ m
          (fun vs _ => post ins ⟨vs.1, #[]⟩)
          (fun _ _ _ _ => False)) :
    QbeCallSpec U fn (NativeAbi.buf2Work workLen) dom post := by
  refine QbeCallSpec.ofBuf2Work (body := body) hmem hdomImp ?_
  intro ins hdom hi p0 p1 ps R m h0 h1 hw hm
  unfold maxNativeArenaBytes at h0 h1 hw
  have hm1 : (Eq ((List.replicate workLen 0).At ps) ⋆
      (bytes p0 ins[0] ⋆ bytes p1 ins[1] ⋆ R)) m := sep_ac hm
  have hm2 : (region ps workLen ⋆ (bytes p0 ins[0] ⋆ bytes p1 ins[1] ⋆ R)) m :=
    sep_mono (fun _ h => ⟨List.replicate workLen 0, List.length_replicate, h.symm⟩) hm1
  have hmReg : (bytes p0 ins[0] ⋆ bytes p1 ins[1] ⋆ region ps workLen ⋆ R) m := by
    fperm hm2
  exact hwp hdom hi p0 p1 ps R m
    (toNat_ofNat_lt64 (by omega))
    (toNat_ofNat_lt64 (by omega))
    (toNat_ofNat_lt64 (by omega))
    (by omega) (by omega) (by omega) hmReg

/-- Build a scratch-readback `NativeAbi.buf2Out workLen workLen` (`canon3BufAbi workLen`)
`QbeCallSpec` directly from a 3-buffer WP proof (`CommRing`, `WasmHost`). -/
theorem callSpec_buf2Out_of_bytes3_wp {U : QbeUnit} {fn : Sym} {workLen : Nat}
    {dom : NativeDom} {post : NativePost}
    {body : Func [i64, i64, i64, i64, i64, i64] [i64]}
    (hmem : (⟨fn, [i64, i64, i64, i64, i64, i64], [i64], body⟩ : Fn) ∈ U.mod.fns)
    (hdomImp : ∀ ins, dom ins = true →
      nativeArenaDom (NativeAbi.buf2Out workLen workLen) maxNativeArenaBytes ins = true)
    (hwp : ∀ {ins : NativeInputs}, dom ins = true →
      ∀ (hi : 1 < ins.size) (p0 p1 ps : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64),
        (BitVec.ofNat 64 (ins[0]).length).toNat = (ins[0]).length →
        (BitVec.ofNat 64 (ins[1]).length).toNat = (ins[1]).length →
        (BitVec.ofNat 64 workLen).toNat =
          (List.replicate workLen (0 : UInt8)).length →
        (ins[0]).length ≤ 2 ^ 40 →
        (ins[1]).length ≤ 2 ^ 40 →
        (List.replicate workLen (0 : UInt8)).length ≤ 2 ^ 40 →
        (bytes p0 ins[0] ⋆ bytes p1 ins[1] ⋆ bytes ps (List.replicate workLen 0) ⋆ R) m →
        Func.wp U.env body
          ⟨p0, BitVec.ofNat 64 (ins[0]).length,
            p1, BitVec.ofNat 64 (ins[1]).length,
            ps, BitVec.ofNat 64 workLen, ()⟩ m
          (fun vs m' => ∃ (wb' : List UInt8),
            wb'.length = workLen ∧
            (bytes p0 ins[0] ⋆ bytes p1 ins[1] ⋆ bytes ps wb' ⋆ R) m' ∧
            post ins ⟨vs.1, #[wb']⟩)
          (fun _ _ _ _ => False)) :
    QbeCallSpec U fn (NativeAbi.buf2Out workLen workLen) dom post := by
  refine QbeCallSpec.ofBuf2Out (body := body) (Nat.le_refl _) hmem hdomImp ?_
  intro ins hdom hi p0 p1 ps R m h0 h1 hw hm
  unfold maxNativeArenaBytes at h0 h1 hw
  have htr := hwp hdom hi p0 p1 ps R m
    (toNat_ofNat_lt64 (by omega))
    (toNat_ofNat_lt64 (by omega))
    (by rw [List.length_replicate]; exact toNat_ofNat_lt64 (by omega))
    (by omega) (by omega) (by rw [List.length_replicate]; omega) hm
  refine wp_mono (fun vs m' ⟨wb', hwbL, hmOut, hp⟩ => ?_)
    (fun _ _ _ _ h => h) (body Val Cont _) m htr
  dsimp only [bytes] at hmOut ⊢
  exact ⟨wb', Eq (ins[0].At p0) ⋆ Eq (ins[1].At p1) ⋆ R, hwbL, sep_ac hmOut, hp⟩

end

end LeanQbe.T.Examples.GrindCheckers.Common
