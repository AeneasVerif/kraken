/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `framecalc` standard module: `Index64`

Shared pure kernel (`<= std3`) helper lemmas for 64-bit pointer/index arithmetic and polymorphic
`List.getD` ↔ `List.getElem` / `List.set` / `List.take` normalization:
* Bounded native `BitVec 64` addition, subtraction, and stride-8 / stride-4 / stride-2
  cancellations (`bv64_mul8_div8`, `bv64_mul4_div4`, `bv64_mul2_div2`, `bv64_slot_idx_*`).
* Raw `C0Step`-emitted modulo-div & alignment cancellations (`raw_mul8_div8`, `raw_add_mul8_div8`,
  `raw_mul4_div4`, `raw_add_mul4_div4`, `bv64_mod4_of_and3`, `bv32_sw64_mul48_*`).
* Polymorphic `List.getD` ↔ `List.getElem` / `List.set` / `List.take` normalization
  (`list_getD_eq_getElem`, `list_getD_set_self`, `list_getD_set_ne`, `list_take_cons_drop_eq_set`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FC.Index64

/-! ## 1. Bounded Native `BitVec 64` Stride-8 / Stride-4 / Stride-2 Cancellations -/

@[simp] public theorem bv64_add_toNat {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

@[simp] public theorem bv64_add1_toNat {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 :=
  bv64_add_toNat h

@[simp] public theorem bv64_sub_toNat {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

public theorem bv64_ofNat_toNat_of_lt {k : Nat} (hk : k < 2 ^ 64) :
    (BitVec.ofNat 64 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

public theorem bv64_mul2_toNat_of_lt {x : BitVec 64} (hx : 2 * x.toNat < 2 ^ 64) :
    (x * 2#64).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_mul, show (2#64).toNat = 2 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt hx]

public theorem bv64_mul4_toNat_of_lt {x : BitVec 64} (hx : 4 * x.toNat < 2 ^ 64) :
    (x * 4#64).toNat = 4 * x.toNat := by
  rw [BitVec.toNat_mul, show (4#64).toNat = 4 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt hx]

public theorem bv64_mul8_toNat_of_lt {x : BitVec 64} (hx : 8 * x.toNat < 2 ^ 64) :
    (x * 8#64).toNat = 8 * x.toNat := by
  rw [BitVec.toNat_mul, show (8#64).toNat = 8 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt hx]

public theorem bv64_mul2_div2 {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    (x * 2#64).toNat / 2 = x.toNat := by
  rw [bv64_mul2_toNat_of_lt (Nat.mul_lt_mul_of_pos_left hx (by decide : 0 < 2)),
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

public theorem bv64_mul4_div4 {x : BitVec 64} (hx : x.toNat < 2 ^ 62) :
    (x * 4#64).toNat / 4 = x.toNat := by
  rw [bv64_mul4_toNat_of_lt (Nat.mul_lt_mul_of_pos_left hx (by decide : 0 < 4)),
    Nat.mul_div_cancel_left _ (by decide : 0 < 4)]

public theorem bv64_mul8_div8 {x : BitVec 64} (hx : x.toNat < 2 ^ 61) :
    (x * 8#64).toNat / 8 = x.toNat := by
  rw [bv64_mul8_toNat_of_lt (Nat.mul_lt_mul_of_pos_left hx (by decide : 0 < 8)),
    Nat.mul_div_cancel_left _ (by decide : 0 < 8)]

public theorem bv64_add_mul2_div2 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 63) :
    ((a + b) * 2#64).toNat / 2 = a.toNat + b.toNat := by
  have hab : (a + b).toNat = a.toNat + b.toNat :=
    bv64_add_toNat (Nat.lt_trans h (by decide))
  rw [bv64_mul2_div2 (hab ▸ h), hab]

public theorem bv64_add_mul4_div4 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 62) :
    ((a + b) * 4#64).toNat / 4 = a.toNat + b.toNat := by
  have hab : (a + b).toNat = a.toNat + b.toNat :=
    bv64_add_toNat (Nat.lt_trans h (by decide))
  rw [bv64_mul4_div4 (hab ▸ h), hab]

public theorem bv64_add_mul8_div8 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 61) :
    ((a + b) * 8#64).toNat / 8 = a.toNat + b.toNat := by
  have hab : (a + b).toNat = a.toNat + b.toNat :=
    bv64_add_toNat (Nat.lt_trans h (by decide))
  rw [bv64_mul8_div8 (hab ▸ h), hab]

public theorem bv64_add3_mul4_div4 {a b c : BitVec 64}
    (h : a.toNat + b.toNat + c.toNat < 2 ^ 62) :
    ((a + b + c) * 4#64).toNat / 4 = a.toNat + b.toNat + c.toNat := by
  have hab : (a + b).toNat = a.toNat + b.toNat :=
    bv64_add_toNat (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h) (by decide))
  rw [bv64_add_mul4_div4 (hab ▸ h), hab]

public theorem bv64_add3_mul8_div8 {a b c : BitVec 64}
    (h : a.toNat + b.toNat + c.toNat < 2 ^ 61) :
    ((a + b + c) * 8#64).toNat / 8 = a.toNat + b.toNat + c.toNat := by
  have hab : (a + b).toNat = a.toNat + b.toNat :=
    bv64_add_toNat (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h) (by decide))
  rw [bv64_add_mul8_div8 (hab ▸ h), hab]

public theorem bv64_add_ofNat_mul8_div8 {x : BitVec 64} {k : Nat}
    (h : x.toNat + k < 2 ^ 61) :
    ((x + BitVec.ofNat 64 k) * 8#64).toNat / 8 = x.toNat + k := by
  have hk : (BitVec.ofNat 64 k).toNat = k :=
    bv64_ofNat_toNat_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h) (by decide))
  rw [bv64_add_mul8_div8 (by rw [hk]; exact h), hk]

public theorem bv64_add_ofNat_mul4_div4 {x : BitVec 64} {k : Nat}
    (h : x.toNat + k < 2 ^ 62) :
    ((x + BitVec.ofNat 64 k) * 4#64).toNat / 4 = x.toNat + k := by
  have hk : (BitVec.ofNat 64 k).toNat = k :=
    bv64_ofNat_toNat_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h) (by decide))
  rw [bv64_add_mul4_div4 (by rw [hk]; exact h), hk]

public theorem bv64_add_ofNat_mul2_div2 {x : BitVec 64} {k : Nat}
    (h : x.toNat + k < 2 ^ 63) :
    ((x + BitVec.ofNat 64 k) * 2#64).toNat / 2 = x.toNat + k := by
  have hk : (BitVec.ofNat 64 k).toNat = k :=
    bv64_ofNat_toNat_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h) (by decide))
  rw [bv64_add_mul2_div2 (by rw [hk]; exact h), hk]

public theorem bv64_slot_idx_8 (c k : Nat) (sp : BitVec 64)
    (hk : k ≤ sp.toNat) (hfit : c + sp.toNat < 2 ^ 61) :
    ((BitVec.ofNat 64 c + sp - BitVec.ofNat 64 k) * 8#64).toNat / 8 = c + (sp.toNat - k) := by
  have hc : (BitVec.ofNat 64 c).toNat = c :=
    bv64_ofNat_toNat_of_lt
      (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hfit) (by decide))
  have hkN : (BitVec.ofNat 64 k).toNat = k :=
    bv64_ofNat_toNat_of_lt (Nat.lt_trans
      (Nat.lt_of_le_of_lt (Nat.le_trans hk (Nat.le_add_left _ _)) hfit) (by decide))
  have hadd : (BitVec.ofNat 64 c + sp).toNat = c + sp.toNat := by
    rw [bv64_add_toNat (by rw [hc]; exact Nat.lt_trans hfit (by decide)), hc]
  have hsub : (BitVec.ofNat 64 c + sp - BitVec.ofNat 64 k).toNat = c + (sp.toNat - k) := by
    rw [bv64_sub_toNat (by rw [hadd, hkN]; exact Nat.le_trans hk (Nat.le_add_left _ _)),
      hadd, hkN, Nat.add_sub_assoc hk]
  have hlt : (BitVec.ofNat 64 c + sp - BitVec.ofNat 64 k).toNat < 2 ^ 61 := by
    rw [hsub]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.sub_le _ _) c) hfit
  rw [bv64_mul8_div8 hlt, hsub]

public theorem bv64_slot_idx_4 (c k : Nat) (sp : BitVec 64)
    (hk : k ≤ sp.toNat) (hfit : c + sp.toNat < 2 ^ 62) :
    ((BitVec.ofNat 64 c + sp - BitVec.ofNat 64 k) * 4#64).toNat / 4 = c + (sp.toNat - k) := by
  have hc : (BitVec.ofNat 64 c).toNat = c :=
    bv64_ofNat_toNat_of_lt
      (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hfit) (by decide))
  have hkN : (BitVec.ofNat 64 k).toNat = k :=
    bv64_ofNat_toNat_of_lt (Nat.lt_trans
      (Nat.lt_of_le_of_lt (Nat.le_trans hk (Nat.le_add_left _ _)) hfit) (by decide))
  have hadd : (BitVec.ofNat 64 c + sp).toNat = c + sp.toNat := by
    rw [bv64_add_toNat (by rw [hc]; exact Nat.lt_trans hfit (by decide)), hc]
  have hsub : (BitVec.ofNat 64 c + sp - BitVec.ofNat 64 k).toNat = c + (sp.toNat - k) := by
    rw [bv64_sub_toNat (by rw [hadd, hkN]; exact Nat.le_trans hk (Nat.le_add_left _ _)),
      hadd, hkN, Nat.add_sub_assoc hk]
  have hlt : (BitVec.ofNat 64 c + sp - BitVec.ofNat 64 k).toNat < 2 ^ 62 := by
    rw [hsub]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.sub_le _ _) c) hfit
  rw [bv64_mul4_div4 hlt, hsub]

public theorem bv64_slot_idx_2 (c k : Nat) (sp : BitVec 64)
    (hk : k ≤ sp.toNat) (hfit : c + sp.toNat < 2 ^ 63) :
    ((BitVec.ofNat 64 c + sp - BitVec.ofNat 64 k) * 2#64).toNat / 2 = c + (sp.toNat - k) := by
  have hc : (BitVec.ofNat 64 c).toNat = c :=
    bv64_ofNat_toNat_of_lt
      (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hfit) (by decide))
  have hkN : (BitVec.ofNat 64 k).toNat = k :=
    bv64_ofNat_toNat_of_lt (Nat.lt_trans
      (Nat.lt_of_le_of_lt (Nat.le_trans hk (Nat.le_add_left _ _)) hfit) (by decide))
  have hadd : (BitVec.ofNat 64 c + sp).toNat = c + sp.toNat := by
    rw [bv64_add_toNat (by rw [hc]; exact Nat.lt_trans hfit (by decide)), hc]
  have hsub : (BitVec.ofNat 64 c + sp - BitVec.ofNat 64 k).toNat = c + (sp.toNat - k) := by
    rw [bv64_sub_toNat (by rw [hadd, hkN]; exact Nat.le_trans hk (Nat.le_add_left _ _)),
      hadd, hkN, Nat.add_sub_assoc hk]
  have hlt : (BitVec.ofNat 64 c + sp - BitVec.ofNat 64 k).toNat < 2 ^ 63 := by
    rw [hsub]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.sub_le _ _) c) hfit
  rw [bv64_mul2_div2 hlt, hsub]

/-! ## 2. Raw `C0Step`-Emitted Modulo-Div & Alignment Cancellations -/

@[scoped grind =]
public theorem raw_mul8_div8 {x : Nat} (hx : x < 2 ^ 61) :
    x * (8 % 2 ^ 64) % 2 ^ 64 / 8 = x := by
  rw [show (8 : Nat) % 2 ^ 64 = 8 from rfl,
    Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right hx (by decide : 0 < 8)),
    Nat.mul_div_cancel _ (by decide : 0 < 8)]

@[scoped grind =]
public theorem raw_add_mul8_div8 {x k : Nat} (h : x + k < 2 ^ 61) :
    (x + k) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = x + k := by
  rw [Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]
  exact raw_mul8_div8 h

@[scoped grind =]
public theorem raw_mul4_div4 {x : Nat} (hx : x < 2 ^ 62) :
    x * (4 % 2 ^ 64) % 2 ^ 64 / 4 = x := by
  rw [show (4 : Nat) % 2 ^ 64 = 4 from rfl,
    Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right hx (by decide : 0 < 4)),
    Nat.mul_div_cancel _ (by decide : 0 < 4)]

@[scoped grind =]
public theorem raw_add_mul4_div4 {x k : Nat} (h : x + k < 2 ^ 62) :
    (x + k) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = x + k := by
  rw [Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]
  exact raw_mul4_div4 h

@[scoped grind =]
public theorem raw_mul2_div2 {x : Nat} (hx : x < 2 ^ 63) :
    x * (2 % 2 ^ 64) % 2 ^ 64 / 2 = x := by
  rw [show (2 : Nat) % 2 ^ 64 = 2 from rfl,
    Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right hx (by decide : 0 < 2)),
    Nat.mul_div_cancel _ (by decide : 0 < 2)]

@[scoped grind =]
public theorem raw_add_mul2_div2 {x k : Nat} (h : x + k < 2 ^ 63) :
    (x + k) % 2 ^ 64 * (2 % 2 ^ 64) % 2 ^ 64 / 2 = x + k := by
  rw [Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]
  exact raw_mul2_div2 h

@[scoped grind =]
public theorem mul8_mod64_div8 {x : Nat} (hx : x < 2 ^ 61) :
    (8 * x) % 2 ^ 64 / 8 = x := by
  rw [Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left hx (by decide : 0 < 8)),
    Nat.mul_div_cancel_left _ (by decide : 0 < 8)]

@[scoped grind =]
public theorem mul4_mod64_div4 {x : Nat} (hx : x < 2 ^ 62) :
    (4 * x) % 2 ^ 64 / 4 = x := by
  rw [Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left hx (by decide : 0 < 4)),
    Nat.mul_div_cancel_left _ (by decide : 0 < 4)]

@[scoped grind =]
public theorem mul2_mod64_div2 {x : Nat} (hx : x < 2 ^ 63) :
    (2 * x) % 2 ^ 64 / 2 = x := by
  rw [Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left hx (by decide : 0 < 2)),
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

public theorem bv64_mod4_of_and3 {n : BitVec 64} (h : n &&& 3#64 = 0#64) : n.toNat % 4 = 0 := by
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at h1
  rw [show (3 : Nat) % 2 ^ 64 = 3 from rfl, show (0 : Nat) % 2 ^ 64 = 0 from rfl] at h1
  have hmod : n.toNat &&& 3 = n.toNat % 4 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod n.toNat 2
  exact hmod.symm.trans h1

public theorem bv32_mod4_of_and3 {w : BitVec 32} (h : w &&& 3#32 = 0#32) : w.toNat % 4 = 0 := by
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at h1
  rw [show (3 : Nat) % 2 ^ 32 = 3 from rfl, show (0 : Nat) % 2 ^ 32 = 0 from rfl] at h1
  have hmod : w.toNat &&& 3 = w.toNat % 4 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod w.toNat 2
  exact hmod.symm.trans h1

@[scoped grind hom]
public theorem bv64_shr2_nat_toNat (n : BitVec 64) : (n >>> (2 : Nat)).toNat = n.toNat / 4 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

@[scoped grind hom]
public theorem bv64_shr2_toNat (n : BitVec 64) : (n >>> 2#64).toNat = n.toNat / 4 := by
  rw [BitVec.ushiftRight_eq', show (2#64).toNat = 2 from rfl]
  exact bv64_shr2_nat_toNat n

@[scoped grind hom]
public theorem bv64_shr3_nat_toNat (n : BitVec 64) : (n >>> (3 : Nat)).toNat = n.toNat / 8 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

@[scoped grind hom]
public theorem bv64_shr3_toNat (n : BitVec 64) : (n >>> 3#64).toNat = n.toNat / 8 := by
  rw [BitVec.ushiftRight_eq', show (3#64).toNat = 3 from rfl]
  exact bv64_shr3_nat_toNat n

@[scoped grind hom]
public theorem bv32_shr2_nat_toNat (w : BitVec 32) : (w >>> (2 : Nat)).toNat = w.toNat / 4 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

@[scoped grind hom]
public theorem bv32_shr2_toNat (w : BitVec 32) : (w >>> 2#32).toNat = w.toNat / 4 := by
  rw [BitVec.ushiftRight_eq', show (2#32).toNat = 2 from rfl]
  exact bv32_shr2_nat_toNat w

@[scoped grind hom]
public theorem bv32_sw64_mul48_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x * 48#64).toNat = 48 * x.toNat := by
  rw [BitVec.toNat_mul, LeanQbe.T.FC.bv32_setWidth64_toNat, BitVec.toNat_ofNat]
  have hlt : 48 * x.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left x.isLt (by decide : 0 < 48)) (by decide)
  rw [show (48 : Nat) % 2 ^ 64 = 48 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt hlt]

public theorem bv32_sw64_mul48_eq (x : BitVec 32) :
    BitVec.setWidth 64 x * 48#64 = BitVec.ofNat 64 (48 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hlt : 48 * x.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left x.isLt (by decide : 0 < 48)) (by decide)
  rw [bv32_sw64_mul48_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-! ## 3. Polymorphic `List.getD` ↔ `List.getElem` / `List.set` / `List.take` Normalization -/

@[simp, scoped grind =]
public theorem list_getD_eq_getElem {α : Type _} (xs : List α) {i : Nat} (d : α)
    (hi : i < xs.length) : xs.getD i d = xs[i] := by
  simp [List.getD, hi]

@[simp, scoped grind =]
public theorem list_getD_of_length_le {α : Type _} (xs : List α) {i : Nat} (d : α)
    (hi : xs.length ≤ i) : xs.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

@[scoped grind =]
public theorem list_getD_take_eq {α : Type _} (xs : List α) {n i : Nat} (d : α)
    (hi : i < n) : (xs.take n).getD i d = xs.getD i d := by
  simp [List.getD_eq_getElem?_getD, hi]

@[scoped grind =]
public theorem list_getD_drop_eq {α : Type _} (xs : List α) (k i : Nat) (d : α) :
    (xs.drop k).getD i d = xs.getD (k + i) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

@[scoped grind =]
public theorem list_getD_append_left {α : Type _} (xs ys : List α) {i : Nat} (d : α)
    (hi : i < xs.length) : (xs ++ ys).getD i d = xs.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

@[scoped grind =]
public theorem list_getD_append_right {α : Type _} (xs ys : List α) {i : Nat} (d : α)
    (hi : xs.length ≤ i) : (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

public theorem list_getElem_eq_getD {α : Type _} (xs : List α) {i j : Nat} (d : α)
    (hi : i < xs.length) (hij : i = j) : xs[i] = xs.getD j d := by
  subst hij
  exact (list_getD_eq_getElem xs d hi).symm

@[simp, scoped grind =]
public theorem list_getD_set_self {α : Type _} (xs : List α) (i : Nat) (v d : α)
    (hi : i < xs.length) : (xs.set i v).getD i d = v := by
  rw [list_getD_eq_getElem (xs.set i v) d (by simp [hi]), List.getElem_set_self]

@[scoped grind =]
public theorem list_getD_set_ne {α : Type _} (xs : List α) {i j : Nat} (v d : α)
    (hne : i ≠ j) : (xs.set i v).getD j d = xs.getD j d := by
  by_cases hj : j < xs.length
  · rw [list_getD_eq_getElem (xs.set i v) d (by simp [hj]),
      list_getD_eq_getElem xs d hj, List.getElem_set_ne hne]
  · have hge : xs.length ≤ j := Nat.le_of_not_lt hj
    have h1 : xs[j]? = none := List.getElem?_eq_none hge
    have h2 : (xs.set i v)[j]? = none := List.getElem?_eq_none (by rw [List.length_set]; exact hge)
    simp [List.getD, h1, h2]

public theorem list_take_set_of_le {α : Type _} (xs : List α) {n i : Nat} (v : α)
    (h : n ≤ i) : (xs.set i v).take n = xs.take n := by
  induction xs generalizing n i with
  | nil => simp
  | cons x rest ih =>
    cases n with
    | zero => simp
    | succ n' =>
      cases i with
      | zero => exact absurd h (Nat.not_le.mpr (Nat.zero_lt_succ n'))
      | succ i' =>
        simp only [List.set_cons_succ, List.take_succ_cons]
        rw [ih (Nat.le_of_succ_le_succ h)]

public theorem list_getD_of_take_eq {α : Type _} {xs ys : List α} {n i : Nat} (d : α)
    (htk : xs.take n = ys.take n) (hi : i < n) : xs.getD i d = ys.getD i d := by
  rw [← list_getD_take_eq xs d hi, htk, list_getD_take_eq ys d hi]

public theorem list_take_cons_drop_eq_set {α : Type _} (xs : List α) (k : Nat) (v : α)
    (hk : k < xs.length) : xs.take k ++ [v] ++ xs.drop (k + 1) = xs.set k v := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x rest ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.length_cons] at hk
      simp only [List.take_succ_cons, List.drop_succ_cons, List.set_cons_succ, List.cons_append]
      exact congrArg (x :: ·) (ih k' (Nat.lt_of_succ_lt_succ hk))

public theorem list_set_congr {α : Type _} {xs ys : List α} {i j : Nat} {v w : α}
    (hxy : xs = ys) (hij : i = j) (hvw : v = w) : xs.set i v = ys.set j w := by
  subst hxy hij hvw
  rfl

end LeanQbe.T.FC.Index64

namespace LeanQbe.T.FC

attribute [scoped grind =]
  Index64.raw_mul8_div8
  Index64.raw_add_mul8_div8
  Index64.raw_mul4_div4
  Index64.raw_add_mul4_div4
  Index64.raw_mul2_div2
  Index64.raw_add_mul2_div2
  Index64.mul8_mod64_div8
  Index64.mul4_mod64_div4
  Index64.mul2_mod64_div2
  Index64.list_getD_eq_getElem
  Index64.list_getD_of_length_le
  Index64.list_getD_set_self
  Index64.list_getD_set_ne
  Index64.list_getD_take_eq
  Index64.list_getD_drop_eq
  Index64.list_getD_append_left
  Index64.list_getD_append_right

attribute [scoped grind hom]
  Index64.bv64_shr2_nat_toNat
  Index64.bv64_shr2_toNat
  Index64.bv64_shr3_nat_toNat
  Index64.bv64_shr3_toNat
  Index64.bv32_shr2_nat_toNat
  Index64.bv32_shr2_toNat
  Index64.bv32_sw64_mul48_toNat

end LeanQbe.T.FC
