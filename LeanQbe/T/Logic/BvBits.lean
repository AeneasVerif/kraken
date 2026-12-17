/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.BitVec
public import LeanQbe.T.Logic.BvBitTactics

/-!
# Bitmask, Packed-Field, & Byte-Lane `BitVec` Bridges (`LeanQbe.T.Logic.BvBits`)

Pure-kernel (`<= std3`, zero `bv_decide`, zero `native_decide`, zero `public meta import`, zero
compiled tactic IR in `BvBits.olean`) bitmask orthogonality, single-bit (`1#w <<< k`), packed-field,
and byte-lane (`j / 8`, `j % 8`) lemmas + tactic syntax (`c0_bv_bits`, `clearexcept`, implemented in
`LeanQbe.T.Logic.BvBitsTactics` via private `meta import`).
-/

set_option autoImplicit false

namespace LeanQbe.T.BvBits

public section

/-! ## 1. `BitVec.ofNat`, Width-Cast, and `UInt*` Arithmetic Bridges -/

theorem bv_ofNat_add_one {w : Nat} (k : Nat) :
    BitVec.ofNat w k + (1 : BitVec w) = BitVec.ofNat w (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [show ((1 : BitVec w).toNat) = 1 % 2 ^ w from rfl, ← Nat.add_mod]

theorem bv_toNat_ofNat_lt {w k : Nat} (hk : k < 2 ^ w) :
    (BitVec.ofNat w k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

theorem bv_toNat_setWidth_of_le {n w : Nat} (x : BitVec n) (hle : n ≤ w) :
    (x.setWidth w).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hle))

theorem bv_setWidth_setWidth_self {n w : Nat} (x : BitVec n) (hle : n ≤ w) :
    (x.setWidth w).setWidth n = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, bv_toNat_setWidth_of_le x hle, Nat.mod_eq_of_lt x.isLt]

theorem bv_setWidth_roundtrip_of_lt {n w : Nat} {x : BitVec w} (hle : n ≤ w)
    (hx : x.toNat < 2 ^ n) : (x.setWidth n).setWidth w = x := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_toNat_setWidth_of_le _ hle, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]

theorem bv32_setWidth64_setWidth32 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x :=
  bv_setWidth_setWidth_self x (by decide)

theorem bv32_setWidth64_truncate32 (x : BitVec 32) : (x.setWidth 64).truncate 32 = x :=
  bv_setWidth_setWidth_self x (by decide)

theorem bv64_truncate32_setWidth64_of_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    (x.truncate 32).setWidth 64 = x :=
  bv_setWidth_roundtrip_of_lt (by decide) hx

theorem bv32_setWidth64_add_of_lt {x y : BitVec 32} (h : x.toNat + y.toNat < 2 ^ 32) :
    (x + y).setWidth 64 = x.setWidth 64 + y.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt (Nat.lt_trans h (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans y.isLt (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]

theorem bv32_setWidth64_sub_of_le {x y : BitVec 32} (h : y.toNat ≤ x.toNat) :
    (x - y).setWidth 64 = x.setWidth 64 - y.setWidth 64 := by
  have hx64 : (x.setWidth 64).toNat = x.toNat :=
    bv_toNat_setWidth_of_le x (by decide)
  have hy64 : (y.setWidth 64).toNat = y.toNat :=
    bv_toNat_setWidth_of_le y (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [bv_toNat_setWidth_of_le _ (by decide), BitVec.toNat_sub_of_le (BitVec.le_def.mpr h),
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hx64, hy64]; exact h)), hx64, hy64]

theorem bv64_add_truncate32 (x y : BitVec 64) :
    (x + y).truncate 32 = x.truncate 32 + y.truncate 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.add_mod]

theorem bv32_xor_one_lt {x : BitVec 32} {n : Nat} (hx : x.toNat < 2 * n) :
    (x ^^^ 1#32).toNat < 2 * n := by
  have h1 : (x ^^^ 1#32).toNat / 2 = x.toNat / 2 := by
    have ha : ((x ^^^ 1#32) >>> 1).toNat = (x ^^^ 1#32).toNat / 2 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have hb : (x >>> 1).toNat = x.toNat / 2 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    rw [← ha, ← hb]
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_one]
  have hdiv : (x ^^^ 1#32).toNat / 2 < n := by
    rw [h1]; exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (Nat.mul_comm 2 n ▸ hx)
  have hdm := Nat.div_add_mod (x ^^^ 1#32).toNat 2
  have hmod := Nat.mod_lt (x ^^^ 1#32).toNat (by decide : 0 < 2)
  have hle : 2 * ((x ^^^ 1#32).toNat / 2) + 2 ≤ 2 * n := by
    have := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hdiv)
    rwa [Nat.mul_succ] at this
  have hlt : (x ^^^ 1#32).toNat < 2 * ((x ^^^ 1#32).toNat / 2) + 2 := by
    conv => lhs; rw [← hdm]
    exact Nat.add_lt_add_left hmod _
  exact Nat.lt_of_lt_of_le hlt hle

theorem bv32_shl1_or_one_ushiftRight1 {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    (((x <<< 1) ||| 1#32) >>> 1).toNat = x.toNat := by
  suffices h : (((x <<< 1) ||| 1#32) >>> 1) = x from congrArg BitVec.toNat h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_one]
  by_cases hi31 : i < 31
  · have h1 : 1 + i < 32 := Nat.add_comm 1 i ▸ Nat.succ_lt_succ hi31
    simp [h1]
  · have hi_eq : i = 31 := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt hi31)
    subst hi_eq
    have hxf : x.getLsbD 31 = false := by
      rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow hx
    simpa [BitVec.getLsbD_eq_getElem] using hxf.symm

theorem u8_eq_iff (a b : UInt8) : a = b ↔ a.toNat = b.toNat :=
  ⟨congrArg UInt8.toNat, fun h => UInt8.toBitVec_inj.mp
    (BitVec.eq_of_toNat_eq (by simpa [UInt8.toNat_toBitVec] using h))⟩

theorem u16_eq_iff (a b : UInt16) : a = b ↔ a.toNat = b.toNat :=
  ⟨congrArg UInt16.toNat, fun h => UInt16.toBitVec_inj.mp
    (BitVec.eq_of_toNat_eq (by simpa [UInt16.toNat_toBitVec] using h))⟩

theorem u32_eq_iff (a b : UInt32) : a = b ↔ a.toNat = b.toNat :=
  ⟨congrArg UInt32.toNat, fun h => UInt32.toBitVec_inj.mp
    (BitVec.eq_of_toNat_eq (by simpa [UInt32.toNat_toBitVec] using h))⟩

theorem u64_eq_iff (a b : UInt64) : a = b ↔ a.toNat = b.toNat :=
  ⟨congrArg UInt64.toNat, fun h => UInt64.toBitVec_inj.mp
    (BitVec.eq_of_toNat_eq (by simpa [UInt64.toNat_toBitVec] using h))⟩

theorem u8_ofNat_lit_toNat (n : Nat) : (OfNat.ofNat n : UInt8).toNat = n % 2 ^ 8 :=
  UInt8.toNat_ofNat'

theorem u16_ofNat_lit_toNat (n : Nat) : (OfNat.ofNat n : UInt16).toNat = n % 2 ^ 16 :=
  UInt16.toNat_ofNat'

theorem u32_ofNat_lit_toNat (n : Nat) : (OfNat.ofNat n : UInt32).toNat = n % 2 ^ 32 :=
  UInt32.toNat_ofNat'

theorem u64_ofNat_lit_toNat (n : Nat) : (OfNat.ofNat n : UInt64).toNat = n % 2 ^ 64 :=
  UInt64.toNat_ofNat'

/-! ## 2. General Bitmask Orthogonality & Non-Sentinel Identities -/

private theorem bit_false_of_and_zero_left {w : Nat} {a b : BitVec w} (h : (a &&& b) = 0#w)
    (i : Nat) (hb : b.getLsbD i = true) : a.getLsbD i = false := by
  have hi := congrArg (fun v : BitVec w => v.getLsbD i) h
  simpa [BitVec.getLsbD_and, BitVec.getLsbD_zero, hb] using hi

theorem bv_and_not_and_of_disjoint {w : Nat} {x m1 m2 : BitVec w} (h : (m1 &&& m2) = 0#w) :
    ((x &&& ~~~m1) &&& m2) = (x &&& m2) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases hm2 : m2.getLsbD i
  · simp
  · simp [bit_false_of_and_zero_left h i hm2]

theorem bv_and_not_and_right_of_disjoint {w : Nat} {x m1 m2 : BitVec w}
    (h : (m2 &&& m1) = 0#w) : ((x &&& ~~~m1) &&& m2) = (x &&& m2) :=
  bv_and_not_and_of_disjoint (by rwa [BitVec.and_comm])

theorem bv_or_and_of_disjoint {w : Nat} {x v m2 : BitVec w} (h : (v &&& m2) = 0#w) :
    ((x ||| v) &&& m2) = (x &&& m2) := by
  rw [BitVec.and_or_distrib_right, h, BitVec.or_zero]

theorem bv_or_and_left_of_disjoint {w : Nat} {x v m2 : BitVec w} (h : (m2 &&& v) = 0#w) :
    ((x ||| v) &&& m2) = (x &&& m2) :=
  bv_or_and_of_disjoint (by rwa [BitVec.and_comm])

theorem bv_or_and_mask_of_disjoint {w : Nat} {x v m1 m2 : BitVec w}
    (h : (m1 &&& m2) = 0#w) (hv : (v &&& m1) = v) :
    ((x ||| v) &&& m2) = (x &&& m2) :=
  bv_or_and_of_disjoint (by rw [← hv, BitVec.and_assoc, h, BitVec.and_zero])

theorem bv_and_or_and_of_disjoint {w : Nat} {x v m1 m2 : BitVec w} (h : (m1 &&& m2) = 0#w) :
    (((x &&& ~~~m1) ||| v) &&& m2) = ((x &&& m2) ||| (v &&& m2)) := by
  rw [BitVec.and_or_distrib_right, bv_and_not_and_of_disjoint h]

theorem bv_clear_or_and_self {w : Nat} {x v m : BitVec w} (hv : (v &&& m) = v) :
    (((x &&& ~~~m) ||| v) &&& m) = v := by
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc, BitVec.not_and_self]
  simp [hv]

theorem bv_clear_or_and_other {w : Nat} {x v m1 m2 : BitVec w}
    (h : (m1 &&& m2) = 0#w) (hv : (v &&& m2) = 0#w) :
    (((x &&& ~~~m1) ||| v) &&& m2) = (x &&& m2) := by
  rw [bv_and_or_and_of_disjoint h, hv, BitVec.or_zero]

theorem bv_clear_or_and_other_sub {w : Nat} {x v m1 m2 : BitVec w}
    (h : (m1 &&& m2) = 0#w) (hv : (v &&& m1) = v) :
    (((x &&& ~~~m1) ||| v) &&& m2) = (x &&& m2) :=
  bv_clear_or_and_other h (by rw [← hv, BitVec.and_assoc, h, BitVec.and_zero])

theorem bv_clear_or_and_not_self {w : Nat} {x v m : BitVec w} (hv : (v &&& m) = v) :
    (((x &&& ~~~m) ||| v) &&& ~~~m) = (x &&& ~~~m) := by
  have hv0 : (v &&& ~~~m) = 0#w := by
    rw [← hv, BitVec.and_assoc, BitVec.and_not_self]
    simp
  rw [BitVec.and_or_distrib_right, hv0, BitVec.or_zero, BitVec.and_assoc, BitVec.and_self]

theorem bv_and_or_self {w : Nat} (x m : BitVec w) : ((x &&& m) ||| m) = m := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases m.getLsbD i <;> rfl

theorem bv_or_self_and {w : Nat} (x m : BitVec w) : (m ||| (x &&& m)) = m := by
  rw [BitVec.or_comm, bv_and_or_self]

theorem bv_clear_idem {w : Nat} (x m : BitVec w) : (x &&& ~~~m) &&& ~~~m = x &&& ~~~m := by
  rw [BitVec.and_assoc, BitVec.and_self]

theorem bv_and_idem {w : Nat} (x m : BitVec w) : (x &&& m) &&& m = x &&& m := by
  rw [BitVec.and_assoc, BitVec.and_self]

theorem bv_or_idem {w : Nat} (x m : BitVec w) : (x ||| m) ||| m = x ||| m := by
  rw [BitVec.or_assoc, BitVec.or_self]

theorem bv_and_eq_zero_of_submask {w : Nat} {v m1 m2 : BitVec w}
    (hv : (v &&& m1) = v) (hd : (m1 &&& m2) = 0#w) : (v &&& m2) = 0#w := by
  rw [← hv, BitVec.and_assoc, hd, BitVec.and_zero]

theorem bv_and_submask_eq_zero {w : Nat} {x m sub : BitVec w}
    (hsub : (m &&& sub) = sub) (hx : (x &&& m) = 0#w) : (x &&& sub) = 0#w := by
  rw [← hsub, ← BitVec.and_assoc, hx, BitVec.zero_and]

theorem bv_and_or_eq_zero_iff {w : Nat} (x m1 m2 : BitVec w) :
    (x &&& (m1 ||| m2)) = 0#w ↔ (x &&& m1) = 0#w ∧ (x &&& m2) = 0#w := by
  constructor
  · intro h
    refine ⟨BitVec.eq_of_getLsbD_eq fun i _ => ?_, BitVec.eq_of_getLsbD_eq fun i _ => ?_⟩ <;>
    · have h0 := congrArg (fun v : BitVec w => v.getLsbD i) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at h0 ⊢
      cases hx : x.getLsbD i <;> simp_all
  · rintro ⟨h1, h2⟩
    rw [BitVec.and_comm, BitVec.and_or_distrib_right, BitVec.and_comm m1 x, h1,
      BitVec.and_comm m2 x, h2, BitVec.or_zero]

theorem bv_or_and_self_ne_zero {w : Nat} {x m : BitVec w} (hm : m ≠ 0#w) :
    ((x ||| m) &&& m) ≠ 0#w := by
  intro he
  rw [BitVec.and_or_distrib_right, BitVec.and_self] at he
  apply hm
  apply BitVec.eq_of_getLsbD_eq; intro i _
  have h0 := congrArg (fun v : BitVec w => v.getLsbD i) he
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h0
  simp [h0.2]

theorem bv_ne_allOnes_of_getLsbD_false {w : Nat} {x : BitVec w} {k : Nat}
    (hk : k < w) (hf : x.getLsbD k = false) : x ≠ BitVec.allOnes w := by
  intro he
  have hbit := congrArg (fun v : BitVec w => v.getLsbD k) he
  simp only [BitVec.getLsbD_allOnes, hk, decide_true, hf] at hbit
  exact Bool.false_ne_true hbit

theorem bv_ne_allOnes_of_disjoint {w : Nat} {x m : BitVec w}
    (hm : m ≠ 0#w) (hz : (x &&& m) = 0#w) : x ≠ BitVec.allOnes w := by
  intro he; rw [he, BitVec.allOnes_and] at hz; exact hm hz

theorem bv_or_ne_zero_of_right {w : Nat} {x m : BitVec w} (hm : m ≠ 0#w) : (x ||| m) ≠ 0#w := by
  intro he
  have h := congrArg (· &&& m) he
  rw [BitVec.zero_and] at h
  exact bv_or_and_self_ne_zero hm h

theorem bv_or_ne_zero_of_left {w : Nat} {x m : BitVec w} (hm : m ≠ 0#w) : (m ||| x) ≠ 0#w := by
  rw [BitVec.or_comm]; exact bv_or_ne_zero_of_right hm

theorem bv_ne_of_and_ne {w : Nat} {x y m : BitVec w} (hne : (x &&& m) ≠ (y &&& m)) : x ≠ y :=
  fun h => hne (h ▸ rfl)

/-! ## 3. Single-Bit (`1#w <<< k`) & Packed-Field Extract/Update Rules -/

@[bv_bit_simp, scoped grind =]
theorem bv_getLsbD_one_shl {w k i : Nat} :
    (1#w <<< k).getLsbD i = (decide (i < w) && decide (i = k)) := by
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
  by_cases hiw : i < w
  · have hw0 : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le i) hiw
    by_cases hik : i = k
    · subst hik; simp [hiw, hw0]
    · by_cases hlt : i < k
      · simp [hiw, hw0, hik, hlt]
      · simp [hiw, hw0, hik, hlt,
          Nat.ne_of_gt (Nat.sub_pos_of_lt
            (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hik)))]
  · simp [hiw]

theorem bv_getLsbD_bitmask {w k : Nat} (hk : k < w) (i : Nat) :
    (1#w <<< k).getLsbD i = decide (i = k) := by
  rw [bv_getLsbD_one_shl]
  by_cases hik : i = k
  · subst hik; simp [hk]
  · simp [hik]

theorem bv_bitmask_disjoint_of_ne {w k j : Nat} (hk : k < w) (hj : j < w) (hne : k ≠ j) :
    ((1#w <<< k) &&& (1#w <<< j)) = 0#w := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, bv_getLsbD_bitmask hk, bv_getLsbD_bitmask hj, BitVec.getLsbD_zero]
  by_cases hik : i = k
  · subst hik; simp [hne]
  · simp [hik]

theorem bv_and_bit_eq_zero_iff {w : Nat} (x : BitVec w) {k : Nat} (hk : k < w) :
    (x &&& (1#w <<< k)) = 0#w ↔ x.getLsbD k = false := by
  constructor
  · intro h
    have hk0 := congrArg (fun v : BitVec w => v.getLsbD k) h
    simpa [BitVec.getLsbD_and, bv_getLsbD_bitmask hk] using hk0
  · intro hf
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, bv_getLsbD_bitmask hk, BitVec.getLsbD_zero]
    by_cases hik : i = k
    · subst hik; simp [hf]
    · simp [hik]

theorem bv_and_bit_ne_zero_iff {w : Nat} (x : BitVec w) {k : Nat} (hk : k < w) :
    (x &&& (1#w <<< k)) ≠ 0#w ↔ x.getLsbD k = true := by
  rw [ne_eq, bv_and_bit_eq_zero_iff x hk, Bool.not_eq_false]

theorem bv_set_bit_getLsbD {w : Nat} (x : BitVec w) {k : Nat} (hk : k < w) (i : Nat) :
    (x ||| (1#w <<< k)).getLsbD i = if i = k then true else x.getLsbD i := by
  rw [BitVec.getLsbD_or, bv_getLsbD_bitmask hk]
  by_cases hik : i = k <;> simp [hik]

theorem bv_clear_bit_getLsbD {w : Nat} (x : BitVec w) {k : Nat} (hk : k < w)
    {i : Nat} (hi : i < w) :
    (x &&& ~~~(1#w <<< k)).getLsbD i = if i = k then false else x.getLsbD i := by
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, bv_getLsbD_bitmask hk]
  by_cases hik : i = k <;> simp [hik, hi]

theorem bv_toggle_bit_getLsbD {w : Nat} (x : BitVec w) {k : Nat} (hk : k < w) (i : Nat) :
    (x ^^^ (1#w <<< k)).getLsbD i = if i = k then !x.getLsbD i else x.getLsbD i := by
  rw [BitVec.getLsbD_xor, bv_getLsbD_bitmask hk]
  by_cases hik : i = k <;> simp [hik]

theorem bv_set_bit_test_self {w : Nat} (x : BitVec w) {k : Nat} (hk : k < w) :
    ((x ||| (1#w <<< k)) &&& (1#w <<< k)) ≠ 0#w := by
  rw [bv_and_bit_ne_zero_iff _ hk, bv_set_bit_getLsbD x hk k]; simp

theorem bv_clear_bit_test_self {w : Nat} (x : BitVec w) {k : Nat} (hk : k < w) :
    ((x &&& ~~~(1#w <<< k)) &&& (1#w <<< k)) = 0#w := by
  rw [bv_and_bit_eq_zero_iff _ hk, bv_clear_bit_getLsbD x hk hk]; simp

theorem bv_set_bit_test_ne {w : Nat} (x : BitVec w) {k j : Nat}
    (hk : k < w) (hj : j < w) (hne : k ≠ j) :
    ((x ||| (1#w <<< k)) &&& (1#w <<< j)) = (x &&& (1#w <<< j)) :=
  bv_or_and_of_disjoint (bv_bitmask_disjoint_of_ne hk hj hne)

theorem bv_clear_bit_test_ne {w : Nat} (x : BitVec w) {k j : Nat}
    (hk : k < w) (hj : j < w) (hne : k ≠ j) :
    ((x &&& ~~~(1#w <<< k)) &&& (1#w <<< j)) = (x &&& (1#w <<< j)) :=
  bv_and_not_and_of_disjoint (bv_bitmask_disjoint_of_ne hk hj hne)

theorem bv_toggle_bit_test_ne {w : Nat} (x : BitVec w) {k j : Nat}
    (hk : k < w) (hj : j < w) (hne : k ≠ j) :
    ((x ^^^ (1#w <<< k)) &&& (1#w <<< j)) = (x &&& (1#w <<< j)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, bv_getLsbD_bitmask hk, bv_getLsbD_bitmask hj]
  by_cases hij : i = j
  · subst hij; simp [hne.symm]
  · simp [hij]

theorem bv_mask_low_bits_toNat {w k : Nat} (x : BitVec w) (_hk : k ≤ w) :
    (x &&& BitVec.ofNat w (2 ^ k - 1)).toNat = x.toNat % 2 ^ k :=
  LeanQbe.T.bv_toNat_and_two_pow_sub_one x

theorem bv_mask_low_bits_eq_self {w k : Nat} {x : BitVec w}
    (hk : k ≤ w) (hx : x.toNat < 2 ^ k) :
    (x &&& BitVec.ofNat w (2 ^ k - 1)) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_mask_low_bits_toNat x hk, Nat.mod_eq_of_lt hx]

theorem bv_getLsbD_lowMask {w k : Nat} (hk : k ≤ w) (i : Nat) :
    (BitVec.ofNat w (2 ^ k - 1)).getLsbD i = decide (i < k) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases hik : i < k
  · simp [hik, Nat.lt_of_lt_of_le hik hk]
  · simp [hik]

@[bv_bit_simp]
theorem bv_getLsbD_fieldMask_uncond {w off len i : Nat} :
    (BitVec.ofNat w (2 ^ len - 1) <<< off).getLsbD i =
      (decide (i < w) && decide (off ≤ i) && decide (i < off + len)) := by
  rw [BitVec.getLsbD_shiftLeft, LeanQbe.T.bv_getLsbD_ofNat_two_pow_sub_one]
  by_cases hiw : i < w
  · by_cases hoff : off ≤ i
    · by_cases hhi : i < off + len
      · simp [hiw, hoff, hhi, Nat.not_lt.mpr hoff,
          Nat.lt_of_le_of_lt (Nat.sub_le i off) hiw,
          Nat.sub_lt_left_of_lt_add hoff hhi]
      · have hnot : ¬ (i - off < len) := fun h =>
          hhi (by have := Nat.add_lt_add_left h off; rwa [Nat.add_sub_of_le hoff] at this)
        simp [hiw, hoff, hhi, hnot]
    · simp [hiw, hoff, Nat.lt_of_not_ge hoff]
  · simp [hiw]

theorem bv_getLsbD_fieldMask {w off len : Nat} (hlen : off + len ≤ w) (i : Nat) :
    (BitVec.ofNat w (2 ^ len - 1) <<< off).getLsbD i = decide (off ≤ i ∧ i < off + len) := by
  rw [bv_getLsbD_fieldMask_uncond]
  by_cases h : off ≤ i ∧ i < off + len
  · simp [h.1, h.2, Nat.lt_of_lt_of_le h.2 hlen]
  · by_cases h1 : off ≤ i
    · have h2 : ¬ (i < off + len) := fun h2 => h ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h1]

theorem bv_fieldMask_disjoint {w off₁ len₁ off₂ len₂ : Nat}
    (h1 : off₁ + len₁ ≤ w) (h2 : off₂ + len₂ ≤ w)
    (hdisj : off₁ + len₁ ≤ off₂ ∨ off₂ + len₂ ≤ off₁) :
    ((BitVec.ofNat w (2 ^ len₁ - 1) <<< off₁) &&&
      (BitVec.ofNat w (2 ^ len₂ - 1) <<< off₂)) = 0#w := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  rw [BitVec.getLsbD_and, bv_getLsbD_fieldMask h1, bv_getLsbD_fieldMask h2, BitVec.getLsbD_zero]
  by_cases h1i : off₁ ≤ i ∧ i < off₁ + len₁
  · have hnot : ¬ (off₂ ≤ i ∧ i < off₂ + len₂) := fun h2i =>
      hdisj.elim
        (fun hd => Nat.not_lt.mpr (Nat.le_trans hd h2i.1) h1i.2)
        (fun hd => Nat.not_lt.mpr (Nat.le_trans hd h1i.1) h2i.2)
    simp [h1i, hnot]
  · simp [h1i]

theorem bv_field_val_in_mask {w off len : Nat} {v : BitVec w}
    (hlen : off + len ≤ w) (hv : v.toNat < 2 ^ len) :
    ((v <<< off) &&& (BitVec.ofNat w (2 ^ len - 1) <<< off)) = (v <<< off) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  rw [BitVec.getLsbD_and, bv_getLsbD_fieldMask hlen, BitVec.getLsbD_shiftLeft]
  by_cases hiw : i < w
  · by_cases hioff : i < off
    · simp [hiw, hioff]
    · have hge : off ≤ i := Nat.le_of_not_lt hioff
      by_cases hlen' : i - off < len
      · have hhi : i < off + len := by
          have := Nat.add_lt_add_left hlen' off; rwa [Nat.add_sub_of_le hge] at this
        simp [hiw, hioff, hge, hhi]
      · have hv0 : v.getLsbD (i - off) = false := by
          rw [BitVec.getLsbD]
          exact Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hlen')))
        simp [hv0]
  · simp [hiw]

theorem bv_packed_extract_self {w off len : Nat} {v : BitVec w}
    (hlen : off + len ≤ w) (hv : v.toNat < 2 ^ len) :
    ((v <<< off) >>> off) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases hlt : i < len
  · simp [Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt off) hlen,
      Nat.not_lt.mpr (Nat.le_add_right off i), Nat.add_sub_cancel_left]
  · have hv0 : v.getLsbD i = false := by
      rw [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hlt)))
    rw [hv0]
    by_cases hw : off + i < w
    · simp [hw, Nat.not_lt.mpr (Nat.le_add_right off i), Nat.add_sub_cancel_left, hv0]
    · simp [hw]

theorem bv_packed_extract_clear_or {w off len : Nat} (x v : BitVec w)
    (hlen : off + len ≤ w) (hv : v.toNat < 2 ^ len) :
    let mask := BitVec.ofNat w (2 ^ len - 1) <<< off
    (((x &&& ~~~mask) ||| (v <<< off)) &&& mask) >>> off = v := by
  intro mask
  rw [bv_clear_or_and_self (bv_field_val_in_mask hlen hv)]
  exact bv_packed_extract_self hlen hv

theorem bv_packed_extract_other {w off₁ len₁ off₂ len₂ : Nat} (x v : BitVec w)
    (h1 : off₁ + len₁ ≤ w) (h2 : off₂ + len₂ ≤ w)
    (hdisj : off₁ + len₁ ≤ off₂ ∨ off₂ + len₂ ≤ off₁) (hv : v.toNat < 2 ^ len₁) :
    let m1 := BitVec.ofNat w (2 ^ len₁ - 1) <<< off₁
    let m2 := BitVec.ofNat w (2 ^ len₂ - 1) <<< off₂
    ((((x &&& ~~~m1) ||| (v <<< off₁)) &&& m2) >>> off₂) = ((x &&& m2) >>> off₂) := by
  intro m1 m2
  rw [bv_clear_or_and_other_sub (bv_fieldMask_disjoint h1 h2 hdisj) (bv_field_val_in_mask h1 hv)]

theorem bv_packed_update_getLsbD_in {w off len : Nat} (x v : BitVec w)
    (hlen : off + len ≤ w) (hv : v.toNat < 2 ^ len) {i : Nat}
    (hlo : off ≤ i) (hhi : i < off + len) :
    let mask := BitVec.ofNat w (2 ^ len - 1) <<< off
    ((x &&& ~~~mask) ||| (v <<< off)).getLsbD i = v.getLsbD (i - off) := by
  intro mask
  have hm := congrArg (fun z : BitVec w => z.getLsbD i)
    (bv_clear_or_and_self (x := x) (bv_field_val_in_mask hlen hv))
  have hmask : mask.getLsbD i = true := by
    dsimp only [mask]; rw [bv_getLsbD_fieldMask hlen]; exact decide_eq_true ⟨hlo, hhi⟩
  rw [BitVec.getLsbD_and, hmask, Bool.and_true] at hm
  rw [hm, BitVec.getLsbD_shiftLeft]
  simp [Nat.lt_of_lt_of_le hhi hlen, Nat.not_lt.mpr hlo]

theorem bv_packed_update_getLsbD_out {w off len : Nat} (x v : BitVec w)
    (hlen : off + len ≤ w) (hv : v.toNat < 2 ^ len) {i : Nat} (hi : i < w)
    (hout : i < off ∨ off + len ≤ i) :
    let mask := BitVec.ofNat w (2 ^ len - 1) <<< off
    ((x &&& ~~~mask) ||| (v <<< off)).getLsbD i = x.getLsbD i := by
  intro mask
  have hm0 : mask.getLsbD i = false := by
    dsimp only [mask]; rw [bv_getLsbD_fieldMask hlen]
    exact decide_eq_false (fun h => hout.elim (Nat.not_lt.mpr h.1) (Nat.not_lt.mpr · h.2))
  have hv0 : (v <<< off).getLsbD i = false := by
    rw [BitVec.getLsbD_shiftLeft]
    rcases hout with hlt | hge
    · simp [hi, hlt]
    · have hvf : v.getLsbD (i - off) = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide)
            (Nat.le_sub_of_add_le' hge)))
      simp [hvf]
  rw [BitVec.getLsbD_or, hv0, Bool.or_false, BitVec.getLsbD_and, BitVec.getLsbD_not, hm0,
    Bool.not_false, decide_eq_true hi]
  simp only [Bool.and_true]

theorem bv_packed_extract_lt {w off len : Nat} (x : BitVec w) (hlen : off + len ≤ w) :
    (((x &&& (BitVec.ofNat w (2 ^ len - 1) <<< off)) >>> off)).toNat < 2 ^ len := by
  have hlenw : len ≤ w := Nat.le_trans (Nat.le_add_left len off) hlen
  have heq :
      (((x &&& (BitVec.ofNat w (2 ^ len - 1) <<< off)) >>> off) &&&
        BitVec.ofNat w (2 ^ len - 1)) =
      ((x &&& (BitVec.ofNat w (2 ^ len - 1) <<< off)) >>> off) := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    rw [BitVec.getLsbD_and, bv_getLsbD_lowMask hlenw]
    by_cases hil : i < len
    · simp [hil]
    · have hf : ((x &&& (BitVec.ofNat w (2 ^ len - 1) <<< off)) >>> off).getLsbD i = false := by
        rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, bv_getLsbD_fieldMask hlen,
          decide_eq_false (fun h => hil (Nat.lt_of_add_lt_add_left h.2)), Bool.and_false]
      simp [hil, hf]
  have hto := congrArg BitVec.toNat heq
  rw [bv_mask_low_bits_toNat _ hlenw] at hto
  rw [← hto]
  exact Nat.mod_lt _ (Nat.two_pow_pos len)

theorem bv32_pword_pack_flag {pw v : BitVec 32} (hv : v.toNat < 2 ^ 31) :
    (((pw &&& 0x80000000#32) ||| v) &&& 0x80000000#32) = (pw &&& 0x80000000#32) := by
  have hv' : (v &&& 0x7FFFFFFF#32) = v := bv_mask_low_bits_eq_self (by decide) hv
  rw [bv_or_and_mask_of_disjoint (m1 := 0x7FFFFFFF#32) (by decide) hv',
    BitVec.and_assoc, BitVec.and_self]

/-! ## 4. Byte-Lane (`j / 8`, `j % 8`) & `UInt*` `@[bv_bit_simp]` Bridges -/

@[bv_bit_simp, scoped grind =]
theorem bv_getLsbD_extract_byte {w k r : Nat} (x : BitVec w) :
    ((x >>> (8 * k)).setWidth 8).getLsbD r = (decide (r < 8) && x.getLsbD (8 * k + r)) := by
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]

@[bv_bit_simp, scoped grind =]
theorem bv_getLsbD_place_byte {w k j : Nat} (b : BitVec 8) :
    (b.setWidth w <<< (8 * k)).getLsbD j =
      (decide (j < w) && decide (8 * k ≤ j) && decide (j < 8 * k + 8) &&
        b.getLsbD (j - 8 * k)) := by
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases hjw : j < w
  · by_cases hlo : 8 * k ≤ j
    · by_cases hhi : j < 8 * k + 8
      · simp [hjw, hlo, hhi, Nat.not_lt.mpr hlo, Nat.lt_of_le_of_lt (Nat.sub_le j _) hjw]
      · have hb0 : b.getLsbD (j - 8 * k) = false := by
          rw [BitVec.getLsbD]
          exact Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide)
              (Nat.le_sub_of_add_le' (Nat.le_of_not_lt hhi))))
        simp [hjw, hlo, hhi, Nat.not_lt.mpr hlo, hb0]
    · simp [hjw, hlo, Nat.lt_of_not_ge hlo]
  · simp [hjw]

theorem nat_byte_lanes_16 {P : Nat → Prop}
    (h0 : ∀ r, r < 8 → P r) (h1 : ∀ r, r < 8 → P (8 + r)) :
    ∀ j, j < 16 → P j := by
  intro j hj
  by_cases h8 : j < 8
  · exact h0 j h8
  · have hge : 8 ≤ j := Nat.le_of_not_lt h8
    simpa [Nat.add_sub_of_le hge] using h1 (j - 8) (Nat.sub_lt_left_of_lt_add hge hj)

theorem nat_byte_lanes_24 {P : Nat → Prop}
    (h0 : ∀ r, r < 8 → P r) (h1 : ∀ r, r < 8 → P (8 + r))
    (h2 : ∀ r, r < 8 → P (16 + r)) :
    ∀ j, j < 24 → P j := by
  intro j hj
  by_cases h16 : j < 16
  · exact nat_byte_lanes_16 h0 h1 j h16
  · have hge : 16 ≤ j := Nat.le_of_not_lt h16
    simpa [Nat.add_sub_of_le hge] using h2 (j - 16) (Nat.sub_lt_left_of_lt_add hge hj)

theorem nat_byte_lanes_32 {P : Nat → Prop}
    (h0 : ∀ r, r < 8 → P r) (h1 : ∀ r, r < 8 → P (8 + r))
    (h2 : ∀ r, r < 8 → P (16 + r)) (h3 : ∀ r, r < 8 → P (24 + r)) :
    ∀ j, j < 32 → P j := by
  intro j hj
  by_cases h24 : j < 24
  · exact nat_byte_lanes_24 h0 h1 h2 j h24
  · have hge : 24 ≤ j := Nat.le_of_not_lt h24
    simpa [Nat.add_sub_of_le hge] using h3 (j - 24) (Nat.sub_lt_left_of_lt_add hge hj)

theorem nat_byte_lanes_64 {P : Nat → Prop}
    (h0 : ∀ r, r < 8 → P r) (h1 : ∀ r, r < 8 → P (8 + r))
    (h2 : ∀ r, r < 8 → P (16 + r)) (h3 : ∀ r, r < 8 → P (24 + r))
    (h4 : ∀ r, r < 8 → P (32 + r)) (h5 : ∀ r, r < 8 → P (40 + r))
    (h6 : ∀ r, r < 8 → P (48 + r)) (h7 : ∀ r, r < 8 → P (56 + r)) :
    ∀ j, j < 64 → P j := by
  intro j hj
  by_cases h32 : j < 32
  · exact nat_byte_lanes_32 h0 h1 h2 h3 j h32
  · have hge : 32 ≤ j := Nat.le_of_not_lt h32
    have hhigh := nat_byte_lanes_32 (P := fun k => P (32 + k))
      h4
      (fun r hr => by simpa [← Nat.add_assoc] using h5 r hr)
      (fun r hr => by simpa [← Nat.add_assoc] using h6 r hr)
      (fun r hr => by simpa [← Nat.add_assoc] using h7 r hr)
      (j - 32) (Nat.sub_lt_left_of_lt_add hge hj)
    simpa [Nat.add_sub_of_le hge] using hhigh

attribute [bv_bit_simp]
  BitVec.shiftLeft_eq' BitVec.ushiftRight_eq' BitVec.sshiftRight_eq' BitVec.getLsbD_one
  UInt8.toBitVec_and UInt8.toBitVec_or UInt8.toBitVec_xor UInt8.toBitVec_not
  UInt8.toBitVec_shiftLeft UInt8.toBitVec_shiftRight UInt8.toBitVec_zero UInt8.toBitVec_one
  UInt8.toBitVec_ofNat UInt8.toBitVec_toUInt16 UInt8.toBitVec_toUInt32 UInt8.toBitVec_toUInt64
  UInt8.toBitVec_ofBitVec
  UInt16.toBitVec_and UInt16.toBitVec_or UInt16.toBitVec_xor UInt16.toBitVec_not
  UInt16.toBitVec_shiftLeft UInt16.toBitVec_shiftRight UInt16.toBitVec_zero UInt16.toBitVec_one
  UInt16.toBitVec_ofNat UInt16.toBitVec_toUInt8 UInt16.toBitVec_toUInt32 UInt16.toBitVec_toUInt64
  UInt16.toBitVec_ofBitVec
  UInt32.toBitVec_and UInt32.toBitVec_or UInt32.toBitVec_xor UInt32.toBitVec_not
  UInt32.toBitVec_shiftLeft UInt32.toBitVec_shiftRight UInt32.toBitVec_zero UInt32.toBitVec_one
  UInt32.toBitVec_ofNat UInt32.toBitVec_toUInt8 UInt32.toBitVec_toUInt16 UInt32.toBitVec_toUInt64
  UInt32.toBitVec_ofBitVec
  UInt64.toBitVec_and UInt64.toBitVec_or UInt64.toBitVec_xor UInt64.toBitVec_not
  UInt64.toBitVec_shiftLeft UInt64.toBitVec_shiftRight UInt64.toBitVec_zero UInt64.toBitVec_one
  UInt64.toBitVec_ofNat UInt64.toBitVec_toUInt8 UInt64.toBitVec_toUInt16 UInt64.toBitVec_toUInt32
  UInt64.toBitVec_ofBitVec

/-! ## 5. Kernel Helper Lemmas for `c0_bv_bits` Closed-Mask Simproc & Bound Projection -/

theorem bv_getLsbD_lit_zero {w : Nat} {x : BitVec w} (h : x = 0#w) (j : Nat) :
    x.getLsbD j = false := by rw [h, BitVec.getLsbD_zero]

theorem bv_getLsbD_lit_allOnes {w : Nat} {x : BitVec w} (h : x = BitVec.allOnes w) (j : Nat) :
    x.getLsbD j = decide (j < w) := by rw [h, BitVec.getLsbD_allOnes]

theorem bv_getLsbD_lit_bit {w k : Nat} {x : BitVec w}
    (h : x = BitVec.ofNat w (2 ^ k)) (hk : Nat.ble (k + 1) w = true) (j : Nat) :
    x.getLsbD j = decide (j = k) := by
  have hlt : k < w := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hk)
  rw [h, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
  by_cases hjk : j = k
  · subst hjk; simp [hlt]
  · simp [hjk, Ne.symm hjk]

theorem bv_getLsbD_lit_low {w len : Nat} {x : BitVec w}
    (h : x = BitVec.ofNat w (2 ^ len - 1)) (hlen : Nat.ble len w = true) (j : Nat) :
    x.getLsbD j = decide (j < len) := by
  have hle : len ≤ w := Nat.le_of_ble_eq_true hlen
  rw [h, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < len
  · simp [hj, Nat.lt_of_lt_of_le hj hle]
  · simp [hj]

theorem bv_getLsbD_lit_range {w lo len : Nat} {x : BitVec w}
    (h : x = BitVec.ofNat w ((2 ^ len - 1) <<< lo)) (hlen : Nat.ble (lo + len) w = true)
    (j : Nat) : x.getLsbD j = decide (lo ≤ j ∧ j < lo + len) := by
  have hle : lo + len ≤ w := Nat.le_of_ble_eq_true hlen
  rw [h, BitVec.getLsbD_ofNat, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases hlo : lo ≤ j
  · by_cases hhi : j < lo + len
    · simp [hlo, hhi, Nat.lt_of_lt_of_le hhi hle,
        Nat.sub_lt_left_of_lt_add hlo hhi]
    · have hnot : ¬ (j - lo < len) := fun h =>
        hhi (by have := Nat.add_lt_add_left h lo; rwa [Nat.add_sub_of_le hlo] at this)
      simp [hlo, hhi, hnot]
  · simp [hlo]

theorem bv_getLsbD_lit_or {w a b : Nat} {x : BitVec w}
    (h : x = BitVec.ofNat w (a ||| b)) (j : Nat) :
    x.getLsbD j = ((BitVec.ofNat w a).getLsbD j || (BitVec.ofNat w b).getLsbD j) := by
  rw [h, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, Nat.testBit_or]
  by_cases hj : j < w <;> simp [hj]

theorem bv_getLsbD_false_of_toNat_lt_two_pow {w k : Nat} {x : BitVec w}
    (hx : x.toNat < 2 ^ k) (j : Nat) (hj : k ≤ j) : x.getLsbD j = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) hj))

theorem bv_getLsbD_false_of_toNat_lt_ble {w B k : Nat} {x : BitVec w}
    (hx : x.toNat < B) (hble : Nat.ble B (2 ^ k) = true) (j : Nat) (hj : k ≤ j) :
    x.getLsbD j = false :=
  bv_getLsbD_false_of_toNat_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.le_of_ble_eq_true hble)) j hj

theorem bv_getLsbD_false_of_toNat_le_ble {w B k : Nat} {x : BitVec w}
    (hx : x.toNat ≤ B) (hble : Nat.ble (B + 1) (2 ^ k) = true) (j : Nat) (hj : k ≤ j) :
    x.getLsbD j = false :=
  bv_getLsbD_false_of_toNat_lt_two_pow
    (Nat.lt_of_le_of_lt hx (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hble))) j hj

theorem lane_decide_add_lt_true {c r m : Nat} (hr : r < 8) (h : Nat.ble (c + 8) m = true) :
    decide (c + r < m) = true :=
  decide_eq_true (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr c) (Nat.le_of_ble_eq_true h))

theorem lane_decide_add_lt_false {c r m : Nat} (h : Nat.ble m c = true) :
    decide (c + r < m) = false :=
  decide_eq_false (Nat.not_lt.mpr (Nat.le_trans (Nat.le_of_ble_eq_true h) (Nat.le_add_right c r)))

theorem lane_decide_lt_true {r m : Nat} (hr : r < 8) (h : Nat.ble 8 m = true) :
    decide (r < m) = true :=
  decide_eq_true (Nat.lt_of_lt_of_le hr (Nat.le_of_ble_eq_true h))

theorem lane_decide_le_add_true {l c r : Nat} (h : Nat.ble l c = true) :
    decide (l ≤ c + r) = true :=
  decide_eq_true (Nat.le_trans (Nat.le_of_ble_eq_true h) (Nat.le_add_right c r))

theorem lane_decide_le_add_false {l c r : Nat} (hr : r < 8) (h : Nat.ble (c + 8) l = true) :
    decide (l ≤ c + r) = false :=
  decide_eq_false (Nat.not_le.mpr
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr c) (Nat.le_of_ble_eq_true h)))

theorem lane_decide_le_false {l r : Nat} (hr : r < 8) (h : Nat.ble 8 l = true) :
    decide (l ≤ r) = false :=
  decide_eq_false (Nat.not_le.mpr (Nat.lt_of_lt_of_le hr (Nat.le_of_ble_eq_true h)))

theorem lane_add_sub {c r d k : Nat} (h : d + k = c) : (c + r) - d = k + r := by
  rw [← h, Nat.add_assoc, Nat.add_sub_cancel_left]

theorem lane_add_sub_zero {c r d : Nat} (hr : r < 8) (h : Nat.ble (c + 8) d = true) :
    (c + r) - d = 0 :=
  Nat.sub_eq_zero_of_le
    (Nat.le_trans (Nat.le_of_lt (Nat.add_lt_add_left hr c)) (Nat.le_of_ble_eq_true h))

theorem lane_sub_zero {r d : Nat} (hr : r < 8) (h : Nat.ble 8 d = true) : r - d = 0 :=
  Nat.sub_eq_zero_of_le (Nat.le_trans (Nat.le_of_lt hr) (Nat.le_of_ble_eq_true h))

theorem lane_add_assoc_lit {a b r k : Nat} (h : a + b = k) : a + (b + r) = k + r := by
  rw [← Nat.add_assoc, h]

theorem lane_add_div8 {c r q : Nat} (hr : r < 8) (hq : 8 * q = c) : (c + r) / 8 = q := by
  rw [← hq, Nat.mul_add_div (by decide : 0 < 8), Nat.div_eq_of_lt hr, Nat.add_zero]

theorem lane_add_mod8 {c r q : Nat} (hr : r < 8) (hq : 8 * q = c) : (c + r) % 8 = r := by
  rw [← hq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-! ## 6. Tactic Syntax Declarations (`c0_bv_bits`, `clearexcept`) -/

/-- Pure-kernel (`<= std3`) bitvector / `UInt*` bitfield, byte-lane, and arithmetic solver.
Combines spatial/AST context pruning, `bv_omega`/`omega` fast path, `BitVec.eq_of_getLsbD_eq`,
closed-mask bit-run decomposition, `@[bv_bit_simp]` normalization, `grind`, byte-lane splitting
(`j / 8` via `nat_byte_lanes_{16,24,32,64}`), and bit-witness disequality closure. -/
syntax (name := c0BvBitsTac) "c0_bv_bits"
  (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- Prune distracting `Prop` hypotheses and unreferenced `let` declarations from the local context,
preserving only specified hypotheses (or goal-relevant hypotheses in auto-filter mode) along with
the transitive dependency closure of the goal target and kept terms. -/
syntax (name := clearExceptAutoTac) "clearexcept" : tactic
syntax (name := clearExceptListTac) "clearexcept" " [" term,* "]" : tactic

end

end LeanQbe.T.BvBits
