/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Little-Endian `ByteArray` Polyfill (`LeanQbe.T.FastInterp.ByteArrayLE`)

Pure-Lean reference implementations and proof-carrying `@[expose, extern c inline "..."]`
primitives for `ByteArray.ugetUInt32LE`, `ByteArray.usetUInt32LE`, `ByteArray.ugetUInt64LE`, and
`ByteArray.usetUInt64LE` (matching upstream `leanprover/lean4#16763`).
Delete this file once upstream `leanprover/lean4#16763` lands in the pinned Lean toolchain.
-/

set_option autoImplicit false

namespace ByteArray

/-- Unchecked little-endian `UInt32` load from `a` at byte offset `i` with erased bounds proof. -/
@[expose, extern c inline "({ uint32_t _v;
  __builtin_memcpy(&_v, lean_sarray_cptr(#1) + #2, 4);
  if (__BYTE_ORDER__ == __ORDER_BIG_ENDIAN__) _v = __builtin_bswap32(_v);
  _v; })"]
public def ugetUInt32LE (a : @& ByteArray) (i : USize)
    (h : i.toNat + 4 ≤ a.size := by omega) : UInt32 :=
  let b0 := (a[i.toNat]'(Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) h)).toUInt32
  let b1 :=
    (a[i.toNat + 1]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) h)).toUInt32 <<< 8
  let b2 :=
    (a[i.toNat + 2]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) h)).toUInt32 <<< 16
  let b3 :=
    (a[i.toNat + 3]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) h)).toUInt32 <<< 24
  b0 ||| b1 ||| b2 ||| b3

/-- Unchecked little-endian `UInt64` load from `a` at byte offset `i` with erased bounds proof. -/
@[expose, extern c inline "({ uint64_t _v;
  __builtin_memcpy(&_v, lean_sarray_cptr(#1) + #2, 8);
  if (__BYTE_ORDER__ == __ORDER_BIG_ENDIAN__) _v = __builtin_bswap64(_v);
  _v; })"]
public def ugetUInt64LE (a : @& ByteArray) (i : USize)
    (h : i.toNat + 8 ≤ a.size := by omega) : UInt64 :=
  let b0 := (a[i.toNat]'(Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) h)).toUInt64
  let b1 :=
    (a[i.toNat + 1]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) h)).toUInt64 <<< 8
  let b2 :=
    (a[i.toNat + 2]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) h)).toUInt64 <<< 16
  let b3 :=
    (a[i.toNat + 3]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) h)).toUInt64 <<< 24
  let b4 :=
    (a[i.toNat + 4]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) h)).toUInt64 <<< 32
  let b5 :=
    (a[i.toNat + 5]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) h)).toUInt64 <<< 40
  let b6 :=
    (a[i.toNat + 6]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) h)).toUInt64 <<< 48
  let b7 :=
    (a[i.toNat + 7]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) h)).toUInt64 <<< 56
  b0 ||| b1 ||| b2 ||| b3 ||| b4 ||| b5 ||| b6 ||| b7

private theorem data_set_eq (a : ByteArray) (idx : Nat) (b : UInt8) (h : idx < a.size) :
    (a.set idx b h).data = a.data.set idx b h := by
  cases a; rfl

private theorem size_set_eq (a : ByteArray) (idx : Nat) (b : UInt8) (h : idx < a.size) :
    (a.set idx b h).size = a.size := by
  rw [← ByteArray.size_data, data_set_eq, Array.size_set, ByteArray.size_data]

private theorem getElem_set_self (a : ByteArray) (idx : Nat) (b : UInt8) (h : idx < a.size)
    (hj : idx < (a.set idx b h).size) :
    (a.set idx b h)[idx]'hj = b := by
  simp only [ByteArray.getElem_eq_getElem_data, data_set_eq, Array.getElem_set]
  simp

private theorem getElem_set_ne (a : ByteArray) (idx : Nat) (b : UInt8) (h : idx < a.size)
    (j : Nat) (hne : j ≠ idx) (hj : j < (a.set idx b h).size) :
    (a.set idx b h)[j]'hj = a[j]'(by rw [← size_set_eq a idx b h]; exact hj) := by
  simp only [ByteArray.getElem_eq_getElem_data, data_set_eq, Array.getElem_set]
  simp [Ne.symm hne]

/-- Unchecked little-endian `UInt32` store into `a` at byte offset `i` with erased bounds proof. -/
@[expose, extern c inline "({ lean_object *_r = (#1);
  if (LEAN_UNLIKELY(!lean_is_exclusive(_r))) {
    _r = lean_sarray_ensure_exclusive(_r);
    if (!lean_is_exclusive(_r)) __builtin_unreachable();
  }
  uint32_t _v = (#3);
  if (__BYTE_ORDER__ == __ORDER_BIG_ENDIAN__) _v = __builtin_bswap32(_v);
  __builtin_memcpy(lean_sarray_cptr(_r) + #2, &_v, 4);
  _r; })"]
public def usetUInt32LE (a : ByteArray) (i : USize) (v : UInt32)
    (h : i.toNat + 4 ≤ a.size := by omega) : ByteArray :=
  let a0 := a.set i.toNat v.toUInt8
    (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4)) h)
  let a1 := a0.set (i.toNat + 1) (v >>> 8).toUInt8
    (by rw [size_set_eq]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 4) _) h)
  let a2 := a1.set (i.toNat + 2) (v >>> 16).toUInt8
    (by simp only [size_set_eq, a1, a0]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 4) _) h)
  a2.set (i.toNat + 3) (v >>> 24).toUInt8
    (by simp only [size_set_eq, a2, a1, a0]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) _) h)

/-- Unchecked little-endian `UInt64` store into `a` at byte offset `i` with erased bounds proof. -/
@[expose, extern c inline "({ lean_object *_r = (#1);
  if (LEAN_UNLIKELY(!lean_is_exclusive(_r))) {
    _r = lean_sarray_ensure_exclusive(_r);
    if (!lean_is_exclusive(_r)) __builtin_unreachable();
  }
  uint64_t _v = (#3);
  if (__BYTE_ORDER__ == __ORDER_BIG_ENDIAN__) _v = __builtin_bswap64(_v);
  __builtin_memcpy(lean_sarray_cptr(_r) + #2, &_v, 8);
  _r; })"]
public def usetUInt64LE (a : ByteArray) (i : USize) (v : UInt64)
    (h : i.toNat + 8 ≤ a.size := by omega) : ByteArray :=
  let a0 := a.set i.toNat v.toUInt8
    (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 8)) h)
  let a1 := a0.set (i.toNat + 1) (v >>> 8).toUInt8
    (by rw [size_set_eq]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 8) _) h)
  let a2 := a1.set (i.toNat + 2) (v >>> 16).toUInt8
    (by simp only [size_set_eq, a1, a0]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 8) _) h)
  let a3 := a2.set (i.toNat + 3) (v >>> 24).toUInt8
    (by simp only [size_set_eq, a2, a1, a0]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 8) _) h)
  let a4 := a3.set (i.toNat + 4) (v >>> 32).toUInt8
    (by simp only [size_set_eq, a3, a2, a1, a0]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 4 < 8) _) h)
  let a5 := a4.set (i.toNat + 5) (v >>> 40).toUInt8
    (by simp only [size_set_eq, a4, a3, a2, a1, a0]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 5 < 8) _) h)
  let a6 := a5.set (i.toNat + 6) (v >>> 48).toUInt8
    (by simp only [size_set_eq, a5, a4, a3, a2, a1, a0]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 6 < 8) _) h)
  a6.set (i.toNat + 7) (v >>> 56).toUInt8
    (by simp only [size_set_eq, a6, a5, a4, a3, a2, a1, a0]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 7 < 8) _) h)

@[simp, grind hom]
public theorem size_usetUInt32LE (a : ByteArray) (i : USize) (v : UInt32)
    (h : i.toNat + 4 ≤ a.size) : (a.usetUInt32LE i v h).size = a.size := by
  unfold usetUInt32LE
  simp only [size_set_eq]

@[simp, grind hom]
public theorem size_usetUInt64LE (a : ByteArray) (i : USize) (v : UInt64)
    (h : i.toNat + 8 ≤ a.size) : (a.usetUInt64LE i v h).size = a.size := by
  unfold usetUInt64LE
  simp only [size_set_eq]

public theorem ugetUInt32LE_eq_bytes (a : ByteArray) (i : USize)
    (h : i.toNat + 4 ≤ a.size) :
    a.ugetUInt32LE i h =
      a[i.toNat].toUInt32 |||
        (a[i.toNat + 1].toUInt32 <<< 8) |||
        (a[i.toNat + 2].toUInt32 <<< 16) |||
        (a[i.toNat + 3].toUInt32 <<< 24) := rfl

public theorem ugetUInt64LE_eq_bytes (a : ByteArray) (i : USize)
    (h : i.toNat + 8 ≤ a.size) :
    a.ugetUInt64LE i h =
      a[i.toNat].toUInt64 |||
        (a[i.toNat + 1].toUInt64 <<< 8) |||
        (a[i.toNat + 2].toUInt64 <<< 16) |||
        (a[i.toNat + 3].toUInt64 <<< 24) |||
        (a[i.toNat + 4].toUInt64 <<< 32) |||
        (a[i.toNat + 5].toUInt64 <<< 40) |||
        (a[i.toNat + 6].toUInt64 <<< 48) |||
        (a[i.toNat + 7].toUInt64 <<< 56) := rfl

private theorem add_k_in_range {n k m : Nat} (hk : k < m) : n ≤ n + k ∧ n + k < n + m :=
  ⟨Nat.le_add_right n k, Nat.add_lt_add_left hk n⟩

private theorem not_in_range4 {n j : Nat}
    (h0 : j ≠ n) (h1 : j ≠ n + 1) (h2 : j ≠ n + 2) (h3 : j ≠ n + 3) :
    ¬(n ≤ j ∧ j < n + 4) := by
  rintro ⟨hle, hlt⟩
  have hd : j - n < 4 := Nat.sub_lt_left_of_lt_add hle (Nat.add_comm n 4 ▸ hlt)
  have hj : j = n + (j - n) := (Nat.add_sub_of_le hle).symm
  match h : j - n with
  | 0 => exact h0 (by rw [hj, h, Nat.add_zero])
  | 1 => exact h1 (by rw [hj, h])
  | 2 => exact h2 (by rw [hj, h])
  | 3 => exact h3 (by rw [hj, h])
  | _ + 4 => rw [h] at hd; exact Nat.not_lt.mpr (Nat.le_add_left 4 _) hd

private theorem not_in_range8 {n j : Nat}
    (h0 : j ≠ n) (h1 : j ≠ n + 1) (h2 : j ≠ n + 2) (h3 : j ≠ n + 3)
    (h4 : j ≠ n + 4) (h5 : j ≠ n + 5) (h6 : j ≠ n + 6) (h7 : j ≠ n + 7) :
    ¬(n ≤ j ∧ j < n + 8) := by
  rintro ⟨hle, hlt⟩
  have hd : j - n < 8 := Nat.sub_lt_left_of_lt_add hle (Nat.add_comm n 8 ▸ hlt)
  have hj : j = n + (j - n) := (Nat.add_sub_of_le hle).symm
  match h : j - n with
  | 0 => exact h0 (by rw [hj, h, Nat.add_zero])
  | 1 => exact h1 (by rw [hj, h])
  | 2 => exact h2 (by rw [hj, h])
  | 3 => exact h3 (by rw [hj, h])
  | 4 => exact h4 (by rw [hj, h])
  | 5 => exact h5 (by rw [hj, h])
  | 6 => exact h6 (by rw [hj, h])
  | 7 => exact h7 (by rw [hj, h])
  | _ + 8 => rw [h] at hd; exact Nat.not_lt.mpr (Nat.le_add_left 8 _) hd

public theorem getElem_usetUInt32LE (a : ByteArray) (i : USize) (v : UInt32)
    (h : i.toNat + 4 ≤ a.size) (j : Nat) (hj : j < (a.usetUInt32LE i v h).size) :
    (a.usetUInt32LE i v h)[j]'hj =
      if i.toNat ≤ j ∧ j < i.toNat + 4 then
        (v >>> UInt32.ofNat ((j - i.toNat) * 8)).toUInt8
      else
        a[j]'(by rw [← size_usetUInt32LE a i v h]; exact hj) := by
  unfold usetUInt32LE at hj ⊢
  dsimp only at hj ⊢
  by_cases h3 : j = i.toNat + 3
  · subst h3; rw [ite_eq_left (add_k_in_range (by decide : 3 < 4)), Nat.add_sub_cancel_left]
    exact getElem_set_self _ _ _ _ _
  · rw [getElem_set_ne _ _ _ _ _ h3]
    by_cases h2 : j = i.toNat + 2
    · subst h2; rw [ite_eq_left (add_k_in_range (by decide : 2 < 4)), Nat.add_sub_cancel_left]
      exact getElem_set_self _ _ _ _ _
    · rw [getElem_set_ne _ _ _ _ _ h2]
      by_cases h1 : j = i.toNat + 1
      · subst h1; rw [ite_eq_left (add_k_in_range (by decide : 1 < 4)), Nat.add_sub_cancel_left]
        exact getElem_set_self _ _ _ _ _
      · rw [getElem_set_ne _ _ _ _ _ h1]
        by_cases h0 : j = i.toNat
        · subst h0
          rw [ite_eq_left ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (by decide : 0 < 4)⟩,
            Nat.sub_self]
          exact getElem_set_self _ _ _ _ _
        · rw [getElem_set_ne _ _ _ _ _ h0, ite_eq_right (not_in_range4 h0 h1 h2 h3)]

public theorem getElem_usetUInt64LE (a : ByteArray) (i : USize) (v : UInt64)
    (h : i.toNat + 8 ≤ a.size) (j : Nat) (hj : j < (a.usetUInt64LE i v h).size) :
    (a.usetUInt64LE i v h)[j]'hj =
      if i.toNat ≤ j ∧ j < i.toNat + 8 then
        (v >>> UInt64.ofNat ((j - i.toNat) * 8)).toUInt8
      else
        a[j]'(by rw [← size_usetUInt64LE a i v h]; exact hj) := by
  unfold usetUInt64LE at hj ⊢
  dsimp only at hj ⊢
  by_cases h7 : j = i.toNat + 7
  · subst h7; rw [ite_eq_left (add_k_in_range (by decide : 7 < 8)), Nat.add_sub_cancel_left]
    exact getElem_set_self _ _ _ _ _
  · rw [getElem_set_ne _ _ _ _ _ h7]
    by_cases h6 : j = i.toNat + 6
    · subst h6; rw [ite_eq_left (add_k_in_range (by decide : 6 < 8)), Nat.add_sub_cancel_left]
      exact getElem_set_self _ _ _ _ _
    · rw [getElem_set_ne _ _ _ _ _ h6]
      by_cases h5 : j = i.toNat + 5
      · subst h5; rw [ite_eq_left (add_k_in_range (by decide : 5 < 8)), Nat.add_sub_cancel_left]
        exact getElem_set_self _ _ _ _ _
      · rw [getElem_set_ne _ _ _ _ _ h5]
        by_cases h4 : j = i.toNat + 4
        · subst h4; rw [ite_eq_left (add_k_in_range (by decide : 4 < 8)), Nat.add_sub_cancel_left]
          exact getElem_set_self _ _ _ _ _
        · rw [getElem_set_ne _ _ _ _ _ h4]
          by_cases h3 : j = i.toNat + 3
          · subst h3
            rw [ite_eq_left (add_k_in_range (by decide : 3 < 8)), Nat.add_sub_cancel_left]
            exact getElem_set_self _ _ _ _ _
          · rw [getElem_set_ne _ _ _ _ _ h3]
            by_cases h2 : j = i.toNat + 2
            · subst h2
              rw [ite_eq_left (add_k_in_range (by decide : 2 < 8)), Nat.add_sub_cancel_left]
              exact getElem_set_self _ _ _ _ _
            · rw [getElem_set_ne _ _ _ _ _ h2]
              by_cases h1 : j = i.toNat + 1
              · subst h1
                rw [ite_eq_left (add_k_in_range (by decide : 1 < 8)), Nat.add_sub_cancel_left]
                exact getElem_set_self _ _ _ _ _
              · rw [getElem_set_ne _ _ _ _ _ h1]
                by_cases h0 : j = i.toNat
                · subst h0
                  rw [ite_eq_left ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (by decide : 0 < 8)⟩,
                    Nat.sub_self]
                  exact getElem_set_self _ _ _ _ _
                · rw [getElem_set_ne _ _ _ _ _ h0,
                    ite_eq_right (not_in_range8 h0 h1 h2 h3 h4 h5 h6 h7)]

private theorem testBit_u32_byteLane (v : UInt32) (k idx : Nat) (hk : k < 4) :
    ((v >>> UInt32.ofNat (k * 8)).toUInt8.toUInt32 <<< UInt32.ofNat (k * 8)).toNat.testBit idx =
      (decide (k * 8 ≤ idx ∧ idx < k * 8 + 8) && v.toNat.testBit idx) := by
  have hk8_lt32 : k * 8 < 32 := Nat.mul_lt_mul_of_pos_right hk (by decide)
  have hk32 : (UInt32.ofNat (k * 8)).toNat % 32 = k * 8 := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hk8_lt32 (by decide)),
      Nat.mod_eq_of_lt hk8_lt32]
  rw [UInt32.toNat_shiftLeft, hk32, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, hk32]
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hlt : k * 8 ≤ idx
  · by_cases hhi : idx < k * 8 + 8
    · have hk8_le24 : k * 8 + 8 ≤ 32 := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 8 (Nat.succ_le_of_lt hk)
      have h32 : idx < 32 := Nat.lt_of_lt_of_le hhi hk8_le24
      have h8 : idx - k * 8 < 8 := Nat.sub_lt_left_of_lt_add hlt (Nat.add_comm _ 8 ▸ hhi)
      have hadd : k * 8 + (idx - k * 8) = idx := Nat.add_sub_of_le hlt
      simp [h32, h8, hlt, hhi, hadd]
    · have hge : decide (idx - k * 8 < 8) = false :=
        decide_eq_false (Nat.not_lt.mpr (Nat.le_sub_of_add_le' (Nat.le_of_not_lt hhi)))
      have hout : decide (k * 8 ≤ idx ∧ idx < k * 8 + 8) = false :=
        decide_eq_false (fun h => hhi h.2)
      simp [hge, hout]
  · have hge : decide (k * 8 ≤ idx) = false := decide_eq_false hlt
    have hout : decide (k * 8 ≤ idx ∧ idx < k * 8 + 8) = false :=
      decide_eq_false (fun h => hlt h.1)
    simp [hge, hout]

private theorem testBit_u64_byteLane (v : UInt64) (k idx : Nat) (hk : k < 8) :
    ((v >>> UInt64.ofNat (k * 8)).toUInt8.toUInt64 <<< UInt64.ofNat (k * 8)).toNat.testBit idx =
      (decide (k * 8 ≤ idx ∧ idx < k * 8 + 8) && v.toNat.testBit idx) := by
  have hk8_lt64 : k * 8 < 64 := Nat.mul_lt_mul_of_pos_right hk (by decide)
  have hk64 : (UInt64.ofNat (k * 8)).toNat % 64 = k * 8 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hk8_lt64 (by decide)),
      Nat.mod_eq_of_lt hk8_lt64]
  rw [UInt64.toNat_shiftLeft, hk64, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hk64]
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hlt : k * 8 ≤ idx
  · by_cases hhi : idx < k * 8 + 8
    · have hk8_le64 : k * 8 + 8 ≤ 64 := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 8 (Nat.succ_le_of_lt hk)
      have h64 : idx < 64 := Nat.lt_of_lt_of_le hhi hk8_le64
      have h8 : idx - k * 8 < 8 := Nat.sub_lt_left_of_lt_add hlt (Nat.add_comm _ 8 ▸ hhi)
      have hadd : k * 8 + (idx - k * 8) = idx := Nat.add_sub_of_le hlt
      simp [h64, h8, hlt, hhi, hadd]
    · have hge : decide (idx - k * 8 < 8) = false :=
        decide_eq_false (Nat.not_lt.mpr (Nat.le_sub_of_add_le' (Nat.le_of_not_lt hhi)))
      have hout : decide (k * 8 ≤ idx ∧ idx < k * 8 + 8) = false :=
        decide_eq_false (fun h => hhi h.2)
      simp [hge, hout]
  · have hge : decide (k * 8 ≤ idx) = false := decide_eq_false hlt
    have hout : decide (k * 8 ≤ idx ∧ idx < k * 8 + 8) = false :=
      decide_eq_false (fun h => hlt h.1)
    simp [hge, hout]

private theorem lane_dec_true {lo hi idx : Nat} (h1 : lo ≤ idx) (h2 : idx < hi) :
    decide (lo ≤ idx ∧ idx < hi) = true := decide_eq_true ⟨h1, h2⟩

private theorem lane_dec_false_lt {lo hi idx : Nat} (h : idx < lo) :
    decide (lo ≤ idx ∧ idx < hi) = false := decide_eq_false fun p => Nat.not_le_of_gt h p.1

private theorem lane_dec_false_ge {lo hi idx : Nat} (h : hi ≤ idx) :
    decide (lo ≤ idx ∧ idx < hi) = false := decide_eq_false fun p => Nat.not_lt.mpr h p.2

private theorem lane_or_4 (idx : Nat) (b : Bool) (h : idx < 32) :
    ((decide (0 ≤ idx ∧ idx < 8) && b) || (decide (8 ≤ idx ∧ idx < 16) && b) ||
      (decide (16 ≤ idx ∧ idx < 24) && b) || (decide (24 ≤ idx ∧ idx < 32) && b)) = b := by
  by_cases h0 : idx < 8
  · rw [lane_dec_true (Nat.zero_le _) h0, lane_dec_false_lt h0,
      lane_dec_false_lt (Nat.lt_trans h0 (by decide)),
      lane_dec_false_lt (Nat.lt_trans h0 (by decide))]; simp
  · have h0' := Nat.le_of_not_lt h0
    by_cases h1 : idx < 16
    · rw [lane_dec_false_ge h0', lane_dec_true h0' h1, lane_dec_false_lt h1,
        lane_dec_false_lt (Nat.lt_trans h1 (by decide))]; simp
    · have h1' := Nat.le_of_not_lt h1
      by_cases h2 : idx < 24
      · rw [lane_dec_false_ge (Nat.le_trans (by decide) h1'), lane_dec_false_ge h1',
          lane_dec_true h1' h2, lane_dec_false_lt h2]; simp
      · have h2' := Nat.le_of_not_lt h2
        rw [lane_dec_false_ge (Nat.le_trans (by decide) h2'),
          lane_dec_false_ge (Nat.le_trans (by decide) h2'),
          lane_dec_false_ge h2', lane_dec_true h2' h]; simp

private theorem lane_or_4_hi (idx : Nat) (b : Bool) (h : 32 ≤ idx) :
    ((decide (0 ≤ idx ∧ idx < 8) && b) || (decide (8 ≤ idx ∧ idx < 16) && b) ||
      (decide (16 ≤ idx ∧ idx < 24) && b) || (decide (24 ≤ idx ∧ idx < 32) && b)) = false := by
  rw [lane_dec_false_ge (Nat.le_trans (by decide) h),
    lane_dec_false_ge (Nat.le_trans (by decide) h),
    lane_dec_false_ge (Nat.le_trans (by decide) h), lane_dec_false_ge h]; rfl

private theorem lane_or_4_up (idx : Nat) (b : Bool) (h : 32 ≤ idx) (hlt : idx < 64) :
    ((decide (32 ≤ idx ∧ idx < 40) && b) || (decide (40 ≤ idx ∧ idx < 48) && b) ||
      (decide (48 ≤ idx ∧ idx < 56) && b) || (decide (56 ≤ idx ∧ idx < 64) && b)) = b := by
  by_cases h4 : idx < 40
  · rw [lane_dec_true h h4, lane_dec_false_lt h4,
      lane_dec_false_lt (Nat.lt_trans h4 (by decide)),
      lane_dec_false_lt (Nat.lt_trans h4 (by decide))]; simp
  · have h4' := Nat.le_of_not_lt h4
    by_cases h5 : idx < 48
    · rw [lane_dec_false_ge h4', lane_dec_true h4' h5, lane_dec_false_lt h5,
        lane_dec_false_lt (Nat.lt_trans h5 (by decide))]; simp
    · have h5' := Nat.le_of_not_lt h5
      by_cases h6 : idx < 56
      · rw [lane_dec_false_ge (Nat.le_trans (by decide) h5'), lane_dec_false_ge h5',
          lane_dec_true h5' h6, lane_dec_false_lt h6]; simp
      · have h6' := Nat.le_of_not_lt h6
        rw [lane_dec_false_ge (Nat.le_trans (by decide) h6'),
          lane_dec_false_ge (Nat.le_trans (by decide) h6'),
          lane_dec_false_ge h6', lane_dec_true h6' hlt]; simp

private theorem lane_or_4_up_lt (idx : Nat) (b : Bool) (h : idx < 32) :
    ((decide (32 ≤ idx ∧ idx < 40) && b) || (decide (40 ≤ idx ∧ idx < 48) && b) ||
      (decide (48 ≤ idx ∧ idx < 56) && b) || (decide (56 ≤ idx ∧ idx < 64) && b)) = false := by
  rw [lane_dec_false_lt h, lane_dec_false_lt (Nat.lt_trans h (by decide)),
    lane_dec_false_lt (Nat.lt_trans h (by decide)),
    lane_dec_false_lt (Nat.lt_trans h (by decide))]; rfl

private theorem lane_or_4_up_hi (idx : Nat) (b : Bool) (h : 64 ≤ idx) :
    ((decide (32 ≤ idx ∧ idx < 40) && b) || (decide (40 ≤ idx ∧ idx < 48) && b) ||
      (decide (48 ≤ idx ∧ idx < 56) && b) || (decide (56 ≤ idx ∧ idx < 64) && b)) = false := by
  rw [lane_dec_false_ge (Nat.le_trans (by decide) h),
    lane_dec_false_ge (Nat.le_trans (by decide) h),
    lane_dec_false_ge (Nat.le_trans (by decide) h), lane_dec_false_ge h]; rfl

@[simp, grind =]
public theorem ugetUInt32LE_usetUInt32LE_self (a : ByteArray) (i : USize) (v : UInt32)
    (h : i.toNat + 4 ≤ a.size) :
    (a.usetUInt32LE i v h).ugetUInt32LE i (by rw [size_usetUInt32LE]; exact h) = v := by
  rw [ugetUInt32LE_eq_bytes]
  have heq : ∀ (k : Nat) (hk : k < 4),
      (a.usetUInt32LE i v h)[i.toNat + k]'(by
        rw [size_usetUInt32LE]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) h) =
        (v >>> UInt32.ofNat (k * 8)).toUInt8 := fun k hk => by
    rw [getElem_usetUInt32LE, ite_eq_left (add_k_in_range hk), Nat.add_sub_cancel_left]
  have heq0 : (a.usetUInt32LE i v h)[i.toNat]'(by
      rw [size_usetUInt32LE]
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4)) h) = v.toUInt8 := by
    rw [getElem_usetUInt32LE,
      ite_eq_left ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (by decide : 0 < 4)⟩, Nat.sub_self]; rfl
  have heq1 : (a.usetUInt32LE i v h)[i.toNat + 1]'(by
      rw [size_usetUInt32LE]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 4) _) h) =
      (v >>> 8).toUInt8 := heq 1 (by decide)
  have heq2 : (a.usetUInt32LE i v h)[i.toNat + 2]'(by
      rw [size_usetUInt32LE]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 4) _) h) =
      (v >>> 16).toUInt8 := heq 2 (by decide)
  have heq3 : (a.usetUInt32LE i v h)[i.toNat + 3]'(by
      rw [size_usetUInt32LE]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) _) h) =
      (v >>> 24).toUInt8 := heq 3 (by decide)
  rw [heq0, heq1, heq2, heq3]
  apply UInt32.toNat.inj
  apply Nat.eq_of_testBit_eq
  intro idx
  simp only [UInt32.toNat_or, Nat.testBit_or]
  have h0b : v.toUInt8.toUInt32.toNat.testBit idx =
      (decide (0 ≤ idx ∧ idx < 8) && v.toNat.testBit idx) := by
    simpa [UInt32.toNat_shiftLeft] using testBit_u32_byteLane v 0 idx (by decide)
  have h1b : ((v >>> 8).toUInt8.toUInt32 <<< 8).toNat.testBit idx =
      (decide (8 ≤ idx ∧ idx < 16) && v.toNat.testBit idx) := by
    simpa using testBit_u32_byteLane v 1 idx (by decide)
  have h2b : ((v >>> 16).toUInt8.toUInt32 <<< 16).toNat.testBit idx =
      (decide (16 ≤ idx ∧ idx < 24) && v.toNat.testBit idx) := by
    simpa using testBit_u32_byteLane v 2 idx (by decide)
  have h3b : ((v >>> 24).toUInt8.toUInt32 <<< 24).toNat.testBit idx =
      (decide (24 ≤ idx ∧ idx < 32) && v.toNat.testBit idx) := by
    simpa using testBit_u32_byteLane v 3 idx (by decide)
  rw [h0b, h1b, h2b, h3b]
  by_cases hlt : idx < 32
  · exact lane_or_4 idx (v.toNat.testBit idx) hlt
  · have hge := Nat.le_of_not_lt hlt
    rw [lane_or_4_hi idx _ hge]
    exact (Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le v.toNat_lt (Nat.pow_le_pow_right (by decide) hge))).symm

@[simp, grind =]
public theorem ugetUInt64LE_usetUInt64LE_self (a : ByteArray) (i : USize) (v : UInt64)
    (h : i.toNat + 8 ≤ a.size) :
    (a.usetUInt64LE i v h).ugetUInt64LE i (by rw [size_usetUInt64LE]; exact h) = v := by
  rw [ugetUInt64LE_eq_bytes]
  have heq : ∀ (k : Nat) (hk : k < 8),
      (a.usetUInt64LE i v h)[i.toNat + k]'(by
        rw [size_usetUInt64LE]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) h) =
        (v >>> UInt64.ofNat (k * 8)).toUInt8 := fun k hk => by
    rw [getElem_usetUInt64LE, ite_eq_left (add_k_in_range hk), Nat.add_sub_cancel_left]
  have heq0 : (a.usetUInt64LE i v h)[i.toNat]'(by
      rw [size_usetUInt64LE]
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 8)) h) = v.toUInt8 := by
    rw [getElem_usetUInt64LE,
      ite_eq_left ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (by decide : 0 < 8)⟩, Nat.sub_self]; rfl
  have heq1 : (a.usetUInt64LE i v h)[i.toNat + 1]'(by
      rw [size_usetUInt64LE]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 8) _) h) =
      (v >>> 8).toUInt8 := heq 1 (by decide)
  have heq2 : (a.usetUInt64LE i v h)[i.toNat + 2]'(by
      rw [size_usetUInt64LE]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 8) _) h) =
      (v >>> 16).toUInt8 := heq 2 (by decide)
  have heq3 : (a.usetUInt64LE i v h)[i.toNat + 3]'(by
      rw [size_usetUInt64LE]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 8) _) h) =
      (v >>> 24).toUInt8 := heq 3 (by decide)
  have heq4 : (a.usetUInt64LE i v h)[i.toNat + 4]'(by
      rw [size_usetUInt64LE]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 4 < 8) _) h) =
      (v >>> 32).toUInt8 := heq 4 (by decide)
  have heq5 : (a.usetUInt64LE i v h)[i.toNat + 5]'(by
      rw [size_usetUInt64LE]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 5 < 8) _) h) =
      (v >>> 40).toUInt8 := heq 5 (by decide)
  have heq6 : (a.usetUInt64LE i v h)[i.toNat + 6]'(by
      rw [size_usetUInt64LE]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 6 < 8) _) h) =
      (v >>> 48).toUInt8 := heq 6 (by decide)
  have heq7 : (a.usetUInt64LE i v h)[i.toNat + 7]'(by
      rw [size_usetUInt64LE]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 7 < 8) _) h) =
      (v >>> 56).toUInt8 := heq 7 (by decide)
  rw [heq0, heq1, heq2, heq3, heq4, heq5, heq6, heq7]
  apply UInt64.toNat.inj
  apply Nat.eq_of_testBit_eq
  intro idx
  simp only [UInt64.toNat_or, Nat.testBit_or]
  have h0b : v.toUInt8.toUInt64.toNat.testBit idx =
      (decide (0 ≤ idx ∧ idx < 8) && v.toNat.testBit idx) := by
    simpa [UInt64.toNat_shiftLeft] using testBit_u64_byteLane v 0 idx (by decide)
  have h1b : ((v >>> 8).toUInt8.toUInt64 <<< 8).toNat.testBit idx =
      (decide (8 ≤ idx ∧ idx < 16) && v.toNat.testBit idx) := by
    simpa using testBit_u64_byteLane v 1 idx (by decide)
  have h2b : ((v >>> 16).toUInt8.toUInt64 <<< 16).toNat.testBit idx =
      (decide (16 ≤ idx ∧ idx < 24) && v.toNat.testBit idx) := by
    simpa using testBit_u64_byteLane v 2 idx (by decide)
  have h3b : ((v >>> 24).toUInt8.toUInt64 <<< 24).toNat.testBit idx =
      (decide (24 ≤ idx ∧ idx < 32) && v.toNat.testBit idx) := by
    simpa using testBit_u64_byteLane v 3 idx (by decide)
  have h4b : ((v >>> 32).toUInt8.toUInt64 <<< 32).toNat.testBit idx =
      (decide (32 ≤ idx ∧ idx < 40) && v.toNat.testBit idx) := by
    simpa using testBit_u64_byteLane v 4 idx (by decide)
  have h5b : ((v >>> 40).toUInt8.toUInt64 <<< 40).toNat.testBit idx =
      (decide (40 ≤ idx ∧ idx < 48) && v.toNat.testBit idx) := by
    simpa using testBit_u64_byteLane v 5 idx (by decide)
  have h6b : ((v >>> 48).toUInt8.toUInt64 <<< 48).toNat.testBit idx =
      (decide (48 ≤ idx ∧ idx < 56) && v.toNat.testBit idx) := by
    simpa using testBit_u64_byteLane v 6 idx (by decide)
  have h7b : ((v >>> 56).toUInt8.toUInt64 <<< 56).toNat.testBit idx =
      (decide (56 ≤ idx ∧ idx < 64) && v.toNat.testBit idx) := by
    simpa using testBit_u64_byteLane v 7 idx (by decide)
  rw [h0b, h1b, h2b, h3b, h4b, h5b, h6b, h7b]
  have hsplit : ∀ a b c d e f g h : Bool,
      (((((((a || b) || c) || d) || e) || f) || g) || h) =
        ((((a || b) || c) || d) || (((e || f) || g) || h)) := by
    intro a b c d e f g h; simp only [Bool.or_assoc]
  rw [hsplit]
  by_cases h32 : idx < 32
  · rw [lane_or_4 idx _ h32, lane_or_4_up_lt idx _ h32, Bool.or_false]
  · have h32' := Nat.le_of_not_lt h32
    rw [lane_or_4_hi idx _ h32', Bool.false_or]
    by_cases h64 : idx < 64
    · exact lane_or_4_up idx _ h32' h64
    · have h64' := Nat.le_of_not_lt h64
      rw [lane_or_4_up_hi idx _ h64']
      exact (Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le v.toNat_lt (Nat.pow_le_pow_right (by decide) h64'))).symm

end ByteArray
