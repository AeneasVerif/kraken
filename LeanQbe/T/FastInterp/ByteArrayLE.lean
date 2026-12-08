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
  let b0 := a[i.toNat].toUInt32
  let b1 := a[i.toNat + 1].toUInt32 <<< 8
  let b2 := a[i.toNat + 2].toUInt32 <<< 16
  let b3 := a[i.toNat + 3].toUInt32 <<< 24
  b0 ||| b1 ||| b2 ||| b3

/-- Unchecked little-endian `UInt64` load from `a` at byte offset `i` with erased bounds proof. -/
@[expose, extern c inline "({ uint64_t _v;
  __builtin_memcpy(&_v, lean_sarray_cptr(#1) + #2, 8);
  if (__BYTE_ORDER__ == __ORDER_BIG_ENDIAN__) _v = __builtin_bswap64(_v);
  _v; })"]
public def ugetUInt64LE (a : @& ByteArray) (i : USize)
    (h : i.toNat + 8 ≤ a.size := by omega) : UInt64 :=
  let b0 := a[i.toNat].toUInt64
  let b1 := a[i.toNat + 1].toUInt64 <<< 8
  let b2 := a[i.toNat + 2].toUInt64 <<< 16
  let b3 := a[i.toNat + 3].toUInt64 <<< 24
  let b4 := a[i.toNat + 4].toUInt64 <<< 32
  let b5 := a[i.toNat + 5].toUInt64 <<< 40
  let b6 := a[i.toNat + 6].toUInt64 <<< 48
  let b7 := a[i.toNat + 7].toUInt64 <<< 56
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
  let a0 := a.set i.toNat v.toUInt8 (by omega)
  let a1 := a0.set (i.toNat + 1) (v >>> 8).toUInt8 (by rw [size_set_eq]; omega)
  let a2 := a1.set (i.toNat + 2) (v >>> 16).toUInt8 (by simp only [size_set_eq, a1, a0]; omega)
  a2.set (i.toNat + 3) (v >>> 24).toUInt8 (by simp only [size_set_eq, a2, a1, a0]; omega)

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
  let a0 := a.set i.toNat v.toUInt8 (by omega)
  let a1 := a0.set (i.toNat + 1) (v >>> 8).toUInt8 (by rw [size_set_eq]; omega)
  let a2 := a1.set (i.toNat + 2) (v >>> 16).toUInt8 (by simp only [size_set_eq, a1, a0]; omega)
  let a3 := a2.set (i.toNat + 3) (v >>> 24).toUInt8 (by simp only [size_set_eq, a2, a1, a0]; omega)
  let a4 := a3.set (i.toNat + 4) (v >>> 32).toUInt8
    (by simp only [size_set_eq, a3, a2, a1, a0]; omega)
  let a5 := a4.set (i.toNat + 5) (v >>> 40).toUInt8
    (by simp only [size_set_eq, a4, a3, a2, a1, a0]; omega)
  let a6 := a5.set (i.toNat + 6) (v >>> 48).toUInt8
    (by simp only [size_set_eq, a5, a4, a3, a2, a1, a0]; omega)
  a6.set (i.toNat + 7) (v >>> 56).toUInt8
    (by simp only [size_set_eq, a6, a5, a4, a3, a2, a1, a0]; omega)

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
  · subst h3; split
    · have hsub : (i.toNat + 3 - i.toNat) * 8 = 24 := by omega
      rw [hsub]; exact getElem_set_self _ _ _ _ _
    · omega
  · rw [getElem_set_ne _ _ _ _ _ h3]
    by_cases h2 : j = i.toNat + 2
    · subst h2; split
      · have hsub : (i.toNat + 2 - i.toNat) * 8 = 16 := by omega
        rw [hsub]; exact getElem_set_self _ _ _ _ _
      · omega
    · rw [getElem_set_ne _ _ _ _ _ h2]
      by_cases h1 : j = i.toNat + 1
      · subst h1; split
        · have hsub : (i.toNat + 1 - i.toNat) * 8 = 8 := by omega
          rw [hsub]; exact getElem_set_self _ _ _ _ _
        · omega
      · rw [getElem_set_ne _ _ _ _ _ h1]
        by_cases h0 : j = i.toNat
        · subst h0; split
          · have hsub : (i.toNat - i.toNat) * 8 = 0 := by omega
            rw [hsub]; exact getElem_set_self _ _ _ _ _
          · omega
        · rw [getElem_set_ne _ _ _ _ _ h0]
          split
          · omega
          · rfl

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
  · subst h7; split
    · have hsub : (i.toNat + 7 - i.toNat) * 8 = 56 := by omega
      rw [hsub]; exact getElem_set_self _ _ _ _ _
    · omega
  · rw [getElem_set_ne _ _ _ _ _ h7]
    by_cases h6 : j = i.toNat + 6
    · subst h6; split
      · have hsub : (i.toNat + 6 - i.toNat) * 8 = 48 := by omega
        rw [hsub]; exact getElem_set_self _ _ _ _ _
      · omega
    · rw [getElem_set_ne _ _ _ _ _ h6]
      by_cases h5 : j = i.toNat + 5
      · subst h5; split
        · have hsub : (i.toNat + 5 - i.toNat) * 8 = 40 := by omega
          rw [hsub]; exact getElem_set_self _ _ _ _ _
        · omega
      · rw [getElem_set_ne _ _ _ _ _ h5]
        by_cases h4 : j = i.toNat + 4
        · subst h4; split
          · have hsub : (i.toNat + 4 - i.toNat) * 8 = 32 := by omega
            rw [hsub]; exact getElem_set_self _ _ _ _ _
          · omega
        · rw [getElem_set_ne _ _ _ _ _ h4]
          by_cases h3 : j = i.toNat + 3
          · subst h3; split
            · have hsub : (i.toNat + 3 - i.toNat) * 8 = 24 := by omega
              rw [hsub]; exact getElem_set_self _ _ _ _ _
            · omega
          · rw [getElem_set_ne _ _ _ _ _ h3]
            by_cases h2 : j = i.toNat + 2
            · subst h2; split
              · have hsub : (i.toNat + 2 - i.toNat) * 8 = 16 := by omega
                rw [hsub]; exact getElem_set_self _ _ _ _ _
              · omega
            · rw [getElem_set_ne _ _ _ _ _ h2]
              by_cases h1 : j = i.toNat + 1
              · subst h1; split
                · have hsub : (i.toNat + 1 - i.toNat) * 8 = 8 := by omega
                  rw [hsub]; exact getElem_set_self _ _ _ _ _
                · omega
              · rw [getElem_set_ne _ _ _ _ _ h1]
                by_cases h0 : j = i.toNat
                · subst h0; split
                  · have hsub : (i.toNat - i.toNat) * 8 = 0 := by omega
                    rw [hsub]; exact getElem_set_self _ _ _ _ _
                  · omega
                · rw [getElem_set_ne _ _ _ _ _ h0]
                  split
                  · omega
                  · rfl

private theorem testBit_u32_byteLane (v : UInt32) (k idx : Nat) (hk : k < 4) :
    ((v >>> UInt32.ofNat (k * 8)).toUInt8.toUInt32 <<< UInt32.ofNat (k * 8)).toNat.testBit idx =
      (decide (k * 8 ≤ idx ∧ idx < k * 8 + 8) && v.toNat.testBit idx) := by
  have hk32 : (UInt32.ofNat (k * 8)).toNat % 32 = k * 8 := by
    have : (UInt32.ofNat (k * 8)).toNat = k * 8 := by
      simp [UInt32.toNat_ofNat]; omega
    omega
  rw [UInt32.toNat_shiftLeft, hk32, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, hk32]
  rw [show (2 ^ 8 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hlt : k * 8 ≤ idx
  · by_cases hhi : idx < k * 8 + 8
    · have h32 : idx < 32 := by omega
      have h8 : idx - k * 8 < 8 := by omega
      have hadd : k * 8 + (idx - k * 8) = idx := by omega
      have hge : decide (k * 8 ≤ idx) = true := decide_eq_true hlt
      simp [h32, h8, hlt, hhi, hadd]
    · have hge : decide (idx - k * 8 < 8) = false := decide_eq_false (by omega)
      have hout : decide (k * 8 ≤ idx ∧ idx < k * 8 + 8) = false := decide_eq_false (by omega)
      simp [hge, hout]
  · have hge : decide (k * 8 ≤ idx) = false := decide_eq_false hlt
    have hout : decide (k * 8 ≤ idx ∧ idx < k * 8 + 8) = false := decide_eq_false (by omega)
    simp [hge, hout]

private theorem testBit_u64_byteLane (v : UInt64) (k idx : Nat) (hk : k < 8) :
    ((v >>> UInt64.ofNat (k * 8)).toUInt8.toUInt64 <<< UInt64.ofNat (k * 8)).toNat.testBit idx =
      (decide (k * 8 ≤ idx ∧ idx < k * 8 + 8) && v.toNat.testBit idx) := by
  have hk64 : (UInt64.ofNat (k * 8)).toNat % 64 = k * 8 := by
    have : (UInt64.ofNat (k * 8)).toNat = k * 8 := by
      simp [UInt64.toNat_ofNat]; omega
    omega
  rw [UInt64.toNat_shiftLeft, hk64, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hk64]
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hlt : k * 8 ≤ idx
  · by_cases hhi : idx < k * 8 + 8
    · have h64 : idx < 64 := by omega
      have h8 : idx - k * 8 < 8 := by omega
      have hadd : k * 8 + (idx - k * 8) = idx := by omega
      simp [h64, h8, hlt, hhi, hadd]
    · have hge : decide (idx - k * 8 < 8) = false := decide_eq_false (by omega)
      have hout : decide (k * 8 ≤ idx ∧ idx < k * 8 + 8) = false := decide_eq_false (by omega)
      simp [hge, hout]
  · have hge : decide (k * 8 ≤ idx) = false := decide_eq_false hlt
    have hout : decide (k * 8 ≤ idx ∧ idx < k * 8 + 8) = false := decide_eq_false (by omega)
    simp [hge, hout]

@[simp, grind =]
public theorem ugetUInt32LE_usetUInt32LE_self (a : ByteArray) (i : USize) (v : UInt32)
    (h : i.toNat + 4 ≤ a.size) :
    (a.usetUInt32LE i v h).ugetUInt32LE i (by rw [size_usetUInt32LE]; exact h) = v := by
  have hsz : (a.usetUInt32LE i v h).size = a.size := size_usetUInt32LE a i v h
  rw [ugetUInt32LE_eq_bytes]
  have heq0 : (a.usetUInt32LE i v h)[i.toNat] = v.toUInt8 := by
    rw [getElem_usetUInt32LE]; split
    · have hsub : (i.toNat - i.toNat) * 8 = 0 := by omega
      rw [hsub]; rfl
    · omega
  have heq1 : (a.usetUInt32LE i v h)[i.toNat + 1] = (v >>> 8).toUInt8 := by
    rw [getElem_usetUInt32LE]; split
    · have hsub : (i.toNat + 1 - i.toNat) * 8 = 8 := by omega
      rw [hsub]; rfl
    · omega
  have heq2 : (a.usetUInt32LE i v h)[i.toNat + 2] = (v >>> 16).toUInt8 := by
    rw [getElem_usetUInt32LE]; split
    · have hsub : (i.toNat + 2 - i.toNat) * 8 = 16 := by omega
      rw [hsub]; rfl
    · omega
  have heq3 : (a.usetUInt32LE i v h)[i.toNat + 3] = (v >>> 24).toUInt8 := by
    rw [getElem_usetUInt32LE]; split
    · have hsub : (i.toNat + 3 - i.toNat) * 8 = 24 := by omega
      rw [hsub]; rfl
    · omega
  rw [heq0, heq1, heq2, heq3]
  apply UInt32.toNat.inj
  apply Nat.eq_of_testBit_eq
  intro idx
  simp only [UInt32.toNat_or, Nat.testBit_or]
  have ht0 := testBit_u32_byteLane v 0 idx (by omega)
  have ht1 := testBit_u32_byteLane v 1 idx (by omega)
  have ht2 := testBit_u32_byteLane v 2 idx (by omega)
  have ht3 := testBit_u32_byteLane v 3 idx (by omega)
  have h0b : v.toUInt8.toUInt32.toNat.testBit idx =
      (decide (0 ≤ idx ∧ idx < 8) && v.toNat.testBit idx) := by
    simpa [UInt32.toNat_shiftLeft] using ht0
  have h1b : ((v >>> 8).toUInt8.toUInt32 <<< 8).toNat.testBit idx =
      (decide (8 ≤ idx ∧ idx < 16) && v.toNat.testBit idx) := by
    simpa using ht1
  have h2b : ((v >>> 16).toUInt8.toUInt32 <<< 16).toNat.testBit idx =
      (decide (16 ≤ idx ∧ idx < 24) && v.toNat.testBit idx) := by
    simpa using ht2
  have h3b : ((v >>> 24).toUInt8.toUInt32 <<< 24).toNat.testBit idx =
      (decide (24 ≤ idx ∧ idx < 32) && v.toNat.testBit idx) := by
    simpa using ht3
  rw [h0b, h1b, h2b, h3b]
  by_cases hlt : idx < 32
  · by_cases h0 : idx < 8
    · simp [h0, show ¬(8 ≤ idx) by omega, show ¬(16 ≤ idx) by omega, show ¬(24 ≤ idx) by omega]
    · by_cases h1 : idx < 16
      · simp [h0, h1, show 8 ≤ idx by omega, show ¬(16 ≤ idx) by omega,
          show ¬(24 ≤ idx) by omega]
      · by_cases h2 : idx < 24
        · simp [h0, h1, h2, show 16 ≤ idx by omega, show ¬(24 ≤ idx) by omega]
        · simp [h0, h1, h2, hlt, show 24 ≤ idx by omega]
  · have hfalse : v.toNat.testBit idx = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.toNat_lt (Nat.pow_le_pow_right (by omega)
        (by omega)))
    have ha0 : ¬(idx < 8) := by omega
    have ha1 : ¬(idx < 16) := by omega
    have ha2 : ¬(idx < 24) := by omega
    have ha3 : ¬(idx < 32) := by omega
    simp [ha0, ha1, ha2, ha3, hfalse]

@[simp, grind =]
public theorem ugetUInt64LE_usetUInt64LE_self (a : ByteArray) (i : USize) (v : UInt64)
    (h : i.toNat + 8 ≤ a.size) :
    (a.usetUInt64LE i v h).ugetUInt64LE i (by rw [size_usetUInt64LE]; exact h) = v := by
  have hsz : (a.usetUInt64LE i v h).size = a.size := size_usetUInt64LE a i v h
  rw [ugetUInt64LE_eq_bytes]
  have heq0 : (a.usetUInt64LE i v h)[i.toNat] = v.toUInt8 := by
    rw [getElem_usetUInt64LE]; split
    · have hsub : (i.toNat - i.toNat) * 8 = 0 := by omega
      rw [hsub]; rfl
    · omega
  have heq1 : (a.usetUInt64LE i v h)[i.toNat + 1] = (v >>> 8).toUInt8 := by
    rw [getElem_usetUInt64LE]; split
    · have hsub : (i.toNat + 1 - i.toNat) * 8 = 8 := by omega
      rw [hsub]; rfl
    · omega
  have heq2 : (a.usetUInt64LE i v h)[i.toNat + 2] = (v >>> 16).toUInt8 := by
    rw [getElem_usetUInt64LE]; split
    · have hsub : (i.toNat + 2 - i.toNat) * 8 = 16 := by omega
      rw [hsub]; rfl
    · omega
  have heq3 : (a.usetUInt64LE i v h)[i.toNat + 3] = (v >>> 24).toUInt8 := by
    rw [getElem_usetUInt64LE]; split
    · have hsub : (i.toNat + 3 - i.toNat) * 8 = 24 := by omega
      rw [hsub]; rfl
    · omega
  have heq4 : (a.usetUInt64LE i v h)[i.toNat + 4] = (v >>> 32).toUInt8 := by
    rw [getElem_usetUInt64LE]; split
    · have hsub : (i.toNat + 4 - i.toNat) * 8 = 32 := by omega
      rw [hsub]; rfl
    · omega
  have heq5 : (a.usetUInt64LE i v h)[i.toNat + 5] = (v >>> 40).toUInt8 := by
    rw [getElem_usetUInt64LE]; split
    · have hsub : (i.toNat + 5 - i.toNat) * 8 = 40 := by omega
      rw [hsub]; rfl
    · omega
  have heq6 : (a.usetUInt64LE i v h)[i.toNat + 6] = (v >>> 48).toUInt8 := by
    rw [getElem_usetUInt64LE]; split
    · have hsub : (i.toNat + 6 - i.toNat) * 8 = 48 := by omega
      rw [hsub]; rfl
    · omega
  have heq7 : (a.usetUInt64LE i v h)[i.toNat + 7] = (v >>> 56).toUInt8 := by
    rw [getElem_usetUInt64LE]; split
    · have hsub : (i.toNat + 7 - i.toNat) * 8 = 56 := by omega
      rw [hsub]; rfl
    · omega
  rw [heq0, heq1, heq2, heq3, heq4, heq5, heq6, heq7]
  apply UInt64.toNat.inj
  apply Nat.eq_of_testBit_eq
  intro idx
  simp only [UInt64.toNat_or, Nat.testBit_or]
  have ht0 := testBit_u64_byteLane v 0 idx (by omega)
  have ht1 := testBit_u64_byteLane v 1 idx (by omega)
  have ht2 := testBit_u64_byteLane v 2 idx (by omega)
  have ht3 := testBit_u64_byteLane v 3 idx (by omega)
  have ht4 := testBit_u64_byteLane v 4 idx (by omega)
  have ht5 := testBit_u64_byteLane v 5 idx (by omega)
  have ht6 := testBit_u64_byteLane v 6 idx (by omega)
  have ht7 := testBit_u64_byteLane v 7 idx (by omega)
  have h0b : v.toUInt8.toUInt64.toNat.testBit idx =
      (decide (0 ≤ idx ∧ idx < 8) && v.toNat.testBit idx) := by
    simpa [UInt64.toNat_shiftLeft] using ht0
  have h1b : ((v >>> 8).toUInt8.toUInt64 <<< 8).toNat.testBit idx =
      (decide (8 ≤ idx ∧ idx < 16) && v.toNat.testBit idx) := by simpa using ht1
  have h2b : ((v >>> 16).toUInt8.toUInt64 <<< 16).toNat.testBit idx =
      (decide (16 ≤ idx ∧ idx < 24) && v.toNat.testBit idx) := by simpa using ht2
  have h3b : ((v >>> 24).toUInt8.toUInt64 <<< 24).toNat.testBit idx =
      (decide (24 ≤ idx ∧ idx < 32) && v.toNat.testBit idx) := by simpa using ht3
  have h4b : ((v >>> 32).toUInt8.toUInt64 <<< 32).toNat.testBit idx =
      (decide (32 ≤ idx ∧ idx < 40) && v.toNat.testBit idx) := by simpa using ht4
  have h5b : ((v >>> 40).toUInt8.toUInt64 <<< 40).toNat.testBit idx =
      (decide (40 ≤ idx ∧ idx < 48) && v.toNat.testBit idx) := by simpa using ht5
  have h6b : ((v >>> 48).toUInt8.toUInt64 <<< 48).toNat.testBit idx =
      (decide (48 ≤ idx ∧ idx < 56) && v.toNat.testBit idx) := by simpa using ht6
  have h7b : ((v >>> 56).toUInt8.toUInt64 <<< 56).toNat.testBit idx =
      (decide (56 ≤ idx ∧ idx < 64) && v.toNat.testBit idx) := by simpa using ht7
  rw [h0b, h1b, h2b, h3b, h4b, h5b, h6b, h7b]
  by_cases hlt : idx < 64
  · by_cases h0 : idx < 8
    · simp [h0, show ¬(8 ≤ idx) by omega, show ¬(16 ≤ idx) by omega,
        show ¬(24 ≤ idx) by omega, show ¬(32 ≤ idx) by omega,
        show ¬(40 ≤ idx) by omega, show ¬(48 ≤ idx) by omega, show ¬(56 ≤ idx) by omega]
    · by_cases h1 : idx < 16
      · simp [h0, h1, show 8 ≤ idx by omega, show ¬(16 ≤ idx) by omega,
          show ¬(24 ≤ idx) by omega, show ¬(32 ≤ idx) by omega,
          show ¬(40 ≤ idx) by omega, show ¬(48 ≤ idx) by omega, show ¬(56 ≤ idx) by omega]
      · by_cases h2 : idx < 24
        · simp [h0, h1, h2, show 16 ≤ idx by omega, show ¬(24 ≤ idx) by omega,
            show ¬(32 ≤ idx) by omega, show ¬(40 ≤ idx) by omega,
            show ¬(48 ≤ idx) by omega, show ¬(56 ≤ idx) by omega]
        · by_cases h3 : idx < 32
          · simp [h0, h1, h2, h3, show 24 ≤ idx by omega, show ¬(32 ≤ idx) by omega,
              show ¬(40 ≤ idx) by omega, show ¬(48 ≤ idx) by omega, show ¬(56 ≤ idx) by omega]
          · by_cases h4 : idx < 40
            · simp [h0, h1, h2, h3, h4, show 32 ≤ idx by omega, show ¬(40 ≤ idx) by omega,
                show ¬(48 ≤ idx) by omega, show ¬(56 ≤ idx) by omega]
            · by_cases h5 : idx < 48
              · simp [h0, h1, h2, h3, h4, h5, show 40 ≤ idx by omega, show ¬(48 ≤ idx) by omega,
                  show ¬(56 ≤ idx) by omega]
              · by_cases h6 : idx < 56
                · simp [h0, h1, h2, h3, h4, h5, h6, show 48 ≤ idx by omega,
                    show ¬(56 ≤ idx) by omega]
                · simp [h0, h1, h2, h3, h4, h5, h6, hlt, show 56 ≤ idx by omega]
  · have hfalse : v.toNat.testBit idx = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.toNat_lt (Nat.pow_le_pow_right (by omega)
        (by omega)))
    have ha0 : ¬(idx < 8) := by omega
    have ha1 : ¬(idx < 16) := by omega
    have ha2 : ¬(idx < 24) := by omega
    have ha3 : ¬(idx < 32) := by omega
    have ha4 : ¬(idx < 40) := by omega
    have ha5 : ¬(idx < 48) := by omega
    have ha6 : ¬(idx < 56) := by omega
    have ha7 : ¬(idx < 64) := by omega
    simp [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hfalse]

end ByteArray
