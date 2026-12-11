/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.WnfAttr
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind

/-!
# Shared Pure `BitVec` & `Nat` Helpers for Kissat Proofs (`Proofs.Common.BitVec`)

Centralizes the repeated `BitVec 8`/`32`/`64` and `Nat` literal/shift/mask/width lemmas shared
across Kissat and Vibesat subsystem `Basic.lean` and leaf proofs, tagged with `@[wnf]` /
`@[wnf_wrap]` / `@[wnf_ext]` and `@[scoped grind =]` for automatic activation via `ProofPrelude`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Common

open LeanQbe.T.C0Grind

/-! ## 1. Pure `Nat` Literal-Index & Parity Helpers -/

@[wnf_bit, scoped grind =]
public theorem nat_xor1_div2 (l : Nat) : (l ^^^ 1) / 2 = l / 2 := by
  wnf_omega

@[wnf_bit, scoped grind =]
public theorem nat_xor1_xor1 (l : Nat) : (l ^^^ 1) ^^^ 1 = l := by
  wnf_omega

public theorem nat_xor1_lt {l n : Nat} (hl : l < 2 * n) : l ^^^ 1 < 2 * n := by
  wnf_omega

grind_pattern nat_xor1_lt => l < 2 * n, l ^^^ 1

public theorem litNeg_lt_two_mul {l n : Nat} (hl : l < 2 * n) : (l ^^^ 1) < 2 * n :=
  nat_xor1_lt hl

@[scoped grind =]
public theorem nat_two_mul_xor_one (n : Nat) : (2 * n) ^^^ 1 = 2 * n + 1 := by
  wnf_omega

@[scoped grind =]
public theorem nat_two_mul_add_one_xor_one (n : Nat) : (2 * n + 1) ^^^ 1 = 2 * n := by
  wnf_omega

@[scoped grind =]
public theorem idx_mul4_div4 {n : Nat} (hn : 4 * n < 2 ^ 64) :
    n * (4 % 2 ^ 64) % 2 ^ 64 / 4 = n := by
  wnf_omega

/-! ## 2. `BitVec 32` & `BitVec 64` Width, Cast, Shift & Arithmetic Helpers -/

@[wnf, scoped grind =]
public theorem bv32_setWidth64_toNat (x : BitVec 32) :
    (x.setWidth 64).toNat = x.toNat := by
  wnf_omega

@[wnf_wrap]
public theorem bv64_setWidth32_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    (x.setWidth 32).toNat = x.toNat := by
  wnf_omega

@[wnf_wrap]
public theorem bv32_ofNat_toNat {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).toNat = n := by
  wnf_omega

@[wnf_wrap]
public theorem bv64_ofNat_toNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  wnf_omega

@[wnf_ext, scoped grind =]
public theorem bv32_xor1_toNat (x : BitVec 32) :
    (x ^^^ 1#32).toNat = x.toNat ^^^ 1 := by
  wnf_omega

@[wnf_bit, scoped grind =]
public theorem bv32_xor1_div2 (x : BitVec 32) :
    (x ^^^ 1#32).toNat / 2 = x.toNat / 2 := by
  wnf_omega

@[wnf, scoped grind =]
public theorem bv32_lshr1_toNat (x : BitVec 32) :
    (x >>> 1#32).toNat = x.toNat / 2 := by
  wnf_omega

public theorem bv32_lshr_1 (x : BitVec 32) :
    (x >>> 1#32).toNat = x.toNat / 2 :=
  bv32_lshr1_toNat x

@[wnf, scoped grind =]
public theorem bv32_shr1_toNat (x : BitVec 32) :
    (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  wnf_omega

@[wnf_wrap]
public theorem bv32_add1_bv_toNat {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  wnf_omega

@[wnf_wrap]
public protected theorem bv32_add_toNat {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

@[wnf_wrap]
public protected theorem bv32_add1_toNat {a : BitVec 32} (h : a.toNat + 1 < 2 ^ 32) :
    (a + 1#32).toNat = a.toNat + 1 :=
  bv32_add1_bv_toNat h

@[wnf_wrap]
public protected theorem bv32_sub_toNat {a b : BitVec 32} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)]

@[wnf_wrap]
public protected theorem bv32_sub1_toNat {a : BitVec 32} (h : 0 < a.toNat) :
    (a - 1#32).toNat = a.toNat - 1 :=
  Common.bv32_sub_toNat (b := 1#32) h

@[wnf_wrap]
public protected theorem bv32_shl1_nat_toNat {a : BitVec 32} (h : 2 * a.toNat < 2 ^ 32) :
    (a <<< (1 : Nat)).toNat = 2 * a.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h]

@[wnf_wrap]
public protected theorem bv32_shl1_toNat {a : BitVec 32} (h : 2 * a.toNat < 2 ^ 32) :
    (a <<< 1#32).toNat = 2 * a.toNat :=
  Common.bv32_shl1_nat_toNat h

public protected theorem bv32_lshr1_lt {a : BitVec 32} (h : 0 < a.toNat) :
    (a >>> 1#32).toNat < a.toNat := by
  rw [bv32_lshr1_toNat]; exact Nat.div_lt_self h (by decide)

public protected theorem bv32_off_toNat (k : Nat) {a : BitVec 32} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  have hk : k < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left k a.toNat) h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt h]

@[wnf]
public protected theorem bv32_zext64_mul4_div4 (x : BitVec 32) :
    (x.setWidth 64 * 4#64).toNat / 4 = x.toNat := by
  wnf_omega

public protected theorem bv32_zext64_add1_trunc32 (x : BitVec 32) :
    (x.setWidth 64 + 1#64).setWidth 32 = x + 1#32 := by
  apply BitVec.eq_of_toNat_eq; have hx := x.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, bv32_setWidth64_toNat,
    show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega : x.toNat + 1 < 2 ^ 64),
    BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl]

public protected theorem bv32_set64_sum_toNat {a b : BitVec 32}
    (h : a.toNat + b.toNat < 2 ^ 64) :
    (a.setWidth 64 + b.setWidth 64).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, bv32_setWidth64_toNat, bv32_setWidth64_toNat, Nat.mod_eq_of_lt h]

public theorem bv32_sum64_eq {a b : BitVec 32} {w : BitVec 64}
    (heq : a.setWidth 64 + b.setWidth 64 = w) : a.toNat + b.toNat = w.toNat := by
  have ha := a.isLt; have hb := b.isLt
  rw [← Common.bv32_set64_sum_toNat (by omega), heq]

@[wnf_wrap]
public theorem bv64_add_toNat {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  wnf_omega

@[wnf_wrap]
public theorem bv64_add1_toNat {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := by
  wnf_omega

public theorem bv64_add1_toNat_lt {x y : BitVec 64} (h : x.toNat < y.toNat) :
    (x + 1#64).toNat = x.toNat + 1 := by
  wnf_omega

@[wnf_wrap]
public theorem bv64_add2_toNat {a : BitVec 64} (h : a.toNat + 2 < 2 ^ 64) :
    (a + 2#64).toNat = a.toNat + 2 := by
  wnf_omega

@[wnf_wrap]
public theorem bv64_add3_toNat {a : BitVec 64} (h : a.toNat + 3 < 2 ^ 64) :
    (a + 3#64).toNat = a.toNat + 3 := by
  wnf_omega

@[wnf_wrap]
public theorem bv64_add4_toNat {a : BitVec 64} (h : a.toNat + 4 < 2 ^ 64) :
    (a + 4#64).toNat = a.toNat + 4 := by
  wnf_omega

@[wnf_wrap]
public theorem bv64_sub_toNat {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  wnf_omega

@[wnf_wrap]
public theorem bv64_shl1_lt63_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  wnf_omega

@[wnf_wrap]
public theorem bv64_shl1_bv_lt63_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    (x <<< 1#64).toNat = 2 * x.toNat := by
  wnf_omega

@[wnf_wrap]
public theorem bv64_shl1_add1_toNat {x : BitVec 64} (h : 2 * x.toNat + 1 < 2 ^ 64) :
    (x <<< 1#64 + 1#64).toNat = 2 * x.toNat + 1 := by
  wnf_omega

@[wnf_wrap]
public theorem bv64_shl1_add2_toNat {x : BitVec 64} (h : 2 * x.toNat + 2 < 2 ^ 64) :
    (x <<< 1#64 + 1#64 + 1#64).toNat = 2 * x.toNat + 2 := by
  wnf_omega

@[wnf_or_wrap]
public theorem bv64_shl1_or1_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    ((x <<< (1 : Nat)) ||| 1#64).toNat = 2 * x.toNat + 1 := by
  wnf_omega

@[wnf_or_wrap]
public theorem bv64_shl1_bv_or1_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    ((x <<< 1#64) ||| 1#64).toNat = 2 * x.toNat + 1 := by
  wnf_omega

@[wnf, scoped grind =]
public theorem bv64_shr1_toNat (x : BitVec 64) :
    (x >>> 1#64).toNat = x.toNat / 2 := by
  wnf_omega

public theorem bv64_ushr1_nat_toNat (x : BitVec 64) :
    (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  wnf_omega

public theorem bv32_zext64_lshr1_mul4_div4 (x : BitVec 32) :
    (BitVec.setWidth 64 x >>> (1 : Nat) * 4#64).toNat / 4 = x.toNat / 2 := by
  wnf_omega

public theorem bv32_zext64_lshr1_mul4_nat_div4 (x : BitVec 32) :
    (BitVec.setWidth 64 x >>> (1 : Nat)).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = x.toNat / 2 := by
  wnf_omega

@[wnf_wrap]
public theorem bv64_mul4_div4 {k : BitVec 64} (hk : k.toNat < 2 ^ 62) :
    (k * 4#64).toNat / 4 = k.toNat := by
  wnf_omega

@[wnf_wrap]
public theorem bv64_mul4_div4_mul {x : BitVec 64} (hx : 4 * x.toNat < 2 ^ 64) :
    (x * 4#64).toNat / 4 = x.toNat := by
  wnf_omega

@[wnf_wrap]
public theorem bv64_add3_zext_toNat {p : BitVec 64} {j : BitVec 32}
    (h : p.toNat + 3 + j.toNat < 2 ^ 64) :
    (p + 3#64 + j.setWidth 64).toNat = p.toNat + 3 + j.toNat := by
  wnf_omega

@[wnf_wrap]
public protected theorem bv64_sub1_toNat {a : BitVec 64} (h : 0 < a.toNat) :
    (a - 1#64).toNat = a.toNat - 1 :=
  bv64_sub_toNat (b := 1#64) h

@[wnf_wrap]
public protected theorem bv64_shl1_nat_toNat {a : BitVec 64} (h : 2 * a.toNat < 2 ^ 64) :
    (a <<< (1 : Nat)).toNat = 2 * a.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h]

@[wnf_wrap]
public protected theorem bv64_shl1_toNat {a : BitVec 64} (h : 2 * a.toNat < 2 ^ 64) :
    (a <<< 1#64).toNat = 2 * a.toNat :=
  Common.bv64_shl1_nat_toNat h

@[wnf_wrap]
public protected theorem bv64_shl1_nat_add1_toNat {a : BitVec 64}
    (h : 2 * a.toNat + 1 < 2 ^ 64) :
    (a <<< (1 : Nat) + 1#64).toNat = 2 * a.toNat + 1 := by
  rw [BitVec.toNat_add, Common.bv64_shl1_nat_toNat (Nat.lt_of_succ_lt h), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt h]

@[wnf_wrap]
public protected theorem bv64_add_u32_toNat {a : BitVec 64} {b : BitVec 32}
    (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b.setWidth 64).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, bv32_setWidth64_toNat, Nat.mod_eq_of_lt h]

public protected theorem bv64_add_off_toNat (k : Nat) {a : BitVec 64}
    (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  have hk : k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left k a.toNat) h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt h]

public protected theorem bv64_sub_off_toNat (k : Nat) {a : BitVec 64}
    (hk : k < 2 ^ 64) (h : k ≤ a.toNat) :
    (a - BitVec.ofNat 64 k).toNat = a.toNat - k := by
  have hle : BitVec.ofNat 64 k ≤ a :=
    BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]; exact h)
  rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

public protected theorem bv64_mul4_eq (a : BitVec 64) :
    BitVec.ofNat 64 (4 * a.toNat) = a * 4#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm]

@[wnf_wrap]
public protected theorem bv64_mul4_toNat {a : BitVec 64} (h : 4 * a.toNat < 2 ^ 64) :
    (a * 4#64).toNat = 4 * a.toNat := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64),
    Nat.mul_comm, Nat.mod_eq_of_lt h]

@[wnf_wrap]
public protected theorem bv64_mul4_mod4 {a : BitVec 64} (h : 4 * a.toNat < 2 ^ 64) :
    (a * 4#64).toNat % 4 = 0 := by
  rw [Common.bv64_mul4_toNat h, Nat.mul_mod_right]

public protected theorem bv64_mul8_eq (a : BitVec 64) :
    BitVec.ofNat 64 (8 * a.toNat) = a * 8#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64), Nat.mul_comm]

@[wnf_wrap]
public protected theorem bv64_mul8_toNat {a : BitVec 64} (h : 8 * a.toNat < 2 ^ 64) :
    (a * 8#64).toNat = 8 * a.toNat := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
    Nat.mul_comm, Nat.mod_eq_of_lt h]

@[wnf_wrap]
public protected theorem bv64_mul8_div8 {a : BitVec 64} (h : 8 * a.toNat < 2 ^ 64) :
    (a * 8#64).toNat / 8 = a.toNat := by
  rw [Common.bv64_mul8_toNat h, Nat.mul_div_right _ (by decide : 0 < 8)]

@[wnf_wrap]
public protected theorem bv64_mul8_mod8 {a : BitVec 64} (h : 8 * a.toNat < 2 ^ 64) :
    (a * 8#64).toNat % 8 = 0 := by
  rw [Common.bv64_mul8_toNat h, Nat.mul_mod_right]

@[wnf]
public protected theorem bv64_udiv3_toNat (a : BitVec 64) :
    (a / 3#64).toNat = a.toNat / 3 := by
  rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 3 < 2 ^ 64)]

public protected theorem bv64_udiv3_lt {a : BitVec 64} (h : 0 < a.toNat) :
    (a / 3#64).toNat < a.toNat := by
  rw [Common.bv64_udiv3_toNat]; exact Nat.div_lt_self h (by decide : 1 < 3)

public protected theorem bv64_knuth_step_toNat {g : BitVec 64}
    (h : g.toNat * 3 + 1 < 2 ^ 64) :
    (g * 3#64 + 1#64).toNat = g.toNat * 3 + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 3 < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (Nat.lt_of_succ_lt h), Nat.mod_eq_of_lt h]

@[wnf]
public protected theorem bv64_and255_toNat (x : BitVec 64) :
    (x &&& 255#64).toNat = x.toNat % 256 := by
  rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

public protected theorem bv64_byte_nat_toNat (x : BitVec 64) (sh : Nat) :
    ((x >>> sh) &&& 255#64).toNat = (x.toNat / 2 ^ sh) % 256 := by
  rw [Common.bv64_and255_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public protected theorem bv64_byte_nat_lt (x : BitVec 64) (sh : Nat) :
    ((x >>> sh) &&& 255#64).toNat < 256 := by
  rw [Common.bv64_and255_toNat]; exact Nat.mod_lt _ (by decide)

public protected theorem bv64_trunc32_toNat {a : BitVec 64} (h : a.toNat < 2 ^ 32) :
    (a.setWidth 32).toNat = a.toNat :=
  bv64_setWidth32_toNat h

public protected theorem bv64_trunc32_eq_ofNat {a : BitVec 64} (h : a.toNat < 2 ^ 32) :
    a.setWidth 32 = BitVec.ofNat 32 a.toNat :=
  BitVec.eq_of_toNat_eq (by rw [bv64_setWidth32_toNat h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h])

public protected theorem bv64_add_sub_cancel (a b : BitVec 64) :
    (a + b) - b = a := by
  bv_omega

public theorem bv64_add_sub_cancel_left (a b : BitVec 64) :
    (a + b) - a = b := by
  bv_omega

/-! ## 3. `BitVec 32` Bitmask, Watch-Flag & Garbage-Bit Helpers -/

@[scoped grind .]
public theorem bv32_and_lit_lt (x : BitVec 32) : (x &&& 0x7FFFFFFF#32).toNat < 2 ^ 31 := by
  wnf_omega

@[scoped grind .]
public theorem bv32_and_cnt_lt (x : BitVec 32) : (x &&& 0x3FFFFFFF#32).toNat < 2 ^ 30 := by
  wnf_omega

@[scoped grind .]
public theorem bv32_and_perm_lt (x : BitVec 32) : (x &&& 0x1FFFFFFF#32).toNat < 2 ^ 29 := by
  wnf_omega

public protected theorem bv32_xor1_lt {x : BitVec 32} {n : Nat} (hx : x.toNat < 2 * n) :
    (x ^^^ 1#32).toNat < 2 * n := by
  wnf_omega

grind_pattern Common.bv32_xor1_lt => x.toNat < 2 * n, x ^^^ 1#32

public theorem bv32_and_not1_lt {x : BitVec 32} {n : Nat} (hx : x.toNat < n) :
    (x &&& ~~~1#32).toNat < n := by
  have hle : (x &&& ~~~1#32).toNat ≤ x.toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_left
  omega

grind_pattern bv32_and_not1_lt => x.toNat < n, x &&& ~~~1#32

public theorem bv32_and_mask_le (x m : BitVec 32) :
    (x &&& m).toNat ≤ x.toNat ∧ (x &&& m).toNat ≤ m.toNat := by
  rw [BitVec.toNat_and]; exact ⟨Nat.and_le_left, Nat.and_le_right⟩

public theorem bv32_mask_7fffffff_props {sz : BitVec 32} (hge : 3 ≤ sz.toNat)
    (hlt : sz.toNat < 2 ^ 31) :
    ((sz &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 ∧
    (sz &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32 ∧
    3 ≤ (sz &&& 0x7FFFFFFF#32).toNat := by
  c0_bv_pack

public theorem bv32_mask_7fffffff_basic (x : BitVec 32) :
    ((x &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 ∧
    (x &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32 := by
  c0_bv_pack

public theorem bv32_lit_lo31_props {l : BitVec 32} (hl : l.toNat < 2 ^ 31) :
    (l &&& 0x7FFFFFFF#32) = l ∧ ((l &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 ∧
      (l &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32 := by
  c0_bv_pack

public theorem bv32_lit_lo31_msb0 {l : BitVec 32} (hl : l.toNat < 2 ^ 31) :
    (l &&& 0x7FFFFFFF#32) = l ∧ ((l &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 ∧
      (l &&& 0x80000000#32) = 0#32 := by
  c0_bv_pack

@[wnf_wrap]
public theorem bv32_lit_even {v : BitVec 64} (hv : v.toNat < 2 ^ 30) :
    ((v <<< (1 : Nat)).setWidth 32).toNat = 2 * v.toNat := by
  wnf_omega

@[wnf_or_wrap]
public theorem bv32_lit_odd {v : BitVec 64} (hv : v.toNat < 2 ^ 30) :
    (((v <<< (1 : Nat)).setWidth 32) ||| 1#32).toNat = 2 * v.toNat + 1 := by
  wnf_omega

@[wnf_wrap]
public theorem bv32_lit_bv_even {v : BitVec 64} (hv : v.toNat < 2 ^ 30) :
    ((v <<< 1#64).setWidth 32).toNat = 2 * v.toNat := by
  wnf_omega

@[wnf_or_wrap]
public theorem bv32_lit_bv_odd {v : BitVec 64} (hv : v.toNat < 2 ^ 30) :
    (((v <<< 1#64).setWidth 32) ||| 1#32).toNat = 2 * v.toNat + 1 := by
  wnf_omega

public theorem bv32_or_garb_bits (hdr : BitVec 32) :
    let h' := hdr ||| 0x00080000#32
    (h' &&& 0x00080000#32) ≠ 0#32 ∧
    (h' &&& 0x00200000#32) = (hdr &&& 0x00200000#32) ∧
    (h' &&& 0x00800000#32) = (hdr &&& 0x00800000#32) := by
  c0_bv_pack

public theorem bv32_and_garb_red_eq_zero {hdr : BitVec 32}
    (h : (hdr &&& 0x00480000#32) = 0#32) : (hdr &&& 0x00080000#32) = 0#32 := by
  c0_bv_pack

public theorem bv32_lt_highbit_iff (x : BitVec 32) :
    x.toNat < 0x80000000 ↔ (x &&& 0x80000000#32) = 0#32 := by
  refine ⟨fun hx => ?_, fun hand => ?_⟩
  · have hx_eq : x = x &&& 0x7FFFFFFF#32 := (bv32_lit_lo31_props hx).1.symm
    have h1 := (bv32_mask_7fffffff_basic x).1; rwa [← hx_eq] at h1
  · have h31 : x[31] = false := by
      simpa [show (0x80000000#32 : BitVec 32)[31] = true from rfl] using congrArg (·[31]) hand
    have htb := BitVec.getElem_eq_testBit_toNat (x := x) (i := 31) (by decide)
    rw [h31, Nat.testBit_eq_decide_div_mod_eq] at htb
    have hlt := x.isLt
    by_cases hge : 0x80000000 ≤ x.toNat
    · have hdiv : x.toNat / 2 ^ 31 = 1 := by omega
      simp [hdiv] at htb
    · omega

public theorem bv32_and_7fffffff_toNat_of_lt {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    (x &&& 0x7FFFFFFF#32).toNat = x.toNat := by
  rw [(bv32_lit_lo31_props hx).1]

public protected theorem bv32_and_7fffffff_of_lt {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    (x &&& 0x7FFFFFFF#32) = x :=
  (bv32_lit_lo31_props hx).1

public protected theorem bv32_msb_zero_of_lt {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    (x &&& 0x80000000#32) = 0#32 :=
  (bv32_lit_lo31_msb0 hx).2.2

public theorem bv32_or_highbit_and_7fffffff {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    ((x ||| 0x80000000#32) &&& 0x7FFFFFFF#32) = x := by
  rw [BitVec.and_or_distrib_right,
    show (0x80000000#32 &&& 0x7FFFFFFF#32 : BitVec 32) = 0#32 from rfl,
    BitVec.or_zero, (bv32_lit_lo31_props hx).1]

public theorem bv32_bit21_or_pres3 (w : BitVec 32) :
    ((w ||| 0x00200000#32) &&& 0x00080000#32) = (w &&& 0x00080000#32) ∧
    ((w ||| 0x00200000#32) &&& 0x00800000#32) = (w &&& 0x00800000#32) ∧
    ((w ||| 0x00200000#32) &&& 0x00400000#32) = (w &&& 0x00400000#32) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [BitVec.and_or_distrib_right] <;>
    simp only [show (0x00200000#32 &&& 0x00080000#32 : BitVec 32) = 0#32 from rfl,
      show (0x00200000#32 &&& 0x00800000#32 : BitVec 32) = 0#32 from rfl,
      show (0x00200000#32 &&& 0x00400000#32 : BitVec 32) = 0#32 from rfl, BitVec.or_zero]

public theorem bv32_bit21_clear_pres3 (w : BitVec 32) :
    ((w &&& ~~~0x00200000#32) &&& 0x00080000#32) = (w &&& 0x00080000#32) ∧
    ((w &&& ~~~0x00200000#32) &&& 0x00800000#32) = (w &&& 0x00800000#32) ∧
    ((w &&& ~~~0x00200000#32) &&& 0x00C80000#32) = (w &&& 0x00C80000#32) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [BitVec.and_assoc] <;> rfl

public theorem bv32_clear_shrk_rsn3 (hdr : BitVec 32) (hng : (hdr &&& 0x00080000#32) = 0#32) :
    let nhdr := hdr &&& ~~~0x00A00000#32
    (nhdr &&& 0x00800000#32) = 0#32 ∧ (nhdr &&& 0x00080000#32) = 0#32 ∧
    (nhdr &&& 0x00880000#32) = 0#32 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.and_assoc, show (~~~0x00A00000#32 &&& 0x00800000#32) = 0#32 from rfl,
      BitVec.and_zero]
  · rw [BitVec.and_assoc, show (~~~0x00A00000#32 &&& 0x00080000#32) = 0x00080000#32 from rfl]
    exact hng
  · rw [BitVec.and_assoc, show (~~~0x00A00000#32 &&& 0x00880000#32) = 0x00080000#32 from rfl]
    exact hng

/-! ## 4. `BitVec 8` Sign-Extension Helpers (`values` domain `{0, 1, 0xFF}`) -/

public theorem bv8_sext32_sgt0_iff {b : BitVec 8} (hb : b = 0#8 ∨ b = 1#8 ∨ b = 0xFF#8) :
    ((0#32 : BitVec 32).slt (b.signExtend 32) = true) ↔ b = 1#8 := by
  rcases hb with rfl | rfl | rfl <;> decide

public theorem bv8_sext32_slt0_iff {b : BitVec 8} (hb : b = 0#8 ∨ b = 1#8 ∨ b = 0xFF#8) :
    ((b.signExtend 32).slt 0#32 = true) ↔ b = 0xFF#8 := by
  rcases hb with rfl | rfl | rfl <;> decide

public theorem bv8_sext32_sge0_iff {b : BitVec 8} (hb : b = 0#8 ∨ b = 1#8 ∨ b = 0xFF#8) :
    ((b.signExtend 32).slt 0#32 = false) ↔ (b = 0#8 ∨ b = 1#8) := by
  rcases hb with rfl | rfl | rfl <;> decide

public theorem bv8_sext32_eq0_iff {b : BitVec 8} (hb : b = 0#8 ∨ b = 1#8 ∨ b = 0xFF#8) :
    b.signExtend 32 = 0#32 ↔ b = 0#8 := by
  rcases hb with rfl | rfl | rfl <;> decide

@[scoped grind =]
public theorem bv8_sext32_eq0_iff_all : ∀ x : BitVec 8, x.signExtend 32 = 0#32 ↔ x = 0#8 := by
  decide

public theorem bv8_sext32_eq0_of_eq0 {x : BitVec 8} (h : x.signExtend 32 = 0#32) : x = 0#8 :=
  (bv8_sext32_eq0_iff_all x).mp h

public theorem bv8_dom_neg_of_not_pos_ne0 {b : BitVec 8} (hb : b = 0#8 ∨ b = 1#8 ∨ b = 0xFF#8)
    (hnp : ¬ ((0#32 : BitVec 32).slt (b.signExtend 32) = true))
    (hnz : b.signExtend 32 ≠ 0#32) : b = 0xFF#8 := by
  rcases hb with rfl | rfl | rfl
  · exact absurd rfl hnz
  · exact absurd (by decide) hnp
  · rfl

public theorem bv8_dom_zero_of_not_pos_neg {b : BitVec 8} (hb : b = 0#8 ∨ b = 1#8 ∨ b = 0xFF#8)
    (hnp : ¬ ((0#32 : BitVec 32).slt (b.signExtend 32) = true))
    (hnn : ¬ ((b.signExtend 32).slt 0#32 = true)) : b = 0#8 := by
  rcases hb with rfl | rfl | rfl
  · rfl
  · exact absurd (by decide) hnp
  · exact absurd (by decide) hnn

public theorem bv8_zext32_zero_iff (a : BitVec 8) :
    a.setWidth 32 = 0#32 ↔ a = 0#8 := by
  revert a; decide

public theorem bv8_and_zext32_zero_iff (a b : BitVec 8) :
    (a.setWidth 32 &&& b.setWidth 32 = 0#32) ↔ (a &&& b = 0#8) := by
  grind [Nat.and_lt_two_pow]

public theorem bv8_or_zext32_trunc8 (a b : BitVec 8) :
    (a.setWidth 32 ||| b.setWidth 32).setWidth 8 = a ||| b := by
  ext i hi; simp [BitVec.getElem_or]

public theorem bv8_and_zext32_trunc8 (a b : BitVec 8) :
    (a.setWidth 32 &&& b.setWidth 32).setWidth 8 = a &&& b := by
  ext i hi; simp [BitVec.getElem_and]

public theorem bv8_and2_eq0_sw {a : BitVec 8}
    (h : BitVec.setWidth 32 a &&& BitVec.setWidth 32 (BitVec.setWidth 8 2#32) =
      BitVec.setWidth 32 (BitVec.setWidth 8 0#32)) :
    (a &&& 2#8) = 0#8 := by
  revert a h; decide

public theorem bv8_and2_ne0_sw {a : BitVec 8}
    (h : ¬ (BitVec.setWidth 32 a &&& BitVec.setWidth 32 (BitVec.setWidth 8 2#32) =
      BitVec.setWidth 32 (BitVec.setWidth 8 0#32))) :
    (a &&& 2#8) ≠ 0#8 := by
  revert a h; decide

public theorem bv8_and8_eq0_sw {a : BitVec 8}
    (h : BitVec.setWidth 32 a &&& BitVec.setWidth 32 (BitVec.setWidth 8 8#32) =
      BitVec.setWidth 32 (BitVec.setWidth 8 0#32)) :
    (a &&& 8#8) = 0#8 := by
  revert a h; decide

public theorem bv8_and8_ne0_sw {a : BitVec 8}
    (h : ¬ (BitVec.setWidth 32 a &&& BitVec.setWidth 32 (BitVec.setWidth 8 8#32) =
      BitVec.setWidth 32 (BitVec.setWidth 8 0#32))) :
    (a &&& 8#8) ≠ 0#8 := by
  revert a h; decide

public theorem bv8_or8_sw (a : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 32 a ||| 8#32) = a ||| 8#8 := by
  revert a; decide

public protected theorem bv8_or8_c0 (a : BitVec 8) :
    (a.setWidth 32 ||| (BitVec.setWidth 8 (8 : BitVec 32)).setWidth 32).setWidth 8 =
      a ||| 8#8 := by
  revert a; decide

public protected theorem bv8_and247_c0 (a : BitVec 8) :
    (a.setWidth 32 &&& (BitVec.setWidth 8 (247 : BitVec 32)).setWidth 32).setWidth 8 =
      a &&& 247#8 := by
  revert a; decide

end LeanQbe.T.Examples.Kissat.Proofs.Common
