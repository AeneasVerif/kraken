/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Std.Base64.EncodeB32

import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas

/-!
# Verified Hare `encoding::base64` & `encoding::base32` Module (`Hare.Std.Base64`)

Implements Hare's RFC 4648 `encoding::base64` (`std` and `url`, padded and raw unpadded) and
`encoding::base32` (`std` and `hex`, padded and raw unpadded) packages in verified Hare Core PHOAS
with branchless constant-time arithmetic, zero `.rodata` lookup tables, parameterized shared core
`.letFn` helpers (`≤ 6` GPR ABI limits), zero `.rodata` LUTs, and zero aborts
(`A := fun _ _ => False`),
compiled via `ClosedModule.toT_ok <= std3`.

Proves exact round-trip and strict RFC 4648 canonicality (rejecting non-canonical trailing pad
bits, invalid lengths `% 4 == 1` / `% 8 ∈ {1, 3, 6}`, and misplaced `'='` padding).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Hare.Std

open LeanQbe.T (Member Tup TRel ModuleOk)
open LeanQbe.T.Frontend.Hare
open LeanQbe.T.Frontend.Hare.Builders
open scoped LeanQbe.T.Frontend.Hare.Notation

local macro "hare_mem" : tactic =>
  `(tactic| (repeat (first | exact .head _ | assumption | apply List.Mem.tail)))

private theorem wp_subSize {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (x y : Val .size) (m : _root_.Mem 64) (hQ : Q (x - y) m) :
    Expr.Wp ρ Q Qret A (.var x -ₕ .var y) m := by
  dsimp only [Expr.Wp, BinOp.wp]
  exact hQ

private theorem wp_cmpSize_const_var {retTy : HareTy} {ρ : _} {Q : Post .bool} {Qret : Post retTy}
    {A : AbortPost} (op : HareCmp) (k x : Val .size) (m : _root_.Mem 64)
    (hQ : Q (HareCmp.evalBits false op k x) m) :
    Expr.Wp ρ Q Qret A (Builders.cmp op (size k) (.var x)) m := by
  dsimp only [Expr.Wp, BinOp.wp]
  exact hQ

private theorem b64Dec_b0 (v0 v1 : UInt8) (hv0 : v0.toNat < 64) (hv1 : v1.toNat < 64) :
    (((v0.toBitVec &&& 0x3f#8) <<< (2#32).toNat) ||| (v1.toBitVec >>> (4#32).toNat)) =
      (UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [show (2#32 : BitVec 32).toNat = 2 by decide,
    show (4#32 : BitVec 32).toNat = 4 by decide,
    show (0x3f#8 : BitVec 8) = BitVec.ofNat 8 63 by decide,
    bv8_pack2_toNat v0 v1 63 2 4 (by decide)
      (by rw [show 63 = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega)
      (by rw [show 2 ^ 4 = 16 by decide, show 2 ^ 2 = 4 by decide]; omega)]
  rw [show 63 = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt hv0, show 2 ^ 2 = 4 by decide, show 2 ^ 4 = 16 by decide]
  change _ = (v0.toNat * 4 + v1.toNat / 16) % 256
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem b64Dec_b1 (v1 v2 : UInt8) (hv2 : v2.toNat < 64) :
    (((v1.toBitVec &&& 15#8) <<< (4#32).toNat) ||| (v2.toBitVec >>> (2#32).toNat)) =
      (UInt8.ofNat ((v1.toNat % 16) * 16 + v2.toNat / 4)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [show (4#32 : BitVec 32).toNat = 4 by decide,
    show (2#32 : BitVec 32).toNat = 2 by decide,
    show (15#8 : BitVec 8) = BitVec.ofNat 8 15 by decide,
    bv8_pack2_toNat v1 v2 15 4 2 (by decide)
      (by rw [show 15 = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega)
      (by rw [show 2 ^ 2 = 4 by decide, show 2 ^ 4 = 16 by decide]; omega)]
  rw [show 15 = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    show 2 ^ 4 = 16 by decide, show 2 ^ 2 = 4 by decide]
  change _ = ((v1.toNat % 16) * 16 + v2.toNat / 4) % 256
  conv => rhs; rw [Nat.mod_eq_of_lt (by omega)]

private theorem b64Dec_b2 (v2 v3 : UInt8) (hv3 : v3.toNat < 64) :
    (((v2.toBitVec &&& 3#8) <<< (6#32).toNat) ||| (v3.toBitVec >>> (0#32).toNat)) =
      (UInt8.ofNat ((v2.toNat % 4) * 64 + v3.toNat)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [show (6#32 : BitVec 32).toNat = 6 by decide,
    show (0#32 : BitVec 32).toNat = 0 by decide,
    show (3#8 : BitVec 8) = BitVec.ofNat 8 3 by decide,
    bv8_pack2_toNat v2 v3 3 6 0 (by decide)
      (by rw [show 3 = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega)
      (by rw [Nat.pow_zero, Nat.div_one, show 2 ^ 6 = 64 by decide]; omega)]
  rw [show 3 = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    show 2 ^ 6 = 64 by decide, show 2 ^ 2 = 4 by decide, Nat.pow_zero, Nat.div_one]
  change _ = ((v2.toNat % 4) * 64 + v3.toNat) % 256
  conv => rhs; rw [Nat.mod_eq_of_lt (by omega)]

private theorem b32Dec_b0 (v0 v1 : UInt8) (hv0 : v0.toNat < 32) (hv1 : v1.toNat < 32) :
    (((v0.toBitVec &&& 31#8) <<< (3#32).toNat) ||| (v1.toBitVec >>> (2#32).toNat)) =
      (UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [show (3#32 : BitVec 32).toNat = 3 by decide,
    show (2#32 : BitVec 32).toNat = 2 by decide,
    show (31#8 : BitVec 8) = BitVec.ofNat 8 31 by decide,
    bv8_pack2_toNat v0 v1 31 3 2 (by decide)
      (by rw [show 31 = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega)
      (by rw [show 2 ^ 2 = 4 by decide, show 2 ^ 3 = 8 by decide]; omega)]
  rw [show 31 = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt hv0, show 2 ^ 3 = 8 by decide, show 2 ^ 2 = 4 by decide]
  change _ = (v0.toNat * 8 + v1.toNat / 4) % 256
  conv => rhs; rw [Nat.mod_eq_of_lt (by omega)]

private theorem b32Dec_b1 (v1 v2 v3 : UInt8) (hv2 : v2.toNat < 32) (hv3 : v3.toNat < 32) :
    ((((v1.toBitVec &&& 3#8) <<< (6#32).toNat) ||| (v2.toBitVec <<< (1#32).toNat)) |||
        (v3.toBitVec >>> (4#32).toNat)) =
      (UInt8.ofNat ((v1.toNat % 4) * 64 + v2.toNat * 2 + v3.toNat / 16)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [show (6#32 : BitVec 32).toNat = 6 by decide,
    show (1#32 : BitVec 32).toNat = 1 by decide,
    show (4#32 : BitVec 32).toNat = 4 by decide,
    show (3#8 : BitVec 8) = BitVec.ofNat 8 3 by decide,
    bv8_pack3_toNat v1 v2 v3 3 6 1 4 (by decide) (by decide) (by decide)
      (by rw [show 3 = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega)
      (by rw [show 2 ^ 1 = 2 by decide, show 2 ^ 6 = 64 by decide]; omega)
      (by rw [show 2 ^ 4 = 16 by decide, show 2 ^ 1 = 2 by decide]; omega)]
  rw [show 3 = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    show 2 ^ 6 = 64 by decide, show 2 ^ 2 = 4 by decide, show 2 ^ 1 = 2 by decide,
    show 2 ^ 4 = 16 by decide]
  change _ = ((v1.toNat % 4) * 64 + v2.toNat * 2 + v3.toNat / 16) % 256
  conv => rhs; rw [Nat.mod_eq_of_lt (by omega)]

private theorem b32Dec_b2 (v3 v4 : UInt8) (hv4 : v4.toNat < 32) :
    (((v3.toBitVec &&& 15#8) <<< (4#32).toNat) ||| (v4.toBitVec >>> (1#32).toNat)) =
      (UInt8.ofNat ((v3.toNat % 16) * 16 + v4.toNat / 2)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [show (4#32 : BitVec 32).toNat = 4 by decide,
    show (1#32 : BitVec 32).toNat = 1 by decide,
    show (15#8 : BitVec 8) = BitVec.ofNat 8 15 by decide,
    bv8_pack2_toNat v3 v4 15 4 1 (by decide)
      (by rw [show 15 = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega)
      (by rw [show 2 ^ 1 = 2 by decide, show 2 ^ 4 = 16 by decide]; omega)]
  rw [show 15 = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    show 2 ^ 4 = 16 by decide, show 2 ^ 1 = 2 by decide]
  change _ = ((v3.toNat % 16) * 16 + v4.toNat / 2) % 256
  conv => rhs; rw [Nat.mod_eq_of_lt (by omega)]

private theorem b32Dec_b3 (v4 v5 v6 : UInt8) (hv5 : v5.toNat < 32) (hv6 : v6.toNat < 32) :
    ((((v4.toBitVec &&& 1#8) <<< (7#32).toNat) ||| (v5.toBitVec <<< (2#32).toNat)) |||
        (v6.toBitVec >>> (3#32).toNat)) =
      (UInt8.ofNat ((v4.toNat % 2) * 128 + v5.toNat * 4 + v6.toNat / 8)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [show (7#32 : BitVec 32).toNat = 7 by decide,
    show (2#32 : BitVec 32).toNat = 2 by decide,
    show (3#32 : BitVec 32).toNat = 3 by decide,
    show (1#8 : BitVec 8) = BitVec.ofNat 8 1 by decide,
    bv8_pack3_toNat v4 v5 v6 1 7 2 3 (by decide) (by decide) (by decide)
      (by rw [show 1 = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega)
      (by rw [show 2 ^ 2 = 4 by decide, show 2 ^ 7 = 128 by decide]; omega)
      (by rw [show 2 ^ 3 = 8 by decide, show 2 ^ 2 = 4 by decide]; omega)]
  rw [show 1 = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    show 2 ^ 7 = 128 by decide, show 2 ^ 1 = 2 by decide, show 2 ^ 2 = 4 by decide,
    show 2 ^ 3 = 8 by decide]
  change _ = ((v4.toNat % 2) * 128 + v5.toNat * 4 + v6.toNat / 8) % 256
  conv => rhs; rw [Nat.mod_eq_of_lt (by omega)]

private theorem b32Dec_b4 (v6 v7 : UInt8) (hv7 : v7.toNat < 32) :
    (((v6.toBitVec &&& 7#8) <<< (5#32).toNat) ||| (v7.toBitVec >>> (0#32).toNat)) =
      (UInt8.ofNat ((v6.toNat % 8) * 32 + v7.toNat)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [show (5#32 : BitVec 32).toNat = 5 by decide,
    show (0#32 : BitVec 32).toNat = 0 by decide,
    show (7#8 : BitVec 8) = BitVec.ofNat 8 7 by decide,
    bv8_pack2_toNat v6 v7 7 5 0 (by decide)
      (by rw [show 7 = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega)
      (by rw [Nat.pow_zero, Nat.div_one, show 2 ^ 5 = 32 by decide]; omega)]
  rw [show 7 = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    show 2 ^ 5 = 32 by decide, show 2 ^ 3 = 8 by decide, Nat.pow_zero, Nat.div_one]
  change _ = ((v6.toNat % 8) * 32 + v7.toNat) % 256
  conv => rhs; rw [Nat.mod_eq_of_lt (by omega)]

private theorem list_take_3_succ {α : Type _} (k : Nat) (l : List α) (hk : 3 * k + 2 < l.length) :
    l.take (3 * (k + 1)) =
      l.take (3 * k) ++ [l[3 * k]'(by omega), l[3 * k + 1]'(by omega), l[3 * k + 2]'hk] := by
  rw [show 3 * (k + 1) = 3 * k + 3 by omega, List.take_add]
  congr 1
  rw [list_drop_eq_cons (3 * k) l (by omega),
    list_drop_eq_cons (3 * k + 1) l (by omega),
    list_drop_eq_cons (3 * k + 2) l hk]
  rfl

private theorem list_take_5_succ {α : Type _} (k : Nat) (l : List α) (hk : 5 * k + 4 < l.length) :
    l.take (5 * (k + 1)) =
      l.take (5 * k) ++
        [l[5 * k]'(by omega), l[5 * k + 1]'(by omega), l[5 * k + 2]'(by omega),
         l[5 * k + 3]'(by omega), l[5 * k + 4]'hk] := by
  rw [show 5 * (k + 1) = 5 * k + 5 by omega, List.take_add]
  congr 1
  rw [list_drop_eq_cons (5 * k) l (by omega),
    list_drop_eq_cons (5 * k + 1) l (by omega),
    list_drop_eq_cons (5 * k + 2) l (by omega),
    list_drop_eq_cons (5 * k + 3) l (by omega),
    list_drop_eq_cons (5 * k + 4) l hk]
  rfl

private theorem b64Dec2_match_elim {isUrl : Bool} {a0 a1 : UInt8} {out : List UInt8}
    (h : (match b64DecodeChar isUrl a0, b64DecodeChar isUrl a1 with
      | some v0, some v1 =>
          if v1.toNat % 16 == 0 then some [UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16)] else none
      | _, _ => none) = some out) :
    ∃ v0 v1, b64DecodeChar isUrl a0 = some v0 ∧ b64DecodeChar isUrl a1 = some v1 ∧
      out = [UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16)] := by
  cases h0 : b64DecodeChar isUrl a0 with
  | none => rw [h0] at h; dsimp only at h; cases h
  | some v0 =>
    cases h1 : b64DecodeChar isUrl a1 with
    | none => rw [h0, h1] at h; dsimp only at h; cases h
    | some v1 =>
      rw [h0, h1] at h; dsimp only at h
      cases hc : (v1.toNat % 16 == 0)
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [hc, ↓reduceIte] at h; cases h; exact ⟨v0, v1, rfl, rfl, rfl⟩

private theorem b64Dec3_match_elim {isUrl : Bool} {a0 a1 a2 : UInt8} {out : List UInt8}
    (h : (match b64DecodeChar isUrl a0, b64DecodeChar isUrl a1, b64DecodeChar isUrl a2 with
      | some v0, some v1, some v2 =>
          if v2.toNat % 4 == 0 then
            some [UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16),
                  UInt8.ofNat ((v1.toNat % 16) * 16 + v2.toNat / 4)]
          else none
      | _, _, _ => none) = some out) :
    ∃ v0 v1 v2, b64DecodeChar isUrl a0 = some v0 ∧ b64DecodeChar isUrl a1 = some v1 ∧
      b64DecodeChar isUrl a2 = some v2 ∧
      out = [UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16),
             UInt8.ofNat ((v1.toNat % 16) * 16 + v2.toNat / 4)] := by
  cases h0 : b64DecodeChar isUrl a0 with
  | none => rw [h0] at h; dsimp only at h; cases h
  | some v0 =>
    cases h1 : b64DecodeChar isUrl a1 with
    | none => rw [h0, h1] at h; dsimp only at h; cases h
    | some v1 =>
      cases h2 : b64DecodeChar isUrl a2 with
      | none => rw [h0, h1, h2] at h; dsimp only at h; cases h
      | some v2 =>
        rw [h0, h1, h2] at h; dsimp only at h
        cases hc : (v2.toNat % 4 == 0)
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
        · simp only [hc, ↓reduceIte] at h; cases h; exact ⟨v0, v1, v2, rfl, rfl, rfl, rfl⟩

private theorem b64Dec4_match_elim {isUrl : Bool} {a0 a1 a2 a3 : UInt8} {out : List UInt8}
    (h : (match b64DecodeChar isUrl a0, b64DecodeChar isUrl a1,
        b64DecodeChar isUrl a2, b64DecodeChar isUrl a3 with
      | some v0, some v1, some v2, some v3 =>
          some [UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16),
                UInt8.ofNat ((v1.toNat % 16) * 16 + v2.toNat / 4),
                UInt8.ofNat ((v2.toNat % 4) * 64 + v3.toNat)]
      | _, _, _, _ => none) = some out) :
    ∃ v0 v1 v2 v3, b64DecodeChar isUrl a0 = some v0 ∧ b64DecodeChar isUrl a1 = some v1 ∧
      b64DecodeChar isUrl a2 = some v2 ∧ b64DecodeChar isUrl a3 = some v3 ∧
      out = [UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16),
             UInt8.ofNat ((v1.toNat % 16) * 16 + v2.toNat / 4),
             UInt8.ofNat ((v2.toNat % 4) * 64 + v3.toNat)] := by
  cases h0 : b64DecodeChar isUrl a0 with
  | none => rw [h0] at h; dsimp only at h; cases h
  | some v0 =>
    cases h1 : b64DecodeChar isUrl a1 with
    | none => rw [h0, h1] at h; dsimp only at h; cases h
    | some v1 =>
      cases h2 : b64DecodeChar isUrl a2 with
      | none => rw [h0, h1, h2] at h; dsimp only at h; cases h
      | some v2 =>
        cases h3 : b64DecodeChar isUrl a3 with
        | none => rw [h0, h1, h2, h3] at h; dsimp only at h; cases h
        | some v3 =>
          rw [h0, h1, h2, h3] at h; dsimp only at h
          cases h; exact ⟨v0, v1, v2, v3, rfl, rfl, rfl, rfl, rfl⟩

private theorem b32Dec1_some_elim {isHex : Bool} {a0 a1 : UInt8} {out : List UInt8}
    (h : b32Dec1 isHex a0 a1 = some out) :
    ∃ v0 v1, b32DecodeChar isHex a0 = some v0 ∧ b32DecodeChar isHex a1 = some v1 ∧
      out = [UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4)] := by
  dsimp only [b32Dec1] at h
  cases h0 : b32DecodeChar isHex a0 with
  | none => rw [h0] at h; dsimp only at h; cases h
  | some v0 =>
    cases h1 : b32DecodeChar isHex a1 with
    | none => rw [h0, h1] at h; dsimp only at h; cases h
    | some v1 =>
      rw [h0, h1] at h; dsimp only at h
      cases hc : (v1.toNat % 4 == 0)
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [hc, ↓reduceIte] at h; cases h; exact ⟨v0, v1, rfl, rfl, rfl⟩

private theorem b32Dec2_some_elim {isHex : Bool} {a0 a1 a2 a3 : UInt8} {out : List UInt8}
    (h : b32Dec2 isHex a0 a1 a2 a3 = some out) :
    ∃ v0 v1 v2 v3, b32DecodeChar isHex a0 = some v0 ∧ b32DecodeChar isHex a1 = some v1 ∧
      b32DecodeChar isHex a2 = some v2 ∧ b32DecodeChar isHex a3 = some v3 ∧
      out = [UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4),
             UInt8.ofNat ((v1.toNat % 4) * 64 + v2.toNat * 2 + v3.toNat / 16)] := by
  dsimp only [b32Dec2] at h
  cases h0 : b32DecodeChar isHex a0 with
  | none => rw [h0] at h; dsimp only at h; cases h
  | some v0 =>
    cases h1 : b32DecodeChar isHex a1 with
    | none => rw [h0, h1] at h; dsimp only at h; cases h
    | some v1 =>
      cases h2 : b32DecodeChar isHex a2 with
      | none => rw [h0, h1, h2] at h; dsimp only at h; cases h
      | some v2 =>
        cases h3 : b32DecodeChar isHex a3 with
        | none => rw [h0, h1, h2, h3] at h; dsimp only at h; cases h
        | some v3 =>
          rw [h0, h1, h2, h3] at h; dsimp only at h
          cases hc : (v3.toNat % 16 == 0)
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
          · simp only [hc, ↓reduceIte] at h; cases h
            exact ⟨v0, v1, v2, v3, rfl, rfl, rfl, rfl, rfl⟩

private theorem b32Dec3_some_elim {isHex : Bool} {a0 a1 a2 a3 a4 : UInt8} {out : List UInt8}
    (h : b32Dec3 isHex a0 a1 a2 a3 a4 = some out) :
    ∃ v0 v1 v2 v3 v4, b32DecodeChar isHex a0 = some v0 ∧ b32DecodeChar isHex a1 = some v1 ∧
      b32DecodeChar isHex a2 = some v2 ∧ b32DecodeChar isHex a3 = some v3 ∧
      b32DecodeChar isHex a4 = some v4 ∧
      out = [UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4),
             UInt8.ofNat ((v1.toNat % 4) * 64 + v2.toNat * 2 + v3.toNat / 16),
             UInt8.ofNat ((v3.toNat % 16) * 16 + v4.toNat / 2)] := by
  dsimp only [b32Dec3] at h
  cases h0 : b32DecodeChar isHex a0 with
  | none => rw [h0] at h; dsimp only at h; cases h
  | some v0 =>
    cases h1 : b32DecodeChar isHex a1 with
    | none => rw [h0, h1] at h; dsimp only at h; cases h
    | some v1 =>
      cases h2 : b32DecodeChar isHex a2 with
      | none => rw [h0, h1, h2] at h; dsimp only at h; cases h
      | some v2 =>
        cases h3 : b32DecodeChar isHex a3 with
        | none => rw [h0, h1, h2, h3] at h; dsimp only at h; cases h
        | some v3 =>
          cases h4 : b32DecodeChar isHex a4 with
          | none => rw [h0, h1, h2, h3, h4] at h; dsimp only at h; cases h
          | some v4 =>
            rw [h0, h1, h2, h3, h4] at h; dsimp only at h
            cases hc : (v4.toNat % 2 == 0)
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
            · simp only [hc, ↓reduceIte] at h; cases h
              exact ⟨v0, v1, v2, v3, v4, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem b32Dec4_some_elim {isHex : Bool} {a0 a1 a2 a3 a4 a5 a6 : UInt8}
    {out : List UInt8} (h : b32Dec4 isHex a0 a1 a2 a3 a4 a5 a6 = some out) :
    ∃ v0 v1 v2 v3 v4 v5 v6, b32DecodeChar isHex a0 = some v0 ∧ b32DecodeChar isHex a1 = some v1 ∧
      b32DecodeChar isHex a2 = some v2 ∧ b32DecodeChar isHex a3 = some v3 ∧
      b32DecodeChar isHex a4 = some v4 ∧ b32DecodeChar isHex a5 = some v5 ∧
      b32DecodeChar isHex a6 = some v6 ∧
      out = [UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4),
             UInt8.ofNat ((v1.toNat % 4) * 64 + v2.toNat * 2 + v3.toNat / 16),
             UInt8.ofNat ((v3.toNat % 16) * 16 + v4.toNat / 2),
             UInt8.ofNat ((v4.toNat % 2) * 128 + v5.toNat * 4 + v6.toNat / 8)] := by
  dsimp only [b32Dec4] at h
  cases h0 : b32DecodeChar isHex a0 with
  | none => rw [h0] at h; dsimp only at h; cases h
  | some v0 =>
    cases h1 : b32DecodeChar isHex a1 with
    | none => rw [h0, h1] at h; dsimp only at h; cases h
    | some v1 =>
      cases h2 : b32DecodeChar isHex a2 with
      | none => rw [h0, h1, h2] at h; dsimp only at h; cases h
      | some v2 =>
        cases h3 : b32DecodeChar isHex a3 with
        | none => rw [h0, h1, h2, h3] at h; dsimp only at h; cases h
        | some v3 =>
          cases h4 : b32DecodeChar isHex a4 with
          | none => rw [h0, h1, h2, h3, h4] at h; dsimp only at h; cases h
          | some v4 =>
            cases h5 : b32DecodeChar isHex a5 with
            | none => rw [h0, h1, h2, h3, h4, h5] at h; dsimp only at h; cases h
            | some v5 =>
              cases h6 : b32DecodeChar isHex a6 with
              | none => rw [h0, h1, h2, h3, h4, h5, h6] at h; dsimp only at h; cases h
              | some v6 =>
                rw [h0, h1, h2, h3, h4, h5, h6] at h; dsimp only at h
                cases hc : (v6.toNat % 8 == 0)
                · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
                · simp only [hc, ↓reduceIte] at h; cases h
                  exact ⟨v0, v1, v2, v3, v4, v5, v6, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem b32Oct_match_elim {isHex : Bool} {a0 a1 a2 a3 a4 a5 a6 a7 : UInt8}
    {out : List UInt8}
    (h : (match b32DecodeChar isHex a0, b32DecodeChar isHex a1, b32DecodeChar isHex a2,
        b32DecodeChar isHex a3, b32DecodeChar isHex a4, b32DecodeChar isHex a5,
        b32DecodeChar isHex a6, b32DecodeChar isHex a7 with
      | some v0, some v1, some v2, some v3, some v4, some v5, some v6, some v7 =>
          some [UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4),
                UInt8.ofNat ((v1.toNat % 4) * 64 + v2.toNat * 2 + v3.toNat / 16),
                UInt8.ofNat ((v3.toNat % 16) * 16 + v4.toNat / 2),
                UInt8.ofNat ((v4.toNat % 2) * 128 + v5.toNat * 4 + v6.toNat / 8),
                UInt8.ofNat ((v6.toNat % 8) * 32 + v7.toNat)]
      | _, _, _, _, _, _, _, _ => none) = some out) :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7,
      b32DecodeChar isHex a0 = some v0 ∧ b32DecodeChar isHex a1 = some v1 ∧
      b32DecodeChar isHex a2 = some v2 ∧ b32DecodeChar isHex a3 = some v3 ∧
      b32DecodeChar isHex a4 = some v4 ∧ b32DecodeChar isHex a5 = some v5 ∧
      b32DecodeChar isHex a6 = some v6 ∧ b32DecodeChar isHex a7 = some v7 ∧
      out = [UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4),
             UInt8.ofNat ((v1.toNat % 4) * 64 + v2.toNat * 2 + v3.toNat / 16),
             UInt8.ofNat ((v3.toNat % 16) * 16 + v4.toNat / 2),
             UInt8.ofNat ((v4.toNat % 2) * 128 + v5.toNat * 4 + v6.toNat / 8),
             UInt8.ofNat ((v6.toNat % 8) * 32 + v7.toNat)] := by
  cases h0 : b32DecodeChar isHex a0 with
  | none => rw [h0] at h; dsimp only at h; cases h
  | some v0 =>
    cases h1 : b32DecodeChar isHex a1 with
    | none => rw [h0, h1] at h; dsimp only at h; cases h
    | some v1 =>
      cases h2 : b32DecodeChar isHex a2 with
      | none => rw [h0, h1, h2] at h; dsimp only at h; cases h
      | some v2 =>
        cases h3 : b32DecodeChar isHex a3 with
        | none => rw [h0, h1, h2, h3] at h; dsimp only at h; cases h
        | some v3 =>
          cases h4 : b32DecodeChar isHex a4 with
          | none => rw [h0, h1, h2, h3, h4] at h; dsimp only at h; cases h
          | some v4 =>
            cases h5 : b32DecodeChar isHex a5 with
            | none => rw [h0, h1, h2, h3, h4, h5] at h; dsimp only at h; cases h
            | some v5 =>
              cases h6 : b32DecodeChar isHex a6 with
              | none => rw [h0, h1, h2, h3, h4, h5, h6] at h; dsimp only at h; cases h
              | some v6 =>
                cases h7 : b32DecodeChar isHex a7 with
                | none => rw [h0, h1, h2, h3, h4, h5, h6, h7] at h; dsimp only at h; cases h
                | some v7 =>
                  rw [h0, h1, h2, h3, h4, h5, h6, h7] at h; dsimp only at h
                  cases h; exact ⟨v0, v1, v2, v3, v4, v5, v6, v7,
                    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem b64DecodeBytes_ne_nil_lt (isUrl usePad : Bool) :
    ∀ s out : List UInt8, s ≠ [] → b64DecodeBytes isUrl usePad s = some out →
      0 < out.length ∧ out.length < s.length
  | [], _, hne, _ => absurd rfl hne
  | [_], _, _, h => by dsimp only [b64DecodeBytes] at h; cases h
  | [a0, a1], out, _, h => by
      dsimp only [b64DecodeBytes] at h
      cases hU : usePad
      · simp only [hU, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, _, _, _, rfl⟩ := b64Dec2_match_elim h
        simp only [List.length_cons, List.length_nil]; omega
      · simp only [hU, ↓reduceIte] at h; cases h
  | [a0, a1, a2], out, _, h => by
      dsimp only [b64DecodeBytes] at h
      cases hU : usePad
      · simp only [hU, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, _, _, _, _, _, rfl⟩ := b64Dec3_match_elim h
        simp only [List.length_cons, List.length_nil]; omega
      · simp only [hU, ↓reduceIte] at h; cases h
  | a0 :: a1 :: a2 :: a3 :: rest, out, _, h => by
      dsimp only [b64DecodeBytes] at h
      cases hcond : rest.isEmpty && usePad
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
        cases h0 : b64DecodeChar isUrl a0 with
        | none => rw [h0] at h; dsimp only at h; cases h
        | some v0 =>
          cases h1 : b64DecodeChar isUrl a1 with
          | none => rw [h0, h1] at h; dsimp only at h; cases h
          | some v1 =>
            cases h2 : b64DecodeChar isUrl a2 with
            | none => rw [h0, h1, h2] at h; dsimp only at h; cases h
            | some v2 =>
              cases h3 : b64DecodeChar isUrl a3 with
              | none => rw [h0, h1, h2, h3] at h; dsimp only at h; cases h
              | some v3 =>
                cases hr : b64DecodeBytes isUrl usePad rest with
                | none => rw [h0, h1, h2, h3, hr] at h; dsimp only at h; cases h
                | some tl =>
                  rw [h0, h1, h2, h3, hr] at h; dsimp only at h; cases h
                  cases rest with
                  | nil =>
                    have htl : tl = [] := by cases hr; rfl
                    subst htl; simp only [List.length_cons, List.length_nil]; omega
                  | cons x xs =>
                    have ih := b64DecodeBytes_ne_nil_lt isUrl usePad (x :: xs) tl
                      (List.cons_ne_nil _ _) hr
                    simp only [List.length_cons] at ih ⊢; omega
      · simp only [hcond, ↓reduceIte] at h
        cases hp2 : (a2 == 61 && a3 == 61)
        · simp only [hp2, Bool.false_eq_true, ↓reduceIte] at h
          cases hp1 : (a2 != 61 && a3 == 61)
          · simp only [hp1, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := b64Dec4_match_elim h
            simp only [List.length_cons, List.length_nil]; omega
          · simp only [hp1, ↓reduceIte] at h
            obtain ⟨_, _, _, _, _, _, rfl⟩ := b64Dec3_match_elim h
            simp only [List.length_cons, List.length_nil]; omega
        · simp only [hp2, ↓reduceIte] at h
          obtain ⟨_, _, _, _, rfl⟩ := b64Dec2_match_elim h
          simp only [List.length_cons, List.length_nil]; omega

private theorem b32DecodeBytes_ne_nil_lt (isHex usePad : Bool) :
    ∀ s out : List UInt8, s ≠ [] → b32DecodeBytes isHex usePad s = some out →
      0 < out.length ∧ out.length < s.length
  | [], _, hne, _ => absurd rfl hne
  | [_], _, _, h | [_, _, _], _, _, h | [_, _, _, _, _, _], _, _, h => by
      dsimp only [b32DecodeBytes] at h; cases h
  | [a0, a1], out, _, h => by
      dsimp only [b32DecodeBytes] at h
      cases hU : usePad
      · simp only [hU, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, _, _, _, rfl⟩ := b32Dec1_some_elim h
        simp only [List.length_cons, List.length_nil]; omega
      · simp only [hU, ↓reduceIte] at h; cases h
  | [a0, a1, a2, a3], out, _, h => by
      dsimp only [b32DecodeBytes] at h
      cases hU : usePad
      · simp only [hU, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := b32Dec2_some_elim h
        simp only [List.length_cons, List.length_nil]; omega
      · simp only [hU, ↓reduceIte] at h; cases h
  | [a0, a1, a2, a3, a4], out, _, h => by
      dsimp only [b32DecodeBytes] at h
      cases hU : usePad
      · simp only [hU, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := b32Dec3_some_elim h
        simp only [List.length_cons, List.length_nil]; omega
      · simp only [hU, ↓reduceIte] at h; cases h
  | [a0, a1, a2, a3, a4, a5, a6], out, _, h => by
      dsimp only [b32DecodeBytes] at h
      cases hU : usePad
      · simp only [hU, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := b32Dec4_some_elim h
        simp only [List.length_cons, List.length_nil]; omega
      · simp only [hU, ↓reduceIte] at h; cases h
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest, out, _, h => by
      dsimp only [b32DecodeBytes] at h
      cases hcond : rest.isEmpty && usePad
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
        cases h0 : b32DecodeChar isHex a0 with
        | none => rw [h0] at h; dsimp only at h; cases h
        | some v0 =>
          cases h1 : b32DecodeChar isHex a1 with
          | none => rw [h0, h1] at h; dsimp only at h; cases h
          | some v1 =>
            cases h2 : b32DecodeChar isHex a2 with
            | none => rw [h0, h1, h2] at h; dsimp only at h; cases h
            | some v2 =>
              cases h3 : b32DecodeChar isHex a3 with
              | none => rw [h0, h1, h2, h3] at h; dsimp only at h; cases h
              | some v3 =>
                cases h4 : b32DecodeChar isHex a4 with
                | none => rw [h0, h1, h2, h3, h4] at h; dsimp only at h; cases h
                | some v4 =>
                  cases h5 : b32DecodeChar isHex a5 with
                  | none => rw [h0, h1, h2, h3, h4, h5] at h; dsimp only at h; cases h
                  | some v5 =>
                    cases h6 : b32DecodeChar isHex a6 with
                    | none => rw [h0, h1, h2, h3, h4, h5, h6] at h; dsimp only at h; cases h
                    | some v6 =>
                      cases h7 : b32DecodeChar isHex a7 with
                      | none =>
                        rw [h0, h1, h2, h3, h4, h5, h6, h7] at h; dsimp only at h; cases h
                      | some v7 =>
                        cases hr : b32DecodeBytes isHex usePad rest with
                        | none =>
                          rw [h0, h1, h2, h3, h4, h5, h6, h7, hr] at h; dsimp only at h; cases h
                        | some tl =>
                          rw [h0, h1, h2, h3, h4, h5, h6, h7, hr] at h; dsimp only at h; cases h
                          cases rest with
                          | nil =>
                            have htl : tl = [] := by cases hr; rfl
                            subst htl; simp only [List.length_cons, List.length_nil]; omega
                          | cons x xs =>
                            have ih := b32DecodeBytes_ne_nil_lt isHex usePad (x :: xs) tl
                              (List.cons_ne_nil _ _) hr
                            simp only [List.length_cons] at ih ⊢; omega
      · simp only [hcond, ↓reduceIte] at h
        cases hp1 : (a2 == 61 && a3 == 61 && a4 == 61 && a5 == 61 && a6 == 61 && a7 == 61)
        · simp only [hp1, Bool.false_eq_true, ↓reduceIte] at h
          cases hp2 : (a2 != 61 && a3 != 61 && a4 == 61 && a5 == 61 && a6 == 61 && a7 == 61)
          · simp only [hp2, Bool.false_eq_true, ↓reduceIte] at h
            cases hp3 : (a2 != 61 && a3 != 61 && a4 != 61 && a5 == 61 && a6 == 61 && a7 == 61)
            · simp only [hp3, Bool.false_eq_true, ↓reduceIte] at h
              cases hp4 :
                  (a2 != 61 && a3 != 61 && a4 != 61 && a5 != 61 && a6 != 61 && a7 == 61)
              · simp only [hp4, Bool.false_eq_true, ↓reduceIte] at h
                obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := b32Oct_match_elim h
                simp only [List.length_cons, List.length_nil]; omega
              · simp only [hp4, ↓reduceIte] at h
                obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := b32Dec4_some_elim h
                simp only [List.length_cons, List.length_nil]; omega
            · simp only [hp3, ↓reduceIte] at h
              obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := b32Dec3_some_elim h
              simp only [List.length_cons, List.length_nil]; omega
          · simp only [hp2, ↓reduceIte] at h
            obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := b32Dec2_some_elim h
            simp only [List.length_cons, List.length_nil]; omega
        · simp only [hp1, ↓reduceIte] at h
          obtain ⟨_, _, _, _, rfl⟩ := b32Dec1_some_elim h
          simp only [List.length_cons, List.length_nil]; omega

local macro "lt_c" : tactic => `(tactic| (simp only [List.length_cons]; omega))

private def b64SufShape (isUrl : Bool) (t suf : List UInt8) : Prop :=
  suf = [] ∨
  ∃ h0 : 0 < t.length, ∃ h1 : 1 < t.length, ∃ v0 v1,
    b64DecodeChar isUrl (t[0]'h0) = some v0 ∧
    b64DecodeChar isUrl (t[1]'h1) = some v1 ∧
    let b0 := UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16);
    (suf = [b0] ∨
      ∃ h2 : 2 < t.length, ∃ v2, b64DecodeChar isUrl (t[2]'h2) = some v2 ∧
        let b1 := UInt8.ofNat ((v1.toNat % 16) * 16 + v2.toNat / 4);
        (suf = [b0, b1] ∨
          ∃ h3 : 3 < t.length, ∃ v3, b64DecodeChar isUrl (t[3]'h3) = some v3 ∧
            let b2 := UInt8.ofNat ((v2.toNat % 4) * 64 + v3.toNat);
            suf = [b0, b1, b2]))

private theorem b64DecodeBytes_suf_shape (isUrl usePad : Bool) (t suf : List UInt8)
    (ht : if usePad then t.length = 4 else t.length = 0 ∨ t.length = 2 ∨ t.length = 3)
    (h : b64DecodeBytes isUrl usePad t = some suf) :
    b64SufShape isUrl t suf := by
  cases hU : usePad
  · simp only [hU, Bool.false_eq_true, ↓reduceIte] at ht
    rcases ht with ht0 | ht2 | ht3
    · have := List.eq_nil_of_length_eq_zero ht0; subst this
      dsimp only [b64DecodeBytes] at h; cases h; exact Or.inl rfl
    · rcases t with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _⟩⟩⟩ <;>
        first | (exfalso; simp only [List.length_nil, List.length_cons] at ht2; omega) | skip
      rw [hU] at h; dsimp only [b64DecodeBytes] at h
      obtain ⟨v0, v1, hv0, hv1, rfl⟩ := b64Dec2_match_elim h
      right; exact ⟨by lt_c, by lt_c, v0, v1, hv0, hv1, Or.inl rfl⟩
    · rcases t with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _⟩⟩⟩⟩ <;>
        first | (exfalso; simp only [List.length_nil, List.length_cons] at ht3; omega) | skip
      rw [hU] at h; dsimp only [b64DecodeBytes] at h
      obtain ⟨v0, v1, v2, hv0, hv1, hv2, rfl⟩ := b64Dec3_match_elim h
      right; exact ⟨by lt_c, by lt_c, v0, v1, hv0, hv1,
        Or.inr ⟨by lt_c, v2, hv2, Or.inl rfl⟩⟩
  · simp only [hU, ↓reduceIte] at ht
    rcases t with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;>
      first | (exfalso; simp only [List.length_nil, List.length_cons] at ht; omega) | skip
    rw [hU] at h; dsimp only [b64DecodeBytes, List.isEmpty] at h
    simp only [Bool.true_and, ↓reduceIte] at h
    cases hp2 : (a2 == 61 && a3 == 61)
    · simp only [hp2, Bool.false_eq_true, ↓reduceIte] at h
      cases hp1 : (a2 != 61 && a3 == 61)
      · simp only [hp1, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨v0, v1, v2, v3, hv0, hv1, hv2, hv3, rfl⟩ := b64Dec4_match_elim h
        right; exact ⟨by lt_c, by lt_c, v0, v1, hv0, hv1,
          Or.inr ⟨by lt_c, v2, hv2, Or.inr ⟨by lt_c, v3, hv3, rfl⟩⟩⟩
      · simp only [hp1, ↓reduceIte] at h
        obtain ⟨v0, v1, v2, hv0, hv1, hv2, rfl⟩ := b64Dec3_match_elim h
        right; exact ⟨by lt_c, by lt_c, v0, v1, hv0, hv1,
          Or.inr ⟨by lt_c, v2, hv2, Or.inl rfl⟩⟩
    · simp only [hp2, ↓reduceIte] at h
      obtain ⟨v0, v1, hv0, hv1, rfl⟩ := b64Dec2_match_elim h
      right; exact ⟨by lt_c, by lt_c, v0, v1, hv0, hv1, Or.inl rfl⟩

private theorem b64DecodeBytes_decompose (isUrl usePad : Bool) (s out : List UInt8)
    (hne : s ≠ []) (h : b64DecodeBytes isUrl usePad s = some out) :
    let q := if usePad then s.length / 4 - 1 else s.length / 4
    ∃ full suf,
      b64DecodeFull isUrl q s = some full ∧
      b64DecodeBytes isUrl usePad (s.drop (4 * q)) = some suf ∧
      out = full ++ suf ∧
      full.length = 3 * q ∧
      b64SufShape isUrl (s.drop (4 * q)) suf := by
  have hv : if usePad then s.length % 4 = 0 else s.length % 4 ≠ 1 := by
    by_cases hbad : (if usePad then s.length % 4 ≠ 0 else s.length % 4 = 1)
    · have := b64DecodeBytes_badLen isUrl usePad s hne hbad; rw [this] at h; cases h
    · cases hU : usePad <;> simp only [hU, Bool.false_eq_true, ↓reduceIte] at hbad ⊢ <;> omega
  have hsp := b64DecodeBytes_split isUrl usePad s hne hv
  dsimp only at hsp
  rw [h] at hsp
  cases hf : b64DecodeFull isUrl (if usePad then s.length / 4 - 1 else s.length / 4) s
  · rw [hf] at hsp; cases hsp
  · cases hsuf : b64DecodeBytes isUrl usePad
        (s.drop (4 * (if usePad then s.length / 4 - 1 else s.length / 4)))
    · rw [hf, hsuf] at hsp; cases hsp
    · next full suf =>
        rw [hf, hsuf] at hsp; simp only [Option.some.injEq] at hsp
        have hlenF := b64DecodeFull_length isUrl _ s full hf
        have hdt : if usePad then
            (s.drop (4 * (if usePad then s.length / 4 - 1 else s.length / 4))).length = 4
            else
            (s.drop (4 * (if usePad then s.length / 4 - 1 else s.length / 4))).length = 0 ∨
            (s.drop (4 * (if usePad then s.length / 4 - 1 else s.length / 4))).length = 2 ∨
            (s.drop (4 * (if usePad then s.length / 4 - 1 else s.length / 4))).length = 3 := by
          have hpos : 0 < s.length := by
            cases s with | nil => exact absurd rfl hne | cons _ _ => exact Nat.zero_lt_succ _
          cases hU : usePad <;>
            simp only [hU, Bool.false_eq_true, ↓reduceIte, List.length_drop] at hv ⊢ <;> omega
        exact ⟨full, suf, hf, hsuf, hsp, hlenF,
          b64DecodeBytes_suf_shape isUrl usePad _ suf hdt hsuf⟩

private def b32SufShape (isHex : Bool) (t suf : List UInt8) : Prop :=
  suf = [] ∨
  ∃ h0 : 0 < t.length, ∃ h1 : 1 < t.length, ∃ v0 v1,
    b32DecodeChar isHex (t[0]'h0) = some v0 ∧
    b32DecodeChar isHex (t[1]'h1) = some v1 ∧
    let b0 := UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4);
    (suf = [b0] ∨
      ∃ h2 : 2 < t.length, ∃ h3 : 3 < t.length, ∃ v2 v3,
        b32DecodeChar isHex (t[2]'h2) = some v2 ∧
        b32DecodeChar isHex (t[3]'h3) = some v3 ∧
        let b1 := UInt8.ofNat ((v1.toNat % 4) * 64 + v2.toNat * 2 + v3.toNat / 16);
        (suf = [b0, b1] ∨
          ∃ h4 : 4 < t.length, ∃ v4,
            b32DecodeChar isHex (t[4]'h4) = some v4 ∧
            let b2 := UInt8.ofNat ((v3.toNat % 16) * 16 + v4.toNat / 2);
            (suf = [b0, b1, b2] ∨
              ∃ h5 : 5 < t.length, ∃ h6 : 6 < t.length, ∃ v5 v6,
                b32DecodeChar isHex (t[5]'h5) = some v5 ∧
                b32DecodeChar isHex (t[6]'h6) = some v6 ∧
                let b3 := UInt8.ofNat ((v4.toNat % 2) * 128 + v5.toNat * 4 + v6.toNat / 8);
                (suf = [b0, b1, b2, b3] ∨
                  ∃ h7 : 7 < t.length, ∃ v7,
                    b32DecodeChar isHex (t[7]'h7) = some v7 ∧
                    let b4 := UInt8.ofNat ((v6.toNat % 8) * 32 + v7.toNat);
                    suf = [b0, b1, b2, b3, b4]))))

private theorem b32DecodeBytes_suf_shape (isHex usePad : Bool) (t suf : List UInt8)
    (ht : if usePad then t.length = 8
      else t.length = 0 ∨ t.length = 2 ∨ t.length = 4 ∨ t.length = 5 ∨ t.length = 7)
    (h : b32DecodeBytes isHex usePad t = some suf) :
    b32SufShape isHex t suf := by
  cases hU : usePad
  · simp only [hU, Bool.false_eq_true, ↓reduceIte] at ht
    rcases ht with ht0 | ht2 | ht4 | ht5 | ht7
    · have := List.eq_nil_of_length_eq_zero ht0; subst this
      dsimp only [b32DecodeBytes] at h; cases h; exact Or.inl rfl
    · rcases t with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;>
        first | (exfalso; simp only [List.length_nil, List.length_cons] at ht2; omega) | skip
      rw [hU] at h; dsimp only [b32DecodeBytes] at h
      obtain ⟨v0, v1, hv0, hv1, rfl⟩ := b32Dec1_some_elim h
      right; exact ⟨by lt_c, by lt_c, v0, v1, hv0, hv1, Or.inl rfl⟩
    · rcases t with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;>
        first | (exfalso; simp only [List.length_nil, List.length_cons] at ht4; omega) | skip
      rw [hU] at h; dsimp only [b32DecodeBytes] at h
      obtain ⟨v0, v1, v2, v3, hv0, hv1, hv2, hv3, rfl⟩ := b32Dec2_some_elim h
      right; exact ⟨by lt_c, by lt_c, v0, v1, hv0, hv1,
        Or.inr ⟨by lt_c, by lt_c, v2, v3, hv2, hv3, Or.inl rfl⟩⟩
    · rcases t with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | _⟩⟩⟩⟩⟩ <;>
        first | (exfalso; simp only [List.length_nil, List.length_cons] at ht5; omega) | skip
      rw [hU] at h; dsimp only [b32DecodeBytes] at h
      obtain ⟨v0, v1, v2, v3, v4, hv0, hv1, hv2, hv3, hv4, rfl⟩ := b32Dec3_some_elim h
      right; exact ⟨by lt_c, by lt_c, v0, v1, hv0, hv1,
        Or.inr ⟨by lt_c, by lt_c, v2, v3, hv2, hv3,
          Or.inr ⟨by lt_c, v4, hv4, Or.inl rfl⟩⟩⟩
    · rcases t with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | _⟩⟩⟩⟩⟩⟩⟩
        <;> first | (exfalso; simp only [List.length_nil, List.length_cons] at ht7; omega) | skip
      rw [hU] at h; dsimp only [b32DecodeBytes] at h
      obtain ⟨v0, v1, v2, v3, v4, v5, v6, hv0, hv1, hv2, hv3, hv4, hv5, hv6, rfl⟩ :=
        b32Dec4_some_elim h
      right; exact ⟨by lt_c, by lt_c, v0, v1, hv0, hv1,
        Or.inr ⟨by lt_c, by lt_c, v2, v3, hv2, hv3,
          Or.inr ⟨by lt_c, v4, hv4,
            Or.inr ⟨by lt_c, by lt_c, v5, v6, hv5, hv6, Or.inl rfl⟩⟩⟩⟩
  · simp only [hU, ↓reduceIte] at ht
    rcases t with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2,
      _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      first | (exfalso; simp only [List.length_nil, List.length_cons] at ht; omega) | skip
    rw [hU] at h; dsimp only [b32DecodeBytes, List.isEmpty] at h
    simp only [Bool.true_and, ↓reduceIte] at h
    cases hp1 : (a2 == 61 && a3 == 61 && a4 == 61 && a5 == 61 && a6 == 61 && a7 == 61)
    · simp only [hp1, Bool.false_eq_true, ↓reduceIte] at h
      cases hp2 : (a2 != 61 && a3 != 61 && a4 == 61 && a5 == 61 && a6 == 61 && a7 == 61)
      · simp only [hp2, Bool.false_eq_true, ↓reduceIte] at h
        cases hp3 : (a2 != 61 && a3 != 61 && a4 != 61 && a5 == 61 && a6 == 61 && a7 == 61)
        · simp only [hp3, Bool.false_eq_true, ↓reduceIte] at h
          cases hp4 :
              (a2 != 61 && a3 != 61 && a4 != 61 && a5 != 61 && a6 != 61 && a7 == 61)
          · simp only [hp4, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7,
                hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, rfl⟩ := b32Oct_match_elim h
            right; exact ⟨by lt_c, by lt_c, v0, v1, hv0, hv1,
              Or.inr ⟨by lt_c, by lt_c, v2, v3, hv2, hv3,
                Or.inr ⟨by lt_c, v4, hv4,
                  Or.inr ⟨by lt_c, by lt_c, v5, v6, hv5, hv6,
                    Or.inr ⟨by lt_c, v7, hv7, rfl⟩⟩⟩⟩⟩
          · simp only [hp4, ↓reduceIte] at h
            obtain ⟨v0, v1, v2, v3, v4, v5, v6, hv0, hv1, hv2, hv3, hv4, hv5, hv6, rfl⟩ :=
              b32Dec4_some_elim h
            right; exact ⟨by lt_c, by lt_c, v0, v1, hv0, hv1,
              Or.inr ⟨by lt_c, by lt_c, v2, v3, hv2, hv3,
                Or.inr ⟨by lt_c, v4, hv4,
                  Or.inr ⟨by lt_c, by lt_c, v5, v6, hv5, hv6, Or.inl rfl⟩⟩⟩⟩
        · simp only [hp3, ↓reduceIte] at h
          obtain ⟨v0, v1, v2, v3, v4, hv0, hv1, hv2, hv3, hv4, rfl⟩ := b32Dec3_some_elim h
          right; exact ⟨by lt_c, by lt_c, v0, v1, hv0, hv1,
            Or.inr ⟨by lt_c, by lt_c, v2, v3, hv2, hv3,
              Or.inr ⟨by lt_c, v4, hv4, Or.inl rfl⟩⟩⟩
      · simp only [hp2, ↓reduceIte] at h
        obtain ⟨v0, v1, v2, v3, hv0, hv1, hv2, hv3, rfl⟩ := b32Dec2_some_elim h
        right; exact ⟨by lt_c, by lt_c, v0, v1, hv0, hv1,
          Or.inr ⟨by lt_c, by lt_c, v2, v3, hv2, hv3, Or.inl rfl⟩⟩
    · simp only [hp1, ↓reduceIte] at h
      obtain ⟨v0, v1, hv0, hv1, rfl⟩ := b32Dec1_some_elim h
      right; exact ⟨by lt_c, by lt_c, v0, v1, hv0, hv1, Or.inl rfl⟩

private theorem b32DecodeBytes_decompose (isHex usePad : Bool) (s out : List UInt8)
    (hne : s ≠ []) (h : b32DecodeBytes isHex usePad s = some out) :
    let q := if usePad then s.length / 8 - 1 else s.length / 8
    ∃ full suf,
      b32DecodeFull isHex q s = some full ∧
      b32DecodeBytes isHex usePad (s.drop (8 * q)) = some suf ∧
      out = full ++ suf ∧
      full.length = 5 * q ∧
      b32SufShape isHex (s.drop (8 * q)) suf := by
  have hv : if usePad then s.length % 8 = 0
      else s.length % 8 ≠ 1 ∧ s.length % 8 ≠ 3 ∧ s.length % 8 ≠ 6 := by
    by_cases hbad : (if usePad then s.length % 8 ≠ 0
        else s.length % 8 = 1 ∨ s.length % 8 = 3 ∨ s.length % 8 = 6)
    · have := b32DecodeBytes_badLen isHex usePad s hne hbad; rw [this] at h; cases h
    · cases hU : usePad <;> simp only [hU, Bool.false_eq_true, ↓reduceIte] at hbad ⊢
      · exact ⟨by omega, by omega, by omega⟩
      · omega
  have hsp := b32DecodeBytes_split isHex usePad s hne hv
  dsimp only at hsp
  rw [h] at hsp
  cases hf : b32DecodeFull isHex (if usePad then s.length / 8 - 1 else s.length / 8) s
  · rw [hf] at hsp; cases hsp
  · cases hsuf : b32DecodeBytes isHex usePad
        (s.drop (8 * (if usePad then s.length / 8 - 1 else s.length / 8)))
    · rw [hf, hsuf] at hsp; cases hsp
    · next full suf =>
        rw [hf, hsuf] at hsp; simp only [Option.some.injEq] at hsp
        have hlenF := b32DecodeFull_length isHex _ s full hf
        have hdt : if usePad then
            (s.drop (8 * (if usePad then s.length / 8 - 1 else s.length / 8))).length = 8
            else
            (s.drop (8 * (if usePad then s.length / 8 - 1 else s.length / 8))).length = 0 ∨
            (s.drop (8 * (if usePad then s.length / 8 - 1 else s.length / 8))).length = 2 ∨
            (s.drop (8 * (if usePad then s.length / 8 - 1 else s.length / 8))).length = 4 ∨
            (s.drop (8 * (if usePad then s.length / 8 - 1 else s.length / 8))).length = 5 ∨
            (s.drop (8 * (if usePad then s.length / 8 - 1 else s.length / 8))).length = 7 := by
          have hpos : 0 < s.length := by
            cases s with | nil => exact absurd rfl hne | cons _ _ => exact Nat.zero_lt_succ _
          cases hU : usePad <;>
            simp only [hU, Bool.false_eq_true, ↓reduceIte, List.length_drop] at hv ⊢ <;> omega
        exact ⟨full, suf, hf, hsuf, hsp, hlenF,
          b32DecodeBytes_suf_shape isHex usePad _ suf hdt hsuf⟩

@[expose] public def b64DecodeCore {V L F retTy} (fDec : F [.u8, .u8] .u16)
    (fVal : F [.slice .u8, .u8] .size) (dst src : V (.slice .u8)) (flags : V .u8) :
    Expr V L F retTy HexDecodeRetTy :=
  letₕ outLen := .call fVal (.cons (.var src) (.cons (.var flags) .nil));
  ifₕ Builders.cmp .eq (.var outLen) (size 0xffffffffffffffff#64) thenₕ
    Expr.mkTagged Member.here.there (.const ())
  elseₕ
  letₕ dLen := (Expr.var dst).sliceLen;
  ifₕ Builders.cmp .lt (.var dLen) (.var outLen) thenₕ
    Expr.mkTagged Member.here.there.there (.const ())
  elseₕ
  ifₕ Builders.cmp .eq (.var outLen) (size 0#64) thenₕ
    Expr.mkTagged Member.here (size 0#64)
  elseₕ
    letₕ sLen := (Expr.var src).sliceLen;
    letₕ usePad := Builders.cmp .ne (Builders.bitAnd (.var flags) (u8 2#8)) (u8 0#8);
    letₕ q := .var sLen >>ₕ u32 2#32;
    letₕ fullBlocks := ifₕ .var usePad thenₕ (.var q -ₕ size 1#64) elseₕ .var q;
    letₕ fullOut := (.var fullBlocks <<ₕ u32 1#32) +ₕ .var fullBlocks;
    ((size 0#64).forWhile
      (fun k => Builders.cmp .lt (.var k) (.var fullBlocks))
      (fun cont _ k =>
        letₕ si := .var k <<ₕ u32 2#32;
        letₕ di := (.var k <<ₕ u32 1#32) +ₕ .var k;
        letₕ v0 := decValExpr fDec src si 0#64 flags;
        letₕ v1 := decValExpr fDec src si 1#64 flags;
        letₕ v2 := decValExpr fDec src si 2#64 flags;
        letₕ v3 := decValExpr fDec src si 3#64 flags;
        letₕ b0 := u8Pack2Expr v0 0x3f#8 2#32 v1 4#32;
        letₕ b1 := u8Pack2Expr v1 15#8 4#32 v2 2#32;
        letₕ b2 := u8Pack2Expr v2 3#8 6#32 v3 0#32;
        (storeSeqExpr dst di 0 [b0, b1, b2]).seq
          (Expr.jump cont (.var k +ₕ size 1#64)))
      (fun _ =>
        letₕ baseSrc := .var fullBlocks <<ₕ u32 2#32;
        letₕ outTail := .var outLen -ₕ .var fullOut;
        (ifₕ Builders.cmp .eq (.var outTail) (size 0#64) thenₕ (.const ())
        elseₕ
          letₕ v0 := decValExpr fDec src baseSrc 0#64 flags;
          letₕ v1 := decValExpr fDec src baseSrc 1#64 flags;
          letₕ b0 := u8Pack2Expr v0 0x3f#8 2#32 v1 4#32;
          (storeSeqExpr dst fullOut 0 [b0]).seq
          (ifₕ Builders.cmp .lt (size 1#64) (.var outTail) thenₕ
            letₕ v2 := decValExpr fDec src baseSrc 2#64 flags;
            letₕ b1 := u8Pack2Expr v1 15#8 4#32 v2 2#32;
            (storeSeqExpr dst fullOut 1 [b1]).seq
            (ifₕ Builders.cmp .lt (size 2#64) (.var outTail) thenₕ
              letₕ v3 := decValExpr fDec src baseSrc 3#64 flags;
              letₕ b2 := u8Pack2Expr v2 3#8 6#32 v3 0#32;
              storeSeqExpr dst fullOut 2 [b2]
            elseₕ .const ())
          elseₕ .const ())).seq
        (Expr.mkTagged Member.here (.var outLen))))

public theorem b64DecodeCore_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {fD₁ : F₁ [.u8, .u8] .u16} {fD₂ : F₂ [.u8, .u8] .u16}
    {fV₁ : F₁ [.slice .u8, .u8] .size} {fV₂ : F₂ [.slice .u8, .u8] .size}
    (hfDec : ⟨([.u8, .u8], .u16), fD₁, fD₂⟩ ∈ Gf)
    (hfVal : ⟨([.slice .u8, .u8], .size), fV₁, fV₂⟩ ∈ Gf)
    {d₁ : V₁ (.slice .u8)} {d₂ : V₂ (.slice .u8)}
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)}
    {fl₁ : V₁ .u8} {fl₂ : V₂ .u8}
    (hd : ⟨.slice .u8, d₁, d₂⟩ ∈ Gv) (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv)
    (hfl : ⟨.u8, fl₁, fl₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (b64DecodeCore fD₁ fV₁ d₁ s₁ fl₁) (b64DecodeCore fD₂ fV₂ d₂ s₂ fl₂) := by
  unfold b64DecodeCore
  refine .let_ (.call hfVal (.cons (.var hs) (.cons (.var hfl) .nil))) fun _ _ => ?_
  refine .if_ (.binop _ (.var (.head _)) (.const _)) (.cast _ (.const _)) ?_
  refine .let_ (.sliceLen (.var (by hare_mem))) fun _ _ => ?_
  refine .if_ (.binop _ (.var (.head _)) (.var (by hare_mem))) (.cast _ (.const _)) ?_
  refine .if_ (.binop _ (.var (by hare_mem)) (.const _)) (.cast _ (.const _)) ?_
  refine .let_ (.sliceLen (.var (by hare_mem))) fun _ _ => ?_
  refine .let_ (.binop _ (.binop _ (.var (by hare_mem)) (.const _)) (.const _)) fun _ _ => ?_
  refine .let_ (.binop _ (.var (by hare_mem)) (.const _)) fun _ _ => ?_
  refine .let_ (.if_ (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.const _))
    (.var (by hare_mem))) fun _ _ => ?_
  refine .let_ (.binop _ (.binop _ (.var (.head _)) (.const _)) (.var (.head _))) fun _ _ => ?_
  refine .loop (.const _) fun _ _ _ _ _ _ =>
    .if_ (.binop _ (.var (.head _)) (.var (by hare_mem))) ?_ ?_
  · refine .let_ (.binop _ (.var (.head _)) (.const _)) fun _ _ =>
      .let_ (.binop _ (.binop _ (.var (by hare_mem)) (.const _)) (.var (by hare_mem))) fun _ _ =>
      .let_ (decValExpr_wf hfDec (by hare_mem) (by hare_mem) (by hare_mem) 0#64) fun _ _ =>
      .let_ (decValExpr_wf hfDec (by hare_mem) (by hare_mem) (by hare_mem) 1#64) fun _ _ =>
      .let_ (decValExpr_wf hfDec (by hare_mem) (by hare_mem) (by hare_mem) 2#64) fun _ _ =>
      .let_ (decValExpr_wf hfDec (by hare_mem) (by hare_mem) (by hare_mem) 3#64) fun _ _ =>
      .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 0x3f#8 2#32 4#32) fun _ _ =>
      .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 15#8 4#32 2#32) fun _ _ =>
      .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 3#8 6#32 0#32) fun _ _ =>
      .let_ (storeSeqExpr_wf (by hare_mem) (by hare_mem) 0
        (.cons (by hare_mem) (.cons (by hare_mem) (.cons (by hare_mem) .nil)))) fun _ _ =>
      .jump (by hare_mem) (.binop _ (.var (by hare_mem)) (.const _))
  · refine .jump (by hare_mem) ?_
    refine .let_ (.binop _ (.var (by hare_mem)) (.const _)) fun _ _ => ?_
    refine .let_ (.binop _ (.var (by hare_mem)) (.var (by hare_mem))) fun _ _ => ?_
    refine .let_ ?_ fun _ _ => .cast _ (.var (by hare_mem))
    refine .if_ (.binop _ (.var (.head _)) (.const _)) (.const _) ?_
    refine .let_ (decValExpr_wf hfDec (by hare_mem) (by hare_mem) (by hare_mem) 0#64) fun _ _ =>
      .let_ (decValExpr_wf hfDec (by hare_mem) (by hare_mem) (by hare_mem) 1#64) fun _ _ =>
      .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 0x3f#8 2#32 4#32) fun _ _ =>
      .let_ (storeSeqExpr_wf (by hare_mem) (by hare_mem) 0 (.cons (by hare_mem) .nil)) fun _ _ =>
      .if_ (.binop _ (.const _) (.var (by hare_mem))) ?_ (.const _)
    refine .let_ (decValExpr_wf hfDec (by hare_mem) (by hare_mem) (by hare_mem) 2#64) fun _ _ =>
      .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 15#8 4#32 2#32) fun _ _ =>
      .let_ (storeSeqExpr_wf (by hare_mem) (by hare_mem) 1 (.cons (by hare_mem) .nil)) fun _ _ =>
      .if_ (.binop _ (.const _) (.var (by hare_mem))) ?_ (.const _)
    refine .let_ (decValExpr_wf hfDec (by hare_mem) (by hare_mem) (by hare_mem) 3#64) fun _ _ =>
      .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 3#8 6#32 0#32) fun _ _ =>
      storeSeqExpr_wf (by hare_mem) (by hare_mem) 2 (.cons (by hare_mem) .nil)

private theorem hexDecTail_finish_wp {retTy : HareTy}
    {dst src : SliceVal} {dbs sbs out full added : List UInt8}
    {R : _root_.Mem 64 → Prop} {mCur : _root_.Mem 64} (outBV : BitVec 64)
    (baseLen : Nat) (hFullLen : full.length = baseLen) (hOutEq : out = full ++ added)
    (hm : (sliceBytes dst ((full ++ added) ++ dbs.drop (baseLen + added.length)) ⋆
      (sliceBytes src sbs ⋆ R)) mCur)
    {Q : Post HexDecodeRetTy} {Qret : Post retTy} {A : AbortPost}
    (hQ : ∀ m'', (sliceBytes dst (out ++ dbs.drop out.length) ⋆ (sliceBytes src sbs ⋆ R)) m'' →
      Q (ValTagged.inj Member.here outBV) m'') :
    Expr.Wp [] Q Qret A (Expr.mkTagged Member.here (.var outBV)) mCur := by
  refine wp_mkTagged_var (t := .size) (ts := [.size, errInvalid, errTruncated])
    Member.here outBV mCur ?_
  have hLen : out.length = baseLen + added.length := by rw [hOutEq, List.length_append, hFullLen]
  rw [← hOutEq, ← hLen] at hm
  exact hQ mCur hm

private theorem b64DecodeCore_tail_wp {retTy : HareTy}
    {fDec : FnSpec [.u8, .u8] .u16} (flags : BitVec 8) (isUrl usePad : Bool)
    (hDecSpec : ∀ c : UInt8, ∀ Q' A' m',
      (∀ p, ((p &&& 0x100#16) == 0#16) = !(b64DecodeChar isUrl c).isSome →
        (∀ d, b64DecodeChar isUrl c = some d →
          (p &&& 0x3f#16).setWidth 8 = d.toBitVec ∧ d.toNat < 64) → Q' p m') →
      fDec ⟨flags, c.toBitVec, ()⟩ m' Q' A')
    {dst src : SliceVal} {dbs sbs out full suf : List UInt8}
    {R : _root_.Mem 64 → Prop} {m' : _root_.Mem 64}
    {outBV fullOutBV fbBV : BitVec 64}
    (hm' : (sliceBytes dst (full.take (3 * fbBV.toNat) ++ dbs.drop (3 * fbBV.toNat)) ⋆
      (sliceBytes src sbs ⋆ R)) m')
    (hOutBVNat : outBV.toNat = out.length) (hfoNat : fullOutBV.toNat = 3 * fbBV.toNat)
    (hfbNat : fbBV.toNat = if usePad then sbs.length / 4 - 1 else sbs.length / 4)
    (hsLen : src.len.toNat = sbs.length) (_hsLt : sbs.length < 2 ^ 64)
    (hdLt : dbs.length < 2 ^ 64) (hFit : out.length ≤ dbs.length)
    (hOutEq : out = full ++ suf)
    (hFullLen : full.length = 3 * (if usePad then sbs.length / 4 - 1 else sbs.length / 4))
    (hFullOutLt : 3 * fbBV.toNat ≤ out.length) (hfb4 : 4 * fbBV.toNat ≤ sbs.length)
    (hSufSh : b64SufShape isUrl
      (sbs.drop (4 * (if usePad then sbs.length / 4 - 1 else sbs.length / 4))) suf)
    {Q : Post HexDecodeRetTy} {Qret : Post retTy} {A : AbortPost}
    (hQ : ∀ m'', (sliceBytes dst (out ++ dbs.drop out.length) ⋆ (sliceBytes src sbs ⋆ R)) m'' →
      Q (ValTagged.inj Member.here (BitVec.ofNat 64 out.length)) m'') :
    Expr.Wp [] Q Qret A
      (letₕ baseSrc := .var (V := Val) fbBV <<ₕ u32 2#32;
       letₕ outTail := .var outBV -ₕ .var fullOutBV;
       (ifₕ Builders.cmp .eq (.var outTail) (size 0#64) thenₕ (.const ())
       elseₕ
         letₕ v0 := decValExpr fDec src baseSrc 0#64 flags;
         letₕ v1 := decValExpr fDec src baseSrc 1#64 flags;
         letₕ b0 := u8Pack2Expr v0 0x3f#8 2#32 v1 4#32;
         (storeSeqExpr dst fullOutBV 0 [b0]).seq
         (ifₕ Builders.cmp .lt (size 1#64) (.var outTail) thenₕ
           letₕ v2 := decValExpr fDec src baseSrc 2#64 flags;
           letₕ b1 := u8Pack2Expr v1 15#8 4#32 v2 2#32;
           (storeSeqExpr dst fullOutBV 1 [b1]).seq
           (ifₕ Builders.cmp .lt (size 2#64) (.var outTail) thenₕ
             letₕ v3 := decValExpr fDec src baseSrc 3#64 flags;
             letₕ b2 := u8Pack2Expr v2 3#8 6#32 v3 0#32;
             storeSeqExpr dst fullOutBV 2 [b2]
           elseₕ .const ())
         elseₕ .const ())).seq
       (Expr.mkTagged Member.here (.var outBV))) m' := by
  have hOutBV : outBV = BitVec.ofNat 64 out.length :=
    BitVec.eq_of_toNat_eq (by rw [hOutBVNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  rw [← hOutBV] at hQ
  refine wp_shlConst_cont fbBV 2#32 (by decide) ?_
  dsimp only [BinOp.wp, unwind, List.length_nil, Nat.sub_zero]
  let baseSrcBV := fbBV <<< (2#32).toNat
  have hBSNat : baseSrcBV.toNat = 4 * fbBV.toNat := by
    apply bv64_mul4_toNat; omega
  let outTailBV := outBV - fullOutBV
  have hfoLe : fullOutBV ≤ outBV := by
    rw [BitVec.le_def, hfoNat, hOutBVNat]; exact hFullOutLt
  have hOTNat : outTailBV.toNat = suf.length := by
    rw [BitVec.toNat_sub_of_le hfoLe, hOutBVNat, hfoNat, hOutEq, List.length_append,
      hFullLen, hfbNat]
    omega
  have hOutLenEq : out.length = 3 * fbBV.toNat + suf.length := by
    rw [hOutEq, List.length_append, hFullLen, ← hfbNat]
  have hFullTakeAll : full.take (3 * fbBV.toNat) = full := by
    rw [← hfbNat] at hFullLen; exact List.take_of_length_le (by omega)
  rw [hFullTakeAll] at hm'
  have hFullLen' : full.length = fullOutBV.toNat := by
    rw [hFullLen, ← hfbNat, hfoNat]
  refine wp_seq.mpr ?_
  refine wp_if (wp_cmpSize .eq outTailBV 0#64 m' ?_)
  constructor
  · intro hOT0BV
    have hSuf0 : suf.length = 0 := by
      have := congrArg BitVec.toNat (of_decide_eq_true hOT0BV)
      dsimp only [outTailBV] at this; rw [hOTNat] at this; exact this
    have hSufNil : suf = [] := List.eq_nil_of_length_eq_zero hSuf0
    refine wp_const (t := .void) () m' ?_
    have hm0 :
        (sliceBytes dst ((full ++ []) ++ dbs.drop (3 * fbBV.toNat + ([] : List UInt8).length)) ⋆
          (sliceBytes src sbs ⋆ R)) m' := by
      rw [List.append_nil, List.length_nil, Nat.add_zero]; exact hm'
    exact hexDecTail_finish_wp outBV (3 * fbBV.toNat) (hfbNat ▸ hFullLen)
      (by rw [hOutEq, hSufNil]) hm0 hQ
  · intro hOTNzBV
    have hSufPos : 0 < suf.length := by
      by_cases h0 : suf.length = 0
      · exfalso; apply decide_eq_false_iff_not.mp hOTNzBV
        apply BitVec.eq_of_toNat_eq; rw [hOTNat, h0]; rfl
      · omega
    have hm'Src : (sliceBytes src sbs ⋆
        (sliceBytes dst (full ++ dbs.drop (3 * fbBV.toNat)) ⋆ R)) m' := by
      rw [sep_swap2]; exact hm'
    rcases hSufSh with hEmpty | ⟨ht0, ht1, v0, v1, hv0, hv1, hTailRest⟩
    · exfalso; rw [hEmpty] at hSufPos; cases hSufPos
    have hv0_64 : v0.toNat < 64 := (b64EncodeChar_decodeChar isUrl _ _ hv0).2
    have hv1_64 : v1.toNat < 64 := (b64EncodeChar_decodeChar isUrl _ _ hv1).2
    have hs0 : baseSrcBV.toNat + (0#64 : BitVec 64).toNat < sbs.length := by
      rw [List.length_drop] at ht0
      rw [hBSNat, hfbNat, show (0#64 : BitVec 64).toNat = 0 by decide]; omega
    have hs1 : baseSrcBV.toNat + (1#64 : BitVec 64).toNat < sbs.length := by
      rw [List.length_drop] at ht1
      rw [hBSNat, hfbNat, show (1#64 : BitVec 64).toNat = 1 by decide]; omega
    have hdv0 : b64DecodeChar isUrl
        (sbs[baseSrcBV.toNat + (0#64 : BitVec 64).toNat]'hs0) = some v0 := by
      have hIdx : baseSrcBV.toNat + (0#64 : BitVec 64).toNat =
          4 * (if usePad then sbs.length / 4 - 1 else sbs.length / 4) := by
        rw [hBSNat, hfbNat, show (0#64 : BitVec 64).toNat = 0 by decide, Nat.add_zero]
      simpa only [List.getElem_drop, hIdx, Nat.add_zero] using hv0
    have hdv1 : b64DecodeChar isUrl
        (sbs[baseSrcBV.toNat + (1#64 : BitVec 64).toNat]'hs1) = some v1 := by
      have hIdx : baseSrcBV.toNat + (1#64 : BitVec 64).toNat =
          4 * (if usePad then sbs.length / 4 - 1 else sbs.length / 4) + 1 := by
        rw [hBSNat, hfbNat, show (1#64 : BitVec 64).toNat = 1 by decide]
      simpa only [List.getElem_drop, hIdx] using hv1
    refine wp_let (decValExpr_wp (b64DecodeChar isUrl) baseSrcBV 0#64 flags hDecSpec
      hs0 hdv0 hm'Src ?_)
    refine wp_let (decValExpr_wp (b64DecodeChar isUrl) baseSrcBV 1#64 flags hDecSpec
      hs1 hdv1 hm'Src ?_)
    refine wp_let (u8Pack2Expr_wp v0.toBitVec 0x3f#8 2#32 v1.toBitVec 4#32
      (by decide) (by decide) m' ?_)
    let b0 := UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16)
    rw [b64Dec_b0 v0 v1 hv0_64 hv1_64]
    have hYs1 : 1 ≤ (dbs.drop (3 * fbBV.toNat)).length := by
      rw [List.length_drop]; omega
    have hTotLt0 : full.length + (dbs.drop (3 * fbBV.toNat)).length < 2 ^ 64 := by
      rw [hFullLen, ← hfbNat, List.length_drop]; omega
    refine wp_seq.mpr (storeSeqExpr_wp [b0.toBitVec] 0 full
      (dbs.drop (3 * fbBV.toNat)) fullOutBV m'
      (by rw [hFullLen', Nat.add_zero]) hYs1 hTotLt0 hm' ?_)
    intro m1 hm1
    have hm1' : (sliceBytes dst ((full ++ [b0]) ++ dbs.drop (3 * fbBV.toNat + 1)) ⋆
        (sliceBytes src sbs ⋆ R)) m1 := by
      rw [list_drop_add, List.length_singleton] at hm1; exact hm1
    refine wp_if (wp_cmpSize_const_var .lt 1#64 outTailBV m1 ?_)
    constructor
    · intro hGt1BV
      have hGt1 : 1 < suf.length := by
        have := of_decide_eq_true hGt1BV
        rw [hOTNat, show (1#64 : BitVec 64).toNat = 1 by decide] at this; exact this
      rcases hTailRest with rfl | ⟨ht2, v2, hv2, hTailRest2⟩
      · exact absurd hGt1 (by simp only [List.length_cons, List.length_nil]; omega)
      have hv2_64 : v2.toNat < 64 := (b64EncodeChar_decodeChar isUrl _ _ hv2).2
      have hm1Src : (sliceBytes src sbs ⋆
          (sliceBytes dst ((full ++ [b0]) ++ dbs.drop (3 * fbBV.toNat + 1)) ⋆ R)) m1 := by
        rw [sep_swap2]; exact hm1'
      have hs2 : baseSrcBV.toNat + (2#64 : BitVec 64).toNat < sbs.length := by
        rw [List.length_drop] at ht2
        rw [hBSNat, hfbNat, show (2#64 : BitVec 64).toNat = 2 by decide]; omega
      have hdv2 : b64DecodeChar isUrl
          (sbs[baseSrcBV.toNat + (2#64 : BitVec 64).toNat]'hs2) = some v2 := by
        rw [← hv2]; congr 1; rw [List.getElem_drop]; congr 1
        rw [hBSNat, hfbNat, show (2#64 : BitVec 64).toNat = 2 by decide]
      refine wp_let (decValExpr_wp (b64DecodeChar isUrl) baseSrcBV 2#64 flags hDecSpec
        hs2 hdv2 hm1Src ?_)
      refine wp_let (u8Pack2Expr_wp v1.toBitVec 15#8 4#32 v2.toBitVec 2#32
        (by decide) (by decide) m1 ?_)
      let b1 := UInt8.ofNat ((v1.toNat % 16) * 16 + v2.toNat / 4)
      rw [b64Dec_b1 v1 v2 hv2_64]
      have hYs2 : 1 ≤ (dbs.drop (3 * fbBV.toNat + 1)).length := by
        rw [List.length_drop]; omega
      have hTotLt1 : (full ++ [b0]).length +
          (dbs.drop (3 * fbBV.toNat + 1)).length < 2 ^ 64 := by
        rw [List.length_append, List.length_singleton, hFullLen, ← hfbNat]
        rw [List.length_drop]
        omega
      refine wp_seq.mpr (storeSeqExpr_wp [b1.toBitVec] 1 (full ++ [b0])
        (dbs.drop (3 * fbBV.toNat + 1)) fullOutBV m1
        (by rw [List.length_append, List.length_singleton, hFullLen']) hYs2 hTotLt1 hm1' ?_)
      intro m2 hm2
      have hm2' : (sliceBytes dst ((full ++ [b0, b1]) ++ dbs.drop (3 * fbBV.toNat + 2)) ⋆
          (sliceBytes src sbs ⋆ R)) m2 := by
        rw [list_drop_add] at hm2
        simpa only [List.length_map, List.length_cons, List.length_nil, List.map_cons,
          List.map_nil, UInt8.ofBitVec_toBitVec, List.append_assoc, List.cons_append,
          List.nil_append] using hm2
      refine wp_if (wp_cmpSize_const_var .lt 2#64 outTailBV m2 ?_)
      constructor
      · intro hGt2BV
        have hGt2 : 2 < suf.length := by
          have := of_decide_eq_true hGt2BV
          rw [hOTNat, show (2#64 : BitVec 64).toNat = 2 by decide] at this; exact this
        rcases hTailRest2 with rfl | ⟨ht3, v3, hv3, rfl⟩
        · exact absurd hGt2 (by simp only [List.length_cons, List.length_nil]; omega)
        have hv3_64 : v3.toNat < 64 := (b64EncodeChar_decodeChar isUrl _ _ hv3).2
        have hm2Src : (sliceBytes src sbs ⋆
            (sliceBytes dst ((full ++ [b0, b1]) ++ dbs.drop (3 * fbBV.toNat + 2)) ⋆
              R)) m2 := by
          rw [sep_swap2]; exact hm2'
        have hs3 : baseSrcBV.toNat + (3#64 : BitVec 64).toNat < sbs.length := by
          rw [List.length_drop] at ht3
          rw [hBSNat, hfbNat, show (3#64 : BitVec 64).toNat = 3 by decide]; omega
        have hdv3 : b64DecodeChar isUrl
            (sbs[baseSrcBV.toNat + (3#64 : BitVec 64).toNat]'hs3) = some v3 := by
          rw [← hv3]; congr 1; rw [List.getElem_drop]; congr 1
          rw [hBSNat, hfbNat, show (3#64 : BitVec 64).toNat = 3 by decide]
        refine wp_let (decValExpr_wp (b64DecodeChar isUrl) baseSrcBV 3#64 flags hDecSpec
          hs3 hdv3 hm2Src ?_)
        refine wp_let (u8Pack2Expr_wp v2.toBitVec 3#8 6#32 v3.toBitVec 0#32
          (by decide) (by decide) m2 ?_)
        let b2 := UInt8.ofNat ((v2.toNat % 4) * 64 + v3.toNat)
        rw [b64Dec_b2 v2 v3 hv3_64]
        have hYs3 : 1 ≤ (dbs.drop (3 * fbBV.toNat + 2)).length := by
          rw [List.length_drop]; omega
        have hTotLt2 : (full ++ [b0, b1]).length +
            (dbs.drop (3 * fbBV.toNat + 2)).length < 2 ^ 64 := by
          rw [List.length_append, hFullLen, ← hfbNat, List.length_drop,
            List.length_cons, List.length_cons, List.length_nil]
          omega
        refine storeSeqExpr_wp [b2.toBitVec] 2 (full ++ [b0, b1])
          (dbs.drop (3 * fbBV.toNat + 2)) fullOutBV m2
          (by rw [List.length_append, List.length_cons, List.length_cons,
            List.length_nil, hFullLen'])
          hYs3 hTotLt2 hm2' ?_
        intro m3 hm3
        rw [list_drop_add] at hm3
        have hm3'' : (sliceBytes dst ((full ++ [b0, b1, b2]) ++ dbs.drop (3 * fbBV.toNat + 3)) ⋆
            (sliceBytes src sbs ⋆ R)) m3 := by
          simpa only [List.length_map, List.length_cons, List.length_nil, List.map_cons,
            List.map_nil, UInt8.ofBitVec_toBitVec, List.append_assoc, List.cons_append,
            List.nil_append] using hm3
        exact hexDecTail_finish_wp outBV (3 * fbBV.toNat) (hfbNat ▸ hFullLen)
          hOutEq hm3'' hQ
      · intro hLe2BV
        have hLe2 : suf.length ≤ 2 := by
          have := decide_eq_false_iff_not.mp hLe2BV
          rw [hOTNat, show (2#64 : BitVec 64).toNat = 2 by decide] at this; omega
        rcases hTailRest2 with rfl | ⟨_, _, _, rfl⟩
        · refine wp_const (t := .void) () m2 ?_
          exact hexDecTail_finish_wp outBV (3 * fbBV.toNat) (hfbNat ▸ hFullLen) hOutEq hm2' hQ
        · exact absurd hLe2 (by simp only [List.length_cons, List.length_nil]; omega)
    · intro hLe1BV
      have hLe1 : suf.length ≤ 1 := by
        have := decide_eq_false_iff_not.mp hLe1BV
        rw [hOTNat, show (1#64 : BitVec 64).toNat = 1 by decide] at this; omega
      rcases hTailRest with rfl | ⟨_, _, _, hTailRest2⟩
      · refine wp_const (t := .void) () m1 ?_
        exact hexDecTail_finish_wp outBV (3 * fbBV.toNat) (hfbNat ▸ hFullLen) hOutEq hm1' hQ
      · rcases hTailRest2 with rfl | ⟨_, _, _, rfl⟩ <;>
          exact absurd hLe1 (by simp only [List.length_cons, List.length_nil]; omega)


public theorem b64DecodeCore_wp {retTy : HareTy}
    {fDec : FnSpec [.u8, .u8] .u16} {fVal : FnSpec [.slice .u8, .u8] .size} (flags : BitVec 8)
    (hDecSpec : ∀ c : UInt8, ∀ Q' A' m',
      (∀ p, ((p &&& 0x100#16) == 0#16) =
          !(b64DecodeChar ((flags &&& 1#8) != 0#8) c).isSome →
        (∀ d, b64DecodeChar ((flags &&& 1#8) != 0#8) c = some d →
          (p &&& 0x3f#16).setWidth 8 = d.toBitVec ∧ d.toNat < 64) → Q' p m') →
      fDec ⟨flags, c.toBitVec, ()⟩ m' Q' A')
    (hValSpec : ∀ (src : SliceVal) (Q' : Post .size) A' (m' : _root_.Mem 64)
        (sbs : List UInt8) (R' : _root_.Mem 64 → Prop),
      (sliceBytes src sbs ⋆ R') m' →
      (b64DecodeBytes ((flags &&& 1#8) != 0#8) ((flags &&& 2#8) != 0#8) sbs = none →
        Q' 0xffffffffffffffff#64 m') →
      (∀ out, b64DecodeBytes ((flags &&& 1#8) != 0#8) ((flags &&& 2#8) != 0#8) sbs = some out →
        out.length ≤ sbs.length → Q' (BitVec.ofNat 64 out.length) m') →
      fVal ⟨src, flags, ()⟩ m' Q' A')
    {dst src : SliceVal} {dbs sbs : List UInt8} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (hm : (sliceBytes dst dbs ⋆ (sliceBytes src sbs ⋆ R)) m)
    {Q : Post HexDecodeRetTy} {Qret : Post retTy} {A : AbortPost}
    (hQ : match b64DecodePureSpec ((flags &&& 1#8) != 0#8) ((flags &&& 2#8) != 0#8)
        dbs.length sbs with
      | .invalid => Q (ValTagged.inj Member.here.there ()) m
      | .truncated => Q (ValTagged.inj Member.here.there.there ()) m
      | .ok out =>
          ∀ m', (sliceBytes dst (out ++ dbs.drop out.length) ⋆ (sliceBytes src sbs ⋆ R)) m' →
          Q (ValTagged.inj Member.here (BitVec.ofNat 64 out.length)) m') :
    Expr.Wp [] Q Qret A (b64DecodeCore (V := Val) fDec fVal dst src flags) m := by
  let isUrl := (flags &&& 1#8) != 0#8
  let usePad := (flags &&& 2#8) != 0#8
  change match b64DecodePureSpec isUrl usePad dbs.length sbs with
      | .invalid => Q (ValTagged.inj Member.here.there ()) m
      | .truncated => Q (ValTagged.inj Member.here.there.there ()) m
      | .ok out =>
          ∀ m', (sliceBytes dst (out ++ dbs.drop out.length) ⋆ (sliceBytes src sbs ⋆ R)) m' →
          Q (ValTagged.inj Member.here (BitVec.ofNat 64 out.length)) m'
    at hQ
  have hmSrc : (sliceBytes src sbs ⋆ (sliceBytes dst dbs ⋆ R)) m := by rw [sep_swap2]; exact hm
  have hSProps := sliceBytes_props_of_sep hmSrc
  have hDProps := sliceBytes_props_of_sep hm
  have hsLen : src.len.toNat = sbs.length := hSProps.2.1
  have hdLen : dst.len.toNat = dbs.length := hDProps.2.1
  have hsLt : sbs.length < 2 ^ 64 := hsLen ▸ src.len.isLt
  have hdLt : dbs.length < 2 ^ 64 := hdLen ▸ dst.len.isLt
  unfold b64DecodeCore
  refine wp_let (wp_call_validate src flags m (hValSpec src _ _ m sbs (sliceBytes dst dbs ⋆ R)
    hmSrc ?_ ?_))
  · intro hNone
    change b64DecodeBytes isUrl usePad sbs = none at hNone
    refine wp_if (wp_cmpSize .eq 0xffffffffffffffff#64 0xffffffffffffffff#64 m
      ⟨fun _ => ?_, fun hf => absurd (by decide :
        HareCmp.evalBits false HareCmp.eq 0xffffffffffffffff#64 0xffffffffffffffff#64 = true)
        (Bool.eq_false_iff.mp hf)⟩)
    refine wp_mkTagged_const (ts := [.size, errInvalid, errTruncated]) Member.here.there () m ?_
    dsimp only [b64DecodePureSpec] at hQ
    rw [hNone] at hQ
    exact hQ
  · intro out hDec hOutLe
    change b64DecodeBytes isUrl usePad sbs = some out at hDec
    have hOutLtMax : out.length < 2 ^ 64 - 1 := by
      rcases hs : sbs with _ | ⟨x, xs⟩
      · rw [hs] at hDec; dsimp only [b64DecodeBytes] at hDec; cases hDec; decide
      · have hlt := (b64DecodeBytes_ne_nil_lt isUrl usePad (x :: xs) out
          (List.cons_ne_nil _ _) (hs ▸ hDec)).2
        have hLenEq : (x :: xs).length = sbs.length := congrArg List.length hs.symm
        omega
    let outBV := BitVec.ofNat 64 out.length
    have hOutBVNat : outBV.toNat = out.length := by
      dsimp [outBV]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hNotInv : (HareCmp.evalBits false HareCmp.eq outBV 0xffffffffffffffff#64) = false := by
      dsimp [HareCmp.evalBits]; rw [beq_false_of_ne]
      intro h; have := congrArg BitVec.toNat h
      rw [hOutBVNat, show (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 by decide] at this
      omega
    refine wp_if (wp_cmpSize .eq outBV 0xffffffffffffffff#64 m ?_)
    constructor
    · intro ht; exact absurd ht (by rw [hNotInv]; decide)
    · intro _
      refine wp_let (wp_sliceLen (t := .u8) dst m ?_)
      refine wp_if (wp_var_lt dst.len outBV m ?_)
      constructor
      · intro hShortBV
        have hShort : dbs.length < out.length := by
          have := of_decide_eq_true hShortBV
          rw [hdLen, hOutBVNat] at this; exact this
        refine wp_mkTagged_const (ts := [.size, errInvalid, errTruncated])
          Member.here.there.there () m ?_
        dsimp only [b64DecodePureSpec] at hQ; rw [hDec] at hQ
        simp only [hShort, ↓reduceIte] at hQ; exact hQ
      · intro hFitBV
        have hFit : out.length ≤ dbs.length := by
          have := decide_eq_false_iff_not.mp hFitBV
          rw [hdLen, hOutBVNat] at this; omega
        have hNotShort : ¬(dbs.length < out.length) := by omega
        dsimp only [b64DecodePureSpec] at hQ; rw [hDec] at hQ
        simp only [hNotShort, ↓reduceIte] at hQ
        refine wp_if (wp_cmpSize .eq outBV 0#64 m ?_)
        constructor
        · intro hzBV
          have hOut0 : out.length = 0 := by
            have := congrArg BitVec.toNat (of_decide_eq_true hzBV)
            dsimp only [outBV] at this; rw [hOutBVNat] at this; exact this
          have hOutNil : out = [] := List.eq_nil_of_length_eq_zero hOut0
          subst hOutNil
          refine wp_mkTagged_const (ts := [.size, errInvalid, errTruncated]) Member.here 0#64 m ?_
          refine hQ m ?_
          simpa only [List.nil_append, List.length_nil, List.drop_zero] using hm
        · intro hnzBV
          have hOutPos : 0 < out.length := by
            by_cases h0 : out.length = 0
            · exfalso; apply decide_eq_false_iff_not.mp hnzBV
              apply BitVec.eq_of_toNat_eq; rw [hOutBVNat, h0]; rfl
            · omega
          have hsNeNil : sbs ≠ [] := by
            intro hs0; subst hs0; dsimp only [b64DecodeBytes] at hDec; cases hDec; cases hOutPos
          obtain ⟨full, suf, hFull, hSuf, hOutEq, hFullLen, hSufSh⟩ :=
            b64DecodeBytes_decompose isUrl usePad sbs out hsNeNil hDec
          refine wp_let (wp_sliceLen (t := .u8) src m ?_)
          refine wp_let (wp_bitFlag flags 2#8 m ?_)
          refine wp_let (wp_shrConst src.len 2#32 (by decide) m ?_)
          have hqNat : (src.len >>> (2#32).toNat).toNat = sbs.length / 4 := by
            rw [bv64_shr2_toNat, hsLen]
          refine wp_let (wp_fullBlocks usePad (src.len >>> (2#32).toNat) m ?_)
          let fbBV := if usePad then
            (src.len >>> (2#32).toNat) - 1#64 else (src.len >>> (2#32).toNat)
          have hfbNat : fbBV.toNat = if usePad then sbs.length / 4 - 1 else sbs.length / 4 := by
            by_cases hP : usePad = true
            · simp only [fbBV, hP, ↓reduceIte]
              have hv : sbs.length % 4 = 0 := by
                by_cases hbad : sbs.length % 4 ≠ 0
                · have := b64DecodeBytes_badLen isUrl true sbs hsNeNil hbad
                  rw [hP] at hDec; rw [this] at hDec; cases hDec
                · omega
              have hPos : 0 < sbs.length := by
                cases sbs with
                | nil => exact absurd rfl hsNeNil
                | cons _ _ => exact Nat.zero_lt_succ _
              have hqPos : 1 ≤ (src.len >>> (2#32).toNat).toNat := by rw [hqNat]; omega
              have hle1 : (1#64 : BitVec 64) ≤ src.len >>> (2#32).toNat := by
                rw [BitVec.le_def, show (1#64 : BitVec 64).toNat = 1 by decide]; exact hqPos
              rw [BitVec.toNat_sub_of_le hle1, hqNat, show (1#64 : BitVec 64).toNat = 1 by decide]
            · have hPf : usePad = false := Bool.eq_false_iff.mpr hP
              simp only [fbBV, hPf, Bool.false_eq_true, ↓reduceIte, hqNat]
          have hfb4 : 4 * fbBV.toNat ≤ sbs.length := by
            rw [hfbNat]; cases usePad
            · change 4 * (sbs.length / 4) ≤ sbs.length; omega
            · change 4 * (sbs.length / 4 - 1) ≤ sbs.length; omega
          have hFullOutLt : 3 * fbBV.toNat ≤ out.length := by
            rw [hOutEq, List.length_append, hFullLen, hfbNat]; omega
          refine wp_let (wp_shlAdd fbBV 1#32 (by decide) m ?_)
          let fullOutBV := (fbBV <<< (1#32).toNat) + fbBV
          have hfoNat : fullOutBV.toNat = 3 * fbBV.toNat := bv64_mul3_toNat fbBV (by omega)
          dsimp only [Expr.forWhile]
          conv => whnf
          intro Inv hInd
          let I : BitVec 64 → _root_.Mem 64 → Prop := fun k m' =>
            k.toNat ≤ fbBV.toNat ∧
            (sliceBytes dst (full.take (3 * k.toNat) ++ dbs.drop (3 * k.toNat)) ⋆
              (sliceBytes src sbs ⋆ R)) m'
          let μ : BitVec 64 → _root_.Mem 64 → Nat := fun k _ => fbBV.toNat - k.toNat
          have hBase : I 0#64 m :=
            ⟨Nat.zero_le _, by simpa only [BitVec.toNat_zero, Nat.mul_zero, List.take_zero,
              List.nil_append, List.drop_zero] using hm⟩
          refine loop_inv_of_measure I μ Inv (fun k m' ⟨hkLe, hm'⟩ hRec => ?_) hBase
          apply hInd k m'
          refine wp_if (wp_var_lt k fbBV m' ?_)
          constructor
          · intro hkLtBV
            have hkLt : k.toNat < fbBV.toNat := of_decide_eq_true hkLtBV
            have hm'Src : (sliceBytes src sbs ⋆
                (sliceBytes dst (full.take (3 * k.toNat) ++ dbs.drop (3 * k.toNat)) ⋆ R)) m' := by
              rw [sep_swap2]; exact hm'
            obtain ⟨hiS, hiF, v0, v1, v2, v3, hv0, hv1, hv2, hv3, he0, he1, he2⟩ :=
              b64DecodeFull_getBlock isUrl _ sbs full hFull (i := k.toNat)
                (by rw [← hfbNat]; exact hkLt)
            have hv0_64 : v0.toNat < 64 := (b64EncodeChar_decodeChar isUrl _ _ hv0).2
            have hv1_64 : v1.toNat < 64 := (b64EncodeChar_decodeChar isUrl _ _ hv1).2
            have hv2_64 : v2.toNat < 64 := (b64EncodeChar_decodeChar isUrl _ _ hv2).2
            have hv3_64 : v3.toNat < 64 := (b64EncodeChar_decodeChar isUrl _ _ hv3).2
            refine wp_let (wp_shlConst k 2#32 (by decide) m' ?_)
            refine wp_let (wp_shlAdd k 1#32 (by decide) m' ?_)
            let siBV := k <<< (2#32).toNat
            let diBV := (k <<< (1#32).toNat) + k
            have hsiNat : siBV.toNat = 4 * k.toNat := bv64_mul4_toNat k (by omega)
            have hdiNat : diBV.toNat = 3 * k.toNat := bv64_mul3_toNat k (by omega)
            have hsIdx : ∀ o, o < 4 → siBV.toNat + (BitVec.ofNat 64 o).toNat < sbs.length := by
              intro o ho
              rw [hsiNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
            have hdv : ∀ (o : Nat) (ho : o < 4) {v : UInt8},
                b64DecodeChar isUrl (sbs[4 * k.toNat + o]'(by omega)) = some v →
                b64DecodeChar isUrl
                  (sbs[siBV.toNat + (BitVec.ofNat 64 o).toNat]'(hsIdx o ho)) = some v := by
              intro o ho v hv
              have hIdx : siBV.toNat + (BitVec.ofNat 64 o).toNat = 4 * k.toNat + o := by
                rw [hsiNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              simpa only [hIdx] using hv
            refine wp_let (decValExpr_wp (b64DecodeChar isUrl) siBV 0#64 flags hDecSpec
              (hsIdx 0 (by decide)) (hdv 0 (by decide) hv0) hm'Src ?_)
            refine wp_let (decValExpr_wp (b64DecodeChar isUrl) siBV 1#64 flags hDecSpec
              (hsIdx 1 (by decide)) (hdv 1 (by decide) hv1) hm'Src ?_)
            refine wp_let (decValExpr_wp (b64DecodeChar isUrl) siBV 2#64 flags hDecSpec
              (hsIdx 2 (by decide)) (hdv 2 (by decide) hv2) hm'Src ?_)
            refine wp_let (decValExpr_wp (b64DecodeChar isUrl) siBV 3#64 flags hDecSpec
              (hsIdx 3 (by decide)) (hdv 3 (by decide) hv3) hm'Src ?_)
            refine wp_let (u8Pack2Expr_wp v0.toBitVec 0x3f#8 2#32 v1.toBitVec 4#32
              (by decide) (by decide) m' ?_)
            refine wp_let (u8Pack2Expr_wp v1.toBitVec 15#8 4#32 v2.toBitVec 2#32
              (by decide) (by decide) m' ?_)
            refine wp_let (u8Pack2Expr_wp v2.toBitVec 3#8 6#32 v3.toBitVec 0#32
              (by decide) (by decide) m' ?_)
            have hiF0 : 3 * k.toNat < full.length := by omega
            have hiF1 : 3 * k.toNat + 1 < full.length := by omega
            have hb0Eq : (((v0.toBitVec &&& 0x3f#8) <<< (2#32).toNat) |||
                (v1.toBitVec >>> (4#32).toNat)) = (full[3 * k.toNat]'hiF0).toBitVec := by
              rw [b64Dec_b0 v0 v1 hv0_64 hv1_64, he0]
            have hb1Eq : (((v1.toBitVec &&& 15#8) <<< (4#32).toNat) |||
                (v2.toBitVec >>> (2#32).toNat)) = (full[3 * k.toNat + 1]'hiF1).toBitVec := by
              rw [b64Dec_b1 v1 v2 hv2_64, he1]
            have hb2Eq : (((v2.toBitVec &&& 3#8) <<< (6#32).toNat) |||
                (v3.toBitVec >>> (0#32).toNat)) = (full[3 * k.toNat + 2]'hiF).toBitVec := by
              rw [b64Dec_b2 v2 v3 hv3_64, he2]
            rw [hb0Eq, hb1Eq, hb2Eq]
            refine wp_seq.mpr ?_
            have hPrefLen : (full.take (3 * k.toNat)).length = 3 * k.toNat := by
              rw [List.length_take_of_le (by omega)]
            have hYsLen : 3 ≤ (dbs.drop (3 * k.toNat)).length := by
              rw [List.length_drop]; omega
            have hTotLt : (full.take (3 * k.toNat)).length +
                (dbs.drop (3 * k.toNat)).length < 2 ^ 64 := by
              rw [hPrefLen, List.length_drop]; omega
            refine storeSeqExpr_wp
              [(full[3 * k.toNat]'hiF0).toBitVec,
               (full[3 * k.toNat + 1]'hiF1).toBitVec,
               (full[3 * k.toNat + 2]'hiF).toBitVec]
              0 (full.take (3 * k.toNat)) (dbs.drop (3 * k.toNat)) diBV m'
              (by rw [hdiNat, hPrefLen, Nat.add_zero]) hYsLen hTotLt hm' ?_
            intro m'' hm''
            have hk1 : (k + 1#64).toNat = k.toNat + 1 := by
              rw [BitVec.toNat_add]
              change (k.toNat + (1#64 : BitVec 64).toNat) % 2 ^ 64 = _
              rw [show (1#64 : BitVec 64).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
            have hm''Clean : (sliceBytes dst (full.take (3 * (k + 1#64).toNat) ++
                dbs.drop (3 * (k + 1#64).toNat)) ⋆ (sliceBytes src sbs ⋆ R)) m'' := by
              have hDrop3 : (dbs.drop (3 * k.toNat)).drop 3 = dbs.drop (3 * (k + 1#64).toNat) := by
                rw [list_drop_add, hk1, Nat.mul_add, Nat.mul_one]
              have hPrefEq : full.take (3 * k.toNat) ++
                  [(full[3 * k.toNat]'hiF0).toBitVec,
                   (full[3 * k.toNat + 1]'hiF1).toBitVec,
                   (full[3 * k.toNat + 2]'hiF).toBitVec].map UInt8.ofBitVec =
                  full.take (3 * (k + 1#64).toNat) := by
                rw [hk1, list_take_3_succ k.toNat full hiF]
                simp only [List.map_cons, List.map_nil, UInt8.ofBitVec_toBitVec]
              change (sliceBytes dst ((full.take (3 * k.toNat) ++
                [(full[3 * k.toNat]'hiF0).toBitVec,
                 (full[3 * k.toNat + 1]'hiF1).toBitVec,
                 (full[3 * k.toNat + 2]'hiF).toBitVec].map UInt8.ofBitVec) ++
                (dbs.drop (3 * k.toNat)).drop 3) ⋆ (sliceBytes src sbs ⋆ R)) m'' at hm''
              rw [hDrop3, hPrefEq] at hm''
              exact hm''
            dsimp only [Expr.Wp]
            exact hRec (k + 1#64) m'' ⟨by rw [hk1]; omega, hm''Clean⟩
              (by dsimp only [μ]; rw [hk1]; omega)
          · intro hkGeBV
            have hkGe : fbBV.toNat ≤ k.toNat := by
              have := decide_eq_false_iff_not.mp hkGeBV; omega
            have hkEq : k.toNat = fbBV.toNat := by omega
            rw [hkEq] at hm'
            dsimp only [Expr.Wp, unwind, List.length_nil, Nat.sub_zero]
            have hTail := b64DecodeCore_tail_wp (Qret := Qret) (A := A) flags isUrl usePad
              hDecSpec hm' hOutBVNat hfoNat hfbNat hsLen hsLt hdLt hFit hOutEq hFullLen
              hFullOutLt hfb4 hSufSh hQ
            dsimp only [Expr.Wp] at hTail
            exact hTail

@[expose] public def b32DecodeCore {V L F retTy} (fDec : F [.u8, .u8] .u16)
    (fVal : F [.slice .u8, .u8] .size) (dst src : V (.slice .u8)) (flags : V .u8) :
    Expr V L F retTy HexDecodeRetTy :=
  letₕ outLen := .call fVal (.cons (.var src) (.cons (.var flags) .nil));
  ifₕ Builders.cmp .eq (.var outLen) (size 0xffffffffffffffff#64) thenₕ
    Expr.mkTagged Member.here.there (.const ())
  elseₕ
  letₕ dLen := (Expr.var dst).sliceLen;
  ifₕ Builders.cmp .lt (.var dLen) (.var outLen) thenₕ
    Expr.mkTagged Member.here.there.there (.const ())
  elseₕ
  ifₕ Builders.cmp .eq (.var outLen) (size 0#64) thenₕ
    Expr.mkTagged Member.here (size 0#64)
  elseₕ
    letₕ sLen := (Expr.var src).sliceLen;
    letₕ usePad := Builders.cmp .ne (Builders.bitAnd (.var flags) (u8 2#8)) (u8 0#8);
    letₕ q := .var sLen >>ₕ u32 3#32;
    letₕ fullBlocks := ifₕ .var usePad thenₕ (.var q -ₕ size 1#64) elseₕ .var q;
    letₕ fullOut := (.var fullBlocks <<ₕ u32 2#32) +ₕ .var fullBlocks;
    ((size 0#64).forWhile
      (fun k => Builders.cmp .lt (.var k) (.var fullBlocks))
      (fun cont _ k =>
        letₕ si := .var k <<ₕ u32 3#32;
        letₕ di := (.var k <<ₕ u32 2#32) +ₕ .var k;
        letₕ v0 := decValExpr fDec src si 0#64 flags;
        letₕ v1 := decValExpr fDec src si 1#64 flags;
        letₕ v2 := decValExpr fDec src si 2#64 flags;
        letₕ v3 := decValExpr fDec src si 3#64 flags;
        letₕ v4 := decValExpr fDec src si 4#64 flags;
        letₕ v5 := decValExpr fDec src si 5#64 flags;
        letₕ v6 := decValExpr fDec src si 6#64 flags;
        letₕ v7 := decValExpr fDec src si 7#64 flags;
        letₕ b0 := u8Pack2Expr v0 31#8 3#32 v1 2#32;
        letₕ b1 := u8Pack3Expr v1 3#8 6#32 v2 1#32 v3 4#32;
        letₕ b2 := u8Pack2Expr v3 15#8 4#32 v4 1#32;
        letₕ b3 := u8Pack3Expr v4 1#8 7#32 v5 2#32 v6 3#32;
        letₕ b4 := u8Pack2Expr v6 7#8 5#32 v7 0#32;
        (storeSeqExpr dst di 0 [b0, b1, b2, b3, b4]).seq
          (Expr.jump cont (.var k +ₕ size 1#64)))
      (fun _ =>
        letₕ baseSrc := .var fullBlocks <<ₕ u32 3#32;
        letₕ outTail := .var outLen -ₕ .var fullOut;
        (ifₕ Builders.cmp .eq (.var outTail) (size 0#64) thenₕ (.const ())
        elseₕ
          letₕ v0 := decValExpr fDec src baseSrc 0#64 flags;
          letₕ v1 := decValExpr fDec src baseSrc 1#64 flags;
          letₕ b0 := u8Pack2Expr v0 31#8 3#32 v1 2#32;
          (storeSeqExpr dst fullOut 0 [b0]).seq
          (ifₕ Builders.cmp .lt (size 1#64) (.var outTail) thenₕ
            letₕ v2 := decValExpr fDec src baseSrc 2#64 flags;
            letₕ v3 := decValExpr fDec src baseSrc 3#64 flags;
            letₕ b1 := u8Pack3Expr v1 3#8 6#32 v2 1#32 v3 4#32;
            (storeSeqExpr dst fullOut 1 [b1]).seq
            (ifₕ Builders.cmp .lt (size 2#64) (.var outTail) thenₕ
              letₕ v4 := decValExpr fDec src baseSrc 4#64 flags;
              letₕ b2 := u8Pack2Expr v3 15#8 4#32 v4 1#32;
              (storeSeqExpr dst fullOut 2 [b2]).seq
              (ifₕ Builders.cmp .lt (size 3#64) (.var outTail) thenₕ
                letₕ v5 := decValExpr fDec src baseSrc 5#64 flags;
                letₕ v6 := decValExpr fDec src baseSrc 6#64 flags;
                letₕ b3 := u8Pack3Expr v4 1#8 7#32 v5 2#32 v6 3#32;
                (storeSeqExpr dst fullOut 3 [b3]).seq
                (ifₕ Builders.cmp .lt (size 4#64) (.var outTail) thenₕ
                  letₕ v7 := decValExpr fDec src baseSrc 7#64 flags;
                  letₕ b4 := u8Pack2Expr v6 7#8 5#32 v7 0#32;
                  storeSeqExpr dst fullOut 4 [b4]
                elseₕ .const ())
              elseₕ .const ())
            elseₕ .const ())
          elseₕ .const ())).seq
        (Expr.mkTagged Member.here (.var outLen))))

public theorem b32DecodeCore_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {fD₁ : F₁ [.u8, .u8] .u16} {fD₂ : F₂ [.u8, .u8] .u16}
    {fV₁ : F₁ [.slice .u8, .u8] .size} {fV₂ : F₂ [.slice .u8, .u8] .size}
    (hfDec : ⟨([.u8, .u8], .u16), fD₁, fD₂⟩ ∈ Gf)
    (hfVal : ⟨([.slice .u8, .u8], .size), fV₁, fV₂⟩ ∈ Gf)
    {d₁ : V₁ (.slice .u8)} {d₂ : V₂ (.slice .u8)}
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)}
    {fl₁ : V₁ .u8} {fl₂ : V₂ .u8}
    (hd : ⟨.slice .u8, d₁, d₂⟩ ∈ Gv) (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv)
    (hfl : ⟨.u8, fl₁, fl₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (b32DecodeCore fD₁ fV₁ d₁ s₁ fl₁) (b32DecodeCore fD₂ fV₂ d₂ s₂ fl₂) := by
  unfold b32DecodeCore
  refine .let_ (.call hfVal (.cons (.var hs) (.cons (.var hfl) .nil))) fun _ _ => ?_
  refine .if_ (.binop _ (.var (.head _)) (.const _)) (.cast _ (.const _)) ?_
  refine .let_ (.sliceLen (.var (by hare_mem))) fun _ _ => ?_
  refine .if_ (.binop _ (.var (.head _)) (.var (by hare_mem))) (.cast _ (.const _)) ?_
  refine .if_ (.binop _ (.var (by hare_mem)) (.const _)) (.cast _ (.const _)) ?_
  refine .let_ (.sliceLen (.var (by hare_mem))) fun _ _ => ?_
  refine .let_ (.binop _ (.binop _ (.var (by hare_mem)) (.const _)) (.const _)) fun _ _ => ?_
  refine .let_ (.binop _ (.var (by hare_mem)) (.const _)) fun _ _ => ?_
  refine .let_ (.if_ (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.const _))
    (.var (by hare_mem))) fun _ _ => ?_
  refine .let_ (.binop _ (.binop _ (.var (.head _)) (.const _)) (.var (.head _))) fun _ _ => ?_
  refine .loop (.const _) fun _ _ _ _ _ _ =>
    .if_ (.binop _ (.var (.head _)) (.var (by hare_mem))) ?_ ?_
  · refine .let_ (.binop _ (.var (.head _)) (.const _)) fun _ _ =>
      .let_ (.binop _ (.binop _ (.var (by hare_mem)) (.const _)) (.var (by hare_mem))) fun _ _ =>
      .let_ (decValExpr_wf hfDec (by hare_mem) (by hare_mem) (by hare_mem) 0#64) fun _ _ =>
      .let_ (decValExpr_wf hfDec (by hare_mem) (by hare_mem) (by hare_mem) 1#64) fun _ _ =>
      .let_ (decValExpr_wf hfDec (by hare_mem) (by hare_mem) (by hare_mem) 2#64) fun _ _ =>
      .let_ (decValExpr_wf hfDec (by hare_mem) (by hare_mem) (by hare_mem) 3#64) fun _ _ =>
      .let_ (decValExpr_wf hfDec (by hare_mem) (by hare_mem) (by hare_mem) 4#64) fun _ _ =>
      .let_ (decValExpr_wf hfDec (by hare_mem) (by hare_mem) (by hare_mem) 5#64) fun _ _ =>
      .let_ (decValExpr_wf hfDec (by hare_mem) (by hare_mem) (by hare_mem) 6#64) fun _ _ =>
      .let_ (decValExpr_wf hfDec (by hare_mem) (by hare_mem) (by hare_mem) 7#64) fun _ _ =>
      .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 31#8 3#32 2#32) fun _ _ =>
      .let_ (u8Pack3Expr_wf (by hare_mem) (by hare_mem) (by hare_mem) 3#8 6#32 1#32 4#32)
        fun _ _ =>
      .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 15#8 4#32 1#32) fun _ _ =>
      .let_ (u8Pack3Expr_wf (by hare_mem) (by hare_mem) (by hare_mem) 1#8 7#32 2#32 3#32)
        fun _ _ =>
      .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 7#8 5#32 0#32) fun _ _ =>
      .let_ (storeSeqExpr_wf (by hare_mem) (by hare_mem) 0
        (.cons (by hare_mem) (.cons (by hare_mem) (.cons (by hare_mem)
          (.cons (by hare_mem) (.cons (by hare_mem) .nil)))))) fun _ _ =>
      .jump (by hare_mem) (.binop _ (.var (by hare_mem)) (.const _))
  · refine .jump (by hare_mem) ?_
    refine .let_ (.binop _ (.var (by hare_mem)) (.const _)) fun _ _ => ?_
    refine .let_ (.binop _ (.var (by hare_mem)) (.var (by hare_mem))) fun _ _ => ?_
    refine .let_ ?_ fun _ _ => .cast _ (.var (by hare_mem))
    refine .if_ (.binop _ (.var (.head _)) (.const _)) (.const _) ?_
    refine .let_ (decValExpr_wf hfDec (by hare_mem) (by hare_mem) (by hare_mem) 0#64) fun _ _ =>
      .let_ (decValExpr_wf hfDec (by hare_mem) (by hare_mem) (by hare_mem) 1#64) fun _ _ =>
      .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 31#8 3#32 2#32) fun _ _ =>
      .let_ (storeSeqExpr_wf (by hare_mem) (by hare_mem) 0 (.cons (by hare_mem) .nil)) fun _ _ =>
      .if_ (.binop _ (.const _) (.var (by hare_mem))) ?_ (.const _)
    refine .let_ (decValExpr_wf hfDec (by hare_mem) (by hare_mem) (by hare_mem) 2#64) fun _ _ =>
      .let_ (decValExpr_wf hfDec (by hare_mem) (by hare_mem) (by hare_mem) 3#64) fun _ _ =>
      .let_ (u8Pack3Expr_wf (by hare_mem) (by hare_mem) (by hare_mem) 3#8 6#32 1#32 4#32)
        fun _ _ =>
      .let_ (storeSeqExpr_wf (by hare_mem) (by hare_mem) 1 (.cons (by hare_mem) .nil)) fun _ _ =>
      .if_ (.binop _ (.const _) (.var (by hare_mem))) ?_ (.const _)
    refine .let_ (decValExpr_wf hfDec (by hare_mem) (by hare_mem) (by hare_mem) 4#64) fun _ _ =>
      .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 15#8 4#32 1#32) fun _ _ =>
      .let_ (storeSeqExpr_wf (by hare_mem) (by hare_mem) 2 (.cons (by hare_mem) .nil)) fun _ _ =>
      .if_ (.binop _ (.const _) (.var (by hare_mem))) ?_ (.const _)
    refine .let_ (decValExpr_wf hfDec (by hare_mem) (by hare_mem) (by hare_mem) 5#64) fun _ _ =>
      .let_ (decValExpr_wf hfDec (by hare_mem) (by hare_mem) (by hare_mem) 6#64) fun _ _ =>
      .let_ (u8Pack3Expr_wf (by hare_mem) (by hare_mem) (by hare_mem) 1#8 7#32 2#32 3#32)
        fun _ _ =>
      .let_ (storeSeqExpr_wf (by hare_mem) (by hare_mem) 3 (.cons (by hare_mem) .nil)) fun _ _ =>
      .if_ (.binop _ (.const _) (.var (by hare_mem))) ?_ (.const _)
    refine .let_ (decValExpr_wf hfDec (by hare_mem) (by hare_mem) (by hare_mem) 7#64) fun _ _ =>
      .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 7#8 5#32 0#32) fun _ _ =>
      storeSeqExpr_wf (by hare_mem) (by hare_mem) 4 (.cons (by hare_mem) .nil)

private theorem b32DecodeCore_tail34_wp {retTy : HareTy}
    {fDec : FnSpec [.u8, .u8] .u16} (flags : BitVec 8) (isHex : Bool)
    (hDecSpec : ∀ c : UInt8, ∀ Q' A' m',
      (∀ p, ((p &&& 0x100#16) == 0#16) = !(b32DecodeChar isHex c).isSome →
        (∀ d, b32DecodeChar isHex c = some d →
          (p &&& 0x3f#16).setWidth 8 = d.toBitVec ∧ d.toNat < 64) → Q' p m') →
      fDec ⟨flags, c.toBitVec, ()⟩ m' Q' A')
    {dst src : SliceVal} {dbs sbs out full suf : List UInt8}
    {R : _root_.Mem 64 → Prop} {m3 : _root_.Mem 64}
    {outTailBV fullOutBV baseSrcBV fbBV : BitVec 64}
    (hBSNat : baseSrcBV.toNat = 8 * fbBV.toNat) (hFL : full.length = 5 * fbBV.toNat)
    (hFullLen' : full.length = fullOutBV.toNat) (hOTNat : outTailBV.toNat = suf.length)
    (hdLt : dbs.length < 2 ^ 64) (hFit : out.length ≤ dbs.length)
    (hfb8 : 8 * fbBV.toNat ≤ sbs.length)
    (hOutEq : out = full ++ suf)
    {v0 v1 v2 v3 v4 : UInt8} (hSufRest3 :
      let b0 := UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4)
      let b1 := UInt8.ofNat ((v1.toNat % 4) * 64 + v2.toNat * 2 + v3.toNat / 16)
      let b2 := UInt8.ofNat ((v3.toNat % 16) * 16 + v4.toNat / 2)
      suf = [b0, b1, b2] ∨
        ∃ h5 : 5 < (sbs.drop (8 * fbBV.toNat)).length,
        ∃ h6 : 6 < (sbs.drop (8 * fbBV.toNat)).length, ∃ v5 v6,
          b32DecodeChar isHex ((sbs.drop (8 * fbBV.toNat))[5]'h5) = some v5 ∧
          b32DecodeChar isHex ((sbs.drop (8 * fbBV.toNat))[6]'h6) = some v6 ∧
          let b3 := UInt8.ofNat ((v4.toNat % 2) * 128 + v5.toNat * 4 + v6.toNat / 8)
          (suf = [b0, b1, b2, b3] ∨
            ∃ h7 : 7 < (sbs.drop (8 * fbBV.toNat)).length, ∃ v7,
              b32DecodeChar isHex ((sbs.drop (8 * fbBV.toNat))[7]'h7) = some v7 ∧
              let b4 := UInt8.ofNat ((v6.toNat % 8) * 32 + v7.toNat)
              suf = [b0, b1, b2, b3, b4]))
    (hm3' : (sliceBytes dst ((full ++ [UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4),
        UInt8.ofNat ((v1.toNat % 4) * 64 + v2.toNat * 2 + v3.toNat / 16),
        UInt8.ofNat ((v3.toNat % 16) * 16 + v4.toNat / 2)]) ++
        dbs.drop (5 * fbBV.toNat + 3)) ⋆ (sliceBytes src sbs ⋆ R)) m3)
    {Qend : Post .void} {Qret : Post retTy} {A : AbortPost}
    (hEnd : ∀ mFin, (sliceBytes dst (out ++ dbs.drop out.length) ⋆ (sliceBytes src sbs ⋆ R)) mFin →
      Qend () mFin) :
    Expr.Wp [] Qend Qret A
      (ifₕ Builders.cmp .lt (size 3#64) (.var outTailBV) thenₕ
        letₕ v5 := decValExpr fDec src baseSrcBV 5#64 flags;
        letₕ v6 := decValExpr fDec src baseSrcBV 6#64 flags;
        letₕ b3 := u8Pack3Expr v4.toBitVec 1#8 7#32 v5 2#32 v6 3#32;
        (storeSeqExpr dst fullOutBV 3 [b3]).seq
        (ifₕ Builders.cmp .lt (size 4#64) (.var outTailBV) thenₕ
          letₕ v7 := decValExpr fDec src baseSrcBV 7#64 flags;
          letₕ b4 := u8Pack2Expr v6 7#8 5#32 v7 0#32;
          storeSeqExpr dst fullOutBV 4 [b4]
        elseₕ .const ())
      elseₕ .const ()) m3 := by
  let b0 := UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4)
  let b1 := UInt8.ofNat ((v1.toNat % 4) * 64 + v2.toNat * 2 + v3.toNat / 16)
  let b2 := UInt8.ofNat ((v3.toNat % 16) * 16 + v4.toNat / 2)
  refine wp_if (wp_cmpSize_const_var .lt 3#64 outTailBV m3 ?_)
  constructor
  · intro hGt3BV
    have hGt3 : 3 < suf.length := by
      have := of_decide_eq_true hGt3BV
      rw [hOTNat, show (3#64 : BitVec 64).toNat = 3 by decide] at this; exact this
    rcases hSufRest3 with rfl | ⟨ht5, ht6, v5, v6, hv5, hv6, hTailRest4⟩
    · exact absurd hGt3 (by simp only [List.length_cons, List.length_nil]; omega)
    have hv5_32 : v5.toNat < 32 := (b32EncodeChar_decodeChar isHex _ _ hv5).2
    have hv6_32 : v6.toNat < 32 := (b32EncodeChar_decodeChar isHex _ _ hv6).2
    have hm3Src : (sliceBytes src sbs ⋆
        (sliceBytes dst ((full ++ [b0, b1, b2]) ++ dbs.drop (5 * fbBV.toNat + 3)) ⋆ R)) m3 := by
      rw [sep_swap2]; exact hm3'
    have hs5 : baseSrcBV.toNat + (5#64 : BitVec 64).toNat < sbs.length := by
      rw [List.length_drop] at ht5; rw [hBSNat, show (5#64 : BitVec 64).toNat = 5 by decide]; omega
    have hs6 : baseSrcBV.toNat + (6#64 : BitVec 64).toNat < sbs.length := by
      rw [List.length_drop] at ht6; rw [hBSNat, show (6#64 : BitVec 64).toNat = 6 by decide]; omega
    have hdv5 : b32DecodeChar isHex (sbs[baseSrcBV.toNat + (5#64 : BitVec 64).toNat]'hs5) =
        some v5 := by
      rw [← hv5]; congr 1; rw [List.getElem_drop]; congr 1
      rw [hBSNat, show (5#64 : BitVec 64).toNat = 5 by decide]
    have hdv6 : b32DecodeChar isHex (sbs[baseSrcBV.toNat + (6#64 : BitVec 64).toNat]'hs6) =
        some v6 := by
      rw [← hv6]; congr 1; rw [List.getElem_drop]; congr 1
      rw [hBSNat, show (6#64 : BitVec 64).toNat = 6 by decide]
    refine wp_let (decValExpr_wp (b32DecodeChar isHex) baseSrcBV 5#64 flags hDecSpec
      hs5 hdv5 hm3Src ?_)
    refine wp_let (decValExpr_wp (b32DecodeChar isHex) baseSrcBV 6#64 flags hDecSpec
      hs6 hdv6 hm3Src ?_)
    refine wp_let (u8Pack3Expr_wp v4.toBitVec 1#8 7#32 v5.toBitVec 2#32 v6.toBitVec 3#32
      (by decide) (by decide) (by decide) m3 ?_)
    let b3 := UInt8.ofNat ((v4.toNat % 2) * 128 + v5.toNat * 4 + v6.toNat / 8)
    rw [b32Dec_b3 v4 v5 v6 hv5_32 hv6_32]
    have hOutLenGe4 : 5 * fbBV.toNat + 4 ≤ dbs.length := by
      have hGt3' : 4 ≤ suf.length := hGt3
      rw [hOutEq, List.length_append, hFL] at hFit; omega
    have hYs4 : 1 ≤ (dbs.drop (5 * fbBV.toNat + 3)).length := by
      rw [List.length_drop]; omega
    have hTotLt3 : (full ++ [b0, b1, b2]).length +
        (dbs.drop (5 * fbBV.toNat + 3)).length < 2 ^ 64 := by
      rw [List.length_append, hFL, List.length_drop, List.length_cons, List.length_cons,
        List.length_cons, List.length_nil]
      omega
    refine wp_seq.mpr (storeSeqExpr_wp [b3.toBitVec] 3 (full ++ [b0, b1, b2])
      (dbs.drop (5 * fbBV.toNat + 3)) fullOutBV m3
      (by rw [List.length_append, List.length_cons, List.length_cons, List.length_cons,
        List.length_nil, hFullLen'])
      hYs4 hTotLt3 hm3' ?_)
    intro m4 hm4
    have hm4' : (sliceBytes dst ((full ++ [b0, b1, b2, b3]) ++ dbs.drop (5 * fbBV.toNat + 4)) ⋆
        (sliceBytes src sbs ⋆ R)) m4 := by
      rw [list_drop_add] at hm4
      simpa only [List.length_map, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
        UInt8.ofBitVec_toBitVec, List.append_assoc, List.cons_append, List.nil_append] using hm4
    refine wp_if (wp_cmpSize_const_var .lt 4#64 outTailBV m4 ?_)
    constructor
    · intro hGt4BV
      have hGt4 : 4 < suf.length := by
        have := of_decide_eq_true hGt4BV
        rw [hOTNat, show (4#64 : BitVec 64).toNat = 4 by decide] at this; exact this
      rcases hTailRest4 with rfl | ⟨ht7, v7, hv7, rfl⟩
      · exact absurd hGt4 (by simp only [List.length_cons, List.length_nil]; omega)
      have hv7_32 : v7.toNat < 32 := (b32EncodeChar_decodeChar isHex _ _ hv7).2
      have hm4Src : (sliceBytes src sbs ⋆
          (sliceBytes dst ((full ++ [b0, b1, b2, b3]) ++ dbs.drop (5 * fbBV.toNat + 4)) ⋆
            R)) m4 := by
        rw [sep_swap2]; exact hm4'
      have hs7 : baseSrcBV.toNat + (7#64 : BitVec 64).toNat < sbs.length := by
        rw [List.length_drop] at ht7
        rw [hBSNat, show (7#64 : BitVec 64).toNat = 7 by decide]; omega
      have hdv7 : b32DecodeChar isHex (sbs[baseSrcBV.toNat + (7#64 : BitVec 64).toNat]'hs7) =
          some v7 := by
        rw [← hv7]; congr 1; rw [List.getElem_drop]; congr 1
        rw [hBSNat, show (7#64 : BitVec 64).toNat = 7 by decide]
      refine wp_let (decValExpr_wp (b32DecodeChar isHex) baseSrcBV 7#64 flags hDecSpec
        hs7 hdv7 hm4Src ?_)
      refine wp_let (u8Pack2Expr_wp v6.toBitVec 7#8 5#32 v7.toBitVec 0#32
        (by decide) (by decide) m4 ?_)
      let b4 := UInt8.ofNat ((v6.toNat % 8) * 32 + v7.toNat)
      rw [b32Dec_b4 v6 v7 hv7_32]
      have hOutLenGe5 : 5 * fbBV.toNat + 5 ≤ dbs.length := by
        rw [hOutEq, List.length_append, hFL, List.length_cons, List.length_cons,
          List.length_cons, List.length_cons, List.length_cons, List.length_nil] at hFit
        omega
      have hYs5 : 1 ≤ (dbs.drop (5 * fbBV.toNat + 4)).length := by
        rw [List.length_drop]; omega
      have hTotLt4 : (full ++ [b0, b1, b2, b3]).length +
          (dbs.drop (5 * fbBV.toNat + 4)).length < 2 ^ 64 := by
        rw [List.length_append, hFL, List.length_drop, List.length_cons, List.length_cons,
          List.length_cons, List.length_cons, List.length_nil]
        omega
      refine storeSeqExpr_wp [b4.toBitVec] 4 (full ++ [b0, b1, b2, b3])
        (dbs.drop (5 * fbBV.toNat + 4)) fullOutBV m4
        (by rw [List.length_append, List.length_cons, List.length_cons, List.length_cons,
          List.length_cons, List.length_nil, hFullLen'])
        hYs5 hTotLt4 hm4' ?_
      intro m5 hm5
      refine hEnd m5 ?_
      have hLen5 : out.length = 5 * fbBV.toNat + 5 := by
        rw [hOutEq, List.length_append, hFL]; rfl
      rw [hLen5, hOutEq]
      rw [list_drop_add, List.length_singleton,
        show 5 * fbBV.toNat + 4 + 1 = 5 * fbBV.toNat + 5 by omega] at hm5
      dsimp only [b0, b1, b2, b3, b4] at hm5
      simpa only [List.map_cons, List.map_nil, UInt8.ofBitVec_toBitVec, List.append_assoc,
        List.cons_append, List.nil_append] using hm5
    · intro hLe4BV
      have hLe4 : suf.length ≤ 4 := by
        have := decide_eq_false_iff_not.mp hLe4BV
        rw [hOTNat, show (4#64 : BitVec 64).toNat = 4 by decide] at this; omega
      rcases hTailRest4 with rfl | ⟨_, _, _, rfl⟩
      · refine wp_const (t := .void) () m4 ?_
        have hLen4 : out.length = 5 * fbBV.toNat + 4 := by
          rw [hOutEq, List.length_append, hFL]; rfl
        exact hEnd m4 (by rw [hLen4, hOutEq]; exact hm4')
      · exact absurd hLe4 (by simp only [List.length_cons, List.length_nil]; omega)
  · intro hLe3BV
    have hLe3 : suf.length ≤ 3 := by
      have := decide_eq_false_iff_not.mp hLe3BV
      rw [hOTNat, show (3#64 : BitVec 64).toNat = 3 by decide] at this; omega
    rcases hSufRest3 with rfl | ⟨_, _, _, _, _, _, hTailRest4⟩
    · refine wp_const (t := .void) () m3 ?_
      have hLen3 : out.length = 5 * fbBV.toNat + 3 := by
        rw [hOutEq, List.length_append, hFL]; rfl
      exact hEnd m3 (by rw [hLen3, hOutEq]; exact hm3')
    · rcases hTailRest4 with rfl | ⟨_, _, _, rfl⟩ <;>
        exact absurd hLe3 (by simp only [List.length_cons, List.length_nil]; omega)

private theorem b32DecodeCore_tail2_wp {retTy : HareTy}
    {fDec : FnSpec [.u8, .u8] .u16} (flags : BitVec 8) (isHex : Bool)
    (hDecSpec : ∀ c : UInt8, ∀ Q' A' m',
      (∀ p, ((p &&& 0x100#16) == 0#16) = !(b32DecodeChar isHex c).isSome →
        (∀ d, b32DecodeChar isHex c = some d →
          (p &&& 0x3f#16).setWidth 8 = d.toBitVec ∧ d.toNat < 64) → Q' p m') →
      fDec ⟨flags, c.toBitVec, ()⟩ m' Q' A')
    {dst src : SliceVal} {dbs sbs out full suf : List UInt8}
    {R : _root_.Mem 64 → Prop} {m2 : _root_.Mem 64}
    {outTailBV fullOutBV baseSrcBV fbBV : BitVec 64}
    (hBSNat : baseSrcBV.toNat = 8 * fbBV.toNat) (hFL : full.length = 5 * fbBV.toNat)
    (hFullLen' : full.length = fullOutBV.toNat) (hOTNat : outTailBV.toNat = suf.length)
    (hdLt : dbs.length < 2 ^ 64) (hFit : out.length ≤ dbs.length)
    (hfb8 : 8 * fbBV.toNat ≤ sbs.length)
    (hOutEq : out = full ++ suf)
    {v0 v1 v2 v3 : UInt8} (hSufRest2 :
      let b0 := UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4)
      let b1 := UInt8.ofNat ((v1.toNat % 4) * 64 + v2.toNat * 2 + v3.toNat / 16)
      suf = [b0, b1] ∨
        ∃ h4 : 4 < (sbs.drop (8 * fbBV.toNat)).length, ∃ v4,
          b32DecodeChar isHex ((sbs.drop (8 * fbBV.toNat))[4]'h4) = some v4 ∧
          let b2 := UInt8.ofNat ((v3.toNat % 16) * 16 + v4.toNat / 2)
          (suf = [b0, b1, b2] ∨
            ∃ h5 : 5 < (sbs.drop (8 * fbBV.toNat)).length,
            ∃ h6 : 6 < (sbs.drop (8 * fbBV.toNat)).length, ∃ v5 v6,
              b32DecodeChar isHex ((sbs.drop (8 * fbBV.toNat))[5]'h5) = some v5 ∧
              b32DecodeChar isHex ((sbs.drop (8 * fbBV.toNat))[6]'h6) = some v6 ∧
              let b3 := UInt8.ofNat ((v4.toNat % 2) * 128 + v5.toNat * 4 + v6.toNat / 8)
              (suf = [b0, b1, b2, b3] ∨
                ∃ h7 : 7 < (sbs.drop (8 * fbBV.toNat)).length, ∃ v7,
                  b32DecodeChar isHex ((sbs.drop (8 * fbBV.toNat))[7]'h7) = some v7 ∧
                  let b4 := UInt8.ofNat ((v6.toNat % 8) * 32 + v7.toNat)
                  suf = [b0, b1, b2, b3, b4])))
    (hm2' : (sliceBytes dst ((full ++ [UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4),
        UInt8.ofNat ((v1.toNat % 4) * 64 + v2.toNat * 2 + v3.toNat / 16)]) ++
        dbs.drop (5 * fbBV.toNat + 2)) ⋆ (sliceBytes src sbs ⋆ R)) m2)
    {Qend : Post .void} {Qret : Post retTy} {A : AbortPost}
    (hEnd : ∀ mFin, (sliceBytes dst (out ++ dbs.drop out.length) ⋆ (sliceBytes src sbs ⋆ R)) mFin →
      Qend () mFin) :
    Expr.Wp [] Qend Qret A
      (ifₕ Builders.cmp .lt (size 2#64) (.var outTailBV) thenₕ
        letₕ v4 := decValExpr fDec src baseSrcBV 4#64 flags;
        letₕ b2 := u8Pack2Expr v3.toBitVec 15#8 4#32 v4 1#32;
        (storeSeqExpr dst fullOutBV 2 [b2]).seq
        (ifₕ Builders.cmp .lt (size 3#64) (.var outTailBV) thenₕ
          letₕ v5 := decValExpr fDec src baseSrcBV 5#64 flags;
          letₕ v6 := decValExpr fDec src baseSrcBV 6#64 flags;
          letₕ b3 := u8Pack3Expr v4 1#8 7#32 v5 2#32 v6 3#32;
          (storeSeqExpr dst fullOutBV 3 [b3]).seq
          (ifₕ Builders.cmp .lt (size 4#64) (.var outTailBV) thenₕ
            letₕ v7 := decValExpr fDec src baseSrcBV 7#64 flags;
            letₕ b4 := u8Pack2Expr v6 7#8 5#32 v7 0#32;
            storeSeqExpr dst fullOutBV 4 [b4]
          elseₕ .const ())
        elseₕ .const ())
      elseₕ .const ()) m2 := by
  let b0 := UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4)
  let b1 := UInt8.ofNat ((v1.toNat % 4) * 64 + v2.toNat * 2 + v3.toNat / 16)
  refine wp_if (wp_cmpSize_const_var .lt 2#64 outTailBV m2 ?_)
  constructor
  · intro hGt2BV
    have hGt2 : 2 < suf.length := by
      have := of_decide_eq_true hGt2BV
      rw [hOTNat, show (2#64 : BitVec 64).toNat = 2 by decide] at this; exact this
    rcases hSufRest2 with rfl | ⟨ht4, v4, hv4, hTailRest3⟩
    · exact absurd hGt2 (by simp only [List.length_cons, List.length_nil]; omega)
    have hv4_32 : v4.toNat < 32 := (b32EncodeChar_decodeChar isHex _ _ hv4).2
    have hm2Src : (sliceBytes src sbs ⋆
        (sliceBytes dst ((full ++ [b0, b1]) ++ dbs.drop (5 * fbBV.toNat + 2)) ⋆ R)) m2 := by
      rw [sep_swap2]; exact hm2'
    have hs4 : baseSrcBV.toNat + (4#64 : BitVec 64).toNat < sbs.length := by
      rw [List.length_drop] at ht4
      rw [hBSNat, show (4#64 : BitVec 64).toNat = 4 by decide]; omega
    have hdv4 : b32DecodeChar isHex (sbs[baseSrcBV.toNat + (4#64 : BitVec 64).toNat]'hs4) =
        some v4 := by
      rw [← hv4]; congr 1; rw [List.getElem_drop]; congr 1
      rw [hBSNat, show (4#64 : BitVec 64).toNat = 4 by decide]
    refine wp_let (decValExpr_wp (b32DecodeChar isHex) baseSrcBV 4#64 flags hDecSpec
      hs4 hdv4 hm2Src ?_)
    refine wp_let (u8Pack2Expr_wp v3.toBitVec 15#8 4#32 v4.toBitVec 1#32
      (by decide) (by decide) m2 ?_)
    let b2 := UInt8.ofNat ((v3.toNat % 16) * 16 + v4.toNat / 2)
    rw [b32Dec_b2 v3 v4 hv4_32]
    have hOutLenGe3 : 5 * fbBV.toNat + 3 ≤ dbs.length := by
      have hGt2' : 3 ≤ suf.length := hGt2
      rw [hOutEq, List.length_append, hFL] at hFit; omega
    have hYs3 : 1 ≤ (dbs.drop (5 * fbBV.toNat + 2)).length := by
      rw [List.length_drop]; omega
    have hTotLt2 : (full ++ [b0, b1]).length +
        (dbs.drop (5 * fbBV.toNat + 2)).length < 2 ^ 64 := by
      rw [List.length_append, hFL, List.length_drop, List.length_cons, List.length_cons,
        List.length_nil]
      omega
    refine wp_seq.mpr (storeSeqExpr_wp [b2.toBitVec] 2 (full ++ [b0, b1])
      (dbs.drop (5 * fbBV.toNat + 2)) fullOutBV m2
      (by rw [List.length_append, List.length_cons, List.length_cons, List.length_nil, hFullLen'])
      hYs3 hTotLt2 hm2' ?_)
    intro m3 hm3
    have hm3' : (sliceBytes dst ((full ++ [b0, b1, b2]) ++ dbs.drop (5 * fbBV.toNat + 3)) ⋆
        (sliceBytes src sbs ⋆ R)) m3 := by
      rw [list_drop_add] at hm3
      simpa only [List.length_map, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
        UInt8.ofBitVec_toBitVec, List.append_assoc, List.cons_append, List.nil_append] using hm3
    exact b32DecodeCore_tail34_wp flags isHex hDecSpec hBSNat hFL hFullLen' hOTNat hdLt hFit
      hfb8 hOutEq hTailRest3 hm3' hEnd
  · intro hLe2BV
    have hLe2 : suf.length ≤ 2 := by
      have := decide_eq_false_iff_not.mp hLe2BV
      rw [hOTNat, show (2#64 : BitVec 64).toNat = 2 by decide] at this; omega
    rcases hSufRest2 with rfl | ⟨_, _, _, hTailRest3⟩
    · refine wp_const (t := .void) () m2 ?_
      have hLen2 : out.length = 5 * fbBV.toNat + 2 := by
        rw [hOutEq, List.length_append, hFL]; rfl
      exact hEnd m2 (by rw [hLen2, hOutEq]; exact hm2')
    · rcases hTailRest3 with rfl | ⟨_, _, _, _, _, _, hTailRest4⟩
      · exact absurd hLe2 (by simp only [List.length_cons, List.length_nil]; omega)
      · rcases hTailRest4 with rfl | ⟨_, _, _, rfl⟩ <;>
          exact absurd hLe2 (by simp only [List.length_cons, List.length_nil]; omega)

private theorem b32DecodeCore_tail_wp {retTy : HareTy}
    {fDec : FnSpec [.u8, .u8] .u16} (flags : BitVec 8) (isHex usePad : Bool)
    (hDecSpec : ∀ c : UInt8, ∀ Q' A' m',
      (∀ p, ((p &&& 0x100#16) == 0#16) = !(b32DecodeChar isHex c).isSome →
        (∀ d, b32DecodeChar isHex c = some d →
          (p &&& 0x3f#16).setWidth 8 = d.toBitVec ∧ d.toNat < 64) → Q' p m') →
      fDec ⟨flags, c.toBitVec, ()⟩ m' Q' A')
    {dst src : SliceVal} {dbs sbs out full suf : List UInt8}
    {R : _root_.Mem 64 → Prop} {m' : _root_.Mem 64}
    {outBV fullOutBV fbBV : BitVec 64}
    (hm' : (sliceBytes dst (full.take (5 * fbBV.toNat) ++ dbs.drop (5 * fbBV.toNat)) ⋆
      (sliceBytes src sbs ⋆ R)) m')
    (hOutBVNat : outBV.toNat = out.length) (hfoNat : fullOutBV.toNat = 5 * fbBV.toNat)
    (hfbNat : fbBV.toNat = if usePad then sbs.length / 8 - 1 else sbs.length / 8)
    (hsLen : src.len.toNat = sbs.length) (_hsLt : sbs.length < 2 ^ 64)
    (hdLt : dbs.length < 2 ^ 64) (hFit : out.length ≤ dbs.length)
    (hOutEq : out = full ++ suf)
    (hFullLen : full.length = 5 * (if usePad then sbs.length / 8 - 1 else sbs.length / 8))
    (hFullOutLt : 5 * fbBV.toNat ≤ out.length) (hfb8 : 8 * fbBV.toNat ≤ sbs.length)
    (hSufSh : b32SufShape isHex
      (sbs.drop (8 * (if usePad then sbs.length / 8 - 1 else sbs.length / 8))) suf)
    {Q : Post HexDecodeRetTy} {Qret : Post retTy} {A : AbortPost}
    (hQ : ∀ m'', (sliceBytes dst (out ++ dbs.drop out.length) ⋆ (sliceBytes src sbs ⋆ R)) m'' →
      Q (ValTagged.inj Member.here (BitVec.ofNat 64 out.length)) m'') :
    Expr.Wp [] Q Qret A
      (letₕ baseSrc := .var (V := Val) fbBV <<ₕ u32 3#32;
       letₕ outTail := .var outBV -ₕ .var fullOutBV;
       (ifₕ Builders.cmp .eq (.var outTail) (size 0#64) thenₕ (.const ())
       elseₕ
         letₕ v0 := decValExpr fDec src baseSrc 0#64 flags;
         letₕ v1 := decValExpr fDec src baseSrc 1#64 flags;
         letₕ b0 := u8Pack2Expr v0 31#8 3#32 v1 2#32;
         (storeSeqExpr dst fullOutBV 0 [b0]).seq
         (ifₕ Builders.cmp .lt (size 1#64) (.var outTail) thenₕ
           letₕ v2 := decValExpr fDec src baseSrc 2#64 flags;
           letₕ v3 := decValExpr fDec src baseSrc 3#64 flags;
           letₕ b1 := u8Pack3Expr v1 3#8 6#32 v2 1#32 v3 4#32;
           (storeSeqExpr dst fullOutBV 1 [b1]).seq
           (ifₕ Builders.cmp .lt (size 2#64) (.var outTail) thenₕ
             letₕ v4 := decValExpr fDec src baseSrc 4#64 flags;
             letₕ b2 := u8Pack2Expr v3 15#8 4#32 v4 1#32;
             (storeSeqExpr dst fullOutBV 2 [b2]).seq
             (ifₕ Builders.cmp .lt (size 3#64) (.var outTail) thenₕ
               letₕ v5 := decValExpr fDec src baseSrc 5#64 flags;
               letₕ v6 := decValExpr fDec src baseSrc 6#64 flags;
               letₕ b3 := u8Pack3Expr v4 1#8 7#32 v5 2#32 v6 3#32;
               (storeSeqExpr dst fullOutBV 3 [b3]).seq
               (ifₕ Builders.cmp .lt (size 4#64) (.var outTail) thenₕ
                 letₕ v7 := decValExpr fDec src baseSrc 7#64 flags;
                 letₕ b4 := u8Pack2Expr v6 7#8 5#32 v7 0#32;
                 storeSeqExpr dst fullOutBV 4 [b4]
               elseₕ .const ())
             elseₕ .const ())
           elseₕ .const ())
         elseₕ .const ())).seq
       (Expr.mkTagged Member.here (.var outBV))) m' := by
  have hOutBV : outBV = BitVec.ofNat 64 out.length :=
    BitVec.eq_of_toNat_eq (by rw [hOutBVNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  rw [← hOutBV] at hQ
  refine wp_shlConst_cont fbBV 3#32 (by decide) ?_
  dsimp only [BinOp.wp, unwind, List.length_nil, Nat.sub_zero]
  let baseSrcBV := fbBV <<< (3#32).toNat
  have hBSNat : baseSrcBV.toNat = 8 * fbBV.toNat := by
    apply bv64_mul8_toNat; omega
  let outTailBV := outBV - fullOutBV
  have hfoLe : fullOutBV ≤ outBV := by
    rw [BitVec.le_def, hfoNat, hOutBVNat]; exact hFullOutLt
  have hOTNat : outTailBV.toNat = suf.length := by
    rw [BitVec.toNat_sub_of_le hfoLe, hOutBVNat, hfoNat, hOutEq, List.length_append,
      hFullLen, hfbNat]
    omega
  have hOutLenEq : out.length = 5 * fbBV.toNat + suf.length := by
    rw [hOutEq, List.length_append, hFullLen, ← hfbNat]
  have hFullTakeAll : full.take (5 * fbBV.toNat) = full := by
    rw [← hfbNat] at hFullLen; exact List.take_of_length_le (by omega)
  rw [hFullTakeAll] at hm'
  have hFullLen' : full.length = fullOutBV.toNat := by
    rw [hFullLen, ← hfbNat, hfoNat]
  have hFL : full.length = 5 * fbBV.toNat := by rw [hFullLen, ← hfbNat]
  have hSufSh' : b32SufShape isHex (sbs.drop (8 * fbBV.toNat)) suf := by
    rw [← hfbNat] at hSufSh; exact hSufSh
  refine wp_seq.mpr ?_
  have hEnd : ∀ mFin,
      (sliceBytes dst (out ++ dbs.drop out.length) ⋆ (sliceBytes src sbs ⋆ R)) mFin →
      Expr.Wp [] Q Qret A (Expr.mkTagged Member.here (.var outBV)) mFin := fun mFin hmFin =>
    wp_mkTagged_var (t := .size) (ts := [.size, errInvalid, errTruncated])
      Member.here outBV mFin (hQ mFin hmFin)
  refine wp_if (wp_cmpSize .eq outTailBV 0#64 m' ?_)
  constructor
  · intro hOT0BV
    have hSuf0 : suf.length = 0 := by
      have := congrArg BitVec.toNat (of_decide_eq_true hOT0BV)
      dsimp only [outTailBV] at this; rw [hOTNat] at this; exact this
    have hSufNil : suf = [] := List.eq_nil_of_length_eq_zero hSuf0
    refine wp_const (t := .void) () m' ?_
    have hm0 :
        (sliceBytes dst ((full ++ []) ++ dbs.drop (5 * fbBV.toNat + ([] : List UInt8).length)) ⋆
          (sliceBytes src sbs ⋆ R)) m' := by
      rw [List.append_nil, List.length_nil, Nat.add_zero]; exact hm'
    exact hexDecTail_finish_wp outBV (5 * fbBV.toNat) hFL (by rw [hOutEq, hSufNil]) hm0 hQ
  · intro hOTNzBV
    have hSufPos : 0 < suf.length := by
      by_cases h0 : suf.length = 0
      · exfalso; apply decide_eq_false_iff_not.mp hOTNzBV
        apply BitVec.eq_of_toNat_eq; rw [hOTNat, h0]; rfl
      · omega
    have hm'Src : (sliceBytes src sbs ⋆
        (sliceBytes dst (full ++ dbs.drop (5 * fbBV.toNat)) ⋆ R)) m' := by
      rw [sep_swap2]; exact hm'
    rcases hSufSh' with hEmpty | ⟨ht0, ht1, v0, v1, hv0, hv1, hTailRest⟩
    · exfalso; rw [hEmpty] at hSufPos; cases hSufPos
    have hv0_32 : v0.toNat < 32 := (b32EncodeChar_decodeChar isHex _ _ hv0).2
    have hv1_32 : v1.toNat < 32 := (b32EncodeChar_decodeChar isHex _ _ hv1).2
    have hs0 : baseSrcBV.toNat + (0#64 : BitVec 64).toNat < sbs.length := by
      rw [List.length_drop] at ht0
      rw [hBSNat, show (0#64 : BitVec 64).toNat = 0 by decide]; omega
    have hs1 : baseSrcBV.toNat + (1#64 : BitVec 64).toNat < sbs.length := by
      rw [List.length_drop] at ht1
      rw [hBSNat, show (1#64 : BitVec 64).toNat = 1 by decide]; omega
    have hdv0 : b32DecodeChar isHex
        (sbs[baseSrcBV.toNat + (0#64 : BitVec 64).toNat]'hs0) = some v0 := by
      have hIdx : baseSrcBV.toNat + (0#64 : BitVec 64).toNat = 8 * fbBV.toNat := by
        rw [hBSNat, show (0#64 : BitVec 64).toNat = 0 by decide, Nat.add_zero]
      simpa only [List.getElem_drop, hIdx, Nat.add_zero] using hv0
    have hdv1 : b32DecodeChar isHex
        (sbs[baseSrcBV.toNat + (1#64 : BitVec 64).toNat]'hs1) = some v1 := by
      have hIdx : baseSrcBV.toNat + (1#64 : BitVec 64).toNat = 8 * fbBV.toNat + 1 := by
        rw [hBSNat, show (1#64 : BitVec 64).toNat = 1 by decide]
      simpa only [List.getElem_drop, hIdx] using hv1
    refine wp_let (decValExpr_wp (b32DecodeChar isHex) baseSrcBV 0#64 flags hDecSpec
      hs0 hdv0 hm'Src ?_)
    refine wp_let (decValExpr_wp (b32DecodeChar isHex) baseSrcBV 1#64 flags hDecSpec
      hs1 hdv1 hm'Src ?_)
    refine wp_let (u8Pack2Expr_wp v0.toBitVec 31#8 3#32 v1.toBitVec 2#32
      (by decide) (by decide) m' ?_)
    let b0 := UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4)
    rw [b32Dec_b0 v0 v1 hv0_32 hv1_32]
    have hYs1 : 1 ≤ (dbs.drop (5 * fbBV.toNat)).length := by
      rw [List.length_drop]; omega
    have hTotLt0 : full.length + (dbs.drop (5 * fbBV.toNat)).length < 2 ^ 64 := by
      rw [hFL, List.length_drop]; omega
    refine wp_seq.mpr (storeSeqExpr_wp [b0.toBitVec] 0 full
      (dbs.drop (5 * fbBV.toNat)) fullOutBV m'
      (by rw [hFullLen', Nat.add_zero]) hYs1 hTotLt0 hm' ?_)
    intro m1 hm1
    have hm1' : (sliceBytes dst ((full ++ [b0]) ++ dbs.drop (5 * fbBV.toNat + 1)) ⋆
        (sliceBytes src sbs ⋆ R)) m1 := by
      rw [list_drop_add, List.length_singleton] at hm1; exact hm1
    refine wp_if (wp_cmpSize_const_var .lt 1#64 outTailBV m1 ?_)
    constructor
    · intro hGt1BV
      have hGt1 : 1 < suf.length := by
        have := of_decide_eq_true hGt1BV
        rw [hOTNat, show (1#64 : BitVec 64).toNat = 1 by decide] at this; exact this
      rcases hTailRest with rfl | ⟨ht2, ht3, v2, v3, hv2, hv3, hTailRest2⟩
      · exact absurd hGt1 (by simp only [List.length_cons, List.length_nil]; omega)
      have hv2_32 : v2.toNat < 32 := (b32EncodeChar_decodeChar isHex _ _ hv2).2
      have hv3_32 : v3.toNat < 32 := (b32EncodeChar_decodeChar isHex _ _ hv3).2
      have hm1Src : (sliceBytes src sbs ⋆
          (sliceBytes dst ((full ++ [b0]) ++ dbs.drop (5 * fbBV.toNat + 1)) ⋆ R)) m1 := by
        rw [sep_swap2]; exact hm1'
      have hs2 : baseSrcBV.toNat + (2#64 : BitVec 64).toNat < sbs.length := by
        rw [List.length_drop] at ht2
        rw [hBSNat, show (2#64 : BitVec 64).toNat = 2 by decide]; omega
      have hs3 : baseSrcBV.toNat + (3#64 : BitVec 64).toNat < sbs.length := by
        rw [List.length_drop] at ht3
        rw [hBSNat, show (3#64 : BitVec 64).toNat = 3 by decide]; omega
      have hdv2 : b32DecodeChar isHex
          (sbs[baseSrcBV.toNat + (2#64 : BitVec 64).toNat]'hs2) = some v2 := by
        rw [← hv2]; congr 1; rw [List.getElem_drop]; congr 1
        rw [hBSNat, show (2#64 : BitVec 64).toNat = 2 by decide]
      have hdv3 : b32DecodeChar isHex
          (sbs[baseSrcBV.toNat + (3#64 : BitVec 64).toNat]'hs3) = some v3 := by
        rw [← hv3]; congr 1; rw [List.getElem_drop]; congr 1
        rw [hBSNat, show (3#64 : BitVec 64).toNat = 3 by decide]
      refine wp_let (decValExpr_wp (b32DecodeChar isHex) baseSrcBV 2#64 flags hDecSpec
        hs2 hdv2 hm1Src ?_)
      refine wp_let (decValExpr_wp (b32DecodeChar isHex) baseSrcBV 3#64 flags hDecSpec
        hs3 hdv3 hm1Src ?_)
      refine wp_let (u8Pack3Expr_wp v1.toBitVec 3#8 6#32 v2.toBitVec 1#32 v3.toBitVec 4#32
        (by decide) (by decide) (by decide) m1 ?_)
      let b1 := UInt8.ofNat ((v1.toNat % 4) * 64 + v2.toNat * 2 + v3.toNat / 16)
      rw [b32Dec_b1 v1 v2 v3 hv2_32 hv3_32]
      have hYs2 : 1 ≤ (dbs.drop (5 * fbBV.toNat + 1)).length := by
        rw [List.length_drop]; omega
      have hTotLt1 : (full ++ [b0]).length +
          (dbs.drop (5 * fbBV.toNat + 1)).length < 2 ^ 64 := by
        rw [List.length_append, List.length_singleton, hFL, List.length_drop]
        omega
      refine wp_seq.mpr (storeSeqExpr_wp [b1.toBitVec] 1 (full ++ [b0])
        (dbs.drop (5 * fbBV.toNat + 1)) fullOutBV m1
        (by rw [List.length_append, List.length_singleton, hFullLen'])
        hYs2 hTotLt1 hm1' ?_)
      intro m2 hm2
      have hm2' : (sliceBytes dst ((full ++ [b0, b1]) ++ dbs.drop (5 * fbBV.toNat + 2)) ⋆
          (sliceBytes src sbs ⋆ R)) m2 := by
        rw [list_drop_add] at hm2
        simpa only [List.length_map, List.length_cons, List.length_nil, List.map_cons,
          List.map_nil, UInt8.ofBitVec_toBitVec, List.append_assoc, List.cons_append,
          List.nil_append] using hm2
      exact b32DecodeCore_tail2_wp flags isHex hDecSpec hBSNat hFL hFullLen' hOTNat hdLt hFit
        hfb8 hOutEq hTailRest2 hm2' hEnd
    · intro hLe1BV
      have hLe1 : suf.length ≤ 1 := by
        have := decide_eq_false_iff_not.mp hLe1BV
        rw [hOTNat, show (1#64 : BitVec 64).toNat = 1 by decide] at this; omega
      rcases hTailRest with rfl | ⟨_, _, _, _, _, _, hTailRest2⟩
      · refine wp_const (t := .void) () m1 ?_
        exact hEnd m1 (by
          have hLen1 : out.length = 5 * fbBV.toNat + 1 := by
            rw [hOutEq, List.length_append, hFL]; rfl
          rw [hLen1, hOutEq]; exact hm1')
      · rcases hTailRest2 with rfl | ⟨_, _, _, hTailRest3⟩
        · exact absurd hLe1 (by simp only [List.length_cons, List.length_nil]; omega)
        · rcases hTailRest3 with rfl | ⟨_, _, _, _, _, _, hTailRest4⟩
          · exact absurd hLe1 (by simp only [List.length_cons, List.length_nil]; omega)
          · rcases hTailRest4 with rfl | ⟨_, _, _, rfl⟩ <;>
              exact absurd hLe1 (by simp only [List.length_cons, List.length_nil]; omega)

private theorem b32DecodeCore_block_wp {outTy retTy : HareTy}
    {fDec : FnSpec [.u8, .u8] .u16} (flags : BitVec 8) (isHex : Bool)
    (hDecSpec : ∀ c : UInt8, ∀ Q' A' m',
      (∀ p, ((p &&& 0x100#16) == 0#16) = !(b32DecodeChar isHex c).isSome →
        (∀ d, b32DecodeChar isHex c = some d →
          (p &&& 0x3f#16).setWidth 8 = d.toBitVec ∧ d.toNat < 64) → Q' p m') →
      fDec ⟨flags, c.toBitVec, ()⟩ m' Q' A')
    {dst src : SliceVal} {dbs sbs full : List UInt8} {R : _root_.Mem 64 → Prop}
    {m' : _root_.Mem 64} (k fbBV : BitVec 64)
    (hkLt : k.toNat < fbBV.toNat) (_hfb8 : 8 * fbBV.toNat ≤ sbs.length)
    (hFL : full.length = 5 * fbBV.toNat) (hFitF : full.length ≤ dbs.length)
    (hsLt : sbs.length < 2 ^ 64) (hdLt : dbs.length < 2 ^ 64)
    (hBlk : b32DecodeFull isHex fbBV.toNat sbs = some full)
    (hm' : (sliceBytes dst (full.take (5 * k.toNat) ++ dbs.drop (5 * k.toNat)) ⋆
      (sliceBytes src sbs ⋆ R)) m')
    {tailExpr : Expr Val Label FnSpec retTy outTy}
    {Q : Post outTy} {Qret : Post retTy} {A : AbortPost}
    (hPost : ∀ m'', (sliceBytes dst (full.take (5 * (k + 1#64).toNat) ++
        dbs.drop (5 * (k + 1#64).toNat)) ⋆ (sliceBytes src sbs ⋆ R)) m'' →
      Expr.Wp [] Q Qret A tailExpr m'') :
    Expr.Wp [] Q Qret A
      (letₕ si := .var k <<ₕ u32 3#32;
       letₕ di := (.var k <<ₕ u32 2#32) +ₕ .var k;
       letₕ v0 := decValExpr fDec src si 0#64 flags;
       letₕ v1 := decValExpr fDec src si 1#64 flags;
       letₕ v2 := decValExpr fDec src si 2#64 flags;
       letₕ v3 := decValExpr fDec src si 3#64 flags;
       letₕ v4 := decValExpr fDec src si 4#64 flags;
       letₕ v5 := decValExpr fDec src si 5#64 flags;
       letₕ v6 := decValExpr fDec src si 6#64 flags;
       letₕ v7 := decValExpr fDec src si 7#64 flags;
       letₕ b0 := u8Pack2Expr v0 31#8 3#32 v1 2#32;
       letₕ b1 := u8Pack3Expr v1 3#8 6#32 v2 1#32 v3 4#32;
       letₕ b2 := u8Pack2Expr v3 15#8 4#32 v4 1#32;
       letₕ b3 := u8Pack3Expr v4 1#8 7#32 v5 2#32 v6 3#32;
       letₕ b4 := u8Pack2Expr v6 7#8 5#32 v7 0#32;
       (storeSeqExpr dst di 0 [b0, b1, b2, b3, b4]).seq tailExpr) m' := by
  have hm'Src : (sliceBytes src sbs ⋆
      (sliceBytes dst (full.take (5 * k.toNat) ++ dbs.drop (5 * k.toNat)) ⋆ R)) m' := by
    rw [sep_swap2]; exact hm'
  obtain ⟨hiS, hiF, v0, v1, v2, v3, v4, v5, v6, v7,
      hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, he0, he1, he2, he3, he4⟩ :=
    b32DecodeFull_getBlock isHex fbBV.toNat sbs full hBlk (i := k.toNat) hkLt
  have hv0_32 : v0.toNat < 32 := (b32EncodeChar_decodeChar isHex _ _ hv0).2
  have hv1_32 : v1.toNat < 32 := (b32EncodeChar_decodeChar isHex _ _ hv1).2
  have hv2_32 : v2.toNat < 32 := (b32EncodeChar_decodeChar isHex _ _ hv2).2
  have hv3_32 : v3.toNat < 32 := (b32EncodeChar_decodeChar isHex _ _ hv3).2
  have hv4_32 : v4.toNat < 32 := (b32EncodeChar_decodeChar isHex _ _ hv4).2
  have hv5_32 : v5.toNat < 32 := (b32EncodeChar_decodeChar isHex _ _ hv5).2
  have hv6_32 : v6.toNat < 32 := (b32EncodeChar_decodeChar isHex _ _ hv6).2
  have hv7_32 : v7.toNat < 32 := (b32EncodeChar_decodeChar isHex _ _ hv7).2
  refine wp_let (wp_shlConst k 3#32 (by decide) m' ?_)
  refine wp_let (wp_shlAdd k 2#32 (by decide) m' ?_)
  let siBV := k <<< (3#32).toNat
  let diBV := (k <<< (2#32).toNat) + k
  have hsiNat : siBV.toNat = 8 * k.toNat := bv64_mul8_toNat k (by omega)
  have hdiNat : diBV.toNat = 5 * k.toNat := bv64_mul5_toNat k (by omega)
  have hsIdx : ∀ o, o < 8 → siBV.toNat + (BitVec.ofNat 64 o).toNat < sbs.length := by
    intro o ho
    rw [hsiNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hdv : ∀ (o : Nat) (ho : o < 8) {v : UInt8},
      b32DecodeChar isHex (sbs[8 * k.toNat + o]'(by omega)) = some v →
      b32DecodeChar isHex (sbs[siBV.toNat + (BitVec.ofNat 64 o).toNat]'(hsIdx o ho)) = some v := by
    intro o ho v hv
    have hIdx : siBV.toNat + (BitVec.ofNat 64 o).toNat = 8 * k.toNat + o := by
      rw [hsiNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simpa only [hIdx] using hv
  refine wp_let (decValExpr_wp (b32DecodeChar isHex) siBV 0#64 flags hDecSpec
    (hsIdx 0 (by decide)) (hdv 0 (by decide) hv0) hm'Src ?_)
  refine wp_let (decValExpr_wp (b32DecodeChar isHex) siBV 1#64 flags hDecSpec
    (hsIdx 1 (by decide)) (hdv 1 (by decide) hv1) hm'Src ?_)
  refine wp_let (decValExpr_wp (b32DecodeChar isHex) siBV 2#64 flags hDecSpec
    (hsIdx 2 (by decide)) (hdv 2 (by decide) hv2) hm'Src ?_)
  refine wp_let (decValExpr_wp (b32DecodeChar isHex) siBV 3#64 flags hDecSpec
    (hsIdx 3 (by decide)) (hdv 3 (by decide) hv3) hm'Src ?_)
  refine wp_let (decValExpr_wp (b32DecodeChar isHex) siBV 4#64 flags hDecSpec
    (hsIdx 4 (by decide)) (hdv 4 (by decide) hv4) hm'Src ?_)
  refine wp_let (decValExpr_wp (b32DecodeChar isHex) siBV 5#64 flags hDecSpec
    (hsIdx 5 (by decide)) (hdv 5 (by decide) hv5) hm'Src ?_)
  refine wp_let (decValExpr_wp (b32DecodeChar isHex) siBV 6#64 flags hDecSpec
    (hsIdx 6 (by decide)) (hdv 6 (by decide) hv6) hm'Src ?_)
  refine wp_let (decValExpr_wp (b32DecodeChar isHex) siBV 7#64 flags hDecSpec
    (hsIdx 7 (by decide)) (hdv 7 (by decide) hv7) hm'Src ?_)
  refine wp_let (u8Pack2Expr_wp v0.toBitVec 31#8 3#32 v1.toBitVec 2#32
    (by decide) (by decide) m' ?_)
  refine wp_let (u8Pack3Expr_wp v1.toBitVec 3#8 6#32 v2.toBitVec 1#32 v3.toBitVec 4#32
    (by decide) (by decide) (by decide) m' ?_)
  refine wp_let (u8Pack2Expr_wp v3.toBitVec 15#8 4#32 v4.toBitVec 1#32
    (by decide) (by decide) m' ?_)
  refine wp_let (u8Pack3Expr_wp v4.toBitVec 1#8 7#32 v5.toBitVec 2#32 v6.toBitVec 3#32
    (by decide) (by decide) (by decide) m' ?_)
  refine wp_let (u8Pack2Expr_wp v6.toBitVec 7#8 5#32 v7.toBitVec 0#32
    (by decide) (by decide) m' ?_)
  have hiF0 : 5 * k.toNat < full.length := by omega
  have hiF1 : 5 * k.toNat + 1 < full.length := by omega
  have hiF2 : 5 * k.toNat + 2 < full.length := by omega
  have hiF3 : 5 * k.toNat + 3 < full.length := by omega
  have hb0Eq : (((v0.toBitVec &&& 31#8) <<< (3#32).toNat) ||| (v1.toBitVec >>> (2#32).toNat)) =
      (full[5 * k.toNat]'hiF0).toBitVec := by
    rw [b32Dec_b0 v0 v1 hv0_32 hv1_32, he0]
  have hb1Eq : ((((v1.toBitVec &&& 3#8) <<< (6#32).toNat) ||| (v2.toBitVec <<< (1#32).toNat)) |||
      (v3.toBitVec >>> (4#32).toNat)) = (full[5 * k.toNat + 1]'hiF1).toBitVec := by
    rw [b32Dec_b1 v1 v2 v3 hv2_32 hv3_32, he1]
  have hb2Eq : (((v3.toBitVec &&& 15#8) <<< (4#32).toNat) ||| (v4.toBitVec >>> (1#32).toNat)) =
      (full[5 * k.toNat + 2]'hiF2).toBitVec := by
    rw [b32Dec_b2 v3 v4 hv4_32, he2]
  have hb3Eq : ((((v4.toBitVec &&& 1#8) <<< (7#32).toNat) ||| (v5.toBitVec <<< (2#32).toNat)) |||
      (v6.toBitVec >>> (3#32).toNat)) = (full[5 * k.toNat + 3]'hiF3).toBitVec := by
    rw [b32Dec_b3 v4 v5 v6 hv5_32 hv6_32, he3]
  have hb4Eq : (((v6.toBitVec &&& 7#8) <<< (5#32).toNat) ||| (v7.toBitVec >>> (0#32).toNat)) =
      (full[5 * k.toNat + 4]'hiF).toBitVec := by
    rw [b32Dec_b4 v6 v7 hv7_32, he4]
  rw [hb0Eq, hb1Eq, hb2Eq, hb3Eq, hb4Eq]
  have hPrefLen : (full.take (5 * k.toNat)).length = 5 * k.toNat := by
    rw [List.length_take_of_le (by omega)]
  have hYsLen : 5 ≤ (dbs.drop (5 * k.toNat)).length := by
    rw [List.length_drop]; omega
  have hTotLt : (full.take (5 * k.toNat)).length + (dbs.drop (5 * k.toNat)).length < 2 ^ 64 := by
    rw [hPrefLen, List.length_drop]; omega
  refine wp_seq.mpr (storeSeqExpr_wp
    [(full[5 * k.toNat]'hiF0).toBitVec,
     (full[5 * k.toNat + 1]'hiF1).toBitVec,
     (full[5 * k.toNat + 2]'hiF2).toBitVec,
     (full[5 * k.toNat + 3]'hiF3).toBitVec,
     (full[5 * k.toNat + 4]'hiF).toBitVec]
    0 (full.take (5 * k.toNat)) (dbs.drop (5 * k.toNat)) diBV m'
    (by rw [hdiNat, hPrefLen, Nat.add_zero]) hYsLen hTotLt hm' ?_)
  intro m'' hm''
  have hk1 : (k + 1#64).toNat = k.toNat + 1 := by
    rw [BitVec.toNat_add]
    change (k.toNat + (1#64 : BitVec 64).toNat) % 2 ^ 64 = _
    rw [show (1#64 : BitVec 64).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
  have hDrop5 : (dbs.drop (5 * k.toNat)).drop 5 = dbs.drop (5 * (k + 1#64).toNat) := by
    rw [list_drop_add, hk1, Nat.mul_add, Nat.mul_one]
  have hPrefEq : full.take (5 * k.toNat) ++
      [(full[5 * k.toNat]'hiF0).toBitVec,
       (full[5 * k.toNat + 1]'hiF1).toBitVec,
       (full[5 * k.toNat + 2]'hiF2).toBitVec,
       (full[5 * k.toNat + 3]'hiF3).toBitVec,
       (full[5 * k.toNat + 4]'hiF).toBitVec].map UInt8.ofBitVec =
      full.take (5 * (k + 1#64).toNat) := by
    rw [hk1, list_take_5_succ k.toNat full hiF]
    simp only [List.map_cons, List.map_nil, UInt8.ofBitVec_toBitVec]
  change (sliceBytes dst ((full.take (5 * k.toNat) ++
    [(full[5 * k.toNat]'hiF0).toBitVec,
     (full[5 * k.toNat + 1]'hiF1).toBitVec,
     (full[5 * k.toNat + 2]'hiF2).toBitVec,
     (full[5 * k.toNat + 3]'hiF3).toBitVec,
     (full[5 * k.toNat + 4]'hiF).toBitVec].map UInt8.ofBitVec) ++
    (dbs.drop (5 * k.toNat)).drop 5) ⋆ (sliceBytes src sbs ⋆ R)) m'' at hm''
  rw [hDrop5, hPrefEq] at hm''
  exact hPost m'' hm''


public theorem b32DecodeCore_wp {retTy : HareTy}
    {fDec : FnSpec [.u8, .u8] .u16} {fVal : FnSpec [.slice .u8, .u8] .size} (flags : BitVec 8)
    (hDecSpec : ∀ c : UInt8, ∀ Q' A' m',
      (∀ p, ((p &&& 0x100#16) == 0#16) =
          !(b32DecodeChar ((flags &&& 1#8) != 0#8) c).isSome →
        (∀ d, b32DecodeChar ((flags &&& 1#8) != 0#8) c = some d →
          (p &&& 0x3f#16).setWidth 8 = d.toBitVec ∧ d.toNat < 64) → Q' p m') →
      fDec ⟨flags, c.toBitVec, ()⟩ m' Q' A')
    (hValSpec : ∀ (src : SliceVal) (Q' : Post .size) A' (m' : _root_.Mem 64)
        (sbs : List UInt8) (R' : _root_.Mem 64 → Prop),
      (sliceBytes src sbs ⋆ R') m' →
      (b32DecodeBytes ((flags &&& 1#8) != 0#8) ((flags &&& 2#8) != 0#8) sbs = none →
        Q' 0xffffffffffffffff#64 m') →
      (∀ out, b32DecodeBytes ((flags &&& 1#8) != 0#8) ((flags &&& 2#8) != 0#8) sbs = some out →
        out.length ≤ sbs.length → Q' (BitVec.ofNat 64 out.length) m') →
      fVal ⟨src, flags, ()⟩ m' Q' A')
    {dst src : SliceVal} {dbs sbs : List UInt8} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (hm : (sliceBytes dst dbs ⋆ (sliceBytes src sbs ⋆ R)) m)
    {Q : Post HexDecodeRetTy} {Qret : Post retTy} {A : AbortPost}
    (hQ : match b32DecodePureSpec ((flags &&& 1#8) != 0#8) ((flags &&& 2#8) != 0#8)
        dbs.length sbs with
      | .invalid => Q (ValTagged.inj Member.here.there ()) m
      | .truncated => Q (ValTagged.inj Member.here.there.there ()) m
      | .ok out =>
          ∀ m', (sliceBytes dst (out ++ dbs.drop out.length) ⋆ (sliceBytes src sbs ⋆ R)) m' →
          Q (ValTagged.inj Member.here (BitVec.ofNat 64 out.length)) m') :
    Expr.Wp [] Q Qret A (b32DecodeCore (V := Val) fDec fVal dst src flags) m := by
  let isHex := (flags &&& 1#8) != 0#8
  let usePad := (flags &&& 2#8) != 0#8
  change match b32DecodePureSpec isHex usePad dbs.length sbs with
      | .invalid => Q (ValTagged.inj Member.here.there ()) m
      | .truncated => Q (ValTagged.inj Member.here.there.there ()) m
      | .ok out =>
          ∀ m', (sliceBytes dst (out ++ dbs.drop out.length) ⋆ (sliceBytes src sbs ⋆ R)) m' →
          Q (ValTagged.inj Member.here (BitVec.ofNat 64 out.length)) m'
    at hQ
  have hmSrc : (sliceBytes src sbs ⋆ (sliceBytes dst dbs ⋆ R)) m := by rw [sep_swap2]; exact hm
  have hSProps := sliceBytes_props_of_sep hmSrc
  have hDProps := sliceBytes_props_of_sep hm
  have hsLen : src.len.toNat = sbs.length := hSProps.2.1
  have hdLen : dst.len.toNat = dbs.length := hDProps.2.1
  have hsLt : sbs.length < 2 ^ 64 := hsLen ▸ src.len.isLt
  have hdLt : dbs.length < 2 ^ 64 := hdLen ▸ dst.len.isLt
  unfold b32DecodeCore
  refine wp_let (wp_call_validate src flags m (hValSpec src _ _ m sbs (sliceBytes dst dbs ⋆ R)
    hmSrc ?_ ?_))
  · intro hNone
    change b32DecodeBytes isHex usePad sbs = none at hNone
    refine wp_if (wp_cmpSize .eq 0xffffffffffffffff#64 0xffffffffffffffff#64 m
      ⟨fun _ => ?_, fun hf => absurd (by decide :
        HareCmp.evalBits false HareCmp.eq 0xffffffffffffffff#64 0xffffffffffffffff#64 = true)
        (Bool.eq_false_iff.mp hf)⟩)
    refine wp_mkTagged_const (ts := [.size, errInvalid, errTruncated]) Member.here.there () m ?_
    dsimp only [b32DecodePureSpec] at hQ; rw [hNone] at hQ; exact hQ
  · intro out hDec hOutLe
    change b32DecodeBytes isHex usePad sbs = some out at hDec
    have hOutLtMax : out.length < 2 ^ 64 - 1 := by
      rcases hs : sbs with _ | ⟨x, xs⟩
      · rw [hs] at hDec; dsimp only [b32DecodeBytes] at hDec; cases hDec; decide
      · have hlt := (b32DecodeBytes_ne_nil_lt isHex usePad (x :: xs) out
          (List.cons_ne_nil _ _) (hs ▸ hDec)).2
        have hLenEq : (x :: xs).length = sbs.length := congrArg List.length hs.symm
        omega
    let outBV := BitVec.ofNat 64 out.length
    have hOutBVNat : outBV.toNat = out.length := by
      dsimp [outBV]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hNotInv : (HareCmp.evalBits false HareCmp.eq outBV 0xffffffffffffffff#64) = false := by
      dsimp [HareCmp.evalBits]; rw [beq_false_of_ne]
      intro h; have := congrArg BitVec.toNat h
      rw [hOutBVNat, show (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 by decide] at this
      omega
    refine wp_if (wp_cmpSize .eq outBV 0xffffffffffffffff#64 m ?_)
    constructor
    · intro ht; exact absurd ht (by rw [hNotInv]; decide)
    · intro _
      refine wp_let (wp_sliceLen (t := .u8) dst m ?_)
      refine wp_if (wp_var_lt dst.len outBV m ?_)
      constructor
      · intro hShortBV
        have hShort : dbs.length < out.length := by
          have := of_decide_eq_true hShortBV
          rw [hdLen, hOutBVNat] at this; exact this
        refine wp_mkTagged_const (ts := [.size, errInvalid, errTruncated])
          Member.here.there.there () m ?_
        dsimp only [b32DecodePureSpec] at hQ; rw [hDec] at hQ
        simp only [hShort, ↓reduceIte] at hQ; exact hQ
      · intro hFitBV
        have hFit : out.length ≤ dbs.length := by
          have := decide_eq_false_iff_not.mp hFitBV
          rw [hdLen, hOutBVNat] at this; omega
        have hNotShort : ¬(dbs.length < out.length) := by omega
        dsimp only [b32DecodePureSpec] at hQ; rw [hDec] at hQ
        simp only [hNotShort, ↓reduceIte] at hQ
        refine wp_if (wp_cmpSize .eq outBV 0#64 m ?_)
        constructor
        · intro hzBV
          have hOut0 : out.length = 0 := by
            have := congrArg BitVec.toNat (of_decide_eq_true hzBV)
            dsimp only [outBV] at this; rw [hOutBVNat] at this; exact this
          have hOutNil : out = [] := List.eq_nil_of_length_eq_zero hOut0
          subst hOutNil
          refine wp_mkTagged_const (ts := [.size, errInvalid, errTruncated]) Member.here 0#64 m ?_
          refine hQ m ?_
          simpa only [List.nil_append, List.length_nil, List.drop_zero] using hm
        · intro hnzBV
          have hOutPos : 0 < out.length := by
            by_cases h0 : out.length = 0
            · exfalso; apply decide_eq_false_iff_not.mp hnzBV
              apply BitVec.eq_of_toNat_eq; rw [hOutBVNat, h0]; rfl
            · omega
          have hsNeNil : sbs ≠ [] := by
            intro hs0; subst hs0; dsimp only [b32DecodeBytes] at hDec; cases hDec; cases hOutPos
          obtain ⟨full, suf, hFull, hSuf, hOutEq, hFullLen, hSufSh⟩ :=
            b32DecodeBytes_decompose isHex usePad sbs out hsNeNil hDec
          refine wp_let (wp_sliceLen (t := .u8) src m ?_)
          refine wp_let (wp_bitFlag flags 2#8 m ?_)
          refine wp_let (wp_shrConst src.len 3#32 (by decide) m ?_)
          have hqNat : (src.len >>> (3#32).toNat).toNat = sbs.length / 8 := by
            rw [bv64_shr3_toNat, hsLen]
          refine wp_let (wp_fullBlocks usePad (src.len >>> (3#32).toNat) m ?_)
          let fbBV := if usePad then
            (src.len >>> (3#32).toNat) - 1#64 else (src.len >>> (3#32).toNat)
          have hfbNat : fbBV.toNat = if usePad then sbs.length / 8 - 1 else sbs.length / 8 := by
            by_cases hP : usePad = true
            · simp only [fbBV, hP, ↓reduceIte]
              have hv : sbs.length % 8 = 0 := by
                by_cases hbad : sbs.length % 8 ≠ 0
                · have := b32DecodeBytes_badLen isHex true sbs hsNeNil hbad
                  rw [hP] at hDec; rw [this] at hDec; cases hDec
                · omega
              have hPos : 0 < sbs.length := by
                cases sbs with
                | nil => exact absurd rfl hsNeNil
                | cons _ _ => exact Nat.zero_lt_succ _
              have hqPos : 1 ≤ (src.len >>> (3#32).toNat).toNat := by rw [hqNat]; omega
              have hle1 : (1#64 : BitVec 64) ≤ src.len >>> (3#32).toNat := by
                rw [BitVec.le_def, show (1#64 : BitVec 64).toNat = 1 by decide]; exact hqPos
              rw [BitVec.toNat_sub_of_le hle1, hqNat, show (1#64 : BitVec 64).toNat = 1 by decide]
            · have hPf : usePad = false := Bool.eq_false_iff.mpr hP
              simp only [fbBV, hPf, Bool.false_eq_true, ↓reduceIte, hqNat]
          have hfb8 : 8 * fbBV.toNat ≤ sbs.length := by
            rw [hfbNat]; cases usePad
            · change 8 * (sbs.length / 8) ≤ sbs.length; omega
            · change 8 * (sbs.length / 8 - 1) ≤ sbs.length; omega
          have hFullOutLt : 5 * fbBV.toNat ≤ out.length := by
            rw [hOutEq, List.length_append, hFullLen, hfbNat]; omega
          refine wp_let (wp_shlAdd fbBV 2#32 (by decide) m ?_)
          let fullOutBV := (fbBV <<< (2#32).toNat) + fbBV
          have hfoNat : fullOutBV.toNat = 5 * fbBV.toNat := bv64_mul5_toNat fbBV (by omega)
          dsimp only [Expr.forWhile]
          conv => whnf
          intro Inv hInd
          let I : BitVec 64 → _root_.Mem 64 → Prop := fun k m' =>
            k.toNat ≤ fbBV.toNat ∧
            (sliceBytes dst (full.take (5 * k.toNat) ++ dbs.drop (5 * k.toNat)) ⋆
              (sliceBytes src sbs ⋆ R)) m'
          let μ : BitVec 64 → _root_.Mem 64 → Nat := fun k _ => fbBV.toNat - k.toNat
          have hBase : I 0#64 m :=
            ⟨Nat.zero_le _, by simpa only [BitVec.toNat_zero, Nat.mul_zero, List.take_zero,
              List.nil_append, List.drop_zero] using hm⟩
          refine loop_inv_of_measure I μ Inv (fun k m' ⟨hkLe, hm'⟩ hRec => ?_) hBase
          apply hInd k m'
          refine wp_if (wp_var_lt k fbBV m' ?_)
          constructor
          · intro hkLtBV
            have hkLt : k.toNat < fbBV.toNat := of_decide_eq_true hkLtBV
            have hFull' : b32DecodeFull isHex fbBV.toNat sbs = some full := by
              rw [hfbNat]; exact hFull
            have hFL' : full.length = 5 * fbBV.toNat := by rw [hFullLen, ← hfbNat]
            refine b32DecodeCore_block_wp flags isHex hDecSpec k fbBV
              hkLt hfb8 hFL' (by omega) hsLt hdLt hFull' hm' ?_
            intro m'' hm''Clean
            have hk1 : (k + 1#64).toNat = k.toNat + 1 := by
              rw [BitVec.toNat_add]
              change (k.toNat + (1#64 : BitVec 64).toNat) % 2 ^ 64 = _
              rw [show (1#64 : BitVec 64).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
            dsimp only [Expr.Wp]
            exact hRec (k + 1#64) m'' ⟨by rw [hk1]; omega, hm''Clean⟩
              (by dsimp only [μ]; rw [hk1]; omega)
          · intro hkGeBV
            have hkGe : fbBV.toNat ≤ k.toNat := by
              have := decide_eq_false_iff_not.mp hkGeBV; omega
            have hkEq : k.toNat = fbBV.toNat := by omega
            rw [hkEq] at hm'
            dsimp only [Expr.Wp, unwind, List.length_nil, Nat.sub_zero]
            have hTail := b32DecodeCore_tail_wp (Qret := Qret) (A := A) flags isHex usePad
              hDecSpec hm' hOutBVNat hfoNat hfbNat hsLen hsLt hdLt hFit hOutEq hFullLen
              hFullOutLt hfb8 hSufSh hQ
            dsimp only [Expr.Wp] at hTail
            exact hTail

end LeanQbe.T.Frontend.Hare.Std
