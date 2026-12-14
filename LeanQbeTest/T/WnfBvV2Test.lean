/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Unit Tests for FrameCalc V2.10 Rank #2 (`wnf_omega` V2 + `wnf_bv` + `Std.C0` Re-exports)

Covers:
1. Tier-0 modular affine fast path (unconditional pointer-stride equalities, no overflow bounds).
2. Symbolic shift-mask (`x &&& ((1#w <<< s) - 1#w)`), `zeroExtend`, `extractLsb'`, `append` (`++`).
3. 8-polarity `ult`/`ule`/`slt`/`sle`, `bne`, `signExtend`, `toInt` ↔ `toNat`, `Int64`.
4. Tier-3 `BvBitCoreTactics` bitfield & `getLsbD` closure (`lrat_pack_*`, `and_not_three_*`).
5. Zero-extra-import `Std.C0` re-exports (`fc_same`, `bytesOf_i64_inj`, `bytes_to_array64`).
6. Strict `<= std3` axiom verification.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.WnfBvV2Test

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC

/-! ## 1. Tier-0 Modular Pointer-Stride & Ring Fast Path (Zero Overflow Bounds!) -/

theorem tier0_ptr_mul8 (p : BitVec 64) (k : Nat) :
    p + BitVec.ofNat 64 k * 8#64 = p + BitVec.ofNat 64 (8 * k) := by
  wnf_omega

theorem tier0_ptr_add_mul8 (p : BitVec 64) (k1 k2 : Nat) :
    p + BitVec.ofNat 64 (8 * k1) + BitVec.ofNat 64 k2 * (8 : BitVec 64) =
      p + BitVec.ofNat 64 (8 * (k1 + k2)) := by
  wnf_omega

theorem tier0_ptr_shl4_chain (base : BitVec 64) (nS nY nN : Nat) :
    ((base + 64#64 + BitVec.ofNat 64 (16 * (nS + nY))) + (BitVec.ofNat 64 nN <<< 4)) =
      base + BitVec.ofNat 64 (64 + 16 * (nS + nY + nN)) := by
  wnf_omega

theorem tier0_bv_ring_sub (total need len : BitVec 64) :
    total + need + (len - need) = total + len := by
  wnf_omega

theorem tier0_concrete_affine_ne (p : BitVec 64) :
    p + 168#64 + 32#64 = p + 200#64 ∧ p + 8#64 ≠ p + 16#64 := by
  wnf_bv

/-! ## 2. Symbolic Shift-Mask, `extractLsb'`, `append`, & `zeroExtend` -/

theorem sym_shift_mask_64 (x s : BitVec 64) (hs : s.toNat < 64) :
    ((1#64 <<< s) - 1#64).toNat = 2 ^ s.toNat - 1 ∧
    (x &&& ((1#64 <<< s) - 1#64)).toNat = x.toNat % 2 ^ s.toNat := by
  wnf_bv

theorem extract_append_pack32 (b3 b2 b1 b0 : BitVec 8) :
    (b3 ++ (b2 ++ (b1 ++ b0))).extractLsb' 0 8 = b0 ∧
    (b3 ++ (b2 ++ (b1 ++ b0))).extractLsb' 8 8 = b1 ∧
    (b3 ++ (b2 ++ (b1 ++ b0))).extractLsb' 16 8 = b2 ∧
    (b3 ++ (b2 ++ (b1 ++ b0))).extractLsb' 24 8 = b3 := by
  wnf_bv

theorem int64_zeroExtend_roundtrip (a : BitVec 32) :
    (Int64.ofBitVec (a.zeroExtend 64)).toUInt64.toNat = a.toNat ∧
    (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.setWidth 32 = a := by
  wnf_bv

/-! ## 3. 8-Polarity Comparisons, `signExtend`, & Signed `toInt` Bridges -/

theorem signed_diff_and_sum (ae be am bm : BitVec 64)
    (hae : Int.ofNat ae.toInt.natAbs ≤ 536870912)
    (hbe : Int.ofNat be.toInt.natAbs ≤ 536870912)
    (hle : be.toInt ≤ ae.toInt)
    (ham : Int.ofNat am.toInt.natAbs ≤ 1152921504606846975)
    (hbm : Int.ofNat bm.toInt.natAbs ≤ 1152921504606846975) :
    (ae - be).toInt = ae.toInt - be.toInt ∧
    (ae - be).toNat = (ae.toInt - be.toInt).toNat ∧
    (am + bm).toInt = am.toInt + bm.toInt := by
  wnf_bv

theorem eight_polarity_cmp (a b : BitVec 64)
    (h1 : a.ult b = false) (h2 : (a != b) = true) :
    b.toNat < a.toNat ∧ (a.ule b = false) := by
  wnf_bv

theorem bool_decide_ule (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  wnf_bv

/-! ## 4. Tier-3 `BvBitCore` Bitfield & `getLsbD` Closure -/

theorem tier3_pack_lo_hi (old stamp : BitVec 64) (hs : stamp.toNat < 2 ^ 32) :
    (((old &&& 0xFFFFFFFF00000000#64) ||| stamp) &&& 0xFFFFFFFF#64) = stamp ∧
    (((old &&& 0xFFFFFFFF00000000#64) ||| stamp) >>> 32) = (old >>> 32) ∧
    (((old &&& 0xFFFFFFFF#64) ||| (stamp <<< 32)) &&& 0xFFFFFFFF#64) = (old &&& 0xFFFFFFFF#64) ∧
    (((old &&& 0xFFFFFFFF#64) ||| (stamp <<< 32)) >>> 32) = stamp := by
  wnf_bv

theorem tier3_hdr_decode_and_or (n : Nat) (neg : BitVec 64)
    (hn : n < 2 ^ 28) (hneg : neg = 0#64 ∨ neg = 1#64) :
    (BitVec.ofNat 64 n <<< (1 : Nat)) ||| neg = BitVec.ofNat 64 (2 * n + neg.toNat) := by
  wnf_bv

theorem tier3_getLsbD_mask (a : BitVec 32) (heven : a.getLsbD 0 = false) :
    a &&& ~~~1#32 = a ∧ (a &&& ~~~1#32) &&& ~~~1#32 = a &&& ~~~1#32 := by
  wnf_bv

/-! ## 5. Zero-Extra-Import `Std.C0` Re-exports (`fc_same` & `bytesOf_i64_inj`) -/

private structure DemoRec where
  a : Nat
  b : Nat
  c : Nat

theorem std_c0_fc_same_reexport (r : DemoRec) :
    let r' := { r with b := 42 }
    r'.a = r.a ∧ r'.c = r.c := by
  dsimp only
  fc_same

theorem std_c0_bytes_reexport (xs ys : List (BitVec 64)) (h : xs.length = ys.length)
    (heq : bytesOf (t := i64) xs = bytesOf (t := i64) ys) : xs = ys :=
  bytesOf_i64_inj h heq

#assert_std3 tier0_ptr_mul8
#assert_std3 tier0_ptr_add_mul8
#assert_std3 tier0_ptr_shl4_chain
#assert_std3 tier0_bv_ring_sub
#assert_std3 tier0_concrete_affine_ne
#assert_std3 sym_shift_mask_64
#assert_std3 extract_append_pack32
#assert_std3 int64_zeroExtend_roundtrip
#assert_std3 signed_diff_and_sum
#assert_std3 eight_polarity_cmp
#assert_std3 bool_decide_ule
#assert_std3 tier3_pack_lo_hi
#assert_std3 tier3_hdr_decode_and_or
#assert_std3 tier3_getLsbD_mask
#assert_std3 std_c0_fc_same_reexport
#assert_std3 std_c0_bytes_reexport

end LeanQbeTest.T.WnfBvV2Test
