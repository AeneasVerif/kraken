/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.Arith

/-!
# Shared Pure Helpers for `Proofs.Definition` DFa1 (`Proofs.Definition.Fa1Basic`)

Pure BitVec, arithmetic, index-calculation, and `FidK6BufOk` preservation lemmas shared
across the DFa1 FrameCalc proofs (`0` `Proof.*` imports, `0` `Src.*` imports, `0` `public section`,
`set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. `fidK6MaxV` BitVec 64 Equivalence -/

private theorem fid_bv64_and_not63 (x : BitVec 64) :
    (x &&& 0xFFFFFFFFFFFFFFC0#64).toNat = x.toNat / 64 * 64 := by
  have heq : x &&& 0xFFFFFFFFFFFFFFC0#64 = (x >>> (6 : Nat)) <<< (6 : Nat) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi,
      decide_true, Bool.true_and]
    by_cases h6 : i < 6
    · have hf : (0xFFFFFFFFFFFFFFC0#64).getLsbD i = false := by revert i hi h6; decide
      simp [h6, hf]
    · have ht : (0xFFFFFFFFFFFFFFC0#64).getLsbD i = true := by
        have hge : 6 ≤ i := by omega
        revert i hi h6 hge; decide
      simp [h6, ht]; rw [Nat.add_sub_cancel' (by omega)]
  rw [heq]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  have := x.isLt; rw [Nat.mod_eq_of_lt (by omega)]

public theorem fidK6MaxV_bv64_eq {cap : Nat} (hlt : cap < 2 ^ 64) :
    let cap64 := BitVec.ofNat 64 cap
    let r64 : BitVec 64 :=
      if cap64 < 16384#64 then 0#64
      else if 524288#64 ≤ cap64 then 8192#64
      else
        let raw := ((cap64 - 4224#64) / 64#64) &&& 0xFFFFFFFFFFFFFFC0#64
        if raw < 256#64 then 256#64 else if 8192#64 < raw then 8192#64 else raw
    r64 = BitVec.ofNat 64 (fidK6MaxV cap) := by
  dsimp only; unfold fidK6MaxV
  by_cases h1 : cap < 16384
  · have hb1 : BitVec.ofNat 64 cap < 16384#64 := by
      change (BitVec.ofNat 64 cap).toNat < (16384#64).toNat; bv_omega
    simp [h1, hb1]
  · have hb1 : ¬ BitVec.ofNat 64 cap < 16384#64 := by
      change ¬ (BitVec.ofNat 64 cap).toNat < (16384#64).toNat; bv_omega
    simp only [h1, hb1, ↓reduceIte]
    by_cases h2 : 524288 ≤ cap
    · have hb2 : 524288#64 ≤ BitVec.ofNat 64 cap := by
        change (524288#64).toNat ≤ (BitVec.ofNat 64 cap).toNat; bv_omega
      simp [h2, hb2]
    · have hb2 : ¬ 524288#64 ≤ BitVec.ofNat 64 cap := by
        change ¬ (524288#64).toNat ≤ (BitVec.ofNat 64 cap).toNat; bv_omega
      simp only [h2, hb2, ↓reduceIte]
      have hsub : (BitVec.ofNat 64 cap - 4224#64).toNat = cap - 4224 := by bv_omega
      have hdiv : ((BitVec.ofNat 64 cap - 4224#64) / 64#64).toNat = (cap - 4224) / 64 := by
        rw [BitVec.toNat_udiv, hsub]; rfl
      have hraw : (((BitVec.ofNat 64 cap - 4224#64) / 64#64) &&& 0xFFFFFFFFFFFFFFC0#64).toNat =
          ((cap - 4224) / 64) / 64 * 64 := by
        rw [fid_bv64_and_not63, hdiv]
      apply BitVec.eq_of_toNat_eq
      by_cases hr1 : ((cap - 4224) / 64) / 64 * 64 < 256
      · have hb :
            (((BitVec.ofNat 64 cap - 4224#64) / 64#64) &&& 0xFFFFFFFFFFFFFFC0#64) < 256#64 := by
          change (((BitVec.ofNat 64 cap - 4224#64) / 64#64) &&& 0xFFFFFFFFFFFFFFC0#64).toNat < 256
          rw [hraw]; exact hr1
        simp only [hb, ↓reduceIte]
        rw [show max 256 (min 8192 (((cap - 4224) / 64) / 64 * 64)) = 256 by omega]
      · have hb :
            ¬ (((BitVec.ofNat 64 cap - 4224#64) / 64#64) &&& 0xFFFFFFFFFFFFFFC0#64) < 256#64 := by
          change ¬ (((BitVec.ofNat 64 cap - 4224#64) / 64#64) &&&
            0xFFFFFFFFFFFFFFC0#64).toNat < 256
          rw [hraw]; exact hr1
        simp only [hb, ↓reduceIte]
        by_cases hr2 : 8192 < ((cap - 4224) / 64) / 64 * 64
        · have hb2 : (8192#64 : BitVec 64) <
              (((BitVec.ofNat 64 cap - 4224#64) / 64#64) &&& 0xFFFFFFFFFFFFFFC0#64) := by
            change 8192 < (((BitVec.ofNat 64 cap - 4224#64) / 64#64) &&&
              0xFFFFFFFFFFFFFFC0#64).toNat
            rw [hraw]; exact hr2
          simp only [hb2, ↓reduceIte]
          rw [show max 256 (min 8192 (((cap - 4224) / 64) / 64 * 64)) = 8192 by omega]
        · have hb2 : ¬ (8192#64 : BitVec 64) <
              (((BitVec.ofNat 64 cap - 4224#64) / 64#64) &&& 0xFFFFFFFFFFFFFFC0#64) := by
            change ¬ 8192 < (((BitVec.ofNat 64 cap - 4224#64) / 64#64) &&&
              0xFFFFFFFFFFFFFFC0#64).toNat
            rw [hraw]; exact hr2
          simp only [hb2, ↓reduceIte, hraw, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega)]; omega

/-! ## 2. BitVec & Arithmetic Helpers -/

public theorem fa1_bv32_lshr1 (x : BitVec 32) : (x >>> 1#32).toNat = x.toNat / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem fa1_bv32_shl1 {x : BitVec 32} (hx : 2 * x.toNat < 2 ^ 32) :
    (x <<< 1#32).toNat = 2 * x.toNat := by
  change (x <<< 1).toNat = 2 * x.toNat
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

public theorem fa1_bv32_shl2 {x : BitVec 32} (hx : 4 * x.toNat < 2 ^ 32) :
    (x <<< 2#32).toNat = 4 * x.toNat := by
  change (x <<< 2).toNat = 4 * x.toNat
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

public theorem fa1_bv32_shl1_or1 {x : BitVec 32} (hx : 2 * x.toNat + 1 < 2 ^ 32) :
    ((x <<< 1#32) ||| 1#32).toNat = 2 * x.toNat + 1 := by
  have h1 : (x <<< 1#32).toNat = 2 * x.toNat := fa1_bv32_shl1 (by omega)
  rw [BitVec.toNat_or, h1, show (1#32 : BitVec 32).toNat = 1 from rfl]
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero =>
    rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.mul_mod_right]
    simp [show (2 * x.toNat + 1) % 2 = 1 by omega]
  | succ j =>
    rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    simp [Nat.mul_add_div (by omega : 0 < 2)]

public theorem fa1_bv32_xor1_toNat (l : BitVec 32) :
    (l ^^^ 1#32).toNat = l.toNat + 1 - 2 * (l.toNat % 2) := by
  rw [BitVec.toNat_xor, show (1#32 : BitVec 32).toNat = 1 from rfl]
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero =>
    rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one l.toNat with h | h
    · simp [h]; omega
    · simp [h, show l.toNat + 1 - 2 = l.toNat - 1 by omega]; omega
  | succ j =>
    rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have hdiv : (l.toNat + 1 - 2 * (l.toNat % 2)) / 2 = l.toNat / 2 := by
      rcases Nat.mod_two_eq_zero_or_one l.toNat with h | h <;> simp [h] <;> omega
    simp [hdiv]

public theorem fa1_bv32_xor1_lt {n : Nat} (l : BitVec 32) (hl : l.toNat < 2 * n) :
    (l ^^^ 1#32).toNat < 2 * n := by
  rw [fa1_bv32_xor1_toNat]
  rcases Nat.mod_two_eq_zero_or_one l.toNat with h | h <;> omega

public theorem fa1_bv32_add1 {x : BitVec 32} (hx : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

public theorem fa1_bv32_sub1 {x : BitVec 32} (hx : 0 < x.toNat) :
    (x - 1#32).toNat = x.toNat - 1 := by
  have := x.isLt; bv_omega

public theorem fa1_bv32_and_ffff (x : BitVec 32) :
    (x &&& 0xFFFF#32).toNat = x.toNat % 65536 := by
  rw [BitVec.toNat_and, show (0xFFFF#32 : BitVec 32).toNat = 2 ^ 16 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

public theorem fa1_bv32_and_ffff_le (x : BitVec 32) :
    (x &&& 0xFFFF#32).toNat ≤ 65535 := by
  rw [fa1_bv32_and_ffff]; omega

public theorem fa1_bv32_and_litMask (x : BitVec 32) :
    (x &&& 0x7FFFFFFF#32).toNat = x.toNat % 2 ^ 31 := by
  rw [BitVec.toNat_and, show (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

public theorem fa1_slot_xor1_lt (w : BitVec 32) :
    ((w &&& 1#32) ^^^ 1#32).toNat < 2 := by
  have h1 : (w &&& 1#32).toNat < 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl]
    have := Nat.and_le_right (n := w.toNat) (m := 1); omega
  exact fa1_bv32_xor1_lt (w &&& 1#32) (n := 1) h1

public theorem fa1_arr32_mul4_div4 (idx : BitVec 32) :
    (idx.setWidth 64 * 4#64).toNat / 4 = idx.toNat := by
  have h1 := bv32_setWidth64_toNat idx
  have hlt := idx.isLt
  rw [BitVec.toNat_mul, h1, show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega)]
  omega

public theorem fa1_k6_off_k (mv : BitVec 32) {k : Nat}
    (hmv : mv.toNat ≤ 8192) (hk : k ≤ 45) :
    (4224#32 + BitVec.ofNat 32 k * mv).toNat = 4224 + k * mv.toNat := by
  have hkm : k * mv.toNat ≤ 45 * 8192 := Nat.mul_le_mul hk hmv
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 4224 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : k * mv.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 4224 + k * mv.toNat < 2 ^ 32)]

public theorem fa1_k6_off_add (mv : BitVec 32) {k : Nat} (x : BitVec 32)
    (hmv : mv.toNat ≤ 8192) (hk : k ≤ 45) (hx : x.toNat < 2 ^ 30) :
    (4224#32 + BitVec.ofNat 32 k * mv + x).toNat = 4224 + k * mv.toNat + x.toNat := by
  have hkm : k * mv.toNat ≤ 45 * 8192 := Nat.mul_le_mul hk hmv
  rw [BitVec.toNat_add, fa1_k6_off_k mv hmv hk, Nat.mod_eq_of_lt (by omega)]

public theorem fa1_k6_off_add2 (mv x y : BitVec 32) {k : Nat}
    (hmv : mv.toNat ≤ 8192) (hk : k ≤ 45) (hxy : x.toNat + y.toNat < 2 ^ 30) :
    (4224#32 + BitVec.ofNat 32 k * mv + x + y).toNat =
      4224 + k * mv.toNat + x.toNat + y.toNat := by
  have hkm : k * mv.toNat ≤ 45 * 8192 := Nat.mul_le_mul hk hmv
  rw [BitVec.toNat_add, BitVec.toNat_add, fa1_k6_off_k mv hmv hk,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

end LeanQbe.T.Examples.Kissat.Proofs.Definition