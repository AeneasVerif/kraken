/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.TwosComp
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-! # Tests for Symbolic-Base Horner & `Bool`-Guarded Two's-Complement (`Logic.TwosComp`) -/

set_option autoImplicit false

namespace LeanQbeTest.T.TwosCompTest

open LeanQbe.T

/-! ## 1. Symbolic-Base Horner (`256`-bit / `320`-bit / Arbitrary `w * n` Without Reduction) -/

private theorem limbsVal_lt_powBase {w : Nat} (xs : List (BitVec w)) :
    limbsVal xs < powBase w xs.length := by
  rw [limbsVal_eq_evalLimbs]
  simpa [List.length_map] using evalLimbs_lt_powBase (xs.map BitVec.toNat) (fun z hz => by
    rcases List.mem_map.mp hz with ⟨v, _, rfl⟩
    exact v.isLt)

theorem horner_256_symbolic (xs : List (BitVec 64)) (hlen : xs.length = 4) :
    limbsVal xs < powBase 64 4 := by
  simpa [hlen] using limbsVal_lt_powBase xs

theorem horner_320_symbolic (xs : List (BitVec 64)) (hlen : xs.length = 5) :
    limbsVal xs < powBase 64 5 := by
  simpa [hlen] using limbsVal_lt_powBase xs

theorem horner_pow_mul_symbolic (w n : Nat) (xs : List (BitVec w)) (hlen : xs.length = n) :
    limbsVal xs < 2 ^ (w * n) := by
  rw [pow_mul_eq_powBase, ← hlen]
  exact limbsVal_lt_powBase xs

theorem evalLimbs_ofNat_lt_4 (a b c d w : Nat)
    (ha : a < 2 ^ w) (hb : b < 2 ^ w) (hc : c < 2 ^ w) (hd : d < 2 ^ w) :
    limbsVal ([a, b, c, d].map (BitVec.ofNat w)) = evalLimbs w [a, b, c, d] := by
  apply evalLimbs_ofNat_lt
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> assumption

theorem evalLimbs_append_symbolic (w : Nat) (xs ys : List Nat) :
    evalLimbs w (xs ++ ys) = evalLimbs w xs + powBase w xs.length * evalLimbs w ys := by
  rw [evalLimbs_append, pow_mul_eq_powBase]

/-! ## 2. Parametric Multi-Limb `limbsTwosComp` (`n ∈ {1, 4, 6, 7}`) -/

theorem limbsTwosComp_n1_bounds {w : Nat} (hw : 0 < w) (a : BitVec w) :
    -((2 : Int) ^ (w * 1 - 1)) ≤ limbsTwosComp [a] ∧
      limbsTwosComp [a] < (2 : Int) ^ (w * 1 - 1) :=
  limbsTwosComp_bounds hw (xs := [a]) (by simp)

theorem limbsTwosComp_n4_mod2 {w : Nat} (hw : 0 < w) (a b c d : BitVec w) :
    decide (a &&& 1 ≠ 0) = decide (limbsTwosComp [a, b, c, d] % 2 = 1) :=
  limbsTwosComp_mod2 hw

theorem limbsTwosComp_n6_add_neg {w : Nat} (hw : 0 < w) (xs ys rs ss : List (BitVec w))
    (hxn : xs.length = 6) (hyn : ys.length = 6) (hrn : rs.length = 6) (hsn : ss.length = 6)
    (hadd : false.toNat * 2 ^ (w * xs.length) + limbsVal ss = limbsVal xs + limbsVal ys)
    (hsum : (limbsVal rs + limbsVal ss) % 2 ^ (w * ss.length) = 0)
    (hlo : -((2 : Int) ^ (w * xs.length - 1)) ≤ limbsTwosComp xs + limbsTwosComp ys)
    (hhi : limbsTwosComp xs + limbsTwosComp ys < (2 : Int) ^ (w * xs.length - 1))
    (hnc : limbsTwosComp ss ≠ -((2 : Int) ^ (w * ss.length - 1))) :
    limbsTwosComp rs = -(limbsTwosComp xs + limbsTwosComp ys) := by
  have h1 : limbsTwosComp ss = limbsTwosComp xs + limbsTwosComp ys :=
    limbsTwosComp_add_of_carry hw (by omega) (by omega) (by omega) hadd hlo hhi
  have h2 : limbsTwosComp rs = -limbsTwosComp ss :=
    limbsTwosComp_neg_of_mod_zero hw (by omega) (by omega) hsum hnc
  rw [h2, h1]

theorem limbsTwosComp_n7_ashr1 {w : Nat} (hw : 0 < w) (a b c d e f g : BitVec w) :
    limbsTwosComp (limbsAshr1 [a, b, c, d, e, f, g]) =
      limbsTwosComp [a, b, c, d, e, f, g] / 2 :=
  limbsTwosComp_ashr1 hw (by simp)

/-! ## 3. Saturated Multi-Limb Model (`evalTwosComp`, `sat*`) -/

theorem sat_roundtrip_examples :
    evalTwosComp 4 (satZero 4) = 0 ∧
    evalTwosComp 4 (satOne 4) = 1 ∧
    evalTwosComp 4 (satOpp 4 (satOne 4)) = -1 ∧
    evalTwosComp 4 (satAdd 4 [3, 0, 0, 0] (satOpp 4 [5, 0, 0, 0])) = -2 ∧
    evalTwosComp 4 (satAshr1 4 (satOpp 4 [7, 0, 0, 0])) = -4 ∧
    evalTwosComp 4 (satSelect true [1, 0] [2, 0]) = 2 ∧
    satMod2 (satOpp 4 [3, 0, 0, 0]) = true := by
  decide

theorem evalTwosComp_satAdd_neg_chain {w : Nat} (hw : 0 < w) (xs ys : List Nat)
    (hn : 0 < xs.length) (hlen : xs.length = ys.length)
    (hxb : ∀ x ∈ xs, x < 2 ^ w) (hnc : evalTwosComp w xs ≠ -((2 : Int) ^ (w * xs.length - 1)))
    (hlo : -((2 : Int) ^ (w * xs.length - 1)) ≤ evalTwosComp w (satOpp w xs) + evalTwosComp w ys)
    (hhi : evalTwosComp w (satOpp w xs) + evalTwosComp w ys < (2 : Int) ^ (w * xs.length - 1)) :
    evalTwosComp w (satAdd w (satOpp w xs) ys) = evalTwosComp w ys - evalTwosComp w xs := by
  have hopp := evalTwosComp_satOpp hw hn hxb hnc
  have hoxlen : (satOpp w xs).length = ys.length := by rw [satOpp_length w hn, hlen]
  have hadd := evalTwosComp_satAdd hw (by simpa [satOpp_length w hn] using hn) hoxlen
    (by simpa [satOpp_length w hn] using hlo) (by simpa [satOpp_length w hn] using hhi)
  rw [hadd, hopp]
  omega

theorem evalTwosComp_satAshr1_mod2 {w : Nat} (hw : 0 < w) {xs : List Nat}
    (hn : 0 < xs.length) (hxb : ∀ x ∈ xs, x < 2 ^ w) :
    evalTwosComp w (satAshr1 w xs) = evalTwosComp w xs / 2 ∧
    satMod2 xs = decide (evalTwosComp w xs % 2 = 1) :=
  ⟨evalTwosComp_satAshr1 hw hn hxb, evalTwosComp_satMod2 hw hn⟩

/-! ## 4. Scalar Signed `BitVec w` Lemmas -/

theorem scalar_bv_test {w : Nat} (hw : 0 < w) (x y : BitVec w)
    (hlo : -((2 : Int) ^ (w - 1)) ≤ x.toInt + y.toInt)
    (hhi : x.toInt + y.toInt < (2 : Int) ^ (w - 1))
    (hnc : x.toInt ≠ -((2 : Int) ^ (w - 1))) :
    x.toInt = twosComp w x.toNat ∧
    BitVec.slt 0 x = decide (0 < x.toInt) ∧
    (x &&& 1 != 0) = decide (x.toInt % 2 = 1) ∧
    (x + y).toInt = x.toInt + y.toInt ∧
    (-x).toInt = -x.toInt ∧
    (x.sshiftRight 1).toInt = x.toInt / 2 :=
  ⟨bv_toInt_eq_twosComp x, bv_slt_zero_iff x, bv_and1_bne0_eq_decide hw x,
   bv_toInt_add_of_bounds hlo hhi, bv_toInt_neg_of_ne_intMin hnc,
   bv_toInt_sshiftRight_one x⟩

theorem scalar_fshr1_64 (hi lo : BitVec 64) :
    (((hi ++ lo) >>> 1).extractLsb' 0 64).toNat =
      lo.toNat / 2 + (hi.toNat % 2) * 2 ^ 63 :=
  bv_fshr1_toNat (by decide) hi lo

theorem scalar_sshiftRight1_64 (x : BitVec 64) :
    (x.sshiftRight 1).toNat =
      x.toNat / 2 + cond (decide (x.toNat < 2 ^ 63)) 0 (2 ^ 63) :=
  bv_sshiftRight1_toNat (by decide) x

#assert_std3 horner_256_symbolic
#assert_std3 horner_320_symbolic
#assert_std3 horner_pow_mul_symbolic
#assert_std3 evalLimbs_ofNat_lt_4
#assert_std3 evalLimbs_append_symbolic
#assert_std3 limbsTwosComp_n1_bounds
#assert_std3 limbsTwosComp_n4_mod2
#assert_std3 limbsTwosComp_n6_add_neg
#assert_std3 limbsTwosComp_n7_ashr1
#assert_std3 sat_roundtrip_examples
#assert_std3 evalTwosComp_satAdd_neg_chain
#assert_std3 evalTwosComp_satAshr1_mod2
#assert_std3 scalar_bv_test
#assert_std3 scalar_fshr1_64
#assert_std3 scalar_sshiftRight1_64

end LeanQbeTest.T.TwosCompTest
