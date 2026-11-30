/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.Base

/-!
# Shared Pure Helper Lemmas for `Proofs.Internal` (`Proofs.Internal.Basic`)

Pure sizing, alignment, `BitVec`, and `List` helper lemmas shared across the per-function
WP proofs under `Proofs/Internal/*.lean` (`0` `Src.*` imports, `0` `Proof.*` imports, no
`public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec.Internal

/-! ## 1. Sizing & Alignment Bounds -/

public theorem fullMinDepthOf_le (mx : Nat) : fullMinDepthOf mx ≤ 1000 := by
  unfold fullMinDepthOf; split <;> omega

public theorem fullFixedBytes_lt {mx : Nat} (hmx : mx < 2 * dimacsBound) :
    fullFixedBytes mx < 2 ^ 38 := by
  unfold fullFixedBytes valsBytes markBytes u32FullBytes fullMinDepthOf dimacsBound at *
  split <;> omega

public theorem fullInitAp_add_rp_le (adyn : Nat) :
    fullInitAp adyn + fullInitRp adyn ≤ adyn / 8 := by
  have h1 : fullInitAp adyn ≤ (adyn / 8 * 3) / 5 := Nat.min_le_left _ _
  unfold fullInitRp; omega

/-! ## 2. BitVec Arithmetic & Alignment -/

public theorem bv64_align8_add7 {x : BitVec 64} (hx : x.toNat + 7 < 2 ^ 64) :
    (x + 7#64) &&& ~~~7#64 = BitVec.ofNat 64 (((x.toNat + 7) / 8) * 8) := by
  apply BitVec.eq_of_toNat_eq
  have hadd : (x + 7#64).toNat = x.toNat + 7 := by
    simp only [BitVec.toNat_add, show (7#64 : BitVec 64).toNat = 7 from rfl]; omega
  have hnot : (~~~7#64 : BitVec 64).toNat = 2 ^ 64 - 8 := by decide
  have hdiv := Nat.and_div_two_pow (a := x.toNat + 7) (b := 2 ^ 64 - 8) (n := 3)
  have hrem := Nat.and_mod_two_pow (a := x.toNat + 7) (b := 2 ^ 64 - 8) (n := 3)
  have hbdiv : (2 ^ 64 - 8) / 2 ^ 3 = 2 ^ 61 - 1 := by decide
  have hbrem : (2 ^ 64 - 8) % 2 ^ 3 = 0 := by decide
  rw [hbdiv] at hdiv; rw [hbrem, Nat.and_zero] at hrem
  have hlt : (x.toNat + 7) / 8 < 2 ^ 61 := by omega
  have hq : ((x.toNat + 7) / 8) &&& (2 ^ 61 - 1) = (x.toNat + 7) / 8 := by
    simpa [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt] using
      Nat.and_two_pow_sub_one_eq_mod ((x.toNat + 7) / 8) 61
  have hpow : (2 ^ 3 : Nat) = 8 := by decide
  rw [hpow] at hdiv hrem; rw [hq] at hdiv
  rw [BitVec.toNat_and, hadd, hnot, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : ((x.toNat + 7) / 8) * 8 < 2 ^ 64)]
  omega

public theorem bv64_align8_ofNat {n : Nat} (hn : n + 7 < 2 ^ 64) :
    (BitVec.ofNat 64 n + 7#64) &&& ~~~7#64 = BitVec.ofNat 64 (((n + 7) / 8) * 8) := by
  have h1 := bv64_align8_add7 (x := BitVec.ofNat 64 n)
    (by simp only [BitVec.toNat_ofNat]; omega)
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at h1

public theorem bv64_shl_eq (k : Nat) {x : BitVec 64} (hx : 2 ^ k * x.toNat < 2 ^ 64) :
    x <<< k = BitVec.ofNat 64 (2 ^ k * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt hx]

public theorem bv64_ushr_eq (k : Nat) (x : BitVec 64) :
    x >>> k = BitVec.ofNat 64 (x.toNat / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]

public theorem bv64_and_not1_le (x : BitVec 64) :
    (x &&& ~~~(1 : BitVec 64)).toNat ≤ x.toNat := by
  simp only [BitVec.toNat_and, BitVec.toNat_not, show (1 : BitVec 64).toNat = 1 from rfl]
  exact Nat.and_le_left

public theorem bv64_min_cap_gt {c n : Nat} (hc : c < 2 ^ 64) (hn : n < 2 ^ 64)
    (hlt : (BitVec.ofNat 64 c).toNat < (BitVec.ofNat 64 n).toNat) :
    BitVec.ofNat 64 c = BitVec.ofNat 64 (min n c) := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hn] at hlt
  rw [Nat.min_eq_right (Nat.le_of_lt hlt)]

public theorem bv64_min_cap_le {c n : Nat} (hc : c < 2 ^ 64) (hn : n < 2 ^ 64)
    (hle : ¬ (BitVec.ofNat 64 c).toNat < (BitVec.ofNat 64 n).toNat) :
    BitVec.ofNat 64 n = BitVec.ofNat 64 (min n c) := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hn] at hle
  rw [Nat.min_eq_left (Nat.not_lt.mp hle)]

/-! ## 3. List Fill & Equality Helpers -/

public theorem list_eq_replicate_of_forall {α : Type} {xs : List α} {n : Nat} {x : α}
    (hlen : xs.length = n) (h : ∀ j < n, xs[j]? = some x) : xs = List.replicate n x := by
  refine List.ext_getElem (by simp [hlen]) fun j hj1 hj2 => ?_
  have hg := h j (by simpa using hj2)
  rw [List.getElem?_eq_getElem hj1, Option.some.injEq] at hg; simpa using hg

public theorem list_eq_map_range_of_forall {xs : List (BitVec 32)} {n : Nat}
    (hlen : xs.length = n) (h : ∀ j < n, xs[j]? = some (BitVec.ofNat 32 j)) :
    xs = (List.range n).map (BitVec.ofNat 32) := by
  refine List.ext_getElem (by simp [hlen]) fun j hj1 hj2 => ?_
  have hj : j < n := by simpa using hj2
  have hg := h j hj
  rw [List.getElem?_eq_getElem hj1, Option.some.injEq] at hg; simpa [hj] using hg

public theorem wvec_eq_replicate_of_pairs {xs : List (BitVec 32)} {n : Nat}
    (hlen : xs.length = 2 * n)
    (h : ∀ j < n, xs[2 * j]? = some 0#32 ∧ xs[2 * j + 1]? = some 0#32) :
    xs = List.replicate (2 * n) 0#32 := by
  refine list_eq_replicate_of_forall hlen fun i hi => ?_
  have hq := h (i / 2) (by omega); have hdm := Nat.div_add_mod i 2
  rcases Nat.mod_two_eq_zero_or_one i with hm0 | hm1
  · rw [hm0, Nat.add_zero] at hdm; simpa [hdm] using hq.1
  · rw [hm1] at hdm; simpa [hdm] using hq.2

end LeanQbe.T.Examples.Kissat.Proofs.Internal