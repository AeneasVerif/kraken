/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Rare.Dsl
import LeanQbe.T.Examples.Cpc.Rare.Lib.ArithRingKit
import LeanQbe.T.Examples.Cpc.Rare.Tactics
import Init.Data.BitVec.Lemmas
import Init.Omega

/-!
# CPC Phase 2 Library C (Part 2): Ring Axioms & Relational Scaling (`Cpc.Rare.Lib.Ring`)

Verified (`<= std3`, `0` unsafe) commutative ring axioms and polynomial equality/relational
normalization rules for `cpc_rare_vm` and `PolyCert` (Gate G2.5):

1. **Integer Ring Axioms (`34` verified `VerifiedRewriteRule`s)**: additive commutative group,
   multiplicative commutative monoid, sign laws (`-a = (-1) * a`), left/right distributivity over
   `+` and `-`, monomial coefficient collection, and variadic `+`/`*` unit elimination.
2. **Real Ring Axioms & `to_real` Homomorphisms (`29` verified `VerifiedRewriteRule`s)**:
   commutative ring laws over arbitrary `RealField R`, monomial collection, and `to_real` ring
   homomorphisms (`+`, `-`, `*`, unary `-`).
3. **Bit-Vector Modular Ring Axioms (`Z/2^w Z`, `26` verified `VerifiedRewriteRule`s)**:
   width-polymorphic modular ring laws (`bvadd`, `bvsub`, `bvneg`, `bvmul`, `-x = allOnes * x`,
   distributivity, monomial collection, and variadic `bvadd`/`bvmul` identity elimination).
4. **Polynomial Equality & Relational Scaling (`22` verified `VerifiedRewriteRule`s)**:
   `bv_poly_norm_eq` (odd-unit cancellation over `Z/2^w Z`) and `arith_poly_norm_rel` (`=`, `<`,
   `<=`, `>`, `>=` over `Int` and `Real`).
5. **Deterministic `"CPCR"` ROM Packaging**: `ringVerifiedRules` (`111` verified rules),
   `ringRomBytes`, and `ringRom_sound : SemRomSound ringRomBytes`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Rare.Lib.Ring

open LeanQbe.T.Examples.Cpc
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Rare
open LeanQbe.T.Examples.Cpc.Rare.Dsl
open LeanQbe.T.Examples.Cpc.Rare.Lib.ArithRingKit

/-! ## 1. Pattern Combinators for Real & Integer Ring Constants -/

@[expose] public section

abbrev pToReal (a : Pat) : Pat := papp .toReal [a]
abbrev pRealNeg (x : Pat) : Pat := papp .realNegOp [x]
abbrev pRealAdd2 (x y : Pat) : Pat := papp .realAdd [x, y]
abbrev pRealSub (x y : Pat) : Pat := papp .realSub [x, y]
abbrev pRealMul2 (x y : Pat) : Pat := papp .realMul [x, y]
abbrev pRealLe (x y : Pat) : Pat := papp .realLe [x, y]
abbrev pRealLt (x y : Pat) : Pat := papp .realLt [x, y]
abbrev pRealGe (x y : Pat) : Pat := papp .realGe [x, y]
abbrev pRealGt (x y : Pat) : Pat := papp .realGt [x, y]

abbrev pRealZero : Pat := papp .toReal [pnumx (eLit 0)]
abbrev pRealOne : Pat := papp .toReal [pnumx (eLit 1)]
abbrev pIntNegOneOp : Pat := papp .intNegOp [pnumx (eLit 1)]
abbrev pRealNegOne : Pat := papp .realNegOp [pRealOne]

end

/-! ## 2. Algebraic Domain & Premise-Unpacking Lemmas (`BitVec w`, `Int`, `RealField`) -/

/-! ### 2.1 BitVec Modular Ring (`Z/2^w Z`) & Odd-Unit Cancellation -/

private theorem bv_add_comm {w : Nat} (a b : BitVec w) :
    Ops.Bv.bvadd a b = Ops.Bv.bvadd b a := by
  apply BitVec.eq_of_toNat_eq; simp only [Ops.Bv.bvadd, BitVec.toNat_add, Nat.add_comm]

private theorem bv_add_assoc {w : Nat} (a b c : BitVec w) :
    Ops.Bv.bvadd (Ops.Bv.bvadd a b) c = Ops.Bv.bvadd a (Ops.Bv.bvadd b c) :=
  bvadd_assoc a b c

private theorem bv_add_left_comm {w : Nat} (a b c : BitVec w) :
    Ops.Bv.bvadd a (Ops.Bv.bvadd b c) = Ops.Bv.bvadd b (Ops.Bv.bvadd a c) := by
  rw [← bv_add_assoc, bv_add_comm a b, bv_add_assoc]

private theorem bv_add_neg_self {w : Nat} (a : BitVec w) :
    Ops.Bv.bvadd a (Ops.Bv.bvneg a) = 0#w := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  simp only [Ops.Bv.bvadd, Ops.Bv.bvneg, BitVec.toNat_add, BitVec.toNat_neg,
    BitVec.toNat_ofNat, Nat.zero_mod]
  by_cases h0 : a.toNat = 0
  · simp [h0]
  · rw [Nat.mod_eq_of_lt (a := 2 ^ w - a.toNat) (by omega),
        show a.toNat + (2 ^ w - a.toNat) = 2 ^ w from by omega, Nat.mod_self]

private theorem bv_neg_add_self {w : Nat} (a : BitVec w) :
    Ops.Bv.bvadd (Ops.Bv.bvneg a) a = 0#w := by rw [bv_add_comm, bv_add_neg_self]

private theorem bv_sub_elim {w : Nat} (a b : BitVec w) :
    Ops.Bv.bvsub a b = Ops.Bv.bvadd a (Ops.Bv.bvneg b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Ops.Bv.bvsub, Ops.Bv.bvadd, Ops.Bv.bvneg, BitVec.toNat_sub,
    BitVec.toNat_add, BitVec.toNat_neg]
  rw [Nat.add_mod a.toNat, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm]

private theorem bv_neg_neg {w : Nat} (a : BitVec w) :
    Ops.Bv.bvneg (Ops.Bv.bvneg a) = a := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  simp only [Ops.Bv.bvneg, BitVec.toNat_neg]
  by_cases h0 : a.toNat = 0
  · simp [h0]
  · rw [Nat.mod_eq_of_lt (a := 2 ^ w - a.toNat) (by omega),
        show 2 ^ w - (2 ^ w - a.toNat) = a.toNat from by omega, Nat.mod_eq_of_lt ha]

private theorem bv_neg_eq_allOnes_mul {w : Nat} (x : BitVec w) :
    Ops.Bv.bvneg x = Ops.Bv.bvmul (BitVec.allOnes w) x := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  simp only [Ops.Bv.bvneg, Ops.Bv.bvmul, BitVec.toNat_neg, BitVec.toNat_mul,
    BitVec.toNat_allOnes]
  by_cases h0 : x.toNat = 0
  · simp [h0]
  · have hEq : (2 ^ w - 1) * x.toNat = (2 ^ w - x.toNat) + 2 ^ w * (x.toNat - 1) := by
      have h1 : 1 ≤ x.toNat := by omega
      calc (2 ^ w - 1) * x.toNat
          = 2 ^ w * x.toNat - x.toNat := by rw [Nat.sub_mul, Nat.one_mul]
        _ = 2 ^ w * ((x.toNat - 1) + 1) - x.toNat := by rw [Nat.sub_add_cancel h1]
        _ = 2 ^ w * (x.toNat - 1) + 2 ^ w - x.toNat := by rw [Nat.mul_add, Nat.mul_one]
        _ = (2 ^ w - x.toNat) + 2 ^ w * (x.toNat - 1) := by omega
    rw [hEq, Nat.add_mul_mod_self_left]

private theorem bv_mul_comm {w : Nat} (a b : BitVec w) :
    Ops.Bv.bvmul a b = Ops.Bv.bvmul b a := by
  apply BitVec.eq_of_toNat_eq; simp only [Ops.Bv.bvmul, BitVec.toNat_mul, Nat.mul_comm]

private theorem bv_mul_assoc {w : Nat} (a b c : BitVec w) :
    Ops.Bv.bvmul (Ops.Bv.bvmul a b) c = Ops.Bv.bvmul a (Ops.Bv.bvmul b c) :=
  bvmul_assoc a b c

private theorem bv_mul_left_comm {w : Nat} (a b c : BitVec w) :
    Ops.Bv.bvmul a (Ops.Bv.bvmul b c) = Ops.Bv.bvmul b (Ops.Bv.bvmul a c) := by
  rw [← bv_mul_assoc, bv_mul_comm a b, bv_mul_assoc]

private theorem bv_mul_zero_right {w : Nat} (a : BitVec w) :
    Ops.Bv.bvmul a 0#w = 0#w := by
  apply BitVec.eq_of_toNat_eq
  dsimp only [Ops.Bv.bvmul]
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero]

private theorem bv_mul_zero_left {w : Nat} (a : BitVec w) :
    Ops.Bv.bvmul 0#w a = 0#w := by rw [bv_mul_comm, bv_mul_zero_right]

private theorem bv_left_distrib {w : Nat} (a b c : BitVec w) :
    Ops.Bv.bvmul a (Ops.Bv.bvadd b c) =
      Ops.Bv.bvadd (Ops.Bv.bvmul a b) (Ops.Bv.bvmul a c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Ops.Bv.bvmul, Ops.Bv.bvadd, BitVec.toNat_mul, BitVec.toNat_add]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod (a.toNat * b.toNat)]

private theorem bv_right_distrib {w : Nat} (a b c : BitVec w) :
    Ops.Bv.bvmul (Ops.Bv.bvadd a b) c =
      Ops.Bv.bvadd (Ops.Bv.bvmul a c) (Ops.Bv.bvmul b c) := by
  rw [bv_mul_comm, bv_left_distrib, bv_mul_comm c a, bv_mul_comm c b]

private theorem bv_neg_add {w : Nat} (a b : BitVec w) :
    Ops.Bv.bvneg (Ops.Bv.bvadd a b) =
      Ops.Bv.bvadd (Ops.Bv.bvneg a) (Ops.Bv.bvneg b) := by
  rw [bv_neg_eq_allOnes_mul, bv_left_distrib, ← bv_neg_eq_allOnes_mul, ← bv_neg_eq_allOnes_mul]

private theorem bv_neg_mul {w : Nat} (a b : BitVec w) :
    Ops.Bv.bvmul (Ops.Bv.bvneg a) b = Ops.Bv.bvneg (Ops.Bv.bvmul a b) := by
  rw [bv_neg_eq_allOnes_mul a, bv_mul_assoc, ← bv_neg_eq_allOnes_mul (Ops.Bv.bvmul a b)]

private theorem bv_mul_neg {w : Nat} (a b : BitVec w) :
    Ops.Bv.bvmul a (Ops.Bv.bvneg b) = Ops.Bv.bvneg (Ops.Bv.bvmul a b) := by
  rw [bv_mul_comm, bv_neg_mul, bv_mul_comm b a]

private theorem nat_odd_mul_mod_two_pow_eq_zero :
    ∀ (w c n : Nat), c % 2 = 1 → (c * n) % (2 ^ w) = 0 → n < 2 ^ w → n = 0
  | 0, _, n, _, _, hlt => by simp only [Nat.pow_zero] at hlt; omega
  | k + 1, c, n, hc, hmod, hlt => by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have hdvd : 2 ∣ 2 ^ (k + 1) := ⟨2 ^ k, hpow⟩
    have hmod2 : (c * n) % 2 = 0 := by rw [← Nat.mod_mod_of_dvd (c * n) hdvd, hmod]
    have hn2 : n % 2 = 0 := by rw [Nat.mul_mod, hc] at hmod2; omega
    have hnEq : n = 2 * (n / 2) := by omega
    have hmLt : n / 2 < 2 ^ k := by rw [hpow] at hlt; omega
    have hcm : c * n = 2 * (c * (n / 2)) := by
      calc c * n = c * (2 * (n / 2)) := by rw [← hnEq]
        _ = 2 * (c * (n / 2)) := by rw [← Nat.mul_assoc, Nat.mul_comm c 2, Nat.mul_assoc]
    have hmodK : (c * (n / 2)) % (2 ^ k) = 0 := by
      rw [hcm, hpow, Nat.mul_mod_mul_left] at hmod; omega
    have hm0 := nat_odd_mul_mod_two_pow_eq_zero k c (n / 2) hc hmodK hmLt
    omega

private theorem bv_odd_mul_eq_zero {w : Nat} {c d : BitVec w}
    (hc : c.toNat % 2 = 1) (hmul : Ops.Bv.bvmul c d = 0#w) : d = 0#w := by
  apply BitVec.eq_of_toNat_eq
  have hmod : (c.toNat * d.toNat) % (2 ^ w) = 0 := by
    have h := congrArg BitVec.toNat hmul
    simpa [Ops.Bv.bvmul, BitVec.toNat_mul] using h
  simpa using nat_odd_mul_mod_two_pow_eq_zero w c.toNat d.toNat hc hmod d.isLt

private theorem bv_sub_eq_zero_iff {w : Nat} (a b : BitVec w) :
    Ops.Bv.bvsub a b = 0#w ↔ a = b := by
  constructor
  · intro h
    have h1 : Ops.Bv.bvadd (Ops.Bv.bvsub a b) b = Ops.Bv.bvadd 0#w b :=
      congrArg (fun t => Ops.Bv.bvadd t b) h
    rw [bv_sub_elim, bv_add_assoc, bv_neg_add_self, bvadd_zero_right, bvadd_zero_left] at h1
    exact h1
  · intro h; subst h; rw [bv_sub_elim, bv_add_neg_self]

private theorem bv_poly_norm_eq_iff {w : Nat} {cx cy x1 x2 y1 y2 : BitVec w}
    (hcx : cx.toNat % 2 = 1) (hcy : cy.toNat % 2 = 1)
    (hprem : Ops.Bv.bvmul cx (Ops.Bv.bvsub x1 x2) =
             Ops.Bv.bvmul cy (Ops.Bv.bvsub y1 y2)) :
    (x1 = x2) ↔ (y1 = y2) := by
  constructor
  · intro hx
    rw [(bv_sub_eq_zero_iff x1 x2).mpr hx, bv_mul_zero_right] at hprem
    exact (bv_sub_eq_zero_iff y1 y2).mp (bv_odd_mul_eq_zero hcy hprem.symm)
  · intro hy
    rw [(bv_sub_eq_zero_iff y1 y2).mpr hy, bv_mul_zero_right] at hprem
    exact (bv_sub_eq_zero_iff x1 x2).mp (bv_odd_mul_eq_zero hcx hprem)

/-! ### 2.2 `Int` & `RealField` Relational Scaling Lemmas (`arith_poly_norm_rel`) -/

private theorem int_mul_eq_zero_right {c d : Int} (hc : c ≠ 0) (h : c * d = 0) : d = 0 := by
  rcases Int.mul_eq_zero.mp h with h0 | hd
  · exact absurd h0 hc
  · exact hd

private theorem int_poly_norm_rel_eq {cx cy x1 x2 y1 y2 : Int}
    (hcx : cx ≠ 0) (hcy : cy ≠ 0) (hp : cx * (x1 - x2) = cy * (y1 - y2)) :
    (x1 = x2) ↔ (y1 = y2) := by
  constructor
  · intro hx
    have h0 : cy * (y1 - y2) = 0 := by rw [← hp, show x1 - x2 = 0 from by omega, Int.mul_zero]
    have hd := int_mul_eq_zero_right hcy h0; omega
  · intro hy
    have h0 : cx * (x1 - x2) = 0 := by rw [hp, show y1 - y2 = 0 from by omega, Int.mul_zero]
    have hd := int_mul_eq_zero_right hcx h0; omega

private theorem int_mul_pos_imp_pos {c d : Int} (hc : 0 < c) (h : 0 < c * d) : 0 < d := by
  by_cases hd : 0 < d
  · exact hd
  · have hle : c * d ≤ c * 0 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.mul_zero] at hle; omega

private theorem int_swap_sub_eq {cx cy x1 x2 y1 y2 : Int}
    (hp : cx * (x1 - x2) = cy * (y1 - y2)) : cx * (x2 - x1) = cy * (y2 - y1) := by
  calc cx * (x2 - x1) = -(cx * (x1 - x2)) := by rw [← Int.mul_neg]; congr 1; omega
    _ = -(cy * (y1 - y2)) := by rw [hp]
    _ = cy * (y2 - y1) := by rw [← Int.mul_neg]; congr 1; omega

private theorem int_poly_norm_rel_lt_pos {cx cy x1 x2 y1 y2 : Int}
    (hcx : 0 < cx) (hcy : 0 < cy) (hp : cx * (x1 - x2) = cy * (y1 - y2)) :
    (x1 < x2) ↔ (y1 < y2) := by
  have hp' := int_swap_sub_eq hp
  constructor
  · intro hx
    have hd := int_mul_pos_imp_pos hcy (by rw [← hp']; exact Int.mul_pos hcx (by omega))
    omega
  · intro hy
    have hd := int_mul_pos_imp_pos hcx (by rw [hp']; exact Int.mul_pos hcy (by omega))
    omega

private theorem int_poly_norm_rel_lt_neg {cx cy x1 x2 y1 y2 : Int}
    (hcx : cx < 0) (hcy : cy < 0) (hp : cx * (x1 - x2) = cy * (y1 - y2)) :
    (x1 < x2) ↔ (y1 < y2) := by
  have hp' : (-cx) * (x1 - x2) = (-cy) * (y1 - y2) := by rw [Int.neg_mul, Int.neg_mul, hp]
  exact int_poly_norm_rel_lt_pos (by omega) (by omega) hp'

private theorem int_poly_norm_rel_le_pos {cx cy x1 x2 y1 y2 : Int}
    (hcx : 0 < cx) (hcy : 0 < cy) (hp : cx * (x1 - x2) = cy * (y1 - y2)) :
    (x1 ≤ x2) ↔ (y1 ≤ y2) := by
  have hlt := int_poly_norm_rel_lt_pos hcx hcy (int_swap_sub_eq hp); omega

private theorem int_poly_norm_rel_le_neg {cx cy x1 x2 y1 y2 : Int}
    (hcx : cx < 0) (hcy : cy < 0) (hp : cx * (x1 - x2) = cy * (y1 - y2)) :
    (x1 ≤ x2) ↔ (y1 ≤ y2) := by
  have hlt := int_poly_norm_rel_lt_neg hcx hcy (int_swap_sub_eq hp); omega

private theorem real_mul_eq_zero_right {R : Type} [RealField R] {c d : R}
    (hc : c ≠ 0) (h : c * d = 0) : d = 0 := by
  open Lean.Grind in
  calc d = 1 * d := (Semiring.one_mul d).symm
    _ = (c⁻¹ * c) * d := by rw [CommRing.mul_comm c⁻¹ c, Field.mul_inv_cancel hc]
    _ = c⁻¹ * (c * d) := Semiring.mul_assoc c⁻¹ c d
    _ = c⁻¹ * 0 := by rw [h]
    _ = 0 := Semiring.mul_zero c⁻¹

private theorem real_sub_eq_zero_imp_eq {R : Type} [RealField R] {a b : R}
    (h : a - b = 0) : a = b := by
  open Lean.Grind in
  calc a = (a - b) + b := by
        rw [AddCommGroup.sub_eq_add_neg, AddCommMonoid.add_assoc,
            AddCommGroup.neg_add_cancel, AddCommMonoid.add_zero]
    _ = 0 + b := by rw [h]
    _ = b := AddCommMonoid.zero_add b

private theorem real_poly_norm_rel_eq {R : Type} [RealField R] {cx cy x1 x2 y1 y2 : R}
    (hcx : cx ≠ 0) (hcy : cy ≠ 0) (hp : cx * (x1 - x2) = cy * (y1 - y2)) :
    (x1 = x2) ↔ (y1 = y2) := by
  open Lean.Grind in
  constructor
  · intro hx; subst hx
    have h0 : cy * (y1 - y2) = 0 := by rw [← hp, AddCommGroup.sub_self, Semiring.mul_zero]
    exact real_sub_eq_zero_imp_eq (real_mul_eq_zero_right hcy h0)
  · intro hy; subst hy
    have h0 : cx * (x1 - x2) = 0 := by rw [hp, AddCommGroup.sub_self, Semiring.mul_zero]
    exact real_sub_eq_zero_imp_eq (real_mul_eq_zero_right hcx h0)

private theorem real_mul_pos_imp_pos {R : Type} [RealField R] {c d : R}
    (hc : (0 : R) < c) (h : (0 : R) < c * d) : (0 : R) < d := by
  open Lean.Grind in
  cases Std.le_total (a := d) (b := (0 : R)) with
  | inl hd0 =>
    have hle := OrderedRing.mul_le_mul_of_nonneg_left hd0 (Preorder.le_of_lt hc)
    rw [Semiring.mul_zero] at hle
    exact False.elim ((Preorder.lt_irrefl (0 : R)) (Preorder.lt_of_lt_of_le h hle))
  | inr h0d =>
    by_cases heq : d = 0
    · subst heq; rw [Semiring.mul_zero] at h
      exact False.elim ((Preorder.lt_irrefl (0 : R)) h)
    · exact (Std.LawfulOrderLT.lt_iff _ _).mpr ⟨h0d, fun h' => heq (Std.le_antisymm h' h0d)⟩

private theorem real_neg_sub {R : Type} [RealField R] (a b : R) : -(a - b) = b - a := by
  open Lean.Grind in
  rw [AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_add, AddCommGroup.neg_neg,
      AddCommMonoid.add_comm, ← AddCommGroup.sub_eq_add_neg]

private theorem real_swap_sub_eq {R : Type} [RealField R] {cx cy x1 x2 y1 y2 : R}
    (hp : cx * (x1 - x2) = cy * (y1 - y2)) : cx * (x2 - x1) = cy * (y2 - y1) := by
  rw [← real_neg_sub x1 x2, ← real_neg_sub y1 y2,
      Lean.Grind.Ring.mul_neg, Lean.Grind.Ring.mul_neg, hp]

private theorem real_poly_norm_rel_lt_pos {R : Type} [RealField R] {cx cy x1 x2 y1 y2 : R}
    (hcx : (0 : R) < cx) (hcy : (0 : R) < cy) (hp : cx * (x1 - x2) = cy * (y1 - y2)) :
    (x1 < x2) ↔ (y1 < y2) := by
  open Lean.Grind in
  have hp' := real_swap_sub_eq hp
  constructor
  · intro hx
    have hpos : (0 : R) < cy * (y2 - y1) := by
      rw [← hp', ← Semiring.mul_zero cx]
      exact OrderedRing.mul_lt_mul_of_pos_left (OrderedAdd.sub_pos_iff.mpr hx) hcx
    exact OrderedAdd.sub_pos_iff.mp (real_mul_pos_imp_pos hcy hpos)
  · intro hy
    have hpos : (0 : R) < cx * (x2 - x1) := by
      rw [hp', ← Semiring.mul_zero cy]
      exact OrderedRing.mul_lt_mul_of_pos_left (OrderedAdd.sub_pos_iff.mpr hy) hcy
    exact OrderedAdd.sub_pos_iff.mp (real_mul_pos_imp_pos hcx hpos)

private theorem real_poly_norm_rel_lt_neg {R : Type} [RealField R] {cx cy x1 x2 y1 y2 : R}
    (hcx : cx < (0 : R)) (hcy : cy < (0 : R)) (hp : cx * (x1 - x2) = cy * (y1 - y2)) :
    (x1 < x2) ↔ (y1 < y2) := by
  open Lean.Grind in
  have hcx' : (0 : R) < -cx := by
    have h := OrderedAdd.add_lt_left hcx (-cx)
    rw [AddCommGroup.add_neg_cancel, AddCommMonoid.zero_add] at h; exact h
  have hcy' : (0 : R) < -cy := by
    have h := OrderedAdd.add_lt_left hcy (-cy)
    rw [AddCommGroup.add_neg_cancel, AddCommMonoid.zero_add] at h; exact h
  have hp' : (-cx) * (x1 - x2) = (-cy) * (y1 - y2) := by rw [Ring.neg_mul, Ring.neg_mul, hp]
  exact real_poly_norm_rel_lt_pos hcx' hcy' hp'

private theorem real_le_iff_not_lt {R : Type} [RealField R] (a b : R) : a ≤ b ↔ ¬ (b < a) :=
  ⟨fun hle hlt => (Lean.Grind.Preorder.lt_irrefl a) (Lean.Grind.Preorder.lt_of_le_of_lt hle hlt),
   Lean.Grind.LinearOrder.le_of_not_lt⟩

private theorem real_poly_norm_rel_le_pos {R : Type} [RealField R] {cx cy x1 x2 y1 y2 : R}
    (hcx : (0 : R) < cx) (hcy : (0 : R) < cy) (hp : cx * (x1 - x2) = cy * (y1 - y2)) :
    (x1 ≤ x2) ↔ (y1 ≤ y2) := by
  rw [real_le_iff_not_lt, real_le_iff_not_lt,
      real_poly_norm_rel_lt_pos hcx hcy (real_swap_sub_eq hp)]

private theorem real_poly_norm_rel_le_neg {R : Type} [RealField R] {cx cy x1 x2 y1 y2 : R}
    (hcx : cx < (0 : R)) (hcy : cy < (0 : R)) (hp : cx * (x1 - x2) = cy * (y1 - y2)) :
    (x1 ≤ x2) ↔ (y1 ≤ y2) := by
  rw [real_le_iff_not_lt, real_le_iff_not_lt,
      real_poly_norm_rel_lt_neg hcx hcy (real_swap_sub_eq hp)]

/-! ### 2.3 Shared Variadic-Identity & Polynomial-Premise Soundness Schemas -/

private theorem sound_int_variadic_drop_unit {op : NodeOp}
    (hop : op = .intAdd ∨ op = .intMul) {u : Nat}
    (heu : ∀ (f : Nat → Option Nat), evalExpr f (eLit u) = some u)
    (hfold : ∀ (as bs : List Int),
      intVariadicFold op (as ++ Int.ofNat u :: bs) = intVariadicFold op (as ++ bs)) :
    (mkRewriteRule (pappv op [plist 0, pnumx (eLit u), plist 1] true)
      (pappv op [plist 0, plist 1] true) [] []).Sound := by
  have hnoIdx : isIndexedBvOp op = false := by rcases hop with rfl | rfl <;> rfl
  have hpure : isRarePureOp op = true := by rcases hop with rfl | rfl <;> rfl
  have hintV : isIntVariadicOp op = true := by rcases hop with rfl | rfl <;> rfl
  intro tm si _ _ vL vR hL hR hsort
  rcases (patDenotes_appv_op_iff op true _ _).mp hL with ⟨_, _, hItL, hSemL⟩
  rcases hItL with ⟨sl0, _, rfl, hsl0, dc, _, rfl, hc, sl1, _, rfl, hsl1, rfl⟩
  rcases hc with ⟨n, he, rfl⟩
  rw [heu si.nums, Option.some.injEq] at he; subst he
  rcases (patDenotes_appv_op_iff op true _ _).mp hR with ⟨_, _, hItR, hSemR⟩
  rcases hItR with ⟨_, _, rfl, hsl0', _, _, rfl, hsl1', rfl⟩
  cases Option.some.inj (hsl0.symm.trans hsl0')
  cases Option.some.inj (hsl1.symm.trans hsl1')
  have hvLSort : ∃ xL : Int, vL = ⟨.int, xL⟩ := by
    rcases vL with ⟨σL, valL⟩
    rcases hSemL with ⟨hEmp, _⟩ | ⟨_, hSing⟩ | ⟨_, hev⟩
    · simp at hEmp
    · cases sl0 with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hSing
        have hσ : σL = .int := (Sigma.mk.inj hSing.1).1.symm
        subst hσ; exact ⟨_, rfl⟩
      | cons a as => cases as <;> simp at hSing
    · rw [← evalPatPureOp?_eq_evalTheoryOp? hnoIdx .bool hpure] at hev
      rcases (evalPatPureOp?_int_nary_iff hintV).mp hev with ⟨_, _, hv⟩
      have hσ : σL = .int := (Sigma.mk.inj hv).1
      subst hσ; exact ⟨_, rfl⟩
  rcases hvLSort with ⟨xL, rfl⟩
  rcases vR with ⟨σR, xR⟩; dsimp only at hsort; subst hsort
  rcases (appvSemOp_int_iff hintV).mp hSemL with ⟨nsL, hmapL, hvL⟩
  rcases (appvSemOp_int_iff hintV).mp hSemR with ⟨nsR, hmapR, hvR⟩
  cases dynVal_int_inj hvL; cases dynVal_int_inj hvR
  rcases append_eq_map hmapL with ⟨as1, rest1, rfl, has1, hrest1⟩
  rcases cons_eq_map hrest1 with ⟨m, bs1, rfl, hm, hbs1⟩
  cases dynVal_int_inj hm
  rcases append_eq_map hmapR with ⟨as2, bs2, rfl, has2, hbs2⟩
  have hasEq := map_dyn_int_eq_iff.mp (has1.symm.trans has2); subst hasEq
  have hbsEq := map_dyn_int_eq_iff.mp (hbs1.symm.trans hbs2); subst hbsEq
  exact dyn_int_eq (hfold as1 bs1)

private theorem sound_bv_variadic_drop_lit {op : NodeOp}
    (hop : op = .bvadd ∨ op = .bvmul) {g : Guard} (unit : ∀ w, BitVec w)
    (hgLit : ∀ {tm : TheoryModel} {si : SemInst tm} {w : Nat} {c : BitVec w},
      si.terms 0 = some ⟨.bv w, c⟩ → SemGuardHolds tm si g → c = unit w)
    (hfold : ∀ {w : Nat} (as bs : List (BitVec w)),
      bvVariadicFold op (as ++ unit w :: bs) = bvVariadicFold op (as ++ bs)) :
    (mkRewriteRule (pappv op [plist 0, pbvlit 0 0, plist 1] true)
      (pappv op [plist 0, plist 1] true) [] [g]).Sound := by
  have hnoIdx : isIndexedBvOp op = false := by rcases hop with rfl | rfl <;> rfl
  have hpure : isRarePureOp op = true := by rcases hop with rfl | rfl <;> rfl
  have hbvV : isBvVariadicOp op = true := by rcases hop with rfl | rfl <;> rfl
  intro tm si hg _ vL vR hL hR hsort
  have hg0 := hg _ (List.mem_cons_self ..)
  rcases (patDenotes_appv_op_iff op true _ _).mp hL with ⟨_, _, hItL, hSemL⟩
  rcases hItL with ⟨sl0, _, rfl, hsl0, dc, _, rfl, hc, sl1, _, rfl, hsl1, rfl⟩
  rcases hc with ⟨w, z, _, _, _, _, rfl, htr0, _⟩
  have hcU := hgLit htr0 hg0
  rcases (patDenotes_appv_op_iff op true _ _).mp hR with ⟨_, _, hItR, hSemR⟩
  rcases hItR with ⟨_, _, rfl, hsl0', _, _, rfl, hsl1', rfl⟩
  cases Option.some.inj (hsl0.symm.trans hsl0')
  cases Option.some.inj (hsl1.symm.trans hsl1')
  have hvLSort : ∃ xL : BitVec w, vL = ⟨.bv w, xL⟩ := by
    rcases vL with ⟨σL, valL⟩
    rcases hSemL with ⟨hEmp, _⟩ | ⟨_, hSing⟩ | ⟨_, hev⟩
    · simp at hEmp
    · cases sl0 with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hSing
        have hσ : σL = .bv w := (Sigma.mk.inj hSing.1).1.symm; subst hσ; exact ⟨_, rfl⟩
      | cons a as => cases as <;> simp at hSing
    · rw [← evalPatPureOp?_eq_evalTheoryOp? hnoIdx .bool hpure] at hev
      rcases (evalPatPureOp?_bv_nary_iff hbvV).mp hev with ⟨w', _, _, hmap, hv⟩
      rcases append_eq_map hmap with ⟨_, rest, _, _, hrest⟩
      rcases cons_eq_map hrest with ⟨_, _, _, hm, _⟩
      have hw' : SmtSort.bv w = SmtSort.bv w' := (Sigma.mk.inj hm).1; cases hw'
      have hσ : σL = .bv w := (Sigma.mk.inj hv).1; subst hσ; exact ⟨_, rfl⟩
  rcases hvLSort with ⟨xL, rfl⟩
  rcases vR with ⟨σR, xR⟩; dsimp only at hsort; subst hsort
  rcases (appvSemOp_bv_iff hbvV).mp hSemL with ⟨xsL, hmapL, _, hxL⟩
  rcases (appvSemOp_bv_iff hbvV).mp hSemR with ⟨xsR, hmapR, _, hxR⟩
  rcases append_eq_map hmapL with ⟨as1, rest1, rfl, has1, hrest1⟩
  rcases cons_eq_map hrest1 with ⟨m, bs1, rfl, hm, hbs1⟩
  have hmEq : m = BitVec.ofNat w z.toNat := (dynVal_bv_inj hm).symm
  rw [hcU] at hmEq; subst hmEq
  rcases append_eq_map hmapR with ⟨as2, bs2, rfl, has2, hbs2⟩
  have hasEq := map_dyn_bv_eq_iff.mp (has1.symm.trans has2); subst hasEq
  have hbsEq := map_dyn_bv_eq_iff.mp (hbs1.symm.trans hbs2); subst hbsEq
  apply dyn_mk_eq
  rw [hxL, hxR, hfold]

local macro "prove_ev_rel" : tactic =>
  `(tactic| (
    intro tm a b
    delta evalPatPureOp? evalTheoryOp?
    dsimp only [castDynList?, Bind.bind]
    delta Option.bind
    dsimp only
    repeat (rw [castDynVal?_same]; try delta Option.bind; dsimp only)))

private theorem unpack_int_poly_prem {tm : TheoryModel} {si : SemInst tm}
    {vp : DynVal tm.R tm.U tm.D}
    (hvpD : PatDenotes tm si
      (pEq (pIntMul2 (pnum 4) (pIntSub (pvar 0) (pvar 1)))
           (pIntMul2 (pnum 5) (pIntSub (pvar 2) (pvar 3)))) vp)
    (hvp : dynHolds vp) :
    ∃ x1 x2 y1 y2 cx cy : Int,
      si.terms 0 = some ⟨.int, x1⟩ ∧ si.terms 1 = some ⟨.int, x2⟩ ∧
      si.terms 2 = some ⟨.int, y1⟩ ∧ si.terms 3 = some ⟨.int, y2⟩ ∧
      si.terms 4 = some ⟨.int, cx⟩ ∧ si.terms 5 = some ⟨.int, cy⟩ ∧
      cx * (x1 - x2) = cy * (y1 - y2) := by
  have eP := patDenotes_imp_evalSimplePat? (by decide) hvpD
  rare_bind opt si 4 s4 cx eP; rare_bind opt si 5 s5 cy eP
  rare_bind opt si 0 s0 x1 eP; rare_bind opt si 1 s1 x2 eP
  rare_bind opt si 2 s2 y1 eP; rare_bind opt si 3 s3 y2 eP
  rare_bind int s4 cx eP; rare_bind int s0 x1 eP; rare_bind int s1 x2 eP
  rare_bind int s5 cy eP; rare_bind int s2 y1 eP; rare_bind int s3 y2 eP
  eval_pat_simp; rw [← eP] at hvp
  exact ⟨x1, x2, y1, y2, cx, cy, rfl, rfl, rfl, rfl, rfl, rfl, hvp⟩

private theorem sound_int_poly_norm_rel {relOp : NodeOp} (hop : isRarePureOp relOp = true)
    (rel : Int → Int → Prop)
    (hRel : ∀ (tm : TheoryModel) (a b : Int),
      evalPatPureOp? tm relOp [⟨.int, a⟩, ⟨.int, b⟩] = some ⟨.bool, rel a b⟩)
    {g4 g5 : Guard}
    (hiff : ∀ {tm : TheoryModel} {si : SemInst tm} {x1 x2 y1 y2 cx cy : Int},
      si.terms 4 = some ⟨.int, cx⟩ → si.terms 5 = some ⟨.int, cy⟩ →
      SemGuardHolds tm si g4 → SemGuardHolds tm si g5 →
      cx * (x1 - x2) = cy * (y1 - y2) → (rel x1 x2 ↔ rel y1 y2)) :
    (mkRewriteRule (papp relOp [pvar 0, pvar 1]) (papp relOp [pvar 2, pvar 3])
      [pEq (pIntMul2 (pnum 4) (pIntSub (pvar 0) (pvar 1)))
           (pIntMul2 (pnum 5) (pIntSub (pvar 2) (pvar 3)))]
      [g4, g5]).Sound := by
  intro tm si hg hp vL vR hL hR _
  dsimp only [mkRewriteRule] at hL hR
  have hg4 : SemGuardHolds tm si g4 := hg _ (List.mem_cons_self ..)
  have hg5 : SemGuardHolds tm si g5 := hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvpD, hvp⟩
  rcases unpack_int_poly_prem hvpD hvp with ⟨x1, x2, y1, y2, cx, cy, h0, h1, h2, h3, h4, h5, hEq⟩
  have eL := patDenotes_imp_evalSimplePat? (by rfl) hL
  have eR := patDenotes_imp_evalSimplePat? (by rfl) hR
  dsimp only [pvar] at eL eR
  rw [eval_papp2, hop] at eL; rw [eval_papp2, hop] at eR
  simp only [↓reduceIte] at eL eR
  rw [eval_var, eval_var, h0, h1, optApp2_some, hRel] at eL
  rw [eval_var, eval_var, h2, h3, optApp2_some, hRel] at eR
  rw [← Option.some.inj eL, ← Option.some.inj eR]
  exact dyn_mk_eq (propext (hiff h4 h5 hg4 hg5 hEq))

private theorem unpack_real_poly_prem {tm : TheoryModel} {si : SemInst tm}
    {vp : DynVal tm.R tm.U tm.D}
    (hvpD : PatDenotes tm si
      (pEq (pRealMul2 (pvar 4) (pRealSub (pvar 0) (pvar 1)))
           (pRealMul2 (pvar 5) (pRealSub (pvar 2) (pvar 3)))) vp)
    (hvp : dynHolds vp) :
    letI : RealField tm.R := tm.realField
    ∃ x1 x2 y1 y2 cx cy : tm.R,
      si.terms 0 = some ⟨.real, x1⟩ ∧ si.terms 1 = some ⟨.real, x2⟩ ∧
      si.terms 2 = some ⟨.real, y1⟩ ∧ si.terms 3 = some ⟨.real, y2⟩ ∧
      si.terms 4 = some ⟨.real, cx⟩ ∧ si.terms 5 = some ⟨.real, cy⟩ ∧
      cx * (x1 - x2) = cy * (y1 - y2) := by
  letI : RealField tm.R := tm.realField
  have eP := patDenotes_imp_evalSimplePat? (by decide) hvpD
  rare_bind opt si 0 s0 x1 eP; rare_bind opt si 1 s1 x2 eP
  rare_bind opt si 2 s2 y1 eP; rare_bind opt si 3 s3 y2 eP
  rare_bind opt si 4 s4 cx eP; rare_bind opt si 5 s5 cy eP
  rare_bind real s0 x1 eP; rare_bind real s1 x2 eP; rare_bind real s4 cx eP
  rare_bind real s2 y1 eP; rare_bind real s3 y2 eP; rare_bind real s5 cy eP
  eval_pat_simp; rw [← eP] at hvp
  exact ⟨x1, x2, y1, y2, cx, cy, rfl, rfl, rfl, rfl, rfl, rfl, hvp⟩

private theorem sound_real_poly_norm_pos {relOp : NodeOp} (hop : isRarePureOp relOp = true)
    (rel : ∀ {R : Type} [RealField R], R → R → Prop)
    (hRel : ∀ (tm : TheoryModel),
      letI : RealField tm.R := tm.realField
      ∀ (a b : tm.R), evalPatPureOp? tm relOp [⟨.real, a⟩, ⟨.real, b⟩] = some ⟨.bool, rel a b⟩)
    (hiff : ∀ {R : Type} [RealField R] {cx cy x1 x2 y1 y2 : R},
      (0 : R) < cx → (0 : R) < cy → cx * (x1 - x2) = cy * (y1 - y2) → (rel x1 x2 ↔ rel y1 y2)) :
    (mkRewriteRule (papp relOp [pvar 0, pvar 1]) (papp relOp [pvar 2, pvar 3])
      [ pEq (pRealMul2 (pvar 4) (pRealSub (pvar 0) (pvar 1)))
            (pRealMul2 (pvar 5) (pRealSub (pvar 2) (pvar 3)))
      , pEq (pRealLt pRealZero (pvar 4)) pTrue
      , pEq (pRealLt pRealZero (pvar 5)) pTrue ] []).Sound := by
  intro tm si _ hp vL vR hL hR _
  letI : RealField tm.R := tm.realField
  dsimp only [mkRewriteRule] at hL hR
  rcases hp _ (List.mem_cons_self ..) with ⟨vp0, hvp0D, hvp0⟩
  rcases hp _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with ⟨vp1, hvp1D, hvp1⟩
  rcases hp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) with
    ⟨vp2, hvp2D, hvp2⟩
  rcases unpack_real_poly_prem hvp0D hvp0 with
    ⟨x1, x2, y1, y2, cx, cy, h0, h1, h2, h3, h4, h5, hEq⟩
  have eP1 := patDenotes_imp_evalSimplePat? (by decide) hvp1D
  have eP2 := patDenotes_imp_evalSimplePat? (by decide) hvp2D
  have eL := patDenotes_imp_evalSimplePat? (by rfl) hL
  have eR := patDenotes_imp_evalSimplePat? (by rfl) hR
  dsimp only [pvar] at eL eR
  rw [eval_papp2, hop] at eL; rw [eval_papp2, hop] at eR
  simp only [↓reduceIte] at eL eR
  rw [eval_var, eval_var, h0, h1, optApp2_some, hRel tm] at eL
  rw [eval_var, eval_var, h2, h3, optApp2_some, hRel tm] at eR
  clear hop hRel
  eval_pat_tree; rw [h4] at eP1; rw [h5] at eP2
  eval_pat_simp; rw [← eP1] at hvp1; rw [← eP2] at hvp2
  rw [← eL, ← eR]
  dsimp only at hvp1 hvp2
  have hcx : (0 : tm.R) < cx := of_eq_true hvp1
  have hcy : (0 : tm.R) < cy := of_eq_true hvp2
  exact dyn_mk_eq (propext (hiff hcx hcy hEq))

private theorem sound_real_poly_norm_neg {relOp : NodeOp} (hop : isRarePureOp relOp = true)
    (rel : ∀ {R : Type} [RealField R], R → R → Prop)
    (hRel : ∀ (tm : TheoryModel),
      letI : RealField tm.R := tm.realField
      ∀ (a b : tm.R), evalPatPureOp? tm relOp [⟨.real, a⟩, ⟨.real, b⟩] = some ⟨.bool, rel a b⟩)
    (hiff : ∀ {R : Type} [RealField R] {cx cy x1 x2 y1 y2 : R},
      cx < (0 : R) → cy < (0 : R) → cx * (x1 - x2) = cy * (y1 - y2) → (rel x1 x2 ↔ rel y1 y2)) :
    (mkRewriteRule (papp relOp [pvar 0, pvar 1]) (papp relOp [pvar 2, pvar 3])
      [ pEq (pRealMul2 (pvar 4) (pRealSub (pvar 0) (pvar 1)))
            (pRealMul2 (pvar 5) (pRealSub (pvar 2) (pvar 3)))
      , pEq (pRealLt (pvar 4) pRealZero) pTrue
      , pEq (pRealLt (pvar 5) pRealZero) pTrue ] []).Sound := by
  intro tm si _ hp vL vR hL hR _
  letI : RealField tm.R := tm.realField
  dsimp only [mkRewriteRule] at hL hR
  rcases hp _ (List.mem_cons_self ..) with ⟨vp0, hvp0D, hvp0⟩
  rcases hp _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with ⟨vp1, hvp1D, hvp1⟩
  rcases hp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) with
    ⟨vp2, hvp2D, hvp2⟩
  rcases unpack_real_poly_prem hvp0D hvp0 with
    ⟨x1, x2, y1, y2, cx, cy, h0, h1, h2, h3, h4, h5, hEq⟩
  have eP1 := patDenotes_imp_evalSimplePat? (by decide) hvp1D
  have eP2 := patDenotes_imp_evalSimplePat? (by decide) hvp2D
  have eL := patDenotes_imp_evalSimplePat? (by rfl) hL
  have eR := patDenotes_imp_evalSimplePat? (by rfl) hR
  dsimp only [pvar] at eL eR
  rw [eval_papp2, hop] at eL; rw [eval_papp2, hop] at eR
  simp only [↓reduceIte] at eL eR
  rw [eval_var, eval_var, h0, h1, optApp2_some, hRel tm] at eL
  rw [eval_var, eval_var, h2, h3, optApp2_some, hRel tm] at eR
  clear hop hRel
  eval_pat_tree; rw [h4] at eP1; rw [h5] at eP2
  eval_pat_simp; rw [← eP1] at hvp1; rw [← eP2] at hvp2
  rw [← eL, ← eR]
  dsimp only at hvp1 hvp2
  have hcx : cx < (0 : tm.R) := of_eq_true hvp1
  have hcy : cy < (0 : tm.R) := of_eq_true hvp2
  exact dyn_mk_eq (propext (hiff hcx hcy hEq))

/-! ## 3. Verified Ring Axioms & Relational Scaling Rules (`111` Rules) -/

public section

/-! ### 3.1 Integer Commutative Ring Axioms (`34` Rules for `arith_poly_norm`) -/

kit_rewrite ruleRingIntAddComm :
  pIntAdd2 (pvar 0) (pvar 1) ↦ pIntAdd2 (pvar 1) (pvar 0)
  by rare_prep int2 0 a 1 b; apply dyn_int_eq; omega

kit_rewrite ruleRingIntAddAssoc :
  pIntAdd2 (pIntAdd2 (pvar 0) (pvar 1)) (pvar 2) ↦
    pIntAdd2 (pvar 0) (pIntAdd2 (pvar 1) (pvar 2))
  by rare_prep int3L 0 a 1 b 2 c; apply dyn_int_eq; omega

kit_rewrite ruleRingIntAddLeftComm :
  pIntAdd2 (pvar 0) (pIntAdd2 (pvar 1) (pvar 2)) ↦
    pIntAdd2 (pvar 1) (pIntAdd2 (pvar 0) (pvar 2))
  by rare_prep int3L 1 b 2 c 0 a; apply dyn_int_eq; omega

kit_rewrite ruleRingIntAddZeroRight :
  pIntAdd2 (pvar 0) (pnumx (eLit 0)) ↦ pvar 0 with [gInt 0]
  by rare_prep int1 0 a; apply dyn_int_eq; omega

kit_rewrite ruleRingIntAddZeroLeft :
  pIntAdd2 (pnumx (eLit 0)) (pvar 0) ↦ pvar 0 with [gInt 0]
  by rare_prep int1 0 a; apply dyn_int_eq; omega

kit_rewrite ruleRingIntAddNegSelf :
  pIntAdd2 (pvar 0) (pIntNeg (pvar 0)) ↦ pnumx (eLit 0) with [gInt 0]
  by rare_prep int1 0 a; apply dyn_int_eq; omega

kit_rewrite ruleRingIntNegAddSelf :
  pIntAdd2 (pIntNeg (pvar 0)) (pvar 0) ↦ pnumx (eLit 0) with [gInt 0]
  by rare_prep int1 0 a; apply dyn_int_eq; omega

kit_rewrite ruleRingIntSubElim :
  pIntSub (pvar 0) (pvar 1) ↦ pIntAdd2 (pvar 0) (pIntNeg (pvar 1))
  by rare_prep int2 0 a 1 b; apply dyn_int_eq; omega

end

@[expose] public section

kit_rewrite ruleRingIntSubSelf :
  pIntSub (pvar 0) (pvar 0) ↦ pnumx (eLit 0) with [gInt 0]
  by rare_prep int1 0 a; apply dyn_int_eq; omega

end

public section

kit_rewrite ruleRingIntSubZero :
  pIntSub (pvar 0) (pnumx (eLit 0)) ↦ pvar 0 with [gInt 0]
  by rare_prep int1 0 a; apply dyn_int_eq; omega

kit_rewrite ruleRingIntZeroSub :
  pIntSub (pnumx (eLit 0)) (pvar 0) ↦ pIntNeg (pvar 0)
  by rare_prep int1 0 a; apply dyn_int_eq; omega

kit_rewrite ruleRingIntNegNeg :
  pIntNeg (pIntNeg (pvar 0)) ↦ pvar 0 with [gInt 0]
  by rare_prep int1 0 a; apply dyn_int_eq; omega

kit_rewrite ruleRingIntNegZero :
  pIntNeg (pnumx (eLit 0)) ↦ pnumx (eLit 0)
  by
    intro tm si _ _ vL vR hL hR _
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    eval_pat_simp; rw [← eL, ← eR]; rfl

kit_rewrite ruleRingIntNegAdd :
  pIntNeg (pIntAdd2 (pvar 0) (pvar 1)) ↦ pIntAdd2 (pIntNeg (pvar 0)) (pIntNeg (pvar 1))
  by rare_prep int2 0 a 1 b; apply dyn_int_eq; omega

kit_rewrite ruleRingIntNegSub :
  pIntNeg (pIntSub (pvar 0) (pvar 1)) ↦ pIntSub (pvar 1) (pvar 0)
  by rare_prep int2 0 a 1 b; apply dyn_int_eq; omega

kit_rewrite ruleRingIntNegMulNegOneOp :
  pIntNeg (pvar 0) ↦ pIntMul2 pIntNegOneOp (pvar 0)
  by rare_prep int1 0 a; apply dyn_int_eq; omega

kit_rewrite ruleRingIntNegMulNegOneLit :
  [pEq (pIntAdd2 (pnum 1) (pnumx (eLit 1))) (pnumx (eLit 0))] ⊢
    pIntNeg (pvar 0) ↦ pIntMul2 (pnum 1) (pvar 0)
  by
    intro tm si _ hp vL vR hL hR _
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvpD, hvp⟩
    have eP := patDenotes_imp_evalSimplePat? (by decide) hvpD
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    rare_bind opt si 0 s0 a eL; rare_bind opt si 1 s1 m eP
    rare_bind int s0 a eL; rare_bind int s1 m eP
    eval_pat_simp; rw [← eP] at hvp; rw [← eL, ← eR]
    have hm : m = -1 := by omega
    subst hm; apply dyn_int_eq; omega

kit_rewrite ruleRingIntMulComm :
  pIntMul2 (pvar 0) (pvar 1) ↦ pIntMul2 (pvar 1) (pvar 0)
  by rare_prep int2 0 a 1 b; exact dyn_mk_eq (Int.mul_comm a b)

kit_rewrite ruleRingIntMulAssoc :
  pIntMul2 (pIntMul2 (pvar 0) (pvar 1)) (pvar 2) ↦
    pIntMul2 (pvar 0) (pIntMul2 (pvar 1) (pvar 2))
  by rare_prep int3L 0 a 1 b 2 c; exact dyn_mk_eq (Int.mul_assoc a b c)

kit_rewrite ruleRingIntMulLeftComm :
  pIntMul2 (pvar 0) (pIntMul2 (pvar 1) (pvar 2)) ↦
    pIntMul2 (pvar 1) (pIntMul2 (pvar 0) (pvar 2))
  by rare_prep int3L 1 b 2 c 0 a; exact dyn_mk_eq (Int.mul_left_comm a b c)

kit_rewrite ruleRingIntMulOneRight :
  pIntMul2 (pvar 0) (pnumx (eLit 1)) ↦ pvar 0 with [gInt 0]
  by rare_prep int1 0 a; exact dyn_mk_eq (Int.mul_one a)

kit_rewrite ruleRingIntMulOneLeft :
  pIntMul2 (pnumx (eLit 1)) (pvar 0) ↦ pvar 0 with [gInt 0]
  by rare_prep int1 0 a; exact dyn_mk_eq (Int.one_mul a)

kit_rewrite ruleRingIntMulZeroRight :
  pIntMul2 (pvar 0) (pnumx (eLit 0)) ↦ pnumx (eLit 0) with [gInt 0]
  by rare_prep int1 0 a; exact dyn_mk_eq (Int.mul_zero a)

kit_rewrite ruleRingIntMulZeroLeft :
  pIntMul2 (pnumx (eLit 0)) (pvar 0) ↦ pnumx (eLit 0) with [gInt 0]
  by rare_prep int1 0 a; exact dyn_mk_eq (Int.zero_mul a)

kit_rewrite ruleRingIntNegMul :
  pIntMul2 (pIntNeg (pvar 0)) (pvar 1) ↦ pIntNeg (pIntMul2 (pvar 0) (pvar 1))
  by rare_prep int2 0 a 1 b; exact dyn_mk_eq (Int.neg_mul a b)

kit_rewrite ruleRingIntMulNeg :
  pIntMul2 (pvar 0) (pIntNeg (pvar 1)) ↦ pIntNeg (pIntMul2 (pvar 0) (pvar 1))
  by rare_prep int2 1 b 0 a; exact dyn_mk_eq (Int.mul_neg a b)

kit_rewrite ruleRingIntLeftDistrib :
  pIntMul2 (pvar 0) (pIntAdd2 (pvar 1) (pvar 2)) ↦
    pIntAdd2 (pIntMul2 (pvar 0) (pvar 1)) (pIntMul2 (pvar 0) (pvar 2))
  by rare_prep int3L 1 b 2 c 0 a; exact dyn_mk_eq (Int.mul_add a b c)

kit_rewrite ruleRingIntRightDistrib :
  pIntMul2 (pIntAdd2 (pvar 0) (pvar 1)) (pvar 2) ↦
    pIntAdd2 (pIntMul2 (pvar 0) (pvar 2)) (pIntMul2 (pvar 1) (pvar 2))
  by rare_prep int3L 0 a 1 b 2 c; exact dyn_mk_eq (Int.add_mul a b c)

kit_rewrite ruleRingIntLeftDistribSub :
  pIntMul2 (pvar 0) (pIntSub (pvar 1) (pvar 2)) ↦
    pIntSub (pIntMul2 (pvar 0) (pvar 1)) (pIntMul2 (pvar 0) (pvar 2))
  by rare_prep int3L 1 b 2 c 0 a; exact dyn_mk_eq (Int.mul_sub a b c)

kit_rewrite ruleRingIntRightDistribSub :
  pIntMul2 (pIntSub (pvar 0) (pvar 1)) (pvar 2) ↦
    pIntSub (pIntMul2 (pvar 0) (pvar 2)) (pIntMul2 (pvar 1) (pvar 2))
  by rare_prep int3L 0 a 1 b 2 c; exact dyn_mk_eq (Int.sub_mul a b c)

kit_rewrite ruleRingIntCollectCoeff :
  pIntAdd2 (pIntMul2 (pvar 0) (pvar 2)) (pIntMul2 (pvar 1) (pvar 2)) ↦
    pIntMul2 (pIntAdd2 (pvar 0) (pvar 1)) (pvar 2)
  by rare_prep int3R 0 a 1 b 2 m; exact dyn_mk_eq (Int.add_mul a b m).symm

kit_rewrite ruleRingIntCollectUnitRight :
  pIntAdd2 (pIntMul2 (pvar 0) (pvar 1)) (pvar 1) ↦
    pIntMul2 (pIntAdd2 (pvar 0) (pnumx (eLit 1))) (pvar 1)
  by rare_prep int2 0 a 1 m; apply dyn_mk_eq; rw [Int.add_mul, Int.one_mul]

kit_rewrite ruleRingIntAddDropZeroV :
  pIntAddV [plist 0, pnumx (eLit 0), plist 1] true ↦ pIntAddV [plist 0, plist 1] true
  by
    exact sound_int_variadic_drop_unit (.inl rfl) (fun _ => rfl) fun as1 bs1 => by
      change intVariadicFold .intAdd (as1 ++ 0 :: bs1) = intVariadicFold .intAdd (as1 ++ bs1)
      rw [intVariadicFold_intAdd_append, intVariadicFold_intAdd_cons,
          intAdd_zero_left, ← intVariadicFold_intAdd_append]

kit_rewrite ruleRingIntMulDropOneV :
  pIntMulV [plist 0, pnumx (eLit 1), plist 1] true ↦ pIntMulV [plist 0, plist 1] true
  by
    exact sound_int_variadic_drop_unit (.inr rfl) (fun _ => rfl) fun as1 bs1 => by
      change intVariadicFold .intMul (as1 ++ 1 :: bs1) = intVariadicFold .intMul (as1 ++ bs1)
      rw [intVariadicFold_intMul_append, intVariadicFold_intMul_cons,
          intMul_one_left, ← intVariadicFold_intMul_append]

/-! ### 3.2 Real Ring Axioms & `to_real` Homomorphisms (`29` Rules over `RealField`) -/

kit_rewrite ruleRingRealAddComm :
  pRealAdd2 (pvar 0) (pvar 1) ↦ pRealAdd2 (pvar 1) (pvar 0)
  by rare_prep real2 0 x 1 y; exact dyn_mk_eq (Lean.Grind.AddCommMonoid.add_comm x y)

kit_rewrite ruleRingRealAddAssoc :
  pRealAdd2 (pRealAdd2 (pvar 0) (pvar 1)) (pvar 2) ↦
    pRealAdd2 (pvar 0) (pRealAdd2 (pvar 1) (pvar 2))
  by rare_prep real3L 0 x 1 y 2 z; exact dyn_mk_eq (Lean.Grind.AddCommMonoid.add_assoc x y z)

kit_rewrite ruleRingRealAddLeftComm :
  pRealAdd2 (pvar 0) (pRealAdd2 (pvar 1) (pvar 2)) ↦
    pRealAdd2 (pvar 1) (pRealAdd2 (pvar 0) (pvar 2))
  by
    rare_prep real3L 1 y 2 z 0 x; apply dyn_mk_eq
    rw [← Lean.Grind.AddCommMonoid.add_assoc, Lean.Grind.AddCommMonoid.add_comm x y,
        Lean.Grind.AddCommMonoid.add_assoc]

kit_rewrite ruleRingRealAddZeroRight :
  pRealAdd2 (pvar 0) pRealZero ↦ pvar 0 with [gReal 0]
  by rare_prep real1 0 x; exact dyn_mk_eq (Lean.Grind.AddCommMonoid.add_zero x)

kit_rewrite ruleRingRealAddZeroLeft :
  pRealAdd2 pRealZero (pvar 0) ↦ pvar 0 with [gReal 0]
  by rare_prep real1 0 x; exact dyn_mk_eq (Lean.Grind.AddCommMonoid.zero_add x)

end

@[expose] public section

kit_rewrite ruleRingRealAddNegSelf :
  pRealAdd2 (pvar 0) (pRealNeg (pvar 0)) ↦ pRealZero with [gReal 0]
  by rare_prep real1 0 x; exact dyn_mk_eq (Lean.Grind.AddCommGroup.add_neg_cancel x)

end

public section

kit_rewrite ruleRingRealNegAddSelf :
  pRealAdd2 (pRealNeg (pvar 0)) (pvar 0) ↦ pRealZero with [gReal 0]
  by rare_prep real1 0 x; exact dyn_mk_eq (Lean.Grind.AddCommGroup.neg_add_cancel x)

kit_rewrite ruleRingRealSubElim :
  pRealSub (pvar 0) (pvar 1) ↦ pRealAdd2 (pvar 0) (pRealNeg (pvar 1))
  by rare_prep real2 0 x 1 y; exact dyn_mk_eq (Lean.Grind.AddCommGroup.sub_eq_add_neg x y)

kit_rewrite ruleRingRealSubSelf :
  pRealSub (pvar 0) (pvar 0) ↦ pRealZero with [gReal 0]
  by rare_prep real1 0 x; exact dyn_mk_eq (Lean.Grind.AddCommGroup.sub_self x)

kit_rewrite ruleRingRealNegNeg :
  pRealNeg (pRealNeg (pvar 0)) ↦ pvar 0 with [gReal 0]
  by rare_prep real1 0 x; exact dyn_mk_eq (Lean.Grind.AddCommGroup.neg_neg x)

kit_rewrite ruleRingRealNegAdd :
  pRealNeg (pRealAdd2 (pvar 0) (pvar 1)) ↦ pRealAdd2 (pRealNeg (pvar 0)) (pRealNeg (pvar 1))
  by rare_prep real2 0 x 1 y; exact dyn_mk_eq (Lean.Grind.AddCommGroup.neg_add x y)

kit_rewrite ruleRingRealNegSub :
  pRealNeg (pRealSub (pvar 0) (pvar 1)) ↦ pRealSub (pvar 1) (pvar 0)
  by rare_prep real2 0 x 1 y; exact dyn_mk_eq (real_neg_sub x y)

kit_rewrite ruleRingRealNegMulNegOne :
  pRealNeg (pvar 0) ↦ pRealMul2 pRealNegOne (pvar 0)
  by
    rare_prep real1 0 x; apply dyn_mk_eq
    rw [Lean.Grind.Ring.neg_mul, Lean.Grind.Semiring.one_mul]

kit_rewrite ruleRingRealMulComm :
  pRealMul2 (pvar 0) (pvar 1) ↦ pRealMul2 (pvar 1) (pvar 0)
  by rare_prep real2 0 x 1 y; exact dyn_mk_eq (Lean.Grind.CommRing.mul_comm x y)

kit_rewrite ruleRingRealMulAssoc :
  pRealMul2 (pRealMul2 (pvar 0) (pvar 1)) (pvar 2) ↦
    pRealMul2 (pvar 0) (pRealMul2 (pvar 1) (pvar 2))
  by rare_prep real3L 0 x 1 y 2 z; exact dyn_mk_eq (Lean.Grind.Semiring.mul_assoc x y z)

kit_rewrite ruleRingRealMulLeftComm :
  pRealMul2 (pvar 0) (pRealMul2 (pvar 1) (pvar 2)) ↦
    pRealMul2 (pvar 1) (pRealMul2 (pvar 0) (pvar 2))
  by
    rare_prep real3L 1 y 2 z 0 x; apply dyn_mk_eq
    rw [← Lean.Grind.Semiring.mul_assoc, Lean.Grind.CommRing.mul_comm x y,
        Lean.Grind.Semiring.mul_assoc]

kit_rewrite ruleRingRealMulOneRight :
  pRealMul2 (pvar 0) pRealOne ↦ pvar 0 with [gReal 0]
  by rare_prep real1 0 x; exact dyn_mk_eq (Lean.Grind.Semiring.mul_one x)

kit_rewrite ruleRingRealMulOneLeft :
  pRealMul2 pRealOne (pvar 0) ↦ pvar 0 with [gReal 0]
  by rare_prep real1 0 x; exact dyn_mk_eq (Lean.Grind.Semiring.one_mul x)

kit_rewrite ruleRingRealMulZeroRight :
  pRealMul2 (pvar 0) pRealZero ↦ pRealZero with [gReal 0]
  by rare_prep real1 0 x; exact dyn_mk_eq (Lean.Grind.Semiring.mul_zero x)

kit_rewrite ruleRingRealMulZeroLeft :
  pRealMul2 pRealZero (pvar 0) ↦ pRealZero with [gReal 0]
  by rare_prep real1 0 x; exact dyn_mk_eq (Lean.Grind.Semiring.zero_mul x)

kit_rewrite ruleRingRealNegMul :
  pRealMul2 (pRealNeg (pvar 0)) (pvar 1) ↦ pRealNeg (pRealMul2 (pvar 0) (pvar 1))
  by rare_prep real2 0 x 1 y; exact dyn_mk_eq (Lean.Grind.Ring.neg_mul x y)

kit_rewrite ruleRingRealMulNeg :
  pRealMul2 (pvar 0) (pRealNeg (pvar 1)) ↦ pRealNeg (pRealMul2 (pvar 0) (pvar 1))
  by rare_prep real2 1 y 0 x; exact dyn_mk_eq (Lean.Grind.Ring.mul_neg x y)

kit_rewrite ruleRingRealLeftDistrib :
  pRealMul2 (pvar 0) (pRealAdd2 (pvar 1) (pvar 2)) ↦
    pRealAdd2 (pRealMul2 (pvar 0) (pvar 1)) (pRealMul2 (pvar 0) (pvar 2))
  by rare_prep real3L 1 y 2 z 0 x; exact dyn_mk_eq (Lean.Grind.Semiring.left_distrib x y z)

kit_rewrite ruleRingRealRightDistrib :
  pRealMul2 (pRealAdd2 (pvar 0) (pvar 1)) (pvar 2) ↦
    pRealAdd2 (pRealMul2 (pvar 0) (pvar 2)) (pRealMul2 (pvar 1) (pvar 2))
  by rare_prep real3L 0 x 1 y 2 z; exact dyn_mk_eq (Lean.Grind.Semiring.right_distrib x y z)

kit_rewrite ruleRingRealCollectCoeff :
  pRealAdd2 (pRealMul2 (pvar 0) (pvar 2)) (pRealMul2 (pvar 1) (pvar 2)) ↦
    pRealMul2 (pRealAdd2 (pvar 0) (pvar 1)) (pvar 2)
  by rare_prep real3R 0 a 1 b 2 m; exact dyn_mk_eq (Lean.Grind.Semiring.right_distrib a b m).symm

kit_rewrite ruleRingToRealAdd :
  pToReal (pIntAdd2 (pvar 0) (pvar 1)) ↦ pRealAdd2 (pToReal (pvar 0)) (pToReal (pvar 1))
  by rare_prep int2 0 a 1 b; exact dyn_mk_eq (RealField.ofInt_add a b)

kit_rewrite ruleRingToRealSub :
  pToReal (pIntSub (pvar 0) (pvar 1)) ↦ pRealSub (pToReal (pvar 0)) (pToReal (pvar 1))
  by rare_prep int2 0 a 1 b; exact dyn_mk_eq (RealField.ofInt_sub a b)

kit_rewrite ruleRingToRealMul :
  pToReal (pIntMul2 (pvar 0) (pvar 1)) ↦ pRealMul2 (pToReal (pvar 0)) (pToReal (pvar 1))
  by rare_prep int2 0 a 1 b; exact dyn_mk_eq (RealField.ofInt_mul a b)

kit_rewrite ruleRingToRealNeg :
  pToReal (pIntNeg (pvar 0)) ↦ pRealNeg (pToReal (pvar 0))
  by rare_prep int1 0 a; exact dyn_mk_eq (RealField.ofInt_neg a)

/-! ### 3.3 Bit-Vector Modular Ring Axioms (`Z/2^w Z`, `26` Rules for `bv_poly_norm`) -/

kit_rewrite ruleRingBvAddComm :
  pBvAdd2 (pvar 0) (pvar 1) ↦ pBvAdd2 (pvar 1) (pvar 0)
  by rare_prep bv2 w 0 x 1 y; exact dyn_mk_eq (bv_add_comm x y)

kit_rewrite ruleRingBvAddAssoc :
  pBvAdd2 (pBvAdd2 (pvar 0) (pvar 1)) (pvar 2) ↦
    pBvAdd2 (pvar 0) (pBvAdd2 (pvar 1) (pvar 2))
  by rare_prep bv3L w 0 x 1 y 2 z; exact dyn_mk_eq (bv_add_assoc x y z)

kit_rewrite ruleRingBvAddLeftComm :
  pBvAdd2 (pvar 0) (pBvAdd2 (pvar 1) (pvar 2)) ↦
    pBvAdd2 (pvar 1) (pBvAdd2 (pvar 0) (pvar 2))
  by rare_prep bv3L w 1 y 2 z 0 x; exact dyn_mk_eq (bv_add_left_comm x y z)

end

@[expose] public section

kit_rewrite ruleRingBvAddZeroRight :
  pBvAdd2 (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by
    intro tm si hg _ vL vR hL hR _
    rcases hg _ (List.mem_cons_self ..) with ⟨w, x, hx, hnum, hw, hlim⟩
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    eval_pat_tree; rw [hx] at eL eR; rw [eval_bvxZero hnum hw hlim] at eL
    eval_pat_simp; rw [← eL, ← eR]; exact dyn_mk_eq (bvadd_zero_right x)

end

public section

kit_rewrite ruleRingBvAddZeroLeft :
  pBvAdd2 (pbvlit 1 0) (pvar 0) ↦ pvar 0 with [gLitZero 1, gWidth 0 0]
  by
    intro tm si hg _ vL vR hL hR _
    have hg0 : SemGuardHolds tm si (gLitZero 1) := hg _ (List.mem_cons_self ..)
    rcases hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with ⟨w, x, hx, _, _, _⟩
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    eval_pat_tree; rw [hx] at eL eR; rare_bind opt si 1 s1 c eL; rare_bind bv s1 w c eL
    have hc0 := sg_gLitZero_bv ‹si.terms 1 = some ⟨.bv w, c⟩› hg0; subst hc0
    eval_pat_simp; rw [← eL, ← eR]; exact dyn_mk_eq (bvadd_zero_left x)

kit_rewrite ruleRingBvAddNegSelf :
  pBvAdd2 (pvar 0) (pBvNeg (pvar 0)) ↦ withBvWidth 0 0 (bvxZero (eReg 0)) with [gWidth 0 0]
  by
    intro tm si hg _ vL vR hL hR _
    rcases hg _ (List.mem_cons_self ..) with ⟨w, x, hx, hnum, hw, hlim⟩
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    eval_pat_tree; rw [hx] at eL; rw [eval_bvxZero hnum hw hlim] at eR
    eval_pat_simp; rw [← eL, ← eR]; exact dyn_mk_eq (bv_add_neg_self x)

kit_rewrite ruleRingBvNegAddSelf :
  pBvAdd2 (pBvNeg (pvar 0)) (pvar 0) ↦ withBvWidth 0 0 (bvxZero (eReg 0)) with [gWidth 0 0]
  by
    intro tm si hg _ vL vR hL hR _
    rcases hg _ (List.mem_cons_self ..) with ⟨w, x, hx, hnum, hw, hlim⟩
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    eval_pat_tree; rw [hx] at eL; rw [eval_bvxZero hnum hw hlim] at eR
    eval_pat_simp; rw [← eL, ← eR]; exact dyn_mk_eq (bv_neg_add_self x)

kit_rewrite ruleRingBvSubElim :
  pBvSub (pvar 0) (pvar 1) ↦ pBvAdd2 (pvar 0) (pBvNeg (pvar 1))
  by rare_prep bv2 w 0 x 1 y; exact dyn_mk_eq (bv_sub_elim x y)

kit_rewrite ruleRingBvSubSelf :
  pBvSub (pvar 0) (pvar 0) ↦ withBvWidth 0 0 (bvxZero (eReg 0)) with [gWidth 0 0]
  by
    intro tm si hg _ vL vR hL hR _
    rcases hg _ (List.mem_cons_self ..) with ⟨w, x, hx, hnum, hw, hlim⟩
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    eval_pat_tree; rw [hx] at eL; rw [eval_bvxZero hnum hw hlim] at eR
    eval_pat_simp; rw [← eL, ← eR]; exact dyn_mk_eq ((bv_sub_eq_zero_iff x x).mpr rfl)

kit_rewrite ruleRingBvNegNeg :
  pBvNeg (pBvNeg (pvar 0)) ↦ pvar 0
  by rare_prep bv1 w 0 x; exact dyn_mk_eq (bv_neg_neg x)

kit_rewrite ruleRingBvNegAdd :
  pBvNeg (pBvAdd2 (pvar 0) (pvar 1)) ↦ pBvAdd2 (pBvNeg (pvar 0)) (pBvNeg (pvar 1))
  by rare_prep bv2 w 0 x 1 y; exact dyn_mk_eq (bv_neg_add x y)

kit_rewrite ruleRingBvNegMulOnes :
  pBvNeg (pvar 0) ↦ pBvMul2 (withBvWidth 0 0 (bvxOnes (eReg 0))) (pvar 0) with [gWidth 0 0]
  by
    intro tm si hg _ vL vR hL hR _
    rcases hg _ (List.mem_cons_self ..) with ⟨w, x, hx, hnum, hw, hlim⟩
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    eval_pat_tree; rw [hx] at eL eR; rw [eval_bvxOnes hnum hw hlim] at eR
    eval_pat_simp; rw [← eL, ← eR]; exact dyn_mk_eq (bv_neg_eq_allOnes_mul x)

kit_rewrite ruleRingBvMulComm :
  pBvMul2 (pvar 0) (pvar 1) ↦ pBvMul2 (pvar 1) (pvar 0)
  by rare_prep bv2 w 0 x 1 y; exact dyn_mk_eq (bv_mul_comm x y)

kit_rewrite ruleRingBvMulAssoc :
  pBvMul2 (pBvMul2 (pvar 0) (pvar 1)) (pvar 2) ↦
    pBvMul2 (pvar 0) (pBvMul2 (pvar 1) (pvar 2))
  by rare_prep bv3L w 0 x 1 y 2 z; exact dyn_mk_eq (bv_mul_assoc x y z)

kit_rewrite ruleRingBvMulLeftComm :
  pBvMul2 (pvar 0) (pBvMul2 (pvar 1) (pvar 2)) ↦
    pBvMul2 (pvar 1) (pBvMul2 (pvar 0) (pvar 2))
  by rare_prep bv3L w 1 y 2 z 0 x; exact dyn_mk_eq (bv_mul_left_comm x y z)

kit_rewrite ruleRingBvMulOneRight :
  pBvMul2 (pvar 0) (withBvWidth 0 0 (bvxVal (eLit 1) (eReg 0))) ↦ pvar 0 with [gWidth 0 0]
  by
    intro tm si hg _ vL vR hL hR _
    rcases hg _ (List.mem_cons_self ..) with ⟨w, x, hx, hnum, hw, hlim⟩
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    eval_pat_tree; rw [hx] at eL eR; rw [eval_bvxOne hnum hw hlim] at eL
    eval_pat_simp; rw [← eL, ← eR]; exact dyn_mk_eq (bvmul_one_right x)

kit_rewrite ruleRingBvMulOneLeft :
  pBvMul2 (pbvlit 1 0) (pvar 0) ↦ pvar 0 with [gLitOne 1, gWidth 0 0]
  by
    intro tm si hg _ vL vR hL hR _
    have hg0 : SemGuardHolds tm si (gLitOne 1) := hg _ (List.mem_cons_self ..)
    rcases hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with ⟨w, x, hx, _, _, _⟩
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    eval_pat_tree; rw [hx] at eL eR; rare_bind opt si 1 s1 c eL; rare_bind bv s1 w c eL
    have hc1 := sg_gLitOne_bv ‹si.terms 1 = some ⟨.bv w, c⟩› hg0; subst hc1
    eval_pat_simp; rw [← eL, ← eR]; exact dyn_mk_eq (bvmul_one_left x)

kit_rewrite ruleRingBvMulZeroRight :
  pBvMul2 (pvar 0) (withBvWidth 0 0 (bvxZero (eReg 0))) ↦
    withBvWidth 0 0 (bvxZero (eReg 0)) with [gWidth 0 0]
  by
    intro tm si hg _ vL vR hL hR _
    rcases hg _ (List.mem_cons_self ..) with ⟨w, x, hx, hnum, hw, hlim⟩
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    eval_pat_tree; rw [hx] at eL; rw [eval_bvxZero hnum hw hlim] at eL eR
    eval_pat_simp; rw [← eL, ← eR]; exact dyn_mk_eq (bv_mul_zero_right x)

kit_rewrite ruleRingBvMulZeroLeft :
  pBvMul2 (pbvlit 1 0) (pvar 0) ↦ bvxZero (eReg 0) with [gLitZero 1, gWidth 0 0]
  by
    intro tm si hg _ vL vR hL hR _
    have hg0 : SemGuardHolds tm si (gLitZero 1) := hg _ (List.mem_cons_self ..)
    rcases hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with
      ⟨w, x, hx, hnum, hw, hlim⟩
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    eval_pat_tree; rw [hx] at eL; rw [eval_bvxZero hnum hw hlim] at eR
    rare_bind opt si 1 s1 c eL; rare_bind bv s1 w c eL
    have hc0 := sg_gLitZero_bv ‹si.terms 1 = some ⟨.bv w, c⟩› hg0; subst hc0
    eval_pat_simp; rw [← eL, ← eR]; exact dyn_mk_eq (bv_mul_zero_left x)

kit_rewrite ruleRingBvNegMul :
  pBvMul2 (pBvNeg (pvar 0)) (pvar 1) ↦ pBvNeg (pBvMul2 (pvar 0) (pvar 1))
  by rare_prep bv2 w 0 x 1 y; exact dyn_mk_eq (bv_neg_mul x y)

kit_rewrite ruleRingBvMulNeg :
  pBvMul2 (pvar 0) (pBvNeg (pvar 1)) ↦ pBvNeg (pBvMul2 (pvar 0) (pvar 1))
  by rare_prep bv2 w 1 y 0 x; exact dyn_mk_eq (bv_mul_neg x y)

kit_rewrite ruleRingBvLeftDistrib :
  pBvMul2 (pvar 0) (pBvAdd2 (pvar 1) (pvar 2)) ↦
    pBvAdd2 (pBvMul2 (pvar 0) (pvar 1)) (pBvMul2 (pvar 0) (pvar 2))
  by rare_prep bv3L w 1 y 2 z 0 x; exact dyn_mk_eq (bv_left_distrib x y z)

kit_rewrite ruleRingBvRightDistrib :
  pBvMul2 (pBvAdd2 (pvar 0) (pvar 1)) (pvar 2) ↦
    pBvAdd2 (pBvMul2 (pvar 0) (pvar 2)) (pBvMul2 (pvar 1) (pvar 2))
  by rare_prep bv3L w 0 x 1 y 2 z; exact dyn_mk_eq (bv_right_distrib x y z)

kit_rewrite ruleRingBvCollectCoeff :
  pBvAdd2 (pBvMul2 (pvar 0) (pvar 2)) (pBvMul2 (pvar 1) (pvar 2)) ↦
    pBvMul2 (pBvAdd2 (pvar 0) (pvar 1)) (pvar 2)
  by rare_prep bv3R w 0 a 1 b 2 m; exact dyn_mk_eq (bv_right_distrib a b m).symm

kit_rewrite ruleRingBvAddDropZeroV :
  pBvAddV [plist 0, pbvlit 0 0, plist 1] true ↦
    pBvAddV [plist 0, plist 1] true with [gLitZero 0]
  by
    exact sound_bv_variadic_drop_lit (.inl rfl) (fun w => 0#w)
      (fun ht hg => sg_gLitZero_bv ht hg) fun as1 bs1 => by
        rw [bvVariadicFold_bvadd_append, bvVariadicFold_bvadd_cons,
            bvadd_zero_left, ← bvVariadicFold_bvadd_append]

kit_rewrite ruleRingBvMulDropOneV :
  pBvMulV [plist 0, pbvlit 0 0, plist 1] true ↦
    pBvMulV [plist 0, plist 1] true with [gLitOne 0]
  by
    exact sound_bv_variadic_drop_lit (.inr rfl) (fun w => BitVec.ofNat w 1)
      (fun ht hg => sg_gLitOne_bv ht hg) fun as1 bs1 => by
        rw [bvVariadicFold_bvmul_append, bvVariadicFold_bvmul_cons,
            bvmul_one_left, ← bvVariadicFold_bvmul_append]

/-! ### 3.4 `bv_poly_norm_eq` & `arith_poly_norm_rel` Scaling Rules (`22` Rules for Gate G2.5) -/

end

@[expose] public section

kit_rewrite ruleRingBvPolyNormEq :
  [pEq (pBvMul2 (pbvlit 4 0) (pBvSub (pvar 0) (pvar 1)))
       (pBvMul2 (pbvlit 5 0) (pBvSub (pvar 2) (pvar 3)))] ⊢
    pEq (pvar 0) (pvar 1) ↦ pEq (pvar 2) (pvar 3)
    with [gLitOdd 4, gLitOdd 5]
  by
    intro tm si hg hp vL vR hL hR _
    have hg4 : SemGuardHolds tm si (gLitOdd 4) := hg _ (List.mem_cons_self ..)
    have hg5 : SemGuardHolds tm si (gLitOdd 5) :=
      hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rcases hp _ (List.mem_cons_self ..) with ⟨vp, hvpD, hvp⟩
    have eP := patDenotes_imp_evalSimplePat? (by decide) hvpD
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    rare_bind opt si 0 s0 x1 eP; rare_bind opt si 1 s1 x2 eP
    rare_bind opt si 2 s2 y1 eP; rare_bind opt si 3 s3 y2 eP
    rare_bind opt si 4 s4 cx eP; rare_bind opt si 5 s5 cy eP
    rare_bind bvFirst s0 w x1 eP; rare_bind bv s1 w x2 eP; rare_bind bv s4 w cx eP
    rare_bind bvFirst s2 w2 y1 eP; rare_bind bv s3 w2 y2 eP; rare_bind bv s5 w2 cy eP
    by_cases hwEq : w2 = w
    · subst w2
      have hcxOdd := sg_gLitOdd_bv ‹si.terms 4 = some ⟨.bv w, cx⟩› hg4
      have hcyOdd := sg_gLitOdd_bv ‹si.terms 5 = some ⟨.bv w, cy⟩› hg5
      eval_pat_simp; rw [← eP] at hvp; rw [← eL, ← eR]
      apply dyn_mk_eq; apply propext; exact bv_poly_norm_eq_iff hcxOdd hcyOdd hvp
    · exfalso
      have hneSort : SmtSort.bv w2 ≠ SmtSort.bv w := fun h => hwEq (SmtSort.bv.inj h)
      kit_dsimp_at eP
      repeat (
        (first | rw [castDynVal?_same] at eP | rw [castDynVal?_diff hneSort] at eP)
        kit_dsimp_at eP)
      cases eP

end

public section

kit_rewrite ruleRingIntPolyNormRelEqPosPos :
  [pEq (pIntMul2 (pnum 4) (pIntSub (pvar 0) (pvar 1)))
       (pIntMul2 (pnum 5) (pIntSub (pvar 2) (pvar 3)))] ⊢
    pEq (pvar 0) (pvar 1) ↦ pEq (pvar 2) (pvar 3) with [gLitPos 4, gLitPos 5]
  by
    exact sound_int_poly_norm_rel rfl (· = ·) (by prove_ev_rel) fun h4 h5 hg4 hg5 hp =>
      have hcx := sg_gLitPos_int h4 hg4; have hcy := sg_gLitPos_int h5 hg5
      int_poly_norm_rel_eq (by omega) (by omega) hp

kit_rewrite ruleRingIntPolyNormRelEqPosNeg :
  [pEq (pIntMul2 (pnum 4) (pIntSub (pvar 0) (pvar 1)))
       (pIntMul2 (pnum 5) (pIntSub (pvar 2) (pvar 3)))] ⊢
    pEq (pvar 0) (pvar 1) ↦ pEq (pvar 2) (pvar 3) with [gLitPos 4, gLitNeg 5]
  by
    exact sound_int_poly_norm_rel rfl (· = ·) (by prove_ev_rel) fun h4 h5 hg4 hg5 hp =>
      have hcx := sg_gLitPos_int h4 hg4; have hcy := sg_gLitNeg_int h5 hg5
      int_poly_norm_rel_eq (by omega) (by omega) hp

end

@[expose] public section

kit_rewrite ruleRingIntPolyNormRelEqNegPos :
  [pEq (pIntMul2 (pnum 4) (pIntSub (pvar 0) (pvar 1)))
       (pIntMul2 (pnum 5) (pIntSub (pvar 2) (pvar 3)))] ⊢
    pEq (pvar 0) (pvar 1) ↦ pEq (pvar 2) (pvar 3) with [gLitNeg 4, gLitPos 5]
  by
    exact sound_int_poly_norm_rel rfl (· = ·) (by prove_ev_rel) fun h4 h5 hg4 hg5 hp =>
      have hcx := sg_gLitNeg_int h4 hg4; have hcy := sg_gLitPos_int h5 hg5
      int_poly_norm_rel_eq (by omega) (by omega) hp

end

public section

kit_rewrite ruleRingIntPolyNormRelEqNegNeg :
  [pEq (pIntMul2 (pnum 4) (pIntSub (pvar 0) (pvar 1)))
       (pIntMul2 (pnum 5) (pIntSub (pvar 2) (pvar 3)))] ⊢
    pEq (pvar 0) (pvar 1) ↦ pEq (pvar 2) (pvar 3) with [gLitNeg 4, gLitNeg 5]
  by
    exact sound_int_poly_norm_rel rfl (· = ·) (by prove_ev_rel) fun h4 h5 hg4 hg5 hp =>
      have hcx := sg_gLitNeg_int h4 hg4; have hcy := sg_gLitNeg_int h5 hg5
      int_poly_norm_rel_eq (by omega) (by omega) hp

kit_rewrite ruleRingIntPolyNormRelLtPos :
  [pEq (pIntMul2 (pnum 4) (pIntSub (pvar 0) (pvar 1)))
       (pIntMul2 (pnum 5) (pIntSub (pvar 2) (pvar 3)))] ⊢
    pIntLt (pvar 0) (pvar 1) ↦ pIntLt (pvar 2) (pvar 3) with [gLitPos 4, gLitPos 5]
  by
    exact sound_int_poly_norm_rel rfl Ops.Ints.intLt (by prove_ev_rel) fun h4 h5 hg4 hg5 hp =>
      int_poly_norm_rel_lt_pos (sg_gLitPos_int h4 hg4) (sg_gLitPos_int h5 hg5) hp

kit_rewrite ruleRingIntPolyNormRelLtNeg :
  [pEq (pIntMul2 (pnum 4) (pIntSub (pvar 0) (pvar 1)))
       (pIntMul2 (pnum 5) (pIntSub (pvar 2) (pvar 3)))] ⊢
    pIntLt (pvar 0) (pvar 1) ↦ pIntLt (pvar 2) (pvar 3) with [gLitNeg 4, gLitNeg 5]
  by
    exact sound_int_poly_norm_rel rfl Ops.Ints.intLt (by prove_ev_rel) fun h4 h5 hg4 hg5 hp =>
      int_poly_norm_rel_lt_neg (sg_gLitNeg_int h4 hg4) (sg_gLitNeg_int h5 hg5) hp

kit_rewrite ruleRingIntPolyNormRelLePos :
  [pEq (pIntMul2 (pnum 4) (pIntSub (pvar 0) (pvar 1)))
       (pIntMul2 (pnum 5) (pIntSub (pvar 2) (pvar 3)))] ⊢
    pIntLe (pvar 0) (pvar 1) ↦ pIntLe (pvar 2) (pvar 3) with [gLitPos 4, gLitPos 5]
  by
    exact sound_int_poly_norm_rel rfl Ops.Ints.intLe (by prove_ev_rel) fun h4 h5 hg4 hg5 hp =>
      int_poly_norm_rel_le_pos (sg_gLitPos_int h4 hg4) (sg_gLitPos_int h5 hg5) hp

kit_rewrite ruleRingIntPolyNormRelLeNeg :
  [pEq (pIntMul2 (pnum 4) (pIntSub (pvar 0) (pvar 1)))
       (pIntMul2 (pnum 5) (pIntSub (pvar 2) (pvar 3)))] ⊢
    pIntLe (pvar 0) (pvar 1) ↦ pIntLe (pvar 2) (pvar 3) with [gLitNeg 4, gLitNeg 5]
  by
    exact sound_int_poly_norm_rel rfl Ops.Ints.intLe (by prove_ev_rel) fun h4 h5 hg4 hg5 hp =>
      int_poly_norm_rel_le_neg (sg_gLitNeg_int h4 hg4) (sg_gLitNeg_int h5 hg5) hp

kit_rewrite ruleRingIntPolyNormRelGtPos :
  [pEq (pIntMul2 (pnum 4) (pIntSub (pvar 0) (pvar 1)))
       (pIntMul2 (pnum 5) (pIntSub (pvar 2) (pvar 3)))] ⊢
    pIntGt (pvar 0) (pvar 1) ↦ pIntGt (pvar 2) (pvar 3) with [gLitPos 4, gLitPos 5]
  by
    exact sound_int_poly_norm_rel rfl Ops.Ints.intGt (by prove_ev_rel) fun h4 h5 hg4 hg5 hp =>
      int_poly_norm_rel_lt_pos (sg_gLitPos_int h4 hg4) (sg_gLitPos_int h5 hg5)
        (int_swap_sub_eq hp)

kit_rewrite ruleRingIntPolyNormRelGtNeg :
  [pEq (pIntMul2 (pnum 4) (pIntSub (pvar 0) (pvar 1)))
       (pIntMul2 (pnum 5) (pIntSub (pvar 2) (pvar 3)))] ⊢
    pIntGt (pvar 0) (pvar 1) ↦ pIntGt (pvar 2) (pvar 3) with [gLitNeg 4, gLitNeg 5]
  by
    exact sound_int_poly_norm_rel rfl Ops.Ints.intGt (by prove_ev_rel) fun h4 h5 hg4 hg5 hp =>
      int_poly_norm_rel_lt_neg (sg_gLitNeg_int h4 hg4) (sg_gLitNeg_int h5 hg5)
        (int_swap_sub_eq hp)

kit_rewrite ruleRingIntPolyNormRelGePos :
  [pEq (pIntMul2 (pnum 4) (pIntSub (pvar 0) (pvar 1)))
       (pIntMul2 (pnum 5) (pIntSub (pvar 2) (pvar 3)))] ⊢
    pIntGe (pvar 0) (pvar 1) ↦ pIntGe (pvar 2) (pvar 3) with [gLitPos 4, gLitPos 5]
  by
    exact sound_int_poly_norm_rel rfl Ops.Ints.intGe (by prove_ev_rel) fun h4 h5 hg4 hg5 hp =>
      int_poly_norm_rel_le_pos (sg_gLitPos_int h4 hg4) (sg_gLitPos_int h5 hg5)
        (int_swap_sub_eq hp)

kit_rewrite ruleRingIntPolyNormRelGeNeg :
  [pEq (pIntMul2 (pnum 4) (pIntSub (pvar 0) (pvar 1)))
       (pIntMul2 (pnum 5) (pIntSub (pvar 2) (pvar 3)))] ⊢
    pIntGe (pvar 0) (pvar 1) ↦ pIntGe (pvar 2) (pvar 3) with [gLitNeg 4, gLitNeg 5]
  by
    exact sound_int_poly_norm_rel rfl Ops.Ints.intGe (by prove_ev_rel) fun h4 h5 hg4 hg5 hp =>
      int_poly_norm_rel_le_neg (sg_gLitNeg_int h4 hg4) (sg_gLitNeg_int h5 hg5)
        (int_swap_sub_eq hp)

kit_rewrite ruleRingRealPolyNormRelEqNz :
  [ pEq (pRealMul2 (pvar 4) (pRealSub (pvar 0) (pvar 1)))
        (pRealMul2 (pvar 5) (pRealSub (pvar 2) (pvar 3)))
  , pEq (pEq (pvar 4) pRealZero) pFalse
  , pEq (pEq (pvar 5) pRealZero) pFalse ] ⊢
    pEq (pvar 0) (pvar 1) ↦ pEq (pvar 2) (pvar 3)
  by
    intro tm si _ hp vL vR hL hR _
    letI : RealField tm.R := tm.realField
    rcases hp _ (List.mem_cons_self ..) with ⟨vp0, hvp0D, hvp0⟩
    rcases hp _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with ⟨vp1, hvp1D, hvp1⟩
    rcases hp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) with
      ⟨vp2, hvp2D, hvp2⟩
    rcases unpack_real_poly_prem hvp0D hvp0 with
      ⟨x1, x2, y1, y2, cx, cy, h0, h1, h2, h3, h4, h5, hEq⟩
    have eP1 := patDenotes_imp_evalSimplePat? (by decide) hvp1D
    have eP2 := patDenotes_imp_evalSimplePat? (by decide) hvp2D
    have eL := patDenotes_imp_evalSimplePat? (by decide) hL
    have eR := patDenotes_imp_evalSimplePat? (by decide) hR
    eval_pat_tree; rw [h4] at eP1; rw [h5] at eP2; rw [h0, h1] at eL; rw [h2, h3] at eR
    eval_pat_simp; rw [← eP1] at hvp1; rw [← eP2] at hvp2; rw [← eL, ← eR]
    dsimp only at hvp1 hvp2
    exact dyn_mk_eq (propext (real_poly_norm_rel_eq (of_eq_false hvp1) (of_eq_false hvp2) hEq))

kit_rewrite ruleRingRealPolyNormRelLtPos :
  [ pEq (pRealMul2 (pvar 4) (pRealSub (pvar 0) (pvar 1)))
        (pRealMul2 (pvar 5) (pRealSub (pvar 2) (pvar 3)))
  , pEq (pRealLt pRealZero (pvar 4)) pTrue
  , pEq (pRealLt pRealZero (pvar 5)) pTrue ] ⊢
    pRealLt (pvar 0) (pvar 1) ↦ pRealLt (pvar 2) (pvar 3)
  by
    exact sound_real_poly_norm_pos rfl Ops.Reals.realLt (by prove_ev_rel)
      fun hcx hcy hp => real_poly_norm_rel_lt_pos hcx hcy hp

kit_rewrite ruleRingRealPolyNormRelLtNeg :
  [ pEq (pRealMul2 (pvar 4) (pRealSub (pvar 0) (pvar 1)))
        (pRealMul2 (pvar 5) (pRealSub (pvar 2) (pvar 3)))
  , pEq (pRealLt (pvar 4) pRealZero) pTrue
  , pEq (pRealLt (pvar 5) pRealZero) pTrue ] ⊢
    pRealLt (pvar 0) (pvar 1) ↦ pRealLt (pvar 2) (pvar 3)
  by
    exact sound_real_poly_norm_neg rfl Ops.Reals.realLt (by prove_ev_rel)
      fun hcx hcy hp => real_poly_norm_rel_lt_neg hcx hcy hp

kit_rewrite ruleRingRealPolyNormRelLePos :
  [ pEq (pRealMul2 (pvar 4) (pRealSub (pvar 0) (pvar 1)))
        (pRealMul2 (pvar 5) (pRealSub (pvar 2) (pvar 3)))
  , pEq (pRealLt pRealZero (pvar 4)) pTrue
  , pEq (pRealLt pRealZero (pvar 5)) pTrue ] ⊢
    pRealLe (pvar 0) (pvar 1) ↦ pRealLe (pvar 2) (pvar 3)
  by
    exact sound_real_poly_norm_pos rfl Ops.Reals.realLe (by prove_ev_rel)
      fun hcx hcy hp => real_poly_norm_rel_le_pos hcx hcy hp

kit_rewrite ruleRingRealPolyNormRelLeNeg :
  [ pEq (pRealMul2 (pvar 4) (pRealSub (pvar 0) (pvar 1)))
        (pRealMul2 (pvar 5) (pRealSub (pvar 2) (pvar 3)))
  , pEq (pRealLt (pvar 4) pRealZero) pTrue
  , pEq (pRealLt (pvar 5) pRealZero) pTrue ] ⊢
    pRealLe (pvar 0) (pvar 1) ↦ pRealLe (pvar 2) (pvar 3)
  by
    exact sound_real_poly_norm_neg rfl Ops.Reals.realLe (by prove_ev_rel)
      fun hcx hcy hp => real_poly_norm_rel_le_neg hcx hcy hp

kit_rewrite ruleRingRealPolyNormRelGtPos :
  [ pEq (pRealMul2 (pvar 4) (pRealSub (pvar 0) (pvar 1)))
        (pRealMul2 (pvar 5) (pRealSub (pvar 2) (pvar 3)))
  , pEq (pRealLt pRealZero (pvar 4)) pTrue
  , pEq (pRealLt pRealZero (pvar 5)) pTrue ] ⊢
    pRealGt (pvar 0) (pvar 1) ↦ pRealGt (pvar 2) (pvar 3)
  by
    exact sound_real_poly_norm_pos rfl Ops.Reals.realGt (by prove_ev_rel)
      fun hcx hcy hp => real_poly_norm_rel_lt_pos hcx hcy (real_swap_sub_eq hp)

kit_rewrite ruleRingRealPolyNormRelGtNeg :
  [ pEq (pRealMul2 (pvar 4) (pRealSub (pvar 0) (pvar 1)))
        (pRealMul2 (pvar 5) (pRealSub (pvar 2) (pvar 3)))
  , pEq (pRealLt (pvar 4) pRealZero) pTrue
  , pEq (pRealLt (pvar 5) pRealZero) pTrue ] ⊢
    pRealGt (pvar 0) (pvar 1) ↦ pRealGt (pvar 2) (pvar 3)
  by
    exact sound_real_poly_norm_neg rfl Ops.Reals.realGt (by prove_ev_rel)
      fun hcx hcy hp => real_poly_norm_rel_lt_neg hcx hcy (real_swap_sub_eq hp)

kit_rewrite ruleRingRealPolyNormRelGePos :
  [ pEq (pRealMul2 (pvar 4) (pRealSub (pvar 0) (pvar 1)))
        (pRealMul2 (pvar 5) (pRealSub (pvar 2) (pvar 3)))
  , pEq (pRealLt pRealZero (pvar 4)) pTrue
  , pEq (pRealLt pRealZero (pvar 5)) pTrue ] ⊢
    pRealGe (pvar 0) (pvar 1) ↦ pRealGe (pvar 2) (pvar 3)
  by
    exact sound_real_poly_norm_pos rfl Ops.Reals.realGe (by prove_ev_rel)
      fun hcx hcy hp => real_poly_norm_rel_le_pos hcx hcy (real_swap_sub_eq hp)

kit_rewrite ruleRingRealPolyNormRelGeNeg :
  [ pEq (pRealMul2 (pvar 4) (pRealSub (pvar 0) (pvar 1)))
        (pRealMul2 (pvar 5) (pRealSub (pvar 2) (pvar 3)))
  , pEq (pRealLt (pvar 4) pRealZero) pTrue
  , pEq (pRealLt (pvar 5) pRealZero) pTrue ] ⊢
    pRealGe (pvar 0) (pvar 1) ↦ pRealGe (pvar 2) (pvar 3)
  by
    exact sound_real_poly_norm_neg rfl Ops.Reals.realGe (by prove_ev_rel)
      fun hcx hcy hp => real_poly_norm_rel_le_neg hcx hcy (real_swap_sub_eq hp)

/-! ## 4. Bundled Rule Lists & Deterministic `"CPCR"` ROM Packaging -/

/-- Complete `Cpc.Rare.Lib.Ring` verified rule table (`111` verified `VerifiedRule`s). -/
def ringVerifiedRules : List VerifiedRule :=
  [ toVerifiedRule ruleRingIntAddComm, toVerifiedRule ruleRingIntAddAssoc
  , toVerifiedRule ruleRingIntAddLeftComm, toVerifiedRule ruleRingIntAddZeroRight
  , toVerifiedRule ruleRingIntAddZeroLeft, toVerifiedRule ruleRingIntAddNegSelf
  , toVerifiedRule ruleRingIntNegAddSelf, toVerifiedRule ruleRingIntSubElim
  , toVerifiedRule ruleRingIntSubSelf, toVerifiedRule ruleRingIntSubZero
  , toVerifiedRule ruleRingIntZeroSub, toVerifiedRule ruleRingIntNegNeg
  , toVerifiedRule ruleRingIntNegZero, toVerifiedRule ruleRingIntNegAdd
  , toVerifiedRule ruleRingIntNegSub, toVerifiedRule ruleRingIntNegMulNegOneOp
  , toVerifiedRule ruleRingIntNegMulNegOneLit, toVerifiedRule ruleRingIntMulComm
  , toVerifiedRule ruleRingIntMulAssoc, toVerifiedRule ruleRingIntMulLeftComm
  , toVerifiedRule ruleRingIntMulOneRight, toVerifiedRule ruleRingIntMulOneLeft
  , toVerifiedRule ruleRingIntMulZeroRight, toVerifiedRule ruleRingIntMulZeroLeft
  , toVerifiedRule ruleRingIntNegMul, toVerifiedRule ruleRingIntMulNeg
  , toVerifiedRule ruleRingIntLeftDistrib, toVerifiedRule ruleRingIntRightDistrib
  , toVerifiedRule ruleRingIntLeftDistribSub, toVerifiedRule ruleRingIntRightDistribSub
  , toVerifiedRule ruleRingIntCollectCoeff, toVerifiedRule ruleRingIntCollectUnitRight
  , toVerifiedRule ruleRingIntAddDropZeroV, toVerifiedRule ruleRingIntMulDropOneV
  , toVerifiedRule ruleRingRealAddComm, toVerifiedRule ruleRingRealAddAssoc
  , toVerifiedRule ruleRingRealAddLeftComm, toVerifiedRule ruleRingRealAddZeroRight
  , toVerifiedRule ruleRingRealAddZeroLeft, toVerifiedRule ruleRingRealAddNegSelf
  , toVerifiedRule ruleRingRealNegAddSelf, toVerifiedRule ruleRingRealSubElim
  , toVerifiedRule ruleRingRealSubSelf, toVerifiedRule ruleRingRealNegNeg
  , toVerifiedRule ruleRingRealNegAdd, toVerifiedRule ruleRingRealNegSub
  , toVerifiedRule ruleRingRealNegMulNegOne, toVerifiedRule ruleRingRealMulComm
  , toVerifiedRule ruleRingRealMulAssoc, toVerifiedRule ruleRingRealMulLeftComm
  , toVerifiedRule ruleRingRealMulOneRight, toVerifiedRule ruleRingRealMulOneLeft
  , toVerifiedRule ruleRingRealMulZeroRight, toVerifiedRule ruleRingRealMulZeroLeft
  , toVerifiedRule ruleRingRealNegMul, toVerifiedRule ruleRingRealMulNeg
  , toVerifiedRule ruleRingRealLeftDistrib, toVerifiedRule ruleRingRealRightDistrib
  , toVerifiedRule ruleRingRealCollectCoeff, toVerifiedRule ruleRingToRealAdd
  , toVerifiedRule ruleRingToRealSub, toVerifiedRule ruleRingToRealMul
  , toVerifiedRule ruleRingToRealNeg, toVerifiedRule ruleRingBvAddComm
  , toVerifiedRule ruleRingBvAddAssoc, toVerifiedRule ruleRingBvAddLeftComm
  , toVerifiedRule ruleRingBvAddZeroRight, toVerifiedRule ruleRingBvAddZeroLeft
  , toVerifiedRule ruleRingBvAddNegSelf, toVerifiedRule ruleRingBvNegAddSelf
  , toVerifiedRule ruleRingBvSubElim, toVerifiedRule ruleRingBvSubSelf
  , toVerifiedRule ruleRingBvNegNeg, toVerifiedRule ruleRingBvNegAdd
  , toVerifiedRule ruleRingBvNegMulOnes, toVerifiedRule ruleRingBvMulComm
  , toVerifiedRule ruleRingBvMulAssoc, toVerifiedRule ruleRingBvMulLeftComm
  , toVerifiedRule ruleRingBvMulOneRight, toVerifiedRule ruleRingBvMulOneLeft
  , toVerifiedRule ruleRingBvMulZeroRight, toVerifiedRule ruleRingBvMulZeroLeft
  , toVerifiedRule ruleRingBvNegMul, toVerifiedRule ruleRingBvMulNeg
  , toVerifiedRule ruleRingBvLeftDistrib, toVerifiedRule ruleRingBvRightDistrib
  , toVerifiedRule ruleRingBvCollectCoeff, toVerifiedRule ruleRingBvAddDropZeroV
  , toVerifiedRule ruleRingBvMulDropOneV, toVerifiedRule ruleRingBvPolyNormEq
  , toVerifiedRule ruleRingIntPolyNormRelEqPosPos, toVerifiedRule ruleRingIntPolyNormRelEqPosNeg
  , toVerifiedRule ruleRingIntPolyNormRelEqNegPos, toVerifiedRule ruleRingIntPolyNormRelEqNegNeg
  , toVerifiedRule ruleRingIntPolyNormRelLtPos, toVerifiedRule ruleRingIntPolyNormRelLtNeg
  , toVerifiedRule ruleRingIntPolyNormRelLePos, toVerifiedRule ruleRingIntPolyNormRelLeNeg
  , toVerifiedRule ruleRingIntPolyNormRelGtPos, toVerifiedRule ruleRingIntPolyNormRelGtNeg
  , toVerifiedRule ruleRingIntPolyNormRelGePos, toVerifiedRule ruleRingIntPolyNormRelGeNeg
  , toVerifiedRule ruleRingRealPolyNormRelEqNz
  , toVerifiedRule ruleRingRealPolyNormRelLtPos, toVerifiedRule ruleRingRealPolyNormRelLtNeg
  , toVerifiedRule ruleRingRealPolyNormRelLePos, toVerifiedRule ruleRingRealPolyNormRelLeNeg
  , toVerifiedRule ruleRingRealPolyNormRelGtPos, toVerifiedRule ruleRingRealPolyNormRelGtNeg
  , toVerifiedRule ruleRingRealPolyNormRelGePos, toVerifiedRule ruleRingRealPolyNormRelGeNeg ]

/-- Deterministic `"CPCR"` binary ROM compiled from `ringVerifiedRules`. -/
def ringRomBytes : ByteArray :=
  (encodeVerifiedRom ringVerifiedRules).getD ByteArray.empty

theorem ringRom_encode_isSome : (encodeVerifiedRom ringVerifiedRules).isSome = true :=
  encodeRom_isSome_of_bounded (by decide) (by decide)

/-- Semantic ROM soundness (`SemRomSound`) for `ringRomBytes` (`<= std3`). -/
theorem ringRom_sound : SemRomSound ringRomBytes :=
  encodeVerifiedRom_getD_sound ringRom_encode_isSome

end

end LeanQbe.T.Examples.Cpc.Rare.Lib.Ring
