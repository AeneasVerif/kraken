/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519FieldPrime
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519NafBase

/-!
# Pure-Algebraic Ed25519 / RFC 8032 Verification Finale Bridge
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyMath`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide`, Init-only algebraic finale connecting `curve25519-dalek` Straus verification
directly to `Boot0Ed25519Spec.{ed25519VerifyCore, ed25519phVerifySpec, ed25519phVerifyStrictSpec,
ed25519VerifyStrictSpec}` (building on `Boot0Ed25519FieldPrime.p25519_prime`):

1. **Complete Twisted-Edwards Group Law on `ExtPoint.Valid`:**
   Bernstein-Lange completeness (`edPointAdd_valid`, `edPointDouble_valid`), `Equiv` transitivity
   and congruence, associativity (`edPointAdd_assoc`), inverses (`edPointAdd_neg_right`,
   `edPointAdd_sub_iff`), and cofactor-8 homomorphism (`edPointMul8_add`).
2. **Scalar Multiplication, `edOddMul`, & Straus/NAF Step-Invariant Algebra:**
   `edNMul`, signed `edZMul`, `edScalarmult_equiv_edNMul`, `edOddMul_equiv_edNMul`,
   `edZMul_straus_step`, and `nafHorner_eq_nafSumPrefix`.
3. **Canonical Encoding Injectivity, Round-Trip, & RFC 8032 Finale Bridge:**
   `edPointEncode_inj`, `edPointDecode_edPointEncode` (so `verify_prehashed`'s `memcmp == 0`
   automatically witnesses `∃ R, edPointDecode (sig.take 32) = some R`),
   `ed25519_straus_implies_verifyCore`, `ed25519_straus_implies_verify_prehashed`,
   `ed25519_straus_implies_verify_prehashed_strict`, and `ed25519_straus_implies_verify_strict`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 550

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Crypto.Sha512.Spec

public section

/-! ## 1. Affine Curve Algebra & Complete Twisted-Edwards Group Laws -/

private local instance : NeZero p25519 := ⟨by decide⟩

abbrev Fp := Fin p25519
private def toFp (n : Nat) : Fp := ⟨n % p25519, Nat.mod_lt n p25519_pos⟩
private def fpInv (x : Fp) : Fp := toFp (feInv x.val)

private theorem toFp_eq_iff {a b : Nat} : toFp a = toFp b ↔ a % p25519 = b % p25519 :=
  ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
private theorem toFp_add (a b : Nat) : toFp (a + b) = toFp a + toFp b := Fin.ext (Nat.add_mod _ _ _)
private theorem toFp_mul (a b : Nat) : toFp (a * b) = toFp a * toFp b := Fin.ext (Nat.mul_mod _ _ _)
private theorem toFp_feAdd (a b : Nat) : toFp (feAdd a b) = toFp a + toFp b :=
  (Fin.ext (Nat.mod_mod _ _)).trans (toFp_add a b)
private theorem toFp_feSub (a b : Nat) : toFp (feSub a b) = toFp a - toFp b := by
  apply Fin.ext
  change (a + p25519 - b % p25519) % p25519 % p25519 =
    (p25519 - b % p25519 + a % p25519) % p25519
  rw [Nat.mod_mod, Nat.add_sub_assoc (Nat.le_of_lt (Nat.mod_lt b p25519_pos)),
      Nat.add_comm a (p25519 - b % p25519), Nat.add_mod (p25519 - b % p25519) a,
      Nat.add_mod (p25519 - b % p25519) (a % p25519), Nat.mod_mod]
private theorem toFp_feNeg (a : Nat) : toFp (feNeg a) = -toFp a := by
  unfold feNeg; rw [toFp_feSub]; have h0 : toFp 0 = (0 : Fp) := Fin.ext rfl; rw [h0]; grind
private theorem toFp_feMul (a b : Nat) : toFp (feMul a b) = toFp a * toFp b :=
  (Fin.ext (Nat.mod_mod _ _)).trans (toFp_mul a b)
private theorem toFp_feSqr (a : Nat) : toFp (feSqr a) = toFp a * toFp a := toFp_feMul a a
private theorem toFp_ed2D : toFp ed2D = (2 : Fp) * toFp edD := by
  apply Fin.ext; change (2 * edD) % p25519 % p25519 = (2 % p25519 * (edD % p25519)) % p25519
  rw [Nat.mod_mod, ← Nat.mul_mod]
private theorem toFp_zero : toFp 0 = (0 : Fp) := Fin.ext rfl
private theorem toFp_one : toFp 1 = (1 : Fp) := Fin.ext (by decide)

private theorem fp_mul_zero_iff {a b : Fp} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  have h := feMul_eq_zero_iff (a := a.val) (b := b.val)
  constructor
  · intro hab
    rcases h.mp (congrArg Fin.val hab) with ha | hb
    · left; exact Fin.ext (by rw [Nat.mod_eq_of_lt a.isLt] at ha; exact ha)
    · right; exact Fin.ext (by rw [Nat.mod_eq_of_lt b.isLt] at hb; exact hb)
  · rintro (rfl | rfl) <;> grind

private theorem fp_mul_cancel_left {a b c : Fp} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  rcases fp_mul_zero_iff.mp (by grind : a * (b - c) = 0) with h1 | h2
  · exact absurd h1 ha
  · grind

private theorem fp_edD_nonsquare (s : Fp) : s * s ≠ toFp edD := fun h => by
  apply edD_nonsquare s.val
  have hv := congrArg Fin.val h
  change (s.val * s.val) % p25519 = edD % p25519 at hv
  rwa [Nat.mod_eq_of_lt (by decide : edD < p25519)] at hv

private theorem fp_sqrtM1_sq : toFp edSqrtM1 * toFp edSqrtM1 = -(1 : Fp) := by
  have h0 : toFp edSqrtM1 * toFp edSqrtM1 + 1 = 0 := Fin.ext (by
    change ((edSqrtM1 % p25519 * (edSqrtM1 % p25519)) % p25519 + 1 % p25519) % p25519 = 0
    rw [← Nat.mul_mod, ← Nat.add_mod]; exact edSqrtM1_sq)
  grind

private theorem fp_inv_mul {z : Fp} (hz : z ≠ 0) : z * fpInv z = 1 := by
  apply Fin.ext
  have hzM : z.val % p25519 ≠ 0 := by rw [Nat.mod_eq_of_lt z.isLt]; exact fun h => hz (Fin.ext h)
  change (z.val * (feInv z.val % p25519)) % p25519 = 1 % p25519
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, feMul_feInv hzM]; decide

private theorem fp_div_sq_ne_edD {u v : Fp} (hv : v ≠ 0) :
    toFp edD * (v * v) ≠ u * u := fun hEq => by
  have hInv := fp_inv_mul hv
  have h1 : (v * fpInv v) * (v * fpInv v) = 1 := by rw [hInv]; grind
  exact fp_edD_nonsquare (u * fpInv v) (by grind)

private theorem fp_div_neg_sq_ne_edD {u v : Fp} (hv : v ≠ 0) :
    toFp edD * (v * v) ≠ -(u * u) := fun hEq => by
  have hM1 := fp_sqrtM1_sq
  exact fp_div_sq_ne_edD (u := u * toFp edSqrtM1) hv (by grind)

private def OnAff (p : Fp × Fp) : Prop :=
  p.2 * p.2 = p.1 * p.1 + 1 + toFp edD * ((p.1 * p.2) * (p.1 * p.2))

def aff (P : ExtPoint) : Fp × Fp :=
  (toFp P.X * toFp (feInv P.Z), toFp P.Y * toFp (feInv P.Z))

def affAdd (p q : Fp × Fp) : Fp × Fp :=
  let t := toFp edD * (p.1 * p.2 * q.1 * q.2)
  ((p.1 * q.2 + p.2 * q.1) * fpInv (1 + t), (p.2 * q.2 + p.1 * q.1) * fpInv (1 - t))

private def affNeg (p : Fp × Fp) : Fp × Fp := (-p.1, p.2)
private def affZero : Fp × Fp := (0, 1)

private theorem toFp_onCurve {P : ExtPoint} (h : P.OnCurve) :
    toFp P.Y * toFp P.Y = toFp P.X * toFp P.X + toFp P.Z * toFp P.Z +
      toFp edD * (toFp P.T * toFp P.T) ∧
    toFp P.X * toFp P.Y = toFp P.Z * toFp P.T := by
  rcases h with ⟨_, _, _, _, hc, ht⟩
  exact ⟨by rw [← toFp_mul, ← toFp_mul, ← toFp_mul, ← toFp_mul, ← toFp_mul,
                ← toFp_add, ← toFp_add]; exact toFp_eq_iff.mpr hc,
         by rw [← toFp_mul, ← toFp_mul]; exact toFp_eq_iff.mpr ht⟩

private theorem toFp_Z_ne_zero {P : ExtPoint} (h : P.Valid) : toFp P.Z ≠ 0 := fun h0 => by
  have hv := congrArg Fin.val h0; change P.Z % p25519 = 0 at hv
  rw [Nat.mod_eq_of_lt h.1.2.2.1] at hv; exact h.2 hv

private theorem aff_onCurve {P : ExtPoint} (h : P.Valid) :
    OnAff (aff P) ∧ toFp P.T * toFp (feInv P.Z) = (aff P).1 * (aff P).2 ∧
    toFp P.Z * toFp (feInv P.Z) = 1 := by
  have hZ0 := toFp_Z_ne_zero h
  have hZi : toFp P.Z * toFp (feInv P.Z) = 1 := by
    have h1 := fp_inv_mul hZ0
    unfold fpInv at h1; rw [show (toFp P.Z).val = P.Z from Nat.mod_eq_of_lt h.1.2.2.1] at h1
    exact h1
  obtain ⟨hc, ht⟩ := toFp_onCurve h.1
  have hT : toFp P.T * toFp (feInv P.Z) = (aff P).1 * (aff P).2 :=
    fp_mul_cancel_left hZ0 (by unfold aff; dsimp only; grind)
  refine ⟨?_, hT, hZi⟩
  unfold OnAff aff; dsimp only at hT ⊢
  have hZi2 : (toFp P.Z * toFp (feInv P.Z)) * (toFp P.Z * toFp (feInv P.Z)) = 1 := by
    rw [hZi]; grind
  have hC2 : (toFp P.Y * toFp (feInv P.Z)) * (toFp P.Y * toFp (feInv P.Z)) =
      (toFp P.X * toFp (feInv P.Z)) * (toFp P.X * toFp (feInv P.Z)) +
      (toFp P.Z * toFp (feInv P.Z)) * (toFp P.Z * toFp (feInv P.Z)) +
      toFp edD * ((toFp P.T * toFp (feInv P.Z)) * (toFp P.T * toFp (feInv P.Z))) := by grind
  rw [hZi2, hT] at hC2; exact hC2

private theorem edwards_complete_ring {R : Type} [Lean.Grind.CommRing R] (d x1 y1 x2 y2 : R)
    (c1 : y1 * y1 = x1 * x1 + 1 + d * ((x1 * y1) * (x1 * y1)))
    (c2 : y2 * y2 = x2 * x2 + 1 + d * ((x2 * y2) * (x2 * y2))) :
    (d * (x1 * y1 * x2 * y2) = 1 → (x2 * y1 - x1 * y2) * (y1 * y2 + x1 * x2) = 0) ∧
    (d * (x1 * y1 * x2 * y2) = -1 → (x1 * x2 - y1 * y2) * (x2 * y1 + x1 * y2) = 0) := by
  constructor <;> intro h <;> grind

private theorem aff_denom_ne_zero {p q : Fp × Fp} (hp : OnAff p) (hq : OnAff q) :
    (1 + toFp edD * (p.1 * p.2 * q.1 * q.2) ≠ 0) ∧
    (1 - toFp edD * (p.1 * p.2 * q.1 * q.2) ≠ 0) := by
  obtain ⟨hPos, hNeg⟩ := edwards_complete_ring (toFp edD) p.1 p.2 q.1 q.2 hp hq
  have hCases : ∀ eps : Fp, (eps = 1 ∨ eps = -1) → toFp edD * (p.1 * p.2 * q.1 * q.2) ≠ eps := by
    intro eps heps hEq
    have hNe0 : p.1 * p.2 * q.1 * q.2 ≠ 0 := fun h0 => by
      rw [h0] at hEq; rcases heps with rfl | rfl <;> exact absurd hEq (by decide)
    have hx1 : p.1 ≠ 0 := fun h0 => hNe0 (by rw [h0]; grind)
    have hx2 : q.1 ≠ 0 := fun h0 => hNe0 (by rw [h0]; grind)
    have hy2 : q.2 ≠ 0 := fun h0 => hNe0 (by rw [h0]; grind)
    have hx1y2 : p.1 * q.2 ≠ 0 := fun h0 => by
      rcases fp_mul_zero_iff.mp h0 with h | h
      · exact hx1 h
      · exact hy2 h
    have hx1x2 : p.1 * q.1 ≠ 0 := fun h0 => by
      rcases fp_mul_zero_iff.mp h0 with h | h
      · exact hx1 h
      · exact hx2 h
    rcases heps with rfl | rfl
    · rcases fp_mul_zero_iff.mp (hPos hEq) with hA | hB
      · exact fp_div_sq_ne_edD (u := 1) hx1y2 (by
          have : p.1 * p.2 * q.1 * q.2 = (p.1 * q.2) * (p.1 * q.2) := by grind
          rw [this] at hEq; grind)
      · exact fp_div_neg_sq_ne_edD (u := 1) hx1x2 (by
          have : p.1 * p.2 * q.1 * q.2 = -((p.1 * q.1) * (p.1 * q.1)) := by grind
          grind)
    · rcases fp_mul_zero_iff.mp (hNeg hEq) with hA | hB
      · exact fp_div_neg_sq_ne_edD (u := 1) hx1x2 (by
          have : p.1 * p.2 * q.1 * q.2 = (p.1 * q.1) * (p.1 * q.1) := by grind
          rw [this] at hEq; grind)
      · exact fp_div_sq_ne_edD (u := 1) hx1y2 (by
          have : p.1 * p.2 * q.1 * q.2 = -((p.1 * q.2) * (p.1 * q.2)) := by grind
          grind)
  exact ⟨fun h => hCases (-1) (Or.inr rfl) (by grind), fun h => hCases 1 (Or.inl rfl) (by grind)⟩

/-- **Bernstein-Lange Completeness:** For any two `Valid` points on Curve25519, unified extended
addition `edPointAdd P Q` never hits a zero denominator (`(edPointAdd P Q).Valid`). -/
theorem edPointAdd_valid {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) :
    (edPointAdd P Q).Valid := by
  refine ⟨edPointAdd_onCurve hP.1 hQ.1, fun hZ0 => ?_⟩
  obtain ⟨hAP, hTP, hZP⟩ := aff_onCurve hP
  obtain ⟨hAQ, hTQ, hZQ⟩ := aff_onCurve hQ
  obtain ⟨hU, hV⟩ := aff_denom_ne_zero hAP hAQ
  have h4Ne : (4 : Fp) ≠ 0 := by decide
  have hZAdd : toFp (edPointAdd P Q).Z =
      4 * ((toFp P.Z * toFp Q.Z - toFp edD * toFp P.T * toFp Q.T) *
           (toFp P.Z * toFp Q.Z + toFp edD * toFp P.T * toFp Q.T)) := by
    have hR : ∀ {R : Type} [Lean.Grind.CommRing R] (d z1 z2 t1 t2 : R),
        (z1 * z2 + z1 * z2 - 2 * d * t1 * t2) * (z1 * z2 + z1 * z2 + 2 * d * t1 * t2) =
        4 * ((z1 * z2 - d * t1 * t2) * (z1 * z2 + d * t1 * t2)) := fun _ _ _ _ _ => by grind
    dsimp only [edPointAdd]
    simp only [toFp_feMul, toFp_feSub, toFp_feAdd, toFp_ed2D]
    exact hR (toFp edD) (toFp P.Z) (toFp Q.Z) (toFp P.T) (toFp Q.T)
  have hF0 : toFp (edPointAdd P Q).Z = 0 := by rw [hZ0]; exact toFp_zero
  rw [hZAdd] at hF0
  rcases fp_mul_zero_iff.mp hF0 with h4 | hProd
  · exact h4Ne h4
  · rcases fp_mul_zero_iff.mp hProd with hSub | hAdd
    · apply hV
      have : (toFp P.Z * toFp Q.Z - toFp edD * toFp P.T * toFp Q.T) *
          (toFp (feInv P.Z) * toFp (feInv Q.Z)) = 0 := by rw [hSub]; grind
      unfold aff at hTP hTQ ⊢; dsimp only at hTP hTQ ⊢; grind
    · apply hU
      have : (toFp P.Z * toFp Q.Z + toFp edD * toFp P.T * toFp Q.T) *
          (toFp (feInv P.Z) * toFp (feInv Q.Z)) = 0 := by rw [hAdd]; grind
      unfold aff at hTP hTQ ⊢; dsimp only at hTP hTQ ⊢; grind

theorem edPointDouble_valid {P : ExtPoint} (hP : P.Valid) : (edPointDouble P).Valid := by
  refine ⟨edPointDouble_onCurve hP.1, fun hZ0 => ?_⟩
  have hAddV := edPointAdd_valid hP hP
  obtain ⟨hc, _⟩ := toFp_onCurve hP.1
  have hRel : toFp (edPointAdd P P).Z = -4 * toFp (edPointDouble P).Z := by
    have hR : ∀ {R : Type} [Lean.Grind.CommRing R] (d x y z t : R),
        y * y = x * x + z * z + d * (t * t) →
        (z * z + z * z - 2 * d * t * t) * (z * z + z * z + 2 * d * t * t) =
        -4 * ((y * y - x * x - (z * z + z * z)) * (y * y - x * x)) := fun _ _ _ _ _ _ => by grind
    dsimp only [edPointAdd, edPointDouble]
    simp only [toFp_feMul, toFp_feSub, toFp_feAdd, toFp_feSqr, toFp_ed2D]
    exact hR (toFp edD) (toFp P.X) (toFp P.Y) (toFp P.Z) (toFp P.T) hc
  have hAZ0 : (edPointAdd P P).Z % p25519 = 0 := by
    have hF0 : toFp (edPointDouble P).Z = 0 := by rw [hZ0]; exact toFp_zero
    rw [hF0, show (-4 : Fp) * 0 = 0 by grind] at hRel
    exact congrArg Fin.val hRel
  rw [Nat.mod_eq_of_lt hAddV.1.2.2.1] at hAZ0; exact hAddV.2 hAZ0

theorem edPointNeg_valid {P : ExtPoint} (hP : P.Valid) : (edPointNeg P).Valid := by
  obtain ⟨hc, ht⟩ := toFp_onCurve hP.1
  have hY : toFp (P.Y % p25519) = toFp P.Y := Fin.ext (Nat.mod_mod _ _)
  have hZ : toFp (P.Z % p25519) = toFp P.Z := Fin.ext (Nat.mod_mod _ _)
  refine ⟨⟨feNeg_lt _, Nat.mod_lt _ p25519_pos, Nat.mod_lt _ p25519_pos, feNeg_lt _, ?_, ?_⟩, ?_⟩
  · apply toFp_eq_iff.mp; dsimp only [edPointNeg]
    rw [toFp_mul, toFp_add, toFp_add, toFp_mul, toFp_mul, toFp_mul, toFp_mul,
        toFp_feNeg, toFp_feNeg, hY, hZ]; grind
  · apply toFp_eq_iff.mp; dsimp only [edPointNeg]
    rw [toFp_mul, toFp_mul, toFp_feNeg, toFp_feNeg, hY, hZ]; grind
  · dsimp only [edPointNeg]; rw [Nat.mod_eq_of_lt hP.1.2.2.1]; exact hP.2

theorem edPointSub_valid {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) :
    (edPointSub P Q).Valid := edPointAdd_valid hP (edPointNeg_valid hQ)

theorem edPointMul8_valid {P : ExtPoint} (hP : P.Valid) : (edPointMul8 P).Valid :=
  edPointDouble_valid (edPointDouble_valid (edPointDouble_valid hP))

private theorem edScalarmultAux_valid {P : ExtPoint} (hP : P.Valid) :
    ∀ rem k Q, Q.Valid → (edScalarmultAux rem k P Q).Valid
  | 0, _, _, hQ => hQ
  | r + 1, k, Q, hQ => by
    unfold edScalarmultAux; apply edScalarmultAux_valid hP r k; split
    · exact edPointAdd_valid (edPointDouble_valid hQ) hP
    · exact edPointDouble_valid hQ

theorem edScalarmult_valid {P : ExtPoint} (hP : P.Valid) (k : Nat) :
    (edScalarmult k P).Valid :=
  edScalarmultAux_valid hP 256 k edPointNeutral edPointNeutral_valid

theorem edOddMul_valid {P : ExtPoint} (hP : P.Valid) : ∀ j, (edOddMul P j).Valid
  | 0 => hP
  | j + 1 => edPointAdd_valid (edPointDouble_valid hP) (edOddMul_valid hP j)

private theorem extPointEquiv_iff_fp {P Q : ExtPoint} :
    P.Equiv Q ↔ toFp P.X * toFp Q.Z = toFp Q.X * toFp P.Z ∧
                toFp P.Y * toFp Q.Z = toFp Q.Y * toFp P.Z := by
  unfold ExtPoint.Equiv; rw [← toFp_eq_iff, ← toFp_eq_iff, toFp_mul, toFp_mul, toFp_mul, toFp_mul]

theorem extPointEquiv_iff_aff {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) :
    P.Equiv Q ↔ aff P = aff Q := by
  obtain ⟨_, _, hZP⟩ := aff_onCurve hP; obtain ⟨_, _, hZQ⟩ := aff_onCurve hQ
  rw [extPointEquiv_iff_fp, Prod.ext_iff]; unfold aff; dsimp only
  constructor
  · rintro ⟨hx, hy⟩; exact ⟨by grind, by grind⟩
  · rintro ⟨hx, hy⟩
    have h1 := congrArg (· * (toFp P.Z * toFp Q.Z)) hx
    have h2 := congrArg (· * (toFp P.Z * toFp Q.Z)) hy
    exact ⟨by grind, by grind⟩

private theorem aff_edPointNeutral : aff edPointNeutral = affZero := by
  unfold aff affZero edPointNeutral; rw [feInv_one, toFp_zero, toFp_one]
  exact Prod.ext (by grind) (by grind)

private theorem aff_edPointNeg {P : ExtPoint} (hP : P.Valid) :
    aff (edPointNeg P) = affNeg (aff P) := by
  unfold aff affNeg edPointNeg; dsimp only
  rw [toFp_feNeg, show toFp (P.Y % p25519) = toFp P.Y from Fin.ext (Nat.mod_mod _ _),
      Nat.mod_eq_of_lt hP.1.2.2.1]
  exact Prod.ext (by grind) rfl

private theorem ring_aff_add_proj_x {R : Type} [Lean.Grind.CommRing R]
    (d x1 y1 z1 t1 iz1 x2 y2 z2 t2 iz2 xr zr izr iu : R)
    (hTP : t1 * iz1 = (x1 * iz1) * (y1 * iz1)) (hZP : z1 * iz1 = 1)
    (hTQ : t2 * iz2 = (x2 * iz2) * (y2 * iz2)) (hZQ : z2 * iz2 = 1) (hZR : zr * izr = 1)
    (hX : xr * (z1 * z2 + d * t1 * t2) = zr * (x1 * y2 + y1 * x2))
    (hIU : (1 + d * ((x1 * iz1) * (y1 * iz1) * (x2 * iz2) * (y2 * iz2))) * iu = 1) :
    (1 + d * ((x1 * iz1) * (y1 * iz1) * (x2 * iz2) * (y2 * iz2))) * (xr * izr) =
    (1 + d * ((x1 * iz1) * (y1 * iz1) * (x2 * iz2) * (y2 * iz2))) *
      (((x1 * iz1) * (y2 * iz2) + (y1 * iz1) * (x2 * iz2)) * iu) := by
  have h1 : (xr * izr) * (1 + d * ((x1 * iz1) * (y1 * iz1) * (x2 * iz2) * (y2 * iz2))) =
      (x1 * iz1) * (y2 * iz2) + (y1 * iz1) * (x2 * iz2) := by
    have hM := congrArg (· * (iz1 * iz2 * izr)) hX
    have hL : xr * (z1 * z2 + d * t1 * t2) * (iz1 * iz2 * izr) =
        (xr * izr) * ((z1 * iz1) * (z2 * iz2) + d * (t1 * iz1) * (t2 * iz2)) := by
      clear hTP hZP hTQ hZQ hZR hX hIU hM; grind
    have hR : zr * (x1 * y2 + y1 * x2) * (iz1 * iz2 * izr) =
        (zr * izr) * ((x1 * iz1) * (y2 * iz2) + (y1 * iz1) * (x2 * iz2)) := by
      clear hTP hZP hTQ hZQ hZR hX hIU hM hL; grind
    rw [hL, hR, hZP, hZQ, hZR, hTP, hTQ] at hM
    clear hTP hZP hTQ hZQ hZR hX hIU hL hR; grind
  have h2 : (1 + d * ((x1 * iz1) * (y1 * iz1) * (x2 * iz2) * (y2 * iz2))) *
      (((x1 * iz1) * (y2 * iz2) + (y1 * iz1) * (x2 * iz2)) * iu) =
      ((x1 * iz1) * (y2 * iz2) + (y1 * iz1) * (x2 * iz2)) *
        ((1 + d * ((x1 * iz1) * (y1 * iz1) * (x2 * iz2) * (y2 * iz2))) * iu) := by
    clear hTP hZP hTQ hZQ hZR hX hIU h1; grind
  rw [h2, hIU]
  clear hTP hZP hTQ hZQ hZR hX hIU h2; grind

private theorem ring_aff_add_proj_y {R : Type} [Lean.Grind.CommRing R]
    (d x1 y1 z1 t1 iz1 x2 y2 z2 t2 iz2 yr zr izr iv : R)
    (hTP : t1 * iz1 = (x1 * iz1) * (y1 * iz1)) (hZP : z1 * iz1 = 1)
    (hTQ : t2 * iz2 = (x2 * iz2) * (y2 * iz2)) (hZQ : z2 * iz2 = 1) (hZR : zr * izr = 1)
    (hY : yr * z1 * z2 = zr * (y1 * y2 + x1 * x2) + d * t1 * t2 * yr)
    (hIV : (1 - d * ((x1 * iz1) * (y1 * iz1) * (x2 * iz2) * (y2 * iz2))) * iv = 1) :
    (1 - d * ((x1 * iz1) * (y1 * iz1) * (x2 * iz2) * (y2 * iz2))) * (yr * izr) =
    (1 - d * ((x1 * iz1) * (y1 * iz1) * (x2 * iz2) * (y2 * iz2))) *
      (((y1 * iz1) * (y2 * iz2) + (x1 * iz1) * (x2 * iz2)) * iv) := by
  have h1 : (yr * izr) * (1 - d * ((x1 * iz1) * (y1 * iz1) * (x2 * iz2) * (y2 * iz2))) =
      (y1 * iz1) * (y2 * iz2) + (x1 * iz1) * (x2 * iz2) := by
    have hM := congrArg (· * (iz1 * iz2 * izr)) hY
    have hL : yr * z1 * z2 * (iz1 * iz2 * izr) = (yr * izr) * ((z1 * iz1) * (z2 * iz2)) := by
      clear hTP hZP hTQ hZQ hZR hY hIV hM; grind
    have hR : (zr * (y1 * y2 + x1 * x2) + d * t1 * t2 * yr) * (iz1 * iz2 * izr) =
        (zr * izr) * ((y1 * iz1) * (y2 * iz2) + (x1 * iz1) * (x2 * iz2)) +
        (yr * izr) * (d * (t1 * iz1) * (t2 * iz2)) := by
      clear hTP hZP hTQ hZQ hZR hY hIV hM hL; grind
    rw [hL, hR, hZP, hZQ, hZR, hTP, hTQ] at hM
    clear hTP hZP hTQ hZQ hZR hY hIV hL hR; grind
  have h2 : (1 - d * ((x1 * iz1) * (y1 * iz1) * (x2 * iz2) * (y2 * iz2))) *
      (((y1 * iz1) * (y2 * iz2) + (x1 * iz1) * (x2 * iz2)) * iv) =
      ((y1 * iz1) * (y2 * iz2) + (x1 * iz1) * (x2 * iz2)) *
        ((1 - d * ((x1 * iz1) * (y1 * iz1) * (x2 * iz2) * (y2 * iz2))) * iv) := by
    clear hTP hZP hTQ hZQ hZR hY hIV h1; grind
  rw [h2, hIV]
  clear hTP hZP hTQ hZQ hZR hY hIV h2; grind

theorem aff_edPointAdd {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) :
    aff (edPointAdd P Q) = affAdd (aff P) (aff Q) := by
  obtain ⟨hAP, hTP, hZP⟩ := aff_onCurve hP
  obtain ⟨hAQ, hTQ, hZQ⟩ := aff_onCurve hQ
  obtain ⟨_, _, hZR⟩ := aff_onCurve (edPointAdd_valid hP hQ)
  obtain ⟨hU, hV⟩ := aff_denom_ne_zero hAP hAQ
  obtain ⟨hAffX, hAffY⟩ := edPointAdd_affine_eq P Q
  have hX := toFp_eq_iff.mpr hAffX; simp only [toFp_mul, toFp_add] at hX
  have hY := toFp_eq_iff.mpr hAffY; simp only [toFp_mul, toFp_add] at hY
  have hInvU := fp_inv_mul hU; have hInvV := fp_inv_mul hV
  unfold aff at hTP hTQ hU hV hInvU hInvV ⊢; unfold affAdd
  dsimp only at hTP hTQ hU hV hInvU hInvV ⊢
  exact Prod.ext
    (fp_mul_cancel_left hU (ring_aff_add_proj_x (toFp edD) (toFp P.X) (toFp P.Y) (toFp P.Z)
      (toFp P.T) (toFp (feInv P.Z)) (toFp Q.X) (toFp Q.Y) (toFp Q.Z) (toFp Q.T)
      (toFp (feInv Q.Z)) (toFp (edPointAdd P Q).X) (toFp (edPointAdd P Q).Z)
      (toFp (feInv (edPointAdd P Q).Z)) _ hTP hZP hTQ hZQ hZR hX hInvU))
    (fp_mul_cancel_left hV (ring_aff_add_proj_y (toFp edD) (toFp P.X) (toFp P.Y) (toFp P.Z)
      (toFp P.T) (toFp (feInv P.Z)) (toFp Q.X) (toFp Q.Y) (toFp Q.Z) (toFp Q.T)
      (toFp (feInv Q.Z)) (toFp (edPointAdd P Q).Y) (toFp (edPointAdd P Q).Z)
      (toFp (feInv (edPointAdd P Q).Z)) _ hTP hZP hTQ hZQ hZR hY hInvV))

theorem aff_edPointDouble {P : ExtPoint} (hP : P.Valid) :
    aff (edPointDouble P) = affAdd (aff P) (aff P) := by
  rw [← aff_edPointAdd hP hP]
  exact (extPointEquiv_iff_aff (edPointDouble_valid hP) (edPointAdd_valid hP hP)).mp
    (edPointDouble_eq_add_self hP.1)

private theorem aff_edPointSub {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) :
    aff (edPointSub P Q) = affAdd (aff P) (affNeg (aff Q)) := by
  rw [edPointSub, aff_edPointAdd hP (edPointNeg_valid hQ), aff_edPointNeg hQ]
private theorem affAdd_comm (p q : Fp × Fp) : affAdd p q = affAdd q p := by
  unfold affAdd
  have ht : toFp edD * (p.1 * p.2 * q.1 * q.2) = toFp edD * (q.1 * q.2 * p.1 * p.2) := by grind
  rw [ht]; exact Prod.ext (by grind) (by grind)
private theorem ring_zero_left_id {R} [Lean.Grind.CommRing R] (d x y i1 : R) (hi : 1 * i1 = 1) :
    d * (0 * 1 * x * y) = 0 ∧ (1 : R) + 0 = 1 ∧ (1 : R) - 0 = 1 ∧ i1 = 1 ∧
    (0 * y + 1 * x) * 1 = x ∧ (1 * y + 0 * x) * 1 = y :=
  ⟨by clear hi; grind, by clear hi; grind, by clear hi; grind, by grind,
   by clear hi; grind, by clear hi; grind⟩
private theorem affAdd_zero_left (p : Fp × Fp) : affAdd affZero p = p := by
  unfold affAdd affZero; dsimp only
  obtain ⟨ht, h10, h1m0, h1, hx, hy⟩ :=
    ring_zero_left_id (toFp edD) p.1 p.2 (fpInv (1 : Fp)) (fp_inv_mul (by decide : (1 : Fp) ≠ 0))
  rw [ht, h10, h1m0, h1, hx, hy]
private theorem affAdd_zero_right (p : Fp × Fp) : affAdd p affZero = p := by
  rw [affAdd_comm, affAdd_zero_left]

private theorem onAff_neg {p : Fp × Fp} (hp : OnAff p) : OnAff (affNeg p) := by
  unfold OnAff at hp ⊢; unfold affNeg; dsimp only
  have hR : ∀ {R : Type} [Lean.Grind.CommRing R] (d x y : R),
      y * y = x * x + 1 + d * ((x * y) * (x * y)) →
      y * y = (-x) * (-x) + 1 + d * (((-x) * y) * ((-x) * y)) := fun _ _ _ _ => by grind
  exact hR (toFp edD) p.1 p.2 hp

private theorem affAdd_neg_right {p : Fp × Fp} (hp : OnAff p) : affAdd p (affNeg p) = affZero := by
  obtain ⟨hU, hV⟩ := aff_denom_ne_zero hp (onAff_neg hp)
  have hInvU := fp_inv_mul hU; have hInvV := fp_inv_mul hV
  unfold OnAff at hp; unfold affNeg at hU hV hInvU hInvV ⊢; unfold affAdd affZero
  dsimp only at hU hV hInvU hInvV ⊢
  have hR : ∀ {R : Type} [Lean.Grind.CommRing R] (d x y iu iv : R),
      y * y = x * x + 1 + d * ((x * y) * (x * y)) →
      (1 + d * (x * y * (-x) * y)) * iu = 1 → (1 - d * (x * y * (-x) * y)) * iv = 1 →
      (1 + d * (x * y * (-x) * y)) * ((x * y + y * (-x)) * iu) =
        (1 + d * (x * y * (-x) * y)) * 0 ∧
      (1 - d * (x * y * (-x) * y)) * ((y * y + x * (-x)) * iv) =
        (1 - d * (x * y * (-x) * y)) * 1 := by
    intro R _ d x y iu iv hc hiu hiv
    have h1 : (1 + d * (x * y * (-x) * y)) * ((x * y + y * (-x)) * iu) = 0 := by
      clear hc hiu hiv; grind
    have h2 : (1 - d * (x * y * (-x) * y)) * ((y * y + x * (-x)) * iv) =
        (y * y - x * x) * ((1 - d * (x * y * (-x) * y)) * iv) := by
      clear hc hiu hiv h1; grind
    rw [hiv] at h2
    have h3 : (y * y - x * x) * 1 = (1 - d * (x * y * (-x) * y)) * 1 := by
      clear hiu hiv h1 h2; grind
    exact ⟨by rw [h1]; clear hc hiu hiv h1 h2 h3; grind, h2.trans h3⟩
  obtain ⟨h1, h2⟩ := hR (toFp edD) p.1 p.2 _ _ hp hInvU hInvV
  exact Prod.ext (fp_mul_cancel_left hU h1) (fp_mul_cancel_left hV h2)

private theorem affNeg_neg (p : Fp × Fp) : affNeg (affNeg p) = p := by
  unfold affNeg; exact Prod.ext (by grind) rfl

private theorem affAdd_onAff {p q : Fp × Fp} (hp : OnAff p) (hq : OnAff q) :
    OnAff (affAdd p q) := by
  have hRing : ∀ {R : Type} [Lean.Grind.CommRing R] (d x1 y1 x2 y2 iu iv : R),
      y1 * y1 = x1 * x1 + 1 + d * ((x1 * y1) * (x1 * y1)) →
      y2 * y2 = x2 * x2 + 1 + d * ((x2 * y2) * (x2 * y2)) →
      let A := x1 * y2 + y1 * x2; let B := y1 * y2 + x1 * x2
      let U := 1 + d * (x1 * y1 * x2 * y2); let V := 1 - d * (x1 * y1 * x2 * y2)
      U * iu = 1 → V * iv = 1 →
      ((U * V) * (U * V)) * ((B * iv) * (B * iv)) =
      ((U * V) * (U * V)) * ((A * iu) * (A * iu) + 1 +
        d * (((A * iu) * (B * iv)) * ((A * iu) * (B * iv)))) := by
    intro R _ d x1 y1 x2 y2 iu iv c1 c2 A B U V hiu hiv
    have hPoly : (B * U) * (B * U) =
        (A * V) * (A * V) + (U * V) * (U * V) + d * ((A * B) * (A * B)) := by
      clear hiu hiv; dsimp only [A, B, U, V]; grind
    have hClr : ∀ a b u v iu' iv' : R, u * iu' = 1 → v * iv' = 1 →
        ((u * v) * (u * v)) * ((b * iv') * (b * iv')) = (b * u) * (b * u) ∧
        ((u * v) * (u * v)) * ((a * iu') * (a * iu') + 1 +
          d * (((a * iu') * (b * iv')) * ((a * iu') * (b * iv')))) =
        (a * v) * (a * v) + (u * v) * (u * v) + d * ((a * b) * (a * b)) := by
      intro a b u v iu' iv' hu hv
      clear c1 c2 hiu hiv hPoly
      have hu' : (u * v) * (a * iu') = a * v := by
        have h := (by clear hu hv; grind : (u * v) * (a * iu') = a * v * (u * iu'))
        rw [h, hu]; clear hu hv h; grind
      have hv' : (u * v) * (b * iv') = b * u := by
        have h := (by clear hu hv hu'; grind : (u * v) * (b * iv') = b * u * (v * iv'))
        rw [h, hv]; clear hu hv hu' h; grind
      have huv' : (u * v) * ((a * iu') * (b * iv')) = a * b := by
        have h : (u * v) * ((a * iu') * (b * iv')) = a * b * (u * iu') * (v * iv') := by
          clear hu hv hu' hv'; grind
        rw [h, hu, hv]; clear hu hv hu' hv' h; grind
      constructor
      · have h2 : ((u * v) * (u * v)) * ((b * iv') * (b * iv')) =
            ((u * v) * (b * iv')) * ((u * v) * (b * iv')) := by clear hu hv hu' hv' huv'; grind
        rw [h2, hv']
      · have h3 : ((u * v) * (u * v)) * ((a * iu') * (a * iu') + 1 +
            d * (((a * iu') * (b * iv')) * ((a * iu') * (b * iv')))) =
            ((u * v) * (a * iu')) * ((u * v) * (a * iu')) + (u * v) * (u * v) +
            d * (((u * v) * ((a * iu') * (b * iv'))) * ((u * v) * ((a * iu') * (b * iv')))) := by
          clear hu hv hu' hv' huv'; grind
        rw [h3, hu', huv']
    obtain ⟨hL, hR⟩ := hClr A B U V iu iv hiu hiv
    rw [hL, hR]; exact hPoly
  obtain ⟨hU, hV⟩ := aff_denom_ne_zero hp hq
  have hInvU := fp_inv_mul hU; have hInvV := fp_inv_mul hV
  have hUV2 : (1 + toFp edD * (p.1 * p.2 * q.1 * q.2)) *
      (1 - toFp edD * (p.1 * p.2 * q.1 * q.2)) ≠ 0 :=
    fun h0 => Or.elim (fp_mul_zero_iff.mp h0) hU hV
  have hUV4 : ((1 + toFp edD * (p.1 * p.2 * q.1 * q.2)) *
      (1 - toFp edD * (p.1 * p.2 * q.1 * q.2))) *
      ((1 + toFp edD * (p.1 * p.2 * q.1 * q.2)) *
      (1 - toFp edD * (p.1 * p.2 * q.1 * q.2))) ≠ 0 :=
    fun h0 => Or.elim (fp_mul_zero_iff.mp h0) hUV2 hUV2
  unfold OnAff affAdd; dsimp only
  exact fp_mul_cancel_left hUV4 (hRing (toFp edD) p.1 p.2 q.1 q.2 _ _ hp hq hInvU hInvV)

private theorem edwards_assoc_ring {R : Type} [Lean.Grind.CommRing R] (d x1 y1 x2 y2 x3 y3 : R)
    (c1 : d * (x1 * y1) * (x1 * y1) = y1 * y1 - x1 * x1 - 1)
    (c2 : d * (x2 * y2) * (x2 * y2) = y2 * y2 - x2 * x2 - 1)
    (c3 : d * (x3 * y3) * (x3 * y3) = y3 * y3 - x3 * x3 - 1) :
    let A12 := x1 * y2 + y1 * x2; let B12 := y1 * y2 + x1 * x2
    let t12 := d * x1 * y1 * x2 * y2; let U12 := 1 + t12; let V12 := 1 - t12
    let X12 := A12 * V12 * y3 + B12 * U12 * x3
    let ZX12 := U12 * V12 + d * A12 * B12 * x3 * y3
    let Y12 := B12 * U12 * y3 + A12 * V12 * x3
    let ZY12 := U12 * V12 - d * A12 * B12 * x3 * y3
    let A23 := x2 * y3 + y2 * x3; let B23 := y2 * y3 + x2 * x3
    let t23 := d * x2 * y2 * x3 * y3; let U23 := 1 + t23; let V23 := 1 - t23
    let X23 := A23 * V23 * y1 + B23 * U23 * x1
    let ZX23 := U23 * V23 + d * A23 * B23 * x1 * y1
    let Y23 := B23 * U23 * y1 + A23 * V23 * x1
    let ZY23 := U23 * V23 - d * A23 * B23 * x1 * y1
    X12 * ZX23 = X23 * ZX12 ∧ Y12 * ZY23 = Y23 * ZY12 := by
  dsimp only; constructor <;> grind

private theorem ring_clr_prod {R : Type} [Lean.Grind.CommRing R]
    (u v iu iv a b d x y : R) (hu : u * iu = 1) (hv : v * iv = 1) :
    (u * v) * (1 + d * ((a * iu) * (b * iv) * x * y)) = u * v + d * a * b * x * y ∧
    (u * v) * (1 - d * ((a * iu) * (b * iv) * x * y)) = u * v - d * a * b * x * y ∧
    (u * v) * (1 + d * (x * y * (a * iu) * (b * iv))) = u * v + d * a * b * x * y ∧
    (u * v) * (1 - d * (x * y * (a * iu) * (b * iv))) = u * v - d * a * b * x * y := by
  have e1 : (u * v) * (1 + d * ((a * iu) * (b * iv) * x * y)) =
      u * v + d * a * b * x * y * (u * iu) * (v * iv) := by clear hu hv; grind
  have e2 : (u * v) * (1 - d * ((a * iu) * (b * iv) * x * y)) =
      u * v - d * a * b * x * y * (u * iu) * (v * iv) := by clear hu hv e1; grind
  have e3 : (u * v) * (1 + d * (x * y * (a * iu) * (b * iv))) =
      u * v + d * a * b * x * y * (u * iu) * (v * iv) := by clear hu hv e1 e2; grind
  have e4 : (u * v) * (1 - d * (x * y * (a * iu) * (b * iv))) =
      u * v - d * a * b * x * y * (u * iu) * (v * iv) := by clear hu hv e1 e2 e3; grind
  rw [e1, e2, e3, e4, hu, hv]; clear hu hv e1 e2 e3 e4
  exact ⟨by grind, by grind, by grind, by grind⟩

private theorem ring_clr_lin {R : Type} [Lean.Grind.CommRing R]
    (u v iu iv a b x y : R) (hu : u * iu = 1) (hv : v * iv = 1) :
    (u * v) * ((a * iu) * y + (b * iv) * x) = a * v * y + b * u * x ∧
    (u * v) * ((b * iv) * y + (a * iu) * x) = b * u * y + a * v * x ∧
    (u * v) * (x * (b * iv) + y * (a * iu)) = a * v * y + b * u * x ∧
    (u * v) * (y * (b * iv) + x * (a * iu)) = b * u * y + a * v * x := by
  have e1 : (u * v) * ((a * iu) * y + (b * iv) * x) =
      a * v * y * (u * iu) + b * u * x * (v * iv) := by clear hu hv; grind
  have e2 : (u * v) * ((b * iv) * y + (a * iu) * x) =
      b * u * y * (v * iv) + a * v * x * (u * iu) := by clear hu hv e1; grind
  have e3 : (u * v) * (x * (b * iv) + y * (a * iu)) =
      a * v * y * (u * iu) + b * u * x * (v * iv) := by clear hu hv e1 e2; grind
  have e4 : (u * v) * (y * (b * iv) + x * (a * iu)) =
      b * u * y * (v * iv) + a * v * x * (u * iu) := by clear hu hv e1 e2 e3; grind
  rw [e1, e2, e3, e4, hu, hv]; clear hu hv e1 e2 e3 e4
  exact ⟨by grind, by grind, by grind, by grind⟩

private theorem ring_assoc_clear_step {R : Type} [Lean.Grind.CommRing R]
    (d A12 B12 u12 v12 iu12 iv12 A23 B23 u23 v23 iu23 iv23 x1 y1 x3 y3 iuL ivL iuR ivR : R)
    (hu12 : u12 * iu12 = 1) (hv12 : v12 * iv12 = 1)
    (hu23 : u23 * iu23 = 1) (hv23 : v23 * iv23 = 1)
    (huL : (1 + d * ((A12 * iu12) * (B12 * iv12) * x3 * y3)) * iuL = 1)
    (hvL : (1 - d * ((A12 * iu12) * (B12 * iv12) * x3 * y3)) * ivL = 1)
    (huR : (1 + d * (x1 * y1 * (A23 * iu23) * (B23 * iv23))) * iuR = 1)
    (hvR : (1 - d * (x1 * y1 * (A23 * iu23) * (B23 * iv23))) * ivR = 1)
    (hPolyX : (A12 * v12 * y3 + B12 * u12 * x3) * (u23 * v23 + d * A23 * B23 * x1 * y1) =
              (A23 * v23 * y1 + B23 * u23 * x1) * (u12 * v12 + d * A12 * B12 * x3 * y3))
    (hPolyY : (B12 * u12 * y3 + A12 * v12 * x3) * (u23 * v23 - d * A23 * B23 * x1 * y1) =
              (B23 * u23 * y1 + A23 * v23 * x1) * (u12 * v12 - d * A12 * B12 * x3 * y3)) :
    let x12 := A12 * iu12; let y12 := B12 * iv12
    let x23 := A23 * iu23; let y23 := B23 * iv23
    let uL := 1 + d * (x12 * y12 * x3 * y3); let vL := 1 - d * (x12 * y12 * x3 * y3)
    let uR := 1 + d * (x1 * y1 * x23 * y23); let vR := 1 - d * (x1 * y1 * x23 * y23)
    ((u12 * v12 * uL) * (u23 * v23 * uR)) * ((x12 * y3 + y12 * x3) * iuL) =
      ((u12 * v12 * uL) * (u23 * v23 * uR)) * ((x1 * y23 + y1 * x23) * iuR) ∧
    ((u12 * v12 * vL) * (u23 * v23 * vR)) * ((y12 * y3 + x12 * x3) * ivL) =
      ((u12 * v12 * vL) * (u23 * v23 * vR)) * ((y1 * y23 + x1 * x23) * ivR) := by
  obtain ⟨hA1, hA2, _, _⟩ := ring_clr_prod u12 v12 iu12 iv12 A12 B12 d x3 y3 hu12 hv12
  obtain ⟨_, _, hB1, hB2⟩ := ring_clr_prod u23 v23 iu23 iv23 A23 B23 d x1 y1 hu23 hv23
  obtain ⟨hC1, hC2, _, _⟩ := ring_clr_lin u12 v12 iu12 iv12 A12 B12 x3 y3 hu12 hv12
  obtain ⟨_, _, hD1, hD2⟩ := ring_clr_lin u23 v23 iu23 iv23 A23 B23 x1 y1 hu23 hv23
  have hStep : ∀ (P1 P2 Q1 Q2 uL' iuL' uR' iuR' N1 N2 D1 D2 : R),
      uL' * iuL' = 1 → uR' * iuR' = 1 → P1 * uL' = D1 → P2 * uR' = D2 →
      P1 * Q1 = N1 → P2 * Q2 = N2 → N1 * D2 = N2 * D1 →
      ((P1 * uL') * (P2 * uR')) * (Q1 * iuL') = ((P1 * uL') * (P2 * uR')) * (Q2 * iuR') := by
    intro P1 P2 Q1 Q2 uL' iuL' uR' iuR' N1 N2 D1 D2 hL hR h1 h2 h3 h4 h5
    clear hu12 hv12 hu23 hv23 huL hvL huR hvR hPolyX hPolyY hA1 hA2 hB1 hB2 hC1 hC2 hD1 hD2
    have hLHS : ((P1 * uL') * (P2 * uR')) * (Q1 * iuL') =
        (P1 * Q1) * (P2 * uR') * (uL' * iuL') := by clear hL hR h1 h2 h3 h4 h5; grind
    have hRHS : ((P1 * uL') * (P2 * uR')) * (Q2 * iuR') =
        (P2 * Q2) * (P1 * uL') * (uR' * iuR') := by clear hL hR h1 h2 h3 h4 h5 hLHS; grind
    rw [hLHS, hRHS, hL, hR, h1, h2, h3, h4, h5]
  exact ⟨hStep (u12 * v12) (u23 * v23) _ _ _ iuL _ iuR _ _ _ _ huL huR hA1 hB1 hC1 hD1 hPolyX,
         hStep (u12 * v12) (u23 * v23) _ _ _ ivL _ ivR _ _ _ _ hvL hvR hA2 hB2 hC2 hD2 hPolyY⟩

private theorem ring_curve_rew {R : Type} [Lean.Grind.CommRing R] (d x y : R)
    (h : y * y = x * x + 1 + d * ((x * y) * (x * y))) :
    d * (x * y) * (x * y) = y * y - x * x - 1 := by grind

private theorem ring_mul_assoc5 {R : Type} [Lean.Grind.CommRing R] (d a b c e : R) :
    d * (a * b * c * e) = d * a * b * c * e := by grind

private theorem affAdd_assoc {p q r : Fp × Fp} (hp : OnAff p) (hq : OnAff q) (hr : OnAff r) :
    affAdd (affAdd p q) r = affAdd p (affAdd q r) := by
  have hpq := affAdd_onAff hp hq; have hqr := affAdd_onAff hq hr
  obtain ⟨hU12, hV12⟩ := aff_denom_ne_zero hp hq
  obtain ⟨hU23, hV23⟩ := aff_denom_ne_zero hq hr
  obtain ⟨hUL, hVL⟩ := aff_denom_ne_zero hpq hr
  obtain ⟨hUR, hVR⟩ := aff_denom_ne_zero hp hqr
  have hInvU12 := fp_inv_mul hU12; have hInvV12 := fp_inv_mul hV12
  have hInvU23 := fp_inv_mul hU23; have hInvV23 := fp_inv_mul hV23
  have hInvUL := fp_inv_mul hUL; have hInvVL := fp_inv_mul hVL
  have hInvUR := fp_inv_mul hUR; have hInvVR := fp_inv_mul hVR
  have hUV12 : (1 + toFp edD * (p.1 * p.2 * q.1 * q.2)) *
      (1 - toFp edD * (p.1 * p.2 * q.1 * q.2)) ≠ 0 :=
    fun h => Or.elim (fp_mul_zero_iff.mp h) hU12 hV12
  have hUV23 : (1 + toFp edD * (q.1 * q.2 * r.1 * r.2)) *
      (1 - toFp edD * (q.1 * q.2 * r.1 * r.2)) ≠ 0 :=
    fun h => Or.elim (fp_mul_zero_iff.mp h) hU23 hV23
  have hD1 : ((1 + toFp edD * (p.1 * p.2 * q.1 * q.2)) * (1 - toFp edD * (p.1 * p.2 * q.1 * q.2)) *
      (1 + toFp edD * ((affAdd p q).1 * (affAdd p q).2 * r.1 * r.2))) *
      ((1 + toFp edD * (q.1 * q.2 * r.1 * r.2)) * (1 - toFp edD * (q.1 * q.2 * r.1 * r.2)) *
      (1 + toFp edD * (p.1 * p.2 * (affAdd q r).1 * (affAdd q r).2))) ≠ 0 :=
    fun h => Or.elim (fp_mul_zero_iff.mp h)
      (fun h => Or.elim (fp_mul_zero_iff.mp h) hUV12 hUL)
      (fun h => Or.elim (fp_mul_zero_iff.mp h) hUV23 hUR)
  have hD2 : ((1 + toFp edD * (p.1 * p.2 * q.1 * q.2)) * (1 - toFp edD * (p.1 * p.2 * q.1 * q.2)) *
      (1 - toFp edD * ((affAdd p q).1 * (affAdd p q).2 * r.1 * r.2))) *
      ((1 + toFp edD * (q.1 * q.2 * r.1 * r.2)) * (1 - toFp edD * (q.1 * q.2 * r.1 * r.2)) *
      (1 - toFp edD * (p.1 * p.2 * (affAdd q r).1 * (affAdd q r).2))) ≠ 0 :=
    fun h => Or.elim (fp_mul_zero_iff.mp h)
      (fun h => Or.elim (fp_mul_zero_iff.mp h) hUV12 hVL)
      (fun h => Or.elim (fp_mul_zero_iff.mp h) hUV23 hVR)
  obtain ⟨hPolyX, hPolyY⟩ := edwards_assoc_ring (toFp edD) p.1 p.2 q.1 q.2 r.1 r.2
    (ring_curve_rew _ _ _ hp) (ring_curve_rew _ _ _ hq) (ring_curve_rew _ _ _ hr)
  rw [← ring_mul_assoc5 (toFp edD) p.1 p.2 q.1 q.2,
      ← ring_mul_assoc5 (toFp edD) q.1 q.2 r.1 r.2] at hPolyX hPolyY
  unfold affAdd at hInvUL hInvVL hInvUR hInvVR hD1 hD2 ⊢
  dsimp only at hInvUL hInvVL hInvUR hInvVR hD1 hD2 ⊢
  obtain ⟨hEqX, hEqY⟩ := ring_assoc_clear_step (toFp edD)
    (p.1 * q.2 + p.2 * q.1) (p.2 * q.2 + p.1 * q.1)
    (1 + toFp edD * (p.1 * p.2 * q.1 * q.2)) (1 - toFp edD * (p.1 * p.2 * q.1 * q.2))
    _ _
    (q.1 * r.2 + q.2 * r.1) (q.2 * r.2 + q.1 * r.1)
    (1 + toFp edD * (q.1 * q.2 * r.1 * r.2)) (1 - toFp edD * (q.1 * q.2 * r.1 * r.2))
    _ _ p.1 p.2 r.1 r.2 _ _ _ _
    hInvU12 hInvV12 hInvU23 hInvV23 hInvUL hInvVL hInvUR hInvVR hPolyX hPolyY
  exact Prod.ext (fp_mul_cancel_left hD1 hEqX) (fp_mul_cancel_left hD2 hEqY)

private theorem affAdd_neg_add {p q : Fp × Fp} (hp : OnAff p) (hq : OnAff q) :
    affNeg (affAdd p q) = affAdd (affNeg p) (affNeg q) := by
  have hnp := onAff_neg hp; have hnq := onAff_neg hq
  have hSum : affAdd (affAdd p q) (affAdd (affNeg p) (affNeg q)) = affZero := by
    rw [affAdd_assoc hp hq (affAdd_onAff hnp hnq), affAdd_comm (affNeg p),
        ← affAdd_assoc hq hnq hnp, affAdd_neg_right hq, affAdd_zero_left, affAdd_neg_right hp]
  have h1 := congrArg (affAdd (affNeg (affAdd p q))) hSum
  rw [← affAdd_assoc (onAff_neg (affAdd_onAff hp hq)) (affAdd_onAff hp hq) (affAdd_onAff hnp hnq),
      affAdd_comm (affNeg (affAdd p q)), affAdd_neg_right (affAdd_onAff hp hq),
      affAdd_zero_left, affAdd_zero_right] at h1
  exact h1.symm

/-! ### `ExtPoint` Group Theorems (Instant Corollaries of Affine Group Laws) -/

theorem extPointEquiv_refl (P : ExtPoint) : P.Equiv P := ⟨rfl, rfl⟩
theorem extPointEquiv_symm {P Q : ExtPoint} (h : P.Equiv Q) : Q.Equiv P := ⟨h.1.symm, h.2.symm⟩

theorem extPointEquiv_trans {P Q R : ExtPoint} (hQ : Q.Valid)
    (h1 : P.Equiv Q) (h2 : Q.Equiv R) : P.Equiv R := by
  rw [extPointEquiv_iff_fp] at h1 h2 ⊢
  exact ⟨fp_mul_cancel_left (toFp_Z_ne_zero hQ) (by grind),
         fp_mul_cancel_left (toFp_Z_ne_zero hQ) (by grind)⟩

theorem edPointAdd_congr {P1 P2 Q1 Q2 : ExtPoint}
    (hP1 : P1.Valid) (hP2 : P2.Valid) (hQ1 : Q1.Valid) (hQ2 : Q2.Valid)
    (hP : P1.Equiv P2) (hQ : Q1.Equiv Q2) :
    (edPointAdd P1 Q1).Equiv (edPointAdd P2 Q2) := by
  rw [extPointEquiv_iff_aff (edPointAdd_valid hP1 hQ1) (edPointAdd_valid hP2 hQ2),
      aff_edPointAdd hP1 hQ1, aff_edPointAdd hP2 hQ2,
      (extPointEquiv_iff_aff hP1 hP2).mp hP, (extPointEquiv_iff_aff hQ1 hQ2).mp hQ]

private theorem edPointDouble_congr {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) (h : P.Equiv Q) :
    (edPointDouble P).Equiv (edPointDouble Q) := by
  rw [extPointEquiv_iff_aff (edPointDouble_valid hP) (edPointDouble_valid hQ),
      aff_edPointDouble hP, aff_edPointDouble hQ, (extPointEquiv_iff_aff hP hQ).mp h]

theorem edPointNeg_congr {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) (h : P.Equiv Q) :
    (edPointNeg P).Equiv (edPointNeg Q) := by
  rw [extPointEquiv_iff_aff (edPointNeg_valid hP) (edPointNeg_valid hQ),
      aff_edPointNeg hP, aff_edPointNeg hQ, (extPointEquiv_iff_aff hP hQ).mp h]

private theorem edPointSub_congr {P1 P2 Q1 Q2 : ExtPoint}
    (hP1 : P1.Valid) (hP2 : P2.Valid) (hQ1 : Q1.Valid) (hQ2 : Q2.Valid)
    (hP : P1.Equiv P2) (hQ : Q1.Equiv Q2) :
    (edPointSub P1 Q1).Equiv (edPointSub P2 Q2) :=
  edPointAdd_congr hP1 hP2 (edPointNeg_valid hQ1) (edPointNeg_valid hQ2) hP
    (edPointNeg_congr hQ1 hQ2 hQ)

theorem edPointMul8_congr {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) (h : P.Equiv Q) :
    (edPointMul8 P).Equiv (edPointMul8 Q) :=
  edPointDouble_congr (edPointDouble_valid (edPointDouble_valid hP))
    (edPointDouble_valid (edPointDouble_valid hQ))
    (edPointDouble_congr (edPointDouble_valid hP) (edPointDouble_valid hQ)
      (edPointDouble_congr hP hQ h))

private theorem edPointNeg_neg {P : ExtPoint} (hP : P.Valid) :
    (edPointNeg (edPointNeg P)).Equiv P := by
  rw [extPointEquiv_iff_aff (edPointNeg_valid (edPointNeg_valid hP)) hP,
      aff_edPointNeg (edPointNeg_valid hP), aff_edPointNeg hP, affNeg_neg]

private theorem edPointAdd_neg_right {P : ExtPoint} (hP : P.Valid) :
    (edPointAdd P (edPointNeg P)).Equiv edPointNeutral := by
  rw [extPointEquiv_iff_aff (edPointAdd_valid hP (edPointNeg_valid hP)) edPointNeutral_valid,
      aff_edPointAdd hP (edPointNeg_valid hP), aff_edPointNeg hP, aff_edPointNeutral]
  exact affAdd_neg_right (aff_onCurve hP).1

private theorem edPointAdd_neg_left {P : ExtPoint} (hP : P.Valid) :
    (edPointAdd (edPointNeg P) P).Equiv edPointNeutral := by
  rw [extPointEquiv_iff_aff (edPointAdd_valid (edPointNeg_valid hP) hP) edPointNeutral_valid,
      aff_edPointAdd (edPointNeg_valid hP) hP, aff_edPointNeg hP, aff_edPointNeutral, affAdd_comm]
  exact affAdd_neg_right (aff_onCurve hP).1

/-- **Associativity of Unified Twisted-Edwards Addition (`edPointAdd_assoc`, `<= std3`):**
For any three valid points `P, Q, R` on Curve25519, `((P + Q) + R).Equiv (P + (Q + R))`. -/
theorem edPointAdd_assoc {P Q R : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) (hR : R.Valid) :
    (edPointAdd (edPointAdd P Q) R).Equiv (edPointAdd P (edPointAdd Q R)) := by
  rw [extPointEquiv_iff_aff (edPointAdd_valid (edPointAdd_valid hP hQ) hR)
        (edPointAdd_valid hP (edPointAdd_valid hQ hR)),
      aff_edPointAdd (edPointAdd_valid hP hQ) hR, aff_edPointAdd hP hQ,
      aff_edPointAdd hP (edPointAdd_valid hQ hR), aff_edPointAdd hQ hR]
  exact affAdd_assoc (aff_onCurve hP).1 (aff_onCurve hQ).1 (aff_onCurve hR).1

private theorem edPointAdd_sub_iff {P Q R : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) (hR : R.Valid) :
    (edPointSub P Q).Equiv R ↔ P.Equiv (edPointAdd R Q) := by
  have hp := (aff_onCurve hP).1; have hq := (aff_onCurve hQ).1; have hr := (aff_onCurve hR).1
  have hnq := onAff_neg hq
  rw [extPointEquiv_iff_aff (edPointSub_valid hP hQ) hR,
      extPointEquiv_iff_aff hP (edPointAdd_valid hR hQ),
      aff_edPointSub hP hQ, aff_edPointAdd hR hQ]
  constructor
  · intro h; rw [← h, affAdd_assoc hp hnq hq, affAdd_comm (affNeg _), affAdd_neg_right hq,
      affAdd_zero_right]
  · intro h; rw [h, affAdd_assoc hr hq hnq, affAdd_neg_right hq, affAdd_zero_right]

private theorem edPointDouble_add {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) :
    (edPointDouble (edPointAdd P Q)).Equiv (edPointAdd (edPointDouble P) (edPointDouble Q)) := by
  have hp := (aff_onCurve hP).1; have hq := (aff_onCurve hQ).1
  rw [extPointEquiv_iff_aff (edPointDouble_valid (edPointAdd_valid hP hQ))
        (edPointAdd_valid (edPointDouble_valid hP) (edPointDouble_valid hQ)),
      aff_edPointDouble (edPointAdd_valid hP hQ), aff_edPointAdd hP hQ,
      aff_edPointAdd (edPointDouble_valid hP) (edPointDouble_valid hQ),
      aff_edPointDouble hP, aff_edPointDouble hQ]
  rw [affAdd_assoc hp hq (affAdd_onAff hp hq), ← affAdd_assoc hq hp hq, affAdd_comm (aff Q) (aff P),
      affAdd_assoc hp hq hq, ← affAdd_assoc hp hp (affAdd_onAff hq hq)]

theorem edPointMul8_add {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) :
    (edPointMul8 (edPointAdd P Q)).Equiv (edPointAdd (edPointMul8 P) (edPointMul8 Q)) := by
  have h2P := edPointDouble_valid hP; have h2Q := edPointDouble_valid hQ
  have h4P := edPointDouble_valid h2P; have h4Q := edPointDouble_valid h2Q
  have d1 := (extPointEquiv_iff_aff (edPointDouble_valid (edPointAdd_valid hP hQ))
    (edPointAdd_valid h2P h2Q)).mp (edPointDouble_add hP hQ)
  have d2 := (extPointEquiv_iff_aff (edPointDouble_valid (edPointAdd_valid h2P h2Q))
    (edPointAdd_valid h4P h4Q)).mp (edPointDouble_add h2P h2Q)
  have d3 := (extPointEquiv_iff_aff (edPointDouble_valid (edPointAdd_valid h4P h4Q))
    (edPointAdd_valid (edPointMul8_valid hP) (edPointMul8_valid hQ))).mp (edPointDouble_add h4P h4Q)
  rw [extPointEquiv_iff_aff (edPointMul8_valid (edPointAdd_valid hP hQ))
        (edPointAdd_valid (edPointMul8_valid hP) (edPointMul8_valid hQ))]
  unfold edPointMul8 at d3 ⊢
  rw [aff_edPointDouble (edPointDouble_valid (edPointDouble_valid (edPointAdd_valid hP hQ))),
      aff_edPointDouble (edPointDouble_valid (edPointAdd_valid hP hQ)), d1,
      ← aff_edPointDouble (edPointAdd_valid h2P h2Q), d2,
      ← aff_edPointDouble (edPointAdd_valid h4P h4Q), d3]

private theorem edPointNeg_add {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) :
    (edPointNeg (edPointAdd P Q)).Equiv (edPointAdd (edPointNeg P) (edPointNeg Q)) := by
  rw [extPointEquiv_iff_aff (edPointNeg_valid (edPointAdd_valid hP hQ))
        (edPointAdd_valid (edPointNeg_valid hP) (edPointNeg_valid hQ)),
      aff_edPointNeg (edPointAdd_valid hP hQ), aff_edPointAdd hP hQ,
      aff_edPointAdd (edPointNeg_valid hP) (edPointNeg_valid hQ),
      aff_edPointNeg hP, aff_edPointNeg hQ]
  exact affAdd_neg_add (aff_onCurve hP).1 (aff_onCurve hQ).1

/-! ## 2. Scalar Multiplication, `edOddMul`, & Straus/NAF Step-Invariant Algebra -/

/-- Natural scalar multiplication `[n]P` by repeated addition (`[0]P = Id`, `[n+1]P = [n]P + P`). -/
@[expose] def edNMul : Nat → ExtPoint → ExtPoint
  | 0, _ => edPointNeutral
  | n + 1, P => edPointAdd (edNMul n P) P

/-- Signed integer scalar multiplication `[k]P` (`k : Int`). -/
@[expose] def edZMul : Int → ExtPoint → ExtPoint
  | Int.ofNat n, P => edNMul n P
  | Int.negSucc n, P => edPointNeg (edNMul (n + 1) P)

theorem edNMul_valid {P : ExtPoint} (hP : P.Valid) : ∀ n, (edNMul n P).Valid
  | 0 => edPointNeutral_valid
  | n + 1 => edPointAdd_valid (edNMul_valid hP n) hP

theorem edZMul_valid {P : ExtPoint} (hP : P.Valid) : ∀ k, (edZMul k P).Valid
  | Int.ofNat n => edNMul_valid hP n
  | Int.negSucc n => edPointNeg_valid (edNMul_valid hP (n + 1))

theorem aff_edNMul_add {P : ExtPoint} (hP : P.Valid) (m n : Nat) :
    aff (edNMul (m + n) P) = affAdd (aff (edNMul m P)) (aff (edNMul n P)) := by
  induction n with
  | zero => rw [Nat.add_zero, edNMul, aff_edPointNeutral, affAdd_zero_right]
  | succ n ih =>
    rw [Nat.add_succ, edNMul, edNMul, aff_edPointAdd (edNMul_valid hP (m + n)) hP,
        aff_edPointAdd (edNMul_valid hP n) hP, ih,
        affAdd_assoc (aff_onCurve (edNMul_valid hP m)).1 (aff_onCurve (edNMul_valid hP n)).1
          (aff_onCurve hP).1]

private theorem edNMul_add {P : ExtPoint} (hP : P.Valid) (m n : Nat) :
    (edNMul (m + n) P).Equiv (edPointAdd (edNMul m P) (edNMul n P)) := by
  rw [extPointEquiv_iff_aff (edNMul_valid hP (m + n))
        (edPointAdd_valid (edNMul_valid hP m) (edNMul_valid hP n)),
      aff_edPointAdd (edNMul_valid hP m) (edNMul_valid hP n), aff_edNMul_add hP m n]

private theorem edNMul_two_mul {P : ExtPoint} (hP : P.Valid) (n : Nat) :
    (edNMul (2 * n) P).Equiv (edPointDouble (edNMul n P)) := by
  rw [extPointEquiv_iff_aff (edNMul_valid hP (2 * n)) (edPointDouble_valid (edNMul_valid hP n)),
      show 2 * n = n + n by omega, aff_edNMul_add hP n n, aff_edPointDouble (edNMul_valid hP n)]

private theorem edNMul_mul {P : ExtPoint} (hP : P.Valid) (m n : Nat) :
    (edNMul (m * n) P).Equiv (edNMul m (edNMul n P)) := by
  rw [extPointEquiv_iff_aff (edNMul_valid hP (m * n)) (edNMul_valid (edNMul_valid hP n) m)]
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih =>
    rw [Nat.succ_mul, aff_edNMul_add hP (m * n) n, edNMul,
        aff_edPointAdd (edNMul_valid (edNMul_valid hP n) m) (edNMul_valid hP n), ih]

private theorem edNMul_neg {P : ExtPoint} (hP : P.Valid) (n : Nat) :
    (edNMul n (edPointNeg P)).Equiv (edPointNeg (edNMul n P)) := by
  rw [extPointEquiv_iff_aff (edNMul_valid (edPointNeg_valid hP) n)
        (edPointNeg_valid (edNMul_valid hP n))]
  induction n with
  | zero =>
    rw [edNMul, edNMul, aff_edPointNeg edPointNeutral_valid, aff_edPointNeutral]
    unfold affNeg affZero; exact Prod.ext (by grind) rfl
  | succ n ih =>
    rw [edNMul, edNMul, aff_edPointAdd (edNMul_valid (edPointNeg_valid hP) n) (edPointNeg_valid hP),
        aff_edPointNeg (edPointAdd_valid (edNMul_valid hP n) hP),
        aff_edPointAdd (edNMul_valid hP n) hP,
        affAdd_neg_add (aff_onCurve (edNMul_valid hP n)).1 (aff_onCurve hP).1,
        ih, aff_edPointNeg (edNMul_valid hP n), aff_edPointNeg hP]

theorem edNMul_congr {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) (h : P.Equiv Q) :
    ∀ n, (edNMul n P).Equiv (edNMul n Q)
  | 0 => extPointEquiv_refl edPointNeutral
  | n + 1 => edPointAdd_congr (edNMul_valid hP n) (edNMul_valid hQ n) hP hQ
      (edNMul_congr hP hQ h n) h

private theorem aff_edNMul_add_point {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) (n : Nat) :
    aff (edNMul n (edPointAdd P Q)) = affAdd (aff (edNMul n P)) (aff (edNMul n Q)) := by
  induction n with
  | zero => rw [edNMul, edNMul, edNMul, aff_edPointNeutral, affAdd_zero_left]
  | succ n ih =>
    have hPQ := edPointAdd_valid hP hQ
    have h1 := (aff_onCurve (edNMul_valid hP n)).1; have h2 := (aff_onCurve (edNMul_valid hQ n)).1
    have hp := (aff_onCurve hP).1; have hq := (aff_onCurve hQ).1
    rw [edNMul, edNMul, edNMul, aff_edPointAdd (edNMul_valid hPQ n) hPQ, ih, aff_edPointAdd hP hQ,
        aff_edPointAdd (edNMul_valid hP n) hP, aff_edPointAdd (edNMul_valid hQ n) hQ,
        affAdd_assoc h1 h2 (affAdd_onAff hp hq), ← affAdd_assoc h2 hp hq,
        affAdd_comm (aff (edNMul n Q)),
        affAdd_assoc hp h2 hq, ← affAdd_assoc h1 hp (affAdd_onAff h2 hq)]

private theorem aff_edNMul_one {P : ExtPoint} (hP : P.Valid) : aff (edNMul 1 P) = aff P := by
  rw [edNMul, edNMul, aff_edPointAdd edPointNeutral_valid hP, aff_edPointNeutral, affAdd_zero_left]

theorem aff_edNMul_two {P : ExtPoint} (hP : P.Valid) :
    aff (edNMul 2 P) = affAdd (aff P) (aff P) := by
  rw [edNMul, aff_edPointAdd (edNMul_valid hP 1) hP, aff_edNMul_one hP]

private theorem edScalarmultAux_equiv {P : ExtPoint} (hP : P.Valid) :
    ∀ rem k Q, Q.Valid →
      (edScalarmultAux rem k P Q).Equiv
        (edPointAdd (edNMul (2 ^ rem) Q) (edNMul (k % 2 ^ rem) P))
  | 0, k, Q, hQ => by
    rw [extPointEquiv_iff_aff (edScalarmultAux_valid hP 0 k Q hQ)
          (edPointAdd_valid (edNMul_valid hQ (2 ^ 0)) (edNMul_valid hP (k % 2 ^ 0)))]
    simp only [edScalarmultAux, Nat.pow_zero, Nat.mod_one]
    rw [aff_edPointAdd (edNMul_valid hQ 1) (edNMul_valid hP 0), aff_edNMul_one hQ, edNMul,
        aff_edPointNeutral, affAdd_zero_right]
  | r + 1, k, Q, hQ => by
    have h2Q := edPointDouble_valid hQ
    have hMod : k % 2 ^ (r + 1) = (k / 2 ^ r % 2) * 2 ^ r + k % 2 ^ r := by
      have h1 := Nat.mod_add_div (k % 2 ^ (r + 1)) (2 ^ r)
      have h2 : k % 2 ^ (r + 1) % 2 ^ r = k % 2 ^ r :=
        Nat.mod_mod_of_dvd k ⟨2, by rw [Nat.pow_succ]⟩
      have h3 : (k % 2 ^ (r + 1)) / 2 ^ r = (k / 2 ^ r) % 2 := by
        rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_left_div_self]
      rw [h2, h3, Nat.mul_comm (2 ^ r)] at h1; omega
    have hDbl : aff (edNMul (2 ^ r) (edPointDouble Q)) = aff (edNMul (2 ^ (r + 1)) Q) := by
      have h2Eq : (edPointDouble Q).Equiv (edNMul 2 Q) := by
        rw [extPointEquiv_iff_aff h2Q (edNMul_valid hQ 2), aff_edPointDouble hQ, aff_edNMul_two hQ]
      have hc := (extPointEquiv_iff_aff (edNMul_valid h2Q (2 ^ r))
        (edNMul_valid (edNMul_valid hQ 2) (2 ^ r))).mp
        (edNMul_congr h2Q (edNMul_valid hQ 2) h2Eq (2 ^ r))
      have hm := (extPointEquiv_iff_aff (edNMul_valid hQ (2 ^ r * 2))
        (edNMul_valid (edNMul_valid hQ 2) (2 ^ r))).mp (edNMul_mul hQ (2 ^ r) 2)
      rw [hc, ← hm, ← Nat.pow_succ]
    rw [extPointEquiv_iff_aff (edScalarmultAux_valid hP (r + 1) k Q hQ)
          (edPointAdd_valid (edNMul_valid hQ (2 ^ (r + 1))) (edNMul_valid hP (k % 2 ^ (r + 1)))),
        aff_edPointAdd (edNMul_valid hQ (2 ^ (r + 1))) (edNMul_valid hP (k % 2 ^ (r + 1)))]
    unfold edScalarmultAux; dsimp only
    rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ r) with hb | hb
    · simp only [hb, Nat.zero_ne_one, ↓reduceIte]
      have hIH := (extPointEquiv_iff_aff (edScalarmultAux_valid hP r k (edPointDouble Q) h2Q)
        (edPointAdd_valid (edNMul_valid h2Q (2 ^ r)) (edNMul_valid hP (k % 2 ^ r)))).mp
        (edScalarmultAux_equiv hP r k (edPointDouble Q) h2Q)
      rw [hIH, aff_edPointAdd (edNMul_valid h2Q (2 ^ r)) (edNMul_valid hP (k % 2 ^ r)),
          hDbl, hMod, hb, Nat.zero_mul, Nat.zero_add]
    · simp only [hb, ↓reduceIte]
      have hQP := edPointAdd_valid h2Q hP
      have hIH := (extPointEquiv_iff_aff
        (edScalarmultAux_valid hP r k (edPointAdd (edPointDouble Q) P) hQP)
        (edPointAdd_valid (edNMul_valid hQP (2 ^ r)) (edNMul_valid hP (k % 2 ^ r)))).mp
        (edScalarmultAux_equiv hP r k (edPointAdd (edPointDouble Q) P) hQP)
      rw [hIH, aff_edPointAdd (edNMul_valid hQP (2 ^ r)) (edNMul_valid hP (k % 2 ^ r)),
          aff_edNMul_add_point h2Q hP (2 ^ r), hDbl, hMod, hb, Nat.one_mul,
          aff_edNMul_add hP (2 ^ r) (k % 2 ^ r),
          affAdd_assoc (aff_onCurve (edNMul_valid hQ (2 ^ (r + 1)))).1
            (aff_onCurve (edNMul_valid hP (2 ^ r))).1 (aff_onCurve (edNMul_valid hP (k % 2 ^ r))).1]

/-- Exact equivalence between 256-bit MSb-first `edScalarmult k P` and algebraic `edNMul k P`
for all `k < 2^256` and valid `P`. -/
theorem edScalarmult_equiv_edNMul {P : ExtPoint} (hP : P.Valid) {k : Nat} (hk : k < 2 ^ 256) :
    (edScalarmult k P).Equiv (edNMul k P) := by
  have hNeu : ∀ n, aff (edNMul n edPointNeutral) = affZero := by
    intro n; induction n with
    | zero => exact aff_edPointNeutral
    | succ n ih =>
      rw [edNMul, aff_edPointAdd (edNMul_valid edPointNeutral_valid n) edPointNeutral_valid,
          ih, aff_edPointNeutral, affAdd_zero_left]
  rw [extPointEquiv_iff_aff (edScalarmult_valid hP k) (edNMul_valid hP k)]
  have h1 := (extPointEquiv_iff_aff (edScalarmult_valid hP k)
    (edPointAdd_valid (edNMul_valid edPointNeutral_valid (2 ^ 256))
      (edNMul_valid hP (k % 2 ^ 256)))).mp
    (edScalarmultAux_equiv hP 256 k edPointNeutral edPointNeutral_valid)
  rw [h1, aff_edPointAdd (edNMul_valid edPointNeutral_valid (2 ^ 256))
        (edNMul_valid hP (k % 2 ^ 256)),
      hNeu, affAdd_zero_left, Nat.mod_eq_of_lt hk]

private theorem edScalarmult_neg {P : ExtPoint} (hP : P.Valid) {k : Nat} (hk : k < 2 ^ 256) :
    (edScalarmult k (edPointNeg P)).Equiv (edPointNeg (edScalarmult k P)) :=
  extPointEquiv_trans (edNMul_valid (edPointNeg_valid hP) k)
    (edScalarmult_equiv_edNMul (edPointNeg_valid hP) hk)
    (extPointEquiv_trans (edPointNeg_valid (edNMul_valid hP k)) (edNMul_neg hP k)
      (edPointNeg_congr (edNMul_valid hP k) (edScalarmult_valid hP k)
        (extPointEquiv_symm (edScalarmult_equiv_edNMul hP hk))))

/-- `edOddMul P j` (`NafLookupTable5` entry `j`) represents `[2*j + 1]P`. -/
theorem edOddMul_equiv_edNMul {P : ExtPoint} (hP : P.Valid) :
    ∀ j, (edOddMul P j).Equiv (edNMul (2 * j + 1) P)
  | 0 => extPointEquiv_symm (edPointAdd_neutral_left P)
  | j + 1 => by
    rw [extPointEquiv_iff_aff (edOddMul_valid hP (j + 1)) (edNMul_valid hP (2 * (j + 1) + 1)),
        edOddMul_succ, aff_edPointAdd (edPointDouble_valid hP) (edOddMul_valid hP j),
        aff_edPointDouble hP,
        (extPointEquiv_iff_aff (edOddMul_valid hP j) (edNMul_valid hP (2 * j + 1))).mp
          (edOddMul_equiv_edNMul hP j),
        show 2 * (j + 1) + 1 = 2 + (2 * j + 1) by omega, aff_edNMul_add hP 2 (2 * j + 1),
        aff_edNMul_two hP]

private theorem edZMul_neg {P : ExtPoint} (hP : P.Valid) (a : Int) :
    (edZMul (-a) P).Equiv (edPointNeg (edZMul a P)) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero =>
      change edPointNeutral.Equiv (edPointNeg edPointNeutral)
      rw [extPointEquiv_iff_aff edPointNeutral_valid (edPointNeg_valid edPointNeutral_valid),
          aff_edPointNeg edPointNeutral_valid, aff_edPointNeutral]
      unfold affNeg affZero; exact Prod.ext (by grind) rfl
    | succ n => exact extPointEquiv_refl _
  | negSucc n => exact extPointEquiv_symm (edPointNeg_neg (edNMul_valid hP (n + 1)))

private theorem aff_edZMul_add {P : ExtPoint} (hP : P.Valid) (a b : Int) :
    aff (edZMul (a + b) P) = affAdd (aff (edZMul a P)) (aff (edZMul b P)) := by
  have hSubNat : ∀ m n : Nat,
      aff (edZMul ((m : Int) - (n : Int)) P) =
        affAdd (aff (edNMul m P)) (affNeg (aff (edNMul n P))) := by
    intro m n
    by_cases hle : n ≤ m
    · rw [show (m : Int) - (n : Int) = ((m - n : Nat) : Int) by omega]
      change aff (edNMul (m - n) P) = _
      have hm := aff_edNMul_add hP (m - n) n; rw [Nat.sub_add_cancel hle] at hm
      rw [hm, affAdd_assoc (aff_onCurve (edNMul_valid hP (m - n))).1
            (aff_onCurve (edNMul_valid hP n)).1 (onAff_neg (aff_onCurve (edNMul_valid hP n)).1),
          affAdd_neg_right (aff_onCurve (edNMul_valid hP n)).1, affAdd_zero_right]
    · rw [show (m : Int) - (n : Int) = Int.negSucc (n - m - 1) by omega]
      change aff (edPointNeg (edNMul (n - m - 1 + 1) P)) = _
      rw [show n - m - 1 + 1 = n - m by omega, aff_edPointNeg (edNMul_valid hP (n - m))]
      have hn := aff_edNMul_add hP (n - m) m; rw [Nat.sub_add_cancel (by omega)] at hn
      rw [hn, affAdd_neg_add (aff_onCurve (edNMul_valid hP (n - m))).1
            (aff_onCurve (edNMul_valid hP m)).1,
          affAdd_comm (affNeg (aff (edNMul (n - m) P))),
          ← affAdd_assoc (aff_onCurve (edNMul_valid hP m)).1
            (onAff_neg (aff_onCurve (edNMul_valid hP m)).1)
            (onAff_neg (aff_onCurve (edNMul_valid hP (n - m))).1),
          affAdd_neg_right (aff_onCurve (edNMul_valid hP m)).1, affAdd_zero_left]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact aff_edNMul_add hP m n
    | negSucc n =>
      rw [show Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) by
            simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega,
          hSubNat m (n + 1)]; dsimp only [edZMul]; rw [aff_edPointNeg (edNMul_valid hP (n + 1))]
  | negSucc m =>
    cases b with
    | ofNat n =>
      rw [show Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) by
            simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega,
          hSubNat n (m + 1), affAdd_comm]; dsimp only [edZMul]
      rw [aff_edPointNeg (edNMul_valid hP (m + 1))]
    | negSucc n =>
      rw [show Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) by omega]
      dsimp only [edZMul]
      rw [show m + n + 1 + 1 = (m + 1) + (n + 1) by omega,
          aff_edPointNeg (edNMul_valid hP ((m + 1) + (n + 1))), aff_edNMul_add hP (m + 1) (n + 1),
          affAdd_neg_add (aff_onCurve (edNMul_valid hP (m + 1))).1
            (aff_onCurve (edNMul_valid hP (n + 1))).1,
          aff_edPointNeg (edNMul_valid hP (m + 1)), aff_edPointNeg (edNMul_valid hP (n + 1))]

private theorem edZMul_add {P : ExtPoint} (hP : P.Valid) (a b : Int) :
    (edZMul (a + b) P).Equiv (edPointAdd (edZMul a P) (edZMul b P)) := by
  rw [extPointEquiv_iff_aff (edZMul_valid hP (a + b))
        (edPointAdd_valid (edZMul_valid hP a) (edZMul_valid hP b)),
      aff_edPointAdd (edZMul_valid hP a) (edZMul_valid hP b), aff_edZMul_add hP a b]

private theorem edZMul_two_mul {P : ExtPoint} (hP : P.Valid) (a : Int) :
    (edZMul (2 * a) P).Equiv (edPointDouble (edZMul a P)) := by
  rw [extPointEquiv_iff_aff (edZMul_valid hP (2 * a)) (edPointDouble_valid (edZMul_valid hP a)),
      show 2 * a = a + a by omega, aff_edZMul_add hP a a, aff_edPointDouble (edZMul_valid hP a)]

/-- **Straus Double-Scalar-Multiplication Loop-Step Invariant (`<= std3`):**
For any `A.Valid`, `B.Valid`, accumulator `Q ≡ [u]A + [v]B`, and signed NAF digits `dA, dB : Int`,
doubling `Q` and adding `[dA]A` and `[dB]B` yields `[2*u + dA]A + [2*v + dB]B`. -/
theorem edZMul_straus_step {A B Q : ExtPoint} (hA : A.Valid) (hB : B.Valid) (hQ : Q.Valid)
    (u v dA dB : Int) (hInv : Q.Equiv (edPointAdd (edZMul u A) (edZMul v B))) :
    (edPointAdd (edPointAdd (edPointDouble Q) (edZMul dA A)) (edZMul dB B)).Equiv
      (edPointAdd (edZMul (2 * u + dA) A) (edZMul (2 * v + dB) B)) := by
  have hu := edZMul_valid hA u; have hv := edZMul_valid hB v
  have hdA := edZMul_valid hA dA; have hdB := edZMul_valid hB dB
  have h2u := edZMul_valid hA (2 * u); have h2v := edZMul_valid hB (2 * v)
  have hQEq := (extPointEquiv_iff_aff hQ (edPointAdd_valid hu hv)).mp hInv
  rw [aff_edPointAdd hu hv] at hQEq
  rw [extPointEquiv_iff_aff
        (edPointAdd_valid (edPointAdd_valid (edPointDouble_valid hQ) hdA) hdB)
        (edPointAdd_valid (edZMul_valid hA (2 * u + dA)) (edZMul_valid hB (2 * v + dB))),
      aff_edPointAdd (edPointAdd_valid (edPointDouble_valid hQ) hdA) hdB,
      aff_edPointAdd (edPointDouble_valid hQ) hdA, aff_edPointDouble hQ, hQEq,
      aff_edPointAdd (edZMul_valid hA (2 * u + dA)) (edZMul_valid hB (2 * v + dB)),
      aff_edZMul_add hA (2 * u) dA, aff_edZMul_add hB (2 * v) dB,
      show 2 * u = u + u by omega, aff_edZMul_add hA u u,
      show 2 * v = v + v by omega, aff_edZMul_add hB v v]
  have au := (aff_onCurve hu).1; have av := (aff_onCurve hv).1
  have adA := (aff_onCurve hdA).1; have adB := (aff_onCurve hdB).1
  have a2u := affAdd_onAff au au; have a2v := affAdd_onAff av av
  rw [affAdd_assoc au av (affAdd_onAff au av), ← affAdd_assoc av au av,
      affAdd_comm (aff (edZMul v B)),
      affAdd_assoc au av av, ← affAdd_assoc au au a2v,
      affAdd_assoc a2u a2v adA, affAdd_comm (affAdd (aff (edZMul v B)) _),
      ← affAdd_assoc a2u adA a2v, affAdd_assoc (affAdd_onAff a2u adA) a2v adB]

/-- Horner descending evaluation of a 256-digit NAF array equals `nafSum naf`. -/
private def nafHorner (naf : Nat → UInt8) : Nat → Int
  | 0 => 0
  | k + 1 => i8Val (naf 0) + 2 * nafHorner (fun i => naf (i + 1)) k

private theorem nafSumPrefix_shift (naf : Nat → UInt8) :
    ∀ n, nafSumPrefix naf (n + 1) = i8Val (naf 0) + 2 * nafSumPrefix (fun i => naf (i + 1)) n
  | 0 => by simp [nafSumPrefix]
  | n + 1 => by
    rw [nafSumPrefix, nafSumPrefix_shift naf n, nafSumPrefix, Int.mul_add, Int.add_assoc]
    congr 1; congr 1; rw [Int.pow_succ]; grind

private theorem nafHorner_eq_nafSumPrefix (naf : Nat → UInt8) :
    ∀ n, nafHorner naf n = nafSumPrefix naf n
  | 0 => rfl
  | n + 1 => by rw [nafHorner, nafSumPrefix_shift, nafHorner_eq_nafSumPrefix]

/-! ## 3. `edPointEncode` Injectivity, Round-Trip, & RFC 8032 Finale Bridge -/

theorem edPointEncode_congr {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid) (h : P.Equiv Q) :
    edPointEncode P = edPointEncode Q := by
  have hAff := (extPointEquiv_iff_aff hP hQ).mp h
  have hEx : feMul P.X (feInv P.Z) = feMul Q.X (feInv Q.Z) := by
    have hv := congrArg (fun p => p.1.val) hAff
    change (P.X % p25519 * (feInv P.Z % p25519)) % p25519 =
           (Q.X % p25519 * (feInv Q.Z % p25519)) % p25519 at hv
    rwa [← Nat.mul_mod, ← Nat.mul_mod] at hv
  have hEy : feMul P.Y (feInv P.Z) = feMul Q.Y (feInv Q.Z) := by
    have hv := congrArg (fun p => p.2.val) hAff
    change (P.Y % p25519 * (feInv P.Z % p25519)) % p25519 =
           (Q.Y % p25519 * (feInv Q.Z % p25519)) % p25519 at hv
    rwa [← Nat.mul_mod, ← Nat.mul_mod] at hv
  dsimp only [edPointEncode]; rw [hEx, hEy]

/-- **Injectivity of RFC 8032 Point Compression (`edPointEncode_inj`, `<= std3`):**
Two `Valid` extended points with equal 32-byte encodings are projectively equivalent (`P.Equiv Q`).
-/
theorem edPointEncode_inj {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid)
    (hEnc : edPointEncode P = edPointEncode Q) : P.Equiv Q := by
  rw [extPointEquiv_iff_aff hP hQ]
  let xP := feMul P.X (feInv P.Z); let yP := feMul P.Y (feInv P.Z)
  let xQ := feMul Q.X (feInv Q.Z); let yQ := feMul Q.Y (feInv Q.Z)
  have hp255 : p25519 < 2 ^ 255 := by decide +kernel
  have hyP : yP < 2 ^ 255 := Nat.lt_trans (feMul_lt _ _) hp255
  have hyQ : yQ < 2 ^ 255 := Nat.lt_trans (feMul_lt _ _) hp255
  have hVal : yP + xP % 2 * 2 ^ 255 = yQ + xQ % 2 * 2 ^ 255 := by
    have hL := congrArg leBytesToNat hEnc; dsimp only [edPointEncode] at hL
    rw [leBytesToNat_natToLEBytes, leBytesToNat_natToLEBytes] at hL
    have hxP2 : xP % 2 < 2 := Nat.mod_lt _ (by decide)
    have hxQ2 : xQ % 2 < 2 := Nat.mod_lt _ (by decide)
    have h256 : 2 ^ (8 * 32) = 2 * 2 ^ 255 := by decide +kernel
    have hLtP : yP + xP % 2 * 2 ^ 255 < 2 ^ (8 * 32) := by rw [h256]; omega
    have hLtQ : yQ + xQ % 2 * 2 ^ 255 < 2 ^ (8 * 32) := by rw [h256]; omega
    change (yP + xP % 2 * 2 ^ 255) % 2 ^ (8 * 32) = (yQ + xQ % 2 * 2 ^ 255) % 2 ^ (8 * 32) at hL
    rwa [Nat.mod_eq_of_lt hLtP, Nat.mod_eq_of_lt hLtQ] at hL
  have hyEq : yP = yQ := by omega
  have hPar : xP % 2 = xQ % 2 :=
    Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos 255) (by omega)
  have hFpXP : toFp xP = (aff P).1 := toFp_feMul _ _
  have hFpYP : toFp yP = (aff P).2 := toFp_feMul _ _
  have hFpXQ : toFp xQ = (aff Q).1 := toFp_feMul _ _
  have hFpYQ : toFp yQ = (aff Q).2 := toFp_feMul _ _
  have cP := (aff_onCurve hP).1; have cQ := (aff_onCurve hQ).1
  unfold OnAff at cP cQ; rw [← hFpXP, ← hFpYP] at cP; rw [← hFpXQ, ← hFpYQ] at cQ
  have hYfp : toFp yP = toFp yQ := congrArg toFp hyEq
  have hDenNe : 1 + toFp edD * (toFp yP * toFp yP) ≠ 0 := fun h0 => by
    by_cases hy0 : toFp yP = 0
    · rw [hy0] at h0; exact absurd h0 (by decide)
    · exact fp_div_neg_sq_ne_edD (u := 1) hy0 (by grind)
  have hSqEq : toFp xP * toFp xP = toFp xQ * toFp xQ :=
    fp_mul_cancel_left hDenNe (by rw [hYfp] at cP; grind)
  have hXfp : toFp xP = toFp xQ := by
    rcases fp_mul_zero_iff.mp
        (by grind : (toFp xP - toFp xQ) * (toFp xP + toFp xQ) = 0) with hS | hN
    · grind
    · have hSum : (xP + xQ) % p25519 = 0 := by
        have hv := congrArg Fin.val hN
        change (xP % p25519 + xQ % p25519) % p25519 = 0 at hv; rwa [← Nat.add_mod] at hv
      have hLtP : xP < p25519 := feMul_lt P.X (feInv P.Z)
      have hLtQ : xQ < p25519 := feMul_lt Q.X (feInv Q.Z)
      by_cases h0 : xP + xQ = 0
      · rw [show xP = 0 by omega, show xQ = 0 by omega]
      · rcases Nat.dvd_of_mod_eq_zero hSum with ⟨k, hk⟩
        have hEqP : xP + xQ = p25519 := by
          have hSumLt : xP + xQ < 2 * p25519 := by omega
          cases k with
          | zero => simp at hk; omega
          | succ k =>
            cases k with
            | zero => simpa using hk
            | succ k =>
              have hk' : xP + xQ = p25519 * (k + 2) := hk
              have hGe : 2 * p25519 ≤ p25519 * (k + 2) := by
                rw [Nat.mul_comm 2 p25519]; exact Nat.mul_le_mul_left p25519 (by omega)
              omega
        have hpOdd : p25519 % 2 = 1 := by decide +kernel
        omega
  exact Prod.ext (by rw [← hFpXP, ← hFpXQ, hXfp]) (by rw [← hFpYP, ← hFpYQ, hYfp])

private theorem ring_sq_factor {R} [Lean.Grind.CommRing R] (z : R) (h : z * z = 1) :
    (z - 1) * (z + 1) = 0 := by grind
private theorem ring_unit_mul {R} [Lean.Grind.CommRing R] (a z : R) :
    (z - 1 = 0 → a * z = a) ∧ (z + 1 = 0 → a * z = -a) :=
  ⟨fun h => by grind, fun h => by grind⟩
private theorem ring_zero_facts {R} [Lean.Grind.CommRing R] (v a : R) :
    v * (0 * 0) = 0 ∧ (-a = 0 → a = 0) ∧ (a + 1 = 0 → a = -(1 * 1)) :=
  ⟨by grind, fun h => by grind, fun h => by grind⟩
private theorem ring_mul4_assoc {R} [Lean.Grind.CommRing R] (a b : R) :
    a * (b * b * b * b) = a * ((b * b) * (b * b)) := by grind
private theorem nat_mul_sq_swap (a b : Nat) : a * b * (a * b) = (a * a) * (b * b) := by grind

private theorem ring_decode_identities {R : Type} [Lean.Grind.CommRing R] (d x y u v : R)
    (hc : y * y = x * x + 1 + d * ((x * y) * (x * y)))
    (hu : u = y * y - 1) (hv : v = d * (y * y) + 1) :
    v * (x * x) = u ∧
    u * (((v * v) * v) * ((v * v) * (v * v))) = (x * (v * v * v * v)) * (x * (v * v * v * v)) ∧
    v * ((u * ((v * v) * v)) * (u * ((v * v) * v))) =
      u * (u * (((v * v) * v) * ((v * v) * (v * v)))) := by
  have h1 : v * (x * x) = u := by grind
  refine ⟨h1, ?_, ?_⟩
  · have h2 : u * (((v * v) * v) * ((v * v) * (v * v))) =
        (v * (x * x)) * (((v * v) * v) * ((v * v) * (v * v))) := by rw [h1]
    rw [h2]; clear hc hu hv h1 h2; grind
  · clear hc hu hv h1; grind

private theorem edPointDecodeX_some {y signBit u v cand : Nat}
    (hVC : feMul v (feSqr cand) = u ∨ feMul v (feSqr cand) = feNeg u)
    (hNo1 : feMul v (feSqr cand) = u → cand = 0 → signBit = 1 → False)
    (hNo2 : feMul v (feSqr cand) = feNeg u → feMul cand edSqrtM1 = 0 → signBit = 1 → False) :
    ∃ R, edPointDecodeX y signBit u v cand = some R := by
  unfold edPointDecodeX; dsimp only
  by_cases h1 : feMul v (feSqr cand) = u
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]; dsimp only
    by_cases h0 : cand = 0 ∧ signBit = 1
    · exact False.elim (hNo1 h1 h0.1 h0.2)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]; exact ⟨_, rfl⟩
  · rcases hVC with h1' | h2
    · exact absurd h1' h1
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_left_of_eq_true _ _ (eq_true h2)]; dsimp only
      by_cases h0 : feMul cand edSqrtM1 = 0 ∧ signBit = 1
      · exact False.elim (hNo2 h2 h0.1 h0.2)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]; exact ⟨_, rfl⟩

/-- **Exact Round-Trip (`edPointDecode_edPointEncode`, `<= std3`):**
For EVERY valid point `P.Valid`, `edPointDecode (edPointEncode P)` succeeds and returns a valid
canonical affine point `R` (`P.Equiv R`). Consequently, `verify_prehashed`'s `memcmp == 0`
automatically establishes `∃ R, edPointDecode (sig.take 32) = some R ∧ R'.Equiv R`! -/
theorem edPointDecode_edPointEncode {P : ExtPoint} (hP : P.Valid) :
    ∃ R : ExtPoint, edPointDecode (edPointEncode P) = some R ∧ P.Equiv R := by
  let x := feMul P.X (feInv P.Z); let y := feMul P.Y (feInv P.Z)
  have hxLt : x < p25519 := feMul_lt _ _; have hyLt : y < p25519 := feMul_lt _ _
  have hy255 : y < 2 ^ 255 := Nat.lt_trans hyLt (by decide +kernel)
  have hBsLen : (edPointEncode P).length = 32 := natToLEBytes_length 32 _
  have hRaw : leBytesToNat (edPointEncode P) = y + x % 2 * 2 ^ 255 := by
    dsimp only [edPointEncode]; rw [leBytesToNat_natToLEBytes]
    have h256 : 2 ^ (8 * 32) = 2 * 2 ^ 255 := by decide +kernel
    have hx2 : x % 2 < 2 := Nat.mod_lt _ (by decide)
    exact Nat.mod_eq_of_lt (by rw [h256]; omega)
  have hYDec : leBytesToNat (edPointEncode P) % 2 ^ 255 = y := by
    rw [hRaw, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy255]
  have hSbDec : leBytesToNat (edPointEncode P) / 2 ^ 255 = x % 2 := by
    rw [hRaw, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 255), Nat.div_eq_of_lt hy255, Nat.zero_add]
  let u := feSub (feSqr y) 1; let v := feAdd (feMul edD (feSqr y)) 1
  let v2 := feSqr v; let v3 := feMul v2 v; let v4 := feSqr v2; let v7 := feMul v3 v4
  let uv3 := feMul u v3; let uv7 := feMul u v7
  let cand := feMul uv3 (fePow252m3 uv7)
  have hFpX : toFp x = (aff P).1 := toFp_feMul _ _
  have hFpY : toFp y = (aff P).2 := toFp_feMul _ _
  have cP := (aff_onCurve hP).1; unfold OnAff at cP; rw [← hFpX, ← hFpY] at cP
  have hFpU : toFp u = toFp y * toFp y - 1 := by
    dsimp only [u]; rw [toFp_feSub, toFp_feSqr, toFp_one]
  have hFpV : toFp v = toFp edD * (toFp y * toFp y) + 1 := by
    dsimp only [v]; rw [toFp_feAdd, toFp_feMul, toFp_feSqr, toFp_one]
  obtain ⟨hVxx, hUv7Id, hVuv3Id⟩ :=
    ring_decode_identities (toFp edD) (toFp x) (toFp y) (toFp u) (toFp v) cP hFpU hFpV
  have hVNe : toFp v ≠ 0 := fun h0 => by
    rw [hFpV] at h0
    by_cases hy0 : toFp y = 0
    · rw [hy0] at h0; exact absurd h0 (by decide)
    · exact fp_div_neg_sq_ne_edD (u := 1) hy0 ((ring_zero_facts (0 : Fp) _).2.2 h0)
  have hVCand : feMul v (feSqr cand) = u ∨ feMul v (feSqr cand) = feNeg u := by
    by_cases hx0 : x = 0
    · left
      have hu0 : u = 0 := by
        have hFp0 : toFp u = 0 := by rw [← hVxx, hx0, toFp_zero, (ring_zero_facts (toFp v) 0).1]
        have h := congrArg Fin.val hFp0
        change u % p25519 = 0 at h; rwa [Nat.mod_eq_of_lt (feSub_lt _ _)] at h
      have hcand0 : cand = 0 := by dsimp only [cand, uv3]; rw [hu0]; simp [feMul]
      rw [hcand0, hu0]; simp [feSqr, feMul]
    · have hXNe : toFp x ≠ 0 := fun h0 => by
        have hv := congrArg Fin.val h0; change x % p25519 = 0 at hv
        rw [Nat.mod_eq_of_lt hxLt] at hv; exact hx0 hv
      let w : Nat := (x * (v * v * v * v)) % p25519
      have hFpW : toFp w = toFp x * (toFp v * toFp v * toFp v * toFp v) := by
        dsimp only [w]
        rw [show toFp ((x * (v * v * v * v)) % p25519) = toFp (x * (v * v * v * v)) from
              Fin.ext (Nat.mod_mod _ _)]
        simp only [toFp_mul]
      have hwNe : w % p25519 ≠ 0 := fun h0 => by
        have hF : toFp x * ((toFp v * toFp v) * (toFp v * toFp v)) = 0 := by
          have hW0 : toFp w = 0 := Fin.ext h0
          rw [hFpW, ring_mul4_assoc] at hW0; exact hW0
        rcases fp_mul_zero_iff.mp hF with h | h
        · exact hXNe h
        · rcases fp_mul_zero_iff.mp h with h | h <;>
            rcases fp_mul_zero_iff.mp h with h | h <;> exact hVNe h
      have huv7Eq : uv7 % p25519 = (w * w) % p25519 := by
        apply toFp_eq_iff.mp; rw [toFp_mul, hFpW]
        dsimp only [uv7, v7, v4, v3, v2]
        simp only [toFp_feMul, toFp_feSqr]; exact hUv7Id
      have hVcandEq : feMul v (feSqr cand) = (u * w ^ ((p25519 - 1) / 2)) % p25519 := by
        have hPow : fePow252m3 uv7 = uv7 ^ ((p25519 - 5) / 8) % p25519 := by
          rw [fePow252m3_eq_pow, fePowMod_eq_pow]
        have hSqrC : feSqr cand = (uv3 * uv3 % p25519 *
            (uv7 ^ (2 * ((p25519 - 5) / 8)) % p25519)) % p25519 := by
          dsimp only [cand, feSqr, feMul]
          rw [hPow, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, nat_mul_sq_swap,
              Nat.mul_mod (uv3 * uv3), ← Nat.mul_mod (uv7 ^ _), ← Nat.pow_add,
              show (p25519 - 5) / 8 + (p25519 - 5) / 8 = 2 * ((p25519 - 5) / 8) by omega]
        have hVuv3 : (v * (uv3 * uv3)) % p25519 = (u * uv7) % p25519 := by
          apply toFp_eq_iff.mp; simp only [toFp_mul]
          dsimp only [uv7, uv3, v7, v4, v3, v2]; simp only [toFp_feMul, toFp_feSqr]; exact hVuv3Id
        calc feMul v (feSqr cand)
            = (v * ((uv3 * uv3 % p25519) *
                (uv7 ^ (2 * ((p25519 - 5) / 8)) % p25519))) % p25519 := by
              rw [hSqrC]; dsimp only [feMul]; rw [Nat.mul_mod v, Nat.mod_mod, ← Nat.mul_mod]
          _ = (u * uv7 ^ (1 + 2 * ((p25519 - 5) / 8))) % p25519 := by
              rw [← Nat.mul_assoc, Nat.mul_mod (v * (uv3 * uv3 % p25519)),
                  Nat.mul_mod v (uv3 * uv3 % p25519), Nat.mod_mod, ← Nat.mul_mod v, hVuv3,
                  Nat.mod_mod, ← Nat.mul_mod (u * uv7), Nat.mul_assoc,
                  ← Nat.pow_succ', Nat.succ_eq_add_one,
                  show 2 * ((p25519 - 5) / 8) + 1 = 1 + 2 * ((p25519 - 5) / 8) by omega]
          _ = (u * w ^ ((p25519 - 1) / 2)) % p25519 := by
              rw [Nat.mul_mod u, Nat.pow_mod uv7, huv7Eq, ← Nat.pow_mod, ← Nat.pow_two,
                  ← Nat.pow_mul,
                  show 2 * (1 + 2 * ((p25519 - 5) / 8)) = (p25519 - 1) / 2 by decide +kernel,
                  ← Nat.mul_mod]
      have hWsq : toFp (w ^ ((p25519 - 1) / 2)) * toFp (w ^ ((p25519 - 1) / 2)) = 1 := by
        rw [← toFp_mul, ← Nat.pow_add,
            show (p25519 - 1) / 2 + (p25519 - 1) / 2 = p25519 - 1 by decide +kernel]
        apply Fin.ext; change w ^ (p25519 - 1) % p25519 = 1 % p25519
        rw [fermat_little p25519_prime (fun hd => hwNe (Nat.mod_eq_zero_of_dvd hd))]; decide +kernel
      rcases fp_mul_zero_iff.mp (ring_sq_factor _ hWsq) with hP1 | hM1
      · left; rw [hVcandEq]
        have hv := toFp_eq_iff.mp
          (by rw [toFp_mul]; exact (ring_unit_mul (toFp u) _).1 hP1 :
            toFp (u * w ^ ((p25519 - 1) / 2)) = toFp u)
        rwa [Nat.mod_eq_of_lt (feSub_lt _ _)] at hv
      · right; rw [hVcandEq]
        have hv := toFp_eq_iff.mp
          (by rw [toFp_mul, toFp_feNeg]; exact (ring_unit_mul (toFp u) _).2 hM1 :
            toFp (u * w ^ ((p25519 - 1) / 2)) = toFp (feNeg u))
        rwa [Nat.mod_eq_of_lt (feNeg_lt _)] at hv
  have hNoZeroOdd : toFp u = 0 → x % 2 = 1 → False := fun hu0 hOdd => by
    rw [hu0] at hVxx
    rcases fp_mul_zero_iff.mp hVxx with h | h
    · exact hVNe h
    · rcases fp_mul_zero_iff.mp h with h | h <;> (
        have hv := congrArg Fin.val h; change x % p25519 = 0 at hv
        rw [Nat.mod_eq_of_lt hxLt] at hv; rw [hv] at hOdd; exact absurd hOdd (by decide))
  have hDecSome : ∃ R, edPointDecode (edPointEncode P) = some R := by
    unfold edPointDecode
    simp only [hBsLen, ne_eq, not_true_eq_false, ↓reduceIte, hYDec, hSbDec,
      show ¬ (y ≥ p25519) by omega]
    refine edPointDecodeX_some (u := u) (v := v) (cand := cand) hVCand
      (fun h1 hc0 hOdd => hNoZeroOdd ?_ hOdd)
      (fun h2 hcm0 hOdd => hNoZeroOdd ?_ hOdd)
    · have h0 : toFp (feMul v (feSqr cand)) = 0 := by rw [hc0]; simp [feSqr, feMul, toFp_zero]
      rwa [← h1]
    · have hc0 : toFp cand = 0 := by
        rcases fp_mul_zero_iff.mp (by rw [← toFp_feMul, hcm0, toFp_zero] :
          toFp cand * toFp edSqrtM1 = 0) with h | h
        · exact h
        · have hM := fp_sqrtM1_sq; rw [h] at hM; exact absurd hM (by decide)
      have hfe0 : toFp (feMul v (feSqr cand)) = 0 := by
        rw [toFp_feMul, toFp_feSqr, hc0, (ring_zero_facts (toFp v) 0).1]
      rw [h2, toFp_feNeg] at hfe0
      exact (ring_zero_facts (0 : Fp) _).2.1 hfe0
  rcases hDecSome with ⟨R, hDec⟩
  obtain ⟨hRV, _, hREnc⟩ := edPointDecode_valid hDec
  exact ⟨R, hDec, edPointEncode_inj hP hRV hREnc.symm⟩

private theorem edPointEncode_eq_implies_equiv_decode {P R : ExtPoint} {bs : List UInt8}
    (hP : P.Valid) (hEnc : edPointEncode P = bs) (hDec : edPointDecode bs = some R) :
    P.Equiv R := by
  obtain ⟨hRV, _, hREnc⟩ := edPointDecode_valid hDec
  exact edPointEncode_inj hP hRV (hEnc.trans hREnc.symm)

/-- **RFC 8032 Straus Finale Theorem (`ed25519_straus_implies_verifyCore`, `<= std3`):**
If `pkBytes` decodes to `A`, `S < edL`,
`h = sha512(domPrefix || R_bytes || pkBytes || payload) % edL`,
and Straus double-scalar multiplication yields `R' ≡ [S]B + [h](-A)` whose canonical 32-byte
encoding matches `sigBytes.take 32` (with non-small-order `A, R` when `strict = true`), then
`ed25519VerifyCore strict pkBytes sigBytes domPrefix payload` holds! -/
theorem ed25519_straus_implies_verifyCore
    (strict : Bool) (pkBytes sigBytes domPrefix payload : List UInt8) (A R' : ExtPoint)
    (hPkLen : pkBytes.length = 32) (hSigLen : sigBytes.length = 64)
    (hDecA : edPointDecode pkBytes = some A)
    (hSLt : leBytesToNat (sigBytes.drop 32) < edL)
    (hR'V : R'.Valid)
    (hStraus :
      let S := leBytesToNat (sigBytes.drop 32)
      let h := leBytesToNat (sha512 (domPrefix ++ sigBytes.take 32 ++ pkBytes ++ payload)) % edL
      R'.Equiv (edPointAdd (edScalarmult S edPointBase) (edScalarmult h (edPointNeg A))))
    (hEncEq : edPointEncode R' = sigBytes.take 32)
    (hStrict : strict = true →
      ¬ edIsSmallOrder A ∧ (∀ R, edPointDecode (sigBytes.take 32) = some R → ¬ edIsSmallOrder R)) :
    ed25519VerifyCore strict pkBytes sigBytes domPrefix payload := by
  obtain ⟨hAV, _, _⟩ := edPointDecode_valid hDecA
  obtain ⟨R, hDecR', hR'EquivR⟩ := edPointDecode_edPointEncode hR'V
  rw [hEncEq] at hDecR'
  obtain ⟨hRV, _, _⟩ := edPointDecode_valid hDecR'
  refine ⟨hPkLen, hSigLen, A, R, hDecA, hDecR',
    fun hs => ⟨(hStrict hs).1, (hStrict hs).2 R hDecR'⟩, hSLt, ?_⟩
  let S := leBytesToNat (sigBytes.drop 32)
  let h := leBytesToNat (sha512 (domPrefix ++ sigBytes.take 32 ++ pkBytes ++ payload)) % edL
  have hH256 : h < 2 ^ 256 := Nat.lt_trans (Nat.mod_lt _ edL_pos) (by decide +kernel)
  have hSB := edScalarmult_valid edPointBase_valid S
  have hHA := edScalarmult_valid hAV h
  have hHNegA := edScalarmult_valid (edPointNeg_valid hAV) h
  have hSubEquivR : (edPointSub (edScalarmult S edPointBase) (edScalarmult h A)).Equiv R := by
    have hNeg := edPointAdd_congr hSB hSB (edPointNeg_valid hHA) hHNegA
      (extPointEquiv_refl _) (extPointEquiv_symm (edScalarmult_neg hAV hH256))
    exact extPointEquiv_trans (edPointAdd_valid hSB hHNegA) hNeg
      (extPointEquiv_trans hR'V (extPointEquiv_symm hStraus) hR'EquivR)
  have hMain := (edPointAdd_sub_iff hSB hHA hRV).mp hSubEquivR
  exact extPointEquiv_trans (edPointMul8_valid (edPointAdd_valid hRV hHA))
    (edPointMul8_congr hSB (edPointAdd_valid hRV hHA) hMain) (edPointMul8_add hRV hHA)

/-- Direct corollary for `VerifyingKey::verify_prehashed` (`ed25519phVerifySpec`). -/
theorem ed25519_straus_implies_verify_prehashed
    (pkBytes sigBytes ctx msg : List UInt8) (A R' : ExtPoint)
    (hCtx : ctx.length ≤ 255) (hPkLen : pkBytes.length = 32) (hSigLen : sigBytes.length = 64)
    (hDecA : edPointDecode pkBytes = some A)
    (hSLt : leBytesToNat (sigBytes.drop 32) < edL)
    (hR'V : R'.Valid)
    (hStraus :
      let S := leBytesToNat (sigBytes.drop 32)
      let h := leBytesToNat (sha512
        (ed25519phDom2 1 ctx ++ sigBytes.take 32 ++ pkBytes ++ sha512 msg)) % edL
      R'.Equiv (edPointAdd (edScalarmult S edPointBase) (edScalarmult h (edPointNeg A))))
    (hEncEq : edPointEncode R' = sigBytes.take 32) :
    ed25519phVerifySpec pkBytes sigBytes ctx msg :=
  ⟨hCtx, ed25519_straus_implies_verifyCore false pkBytes sigBytes (ed25519phDom2 1 ctx)
    (sha512 msg) A R' hPkLen hSigLen hDecA hSLt hR'V hStraus hEncEq
    (fun h => Bool.noConfusion h)⟩

/-- Direct corollary for strict prehashed verification (`ed25519phVerifyStrictSpec`). -/
theorem ed25519_straus_implies_verify_prehashed_strict
    (pkBytes sigBytes ctx msg : List UInt8) (A R R' : ExtPoint)
    (hCtx : ctx.length ≤ 255) (hPkLen : pkBytes.length = 32) (hSigLen : sigBytes.length = 64)
    (hDecA : edPointDecode pkBytes = some A)
    (hDecR : edPointDecode (sigBytes.take 32) = some R)
    (hNotSmallA : ¬ edIsSmallOrder A) (hNotSmallR : ¬ edIsSmallOrder R)
    (hSLt : leBytesToNat (sigBytes.drop 32) < edL)
    (hR'V : R'.Valid)
    (hStraus :
      let S := leBytesToNat (sigBytes.drop 32)
      let h := leBytesToNat (sha512
        (ed25519phDom2 1 ctx ++ sigBytes.take 32 ++ pkBytes ++ sha512 msg)) % edL
      R'.Equiv (edPointAdd (edScalarmult S edPointBase) (edScalarmult h (edPointNeg A))))
    (hEncEq : edPointEncode R' = sigBytes.take 32) :
    ed25519phVerifyStrictSpec pkBytes sigBytes ctx msg :=
  ⟨hCtx, ed25519_straus_implies_verifyCore true pkBytes sigBytes (ed25519phDom2 1 ctx)
    (sha512 msg) A R' hPkLen hSigLen hDecA hSLt hR'V hStraus hEncEq (fun _ =>
      ⟨hNotSmallA, fun R2 hD2 => by
        rw [hDecR] at hD2; injection hD2 with hEq; subst hEq; exact hNotSmallR⟩)⟩

/-- Direct corollary for `VerifyingKey::verify_strict` (`ed25519VerifyStrictSpec`). -/
theorem ed25519_straus_implies_verify_strict
    (pkBytes sigBytes msg : List UInt8) (A R R' : ExtPoint)
    (hPkLen : pkBytes.length = 32) (hSigLen : sigBytes.length = 64)
    (hDecA : edPointDecode pkBytes = some A)
    (hDecR : edPointDecode (sigBytes.take 32) = some R)
    (hNotSmallA : ¬ edIsSmallOrder A) (hNotSmallR : ¬ edIsSmallOrder R)
    (hSLt : leBytesToNat (sigBytes.drop 32) < edL)
    (hR'V : R'.Valid)
    (hStraus :
      let S := leBytesToNat (sigBytes.drop 32)
      let h := leBytesToNat (sha512 (sigBytes.take 32 ++ pkBytes ++ msg)) % edL
      R'.Equiv (edPointAdd (edScalarmult S edPointBase) (edScalarmult h (edPointNeg A))))
    (hEncEq : edPointEncode R' = sigBytes.take 32) :
    ed25519VerifyStrictSpec pkBytes sigBytes msg :=
  ed25519_straus_implies_verifyCore true pkBytes sigBytes [] msg A R'
    hPkLen hSigLen hDecA hSLt hR'V hStraus hEncEq (fun _ => ⟨hNotSmallA, fun R2 hD2 => by
      rw [hDecR] at hD2; injection hD2 with hEq; subst hEq; exact hNotSmallR⟩)

end

/-! ## 4. Axiom Purity Guards (`<= std3`) -/

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.edPointAdd_assoc'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edPointAdd_assoc

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.edPointEncode_inj'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edPointEncode_inj

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.edPointDecode_edPointEncode'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edPointDecode_edPointEncode

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.ed25519_straus_implies_verifyCore'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ed25519_straus_implies_verifyCore

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.ed25519_straus_implies_verify_prehashed'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ed25519_straus_implies_verify_prehashed

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.ed25519_straus_implies_verify_strict'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ed25519_straus_implies_verify_strict

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
