/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.EcdsaP256Math
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# ECDSA-P256 Projective Invariance, Canonical DER Bijection, Soundness, & RFC 6979 KATs
-/

set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.BoringSsl.Ref

open LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath
open LeanQbe.T.Examples.FiatCrypto.P256Ecc

/-! ## 4. Inversion-Free `ecdsaCmpXCoordMont` & Projective `jacAdd` Invariance -/

private theorem fpInv_mod_eq (a : Nat) : fpInv (a % p256) = fpInv a :=
  (Nat.pow_mod a (p256 - 2) p256).symm

private theorem fpInv_mul_self_mod {z : Nat} (hz : z % p256 ≠ 0) :
    fpMul (fpInv z) z = 1 := by
  have h1 := fpInv_mul_self (by omega : 1 ≤ z % p256) (Nat.mod_lt _ (by decide : 0 < p256))
  rw [fpInv_mod_eq] at h1
  unfold fpMul at h1 ⊢
  rwa [Nat.mul_mod_mod] at h1

/-- Exact equivalence of BoringSSL's inversion-free `ecp_nistz256_cmp_x_coordinate` with affine
`(jacToAffPair (jacFromMont P)).1 % n256 = r` for all canonical `P` and `1 ≤ r < n256`. -/
public theorem ecdsaCmpXCoordMont_iff {P : JacPt} (hP : P.canonical) {r : Nat}
    (hr1 : 1 ≤ r) (hrn : r < n256) :
    ecdsaCmpXCoordMont P r = true ↔
      (P.Z ≠ 0 ∧ (jacToAffPair (jacFromMont P)).1 % n256 = r) := by
  have hrp : r < p256 := Nat.lt_trans hrn n256_lt_p256
  unfold ecdsaCmpXCoordMont
  by_cases hZ0 : P.Z = 0
  · simp [hZ0]
  · have hZm : P.Z % p256 ≠ 0 := by rw [Nat.mod_eq_of_lt hP.2.2]; exact hZ0
    have hZmb : (P.Z % p256 == 0) = false := beq_eq_false_iff_ne.mpr hZm
    simp only [hZmb, Bool.false_eq_true, ↓reduceIte, hZ0, ne_eq, not_false_eq_true, true_and]
    let xS := fromMont P.X
    let zS := fromMont P.Z
    have hxS_lt : xS < p256 := fromMont_lt P.X
    have hzS_lt : zS < p256 := fromMont_lt P.Z
    have hzS_ne : zS ≠ 0 := fun h => hZm ((fromMont_eq_zero_iff P.Z).mp h)
    have hzS_pos : 1 ≤ zS := by omega
    have haffX : (jacToAffPair (jacFromMont P)).1 = fpMul xS (fpSqr (fpInv zS)) := by
      rw [jacToAffPair_eq_fpInv]; rfl
    have hinv_z : fpMul (fpInv zS) zS = 1 := fpInv_mul_self hzS_pos hzS_lt
    have hinv_z2 : fpMul (fpSqr (fpInv zS)) (fpSqr zS) = 1 := by
      unfold fpMul at hinv_z ⊢
      unfold fpSqr
      calc (fpInv zS * fpInv zS % p256 * (zS * zS % p256)) % p256
          = ((fpInv zS * zS) * (fpInv zS * zS)) % p256 := by
              rw [Nat.mod_mul_mod, Nat.mul_mod_mod]; congr 1; ac_rfl
        _ = ((fpInv zS * zS % p256) * (fpInv zS * zS % p256)) % p256 := by rw [Nat.mul_mod]
        _ = 1 := by rw [hinv_z]; decide
    have htest_iff : ∀ t < p256,
        montMul t (montSqr P.Z) = montMul P.X 1 ↔ fpMul xS (fpSqr (fpInv zS)) = t := by
      intro t ht
      have hL : montMul t (montSqr P.Z) = fpMul t (fpSqr zS) := by
        have hsq : montSqr P.Z = toMont (fpSqr zS) := by
          rw [← fromMont_montSqr, toMont_fromMont, Nat.mod_eq_of_lt (montSqr_lt _)]
        unfold montMul p256MontMul
        rw [hsq]
        unfold toMont fpMul
        calc (t * ((fpSqr zS * p256R) % p256) * p256RInv) % p256
            = ((t * ((fpSqr zS * p256R) % p256)) % p256 * p256RInv) % p256 := by
                rw [Nat.mod_mul_mod]
          _ = ((t * (fpSqr zS * p256R)) % p256 * p256RInv) % p256 := by rw [Nat.mul_mod_mod]
          _ = (t * (fpSqr zS * p256R) * p256RInv) % p256 := by rw [Nat.mod_mul_mod]
          _ = (t * fpSqr zS * (p256R * p256RInv)) % p256 := by
                rw [← Nat.mul_assoc t (fpSqr zS) p256R,
                  Nat.mul_assoc (t * fpSqr zS) p256R p256RInv]
          _ = (t * fpSqr zS * ((p256R * p256RInv) % p256)) % p256 := by rw [Nat.mul_mod_mod]
          _ = (t * fpSqr zS) % p256 := by rw [p256R_mul_RInv, Nat.mul_one]
      have hR : montMul P.X 1 = xS := montMul_one P.X
      rw [hL, hR]
      constructor
      · intro heq
        have h2 := congrArg (fun u => fpMul u (fpSqr (fpInv zS))) heq
        have hsimp : fpMul (fpMul t (fpSqr zS)) (fpSqr (fpInv zS)) = t := by
          unfold fpMul at hinv_z2 ⊢
          rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm (fpSqr zS), ← Nat.mul_mod_mod,
            hinv_z2, Nat.mul_one, Nat.mod_eq_of_lt ht]
        rw [hsimp] at h2; exact h2.symm
      · intro heq
        rw [← heq]
        unfold fpMul at hinv_z2 ⊢
        rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.mul_mod_mod, hinv_z2, Nat.mul_one,
          Nat.mod_eq_of_lt hxS_lt]
    rw [haffX]
    let xa := fpMul xS (fpSqr (fpInv zS))
    have hxa_lt : xa < p256 := fpMul_lt _ _
    have hxa_split : xa % n256 = r → xa = r ∨ xa = r + n256 := by
      intro hmod
      have hq := Nat.div_add_mod xa n256
      have h2n := p256_lt_two_n256
      have hdiv : xa / n256 < 2 := Nat.div_lt_of_lt_mul (by omega : xa < n256 * 2)
      generalize xa / n256 = q at hq hdiv
      have hq01 : q = 0 ∨ q = 1 := by omega
      rcases hq01 with rfl | rfl <;> omega
    have h1 := htest_iff r hrp
    by_cases he1 : montMul r (montSqr P.Z) = montMul P.X 1
    · simp only [beq_iff_eq.mpr he1, ↓reduceIte, true_iff]
      rw [h1.mp he1, Nat.mod_eq_of_lt hrn]
    · simp only [beq_eq_false_iff_ne.mpr he1, Bool.false_eq_true, ↓reduceIte]
      have hne1 : xa ≠ r := fun h => he1 (h1.mpr h)
      by_cases hrnp : r + n256 < p256
      · simp only [hrnp, ↓reduceIte, beq_iff_eq]
        rw [htest_iff (r + n256) hrnp]
        constructor
        · intro h; rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hrn]
        · intro hmod
          rcases hxa_split hmod with h0 | h1'
          · exact absurd h0 hne1
          · exact h1'
      · simp only [hrnp, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro hmod
        rcases hxa_split hmod with h0 | h1'
        · exact hne1 h0
        · omega

/-- Projective equivalence relation on standard-domain `JacPt`s modulo `p256`. -/
@[expose] public def JacEquiv (P Q : JacPt) : Prop :=
  (P.Z % p256 = 0 ∧ Q.Z % p256 = 0) ∨
  (P.Z % p256 ≠ 0 ∧ Q.Z % p256 ≠ 0 ∧
    fpMul P.X (fpSqr Q.Z) = fpMul Q.X (fpSqr P.Z) ∧
    fpMul P.Y (fpMul (fpSqr Q.Z) Q.Z) = fpMul Q.Y (fpMul (fpSqr P.Z) P.Z))

private theorem fpMul_cancel_sq {a b z1 z2 : Nat} (h1 : z1 % p256 ≠ 0) (h2 : z2 % p256 ≠ 0) :
    fpMul a (fpSqr z2) = fpMul b (fpSqr z1) ↔
      fpMul a (fpSqr (fpInv z1)) = fpMul b (fpSqr (fpInv z2)) := by
  have hi1 : fpMul (fpInv z1) z1 = 1 := fpInv_mul_self_mod h1
  have hi2 : fpMul (fpInv z2) z2 = 1 := fpInv_mul_self_mod h2
  have hsq : ∀ u v w, fpMul u v = 1 →
      fpMul (fpMul w (fpSqr v)) (fpSqr u) = w % p256 := by
    intro u v w huv
    unfold fpMul at huv ⊢; unfold fpSqr
    calc (w * (v * v % p256) % p256 * (u * u % p256)) % p256
        = (w * ((u * v) * (u * v))) % p256 := by
            simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]; congr 1; ac_rfl
      _ = (w * ((u * v % p256) * (u * v % p256) % p256)) % p256 := by
            rw [← Nat.mul_mod_mod w, ← Nat.mul_mod (u * v) (u * v)]
      _ = w % p256 := by rw [huv, Nat.mul_one, Nat.mul_mod_mod, Nat.mul_one]
  have hi1' : fpMul z1 (fpInv z1) = 1 := by
    unfold fpMul at hi1 ⊢; rw [Nat.mul_comm z1]; exact hi1
  have hi2' : fpMul z2 (fpInv z2) = 1 := by
    unfold fpMul at hi2 ⊢; rw [Nat.mul_comm z2]; exact hi2
  have hre : ∀ x y z, fpMul (fpMul x y) z = fpMul (fpMul x z) y := fun x y z => by
    unfold fpMul; simp only [Nat.mod_mul_mod]; congr 1; ac_rfl
  have hmod : ∀ x y, fpMul (x % p256) y = fpMul x y := fun x y => by
    unfold fpMul; rw [Nat.mod_mul_mod]
  constructor
  · intro h
    have hc := congrArg (fun t => fpMul (fpMul t (fpSqr (fpInv z1))) (fpSqr (fpInv z2))) h
    rw [hre (fpMul a (fpSqr z2)), hsq _ _ a hi2, hmod, hsq _ _ b hi1, hmod] at hc
    exact hc
  · intro h
    have hc := congrArg (fun t => fpMul (fpMul t (fpSqr z1)) (fpSqr z2)) h
    rw [hsq _ _ a hi1', hmod, hre (fpMul b (fpSqr (fpInv z2))), hsq _ _ b hi2', hmod] at hc
    exact hc

private theorem fpMul_cancel_cube {a b z1 z2 : Nat} (h1 : z1 % p256 ≠ 0) (h2 : z2 % p256 ≠ 0) :
    fpMul a (fpMul (fpSqr z2) z2) = fpMul b (fpMul (fpSqr z1) z1) ↔
      fpMul a (fpMul (fpSqr (fpInv z1)) (fpInv z1)) =
        fpMul b (fpMul (fpSqr (fpInv z2)) (fpInv z2)) := by
  have hi1 : fpMul (fpInv z1) z1 = 1 := fpInv_mul_self_mod h1
  have hi2 : fpMul (fpInv z2) z2 = 1 := fpInv_mul_self_mod h2
  have hcu : ∀ u v w, fpMul u v = 1 →
      fpMul (fpMul w (fpMul (fpSqr v) v)) (fpMul (fpSqr u) u) = w % p256 := by
    intro u v w huv
    unfold fpMul at huv ⊢; unfold fpSqr
    calc (w * (v * v % p256 * v % p256) % p256 * (u * u % p256 * u % p256)) % p256
        = (w * ((u * v) * ((u * v) * (u * v)))) % p256 := by
            simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]; congr 1; ac_rfl
      _ = (w * ((u * v % p256) * ((u * v % p256) * (u * v % p256) % p256) % p256)) % p256 := by
            rw [← Nat.mul_mod_mod w, Nat.mul_mod (u * v), Nat.mul_mod (u * v) (u * v)]
      _ = w % p256 := by
            rw [huv, Nat.mul_one, Nat.one_mul, Nat.mod_mod, Nat.mul_mod_mod, Nat.mul_one]
  have hi1' : fpMul z1 (fpInv z1) = 1 := by
    unfold fpMul at hi1 ⊢; rw [Nat.mul_comm z1]; exact hi1
  have hi2' : fpMul z2 (fpInv z2) = 1 := by
    unfold fpMul at hi2 ⊢; rw [Nat.mul_comm z2]; exact hi2
  have hre : ∀ x y z, fpMul (fpMul x y) z = fpMul (fpMul x z) y := fun x y z => by
    unfold fpMul; simp only [Nat.mod_mul_mod]; congr 1; ac_rfl
  have hmod : ∀ x y, fpMul (x % p256) y = fpMul x y := fun x y => by
    unfold fpMul; rw [Nat.mod_mul_mod]
  constructor
  · intro h
    have hc := congrArg (fun t => fpMul (fpMul t (fpMul (fpSqr (fpInv z1)) (fpInv z1)))
      (fpMul (fpSqr (fpInv z2)) (fpInv z2))) h
    rw [hre (fpMul a _), hcu _ _ a hi2, hmod, hcu _ _ b hi1, hmod] at hc
    exact hc
  · intro h
    have hc := congrArg (fun t => fpMul (fpMul t (fpMul (fpSqr z1) z1))
      (fpMul (fpSqr z2) z2)) h
    rw [hcu _ _ a hi1', hmod, hre (fpMul b _), hcu _ _ b hi2', hmod] at hc
    exact hc

private theorem jacEquiv_iff_aff (P Q : JacPt) :
    JacEquiv P Q ↔
      (P.Z % p256 = 0 ∧ Q.Z % p256 = 0) ∨
      (P.Z % p256 ≠ 0 ∧ Q.Z % p256 ≠ 0 ∧ jacToAffPair P = jacToAffPair Q) := by
  unfold JacEquiv
  constructor
  · rintro (hinf | ⟨hpz, hqz, hx, hy⟩)
    · exact Or.inl hinf
    · right; refine ⟨hpz, hqz, ?_⟩
      rw [jacToAffPair_eq_fpInv, jacToAffPair_eq_fpInv]
      exact Prod.ext ((fpMul_cancel_sq hpz hqz).mp hx) ((fpMul_cancel_cube hpz hqz).mp hy)
  · rintro (hinf | ⟨hpz, hqz, haff⟩)
    · exact Or.inl hinf
    · rw [jacToAffPair_eq_fpInv, jacToAffPair_eq_fpInv, Prod.mk.injEq] at haff
      exact Or.inr ⟨hpz, hqz,
        (fpMul_cancel_sq hpz hqz).mpr haff.1,
        (fpMul_cancel_cube hpz hqz).mpr haff.2⟩

/-- Normalization of a Jacobian point via `jacToAffPair` preserves projective equivalence
(bridges `p256_scalarmult_checked` + `ecdsa_aff_to_jac_mont` to raw `ecdsaJacScalarMul`). -/
public theorem jacNorm_equiv (P : JacPt) :
    JacEquiv P (if P.Z % p256 = 0 then JacPt.inf
                else ⟨(jacToAffPair P).1, (jacToAffPair P).2, 1⟩) := by
  rw [jacEquiv_iff_aff]
  by_cases h0 : P.Z % p256 = 0
  · left; simp [h0, JacPt.inf]
  · right; simp only [h0, ↓reduceIte]
    refine ⟨h0, by decide, ?_⟩
    rw [jacToAffPair_eq_fpInv ⟨(jacToAffPair P).1, (jacToAffPair P).2, 1⟩]
    have h1 : fpInv 1 = 1 := fpInv_one
    have hs1 : fpSqr 1 = 1 := by decide
    have hm1 : fpMul 1 1 = 1 := by decide
    rw [h1, hs1, hm1]
    have hx : (jacToAffPair P).1 < p256 := fpMul_lt _ _
    have hy : (jacToAffPair P).2 < p256 := fpMul_lt _ _
    simp only [fpMul, Nat.mul_one, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem int_mul_mod_zero_prime {a b : Int}
    (h : (a * b) % (p256 : Int) = 0) : a % (p256 : Int) = 0 ∨ b % (p256 : Int) = 0 := by
  have hd : (p256 : Int) ∣ a * b := Int.dvd_of_emod_eq_zero h
  have hdN : p256 ∣ a.natAbs * b.natAbs := by
    rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hd
  rcases natPrime_dvd_mul p256_prime hdN with ha | hb
  · left; exact Int.emod_eq_zero_of_dvd (Int.ofNat_dvd_left.mpr ha)
  · right; exact Int.emod_eq_zero_of_dvd (Int.ofNat_dvd_left.mpr hb)

private theorem jacDouble_Z_eq_zero_of_Y {P : JacPt} (hY : P.Y % p256 = 0) :
    (jacDouble P).Z = 0 := by
  unfold jacDouble
  have h1 : fpAdd P.Y P.Z = P.Z % p256 := by
    unfold fpAdd; rw [Nat.add_mod, hY, Nat.zero_add, Nat.mod_mod]
  have h2 : fpSqr P.Y = 0 := by unfold fpSqr; rw [Nat.mul_mod, hY]; decide
  have h3 : fpSqr (P.Z % p256) = fpSqr P.Z := by
    unfold fpSqr; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have h4 : fpSub (fpSqr P.Z) 0 = fpSqr P.Z := by
    unfold fpSub; rw [Nat.mod_eq_of_lt (fpSqr_lt _), Nat.zero_mod, Nat.sub_zero,
      Nat.add_mod_right, Nat.mod_eq_of_lt (fpSqr_lt _)]
  have h5 : fpSub (fpSqr P.Z) (fpSqr P.Z) = 0 := by
    unfold fpSub; rw [Nat.mod_eq_of_lt (fpSqr_lt _),
      show fpSqr P.Z + (p256 - fpSqr P.Z) = p256 by have := fpSqr_lt P.Z; omega, Nat.mod_self]
  dsimp only; rw [h1, h2, h3, h4, h5]

private theorem int_mod_mul_cube (a b : Int) :
    (a * ((b * b % (p256 : Int)) * b % (p256 : Int))) % (p256 : Int) =
      (a * b * b * b) % (p256 : Int) := by
  rw [Int.mul_emod a, Int.emod_emod, Int.mul_emod (b * b % (p256 : Int)), Int.emod_emod,
    ← Int.mul_emod (b * b), ← Int.mul_emod a]
  congr 1; ac_rfl

private theorem jacEquiv_rep_int {Q : JacPt} {x1 y1 : Nat}
    (hQ : JacEquiv Q ⟨x1, y1, 1⟩) :
    (Q.X : Int) % (p256 : Int) = ((x1 : Int) * Q.Z * Q.Z) % (p256 : Int) ∧
    (Q.Y : Int) % (p256 : Int) = ((y1 : Int) * Q.Z * Q.Z * Q.Z) % (p256 : Int) := by
  rcases hQ with ⟨_, h10⟩ | ⟨_, _, hx, hy⟩
  · dsimp only at h10; exact absurd h10 (by decide)
  · unfold fpMul fpSqr at hx hy
    simp only [Nat.mul_one, show 1 % p256 = 1 from by decide] at hx hy
    constructor
    · have hx' := congrArg (fun n : Nat => (n : Int)) hx
      simp only [Int.natCast_emod, Int.natCast_mul] at hx'
      rw [hx', Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.mul_assoc]
    · have hy' := congrArg (fun n : Nat => (n : Int)) hy
      simp only [Int.natCast_emod, Int.natCast_mul] at hy'
      rw [hy']; exact int_mod_mul_cube (y1 : Int) (Q.Z : Int)

private theorem jacEquiv_of_int_rep {A B : JacPt} (x y : Int)
    (hAz : A.Z % p256 ≠ 0) (hBz : B.Z % p256 ≠ 0)
    (hAX : (A.X : Int) % (p256 : Int) = (x * A.Z * A.Z) % (p256 : Int))
    (hAY : (A.Y : Int) % (p256 : Int) = (y * A.Z * A.Z * A.Z) % (p256 : Int))
    (hBX : (B.X : Int) % (p256 : Int) = (x * B.Z * B.Z) % (p256 : Int))
    (hBY : (B.Y : Int) % (p256 : Int) = (y * B.Z * B.Z * B.Z) % (p256 : Int)) :
    JacEquiv A B := by
  refine Or.inr ⟨hAz, hBz, ?_, ?_⟩
  · have hI : ((A.X : Int) * ((B.Z : Int) * B.Z)) % (p256 : Int) =
        ((B.X : Int) * ((A.Z : Int) * A.Z)) % (p256 : Int) := by
      rw [Int.mul_emod, hAX, ← Int.mul_emod, Int.mul_emod (B.X : Int), hBX, ← Int.mul_emod]
      congr 1; ac_rfl
    have hL : fpMul A.X (fpSqr B.Z) < p256 := fpMul_lt _ _
    have hR : fpMul B.X (fpSqr A.Z) < p256 := fpMul_lt _ _
    have hI' : ((fpMul A.X (fpSqr B.Z) : Nat) : Int) % (p256 : Int) =
        ((fpMul B.X (fpSqr A.Z) : Nat) : Int) % (p256 : Int) := by
      simp only [fpMul, fpSqr, Int.natCast_emod, Int.natCast_mul, Int.emod_emod]
      rw [Int.mul_emod (A.X : Int), Int.emod_emod, ← Int.mul_emod (A.X : Int),
        Int.mul_emod (B.X : Int), Int.emod_emod, ← Int.mul_emod (B.X : Int)]
      exact hI
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hI'
    exact Int.ofNat.inj hI'
  · have hI : ((A.Y : Int) * B.Z * B.Z * B.Z) % (p256 : Int) =
        ((B.Y : Int) * A.Z * A.Z * A.Z) % (p256 : Int) := by
      have h1 : ((A.Y : Int) * B.Z * B.Z * B.Z) % (p256 : Int) =
          ((A.Y : Int) * ((B.Z : Int) * B.Z * B.Z)) % (p256 : Int) := by congr 1; ac_rfl
      have h2 : ((B.Y : Int) * A.Z * A.Z * A.Z) % (p256 : Int) =
          ((B.Y : Int) * ((A.Z : Int) * A.Z * A.Z)) % (p256 : Int) := by congr 1; ac_rfl
      rw [h1, h2, Int.mul_emod, hAY, ← Int.mul_emod, Int.mul_emod (B.Y : Int), hBY, ← Int.mul_emod]
      congr 1; ac_rfl
    have hL : fpMul A.Y (fpMul (fpSqr B.Z) B.Z) < p256 := fpMul_lt _ _
    have hR : fpMul B.Y (fpMul (fpSqr A.Z) A.Z) < p256 := fpMul_lt _ _
    have hI' : ((fpMul A.Y (fpMul (fpSqr B.Z) B.Z) : Nat) : Int) % (p256 : Int) =
        ((fpMul B.Y (fpMul (fpSqr A.Z) A.Z) : Nat) : Int) % (p256 : Int) := by
      simp only [fpMul, fpSqr, Int.natCast_emod, Int.natCast_mul, Int.emod_emod]
      rw [int_mod_mul_cube, int_mod_mul_cube]
      exact hI
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hI'
    exact Int.ofNat.inj hI'

private theorem jacEquiv_double {P P' : JacPt} (h : JacEquiv P P') :
    JacEquiv (jacDouble P) (jacDouble P') := by
  have hp2 : (2 : Int) % (p256 : Int) ≠ 0 := by decide
  rw [jacEquiv_iff_aff] at h
  rcases h with ⟨hpz, hp'z⟩ | ⟨hpz, hp'z, haff⟩
  · left
    have h1 : (jacDouble P).Z = 0 := jacDouble_inf hpz
    have h2 : (jacDouble P').Z = 0 := jacDouble_inf hp'z
    simp [h1, h2]
  · let x1 := (jacToAffPair P).1; let y1 := (jacToAffPair P).2
    have hP_eq : JacEquiv P ⟨x1, y1, 1⟩ := by
      have := jacNorm_equiv P; simpa [hpz, x1, y1] using this
    have hP'_eq : JacEquiv P' ⟨x1, y1, 1⟩ := by
      have := jacNorm_equiv P'; simpa [hp'z, ← haff, x1, y1] using this
    obtain ⟨hPX, hPY⟩ := jacEquiv_rep_int hP_eq
    obtain ⟨hP'X, hP'Y⟩ := jacEquiv_rep_int hP'_eq
    by_cases hy0 : y1 % p256 = 0
    · left
      have hYzero : ∀ Q : JacPt,
          (Q.Y : Int) % (p256 : Int) = ((y1 : Int) * Q.Z * Q.Z * Q.Z) % (p256 : Int) →
          Q.Y % p256 = 0 := by
        intro Q hQY
        have hyI : (y1 : Int) % (p256 : Int) = 0 := by rw [← Int.natCast_emod, hy0]; rfl
        have hI : (Q.Y : Int) % (p256 : Int) = 0 := by
          rw [hQY, Int.mul_emod, Int.mul_emod ((y1 : Int) * Q.Z), Int.mul_emod (y1 : Int), hyI]
          simp
        rw [← Int.natCast_emod] at hI; exact Int.ofNat.inj hI
      rw [jacDouble_Z_eq_zero_of_Y (hYzero P hPY), jacDouble_Z_eq_zero_of_Y (hYzero P' hP'Y)]
      simp
    · let twoY := fpAdd y1 y1
      have h2y_ne : twoY % p256 ≠ 0 := by
        intro h0
        have hI : ((2 : Int) * (y1 : Int)) % (p256 : Int) = 0 := by
          have h0I : (twoY : Int) % (p256 : Int) = 0 := by rw [← Int.natCast_emod, h0]; rfl
          have htwo : (twoY : Int) % (p256 : Int) = ((2 : Int) * y1) % (p256 : Int) := by
            simp only [twoY, fpAdd, Int.natCast_emod, Int.natCast_add, Int.emod_emod]
            congr 1; omega
          exact htwo.symm.trans h0I
        rcases int_mul_mod_zero_prime hI with h2 | hyI
        · exact hp2 h2
        · rw [← Int.natCast_emod] at hyI; exact hy0 (Int.ofNat.inj hyI)
      have h2y_inv := fpInv_mul_self (by omega : 1 ≤ twoY % p256)
        (Nat.mod_lt _ (by decide : 0 < p256))
      let lam : Int := ((((3 : Int) * x1 * x1 - 3) % (p256 : Int)) *
        (fpInv (twoY % p256) : Int)) % (p256 : Int)
      have hlam : ((2 : Int) * y1 * lam) % (p256 : Int) =
          ((3 : Int) * x1 * x1 - 3) % (p256 : Int) := by
        have h2y_eq : ((2 : Int) * y1 * (fpInv (twoY % p256) : Int)) % (p256 : Int) = 1 := by
          have hcast : ((fpInv (twoY % p256) * (twoY % p256)) % p256 : Nat) = 1 := h2y_inv
          have hI : ((fpInv (twoY % p256) : Int) * (twoY : Int)) % (p256 : Int) = 1 := by
            have := congrArg (fun n : Nat => (n : Int)) hcast
            simpa [Int.natCast_emod, Int.natCast_mul, Int.mul_emod, Int.emod_emod] using this
          have h2yI : (twoY : Int) % (p256 : Int) = ((2 : Int) * y1) % (p256 : Int) := by
            simp only [twoY, fpAdd, Int.natCast_emod, Int.natCast_add, Int.emod_emod]
            congr 1; omega
          rw [Int.mul_emod, ← h2yI, ← Int.mul_emod, Int.mul_comm (twoY : Int)]; exact hI
        calc ((2 : Int) * y1 * lam) % (p256 : Int)
            = (((2 : Int) * y1 * (fpInv (twoY % p256) : Int)) % (p256 : Int) *
                (((3 : Int) * x1 * x1 - 3) % (p256 : Int))) % (p256 : Int) := by
                dsimp only [lam]; rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
                rw [show (2 : Int) * y1 * (((3 : Int) * x1 * x1 - 3) % (p256 : Int) *
                    (fpInv (twoY % p256) : Int)) =
                    (2 : Int) * y1 * (fpInv (twoY % p256) : Int) *
                    (((3 : Int) * x1 * x1 - 3) % (p256 : Int)) by ac_rfl,
                  Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
          _ = ((3 : Int) * x1 * x1 - 3) % (p256 : Int) := by
                rw [h2y_eq, Int.one_mul, Int.emod_emod]
      obtain ⟨hZ, hX, hY⟩ := jacDouble_affine P x1 y1 lam hPX hPY hlam
      obtain ⟨hZ', hX', hY'⟩ := jacDouble_affine P' x1 y1 lam hP'X hP'Y hlam
      have hnz : ∀ Q : JacPt, Q.Z % p256 ≠ 0 →
          ((jacDouble Q).Z : Int) % (p256 : Int) =
            (2 * y1 * Q.Z * Q.Z * Q.Z * Q.Z) % (p256 : Int) →
          (jacDouble Q).Z % p256 ≠ 0 := by
        intro Q hQz hQZ h0
        have hI : ((2 : Int) * y1 * Q.Z * Q.Z * Q.Z * Q.Z) % (p256 : Int) = 0 := by
          rw [← hQZ, ← Int.natCast_emod, h0]; rfl
        have hQzI : (Q.Z : Int) % (p256 : Int) ≠ 0 := fun h => by
          rw [← Int.natCast_emod] at h; exact hQz (Int.ofNat.inj h)
        have hyI : (y1 : Int) % (p256 : Int) ≠ 0 := fun h => by
          rw [← Int.natCast_emod] at h; exact hy0 (Int.ofNat.inj h)
        rcases int_mul_mod_zero_prime hI with h1 | h2
        · rcases int_mul_mod_zero_prime h1 with h1 | h2
          · rcases int_mul_mod_zero_prime h1 with h1 | h2
            · rcases int_mul_mod_zero_prime h1 with h1 | h2
              · rcases int_mul_mod_zero_prime h1 with h1 | h2
                · exact hp2 h1
                · exact hyI h2
              · exact hQzI h2
            · exact hQzI h2
          · exact hQzI h2
        · exact hQzI h2
      exact jacEquiv_of_int_rep (lam * lam - 2 * x1)
        (lam * (x1 - (lam * lam - 2 * x1)) - y1) (hnz P hpz hZ) (hnz P' hp'z hZ')
        hX hY hX' hY'

private theorem jacEquiv_mod (P : JacPt) :
    JacEquiv P ⟨P.X % p256, P.Y % p256, P.Z % p256⟩ := by
  by_cases h0 : P.Z % p256 = 0
  · left; exact ⟨h0, by simp [h0]⟩
  · right
    refine ⟨h0, by simp [h0], ?_, ?_⟩
    · simp only [fpMul, fpSqr, Nat.mod_mul_mod, Nat.mul_mod_mod]
    · simp only [fpMul, fpSqr, Nat.mod_mul_mod, Nat.mul_mod_mod]

private theorem jacEquiv_symm {P Q : JacPt} (h : JacEquiv P Q) : JacEquiv Q P := by
  rw [jacEquiv_iff_aff] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr ⟨h2, h1, h3.symm⟩

private theorem jacEquiv_trans {P Q R : JacPt} (h1 : JacEquiv P Q) (h2 : JacEquiv Q R) :
    JacEquiv P R := by
  rw [jacEquiv_iff_aff] at h1 h2 ⊢
  rcases h1 with ⟨hp, hq⟩ | ⟨hp, hq, ha1⟩
  · rcases h2 with ⟨_, hr⟩ | ⟨hq', _, _⟩
    · exact Or.inl ⟨hp, hr⟩
    · exact absurd hq hq'
  · rcases h2 with ⟨hq', _⟩ | ⟨_, hr, ha2⟩
    · exact absurd hq' hq
    · exact Or.inr ⟨hp, hr, ha1.trans ha2⟩

private theorem fpSub_eq_zero_iff {a b : Nat} (ha : a < p256) (hb : b < p256) :
    fpSub a b = 0 ↔ a = b := by
  unfold fpSub
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  constructor
  · intro h
    have hlt : a + (p256 - b) < 2 * p256 := by omega
    by_cases hge : a + (p256 - b) < p256
    · rw [Nat.mod_eq_of_lt hge] at h; omega
    · have hsub : (a + (p256 - b)) % p256 = a + (p256 - b) - p256 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at h; omega
  · rintro rfl
    rw [show a + (p256 - a) = p256 by omega, Nat.mod_self]

private theorem jacAddCore_HR_zero_iff {P Q : JacPt}
    (hpz : P.Z % p256 ≠ 0) (hqz : Q.Z % p256 ≠ 0) :
    ((jacAddCore P Q).2.1 = 0 ↔ (jacToAffPair P).1 = (jacToAffPair Q).1) ∧
    ((jacAddCore P Q).2.2 = 0 ↔ (jacToAffPair P).2 = (jacToAffPair Q).2) := by
  have hHdef : (jacAddCore P Q).2.1 = fpSub (fpMul Q.X (fpSqr P.Z)) (fpMul P.X (fpSqr Q.Z)) := rfl
  have hRdef : (jacAddCore P Q).2.2 =
      fpSub (fpMul Q.Y (fpMul (fpSqr P.Z) P.Z)) (fpMul P.Y (fpMul (fpSqr Q.Z) Q.Z)) := rfl
  constructor
  · rw [hHdef, fpSub_eq_zero_iff (fpMul_lt _ _) (fpMul_lt _ _), eq_comm,
      fpMul_cancel_sq hpz hqz, jacToAffPair_eq_fpInv, jacToAffPair_eq_fpInv]
  · rw [hRdef, fpSub_eq_zero_iff (fpMul_lt _ _) (fpMul_lt _ _), eq_comm,
      fpMul_cancel_cube hpz hqz, jacToAffPair_eq_fpInv, jacToAffPair_eq_fpInv]

/-- Projective invariance of complete Jacobian addition `jacAdd`: if `P ≈ P'` and `Q ≈ Q'`,
then `jacAdd P Q ≈ jacAdd P' Q'` (bridges normalized `p256_scalarmult_checked` outputs to
unnormalized `ecdsaJacScalarMul` in `ecdsaP256VerifyFixed`). -/
public theorem jacAdd_proj_equiv {P P' Q Q' : JacPt} (hP : JacEquiv P P') (hQ : JacEquiv Q Q') :
    JacEquiv (jacAdd P Q) (jacAdd P' Q') := by
  have hPa := (jacEquiv_iff_aff P P').mp hP
  have hQa := (jacEquiv_iff_aff Q Q').mp hQ
  rcases hPa with ⟨hpz, hp'z⟩ | ⟨hpz, hp'z, haffP⟩
  · have h1 : jacAdd P Q = ⟨Q.X % p256, Q.Y % p256, Q.Z % p256⟩ := by
      unfold jacAdd; simp [hpz]
    have h2 : jacAdd P' Q' = ⟨Q'.X % p256, Q'.Y % p256, Q'.Z % p256⟩ := by
      unfold jacAdd; simp [hp'z]
    rw [h1, h2]
    exact jacEquiv_trans (jacEquiv_symm (jacEquiv_mod Q)) (jacEquiv_trans hQ (jacEquiv_mod Q'))
  · rcases hQa with ⟨hqz, hq'z⟩ | ⟨hqz, hq'z, haffQ⟩
    · have h1 : jacAdd P Q = ⟨P.X % p256, P.Y % p256, P.Z % p256⟩ := by
        unfold jacAdd; simp [hpz, hqz]
      have h2 : jacAdd P' Q' = ⟨P'.X % p256, P'.Y % p256, P'.Z % p256⟩ := by
        unfold jacAdd; simp [hp'z, hq'z]
      rw [h1, h2]
      exact jacEquiv_trans (jacEquiv_symm (jacEquiv_mod P)) (jacEquiv_trans hP (jacEquiv_mod P'))
    · let x1 := (jacToAffPair P).1; let y1 := (jacToAffPair P).2
      let x2 := (jacToAffPair Q).1; let y2 := (jacToAffPair Q).2
      obtain ⟨hH1, hR1⟩ := jacAddCore_HR_zero_iff hpz hqz
      obtain ⟨hH2, hR2⟩ := jacAddCore_HR_zero_iff hp'z hq'z
      rw [← haffP, ← haffQ] at hH2 hR2
      have hadd_eq : ∀ A B : JacPt, A.Z % p256 ≠ 0 → B.Z % p256 ≠ 0 →
          jacAdd A B = if (jacAddCore A B).2.1 = 0 ∧ (jacAddCore A B).2.2 = 0
                       then jacDouble A else (jacAddCore A B).1 := by
        intro A B ha hb; unfold jacAdd; simp [ha, hb]
      rw [hadd_eq P Q hpz hqz, hadd_eq P' Q' hp'z hq'z]
      by_cases hx : x1 = x2
      · by_cases hy : y1 = y2
        · have hc1 : (jacAddCore P Q).2.1 = 0 ∧ (jacAddCore P Q).2.2 = 0 :=
            ⟨hH1.mpr hx, hR1.mpr hy⟩
          have hc2 : (jacAddCore P' Q').2.1 = 0 ∧ (jacAddCore P' Q').2.2 = 0 :=
            ⟨hH2.mpr hx, hR2.mpr hy⟩
          simp only [hc1, hc2, and_self, ↓reduceIte]
          exact jacEquiv_double hP
        · have hH0 : (jacAddCore P Q).2.1 = 0 := hH1.mpr hx
          have hH0' : (jacAddCore P' Q').2.1 = 0 := hH2.mpr hx
          have hRne : (jacAddCore P Q).2.2 ≠ 0 := fun h => hy (hR1.mp h)
          have hRne' : (jacAddCore P' Q').2.2 ≠ 0 := fun h => hy (hR2.mp h)
          simp only [hRne, hRne', and_false, ↓reduceIte]
          have hZ0 : ∀ A B : JacPt, (jacAddCore A B).2.1 = 0 → (jacAddCore A B).1.Z % p256 = 0 := by
            intro A B hH
            have hdef : (jacAddCore A B).1.Z = fpMul (fpMul A.Z B.Z) (jacAddCore A B).2.1 := rfl
            rw [hdef, hH]; unfold fpMul; simp
          exact Or.inl ⟨hZ0 P Q hH0, hZ0 P' Q' hH0'⟩
      · have hHne : (jacAddCore P Q).2.1 ≠ 0 := fun h => hx (hH1.mp h)
        have hHne' : (jacAddCore P' Q').2.1 ≠ 0 := fun h => hx (hH2.mp h)
        simp only [hHne, hHne', false_and, ↓reduceIte]
        have hx1_lt : x1 < p256 := fpMul_lt _ _
        have hx2_lt : x2 < p256 := fpMul_lt _ _
        have hP_eq : JacEquiv P ⟨x1, y1, 1⟩ := by
          have := jacNorm_equiv P; simpa [hpz, x1, y1] using this
        have hP'_eq : JacEquiv P' ⟨x1, y1, 1⟩ := by
          have := jacNorm_equiv P'; simpa [hp'z, ← haffP, x1, y1] using this
        have hQ_eq : JacEquiv Q ⟨x2, y2, 1⟩ := by
          have := jacNorm_equiv Q; simpa [hqz, x2, y2] using this
        have hQ'_eq : JacEquiv Q' ⟨x2, y2, 1⟩ := by
          have := jacNorm_equiv Q'; simpa [hq'z, ← haffQ, x2, y2] using this
        obtain ⟨hPX, hPY⟩ := jacEquiv_rep_int hP_eq
        obtain ⟨hP'X, hP'Y⟩ := jacEquiv_rep_int hP'_eq
        obtain ⟨hQX, hQY⟩ := jacEquiv_rep_int hQ_eq
        obtain ⟨hQ'X, hQ'Y⟩ := jacEquiv_rep_int hQ'_eq
        let dx := fpSub x2 x1
        have hdx_ne : dx ≠ 0 := fun h => hx ((fpSub_eq_zero_iff hx2_lt hx1_lt).mp h).symm
        have hdx_lt : dx < p256 := fpSub_lt _ _
        have hdx_inv : fpMul (fpInv dx) dx = 1 := fpInv_mul_self (by omega) hdx_lt
        have hdx_I : (dx : Int) % (p256 : Int) = ((x2 : Int) - x1) % (p256 : Int) := by
          have := fpSub_eq_int_mod hx2_lt hx1_lt
          rw [← this, Int.emod_eq_of_lt (by omega) (by omega)]
        let lam : Int := ((((y2 : Int) - y1) % (p256 : Int)) * (fpInv dx : Int)) % (p256 : Int)
        have hlam :
            (((x2 : Int) - x1) * lam) % (p256 : Int) = ((y2 : Int) - y1) % (p256 : Int) := by
          have hdx_eq : (((x2 : Int) - x1) * (fpInv dx : Int)) % (p256 : Int) = 1 := by
            have hcast : ((fpInv dx * dx) % p256 : Nat) = 1 := hdx_inv
            have hI : ((fpInv dx : Int) * (dx : Int)) % (p256 : Int) = 1 := by
              have := congrArg (fun n : Nat => (n : Int)) hcast
              simpa [Int.natCast_emod, Int.natCast_mul] using this
            rw [Int.mul_emod, ← hdx_I, ← Int.mul_emod, Int.mul_comm]; exact hI
          calc (((x2 : Int) - x1) * lam) % (p256 : Int)
              = ((((x2 : Int) - x1) * (fpInv dx : Int)) % (p256 : Int) *
                  (((y2 : Int) - y1) % (p256 : Int))) % (p256 : Int) := by
                  dsimp only [lam]; rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
                  rw [show ((x2 : Int) - x1) * (((y2 : Int) - y1) % (p256 : Int) *
                      (fpInv dx : Int)) =
                      ((x2 : Int) - x1) * (fpInv dx : Int) *
                      (((y2 : Int) - y1) % (p256 : Int)) by ac_rfl,
                    Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
            _ = ((y2 : Int) - y1) % (p256 : Int) := by rw [hdx_eq, Int.one_mul, Int.emod_emod]
        obtain ⟨hZ, hX, hY⟩ := jacAddCore_affine P Q x1 y1 x2 y2 lam hPX hPY hQX hQY hlam
        obtain ⟨hZ', hX', hY'⟩ := jacAddCore_affine P' Q' x1 y1 x2 y2 lam hP'X hP'Y hQ'X hQ'Y hlam
        have hdx_I_ne : ((x2 : Int) - x1) % (p256 : Int) ≠ 0 := by
          rw [← hdx_I, Int.emod_eq_of_lt (by omega) (by omega)]; omega
        have hnz : ∀ A B : JacPt, A.Z % p256 ≠ 0 → B.Z % p256 ≠ 0 →
            ((jacAddCore A B).1.Z : Int) % (p256 : Int) =
              (((x2 : Int) - x1) * A.Z * A.Z * A.Z * B.Z * B.Z * B.Z) % (p256 : Int) →
            (jacAddCore A B).1.Z % p256 ≠ 0 := by
          intro A B hAz hBz hRZ h0
          have hI : (((x2 : Int) - x1) * A.Z * A.Z * A.Z * B.Z * B.Z * B.Z) % (p256 : Int) = 0 := by
            rw [← hRZ, ← Int.natCast_emod, h0]; rfl
          have hAI : (A.Z : Int) % (p256 : Int) ≠ 0 := fun h => by
            rw [← Int.natCast_emod] at h; exact hAz (Int.ofNat.inj h)
          have hBI : (B.Z : Int) % (p256 : Int) ≠ 0 := fun h => by
            rw [← Int.natCast_emod] at h; exact hBz (Int.ofNat.inj h)
          rcases int_mul_mod_zero_prime hI with h1 | h2
          · rcases int_mul_mod_zero_prime h1 with h1 | h2
            · rcases int_mul_mod_zero_prime h1 with h1 | h2
              · rcases int_mul_mod_zero_prime h1 with h1 | h2
                · rcases int_mul_mod_zero_prime h1 with h1 | h2
                  · rcases int_mul_mod_zero_prime h1 with h1 | h2
                    · exact hdx_I_ne h1
                    · exact hAI h2
                  · exact hAI h2
                · exact hAI h2
              · exact hBI h2
            · exact hBI h2
          · exact hBI h2
        exact jacEquiv_of_int_rep (lam * lam - x1 - x2)
          (lam * (x1 - (lam * lam - x1 - x2)) - y1)
          (hnz P Q hpz hqz hZ) (hnz P' Q' hp'z hq'z hZ') hX hY hX' hY'

/-! ## 5. Big-Endian Byte Codecs & Canonical ASN.1 DER Bijection -/

private theorem ecdsaBeToNat_foldl_shift (bs : List UInt8) (init : Nat) :
    bs.foldl (fun acc b => acc * 256 + b.toNat) init =
      init * 256 ^ bs.length + ecdsaBeToNat bs := by
  induction bs generalizing init with
  | nil => simp [ecdsaBeToNat]
  | cons b tl ih =>
    simp only [ecdsaBeToNat, List.foldl_cons, List.length_cons, Nat.zero_mul, Nat.zero_add]
    rw [ih (init * 256 + b.toNat), ih b.toNat]
    rw [Nat.pow_succ', ← Nat.mul_assoc, Nat.add_mul, Nat.add_assoc]

public theorem ecdsaBeToNat_cons (b : UInt8) (tl : List UInt8) :
    ecdsaBeToNat (b :: tl) = b.toNat * 256 ^ tl.length + ecdsaBeToNat tl := by
  unfold ecdsaBeToNat
  simp only [List.foldl_cons, Nat.zero_mul, Nat.zero_add]
  exact ecdsaBeToNat_foldl_shift tl b.toNat

public theorem ecdsaBeToNat_append (a b : List UInt8) :
    ecdsaBeToNat (a ++ b) = ecdsaBeToNat a * 256 ^ b.length + ecdsaBeToNat b := by
  unfold ecdsaBeToNat
  rw [List.foldl_append]
  exact ecdsaBeToNat_foldl_shift b _

public theorem ecdsaBeToNat_replicate_zero (k : Nat) :
    ecdsaBeToNat (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, ecdsaBeToNat_cons, ih]
    simp

public theorem ecdsaBeToNat_lt (bs : List UInt8) : ecdsaBeToNat bs < 256 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b tl ih =>
    rw [ecdsaBeToNat_cons, List.length_cons, Nat.pow_succ']
    have hb : b.toNat < 256 := b.toNat_lt
    have hmul : b.toNat * 256 ^ tl.length + 256 ^ tl.length ≤ 256 * 256 ^ tl.length := by
      have : (b.toNat + 1) * 256 ^ tl.length ≤ 256 * 256 ^ tl.length :=
        Nat.mul_le_mul_right _ (by omega)
      rwa [Nat.add_mul, Nat.one_mul] at this
    omega

private theorem ecdsaNatToBeAux_length (k n : Nat) (acc : List UInt8) :
    (ecdsaNatToBeAux k n acc).length = k + acc.length := by
  induction k generalizing n acc with
  | zero => simp [ecdsaNatToBeAux]
  | succ k ih =>
    simp only [ecdsaNatToBeAux, ih, List.length_cons]
    omega

public theorem ecdsaNatToBe32_length (n : Nat) : (ecdsaNatToBe32 n).length = 32 := by
  simp [ecdsaNatToBe32, ecdsaNatToBeAux_length]

private theorem uint8_ofNat_toNat (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
  change (BitVec.ofNat 8 n).toNat = n % 256
  simp

private theorem list_split_last {α : Type} : ∀ (l : List α), l ≠ [] →
    ∃ pfx last, l = pfx ++ [last] ∧ pfx.length + 1 = l.length
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl, rfl⟩
  | x :: y :: tl, _ => by
    obtain ⟨pfx, last, hsplit, hlen⟩ := list_split_last (y :: tl) (List.cons_ne_nil y tl)
    refine ⟨x :: pfx, last, ?_, ?_⟩
    · rw [List.cons_append, ← hsplit]
    · simp only [List.length_cons] at hlen ⊢; omega

private theorem uint8_ext {a b : UInt8} (h : a.toNat = b.toNat) : a = b := by
  rw [← @UInt8.ofNat_toNat a, ← @UInt8.ofNat_toNat b, h]

private theorem ecdsaBeToNat_natToBeAux (k n : Nat) (acc : List UInt8) :
    ecdsaBeToNat (ecdsaNatToBeAux k n acc) =
      (n % 256 ^ k) * 256 ^ acc.length + ecdsaBeToNat acc := by
  induction k generalizing n acc with
  | zero => simp [ecdsaNatToBeAux, Nat.mod_one]
  | succ k ih =>
    simp only [ecdsaNatToBeAux]
    rw [ih (n / 256) (UInt8.ofNat (n % 256) :: acc), List.length_cons, ecdsaBeToNat_cons]
    have hbyte : (UInt8.ofNat (n % 256)).toNat = n % 256 := by
      rw [uint8_ofNat_toNat]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
    rw [hbyte, Nat.pow_succ', ← Nat.mul_assoc, ← Nat.add_assoc, ← Nat.add_mul]
    congr 2
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ k) 256, Nat.mul_comm (n / 256 % 256 ^ k) 256]
    have hdm := Nat.div_add_mod n 256
    have h1 := Nat.div_add_mod (n / 256) (256 ^ k)
    have h2 : n = (256 * 256 ^ k) * (n / 256 / 256 ^ k) +
        (256 * (n / 256 % 256 ^ k) + n % 256) := by
      calc n = 256 * (n / 256) + n % 256 := hdm.symm
        _ = 256 * (256 ^ k * (n / 256 / 256 ^ k) + n / 256 % 256 ^ k) + n % 256 := by rw [h1]
        _ = (256 * 256 ^ k) * (n / 256 / 256 ^ k) +
              (256 * (n / 256 % 256 ^ k) + n % 256) := by
            rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    have hlt : 256 * (n / 256 % 256 ^ k) + n % 256 < 256 * 256 ^ k := by
      have hm1 : n / 256 % 256 ^ k < 256 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hm2 : n % 256 < 256 := Nat.mod_lt _ (by decide)
      omega
    have hmod_eq : n % (256 * 256 ^ k) = 256 * (n / 256 % 256 ^ k) + n % 256 := by
      calc n % (256 * 256 ^ k)
          = ((256 * 256 ^ k) * (n / 256 / 256 ^ k) +
              (256 * (n / 256 % 256 ^ k) + n % 256)) % (256 * 256 ^ k) :=
            congrArg (· % (256 * 256 ^ k)) h2
        _ = 256 * (n / 256 % 256 ^ k) + n % 256 := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    exact hmod_eq.symm

public theorem ecdsaBeToNat_natToBe32 (n : Nat) :
    ecdsaBeToNat (ecdsaNatToBe32 n) = n % 2 ^ 256 := by
  unfold ecdsaNatToBe32
  rw [ecdsaBeToNat_natToBeAux]
  simp [show (256 : Nat) ^ 32 = 2 ^ 256 from by decide, ecdsaBeToNat]

private theorem ecdsaNatToBeAux_beToNat (k : Nat) (bs acc : List UInt8) (hk : bs.length = k) :
    ecdsaNatToBeAux k (ecdsaBeToNat bs) acc = bs ++ acc := by
  induction k generalizing bs acc with
  | zero =>
    cases bs with
    | nil => rfl
    | cons _ _ => simp at hk
  | succ k ih =>
    have hne : bs ≠ [] := by intro h; subst h; simp at hk
    obtain ⟨pfx, last, hsplit, hpfx_l⟩ := list_split_last bs hne
    have hpfx_len : pfx.length = k := by omega
    have hbe : ecdsaBeToNat bs = ecdsaBeToNat pfx * 256 + last.toNat := by
      rw [hsplit, ecdsaBeToNat_append]; simp [ecdsaBeToNat]
    have hdiv : ecdsaBeToNat bs / 256 = ecdsaBeToNat pfx := by
      rw [hbe]; have := last.toNat_lt; omega
    have hmod : ecdsaBeToNat bs % 256 = last.toNat := by
      rw [hbe]; have := last.toNat_lt; omega
    simp only [ecdsaNatToBeAux, hdiv, hmod, UInt8.ofNat_toNat]
    rw [ih pfx (last :: acc) hpfx_len, hsplit]
    simp

public theorem ecdsaNatToBe32_beToNat {bs : List UInt8} (h : bs.length = 32) :
    ecdsaNatToBe32 (ecdsaBeToNat bs) = bs := by
  have := ecdsaNatToBeAux_beToNat 32 bs [] h
  simpa [ecdsaNatToBe32] using this

private theorem stripLeadingZeros_cons_ne {b b2 : UInt8} {tl2 : List UInt8} (hb : b ≠ 0) :
    stripLeadingZeros (b :: b2 :: tl2) = b :: b2 :: tl2 := by
  unfold stripLeadingZeros
  split
  · rename_i h; cases h
  · rename_i h; cases h
  · rename_i h; injection h with h0; exact absurd h0 hb
  · rfl

private theorem stripLeadingZeros_ne_nil (bs : List UInt8) : stripLeadingZeros bs ≠ [] := by
  induction bs with
  | nil => decide
  | cons b tl ih =>
    cases tl with
    | nil => simp [stripLeadingZeros]
    | cons b2 tl2 =>
      by_cases hb : b = 0
      · subst hb; simpa [stripLeadingZeros] using ih
      · rw [stripLeadingZeros_cons_ne hb]; exact List.cons_ne_nil _ _

private theorem stripLeadingZeros_length_le {bs : List UInt8} (h : bs ≠ []) :
    (stripLeadingZeros bs).length ≤ bs.length := by
  induction bs with
  | nil => exact absurd rfl h
  | cons b tl ih =>
    cases tl with
    | nil => simp [stripLeadingZeros]
    | cons b2 tl2 =>
      by_cases hb : b = 0
      · subst hb
        have := ih (List.cons_ne_nil b2 tl2)
        simp only [stripLeadingZeros, List.length_cons] at this ⊢; omega
      · rw [stripLeadingZeros_cons_ne hb]; exact Nat.le_refl _

private theorem stripLeadingZeros_beToNat (bs : List UInt8) :
    ecdsaBeToNat (stripLeadingZeros bs) = ecdsaBeToNat bs := by
  induction bs with
  | nil => decide
  | cons b tl ih =>
    cases tl with
    | nil => simp [stripLeadingZeros]
    | cons b2 tl2 =>
      by_cases hb : b = 0
      · subst hb
        rw [show stripLeadingZeros (0 :: b2 :: tl2) = stripLeadingZeros (b2 :: tl2) from rfl, ih,
          ecdsaBeToNat_cons 0 (b2 :: tl2), show (0 : UInt8).toNat = 0 from rfl,
          Nat.zero_mul, Nat.zero_add]
      · rw [stripLeadingZeros_cons_ne hb]

private theorem stripLeadingZeros_head_ne_zero {bs : List UInt8} (hpos : 0 < ecdsaBeToNat bs) :
    ∃ b tl, stripLeadingZeros bs = b :: tl ∧ b ≠ 0 := by
  induction bs with
  | nil => simp [ecdsaBeToNat] at hpos
  | cons b tl ih =>
    cases tl with
    | nil =>
      refine ⟨b, [], rfl, ?_⟩
      intro hb; subst hb; simp [ecdsaBeToNat] at hpos
    | cons b2 tl2 =>
      by_cases hb : b = 0
      · subst hb
        rw [ecdsaBeToNat_cons, show (0 : UInt8).toNat = 0 from rfl, Nat.zero_mul,
          Nat.zero_add] at hpos
        exact ih hpos
      · exact ⟨b, b2 :: tl2, stripLeadingZeros_cons_ne hb, hb⟩

private theorem stripLeadingZeros_pad_eq (bs : List UInt8) (hpos : 0 < ecdsaBeToNat bs) :
    List.replicate (bs.length - (stripLeadingZeros bs).length) 0 ++ stripLeadingZeros bs = bs := by
  induction bs with
  | nil => simp [ecdsaBeToNat] at hpos
  | cons b tl ih =>
    cases tl with
    | nil => simp [stripLeadingZeros]
    | cons b2 tl2 =>
      by_cases hb : b = 0
      · subst hb
        rw [ecdsaBeToNat_cons] at hpos; simp at hpos
        have hle := stripLeadingZeros_length_le (List.cons_ne_nil b2 tl2)
        have hrec := ih hpos
        change List.replicate ((b2 :: tl2).length + 1 - (stripLeadingZeros (b2 :: tl2)).length) 0 ++
          stripLeadingZeros (b2 :: tl2) = 0 :: b2 :: tl2
        rw [show (b2 :: tl2).length + 1 - (stripLeadingZeros (b2 :: tl2)).length =
            ((b2 :: tl2).length - (stripLeadingZeros (b2 :: tl2)).length) + 1 by omega,
          List.replicate_succ, List.cons_append, hrec]
      · rw [stripLeadingZeros_cons_ne hb]; simp

private theorem stripLeadingZeros_replicate_zero (k : Nat) (b : UInt8) (tl : List UInt8)
    (hb : b ≠ 0) :
    stripLeadingZeros (List.replicate k 0 ++ b :: tl) = b :: tl := by
  induction k with
  | zero =>
    cases tl with
    | nil => rfl
    | cons b2 tl2 => exact stripLeadingZeros_cons_ne hb
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    have hne : List.replicate k 0 ++ b :: tl ≠ [] := by simp
    cases h : List.replicate k 0 ++ b :: tl with
    | nil => exact absurd h hne
    | cons x xs =>
      change stripLeadingZeros (x :: xs) = b :: tl
      rw [← h]; exact ih

private theorem ecdsaDerParseInt32_cons (len0 : UInt8) (rest : List UInt8) :
    ecdsaDerParseInt32 (0x02 :: len0 :: rest) =
      let ilen := len0.toNat
      if ilen == 0 || ilen ≥ 0x80 || ilen > 33 || rest.length < ilen then none
      else
        let val := rest.take ilen
        let rem := rest.drop ilen
        match val with
        | [] => none
        | [0x00] => none
        | b0 :: tl =>
          if (b0 &&& 0x80) != 0 then none
          else if b0 == 0x00 then
            match tl with
            | b1 :: _ =>
              if (b1 &&& 0x80) == 0 || tl.length > 32 then none
              else some (List.replicate (32 - tl.length) 0 ++ tl, rem)
            | [] => none
          else if val.length > 32 then none
          else some (List.replicate (32 - val.length) 0 ++ val, rem) := rfl

private theorem ecdsaDerParseInt32_ne_tag {t : UInt8} (ht : t ≠ 0x02) (bs : List UInt8) :
    ecdsaDerParseInt32 (t :: bs) = none := by
  unfold ecdsaDerParseInt32
  split
  · rename_i h; exact absurd (by injection h) ht
  · rfl

private theorem ecdsaDerParseInt32_encode (be32 rest : List UInt8)
    (hlen : be32.length = 32) (hpos : 0 < ecdsaBeToNat be32) :
    ecdsaDerParseInt32 (ecdsaDerEncodeInt32 be32 ++ rest) = some (be32, rest) := by
  obtain ⟨b0, tl, hmag, hb0_ne⟩ := stripLeadingZeros_head_ne_zero hpos
  have hle : (b0 :: tl).length ≤ 32 := by
    rw [← hmag, ← hlen]; exact stripLeadingZeros_length_le (by intro h; subst h; simp at hlen)
  have hpad : List.replicate (32 - (b0 :: tl).length) 0 ++ (b0 :: tl) = be32 := by
    rw [← hmag, ← hlen]; exact stripLeadingZeros_pad_eq be32 hpos
  unfold ecdsaDerEncodeInt32
  rw [hmag]
  dsimp only
  by_cases hhi : (b0 &&& 0x80) != 0
  · simp only [hhi, ↓reduceIte, List.cons_append]
    rw [show 0x00 :: b0 :: (tl ++ rest) = (0x00 :: b0 :: tl) ++ rest from rfl,
      ecdsaDerParseInt32_cons]
    have hblen : (0x00 :: b0 :: tl).length = (b0 :: tl).length + 1 := rfl
    have hlen_u8 : (UInt8.ofNat (0x00 :: b0 :: tl).length).toNat = (b0 :: tl).length + 1 := by
      rw [uint8_ofNat_toNat, hblen]; simp only [List.length_cons] at hle ⊢; omega
    have hge : ((0x00 :: b0 :: tl) ++ rest).length ≥ (b0 :: tl).length + 1 := by simp
    have htake : ((0x00 :: b0 :: tl) ++ rest).take ((b0 :: tl).length + 1) = 0x00 :: b0 :: tl := by
      rw [← hblen, List.take_left]
    have hdrop : ((0x00 :: b0 :: tl) ++ rest).drop ((b0 :: tl).length + 1) = rest := by
      rw [← hblen, List.drop_left]
    have hcond : (((b0 :: tl).length + 1 == 0) || decide ((b0 :: tl).length + 1 ≥ 0x80) ||
        decide ((b0 :: tl).length + 1 > 33) ||
        decide (((0x00 :: b0 :: tl) ++ rest).length < (b0 :: tl).length + 1)) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
      refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    dsimp only
    rw [hlen_u8, hcond]
    simp only [Bool.false_eq_true, ↓reduceIte, htake, hdrop]
    have hb0_hi : (b0 &&& 0x80 == 0) = false := by
      simp only [bne_iff_ne, ne_eq] at hhi; exact beq_eq_false_iff_ne.mpr hhi
    have hcond2 : ((b0 &&& 0x80 == 0) || decide ((b0 :: tl).length > 32)) = false := by
      simp only [Bool.or_eq_false_iff, hb0_hi, decide_eq_false_iff_not]
      exact ⟨trivial, by omega⟩
    simp only [show ((0x00 : UInt8) &&& 0x80 != 0) = false from by decide,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hcond2, hpad]
  · simp only [hhi, Bool.false_eq_true, ↓reduceIte, List.cons_append]
    rw [show b0 :: (tl ++ rest) = (b0 :: tl) ++ rest from rfl, ecdsaDerParseInt32_cons]
    have hlen_u8 : (UInt8.ofNat (b0 :: tl).length).toNat = (b0 :: tl).length := by
      rw [uint8_ofNat_toNat]; simp only [List.length_cons] at hle ⊢; omega
    have htake : ((b0 :: tl) ++ rest).take (b0 :: tl).length = b0 :: tl := List.take_left
    have hdrop : ((b0 :: tl) ++ rest).drop (b0 :: tl).length = rest := List.drop_left
    have hcond : (((b0 :: tl).length == 0) || decide ((b0 :: tl).length ≥ 0x80) ||
        decide ((b0 :: tl).length > 33) ||
        decide (((b0 :: tl) ++ rest).length < (b0 :: tl).length)) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not,
        List.length_cons, List.length_append]
      simp only [List.length_cons] at hle
      refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    dsimp only
    rw [hlen_u8, hcond]
    simp only [Bool.false_eq_true, ↓reduceIte, htake, hdrop]
    have hb0_eq0 : (b0 == 0x00) = false := beq_eq_false_iff_ne.mpr hb0_ne
    have hle_gt : ¬((b0 :: tl).length > 32) := by omega
    cases tl with
    | nil =>
      split
      · rename_i heq; cases heq
      · rename_i heq; injection heq with h0; exact absurd h0 hb0_ne
      · rename_i _ _ _ heq
        injection heq with h1 h2; subst h1; subst h2
        simp only [hhi, hb0_eq0, hle_gt, Bool.false_eq_true, ↓reduceIte, hpad]
    | cons b1 tl1 =>
      simp only [hhi, hb0_eq0, hle_gt, Bool.false_eq_true, ↓reduceIte, hpad]

private theorem ecdsaDerEncodeInt32_parse {bs be32 rest : List UInt8}
    (h : ecdsaDerParseInt32 bs = some (be32, rest)) :
    bs = ecdsaDerEncodeInt32 be32 ++ rest ∧ be32.length = 32 ∧ 0 < ecdsaBeToNat be32 := by
  cases bs with
  | nil => simp [ecdsaDerParseInt32] at h
  | cons tag bs1 =>
    by_cases htag : tag = 0x02
    · subst htag
      cases bs1 with
      | nil => simp [ecdsaDerParseInt32] at h
      | cons len0 bs2 =>
        rw [ecdsaDerParseInt32_cons] at h
        dsimp only at h
        split at h
        · simp at h
        · rename_i hok
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hok
          obtain ⟨⟨⟨hlen_ne0, hlen_lt80⟩, hlen_le33⟩, hbs2_ge⟩ := hok
          have hlen_le : len0.toNat ≤ bs2.length := by omega
          have hsplit : bs2 = bs2.take len0.toNat ++ bs2.drop len0.toNat :=
            (List.take_append_drop len0.toNat bs2).symm
          have hval_len : (bs2.take len0.toNat).length = len0.toNat :=
            List.length_take_of_le hlen_le
          cases hval : bs2.take len0.toNat with
          | nil => rw [hval] at h; simp at h
          | cons b0 tl =>
            rw [hval] at h hval_len
            cases tl with
            | nil =>
              by_cases hb0 : b0 = 0x00
              · subst hb0; simp at h
              · split at h
                · rename_i heq; cases heq
                · rename_i heq; injection heq with h0; exact absurd h0 hb0
                · rename_i _ _ _ heq
                  injection heq with h1 h2; subst h1; subst h2
                  by_cases hhi : (b0 &&& 0x80) != 0
                  · simp [hhi] at h
                  · simp only [hhi, Bool.false_eq_true, ↓reduceIte, beq_eq_false_iff_ne.mpr hb0,
                      List.length_singleton, show ¬(1 > 32) by omega, Option.some.injEq,
                      Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    have hmag : stripLeadingZeros (List.replicate 31 0 ++ [b0]) = [b0] :=
                      stripLeadingZeros_replicate_zero 31 b0 [] hb0
                    refine ⟨?_, by simp, ?_⟩
                    · unfold ecdsaDerEncodeInt32
                      rw [hmag]; simp only [hhi, Bool.false_eq_true, ↓reduceIte, List.cons_append]
                      have hl1 : len0 = UInt8.ofNat 1 :=
                        uint8_ext (by rw [← hval_len]; rfl)
                      rw [hl1, hsplit, hval]; rfl
                    · rw [ecdsaBeToNat_append, ecdsaBeToNat_replicate_zero, Nat.zero_mul,
                        Nat.zero_add, ecdsaBeToNat_cons]
                      have hne : b0.toNat ≠ 0 := fun hz => hb0 (uint8_ext hz)
                      simp only [List.length_nil, Nat.pow_zero, Nat.mul_one, ecdsaBeToNat,
                        List.foldl_nil, Nat.add_zero]
                      omega
            | cons b1 tl1 =>
              by_cases hhi : (b0 &&& 0x80) != 0
              · simp [hhi] at h
              · simp only [hhi, Bool.false_eq_true, ↓reduceIte] at h
                by_cases hb0 : b0 = 0x00
                · subst hb0
                  simp only [beq_self_eq_true, ↓reduceIte] at h
                  split at h
                  · simp at h
                  · rename_i hok2
                    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hok2
                    obtain ⟨hb1_hi, htl_le32⟩ := hok2
                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    have hb1_ne0 : b1 ≠ 0 := by
                      intro hz; subst hz; exact hb1_hi (by decide)
                    have hmag : stripLeadingZeros
                        (List.replicate (32 - (b1 :: tl1).length) 0 ++ b1 :: tl1) = b1 :: tl1 :=
                      stripLeadingZeros_replicate_zero _ b1 tl1 hb1_ne0
                    refine ⟨?_, by simp only [List.length_append, List.length_replicate,
                        List.length_cons] at htl_le32 ⊢; omega, ?_⟩
                    · unfold ecdsaDerEncodeInt32
                      rw [hmag]
                      have hb1_hi' : (b1 &&& 0x80 != 0) = true := bne_iff_ne.mpr hb1_hi
                      simp only [hb1_hi', ↓reduceIte, List.cons_append]
                      have hl : len0 = UInt8.ofNat (0x00 :: b1 :: tl1).length :=
                        uint8_ext (by
                          rw [uint8_ofNat_toNat, hval_len, Nat.mod_eq_of_lt (by omega)])
                      have hbs : bs2 = (0x00 :: b1 :: tl1) ++ bs2.drop len0.toNat := by
                        rw [← hval]; exact hsplit
                      exact congr (congrArg List.cons rfl) (congr (congrArg List.cons hl) hbs)
                    · rw [ecdsaBeToNat_append, ecdsaBeToNat_replicate_zero, Nat.zero_mul,
                        Nat.zero_add, ecdsaBeToNat_cons]
                      have hne : b1.toNat ≠ 0 := fun hz => hb1_ne0 (uint8_ext hz)
                      have hpow : 0 < 256 ^ tl1.length := Nat.pow_pos (by decide)
                      exact Nat.add_pos_left (Nat.mul_pos (by omega) hpow) _
                · simp only [beq_eq_false_iff_ne.mpr hb0, Bool.false_eq_true, ↓reduceIte] at h
                  split at h
                  · simp at h
                  · rename_i hle32
                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    have hmag : stripLeadingZeros
                        (List.replicate (32 - (b0 :: b1 :: tl1).length) 0 ++ b0 :: b1 :: tl1) =
                          b0 :: b1 :: tl1 :=
                      stripLeadingZeros_replicate_zero _ b0 (b1 :: tl1) hb0
                    refine ⟨?_, by simp only [List.length_append, List.length_replicate,
                        List.length_cons] at hle32 ⊢; omega, ?_⟩
                    · unfold ecdsaDerEncodeInt32
                      rw [hmag]; simp only [hhi, Bool.false_eq_true, ↓reduceIte, List.cons_append]
                      have hl : len0 = UInt8.ofNat (b0 :: b1 :: tl1).length :=
                        uint8_ext (by
                          rw [uint8_ofNat_toNat, hval_len, Nat.mod_eq_of_lt (by omega)])
                      have hbs : bs2 = (b0 :: b1 :: tl1) ++ bs2.drop len0.toNat := by
                        rw [← hval]; exact hsplit
                      exact congr (congrArg List.cons rfl) (congr (congrArg List.cons hl) hbs)
                    · rw [ecdsaBeToNat_append, ecdsaBeToNat_replicate_zero, Nat.zero_mul,
                        Nat.zero_add, ecdsaBeToNat_cons]
                      have hne : b0.toNat ≠ 0 := fun hz => hb0 (uint8_ext hz)
                      have hpow : 0 < 256 ^ (b1 :: tl1).length := Nat.pow_pos (by decide)
                      exact Nat.add_pos_left (Nat.mul_pos (by omega) hpow) _
    · rw [ecdsaDerParseInt32_ne_tag htag] at h; simp at h

private theorem ecdsaDerEncodeInt32_length_bounds {be32 : List UInt8} (h : be32.length = 32) :
    3 ≤ (ecdsaDerEncodeInt32 be32).length ∧ (ecdsaDerEncodeInt32 be32).length ≤ 35 := by
  have hle := stripLeadingZeros_length_le (bs := be32) (by intro he; subst he; simp at h)
  have hne := stripLeadingZeros_ne_nil be32
  unfold ecdsaDerEncodeInt32
  cases hmag : stripLeadingZeros be32 with
  | nil => exact absurd hmag hne
  | cons b0 tl =>
    rw [hmag] at hle
    dsimp only
    split <;> simp only [List.length_cons] at hle ⊢ <;> omega

private theorem ecdsaDerDecodeSig_cons (slen : UInt8) (body : List UInt8) :
    ecdsaDerDecodeSig (0x30 :: slen :: body) =
      if (0x30 :: slen :: body).length < 8 ||
          (0x30 :: slen :: body).length > ecdsaP256MaxDerLen then none
      else if slen.toNat ≥ 0x80 || body.length != slen.toNat then none
      else match ecdsaDerParseInt32 body with
      | none => none
      | some (rBe32, afterR) =>
        match ecdsaDerParseInt32 afterR with
        | some (sBe32, []) =>
          if ordScalarValid (ecdsaBeToNat rBe32) && ordScalarValid (ecdsaBeToNat sBe32) then
            some (rBe32 ++ sBe32)
          else none
        | _ => none := rfl

private theorem ecdsaDerDecodeSig_ne_tag {t : UInt8} (ht : t ≠ 0x30) (bs : List UInt8) :
    ecdsaDerDecodeSig (t :: bs) = none := by
  unfold ecdsaDerDecodeSig
  split
  · rfl
  · split
    · rename_i h; exact absurd (by injection h) ht
    · rfl

/-- Left inverse of canonical DER `ECDSA_SIG` encoding (`ecdsa_asn1.cc:124-131`):
decoding any valid encoded signature recovers the exact 64-byte `BE32(r) || BE32(s)`. -/
public theorem ecdsaDerDecodeSig_encode {rs64 der : List UInt8}
    (h : ecdsaDerEncodeSig rs64 = some der) :
    ecdsaDerDecodeSig der = some rs64 := by
  unfold ecdsaDerEncodeSig at h
  split at h
  · simp at h
  · rename_i hlen
    have hlen64 : rs64.length = 64 := by simpa using hlen
    dsimp only at h
    split at h
    · simp at h
    · rename_i hval
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hval
      obtain ⟨hrv, hsv⟩ := hval
      simp only [Option.some.injEq] at h
      subst h
      have hrt : (rs64.take 32).length = 32 := by simp [hlen64]
      have hst : (rs64.drop 32).length = 32 := by simp [hlen64]
      have hrpos : 0 < ecdsaBeToNat (rs64.take 32) := by
        unfold ordScalarValid at hrv; simp at hrv; omega
      have hspos : 0 < ecdsaBeToNat (rs64.drop 32) := by
        unfold ordScalarValid at hsv; simp at hsv; omega
      have hrb := ecdsaDerEncodeInt32_length_bounds hrt
      have hsb := ecdsaDerEncodeInt32_length_bounds hst
      let body := ecdsaDerEncodeInt32 (rs64.take 32) ++ ecdsaDerEncodeInt32 (rs64.drop 32)
      have hblen : 6 ≤ body.length ∧ body.length ≤ 70 := by
        simp only [body, List.length_append]; omega
      have hslen : (UInt8.ofNat body.length).toNat = body.length := by
        rw [uint8_ofNat_toNat]; exact Nat.mod_eq_of_lt (by omega)
      rw [ecdsaDerDecodeSig_cons]
      have houter : (decide ((0x30 :: UInt8.ofNat body.length :: body).length < 8) ||
          decide ((0x30 :: UInt8.ofNat body.length :: body).length > ecdsaP256MaxDerLen)) =
          false := by
        rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        simp only [List.length_cons]
        change ¬(body.length + 1 + 1 < 8) ∧ ¬(body.length + 1 + 1 > 72)
        have h1 : 6 ≤ body.length := hblen.1
        have h2 : body.length ≤ 70 := hblen.2
        omega
      rw [houter]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hmid : (decide ((UInt8.ofNat body.length).toNat ≥ 0x80) ||
          (body.length != (UInt8.ofNat body.length).toNat)) = false := by
        rw [hslen]; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]
        exact ⟨by omega, trivial⟩
      rw [hmid]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hp1 := ecdsaDerParseInt32_encode (rs64.take 32)
        (ecdsaDerEncodeInt32 (rs64.drop 32)) hrt hrpos
      have hp2 := ecdsaDerParseInt32_encode (rs64.drop 32) [] hst hspos
      simp only [List.append_nil] at hp2
      change (match ecdsaDerParseInt32 body with
        | none => none
        | some (rBe32, afterR) =>
          match ecdsaDerParseInt32 afterR with
          | some (sBe32, []) =>
            if ordScalarValid (ecdsaBeToNat rBe32) && ordScalarValid (ecdsaBeToNat sBe32)
            then some (rBe32 ++ sBe32) else none
          | _ => none) = some rs64
      rw [hp1]; dsimp only; rw [hp2]; dsimp only; rw [hrv, hsv]
      simp [List.take_append_drop]

/-- Right inverse (uniqueness / non-malleability!) of canonical DER `ECDSA_SIG` decoding:
any byte string accepted by `ecdsaDerDecodeSig` re-encodes to the exact same DER bytes. -/
public theorem ecdsaDerEncodeSig_decode {der rs64 : List UInt8}
    (h : ecdsaDerDecodeSig der = some rs64) :
    ecdsaDerEncodeSig rs64 = some der := by
  cases der with
  | nil => simp [ecdsaDerDecodeSig] at h
  | cons t0 d1 =>
    by_cases ht0 : t0 = 0x30
    · subst ht0
      cases d1 with
      | nil => simp [ecdsaDerDecodeSig] at h
      | cons slen body =>
        rw [ecdsaDerDecodeSig_cons] at h
        split at h
        · simp at h
        · split at h
          · simp at h
          · rename_i hlen_ok
            simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or] at hlen_ok
            have hslen_lt : slen.toNat < 0x80 := by omega
            have hbody_eq : body.length = slen.toNat := by omega
            cases hp1 : ecdsaDerParseInt32 body with
            | none => rw [hp1] at h; simp at h
            | some p1 =>
              rcases p1 with ⟨rBe, afterR⟩
              rw [hp1] at h; dsimp only at h
              cases hp2 : ecdsaDerParseInt32 afterR with
              | none => rw [hp2] at h; simp at h
              | some p2 =>
                rcases p2 with ⟨sBe, rem⟩
                rw [hp2] at h
                cases rem with
                | cons _ _ => simp at h
                | nil =>
                  dsimp only at h
                  split at h
                  · rename_i hval
                    simp only [Bool.and_eq_true] at hval
                    obtain ⟨hrv, hsv⟩ := hval
                    simp only [Option.some.injEq] at h
                    subst h
                    obtain ⟨hbody_def, hrlen, _⟩ := ecdsaDerEncodeInt32_parse hp1
                    obtain ⟨hafter_def, hslen, _⟩ := ecdsaDerEncodeInt32_parse hp2
                    simp only [List.append_nil] at hafter_def
                    rw [hafter_def] at hbody_def
                    unfold ecdsaDerEncodeSig
                    have h64 : (rBe ++ sBe).length = 64 := by simp [hrlen, hslen]
                    have htake : (rBe ++ sBe).take 32 = rBe := by rw [← hrlen, List.take_left]
                    have hdrop : (rBe ++ sBe).drop 32 = sBe := by rw [← hrlen, List.drop_left]
                    simp only [h64, bne_self_eq_false, ↓reduceIte, htake, hdrop, hrv, hsv,
                      Bool.not_true, Bool.or_self, Bool.false_eq_true, Option.some.injEq]
                    have hslen_u8 : UInt8.ofNat body.length = slen :=
                      uint8_ext (by
                        rw [uint8_ofNat_toNat, hbody_eq, Nat.mod_eq_of_lt (by omega)])
                    rw [← hbody_def, hslen_u8]
                  · simp at h
    · rw [ecdsaDerDecodeSig_ne_tag ht0] at h; simp at h

/-- Negative DER malleability tests (Wycheproof / RFC 5480 / BoringSSL `ecdsa_asn1.cc`). -/
public theorem der_reject_r0 :
    ecdsaDerDecodeSig [0x30, 0x06, 0x02, 0x01, 0x00, 0x02, 0x01, 0x01] = none := by decide

public theorem der_reject_neg :
    ecdsaDerDecodeSig [0x30, 0x06, 0x02, 0x01, 0x80, 0x02, 0x01, 0x01] = none := by decide

public theorem der_reject_redundant_zero :
    ecdsaDerDecodeSig [0x30, 0x07, 0x02, 0x02, 0x00, 0x01, 0x02, 0x01, 0x01] = none := by decide

public theorem der_reject_long_len :
    ecdsaDerDecodeSig [0x30, 0x81, 0x06, 0x02, 0x01, 0x01, 0x02, 0x01, 0x01] = none := by decide

public theorem der_reject_trailing :
    ecdsaDerDecodeSig [0x30, 0x06, 0x02, 0x01, 0x01, 0x02, 0x01, 0x01, 0x00] = none := by decide

public theorem der_reject_r_eq_n256 :
    ecdsaDerDecodeSig (0x30 :: 0x26 :: 0x02 :: 0x21 :: 0x00 :: ecdsaNatToBe32 n256 ++
      [0x02, 0x01, 0x01]) = none := by decide

/-! ## 6. ECDSA Algebraic Verify-of-Sign Soundness -/

/-- Core FIPS 186-4 ECDSA scalar identity modulo prime `n256`:
if `s = k⁻¹ * (e + d * r) mod n256` with `1 ≤ k, s < n256`, then
`(e * s⁻¹ + (r * s⁻¹) * d) mod n256 = k`. -/
public theorem ecdsa_sign_verify_scalar_eq {d k r e : Nat}
    (hk1 : 1 ≤ k) (hkn : k < n256)
    (hs1 : 1 ≤ ordMul (ordInvChain k) (ordAdd e (ordMul d r))) :
    let s := ordMul (ordInvChain k) (ordAdd e (ordMul d r))
    (ordMul e (ordInvChain s) + ordMul r (ordInvChain s) * d) % n256 = k := by
  intro s
  have hsn : s < n256 := Nat.mod_lt _ n256_pos
  have hkinv : ordMul (ordInvChain k) k = 1 := ordInvChain_mul_self hk1 hkn
  have hsinv : ordMul (ordInvChain s) s = 1 := ordInvChain_mul_self hs1 hsn
  have hks : (k * s) % n256 = (e + d * r) % n256 := by
    unfold s ordMul ordAdd at *
    calc (k * ((ordInvChain k * ((e + d * r % n256) % n256)) % n256)) % n256
        = ((ordInvChain k * k) * (e + d * r % n256)) % n256 := by
            simp only [Nat.mul_mod_mod]; congr 1; ac_rfl
      _ = ((ordInvChain k * k % n256) * (e + d * r % n256)) % n256 := by rw [← Nat.mod_mul_mod]
      _ = (e + d * r % n256) % n256 := by rw [hkinv, Nat.one_mul]
      _ = (e + d * r) % n256 := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  unfold ordMul at hsinv ⊢
  calc ((e * ordInvChain s % n256) + (r * ordInvChain s % n256) * d) % n256
      = ((e * ordInvChain s) + (r * ordInvChain s) * d) % n256 := by
          rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mul_mod, ← Nat.add_mod]
    _ = ((e + d * r) * ordInvChain s) % n256 := by
          congr 1; rw [Nat.add_mul]; congr 1; ac_rfl
    _ = (((e + d * r) % n256) * ordInvChain s) % n256 := by rw [Nat.mod_mul_mod]
    _ = (((k * s) % n256) * ordInvChain s) % n256 := by rw [← hks]
    _ = (k * (ordInvChain s * s)) % n256 := by
          rw [Nat.mod_mul_mod]; congr 1; ac_rfl
    _ = (k * (ordInvChain s * s % n256)) % n256 := by rw [← Nat.mul_mod_mod]
    _ = k % n256 := by rw [hsinv, Nat.mul_one]
    _ = k := Nat.mod_eq_of_lt hkn

/-- End-to-end ECDSA verify-of-sign soundness reduction: given any public key `Q = d * G`
satisfying the P-256 curve group homomorphism `u1 * G + u2 * Q ≈ ((u1 + u2 * d) % n256) * G`,
every signature returned by `ecdsaP256SignFixedWithNonce` is accepted by `ecdsaP256VerifyFixed`. -/
public theorem ecdsa_verify_of_sign_group_sound
    {privBe32 pubSec1 digest32 nonceBe32 rs64 : List UInt8} {qx qy : Nat}
    (hsign : ecdsaP256SignFixedWithNonce privBe32 digest32 nonceBe32 = some rs64)
    (hpub : ecdsaP256DecodePubSec1 pubSec1 = some (qx, qy))
    (hgrp : ∀ u1 u2,
      JacEquiv
        (jacAdd (ecdsaJacScalarMul u1 (ecdsaJacOfAff Gx Gy))
                (ecdsaJacScalarMul u2 (ecdsaJacOfAff qx qy)))
        (ecdsaJacScalarMul ((u1 + u2 * ecdsaBeToNat privBe32) % n256)
          (ecdsaJacOfAff Gx Gy))) :
    ecdsaP256VerifyFixed pubSec1 digest32 rs64 = true := by
  unfold ecdsaP256SignFixedWithNonce at hsign
  split at hsign
  · simp at hsign
  · rename_i hlens
    simp only [Bool.or_eq_true, bne_iff_ne, not_or] at hlens
    have hdlen : digest32.length = 32 := by omega
    dsimp only at hsign
    split at hsign
    · simp at hsign
    · rename_i hdk
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hdk
      obtain ⟨hdv, hkv⟩ := hdk
      split at hsign
      · simp at hsign
      · rename_i hrz
        simp only [beq_iff_eq] at hrz
        split at hsign
        · simp at hsign
        · rename_i hrv
          simp only [Bool.not_eq_true', Bool.not_eq_false] at hrv
          split at hsign
          · simp at hsign
          · rename_i hsv
            simp only [Bool.not_eq_true', Bool.not_eq_false] at hsv
            simp only [Option.some.injEq] at hsign
            subst hsign
            let d := ecdsaBeToNat privBe32
            let k := ecdsaBeToNat nonceBe32
            let rPt := ecdsaJacScalarMul k (ecdsaJacOfAff Gx Gy)
            let r := (jacToAffPair rPt).1 % n256
            let e := digestToScalarP256 digest32
            let s := ordMul (ordInvChain k) (ordAdd e (ordMul d r))
            have hk_b : 1 ≤ k ∧ k < n256 := by unfold ordScalarValid at hkv; simpa [k] using hkv
            have hr_b : 1 ≤ r ∧ r < n256 := by unfold ordScalarValid at hrv; simpa [r] using hrv
            have hs_b : 1 ≤ s ∧ s < n256 := by unfold ordScalarValid at hsv; simpa [s] using hsv
            have hrb_len : (ecdsaNatToBe32 r).length = 32 := ecdsaNatToBe32_length r
            have hsb_len : (ecdsaNatToBe32 s).length = 32 := ecdsaNatToBe32_length s
            have hrs_len : (ecdsaNatToBe32 r ++ ecdsaNatToBe32 s).length = 64 := by
              simp [hrb_len, hsb_len]
            have htake : (ecdsaNatToBe32 r ++ ecdsaNatToBe32 s).take 32 = ecdsaNatToBe32 r := by
              rw [← hrb_len, List.take_left]
            have hdrop : (ecdsaNatToBe32 r ++ ecdsaNatToBe32 s).drop 32 = ecdsaNatToBe32 s := by
              rw [← hrb_len, List.drop_left]
            have hr_be : ecdsaBeToNat (ecdsaNatToBe32 r) = r := by
              rw [ecdsaBeToNat_natToBe32, Nat.mod_eq_of_lt (Nat.lt_trans hr_b.2 n256_lt_pow256)]
            have hs_be : ecdsaBeToNat (ecdsaNatToBe32 s) = s := by
              rw [ecdsaBeToNat_natToBe32, Nat.mod_eq_of_lt (Nat.lt_trans hs_b.2 n256_lt_pow256)]
            have hrv' : ordScalarValid r = true := hrv
            have hsv' : ordScalarValid s = true := hsv
            change
              ecdsaP256VerifyFixed pubSec1 digest32 (ecdsaNatToBe32 r ++ ecdsaNatToBe32 s) = true
            unfold ecdsaP256VerifyFixed
            simp only [hdlen, hrs_len, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
              ↓reduceIte, hpub, htake, hdrop, hr_be, hs_be, hrv', hsv', Bool.not_true]
            have hscalar := ecdsa_sign_verify_scalar_eq (d := d) (r := r) (e := e)
              hk_b.1 hk_b.2 hs_b.1
            have hsum_eq := hgrp (ordMul e (ordInvChain s)) (ordMul r (ordInvChain s))
            change JacEquiv _ (ecdsaJacScalarMul ((ordMul e (ordInvChain s) +
              ordMul r (ordInvChain s) * d) % n256) (ecdsaJacOfAff Gx Gy)) at hsum_eq
            rw [hscalar] at hsum_eq
            rcases (jacEquiv_iff_aff _ _).mp hsum_eq with ⟨_, hr0⟩ | ⟨hsz, _, haff⟩
            · exact absurd hr0 hrz
            · have hsz' : (jacAdd (ecdsaJacScalarMul (ordMul (digestToScalarP256 digest32)
                  (ordInvChain s)) (ecdsaJacOfAff Gx Gy))
                  (ecdsaJacScalarMul (ordMul r (ordInvChain s)) (ecdsaJacOfAff qx qy))).Z %
                  p256 ≠ 0 := hsz
              have haff' : jacToAffPair (jacAdd (ecdsaJacScalarMul
                  (ordMul (digestToScalarP256 digest32) (ordInvChain s)) (ecdsaJacOfAff Gx Gy))
                  (ecdsaJacScalarMul (ordMul r (ordInvChain s)) (ecdsaJacOfAff qx qy))) =
                  jacToAffPair rPt := haff
              simp only [beq_eq_false_iff_ne.mpr hsz', Bool.false_eq_true, ↓reduceIte, haff']
              exact beq_self_eq_true r

/-! ## 7. Official RFC 6979 Appendix A.2.5 Kernel KATs & `#assert_std3` -/

/-- RFC 6979 Appendix A.2.5 SHA-256(`"sample"`) digest. -/
@[expose] public def rfc6979SampleDigest : List UInt8 :=
  ecdsaNatToBe32 0xaf2bdbe1aa9b6ec1e2ade1d694f41fc71a831d0268e9891562113d8a62add1bf

/-- RFC 6979 Appendix A.2.5 SHA-256(`"test"`) digest. -/
@[expose] public def rfc6979TestDigest : List UInt8 :=
  ecdsaNatToBe32 0x9f86d081884c7d659a2feaa0c55ad015a3bf4f1b2b0b822cd15d6c15b0f00a08

/-- RFC 6979 Appendix A.2.5 public key `(Ux, Uy) = x * G` matches `ecdsaJacScalarMul`. -/
public theorem kat_rfc6979_pubkey :
    jacToAffPair (ecdsaJacScalarMul rfc6979P256Priv (ecdsaJacOfAff Gx Gy)) =
      (rfc6979P256PubX, rfc6979P256PubY) := by t_kernel_rfl

/-- RFC 6979 Appendix A.2.5 `"sample"` fixed-nonce signing reproduces exact `(r, s)`. -/
public theorem kat_rfc6979_sample_sign_fixed :
    ecdsaP256SignFixedWithNonce (ecdsaNatToBe32 rfc6979P256Priv) rfc6979SampleDigest
      (ecdsaNatToBe32 rfc6979SampleK) =
      some (ecdsaNatToBe32 rfc6979SampleR ++ ecdsaNatToBe32 rfc6979SampleS) := by t_kernel_rfl

/-- RFC 6979 Appendix A.2.5 `"sample"` signature verifies under `ecdsaP256VerifyFixed`. -/
public theorem kat_rfc6979_sample_verify_fixed :
    ecdsaP256VerifyFixed (ecdsaP256EncodePubSec1 rfc6979P256PubX rfc6979P256PubY)
      rfc6979SampleDigest
      (ecdsaNatToBe32 rfc6979SampleR ++ ecdsaNatToBe32 rfc6979SampleS) = true := by t_kernel_rfl

/-- RFC 6979 Appendix A.2.5 `"test"` fixed-nonce signing reproduces exact `(r, s)`. -/
public theorem kat_rfc6979_test_sign_fixed :
    ecdsaP256SignFixedWithNonce (ecdsaNatToBe32 rfc6979P256Priv) rfc6979TestDigest
      (ecdsaNatToBe32 rfc6979TestK) =
      some (ecdsaNatToBe32 rfc6979TestR ++ ecdsaNatToBe32 rfc6979TestS) := by t_kernel_rfl

/-- RFC 6979 Appendix A.2.5 `"test"` signature verifies under `ecdsaP256VerifyFixed`. -/
public theorem kat_rfc6979_test_verify_fixed :
    ecdsaP256VerifyFixed (ecdsaP256EncodePubSec1 rfc6979P256PubX rfc6979P256PubY)
      rfc6979TestDigest
      (ecdsaNatToBe32 rfc6979TestR ++ ecdsaNatToBe32 rfc6979TestS) = true := by t_kernel_rfl

/-- RFC 6979 Appendix A.2.5 `"sample"` (72 B) & `"test"` (71 B) DER encode/decode lengths. -/
public theorem kat_rfc6979_der_lengths :
    (ecdsaDerEncodeSig (ecdsaNatToBe32 rfc6979SampleR ++
      ecdsaNatToBe32 rfc6979SampleS)).map List.length = some 72 ∧
    (ecdsaDerEncodeSig (ecdsaNatToBe32 rfc6979TestR ++
      ecdsaNatToBe32 rfc6979TestS)).map List.length = some 71 := by decide

#assert_std3 ecdsaCmpXCoordMont_iff
#assert_std3 jacNorm_equiv
#assert_std3 jacAdd_proj_equiv
#assert_std3 ecdsaBeToNat_cons
#assert_std3 ecdsaBeToNat_append
#assert_std3 ecdsaBeToNat_replicate_zero
#assert_std3 ecdsaBeToNat_lt
#assert_std3 ecdsaNatToBe32_length
#assert_std3 ecdsaBeToNat_natToBe32
#assert_std3 ecdsaNatToBe32_beToNat
#assert_std3 ecdsaDerDecodeSig_encode
#assert_std3 ecdsaDerEncodeSig_decode
#assert_std3 der_reject_r0
#assert_std3 der_reject_neg
#assert_std3 der_reject_redundant_zero
#assert_std3 der_reject_long_len
#assert_std3 der_reject_trailing
#assert_std3 der_reject_r_eq_n256
#assert_std3 ecdsa_sign_verify_scalar_eq
#assert_std3 ecdsa_verify_of_sign_group_sound
#assert_std3 kat_rfc6979_pubkey
#assert_std3 kat_rfc6979_sample_sign_fixed
#assert_std3 kat_rfc6979_sample_verify_fixed
#assert_std3 kat_rfc6979_test_sign_fixed
#assert_std3 kat_rfc6979_test_verify_fixed
#assert_std3 kat_rfc6979_der_lengths

end LeanQbe.T.Examples.BoringSsl.Ref
