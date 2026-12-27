/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256Math
public import LeanQbe.T.Examples.BoringSsl.Ref.EcdsaP256

/-!
# Algebraic Bridge: `P256CurveMath` ↔ `FiatCrypto.P256Ecc.CurveMath` & `BoringSsl.Ref.EcdsaP256`

Pure mathematical bridge (`<= std3`, zero `sorry`, zero Kraken TCB types) linking the Baochip-1x
BIO NIST P-256 verification libraries (`P256FieldMath`, `P256SafeGcdMath`, `P256CurveMath`)
directly to the upstream pure specifications:
1. **Scalar Field & Modular-Inverse Bridge (`P256FieldMath`/`P256SafeGcdMath` ↔ `BoringSsl.Ref`):**
   definitional equality of `n256R2`/`n256RInv`/`ordMontMul`/`ordToMont`/`ordFromMont`,
   `ordInvChain_eq_ordInv`, and uniqueness of modular inverses (`SafeGCD` ↔ `fpInv`/`ordInvChain`).
2. **XYZZ ↔ Jacobian (`FiatCrypto.P256Ecc.CurveMath`) Coordinate & Kernel Bridge:**
   `jacToXyzz`, `xyzzToAffPair`, exact affine-pair agreement across `xyzzDbl` ↔ `jacDouble`,
   `xyzzDblXzz` ↔ `(jacDouble).1`, `xyzzMadd` / `xyzzMmadd` / `xyzzAdd` ↔ `jacAdd`,
   `XyzzPt.onCurve` ↔ `AffPt.onCurve`, and direct `ZZ⁻¹` affine x-recovery.
3. **End-to-End BIO ↔ `BoringSsl.Ref.EcdsaP256` & `FiatCrypto.P256Ecc` Reference Bridges:**
   `bio_ecdsa_sign_eq_bssl_ref`, `bio_ecdsa_verify_eq_bssl_ref`, and
   `bio_ecdh_xyzz_eq_p256ScalarMul`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.BoringSsl.Ref

private theorem fpInv_mul_self_mod {z : Nat} (hz : z % p256 ≠ 0) :
    fpMul (fpInv z) z = 1 := by
  have hnd : ¬ p256 ∣ z := fun h => hz (Nat.mod_eq_zero_of_dvd h)
  have hflt := fermat_little p256_isPrime hnd
  have hp2 : (p256 - 2).succ = p256 - 1 := by decide
  unfold fpMul fpInv
  rw [Nat.mod_mul_mod, ← Nat.pow_succ, hp2]
  exact hflt

private theorem ordInv_mul_self_mod {k : Nat} (hk : k % n256 ≠ 0) :
    ordMul (ordInv k) k = 1 := by
  have hnd : ¬ n256 ∣ k := fun h => hk (Nat.mod_eq_zero_of_dvd h)
  have hflt := fermat_little n256_isPrime hnd
  have hn2 : (n256 - 2).succ = n256 - 1 := by decide
  unfold ordMul ordInv
  rw [Nat.mod_mul_mod, ← Nat.pow_succ, hn2]
  exact hflt

private theorem ordSqrN_pow (a e : Nat) :
    ∀ k : Nat, ordSqrN (a ^ e % n256) k = a ^ (e * 2 ^ k) % n256
  | 0 => by simp [ordSqrN]
  | k + 1 => by
    unfold ordSqrN ordSqr
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, ← Nat.pow_add, ← Nat.mul_two, ordSqrN_pow a (e * 2) k]
    congr 2
    rw [Nat.pow_succ', ← Nat.mul_assoc]

private theorem ordChainEval_hom (f : Nat → Nat)
    {mul₁ : Nat → Nat → Nat} {sqr₁ : Nat → Nat} {sqrN₁ : Nat → Nat → Nat}
    {mul₂ : Nat → Nat → Nat} {sqr₂ : Nat → Nat} {sqrN₂ : Nat → Nat → Nat}
    (hmul : ∀ x y, mul₂ (f x) (f y) = f (mul₁ x y))
    (hsqr : ∀ x, sqr₂ (f x) = f (sqr₁ x))
    (hsqrn : ∀ x k, sqrN₂ (f x) k = f (sqrN₁ x k))
    (t0 : Nat) :
    ordChainEval mul₂ sqr₂ sqrN₂ (f t0) = f (ordChainEval mul₁ sqr₁ sqrN₁ t0) := by
  have hfold : ∀ (steps : List (Nat × Nat)) (tbl : Array Nat) (acc : Nat),
      (∀ s ∈ steps, s.2 < tbl.size) →
      steps.foldl (fun a (sh, idx) => mul₂ (sqrN₂ a sh) ((tbl.map f).getD idx 0)) (f acc) =
        f (steps.foldl (fun a (sh, idx) => mul₁ (sqrN₁ a sh) (tbl.getD idx 0)) acc) := by
    intro steps tbl
    induction steps with
    | nil =>
      intro _ _
      rfl
    | cons hd rest ih =>
      intro acc hbd
      rcases hd with ⟨sh, idx⟩
      have hidx : idx < tbl.size := hbd (sh, idx) (List.mem_cons_self ..)
      have hget : (tbl.map f).getD idx 0 = f (tbl.getD idx 0) := by
        simp [Array.getD, hidx]
      simp only [List.foldl_cons, hsqrn, hget, hmul]
      exact ih _ (fun s hs => hbd s (List.mem_cons_of_mem _ hs))
  have hsz : ∀ s ∈ kOrdInvChain, s.2 < 14 := by decide
  unfold ordChainEval
  dsimp only
  simp only [hsqr, hmul, hsqrn]
  let e1 := sqr₁ t0
  let e2 := mul₁ t0 e1
  let e3 := mul₁ e2 e1
  let e4 := mul₁ e3 e1
  let e5 := sqr₁ e3
  let e6 := mul₁ e5 e3
  let e7 := mul₁ (sqr₁ e5) t0
  let e8 := sqr₁ e7
  let e9 := mul₁ e8 e3
  let e10 := mul₁ e8 e7
  let e11 := mul₁ (sqrN₁ e10 2) e2
  let e12 := mul₁ (sqrN₁ e11 8) e11
  let e13 := mul₁ (sqrN₁ e12 16) e12
  let eTbl : Array Nat := #[t0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]
  have hmap : #[f t0, f e1, f e2, f e3, f e4, f e5, f e6, f e7, f e8, f e9, f e10, f e11, f e12,
      f e13] = eTbl.map f := by
    simp [eTbl]
  rw [hmap]
  exact hfold kOrdInvChain eTbl _ hsz

private theorem ordInvChain_eq_ordInv (a : Nat) : ordInvChain a = ordInv a := by
  have hexp : ordChainEval (· + ·) (2 * ·) (fun e k => e * 2 ^ k) 1 = n256 - 2 := by decide
  unfold ordInvChain ordInv
  have ht0 : a % n256 = a ^ 1 % n256 := by simp
  rw [ht0, ordChainEval_hom (f := fun e => a ^ e % n256)
    (fun e1 e2 => by
        unfold ordMul
        rw [Nat.mod_mul_mod, Nat.mul_mod_mod, ← Nat.pow_add])
    (fun e => by
        unfold ordSqr
        rw [Nat.mod_mul_mod, Nat.mul_mod_mod, ← Nat.pow_add, ← Nat.two_mul])
    (fun e k => ordSqrN_pow a e k) 1, hexp]

private theorem fp_mod_inv_unique {a inv : Nat} (hinv : inv < p256)
    (hmul : (a * inv) % p256 = 1) : inv = fpInv a := by
  have ha : a % p256 ≠ 0 := fun h0 => by
    rw [Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod] at hmul
    exact absurd hmul (by decide)
  have h1 := fpInv_mul_self_mod ha
  unfold fpMul at h1
  have hfp : fpInv a < p256 := Nat.mod_lt _ (by decide : 0 < p256)
  calc inv = inv % p256 := (Nat.mod_eq_of_lt hinv).symm
    _ = ((fpInv a * a % p256) * inv) % p256 := by rw [h1, Nat.one_mul]
    _ = (fpInv a * (a * inv % p256)) % p256 := by
          rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.mul_mod_mod]
    _ = fpInv a % p256 := by rw [hmul, Nat.mul_one]
    _ = fpInv a := Nat.mod_eq_of_lt hfp

private theorem ord_mod_inv_unique {a inv : Nat} (hinv : inv < n256)
    (hmul : (a * inv) % n256 = 1) : inv = ordInv a := by
  have ha : a % n256 ≠ 0 := fun h0 => by
    rw [Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod] at hmul
    exact absurd hmul (by decide)
  have h1 := ordInv_mul_self_mod ha
  unfold ordMul at h1
  have ho : ordInv a < n256 := Nat.mod_lt _ n256_pos
  calc inv = inv % n256 := (Nat.mod_eq_of_lt hinv).symm
    _ = ((ordInv a * a % n256) * inv) % n256 := by rw [h1, Nat.one_mul]
    _ = (ordInv a * (a * inv % n256)) % n256 := by
          rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.mul_mod_mod]
    _ = ordInv a % n256 := by rw [hmul, Nat.mul_one]
    _ = ordInv a := Nat.mod_eq_of_lt ho

@[expose] public section

/-! ## 1. Scalar-Field & Modular-Inverse Bridges (`P256FieldMath`/`SafeGcd` ↔ `BoringSsl.Ref`) -/

theorem p256_n256R2_eq_ref : P256.n256R2 = BoringSsl.Ref.n256R2 := rfl

theorem p256_n256RInv_eq_ref : P256.n256RInv = BoringSsl.Ref.n256RInv := rfl

theorem p256_ordMontMul_eq_ref (a b : Nat) :
    P256.ordMontMul a b = BoringSsl.Ref.ordMontMul a b := rfl

theorem p256_ordToMont_eq_ref (a : Nat) :
    P256.ordToMont a = BoringSsl.Ref.ordToMont a := rfl

theorem p256_ordFromMont_eq_ref (a : Nat) :
    P256.ordFromMont a = BoringSsl.Ref.ordFromMont a := rfl

/-- Any canonical inverse modulo `p256` (e.g. from SafeGCD) equals `fpInv` and `fpInvChain`. -/
theorem p256_inv_eq_fpInv {z inv : Nat} (hinv : inv < p256) (hmul : (z * inv) % p256 = 1) :
    inv = fpInv z ∧ inv = fpInvChain z :=
  let h := fp_mod_inv_unique hinv hmul
  ⟨h, h.trans (fpInvChain_eq_fpInv z).symm⟩

/-- Any canonical inverse modulo `n256` (e.g. from SafeGCD) equals `ordInv` and `ordInvChain`. -/
theorem p256_inv_n_eq_ordInvChain {k inv : Nat} (hinv : inv < n256)
    (hmul : (k * inv) % n256 = 1) :
    inv = BoringSsl.Ref.ordInv k ∧ inv = BoringSsl.Ref.ordInvChain k :=
  let h := ord_mod_inv_unique hinv hmul
  ⟨h, h.trans (ordInvChain_eq_ordInv k).symm⟩

/-! ## 2. XYZZ (`P256CurveMath`) ↔ Jacobian (`FiatCrypto.P256Ecc.CurveMath`) Bridges -/

/-- Lift a standard-domain Jacobian point `(X, Y, Z)` into XYZZ coordinates `(X, Y, Z², Z³)`. -/
def jacToXyzz (J : JacPt) : XyzzPt :=
  ⟨J.X, J.Y, fpSqr J.Z, fpMul (fpSqr J.Z) J.Z⟩

/-- Canonical affine coordinate recovery `(X / ZZ, Y / ZZZ)` for a standard-domain `XyzzPt`. -/
def xyzzToAffPair (P : XyzzPt) : Nat × Nat :=
  (fpMul P.X (fpInv P.ZZ), fpMul P.Y (fpInv P.ZZZ))

/-- Canonical Jacobian lift of an XYZZ point (`O` if `ZZ ≡ 0`, else `(X/ZZ, Y/ZZZ, 1)`). -/
def xyzzToJacAff (P : XyzzPt) : JacPt :=
  if P.ZZ % p256 = 0 then JacPt.inf
  else ⟨(xyzzToAffPair P).1, (xyzzToAffPair P).2, 1⟩

/-- Exact equivalence between `jacRepresentsAff` and `(jacToXyzz J).representsAff`. -/
theorem jacToXyzz_representsAff (J : JacPt) (x y : Nat) :
    jacRepresentsAff J x y ↔ (jacToXyzz J).representsAff x y := by
  constructor
  · rintro ⟨hz, hx, hy⟩
    refine ⟨?_, ?_, hx, hy⟩
    · intro h0
      simp only [jacToXyzz, fpSqr, Nat.mod_mod] at h0
      have hd : p256 ∣ J.Z * J.Z := Nat.dvd_of_mod_eq_zero h0
      rcases p256_isPrime.2 (Nat.gcd p256 J.Z) (Nat.gcd_dvd_left p256 J.Z) with h1 | h2
      · exact hz (Nat.mod_eq_zero_of_dvd
          ((Nat.coprime_iff_gcd_eq_one.mpr h1).dvd_of_dvd_mul_left hd))
      · exact hz (Nat.mod_eq_zero_of_dvd (h2 ▸ Nat.gcd_dvd_right p256 J.Z))
    · simp only [jacToXyzz, fpMul, fpSqr, Nat.mod_mul_mod, Nat.mul_mod_mod]
      congr 1
      ac_rfl
  · rintro ⟨hzz, _, hx, hy⟩
    refine ⟨?_, hx, hy⟩
    intro hz0
    apply hzz
    simp only [jacToXyzz, fpSqr, Nat.mod_mod]
    rw [Nat.mul_mod, hz0, Nat.zero_mul, Nat.zero_mod]

/-- If `P : XyzzPt` represents affine `(x, y)`, `xyzzToAffPair P = (x % p256, y % p256)`. -/
theorem xyzz_representsAff_toAffPair {P : XyzzPt} {x y : Nat}
    (hrep : P.representsAff x y) :
    xyzzToAffPair P = (x % p256, y % p256) := by
  rcases hrep with ⟨hzz, hrel, hx, hy⟩
  have hzzz : P.ZZZ % p256 ≠ 0 := fun h0 => by
    have hsq0 : fpSqr P.ZZZ = 0 := by
      unfold fpSqr
      rw [Nat.mul_mod, h0]
      decide
    rw [hsq0] at hrel
    have hmul0 : (P.ZZ * P.ZZ % p256 * P.ZZ) % p256 = 0 := hrel
    rw [Nat.mod_mul_mod] at hmul0
    have hd : p256 ∣ P.ZZ * P.ZZ * P.ZZ := Nat.dvd_of_mod_eq_zero hmul0
    have hnd : ¬ p256 ∣ P.ZZ := fun h => hzz (Nat.mod_eq_zero_of_dvd h)
    have hcop : Nat.Coprime p256 P.ZZ := by
      rw [Nat.coprime_iff_gcd_eq_one]
      rcases p256_isPrime.2 (Nat.gcd p256 P.ZZ) (Nat.gcd_dvd_left p256 P.ZZ) with h1 | h2
      · exact h1
      · exact absurd (h2 ▸ Nat.gcd_dvd_right p256 P.ZZ) hnd
    have h1 := hcop.dvd_of_dvd_mul_left (by
        rw [Nat.mul_assoc] at hd
        exact hd)
    exact hnd (hcop.dvd_of_dvd_mul_left h1)
  have hinvZZ := fpInv_mul_self_mod hzz
  have hinvZZZ := fpInv_mul_self_mod hzzz
  have hcancel : ∀ a b c : Nat, a % p256 = fpMul b c → fpMul (fpInv c) c = 1 →
      fpMul a (fpInv c) = b % p256 := fun a b c ha hci => by
    unfold fpMul at ha hci ⊢
    rw [Nat.mul_mod, ha, ← Nat.mul_mod, Nat.mul_assoc,
      Nat.mul_comm c (fpInv c), ← Nat.mul_mod_mod, hci, Nat.mul_one]
  exact Prod.ext (hcancel P.X x P.ZZ hx hinvZZ) (hcancel P.Y y P.ZZZ hy hinvZZZ)

/-- Any `XyzzPt` and `JacPt` representing the same affine `(x, y)` recover identical affine
coordinates (`xyzzToAffPair P = jacToAffPair J`). -/
theorem xyzz_representsAff_eq_jacToAffPair {P : XyzzPt} {J : JacPt} {x y : Nat}
    (hP : P.representsAff x y) (hJ : jacRepresentsAff J x y) :
    xyzzToAffPair P = jacToAffPair J := by
  rw [xyzz_representsAff_toAffPair hP, jacToAffPair_eq_fpInv]
  rcases hJ with ⟨hz, hx, hy⟩
  have hi := fpInv_mul_self_mod hz
  have hinv2 : fpMul (fpSqr J.Z) (fpSqr (fpInv J.Z)) = 1 := by
    unfold fpMul at hi ⊢
    unfold fpSqr
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod,
      show J.Z * J.Z * (fpInv J.Z * fpInv J.Z) = (fpInv J.Z * J.Z) * (fpInv J.Z * J.Z) by ac_rfl,
      Nat.mul_mod, hi]
    decide
  have hinv3 : fpMul (fpMul (fpSqr J.Z) J.Z) (fpMul (fpSqr (fpInv J.Z)) (fpInv J.Z)) = 1 := by
    unfold fpMul at hi ⊢
    unfold fpSqr
    simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]
    rw [show J.Z * J.Z * J.Z * (fpInv J.Z * fpInv J.Z * fpInv J.Z) =
        (fpInv J.Z * J.Z) * ((fpInv J.Z * J.Z) * (fpInv J.Z * J.Z)) by ac_rfl,
      Nat.mul_mod, Nat.mul_mod (fpInv J.Z * J.Z), hi]
    decide
  have hcancel : ∀ a b c ci : Nat, a % p256 = fpMul b c → fpMul c ci = 1 →
      fpMul a ci = b % p256 := fun a b c ci ha hci => by
    unfold fpMul at ha hci ⊢
    rw [Nat.mul_mod, ha, ← Nat.mul_mod, Nat.mul_assoc,
      ← Nat.mul_mod_mod, hci, Nat.mul_one]
  exact Prod.ext (hcancel J.X x _ _ hx hinv2).symm (hcancel J.Y y _ _ hy hinv3).symm

private theorem p256_mul_ne_zero {a b : Nat} (ha : a % p256 ≠ 0) (hb : b % p256 ≠ 0) :
    (a * b) % p256 ≠ 0 := by
  intro h0
  have hd : p256 ∣ a * b := Nat.dvd_of_mod_eq_zero h0
  rcases p256_isPrime.2 (Nat.gcd p256 a) (Nat.gcd_dvd_left p256 a) with h1 | h2
  · exact hb (Nat.mod_eq_zero_of_dvd ((Nat.coprime_iff_gcd_eq_one.mpr h1).dvd_of_dvd_mul_left hd))
  · exact ha (Nat.mod_eq_zero_of_dvd (h2 ▸ Nat.gcd_dvd_right p256 a))

private theorem int_mod_mul_eq {a b c d : Int}
    (h1 : a % (p256 : Int) = c % (p256 : Int)) (h2 : b % (p256 : Int) = d % (p256 : Int)) :
    (a * b) % (p256 : Int) = (c * d) % (p256 : Int) := by
  rw [Int.mul_emod, h1, h2, ← Int.mul_emod]

private theorem jacRepresentsAff_int {J : JacPt} {x y : Nat} (hJ : jacRepresentsAff J x y) :
    (J.X : Int) % (p256 : Int) = ((x : Int) * J.Z * J.Z) % (p256 : Int) ∧
    (J.Y : Int) % (p256 : Int) = ((y : Int) * J.Z * J.Z * J.Z) % (p256 : Int) := by
  rcases hJ with ⟨_, hx, hy⟩
  constructor
  · have h := congrArg (fun n : Nat => (n : Int)) hx
    simp only [fpMul, fpSqr, Int.natCast_emod, Int.natCast_mul] at h
    rw [h, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, Int.mul_assoc]
  · have h := congrArg (fun n : Nat => (n : Int)) hy
    simp only [fpMul, fpSqr, Int.natCast_emod, Int.natCast_mul] at h
    rw [h]
    have hcube : ((J.Z : Int) * J.Z % (p256 : Int) * J.Z % (p256 : Int)) % (p256 : Int) =
        ((J.Z : Int) * J.Z * J.Z) % (p256 : Int) := by
      rw [Int.emod_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [int_mod_mul_eq rfl hcube, show (y : Int) * ((J.Z : Int) * J.Z * J.Z) =
      (y : Int) * J.Z * J.Z * J.Z by ac_rfl]

private theorem jacRepresentsAff_of_int {J : JacPt} {x y : Nat} (hz : J.Z % p256 ≠ 0)
    (hX : (J.X : Int) % (p256 : Int) = ((x : Int) * J.Z * J.Z) % (p256 : Int))
    (hY : (J.Y : Int) % (p256 : Int) = ((y : Int) * J.Z * J.Z * J.Z) % (p256 : Int)) :
    jacRepresentsAff J x y := by
  refine ⟨hz, ?_, ?_⟩
  · have h1 : ((J.X % p256 : Nat) : Int) = ((fpMul x (fpSqr J.Z) : Nat) : Int) := by
      simp only [fpMul, fpSqr, Int.natCast_emod, Int.natCast_mul]
      rw [hX, Int.mul_emod (x : Int), Int.emod_emod, ← Int.mul_emod (x : Int), Int.mul_assoc]
    exact Int.ofNat.inj h1
  · have h1 : ((J.Y % p256 : Nat) : Int) = ((fpMul y (fpMul (fpSqr J.Z) J.Z) : Nat) : Int) := by
      simp only [fpMul, fpSqr, Int.natCast_emod, Int.natCast_mul]
      have hcube : ((J.Z : Int) * J.Z % (p256 : Int) * J.Z % (p256 : Int)) % (p256 : Int) =
          ((J.Z : Int) * J.Z * J.Z) % (p256 : Int) := by
        rw [Int.emod_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      rw [hY, int_mod_mul_eq rfl hcube, show (y : Int) * ((J.Z : Int) * J.Z * J.Z) =
        (y : Int) * J.Z * J.Z * J.Z by ac_rfl]
    exact Int.ofNat.inj h1

/-- Exact doubling bridge: `P256CurveMath.xyzzDbl` matches `FiatCrypto.P256Ecc.jacDouble`
on affine coordinates whenever `y1 % p256 ≠ 0`. -/
theorem xyzzDbl_matches_jacDouble {P : XyzzPt} {J : JacPt} {x1 y1 : Nat}
    (hP : P.representsAff x1 y1) (hJ : jacRepresentsAff J x1 y1) (hy1 : y1 % p256 ≠ 0) :
    (xyzzDbl P).ZZ % p256 ≠ 0 ∧ (jacDouble J).Z % p256 ≠ 0 ∧
    xyzzToAffPair (xyzzDbl P) = jacToAffPair (jacDouble J) := by
  have h2nz : 2 % p256 ≠ 0 := by decide
  have h2y_nz : (2 * y1) % p256 ≠ 0 := p256_mul_ne_zero h2nz hy1
  let num : Nat := fpSub (fpMul 3 (fpSqr x1)) 3
  let lam : Nat := fpMul num (fpInv (2 * y1))
  let x3 : Nat := fpSub (fpSqr lam) (fpAdd x1 x1)
  let y3 : Nat := fpSub (fpMul lam (fpSub x1 x3)) y1
  have h2y_inv : fpMul (fpInv (2 * y1)) (2 * y1) = 1 := fpInv_mul_self_mod h2y_nz
  have hlamN : (2 * y1 * lam) % p256 = (3 * (x1 * x1) + p256 - 3 % p256) % p256 := by
    have hmul : (2 * y1 * lam) % p256 = num % p256 := by
      unfold lam fpMul at h2y_inv ⊢
      have hac : 2 * y1 * (num * fpInv (2 * y1)) = num * (fpInv (2 * y1) * (2 * y1)) := by
        rw [Nat.mul_comm (fpInv (2 * y1)), ← Nat.mul_assoc, Nat.mul_comm (2 * y1) num,
          Nat.mul_assoc]
      rw [Nat.mul_mod_mod, hac, Nat.mul_mod, h2y_inv, Nat.mul_one, Nat.mod_mod]
    rw [hmul]
    unfold num fpSub fpMul fpSqr
    rw [Nat.mod_mod, Nat.mod_mod, Nat.mul_mod_mod, show 3 % p256 = 3 by decide]
    have h3 : 3 ≤ p256 := by decide
    have h1 : (3 * (x1 * x1) % p256 + (p256 - 3)) % p256 =
        (3 * (x1 * x1) + (p256 - 3)) % p256 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1, Nat.add_sub_assoc h3]
  have hP3 : (xyzzDbl P).representsAff x3 y3 :=
    xyzzDbl_representsAff hP hy1 hlamN
      (Nat.mod_eq_of_lt (fpSub_lt _ _)) (Nat.mod_eq_of_lt (fpSub_lt _ _))
  obtain ⟨hJX, hJY⟩ := jacRepresentsAff_int hJ
  have hlamI : (2 * (y1 : Int) * (lam : Int)) % (p256 : Int) =
      (3 * (x1 : Int) * x1 - 3) % (p256 : Int) := by
    have h := congrArg (fun n : Nat => (n : Int)) hlamN
    have h3 : 3 % p256 = 3 := by decide
    have hp3 : 3 ≤ 3 * (x1 * x1) + p256 := by
      have : 3 ≤ p256 := by decide
      omega
    rw [h3] at h
    simp only [Int.natCast_emod, Int.natCast_mul, Int.natCast_sub hp3, Int.natCast_add] at h
    change (2 * (y1 : Int) * (lam : Int)) % (p256 : Int) =
        (3 * ((x1 : Int) * x1) + (p256 : Int) - 3) % (p256 : Int) at h
    rw [h, ← Int.mul_assoc (3 : Int), show 3 * (x1 : Int) * x1 + (p256 : Int) - 3 =
      (3 * (x1 : Int) * x1 - 3) + (p256 : Int) by omega, Int.add_emod_right]
  obtain ⟨hJZ, hJX3, hJY3⟩ := jacDouble_affine J x1 y1 lam hJX hJY hlamI
  have hJZ_nz : (jacDouble J).Z % p256 ≠ 0 := by
    intro h0
    have h0I : ((jacDouble J).Z : Int) % (p256 : Int) = 0 := by
      rw [← Int.natCast_emod, h0]
      rfl
    rw [hJZ] at h0I
    have hprod : (2 * y1 * J.Z * J.Z * J.Z * J.Z) % p256 = 0 := by
      have : ((2 * y1 * J.Z * J.Z * J.Z * J.Z : Nat) : Int) % (p256 : Int) = 0 := by
        simpa [Int.natCast_mul] using h0I
      rw [← Int.natCast_emod] at this
      exact Int.ofNat.inj this
    exact p256_mul_ne_zero (p256_mul_ne_zero (p256_mul_ne_zero
      (p256_mul_ne_zero h2y_nz hJ.1) hJ.1) hJ.1) hJ.1 hprod
  have hx3I : (x3 : Int) % (p256 : Int) = ((lam : Int) * lam - 2 * x1) % (p256 : Int) := by
    dsimp only [x3]
    rw [fpSub_int_cast, Int.sub_emod, fpSqr_int_cast, fpAdd_int_cast, ← Int.sub_emod]
    congr 1
    omega
  have hy3I : (y3 : Int) % (p256 : Int) =
      ((lam : Int) * ((x1 : Int) - ((lam : Int) * lam - 2 * x1)) - y1) % (p256 : Int) := by
    dsimp only [y3]
    rw [fpSub_int_cast, Int.sub_emod, fpMul_int_cast, Int.mul_emod, fpSub_int_cast,
      Int.sub_emod (x1 : Int), hx3I, ← Int.sub_emod (x1 : Int), ← Int.mul_emod, ← Int.sub_emod]
  have hJ3 : jacRepresentsAff (jacDouble J) x3 y3 :=
    jacRepresentsAff_of_int hJZ_nz
      (hJX3.trans (int_mod_mul_eq (int_mod_mul_eq hx3I.symm rfl) rfl))
      (hJY3.trans (int_mod_mul_eq (int_mod_mul_eq (int_mod_mul_eq hy3I.symm rfl) rfl) rfl))
  exact ⟨hP3.1, hJZ_nz, xyzz_representsAff_eq_jacToAffPair hP3 hJ3⟩

/-- Exact `(X, ZZ)`-only doubling guard bridge (`xyzzDblXzz` ↔ `(jacDouble J).1`). -/
theorem xyzzDblXzz_matches_jacDouble_x {P : XyzzPt} {J : JacPt} {x1 y1 : Nat}
    (hP : P.representsAff x1 y1) (hJ : jacRepresentsAff J x1 y1) (hy1 : y1 % p256 ≠ 0) :
    fpMul (xyzzDblXzz P).1 (fpInv (xyzzDblXzz P).2) = (jacToAffPair (jacDouble J)).1 := by
  have ⟨_, _, hpair⟩ := xyzzDbl_matches_jacDouble hP hJ hy1
  exact congrArg Prod.fst hpair

/-- Exact chord-addition bridge: `P256CurveMath.xyzzAdd` matches `FiatCrypto.P256Ecc.jacAdd`
whenever `x1 % p256 ≠ x2 % p256`. -/
theorem xyzzAdd_matches_jacAdd {P1 P2 : XyzzPt} {J1 J2 : JacPt} {x1 y1 x2 y2 : Nat}
    (hP1 : P1.representsAff x1 y1) (hP2 : P2.representsAff x2 y2)
    (hJ1 : jacRepresentsAff J1 x1 y1) (hJ2 : jacRepresentsAff J2 x2 y2)
    (hne : x1 % p256 ≠ x2 % p256) :
    (xyzzAdd P1 P2).ZZ % p256 ≠ 0 ∧ (jacAdd J1 J2).Z % p256 ≠ 0 ∧
    xyzzToAffPair (xyzzAdd P1 P2) = jacToAffPair (jacAdd J1 J2) := by
  let dx : Nat := fpSub x2 x1
  have hdx_nz : dx % p256 ≠ 0 := by
    intro h0
    have hI : ((x2 : Int) - x1) % (p256 : Int) = 0 := by
      have h1 := fpSub_int_cast x2 x1
      rw [← Int.natCast_emod, h0] at h1
      exact h1.symm
    have h1 : (x1 : Int) % (p256 : Int) = (x2 : Int) % (p256 : Int) := by
      have hd := Int.dvd_of_emod_eq_zero hI
      rcases hd with ⟨c, hc⟩
      have : (x2 : Int) = (x1 : Int) + (p256 : Int) * c := by omega
      rw [this, Int.add_mul_emod_self_left]
    exact hne (Int.ofNat.inj (by simpa [Int.natCast_emod] using h1))
  let lam : Nat := fpMul (fpSub y2 y1) (fpInv dx)
  let x3 : Nat := fpSub (fpSub (fpSqr lam) x1) x2
  let y3 : Nat := fpSub (fpMul lam (fpSub x1 x3)) y1
  have hdx_inv : fpMul (fpInv dx) dx = 1 := fpInv_mul_self_mod hdx_nz
  have hlamI : (((x2 : Int) - x1) * lam) % (p256 : Int) = ((y2 : Int) - y1) % (p256 : Int) := by
    have hdx_eq : ((dx : Int) * (fpInv dx : Int)) % (p256 : Int) = 1 := by
      have h := congrArg (fun n : Nat => (n : Int)) hdx_inv
      simp only [fpMul, Int.natCast_emod, Int.natCast_mul] at h
      rw [Int.mul_comm]
      exact h
    have hlam_eq : (lam : Int) % (p256 : Int) =
        (((y2 : Int) - y1) * (fpInv dx : Int)) % (p256 : Int) := by
      dsimp only [lam]
      rw [fpMul_int_cast, Int.mul_emod, fpSub_int_cast, ← Int.mul_emod]
    rw [Int.mul_emod, ← fpSub_int_cast x2 x1, hlam_eq, ← Int.mul_emod,
      show (dx : Int) * (((y2 : Int) - y1) * (fpInv dx : Int)) =
        ((dx : Int) * (fpInv dx : Int)) * ((y2 : Int) - y1) by ac_rfl,
      Int.mul_emod, hdx_eq, Int.one_mul, Int.emod_emod]
  have hx3I : (x3 : Int) % (p256 : Int) = ((lam : Int) * lam - x1 - x2) % (p256 : Int) := by
    dsimp only [x3]
    rw [fpSub_int_cast, Int.sub_emod, fpSub_int_cast, Int.sub_emod (fpSqr lam : Int),
      fpSqr_int_cast, ← Int.sub_emod ((lam : Int) * lam) (x1 : Int), ← Int.sub_emod]
  have hy3I : (y3 : Int) % (p256 : Int) =
      ((lam : Int) * ((x1 : Int) - ((lam : Int) * lam - x1 - x2)) - y1) % (p256 : Int) := by
    dsimp only [y3]
    rw [fpSub_int_cast, Int.sub_emod, fpMul_int_cast, Int.mul_emod, fpSub_int_cast,
      Int.sub_emod (x1 : Int), hx3I, ← Int.sub_emod (x1 : Int), ← Int.mul_emod, ← Int.sub_emod]
  have hdvd : ∀ a b : Int, a % (p256 : Int) = b % (p256 : Int) → (p256 : Int) ∣ a - b :=
    fun a b h => Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod])
  have hP3 : (xyzzAdd P1 P2).representsAff x3 y3 :=
    xyzzAdd_representsAff hP1 hP2 hne (hdvd _ _ hlamI)
      (hdvd _ _ (by
        rw [show (lam : Int) ^ 2 = (lam : Int) * lam by rw [Int.pow_succ, Int.pow_one]]
        exact hx3I))
      (hdvd _ _ (by
        dsimp only [y3]
        rw [fpSub_int_cast, Int.sub_emod, fpMul_int_cast, Int.mul_emod, fpSub_int_cast,
          ← Int.mul_emod, ← Int.sub_emod]))
  obtain ⟨hJ1X, hJ1Y⟩ := jacRepresentsAff_int hJ1
  obtain ⟨hJ2X, hJ2Y⟩ := jacRepresentsAff_int hJ2
  obtain ⟨hRZ, hRX, hRY⟩ := jacAddCore_affine J1 J2 x1 y1 x2 y2 lam hJ1X hJ1Y hJ2X hJ2Y hlamI
  have hRZ_nz : (jacAddCore J1 J2).1.Z % p256 ≠ 0 := by
    intro h0
    have h0I : ((jacAddCore J1 J2).1.Z : Int) % (p256 : Int) = 0 := by
      rw [← Int.natCast_emod, h0]
      rfl
    rw [hRZ] at h0I
    have hdx_mod : ((((x2 : Int) - x1) * J1.Z * J1.Z * J1.Z * J2.Z * J2.Z * J2.Z) %
        (p256 : Int)) = ((dx : Int) * J1.Z * J1.Z * J1.Z * J2.Z * J2.Z * J2.Z) % (p256 : Int) :=
      int_mod_mul_eq (int_mod_mul_eq (int_mod_mul_eq (int_mod_mul_eq (int_mod_mul_eq
        (int_mod_mul_eq (fpSub_int_cast x2 x1).symm rfl) rfl) rfl) rfl) rfl) rfl
    rw [hdx_mod] at h0I
    have hprod : (dx * J1.Z * J1.Z * J1.Z * J2.Z * J2.Z * J2.Z) % p256 = 0 := by
      have : ((dx * J1.Z * J1.Z * J1.Z * J2.Z * J2.Z * J2.Z : Nat) : Int) % (p256 : Int) = 0 := by
        simpa [Int.natCast_mul] using h0I
      rw [← Int.natCast_emod] at this
      exact Int.ofNat.inj this
    exact p256_mul_ne_zero (p256_mul_ne_zero (p256_mul_ne_zero (p256_mul_ne_zero
      (p256_mul_ne_zero (p256_mul_ne_zero hdx_nz hJ1.1) hJ1.1) hJ1.1) hJ2.1) hJ2.1) hJ2.1 hprod
  have hH_nz : (jacAddCore J1 J2).2.1 ≠ 0 := fun h0 => by
    apply hRZ_nz
    have hdef : (jacAddCore J1 J2).1.Z = fpMul (fpMul J1.Z J2.Z) (jacAddCore J1 J2).2.1 := rfl
    rw [hdef, h0]
    unfold fpMul
    simp
  have hAddEq : jacAdd J1 J2 = (jacAddCore J1 J2).1 := by
    unfold jacAdd
    simp [hJ1.1, hJ2.1, hH_nz]
  have hJ3 : jacRepresentsAff (jacAdd J1 J2) x3 y3 := by
    rw [hAddEq]
    exact jacRepresentsAff_of_int hRZ_nz
      (hRX.trans (int_mod_mul_eq (int_mod_mul_eq hx3I.symm rfl) rfl))
      (hRY.trans (int_mod_mul_eq (int_mod_mul_eq (int_mod_mul_eq hy3I.symm rfl) rfl) rfl))
  exact ⟨hP3.1, hJ3.1, xyzz_representsAff_eq_jacToAffPair hP3 hJ3⟩

private theorem xyzzAff_representsAff (x y : Nat) :
    (⟨x, y, 1, 1⟩ : XyzzPt).representsAff x y := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 1 % p256 ≠ 0
    decide
  · change fpMul (fpSqr 1) 1 = fpSqr 1
    decide
  · simp [fpMul]
  · simp [fpMul]

/-- Exact mixed-addition bridge: `xyzzMadd P x2 y2` matches `jacAdd J (ecdsaJacOfAff x2 y2)`. -/
theorem xyzzMadd_matches_jacAdd {P : XyzzPt} {J : JacPt} {x1 y1 x2 y2 : Nat}
    (hP : P.representsAff x1 y1) (hJ : jacRepresentsAff J x1 y1)
    (hne : x1 % p256 ≠ x2 % p256) (h2nz : x2 % p256 ≠ 0 ∨ y2 % p256 ≠ 0) :
    (xyzzMadd P x2 y2).ZZ % p256 ≠ 0 ∧ (jacAdd J (ecdsaJacOfAff x2 y2)).Z % p256 ≠ 0 ∧
    xyzzToAffPair (xyzzMadd P x2 y2) = jacToAffPair (jacAdd J (ecdsaJacOfAff x2 y2)) := by
  have hJ2 : jacRepresentsAff (ecdsaJacOfAff x2 y2) x2 y2 := by
    have hnot : ¬ (x2 % p256 = 0 ∧ y2 % p256 = 0) := fun ⟨hx, hy⟩ => h2nz.elim (· hx) (· hy)
    simp only [jacRepresentsAff, ecdsaJacOfAff, hnot, ↓reduceIte, fpSqr, fpMul, Nat.mul_one,
      Nat.mod_mod, show 1 % p256 = 1 by decide]
    exact ⟨by decide, trivial, trivial⟩
  rw [xyzzMadd_eq_add_aff]
  exact xyzzAdd_matches_jacAdd hP (xyzzAff_representsAff x2 y2) hJ hJ2 hne

/-- Exact affine+affine Step-0 bridge: `xyzzMmadd` matches `jacAdd` of `ecdsaJacOfAff`. -/
theorem xyzzMmadd_matches_jacAdd {x1 y1 x2 y2 : Nat}
    (hne : x1 % p256 ≠ x2 % p256)
    (h1nz : x1 % p256 ≠ 0 ∨ y1 % p256 ≠ 0) (h2nz : x2 % p256 ≠ 0 ∨ y2 % p256 ≠ 0) :
    (xyzzMmadd x1 y1 x2 y2).ZZ % p256 ≠ 0 ∧
    (jacAdd (ecdsaJacOfAff x1 y1) (ecdsaJacOfAff x2 y2)).Z % p256 ≠ 0 ∧
    xyzzToAffPair (xyzzMmadd x1 y1 x2 y2) =
      jacToAffPair (jacAdd (ecdsaJacOfAff x1 y1) (ecdsaJacOfAff x2 y2)) := by
  have hJ1 : jacRepresentsAff (ecdsaJacOfAff x1 y1) x1 y1 := by
    have hnot : ¬ (x1 % p256 = 0 ∧ y1 % p256 = 0) := fun ⟨hx, hy⟩ => h1nz.elim (· hx) (· hy)
    simp only [jacRepresentsAff, ecdsaJacOfAff, hnot, ↓reduceIte, fpSqr, fpMul, Nat.mul_one,
      Nat.mod_mod, show 1 % p256 = 1 by decide]
    exact ⟨by decide, trivial, trivial⟩
  rw [xyzzMmadd_eq_madd]
  exact xyzzMadd_matches_jacAdd (xyzzAff_representsAff x1 y1) hJ1 hne h2nz

/-- Direct `ZZ⁻¹` affine recovery bridge (`P256SafeGcdMath.safegcd_600_direct_zz_inv` ↔
`FiatCrypto.P256Ecc.jacToAffPair`). -/
theorem xyzz_direct_zz_inv_eq_jacToAffPair_x {P : XyzzPt} {J : JacPt} {x y zzInv : Nat}
    (hP : P.representsAff x y) (hJ : jacRepresentsAff J x y)
    (hinvLt : zzInv < p256) (hinv : (P.ZZ * zzInv) % p256 = 1) :
    fpMul P.X zzInv = (jacToAffPair J).1 ∧
    montMul (toMont P.X) zzInv = (jacToAffPair J).1 := by
  have heq : zzInv = fpInv P.ZZ := (p256_inv_eq_fpInv hinvLt hinv).1
  have h1 : fpMul P.X zzInv = (jacToAffPair J).1 := by
    rw [heq]
    exact congrArg Prod.fst (xyzz_representsAff_eq_jacToAffPair hP hJ)
  refine ⟨h1, ?_⟩
  have hm : montMul (toMont P.X) zzInv = fpMul P.X zzInv := by
    unfold montMul FiatCrypto.P256.P256AddSubMath.p256MontMul toMont fpMul
    calc (P.X * p256R % p256 * zzInv * p256RInv) % p256
        = (P.X * p256R % p256 * (zzInv * p256RInv)) % p256 := by rw [Nat.mul_assoc]
      _ = (P.X * zzInv * (p256R * p256RInv)) % p256 := by
            rw [Nat.mod_mul_mod]
            congr 1
            ac_rfl
      _ = (P.X * zzInv * (p256R * p256RInv % p256)) % p256 := by rw [Nat.mul_mod_mod]
      _ = (P.X * zzInv) % p256 := by rw [p256R_mul_RInv, Nat.mul_one]
  exact hm.trans h1

/-! ## 3. End-to-End BIO ↔ `BoringSsl.Ref.EcdsaP256` & `FiatCrypto.P256Ecc` Bridges -/

private theorem ecdsaNatToBeAux_len (n : Nat) :
    ∀ k acc, (ecdsaNatToBeAux k n acc).length = k + acc.length
  | 0, acc => by simp [ecdsaNatToBeAux]
  | k + 1, acc => by
    simp only [ecdsaNatToBeAux, ecdsaNatToBeAux_len _ k, List.length_cons]
    omega

private theorem ecdsaBeToNat_append_fold (bs : List UInt8) (init : Nat) :
    bs.foldl (fun acc b => acc * 256 + b.toNat) init =
      init * 256 ^ bs.length + ecdsaBeToNat bs := by
  induction bs generalizing init with
  | nil => simp [ecdsaBeToNat]
  | cons b rest ih =>
    simp only [ecdsaBeToNat, List.foldl_cons, List.length_cons, Nat.zero_mul, Nat.zero_add]
    rw [ih (init * 256 + b.toNat), ih b.toNat]
    have hpow : 256 ^ (rest.length + 1) = 256 * 256 ^ rest.length := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, Nat.add_mul, Nat.mul_assoc]
    omega

private theorem ecdsaBeToNat_natToBeAux :
    ∀ k n acc,
      ecdsaBeToNat (ecdsaNatToBeAux k n acc) =
        (n % 256 ^ k) * 256 ^ acc.length + ecdsaBeToNat acc
  | 0, _, acc => by simp [ecdsaNatToBeAux, Nat.mod_one]
  | k + 1, n, acc => by
    simp only [ecdsaNatToBeAux]
    rw [ecdsaBeToNat_natToBeAux k (n / 256) (UInt8.ofNat (n % 256) :: acc), List.length_cons]
    have hcons : ecdsaBeToNat (UInt8.ofNat (n % 256) :: acc) =
        (n % 256) * 256 ^ acc.length + ecdsaBeToNat acc := by
      simpa [ecdsaBeToNat, UInt8.toNat_ofNat] using
        ecdsaBeToNat_append_fold acc (UInt8.ofNat (n % 256)).toNat
    have hmod : n % 256 ^ (k + 1) = n % 256 + 256 * (n / 256 % 256 ^ k) := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul]
    rw [hcons, hmod, Nat.add_mul, Nat.pow_succ]
    have : n / 256 % 256 ^ k * (256 ^ acc.length * 256) =
        256 * (n / 256 % 256 ^ k) * 256 ^ acc.length := by ac_rfl
    omega

private theorem ecdsaBeToNat_natToBe32_lt {n : Nat} (hn : n < 2 ^ 256) :
    ecdsaBeToNat (ecdsaNatToBe32 n) = n := by
  unfold ecdsaNatToBe32
  rw [ecdsaBeToNat_natToBeAux]
  simp only [List.length_nil, Nat.pow_zero, Nat.mul_one, ecdsaBeToNat, List.foldl_nil, Nat.add_zero]
  exact Nat.mod_eq_of_lt (by simpa [show (256 : Nat) ^ 32 = 2 ^ 256 by decide] using hn)

/-- **ECDSA-P256 Sign Reference Bridge (`bio_ecdsa_sign_eq_bssl_ref`):**
Any BIO firmware signing computation producing `(r, s)` with `r = (k*G).x mod n256` and
`s = k⁻¹ * (e + d * r) mod n256` (where `k⁻¹` is obtained via SafeGCD) agrees byte-for-byte
with `BoringSsl.Ref.ecdsaP256SignFixedWithNonce`. -/
theorem bio_ecdsa_sign_eq_bssl_ref {d k r s kInv : Nat} {digest32 : List UInt8}
    (hdig : digest32.length = 32)
    (hd1 : 1 ≤ d) (hdn : d < n256)
    (hk1 : 1 ≤ k) (hkn : k < n256)
    (hrPtZ : (ecdsaJacScalarMul k (ecdsaJacOfAff Gx Gy)).Z % p256 ≠ 0)
    (hrEq : r = (jacToAffPair (ecdsaJacScalarMul k (ecdsaJacOfAff Gx Gy))).1 % n256)
    (hr1 : 1 ≤ r) (hrn : r < n256)
    (hkInvLt : kInv < n256) (hkInv : (k * kInv) % n256 = 1)
    (hsEq : s = (kInv * (digestToScalarP256 digest32 + r * d)) % n256)
    (hs1 : 1 ≤ s) (hsn : s < n256) :
    ecdsaP256SignFixedWithNonce (ecdsaNatToBe32 d) digest32 (ecdsaNatToBe32 k) =
      some (ecdsaNatToBe32 r ++ ecdsaNatToBe32 s) := by
  have hdLen : (ecdsaNatToBe32 d).length = 32 := ecdsaNatToBeAux_len d 32 []
  have hkLen : (ecdsaNatToBe32 k).length = 32 := ecdsaNatToBeAux_len k 32 []
  have hdBe : ecdsaBeToNat (ecdsaNatToBe32 d) = d :=
    ecdsaBeToNat_natToBe32_lt (Nat.lt_trans hdn n256_lt_pow256)
  have hkBe : ecdsaBeToNat (ecdsaNatToBe32 k) = k :=
    ecdsaBeToNat_natToBe32_lt (Nat.lt_trans hkn n256_lt_pow256)
  have hinvEq : ordInvChain k = kInv := (p256_inv_n_eq_ordInvChain hkInvLt hkInv).2.symm
  have hsRef : ordMul (ordInvChain k) (ordAdd (digestToScalarP256 digest32) (ordMul d r)) = s := by
    rw [hinvEq, hsEq]
    unfold ordMul ordAdd
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm d r,
      Nat.mul_mod kInv, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_mod]
  unfold ecdsaP256SignFixedWithNonce
  simp only [hdLen, hdig, hkLen, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    hdBe, hkBe, ← hrEq, hsRef, beq_eq_false_iff_ne.mpr hrPtZ,
    show ordScalarValid d = true by simp [ordScalarValid, hd1, hdn],
    show ordScalarValid k = true by simp [ordScalarValid, hk1, hkn],
    show ordScalarValid r = true by simp [ordScalarValid, hr1, hrn],
    show ordScalarValid s = true by simp [ordScalarValid, hs1, hsn],
    Bool.not_true]

/-- **ECDSA-P256 Verify Reference Bridge (`bio_ecdsa_verify_eq_bssl_ref`):**
Any BIO verify computation producing `u1 = e * s⁻¹ mod n256`, `u2 = r * s⁻¹ mod n256`, and
point `P : XyzzPt` representing `sum = u1*G + u2*Q` matches `BoringSsl.Ref.ecdsaP256VerifyFixed`. -/
theorem bio_ecdsa_verify_eq_bssl_ref {pubSec1 digest32 : List UInt8}
    {qx qy r s sInv x y : Nat} {P : XyzzPt}
    (hdig : digest32.length = 32)
    (hpub : ecdsaP256DecodePubSec1 pubSec1 = some (qx, qy))
    (hr1 : 1 ≤ r) (hrn : r < n256) (hs1 : 1 ≤ s) (hsn : s < n256)
    (hsInvLt : sInv < n256) (hsInv : (s * sInv) % n256 = 1)
    (hP : P.representsAff x y)
    (hJ : jacRepresentsAff
      (jacAdd (ecdsaJacScalarMul (ordMul (digestToScalarP256 digest32) sInv) (ecdsaJacOfAff Gx Gy))
              (ecdsaJacScalarMul (ordMul r sInv) (ecdsaJacOfAff qx qy))) x y) :
    ecdsaP256VerifyFixed pubSec1 digest32 (ecdsaNatToBe32 r ++ ecdsaNatToBe32 s) =
      decide ((xyzzToAffPair P).1 % n256 = r) := by
  have hrLen : (ecdsaNatToBe32 r).length = 32 := ecdsaNatToBeAux_len r 32 []
  have hsLen : (ecdsaNatToBe32 s).length = 32 := ecdsaNatToBeAux_len s 32 []
  have hrsLen : (ecdsaNatToBe32 r ++ ecdsaNatToBe32 s).length = 64 := by simp [hrLen, hsLen]
  have htake : (ecdsaNatToBe32 r ++ ecdsaNatToBe32 s).take 32 = ecdsaNatToBe32 r := by
    rw [← hrLen, List.take_left]
  have hdrop : (ecdsaNatToBe32 r ++ ecdsaNatToBe32 s).drop 32 = ecdsaNatToBe32 s := by
    rw [← hrLen, List.drop_left]
  have hrBe : ecdsaBeToNat (ecdsaNatToBe32 r) = r :=
    ecdsaBeToNat_natToBe32_lt (Nat.lt_trans hrn n256_lt_pow256)
  have hsBe : ecdsaBeToNat (ecdsaNatToBe32 s) = s :=
    ecdsaBeToNat_natToBe32_lt (Nat.lt_trans hsn n256_lt_pow256)
  have hinvEq : ordInvChain s = sInv := (p256_inv_n_eq_ordInvChain hsInvLt hsInv).2.symm
  have haffX : (xyzzToAffPair P).1 =
      (jacToAffPair (jacAdd
        (ecdsaJacScalarMul (ordMul (digestToScalarP256 digest32) sInv) (ecdsaJacOfAff Gx Gy))
        (ecdsaJacScalarMul (ordMul r sInv) (ecdsaJacOfAff qx qy)))).1 :=
    congrArg Prod.fst (xyzz_representsAff_eq_jacToAffPair hP hJ)
  unfold ecdsaP256VerifyFixed
  simp only [hdig, hrsLen, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    hpub, htake, hdrop, hrBe, hsBe, hinvEq, beq_eq_false_iff_ne.mpr hJ.1,
    show ordScalarValid r = true by simp [ordScalarValid, hr1, hrn],
    show ordScalarValid s = true by simp [ordScalarValid, hs1, hsn],
    Bool.not_true, haffX]
  rfl

/-- **ECDH-P256 Reference Bridge (`bio_ecdh_xyzz_eq_p256ScalarMul`):**
Any BIO ECDH computation producing `P : XyzzPt` representing `k * (qx, qy)` matches both
`FiatCrypto.P256Ecc.p256ScalarMul` and `p256ScalarMulMont`. -/
theorem bio_ecdh_xyzz_eq_p256ScalarMul {P : XyzzPt} {k qx qy x y : Nat}
    (hP : P.representsAff x y)
    (hJ : jacRepresentsAff (ecdsaJacScalarMul k (ecdsaJacOfAff qx qy)) x y) :
    (xyzzToAffPair P).1 = (p256ScalarMul k qx qy).1 ∧
    (xyzzToAffPair P).1 = (p256ScalarMulMont k qx qy).1 := by
  have h1 : (xyzzToAffPair P).1 = (p256ScalarMul k qx qy).1 := by
    unfold p256ScalarMul
    exact congrArg Prod.fst (xyzz_representsAff_eq_jacToAffPair hP hJ)
  exact ⟨h1, h1.trans (congrArg Prod.fst (p256ScalarMulMont_eq_p256ScalarMul k qx qy)).symm⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr
