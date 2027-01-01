/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio.VerifySpecMath

/-!
# Exact `.rodata` Constants & Signed `2×4` Comb Table Certificate (`P256.XyzzEcdsa1Bio.RodataCert`)

Zero-Kraken-TCB certificate for all `284` 32-bit `.rodata` words (`0x0a6c..0x0edc`) of
`p256_1core_xyzz_ecdsa`:
1. `const_P` (`0x0a6c`, 8w) = `p256`, `const_N` (`0x0a8c`, 8w) = `n256`,
   `const_KN_lo4` (`0x0aac`, 4w) = `(2^256 - n256) % 2^128`,
   `const_e0_n_r2` (`0x0abc`, 8w) = `constE0NR2`.
2. Exact generator order `n256 · G = ∞` and `s · G = ∞ ↔ n256 ∣ s` on `AffPt`.
3. All `16` precomputed Montgomery affine entries of `tbl_2x4_lo[0..7]` (`0x0adc..0x0cdc`) and
   `tbl_2x4_hi[0..7]` (`0x0cdc..0x0edc`): every entry `(X_mont, Y_mont)` equals
   `(toMont x, toMont y)` where `(x, y)` is the exact affine point
   `affZMul (comb2x4EntrySignedScalar isHi idx) p256GAff` (strictly `< p256` and on NIST P-256).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

@[expose] public section

/-! ## 1. `.rodata` Slices & Scalar Constant Certificates -/

/-- `const_P` slice in `.rodata` (`0x0a6c`, words `0..7` of `.rodata`, IMEM words `667..674`). -/
noncomputable def roConstPWords : List (BitVec 32) := (xyzzRodataWords.drop 0).take 8

/-- `const_N` slice in `.rodata` (`0x0a8c`, words `8..15` of `.rodata`, IMEM words `675..682`). -/
noncomputable def roConstNWords : List (BitVec 32) := (xyzzRodataWords.drop 8).take 8

/-- `const_KN_lo4` slice in `.rodata` (`0x0aac`, words `16..19` of `.rodata`, IMEM `683..686`). -/
noncomputable def roConstKNLo4Words : List (BitVec 32) := (xyzzRodataWords.drop 16).take 4

/-- `const_e0_n_r2` slice in `.rodata` (`0x0abc`, words `20..27`, IMEM `687..694`). -/
noncomputable def roConstE0NR2Words : List (BitVec 32) := (xyzzRodataWords.drop 20).take 8

/-- `tbl_2x4` entry `(X_mont, Y_mont)` 8-word slices for `isHi ∈ {false, true}`, `idx < 8`. -/
noncomputable def roTbl2x4XWords (isHi : Bool) (idx : Nat) : List (BitVec 32) :=
  (xyzzRodataWords.drop (28 + (if isHi then 128 else 0) + 16 * idx)).take 8

noncomputable def roTbl2x4YWords (isHi : Bool) (idx : Nat) : List (BitVec 32) :=
  (xyzzRodataWords.drop (28 + (if isHi then 128 else 0) + 16 * idx + 8)).take 8

theorem roConst_lengths :
    roConstPWords.length = 8 ∧
    roConstNWords.length = 8 ∧
    roConstKNLo4Words.length = 4 ∧
    roConstE0NR2Words.length = 8 := by
  decide +kernel

theorem roConst_values_cert :
    xyzzWordsVal roConstPWords = p256 ∧
    xyzzWordsVal roConstNWords = n256 ∧
    xyzzWordsVal roConstKNLo4Words = (2 ^ 256 - n256) % 2 ^ 128 ∧
    xyzzWordsVal roConstE0NR2Words = constE0NR2 := by
  decide +kernel

theorem xyzzReadWords_constP {im : Imem} (him : XyzzImemLoaded im) :
    xyzzReadWords im 667 8 = roConstPWords :=
  xyzzReadWords_rodata him 0 8 (by decide)

theorem xyzzReadWords_constN {im : Imem} (him : XyzzImemLoaded im) :
    xyzzReadWords im 675 8 = roConstNWords :=
  xyzzReadWords_rodata him 8 8 (by decide)

theorem xyzzReadWords_constKNLo4 {im : Imem} (him : XyzzImemLoaded im) :
    xyzzReadWords im 683 4 = roConstKNLo4Words :=
  xyzzReadWords_rodata him 16 4 (by decide)

theorem xyzzReadWords_constE0NR2 {im : Imem} (him : XyzzImemLoaded im) :
    xyzzReadWords im 687 8 = roConstE0NR2Words :=
  xyzzReadWords_rodata him 20 8 (by decide)

theorem xyzzReadWords_tbl2x4X {im : Imem} (him : XyzzImemLoaded im) (isHi : Bool) (idx : Nat)
    (hidx : idx < 8) :
    xyzzReadWords im (695 + (if isHi then 128 else 0) + 16 * idx) 8 =
      roTbl2x4XWords isHi idx := by
  have h := xyzzReadWords_rodata him (28 + (if isHi then 128 else 0) + 16 * idx) 8
    (by cases isHi <;> simp <;> omega)
  rwa [show 667 + (28 + (if isHi then 128 else 0) + 16 * idx) =
    695 + (if isHi then 128 else 0) + 16 * idx by cases isHi <;> simp <;> omega] at h

theorem xyzzReadWords_tbl2x4Y {im : Imem} (him : XyzzImemLoaded im) (isHi : Bool) (idx : Nat)
    (hidx : idx < 8) :
    xyzzReadWords im (695 + (if isHi then 128 else 0) + 16 * idx + 8) 8 =
      roTbl2x4YWords isHi idx := by
  have h := xyzzReadWords_rodata him (28 + (if isHi then 128 else 0) + 16 * idx + 8) 8
    (by cases isHi <;> simp <;> omega)
  rwa [show 667 + (28 + (if isHi then 128 else 0) + 16 * idx + 8) =
    695 + (if isHi then 128 else 0) + 16 * idx + 8 by cases isHi <;> simp <;> omega] at h

/-! ## 2. Generator `G_aff`, Order `n256`, & Exact `2×4` Signed Comb Table Certificate -/

/-- NIST P-256 generator `G` in affine `AffPt` coordinates. -/
noncomputable def p256GAff : AffPt := jacToAff (ecdsaJacOfAff Gx Gy)

theorem p256GJac_onCurve : (ecdsaJacOfAff Gx Gy).onCurve :=
  ⟨⟨by decide, by decide, by decide⟩, Or.inr (by decide)⟩

theorem p256GAff_onCurve : p256GAff.onCurve :=
  jacToAff_onCurve p256GJac_onCurve

theorem p256GAff_eq : p256GAff = .pt Gx Gy :=
  jacToAff_ofAff (by decide) (by decide) ⟨by decide, by decide, by decide⟩

theorem p256GAff_ne_inf : p256GAff ≠ .inf := by
  rw [p256GAff_eq]
  intro h
  cases h

private theorem ecdsaJacScalarMul_n256_Z :
    (ecdsaJacScalarMul n256 (ecdsaJacOfAff Gx Gy)).Z % p256 = 0 := by
  decide +kernel

/-- Exact group order of the NIST P-256 generator `G`: `n256 · G = ∞`. -/
theorem affNMul_n256_G : affNMul n256 p256GAff = .inf := by
  have h := ecdsaJacScalarMul_toAff (k := n256) n256_lt_pow256 p256GJac_onCurve
  dsimp only [p256GAff]
  rw [← h]
  unfold jacToAff
  simp [ecdsaJacScalarMul_n256_Z]

theorem affZMul_n256_G : affZMul (n256 : Int) p256GAff = .inf :=
  affNMul_n256_G

theorem affNMul_mod_n256_G (k : Nat) :
    affNMul k p256GAff = affNMul (k % n256) p256GAff := by
  have hdiv : k = n256 * (k / n256) + k % n256 := (Nat.div_add_mod k n256).symm
  have hmul : ∀ q : Nat, affNMul (n256 * q) p256GAff = .inf := by
    intro q
    induction q with
    | zero => rfl
    | succ q' ih =>
      rw [Nat.mul_succ, affNMul_add p256GAff_onCurve, ih, affNMul_n256_G, affAdd_inf_left]
  calc affNMul k p256GAff
      = affNMul (n256 * (k / n256) + k % n256) p256GAff := congrArg (affNMul · p256GAff) hdiv
    _ = affNMul (k % n256) p256GAff := by
      rw [affNMul_add p256GAff_onCurve, hmul, affAdd_inf_left]

theorem affZMul_mod_n256_G (z : Int) :
    affZMul z p256GAff = affNMul (z.emod (n256 : Int)).toNat p256GAff := by
  have hnn : 0 ≤ z.emod (n256 : Int) :=
    Int.emod_nonneg z (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt n256_pos))
  have hq : z = (n256 : Int) * (z.ediv (n256 : Int)) + z.emod (n256 : Int) :=
    (Int.mul_ediv_add_emod z (n256 : Int)).symm
  have hmul : ∀ q : Int, affZMul ((n256 : Int) * q) p256GAff = .inf := by
    intro q
    have hnat : ∀ m : Nat, affNMul (n256 * m) p256GAff = .inf := by
      intro m
      induction m with
      | zero => rfl
      | succ m' ih =>
        rw [Nat.mul_succ, affNMul_add p256GAff_onCurve, ih, affNMul_n256_G, affAdd_inf_left]
    cases q with
    | ofNat m => exact hnat m
    | negSucc m =>
      have hneg : (n256 : Int) * Int.negSucc m = -((n256 * (m + 1) : Nat) : Int) := by
        rw [Int.negSucc_eq, Int.mul_neg]
        push_cast
        rfl
      rw [hneg, affZMul_neg p256GAff_onCurve]
      change affNeg (affNMul (n256 * (m + 1)) p256GAff) = .inf
      rw [hnat (m + 1)]
      rfl
  calc affZMul z p256GAff
      = affZMul ((n256 : Int) * (z.ediv (n256 : Int)) + z.emod (n256 : Int)) p256GAff :=
        congrArg (affZMul · p256GAff) hq
    _ = affZMul (z.emod (n256 : Int)) p256GAff := by
        rw [affZMul_add p256GAff_onCurve, hmul, affAdd_inf_left]
    _ = affNMul (z.emod (n256 : Int)).toNat p256GAff := by
        have hcast : z.emod (n256 : Int) = ((z.emod (n256 : Int)).toNat : Int) :=
          (Int.toNat_of_nonneg hnn).symm
        rw [hcast]
        rfl

private theorem affNMul_eq_inf_of_gcd (a b : Nat)
    (ha : affNMul a p256GAff = .inf) (hb : affNMul b p256GAff = .inf) :
    affNMul (Nat.gcd a b) p256GAff = .inf := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0
      simpa using ha
    · have hmod : affNMul (a % b) p256GAff = .inf := by
        have hq : ∀ m : Nat, affNMul (b * m) p256GAff = .inf := by
          intro m
          induction m with
          | zero => rfl
          | succ m' ihm =>
            rw [Nat.mul_succ, affNMul_add p256GAff_onCurve, ihm, hb, affAdd_inf_left]
        have hdiv : a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
        rw [hdiv, affNMul_add p256GAff_onCurve, hq, affAdd_inf_left] at ha
        exact ha
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      exact ih (a % b) (Nat.mod_lt a (Nat.pos_of_ne_zero hb0)) b hb hmod

private theorem affNMul_eq_inf_imp_zero_of_prime {q r : Nat}
    (hqPrime : ∀ d, d ∣ q → d = 1 ∨ d = q) (hqInf : affNMul q p256GAff = .inf)
    (hrLt : r < q) (hrInf : affNMul r p256GAff = .inf) : r = 0 := by
  by_cases hr0 : r = 0
  · exact hr0
  · have hgcd : affNMul (Nat.gcd r q) p256GAff = .inf :=
      affNMul_eq_inf_of_gcd r q hrInf hqInf
    rcases hqPrime (Nat.gcd r q) (Nat.gcd_dvd_right r q) with h1 | hq
    · rw [h1] at hgcd
      exact absurd hgcd p256GAff_ne_inf
    · have hle : Nat.gcd r q ≤ r :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) (Nat.gcd_dvd_left r q)
      omega

/-- Because `n256` is prime (`P256FieldMath.n256_isPrime`) and `G ≠ ∞`,
`s · G = ∞` holds iff `n256 ∣ s` (`s.emod n256 = 0`). -/
theorem affZMul_G_eq_inf_iff (s : Int) :
    affZMul s p256GAff = .inf ↔ s.emod (n256 : Int) = 0 := by
  constructor
  · intro hinf
    rw [affZMul_mod_n256_G] at hinf
    let r := (s.emod (n256 : Int)).toNat
    have hnn : 0 ≤ s.emod (n256 : Int) :=
      Int.emod_nonneg s (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt n256_pos))
    have hrLt : r < n256 := by
      have hlt : s.emod (n256 : Int) < (n256 : Int) :=
        Int.emod_lt_of_pos s (Int.ofNat_lt.mpr n256_pos)
      omega
    have hr0 : r = 0 :=
      affNMul_eq_inf_imp_zero_of_prime n256_isPrime.2 affNMul_n256_G hrLt hinf
    omega
  · intro hmod
    rw [affZMul_mod_n256_G, hmod]
    rfl

/-- Iterated Jacobian doubling (`2^e · P`). -/
noncomputable def jacDblN : Nat → JacPt → JacPt
  | 0, P => P
  | n + 1, P => jacDouble (jacDblN n P)

theorem jacDblN_onCurve {P : JacPt} (hP : P.onCurve) : ∀ e, (jacDblN e P).onCurve
  | 0 => hP
  | e + 1 => jacDouble_onCurve (jacDblN_onCurve hP e)

theorem jacDblN_toAff {P : JacPt} (hP : P.onCurve) :
    ∀ e, jacToAff (jacDblN e P) = affNMul (2 ^ e) (jacToAff P)
  | 0 => by simp [jacDblN, affNMul, affAdd_inf_left]
  | e + 1 => by
    rw [jacDblN, jacDouble_toAff (jacDblN_onCurve hP e), jacDblN_toAff hP e,
      Nat.pow_succ, Nat.mul_comm, affNMul_two_mul (jacToAff_onCurve hP)]

/-- Signed scalar represented by `tbl_2x4_{lo,hi}[idx]`:
`+2^{offs[3]} + (±1)·2^{offs[2]} + (±1)·2^{offs[1]} + (±1)·2^{offs[0]}`
where `offs = if isHi then [32, 96, 160, 224] else [0, 64, 128, 192]`. -/
noncomputable def comb2x4EntrySignedScalar (isHi : Bool) (idx : Nat) : Int :=
  let base := if isHi then 32 else 0
  let s0 : Int := if idx % 2 = 1 then (2 ^ base : Int) else -(2 ^ base : Int)
  let s1 : Int := if (idx / 2) % 2 = 1 then (2 ^ (base + 64) : Int) else -(2 ^ (base + 64) : Int)
  let s2 : Int := if (idx / 4) % 2 = 1 then (2 ^ (base + 128) : Int) else -(2 ^ (base + 128) : Int)
  let s3 : Int := (2 ^ (base + 192) : Int)
  s3 + s2 + s1 + s0

/-- Jacobian point computed directly from `2^{base+64k}·G` (only 224 doublings + 3 adds!). -/
noncomputable def comb2x4EntryJacPt (isHi : Bool) (idx : Nat) : JacPt :=
  let base := if isHi then 32 else 0
  let p0 := jacDblN base (ecdsaJacOfAff Gx Gy)
  let p1 := jacDblN 64 p0
  let p2 := jacDblN 64 p1
  let p3 := jacDblN 64 p2
  let t0 := if idx % 2 = 1 then p0 else jacNeg p0
  let t1 := if (idx / 2) % 2 = 1 then p1 else jacNeg p1
  let t2 := if (idx / 4) % 2 = 1 then p2 else jacNeg p2
  jacAdd (jacAdd (jacAdd p3 t2) t1) t0

private theorem jacDblN_add (a b : Nat) (P : JacPt) :
    jacDblN a (jacDblN b P) = jacDblN (a + b) P := by
  induction a with
  | zero => simp [jacDblN]
  | succ k ih =>
    rw [jacDblN, ih, Nat.succ_add, jacDblN]

private theorem jacNeg_toAff {P : JacPt} :
    jacToAff (jacNeg P) = affNeg (jacToAff P) := by
  by_cases hZ : P.Z % p256 = 0
  · have hZ' : (jacNeg P).Z % p256 = 0 := by simpa [jacNeg] using hZ
    simp [jacToAff, hZ, hZ', affNeg]
  · have hZ' : (jacNeg P).Z % p256 ≠ 0 := by simpa [jacNeg] using hZ
    rw [jacToAff_eq_pair hZ', jacToAff_eq_pair hZ]
    simp only [affNeg, jacNeg]
    have hInvEq : fpInv (P.Z % p256) = fpInv P.Z := by
      unfold fpInv
      rw [← Nat.pow_mod]
    rw [hInvEq]
    congr 1
    · unfold fpMul
      rw [Nat.mod_mul_mod]
    · let inv3 := fpMul (fpSqr (fpInv P.Z)) (fpInv P.Z)
      change ((p256 - P.Y % p256) % p256 * inv3) % p256 = (p256 - (P.Y * inv3) % p256 % p256) % p256
      rw [Nat.mod_mod, Nat.mod_mul_mod]
      have hYlt : P.Y % p256 < p256 := Nat.mod_lt _ p256_pos
      have hPlt : (P.Y * inv3) % p256 < p256 := Nat.mod_lt _ p256_pos
      have h1 : (((p256 - P.Y % p256) * inv3 : Nat) : Int) =
          ((p256 : Int) - ((P.Y % p256 : Nat) : Int)) * (inv3 : Int) := by
        push_cast [Nat.le_of_lt hYlt]
        rfl
      have h2 : (((p256 - (P.Y * inv3) % p256 : Nat) : Int)) =
          (p256 : Int) - (((P.Y * inv3) % p256 : Nat) : Int) := by
        push_cast [Nat.le_of_lt hPlt]
        rfl
      have hpy : ((P.Y % p256 : Nat) : Int) =
          (P.Y : Int) - (p256 : Int) * ((P.Y / p256 : Nat) : Int) := by
        have hdm := Nat.div_add_mod P.Y p256
        omega
      have hpr : (((P.Y * inv3) % p256 : Nat) : Int) =
          (P.Y : Int) * (inv3 : Int) - (p256 : Int) * (((P.Y * inv3) / p256 : Nat) : Int) := by
        have hdm := Nat.div_add_mod (P.Y * inv3) p256
        omega
      have hI : (((p256 - P.Y % p256) * inv3 : Nat) : Int) % (p256 : Int) =
          ((p256 - (P.Y * inv3) % p256 : Nat) : Int) % (p256 : Int) := by
        rw [h1, h2, hpy, hpr]
        have hdvd : (p256 : Int) ∣
            (((p256 : Int) - ((P.Y : Int) - (p256 : Int) * ((P.Y / p256 : Nat) : Int))) *
              (inv3 : Int) -
            ((p256 : Int) - ((P.Y : Int) * (inv3 : Int) -
              (p256 : Int) * (((P.Y * inv3) / p256 : Nat) : Int)))) := by
          refine ⟨(1 + ((P.Y / p256 : Nat) : Int)) * (inv3 : Int) -
            1 - (((P.Y * inv3) / p256 : Nat) : Int), ?_⟩
          grind
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
      exact_mod_cast hI

theorem comb2x4EntryJacPt_toAff (isHi : Bool) (idx : Nat) :
    jacToAff (comb2x4EntryJacPt isHi idx) =
      affZMul (comb2x4EntrySignedScalar isHi idx) p256GAff := by
  unfold comb2x4EntryJacPt comb2x4EntrySignedScalar
  dsimp only
  let base := if isHi then 32 else 0
  have hp0 : (jacDblN base (ecdsaJacOfAff Gx Gy)).onCurve := jacDblN_onCurve p256GJac_onCurve base
  have hp1 : (jacDblN 64 (jacDblN base (ecdsaJacOfAff Gx Gy))).onCurve := jacDblN_onCurve hp0 64
  have hp2 : (jacDblN 64 (jacDblN 64 (jacDblN base (ecdsaJacOfAff Gx Gy)))).onCurve :=
    jacDblN_onCurve hp1 64
  have hp3 : (jacDblN 64 (jacDblN 64 (jacDblN 64 (jacDblN base (ecdsaJacOfAff Gx Gy))))).onCurve :=
    jacDblN_onCurve hp2 64
  have ht0 : (if idx % 2 = 1 then jacDblN base (ecdsaJacOfAff Gx Gy)
      else jacNeg (jacDblN base (ecdsaJacOfAff Gx Gy))).onCurve := by
    split
    · exact hp0
    · exact jacNeg_onCurve hp0
  have ht1 : (if (idx / 2) % 2 = 1 then jacDblN 64 (jacDblN base (ecdsaJacOfAff Gx Gy))
      else jacNeg (jacDblN 64 (jacDblN base (ecdsaJacOfAff Gx Gy)))).onCurve := by
    split
    · exact hp1
    · exact jacNeg_onCurve hp1
  have ht2 : (if (idx / 4) % 2 = 1
      then jacDblN 64 (jacDblN 64 (jacDblN base (ecdsaJacOfAff Gx Gy)))
      else jacNeg (jacDblN 64 (jacDblN 64 (jacDblN base (ecdsaJacOfAff Gx Gy))))).onCurve := by
    split
    · exact hp2
    · exact jacNeg_onCurve hp2
  change jacToAff (jacAdd (jacAdd (jacAdd (jacDblN 64 (jacDblN 64 (jacDblN 64
      (jacDblN base (ecdsaJacOfAff Gx Gy))))) _) _) _) = _
  rw [jacAdd_toAff (jacAdd_onCurve (jacAdd_onCurve hp3 ht2) ht1) ht0,
    jacAdd_toAff (jacAdd_onCurve hp3 ht2) ht1, jacAdd_toAff hp3 ht2]
  have hG0 : jacToAff (jacDblN base (ecdsaJacOfAff Gx Gy)) =
      affZMul (2 ^ base : Int) p256GAff := by
    rw [jacDblN_toAff p256GJac_onCurve base]
    rfl
  have hG1 : jacToAff (jacDblN 64 (jacDblN base (ecdsaJacOfAff Gx Gy))) =
      affZMul (2 ^ (base + 64) : Int) p256GAff := by
    rw [jacDblN_add, show 64 + base = base + 64 by omega, jacDblN_toAff p256GJac_onCurve]
    rfl
  have hG2 : jacToAff (jacDblN 64 (jacDblN 64 (jacDblN base (ecdsaJacOfAff Gx Gy)))) =
      affZMul (2 ^ (base + 128) : Int) p256GAff := by
    rw [jacDblN_add, jacDblN_add, show 64 + 64 + base = base + 128 by omega,
      jacDblN_toAff p256GJac_onCurve]
    rfl
  have hG3 : jacToAff (jacDblN 64 (jacDblN 64 (jacDblN 64 (jacDblN base (ecdsaJacOfAff Gx Gy))))) =
      affZMul (2 ^ (base + 192) : Int) p256GAff := by
    rw [jacDblN_add, jacDblN_add, jacDblN_add, show 64 + 64 + 64 + base = base + 192 by omega,
      jacDblN_toAff p256GJac_onCurve]
    rfl
  have hT0 : jacToAff (if idx % 2 = 1 then jacDblN base (ecdsaJacOfAff Gx Gy)
      else jacNeg (jacDblN base (ecdsaJacOfAff Gx Gy))) =
      affZMul (if idx % 2 = 1 then (2 ^ base : Int) else -(2 ^ base : Int)) p256GAff := by
    split
    · exact hG0
    · rw [jacNeg_toAff, hG0, ← affZMul_neg p256GAff_onCurve]
  have hT1 : jacToAff (if (idx / 2) % 2 = 1 then jacDblN 64 (jacDblN base (ecdsaJacOfAff Gx Gy))
      else jacNeg (jacDblN 64 (jacDblN base (ecdsaJacOfAff Gx Gy)))) =
      affZMul (if (idx / 2) % 2 = 1 then (2 ^ (base + 64) : Int)
        else -(2 ^ (base + 64) : Int)) p256GAff := by
    split
    · exact hG1
    · rw [jacNeg_toAff, hG1, ← affZMul_neg p256GAff_onCurve]
  have hT2 : jacToAff (if (idx / 4) % 2 = 1
      then jacDblN 64 (jacDblN 64 (jacDblN base (ecdsaJacOfAff Gx Gy)))
      else jacNeg (jacDblN 64 (jacDblN 64 (jacDblN base (ecdsaJacOfAff Gx Gy))))) =
      affZMul (if (idx / 4) % 2 = 1 then (2 ^ (base + 128) : Int)
        else -(2 ^ (base + 128) : Int)) p256GAff := by
    split
    · exact hG2
    · rw [jacNeg_toAff, hG2, ← affZMul_neg p256GAff_onCurve]
  rw [hG3, hT2, hT1, hT0, ← affZMul_add p256GAff_onCurve, ← affZMul_add p256GAff_onCurve,
    ← affZMul_add p256GAff_onCurve]

/-- Decidable check verifying all 16 `tbl_2x4_{lo,hi}[0..7]` Montgomery affine points in `.rodata`
against `comb2x4EntryJacPt`. -/
noncomputable def checkOneTbl2x4Entry (isHi : Bool) (idx : Nat) : Bool :=
  let P := comb2x4EntryJacPt isHi idx
  let (rx, ry) := jacToAffPair P
  decide (P.Z % p256 ≠ 0) &&
  decide ((roTbl2x4XWords isHi idx).length = 8) &&
  decide ((roTbl2x4YWords isHi idx).length = 8) &&
  decide (xyzzWordsVal (roTbl2x4XWords isHi idx) = toMont rx) &&
  decide (xyzzWordsVal (roTbl2x4YWords isHi idx) = toMont ry)

noncomputable def checkAllTbl2x4Entries : Bool :=
  (List.range 8).all (fun i => checkOneTbl2x4Entry false i && checkOneTbl2x4Entry true i)

theorem checkAllTbl2x4Entries_ok : checkAllTbl2x4Entries = true := by
  decide +kernel

private theorem jacToAffPair_lt (P : JacPt) :
    (jacToAffPair P).1 < p256 ∧ (jacToAffPair P).2 < p256 :=
  ⟨Nat.mod_lt _ p256_pos, Nat.mod_lt _ p256_pos⟩

/-- **Exact Signed `2×4` Comb Table Certificate (`roTbl2x4_cert`):**
For every `isHi ∈ {false, true}` and every `idx < 8`, the 16 words in `.rodata` at
`tbl_2x4_{lo,hi}[idx]` decode to `(toMont x, toMont y)` where `(x, y)` is the exact canonical
affine coordinate pair of `affZMul (comb2x4EntrySignedScalar isHi idx) p256GAff` (`x, y < p256`).
-/
theorem roTbl2x4_cert (isHi : Bool) (idx : Nat) (hidx : idx < 8) :
    ∃ rx ry : Nat,
      (roTbl2x4XWords isHi idx).length = 8 ∧
      (roTbl2x4YWords isHi idx).length = 8 ∧
      xyzzWordsVal (roTbl2x4XWords isHi idx) = toMont rx ∧
      xyzzWordsVal (roTbl2x4YWords isHi idx) = toMont ry ∧
      rx < p256 ∧ ry < p256 ∧
      affZMul (comb2x4EntrySignedScalar isHi idx) p256GAff = .pt rx ry := by
  have hall := List.all_eq_true.mp checkAllTbl2x4Entries_ok idx (List.mem_range.mpr hidx)
  simp only [Bool.and_eq_true] at hall
  have hone : checkOneTbl2x4Entry isHi idx = true := by
    cases isHi
    · exact hall.1
    · exact hall.2
  unfold checkOneTbl2x4Entry at hone
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hone
  rcases hone with ⟨⟨⟨⟨hZ, hxl⟩, hyl⟩, hxEq⟩, hyEq⟩
  have hAff := comb2x4EntryJacPt_toAff isHi idx
  have hlt := jacToAffPair_lt (comb2x4EntryJacPt isHi idx)
  generalize hP : comb2x4EntryJacPt isHi idx = P at hZ hxEq hyEq hAff hlt
  have hAff' : jacToAff P = .pt (jacToAffPair P).1 (jacToAffPair P).2 := by
    unfold jacToAff
    simp [hZ]
  rw [hAff'] at hAff
  exact ⟨(jacToAffPair P).1, (jacToAffPair P).2,
    hxl, hyl, hxEq, hyEq, hlt.1, hlt.2, hAff.symm⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
