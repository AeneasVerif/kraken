/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384Math

/-!
# Pure NIST P-384 Jacobian Curve & Shamir Dual-Scalar Multiplication Specification
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384CurveMath`)

Strictly `<= std3`, zero `sorry`, zero Kraken imports. Connects BaoWeb `p384_verify.rs`'s
Montgomery-domain Jacobian formulas (`curve_rhs`, `pt_double`, `pt_add`, `jac_to_affine`, and
384-bit Shamir's trick `u1*G + u2*Q` including the `Q = -G` / `gq = none` edge case) directly to
`FiatCrypto.P384Ecc.CurveMath` (`jacDouble`, `jacAdd`, `jacToAffPair`, `JacPt.onCurve`)!
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open LeanQbe.T.Examples.FiatCrypto.P384Ecc

@[expose] public section

/-! ## 0. Small Modular Arithmetic Helpers -/

theorem fpEq_of_intMod {a b : Nat} (ha : a < p384) (hb : b < p384)
    (h : (a : Int) % (p384 : Int) = (b : Int) % (p384 : Int)) : a = b := by
  have hN : a % p384 = b % p384 := by exact_mod_cast h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hN

theorem fpSqr_lt (a : Nat) : fpSqr a < p384 := Nat.mod_lt _ p384_pos
theorem fpSub_lt (a b : Nat) : fpSub a b < p384 := Nat.mod_lt _ p384_pos
theorem fpMul_lt (a b : Nat) : fpMul a b < p384 := Nat.mod_lt _ p384_pos
theorem montMul_lt (a b : Nat) : montMul a b < p384 := Nat.mod_lt _ p384_pos
theorem montSqr_lt (a : Nat) : montSqr a < p384 := Nat.mod_lt _ p384_pos
theorem fromMont_lt (a : Nat) : fromMont a < p384 := Nat.mod_lt _ p384_pos
theorem fpInv_lt (a : Nat) : fpInv a < p384 := Nat.mod_lt _ p384_pos

private theorem mod_int_add {a b a' b' : Int}
    (ha : a % (p384 : Int) = a' % p384) (hb : b % (p384 : Int) = b' % p384) :
    (a + b) % (p384 : Int) = (a' + b') % p384 := by
  rw [Int.add_emod, ha, hb, ← Int.add_emod]

private theorem mod_int_sub {a b a' b' : Int}
    (ha : a % (p384 : Int) = a' % p384) (hb : b % (p384 : Int) = b' % p384) :
    (a - b) % (p384 : Int) = (a' - b') % p384 := by
  rw [Int.sub_emod, ha, hb, ← Int.sub_emod]

private theorem mod_int_mul {a b a' b' : Int}
    (ha : a % (p384 : Int) = a' % p384) (hb : b % (p384 : Int) = b' % p384) :
    (a * b) % (p384 : Int) = (a' * b') % p384 := by
  rw [Int.mul_emod, ha, hb, ← Int.mul_emod]

/-! ## 1. Curve Right-Hand Side `x^3 - 3x + b (mod p384)` -/

/-- Standard-domain Weierstrass RHS `x^3 - 3x + b384 mod p384`. -/
def curveRhsFp (x : Nat) : Nat :=
  let x3 := fpMul (fpSqr x) x
  let threeX := fpAdd (fpAdd x x) x
  fpAdd (fpSub x3 threeX) b384

/-- Montgomery-domain Weierstrass RHS matching `p384_verify.rs::curve_rhs`. -/
def curveRhsMont (xm : Nat) : Nat :=
  let x3 := montMul (montSqr xm) xm
  let threeX := fpAdd (fpAdd xm xm) xm
  fpAdd (fpSub x3 threeX) (toMont b384)

theorem curveRhsMont_lt (xm : Nat) : curveRhsMont xm < p384 := Nat.mod_lt _ p384_pos
theorem curveRhsFp_lt (x : Nat) : curveRhsFp x < p384 := Nat.mod_lt _ p384_pos

theorem fromMont_curveRhsMont (xm : Nat) :
    fromMont (curveRhsMont xm) = curveRhsFp (fromMont xm) := by
  unfold curveRhsMont curveRhsFp
  rw [fromMont_fpAdd, fromMont_fpSub, fromMont_montMul, fromMont_montSqr,
    fromMont_fpAdd, fromMont_fpAdd, fromMont_toMont]
  have hb : b384 % p384 = b384 := by decide
  rw [hb]

theorem curveRhsFp_int_cast (x : Nat) :
    ((curveRhsFp x : Nat) : Int) % (p384 : Int) =
      (((x : Int) * x * x - 3 * x + b384)) % (p384 : Int) := by
  unfold curveRhsFp
  have h1 : ((fpMul (fpSqr x) x : Nat) : Int) % p384 = ((x : Int) * x * x) % p384 := by
    rw [fpMul_int_cast]
    exact mod_int_mul (fpSqr_int_cast x) rfl
  have h2 : ((fpAdd (fpAdd x x) x : Nat) : Int) % p384 = (3 * (x : Int)) % p384 := by
    rw [fpAdd_int_cast]
    have h2a := mod_int_add (fpAdd_int_cast x x) (b := (x : Int)) (b' := (x : Int)) rfl
    rw [h2a]
    congr 1; omega
  have h3 : ((fpSub (fpMul (fpSqr x) x) (fpAdd (fpAdd x x) x) : Nat) : Int) % p384 =
      ((x : Int) * x * x - 3 * x) % p384 := by
    rw [fpSub_int_cast]; exact mod_int_sub h1 h2
  rw [fpAdd_int_cast]
  exact mod_int_add h3 rfl

theorem curveRhsFp_eq_affRhs (x : Nat) :
    curveRhsFp x = fpAdd (fpAdd (fpMul (fpSqr x) x) (fpMul a384 x)) b384 := by
  apply fpEq_of_intMod (curveRhsFp_lt x) (fpAdd_lt _ _)
  rw [curveRhsFp_int_cast, fpAdd_int_cast]
  have h1 : ((fpMul (fpSqr x) x : Nat) : Int) % p384 = ((x : Int) * x * x) % p384 := by
    rw [fpMul_int_cast]; exact mod_int_mul (fpSqr_int_cast x) rfl
  have h2 : ((fpMul a384 x : Nat) : Int) % p384 = (-(3 * (x : Int))) % p384 := by
    rw [fpMul_int_cast]
    have ha : ((a384 : Nat) : Int) % p384 = (-3 : Int) % p384 := by decide
    have hm := mod_int_mul ha (b := (x : Int)) (b' := (x : Int)) rfl
    rw [hm]; congr 1
  have h3 : ((fpAdd (fpMul (fpSqr x) x) (fpMul a384 x) : Nat) : Int) % p384 =
      ((x : Int) * x * x - 3 * x) % p384 := by
    rw [fpAdd_int_cast]
    have ha := mod_int_add h1 h2
    rw [ha]; congr 1
  exact (mod_int_add h3 (b := (b384 : Int)) (b' := (b384 : Int)) rfl).symm

theorem curveRhsFp_eq_onCurve {x y : Nat} (hx : x < p384) (hy : y < p384) :
    fpSqr y = curveRhsFp x ↔ (AffPt.pt x y).onCurve := by
  unfold AffPt.onCurve
  rw [curveRhsFp_eq_affRhs]
  exact ⟨fun h => ⟨hx, hy, h⟩, fun h => h.2.2⟩

/-! ## 2. Exact Jacobian Montgomery Operations (`pt_double`, `pt_add`, `jac_to_affine`) -/

/-- Exact Montgomery-domain Jacobian doubling matching `p384_verify.rs::pt_double` (EFD
`dbl-2001-b`). -/
def ptDoubleMont (P : JacPt) : JacPt :=
  if P.Z = 0 ∨ P.Y = 0 then JacPt.inf
  else
    let delta := montSqr P.Z
    let gamma := montSqr P.Y
    let beta := montMul P.X gamma
    let t1 := fpSub P.X delta
    let t2 := fpAdd P.X delta
    let t3 := montMul t1 t2
    let alpha := fpAdd (fpAdd t3 t3) t3
    let beta2 := fpAdd beta beta
    let beta4 := fpAdd beta2 beta2
    let beta8 := fpAdd beta4 beta4
    let x3 := fpSub (montSqr alpha) beta8
    let g2 := montSqr gamma
    let g2_2 := fpAdd g2 g2
    let g2_4 := fpAdd g2_2 g2_2
    let g2_8 := fpAdd g2_4 g2_4
    let y3 := fpSub (montMul alpha (fpSub beta4 x3)) g2_8
    let z3 := fpAdd (montMul P.Y P.Z) (montMul P.Y P.Z)
    ⟨x3, y3, z3⟩

/-- Exact Montgomery-domain mixed Jacobian + Affine point addition matching
`p384_verify.rs::pt_add`. -/
def ptAddMixedMont (P : JacPt) (Q : Nat × Nat) : JacPt :=
  if P.Z = 0 then ⟨Q.1, Q.2, p384RMod⟩
  else
    let z1z1 := montSqr P.Z
    let u2 := montMul Q.1 z1z1
    let s2 := montMul Q.2 (montMul P.Z z1z1)
    let h := fpSub u2 P.X
    let r := fpSub s2 P.Y
    if h = 0 then
      if r = 0 then ptDoubleMont P else JacPt.inf
    else
      let hh := montSqr h
      let hhh := montMul h hh
      let v := montMul P.X hh
      let x3 := fpSub (fpSub (montSqr r) hhh) (fpAdd v v)
      let y3 := fpSub (montMul r (fpSub v x3)) (montMul P.Y hhh)
      let z3 := montMul P.Z h
      ⟨x3, y3, z3⟩

/-- Exact Montgomery-domain Jacobian-to-affine conversion matching
`p384_verify.rs::jac_to_affine`. -/
def jacToAffineMont (P : JacPt) : Option (Nat × Nat) :=
  if P.Z = 0 then none
  else
    let zInv := montPowSpec montMul P.Z (p384 - 2) p384RMod
    let zInv2 := montSqr zInv
    let zInv3 := montMul zInv2 zInv
    some (montMul P.X zInv2, montMul P.Y zInv3)

theorem ptDoubleMont_canonical (P : JacPt) : (ptDoubleMont P).canonical := by
  unfold ptDoubleMont JacPt.canonical JacPt.inf
  split
  · exact ⟨p384_pos, p384_pos, p384_pos⟩
  · exact ⟨fpSub_lt _ _, fpSub_lt _ _, fpAdd_lt _ _⟩

theorem ptAddMixedMont_canonical {P : JacPt} {Q : Nat × Nat}
    (hQ : Q.1 < p384 ∧ Q.2 < p384) : (ptAddMixedMont P Q).canonical := by
  unfold ptAddMixedMont
  by_cases hZ : P.Z = 0
  · simp only [hZ, ↓reduceIte]
    exact ⟨hQ.1, hQ.2, p384RMod_lt⟩
  · simp only [hZ, ↓reduceIte]
    split
    · split
      · exact ptDoubleMont_canonical P
      · exact ⟨p384_pos, p384_pos, p384_pos⟩
    · exact ⟨fpSub_lt _ _, fpSub_lt _ _, montMul_lt _ _⟩

/-- Projective equivalence of two `JacPt`s (both `∞` if `Z % p384 = 0`, else identical
coordinates). -/
def jacEqOrInf (P Q : JacPt) : Prop :=
  (P.Z % p384 = 0 ∧ Q.Z % p384 = 0) ∨ P = Q

private theorem montSqr_add_sub_eq_dbl_mul (y z : Nat) :
    fpSub (fpSub (montSqr (fpAdd y z)) (montSqr y)) (montSqr z) =
      fpAdd (montMul y z) (montMul y z) := by
  have hF : fromMont (fpSub (fpSub (montSqr (fpAdd y z)) (montSqr y)) (montSqr z)) =
      fromMont (fpAdd (montMul y z) (montMul y z)) := by
    rw [fromMont_fpSub, fromMont_fpSub, fromMont_montSqr, fromMont_fpAdd,
      fromMont_montSqr, fromMont_montSqr, fromMont_fpAdd, fromMont_montMul]
    let a := fromMont y
    let b := fromMont z
    apply fpEq_of_intMod (fpSub_lt _ _) (fpAdd_lt _ _)
    have hS1 : ((fpSqr (fpAdd a b) : Nat) : Int) % p384 =
        (((a : Int) + b) * ((a : Int) + b)) % p384 := by
      rw [fpSqr_int_cast]; exact mod_int_mul (fpAdd_int_cast a b) (fpAdd_int_cast a b)
    have hL1 : ((fpSub (fpSqr (fpAdd a b)) (fpSqr a) : Nat) : Int) % p384 =
        (((a : Int) + b) * ((a : Int) + b) - (a : Int) * a) % p384 := by
      rw [fpSub_int_cast]; exact mod_int_sub hS1 (fpSqr_int_cast a)
    have hL2 : ((fpSub (fpSub (fpSqr (fpAdd a b)) (fpSqr a)) (fpSqr b) : Nat) : Int) % p384 =
        ((((a : Int) + b) * ((a : Int) + b) - (a : Int) * a) - (b : Int) * b) % p384 := by
      rw [fpSub_int_cast]; exact mod_int_sub hL1 (fpSqr_int_cast b)
    have hR1 : ((fpAdd (fpMul a b) (fpMul a b) : Nat) : Int) % p384 =
        ((a : Int) * b + (a : Int) * b) % p384 := by
      rw [fpAdd_int_cast]; exact mod_int_add (fpMul_int_cast a b) (fpMul_int_cast a b)
    rw [hL2, hR1]
    congr 1
    have : ((a : Int) + b) * ((a : Int) + b) =
        (a : Int) * a + (b : Int) * b + ((a : Int) * b + (a : Int) * b) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (b : Int) (a : Int)]; omega
    omega
  have hTo := congrArg toMont hF
  rw [toMont_fromMont, toMont_fromMont, Nat.mod_eq_of_lt (fpSub_lt _ _),
    Nat.mod_eq_of_lt (fpAdd_lt _ _)] at hTo
  exact hTo

/-- `ptDoubleMont` agrees with `FiatCrypto.P384Ecc.CurveMath.jacDoubleMont` up to `∞`
normalization (`Z = 0`). -/
theorem ptDoubleMont_equiv_jacDoubleMont (P : JacPt) :
    jacEqOrInf (ptDoubleMont P) (jacDoubleMont P) := by
  unfold ptDoubleMont
  by_cases hInf : P.Z = 0 ∨ P.Y = 0
  · simp only [hInf, ↓reduceIte]
    left
    refine ⟨by simp [JacPt.inf], ?_⟩
    have hFrom : (jacDouble (jacFromMont P)).Z = 0 := by
      rcases hInf with hZ | hY
      · exact jacDouble_inf (by simp [jacFromMont, hZ, fromMont_zero])
      · exact jacDouble_two_torsion (by simp [jacFromMont, hY, fromMont_zero])
    have hC := jacFromMont_double P
    have hZ0 : fromMont (jacDoubleMont P).Z = 0 := by
      simpa [jacFromMont] using (congrArg JacPt.Z hC).trans hFrom
    exact (fromMont_eq_zero_iff _).mp hZ0
  · simp only [hInf, ↓reduceIte]
    right
    unfold jacDoubleMont
    dsimp only
    congr 1
    exact (montSqr_add_sub_eq_dbl_mul P.Y P.Z).symm

/-- `ptDoubleMont` commutes with `jacFromMont` into `jacDouble` (up to `∞`). -/
theorem jacFromMont_ptDoubleMont (P : JacPt) :
    jacEqOrInf (jacFromMont (ptDoubleMont P)) (jacDouble (jacFromMont P)) := by
  rcases ptDoubleMont_equiv_jacDoubleMont P with ⟨hZ1, hZ2⟩ | hEq
  · left
    have hC := jacFromMont_double P
    refine ⟨?_, ?_⟩
    · have : fromMont (ptDoubleMont P).Z = 0 := (fromMont_eq_zero_iff _).mpr hZ1
      simp [jacFromMont, this]
    · have h2 : fromMont (jacDoubleMont P).Z = 0 := (fromMont_eq_zero_iff _).mpr hZ2
      have h3 : (jacDouble (jacFromMont P)).Z = 0 := by
        have hz := congrArg JacPt.Z hC
        simp only [jacFromMont, h2] at hz
        exact hz.symm
      simp [h3]
  · right
    rw [hEq, jacFromMont_double]

private theorem fpSub_sub_eq_sub_add (a v : Nat) :
    fpSub (fpSub a v) v = fpSub a (fpAdd v v) := by
  apply fpEq_of_intMod (fpSub_lt _ _) (fpSub_lt _ _)
  have hL : ((fpSub (fpSub a v) v : Nat) : Int) % p384 = (((a : Int) - v) - v) % p384 := by
    rw [fpSub_int_cast]; exact mod_int_sub (fpSub_int_cast a v) rfl
  have hR : ((fpSub a (fpAdd v v) : Nat) : Int) % p384 = ((a : Int) - ((v : Int) + v)) % p384 := by
    rw [fpSub_int_cast]; exact mod_int_sub rfl (fpAdd_int_cast v v)
  rw [hL, hR]
  congr 1; omega

/-- `ptAddMixedMont` commutes with `jacFromMont` into `jacAdd` (up to `∞`). -/
theorem jacFromMont_ptAddMixedMont {P : JacPt} {Q : Nat × Nat}
    (hP : P.canonical) (hQ : Q.1 < p384 ∧ Q.2 < p384) :
    jacEqOrInf (jacFromMont (ptAddMixedMont P Q))
      (jacAdd (jacFromMont P) ⟨fromMont Q.1, fromMont Q.2, 1⟩) := by
  have hQJac : jacFromMont ⟨Q.1, Q.2, p384RMod⟩ = ⟨fromMont Q.1, fromMont Q.2, 1⟩ := by
    simp [jacFromMont, fromMont_RMod]
  rw [← hQJac, ← jacFromMont_add]
  have hEqM : jacEqOrInf (ptAddMixedMont P Q) (jacAddMont P ⟨Q.1, Q.2, p384RMod⟩) := by
    have hRModNe : p384RMod % p384 ≠ 0 := by decide
    have hRModSqr : montSqr p384RMod = p384RMod := by decide
    have hRModMul : montMul p384RMod p384RMod = p384RMod := by decide
    have hMulRMod : ∀ x < p384, montMul x p384RMod = x := fun x hx => by
      have h := fromMont_montMul x p384RMod
      rw [fromMont_RMod, fpMul, Nat.mul_one, Nat.mod_eq_of_lt (fromMont_lt x)] at h
      have hTo := congrArg toMont h
      rw [toMont_fromMont, toMont_fromMont, Nat.mod_eq_of_lt (montMul_lt _ _),
        Nat.mod_eq_of_lt hx] at hTo
      exact hTo
    have hCommZ : montMul P.Z (montSqr P.Z) = montMul (montSqr P.Z) P.Z := by
      unfold montMul; rw [Nat.mul_comm P.Z (montSqr P.Z)]
    unfold ptAddMixedMont jacAddMont jacAddCoreMont
    dsimp only
    simp only [hRModNe, ↓reduceIte]
    by_cases hPZ : P.Z = 0
    · simp only [hPZ, Nat.zero_mod, ↓reduceIte]
      right
      simp [Nat.mod_eq_of_lt hQ.1, Nat.mod_eq_of_lt hQ.2, Nat.mod_eq_of_lt p384RMod_lt]
    · have hPZMod : P.Z % p384 ≠ 0 := by rw [Nat.mod_eq_of_lt hP.2.2]; exact hPZ
      simp only [hPZ, hPZMod, ↓reduceIte, hRModSqr, hRModMul,
        hMulRMod P.X hP.1, hMulRMod P.Y hP.2.1, hMulRMod P.Z hP.2.2, hCommZ]
      by_cases hH : fpSub (montMul Q.1 (montSqr P.Z)) P.X = 0
      · simp only [hH, ↓reduceIte, true_and]
        by_cases hR : fpSub (montMul Q.2 (montMul (montSqr P.Z) P.Z)) P.Y = 0
        · simp only [hR, ↓reduceIte]
          exact ptDoubleMont_equiv_jacDoubleMont P
        · simp only [hR, ↓reduceIte]
          left
          refine ⟨by simp [JacPt.inf], ?_⟩
          simp [montMul]
      · simp only [hH, ↓reduceIte, false_and]
        right
        simp only [fpSub_sub_eq_sub_add]
  rcases hEqM with ⟨hZ1, hZ2⟩ | hEq
  · left
    exact ⟨by simp [jacFromMont, (fromMont_eq_zero_iff _).mpr hZ1],
      by simp [jacFromMont, (fromMont_eq_zero_iff _).mpr hZ2]⟩
  · right; rw [hEq]

/-- `jacToAffineMont` matches `jacToAffPair` via `toMont` when `P.Z ≠ 0`, and returns `none` iff
`P.Z = 0`. -/
theorem jacToAffineMont_sound {P : JacPt} (hP : P.canonical) :
    match jacToAffineMont P with
    | none => P.Z = 0
    | some (xm, ym) =>
      P.Z ≠ 0 ∧ xm < p384 ∧ ym < p384 ∧
      (fromMont xm, fromMont ym) = jacToAffPair (jacFromMont P) := by
  unfold jacToAffineMont
  by_cases hZ : P.Z = 0
  · simp only [hZ, ↓reduceIte]
  · simp only [hZ, ↓reduceIte]
    refine ⟨hZ, montMul_lt _ _, montMul_lt _ _, ?_⟩
    have hInv := montPowSpec_feInv hP.2.2
    rw [hInv]
    unfold jacToAffPair
    rw [fromMont_montMul, fromMont_montMul, fromMont_montMul, fromMont_montSqr,
      fromMont_toMont, Nat.mod_eq_of_lt (fpInv_lt _)]
    simp only [jacFromMont, fpInvChain_eq_fpInv]

/-! ## 3. Shamir's Trick (`u1*G + u2*Q`, 384-bit Double-and-Add Loop) -/

/-- Exact 384-bit Shamir double-and-add loop in Montgomery domain matching
`p384_verify.rs::verify_p384_prehash_der`. Handles `gq = none` (when `Q = -G`) cleanly! -/
def shamirLoopMont (G Q : Nat × Nat) (gq : Option (Nat × Nat)) (u1 u2 : Nat) :
    Nat → JacPt → JacPt
  | 0, acc => acc
  | k + 1, acc =>
    let d := ptDoubleMont acc
    let b1 := (u1 / 2 ^ k) % 2
    let b2 := (u2 / 2 ^ k) % 2
    let acc' :=
      if b1 = 1 ∧ b2 = 0 then ptAddMixedMont d G
      else if b1 = 0 ∧ b2 = 1 then ptAddMixedMont d Q
      else if b1 = 1 ∧ b2 = 1 then
        match gq with
        | some gqAff => ptAddMixedMont d gqAff
        | none => d
      else d
    shamirLoopMont G Q gq u1 u2 k acc'

/-- Standard-domain Shamir loop over `FiatCrypto.P384Ecc.CurveMath.jacDouble`/`jacAdd`. -/
def shamirLoopStd (G Q gq : JacPt) (u1 u2 : Nat) : Nat → JacPt → JacPt
  | 0, acc => acc
  | k + 1, acc =>
    let d := jacDouble acc
    let b1 := (u1 / 2 ^ k) % 2
    let b2 := (u2 / 2 ^ k) % 2
    let acc' :=
      if b1 = 1 ∧ b2 = 0 then jacAdd d G
      else if b1 = 0 ∧ b2 = 1 then jacAdd d Q
      else if b1 = 1 ∧ b2 = 1 then jacAdd d gq
      else d
    shamirLoopStd G Q gq u1 u2 k acc'

theorem shamirLoopMont_canonical {G Q : Nat × Nat} {gq : Option (Nat × Nat)}
    (hG : G.1 < p384 ∧ G.2 < p384) (hQ : Q.1 < p384 ∧ Q.2 < p384)
    (hGQ : ∀ p, gq = some p → p.1 < p384 ∧ p.2 < p384)
    (u1 u2 : Nat) : ∀ k acc, acc.canonical → (shamirLoopMont G Q gq u1 u2 k acc).canonical
  | 0, acc, hAcc => hAcc
  | k + 1, acc, _ => by
    apply shamirLoopMont_canonical hG hQ hGQ u1 u2 k
    split
    · exact ptAddMixedMont_canonical hG
    · split
      · exact ptAddMixedMont_canonical hQ
      · split
        · cases h : gq with
          | none => exact ptDoubleMont_canonical acc
          | some p => exact ptAddMixedMont_canonical (hGQ p h)
        · exact ptDoubleMont_canonical acc

/-- Complete Shamir dual-scalar verification computation in Montgomery domain:
returns `some (xNorm mod n384)` if `u1*G + u2*Q ≠ ∞`, else `none`. -/
def shamirVerifyMont (Q : Nat × Nat) (u1 u2 : Nat) : Option Nat :=
  let g : Nat × Nat := (toMont Gx, toMont Gy)
  let gJac : JacPt := ⟨toMont Gx, toMont Gy, p384RMod⟩
  let gq := jacToAffineMont (ptAddMixedMont gJac Q)
  let acc := shamirLoopMont g Q gq u1 u2 384 JacPt.inf
  match jacToAffineMont acc with
  | none => none
  | some (xm, _) => some (reduceModNSpec (montMul xm 1))

theorem shamirLoopStd_onCurve {G Q gq : JacPt}
    (hG : G.onCurve) (hQ : Q.onCurve) (hGQ : gq.onCurve) (u1 u2 : Nat) :
    ∀ k acc, acc.onCurve → (shamirLoopStd G Q gq u1 u2 k acc).onCurve
  | 0, acc, hAcc => hAcc
  | k + 1, acc, hAcc => by
    apply shamirLoopStd_onCurve hG hQ hGQ u1 u2 k
    have hD := jacDouble_onCurve hAcc
    split
    · exact jacAdd_onCurve hD hG
    · split
      · exact jacAdd_onCurve hD hQ
      · split
        · exact jacAdd_onCurve hD hGQ
        · exact hD

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
