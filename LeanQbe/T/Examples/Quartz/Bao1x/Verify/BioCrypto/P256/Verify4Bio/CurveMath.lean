/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.TorsionCert

/-!
# Curve & Co-Z Algebraic Specifications (`P256.Verify4Bio.CurveMath`)

Pure `<= std3` (ZERO Kraken imports) algebraic specifications over `Fin p256` for:
1. Core 0's 8-slot bytecode VM (`evalBcProg`) and all 4 `.rodata` programs
   (`c0BcOncurve`, `c0BcDblu`, `c0BcZaddu`, `c0BcBwdNorm`).
2. Unconditional Phase-0C Co-Z table precomputation (`{1Q, 3Q, 5Q, 7Q}`):
   proves `h₁ = ψ₃(x)`, `h₂ = -ψ₅(x)`, `h₃ = -ψ₇(x)·ψ₃(x)³`, hence `Z_final ≠ 0` for
   EVERY valid on-curve point `Q` via `p256_no_3_5_7_torsion`, and proves backward
   normalization yields exact Montgomery coordinates of `affNMul (2k + 1) Q`.
3. Phase-1 2×2-core Jacobian doubling (`dbl4cFin`) and mixed Jacobian-affine addition
   (`madd4cFin`) matching `affAdd` on `jacToAff`.
4. Phase-2 BoringSSL `cmp_x_coordinate` (`cmpXCoord_iff`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

@[expose] public section

/-! ## 1. 8-Slot Bytecode VM (`c0_run_bc`) over `Fin p256` -/

abbrev BcSlots := Fin 8 → Fin p256

noncomputable def setBcSlot (s : BcSlots) (idx : Fin 8) (v : Fin p256) : BcSlots :=
  fun i => if i = idx then v else s i

noncomputable def evalBcInstr (s : BcSlots) (hw : BitVec 16) : Option BcSlots :=
  let op := (hw.toNat / 4096) % 16
  if op = 15 then none
  else
    let d : Fin 8 := ⟨hw.toNat % 8, Nat.mod_lt _ (by decide)⟩
    let s1 : Fin 8 := ⟨(hw.toNat / 16) % 8, Nat.mod_lt _ (by decide)⟩
    let s2 : Fin 8 := ⟨(hw.toNat / 256) % 8, Nat.mod_lt _ (by decide)⟩
    let v :=
      if op = 0 then s s1 * s s2
      else if op = 1 then s s1 * s s1
      else if op = 2 then s s1 + s s2
      else s s1 - s s2
    some (setBcSlot s d v)

noncomputable def evalBcProg : List (BitVec 16) → BcSlots → BcSlots
  | [], s => s
  | hw :: rest, s =>
    match evalBcInstr s hw with
    | none => s
    | some s' => evalBcProg rest s'

private theorem toFp_a256 : toFp a256 = -3 := by decide
private theorem toFp_mod_p256 (a : Nat) : toFp (a % p256) = toFp a := Fin.ext (Nat.mod_mod a p256)

/-! ## 2. Exact Jacobian Representation & `bc_oncurve` / `bc_dblu` / `bc_zaddu` / `bc_bwd_norm` -/

/-- Projective Jacobian point `(X, Y, Z)` over `Fin p256` represents finite affine point `(x, y)`
when `Z ≠ 0`, `X = x * Z^2`, and `Y = y * Z^3`. -/
def JacReprFin (X Y Z x y : Fin p256) : Prop :=
  Z ≠ 0 ∧ X = x * Z ^ 2 ∧ Y = y * Z ^ 3

theorem fin_mul_ne_zero' {a b : Fin p256} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hab
  exact hb (fp_mul_cancel ha (by rw [hab, Fin.mul_zero]))

private theorem fin_sq_ne_zero {a : Fin p256} (ha : a ≠ 0) : a ^ 2 ≠ 0 := by
  rw [show a ^ 2 = a * a by grobner]
  exact fin_mul_ne_zero' ha ha

private theorem fin_cube_ne_zero {a : Fin p256} (ha : a ≠ 0) : a ^ 3 ≠ 0 := by
  rw [show a ^ 3 = a * (a * a) by grobner]
  exact fin_mul_ne_zero' ha (fin_mul_ne_zero' ha ha)

theorem toFp_eq_iff_mod {a b : Nat} (ha : a < p256) (hb : b < p256) :
    toFp a = toFp b ↔ a = b := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    simpa only [toFp_val_of_lt ha, toFp_val_of_lt hb] using hv
  · intro h
    rw [h]

theorem onCurve_iff_fin {x y : Nat} (hx : x < p256) (hy : y < p256) :
    (AffPt.pt x y).onCurve ↔ toFp y ^ 2 = toFp x ^ 3 - 3 * toFp x + toFp b256 := by
  unfold AffPt.onCurve
  constructor
  · rintro ⟨_, _, heq⟩
    have h := congrArg toFp heq
    simp only [toFp_sqr, toFp_add, toFp_mul, toFp_a256] at h
    grobner
  · intro h
    refine ⟨hx, hy, ?_⟩
    apply (toFp_eq_iff_mod (fpSqr_lt y) (fpAdd_lt _ _)).mp
    simp only [toFp_sqr, toFp_add, toFp_mul, toFp_a256]
    grobner

/-- **Exact `bc_oncurve` Spec:**
Starting with `S0 = x`, `S1 = y`, `S2 = b`, `c0BcOncurve` outputs `S3 = y^2` and
`S4 = x^3 - 3x + b`. -/
theorem evalBc_oncurve (s : BcSlots) (x y : Fin p256)
    (h0 : s 0 = x) (h1 : s 1 = y) (h2 : s 2 = toFp b256) :
    let s' := evalBcProg c0BcOncurve s
    s' 3 = y ^ 2 ∧ s' 4 = x ^ 3 - 3 * x + toFp b256 := by
  simp [c0BcOncurve, evalBcProg, evalBcInstr, setBcSlot, h0, h1, h2]
  constructor <;> grobner

/-- **Exact `bc_dblu` Spec:**
Starting with `S0 = x`, `S1 = y`, `S2 = 1` on curve `y^2 = x^3 - 3x + b`, `c0BcDblu` outputs
shared `Z = S4 = 2y ≠ 0` such that `(S0, S1, S4)` represents `2Q = affAdd Q Q` and
`(S6, S3, S4)` represents `1Q = Q`. -/
theorem evalBc_dblu (s : BcSlots) (x y : Fin p256)
    (h0 : s 0 = x) (h1 : s 1 = y) (h2 : s 2 = 1)
    (hc : y ^ 2 = x ^ 3 - 3 * x + toFp b256) :
    let s' := evalBcProg c0BcDblu s
    let Z := 2 * y
    let M := 3 * x ^ 2 - 3
    s' 4 = Z ∧
    s' 6 = x * Z ^ 2 ∧ s' 3 = y * Z ^ 3 ∧
    s' 0 = M ^ 2 - 2 * x * Z ^ 2 ∧
    s' 1 = M * (x * Z ^ 2 - s' 0) - y * Z ^ 3 ∧
    Z ≠ 0 := by
  have hy := (p256_no_3_5_7_torsion hc).1
  have hZ : (2 : Fin p256) * y ≠ 0 := fin_mul_ne_zero' (by decide) hy
  simp [c0BcDblu, evalBcProg, evalBcInstr, setBcSlot, h0, h1, h2]
  refine ⟨?_, ?_, ?_, ?_, ?_, hZ⟩ <;> grobner

/-- **Exact `bc_zaddu` Spec:**
Given Co-Z Jacobian inputs `(S0, S1) = (X0, Y0)`, `(S2, S3) = (X2, Y2)`, `S4 = Z`:
`c0BcZaddu` computes `H = X2 - X0`, new `Z' = Z * H`, lifted `(S0, S1) = (X0*H^2, Y0*H^3)`,
and Co-Z sum `(S2, S3)` with denominator `Z'`. -/
theorem evalBc_zaddu (s : BcSlots) (X0 Y0 X2 Y2 Z : Fin p256)
    (h0 : s 0 = X0) (h1 : s 1 = Y0) (h2 : s 2 = X2) (h3 : s 3 = Y2) (h4 : s 4 = Z) :
    let s' := evalBcProg c0BcZaddu s
    let H := X2 - X0
    let D := Y2 - Y0
    let W1 := X0 * H ^ 2
    let W2 := X2 * H ^ 2
    s' 5 = H ∧
    s' 4 = Z * H ∧
    s' 0 = W1 ∧
    s' 1 = Y0 * H ^ 3 ∧
    s' 2 = D ^ 2 - W1 - W2 ∧
    s' 3 = D * (W1 - s' 2) - Y0 * H ^ 3 := by
  simp [c0BcZaddu, evalBcProg, evalBcInstr, setBcSlot, h0, h1, h2, h3, h4]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grobner

/-- **Exact `bc_bwd_norm` Spec:**
Given `S0 = X`, `S1 = Y`, `S4 = invZ` with `Z * invZ = 1` and `JacReprFin X Y Z x y`,
`c0BcBwdNorm` recovers exact affine `(S2, S3) = (x, y)`. -/
theorem evalBc_bwd_norm (s : BcSlots) (X Y Z invZ x y : Fin p256)
    (h0 : s 0 = X) (h1 : s 1 = Y) (h4 : s 4 = invZ)
    (hinv : Z * invZ = 1) (hr : JacReprFin X Y Z x y) :
    let s' := evalBcProg c0BcBwdNorm s
    s' 2 = x ∧ s' 3 = y := by
  rcases hr with ⟨_, hX, hY⟩
  simp [c0BcBwdNorm, evalBcProg, evalBcInstr, setBcSlot, h0, h1, h4, hX, hY]
  constructor <;> grobner

/-! ## 3. Algebraic Bridge: Co-Z Formulas & `affAdd` -/

theorem jacRepr_dbl_affAdd {x y X Y Z : Fin p256}
    (hc : y ^ 2 = x ^ 3 - 3 * x + toFp b256)
    (hZ : Z = 2 * y)
    (hX : X = (3 * x ^ 2 - 3) ^ 2 - 2 * x * Z ^ 2)
    (hY : Y = (3 * x ^ 2 - 3) * (x * Z ^ 2 - X) - y * Z ^ 3) :
    ∃ x2 y2, x2 < p256 ∧ y2 < p256 ∧
      affAdd (.pt x.val y.val) (.pt x.val y.val) = .pt x2 y2 ∧
      JacReprFin X Y Z (toFp x2) (toFp y2) := by
  have hQ : (AffPt.pt x.val y.val).onCurve := (onCurve_iff_fin x.isLt y.isLt).mpr (by
    simpa only [show toFp x.val = x from Fin.ext (Nat.mod_eq_of_lt x.isLt),
      show toFp y.val = y from Fin.ext (Nat.mod_eq_of_lt y.isLt)] using hc)
  have hy0 : y ≠ 0 := (p256_no_3_5_7_torsion hc).1
  have hZ0 : Z ≠ 0 := hZ ▸ fin_mul_ne_zero' (by decide) hy0
  have h2yNe : fpAdd y.val y.val % p256 ≠ 0 := by
    intro h0
    have hf : (2 : Fin p256) * y = 0 := by
      have h : toFp (fpAdd y.val y.val) = 0 := Fin.ext h0
      rw [toFp_add, show toFp y.val = y from Fin.ext (Nat.mod_eq_of_lt y.isLt)] at h
      grobner
    exact hZ0 (hZ.trans hf)
  dsimp only [affAdd, affSlope]
  have hne : ¬(x.val = x.val ∧ y.val ≠ y.val) := fun h => h.2 rfl
  rw [ite_eq_right hne, ite_eq_left rfl]
  let lam := fpDiv (fpSub (fpMul 3 (fpSqr x.val)) 3) (fpAdd y.val y.val)
  let x2 := fpSub (fpSqr lam) (fpAdd x.val x.val)
  let y2 := fpSub (fpMul lam (fpSub x.val x2)) y.val
  have hlam : toFp lam * Z = 3 * x ^ 2 - 3 := by
    have hmul := congrArg toFp (fpDiv_mul_cancel (a := fpSub (fpMul 3 (fpSqr x.val)) 3) h2yNe)
    rw [toFp_mod_p256] at hmul
    simp only [toFp_mul, toFp_sub, toFp_sqr, toFp_add,
      show toFp x.val = x from Fin.ext (Nat.mod_eq_of_lt x.isLt),
      show toFp y.val = y from Fin.ext (Nat.mod_eq_of_lt y.isLt),
      show toFp 3 = 3 from rfl] at hmul
    change toFp lam * (y + y) = 3 * x ^ 2 - 3 at hmul
    rw [hZ]
    grobner
  have hx2F : toFp x2 = toFp lam ^ 2 - 2 * x := by
    dsimp only [x2]
    simp only [toFp_sub, toFp_sqr, toFp_add,
      show toFp x.val = x from Fin.ext (Nat.mod_eq_of_lt x.isLt)]
    grobner
  have hy2F : toFp y2 = toFp lam * (x - toFp x2) - y := by
    dsimp only [y2]
    simp only [toFp_sub, toFp_mul,
      show toFp x.val = x from Fin.ext (Nat.mod_eq_of_lt x.isLt),
      show toFp y.val = y from Fin.ext (Nat.mod_eq_of_lt y.isLt)]
  refine ⟨x2, y2, fpSub_lt _ _, fpSub_lt _ _, rfl, hZ0, ?_, ?_⟩
  · rw [hX, hx2F, ← hlam]
    clear hc hQ hy0 hZ0 h2yNe hZ hX hY hx2F hy2F hlam
    grobner
  · rw [hY, hX, hy2F, hx2F, ← hlam]
    clear hc hQ hy0 hZ0 h2yNe hZ hX hY hx2F hy2F hlam
    grobner

theorem jacRepr_zaddu_affAdd {X0 Y0 X2 Y2 Z x0 y0 x2 y2 : Fin p256}
    (hr0 : JacReprFin X0 Y0 Z x0 y0) (hr2 : JacReprFin X2 Y2 Z x2 y2)
    (hHne : X2 - X0 ≠ 0) :
    let H := X2 - X0
    let D := Y2 - Y0
    let W1 := X0 * H ^ 2
    let W2 := X2 * H ^ 2
    let X3 := D ^ 2 - W1 - W2
    let Y3 := D * (W1 - X3) - Y0 * H ^ 3
    let Z' := Z * H
    JacReprFin W1 (Y0 * H ^ 3) Z' x0 y0 ∧
    ∃ x3 y3, x3 < p256 ∧ y3 < p256 ∧
      affAdd (.pt x0.val y0.val) (.pt x2.val y2.val) = .pt x3 y3 ∧
      JacReprFin X3 Y3 Z' (toFp x3) (toFp y3) := by
  rcases hr0 with ⟨hZ0, hX0, hY0⟩
  rcases hr2 with ⟨_, hX2, hY2⟩
  have hZ' : Z * (X2 - X0) ≠ 0 := fin_mul_ne_zero' hZ0 hHne
  have hLifted : JacReprFin (X0 * (X2 - X0) ^ 2) (Y0 * (X2 - X0) ^ 3) (Z * (X2 - X0)) x0 y0 :=
    ⟨hZ', by rw [hX0]; grobner, by rw [hY0]; grobner⟩
  have hxNe : x0 ≠ x2 := by
    intro heq
    apply hHne
    rw [hX2, hX0, heq]
    grobner
  have hxValNe : x0.val ≠ x2.val := fun h => hxNe (Fin.ext h)
  have hdenNe : fpSub x2.val x0.val % p256 ≠ 0 := by
    intro h0
    apply hxNe
    have hf : toFp (fpSub x2.val x0.val) = 0 := Fin.ext h0
    rw [toFp_sub, show toFp x0.val = x0 from Fin.ext (Nat.mod_eq_of_lt x0.isLt),
      show toFp x2.val = x2 from Fin.ext (Nat.mod_eq_of_lt x2.isLt)] at hf
    grobner
  dsimp only [affAdd, affSlope]
  rw [ite_eq_right (fun h => hxValNe h.1), ite_eq_right hxValNe]
  let lam := fpDiv (fpSub y2.val y0.val) (fpSub x2.val x0.val)
  let x3 := fpSub (fpSqr lam) (fpAdd x0.val x2.val)
  let y3 := fpSub (fpMul lam (fpSub x0.val x3)) y0.val
  have hlam : toFp lam * (x2 - x0) = y2 - y0 := by
    have hmul := congrArg toFp (fpDiv_mul_cancel (a := fpSub y2.val y0.val) hdenNe)
    rw [toFp_mod_p256] at hmul
    simp only [toFp_mul, toFp_sub,
      show toFp x0.val = x0 from Fin.ext (Nat.mod_eq_of_lt x0.isLt),
      show toFp y0.val = y0 from Fin.ext (Nat.mod_eq_of_lt y0.isLt),
      show toFp x2.val = x2 from Fin.ext (Nat.mod_eq_of_lt x2.isLt),
      show toFp y2.val = y2 from Fin.ext (Nat.mod_eq_of_lt y2.isLt)] at hmul
    exact hmul
  have hlamZ : toFp lam * (Z * (X2 - X0)) = Y2 - Y0 := by
    have h1 : X2 - X0 = (x2 - x0) * Z ^ 2 := by rw [hX2, hX0]; grobner
    have h2 : Y2 - Y0 = (y2 - y0) * Z ^ 3 := by rw [hY2, hY0]; grobner
    rw [h1, h2]
    grobner
  have hx3F : toFp x3 = toFp lam ^ 2 - x0 - x2 := by
    dsimp only [x3]
    simp only [toFp_sub, toFp_sqr, toFp_add,
      show toFp x0.val = x0 from Fin.ext (Nat.mod_eq_of_lt x0.isLt),
      show toFp x2.val = x2 from Fin.ext (Nat.mod_eq_of_lt x2.isLt)]
    grobner
  have hy3F : toFp y3 = toFp lam * (x0 - toFp x3) - y0 := by
    dsimp only [y3]
    simp only [toFp_sub, toFp_mul,
      show toFp x0.val = x0 from Fin.ext (Nat.mod_eq_of_lt x0.isLt),
      show toFp y0.val = y0 from Fin.ext (Nat.mod_eq_of_lt y0.isLt)]
  refine ⟨hLifted, x3, y3, fpSub_lt _ _, fpSub_lt _ _, rfl, hZ', ?_, ?_⟩
  · rw [hx3F, hX0, hX2, hY0, hY2]
    clear hHne hZ0 hX0 hY0 hX2 hY2 hZ' hLifted hxNe hxValNe hdenNe hlamZ hx3F hy3F
    grobner
  · rw [hy3F, hx3F, hX0, hX2, hY0, hY2]
    clear hHne hZ0 hX0 hY0 hX2 hY2 hZ' hLifted hxNe hxValNe hdenNe hlamZ hx3F hy3F
    grobner

private theorem fin_neg_eq_zero {a : Fin p256} (h : -a = 0) : a = 0 := by grobner
private theorem fin_sub_flip_neg {a b c : Fin p256} (h : a - b = -c) : b - a = c := by grobner
private theorem fin_eq_sub_of_sub_neg {a b c : Fin p256} (h : a - b = -c) : a = b - c := by grobner
private theorem fin_eq_add_of_sub {a b c : Fin p256} (h : a - b = c) : a = c + b := by grobner
private theorem fin_hh2_alg (a b c d e f : Fin p256)
    (h206 : 2 * d + e = b ^ 2 - c) (hf4 : 2 * b * c - a ^ 2 = f) :
    (a ^ 2 - b * c) ^ 2 - d * c ^ 2 - e * c ^ 2 - d * c ^ 2 = -(a ^ 2 * f - c ^ 3) := by
  grobner
private theorem fin_hd2_alg (a b c d f : Fin p256) (h2c : 2 * c = f) :
    a * b - c * d ^ 3 - c * d ^ 3 = a * b - f * d ^ 3 := by
  grobner
private theorem fin_mul_inv_shift {a b c : Fin p256} (h : a * b * c = 1) :
    a * (c * b) = 1 := by
  grobner
private theorem fin_h206_alg (m x u : Fin p256) :
    2 * (m ^ 2 - 2 * x * u) + x * u = m ^ 2 - (x * u - (m ^ 2 - 2 * x * u)) := by
  grobner
private theorem fin_sub_twice_alg (a b : Fin p256) : a - (b - a) = 2 * a - b := by grobner
private theorem fin_two_sub_alg (a b c : Fin p256) : 2 * (a * b - c) = 2 * a * b - 2 * c := by
  grobner
private theorem fin_h3sd0_alg (m x u : Fin p256) :
    3 * (m ^ 2 - 2 * x * u) = m ^ 2 - 2 * (x * u - (m ^ 2 - 2 * x * u)) := by
  grobner

private theorem fin_hh1_alg (x : Fin p256) :
    x * y2Poly x - ((3 * x ^ 2 - 3) ^ 2 - 2 * x * y2Poly x) = psi3Poly x := by
  unfold psi3Poly y2Poly
  grobner

private theorem fin_hf4_alg (x : Fin p256) :
    2 * (3 * x ^ 2 - 3) * psi3Poly x - y2Poly x ^ 2 = f4Poly x := by
  unfold f4Poly psi3Poly y2Poly
  grobner

private theorem fin_y4_alg (y : Fin p256) : 2 * (y * (2 * y) ^ 3) = ((2 * y) ^ 2) ^ 2 := by
  grobner

private theorem fin_4y2_alg (y : Fin p256) : (2 * y) ^ 2 = 4 * y ^ 2 := by
  grobner

private theorem hh3_alg (m p3 p5 f4 y2 s : Fin p256)
    (h3s : 3 * s = m ^ 2 - 2 * p3) (h2m : 2 * m * p3 = f4 + y2 ^ 2)
    (hp5 : p5 = y2 ^ 2 * f4 - p3 ^ 3) :
    ((y2 ^ 2 - m * p3) * p5 - f4 * p3 ^ 3) ^ 2 -
        s * p3 ^ 2 * (-p5) ^ 2 - (s * p3 ^ 2 - p5) * (-p5) ^ 2 -
        s * p3 ^ 2 * (-p5) ^ 2 =
      -(p5 * p3 ^ 3 - y2 ^ 2 * f4 ^ 3) * p3 ^ 3 := by
  grobner

/-- **Unconditional Phase-0C Co-Z Nonzero Denominator & Table Theorem (`phase0c_coz_spec`):**
Starting from ANY valid finite on-curve point `Q = (x, y)` on NIST P-256, executing
`bc_dblu` + 3 iterations of `bc_zaddu` produces:
- `h₁ = ψ₃(x) ≠ 0`, `h₂ = -ψ₅(x) ≠ 0`, `h₃ = -ψ₇(x)·ψ₃(x)³ ≠ 0`, hence `Z_final ≠ 0`,
- Projective Co-Z points `(3Q, 5Q, 7Q)` whose backward normalization with `Z_final⁻¹` yields
  the exact affine coordinates of `affNMul 3 Q`, `affNMul 5 Q`, and `affNMul 7 Q`. -/
theorem phase0c_coz_spec {x y : Fin p256} (hc : y ^ 2 = x ^ 3 - 3 * x + toFp b256)
    {s0 sd s1 s2 s3 : BcSlots}
    (hs0 : s0 0 = x ∧ s0 1 = y ∧ s0 2 = 1)
    (hsd : sd = evalBcProg c0BcDblu s0)
    (hs1 : s1 = evalBcProg c0BcZaddu (setBcSlot sd 2 (sd 6)))
    (hs2 : s2 = evalBcProg c0BcZaddu s1)
    (hs3 : s3 = evalBcProg c0BcZaddu s2) :
    let Q := AffPt.pt x.val y.val
    let h1 := s1 5
    let h2 := s2 5
    let h3 := s3 5
    let Zf := s3 4
    h1 = psi3Poly x ∧
    h2 = -psi5Poly x ∧
    h3 = -psi7Poly x * psi3Poly x ^ 3 ∧
    Zf ≠ 0 ∧
    ∀ invZ : Fin p256, Zf * invZ = 1 →
      ∀ n7 n5 n3 : BcSlots,
        (n7 0 = s3 2 ∧ n7 1 = s3 3 ∧ n7 4 = invZ) →
        (n5 0 = s2 2 ∧ n5 1 = s2 3 ∧ n5 4 = invZ * h3) →
        (n3 0 = s1 2 ∧ n3 1 = s1 3 ∧ n3 4 = invZ * h3 * h2) →
        let o7 := evalBcProg c0BcBwdNorm n7
        let o5 := evalBcProg c0BcBwdNorm n5
        let o3 := evalBcProg c0BcBwdNorm n3
        AffPt.pt (o3 2).val (o3 3).val = affNMul 3 Q ∧
        AffPt.pt (o5 2).val (o5 3).val = affNMul 5 Q ∧
        AffPt.pt (o7 2).val (o7 3).val = affNMul 7 Q := by
  have hQ : (AffPt.pt x.val y.val).onCurve := (onCurve_iff_fin x.isLt y.isLt).mpr (by
    simpa only [show toFp x.val = x from Fin.ext (Nat.mod_eq_of_lt x.isLt),
      show toFp y.val = y from Fin.ext (Nat.mod_eq_of_lt y.isLt)] using hc)
  obtain ⟨hy0, hpsi3, hpsi5, hpsi7⟩ := p256_no_3_5_7_torsion hc
  obtain ⟨hdZ, hd6, hd3, hd0, hd1, hZ0ne⟩ := evalBc_dblu s0 x y hs0.1 hs0.2.1 hs0.2.2 hc
  rw [← hsd] at hdZ hd6 hd3 hd0 hd1
  obtain ⟨h1_5, h1_4, h1_0, h1_1, h1_2, h1_3⟩ :=
    evalBc_zaddu (setBcSlot sd 2 (sd 6)) (sd 0) (sd 1) (sd 6) (sd 3) (sd 4)
      rfl rfl rfl rfl rfl
  rw [← hs1] at h1_5 h1_4 h1_0 h1_1 h1_2 h1_3
  obtain ⟨h2_5, h2_4, h2_0, h2_1, h2_2, h2_3⟩ :=
    evalBc_zaddu s1 (s1 0) (s1 1) (s1 2) (s1 3) (s1 4) rfl rfl rfl rfl rfl
  rw [← hs2] at h2_5 h2_4 h2_0 h2_1 h2_2 h2_3
  obtain ⟨h3_5, h3_4, h3_0, h3_1, h3_2, h3_3⟩ :=
    evalBc_zaddu s2 (s2 0) (s2 1) (s2 2) (s2 3) (s2 4) rfl rfl rfl rfl rfl
  rw [← hs3] at h3_5 h3_4 h3_0 h3_1 h3_2 h3_3
  have h4y2 : (2 * y) ^ 2 = y2Poly x := by
    unfold y2Poly
    rw [← hc]
    exact fin_4y2_alg y
  have h2sd3 : 2 * sd 3 = y2Poly x ^ 2 := by
    rw [hd3, fin_y4_alg y, h4y2]
  have hh1 : s1 5 = psi3Poly x := by
    rw [h1_5, hd6, hd0, h4y2]
    exact fin_hh1_alg x
  have hf4 : 2 * (3 * x ^ 2 - 3) * psi3Poly x - y2Poly x ^ 2 = f4Poly x := fin_hf4_alg x
  have h60 : x * (2 * y) ^ 2 - sd 0 = psi3Poly x := by
    rw [← hd6, ← h1_5, hh1]
  have hD1 : sd 3 - sd 1 = y2Poly x ^ 2 - (3 * x ^ 2 - 3) * psi3Poly x := by
    rw [hd1, h60, ← hd3, ← h2sd3]
    exact fin_sub_twice_alg (sd 3) ((3 * x ^ 2 - 3) * psi3Poly x)
  have h2sd1 : 2 * sd 1 = f4Poly x := by
    rw [hd1, h60, ← hd3, ← hf4, ← h2sd3]
    exact fin_two_sub_alg (3 * x ^ 2 - 3) (psi3Poly x) (sd 3)
  have h206 : 2 * sd 0 + sd 6 = (3 * x ^ 2 - 3) ^ 2 - psi3Poly x := by
    rw [← hh1, h1_5, hd0, hd6]
    exact fin_h206_alg (3 * x ^ 2 - 3) x ((2 * y) ^ 2)
  have hh2 : s2 5 = -psi5Poly x := by
    rw [h2_5, h1_2, h1_0, ← h1_5, hh1, hD1]
    unfold psi5Poly
    exact fin_hh2_alg (y2Poly x) (3 * x ^ 2 - 3) (psi3Poly x) (sd 0) (sd 6) (f4Poly x) h206 hf4
  have hD2 : s1 3 - s1 1 = (sd 3 - sd 1) * psi5Poly x - f4Poly x * psi3Poly x ^ 3 := by
    rw [h1_3, h1_1, ← h1_5, hh1]
    have hs102 : sd 0 * psi3Poly x ^ 2 - s1 2 = psi5Poly x := by
      apply fin_sub_flip_neg
      rw [← hh2, h2_5, h1_0, ← h1_5, hh1]
    rw [hs102]
    exact fin_hd2_alg (sd 3 - sd 1) (psi5Poly x) (sd 1) (psi3Poly x) (f4Poly x) h2sd1
  have h3sd0 : 3 * sd 0 = (3 * x ^ 2 - 3) ^ 2 - 2 * psi3Poly x := by
    rw [← hh1, h1_5, hd0, hd6]
    exact fin_h3sd0_alg (3 * x ^ 2 - 3) x ((2 * y) ^ 2)
  have hh3 : s3 5 = -psi7Poly x * psi3Poly x ^ 3 := by
    have hs12 : s1 2 = s1 0 - psi5Poly x := fin_eq_sub_of_sub_neg (h2_5 ▸ hh2)
    rw [h3_5, h2_2, h2_0, ← h2_5, hh2, hD2, hs12, h1_0, ← h1_5, hh1, hD1]
    unfold psi7Poly
    exact hh3_alg (3 * x ^ 2 - 3) (psi3Poly x) (psi5Poly x) (f4Poly x) (y2Poly x) (sd 0)
      h3sd0 (fin_eq_add_of_sub hf4) rfl
  have hh1Ne : s1 5 ≠ 0 := hh1 ▸ hpsi3
  have hh2Ne : s2 5 ≠ 0 := fun h0 => hpsi5 (fin_neg_eq_zero (hh2 ▸ h0))
  have hh3Ne : s3 5 ≠ 0 := by
    rw [hh3]
    exact fin_mul_ne_zero' (fun h0 => hpsi7 (fin_neg_eq_zero h0)) (fin_cube_ne_zero hpsi3)
  have hZfNe : s3 4 ≠ 0 := by
    rw [h3_4, ← h3_5, h2_4, ← h2_5, h1_4, ← h1_5, hdZ]
    exact fin_mul_ne_zero' (fin_mul_ne_zero' (fin_mul_ne_zero' hZ0ne hh1Ne) hh2Ne) hh3Ne
  refine ⟨hh1, hh2, hh3, hZfNe, fun invZ hinv n7 n5 n3 hn7 hn5 hn3 => ?_⟩
  obtain ⟨x2, y2, hx2lt, hy2lt, h2Q, hr2Q⟩ :=
    jacRepr_dbl_affAdd (X := sd 0) (Y := sd 1) (Z := sd 4) hc hdZ
      (by rw [hdZ]; exact hd0) (by rw [hdZ]; exact hd1)
  have hr1Q : JacReprFin (sd 6) (sd 3) (sd 4) x y :=
    ⟨by rw [hdZ]; exact hZ0ne, by rw [hdZ]; exact hd6, by rw [hdZ]; exact hd3⟩
  obtain ⟨hr2Q_1, x3, y3, hx3lt, hy3lt, h3Q, hr3Q⟩ :=
    jacRepr_zaddu_affAdd hr2Q hr1Q (by rw [← h1_5]; exact hh1Ne)
  have h2Q_1' : JacReprFin (s1 0) (s1 1) (s1 4) (toFp x2) (toFp y2) := by
    rw [h1_0, h1_1, h1_4]
    exact hr2Q_1
  have h3Q_1' : JacReprFin (s1 2) (s1 3) (s1 4) (toFp x3) (toFp y3) := by
    rw [h1_3, h1_2, h1_4]
    exact hr3Q
  obtain ⟨hr2Q_2, x5, y5, hx5lt, hy5lt, h5Q, hr5Q⟩ :=
    jacRepr_zaddu_affAdd h2Q_1' h3Q_1' (by rw [← h2_5]; exact hh2Ne)
  have h2Q_2' : JacReprFin (s2 0) (s2 1) (s2 4) (toFp x2) (toFp y2) := by
    rw [h2_0, h2_1, h2_4]
    exact hr2Q_2
  have h5Q_2' : JacReprFin (s2 2) (s2 3) (s2 4) (toFp x5) (toFp y5) := by
    rw [h2_3, h2_2, h2_4]
    exact hr5Q
  obtain ⟨_, x7, y7, hx7lt, hy7lt, h7Q, hr7Q⟩ :=
    jacRepr_zaddu_affAdd h2Q_2' h5Q_2' (by rw [← h3_5]; exact hh3Ne)
  have h7Q_3' : JacReprFin (s3 2) (s3 3) (s3 4) (toFp x7) (toFp y7) := by
    rw [h3_3, h3_2, h3_4]
    exact hr7Q
  have hinv2 : s2 4 * (invZ * s3 5) = 1 := by
    rw [h3_4, ← h3_5] at hinv
    exact fin_mul_inv_shift hinv
  have hinv1 : s1 4 * (invZ * s3 5 * s2 5) = 1 := by
    rw [h2_4, ← h2_5] at hinv2
    exact fin_mul_inv_shift hinv2
  obtain ⟨hn7x, hn7y⟩ := evalBc_bwd_norm n7 (s3 2) (s3 3) (s3 4) invZ (toFp x7) (toFp y7)
    hn7.1 hn7.2.1 hn7.2.2 hinv h7Q_3'
  obtain ⟨hn5x, hn5y⟩ := evalBc_bwd_norm n5 (s2 2) (s2 3) (s2 4) (invZ * s3 5) (toFp x5) (toFp y5)
    hn5.1 hn5.2.1 hn5.2.2 hinv2 h5Q_2'
  obtain ⟨hn3x, hn3y⟩ := evalBc_bwd_norm n3 (s1 2) (s1 3) (s1 4) (invZ * s3 5 * s2 5)
    (toFp x3) (toFp y3) hn3.1 hn3.2.1 hn3.2.2 hinv1 h3Q_1'
  have h3Eq : AffPt.pt x3 y3 = affNMul 3 (.pt x.val y.val) := by
    have htx2 : (toFp x2).val = x2 := toFp_val_of_lt hx2lt
    have hty2 : (toFp y2).val = y2 := toFp_val_of_lt hy2lt
    rw [htx2, hty2] at h3Q
    rw [← h3Q, ← h2Q]
    rfl
  have h5Eq : AffPt.pt x5 y5 = affNMul 5 (.pt x.val y.val) := by
    have htx2 : (toFp x2).val = x2 := toFp_val_of_lt hx2lt
    have hty2 : (toFp y2).val = y2 := toFp_val_of_lt hy2lt
    have htx3 : (toFp x3).val = x3 := toFp_val_of_lt hx3lt
    have hty3 : (toFp y3).val = y3 := toFp_val_of_lt hy3lt
    rw [htx2, hty2, htx3, hty3] at h5Q
    rw [← h5Q, ← h2Q, h3Eq, affAdd_comm (affAdd_onCurve hQ hQ) (affNMul_onCurve hQ 3),
      ← affAdd_assoc (affNMul_onCurve hQ 3) hQ hQ]
    rfl
  have h7Eq : AffPt.pt x7 y7 = affNMul 7 (.pt x.val y.val) := by
    have htx2 : (toFp x2).val = x2 := toFp_val_of_lt hx2lt
    have hty2 : (toFp y2).val = y2 := toFp_val_of_lt hy2lt
    have htx5 : (toFp x5).val = x5 := toFp_val_of_lt hx5lt
    have hty5 : (toFp y5).val = y5 := toFp_val_of_lt hy5lt
    rw [htx2, hty2, htx5, hty5] at h7Q
    rw [← h7Q, ← h2Q, h5Eq, affAdd_comm (affAdd_onCurve hQ hQ) (affNMul_onCurve hQ 5),
      ← affAdd_assoc (affNMul_onCurve hQ 5) hQ hQ]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hn3x, hn3y, toFp_val_of_lt hx3lt, toFp_val_of_lt hy3lt, h3Eq]
  · rw [hn5x, hn5y, toFp_val_of_lt hx5lt, toFp_val_of_lt hy5lt, h5Eq]
  · rw [hn7x, hn7y, toFp_val_of_lt hx7lt, toFp_val_of_lt hy7lt, h7Eq]

/-! ## 4. Phase-1 2×2-Core `dbl4c` & `madd4c` & Phase-2 `cmp_x_coordinate` -/

/-- Exact `Fin p256` formula of 4-core Jacobian doubling (`do_dbl4c_body`/`c1_dbl_body`/C2/C3). -/
noncomputable def dbl4cFin (X1 Y1 Z1 : Fin p256) : Fin p256 × Fin p256 × Fin p256 :=
  let Zsq := Z1 * Z1
  let d := X1 - Zsq
  let A1 := X1 + Zsq
  let A := 3 * (d * A1)
  let D0 := Y1 + Y1
  let D1 := D0 * D0
  let D := D1 * X1
  let Y0 := D1 * D1
  let Y0h := Y0 * toFp ((p256 + 1) / 2)
  let A2sq := A * A
  let X3 := A2sq - (D + D)
  let dX := (D + D + D) - A2sq
  let Y3 := dX * A - Y0h
  let Z3 := Z1 * D0
  (X3, Y3, Z3)

theorem dbl4cFin_spec {X1 Y1 Z1 x1 y1 : Fin p256}
    (hc : y1 ^ 2 = x1 ^ 3 - 3 * x1 + toFp b256)
    (hr : JacReprFin X1 Y1 Z1 x1 y1) :
    let (X3, Y3, Z3) := dbl4cFin X1 Y1 Z1
    ∃ x3 y3, x3 < p256 ∧ y3 < p256 ∧
      affAdd (.pt x1.val y1.val) (.pt x1.val y1.val) = .pt x3 y3 ∧
      JacReprFin X3 Y3 Z3 (toFp x3) (toFp y3) := by
  rcases hr with ⟨hZ1, hX1, hY1⟩
  have hy1 : y1 ≠ 0 := (p256_no_3_5_7_torsion hc).1
  have h2inv : (2 : Fin p256) * toFp ((p256 + 1) / 2) = 1 := by decide
  obtain ⟨x3, y3, hx3lt, hy3lt, hAdd, ⟨_, hX3, hY3⟩⟩ :=
    jacRepr_dbl_affAdd (X := (3 * x1 ^ 2 - 3) ^ 2 - 2 * x1 * (2 * y1) ^ 2)
      (Y := (3 * x1 ^ 2 - 3) * (x1 * (2 * y1) ^ 2 - ((3 * x1 ^ 2 - 3) ^ 2 - 2 * x1 * (2 * y1) ^ 2))
        - y1 * (2 * y1) ^ 3)
      (Z := 2 * y1) hc rfl rfl rfl
  refine ⟨x3, y3, hx3lt, hy3lt, hAdd, ?_, ?_, ?_⟩
  · have hD0 : Y1 + Y1 = 2 * y1 * Z1 ^ 3 := by rw [hY1]; grobner
    change Z1 * (Y1 + Y1) ≠ 0
    rw [hD0]
    exact fin_mul_ne_zero' hZ1 (fin_mul_ne_zero' (fin_mul_ne_zero' (by decide) hy1)
      (fin_cube_ne_zero hZ1))
  · change ((3 * ((X1 - Z1 * Z1) * (X1 + Z1 * Z1))) * (3 * ((X1 - Z1 * Z1) * (X1 + Z1 * Z1))) -
      ((Y1 + Y1) * (Y1 + Y1) * X1 + (Y1 + Y1) * (Y1 + Y1) * X1)) =
      toFp x3 * (Z1 * (Y1 + Y1)) ^ 2
    have hX3' : toFp x3 * (2 * y1) ^ 2 = (3 * x1 ^ 2 - 3) ^ 2 - 2 * x1 * (2 * y1) ^ 2 := hX3.symm
    rw [hX1, hY1]
    clear hc hy1 h2inv hAdd hX3 hY3 hZ1 hX1 hY1
    grobner
  · change (((Y1 + Y1) * (Y1 + Y1) * X1 + (Y1 + Y1) * (Y1 + Y1) * X1 +
        (Y1 + Y1) * (Y1 + Y1) * X1) -
      (3 * ((X1 - Z1 * Z1) * (X1 + Z1 * Z1))) * (3 * ((X1 - Z1 * Z1) * (X1 + Z1 * Z1)))) *
      (3 * ((X1 - Z1 * Z1) * (X1 + Z1 * Z1))) -
      ((Y1 + Y1) * (Y1 + Y1)) * ((Y1 + Y1) * (Y1 + Y1)) * toFp ((p256 + 1) / 2) =
      toFp y3 * (Z1 * (Y1 + Y1)) ^ 3
    have hX3' : toFp x3 * (2 * y1) ^ 2 = (3 * x1 ^ 2 - 3) ^ 2 - 2 * x1 * (2 * y1) ^ 2 := hX3.symm
    have hY3' : toFp y3 * (2 * y1) ^ 3 =
        (3 * x1 ^ 2 - 3) * (x1 * (2 * y1) ^ 2 - toFp x3 * (2 * y1) ^ 2) - y1 * (2 * y1) ^ 3 := by
      rw [hX3']; exact hY3.symm
    rw [hX1, hY1]
    clear hc hy1 hAdd hX3 hY3 hZ1 hX1 hY1
    grobner

/-- Exact `Fin p256` formula of 4-core mixed Jacobian-affine addition (`do_madd4c_body`/C1/C2/C3).
-/
noncomputable def madd4cFin (X1 Y1 Z1 x2 y2 : Fin p256) : Option (Fin p256 × Fin p256 × Fin p256) :=
  let Z1Z1 := Z1 * Z1
  let U2 := x2 * Z1Z1
  let H := U2 - X1
  let Z1_3 := Z1 * Z1Z1
  let S2 := Z1_3 * y2
  let r := S2 - Y1
  if H = 0 then
    if r = 0 then some (dbl4cFin X1 Y1 Z1)
    else none
  else
    let HH := H * H
    let HHH := H * HH
    let V := X1 * HH
    let T2 := Y1 * HHH
    let X3 := r * r - HHH - V - V
    let dV := V - X3
    let Y3 := r * dV - T2
    let Z3 := H * Z1
    some (X3, Y3, Z3)

theorem madd4cFin_spec {X1 Y1 Z1 x1 y1 x2 y2 : Fin p256}
    (hc1 : y1 ^ 2 = x1 ^ 3 - 3 * x1 + toFp b256)
    (hc2 : y2 ^ 2 = x2 ^ 3 - 3 * x2 + toFp b256)
    (hr : JacReprFin X1 Y1 Z1 x1 y1) :
    match madd4cFin X1 Y1 Z1 x2 y2 with
    | none => affAdd (.pt x1.val y1.val) (.pt x2.val y2.val) = .inf
    | some (X3, Y3, Z3) =>
      ∃ x3 y3, x3 < p256 ∧ y3 < p256 ∧
        affAdd (.pt x1.val y1.val) (.pt x2.val y2.val) = .pt x3 y3 ∧
        JacReprFin X3 Y3 Z3 (toFp x3) (toFp y3) := by
  rcases hr with ⟨hZ1, hX1, hY1⟩
  have hZ2 : Z1 ^ 2 ≠ 0 := fin_sq_ne_zero hZ1
  have hZ3 : Z1 ^ 3 ≠ 0 := fin_cube_ne_zero hZ1
  unfold madd4cFin
  dsimp only
  by_cases hH : x2 * (Z1 * Z1) - X1 = 0
  · rw [ite_eq_left hH]
    have hxEq : x1 = x2 := by
      have hmul0 : Z1 ^ 2 * (x2 - x1) = 0 := by rw [hX1] at hH; grobner
      have h0 : x2 - x1 = 0 := fp_mul_cancel hZ2 (hmul0.trans (Fin.mul_zero _).symm)
      grobner
    by_cases hr0 : Z1 * (Z1 * Z1) * y2 - Y1 = 0
    · rw [ite_eq_left hr0]
      have hyEq : y1 = y2 := by
        have hmul0 : Z1 ^ 3 * (y2 - y1) = 0 := by rw [hY1] at hr0; grobner
        have h0 : y2 - y1 = 0 := fp_mul_cancel hZ3 (hmul0.trans (Fin.mul_zero _).symm)
        grobner
      subst hxEq
      subst hyEq
      exact dbl4cFin_spec hc1 ⟨hZ1, hX1, hY1⟩
    · rw [ite_eq_right hr0]
      have hyNe : y1 ≠ y2 := fun he => hr0 (by rw [hY1, he]; grobner)
      dsimp only [affAdd]
      rw [ite_eq_left ⟨congrArg Fin.val hxEq, fun h => hyNe (Fin.ext h)⟩]
  · rw [ite_eq_right hH]
    have hxNe : x1 ≠ x2 := fun he => hH (by rw [hX1, he]; grobner)
    have hxValNe : x1.val ≠ x2.val := fun h => hxNe (Fin.ext h)
    have hdenNe : fpSub x2.val x1.val % p256 ≠ 0 := by
      intro h0
      apply hxNe
      have hf : toFp (fpSub x2.val x1.val) = 0 := Fin.ext h0
      rw [toFp_sub, show toFp x1.val = x1 from Fin.ext (Nat.mod_eq_of_lt x1.isLt),
        show toFp x2.val = x2 from Fin.ext (Nat.mod_eq_of_lt x2.isLt)] at hf
      grobner
    dsimp only [affAdd, affSlope]
    rw [ite_eq_right (fun h => hxValNe h.1), ite_eq_right hxValNe]
    let lam := fpDiv (fpSub y2.val y1.val) (fpSub x2.val x1.val)
    let x3 := fpSub (fpSqr lam) (fpAdd x1.val x2.val)
    let y3 := fpSub (fpMul lam (fpSub x1.val x3)) y1.val
    have hlam : toFp lam * (x2 - x1) = y2 - y1 := by
      have hmul := congrArg toFp (fpDiv_mul_cancel (a := fpSub y2.val y1.val) hdenNe)
      rw [toFp_mod_p256] at hmul
      simp only [toFp_mul, toFp_sub,
        show toFp x1.val = x1 from Fin.ext (Nat.mod_eq_of_lt x1.isLt),
        show toFp y1.val = y1 from Fin.ext (Nat.mod_eq_of_lt y1.isLt),
        show toFp x2.val = x2 from Fin.ext (Nat.mod_eq_of_lt x2.isLt),
        show toFp y2.val = y2 from Fin.ext (Nat.mod_eq_of_lt y2.isLt)] at hmul
      exact hmul
    have hx3F : toFp x3 = toFp lam ^ 2 - x1 - x2 := by
      dsimp only [x3]
      simp only [toFp_sub, toFp_sqr, toFp_add,
        show toFp x1.val = x1 from Fin.ext (Nat.mod_eq_of_lt x1.isLt),
        show toFp x2.val = x2 from Fin.ext (Nat.mod_eq_of_lt x2.isLt)]
      grobner
    have hy3F : toFp y3 = toFp lam * (x1 - toFp x3) - y1 := by
      dsimp only [y3]
      simp only [toFp_sub, toFp_mul,
        show toFp x1.val = x1 from Fin.ext (Nat.mod_eq_of_lt x1.isLt),
        show toFp y1.val = y1 from Fin.ext (Nat.mod_eq_of_lt y1.isLt)]
    have hZ3ne : (x2 * (Z1 * Z1) - X1) * Z1 ≠ 0 := fin_mul_ne_zero' hH hZ1
    refine ⟨x3, y3, fpSub_lt _ _, fpSub_lt _ _, rfl, hZ3ne, ?_, ?_⟩
    · rw [hx3F, hX1, hY1]
      clear hc1 hc2 hZ1 hX1 hY1 hZ2 hZ3 hH hxNe hxValNe hdenNe hx3F hy3F hZ3ne
      grobner
    · rw [hy3F, hx3F, hX1, hY1]
      clear hc1 hc2 hZ1 hX1 hY1 hZ2 hZ3 hH hxNe hxValNe hdenNe hx3F hy3F hZ3ne
      grobner

/-- **Phase-2 BoringSSL `cmp_x_coordinate` Equivalence (`cmpXCoord_iff`):**
For any `1 ≤ r < n256` and any projective Jacobian point `(X1, Y1, Z1)` representing `(rx, ry)`
(`rx < p256`, `Z1 ≠ 0`), checking `X1 = r * Z1^2 ∨ (r + n256 < p256 ∧ X1 = (r + n256) * Z1^2)`
in `Fin p256` holds iff `rx % n256 = r`. -/
theorem cmpXCoord_iff {r rx : Nat} {X1 Z1 : Fin p256}
    (hr : r < n256) (hrx : rx < p256) (hZ1 : Z1 ≠ 0) (hX1 : X1 = toFp rx * Z1 ^ 2) :
    (X1 = toFp r * Z1 ^ 2 ∨ (r + n256 < p256 ∧ X1 = toFp (r + n256) * Z1 ^ 2)) ↔
      rx % n256 = r := by
  have hZ2 : Z1 ^ 2 ≠ 0 := fin_sq_ne_zero hZ1
  have hnp : n256 < p256 := n256_lt_p256
  have hp2n : p256 < 2 * n256 := by decide
  constructor
  · rintro (h1 | ⟨hlt, h2⟩)
    · rw [hX1] at h1
      have hrxr : rx = r := (toFp_eq_iff_mod hrx (by omega)).mp
        (fp_mul_cancel hZ2 (by rw [Fin.mul_comm, h1, Fin.mul_comm]))
      rw [hrxr, Nat.mod_eq_of_lt hr]
    · rw [hX1] at h2
      have hrxr : rx = r + n256 := (toFp_eq_iff_mod hrx hlt).mp
        (fp_mul_cancel hZ2 (by rw [Fin.mul_comm, h2, Fin.mul_comm]))
      rw [hrxr, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · intro hmod
    by_cases hlt : rx < n256
    · left
      rw [Nat.mod_eq_of_lt hlt] at hmod
      rw [hX1, hmod]
    · right
      have hEq : rx = r + n256 := by
        have h1 : rx = (rx - n256) + n256 := by omega
        have h2 : rx % n256 = rx - n256 := by
          rw [show rx % n256 = (rx - n256 + n256) % n256 from congrArg (· % n256) h1,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      refine ⟨by omega, ?_⟩
      rw [hX1, hEq]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
