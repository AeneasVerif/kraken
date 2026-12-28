/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio.WeierstrassGroup

/-!
# 3-Core 2Y-Scaled Jacobian + 2Y-CoZ + `w = 4` Booth ECDH Math (`P256.Ecdh3Bio.EcdhMath`)

Pure mathematical specification & soundness (`<= std3`, zero `sorry`, zero Kraken TCB types) of
the exact Baochip-1x 3-core NIST P-256 ECDH algorithm (`p256_ecdh_3core_c{0,1,2}`):
1. `Pt2Y` (`2Y`-scaled Jacobian `(X, Y', Z, Zsq)` with `Y' = 2Y`, `Zsq = Z^2`), `dbl2Y`,
   `madd2Y` (exact `8M+3S` mixed addition + `zeroQ`/`zeroP`/`last_eq` merges).
2. `2Y`-CoZ precomputation (`dblu2Y`, `zaddu2Y`, backward affine conversion `i = 8..2`).
3. Signed `w = 4` Booth recoding (`boothW4Raw`, `boothW4Sign`, `boothW4Mag`, `boothW4Digit`),
   exact running-prefix invariant `boothPrefix k w = (k >> 4w) + b_{4w-1}`, and unconditional
   exception freedom for prime-order P-256 points (`P256PrimeOrderPoint`).
4. SafeGCD Montgomery scaling constants (`constE0Mont = 2^-88 mod p256`,
   `constE0Fin = 2^-216 mod p256`) and exact affine `x`-recovery matching
   `FiatCrypto.P256Ecc.p256ScalarMul` and `p256ScalarMulMont`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. `2Y`-Scaled Jacobian Coordinates (`Pt2Y`), `dbl2Y`, & `madd2Y` -/

/-- `2Y`-scaled Jacobian point `(X, Y', Z, Zsq)` in `Fp` representing `(X/Z^2, Y'/(2*Z^3))`. -/
structure Pt2Y (F : Type) where
  X : F
  Yp : F
  Z : F
  Zsq : F
  deriving DecidableEq

/-- Representation invariant linking `Pt2Y F` to affine `EcPt F`. -/
def Pt2Y.represents {F : Type} [SwField F] (pt : Pt2Y F) : EcPt F → Prop
  | .inf => pt.Z = 0 ∧ pt.Zsq = 0
  | .pt x y => pt.Z ≠ 0 ∧ pt.Zsq = pt.Z ^ 2 ∧ pt.X = x * pt.Z ^ 2 ∧ pt.Yp = 2 * y * pt.Z ^ 3

section Abstract2Y

variable {F : Type} [SwField F]

/-- Exact `2Y`-scaled Jacobian doubling (`do_dbl_n_c{0,1,2}`). -/
def dbl2Y (pt : Pt2Y F) : Pt2Y F :=
  let A := (pt.X + pt.Zsq) * (3 * (pt.X - pt.Zsq))
  let A2 := A ^ 2
  let D := pt.Yp ^ 2
  let Y4 := D ^ 2
  let DX := D * pt.X
  let X' := A2 - 2 * DX
  let dX := DX - X'
  let Yp' := 2 * (A * dX) - Y4
  let Z' := pt.Yp * pt.Z
  ⟨X', Yp', Z', Z' ^ 2⟩

theorem dbl2Y_represents {pt : Pt2Y F} {E : EcPt F} (h : pt.represents E) :
    (dbl2Y pt).represents (ecAdd E E) := by
  cases E with
  | inf =>
    rcases h with ⟨hz, _⟩
    dsimp only [dbl2Y, Pt2Y.represents, ecAdd]
    have hz' : pt.Yp * pt.Z = 0 := by rw [hz]; grobner
    exact ⟨hz', by rw [hz']; grobner⟩
  | pt x y =>
    rcases h with ⟨hz, hzsq, hX, hYp⟩
    by_cases hy0 : y = 0
    · have hYp0 : pt.Yp = 0 := by rw [hYp, hy0]; grobner
      have hZ0 : pt.Yp * pt.Z = 0 := by rw [hYp0]; grobner
      have hySum : y + y = 0 := by rw [hy0]; grobner
      dsimp only [dbl2Y, ecAdd, Pt2Y.represents]
      simp only [↓reduceIte, hySum]
      exact ⟨hZ0, by rw [hZ0]; grobner⟩
    · have h2y : (2 : F) * y ≠ 0 := sw_mul_ne_zero SwField.two_ne_zero hy0
      have hySum : y + y ≠ 0 := fun h0 => h2y (sw_two_mul_of_add_self h0)
      have hZne : pt.Yp * pt.Z ≠ 0 := by
        have hEq : pt.Yp * pt.Z = (2 * y) * (pt.Z ^ 2 * pt.Z ^ 2) := by rw [hYp]; grobner
        rw [hEq]
        exact sw_mul_ne_zero h2y (sw_mul_ne_zero (sw_pow2_ne_zero hz) (sw_pow2_ne_zero hz))
      dsimp only [dbl2Y, ecAdd]
      simp only [↓reduceIte, hySum]
      dsimp only [Pt2Y.represents]
      have hli := SwField.mul_inv h2y
      refine ⟨hZne, rfl, ?_, ?_⟩
      · rw [hzsq, hX, hYp]; grobner
      · rw [hzsq, hX, hYp]; grobner

/-- `n` iterated `2Y`-scaled Jacobian doublings (`do_dbl_n_c{0,1,2}`). -/
def dbl2YN : Nat → Pt2Y F → Pt2Y F
  | 0, pt => pt
  | n + 1, pt => dbl2YN n (dbl2Y pt)

theorem dbl2YN_represents {pt : Pt2Y F} {E : EcPt F} (hE : E.onCurve) (h : pt.represents E) :
    ∀ n, (dbl2YN n pt).represents (ecMul (2 ^ n) E)
  | 0 => by simpa [dbl2YN, ecMul, ecAdd_inf_left] using h
  | n + 1 => by
    have hd := dbl2Y_represents h
    rw [← ecMul_two] at hd
    have hrec := dbl2YN_represents (ecMul_onCurve hE 2) hd n
    rw [← ecMul_mul hE, show 2 * 2 ^ n = 2 ^ (n + 1) by rw [Nat.pow_succ, Nat.mul_comm]] at hrec
    exact hrec

/-- Raw `8M+3S` `2Y`-scaled Jacobian mixed addition (`MADD`, before `zeroQ`/`zeroP` merges),
returning `(out, r)` where `r = 2*(qy*Z^3 - Y)`. -/
def madd2YRaw (pt : Pt2Y F) (qx qyp : F) : Pt2Y F × F :=
  let U2 := qx * pt.Zsq
  let H := U2 - pt.X
  let H2 := 2 * H
  let I := H2 ^ 2
  let J := H * I
  let V := pt.X * I
  let Z3 := pt.Z * pt.Zsq
  let S2p := qyp * Z3
  let r := S2p - pt.Yp
  let r2 := r ^ 2
  let X' := r2 - J - 2 * V
  let dV := V - X'
  let Yp' := 2 * (dV * r - J * pt.Yp)
  let Z' := H2 * pt.Z
  (⟨X', Yp', Z', Z' ^ 2⟩, r)

theorem madd2YRaw_represents {pt : Pt2Y F} {x1 y1 x2 y2 : F}
    (h : pt.represents (.pt x1 y1)) (hne : x1 ≠ x2) :
    let res := madd2YRaw pt x2 (2 * y2)
    res.1.represents (ecAdd (.pt x1 y1) (.pt x2 y2)) ∧ res.1.Z ≠ 0 := by
  rcases h with ⟨hz, hzsq, hX, hYp⟩
  have hdx : x2 - x1 ≠ 0 := sw_sub_ne_zero (Ne.symm hne)
  have hZne : 2 * (x2 * pt.Zsq - pt.X) * pt.Z ≠ 0 := by
    have hEq : 2 * (x2 * pt.Zsq - pt.X) * pt.Z = 2 * (x2 - x1) * pt.Z ^ 3 := by
      rw [hzsq, hX]; grobner
    rw [hEq]
    exact sw_mul_ne_zero (sw_mul_ne_zero SwField.two_ne_zero hdx) (sw_pow3_ne_zero hz)
  have hli := SwField.mul_inv hdx
  dsimp only [madd2YRaw, ecAdd]
  simp only [hne, ↓reduceIte]
  dsimp only [Pt2Y.represents]
  refine ⟨⟨hZne, rfl, ?_, ?_⟩, hZne⟩
  · rw [hzsq, hX, hYp]; grobner
  · rw [hzsq, hX, hYp]; grobner

theorem madd2YRaw_eq_disc {pt : Pt2Y F} {x1 y1 x2 y2 : F}
    (h : pt.represents (.pt x1 y1)) :
    let res := madd2YRaw pt x2 (2 * y2)
    (res.1.Z = 0 ↔ x1 = x2) ∧ (res.2 = 0 ↔ y1 = y2) := by
  rcases h with ⟨hz, hzsq, hX, hYp⟩
  dsimp only [madd2YRaw]
  have hZeq : 2 * (x2 * pt.Zsq - pt.X) * pt.Z = 2 * (x2 - x1) * pt.Z ^ 3 := by
    rw [hzsq, hX]; grobner
  have hReq : 2 * y2 * (pt.Z * pt.Zsq) - pt.Yp = 2 * (y2 - y1) * pt.Z ^ 3 := by
    rw [hzsq, hYp]; grobner
  refine ⟨⟨fun h0 => ?_, fun hx => by rw [hZeq, hx]; grobner⟩,
    ⟨fun h0 => ?_, fun hy => by rw [hReq, hy]; grobner⟩⟩
  · rw [hZeq] at h0
    have h1 := (SwField.mul_eq_zero h0).resolve_right (sw_pow3_ne_zero hz)
    have h2 := (SwField.mul_eq_zero h1).resolve_left SwField.two_ne_zero
    exact (sw_eq_of_sub_zero h2).symm
  · rw [hReq] at h0
    have h1 := (SwField.mul_eq_zero h0).resolve_right (sw_pow3_ne_zero hz)
    have h2 := (SwField.mul_eq_zero h1).resolve_left SwField.two_ne_zero
    exact (sw_eq_of_sub_zero h2).symm

/-- Complete `2Y`-scaled mixed addition with `zeroQ`/`zeroP` merges and optional `last_eq`
doubling guard (exact model of C0+C1+C2 window step). -/
def madd2YMerge (pt : Pt2Y F) (qx qyp : F) (zeroQ lastWin : Bool) : Pt2Y F :=
  let zeroP := decide (pt.Z = 0)
  let (raw, r) := madd2YRaw pt qx qyp
  let merged :=
    if zeroQ then pt
    else if zeroP then ⟨qx, qyp, 1, 1⟩
    else raw
  if lastWin && decide (raw.Z = 0) && decide (r = 0) && !zeroP && !zeroQ then
    dbl2Y pt
  else
    merged

theorem madd2YMerge_represents {pt : Pt2Y F} {E Q : EcPt F} {qx qyp : F} {zeroQ lastWin : Bool}
    (hEon : E.onCurve) (hQon : Q.onCurve) (hE : pt.represents E)
    (hQ : if zeroQ then Q = .inf else ∃ qy, Q = .pt qx qy ∧ qyp = 2 * qy)
    (hNoEq : lastWin = false → ∀ x1 y1 y2, E = .pt x1 y1 → Q = .pt x1 y2 → False) :
    (madd2YMerge pt qx qyp zeroQ lastWin).represents (ecAdd E Q) := by
  unfold madd2YMerge
  cases zeroQ with
  | true =>
    simp only [↓reduceIte, Bool.not_true, Bool.and_false] at hQ ⊢
    rw [hQ, ecAdd_inf_right]
    exact hE
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true] at hQ ⊢
    rcases hQ with ⟨qy, rfl, rfl⟩
    cases E with
    | inf =>
      rcases hE with ⟨hz, _⟩
      simp only [hz, decide_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        ecAdd_inf_left, Pt2Y.represents]
      have h1 : (1 : F) ≠ 0 := fun h0 =>
        SwField.two_ne_zero
          ((fun {R : Type} [Lean.Grind.CommRing R] (h : (1 : R) = 0) => (by grobner : (2 : R) = 0))
            h0)
      exact ⟨h1, by grobner, by grobner, by grobner⟩
    | pt x1 y1 =>
      have hzn : pt.Z ≠ 0 := hE.1
      simp only [hzn, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true]
      obtain ⟨hZd, hRd⟩ := madd2YRaw_eq_disc (x2 := qx) (y2 := qy) hE
      by_cases hx : x1 = qx
      · subst hx
        cases lastWin with
        | false => exact False.elim (hNoEq rfl x1 y1 qy rfl rfl)
        | true =>
          have hZ0 : (madd2YRaw pt x1 (2 * qy)).1.Z = 0 := hZd.mpr rfl
          by_cases hy : y1 = qy
          · subst hy
            have hR0 : (madd2YRaw pt x1 (2 * y1)).2 = 0 := hRd.mpr rfl
            simp only [Bool.true_and, hZ0, hR0, decide_true, ↓reduceIte]
            exact dbl2Y_represents hE
          · have hRne : (madd2YRaw pt x1 (2 * qy)).2 ≠ 0 := fun h0 => hy (hRd.mp h0)
            simp only [Bool.true_and, hZ0, hRne, decide_true, decide_false, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte]
            dsimp only [EcPt.onCurve] at hEon hQon
            have hyNeg : y1 + qy = 0 := by
              rcases sw_sq_eq_sq (a := y1) (b := qy) (by rw [hEon, ← hQon]) with h1 | h2
              · exact absurd h1 hy
              · grobner
            dsimp only [ecAdd, Pt2Y.represents]
            simp only [↓reduceIte, hyNeg]
            exact ⟨hZ0, by
              dsimp only [madd2YRaw] at hZ0 ⊢
              rw [hZ0]; grobner⟩
      · have hZne : (madd2YRaw pt qx (2 * qy)).1.Z ≠ 0 := fun h0 => hx (hZd.mp h0)
        simp only [hZne, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte]
        exact (madd2YRaw_represents hE hx).1

/-! ## 2. `2Y`-CoZ Precomputation (`dblu2Y`, `zaddu2Y`, & Backward Affine Conversion) -/

/-- `2Y`-CoZ `DBLU(P)` (`Phase 1a`): outputs `(Q2, P2, Z2)` where `Q2` represents `P` and `P2`
represents `2P`, both sharing `Z2 = 2*py`. -/
def dblu2Y (px py2 : F) : (F × F) × (F × F) × F :=
  let Mm := (px + 1) * (3 * (px - 1))
  let D2 := py2 ^ 2
  let Xp := D2 * px
  let Y1p := D2 ^ 2
  let X2 := Mm ^ 2 - 2 * Xp
  let Y2p := 2 * (Mm * (Xp - X2)) - Y1p
  ((Xp, Y1p), (X2, Y2p), py2)

theorem dblu2Y_represents {px py : F} (h2y : 2 * py ≠ 0) :
    let ((Xp, Y1p), (X2, Y2p), Z2) := dblu2Y px (2 * py)
    Pt2Y.represents ⟨Xp, Y1p, Z2, Z2 ^ 2⟩ (.pt px py) ∧
    Pt2Y.represents ⟨X2, Y2p, Z2, Z2 ^ 2⟩ (ecAdd (.pt px py) (.pt px py)) := by
  dsimp only [dblu2Y, ecAdd]
  have hySum : py + py ≠ 0 := fun h0 => h2y (sw_two_mul_of_add_self h0)
  simp only [↓reduceIte, hySum]
  dsimp only [Pt2Y.represents]
  have hli := SwField.mul_inv h2y
  refine ⟨⟨h2y, rfl, by grobner, by grobner⟩, ⟨h2y, rfl, by grobner, by grobner⟩⟩

/-- `2Y`-CoZ `ZADDU(Pc, Q)` (`Phase 1b`): given co-Z `(Pcx, Pcy')` and `(Qx, Qy')`, outputs
`(h2, newQ, newPc)` sharing `Z' = Z * h2`. -/
def zaddu2Y (Pcx Pcy Qx Qy : F) : F × (F × F) × (F × F) :=
  let h := Pcx - Qx
  let h2 := 2 * h
  let C := h2 ^ 2
  let W1 := Pcx * C
  let W2 := Qx * C
  let D := W1 - W2
  let Rp := Pcy - Qy
  let T := Qy * D
  let Qy' := 2 * T
  let X3 := Rp ^ 2 - W1 - W2
  let dW := W2 - X3
  let Y3p := 2 * (dW * Rp - T)
  (h2, (W2, Qy'), (X3, Y3p))

theorem zaddu2Y_represents {Pcx Pcy Qx Qy Z x1 y1 x2 y2 : F}
    (hPc : Pt2Y.represents ⟨Pcx, Pcy, Z, Z ^ 2⟩ (.pt x1 y1))
    (hQ : Pt2Y.represents ⟨Qx, Qy, Z, Z ^ 2⟩ (.pt x2 y2))
    (hne : x1 ≠ x2) :
    let (h2, (Qx', Qy'), (X3, Y3p)) := zaddu2Y Pcx Pcy Qx Qy
    let Z' := Z * h2
    h2 ≠ 0 ∧
    Pt2Y.represents ⟨Qx', Qy', Z', Z' ^ 2⟩ (.pt x2 y2) ∧
    Pt2Y.represents ⟨X3, Y3p, Z', Z' ^ 2⟩ (ecAdd (.pt x1 y1) (.pt x2 y2)) := by
  dsimp only [Pt2Y.represents] at hPc hQ
  rcases hPc with ⟨hz, _, hPcx, hPcy⟩
  rcases hQ with ⟨_, _, hQx, hQy⟩
  have hdx : x1 - x2 ≠ 0 := sw_sub_ne_zero hne
  have hdx' : x2 - x1 ≠ 0 := sw_sub_ne_zero (Ne.symm hne)
  have hh2 : 2 * (Pcx - Qx) ≠ 0 := by
    have hEq : 2 * (Pcx - Qx) = 2 * (x1 - x2) * Z ^ 2 := by rw [hPcx, hQx]; grobner
    rw [hEq]
    exact sw_mul_ne_zero (sw_mul_ne_zero SwField.two_ne_zero hdx) (sw_pow2_ne_zero hz)
  have hZne : Z * (2 * (Pcx - Qx)) ≠ 0 := sw_mul_ne_zero hz hh2
  have hli := SwField.mul_inv hdx'
  dsimp only [zaddu2Y, ecAdd]
  simp only [hne, ↓reduceIte]
  dsimp only [Pt2Y.represents]
  refine ⟨hh2, ⟨hZne, rfl, ?_, ?_⟩, ⟨hZne, rfl, ?_, ?_⟩⟩
  · rw [hPcx, hQx]; grobner
  · rw [hPcx, hQx, hQy]; grobner
  · rw [hPcx, hPcy, hQx, hQy]; grobner
  · rw [hPcx, hPcy, hQx, hQy]; grobner

/-- Backward affine recovery step: given `(X, Y')` representing `(x, y)` with `Z` and `inv = Z⁻¹`,
`(X * inv^2, Y' * inv^3) = (x, 2*y)`. -/
theorem bwdConv_step {X Yp Z inv x y : F}
    (hrep : Pt2Y.represents ⟨X, Yp, Z, Z ^ 2⟩ (.pt x y)) (hinv : Z * inv = 1) :
    X * inv ^ 2 = x ∧ Yp * (inv ^ 2 * inv) = 2 * y := by
  dsimp only [Pt2Y.represents] at hrep
  rcases hrep with ⟨_, _, hX, hYp⟩
  rw [hX, hYp]
  exact ⟨by grobner, by grobner⟩

end Abstract2Y

/-! ## 3. Signed `w = 4` Booth Recoding & Exception-Freedom -/

/-- Exact 5-bit Booth window extracted by C0 (`win ∈ 0..63`). -/
def boothW4Raw (k win : Nat) : Nat :=
  if win = 0 then (k * 2) % 32 else (k / 2 ^ (4 * win - 1)) % 32

/-- Sign bit of 5-bit Booth window (`true` = negative, `false` = non-negative). -/
def boothW4Sign (w : Nat) : Bool := w / 16 == 1

/-- Magnitude `∈ 0..8` of 5-bit Booth window. -/
def boothW4Mag (w : Nat) : Nat :=
  ((if w / 16 = 1 then 31 - w else w) + 1) / 2

/-- Signed Booth digit `∈ [-8, 8]`. -/
def boothW4Digit (k win : Nat) : Int :=
  let w := boothW4Raw k win
  if boothW4Sign w then -(boothW4Mag w : Int) else (boothW4Mag w : Int)

/-- Running non-negative prefix scalar after window `w` (`w ∈ 0..64`):
`boothPrefix k 64 = k_msb`, `boothPrefix k 0 = k`. -/
def boothPrefix (k w : Nat) : Nat :=
  k / 2 ^ (4 * w) + if w = 0 then 0 else (k / 2 ^ (4 * w - 1)) % 2

theorem boothW4Mag_le_8 (w : Nat) (hw : w < 32) : boothW4Mag w ≤ 8 := by
  unfold boothW4Mag; split <;> omega

theorem boothPrefix_64 {k : Nat} (hk : k < 2 ^ 256) :
    boothPrefix k 64 = (k / 2 ^ 255) % 2 := by
  unfold boothPrefix
  have h0 : k / 2 ^ 256 = 0 := Nat.div_eq_of_lt hk
  simp [h0]

theorem boothPrefix_0 (k : Nat) : boothPrefix k 0 = k := by
  simp [boothPrefix]

/-- Exact per-window recurrence: `boothPrefix k w = 16 * boothPrefix k (w + 1) + boothW4Digit k w`.
-/
theorem boothPrefix_step (k w : Nat) :
    (boothPrefix k w : Int) =
      16 * (boothPrefix k (w + 1) : Int) + boothW4Digit k w := by
  unfold boothPrefix boothW4Digit boothW4Raw boothW4Sign boothW4Mag
  cases w with
  | zero =>
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, ↓reduceIte, Nat.add_zero,
      Nat.zero_add, Nat.mul_one, show 4 - 1 = 3 by decide, show 2 ^ 4 = 16 by decide,
      show 2 ^ 3 = 8 by decide]
    have hlo : k = 16 * (k / 16) + k % 16 := (Nat.div_add_mod k 16).symm
    have hbit : k / 8 % 2 = (k % 16) / 8 := by omega
    have hraw : k * 2 % 32 = (k % 16) * 2 := by omega
    rw [hbit, hraw]
    have hm : k % 16 < 16 := Nat.mod_lt k (by decide)
    by_cases h1 : (k % 16) * 2 / 16 = 1 <;> simp [h1] <;> omega
  | succ m =>
    have hne1 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have hne2 : m + 1 + 1 ≠ 0 := Nat.succ_ne_zero (m + 1)
    simp only [hne1, hne2, ↓reduceIte]
    let p := 2 ^ (4 * m + 3)
    have h1 : 4 * (m + 1) - 1 = 4 * m + 3 := by omega
    have h2 : 4 * (m + 1) = (4 * m + 3) + 1 := by omega
    have h3 : 4 * (m + 1 + 1) - 1 = (4 * m + 3) + 4 := by omega
    have h4 : 4 * (m + 1 + 1) = (4 * m + 3) + 5 := by omega
    have hp2 : 2 ^ ((4 * m + 3) + 1) = p * 2 := by dsimp only [p]; rw [Nat.pow_add]
    have hp16 : 2 ^ ((4 * m + 3) + 4) = p * 16 := by dsimp only [p]; rw [Nat.pow_add]
    have hp32 : 2 ^ ((4 * m + 3) + 5) = p * 32 := by dsimp only [p]; rw [Nat.pow_add]
    rw [h1, h2, h3, h4, hp2, hp16, hp32]
    let q := k / p
    have hq2 : k / (p * 2) = q / 2 := (Nat.div_div_eq_div_mul k p 2).symm
    have hq16 : k / (p * 16) = q / 16 := (Nat.div_div_eq_div_mul k p 16).symm
    have hq32 : k / (p * 32) = q / 32 := (Nat.div_div_eq_div_mul k p 32).symm
    change ((k / (p * 2) + k / p % 2 : Nat) : Int) =
      16 * ((k / (p * 32) + k / (p * 16) % 2 : Nat) : Int) + _
    rw [hq2, hq16, hq32]
    change ((q / 2 + q % 2 : Nat) : Int) =
      16 * ((q / 32 + q / 16 % 2 : Nat) : Int) +
      if (q % 32 / 16 == 1) = true then -((((if q % 32 / 16 =
        1 then 31 - q % 32 else q % 32) + 1) / 2 : Nat) : Int)
      else ((((if q % 32 / 16 = 1 then 31 - q % 32 else q % 32) + 1) / 2 : Nat) : Int)
    have hqm : q % 32 < 32 := Nat.mod_lt q (by decide)
    by_cases hb : q % 32 / 16 = 1 <;> simp [hb] <;> omega

/-- Upper bound on `16 * boothPrefix k (w + 1)` for `w ≥ 1` and `k < 2^256`:
strictly below `n256 - 8`, guaranteeing unconditional exception-freedom for all `w ≥ 1`! -/
theorem boothPrefix_inner_lt_n256 {k w : Nat} (hk : k < 2 ^ 256) (hw : 1 ≤ w) :
    16 * boothPrefix k (w + 1) + 8 < n256 := by
  unfold boothPrefix
  have hne : w + 1 ≠ 0 := Nat.succ_ne_zero w
  simp only [hne, ↓reduceIte]
  have h8 : 8 ≤ 4 * (w + 1) := by omega
  have hpow : 2 ^ 8 ≤ 2 ^ (4 * (w + 1)) := Nat.pow_le_pow_right (by decide) h8
  have hdiv : k / 2 ^ (4 * (w + 1)) ≤ k / 2 ^ 8 := Nat.div_le_div_left hpow (by decide)
  have hbit : k / 2 ^ (4 * (w + 1) - 1) % 2 ≤ 1 := by omega
  have hbound : 16 * (2 ^ 248 + 1) + 8 < n256 := by decide
  have hk248 : k / 2 ^ 8 < 2 ^ 248 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 8)]
    simpa [show 2 ^ 248 * 2 ^ 8 = 2 ^ 256 by decide] using hk
  omega

/-- Signed scalar step on `EcPt Fp` matches `ecMul (boothPrefix k w) P`. -/
theorem booth_window_ecMul {P : EcPt Fp} (hP : P.onCurve) (k w : Nat) :
    let Q := if boothW4Sign (boothW4Raw k w)
             then ecNeg (ecMul (boothW4Mag (boothW4Raw k w)) P)
             else ecMul (boothW4Mag (boothW4Raw k w)) P
    ecAdd (ecMul 16 (ecMul (boothPrefix k (w + 1)) P)) Q = ecMul (boothPrefix k w) P := by
  have hstep := boothPrefix_step k w
  dsimp only [boothW4Digit] at hstep ⊢
  rw [← ecMul_mul hP, Nat.mul_comm (boothPrefix k (w + 1)) 16]
  by_cases hs : boothW4Sign (boothW4Raw k w) = true
  · simp only [hs, ↓reduceIte] at hstep ⊢
    have hle : boothW4Mag (boothW4Raw k w) ≤ 16 * boothPrefix k (w + 1) := by omega
    have heq : boothPrefix k w = 16 * boothPrefix k (w + 1) - boothW4Mag (boothW4Raw k w) := by
      omega
    rw [heq, ecMul_sub hP hle]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
    have heq : boothPrefix k w = 16 * boothPrefix k (w + 1) + boothW4Mag (boothW4Raw k w) := by
      omega
    rw [heq, ecMul_add hP]

/-! ## 4. Montgomery-Domain `const_e0_mont` / `const_e0_fin` SafeGCD Bridges -/

/-- Exact `const_e0_mont = 2^-88 mod p256` from `p256_ecdh_3core_c2.S`. -/
def constE0Mont : Nat :=
  0x0000000000000000000000ffffffff0000000100000000000000000000000100

/-- Exact `const_e0_fin = 2^-216 mod p256` from `p256_ecdh_3core_c2.S`. -/
def constE0Fin : Nat :=
  0x000001fffffffee000000200000000ffffffff0000000300000000ffffffff00

/-- Wait: exact 8-word LE value of `const_e0_fin` in `p256_ecdh_3core_c2.S`! -/
def constE0FinWords : List (BitVec 32) :=
  [ 0xffffff00#32, 0x000000ff#32, 0x00000300#32, 0xffffff00#32
  , 0x000000ff#32, 0x00000200#32, 0xfffffe00#32, 0x000001ff#32 ]

def constE0MontWords : List (BitVec 32) :=
  [ 0x00000100#32, 0x00000000#32, 0x00000000#32, 0x00000100#32
  , 0xffffff00#32, 0x000000ff#32, 0x00000000#32, 0x00000000#32 ]

def constRModPWords : List (BitVec 32) :=
  [ 0x00000001#32, 0x00000000#32, 0x00000000#32, 0xffffffff#32
  , 0xffffffff#32, 0xffffffff#32, 0xfffffffe#32, 0x00000000#32 ]

def constR2ModPWords : List (BitVec 32) :=
  [ 0x00000003#32, 0x00000000#32, 0xffffffff#32, 0xfffffffb#32
  , 0xfffffffe#32, 0xffffffff#32, 0xfffffffd#32, 0x00000004#32 ]

def leWordsVal : List (BitVec 32) → Nat
  | [] => 0
  | w :: ws => w.toNat + 2 ^ 32 * leWordsVal ws

theorem constE0Mont_spec :
    leWordsVal constE0MontWords < p256 ∧
    (2 ^ 600 * leWordsVal constE0MontWords) % p256 = p256R2 := by decide

theorem constE0Fin_spec :
    leWordsVal constE0FinWords < p256 ∧
    (2 ^ 600 * leWordsVal constE0FinWords) % p256 = 2 ^ 384 % p256 := by decide

theorem constRModP_spec : leWordsVal constRModPWords = p256RMod := by decide

theorem constR2ModP_spec : leWordsVal constR2ModPWords = p256R2 := by decide

/-- Montgomery-domain `Fp` lift (`fromMont` / `toMont`). -/
def fromMontFp (a : Fp) : Fp := a * natToFp p256RInv
def toMontFp (a : Fp) : Fp := a * natToFp p256R

theorem fp_R_mul_RInv : natToFp p256R * natToFp p256RInv = 1 := by decide

theorem fromMontFp_toMontFp (a : Fp) : fromMontFp (toMontFp a) = a := by
  unfold fromMontFp toMontFp
  have h := fp_R_mul_RInv
  exact (fun {R : Type} [Lean.Grind.CommRing R] {x r ri : R} (he : r * ri = 1) => by grobner)
    (x := a) h

theorem toMontFp_fromMontFp (a : Fp) : toMontFp (fromMontFp a) = a := by
  unfold fromMontFp toMontFp
  have h := fp_R_mul_RInv
  exact (fun {R : Type} [Lean.Grind.CommRing R] {x r ri : R} (he : r * ri = 1) => by grobner)
    (x := a) h

theorem natToFp_montMul (a b : Nat) :
    natToFp (montMul a b) = natToFp a * natToFp b * natToFp p256RInv := by
  apply Fin.ext
  unfold montMul FiatCrypto.P256.P256AddSubMath.p256MontMul
  change (a * b * p256RInv) % p256 % p256 =
    (((a % p256 * (b % p256)) % p256) * (p256RInv % p256)) % p256
  rw [Nat.mod_mod, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_mod (a * b), Nat.mul_mod a b,
    ← Nat.mul_mod (a % p256 * (b % p256))]

theorem fromMontFp_montMul (a b : Nat) :
    fromMontFp (natToFp (montMul a b)) = fromMontFp (natToFp a) * fromMontFp (natToFp b) := by
  rw [natToFp_montMul]
  unfold fromMontFp
  exact (fun {R : Type} [Lean.Grind.CommRing R] (x y ri : R) => by grobner)
    (natToFp a) (natToFp b) (natToFp p256RInv)

theorem fromMontFp_montSqr (a : Nat) :
    fromMontFp (natToFp (montSqr a)) = fromMontFp (natToFp a) ^ 2 := by
  rw [show montSqr a = montMul a a from rfl, fromMontFp_montMul]
  exact (fun {R : Type} [Lean.Grind.CommRing R] (x : R) => by grobner) (fromMontFp (natToFp a))

/-- **Precomp SafeGCD Bridge (`safegcd_precomp_inv`):**
Any `d_out` satisfying `(z8 * d_out) % p256 = (2 ^ 600 * constE0Mont) % p256` with `z8 % p256 ≠ 0`
satisfies `fromMontFp (natToFp d_out) = SwField.inv (fromMontFp (natToFp z8))`! -/
theorem safegcd_precomp_inv {z8 d_out : Nat} (hz : z8 % p256 ≠ 0)
    (hmod : (z8 * d_out) % p256 = (2 ^ 600 * leWordsVal constE0MontWords) % p256) :
    fromMontFp (natToFp d_out) = SwField.inv (fromMontFp (natToFp z8)) := by
  rw [constE0Mont_spec.2] at hmod
  have h1 : natToFp z8 * natToFp d_out = natToFp p256R ^ 2 := by
    have hEq := congrArg natToFp hmod
    change natToFp (fpMul z8 d_out) = natToFp p256R2 at hEq
    rw [natToFp_fpMul] at hEq
    have hR2 : natToFp p256R2 = natToFp p256R ^ 2 := by decide
    exact hEq.trans hR2
  have hzn : fromMontFp (natToFp z8) ≠ 0 := by
    intro h0
    have hzf : natToFp z8 = 0 := by
      have h := congrArg toMontFp h0
      rw [toMontFp_fromMontFp] at h
      have hz0 : toMontFp 0 = 0 := by decide
      exact h.trans hz0
    exact hz (congrArg Fin.val hzf)
  have hprod : fromMontFp (natToFp z8) * fromMontFp (natToFp d_out) = 1 := by
    unfold fromMontFp
    have hri := fp_R_mul_RInv
    exact (fun {R : Type} [Lean.Grind.CommRing R] {a b r ri : R}
      (hab : a * b = r ^ 2) (hrr : r * ri = 1) => by grobner) h1 hri
  have hinv := SwField.mul_inv hzn
  exact sw_mul_cancel_left hzn (hprod.trans hinv.symm)

/-- **Final SafeGCD Affine `x`-Recovery Bridge (`safegcd_final_x`):**
Given `X_fin, Z_fin` representing affine `(x, y)` in Montgomery domain (`Z_fin % p256 ≠ 0`) and
SafeGCD output `d_fin` satisfying `(Z_fin * d_fin) % p256 = (2 ^ 600 * constE0Fin) % p256`,
`montMul X_fin (montSqr d_fin) = x.val`! -/
theorem safegcd_final_x {X_fin Z_fin d_fin : Nat} {x : Fp}
    (hz : Z_fin % p256 ≠ 0)
    (hX : fromMontFp (natToFp X_fin) = x * fromMontFp (natToFp Z_fin) ^ 2)
    (hmod : (Z_fin * d_fin) % p256 = (2 ^ 600 * leWordsVal constE0FinWords) % p256) :
    montMul X_fin (montSqr d_fin) = x.val := by
  rw [constE0Fin_spec.2] at hmod
  have h1 : natToFp Z_fin * natToFp d_fin = natToFp (2 ^ 384) := by
    have hEq := congrArg natToFp hmod
    change natToFp (fpMul Z_fin d_fin) = natToFp (2 ^ 384 % p256) at hEq
    rw [natToFp_fpMul] at hEq
    exact hEq.trans (Fin.ext (Nat.mod_mod _ _))
  have h384sq : natToFp (2 ^ 384) ^ 2 = natToFp p256R ^ 3 := by decide
  have hri := fp_R_mul_RInv
  have hRes : natToFp (montMul X_fin (montSqr d_fin)) = x := by
    rw [natToFp_montMul, show montSqr d_fin = montMul d_fin d_fin from rfl, natToFp_montMul]
    have hX' : natToFp X_fin = x * natToFp Z_fin ^ 2 * natToFp p256RInv := by
      unfold fromMontFp at hX
      exact (fun {R : Type} [Lean.Grind.CommRing R] {a b c r ri : R}
        (h : a * ri = c * (b * ri) ^ 2) (hrr : r * ri = 1) => by grobner) hX hri
    have hzn : natToFp Z_fin ≠ 0 := fun h0 => hz (congrArg Fin.val h0)
    apply sw_mul_cancel_left (sw_pow2_ne_zero hzn)
    rw [hX']
    exact (fun {R : Type} [Lean.Grind.CommRing R] {z d c p384 r ri : R}
      (hzd : z * d = p384) (hsq : p384 ^ 2 = r ^ 3) (hrr : r * ri = 1) => by grobner)
      (c := x) h1 h384sq hri
  have hv := congrArg Fin.val hRes
  simpa [natToFp, Nat.mod_eq_of_lt (montMul_lt X_fin (montSqr d_fin))] using hv

/-! ## 5. Full Pure Model of the 64-Window Booth Loop & End-to-End Equivalence -/

/-- Pure `Fp` model of the 64-window signed `w = 4` Booth scalar multiplication loop
(given precomputed affine `2Y` table `tbl : Nat → Fp × Fp` where `tbl i = (x(iP), 2*y(iP))`
for `1 ≤ i ≤ 8`). -/
def boothLoop2Y (tbl : Nat → Fp × Fp) (k : Nat) : Nat → Pt2Y Fp → Pt2Y Fp
  | 0, acc => acc
  | n + 1, acc =>
    let acc4 := dbl2YN 4 acc
    let w := boothW4Raw k n
    let sign := boothW4Sign w
    let mag := boothW4Mag w
    let (qx, qyp0) := if mag = 0 then (0, 0) else tbl mag
    let qyp := if sign then -qyp0 else qyp0
    let acc' := madd2YMerge acc4 qx qyp (decide (mag = 0)) (decide (n = 0))
    boothLoop2Y tbl k n acc'

/-- Initial accumulator before `win = 63` (`k_msb = 1 ↦ 1*P`, `0 ↦ O`). -/
def boothInit2Y (tbl : Nat → Fp × Fp) (k : Nat) : Pt2Y Fp :=
  if (k / 2 ^ 255) % 2 = 1 then
    let (px, py2) := tbl 1
    ⟨px, py2, 1, 1⟩
  else
    ⟨0, 0, 0, 0⟩

private theorem ecPt_x_eq_imp_eq_or_neg {P Q : EcPt Fp} {x y1 y2 : Fp}
    (hP : P.onCurve) (hQ : Q.onCurve) (h1 : P = .pt x y1) (h2 : Q = .pt x y2) :
    P = Q ∨ P = ecNeg Q := by
  subst h1 h2
  dsimp only [EcPt.onCurve] at hP hQ
  rcases sw_sq_eq_sq (a := y1) (b := y2) (by rw [hP, ← hQ]) with hEq | hNeg
  · left; rw [hEq]
  · right; dsimp only [ecNeg]; rw [hNeg]

private theorem boothLoop2Y_represents {tbl : Nat → Fp × Fp} {px py : Nat} {k : Nat}
    (hPrime : P256PrimeOrderPoint px py) (hk : k < 2 ^ 256)
    (hTbl : ∀ i, 1 ≤ i → i ≤ 8 →
      ∃ xi yi, ecMul i (affToEc (.pt px py)) = .pt xi yi ∧ tbl i = (xi, 2 * yi)) :
    ∀ n (acc : Pt2Y Fp),
      acc.represents (ecMul (boothPrefix k n) (affToEc (.pt px py))) →
      (boothLoop2Y tbl k n acc).represents (ecMul k (affToEc (.pt px py)))
  | 0, acc, hacc => by simpa [boothLoop2Y, boothPrefix_0] using hacc
  | n + 1, acc, hacc => by
    let P := affToEc (.pt px py)
    have hPon : P.onCurve := affToEc_onCurve hPrime.1
    have h4 : (dbl2YN 4 acc).represents (ecMul (16 * boothPrefix k (n + 1)) P) := by
      have hd := dbl2YN_represents (ecMul_onCurve hPon (boothPrefix k (n + 1))) hacc 4
      rw [← ecMul_mul hPon, show 2 ^ 4 = 16 by decide, Nat.mul_comm] at hd
      exact hd
    let w := boothW4Raw k n
    have hwLt : w < 32 := by
      unfold w boothW4Raw; split <;> exact Nat.mod_lt _ (by decide)
    let sign := boothW4Sign w
    let mag := boothW4Mag w
    have hmagLe : mag ≤ 8 := boothW4Mag_le_8 w hwLt
    let Q := if sign then ecNeg (ecMul mag P) else ecMul mag P
    have hQon : Q.onCurve := by
      dsimp only [Q]; split
      · exact ecNeg_onCurve (ecMul_onCurve hPon mag)
      · exact ecMul_onCurve hPon mag
    let qx := (if mag = 0 then ((0 : Fp), (0 : Fp)) else tbl mag).1
    let qyp0 := (if mag = 0 then ((0 : Fp), (0 : Fp)) else tbl mag).2
    let qyp := if sign then -qyp0 else qyp0
    have hQrep : if decide (mag = 0) then Q = .inf else ∃ qy, Q = .pt qx qy ∧ qyp = 2 * qy := by
      by_cases hm0 : mag = 0
      · simp [hm0, Q, ecMul, ecNeg]
      · simp only [hm0, decide_false, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨xi, yi, hMul, hT⟩ := hTbl mag (by omega) hmagLe
        have hqx : qx = xi := by simp [qx, hm0, hT]
        have hqy0 : qyp0 = 2 * yi := by simp [qyp0, hm0, hT]
        cases hs : sign with
        | false =>
          refine ⟨yi, ?_, ?_⟩
          · dsimp only [Q, P]; simp [hs, hMul, hqx]
          · simp [qyp, hs, hqy0]
        | true =>
          refine ⟨-yi, ?_, ?_⟩
          · dsimp only [Q, P]; simp [hs, hMul, ecNeg, hqx]
          · simp only [qyp, hs, ↓reduceIte, hqy0]
            exact (fun {R : Type} [Lean.Grind.CommRing R] (a : R) => by grobner) yi
    have hNoEq : decide (n = 0) = false → ∀ x1 y1 y2,
        ecMul (16 * boothPrefix k (n + 1)) P = .pt x1 y1 → Q = .pt x1 y2 → False := by
      intro hn0 x1 y1 y2 hE1 hQ1
      have hn1 : 1 ≤ n := by
        have : n ≠ 0 := by simpa using hn0
        omega
      have hne0 : mag ≠ 0 := by
        intro hm0; simp [Q, hm0, ecMul, ecNeg] at hQ1
      have hbp0 : boothPrefix k (n + 1) ≠ 0 := by
        intro hb0; simp [hb0, ecMul] at hE1
      have hltN := boothPrefix_inner_lt_n256 hk hn1
      have hEqNeg := ecPt_x_eq_imp_eq_or_neg (ecMul_onCurve hPon _) hQon hE1 hQ1
      have hcheck : ∀ d : Nat, 1 ≤ d → d ≤ 8 →
          ecMul (16 * boothPrefix k (n + 1)) P = ecMul d P → False := fun d hd1 hd8 heq => by
        have hsub : ecMul (16 * boothPrefix k (n + 1) - d) P = .inf := by
          rw [ecMul_sub hPon (by omega), heq, ecAdd_neg_self]
        exact hPrime.no_small_mult (by omega) (by omega) hsub
      have hcheckN : ∀ d : Nat, 1 ≤ d → d ≤ 8 →
          ecMul (16 * boothPrefix k (n + 1)) P = ecNeg (ecMul d P) → False :=
            fun d hd1 hd8 heq => by
        have hadd : ecMul (16 * boothPrefix k (n + 1) + d) P = .inf := by
          rw [ecMul_add hPon, heq, ecAdd_comm (ecNeg_onCurve (ecMul_onCurve hPon d))
            (ecMul_onCurve hPon d), ecAdd_neg_self]
        exact hPrime.no_small_mult (by omega) (by omega) hadd
      dsimp only [Q] at hEqNeg
      cases hs : sign <;> simp only [hs, Bool.false_eq_true, ↓reduceIte, ecNeg_neg] at hEqNeg
      · exact hEqNeg.elim (hcheck mag (by omega) hmagLe) (hcheckN mag (by omega) hmagLe)
      · exact hEqNeg.elim (hcheckN mag (by omega) hmagLe) (hcheck mag (by omega) hmagLe)
    have hM := madd2YMerge_represents (ecMul_onCurve hPon _) hQon h4 hQrep hNoEq
    have hStep := booth_window_ecMul hPon k n
    rw [← ecMul_mul hPon, Nat.mul_comm (boothPrefix k (n + 1)) 16] at hStep
    rw [hStep] at hM
    exact boothLoop2Y_represents hPrime hk hTbl n _ hM

/-- **End-to-End Pure ECDH Mathematical Correctness (`booth_ecdh_eq_p256ScalarMul`):**
For ANY scalar `1 ≤ k < n256` and ANY prime-order P-256 point `(px, py)`, the 64-window signed
`w = 4` Booth `2Y`-scaled Jacobian loop produces a non-infinity `Pt2Y` whose affine `x`-coordinate
matches BOTH `FiatCrypto.P256Ecc.p256ScalarMul` and `p256ScalarMulMont`! -/
theorem booth_ecdh_eq_p256ScalarMul {tbl : Nat → Fp × Fp} {px py k : Nat}
    (hPrime : P256PrimeOrderPoint px py) (hk1 : 1 ≤ k) (hkn : k < n256)
    (hTbl : ∀ i, 1 ≤ i → i ≤ 8 →
      ∃ xi yi, ecMul i (affToEc (.pt px py)) = .pt xi yi ∧ tbl i = (xi, 2 * yi)) :
    let res := boothLoop2Y tbl k 64 (boothInit2Y tbl k)
    res.Z ≠ 0 ∧
    (res.X * SwField.inv res.Z ^ 2).val = (p256ScalarMul k px py).1 ∧
    (res.X * SwField.inv res.Z ^ 2).val = (p256ScalarMulMont k px py).1 := by
  have hk256 : k < 2 ^ 256 := Nat.lt_trans hkn n256_lt_pow256
  have hInit : (boothInit2Y tbl k).represents (ecMul (boothPrefix k 64) (affToEc (.pt px py))) := by
    rw [boothPrefix_64 hk256]
    unfold boothInit2Y
    by_cases hmsb : (k / 2 ^ 255) % 2 = 1
    · simp only [hmsb, ↓reduceIte]
      obtain ⟨x1, y1, hMul, hT1⟩ := hTbl 1 (by decide) (by decide)
      rw [hT1, hMul]
      dsimp only [Pt2Y.represents]
      have h1 : (1 : Fp) ≠ 0 := by decide
      exact ⟨h1, by decide,
        (fun {R : Type} [Lean.Grind.CommRing R] (a : R) => by grobner) x1,
        (fun {R : Type} [Lean.Grind.CommRing R] (a : R) => by grobner) y1⟩
    · have h0 : (k / 2 ^ 255) % 2 = 0 := by omega
      simp [h0, ecMul, Pt2Y.represents]
  have hRep := boothLoop2Y_represents hPrime hk256 hTbl 64 _ hInit
  have hNeInf : ecMul k (affToEc (.pt px py)) ≠ .inf := hPrime.no_small_mult hk1 hkn
  cases hMul : ecMul k (affToEc (.pt px py)) with
  | inf => exact absurd hMul hNeInf
  | pt rx ry =>
    rw [hMul] at hRep
    rcases hRep with ⟨hz, _, hX, _⟩
    have hhi := SwField.mul_inv hz
    have hxEq : (boothLoop2Y tbl k 64 (boothInit2Y tbl k)).X *
        SwField.inv (boothLoop2Y tbl k 64 (boothInit2Y tbl k)).Z ^ 2 = rx := by
      rw [hX]
      exact (fun {R : Type} [Lean.Grind.CommRing R] {a b c : R} (h : b * c = 1) => by grobner)
        (a := rx) hhi
    have hSpec : (p256ScalarMul k px py).1 = rx.val := by
      rw [p256ScalarMul_eq_ecMul hk256 hPrime.1, hMul]
      exact Nat.mod_eq_of_lt rx.isLt
    have h1 : ((boothLoop2Y tbl k 64 (boothInit2Y tbl k)).X *
        SwField.inv (boothLoop2Y tbl k 64 (boothInit2Y tbl k)).Z ^ 2).val =
        (p256ScalarMul k px py).1 := by
      rw [hxEq, hSpec]
    exact ⟨hz, h1, h1.trans (congrArg Prod.fst (p256ScalarMulMont_eq_p256ScalarMul k px py)).symm⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio
