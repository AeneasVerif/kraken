/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Math

/-!
# Stages 1–5 Precomputation Table Soundness (`Ecdh4Bio.PrecompMath`)

Zero-Kraken-TCB algebraic proof (`<= std3`, zero `sorry`) for Phases 1–5 of `p256_ecdh_4core`:
- Phase 2: 2Y-CoZ `dblu2y` (`1P → (1P', 2P)` with shared `Z₂ = 2y`).
- Phase 3: 6× 2Y-CoZ `zaddu2y` (`3P..8P` with `Z_{i+1} = Z_i · h2_{i-2}`).
- Phase 4: SafeGCD #1 (`invZ₈ · Z₈ ≡ 1 mod p256`).
- Phase 5: 7× backward affine normalization producing `Ecdh4TableOk (.pt x y) tbl` for `1P..8P`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-- State of the 6-step ZADDU forward pass (`i = 2..7`):
current CoZ `(P_cur, Q_cur)` sharing `Z`, plus accumulated table entries `(X_j, Y2_j, Z_j)` and
`h2` factors. -/
structure PrecompState where
  pCur : J2yPt
  qCur : J2yPt
  xs   : Nat → Nat
  y2s  : Nat → Nat
  zs   : Nat → Nat
  h2s  : Nat → Nat

/-- Initial precomp state right after Phase 2 (`dblu2y x y`, before the 6 ZADDU steps). -/
def precompInit (x y : Nat) : PrecompState :=
  let (q1, q2) := dblu2y x y
  { pCur := q2
    qCur := q1
    xs := fun i => if i = 0 then x else if i = 1 then q2.X else 0
    y2s := fun i => if i = 0 then fpAdd y y else if i = 1 then q2.Y2 else 0
    zs := fun i => if i = 1 then q2.Z else 1
    h2s := fun _ => 0 }

/-- One ZADDU iteration at index `i ∈ 2..7`: computes `(i + 1)P` and stores `X, Y2, Z, h2`. -/
def precompZadduStep (st : PrecompState) (i : Nat) : PrecompState :=
  let (pn, qn, h2v) := zaddu2y st.pCur.X st.pCur.Y2 st.qCur.X st.qCur.Y2 st.pCur.Z
  { pCur := pn
    qCur := qn
    xs := fun j => if j = i then pn.X else st.xs j
    y2s := fun j => if j = i then pn.Y2 else st.y2s j
    zs := fun j => if j = i then pn.Z else st.zs j
    h2s := fun j => if j = i - 2 then h2v else st.h2s j }

/-- Run `d` ZADDU iterations (`d = 0..6`, indices `2..d+1`). -/
def precompForward (x y : Nat) : Nat → PrecompState
  | 0 => precompInit x y
  | d + 1 => precompZadduStep (precompForward x y d) (d + 2)

/-- Full 7-step backward normalization state (index `i` going from `7` down to `1`). -/
def precompBwdAux (st : PrecompState) : Nat → Nat → (Nat → Nat × Nat)
  | 0, _ => fun j => if j = 0 then (st.xs 0, st.y2s 0) else (0, 0)
  | i + 1, invZ =>
    let invZ2 := fpSqr invZ
    let invZ3 := fpMul invZ2 invZ
    let xi := fpMul (st.xs (i + 1)) invZ2
    let yi := fpMul (st.y2s (i + 1)) invZ3
    let invZNext := if i = 0 then invZ else fpMul invZ (st.h2s (i - 1))
    let rest := precompBwdAux st i invZNext
    fun j => if j = i + 1 then (xi, yi) else rest j

/-- Full Stages 1–5 table builder given `invZ8` satisfying `(invZ8 * Z_7) % p256 = 1`. -/
def ecdh4PrecompTbl (x y invZ8 : Nat) : Nat → Nat × Nat :=
  precompBwdAux (precompForward x y 6) 7 invZ8

private theorem affMulNat_one (P : AffPt) : affMulNat 1 P = P := rfl

private theorem affMulNat_two (P : AffPt) : affMulNat 2 P = affAdd P P := rfl

private theorem primeOrder_y_ne_zero {x y : Nat} (hPO : P256PrimeOrder (.pt x y)) : y ≠ 0 := by
  intro hy0
  subst hy0
  have h2 : affAdd (.pt x 0) (.pt x 0) = .inf := by
    simp only [affAdd, ↓reduceIte, ne_eq, not_true_eq_false, and_false]
  have h2m : affMulNat 2 (.pt x 0) = .inf := h2
  exact hPO.2.2 2 (by decide) (by decide) h2m

private theorem ten_lt_n256 : 10 < n256 := by decide

private theorem precompForward_inv {x y : Nat} (hPO : P256PrimeOrder (.pt x y)) :
    ∀ d : Nat, d ≤ 6 →
      let st := precompForward x y d
      st.qCur.Z = st.pCur.Z ∧
      st.zs (d + 1) = st.pCur.Z ∧
      J2yRep st.pCur (affMulNat (d + 2) (.pt x y)) ∧
      J2yRep st.qCur (.pt x y) ∧
      st.xs 0 = x ∧ st.y2s 0 = fpAdd y y ∧
      (∀ j, 1 ≤ j → j ≤ d + 1 →
        J2yRep ⟨st.xs j, st.y2s j, st.zs j⟩ (affMulNat (j + 1) (.pt x y))) ∧
      (∀ j, 1 ≤ j → j ≤ d →
        st.zs (j + 1) = fpMul (st.zs j) (st.h2s (j - 1))) := by
  intro d
  induction d with
  | zero =>
    intro _
    have hy0 := primeOrder_y_ne_zero hPO
    have hdbl := dblu2y_spec hPO.1 hy0
    dsimp only [precompForward, precompInit]
    rcases hD : dblu2y x y with ⟨q1, q2⟩
    rw [hD] at hdbl
    dsimp only at hdbl
    have h2 : affMulNat 2 (.pt x y) = affAdd (.pt x y) (.pt x y) := affMulNat_two (.pt x y)
    have hQZ0 : q1.Z = q2.Z := by
      unfold dblu2y at hD
      injection hD with hq1 hq2
      rw [← hq1, ← hq2]
    refine ⟨hQZ0, rfl, h2.symm ▸ hdbl.2, hdbl.1, rfl, rfl, ?_, ?_⟩
    · intro j hj1 hj2
      have hj : j = 1 := by omega
      subst hj
      exact h2.symm ▸ hdbl.2
    · intro j hj1 hj2
      omega
  | succ m ih =>
    intro hm
    have hPrev := ih (by omega)
    dsimp only at hPrev
    rcases hPrev with ⟨hQZ, hZs, hPcur, hQcur, hX0, hY0, hAll, hChain⟩
    let st := precompForward x y m
    have hNeInf : affMulNat (m + 2) (.pt x y) ≠ .inf :=
      hPO.2.2 (m + 2) (by omega) (Nat.lt_trans (by omega) ten_lt_n256)
    have hOc : (affMulNat (m + 2) (.pt x y)).onCurve := affMulNat_onCurve hPO.1 (m + 2)
    cases hPt : affMulNat (m + 2) (.pt x y) with
    | inf => exact absurd hPt hNeInf
    | pt x1 y1 =>
      rw [hPt] at hPcur hOc
      have hXne : x1 ≠ x := by
        have h10 := ten_lt_n256
        have h1 : (1 : Int) ≤ (m + 2 : Int) + 1 := by omega
        have h2 : (m + 2 : Int) + 1 < (n256 : Int) := by omega
        have h3 : (1 : Int) ≤ (m + 2 : Int) - 1 := by omega
        have h4 : (m + 2 : Int) - 1 < (n256 : Int) := by omega
        have ha : affMulInt ((m + 2 : Nat) : Int) (.pt x y) = .pt x1 y1 := hPt
        have hb : affMulInt (1 : Int) (.pt x y) = .pt x y := affMulNat_one (.pt x y)
        exact primeOrder_x_ne hPO h1 h2 h3 h4 x1 y1 x y ha hb
      have hQcurZ : J2yRep ⟨st.qCur.X, st.qCur.Y2, st.pCur.Z⟩ (.pt x y) := by
        rw [← hQZ]
        exact hQcur
      have hZ := zaddu2y_spec hOc hPO.1 hXne hPcur hQcurZ
      have hAddStep : affAdd (.pt x1 y1) (.pt x y) = affMulNat (m + 3) (.pt x y) := by
        rw [← hPt]
        rfl
      dsimp only [precompForward, precompZadduStep]
      change let (pn, qn, h2v) := zaddu2y st.pCur.X st.pCur.Y2 st.qCur.X st.qCur.Y2 st.pCur.Z
        _
      rcases hZeq : zaddu2y st.pCur.X st.pCur.Y2 st.qCur.X st.qCur.Y2 st.pCur.Z with ⟨pn, qn, h2v⟩
      rw [hZeq] at hZ
      dsimp only at hZ
      rw [hAddStep] at hZ
      have hQZ1 : qn.Z = pn.Z := by
        unfold zaddu2y at hZeq
        injection hZeq with hpn hrest
        injection hrest with hqn _
        rw [← hpn, ← hqn]
      have hZn : pn.Z = fpMul st.pCur.Z h2v := by
        unfold zaddu2y at hZeq
        injection hZeq with hpn hrest
        injection hrest with _ hh2
        rw [← hpn, ← hh2]
      refine ⟨hQZ1, by simp only [↓reduceIte], hZ.2.1, hZ.2.2,
        by simp only [show (0 : Nat) ≠ m + 2 by omega, ↓reduceIte, hX0],
        by simp only [show (0 : Nat) ≠ m + 2 by omega, ↓reduceIte, hY0], ?_, ?_⟩
      · intro j hj1 hj2
        by_cases hje : j = m + 2
        · subst hje
          simp only [↓reduceIte]
          exact hZ.2.1
        · have hjle : j ≤ m + 1 := by omega
          simp only [hje, ↓reduceIte]
          exact hAll j hj1 hjle
      · intro j hj1 hj2
        by_cases hje : j = m + 1
        · subst hje
          simp only [show m + 1 + 1 = m + 2 by omega, ↓reduceIte,
            show m + 1 ≠ m + 2 by omega, show m + 2 - 2 = m by omega, show m + 1 - 1 = m by omega]
          rw [hZs, hZn]
        · have hjle : j ≤ m := by omega
          have h1 : j + 1 ≠ m + 2 := by omega
          have h2 : j ≠ m + 2 := by omega
          have h3 : j - 1 ≠ m + 2 - 2 := by omega
          simp only [h1, h2, h3, ↓reduceIte]
          exact hChain j hj1 hjle

private theorem invZ_chain_step {zPrev h2 invZ : Nat}
    (hInv : (invZ * fpMul zPrev h2) % p256 = 1) :
    (fpMul invZ h2 * zPrev) % p256 = 1 := by
  have h1 : (invZ * (zPrev * h2 % p256)) % p256 = 1 := hInv
  have h2' : (invZ * (zPrev * h2)) % p256 = 1 := by
    rwa [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod] at h1
  have h3 : ((invZ * h2 % p256) * zPrev) % p256 = (invZ * (zPrev * h2)) % p256 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_comm h2 zPrev]
  exact h3.trans h2'

private theorem precompBwd_ok_aux {x y : Nat} (hPO : P256PrimeOrder (.pt x y))
    (st : PrecompState)
    (hX0 : st.xs 0 = x) (hY0 : st.y2s 0 = fpAdd y y)
    (hAll : ∀ j, 1 ≤ j → j ≤ 7 →
      J2yRep ⟨st.xs j, st.y2s j, st.zs j⟩ (affMulNat (j + 1) (.pt x y)))
    (hChain : ∀ j, 1 ≤ j → j ≤ 6 →
      st.zs (j + 1) = fpMul (st.zs j) (st.h2s (j - 1))) :
    ∀ n : Nat, n ≤ 7 → ∀ invZ : Nat,
      (n ≥ 1 → (invZ * st.zs n) % p256 = 1) →
      ∀ j : Nat, j ≤ n →
        match affMulNat (j + 1) (.pt x y) with
        | .inf => False
        | .pt bx by_ =>
            (precompBwdAux st n invZ j).1 % p256 = bx % p256 ∧
            (precompBwdAux st n invZ j).2 % p256 = fpAdd by_ by_ := by
  intro n
  induction n with
  | zero =>
    intro _ invZ _ j hj
    have hj0 : j = 0 := by omega
    subst hj0
    have h1 : affMulNat 1 (.pt x y) = .pt x y := affMulNat_one (.pt x y)
    rw [h1]
    simp only [precompBwdAux, ↓reduceIte, hX0, hY0]
    exact ⟨trivial, Nat.mod_eq_of_lt (Nat.mod_lt _ p256_pos)⟩
  | succ k ih =>
    intro hk invZ hInv j hj
    have hInvK := hInv (by omega)
    by_cases hje : j = k + 1
    · subst hje
      have hRep := hAll (k + 1) (by omega) (by omega)
      have hNe : affMulNat (k + 2) (.pt x y) ≠ .inf :=
        hPO.2.2 (k + 2) (by omega) (Nat.lt_trans (by omega) ten_lt_n256)
      have hOc : (affMulNat (k + 2) (.pt x y)).onCurve := affMulNat_onCurve hPO.1 (k + 2)
      cases hPt : affMulNat (k + 2) (.pt x y) with
      | inf => exact absurd hPt hNe
      | pt bx by_ =>
        rw [hPt] at hRep hOc
        have hBn := bwd_norm_step hOc.1 hRep hInvK
        simp only [precompBwdAux, ↓reduceIte]
        exact ⟨by rw [hBn.1], by
          rw [hBn.2]
          exact Nat.mod_eq_of_lt (Nat.mod_lt _ p256_pos)⟩
    · have hjle : j ≤ k := by omega
      have hInvPrev : k ≥ 1 →
          ((if k = 0 then invZ else fpMul invZ (st.h2s (k - 1))) * st.zs k) % p256 = 1 := by
        intro hk1
        have hk0 : k ≠ 0 := by omega
        simp only [hk0, ↓reduceIte]
        have hCh := hChain k hk1 (by omega)
        rw [hCh] at hInvK
        exact invZ_chain_step hInvK
      have hRec := ih (by omega) _ hInvPrev j hjle
      cases hPt : affMulNat (j + 1) (.pt x y) with
      | inf =>
        rw [hPt] at hRec
        exact hRec
      | pt bx by_ =>
        rw [hPt] at hRec
        simpa [precompBwdAux, hje] using hRec

/-- **Stages 1–5 Precomputation Soundness (`ecdh4PrecompTbl_ok`):**
For any prime-order point `P = (x, y)` on NIST P-256:
1. The final CoZ denominator `Z₇` is nonzero mod `p256`.
2. For any `invZ8` with `(invZ8 * Z₇) % p256 = 1` (e.g. `fromMont dOut` from SafeGCD #1),
   `ecdh4PrecompTbl x y invZ8` satisfies `Ecdh4TableOk (.pt x y)`! -/
theorem ecdh4PrecompTbl_ok {x y : Nat} (hPO : P256PrimeOrder (.pt x y)) :
    let st := precompForward x y 6
    st.pCur.Z % p256 ≠ 0 ∧
    ∀ invZ8 : Nat, (invZ8 * st.pCur.Z) % p256 = 1 →
      Ecdh4TableOk (.pt x y) (ecdh4PrecompTbl x y invZ8) := by
  have hMain : ∀ d : Nat, d = 6 →
      let st := precompForward x y d
      st.pCur.Z % p256 ≠ 0 ∧
      ∀ invZ8 : Nat, (invZ8 * st.pCur.Z) % p256 = 1 →
        Ecdh4TableOk (.pt x y) (precompBwdAux st 7 invZ8) := by
    intro d hd
    have hFwd := precompForward_inv hPO d (by omega)
    dsimp only at hFwd ⊢
    rcases hFwd with ⟨_, hZ7, hP7, _, hX0, hY0, hAll, hChain⟩
    have hNe8 : affMulNat (d + 2) (.pt x y) ≠ .inf :=
      hPO.2.2 (d + 2) (by omega) (Nat.lt_trans (by omega) ten_lt_n256)
    have hZ7nz : (precompForward x y d).pCur.Z % p256 ≠ 0 := by
      cases hPt : affMulNat (d + 2) (.pt x y) with
      | inf => exact absurd hPt hNe8
      | pt x8 y8 =>
        rw [hPt] at hP7
        exact hP7.1
    refine ⟨hZ7nz, fun invZ8 hInv8 i hi => ?_⟩
    have hAll7 : ∀ j, 1 ≤ j → j ≤ 7 →
        J2yRep ⟨(precompForward x y d).xs j, (precompForward x y d).y2s j,
          (precompForward x y d).zs j⟩ (affMulNat (j + 1) (.pt x y)) :=
      fun j hj1 hj2 => hAll j hj1 (by omega)
    have hCh6 : ∀ j, 1 ≤ j → j ≤ 6 →
        (precompForward x y d).zs (j + 1) =
          fpMul ((precompForward x y d).zs j) ((precompForward x y d).h2s (j - 1)) :=
      fun j hj1 hj2 => hChain j hj1 (by omega)
    have hZ7' : (precompForward x y d).zs 7 = (precompForward x y d).pCur.Z := by
      rwa [show d + 1 = 7 by omega] at hZ7
    exact precompBwd_ok_aux hPO (precompForward x y d) hX0 hY0 hAll7 hCh6 7
      (Nat.le_refl 7) invZ8 (fun _ => hZ7'.symm ▸ hInv8) i (by omega)
  exact hMain 6 rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
