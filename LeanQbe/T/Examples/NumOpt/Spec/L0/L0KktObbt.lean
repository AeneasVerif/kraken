/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0ObbtSoundness
import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanGrind
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.L0KktObbt`: Tier-0 Signed-`ŷ` KKT Dual-Sphere `OBBT` (`mode 2`, `tag 15`)

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`, over `ℚ^p` and EVERY `[ArchimedeanField R]`)
formal soundness proofs for Upgrade 1A (`T1ab`: Single-Cut Signed-`ŷ` KKT `OBBT`, `L0C1` `tag 15`,
`mode 2`):

1. **Signed-`ŷ` Monotonicity & Negative-Bound Zero Clamp (`ℚ` & `[ArchimedeanField R]`):**
   For ANY nonnegative witness `u ≥ 0` and ANY pointwise upper enclosure `y_i - θ_i ≤ yh_hi_i`
   (holding for ALL signs of `yh_hi_i`: positive, zero, AND negative!),
   `⟨u, y - θ⟩ ≤ ⟨u, yh_hi⟩ ≤ uy_hi`.
   When the resulting coordinate upper bound `hi_n` is negative (`hi_n < 0`), nonnegativity
   `0 ≤ β_j` yields a contradiction, so clamping `hi_n' = max 0 hi_n` preserves BOTH `0 ≤ hi_n'`
   and `β_j ≤ hi_n'`.
2. **Signed-`ŷ` KKT Dual-Sphere `OBBT` (`l0_signed_kkt_dual_sphere_obbt` & `_R`):**
   Holds for ANY finite nonnegative vector `u ≥ 0` — including unrounded floating-point witnesses
   `u_i = max(0, x_j[i] - τ * yh_hi[i])` without any rounding assumptions on `x_j[i] - τ * yh_hi[i]`
   — lifted to `UnifiedProb` over `ℚ` and EVERY `[ArchimedeanField R]`.
3. **Single-Column Tightening & Invariant Preservation:**
   Updates a single coordinate `j` (`hiOptUpdate hi j (some hi_n')` on `UnifiedProb` and
   `setCoord P.hi j hi_n'` on `L0BwenProb`), preserving box/side feasibility (`L0C1Feas`-ready),
   `BoxFeasR`, `L0TopMPoolInv`, and `L0TopMMinEffectPoolInv` inductively across the
   `k < n_kkt` loop.
4. **Outward-Rounded IEEE-754 `f64` Step Bridge (`kkt_obbt_f64_step_sound` & `_R`):**
   Connects the exact `iv64` postconditions (`f64_sub_hi`, `iv_dot_f64`, `iv_norm2_sq_f64`,
   `f64_sqrt_hi`, `f64_mul_hi`, `f64_add_hi`, `f64_div_hi`, zero-clamp) directly to
   `0 ≤ clamped_hi_n` and `β_j ≤ clamped_hi_n` for all feasible `β` with `obj β ≤ pRef`.
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Spec

open LeanQbe.T
open ArchimedeanField
open scoped ArchimedeanGrind

/-! ## 0. Private Helpers -/

private theorem rat_max_ge_left_kkt (a b : Rat) : a ≤ max a b := by
  change a ≤ if a ≤ b then b else a; split <;> grind

private theorem rat_max_ge_right_kkt (a b : Rat) : b ≤ max a b := by
  change b ≤ if a ≤ b then b else a; split <;> grind

private theorem ofRat_two_half_kkt {R : Type u} [ArchimedeanField R] :
    ofRat (R := R) 2 * ofRat (1 / 2) = ofRat 1 := by
  rw [← ofRat_mul]; exact congrArg ofRat (by grind)

private theorem ofRat_dot_kkt {R : Type u} [ArchimedeanField R] {m : Nat} (u v : RVec m) :
    ofRat (R := R) (dot u v) = dotR (fun i => ofRat (u i)) (fun i => ofRat (v i)) := by
  unfold dot dotR; rw [ofRat_finSum]
  exact finSumR_congr fun i => ofRat_mul (u i) (v i)

private theorem f64IsFinite_zero_kkt : f64IsFinite 0#64 = true := by decide

private theorem f64ValRat_zero_kkt : f64ValRat 0#64 = 0 := by
  have hS : f64Sign 0#64 = false := by decide
  have hE : f64Exp 0#64 = 0 := by decide
  have hM : f64Mant 0#64 = 0 := by decide
  unfold f64ValRat f64MagRat; rw [hS, hE, hM]; simp

private theorem optBoundLe_of_loSat_hiSat_kkt {lo hi : Option Rat} {z : Rat}
    (hlo : loSat lo z) (hhi : hiSat hi z) : optBoundLe lo hi = true := by
  cases lo <;> cases hi <;> simp only [optBoundLe, decide_eq_true_eq, loSat, hiSat] at hlo hhi ⊢
  exact Rat.le_trans hlo hhi

private theorem setCoord_le_self_kkt {p : Nat} {v : RVec p} (j : Fin p) {val : Rat}
    (hle : val ≤ v j) (k : Fin p) :
    setCoord v j val k ≤ v k := by
  unfold setCoord
  by_cases hkj : k = j
  · subst hkj; simp [hle]
  · simp [hkj]

/-! ## 1. Signed-`ŷ` KKT Witness, Dot Monotonicity, & Zero Clamp (`ℚ` & `[ArchimedeanField R]`) -/

/-- Signed-`ŷ` KKT witness `u_i(τ) = max(0, x_j[i] - τ * yh_hi[i])` over `ℚ` (retaining full sign
of `yh_hi[i]`). -/
@[expose] public def signedKktWitness {m : Nat} (xj yhHi : RVec m) (τ : Rat) : RVec m :=
  fun i => max 0 (xj i - τ * yhHi i)

/-- Signed-`ŷ` KKT witness `u_i(τ) = max(0, x_j[i] - τ * yh_hi[i])` over `[ArchimedeanField R]`. -/
@[expose] public noncomputable def signedKktWitnessR {R : Type u} [ArchimedeanField R] {m : Nat}
    (xj yhHi : Fin m → R) (τ : R) : Fin m → R :=
  fun i => maxR 0 (xj i - τ * yhHi i)

/-- Nonnegativity of all box lower bounds on `UnifiedProb` (`P.lo k = some l` with `0 ≤ l`). -/
@[expose] public def UnifiedLoNonneg (P : UnifiedProb) : Prop :=
  ∀ k : Fin P.p, ∃ l : Rat, P.lo k = some l ∧ 0 ≤ l

/-- Upper-bound order `a ≤ b` where `none` denotes `+∞` (defeq to `L0CardChecker.Specs.hiOptLe`).
-/
@[expose] public def hiOptLeSpec (a b : Option Rat) : Prop :=
  match a, b with
  | _, none => True
  | none, some _ => False
  | some x, some y => x ≤ y

/-- Single-column update of an extended upper-bound vector `hi : Fin p → Option Rat`. -/
@[expose] public def hiOptUpdate {p : Nat} (hi : Fin p → Option Rat) (j : Fin p) (v : Option Rat) :
    Fin p → Option Rat :=
  fun k => if k = j then v else hi k

/-- Replace `P.hi` with tightened upper bounds `hi'` (defeq to `Specs.unifiedProbWithHi`). -/
@[expose] public def unifiedProbWithHiSpec (P : UnifiedProb) (hi' : Fin P.p → Option Rat)
    (hbox' : ∀ j, optBoundLe (P.lo j) (hi' j) = true) : UnifiedProb where
  n := P.n; p := P.p; ng := P.ng; hn := P.hn; hp := P.hp; hng := P.hng
  X := P.X; y := P.y; lamPos := P.lamPos; lamNeg := P.lamNeg; rho := P.rho
  lo := P.lo; hi := hi'; hlamPos := P.hlamPos; hlamNeg := P.hlamNeg; hrho := P.hrho
  hbox := hbox'; gPtr := P.gPtr; gKind := P.gKind; gWeight := P.gWeight
  hgPtr0 := P.hgPtr0; hgPtrLast := P.hgPtrLast; hgPtrMono := P.hgPtrMono; hgWeight := P.hgWeight

/-- Single-column OBBT-tightened `L0BwenProb` replacing `P.hi j` with `hiN'` (`0 ≤ hiN'`). -/
@[expose] public def obbtTightenColProb {m p : Nat} (P : L0BwenProb m p)
    (j : Fin p) (hiN' : Rat) (hhiNN : 0 ≤ hiN') : L0BwenProb m p :=
  obbtTightenProb P (setCoord P.hi j hiN') fun k => by
    unfold setCoord; split
    · exact hhiNN
    · exact (P.hzero k).2

/-- Exact `BitVec 64` negative-bound zero clamp matching `if (hi_n < 0.0) { hi_n = 0.0; }`. -/
@[expose] public def kktClampHiBit (hiNBit : BitVec 64) : BitVec 64 :=
  if f64ValRat hiNBit < 0 then 0#64 else hiNBit

public section

theorem signedKktWitness_nonneg {m : Nat} (xj yhHi : RVec m) (τ : Rat) (i : Fin m) :
    0 ≤ signedKktWitness xj yhHi τ i :=
  rat_max_ge_left_kkt 0 _

theorem signedKktWitnessR_nonneg {R : Type u} [ArchimedeanField R] {m : Nat}
    (xj yhHi : Fin m → R) (τ : R) (i : Fin m) :
    (0 : R) ≤ signedKktWitnessR xj yhHi τ i :=
  le_maxR_left 0 _

/-- **Nonnegative Inner-Product Monotonicity (`ℚ`, all signs of `a, b`, `<= std3`):**
If `u ≥ 0` and `a ≤ b` pointwise (regardless of the signs of `a i` and `b i`), then
`⟨u, a⟩ ≤ ⟨u, b⟩`. -/
theorem nonneg_dot_le_of_le {m : Nat} {u a b : RVec m}
    (hu : ∀ i, 0 ≤ u i) (hab : ∀ i, a i ≤ b i) :
    dot u a ≤ dot u b :=
  finSum_le fun i => Rat.mul_le_mul_of_nonneg_left (hab i) (hu i)

/-- **Signed-`ŷ` Upper-Enclosure Bridge (`ℚ`, `<= std3`):**
For any `u ≥ 0` and any upper enclosure `y_i - θ_i ≤ yh_hi_i` (holding for positive, zero, AND
negative `yh_hi_i`), `⟨u, yh_hi⟩ ≤ uy_hi` implies `⟨u, y - θ⟩ ≤ uy_hi`. -/
theorem signed_yhat_dot_le {m : Nat} {u y θ yhHi : RVec m} {uyHi : Rat}
    (hu : ∀ i, 0 ≤ u i) (hyh : ∀ i, y i - θ i ≤ yhHi i) (huy : dot u yhHi ≤ uyHi) :
    dot u (vecSub y θ) ≤ uyHi :=
  Rat.le_trans (nonneg_dot_le_of_le hu hyh) huy

/-- **Nonnegative Inner-Product Monotonicity (`[ArchimedeanField R]`, all signs, `<= std3`):** -/
theorem nonneg_dotR_le_of_le {R : Type u} [ArchimedeanField R] {m : Nat}
    {u a b : Fin m → R} (hu : ∀ i, (0 : R) ≤ u i) (hab : ∀ i, a i ≤ b i) :
    dotR u a ≤ dotR u b :=
  finSumR_le fun i => mul_le_mul_of_nonneg_left (hab i) (hu i)

/-- **Signed-`ŷ` Upper-Enclosure Bridge (`[ArchimedeanField R]`, `<= std3`):** -/
theorem signed_yhat_dotR_le {R : Type u} [ArchimedeanField R] {m : Nat}
    {u y θ yhHi : Fin m → R} {uyHi : R}
    (hu : ∀ i, (0 : R) ≤ u i) (hyh : ∀ i, y i - θ i ≤ yhHi i) (huy : dotR u yhHi ≤ uyHi) :
    dotR u (fun i => y i - θ i) ≤ uyHi :=
  le_trans (nonneg_dotR_le_of_le hu hyh) huy

/-- **Signed-`ŷ` Rational-to-`[ArchimedeanField R]` Upper-Enclosure Bridge (`<= std3`):** -/
theorem signed_yhat_dotR_ofRat_le {R : Type u} [ArchimedeanField R] {m : Nat}
    {u y θ yhHi : RVec m} {uyHi : Rat}
    (hu : ∀ i, 0 ≤ u i) (hyh : ∀ i, y i - θ i ≤ yhHi i) (huy : dot u yhHi ≤ uyHi) :
    dotR (fun i => ofRat (R := R) (u i)) (fun i => ofRat (y i - θ i)) ≤ ofRat uyHi := by
  rw [← ofRat_dot_kkt]
  exact ofRat_le (signed_yhat_dot_le hu hyh huy)

/-- **Negative-Bound Zero Clamp (`ℚ`, Case A & Case B, `<= std3`):**
For any `0 ≤ x ≤ hiN`, clamping `max 0 hiN` preserves BOTH `0 ≤ max 0 hiN` and `x ≤ max 0 hiN`;
moreover `hiN < 0` is impossible (so `x ≤ 0` holds vacuously in Case B). -/
theorem kkt_zero_clamp_sound {x hiN : Rat} (hx : 0 ≤ x) (hle : x ≤ hiN) :
    0 ≤ max 0 hiN ∧ x ≤ max 0 hiN ∧ (hiN < 0 → False) :=
  ⟨rat_max_ge_left_kkt 0 hiN, Rat.le_trans hle (rat_max_ge_right_kkt 0 hiN), fun hlt => by grind⟩

/-- **Negative-Bound Zero Clamp (`[ArchimedeanField R]`, Case A & Case B, `<= std3`):** -/
theorem kkt_zero_clamp_sound_R {R : Type u} [ArchimedeanField R] {x hiN : R}
    (hx : (0 : R) ≤ x) (hle : x ≤ hiN) :
    (0 : R) ≤ maxR 0 hiN ∧ x ≤ maxR 0 hiN ∧ (hiN < 0 → False) :=
  ⟨le_maxR_left 0 hiN, le_trans hle (le_maxR_right 0 hiN), fun hlt => by grind⟩

/-! ## 2. Signed-`ŷ` KKT Dual-Sphere `OBBT` (`UnifiedProb`, `ℚ` & `[ArchimedeanField R]`) -/

private theorem unified_boxFeas_nonneg_kkt {P : UnifiedProb} {β : RVec P.p}
    (hLo : UnifiedLoNonneg P) (hβ : P.BoxFeas β) (k : Fin P.p) : 0 ≤ β k := by
  obtain ⟨l, hlEq, hlNN⟩ := hLo k
  have hk := (hβ k).1
  unfold loSat at hk; rw [hlEq] at hk
  exact Rat.le_trans hlNN hk

private theorem unified_boxFeasR_nonneg_kkt {R : Type u} [ArchimedeanField R]
    {P : UnifiedProb} {β : Fin P.p → R}
    (hLo : UnifiedLoNonneg P) (hβ : P.BoxFeasR β) (k : Fin P.p) : (0 : R) ≤ β k := by
  obtain ⟨l, hlEq, hlNN⟩ := hLo k
  have hk := (hβ k).1
  unfold loSatR at hk; rw [hlEq] at hk
  exact le_trans (ofRat_nonneg hlNN) hk

/-- **Signed-`ŷ` KKT Dual-Sphere `OBBT` (`UnifiedProb`, `ℚ`, `<= std3`):**
For ANY nonnegative witness `u ≥ 0` (including unrounded floating-point `u_i = max(0, x_j[i] -
τ * yh_hi[i])` with zero rounding assumptions on the witness construction), `X ≥ 0`, `lo ≥ 0`,
dual sphere `‖X β - (y - θ)‖₂² ≤ r²`, `0 < ux_lo ≤ ⟨u, X_j⟩`, `‖u‖₂² ≤ u2_hi ≤ unorm_hi²`,
pointwise signed upper enclosure `y_i - θ_i ≤ yh_hi_i` (all signs!), `⟨u, yh_hi⟩ ≤ uy_hi`, and
`(uy_hi + unorm_hi * r) / ux_lo ≤ hi_n`:
- **Case A (`0 ≤ hi_n`):** `β_j ≤ hi_n`.
- **Case B (`hi_n < 0`):** contradicts `0 ≤ β_j`, so clamping `max 0 hi_n` preserves BOTH
  `0 ≤ max 0 hi_n` and `β_j ≤ max 0 hi_n`. -/
theorem l0_signed_kkt_dual_sphere_obbt (P : UnifiedProb) {β : RVec P.p}
    {θ u yhHi : RVec P.n} {r uxLo u2Hi unormHi uyHi hiN : Rat} (j : Fin P.p)
    (hX : ∀ i k, 0 ≤ P.X i k)
    (hLo : UnifiedLoNonneg P)
    (hβ : P.BoxFeas β)
    (hu : ∀ i, 0 ≤ u i)
    (hr : 0 ≤ r)
    (hsph : normSq (vecSub (P.matVec β) (vecSub P.y θ)) ≤ ratSq r)
    (huxPos : 0 < uxLo)
    (huxLo : uxLo ≤ dot u (P.col j))
    (hu2Hi : normSq u ≤ u2Hi)
    (hunormNN : 0 ≤ unormHi)
    (hunormSq : u2Hi ≤ ratSq unormHi)
    (hyh : ∀ i, P.y i - θ i ≤ yhHi i)
    (huyHi : dot u yhHi ≤ uyHi)
    (hhiN : (uyHi + unormHi * r) / uxLo ≤ hiN) :
    β j ≤ hiN ∧ 0 ≤ max 0 hiN ∧ β j ≤ max 0 hiN ∧ (hiN < 0 → False) := by
  have hβnn : ∀ k, 0 ≤ β k := unified_boxFeas_nonneg_kkt hLo hβ
  have hraw : β j ≤ hiN :=
    unified_l0_obbt_witness_bound P j hX hβnn hu hr hunormNN huxPos hsph
      (Rat.le_trans hu2Hi hunormSq) huxLo (signed_yhat_dot_le hu hyh huyHi) hhiN
  exact ⟨hraw, kkt_zero_clamp_sound (hβnn j) hraw⟩

/-- **Signed-`ŷ` KKT Dual-Sphere `OBBT` (`UnifiedProb`, EVERY `[ArchimedeanField R]`, `<= std3`):**
Universal lift of `l0_signed_kkt_dual_sphere_obbt` to every Archimedean ordered field `R` (`ℝ`,
`CReal`, or `ℚ`) using purely rational certificate witnesses `(θ, u, yhHi, r, uxLo, u2Hi, unormHi,
uyHi, hiN)`. -/
theorem l0_signed_kkt_dual_sphere_obbt_R {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) {β : Fin P.p → R}
    {θ u yhHi : RVec P.n} {r uxLo u2Hi unormHi uyHi hiN : Rat} (j : Fin P.p)
    (hX : ∀ i k, 0 ≤ P.X i k)
    (hLo : UnifiedLoNonneg P)
    (hβ : P.BoxFeasR β)
    (hu : ∀ i, 0 ≤ u i)
    (hr : 0 ≤ r)
    (hsph : normSqR (fun i => P.matVecR β i - ofRat (P.y i - θ i)) ≤ sqR (ofRat r))
    (huxPos : 0 < uxLo)
    (huxLo : uxLo ≤ dot u (P.col j))
    (hu2Hi : normSq u ≤ u2Hi)
    (hunormNN : 0 ≤ unormHi)
    (hunormSq : u2Hi ≤ ratSq unormHi)
    (hyh : ∀ i, P.y i - θ i ≤ yhHi i)
    (huyHi : dot u yhHi ≤ uyHi)
    (hhiN : (uyHi + unormHi * r) / uxLo ≤ hiN) :
    β j ≤ ofRat hiN ∧ 0 ≤ max 0 hiN ∧ β j ≤ ofRat (max 0 hiN) ∧ (hiN < 0 → False) := by
  have hX' : ∀ i k, (0 : R) ≤ ofRat (P.X i k) := fun i k => ofRat_nonneg (hX i k)
  have hβnn : ∀ k, (0 : R) ≤ β k := unified_boxFeasR_nonneg_kkt hLo hβ
  have huR : ∀ i, (0 : R) ≤ ofRat (u i) := fun i => ofRat_nonneg (hu i)
  have hnormU : normSqR (fun i => ofRat (R := R) (u i)) ≤ sqR (ofRat unormHi) := by
    rw [← ofRat_normSq, ← ofRat_sq]
    exact ofRat_le (Rat.le_trans hu2Hi hunormSq)
  have hdLo : ofRat (R := R) uxLo ≤ dotR (fun i => ofRat (u i)) (fun i => ofRat (P.X i j)) := by
    rw [← ofRat_dot_kkt]
    exact ofRat_le huxLo
  have hbHi := signed_yhat_dotR_ofRat_le (R := R) hu hyh huyHi
  have hbound := nonneg_sphere_witness_bound_R (fun i k => ofRat (P.X i k)) β
    (fun i => ofRat (u i)) (fun i => ofRat (P.y i - θ i)) j
    hX' hβnn huR (ofRat_nonneg hr) (ofRat_nonneg hunormNN) (ofRat_pos huxPos)
    hsph hnormU hdLo hbHi
  have hrhs : (ofRat (R := R) uyHi + ofRat unormHi * ofRat r) / ofRat uxLo =
      ofRat ((uyHi + unormHi * r) / uxLo) := by
    rw [← ofRat_mul, ← ofRat_add, ← ofRat_div _ _ (by grind)]
  rw [hrhs] at hbound
  have hraw : β j ≤ ofRat hiN := le_trans hbound (ofRat_le hhiN)
  refine ⟨hraw, rat_max_ge_left_kkt 0 hiN,
    le_trans hraw (ofRat_le (rat_max_ge_right_kkt 0 hiN)), fun hlt => ?_⟩
  have hltR : ofRat (R := R) hiN < 0 := by rw [← ofRat_zero (R := R)]; exact ofRat_lt hlt
  have := hβnn j; grind

/-- **Signed-`ŷ` KKT Dual-Gap-Sphere `OBBT` (`UnifiedProb`, `[ArchimedeanField R]`, `<= std3`):**
Direct `l0_nonneg_dual_sphere_obbt_R`-style corollary deriving the sphere radius from a dual-gap
inequality `D_lo + ½‖P.resR β - θ‖₂² ≤ unifiedL0ObjR P lam0 β ≤ P_cut`. -/
theorem l0_signed_kkt_dual_gap_obbt_R {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (lam0 : RVec P.p) {β : Fin P.p → R}
    {θ u yhHi : RVec P.n} {P_cut D_lo Δ r uxLo u2Hi unormHi uyHi hiN : Rat} (j : Fin P.p)
    (hX : ∀ i k, 0 ≤ P.X i k)
    (hLo : UnifiedLoNonneg P)
    (hβ : P.BoxFeasR β)
    (hObj : unifiedL0ObjR P lam0 β ≤ ofRat P_cut)
    (hSphere : ofRat D_lo + ofRat (1 / 2) * normSqR (fun i => P.resR β i - ofRat (θ i)) ≤
      unifiedL0ObjR P lam0 β)
    (hΔ : P_cut - D_lo ≤ Δ) (hr : 0 ≤ r) (hrSq : 2 * Δ ≤ ratSq r)
    (hu : ∀ i, 0 ≤ u i)
    (huxPos : 0 < uxLo) (huxLo : uxLo ≤ dot u (P.col j))
    (hu2Hi : normSq u ≤ u2Hi) (hunormNN : 0 ≤ unormHi) (hunormSq : u2Hi ≤ ratSq unormHi)
    (hyh : ∀ i, P.y i - θ i ≤ yhHi i) (huyHi : dot u yhHi ≤ uyHi)
    (hhiN : (uyHi + unormHi * r) / uxLo ≤ hiN) :
    β j ≤ ofRat hiN ∧ 0 ≤ max 0 hiN ∧ β j ≤ ofRat (max 0 hiN) ∧ (hiN < 0 → False) := by
  have hhalf : ofRat (1 / 2) * normSqR (fun i => P.resR β i - ofRat (θ i)) ≤ ofRat Δ := by
    have h1 : ofRat (1 / 2) * normSqR (fun i => P.resR β i - ofRat (θ i)) ≤
        ofRat P_cut - ofRat D_lo := by grind
    rw [← ofRat_sub] at h1
    exact le_trans h1 (ofRat_le hΔ)
  have hsphRes : normSqR (fun i => P.resR β i - ofRat (θ i)) ≤ sqR (ofRat r) := by
    have hm := mul_le_mul_of_nonneg_left hhalf (le_of_lt (ofRat_two_pos (R := R)))
    rw [← mul_assoc, ofRat_two_half_kkt, one_mul, ← ofRat_mul] at hm
    exact le_trans hm (by rw [← ofRat_sq]; exact ofRat_le hrSq)
  have hsym : normSqR (fun i => P.matVecR β i - ofRat (P.y i - θ i)) =
      normSqR (fun i => P.resR β i - ofRat (θ i)) := by
    unfold normSqR UnifiedProb.resR sqR
    exact finSumR_congr fun i => by dsimp only; rw [ofRat_sub]; grind
  exact l0_signed_kkt_dual_sphere_obbt_R P j hX hLo hβ hu hr (hsym ▸ hsphRes)
    huxPos huxLo hu2Hi hunormNN hunormSq hyh huyHi hhiN

/-! ## 3. Single-Column Update & Invariant Preservation (`UnifiedProb`, `L0TopMPoolInv`) -/

private theorem hiOptLeSpec_trans {a b c : Option Rat}
    (h1 : hiOptLeSpec a b) (h2 : hiOptLeSpec b c) : hiOptLeSpec a c := by
  cases a <;> cases b <;> cases c <;> simp only [hiOptLeSpec] at h1 h2 ⊢ <;>
    first | trivial | exact False.elim h1 | exact False.elim h2 | exact Rat.le_trans h1 h2

private theorem hiSat_of_hiOptLeSpec {a b : Option Rat} {z : Rat}
    (hle : hiOptLeSpec a b) (ha : hiSat a z) : hiSat b z := by
  cases a <;> cases b <;> simp only [hiOptLeSpec, hiSat] at hle ha ⊢ <;>
    first | trivial | exact False.elim hle | exact Rat.le_trans ha hle

private theorem hiSatR_of_hiOptLeSpec {R : Type u} [ArchimedeanField R]
    {a b : Option Rat} {z : R} (hle : hiOptLeSpec a b) (ha : hiSatR a z) : hiSatR b z := by
  cases a <;> cases b <;> simp only [hiOptLeSpec, hiSatR] at hle ha ⊢ <;>
    first | trivial | exact False.elim hle | exact le_trans ha (ofRat_le hle)

/-- Box feasibility on a tightened `UnifiedProb` implies box feasibility on original `P` (`ℚ`). -/
theorem unifiedProbWithHiSpec_boxFeas_imp {P : UnifiedProb} {hi' : Fin P.p → Option Rat}
    {hbox' : ∀ c, optBoundLe (P.lo c) (hi' c) = true}
    (hle : ∀ c, hiOptLeSpec (hi' c) (P.hi c)) {β : RVec P.p}
    (hβ : (unifiedProbWithHiSpec P hi' hbox').BoxFeas β) : P.BoxFeas β :=
  fun c => ⟨(hβ c).1, hiSat_of_hiOptLeSpec (hle c) (hβ c).2⟩

/-- Box feasibility on a tightened `UnifiedProb` implies box feasibility on original `P` (`R`). -/
theorem unifiedProbWithHiSpec_boxFeasR_imp {R : Type u} [ArchimedeanField R]
    {P : UnifiedProb} {hi' : Fin P.p → Option Rat}
    {hbox' : ∀ c, optBoundLe (P.lo c) (hi' c) = true}
    (hle : ∀ c, hiOptLeSpec (hi' c) (P.hi c)) {β : Fin P.p → R}
    (hβ : (unifiedProbWithHiSpec P hi' hbox').BoxFeasR β) : P.BoxFeasR β :=
  fun c => ⟨(hβ c).1, hiSatR_of_hiOptLeSpec (hle c) (hβ c).2⟩

/-- **Single-Column Inductive KKT Update (`UnifiedProb`, `ℚ`, `L0C1Feas`-ready, `<= std3`):**
Updating a single column `j` of `hi` to `some hiN'` (when `0 ≤ hiN'` and `hiOptLeSpec (some hiN')
(hi j)`) preserves monotonicity against `hi` and `P.hi`, `0`-feasibility, `optBoundLe`, and
sublevel upper-bound soundness for ANY feasibility predicate `Feas` (e.g. `L0C1Feas`) and ANY
objective `obj` (e.g. `unifiedL0Obj P lam0`). -/
theorem unified_kkt_obbt_update_col (P : UnifiedProb) (hi : Fin P.p → Option Rat)
    {Feas : RVec P.p → Prop} {obj : RVec P.p → Rat} {pRef hiN' : Rat} (j : Fin P.p)
    (hLo0 : ∀ c : Fin P.p, loSat (P.lo c) 0)
    (hMono : ∀ c : Fin P.p, hiOptLeSpec (hi c) (P.hi c))
    (hZero : ∀ c : Fin P.p, hiSat (hi c) 0)
    (hPrev : ∀ β : RVec P.p, Feas β → obj β ≤ pRef → ∀ c : Fin P.p, hiSat (hi c) (β c))
    (hTight : hiOptLeSpec (some hiN') (hi j))
    (hNN : 0 ≤ hiN')
    (hCol : ∀ β : RVec P.p, Feas β → obj β ≤ pRef → β j ≤ hiN') :
    let hi' := hiOptUpdate hi j (some hiN')
    (∀ c : Fin P.p, hiOptLeSpec (hi' c) (hi c)) ∧
    (∀ c : Fin P.p, hiOptLeSpec (hi' c) (P.hi c)) ∧
    (∀ c : Fin P.p, hiSat (hi' c) 0) ∧
    (∀ c : Fin P.p, optBoundLe (P.lo c) (hi' c) = true) ∧
    (∀ β : RVec P.p, Feas β → obj β ≤ pRef → ∀ c : Fin P.p, hiSat (hi' c) (β c)) := by
  intro hi'
  have hLeHi : ∀ c : Fin P.p, hiOptLeSpec (hi' c) (hi c) := fun c => by
    dsimp only [hi', hiOptUpdate]
    by_cases hcj : c = j
    · subst hcj; simp [hTight]
    · simp only [hcj, ↓reduceIte]
      cases hi c with
      | none => trivial
      | some _ => exact Rat.le_refl
  have hZero' : ∀ c : Fin P.p, hiSat (hi' c) 0 := fun c => by
    dsimp only [hi', hiOptUpdate]
    by_cases hcj : c = j
    · subst hcj; simp [hiSat, hNN]
    · simp only [hcj, ↓reduceIte]; exact hZero c
  refine ⟨hLeHi, fun c => hiOptLeSpec_trans (hLeHi c) (hMono c), hZero',
    fun c => optBoundLe_of_loSat_hiSat_kkt (hLo0 c) (hZero' c), fun β hF hO c => ?_⟩
  dsimp only [hi', hiOptUpdate]
  by_cases hcj : c = j
  · subst hcj; simp only [↓reduceIte, hiSat]; exact hCol β hF hO
  · simp only [hcj, ↓reduceIte]; exact hPrev β hF hO c

/-- **Single-Column Inductive KKT Update (`UnifiedProb`, `[ArchimedeanField R]`, `<= std3`):** -/
theorem unified_kkt_obbt_update_col_R {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (hi : Fin P.p → Option Rat)
    {FeasR : (Fin P.p → R) → Prop} {objR : (Fin P.p → R) → R} {pRef hiN' : Rat} (j : Fin P.p)
    (hLo0 : ∀ c : Fin P.p, loSat (P.lo c) 0)
    (hMono : ∀ c : Fin P.p, hiOptLeSpec (hi c) (P.hi c))
    (hZero : ∀ c : Fin P.p, hiSat (hi c) 0)
    (hPrev : ∀ β : Fin P.p → R, FeasR β → objR β ≤ ofRat pRef →
      ∀ c : Fin P.p, hiSatR (hi c) (β c))
    (hTight : hiOptLeSpec (some hiN') (hi j))
    (hNN : 0 ≤ hiN')
    (hCol : ∀ β : Fin P.p → R, FeasR β → objR β ≤ ofRat pRef → β j ≤ ofRat hiN') :
    let hi' := hiOptUpdate hi j (some hiN')
    (∀ c : Fin P.p, hiOptLeSpec (hi' c) (hi c)) ∧
    (∀ c : Fin P.p, hiOptLeSpec (hi' c) (P.hi c)) ∧
    (∀ c : Fin P.p, hiSat (hi' c) 0) ∧
    (∀ c : Fin P.p, optBoundLe (P.lo c) (hi' c) = true) ∧
    (∀ β : Fin P.p → R, FeasR β → objR β ≤ ofRat pRef → ∀ c : Fin P.p, hiSatR (hi' c) (β c)) := by
  intro hi'
  have hLeHi : ∀ c : Fin P.p, hiOptLeSpec (hi' c) (hi c) := fun c => by
    dsimp only [hi', hiOptUpdate]
    by_cases hcj : c = j
    · subst hcj; simp [hTight]
    · simp only [hcj, ↓reduceIte]
      cases hi c with
      | none => trivial
      | some _ => exact Rat.le_refl
  have hZero' : ∀ c : Fin P.p, hiSat (hi' c) 0 := fun c => by
    dsimp only [hi', hiOptUpdate]
    by_cases hcj : c = j
    · subst hcj; simp [hiSat, hNN]
    · simp only [hcj, ↓reduceIte]; exact hZero c
  refine ⟨hLeHi, fun c => hiOptLeSpec_trans (hLeHi c) (hMono c), hZero',
    fun c => optBoundLe_of_loSat_hiSat_kkt (hLo0 c) (hZero' c), fun β hF hO c => ?_⟩
  dsimp only [hi', hiOptUpdate]
  by_cases hcj : c = j
  · subst hcj; simp only [↓reduceIte, hiSatR]; exact hCol β hF hO
  · simp only [hcj, ↓reduceIte]; exact hPrev β hF hO c

/-- **`L0TopMPoolInv` Preservation Under Single-Column KKT `OBBT` Update (`<= std3`):** -/
theorem l0_topm_kkt_obbt_update_col_sound {m p : Nat} {P : L0BwenProb m p} {mode : CardMode}
    {M : Nat} {pool : TopMPool p} {tol pRef hiN' : Rat} (j : Fin p)
    (hhiNN : 0 ≤ hiN')
    (hinv : L0TopMPoolInv P mode M pool tol [fun _ => .undec])
    (hfull : pool.len = M) (hMpos : 0 < M) (hRef : pool.pHi (M - 1) ≤ pRef)
    (hcol : ∀ β : RVec p, P.BoxFeas β → CardFeas mode β → P.primalL0Obj β ≤ pRef → β j ≤ hiN') :
    L0TopMPoolInv (obbtTightenColProb P j hiN' hhiNN) mode M pool tol [fun _ => .undec] :=
  l0_topm_obbt_tighten_sound (setCoord P.hi j hiN') _ hinv hfull hMpos hRef
    fun β hBox hCard hObj k => by
      unfold setCoord
      by_cases hkj : k = j
      · subst hkj; simp only [↓reduceIte]; exact hcol β hBox hCard hObj
      · simp only [hkj, ↓reduceIte]; exact (hBox k).2

/-- **`L0TopMPoolInv` Transfer-Back From Single-Column KKT-Tightened `P'` to `P` (`<= std3`):** -/
theorem l0_topm_kkt_obbt_update_col_transfer_back {m p : Nat} {P : L0BwenProb m p} {mode : CardMode}
    {M : Nat} {pool' : TopMPool p} {tol pRef hiN' : Rat} {stack' : List (Fin p → NodeState)}
    (j : Fin p) (hhiNN : 0 ≤ hiN') (hhiLe : hiN' ≤ P.hi j)
    (htol : 0 ≤ tol) (hfull' : pool'.len = M) (hMpos : 0 < M) (hRef' : pool'.pHi (M - 1) ≤ pRef)
    (hcol : ∀ β : RVec p, P.BoxFeas β → CardFeas mode β → P.primalL0Obj β ≤ pRef → β j ≤ hiN')
    (hinv' : L0TopMPoolInv (obbtTightenColProb P j hiN' hhiNN) mode M pool' tol stack') :
    L0TopMPoolInv P mode M pool' tol stack' :=
  l0_topm_obbt_transfer_back (setCoord P.hi j hiN') _
    (setCoord_le_self_kkt j hhiLe) htol hfull' hMpos hRef'
    (fun β hBox hCard hObj k => by
      unfold setCoord
      by_cases hkj : k = j
      · subst hkj; simp only [↓reduceIte]; exact hcol β hBox hCard hObj
      · simp only [hkj, ↓reduceIte]; exact (hBox k).2)
    hinv'

/-- **`L0TopMMinEffectPoolInv` Preservation Under Single-Column KKT `OBBT` Update (`<= std3`):** -/
theorem l0_topm_min_effect_kkt_obbt_update_col_sound {m p : Nat} {P : L0BwenProb m p}
    {mode : CardMode} {δ_min : Rat} {M : Nat} {pool : TopMPool p} {tol pRef hiN' : Rat} (j : Fin p)
    (hhiNN : 0 ≤ hiN')
    (hinv : L0TopMMinEffectPoolInv P mode δ_min M pool tol [fun _ => .undec])
    (hfull : pool.len = M) (hMpos : 0 < M) (hRef : pool.pHi (M - 1) ≤ pRef)
    (hcol : ∀ β : RVec p, P.BoxFeas β → CardFeas mode β → P.primalL0Obj β ≤ pRef → β j ≤ hiN') :
    L0TopMMinEffectPoolInv (obbtTightenColProb P j hiN' hhiNN)
      mode δ_min M pool tol [fun _ => .undec] :=
  l0_topm_min_effect_obbt_tighten_sound (setCoord P.hi j hiN') _ hinv hfull hMpos hRef
    fun β hBox hCard hObj k => by
      unfold setCoord
      by_cases hkj : k = j
      · subst hkj; simp only [↓reduceIte]; exact hcol β hBox hCard hObj
      · simp only [hkj, ↓reduceIte]; exact (hBox k).2

/-- **`L0TopMMinEffectPoolInv` Transfer-Back From Single-Column KKT-Tightened `P'` (`<= std3`):**
-/
theorem l0_topm_min_effect_kkt_obbt_update_col_transfer_back {m p : Nat} {P : L0BwenProb m p}
    {mode : CardMode} {δ_min : Rat} {M : Nat} {pool' : TopMPool p} {tol pRef hiN' : Rat}
    {stack' : List (Fin p → NodeState)} (j : Fin p) (hhiNN : 0 ≤ hiN') (hhiLe : hiN' ≤ P.hi j)
    (htol : 0 ≤ tol) (hfull' : pool'.len = M) (hMpos : 0 < M) (hRef' : pool'.pHi (M - 1) ≤ pRef)
    (hcol : ∀ β : RVec p, P.BoxFeas β → CardFeas mode β → P.primalL0Obj β ≤ pRef → β j ≤ hiN')
    (hinv' : L0TopMMinEffectPoolInv (obbtTightenColProb P j hiN' hhiNN)
      mode δ_min M pool' tol stack') :
    L0TopMMinEffectPoolInv P mode δ_min M pool' tol stack' :=
  l0_topm_min_effect_obbt_transfer_back (setCoord P.hi j hiN') _
    (setCoord_le_self_kkt j hhiLe) htol hfull' hMpos hRef'
    (fun β hBox hCard hObj k => by
      unfold setCoord
      by_cases hkj : k = j
      · subst hkj; simp only [↓reduceIte]; exact hcol β hBox hCard hObj
      · simp only [hkj, ↓reduceIte]; exact (hBox k).2)
    hinv'

/-! ## 4. Outward-Rounded IEEE-754 `f64` Step Bridge (`kkt_obbt_f64_step_sound`) -/

/-- Exact finiteness, rational value, and nonnegativity of `kktClampHiBit hiNBit` (`<= std3`). -/
theorem kktClampHiBit_sound {hiNBit : BitVec 64} (hhiFin : f64IsFinite hiNBit = true) :
    f64IsFinite (kktClampHiBit hiNBit) = true ∧
    f64ValRat (kktClampHiBit hiNBit) = max 0 (f64ValRat hiNBit) ∧
    0 ≤ f64ValRat (kktClampHiBit hiNBit) := by
  unfold kktClampHiBit
  by_cases hlt : f64ValRat hiNBit < 0
  · simp only [hlt, ↓reduceIte, f64IsFinite_zero_kkt, f64ValRat_zero_kkt]
    have hmax : max (0 : Rat) (f64ValRat hiNBit) = 0 := by
      change (if (0 : Rat) ≤ f64ValRat hiNBit then f64ValRat hiNBit else 0) = 0
      split <;> grind
    exact ⟨trivial, hmax.symm, Rat.le_refl⟩
  · simp only [hlt, ↓reduceIte, hhiFin]
    have hnn : 0 ≤ f64ValRat hiNBit := by grind
    have hmax : max (0 : Rat) (f64ValRat hiNBit) = f64ValRat hiNBit := by
      change (if (0 : Rat) ≤ f64ValRat hiNBit then f64ValRat hiNBit else 0) = f64ValRat hiNBit
      simp [hnn]
    exact ⟨trivial, hmax.symm, hnn⟩

/-- Soundness of any `BitVec 64` implementing `if (hi_n < 0.0) { hi_n = 0.0; }` (including `-0.0`
preservation since `f64ValRat (-0.0) = 0`, `<= std3`). -/
theorem kkt_clamp_f64_bit_sound {hiNBit clampedBit : BitVec 64}
    (hhiFin : f64IsFinite hiNBit = true)
    (hNeg : f64ValRat hiNBit < 0 → clampedBit = 0#64)
    (hNonneg : 0 ≤ f64ValRat hiNBit → clampedBit = hiNBit) :
    f64IsFinite clampedBit = true ∧
    f64ValRat clampedBit = max 0 (f64ValRat hiNBit) ∧
    0 ≤ f64ValRat clampedBit := by
  have heq : clampedBit = kktClampHiBit hiNBit := by
    unfold kktClampHiBit
    by_cases hlt : f64ValRat hiNBit < 0
    · simp only [hlt, ↓reduceIte]; exact hNeg hlt
    · simp only [hlt, ↓reduceIte]; exact hNonneg (by grind)
  rw [heq]; exact kktClampHiBit_sound hhiFin

private theorem kkt_f64_ops_hiN_le
    {rHiBit uxLoBit u2HiBit uyHiBit unormHiBit prodHiBit numHiBit hiNBit : BitVec 64}
    (huxPos : 0 < f64ValRat uxLoBit)
    (hSqrt : f64IsFinite unormHiBit = true →
      f64IsFinite u2HiBit = true ∧ 0 ≤ f64ValRat u2HiBit ∧ 0 ≤ f64ValRat unormHiBit ∧
      f64ValRat u2HiBit ≤ ratSq (f64ValRat unormHiBit))
    (hMul : f64IsFinite prodHiBit = true →
      f64IsFinite unormHiBit = true ∧ f64IsFinite rHiBit = true ∧
      f64ValRat unormHiBit * f64ValRat rHiBit ≤ f64ValRat prodHiBit)
    (hAdd : f64IsFinite numHiBit = true →
      f64IsFinite uyHiBit = true ∧ f64IsFinite prodHiBit = true ∧
      f64ValRat uyHiBit + f64ValRat prodHiBit ≤ f64ValRat numHiBit)
    (hDiv : f64IsFinite hiNBit = true →
      f64IsFinite numHiBit = true ∧ f64IsFinite uxLoBit = true ∧ f64ValRat uxLoBit ≠ 0 ∧
      f64ValRat numHiBit / f64ValRat uxLoBit ≤ f64ValRat hiNBit)
    (hhiFin : f64IsFinite hiNBit = true) :
    0 ≤ f64ValRat unormHiBit ∧ f64ValRat u2HiBit ≤ ratSq (f64ValRat unormHiBit) ∧
    (f64ValRat uyHiBit + f64ValRat unormHiBit * f64ValRat rHiBit) / f64ValRat uxLoBit ≤
      f64ValRat hiNBit := by
  obtain ⟨hnumFin, _, _, hdivLe⟩ := hDiv hhiFin
  obtain ⟨_, hprodFin, haddLe⟩ := hAdd hnumFin
  obtain ⟨hunormFin, _, hmulLe⟩ := hMul hprodFin
  obtain ⟨_, _, hunormNN, hunormSq⟩ := hSqrt hunormFin
  have hnumLe : f64ValRat uyHiBit + f64ValRat unormHiBit * f64ValRat rHiBit ≤ f64ValRat numHiBit :=
    by grind
  exact ⟨hunormNN, hunormSq, Rat.le_trans (rat_div_le_div_of_nonneg_right hnumLe huxPos) hdivLe⟩

/-- **Outward-Rounded IEEE-754 `f64` KKT `OBBT` Step Bridge (`ℚ`, `<= std3`):**
Directly consumes the exact `iv64` postconditions produced by `l0c1_obbt_apply_kkt`
(`f64_sub_hi`, `iv_dot_f64`, `iv_norm2_sq_f64`, `f64_sqrt_hi`, `f64_mul_hi`, `f64_add_hi`,
`f64_div_hi`, and negative-bound zero clamp `max 0 hi_n`) and proves BOTH `0 ≤ max 0 (f64ValRat
hiNBit)` AND `β j ≤ max 0 (f64ValRat hiNBit)` for every feasible `β` with `obj β ≤ pRef`. -/
theorem kkt_obbt_f64_step_sound (P : UnifiedProb)
    {Feas : RVec P.p → Prop} {obj : RVec P.p → Rat}
    {θ : RVec P.n} {yhHi u : Fin P.n → BitVec 64}
    {pRef rSq : Rat}
    {rHiBit uxLoBit u2HiBit uyHiBit unormHiBit prodHiBit numHiBit hiNBit : BitVec 64}
    (j : Fin P.p)
    (hX : ∀ i k, 0 ≤ P.X i k)
    (hLo : UnifiedLoNonneg P)
    (hFeasBox : ∀ β : RVec P.p, Feas β → P.BoxFeas β)
    (_hrFin : f64IsFinite rHiBit = true)
    (hrNN : 0 ≤ f64ValRat rHiBit)
    (hrSq : rSq ≤ ratSq (f64ValRat rHiBit))
    (hSph : ∀ β : RVec P.p, Feas β → obj β ≤ pRef →
      normSq (vecSub (P.matVec β) (vecSub P.y θ)) ≤ rSq)
    (hyh : ∀ i : Fin P.n, f64IsFinite (yhHi i) = true ∧ P.y i - θ i ≤ f64ValRat (yhHi i))
    (hu : ∀ i : Fin P.n, f64IsFinite (u i) = true ∧ 0 ≤ f64ValRat (u i))
    (huxPos : 0 < f64ValRat uxLoBit)
    (huxLo : f64ValRat uxLoBit ≤ dot (fun i => f64ValRat (u i)) (P.col j))
    (hu2Hi : normSq (fun i => f64ValRat (u i)) ≤ f64ValRat u2HiBit)
    (huyHi : dot (fun i => f64ValRat (u i)) (fun i => f64ValRat (yhHi i)) ≤ f64ValRat uyHiBit)
    (hSqrt : f64IsFinite unormHiBit = true →
      f64IsFinite u2HiBit = true ∧ 0 ≤ f64ValRat u2HiBit ∧ 0 ≤ f64ValRat unormHiBit ∧
      f64ValRat u2HiBit ≤ ratSq (f64ValRat unormHiBit))
    (hMul : f64IsFinite prodHiBit = true →
      f64IsFinite unormHiBit = true ∧ f64IsFinite rHiBit = true ∧
      f64ValRat unormHiBit * f64ValRat rHiBit ≤ f64ValRat prodHiBit)
    (hAdd : f64IsFinite numHiBit = true →
      f64IsFinite uyHiBit = true ∧ f64IsFinite prodHiBit = true ∧
      f64ValRat uyHiBit + f64ValRat prodHiBit ≤ f64ValRat numHiBit)
    (hDiv : f64IsFinite hiNBit = true →
      f64IsFinite numHiBit = true ∧ f64IsFinite uxLoBit = true ∧ f64ValRat uxLoBit ≠ 0 ∧
      f64ValRat numHiBit / f64ValRat uxLoBit ≤ f64ValRat hiNBit)
    (hhiFin : f64IsFinite hiNBit = true) :
    0 ≤ max 0 (f64ValRat hiNBit) ∧
    ∀ β : RVec P.p, Feas β → obj β ≤ pRef → β j ≤ max 0 (f64ValRat hiNBit) := by
  obtain ⟨hunormNN, hunormSq, hhiNLe⟩ := kkt_f64_ops_hiN_le huxPos hSqrt hMul hAdd hDiv hhiFin
  refine ⟨rat_max_ge_left_kkt 0 (f64ValRat hiNBit), fun β hF hO => ?_⟩
  exact (l0_signed_kkt_dual_sphere_obbt P j hX hLo (hFeasBox β hF)
    (fun i => (hu i).2) hrNN (Rat.le_trans (hSph β hF hO) hrSq)
    huxPos huxLo hu2Hi hunormNN hunormSq (fun i => (hyh i).2) huyHi hhiNLe).2.2.1

/-- **Outward-Rounded IEEE-754 `f64` KKT `OBBT` Step Bridge (`[ArchimedeanField R]`, `<= std3`):**
Lifts `kkt_obbt_f64_step_sound` to every Archimedean ordered field `R` (`ℝ`, `CReal`, or `ℚ`). -/
theorem kkt_obbt_f64_step_sound_R {R : Type u} [ArchimedeanField R] (P : UnifiedProb)
    {FeasR : (Fin P.p → R) → Prop} {objR : (Fin P.p → R) → R}
    {θ : RVec P.n} {yhHi u : Fin P.n → BitVec 64}
    {pRef rSq : Rat}
    {rHiBit uxLoBit u2HiBit uyHiBit unormHiBit prodHiBit numHiBit hiNBit : BitVec 64}
    (j : Fin P.p)
    (hX : ∀ i k, 0 ≤ P.X i k)
    (hLo : UnifiedLoNonneg P)
    (hFeasBoxR : ∀ β : Fin P.p → R, FeasR β → P.BoxFeasR β)
    (_hrFin : f64IsFinite rHiBit = true)
    (hrNN : 0 ≤ f64ValRat rHiBit)
    (hrSq : rSq ≤ ratSq (f64ValRat rHiBit))
    (hSphR : ∀ β : Fin P.p → R, FeasR β → objR β ≤ ofRat pRef →
      normSqR (fun i => P.matVecR β i - ofRat (P.y i - θ i)) ≤ ofRat rSq)
    (hyh : ∀ i : Fin P.n, f64IsFinite (yhHi i) = true ∧ P.y i - θ i ≤ f64ValRat (yhHi i))
    (hu : ∀ i : Fin P.n, f64IsFinite (u i) = true ∧ 0 ≤ f64ValRat (u i))
    (huxPos : 0 < f64ValRat uxLoBit)
    (huxLo : f64ValRat uxLoBit ≤ dot (fun i => f64ValRat (u i)) (P.col j))
    (hu2Hi : normSq (fun i => f64ValRat (u i)) ≤ f64ValRat u2HiBit)
    (huyHi : dot (fun i => f64ValRat (u i)) (fun i => f64ValRat (yhHi i)) ≤ f64ValRat uyHiBit)
    (hSqrt : f64IsFinite unormHiBit = true →
      f64IsFinite u2HiBit = true ∧ 0 ≤ f64ValRat u2HiBit ∧ 0 ≤ f64ValRat unormHiBit ∧
      f64ValRat u2HiBit ≤ ratSq (f64ValRat unormHiBit))
    (hMul : f64IsFinite prodHiBit = true →
      f64IsFinite unormHiBit = true ∧ f64IsFinite rHiBit = true ∧
      f64ValRat unormHiBit * f64ValRat rHiBit ≤ f64ValRat prodHiBit)
    (hAdd : f64IsFinite numHiBit = true →
      f64IsFinite uyHiBit = true ∧ f64IsFinite prodHiBit = true ∧
      f64ValRat uyHiBit + f64ValRat prodHiBit ≤ f64ValRat numHiBit)
    (hDiv : f64IsFinite hiNBit = true →
      f64IsFinite numHiBit = true ∧ f64IsFinite uxLoBit = true ∧ f64ValRat uxLoBit ≠ 0 ∧
      f64ValRat numHiBit / f64ValRat uxLoBit ≤ f64ValRat hiNBit)
    (hhiFin : f64IsFinite hiNBit = true) :
    0 ≤ max 0 (f64ValRat hiNBit) ∧
    ∀ β : Fin P.p → R, FeasR β → objR β ≤ ofRat pRef → β j ≤ ofRat (max 0 (f64ValRat hiNBit)) := by
  obtain ⟨hunormNN, hunormSq, hhiNLe⟩ := kkt_f64_ops_hiN_le huxPos hSqrt hMul hAdd hDiv hhiFin
  refine ⟨rat_max_ge_left_kkt 0 (f64ValRat hiNBit), fun β hF hO => ?_⟩
  have hsphβ : normSqR (fun i => P.matVecR β i - ofRat (P.y i - θ i)) ≤
      sqR (ofRat (f64ValRat rHiBit)) :=
    le_trans (hSphR β hF hO) (by rw [← ofRat_sq]; exact ofRat_le hrSq)
  exact (l0_signed_kkt_dual_sphere_obbt_R P j hX hLo (hFeasBoxR β hF)
    (fun i => (hu i).2) hrNN hsphβ
    huxPos huxLo hu2Hi hunormNN hunormSq (fun i => (hyh i).2) huyHi hhiNLe).2.2.1

end

#assert_std3 signedKktWitness_nonneg
#assert_std3 signedKktWitnessR_nonneg
#assert_std3 nonneg_dot_le_of_le
#assert_std3 signed_yhat_dot_le
#assert_std3 nonneg_dotR_le_of_le
#assert_std3 signed_yhat_dotR_le
#assert_std3 signed_yhat_dotR_ofRat_le
#assert_std3 kkt_zero_clamp_sound
#assert_std3 kkt_zero_clamp_sound_R
#assert_std3 l0_signed_kkt_dual_sphere_obbt
#assert_std3 l0_signed_kkt_dual_sphere_obbt_R
#assert_std3 l0_signed_kkt_dual_gap_obbt_R
#assert_std3 unifiedProbWithHiSpec_boxFeas_imp
#assert_std3 unifiedProbWithHiSpec_boxFeasR_imp
#assert_std3 unified_kkt_obbt_update_col
#assert_std3 unified_kkt_obbt_update_col_R
#assert_std3 l0_topm_kkt_obbt_update_col_sound
#assert_std3 l0_topm_kkt_obbt_update_col_transfer_back
#assert_std3 l0_topm_min_effect_kkt_obbt_update_col_sound
#assert_std3 l0_topm_min_effect_kkt_obbt_update_col_transfer_back
#assert_std3 kktClampHiBit_sound
#assert_std3 kkt_clamp_f64_bit_sound
#assert_std3 kkt_obbt_f64_step_sound
#assert_std3 kkt_obbt_f64_step_sound_R

end LeanQbe.T.Examples.NumOpt.Spec
