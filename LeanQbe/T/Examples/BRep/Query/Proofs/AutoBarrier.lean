/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Query.Ref.Syntax
public import LeanQbe.T.Examples.BRep.Query.Ref.Semantics
public import LeanQbe.T.Examples.BRep.Query.Ref.Demos
public import LeanQbe.T.Examples.BRep.Query.Ref.ValidMap2D
public import LeanQbe.T.Examples.BRep.Query.Ref.Cad2DCertAutoBarrier
import LeanQbe.T.Examples.BRep.Query.Proofs.ValidRangeBridge
import LeanQbe.T.Examples.BRep.Query.Proofs.BarrierTheory
import LeanQbe.T.Examples.BRep.Query.Proofs.ValidMap2DProofs
import LeanQbe.T.Examples.BRep.Proofs.CRealBridge
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Production Tier-A AutoBarrier Soundness & Completeness (`BRep/Query/Proofs/AutoBarrier.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `[M4]`-clean, `100%` `#assert_std3`) production formal
soundness proofs for `Cad2DCertAutoBarrier.lean`, composing with `BarrierTheory.lean`,
`ValidRangeBridge.lean`, and `ValidMap2DProofs.lean`:

1. **Barrier Monotonicity & Algebraic Reduction Preservation**:
   `barrierOk_of_polyZeros_imp`, `barrierOk_superset`, `barrierOk2D_of_bivPolyZeros_imp`,
   `barrierOk2D_superset`, content-scaling zero invariance (`evalZPolyReal_scale_eq_zero_iff`),
   and factor-splitting zero preservation (`polyZeros_of_factor_mul`).
2. **Compositional Soundness of `synthGuardBarriers1D`**:
   Exact `CReal` semantics `AutoGuard1D.holds`, parametric linear/quadratic uniqueness &
   existence invariance (`autoLinearBarriers_invariant`, `autoQuadBarriers_unique_invariant`,
   `autoQuadBarriers_hasRoot_invariant`), full structural-induction theorem
   `synthGuardBarriers1D_invariant`, and unconditional `BarrierOk` lifting
   (`synthGuardBarriers1D_barrierOk`, `autoLinearBarriers_barrierOk`,
   `autoQuadBarriers_barrierOk`).
3. **Compositional Soundness of 2D `synthGuardBarriers2D` + Collins–McCallum Projection**:
   `synthGuardBarriers2D_invariant`, `synthGuardBarriers2D_barrierOk2D`,
   `synthProjBarriers2D_no_common_root`, `synthProjBarriers2D_no_double_root`, and
   `synthGuardBarriers2D_cert_sound`.
4. **End-to-End Concrete Instantiations Over Live `autoBarriers1D` / `autoBarriers2D`**:
   * `bracket_autoBarriers1D_exact` & `bracket_autoBarriers1D_barrierOk` (zero manual barriers!)
   * `degDropQuad_autoBarriers1D_exact`, `degDropQuad_validAt_iff`,
     `degDropQuad_autoBarriers1D_barrierOk` (soundness of synthesized `[[-3, 1], [-2, 1]]`),
     AND **`degDropQuad_manual_disc_only_unsound : ¬ BarrierOk [[-3, 1]] ...`** (formal
     counterexample proving hand-written discriminant-only barriers are UNSOUND!)
   * `pocket2D_autoBarriers2D_exact`, `pocket2D_autoBarriers2D_proj_exact`, and
     `pocket2D_autoBarriers2D_barrierOk2D` (zero manual 2D barriers!).
5. **Honest Scope & Trust Boundary**:
   * `autoBarrier_nonzero_implies_topologically_invariant`,
     `autoBarrier2D_nonzero_implies_topologically_invariant`, `autoBarrier_sound_set3`, and
     `autoBarrier1D_sound_set3` prove **well-posedness & non-empty 3D interior equivalence**
     (`ValidAt prog p ↔ ValidAt prog q`, NOT 3D homeomorphism or shell-count invariance) for the
     explicit `synthGuardBarriers1D`/`synthGuardBarriers2D` combinator given a characterization
     `hChar : ∀ p, ValidAt prog p ↔ autoGuard1DHolds g p`.
   * The general PHOAS `walkGExpr` symbolic walker (`autoBarriers1D`/`autoBarriers2D`) is an
     unverified symbolic barrier generator (e.g., `includeContacts` uses conservative proxy-box
     distance guards for non-analytic primitives); its extracted polynomials are formally certified
     per-program via `BarrierOk`/`BarrierOk2D` or checked fail-closed at runtime by `Cad2DCert`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.BRep.Query.Ref

/-! ## 1. Exact `CReal` Semantics for Compositional Guard Combinators -/

@[expose] public section

/-- Well-formedness of an `AutoGuard1D` formula: every quadratic side-inequality polynomial
is syntactically non-empty (`G ≠ []`, matching `quad_side_ineq_invariant_of_resultant`). -/
def autoGuard1DWf : AutoGuard1D → Prop
  | .pos _ => True
  | .neg _ => True
  | .nonneg _ => True
  | .nonpos _ => True
  | .neZero _ => True
  | .eqZero _ => True
  | .and g1 g2 => autoGuard1DWf g1 ∧ autoGuard1DWf g2
  | .or g1 g2 => autoGuard1DWf g1 ∧ autoGuard1DWf g2
  | .not g => autoGuard1DWf g
  | .boxValid _ _ _ _ _ _ => True
  | .cylValid _ _ _ => True
  | .coneValid _ _ _ _ => True
  | .sphereValid _ => True
  | .torusValid _ _ => True
  | .boltHoleClearance _ _ _ _ => True
  | .torusCylClearance _ _ _ => True
  | .linSolveUnique _ _ _ => True
  | .quadSolveUnique _ _ _ sideGs => ∀ G ∈ sideGs, G ≠ []
  | .quadHasRoot _ _ _ sideGs => ∀ G ∈ sideGs, G ≠ []

/-- Exact `CReal` truth semantics of `AutoGuard1D` at parameter `p : CReal`. -/
def autoGuard1DHolds : AutoGuard1D → CReal → Prop
  | .pos f, p => (0 : CReal) < Query.Ref.evalZPolyReal f p
  | .neg f, p => Query.Ref.evalZPolyReal f p < (0 : CReal)
  | .nonneg f, p => (0 : CReal) ≤ Query.Ref.evalZPolyReal f p
  | .nonpos f, p => Query.Ref.evalZPolyReal f p ≤ (0 : CReal)
  | .neZero f, p => Query.Ref.evalZPolyReal f p ≠ (0 : CReal)
  | .eqZero f, p => Query.Ref.evalZPolyReal f p = (0 : CReal)
  | .and g1 g2, p => autoGuard1DHolds g1 p ∧ autoGuard1DHolds g2 p
  | .or g1 g2, p => autoGuard1DHolds g1 p ∨ autoGuard1DHolds g2 p
  | .not g, p => ¬ autoGuard1DHolds g p
  | .boxValid x0 y0 z0 x1 y1 z1, p =>
    Query.Ref.evalZPolyReal x0 p < Query.Ref.evalZPolyReal x1 p ∧
    Query.Ref.evalZPolyReal y0 p < Query.Ref.evalZPolyReal y1 p ∧
    Query.Ref.evalZPolyReal z0 p < Query.Ref.evalZPolyReal z1 p
  | .cylValid r z0 z1, p =>
    (0 : CReal) < Query.Ref.evalZPolyReal r p ∧
    Query.Ref.evalZPolyReal z0 p < Query.Ref.evalZPolyReal z1 p
  | .coneValid r0 r1 z0 z1, p =>
    (0 : CReal) ≤ Query.Ref.evalZPolyReal r0 p ∧
    (0 : CReal) ≤ Query.Ref.evalZPolyReal r1 p ∧
    (0 : CReal) < Query.Ref.evalZPolyReal r0 p + Query.Ref.evalZPolyReal r1 p ∧
    Query.Ref.evalZPolyReal z0 p < Query.Ref.evalZPolyReal z1 p
  | .sphereValid r, p => (0 : CReal) < Query.Ref.evalZPolyReal r p
  | .torusValid majR minR, p =>
    (0 : CReal) < Query.Ref.evalZPolyReal minR p ∧
    Query.Ref.evalZPolyReal minR p < Query.Ref.evalZPolyReal majR p
  | .boltHoleClearance pr rBolt rInner rOuter, p =>
    (0 : CReal) < Query.Ref.evalZPolyReal pr p ∧
    (0 : CReal) < Query.Ref.evalZPolyReal rBolt p ∧
    Query.Ref.evalZPolyReal rInner p + Query.Ref.evalZPolyReal rBolt p <
      Query.Ref.evalZPolyReal pr p ∧
    Query.Ref.evalZPolyReal pr p + Query.Ref.evalZPolyReal rBolt p <
      Query.Ref.evalZPolyReal rOuter p
  | .torusCylClearance majR minR rCyl, p =>
    (0 : CReal) < Query.Ref.evalZPolyReal minR p ∧
    (0 : CReal) < Query.Ref.evalZPolyReal rCyl p ∧
    Query.Ref.evalZPolyReal minR p < Query.Ref.evalZPolyReal majR p ∧
    Query.Ref.evalZPolyReal minR p + Query.Ref.evalZPolyReal rCyl p <
      Query.Ref.evalZPolyReal majR p
  | .linSolveUnique a b sideGs, p =>
    ∃ x : CReal, evalBivZPolyReal [b, a] p x = (0 : CReal) ∧
      (∀ y : CReal, evalBivZPolyReal [b, a] p y = (0 : CReal) → y = x) ∧
      ∀ G ∈ sideGs, (0 : CReal) < evalBivZPolyReal G p x
  | .quadSolveUnique a b c sideGs, p =>
    ∃ x : CReal,
      (evalBivZPolyReal [c, b, a] p x = (0 : CReal) ∧
       ∀ G ∈ sideGs, (0 : CReal) < evalBivZPolyReal G p x) ∧
      (∀ y : CReal,
        (evalBivZPolyReal [c, b, a] p y = (0 : CReal) ∧
         ∀ G ∈ sideGs, (0 : CReal) < evalBivZPolyReal G p y) → y = x)
  | .quadHasRoot a b c sideGs, p =>
    ∃ x : CReal,
      evalBivZPolyReal [c, b, a] p x = (0 : CReal) ∧
      ∀ G ∈ sideGs, (0 : CReal) < evalBivZPolyReal G p x

/-- Exact `CReal²` truth semantics of `AutoGuard2D` at `(u, v) ∈ ℝ²`. -/
def autoGuard2DHolds : AutoGuard2D → CReal → CReal → Prop
  | .pos f, u, v => (0 : CReal) < evalBivZPolyReal f u v
  | .neg f, u, v => evalBivZPolyReal f u v < (0 : CReal)
  | .nonneg f, u, v => (0 : CReal) ≤ evalBivZPolyReal f u v
  | .nonpos f, u, v => evalBivZPolyReal f u v ≤ (0 : CReal)
  | .neZero f, u, v => evalBivZPolyReal f u v ≠ (0 : CReal)
  | .eqZero f, u, v => evalBivZPolyReal f u v = (0 : CReal)
  | .and g1 g2, u, v => autoGuard2DHolds g1 u v ∧ autoGuard2DHolds g2 u v
  | .or g1 g2, u, v => autoGuard2DHolds g1 u v ∨ autoGuard2DHolds g2 u v
  | .not g, u, v => ¬ autoGuard2DHolds g u v
  | .boxValid2D x0 y0 z0 x1 y1 z1, u, v =>
    evalBivZPolyReal x0 u v < evalBivZPolyReal x1 u v ∧
    evalBivZPolyReal y0 u v < evalBivZPolyReal y1 u v ∧
    evalBivZPolyReal z0 u v < evalBivZPolyReal z1 u v
  | .cylValid2D r z0 z1, u, v =>
    (0 : CReal) < evalBivZPolyReal r u v ∧
    evalBivZPolyReal z0 u v < evalBivZPolyReal z1 u v
  | .coneValid2D r0 r1 z0 z1, u, v =>
    (0 : CReal) ≤ evalBivZPolyReal r0 u v ∧
    (0 : CReal) ≤ evalBivZPolyReal r1 u v ∧
    (0 : CReal) < evalBivZPolyReal r0 u v + evalBivZPolyReal r1 u v ∧
    evalBivZPolyReal z0 u v < evalBivZPolyReal z1 u v
  | .sphereValid2D r, u, v =>
    (0 : CReal) < evalBivZPolyReal r u v
  | .torusValid2D majR minR, u, v =>
    (0 : CReal) < evalBivZPolyReal minR u v ∧
    evalBivZPolyReal minR u v < evalBivZPolyReal majR u v
  | .circleClearance2D cx1 cy1 r1 cx2 cy2 r2, u, v =>
    let dx := evalBivZPolyReal cx1 u v - evalBivZPolyReal cx2 u v
    let dy := evalBivZPolyReal cy1 u v - evalBivZPolyReal cy2 u v
    let rs := evalBivZPolyReal r1 u v + evalBivZPolyReal r2 u v
    rs * rs < dx * dx + dy * dy

end

/-! ## 2. Barrier Monotonicity & Algebraic Reduction Zero-Locus Preservation -/

/-- **General 1D Barrier Monotonicity**: if every real zero of `bs1` is a real zero of `bs2`,
then `BarrierOk bs1 prog` implies `BarrierOk bs2 prog`. -/
public theorem barrierOk_of_polyZeros_imp
    {bs1 bs2 : List FmpzPoly} {prog : CReal → GExpr GTy.denote .set}
    (hB : BarrierOk bs1 prog)
    (hImp : ∀ x : CReal, PolyZeros bs1 x → PolyZeros bs2 x) :
    BarrierOk bs2 prog :=
  fun a b hab hno => hB a b hab fun x hax hxb hz => hno x hax hxb (hImp x hz)

/-- **1D Superset Barrier Soundness**: adding extra barrier polynomials never breaks `BarrierOk`. -/
public theorem barrierOk_superset
    {bs1 bs2 : List FmpzPoly} {prog : CReal → GExpr GTy.denote .set}
    (hB : BarrierOk bs1 prog) (hSub : ∀ f ∈ bs1, f ∈ bs2) :
    BarrierOk bs2 prog :=
  barrierOk_of_polyZeros_imp hB fun _ ⟨f, hf, h0⟩ => ⟨f, hSub f hf, h0⟩

/-- **General 2D Barrier Monotonicity**: if every real zero of `bs1` is a real zero of `bs2`,
then `BarrierOk2D bs1 prog` implies `BarrierOk2D bs2 prog`. -/
public theorem barrierOk2D_of_bivPolyZeros_imp
    {bs1 bs2 : List BivZPoly} {prog : CReal → CReal → GExpr GTy.denote .set}
    (hB : BarrierOk2D bs1 prog)
    (hImp : ∀ u v : CReal, BivPolyZeros bs1 u v → BivPolyZeros bs2 u v) :
    BarrierOk2D bs2 prog :=
  fun u0 u1 v0 v1 hu hv hno =>
    hB u0 u1 v0 v1 hu hv fun u v hu1 hu2 hv1 hv2 hz => hno u v hu1 hu2 hv1 hv2 (hImp u v hz)

/-- **2D Superset Barrier Soundness**: adding extra bivariate barriers preserves `BarrierOk2D`. -/
public theorem barrierOk2D_superset
    {bs1 bs2 : List BivZPoly} {prog : CReal → CReal → GExpr GTy.denote .set}
    (hB : BarrierOk2D bs1 prog) (hSub : ∀ f ∈ bs1, f ∈ bs2) :
    BarrierOk2D bs2 prog :=
  barrierOk2D_of_bivPolyZeros_imp hB fun _ _ ⟨f, hf, h0⟩ => ⟨f, hSub f hf, h0⟩

/-- **Content-Scaling Zero Invariance**: scaling `f` by any nonzero integer `d` preserves
exact real zeros (justifies `zPolyPrimitivePart` content stripping). -/
public theorem evalZPolyReal_scale_eq_zero_iff (d : Int) (hd : d ≠ 0) (f : FmpzPoly) (x : CReal) :
    Query.Ref.evalZPolyReal (zPolyScale d f) x = (0 : CReal) ↔
      Query.Ref.evalZPolyReal f x = (0 : CReal) := by
  rw [queryEvalZPolyReal_scale, CReal.mul_eq_zero_iff]
  have hdne : CReal.ofRat (d : Rat) ≠ (0 : CReal) := by
    by_cases hpos : (0 : Int) < d
    · have hq : (0 : Rat) < (d : Rat) := Rat.intCast_lt_intCast.mpr hpos
      have hr : (0 : CReal) < CReal.ofRat (d : Rat) := (CReal.ofRat_lt_iff 0 (d : Rat)).mpr hq
      exact hr.2.symm
    · have hneg : d < (0 : Int) := by omega
      have hq : (d : Rat) < (0 : Rat) := Rat.intCast_lt_intCast.mpr hneg
      have hr : CReal.ofRat (d : Rat) < (0 : CReal) := (CReal.ofRat_lt_iff (d : Rat) 0).mpr hq
      exact hr.2
  exact ⟨fun h => h.resolve_left hdne, Or.inr⟩

/-- **Factor-Splitting Zero Equivalence**: replacing `f * g` with `[f, g]` preserves exact zeros
(justifies square-free & rational-quadratic factor splitting). -/
public theorem polyZeros_of_factor_mul (f g : FmpzPoly) (x : CReal) :
    Query.Ref.evalZPolyReal (zPolyMul f g) x = (0 : CReal) ↔
      PolyZeros [f, g] x := by
  rw [queryEvalZPolyReal_mul, CReal.mul_eq_zero_iff]
  constructor
  · rintro (hf | hg)
    · exact ⟨f, by simp, hf⟩
    · exact ⟨g, by simp, hg⟩
  · rintro ⟨h, hmem, h0⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact Or.inl h0
    · exact Or.inr h0

/-! ## 3. Compositional Soundness of `synthGuardBarriers1D` (Composing with `BarrierTheory`) -/

private theorem zPolyPowRef_eq (p : FmpzPoly) (n : Nat) :
    zPolyPowRef p n = zPolyPow p n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [zPolyPowRef, zPolyPow, ih]

private theorem autoSubstLinCleared_eq (G : BivZPoly) (a b : FmpzPoly) :
    autoSubstLinCleared G a b = substLinearCleared G a b := by
  induction G with
  | nil => rfl
  | cons g0 gs ih =>
    cases gs with
    | nil => rfl
    | cons g1 gs' =>
      simp only [autoSubstLinCleared, substLinearCleared, zPolyPowRef_eq, ih]

private theorem bivZPolyMatDetFn_eq_spike (n : Nat) (M : Nat → Nat → FmpzPoly) :
    bivZPolyMatDetFn n M = zPolyMatDetFn n M := by
  induction n generalizing M with
  | zero => rfl
  | succ m ih =>
    simp only [bivZPolyMatDetFn, zPolyMatDetFn]
    have hsum : ∀ (f g : Nat → FmpzPoly) (k : Nat), (∀ j, j < k → f j = g j) →
        bivZPolySum f k = zPolySum g k := by
      intro f g k hfg
      induction k with
      | zero => rfl
      | succ r ihr =>
        simp only [bivZPolySum, zPolySum, ihr (fun j hj => hfg j (by omega)),
          hfg r (Nat.lt_succ_self r)]
    apply hsum
    intro j _
    exact congrArg (fun d =>
      if j % 2 = 0 then zPolyMul (M 0 j) d else zPolyNeg (zPolyMul (M 0 j) d))
      (ih (matMinorFn M 0 j))

private theorem bivResU_eq_paramResultant_spike (P Q : BivZPoly) :
    bivResU P Q = paramResultant P Q := by
  cases P with
  | nil => rfl
  | cons a as =>
    cases Q with
    | nil => rfl
    | cons b bs =>
      cases as with
      | nil =>
        cases bs with
        | nil => rfl
        | cons _ _ => exact bivZPolyMatDetFn_eq_spike _ _
      | cons _ _ =>
        cases bs with
        | nil => exact bivZPolyMatDetFn_eq_spike _ _
        | cons _ _ => exact bivZPolyMatDetFn_eq_spike _ _

private theorem evalBivZPolyReal_eq_evalParamPoly (P : BivZPoly) (p x : CReal) :
    evalBivZPolyReal P p x = evalParamPoly P p x := by
  induction P with
  | nil => rfl
  | cons a as ih => simp only [evalBivZPolyReal, evalParamPoly, ih]

/-- **Parametric Linear Synthesizer Invariance**: whenever `autoLinearBarriers a b sideGs`
is contained in `barriers`, `.linSolveUnique a b sideGs` is truth-invariant on every
barrier-free closed interval `[u, v]`. -/
public theorem autoLinearBarriers_invariant
    (a b : FmpzPoly) (sideGs : List BivZPoly) (barriers : List FmpzPoly)
    (hSub : ∀ f ∈ autoLinearBarriers a b sideGs, f ∈ barriers)
    {u v : CReal} (huv : u < v)
    (hno : ∀ x : CReal, u ≤ x → x ≤ v → ¬ PolyZeros barriers x) :
    autoGuard1DHolds (.linSolveUnique a b sideGs) u ↔
      autoGuard1DHolds (.linSolveUnique a b sideGs) v := by
  have ha : a ∈ barriers := hSub a (by simp [autoLinearBarriers])
  have hSides : ∀ G ∈ sideGs, substLinearCleared G a b ∈ barriers := by
    intro G hG
    rw [← autoSubstLinCleared_eq]
    exact hSub (autoSubstLinCleared G a b)
      (by simp [autoLinearBarriers]; right; exact ⟨G, hG, rfl⟩)
  have hsa := evalZPolyReal_sign_invariant_on_barrier_free ha huv hno
  simp only [autoGuard1DHolds, evalBivZPolyReal_eq_evalParamPoly]
  constructor
  · rintro ⟨xu, hxu, _, hGu⟩
    have hxeq : xu = linearRoot a b u := (linear_root_iff a b hsa.1 xu).mp hxu
    subst hxeq
    refine ⟨linearRoot a b v, (linear_root_iff a b hsa.2.1 _).mpr rfl,
      fun y hy => (linear_root_iff a b hsa.2.1 y).mp hy, fun G hG => ?_⟩
    exact (linear_side_ineq_invariant a b G barriers ha (hSides G hG) huv hno).1.mp (hGu G hG)
  · rintro ⟨xv, hxv, _, hGv⟩
    have hxeq : xv = linearRoot a b v := (linear_root_iff a b hsa.2.1 xv).mp hxv
    subst hxeq
    refine ⟨linearRoot a b u, (linear_root_iff a b hsa.1 _).mpr rfl,
      fun y hy => (linear_root_iff a b hsa.1 y).mp hy, fun G hG => ?_⟩
    exact (linear_side_ineq_invariant a b G barriers ha (hSides G hG) huv hno).1.mpr (hGv G hG)

/-- **Parametric Quadratic Unique-Selection Synthesizer Invariance**: whenever
`autoQuadBarriers a b c sideGs ⊆ barriers`, `.quadSolveUnique a b c sideGs` is truth-invariant
across every barrier-free closed interval `[u, v]` (composing directly with `BarrierTheory`). -/
public theorem autoQuadBarriers_unique_invariant
    (a b c : FmpzPoly) (sideGs : List BivZPoly) (barriers : List FmpzPoly)
    (hGne : ∀ G ∈ sideGs, G ≠ [])
    (hSub : ∀ f ∈ autoQuadBarriers a b c sideGs, f ∈ barriers)
    {u v : CReal} (huv : u < v)
    (hno : ∀ x : CReal, u ≤ x → x ≤ v → ¬ PolyZeros barriers x) :
    autoGuard1DHolds (.quadSolveUnique a b c sideGs) u ↔
      autoGuard1DHolds (.quadSolveUnique a b c sideGs) v := by
  have ha : a ∈ barriers := hSub a (by simp [autoQuadBarriers])
  have hDisc : quadDisc a b c ∈ barriers :=
    hSub (autoQuadDisc a b c) (by simp [autoQuadBarriers])
  have hRes : ∀ G ∈ sideGs, paramResultant (quadParamPoly a b c) G ∈ barriers := by
    intro G hG
    rw [quadParamPoly, ← bivResU_eq_paramResultant_spike]
    exact hSub (bivResU [c, b, a] G) (by simp [autoQuadBarriers]; right; right; exact ⟨G, hG, rfl⟩)
  have hrc := quad_root_count_invariant_on_barrier_free a b c barriers ha hDisc huv hno
  simp only [autoGuard1DHolds, evalBivZPolyReal_eq_evalParamPoly]
  rcases hrc with hZero | hTwo
  · constructor
    · rintro ⟨x, ⟨hroot, _⟩, _⟩
      exact absurd hroot (hZero u (CReal.le_refl u) huv.1 x)
    · rintro ⟨x, ⟨hroot, _⟩, _⟩
      exact absurd hroot (hZero v huv.1 (CReal.le_refl v) x)
  · have hdu : (0 : CReal) < Query.Ref.evalZPolyReal (quadDisc a b c) u := by
      apply Classical.byContradiction; intro hle
      have hsd := evalZPolyReal_sign_invariant_on_barrier_free hDisc huv hno
      have hneg : Query.Ref.evalZPolyReal (quadDisc a b c) u < (0 : CReal) := by grind
      have hru := (hTwo u (CReal.le_refl u) huv.1).2 (quadRootLo a b c u)
      exact quad_no_real_root_of_disc_neg a b c hneg (quadRootLo a b c u) (hru.mpr (Or.inl rfl))
    have hLo_iff : (∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G u (quadRootLo a b c u)) ↔
        (∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G v (quadRootLo a b c v)) :=
      ⟨fun h G hG =>
        (quad_side_ineq_invariant_of_resultant a b c G (hGne G hG) barriers
          ha hDisc (hRes G hG) huv hno hdu).2.2.1.mp (h G hG),
       fun h G hG =>
        (quad_side_ineq_invariant_of_resultant a b c G (hGne G hG) barriers
          ha hDisc (hRes G hG) huv hno hdu).2.2.1.mpr (h G hG)⟩
    have hHi_iff : (∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G u (quadRootHi a b c u)) ↔
        (∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G v (quadRootHi a b c v)) :=
      ⟨fun h G hG =>
        (quad_side_ineq_invariant_of_resultant a b c G (hGne G hG) barriers
          ha hDisc (hRes G hG) huv hno hdu).2.2.2.mp (h G hG),
       fun h G hG =>
        (quad_side_ineq_invariant_of_resultant a b c G (hGne G hG) barriers
          ha hDisc (hRes G hG) huv hno hdu).2.2.2.mpr (h G hG)⟩
    have hUniq_char : ∀ (p : CReal),
        quadRootLo a b c p < quadRootHi a b c p →
        (∀ r : CReal, evalParamPoly (quadParamPoly a b c) p r = (0 : CReal) ↔
          r = quadRootLo a b c p ∨ r = quadRootHi a b c p) →
        ((∃ x : CReal,
            (evalParamPoly (quadParamPoly a b c) p x = (0 : CReal) ∧
             ∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G p x) ∧
            (∀ y : CReal,
              (evalParamPoly (quadParamPoly a b c) p y = (0 : CReal) ∧
               ∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G p y) → y = x)) ↔
         ((∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G p (quadRootLo a b c p)) ∧
          ¬ (∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G p (quadRootHi a b c p))) ∨
         (¬ (∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G p (quadRootLo a b c p)) ∧
          (∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G p (quadRootHi a b c p)))) := by
      intro p hlt hrts
      constructor
      · rintro ⟨x, ⟨hx_rt, hx_G⟩, huniq⟩
        rcases (hrts x).mp hx_rt with rfl | rfl
        · left
          refine ⟨hx_G, fun hHi => ?_⟩
          have heq := huniq (quadRootHi a b c p) ⟨(hrts _).mpr (Or.inr rfl), hHi⟩
          exact hlt.2 heq.symm
        · right
          refine ⟨fun hLo => ?_, hx_G⟩
          have heq := huniq (quadRootLo a b c p) ⟨(hrts _).mpr (Or.inl rfl), hLo⟩
          exact hlt.2 heq
      · rintro (⟨hLo, hnHi⟩ | ⟨hnLo, hHi⟩)
        · refine ⟨quadRootLo a b c p, ⟨(hrts _).mpr (Or.inl rfl), hLo⟩, fun y ⟨hy_rt, hy_G⟩ => ?_⟩
          rcases (hrts y).mp hy_rt with rfl | rfl
          · rfl
          · exact absurd hy_G hnHi
        · refine ⟨quadRootHi a b c p, ⟨(hrts _).mpr (Or.inr rfl), hHi⟩, fun y ⟨hy_rt, hy_G⟩ => ?_⟩
          rcases (hrts y).mp hy_rt with rfl | rfl
          · exact absurd hy_G hnLo
          · rfl
    have hU := hUniq_char u (hTwo u (CReal.le_refl u) huv.1).1 (hTwo u (CReal.le_refl u) huv.1).2
    have hV := hUniq_char v (hTwo v huv.1 (CReal.le_refl v)).1 (hTwo v huv.1 (CReal.le_refl v)).2
    have hMid :
        (((∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G u (quadRootLo a b c u)) ∧
          ¬ (∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G u (quadRootHi a b c u))) ∨
         (¬ (∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G u (quadRootLo a b c u)) ∧
          (∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G u (quadRootHi a b c u)))) ↔
        (((∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G v (quadRootLo a b c v)) ∧
          ¬ (∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G v (quadRootHi a b c v))) ∨
         (¬ (∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G v (quadRootLo a b c v)) ∧
          (∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G v (quadRootHi a b c v)))) := by
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨hLo_iff.mp h1, fun h => h2 (hHi_iff.mpr h)⟩
        · exact Or.inr ⟨fun h => h1 (hLo_iff.mpr h), hHi_iff.mp h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨hLo_iff.mpr h1, fun h => h2 (hHi_iff.mp h)⟩
        · exact Or.inr ⟨fun h => h1 (hLo_iff.mp h), hHi_iff.mpr h2⟩
    exact hU.trans (hMid.trans hV.symm)

/-- **Parametric Quadratic Root-Existence Synthesizer Invariance** (for `forEachSolve` /
non-empty algebraic locus queries): `.quadHasRoot a b c sideGs` is truth-invariant on every
barrier-free closed interval `[u, v]`. -/
public theorem autoQuadBarriers_hasRoot_invariant
    (a b c : FmpzPoly) (sideGs : List BivZPoly) (barriers : List FmpzPoly)
    (hGne : ∀ G ∈ sideGs, G ≠ [])
    (hSub : ∀ f ∈ autoQuadBarriers a b c sideGs, f ∈ barriers)
    {u v : CReal} (huv : u < v)
    (hno : ∀ x : CReal, u ≤ x → x ≤ v → ¬ PolyZeros barriers x) :
    autoGuard1DHolds (.quadHasRoot a b c sideGs) u ↔
      autoGuard1DHolds (.quadHasRoot a b c sideGs) v := by
  have ha : a ∈ barriers := hSub a (by simp [autoQuadBarriers])
  have hDisc : quadDisc a b c ∈ barriers :=
    hSub (autoQuadDisc a b c) (by simp [autoQuadBarriers])
  have hRes : ∀ G ∈ sideGs, paramResultant (quadParamPoly a b c) G ∈ barriers := by
    intro G hG
    rw [quadParamPoly, ← bivResU_eq_paramResultant_spike]
    exact hSub (bivResU [c, b, a] G) (by simp [autoQuadBarriers]; right; right; exact ⟨G, hG, rfl⟩)
  have hrc := quad_root_count_invariant_on_barrier_free a b c barriers ha hDisc huv hno
  simp only [autoGuard1DHolds, evalBivZPolyReal_eq_evalParamPoly]
  rcases hrc with hZero | hTwo
  · constructor
    · rintro ⟨x, hroot, _⟩; exact absurd hroot (hZero u (CReal.le_refl u) huv.1 x)
    · rintro ⟨x, hroot, _⟩; exact absurd hroot (hZero v huv.1 (CReal.le_refl v) x)
  · have hdu : (0 : CReal) < Query.Ref.evalZPolyReal (quadDisc a b c) u := by
      apply Classical.byContradiction; intro hle
      have hsd := evalZPolyReal_sign_invariant_on_barrier_free hDisc huv hno
      have hneg : Query.Ref.evalZPolyReal (quadDisc a b c) u < (0 : CReal) := by grind
      have hru := (hTwo u (CReal.le_refl u) huv.1).2 (quadRootLo a b c u)
      exact quad_no_real_root_of_disc_neg a b c hneg (quadRootLo a b c u) (hru.mpr (Or.inl rfl))
    have hLo_iff : (∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G u (quadRootLo a b c u)) ↔
        (∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G v (quadRootLo a b c v)) :=
      ⟨fun h G hG =>
        (quad_side_ineq_invariant_of_resultant a b c G (hGne G hG) barriers
          ha hDisc (hRes G hG) huv hno hdu).2.2.1.mp (h G hG),
       fun h G hG =>
        (quad_side_ineq_invariant_of_resultant a b c G (hGne G hG) barriers
          ha hDisc (hRes G hG) huv hno hdu).2.2.1.mpr (h G hG)⟩
    have hHi_iff : (∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G u (quadRootHi a b c u)) ↔
        (∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G v (quadRootHi a b c v)) :=
      ⟨fun h G hG =>
        (quad_side_ineq_invariant_of_resultant a b c G (hGne G hG) barriers
          ha hDisc (hRes G hG) huv hno hdu).2.2.2.mp (h G hG),
       fun h G hG =>
        (quad_side_ineq_invariant_of_resultant a b c G (hGne G hG) barriers
          ha hDisc (hRes G hG) huv hno hdu).2.2.2.mpr (h G hG)⟩
    have hrts_u := (hTwo u (CReal.le_refl u) huv.1).2
    have hrts_v := (hTwo v huv.1 (CReal.le_refl v)).2
    change (∃ x, evalParamPoly (quadParamPoly a b c) u x = 0 ∧ _) ↔
           (∃ x, evalParamPoly (quadParamPoly a b c) v x = 0 ∧ _)
    constructor
    · rintro ⟨x, hrx, hGx⟩
      rcases (hrts_u x).mp hrx with rfl | rfl
      · exact ⟨quadRootLo a b c v, (hrts_v _).mpr (Or.inl rfl), hLo_iff.mp hGx⟩
      · exact ⟨quadRootHi a b c v, (hrts_v _).mpr (Or.inr rfl), hHi_iff.mp hGx⟩
    · rintro ⟨x, hrx, hGx⟩
      rcases (hrts_v x).mp hrx with rfl | rfl
      · exact ⟨quadRootLo a b c u, (hrts_u _).mpr (Or.inl rfl), hLo_iff.mpr hGx⟩
      · exact ⟨quadRootHi a b c u, (hrts_u _).mpr (Or.inr rfl), hHi_iff.mpr hGx⟩

/-- **Main 1D Compositional Soundness Theorem**: for EVERY well-formed `AutoGuard1D` formula
(arbitrary nested Boolean combinations of polynomial signs, primitive degeneracy guards,
parametric linear unique-solves, and parametric quadratic unique/existential solves),
its truth value is invariant across every closed interval `[u, v]` disjoint from the
synthesized barrier set `synthGuardBarriers1D g`. -/
public theorem synthGuardBarriers1D_invariant
    (g : AutoGuard1D) (barriers : List FmpzPoly)
    (hWf : autoGuard1DWf g)
    (hSub : ∀ f ∈ synthGuardBarriers1D g, f ∈ barriers)
    {u v : CReal} (huv : u < v)
    (hno : ∀ x : CReal, u ≤ x → x ≤ v → ¬ PolyZeros barriers x) :
    autoGuard1DHolds g u ↔ autoGuard1DHolds g v := by
  induction g with
  | pos f =>
    exact (evalZPolyReal_sign_invariant_on_barrier_free
      (hSub f (by simp [synthGuardBarriers1D])) huv hno).2.2.1
  | neg f =>
    exact (evalZPolyReal_sign_invariant_on_barrier_free
      (hSub f (by simp [synthGuardBarriers1D])) huv hno).2.2.2.1
  | nonneg f =>
    exact (evalZPolyReal_sign_invariant_on_barrier_free
      (hSub f (by simp [synthGuardBarriers1D])) huv hno).2.2.2.2.1
  | nonpos f =>
    exact (evalZPolyReal_sign_invariant_on_barrier_free
      (hSub f (by simp [synthGuardBarriers1D])) huv hno).2.2.2.2.2
  | neZero f =>
    have hs := evalZPolyReal_sign_invariant_on_barrier_free
      (hSub f (by simp [synthGuardBarriers1D])) huv hno
    exact ⟨fun _ => hs.2.1, fun _ => hs.1⟩
  | eqZero f =>
    have hs := evalZPolyReal_sign_invariant_on_barrier_free
      (hSub f (by simp [synthGuardBarriers1D])) huv hno
    exact ⟨fun h => absurd h hs.1, fun h => absurd h hs.2.1⟩
  | and g1 g2 ih1 ih2 =>
    have h1 := ih1 hWf.1 (fun f hf => hSub f (by simp [synthGuardBarriers1D, hf]))
    have h2 := ih2 hWf.2 (fun f hf => hSub f (by simp [synthGuardBarriers1D, hf]))
    exact ⟨fun ⟨a, b⟩ => ⟨h1.mp a, h2.mp b⟩, fun ⟨a, b⟩ => ⟨h1.mpr a, h2.mpr b⟩⟩
  | or g1 g2 ih1 ih2 =>
    have h1 := ih1 hWf.1 (fun f hf => hSub f (by simp [synthGuardBarriers1D, hf]))
    have h2 := ih2 hWf.2 (fun f hf => hSub f (by simp [synthGuardBarriers1D, hf]))
    exact ⟨fun h => h.elim (fun a => Or.inl (h1.mp a)) (fun b => Or.inr (h2.mp b)),
           fun h => h.elim (fun a => Or.inl (h1.mpr a)) (fun b => Or.inr (h2.mpr b))⟩
  | not g ih =>
    have h1 := ih hWf (fun f hf => hSub f (by simp [synthGuardBarriers1D, hf]))
    exact ⟨fun h hv => h (h1.mpr hv), fun h hu => h (h1.mp hu)⟩
  | boxValid x0 y0 z0 x1 y1 z1 =>
    have hx := (evalZPolyReal_sign_invariant_on_barrier_free
      (hSub (zPolySub x1 x0) (by simp [synthGuardBarriers1D])) huv hno).2.2.1
    have hy := (evalZPolyReal_sign_invariant_on_barrier_free
      (hSub (zPolySub y1 y0) (by simp [synthGuardBarriers1D])) huv hno).2.2.1
    have hz := (evalZPolyReal_sign_invariant_on_barrier_free
      (hSub (zPolySub z1 z0) (by simp [synthGuardBarriers1D])) huv hno).2.2.1
    rw [queryEvalZPolyReal_sub, queryEvalZPolyReal_sub] at hx hy hz
    simp only [autoGuard1DHolds]
    have hxi : Query.Ref.evalZPolyReal x0 u < Query.Ref.evalZPolyReal x1 u ↔
        Query.Ref.evalZPolyReal x0 v < Query.Ref.evalZPolyReal x1 v := by
      constructor <;> intro h
      · have := hx.mp (by grind); grind
      · have := hx.mpr (by grind); grind
    have hyi : Query.Ref.evalZPolyReal y0 u < Query.Ref.evalZPolyReal y1 u ↔
        Query.Ref.evalZPolyReal y0 v < Query.Ref.evalZPolyReal y1 v := by
      constructor <;> intro h
      · have := hy.mp (by grind); grind
      · have := hy.mpr (by grind); grind
    have hzi : Query.Ref.evalZPolyReal z0 u < Query.Ref.evalZPolyReal z1 u ↔
        Query.Ref.evalZPolyReal z0 v < Query.Ref.evalZPolyReal z1 v := by
      constructor <;> intro h
      · have := hz.mp (by grind); grind
      · have := hz.mpr (by grind); grind
    exact ⟨fun ⟨a, b, c⟩ => ⟨hxi.mp a, hyi.mp b, hzi.mp c⟩,
           fun ⟨a, b, c⟩ => ⟨hxi.mpr a, hyi.mpr b, hzi.mpr c⟩⟩
  | cylValid r z0 z1 =>
    have hr := (evalZPolyReal_sign_invariant_on_barrier_free
      (hSub r (by simp [synthGuardBarriers1D])) huv hno).2.2.1
    have hz := (evalZPolyReal_sign_invariant_on_barrier_free
      (hSub (zPolySub z1 z0) (by simp [synthGuardBarriers1D])) huv hno).2.2.1
    rw [queryEvalZPolyReal_sub, queryEvalZPolyReal_sub] at hz
    simp only [autoGuard1DHolds]
    have hzi : Query.Ref.evalZPolyReal z0 u < Query.Ref.evalZPolyReal z1 u ↔
        Query.Ref.evalZPolyReal z0 v < Query.Ref.evalZPolyReal z1 v := by
      constructor <;> intro h
      · have := hz.mp (by grind); grind
      · have := hz.mpr (by grind); grind
    exact ⟨fun ⟨a, b⟩ => ⟨hr.mp a, hzi.mp b⟩, fun ⟨a, b⟩ => ⟨hr.mpr a, hzi.mpr b⟩⟩
  | coneValid r0 r1 z0 z1 =>
    have h0 := (evalZPolyReal_sign_invariant_on_barrier_free
      (hSub r0 (by simp [synthGuardBarriers1D])) huv hno).2.2.2.2.1
    have h1 := (evalZPolyReal_sign_invariant_on_barrier_free
      (hSub r1 (by simp [synthGuardBarriers1D])) huv hno).2.2.2.2.1
    have hs := (evalZPolyReal_sign_invariant_on_barrier_free
      (hSub (zPolyAdd r0 r1) (by simp [synthGuardBarriers1D])) huv hno).2.2.1
    have hz := (evalZPolyReal_sign_invariant_on_barrier_free
      (hSub (zPolySub z1 z0) (by simp [synthGuardBarriers1D])) huv hno).2.2.1
    rw [queryEvalZPolyReal_add, queryEvalZPolyReal_add] at hs
    rw [queryEvalZPolyReal_sub, queryEvalZPolyReal_sub] at hz
    simp only [autoGuard1DHolds]
    have hzi : Query.Ref.evalZPolyReal z0 u < Query.Ref.evalZPolyReal z1 u ↔
        Query.Ref.evalZPolyReal z0 v < Query.Ref.evalZPolyReal z1 v := by
      constructor <;> intro h
      · have := hz.mp (by grind); grind
      · have := hz.mpr (by grind); grind
    exact ⟨fun ⟨a, b, c, d⟩ => ⟨h0.mp a, h1.mp b, hs.mp c, hzi.mp d⟩,
           fun ⟨a, b, c, d⟩ => ⟨h0.mpr a, h1.mpr b, hs.mpr c, hzi.mpr d⟩⟩
  | sphereValid r =>
    exact (evalZPolyReal_sign_invariant_on_barrier_free
      (hSub r (by simp [synthGuardBarriers1D])) huv hno).2.2.1
  | torusValid majR minR =>
    have hr := (evalZPolyReal_sign_invariant_on_barrier_free
      (hSub minR (by simp [synthGuardBarriers1D])) huv hno).2.2.1
    have hd := (evalZPolyReal_sign_invariant_on_barrier_free
      (hSub (zPolySub majR minR) (by simp [synthGuardBarriers1D])) huv hno).2.2.1
    rw [queryEvalZPolyReal_sub, queryEvalZPolyReal_sub] at hd
    simp only [autoGuard1DHolds]
    have hdi : Query.Ref.evalZPolyReal minR u < Query.Ref.evalZPolyReal majR u ↔
        Query.Ref.evalZPolyReal minR v < Query.Ref.evalZPolyReal majR v := by
      constructor <;> intro h
      · have := hd.mp (by grind); grind
      · have := hd.mpr (by grind); grind
    exact ⟨fun ⟨a, b⟩ => ⟨hr.mp a, hdi.mp b⟩, fun ⟨a, b⟩ => ⟨hr.mpr a, hdi.mpr b⟩⟩
  | boltHoleClearance pr rBolt rInner rOuter =>
    have hp := (evalZPolyReal_sign_invariant_on_barrier_free
      (hSub pr (by simp [synthGuardBarriers1D])) huv hno).2.2.1
    have hb := (evalZPolyReal_sign_invariant_on_barrier_free
      (hSub rBolt (by simp [synthGuardBarriers1D])) huv hno).2.2.1
    have hin := (evalZPolyReal_sign_invariant_on_barrier_free
      (hSub (zPolySub (zPolySub pr rBolt) rInner) (by simp [synthGuardBarriers1D]))
      huv hno).2.2.1
    have hout := (evalZPolyReal_sign_invariant_on_barrier_free
      (hSub (zPolySub (zPolySub rOuter pr) rBolt) (by simp [synthGuardBarriers1D]))
      huv hno).2.2.1
    rw [queryEvalZPolyReal_sub, queryEvalZPolyReal_sub,
        queryEvalZPolyReal_sub, queryEvalZPolyReal_sub] at hin hout
    simp only [autoGuard1DHolds]
    have hini : Query.Ref.evalZPolyReal rInner u + Query.Ref.evalZPolyReal rBolt u <
          Query.Ref.evalZPolyReal pr u ↔
        Query.Ref.evalZPolyReal rInner v + Query.Ref.evalZPolyReal rBolt v <
          Query.Ref.evalZPolyReal pr v := by
      constructor <;> intro h
      · have := hin.mp (by grind); grind
      · have := hin.mpr (by grind); grind
    have houti : Query.Ref.evalZPolyReal pr u + Query.Ref.evalZPolyReal rBolt u <
          Query.Ref.evalZPolyReal rOuter u ↔
        Query.Ref.evalZPolyReal pr v + Query.Ref.evalZPolyReal rBolt v <
          Query.Ref.evalZPolyReal rOuter v := by
      constructor <;> intro h
      · have := hout.mp (by grind); grind
      · have := hout.mpr (by grind); grind
    exact ⟨fun ⟨a, b, c, d⟩ => ⟨hp.mp a, hb.mp b, hini.mp c, houti.mp d⟩,
           fun ⟨a, b, c, d⟩ => ⟨hp.mpr a, hb.mpr b, hini.mpr c, houti.mpr d⟩⟩
  | torusCylClearance majR minR rCyl =>
    have hr := (evalZPolyReal_sign_invariant_on_barrier_free
      (hSub minR (by simp [synthGuardBarriers1D])) huv hno).2.2.1
    have hc := (evalZPolyReal_sign_invariant_on_barrier_free
      (hSub rCyl (by simp [synthGuardBarriers1D])) huv hno).2.2.1
    have hrm := (evalZPolyReal_sign_invariant_on_barrier_free
      (hSub (zPolySub majR minR) (by simp [synthGuardBarriers1D])) huv hno).2.2.1
    have hcl := (evalZPolyReal_sign_invariant_on_barrier_free
      (hSub (zPolySub (zPolySub majR minR) rCyl) (by simp [synthGuardBarriers1D]))
      huv hno).2.2.1
    rw [queryEvalZPolyReal_sub, queryEvalZPolyReal_sub] at hrm
    rw [queryEvalZPolyReal_sub, queryEvalZPolyReal_sub,
        queryEvalZPolyReal_sub, queryEvalZPolyReal_sub] at hcl
    simp only [autoGuard1DHolds]
    have hrmi : Query.Ref.evalZPolyReal minR u < Query.Ref.evalZPolyReal majR u ↔
        Query.Ref.evalZPolyReal minR v < Query.Ref.evalZPolyReal majR v := by
      constructor <;> intro h
      · have := hrm.mp (by grind); grind
      · have := hrm.mpr (by grind); grind
    have hcli : Query.Ref.evalZPolyReal minR u + Query.Ref.evalZPolyReal rCyl u <
          Query.Ref.evalZPolyReal majR u ↔
        Query.Ref.evalZPolyReal minR v + Query.Ref.evalZPolyReal rCyl v <
          Query.Ref.evalZPolyReal majR v := by
      constructor <;> intro h
      · have := hcl.mp (by grind); grind
      · have := hcl.mpr (by grind); grind
    exact ⟨fun ⟨a, b, c, d⟩ => ⟨hr.mp a, hc.mp b, hrmi.mp c, hcli.mp d⟩,
           fun ⟨a, b, c, d⟩ => ⟨hr.mpr a, hc.mpr b, hrmi.mpr c, hcli.mpr d⟩⟩
  | linSolveUnique a b sideGs =>
    exact autoLinearBarriers_invariant a b sideGs barriers
      (fun f hf => hSub f (by simpa [synthGuardBarriers1D] using hf)) huv hno
  | quadSolveUnique a b c sideGs =>
    exact autoQuadBarriers_unique_invariant a b c sideGs barriers hWf
      (fun f hf => hSub f (by simpa [synthGuardBarriers1D] using hf)) huv hno
  | quadHasRoot a b c sideGs =>
    exact autoQuadBarriers_hasRoot_invariant a b c sideGs barriers hWf
      (fun f hf => hSub f (by simpa [synthGuardBarriers1D] using hf)) huv hno

/-- **Unconditional `BarrierOk` Soundness of `synthGuardBarriers1D`**. -/
public theorem synthGuardBarriers1D_barrierOk
    (g : AutoGuard1D) (prog : CReal → GExpr GTy.denote .set)
    (hWf : autoGuard1DWf g)
    (hChar : ∀ p : CReal, ValidAt prog p ↔ autoGuard1DHolds g p) :
    BarrierOk (synthGuardBarriers1D g) prog := by
  intro u v huv hno
  rw [hChar u, hChar v]
  exact synthGuardBarriers1D_invariant g (synthGuardBarriers1D g) hWf (fun _ h => h) huv hno

/-- **Direct `BarrierOk` for Synthesized Parametric Linear `PolySystem` Barriers**. -/
public theorem autoLinearBarriers_barrierOk
    (a b : FmpzPoly) (sideGs : List BivZPoly)
    (prog : CReal → GExpr GTy.denote .set)
    (hChar : ∀ p : CReal, ValidAt prog p ↔ autoGuard1DHolds (.linSolveUnique a b sideGs) p) :
    BarrierOk (autoLinearBarriers a b sideGs) prog :=
  synthGuardBarriers1D_barrierOk (.linSolveUnique a b sideGs) prog trivial hChar

/-- **Direct `BarrierOk` for Synthesized Parametric Quadratic `PolySystem` Barriers**. -/
public theorem autoQuadBarriers_barrierOk
    (a b c : FmpzPoly) (sideGs : List BivZPoly)
    (prog : CReal → GExpr GTy.denote .set)
    (hGne : ∀ G ∈ sideGs, G ≠ [])
    (hChar : ∀ p : CReal, ValidAt prog p ↔ autoGuard1DHolds (.quadSolveUnique a b c sideGs) p) :
    BarrierOk (autoQuadBarriers a b c sideGs) prog :=
  synthGuardBarriers1D_barrierOk (.quadSolveUnique a b c sideGs) prog hGne hChar

/-! ## 4. Compositional Soundness of 2D `synthGuardBarriers2D` + Collins–McCallum Projection -/

/-- **Main 2D Compositional Rectangular Sign-Invariance Theorem** for `AutoGuard2D`. -/
public theorem synthGuardBarriers2D_invariant
    (g : AutoGuard2D) (barriers : List BivZPoly)
    (hSub : ∀ f ∈ synthGuardBarriers2D g, f ∈ barriers)
    {u0 u1 v0 v1 : CReal} (hu01 : u0 ≤ u1) (hv01 : v0 ≤ v1)
    (hno : ∀ u v : CReal, u0 ≤ u → u ≤ u1 → v0 ≤ v → v ≤ v1 → ¬ BivPolyZeros barriers u v)
    {u v u' v' : CReal}
    (hu : u0 ≤ u) (hu' : u ≤ u1) (hv : v0 ≤ v) (hv' : v ≤ v1)
    (hu2 : u0 ≤ u') (hu2' : u' ≤ u1) (hv2 : v0 ≤ v') (hv2' : v' ≤ v1) :
    autoGuard2DHolds g u v ↔ autoGuard2DHolds g u' v' := by
  induction g with
  | pos f =>
    have hf := hSub f (by simp [synthGuardBarriers2D])
    exact (evalBivZPolyReal_sign_invariant_rect f hu01 hv01
      (fun a b ha ha' hb hb' h0 => hno a b ha ha' hb hb' ⟨f, hf, h0⟩)
      hu hu' hv hv' hu2 hu2' hv2 hv2').2.2.1
  | neg f =>
    have hf := hSub f (by simp [synthGuardBarriers2D])
    exact (evalBivZPolyReal_sign_invariant_rect f hu01 hv01
      (fun a b ha ha' hb hb' h0 => hno a b ha ha' hb hb' ⟨f, hf, h0⟩)
      hu hu' hv hv' hu2 hu2' hv2 hv2').2.2.2.1
  | nonneg f =>
    have hf := hSub f (by simp [synthGuardBarriers2D])
    exact (evalBivZPolyReal_sign_invariant_rect f hu01 hv01
      (fun a b ha ha' hb hb' h0 => hno a b ha ha' hb hb' ⟨f, hf, h0⟩)
      hu hu' hv hv' hu2 hu2' hv2 hv2').2.2.2.2.1
  | nonpos f =>
    have hf := hSub f (by simp [synthGuardBarriers2D])
    exact (evalBivZPolyReal_sign_invariant_rect f hu01 hv01
      (fun a b ha ha' hb hb' h0 => hno a b ha ha' hb hb' ⟨f, hf, h0⟩)
      hu hu' hv hv' hu2 hu2' hv2 hv2').2.2.2.2.2
  | neZero f =>
    have hf := hSub f (by simp [synthGuardBarriers2D])
    have hs := evalBivZPolyReal_sign_invariant_rect f hu01 hv01
      (fun a b ha ha' hb hb' h0 => hno a b ha ha' hb hb' ⟨f, hf, h0⟩)
      hu hu' hv hv' hu2 hu2' hv2 hv2'
    exact ⟨fun _ => hs.2.1, fun _ => hs.1⟩
  | eqZero f =>
    have hf := hSub f (by simp [synthGuardBarriers2D])
    have hs := evalBivZPolyReal_sign_invariant_rect f hu01 hv01
      (fun a b ha ha' hb hb' h0 => hno a b ha ha' hb hb' ⟨f, hf, h0⟩)
      hu hu' hv hv' hu2 hu2' hv2 hv2'
    exact ⟨fun h => absurd h hs.1, fun h => absurd h hs.2.1⟩
  | and g1 g2 ih1 ih2 =>
    have h1 := ih1 (fun f hf => hSub f (by simp [synthGuardBarriers2D, hf]))
    have h2 := ih2 (fun f hf => hSub f (by simp [synthGuardBarriers2D, hf]))
    exact ⟨fun ⟨a, b⟩ => ⟨h1.mp a, h2.mp b⟩, fun ⟨a, b⟩ => ⟨h1.mpr a, h2.mpr b⟩⟩
  | or g1 g2 ih1 ih2 =>
    have h1 := ih1 (fun f hf => hSub f (by simp [synthGuardBarriers2D, hf]))
    have h2 := ih2 (fun f hf => hSub f (by simp [synthGuardBarriers2D, hf]))
    exact ⟨fun h => h.elim (fun a => Or.inl (h1.mp a)) (fun b => Or.inr (h2.mp b)),
           fun h => h.elim (fun a => Or.inl (h1.mpr a)) (fun b => Or.inr (h2.mpr b))⟩
  | not g ih =>
    have h1 := ih (fun f hf => hSub f (by simp [synthGuardBarriers2D, hf]))
    exact ⟨fun h h2 => h (h1.mpr h2), fun h h1' => h (h1.mp h1')⟩
  | boxValid2D x0 y0 z0 x1 y1 z1 =>
    have hfx := hSub (bivZPolySub x1 x0) (by simp [synthGuardBarriers2D])
    have hfy := hSub (bivZPolySub y1 y0) (by simp [synthGuardBarriers2D])
    have hfz := hSub (bivZPolySub z1 z0) (by simp [synthGuardBarriers2D])
    have hx := (evalBivZPolyReal_sign_invariant_rect (bivZPolySub x1 x0) hu01 hv01
      (fun a b ha ha' hb hb' h0 => hno a b ha ha' hb hb' ⟨_, hfx, h0⟩)
      hu hu' hv hv' hu2 hu2' hv2 hv2').2.2.1
    have hy := (evalBivZPolyReal_sign_invariant_rect (bivZPolySub y1 y0) hu01 hv01
      (fun a b ha ha' hb hb' h0 => hno a b ha ha' hb hb' ⟨_, hfy, h0⟩)
      hu hu' hv hv' hu2 hu2' hv2 hv2').2.2.1
    have hz := (evalBivZPolyReal_sign_invariant_rect (bivZPolySub z1 z0) hu01 hv01
      (fun a b ha ha' hb hb' h0 => hno a b ha ha' hb hb' ⟨_, hfz, h0⟩)
      hu hu' hv hv' hu2 hu2' hv2 hv2').2.2.1
    rw [evalBivZPolyReal_sub, evalBivZPolyReal_sub] at hx hy hz
    simp only [autoGuard2DHolds]
    have hxi : evalBivZPolyReal x0 u v < evalBivZPolyReal x1 u v ↔
        evalBivZPolyReal x0 u' v' < evalBivZPolyReal x1 u' v' := by
      constructor <;> intro h
      · have := hx.mp (by grind); grind
      · have := hx.mpr (by grind); grind
    have hyi : evalBivZPolyReal y0 u v < evalBivZPolyReal y1 u v ↔
        evalBivZPolyReal y0 u' v' < evalBivZPolyReal y1 u' v' := by
      constructor <;> intro h
      · have := hy.mp (by grind); grind
      · have := hy.mpr (by grind); grind
    have hzi : evalBivZPolyReal z0 u v < evalBivZPolyReal z1 u v ↔
        evalBivZPolyReal z0 u' v' < evalBivZPolyReal z1 u' v' := by
      constructor <;> intro h
      · have := hz.mp (by grind); grind
      · have := hz.mpr (by grind); grind
    exact ⟨fun ⟨a, b, c⟩ => ⟨hxi.mp a, hyi.mp b, hzi.mp c⟩,
           fun ⟨a, b, c⟩ => ⟨hxi.mpr a, hyi.mpr b, hzi.mpr c⟩⟩
  | cylValid2D r z0 z1 =>
    have hfr := hSub r (by simp [synthGuardBarriers2D])
    have hfz := hSub (bivZPolySub z1 z0) (by simp [synthGuardBarriers2D])
    have hr := (evalBivZPolyReal_sign_invariant_rect r hu01 hv01
      (fun a b ha ha' hb hb' h0 => hno a b ha ha' hb hb' ⟨_, hfr, h0⟩)
      hu hu' hv hv' hu2 hu2' hv2 hv2').2.2.1
    have hz := (evalBivZPolyReal_sign_invariant_rect (bivZPolySub z1 z0) hu01 hv01
      (fun a b ha ha' hb hb' h0 => hno a b ha ha' hb hb' ⟨_, hfz, h0⟩)
      hu hu' hv hv' hu2 hu2' hv2 hv2').2.2.1
    rw [evalBivZPolyReal_sub, evalBivZPolyReal_sub] at hz
    simp only [autoGuard2DHolds]
    have hzi : evalBivZPolyReal z0 u v < evalBivZPolyReal z1 u v ↔
        evalBivZPolyReal z0 u' v' < evalBivZPolyReal z1 u' v' := by
      constructor <;> intro h
      · have := hz.mp (by grind); grind
      · have := hz.mpr (by grind); grind
    exact ⟨fun ⟨a, b⟩ => ⟨hr.mp a, hzi.mp b⟩, fun ⟨a, b⟩ => ⟨hr.mpr a, hzi.mpr b⟩⟩
  | coneValid2D r0 r1 z0 z1 =>
    have hf0 := hSub r0 (by simp [synthGuardBarriers2D])
    have hf1 := hSub r1 (by simp [synthGuardBarriers2D])
    have hfs := hSub (bivZPolyAdd r0 r1) (by simp [synthGuardBarriers2D])
    have hfz := hSub (bivZPolySub z1 z0) (by simp [synthGuardBarriers2D])
    have h0 := (evalBivZPolyReal_sign_invariant_rect r0 hu01 hv01
      (fun a b ha ha' hb hb' h0 => hno a b ha ha' hb hb' ⟨_, hf0, h0⟩)
      hu hu' hv hv' hu2 hu2' hv2 hv2').2.2.2.2.1
    have h1 := (evalBivZPolyReal_sign_invariant_rect r1 hu01 hv01
      (fun a b ha ha' hb hb' h0 => hno a b ha ha' hb hb' ⟨_, hf1, h0⟩)
      hu hu' hv hv' hu2 hu2' hv2 hv2').2.2.2.2.1
    have hs := (evalBivZPolyReal_sign_invariant_rect (bivZPolyAdd r0 r1) hu01 hv01
      (fun a b ha ha' hb hb' h0 => hno a b ha ha' hb hb' ⟨_, hfs, h0⟩)
      hu hu' hv hv' hu2 hu2' hv2 hv2').2.2.1
    have hz := (evalBivZPolyReal_sign_invariant_rect (bivZPolySub z1 z0) hu01 hv01
      (fun a b ha ha' hb hb' h0 => hno a b ha ha' hb hb' ⟨_, hfz, h0⟩)
      hu hu' hv hv' hu2 hu2' hv2 hv2').2.2.1
    rw [evalBivZPolyReal_add, evalBivZPolyReal_add] at hs
    rw [evalBivZPolyReal_sub, evalBivZPolyReal_sub] at hz
    simp only [autoGuard2DHolds]
    have hzi : evalBivZPolyReal z0 u v < evalBivZPolyReal z1 u v ↔
        evalBivZPolyReal z0 u' v' < evalBivZPolyReal z1 u' v' := by
      constructor <;> intro h
      · have := hz.mp (by grind); grind
      · have := hz.mpr (by grind); grind
    exact ⟨fun ⟨a, b, c, d⟩ => ⟨h0.mp a, h1.mp b, hs.mp c, hzi.mp d⟩,
           fun ⟨a, b, c, d⟩ => ⟨h0.mpr a, h1.mpr b, hs.mpr c, hzi.mpr d⟩⟩
  | sphereValid2D r =>
    have hf := hSub r (by simp [synthGuardBarriers2D])
    exact (evalBivZPolyReal_sign_invariant_rect r hu01 hv01
      (fun a b ha ha' hb hb' h0 => hno a b ha ha' hb hb' ⟨_, hf, h0⟩)
      hu hu' hv hv' hu2 hu2' hv2 hv2').2.2.1
  | torusValid2D majR minR =>
    have hfr := hSub minR (by simp [synthGuardBarriers2D])
    have hfd := hSub (bivZPolySub majR minR) (by simp [synthGuardBarriers2D])
    have hr := (evalBivZPolyReal_sign_invariant_rect minR hu01 hv01
      (fun a b ha ha' hb hb' h0 => hno a b ha ha' hb hb' ⟨_, hfr, h0⟩)
      hu hu' hv hv' hu2 hu2' hv2 hv2').2.2.1
    have hd := (evalBivZPolyReal_sign_invariant_rect (bivZPolySub majR minR) hu01 hv01
      (fun a b ha ha' hb hb' h0 => hno a b ha ha' hb hb' ⟨_, hfd, h0⟩)
      hu hu' hv hv' hu2 hu2' hv2 hv2').2.2.1
    rw [evalBivZPolyReal_sub, evalBivZPolyReal_sub] at hd
    simp only [autoGuard2DHolds]
    have hdi : evalBivZPolyReal minR u v < evalBivZPolyReal majR u v ↔
        evalBivZPolyReal minR u' v' < evalBivZPolyReal majR u' v' := by
      constructor <;> intro h
      · have := hd.mp (by grind); grind
      · have := hd.mpr (by grind); grind
    exact ⟨fun ⟨a, b⟩ => ⟨hr.mp a, hdi.mp b⟩, fun ⟨a, b⟩ => ⟨hr.mpr a, hdi.mpr b⟩⟩
  | circleClearance2D cx1 cy1 r1 cx2 cy2 r2 =>
    let dx := bivZPolySub cx1 cx2
    let dy := bivZPolySub cy1 cy2
    let rs := bivZPolyAdd r1 r2
    let P := bivZPolySub (bivZPolyAdd (bivZPolyMul dx dx) (bivZPolyMul dy dy)) (bivZPolyMul rs rs)
    have hf : P ∈ barriers := hSub P (by simp [synthGuardBarriers2D, P, dx, dy, rs])
    have hP := (evalBivZPolyReal_sign_invariant_rect P hu01 hv01
      (fun a b ha ha' hb hb' h0 => hno a b ha ha' hb hb' ⟨_, hf, h0⟩)
      hu hu' hv hv' hu2 hu2' hv2 hv2').2.2.1
    simp only [P, dx, dy, rs, evalBivZPolyReal_sub, evalBivZPolyReal_add,
      evalBivZPolyReal_mul] at hP
    simp only [autoGuard2DHolds]
    constructor <;> intro h
    · have := hP.mp (by grind); grind
    · have := hP.mpr (by grind); grind

/-- **Unconditional `BarrierOk2D` Soundness of `synthGuardBarriers2D`**. -/
public theorem synthGuardBarriers2D_barrierOk2D
    (g : AutoGuard2D) (prog : CReal → CReal → GExpr GTy.denote .set)
    (hChar : ∀ u v : CReal, ValidAt2D prog u v ↔ autoGuard2DHolds g u v) :
    BarrierOk2D (synthGuardBarriers2D g) prog := by
  intro u0 u1 v0 v1 hu01 hv01 hno u v u' v' hu hu' hv hv' hu2 hu2' hv2 hv2'
  rw [hChar u v, hChar u' v']
  exact synthGuardBarriers2D_invariant g (synthGuardBarriers2D g) (fun _ h => h)
    hu01 hv01 hno hu hu' hv hv' hu2 hu2' hv2 hv2'

/-- **Collins–McCallum Synthesized Discriminant Soundness**: off `synthProjBarriers2D g`,
no synthesized barrier `P ∈ synthGuardBarriers2D g` of `v`-degree `≥ 1` has a double root. -/
public theorem synthProjBarriers2D_no_double_root
    (g : AutoGuard2D) {P : BivZPoly} (hPmem : P ∈ synthGuardBarriers2D g)
    (hPdeg : 2 ≤ P.length) {u : CReal}
    (hNoProj : ¬ PolyZeros (synthProjBarriers2D g) u) :
    ∀ v : CReal, evalBivZPolyReal P u v = (0 : CReal) →
      evalBivZPolyReal (bivZPolyDerivV P) u v ≠ (0 : CReal) := by
  have hDiscMem : bivDiscU P ∈ synthProjBarriers2D g := by
    unfold synthProjBarriers2D bivProjFactors
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨P, hPmem, rfl⟩)
  have hDiscNe : Query.Ref.evalZPolyReal (bivDiscU P) u ≠ (0 : CReal) :=
    fun h0 => hNoProj ⟨bivDiscU P, hDiscMem, h0⟩
  exact biv_no_double_root_of_discU_ne_zero P hPdeg hDiscNe

/-- **Collins–McCallum Synthesized Pairwise Resultant Soundness**: off `synthProjBarriers2D g`,
no two distinct barriers `(P, Q)` (with `Res_v(P, Q) ∈ bivPairwiseResU`) cross at `u`. -/
public theorem synthProjBarriers2D_no_common_root
    (g : AutoGuard2D) {P Q : BivZPoly}
    (hP : P ≠ []) (hQ : Q ≠ []) (hdeg : 1 ≤ (P.length - 1) + (Q.length - 1))
    (hResMem : bivResU P Q ∈ bivPairwiseResU (synthGuardBarriers2D g))
    {u : CReal} (hNoProj : ¬ PolyZeros (synthProjBarriers2D g) u) :
    ∀ v : CReal,
      ¬ (evalBivZPolyReal P u v = (0 : CReal) ∧ evalBivZPolyReal Q u v = (0 : CReal)) := by
  have hMem : bivResU P Q ∈ synthProjBarriers2D g := by
    unfold synthProjBarriers2D bivProjFactors
    simp only [List.mem_append]
    exact Or.inr hResMem
  have hResNe : Query.Ref.evalZPolyReal (bivResU P Q) u ≠ (0 : CReal) :=
    fun h0 => hNoProj ⟨bivResU P Q, hMem, h0⟩
  exact biv_no_common_root_of_resU_ne_zero P Q hP hQ hdeg hResNe

/-- **End-to-End Certified `#validMap2D` Soundness from Synthesized Barriers**:
composes `synthGuardBarriers2D_barrierOk2D` directly with `validMap2DCert_sound`. -/
public theorem synthGuardBarriers2D_cert_sound
    (g : AutoGuard2D) (prog : CReal → CReal → GExpr GTy.denote .set)
    (hChar : ∀ u v : CReal, ValidAt2D prog u v ↔ autoGuard2DHolds g u v)
    (cert : ValidMap2DCert)
    (hCert : cert.Certified (synthGuardBarriers2D g) (synthProjBarriers2D g) prog) :
    ∀ c ∈ cert.allCells, ∀ u v : CReal, c.ContainsOpen u v →
      (ValidAt2D prog u v ↔ c.valid = true) :=
  validMap2DCert_sound (synthGuardBarriers2D g) (synthProjBarriers2D g) prog
    (synthGuardBarriers2D_barrierOk2D g prog hChar) cert hCert

/-! ## 5. Concrete End-to-End Instantiations Over Live `autoBarriers1D` / `autoBarriers2D` -/

/-- Exact kernel evaluation: `autoBarriers1D bracketParamProg` synthesizes `[[-20, 1], [0, 1]]`
with zero manual barrier hints. -/
public theorem bracket_autoBarriers1D_exact :
    (autoBarriers1D bracketParamProg { includeContacts := false }).barriers =
      [[-20, 1], [0, 1]] := by
  decide

/-- **End-to-End `BarrierOk` for `bracketParamProg` Using ONLY Auto-Synthesized Barriers**. -/
public theorem bracket_autoBarriers1D_barrierOk :
    BarrierOk (autoBarriers1D bracketParamProg { includeContacts := false }).barriers
      (bracketParamProg GTy.denote) := by
  rw [bracket_autoBarriers1D_exact]
  apply barrierOk_superset bracket_barrier_ok_via_ivt
  intro f hf
  simp only [bracketValidRange, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
  rcases hf with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Exact kernel evaluation: `autoBarriers1D degDropQuadParamProg` synthesizes BOTH
the discriminant `p - 3` AND the leading-coefficient drop `p - 2` (`[[-3, 1], [-2, 1]]`). -/
public theorem degDropQuad_autoBarriers1D_exact :
    (autoBarriers1D degDropQuadParamProg { includeContacts := false }).barriers =
      [[-3, 1], [-2, 1]] := by
  decide

/-- Exact `AutoGuard1D` specification for `degDropQuadParamProg`:
unique root `x > 0` of `(p - 2) * x^2 - 2 * x + 1 = 0`. -/
@[expose] public def degDropQuadGuard : AutoGuard1D :=
  .quadSolveUnique [-2, 1] [-2] [1] [[[], [1]]]

private theorem degDropQuad_poly_eval (p x : CReal) :
    evalBivZPolyReal [[1], [-2], [-2, 1]] p x =
      (p - CReal.ofRat 2) * (x * x) - (2 : CReal) * x + (1 : CReal) ∧
    evalBivZPolyReal [[], [1]] p x = x := by
  have h1 : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
  have hm2 : CReal.ofRat ((-2 : Int) : Rat) = -CReal.ofRat 2 := by
    rw [Rat.intCast_neg, CReal.ofRat_neg]; rfl
  have h2 : CReal.ofRat 2 = (2 : CReal) := rfl
  constructor
  · simp only [evalBivZPolyReal, Query.Ref.evalZPolyReal, h1, hm2, h2]; grind
  · simp only [evalBivZPolyReal, Query.Ref.evalZPolyReal, h1]; grind

private theorem box01_has_interior {x : CReal} (hx : (0 : CReal) < x) :
    ∃ pt : Pt3, Interior (BoxSet3Real 0 0 0 x (1 : CReal) (1 : CReal)) pt := by
  let xh : CReal := x / (2 : CReal)
  have hcan : (2 : CReal) * (2 : CReal)⁻¹ = (1 : CReal) := CReal.mul_inv_cancel (by grind)
  have hxh_pos : (0 : CReal) < xh := cReal_half_pos hx
  have hxh_add : xh + xh = x := by
    dsimp only [xh]; rw [CReal.div_eq_mul_inv]
    calc
      x * (2 : CReal)⁻¹ + x * (2 : CReal)⁻¹ = x * ((2 : CReal) * (2 : CReal)⁻¹) := by grind
      _ = x := by rw [hcan]; grind
  have hr_ex : ∃ r : CReal, (0 : CReal) < r ∧ r ≤ xh ∧ r ≤ (1 : CReal) / (2 : CReal) :=
    match CReal.le_total xh ((1 : CReal) / (2 : CReal)) with
    | Or.inl h => ⟨xh, hxh_pos, CReal.le_refl xh, h⟩
    | Or.inr h => ⟨(1 : CReal) / (2 : CReal), cReal_half_pos CReal.zero_lt_one, h, CReal.le_refl _⟩
  obtain ⟨r, hr_pos, hr_xh, hr_half⟩ := hr_ex
  have hhalf_add : (1 : CReal) / (2 : CReal) + (1 : CReal) / (2 : CReal) = (1 : CReal) := by
    rw [CReal.div_eq_mul_inv]
    calc
      (1 : CReal) * (2 : CReal)⁻¹ + (1 : CReal) * (2 : CReal)⁻¹
          = (1 : CReal) * ((2 : CReal) * (2 : CReal)⁻¹) := by grind
      _ = (1 : CReal) := by rw [hcan]; grind
  refine ⟨(xh, (1 : CReal) / (2 : CReal), (1 : CReal) / (2 : CReal)), r, hr_pos, fun q hq => ?_⟩
  unfold Ball distSq at hq
  have hdx := CReal.sq_nonneg (xh - q.1)
  have hdy := CReal.sq_nonneg ((1 : CReal) / (2 : CReal) - q.2.1)
  have hdz := CReal.sq_nonneg ((1 : CReal) / (2 : CReal) - q.2.2)
  have sq_bound : ∀ {d : CReal}, d * d < r * r → -r < d ∧ d < r := by
    intro d hd
    constructor
    · apply Classical.byContradiction; intro hle
      have hge : r ≤ -d := by grind
      have hsq := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hge hr_pos.1)
        (CReal.mul_le_mul_of_nonneg_right hge (CReal.le_trans hr_pos.1 hge))
      grind
    · apply Classical.byContradiction; intro hle
      have hge : r ≤ d := by grind
      have hsq := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hge hr_pos.1)
        (CReal.mul_le_mul_of_nonneg_right hge (CReal.le_trans hr_pos.1 hge))
      grind
  have bx := sq_bound (by grind : (xh - q.1) * (xh - q.1) < r * r)
  have by_ := sq_bound (d := (1 : CReal) / (2 : CReal) - q.2.1) (by grind)
  have bz := sq_bound (d := (1 : CReal) / (2 : CReal) - q.2.2) (by grind)
  dsimp only [BoxSet3Real]
  exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

private theorem vecRGet_zero_1 (x : CReal) (h : 0 < 1) :
    vecRGet (k := 1) (x, PUnit.unit) ⟨0, h⟩ = x := rfl

/-- **Exact Algebraic Validity Characterization of `degDropQuadParamProg`**:
valid at `p : CReal` iff `(p - 2) * x^2 - 2 * x + 1 = 0` has a unique positive real root. -/
public theorem degDropQuad_validAt_iff (p : CReal) :
    ValidAt (degDropQuadParamProg GTy.denote) p ↔ autoGuard1DHolds degDropQuadGuard p := by
  unfold ValidAt degDropQuadParamProg degDropQuadGuard
  simp only [wp, letVec1, RealExpr.eval, RealExpr.WellDefined, PolySystem.holds,
    PolySystem.WellDefined, SemiAlgIneq.holds, SemiAlgIneq.WellDefined, PolyExpr.WellDefined,
    PolyTerm.WellDefined, PolyExpr.eval, PolyTerm.eval, monomialEval, polyVar, cRealPow,
    IneqKind.holds, List.mem_cons, List.not_mem_nil, or_false, forall_eq, autoGuard1DHolds]
  have h1 : CReal.ofRat (1 : Rat) = (1 : CReal) := rfl
  have h0 : CReal.ofRat (0 : Rat) = (0 : CReal) := rfl
  have hm2 : CReal.ofRat (-2 : Rat) = (-2 : CReal) := by
    rw [show (-2 : Rat) = -((2 : Rat)) by decide, CReal.ofRat_neg]; rfl
  have h2 : CReal.ofRat (2 : Rat) = (2 : CReal) := rfl
  have hWd : ∀ t : PolyTerm GTy.denote 1,
      t = { coeff := (RealExpr.var p).sub (RealExpr.rat 2),
            exps := [(⟨0, Nat.zero_lt_succ 0⟩, 2)] } ∨
      t = { coeff := RealExpr.rat (-2), exps := [(⟨0, Nat.zero_lt_succ 0⟩, 1)] } ∨
      t = { coeff := RealExpr.rat 1, exps := [] } → t.coeff.WellDefined := by
    rintro t (rfl | rfl | rfl) <;> simp [RealExpr.WellDefined]
  constructor
  · rintro ⟨⟨x, ⟨⟩⟩, ⟨_, hEq, _, hPos⟩, hUniq, _⟩
    rw [vecRGet_zero_1] at hEq hPos
    refine ⟨x, ⟨?_, ?_⟩, ?_⟩
    · rw [(degDropQuad_poly_eval p x).1]; rw [h1, hm2, h2] at hEq; grind
    · rw [(degDropQuad_poly_eval p x).2]; rw [h1] at hPos; grind
    · intro y ⟨hyEq, hyPos⟩
      rw [(degDropQuad_poly_eval p y).1] at hyEq
      rw [(degDropQuad_poly_eval p y).2] at hyPos
      have heq := hUniq (y, PUnit.unit) ⟨⟨hWd, trivial⟩, ?_, trivial, ?_⟩
      · exact congrArg Prod.fst heq
      · rw [vecRGet_zero_1, h1, hm2, h2]; grind
      · rw [vecRGet_zero_1, h1]; grind
  · rintro ⟨x, ⟨hxEq, hxPos⟩, hUniq⟩
    rw [(degDropQuad_poly_eval p x).1] at hxEq
    rw [(degDropQuad_poly_eval p x).2] at hxPos
    refine ⟨(x, PUnit.unit), ⟨⟨hWd, trivial⟩, ?_, trivial, ?_⟩, ?_,
      trivial, trivial, trivial, trivial, trivial, trivial, ?_, ?_, ?_, ?_⟩
    · rw [vecRGet_zero_1, h1, hm2, h2]; grind
    · rw [vecRGet_zero_1, h1]; grind
    · rintro ⟨y, ⟨⟩⟩ ⟨_, hyEq, _, hyPos⟩
      rw [vecRGet_zero_1] at hyEq hyPos
      have hyEq' : evalBivZPolyReal [[1], [-2], [-2, 1]] p y = (0 : CReal) := by
        rw [(degDropQuad_poly_eval p y).1]; rw [h1, hm2, h2] at hyEq; grind
      have hyPos' : (0 : CReal) < evalBivZPolyReal [[], [1]] p y := by
        rw [(degDropQuad_poly_eval p y).2]; rw [h1] at hyPos; grind
      have hyx := hUniq y ⟨hyEq', hyPos'⟩
      subst hyx; rfl
    · rw [h0]; exact hxPos
    · rw [h0, h1]; exact CReal.zero_lt_one
    · rw [h0, h1]; exact CReal.zero_lt_one
    · rw [h0, h1]; exact box01_has_interior hxPos

/-- **End-to-End `BarrierOk` for `degDropQuadParamProg` Using ONLY Auto-Synthesized Barriers**
(`autoBarriers1D` catches BOTH `p - 2` (`ldcf`) and `p - 3` (`disc`)!). -/
public theorem degDropQuad_autoBarriers1D_barrierOk :
    BarrierOk (autoBarriers1D degDropQuadParamProg { includeContacts := false }).barriers
      (degDropQuadParamProg GTy.denote) := by
  have hSynth : BarrierOk (synthGuardBarriers1D degDropQuadGuard)
      (degDropQuadParamProg GTy.denote) :=
    synthGuardBarriers1D_barrierOk degDropQuadGuard (degDropQuadParamProg GTy.denote)
      (by intro G hG; simp at hG; subst hG; decide)
      degDropQuad_validAt_iff
  rw [degDropQuad_autoBarriers1D_exact]
  apply barrierOk_of_polyZeros_imp hSynth
  intro x ⟨f, hf, hfx⟩
  have hEval : synthGuardBarriers1D degDropQuadGuard = [[-2, 1], [12, -4], [1]] := by decide
  rw [hEval] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact ⟨[-2, 1], by simp, hfx⟩
  · refine ⟨[-3, 1], by simp, ?_⟩
    have hsc : [12, -4] = zPolyScale (-4) [-3, 1] := by decide
    rw [hsc] at hfx
    exact (evalZPolyReal_scale_eq_zero_iff (-4) (by decide) [-3, 1] x).mp hfx
  · have h1 : Query.Ref.evalZPolyReal [1] x = (1 : CReal) := queryEvalZPolyReal_one x
    rw [h1] at hfx
    exact absurd hfx CReal.one_ne_zero

/-- **Formal Counterexample: Hand-Written Discriminant-Only Barrier List Is UNSOUND** on
`degDropQuadParamProg` (`p = 1` is valid with unique root `x = √2 - 1 > 0`, while `p = 5/2`
fails closed with TWO positive roots `2 - √2` and `2 + √2`, yet `p - 3 ≠ 0` everywhere on
`[1, 5/2]`!). -/
public theorem degDropQuad_manual_disc_only_unsound :
    ¬ BarrierOk [[-3, 1]] (degDropQuadParamProg GTy.denote) := by
  intro hB
  have hlt : CReal.ofRat (1 : Rat) < CReal.ofRat (5 / 2 : Rat) :=
    (CReal.ofRat_lt_iff _ _).mpr (by grind)
  have hNoZero : ∀ x : CReal, CReal.ofRat (1 : Rat) ≤ x → x ≤ CReal.ofRat (5 / 2 : Rat) →
      ¬ PolyZeros [[-3, 1]] x := by
    intro x _ hx2 ⟨f, hf, hfx⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf
    have h1 : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
    have hm3 : CReal.ofRat ((-3 : Int) : Rat) = -CReal.ofRat 3 := by
      rw [Rat.intCast_neg, CReal.ofRat_neg]; rfl
    simp only [Query.Ref.evalZPolyReal, h1, hm3] at hfx
    have hlt3 : CReal.ofRat (5 / 2 : Rat) < CReal.ofRat (3 : Rat) :=
      (CReal.ofRat_lt_iff _ _).mpr (by grind)
    grind
  have hIff := hB (CReal.ofRat (1 : Rat)) (CReal.ofRat (5 / 2 : Rat)) hlt hNoZero
  rw [degDropQuad_validAt_iff, degDropQuad_validAt_iff] at hIff
  have h2pos : (0 : CReal) ≤ CReal.ofRat (2 : Rat) := (CReal.ofRat_le_iff 0 2).mpr (by decide)
  let s2 : CReal := cSqrt (CReal.ofRat 2)
  have hs2_sq : s2 * s2 = (2 : CReal) := cSqrt_mul_self h2pos
  have hs2_nn : (0 : CReal) ≤ s2 := cSqrt_nonneg _
  have hs2_gt1 : (1 : CReal) < s2 := by
    apply Classical.byContradiction; intro hle
    have hle' : s2 ≤ (1 : CReal) := by grind
    have hsq := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle' hs2_nn)
      (CReal.mul_le_mul_of_nonneg_right hle' CReal.zero_lt_one.1)
    grind
  have hs2_lt2 : s2 < (2 : CReal) := by
    apply Classical.byContradiction; intro hge
    have hge' : (2 : CReal) ≤ s2 := by grind
    have hsq := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hge' (by grind : (0 : CReal) ≤ 2))
      (CReal.mul_le_mul_of_nonneg_right hge' (CReal.le_trans (by grind : (0 : CReal) ≤ 2) hge'))
    grind
  have hValid1 : autoGuard1DHolds degDropQuadGuard (CReal.ofRat 1) := by
    simp only [degDropQuadGuard, autoGuard1DHolds, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq]
    refine ⟨s2 - (1 : CReal), ⟨?_, ?_⟩, ?_⟩
    · rw [(degDropQuad_poly_eval _ _).1]
      have h1r : CReal.ofRat (1 : Rat) = (1 : CReal) := rfl
      have h2r : CReal.ofRat (2 : Rat) = (2 : CReal) := rfl
      rw [h1r, h2r]; grind
    · rw [(degDropQuad_poly_eval _ _).2]; grind
    · intro y ⟨hyEq, hyPos⟩
      rw [(degDropQuad_poly_eval _ _).1] at hyEq
      rw [(degDropQuad_poly_eval _ _).2] at hyPos
      have h1r : CReal.ofRat (1 : Rat) = (1 : CReal) := rfl
      have h2r : CReal.ofRat (2 : Rat) = (2 : CReal) := rfl
      rw [h1r, h2r] at hyEq
      have hfac : ((y + (1 : CReal)) - s2) * ((y + (1 : CReal)) + s2) = (0 : CReal) := by grind
      rcases CReal.mul_eq_zero_iff.mp hfac with hm | hp
      · grind
      · grind
  have hValid52 : autoGuard1DHolds degDropQuadGuard (CReal.ofRat (5 / 2 : Rat)) := hIff.mp hValid1
  simp only [degDropQuadGuard, autoGuard1DHolds, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq] at hValid52
  obtain ⟨_, _, hUniq⟩ := hValid52
  have h52 : CReal.ofRat (5 / 2 : Rat) - CReal.ofRat (2 : Rat) = CReal.ofRat (1 / 2 : Rat) := by
    rw [← CReal.ofRat_sub]; congr 1; grind
  have h2half : CReal.ofRat (1 / 2 : Rat) * (2 : CReal) = (1 : CReal) := by
    have h2r : (2 : CReal) = CReal.ofRat (2 : Rat) := rfl
    have hq : (1 / 2 : Rat) * (2 : Rat) = (1 : Rat) := by grind
    rw [h2r, ← CReal.ofRat_mul, hq]; rfl
  have hr1 : evalBivZPolyReal [[1], [-2], [-2, 1]]
      (CReal.ofRat (5 / 2 : Rat)) ((2 : CReal) - s2) = 0 ∧
      (0 : CReal) < evalBivZPolyReal [[], [1]] (CReal.ofRat (5 / 2 : Rat)) ((2 : CReal) - s2) := by
    rw [(degDropQuad_poly_eval _ _).1, (degDropQuad_poly_eval _ _).2, h52]
    refine ⟨?_, by grind⟩
    have hexp : ((2 : CReal) - s2) * ((2 : CReal) - s2) = (6 : CReal) - (4 : CReal) * s2 := by grind
    rw [hexp]
    have hcalc : CReal.ofRat (1 / 2 : Rat) * ((6 : CReal) - (4 : CReal) * s2) =
        (3 : CReal) - (2 : CReal) * s2 := by
      calc
        CReal.ofRat (1 / 2 : Rat) * ((6 : CReal) - (4 : CReal) * s2)
            = (CReal.ofRat (1 / 2 : Rat) * (2 : CReal)) *
                ((3 : CReal) - (2 : CReal) * s2) := by grind
        _ = (3 : CReal) - (2 : CReal) * s2 := by rw [h2half, CReal.one_mul]
    rw [hcalc]; grind
  have hr2 : evalBivZPolyReal [[1], [-2], [-2, 1]]
      (CReal.ofRat (5 / 2 : Rat)) ((2 : CReal) + s2) = 0 ∧
      (0 : CReal) < evalBivZPolyReal [[], [1]] (CReal.ofRat (5 / 2 : Rat)) ((2 : CReal) + s2) := by
    rw [(degDropQuad_poly_eval _ _).1, (degDropQuad_poly_eval _ _).2, h52]
    refine ⟨?_, by grind⟩
    have hexp : ((2 : CReal) + s2) * ((2 : CReal) + s2) = (6 : CReal) + (4 : CReal) * s2 := by grind
    rw [hexp]
    have hcalc : CReal.ofRat (1 / 2 : Rat) * ((6 : CReal) + (4 : CReal) * s2) =
        (3 : CReal) + (2 : CReal) * s2 := by
      calc
        CReal.ofRat (1 / 2 : Rat) * ((6 : CReal) + (4 : CReal) * s2)
            = (CReal.ofRat (1 / 2 : Rat) * (2 : CReal)) *
                ((3 : CReal) + (2 : CReal) * s2) := by grind
        _ = (3 : CReal) + (2 : CReal) * s2 := by rw [h2half, CReal.one_mul]
    rw [hcalc]; grind
  have heq1 := hUniq ((2 : CReal) - s2) hr1
  have heq2 := hUniq ((2 : CReal) + s2) hr2
  grind

/-- Exact kernel evaluation: `autoBarriers2D pocket2DParamProgRef` synthesizes the exact
bivariate barriers `[v, v - u, v + u - 20]` with zero manual hints. -/
public theorem pocket2D_autoBarriers2D_exact :
    (autoBarriers2D pocket2DParamProgRef { includeContacts := false }).barriers =
      [[[], [1]], [[0, -1], [1]], [[-20, 1], [1]]] := by
  decide

/-- Exact kernel evaluation: `autoBarriers2D pocket2DParamProgRef` synthesizes the exact
Collins–McCallum 1D `u`-projection `[u - 20, u - 10, u]` with zero manual hints. -/
public theorem pocket2D_autoBarriers2D_proj_exact :
    (autoBarriers2D pocket2DParamProgRef { includeContacts := false }).projBarriers =
      [[-20, 1], [-10, 1], [0, 1]] := by
  decide

/-- **End-to-End `BarrierOk2D` for `pocket2DParamProgRef` Using ONLY Auto-Synthesized 2D Barriers**
(composing directly with `ValidMap2DProofs.pocket2D_barrierOk2D`). -/
public theorem pocket2D_autoBarriers2D_barrierOk2D :
    BarrierOk2D (autoBarriers2D pocket2DParamProgRef { includeContacts := false }).barriers
      (pocket2DParamProgRef GTy.denote) := by
  rw [pocket2D_autoBarriers2D_exact]
  apply barrierOk2D_of_bivPolyZeros_imp pocket2D_barrierOk2D
  intro u v ⟨f, hf, h0⟩
  simp only [pocket2DBarriers, List.mem_cons, List.not_mem_nil, or_false] at hf
  have h1 : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
  have hm1 : CReal.ofRat ((-1 : Int) : Rat) = (-1 : CReal) := by
    rw [Rat.intCast_neg, CReal.ofRat_neg]; rfl
  have h0r : CReal.ofRat ((0 : Int) : Rat) = (0 : CReal) := rfl
  have hm20 : CReal.ofRat ((-20 : Int) : Rat) = -CReal.ofRat 20 := by
    rw [Rat.intCast_neg, CReal.ofRat_neg]; rfl
  have h20 : CReal.ofRat ((20 : Int) : Rat) = CReal.ofRat 20 := rfl
  rcases hf with rfl | rfl | rfl
  · exact ⟨[[], [1]], by simp, h0⟩
  · refine ⟨[[0, -1], [1]], by simp, ?_⟩
    simp only [evalBivZPolyReal, Query.Ref.evalZPolyReal, h0r, h1, hm1] at h0 ⊢
    grind
  · refine ⟨[[-20, 1], [1]], by simp, ?_⟩
    simp only [evalBivZPolyReal, Query.Ref.evalZPolyReal, h20, hm20, h1, hm1] at h0 ⊢
    grind

/-! ## 5b. Tier-A Completeness & `Set3` Soundness (`AutoBarrier` + Track 2 Curved Flange) -/

/-- **1D AutoBarrier Well-Posedness Invariance Theorem**: for the explicit `synthGuardBarriers1D`
combinator given `hChar`, whenever every barrier in `synthGuardBarriers1D g` is nonzero across
`[u, v]` (`u ≤ v`), both `autoGuard1DHolds g` and `ValidAt prog` (existence of a valid 3D `Set3`
solid with non-empty interior — NOT 3D homeomorphism / shell-count invariance) are invariant
across every parameter pair `p, q ∈ [u, v]`. -/
public theorem autoBarrier_nonzero_implies_topologically_invariant
    (g : AutoGuard1D) (prog : CReal → GExpr GTy.denote .set)
    (hWf : autoGuard1DWf g)
    (hChar : ∀ p : CReal, ValidAt prog p ↔ autoGuard1DHolds g p)
    {u v : CReal} (_huv : u ≤ v)
    (hno : ∀ x : CReal, u ≤ x → x ≤ v → ¬ PolyZeros (synthGuardBarriers1D g) x)
    {p q : CReal} (hup : u ≤ p) (hpv : p ≤ v) (huq : u ≤ q) (hqv : q ≤ v) :
    ValidAt prog p ↔ ValidAt prog q := by
  have hB := synthGuardBarriers1D_barrierOk g prog hWf hChar
  have hStep : ∀ {a b : CReal}, u ≤ a → a ≤ v → u ≤ b → b ≤ v → a ≤ b →
      (ValidAt prog a ↔ ValidAt prog b) := by
    intro a b hua hav hub hbv hab
    by_cases heq : a = b
    · rw [heq]
    · exact hB a b ⟨hab, heq⟩ fun x hax hxb =>
        hno x (CReal.le_trans hua hax) (CReal.le_trans hxb hbv)
  rcases CReal.le_total p q with hle | hge
  · exact hStep hup hpv huq hqv hle
  · exact (hStep huq hqv hup hpv hge).symm

/-- **2D AutoBarrier Well-Posedness Invariance Theorem**: for the explicit `synthGuardBarriers2D`
combinator given `hChar`, whenever every bivariate barrier in `synthGuardBarriers2D g` is nonzero
across `[u0, u1] × [v0, v1]`, `ValidAt2D prog` (valid 3D `Set3` solid with non-empty interior —
NOT 3D homeomorphism / shell-count invariance) is invariant across every `(u, v), (u', v')` in
the box. -/
public theorem autoBarrier2D_nonzero_implies_topologically_invariant
    (g : AutoGuard2D) (prog : CReal → CReal → GExpr GTy.denote .set)
    (hChar : ∀ u v : CReal, ValidAt2D prog u v ↔ autoGuard2DHolds g u v)
    {u0 u1 v0 v1 : CReal} (hu01 : u0 ≤ u1) (hv01 : v0 ≤ v1)
    (hno : ∀ u v : CReal, u0 ≤ u → u ≤ u1 → v0 ≤ v → v ≤ v1 →
      ¬ BivPolyZeros (synthGuardBarriers2D g) u v)
    {u v u' v' : CReal}
    (hu : u0 ≤ u) (hu' : u ≤ u1) (hv : v0 ≤ v) (hv' : v ≤ v1)
    (hu2 : u0 ≤ u') (hu2' : u' ≤ u1) (hv2 : v0 ≤ v') (hv2' : v' ≤ v1) :
    ValidAt2D prog u v ↔ ValidAt2D prog u' v' :=
  synthGuardBarriers2D_barrierOk2D g prog hChar u0 u1 v0 v1 hu01 hv01 hno
    u v u' v' hu hu' hv hv' hu2 hu2' hv2 hv2'

/-- **End-to-End 2D `Set3` AutoBarrier Soundness**: given `hChar` for `synthGuardBarriers2D g`,
if every barrier in `synthGuardBarriers2D g` is nonzero on `[u0, u1] × [v0, v1]` and a sample
`(uS, vS)` in the box satisfies `ValidAt2D prog uS vS` (non-empty 3D interior), then EVERY
`(u, v) ∈ [u0, u1] × [v0, v1]` satisfies `ValidAt2D prog u v` (well-posedness & non-empty 3D
interior invariance, not 3D homeomorphism). -/
public theorem autoBarrier_sound_set3
    (g : AutoGuard2D) (prog : CReal → CReal → GExpr GTy.denote .set)
    (hChar : ∀ u v : CReal, ValidAt2D prog u v ↔ autoGuard2DHolds g u v)
    {u0 u1 v0 v1 uS vS : CReal} (hu01 : u0 ≤ u1) (hv01 : v0 ≤ v1)
    (hno : ∀ u v : CReal, u0 ≤ u → u ≤ u1 → v0 ≤ v → v ≤ v1 →
      ¬ BivPolyZeros (synthGuardBarriers2D g) u v)
    (huS : u0 ≤ uS) (huS' : uS ≤ u1) (hvS : v0 ≤ vS) (hvS' : vS ≤ v1)
    (hSamp : wp (prog uS vS) (fun S => ∃ pt : Pt3, Interior S pt)) :
    ∀ u v : CReal, u0 ≤ u → u ≤ u1 → v0 ≤ v → v ≤ v1 →
      wp (prog u v) (fun S => ∃ pt : Pt3, Interior S pt) := by
  intro u v hu hu' hv hv'
  exact (autoBarrier2D_nonzero_implies_topologically_invariant g prog hChar
    hu01 hv01 hno hu hu' hv hv' huS huS' hvS hvS').mpr hSamp

/-- **End-to-End 1D `Set3` AutoBarrier Soundness**: given `hChar` for `synthGuardBarriers1D g`,
if every barrier in `synthGuardBarriers1D g` is nonzero on `[u, v]` and sample `pS ∈ [u, v]`
satisfies `ValidAt prog pS` (non-empty 3D interior), then EVERY `p ∈ [u, v]` satisfies
`ValidAt prog p` (well-posedness & non-empty 3D interior invariance, not 3D homeomorphism). -/
public theorem autoBarrier1D_sound_set3
    (g : AutoGuard1D) (prog : CReal → GExpr GTy.denote .set)
    (hWf : autoGuard1DWf g)
    (hChar : ∀ p : CReal, ValidAt prog p ↔ autoGuard1DHolds g p)
    {u v pS : CReal} (huv : u ≤ v)
    (hno : ∀ x : CReal, u ≤ x → x ≤ v → ¬ PolyZeros (synthGuardBarriers1D g) x)
    (hupS : u ≤ pS) (hpSv : pS ≤ v)
    (hSamp : wp (prog pS) (fun S => ∃ pt : Pt3, Interior S pt)) :
    ∀ p : CReal, u ≤ p → p ≤ v →
      wp (prog p) (fun S => ∃ pt : Pt3, Interior S pt) := by
  intro p hup hpv
  exact (autoBarrier_nonzero_implies_topologically_invariant g prog hWf hChar
    huv hno hup hpv hupS hpSv).mpr hSamp

private theorem creal_mul_pos_ab {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  have h := CReal.mul_lt_mul_of_pos_left hb ha
  rwa [CReal.mul_zero] at h

private theorem sq_lt_sq_of_pos_lt_ab {a b : CReal} (ha : (0 : CReal) < a) (hab : a < b) :
    a * a < b * b := by
  have hb : (0 : CReal) < b := by grind
  have h1 : a * a < a * b := CReal.mul_lt_mul_of_pos_left hab ha
  have h2 : a * b < b * b := CReal.mul_lt_mul_of_pos_right hab hb
  grind

private theorem sq_lt_sq_of_nonneg_lt_ab {a b : CReal} (ha : (0 : CReal) ≤ a) (hab : a < b) :
    a * a < b * b := by
  by_cases ha0 : a = (0 : CReal)
  · subst ha0
    have hmul : (0 : CReal) < b * b := creal_mul_pos_ab hab hab
    rw [CReal.zero_mul]; exact hmul
  · exact sq_lt_sq_of_pos_lt_ab ⟨ha, Ne.symm ha0⟩ hab

private theorem sq_lt_sq_bounds_ab {x r : CReal} (hr : (0 : CReal) < r) (h : x * x < r * r) :
    -r < x ∧ x < r := by
  constructor
  · apply Classical.byContradiction; intro hle
    have hge : r ≤ -x := by grind
    have hsq : r * r ≤ (-x) * (-x) :=
      CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hge hr.1)
        (CReal.mul_le_mul_of_nonneg_right hge (CReal.le_trans hr.1 hge))
    grind
  · apply Classical.byContradiction; intro hle
    have hge : r ≤ x := by grind
    have hsq : r * r ≤ x * x :=
      CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hge hr.1)
        (CReal.mul_le_mul_of_nonneg_right hge (CReal.le_trans hr.1 hge))
    grind

private theorem ball_coord_diff_ab {p q : Pt3} {r : CReal}
    (hr : (0 : CReal) < r) (hq : Ball p r q) :
    (-r < p.1 - q.1 ∧ p.1 - q.1 < r) ∧
    (-r < p.2.1 - q.2.1 ∧ p.2.1 - q.2.1 < r) ∧
    (-r < p.2.2 - q.2.2 ∧ p.2.2 - q.2.2 < r) := by
  unfold Ball distSq at hq
  have hx := CReal.sq_nonneg (p.1 - q.1)
  have hy := CReal.sq_nonneg (p.2.1 - q.2.1)
  have hz := CReal.sq_nonneg (p.2.2 - q.2.2)
  exact ⟨sq_lt_sq_bounds_ab hr (by grind),
         sq_lt_sq_bounds_ab hr (by grind),
         sq_lt_sq_bounds_ab hr (by grind)⟩

private theorem box_union_has_interior_ab {x0 x1 : CReal} (hx : x0 < x1) :
    ∀ {T : Set3}, ∃ pt : Pt3, Interior (RegUnion (BoxSet3Real x0 0 0 x1 (CReal.ofRat 10)
      (CReal.ofRat 10)) T) pt := by
  intro T
  let xm : CReal := (x0 + x1) / (2 : CReal)
  have hcan : (2 : CReal) * (2 : CReal)⁻¹ = (1 : CReal) := CReal.mul_inv_cancel (by grind)
  have hhalf_pos : (0 : CReal) < (x1 - x0) / (2 : CReal) := cReal_half_pos (by grind)
  have hxm_lo : x0 < xm := by
    dsimp only [xm]; rw [CReal.div_eq_mul_inv] at hhalf_pos ⊢
    have hcalc : (x0 + x1) * (2 : CReal)⁻¹ - x0 = (x1 - x0) * (2 : CReal)⁻¹ := by
      calc
        (x0 + x1) * (2 : CReal)⁻¹ - x0
            = (x0 + x1) * (2 : CReal)⁻¹ - x0 * ((2 : CReal) * (2 : CReal)⁻¹) := by
                rw [hcan]; grind
        _ = (x1 - x0) * (2 : CReal)⁻¹ := by grind
    grind
  have hxm_hi : xm < x1 := by
    dsimp only [xm]; rw [CReal.div_eq_mul_inv] at hhalf_pos ⊢
    have hcalc : x1 - (x0 + x1) * (2 : CReal)⁻¹ = (x1 - x0) * (2 : CReal)⁻¹ := by
      calc
        x1 - (x0 + x1) * (2 : CReal)⁻¹
            = x1 * ((2 : CReal) * (2 : CReal)⁻¹) - (x0 + x1) * (2 : CReal)⁻¹ := by
                rw [hcan]; grind
        _ = (x1 - x0) * (2 : CReal)⁻¹ := by grind
    grind
  have hr_ex : ∃ r : CReal, (0 : CReal) < r ∧ r ≤ xm - x0 ∧ r ≤ x1 - xm ∧ r ≤ (1 : CReal) := by
    let d1 := xm - x0
    let d2 := x1 - xm
    have hd1 : (0 : CReal) < d1 := by grind
    have hd2 : (0 : CReal) < d2 := by grind
    rcases CReal.le_total d1 d2 with h12 | h21
    · rcases CReal.le_total d1 1 with h1 | h1
      · exact ⟨d1, hd1, CReal.le_refl d1, h12, h1⟩
      · exact ⟨1, CReal.zero_lt_one, h1, CReal.le_trans h1 h12, CReal.le_refl 1⟩
    · rcases CReal.le_total d2 1 with h2 | h2
      · exact ⟨d2, hd2, h21, CReal.le_refl d2, h2⟩
      · exact ⟨1, CReal.zero_lt_one, CReal.le_trans h2 h21, h2, CReal.le_refl 1⟩
  obtain ⟨r, hr_pos, hr_lo, hr_hi, hr_1⟩ := hr_ex
  refine ⟨(xm, CReal.ofRat 5, CReal.ofRat 5), r, hr_pos, fun q hq => ?_⟩
  obtain ⟨δ, hδ, hsub⟩ := cReal_ball_sub_ball hr_pos hq
  intro rad hrad
  refine ⟨q, cReal_ball_self hrad, δ, hδ, fun w hw => Or.inl ?_⟩
  rcases ball_coord_diff_ab hr_pos (hsub w hw) with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩
  dsimp only [BoxSet3Real]
  exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- Live kernel synthesis: `autoBarriers1D torusClearanceParamProg` discovers exact
torus-shaft clearance barriers `[p - 10, p - 7, p]`. -/
public theorem torusClearance_autoBarriers1D_exact :
    (autoBarriers1D torusClearanceParamProg { includeContacts := false }).barriers =
      [[-10, 1], [-7, 1], [0, 1]] := by
  decide

/-- Exact algebraic validity characterization of `torusClearanceParamProg` against
`AutoGuard1D.torusCylClearance`. -/
public theorem torusClearance_validAt_iff (p : CReal) :
    ValidAt (torusClearanceParamProg GTy.denote) p ↔ autoGuard1DHolds torusClearanceGuard p := by
  unfold ValidAt torusClearanceParamProg torusClearanceGuard
  simp only [Query.Ref.wp, RealExpr.eval, RealExpr.WellDefined, CReal.ofRat_zero,
    autoGuard1DHolds, Query.Ref.evalZPolyReal]
  have h0 : CReal.ofRat ((0 : Int) : Rat) = (0 : CReal) := rfl
  have h1 : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
  have h3 : CReal.ofRat ((3 : Int) : Rat) = CReal.ofRat 3 := rfl
  have h10 : CReal.ofRat ((10 : Int) : Rat) = CReal.ofRat 10 := rfl
  have h3pos : (0 : CReal) < CReal.ofRat 3 := (CReal.ofRat_lt_iff 0 3).mpr (by decide)
  have h10pos : (0 : CReal) < CReal.ofRat 10 := (CReal.ofRat_lt_iff 0 10).mpr (by decide)
  rw [h0, h1, h3, h10]
  constructor
  · rintro ⟨_, _, _, _, _, _, hp0, _, _, _, _, _, _, _, _, hp10, _, _,
            _, _, _, _, _, _, hp3, _, _, _⟩
    exact ⟨by grind, by grind, by grind, by grind⟩
  · rintro ⟨hp0, _, hp10, hp3⟩
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, by grind, h10pos, h10pos,
           trivial, trivial, trivial, trivial, trivial, trivial, by grind, h10pos, h10pos,
           ⟨trivial, trivial⟩, trivial, trivial, trivial, trivial, trivial,
           by grind, h10pos, h10pos, box_union_has_interior_ab (by grind)⟩

/-- **End-to-End `BarrierOk` for `torusClearanceParamProg` Using Auto-Synthesized Barriers**. -/
public theorem torusClearance_autoBarriers1D_barrierOk :
    BarrierOk (autoBarriers1D torusClearanceParamProg { includeContacts := false }).barriers
      (torusClearanceParamProg GTy.denote) := by
  have hSynth : BarrierOk (synthGuardBarriers1D torusClearanceGuard)
      (torusClearanceParamProg GTy.denote) :=
    synthGuardBarriers1D_barrierOk torusClearanceGuard (torusClearanceParamProg GTy.denote)
      trivial torusClearance_validAt_iff
  rw [torusClearance_autoBarriers1D_exact]
  apply barrierOk_of_polyZeros_imp hSynth
  intro x ⟨f, hf, hfx⟩
  have hEval : synthGuardBarriers1D torusClearanceGuard = [[0, 1], [3], [10, -1], [7, -1]] := by
    decide
  rw [hEval] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨[0, 1], by simp, hfx⟩
  · have h3 : Query.Ref.evalZPolyReal [3] x = CReal.ofRat 3 := by
      simp only [Query.Ref.evalZPolyReal]; grind
    rw [h3] at hfx
    have h3ne : (0 : CReal) < CReal.ofRat 3 := (CReal.ofRat_lt_iff 0 3).mpr (by decide)
    exact absurd hfx h3ne.2.symm
  · refine ⟨[-10, 1], by simp, ?_⟩
    have hsc : [10, -1] = zPolyScale (-1) [-10, 1] := by decide
    rw [hsc] at hfx
    exact (evalZPolyReal_scale_eq_zero_iff (-1) (by decide) [-10, 1] x).mp hfx
  · refine ⟨[-7, 1], by simp, ?_⟩
    have hsc : [7, -1] = zPolyScale (-1) [-7, 1] := by decide
    rw [hsc] at hfx
    exact (evalZPolyReal_scale_eq_zero_iff (-1) (by decide) [-7, 1] x).mp hfx

/-- Live kernel synthesis on `flangeParamProg`: automatic contact + discriminant elimination
synthesizes BOTH the exact deg-4 bolt-hole collision barrier `2p^4 - 20p^2 + 5` AND the
inner-bore / outer-wall collision barriers `2p - 25` and `2p - 55`. -/
public theorem flange_autoBarriers1D_bolt_collision_exact :
    [5, 0, -20, 0, 2] ∈ (autoBarriers1D flangeParamProg { includeContacts := true }).barriers ∧
    [-25, 2] ∈ (autoBarriers1D flangeParamProg { includeContacts := true }).barriers ∧
    [-55, 2] ∈ (autoBarriers1D flangeParamProg { includeContacts := true }).barriers := by
  decide +kernel

/-- Live kernel synthesis on `tripodBossParamProg`: automatic elimination synthesizes the exact
algebraic base-plate clearance barrier `p^2 + 8p - 112` (`8√2 - 4`), coaxial pillar barrier
`p - 3`, and bore clearance barrier `2p - 3`. -/
public theorem tripodBoss_autoBarriers1D_clearance_exact :
    [-112, 8, 1] ∈ (autoBarriers1D tripodBossParamProg { includeContacts := true }).barriers ∧
    [-3, 1] ∈ (autoBarriers1D tripodBossParamProg { includeContacts := true }).barriers ∧
    [-3, 2] ∈ (autoBarriers1D tripodBossParamProg { includeContacts := true }).barriers := by
  decide +kernel

/-- Live kernel synthesis on Track 2 `flange2DParamProg`: discovers exact curved circle + 2-line
2D barriers `[v - 4, v - u + 4, u^2 + v^2 - 625]`. -/
public theorem flange2D_autoBarriers2D_exact :
    (autoBarriers2D flange2DParamProg { includeContacts := false }).barriers =
      [[[-4], [1]], [[4, -1], [1]], [[-625, 0, 1], [], [1]]] := by
  decide

/-- Live kernel synthesis on Track 2 `flange2DParamProg`: discovers the exact Collins–McCallum
1D `u`-projection `[u - 25, u - 8, u + 25, 2u^2 - 8u - 609, u^2 - 609]`. -/
public theorem flange2D_autoBarriers2D_proj_exact :
    (autoBarriers2D flange2DParamProg { includeContacts := false }).projBarriers =
      [[-25, 1], [-8, 1], [25, 1], [-609, -8, 2], [-609, 0, 1]] := by
  decide +kernel

/-- Exact algebraic 2D validity domain of curved bolt-flange `flange2DParamProg`:
valid iff `4 < v ∧ v + 4 < u ∧ u^2 + v^2 < 625`. -/
public theorem flange2D_validDomain_iff (u v : CReal) :
    ValidAt2D (flange2DParamProg GTy.denote) u v ↔
      (CReal.ofRat 4 < v ∧ v + CReal.ofRat 4 < u ∧ u * u + v * v < CReal.ofRat 625) := by
  unfold ValidAt2D flange2DParamProg
  simp only [Query.Ref.wp, RealExpr.eval, RealExpr.WellDefined, CReal.ofRat_zero]
  constructor
  · rintro ⟨_, _, _, _, _, _, hv4, _, _, _, _, _, _, _, _, hvu4, _, _,
            _, _, _, _, _, _, huv625, _, _, _⟩
    exact ⟨hv4, hvu4, huv625⟩
  · rintro ⟨hv4, hvu4, huv625⟩
    have h10 : (0 : CReal) < CReal.ofRat 10 := (CReal.ofRat_lt_iff 0 10).mpr (by decide)
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, hv4, h10, h10,
           ⟨trivial, trivial⟩, trivial, trivial, trivial, trivial, trivial, hvu4, h10, h10,
           ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, trivial, trivial, trivial, trivial, trivial,
           huv625, h10, h10, box_union_has_interior_ab hv4⟩

private theorem flange_barrier_evals_ab (u v : CReal) :
    evalBivZPolyReal flangeCirclePoly u v = CReal.ofRat 625 - u * u - v * v ∧
    evalBivZPolyReal [[-4, 1], [-1]] u v = u - v - CReal.ofRat 4 ∧
    evalBivZPolyReal [[-4], [1]] u v = v - CReal.ofRat 4 := by
  have h0 : CReal.ofRat ((0 : Int) : Rat) = (0 : CReal) := rfl
  have h1 : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
  have hm1 : CReal.ofRat ((-1 : Int) : Rat) = (-1 : CReal) := by
    rw [Rat.intCast_neg, CReal.ofRat_neg]; rfl
  have hm4 : CReal.ofRat ((-4 : Int) : Rat) = -CReal.ofRat 4 := by
    rw [Rat.intCast_neg, CReal.ofRat_neg]; rfl
  have h625 : CReal.ofRat ((625 : Int) : Rat) = CReal.ofRat 625 := rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [flangeCirclePoly, evalBivZPolyReal, Query.Ref.evalZPolyReal, h0, hm1, h625]; grind
  · simp only [evalBivZPolyReal, Query.Ref.evalZPolyReal, h1, hm1, hm4]; grind
  · simp only [evalBivZPolyReal, Query.Ref.evalZPolyReal, h1, hm4]; grind

/-- **Unconditional Curved `BarrierOk2D` for `flange2DParamProg`** (Track 2 promoted). -/
public theorem flange2D_barrierOk2D :
    BarrierOk2D flange2DBarriers (flange2DParamProg GTy.denote) := by
  apply barrierOk2D_of_biv_poly_pos_conj
  intro u v
  rw [flange2D_validDomain_iff]
  have he := flange_barrier_evals_ab u v
  constructor
  · rintro ⟨hv4, hvu4, huv625⟩ f hf
    simp only [flange2DBarriers, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · rw [he.1]; grind
    · rw [he.2.1]; grind
    · rw [he.2.2]; grind
  · intro hall
    have h1 := hall flangeCirclePoly (by simp [flange2DBarriers])
    have h2 := hall [[-4, 1], [-1]] (by simp [flange2DBarriers])
    have h3 := hall [[-4], [1]] (by simp [flange2DBarriers])
    rw [he.1] at h1; rw [he.2.1] at h2; rw [he.2.2] at h3
    exact ⟨by grind, by grind, by grind⟩

/-- **End-to-End `BarrierOk2D` for `flange2DParamProg` Using ONLY Auto-Synthesized 2D Barriers**. -/
public theorem flange2D_autoBarriers2D_barrierOk2D :
    BarrierOk2D (autoBarriers2D flange2DParamProg { includeContacts := false }).barriers
      (flange2DParamProg GTy.denote) := by
  rw [flange2D_autoBarriers2D_exact]
  apply barrierOk2D_of_bivPolyZeros_imp flange2D_barrierOk2D
  intro u v ⟨f, hf, h0⟩
  have he := flange_barrier_evals_ab u v
  simp only [flange2DBarriers, List.mem_cons, List.not_mem_nil, or_false] at hf
  have h0r : CReal.ofRat ((0 : Int) : Rat) = (0 : CReal) := rfl
  have h1r : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
  have hm1 : CReal.ofRat ((-1 : Int) : Rat) = (-1 : CReal) := by
    rw [Rat.intCast_neg, CReal.ofRat_neg]; rfl
  have h4r : CReal.ofRat ((4 : Int) : Rat) = CReal.ofRat 4 := rfl
  have hm625 : CReal.ofRat ((-625 : Int) : Rat) = -CReal.ofRat 625 := by
    rw [Rat.intCast_neg, CReal.ofRat_neg]; rfl
  rcases hf with rfl | rfl | rfl
  · refine ⟨[[-625, 0, 1], [], [1]], by simp, ?_⟩
    rw [he.1] at h0
    simp only [evalBivZPolyReal, Query.Ref.evalZPolyReal, h0r, h1r, hm625]; grind
  · refine ⟨[[4, -1], [1]], by simp, ?_⟩
    rw [he.2.1] at h0
    simp only [evalBivZPolyReal, Query.Ref.evalZPolyReal, h1r, hm1, h4r]; grind
  · exact ⟨[[-4], [1]], by simp, h0⟩

private theorem slicePolyU_flangeCircle_neg_eval_ab (u v : CReal) :
    evalSlicePoly ((slicePolyU flangeCirclePoly u).map (- ·)) v =
      u * u + v * v - CReal.ofRat 625 := by
  have h1 : evalSlicePoly (slicePolyU flangeCirclePoly u) v =
      CReal.ofRat 625 - u * u - v * v := by
    rw [← evalBivZPolyReal_fixU]; exact (flange_barrier_evals_ab u v).1
  have hneg : ∀ (p : List CReal) (x : CReal),
      evalSlicePoly (p.map (- ·)) x = -evalSlicePoly p x := by
    intro p x
    induction p with
    | nil => simp [evalSlicePoly, CReal.neg_zero]
    | cons c cs ih => simp only [List.map_cons, evalSlicePoly, ih]; grind
  rw [hneg, h1]; grind

/-- **Curved `v`-Fiber Root Existence & Uniqueness** (Track 2 promoted): on ANY vertical fiber
`u ∈ (0, 25)`, `625 - u^2 - v^2 = 0` has a UNIQUE positive real root `ξ(u) ∈ (0, 25)`. -/
public theorem flange2D_circle_pos_root_exists_unique {u : CReal}
    (hu0 : (0 : CReal) < u) (hu25 : u < CReal.ofRat 25) :
    ∃ r : CReal, (0 : CReal) < r ∧ r < CReal.ofRat 25 ∧
      evalBivZPolyReal flangeCirclePoly u r = (0 : CReal) ∧
      (∀ r' : CReal, (0 : CReal) < r' →
        evalBivZPolyReal flangeCirclePoly u r' = (0 : CReal) → r' = r) := by
  let p := (slicePolyU flangeCirclePoly u).map (- ·)
  have h025 : (0 : CReal) < CReal.ofRat 25 := (CReal.ofRat_lt_iff 0 25).mpr (by decide)
  have h25sq : CReal.ofRat 25 * CReal.ofRat 25 = CReal.ofRat 625 := by
    rw [← CReal.ofRat_mul]; congr 1; grind
  have hu2 : u * u < CReal.ofRat 625 := by
    have hsq := sq_lt_sq_of_pos_lt_ab hu0 hu25
    rwa [h25sq] at hsq
  have hp0 : evalSlicePoly p (0 : CReal) < (0 : CReal) := by
    dsimp only [p]; rw [slicePolyU_flangeCircle_neg_eval_ab, CReal.zero_mul]; grind
  have hp25 : (0 : CReal) < evalSlicePoly p (CReal.ofRat 25) := by
    dsimp only [p]; rw [slicePolyU_flangeCircle_neg_eval_ab, h25sq]
    have hu2pos : (0 : CReal) < u * u := creal_mul_pos_ab hu0 hu0
    grind
  obtain ⟨r, hr_lo, hr_hi, hroot⟩ := evalSlicePoly_ivt p h025 hp0 hp25
  dsimp only [p] at hroot
  rw [slicePolyU_flangeCircle_neg_eval_ab] at hroot
  have hzero : evalBivZPolyReal flangeCirclePoly u r = (0 : CReal) := by
    rw [(flange_barrier_evals_ab u r).1]; grind
  have hr_pos : (0 : CReal) < r := by
    refine ⟨hr_lo, ?_⟩
    intro heq; rw [← heq, CReal.zero_mul] at hroot; grind
  have hr_lt25 : r < CReal.ofRat 25 := by
    refine ⟨hr_hi, ?_⟩
    intro heq; rw [heq, h25sq] at hroot
    have hu2pos : (0 : CReal) < u * u := creal_mul_pos_ab hu0 hu0
    grind
  refine ⟨r, hr_pos, hr_lt25, hzero, fun r' hr'_pos hzero' => ?_⟩
  rw [(flange_barrier_evals_ab u r').1] at hzero'
  rcases CReal.le_total r r' with hle | hge
  · by_cases heq : r = r'
    · exact heq.symm
    · have hsq := sq_lt_sq_of_pos_lt_ab hr_pos ⟨hle, heq⟩; grind
  · by_cases heq : r' = r
    · exact heq
    · have hsq := sq_lt_sq_of_pos_lt_ab hr'_pos ⟨hge, heq⟩; grind

/-- **Curved-Roof / Curved-Floor Cylindrical Sign Invariance** (Track 2 promoted). -/
public theorem flange2D_curved_fiber_sign_split {u r : CReal}
    (hr_pos : (0 : CReal) < r) (hroot : evalBivZPolyReal flangeCirclePoly u r = (0 : CReal)) :
    (∀ v : CReal, (0 : CReal) ≤ v → v < r →
      (0 : CReal) < evalBivZPolyReal flangeCirclePoly u v) ∧
    (∀ v : CReal, r < v → evalBivZPolyReal flangeCirclePoly u v < (0 : CReal)) := by
  rw [(flange_barrier_evals_ab u r).1] at hroot
  constructor
  · intro v hv0 hvr
    rw [(flange_barrier_evals_ab u v).1]
    have hsq := sq_lt_sq_of_nonneg_lt_ab hv0 hvr; grind
  · intro v hrv
    rw [(flange_barrier_evals_ab u v).1]
    have hsq := sq_lt_sq_of_pos_lt_ab hr_pos hrv; grind

/-- **Concrete Fiber Root-Isolation Bracket (`u = 16`, `ξ(16) = √369`)** (Track 2 promoted). -/
public theorem flange2D_fiber_u16_root_bracket :
    ∃ r : CReal,
      CReal.ofRat (19209 / 1000) < r ∧ r < CReal.ofRat (19210 / 1000) ∧
      evalBivZPolyReal flangeCirclePoly (CReal.ofRat 16) r = (0 : CReal) := by
  have h16_lo : (0 : CReal) < CReal.ofRat 16 := (CReal.ofRat_lt_iff 0 16).mpr (by grind)
  have h16_hi : CReal.ofRat 16 < CReal.ofRat 25 := (CReal.ofRat_lt_iff 16 25).mpr (by grind)
  obtain ⟨r, hr_pos, _, hroot, _⟩ := flange2D_circle_pos_root_exists_unique h16_lo h16_hi
  have hsplit := flange2D_curved_fiber_sign_split hr_pos hroot
  have hlo_pos : (0 : CReal) <
      evalBivZPolyReal flangeCirclePoly (CReal.ofRat 16) (CReal.ofRat (19209 / 1000)) := by
    rw [(flange_barrier_evals_ab _ _).1, ← CReal.ofRat_mul, ← CReal.ofRat_mul,
      ← CReal.ofRat_sub, ← CReal.ofRat_sub]
    exact (CReal.ofRat_lt_iff 0 _).mpr (by grind)
  have hhi_neg :
      evalBivZPolyReal flangeCirclePoly (CReal.ofRat 16) (CReal.ofRat (19210 / 1000)) <
        (0 : CReal) := by
    rw [(flange_barrier_evals_ab _ _).1, ← CReal.ofRat_mul, ← CReal.ofRat_mul,
      ← CReal.ofRat_sub, ← CReal.ofRat_sub]
    exact (CReal.ofRat_lt_iff _ 0).mpr (by grind)
  have hlo_lt : CReal.ofRat (19209 / 1000) < r := by
    apply Classical.byContradiction; intro hnot
    rcases CReal.le_total r (CReal.ofRat (19209 / 1000)) with hle | hge
    · by_cases heq : r = CReal.ofRat (19209 / 1000)
      · rw [← heq, hroot] at hlo_pos; exact hlo_pos.2 rfl
      · have hneg := hsplit.2 (CReal.ofRat (19209 / 1000)) ⟨hle, heq⟩
        exact hlo_pos.2 (CReal.le_antisymm hlo_pos.1 hneg.1)
    · exact hnot ⟨hge, fun heq => by rw [heq, hroot] at hlo_pos; exact hlo_pos.2 rfl⟩
  have hr_lt : r < CReal.ofRat (19210 / 1000) := by
    apply Classical.byContradiction; intro hnot
    rcases CReal.le_total (CReal.ofRat (19210 / 1000)) r with hle | hge
    · by_cases heq : CReal.ofRat (19210 / 1000) = r
      · rw [heq, hroot] at hhi_neg; exact hhi_neg.2 rfl
      · have hpos := hsplit.1 (CReal.ofRat (19210 / 1000))
          ((CReal.ofRat_le_iff 0 (19210 / 1000)).mpr (by grind)) ⟨hle, heq⟩
        exact hpos.2 (CReal.le_antisymm hpos.1 hhi_neg.1)
    · exact hnot ⟨hge, fun heq => by rw [← heq, hroot] at hhi_neg; exact hhi_neg.2 rfl⟩
  exact ⟨r, hlo_lt, hr_lt, hroot⟩

/-- **P0-1 Regression Theorem**: `bivSplitContent` on `(u - 1)(2v - 3) = [[3, -3], [-2, 2]]`
factors out `u - 1` (`[-1, 1]`) and preserves exact relative coefficient signs/magnitudes to
return `2v - 3` (`some [[-3], [2]]`), NOT corrupted `v + 1`. -/
public theorem bivSplitContent_preserves_rel_coeff_signs :
    bivSplitContent [[3, -3], [-2, 2]] = ([[-1, 1]], some [[-3], [2]]) := by
  decide +kernel

/-- **P0-2 Regression Theorem**: high-degree (`m + n = 7 > 6`) PRS elimination in `symPolyResIn`
computes the exact resultant `Res_v(v^4 - p, v^3 - 2) = p^3 - 16` (`[-16, 0, 0, 1]`),
preserving relative signs/contents across all PRS steps. -/
public theorem symPolyResIn_high_deg_prs_exact :
    symPolyToFmpzPoly1D
      (symPolyResIn 1
        (symPolySub (symPolyPow (symPolyVar 1) 4) (symPolyVar 0))
        (symPolySub (symPolyPow (symPolyVar 1) 3) (symPolyConst 2))) =
      [-16, 0, 0, 1] := by
  decide +kernel

/-! ## 6. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 barrierOk_of_polyZeros_imp
#assert_std3 barrierOk_superset
#assert_std3 barrierOk2D_of_bivPolyZeros_imp
#assert_std3 barrierOk2D_superset
#assert_std3 evalZPolyReal_scale_eq_zero_iff
#assert_std3 polyZeros_of_factor_mul
#assert_std3 autoLinearBarriers_invariant
#assert_std3 autoQuadBarriers_unique_invariant
#assert_std3 autoQuadBarriers_hasRoot_invariant
#assert_std3 synthGuardBarriers1D_invariant
#assert_std3 synthGuardBarriers1D_barrierOk
#assert_std3 autoLinearBarriers_barrierOk
#assert_std3 autoQuadBarriers_barrierOk
#assert_std3 synthGuardBarriers2D_invariant
#assert_std3 synthGuardBarriers2D_barrierOk2D
#assert_std3 synthProjBarriers2D_no_double_root
#assert_std3 synthProjBarriers2D_no_common_root
#assert_std3 synthGuardBarriers2D_cert_sound
#assert_std3 bracket_autoBarriers1D_exact
#assert_std3 bracket_autoBarriers1D_barrierOk
#assert_std3 degDropQuad_autoBarriers1D_exact
#assert_std3 degDropQuad_validAt_iff
#assert_std3 degDropQuad_autoBarriers1D_barrierOk
#assert_std3 degDropQuad_manual_disc_only_unsound
#assert_std3 pocket2D_autoBarriers2D_exact
#assert_std3 pocket2D_autoBarriers2D_proj_exact
#assert_std3 pocket2D_autoBarriers2D_barrierOk2D

#assert_std3 autoBarrier_nonzero_implies_topologically_invariant
#assert_std3 autoBarrier2D_nonzero_implies_topologically_invariant
#assert_std3 autoBarrier_sound_set3
#assert_std3 autoBarrier1D_sound_set3
#assert_std3 torusClearance_autoBarriers1D_exact
#assert_std3 torusClearance_validAt_iff
#assert_std3 torusClearance_autoBarriers1D_barrierOk
#assert_std3 flange_autoBarriers1D_bolt_collision_exact
#assert_std3 tripodBoss_autoBarriers1D_clearance_exact
#assert_std3 flange2D_autoBarriers2D_exact
#assert_std3 flange2D_autoBarriers2D_proj_exact
#assert_std3 flange2D_validDomain_iff
#assert_std3 flange2D_barrierOk2D
#assert_std3 flange2D_autoBarriers2D_barrierOk2D
#assert_std3 flange2D_circle_pos_root_exists_unique
#assert_std3 flange2D_curved_fiber_sign_split
#assert_std3 flange2D_fiber_u16_root_bracket
#assert_std3 bivSplitContent_preserves_rel_coeff_signs
#assert_std3 symPolyResIn_high_deg_prs_exact

end LeanQbe.T.Examples.BRep.Query.Proofs
