/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.Convex.DualGapTermination
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverSpecs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.ProjectElab

/-!
# `NumOpt.Proofs.DualGap.Specs`: Additive Completeness Contracts for Guaranteed `rc = 1#64`

Hoists Tier-1 finite-box outward-rounding completeness contracts (`*CompSpec`) layered via
`specOr oldSpec compSpec` over all `55` functions of `Src.VerifiedSolver.bwenVerifiedSolverMod`
with ZERO edits to `CheckerSpecs.lean` or `Proofs/Checker/*`:
- Every `Or.inl` branch reuses the existing verified `*_wp` proof verbatim.
- Every `Or.inr` branch certifies Tier-1 finite-box no-overflow, tight outward-rounding overhead,
  and unconditional `ok = true` / `rc = 1#64` return once `tol` and `max_iters` satisfy the
  computable dual-gap thresholds of `Spec.DualGapTermination`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs

/-! ## 1. Spec Disjunction Combinators & Pure Half-Conjugate Helper -/

/-- Pointwise disjunction of two QBE function contracts (`Or.inl` = existing soundness,
`Or.inr` = Tier-1 finite-box completeness). -/
@[expose] public def specOr {as bs : List Ty} (s₁ s₂ : Spec as bs) : Spec as bs :=
  fun xs m Q X => s₁ xs m Q X ∨ s₂ xs m Q X

public theorem has_of_specOr_left {Γ : Env} {nm : Sym} {as bs : List Ty} {s₁ s₂ : Spec as bs}
    (h : Γ.Has nm (specOr s₁ s₂)) : Γ.Has nm s₁ :=
  fun xs m Q X hs => h xs m Q X (Or.inl hs)

public theorem has_of_specOr_right {Γ : Env} {nm : Sym} {as bs : List Ty} {s₁ s₂ : Spec as bs}
    (h : Γ.Has nm (specOr s₁ s₂)) : Γ.Has nm s₂ :=
  fun xs m Q X hs => h xs m Q X (Or.inr hs)

public theorem impl_of_specOr {Γ : Env} {as bs : List Ty} {body : Func as bs}
    {s₁ s₂ : Spec as bs}
    (h₁ : ∀ xs m Q X, s₁ xs m Q X → Func.wp Γ body xs m Q X)
    (h₂ : ∀ xs m Q X, s₂ xs m Q X → Func.wp Γ body xs m Q X) :
    ∀ xs m Q X, specOr s₁ s₂ xs m Q X → Func.wp Γ body xs m Q X :=
  fun xs m Q X h => h.elim (h₁ xs m Q X) (h₂ xs m Q X)

/-- Exact rational 1D half-line conjugate `sup_{x ∈ [a, b]} (c * x - (ρ / 2) * x²)` for
`0 ≤ a ≤ b`, `0 ≤ ρ`. -/
@[expose] public def halfConjExact (c ρ a b : Rat) : Rat :=
  if 0 < ρ then
    let x := ratClamp a b (c / ρ)
    c * x - (ρ / 2) * ratSq x
  else
    if 0 ≤ c then c * b else c * a

/-! ## 2. `iv64.h` Outward-Rounding Completeness Contracts (`13` Functions) -/

@[expose] public def f64AddLoCompSpec : Spec [f64, f64] [f64] :=
  fun (a, b, ()) m Q _ =>
    f64IsFinite a = true ∧ f64IsFinite b = true ∧
    (f64ValRat a + f64ValRat b).abs ≤ pow2Z 950 ∧
    ∀ r : BitVec 64,
      f64IsFinite r = true →
      f64ValRat a + f64ValRat b - 4 * u64 * (f64ValRat a + f64ValRat b).abs - 4 * eta64 ≤
        f64ValRat r →
      f64ValRat r ≤ f64ValRat a + f64ValRat b →
      Q (r, ()) m

@[expose] public def f64AddHiCompSpec : Spec [f64, f64] [f64] :=
  fun (a, b, ()) m Q _ =>
    f64IsFinite a = true ∧ f64IsFinite b = true ∧
    (f64ValRat a + f64ValRat b).abs ≤ pow2Z 950 ∧
    ∀ r : BitVec 64,
      f64IsFinite r = true →
      f64ValRat a + f64ValRat b ≤ f64ValRat r →
      f64ValRat r ≤
        f64ValRat a + f64ValRat b + 4 * u64 * (f64ValRat a + f64ValRat b).abs + 4 * eta64 →
      Q (r, ()) m

@[expose] public def f64SubLoCompSpec : Spec [f64, f64] [f64] :=
  fun (a, b, ()) m Q _ =>
    f64IsFinite a = true ∧ f64IsFinite b = true ∧
    (f64ValRat a - f64ValRat b).abs ≤ pow2Z 950 ∧
    ∀ r : BitVec 64,
      f64IsFinite r = true →
      f64ValRat a - f64ValRat b - 4 * u64 * (f64ValRat a - f64ValRat b).abs - 4 * eta64 ≤
        f64ValRat r →
      f64ValRat r ≤ f64ValRat a - f64ValRat b →
      Q (r, ()) m

@[expose] public def f64SubHiCompSpec : Spec [f64, f64] [f64] :=
  fun (a, b, ()) m Q _ =>
    f64IsFinite a = true ∧ f64IsFinite b = true ∧
    (f64ValRat a - f64ValRat b).abs ≤ pow2Z 950 ∧
    ∀ r : BitVec 64,
      f64IsFinite r = true →
      f64ValRat a - f64ValRat b ≤ f64ValRat r →
      f64ValRat r ≤
        f64ValRat a - f64ValRat b + 4 * u64 * (f64ValRat a - f64ValRat b).abs + 4 * eta64 →
      Q (r, ()) m

@[expose] public def f64MulLoCompSpec : Spec [f64, f64] [f64] :=
  fun (a, b, ()) m Q _ =>
    f64IsFinite a = true ∧ f64IsFinite b = true ∧
    (f64ValRat a * f64ValRat b).abs ≤ pow2Z 950 ∧
    ∀ r : BitVec 64,
      f64IsFinite r = true →
      f64ValRat a * f64ValRat b - 4 * u64 * (f64ValRat a * f64ValRat b).abs - 4 * eta64 ≤
        f64ValRat r →
      f64ValRat r ≤ f64ValRat a * f64ValRat b →
      Q (r, ()) m

@[expose] public def f64MulHiCompSpec : Spec [f64, f64] [f64] :=
  fun (a, b, ()) m Q _ =>
    f64IsFinite a = true ∧ f64IsFinite b = true ∧
    (f64ValRat a * f64ValRat b).abs ≤ pow2Z 950 ∧
    ∀ r : BitVec 64,
      f64IsFinite r = true →
      f64ValRat a * f64ValRat b ≤ f64ValRat r →
      f64ValRat r ≤
        f64ValRat a * f64ValRat b + 4 * u64 * (f64ValRat a * f64ValRat b).abs + 4 * eta64 →
      Q (r, ()) m

@[expose] public def f64DivLoCompSpec : Spec [f64, f64] [f64] :=
  fun (a, b, ()) m Q _ =>
    f64IsFinite a = true ∧ f64IsFinite b = true ∧ f64ValRat b ≠ 0 ∧
    (f64ValRat a / f64ValRat b).abs ≤ pow2Z 950 ∧
    ∀ r : BitVec 64,
      f64IsFinite r = true →
      f64ValRat a / f64ValRat b - 4 * u64 * (f64ValRat a / f64ValRat b).abs - 4 * eta64 ≤
        f64ValRat r →
      f64ValRat r ≤ f64ValRat a / f64ValRat b →
      Q (r, ()) m

@[expose] public def f64DivHiCompSpec : Spec [f64, f64] [f64] :=
  fun (a, b, ()) m Q _ =>
    f64IsFinite a = true ∧ f64IsFinite b = true ∧ f64ValRat b ≠ 0 ∧
    (f64ValRat a / f64ValRat b).abs ≤ pow2Z 950 ∧
    ∀ r : BitVec 64,
      f64IsFinite r = true →
      f64ValRat a / f64ValRat b ≤ f64ValRat r →
      f64ValRat r ≤
        f64ValRat a / f64ValRat b + 4 * u64 * (f64ValRat a / f64ValRat b).abs + 4 * eta64 →
      Q (r, ()) m

@[expose] public def f64SqrtHiCompSpec : Spec [f64] [f64] :=
  fun (x, ()) m Q _ =>
    f64IsFinite x = true ∧ 0 ≤ f64ValRat x ∧ f64ValRat x ≤ pow2Z 900 ∧
    ∀ r : BitVec 64,
      f64IsFinite r = true →
      0 ≤ f64ValRat r →
      f64ValRat x ≤ ratSq (f64ValRat r) →
      (∀ B : Rat, 0 ≤ B → f64ValRat x ≤ ratSq B →
        f64ValRat r ≤ (1 + 8 * u64) * B + 8 * eta64) →
      Q (r, ()) m

@[expose] public def ivDotF64CompSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (aPtr, bPtr, n, loPtr, hiPtr, ()) m Q _ =>
    ∃ (as bs : List (BitVec 64)) (lo0 hi0 : BitVec 64) (R : Mem 64 → Prop) (A B : Rat),
      (cell64 loPtr lo0 ⋆ cell64 hiPtr hi0 ⋆ R) m ∧
      (∀ mR, R mR → (∃ Ra, (array64 aPtr as ⋆ Ra) mR) ∧ (∃ Rb, (array64 bPtr bs ⋆ Rb) mR)) ∧
      as.length = n.toNat ∧ bs.length = n.toNat ∧
      1 ≤ n.toNat ∧ n.toNat ≤ bwenMaxDim ∧
      0 ≤ A ∧ 0 ≤ B ∧ (n.toNat : Rat) * A * B ≤ pow2Z 870 ∧
      (∀ i : Fin n.toNat,
        f64IsFinite (as.getD i.val 0#64) = true ∧ (f64ValRat (as.getD i.val 0#64)).abs ≤ A ∧
        f64IsFinite (bs.getD i.val 0#64) = true ∧ (f64ValRat (bs.getD i.val 0#64)).abs ≤ B) ∧
      let aVec : RVec n.toNat := fun i => f64ValRat (as.getD i.val 0#64)
      let bVec : RVec n.toNat := fun i => f64ValRat (bs.getD i.val 0#64)
      let δ := 32 * (n.toNat : Rat) * u64 * ((n.toNat : Rat) * A * B) + 32 * (n.toNat : Rat) * eta64
      ∀ (lo' hi' : BitVec 64) (m' : Mem 64),
        (cell64 loPtr lo' ⋆ cell64 hiPtr hi' ⋆ R) m' →
        f64IsFinite lo' = true → f64IsFinite hi' = true →
        dot aVec bVec - δ ≤ f64ValRat lo' →
        f64ValRat lo' ≤ dot aVec bVec →
        dot aVec bVec ≤ f64ValRat hi' →
        f64ValRat hi' ≤ dot aVec bVec + δ →
        Q (true, ()) m'

@[expose] public def ivNorm2SqF64CompSpec : Spec [i64, i64, i64, i64] [.bool] :=
  fun (aPtr, n, loPtr, hiPtr, ()) m Q _ =>
    ∃ (as : List (BitVec 64)) (lo0 hi0 : BitVec 64) (R : Mem 64 → Prop) (A : Rat),
      (cell64 loPtr lo0 ⋆ cell64 hiPtr hi0 ⋆ array64 aPtr as ⋆ R) m ∧
      as.length = n.toNat ∧ 1 ≤ n.toNat ∧ n.toNat ≤ bwenMaxDim ∧
      0 ≤ A ∧ (n.toNat : Rat) * ratSq A ≤ pow2Z 870 ∧
      (∀ i : Fin n.toNat,
        f64IsFinite (as.getD i.val 0#64) = true ∧ (f64ValRat (as.getD i.val 0#64)).abs ≤ A) ∧
      let aVec : RVec n.toNat := fun i => f64ValRat (as.getD i.val 0#64)
      let δ := 32 * (n.toNat : Rat) * u64 * ((n.toNat : Rat) * ratSq A) +
        32 * (n.toNat : Rat) * eta64
      ∀ (lo' hi' : BitVec 64) (m' : Mem 64),
        (cell64 loPtr lo' ⋆ cell64 hiPtr hi' ⋆ array64 aPtr as ⋆ R) m' →
        f64IsFinite lo' = true → f64IsFinite hi' = true →
        0 ≤ f64ValRat lo' →
        f64ValRat lo' ≤ normSq aVec →
        normSq aVec ≤ f64ValRat hi' →
        f64ValRat hi' ≤ normSq aVec + δ →
        Q (true, ()) m'

/-- Completeness contract for `iv_dot_and_norm_f64`: when `1 ≤ n ≤ bwenMaxDim` and all entries
satisfy `|a_i| ≤ A`, `|b_i| ≤ B` with `n * A * B ≤ 2^870` and `n * A * A ≤ 2^870`,
`iv_dot_and_norm_f64` unconditionally returns `true` with finite `s'`, `a2' ≥ 0` and FMA tree
error bounds. -/
@[expose] public def ivDotAndNormF64CompSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (aPtr, bPtr, n, sPtr, a2Ptr, ()) m Q _ =>
    ∃ (as bs : List (BitVec 64)) (s0 a20 : BitVec 64) (R : Mem 64 → Prop) (A B : Rat),
      (cell64 sPtr s0 ⋆ cell64 a2Ptr a20 ⋆ R) m ∧
      (∀ mR, R mR →
        (∃ Ra, (array64 aPtr as ⋆ Ra) mR) ∧ (∃ Rb, (array64 bPtr bs ⋆ Rb) mR)) ∧
      as.length = n.toNat ∧ bs.length = n.toNat ∧
      1 ≤ n.toNat ∧ n.toNat ≤ bwenMaxDim ∧
      0 ≤ A ∧ 0 ≤ B ∧
      (n.toNat : Rat) * A * B ≤ pow2Z 870 ∧
      (n.toNat : Rat) * A * A ≤ pow2Z 870 ∧
      (∀ i : Fin n.toNat,
        f64IsFinite (as.getD i.val 0#64) = true ∧ (f64ValRat (as.getD i.val 0#64)).abs ≤ A ∧
        f64IsFinite (bs.getD i.val 0#64) = true ∧ (f64ValRat (bs.getD i.val 0#64)).abs ≤ B) ∧
      ∀ (s' a2' : BitVec 64) (m' : Mem 64),
        (cell64 sPtr s' ⋆ cell64 a2Ptr a2' ⋆ R) m' →
        f64IsFinite s' = true → f64IsFinite a2' = true → 0 ≤ f64ValRat a2' →
        let aVec : RVec n.toNat := fun i => f64ValRat (as.getD i.val 0#64)
        let bVec : RVec n.toNat := fun i => f64ValRat (bs.getD i.val 0#64)
        (∃ d c_eta, d ≤ n.toNat ∧ c_eta ≤ (n.toNat : Rat) * ratPow (1 + u64) d ∧
          (f64ValRat s' - dot aVec bVec).abs ≤
            (ratPow (1 + u64) d - 1) * finSum (fun i => (aVec i * bVec i).abs) +
              c_eta * eta64) →
        (∃ d c_eta, d ≤ n.toNat ∧ c_eta ≤ (n.toNat : Rat) * ratPow (1 + u64) d ∧
          (f64ValRat a2' - normSq aVec).abs ≤
            (ratPow (1 + u64) d - 1) * normSq aVec + c_eta * eta64) →
        Q (true, ()) m'

@[expose] public def ivNormDotErrHiCompSpec : Spec [f64, f64, f64, f64] [f64] :=
  fun (a2, inv1mcHi, ctHi, etaN, ()) m Q _ =>
    f64IsFinite a2 = true ∧ 0 ≤ f64ValRat a2 ∧
    f64IsFinite inv1mcHi = true ∧ 0 ≤ f64ValRat inv1mcHi ∧ f64ValRat inv1mcHi ≤ 2 ∧
    f64IsFinite ctHi = true ∧ 0 ≤ f64ValRat ctHi ∧ f64ValRat ctHi ≤ pow2Z 450 ∧
    f64IsFinite etaN = true ∧ 0 ≤ f64ValRat etaN ∧ f64ValRat etaN ≤ pow2Z 450 ∧
    f64ValRat a2 + f64ValRat etaN ≤ pow2Z 880 ∧
    ∀ r : BitVec 64,
      f64IsFinite r = true →
      (∃ ca : BitVec 64,
        f64IsFinite ca = true ∧ 0 ≤ f64ValRat ca ∧
        f64ValRat inv1mcHi * (f64ValRat a2 + f64ValRat etaN) ≤ ratSq (f64ValRat ca) ∧
        f64ValRat ctHi * f64ValRat ca + f64ValRat etaN ≤ f64ValRat r) →
      (∀ Ca : Rat, 0 ≤ Ca →
        f64ValRat inv1mcHi * (f64ValRat a2 + f64ValRat etaN) ≤ ratSq Ca →
        f64ValRat r ≤ 2 * f64ValRat ctHi * Ca + 2 * f64ValRat etaN +
          16 * f64ValRat ctHi * pow2Z (-537) + 16 * eta64) →
      Q (r, ()) m

@[expose] public def ivNormEnclosePairCompSpec : Spec [f64, f64, f64, i64, i64] [.bool] :=
  fun (inv1mcHi, ctHi, etaN, loPtr, hiPtr, ()) m Q _ =>
    ∃ (s0 a20 : BitVec 64) (R : Mem 64 → Prop),
      (cell64 loPtr s0 ⋆ cell64 hiPtr a20 ⋆ R) m ∧
      f64IsFinite s0 = true ∧ (f64ValRat s0).abs ≤ pow2Z 880 ∧
      f64IsFinite a20 = true ∧ 0 ≤ f64ValRat a20 ∧
      f64IsFinite inv1mcHi = true ∧ 0 ≤ f64ValRat inv1mcHi ∧ f64ValRat inv1mcHi ≤ 2 ∧
      f64IsFinite ctHi = true ∧ 0 ≤ f64ValRat ctHi ∧ f64ValRat ctHi ≤ pow2Z 450 ∧
      f64IsFinite etaN = true ∧ 0 ≤ f64ValRat etaN ∧ f64ValRat etaN ≤ pow2Z 450 ∧
      f64ValRat a20 + f64ValRat etaN ≤ pow2Z 880 ∧
      ∀ (ok : Bool) (lo' hi' : BitVec 64) (m' : Mem 64),
        (cell64 loPtr lo' ⋆ cell64 hiPtr hi' ⋆ R) m' →
        (ok = true →
          f64IsFinite lo' = true ∧ f64IsFinite hi' = true ∧
          ∃ errHi ca : BitVec 64,
            f64IsFinite errHi = true ∧ f64IsFinite ca = true ∧ 0 ≤ f64ValRat ca ∧
            f64ValRat inv1mcHi * (f64ValRat a20 + f64ValRat etaN) ≤ ratSq (f64ValRat ca) ∧
            f64ValRat ctHi * f64ValRat ca + f64ValRat etaN ≤ f64ValRat errHi ∧
            f64ValRat lo' ≤ f64ValRat s0 - f64ValRat errHi ∧
            f64ValRat s0 + f64ValRat errHi ≤ f64ValRat hi' ∧
            (∀ Ca : Rat, 0 ≤ Ca →
              f64ValRat inv1mcHi * (f64ValRat a20 + f64ValRat etaN) ≤ ratSq Ca →
              let errBd := 2 * f64ValRat ctHi * Ca + 2 * f64ValRat etaN +
                16 * f64ValRat ctHi * pow2Z (-537) + 16 * eta64
              errBd ≤ pow2Z 880 →
              f64ValRat s0 - errBd - 4 * u64 * ((f64ValRat s0).abs + errBd) - 4 * eta64 ≤
                f64ValRat lo' ∧
              f64ValRat hi' ≤
                f64ValRat s0 + errBd + 4 * u64 * ((f64ValRat s0).abs + errBd) + 4 * eta64)) →
        Q (ok, ()) m'

/-! ## 3. Checker Tier-1 Completeness Contracts (`9` Functions) -/

@[expose] public def bwenHalfConjHiCompSpec : Spec [f64, f64, f64, f64] [f64] :=
  fun (barC, rhoJ, a, b, ()) m Q _ =>
    ∃ (M_c M_β M_ρ : Rat),
      f64IsFinite barC = true ∧ f64IsFinite rhoJ = true ∧
      f64IsFinite a = true ∧ f64IsFinite b = true ∧
      0 ≤ M_c ∧ M_c ≤ pow2Z 650 ∧ (f64ValRat barC).abs ≤ M_c ∧
      0 ≤ M_β ∧ M_β ≤ pow2Z 200 ∧ 0 ≤ f64ValRat a ∧ f64ValRat a ≤ f64ValRat b ∧
      f64ValRat b ≤ M_β ∧
      0 ≤ M_ρ ∧ M_ρ ≤ pow2Z 200 ∧ 0 ≤ f64ValRat rhoJ ∧ f64ValRat rhoJ ≤ M_ρ ∧
      (f64ValRat rhoJ = 0 ∨ pow2Z (-200) ≤ f64ValRat rhoJ) ∧
      ∀ r : BitVec 64,
        f64IsFinite r = true →
        (∀ x : Rat, f64ValRat a ≤ x → x ≤ f64ValRat b →
          f64ValRat barC * x - (f64ValRat rhoJ / 2) * ratSq x ≤ f64ValRat r) →
        f64ValRat r ≤
          halfConjExact (f64ValRat barC) (f64ValRat rhoJ) (f64ValRat a) (f64ValRat b) +
          64 * u64 * (M_β * M_c + M_ρ * ratSq M_β) +
          64 * (M_β + M_ρ + 1) * eta64 + 64 * pow2Z (-870) →
        Q (r, ()) m

@[expose] public def bwenCoordConjHiPCompSpec : Spec [i64, i64, f64, f64] [f64] :=
  fun (probPtr, j, vLo, vHi, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (loVal hiVal : RVec P.p)
      (hlo : ∀ c, P.lo c = some (loVal c)) (hhi : ∀ c, P.hi c = some (hiVal c))
      (hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c)
      (Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
      (hj : j.toNat < P.p) (v : Rat) (Rm : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ Rm) m ∧
      ValidatedProb ps pb P ∧ Reg.RhoWellSeparated ∧
      f64IsFinite vLo = true ∧ f64IsFinite vHi = true ∧
      v.abs ≤ Reg.M_dual_v ∧
      f64ValRat vLo ≤ v ∧ v ≤ f64ValRat vHi ∧
      f64ValRat vHi - f64ValRat vLo ≤ 2 * Reg.δ_dual_v ∧
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      ∀ r : BitVec 64,
        f64IsFinite r = true →
        (∀ v' z : Rat, f64ValRat vLo ≤ v' → v' ≤ f64ValRat vHi →
          loSat (P.lo ⟨j.toNat, hj⟩) z → hiSat (P.hi ⟨j.toNat, hj⟩) z →
          v' * z ≤ P.penCoord ⟨j.toNat, hj⟩ z + f64ValRat r) →
        B.conjCoord ⟨j.toNat, hj⟩ v ≤ f64ValRat r →
        f64ValRat r ≤ B.conjCoord ⟨j.toNat, hj⟩ v + Reg.δ_conj →
        Q (r, ()) m

@[expose] public def bwenPrimalUpperCompSpec : Spec [i64, i64, i64, i64] [.bool] :=
  fun (probPtr, betaPtr, work2nPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (loVal hiVal : RVec P.p)
      (hlo : ∀ c, P.lo c = some (loVal c)) (hhi : ∀ c, P.hi c = some (hiVal c))
      (hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c)
      (Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
      (betaWs w2nWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (Rm : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr w2nWs ⋆ BwenCertOutMem outPtr out0 ⋆ Rm) m ∧
      ValidatedProb ps pb P ∧ P.ng = 0 ∧
      betaWs.length = P.p ∧ w2nWs.length = 2 * P.n ∧
      (∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true) ∧
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      B.BoxFeas β ∧
      ∀ (w2nWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
        w2nWs'.length = 2 * P.n →
        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
          array64 work2nPtr w2nWs' ⋆ BwenCertOutMem outPtr out' ⋆ Rm) m' →
        f64IsFinite out'.P_hi = true →
        P.BoxFeas β →
        (∃ sβ : Fin P.effNg → Rat, P.NormBounds β sβ ∧ P.unifiedObj β sβ ≤ f64ValRat out'.P_hi) →
        B.obj β ≤ f64ValRat out'.P_hi →
        f64ValRat out'.P_hi ≤ B.obj β + Reg.E_primal_hi →
        Q (true, ()) m'

@[expose] public def bwenGroupConjHiCompSpec : Spec [i64, i64, i64, i64, i64, f64] [f64] :=
  fun (probPtr, g, betaPtr, thetaPtr, outPtr, tauHi, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (loVal hiVal : RVec P.p)
      (hlo : ∀ c, P.lo c = some (loVal c)) (hhi : ∀ c, P.hi c = some (hiVal c))
      (hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c)
      (Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
      (betaWs thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (Rm : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ Rm) m ∧
      ValidatedProb ps pb P ∧ P.ng = 0 ∧ g = 0#64 ∧ Reg.RhoWellSeparated ∧
      (betaPtr ≠ 0#64 → betaWs.length = P.p) ∧
      thetaWs.length = P.n ∧
      (∀ i : Fin P.n,
        f64IsFinite (thetaWs.getD i.val 0#64) = true ∧
        (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ Reg.M_rHat) ∧
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      f64IsFinite tauHi = true ∧ 0 ≤ f64ValRat tauHi ∧
      normSq θ ≤ ratSq (f64ValRat tauHi) ∧
      ratSq (f64ValRat tauHi) ≤ 2 * (P.n : Rat) * ratSq Reg.M_rHat + 300 * (P.n : Rat) * eta64 ∧
      ∀ (r : BitVec 64) (out' : BwenCertOutStruct) (m' : Mem 64),
        out'.D_lo = out0.D_lo → out'.P_hi = out0.P_hi → out'.gap_hi = out0.gap_hi →
        out'.rad_hi = out0.rad_hi → out'.certified = out0.certified →
        out'.screenedCount = out0.screenedCount → out'.errCode = out0.errCode →
        (ProbMem probPtr ps pb ⋆
          (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
          array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr out' ⋆ Rm) m' →
        f64IsFinite r = true →
        (∀ hg : 0 < P.effNg, P.BlockConjBound ⟨0, hg⟩ (P.xtVec θ) (f64ValRat r)) →
        finSum (fun c : Fin P.p => B.conjCoord c (B.xtVec θ c)) ≤ f64ValRat r →
        f64ValRat r ≤
          finSum (fun c : Fin P.p => B.conjCoord c (B.xtVec θ c)) +
          (3 / 2) * (P.p : Rat) * Reg.δ_conj + 16 * ((P.p : Rat) + 1) * u64 * Reg.M_conj +
          16 * ((P.p : Rat) + 1) * eta64 →
        Q (r, ()) m'

@[expose] public def bwenDualLowerCompSpec : Spec [i64, i64, i64, i64] [.bool] :=
  fun (probPtr, betaPtr, thetaPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (loVal hiVal : RVec P.p)
      (hlo : ∀ c, P.lo c = some (loVal c)) (hhi : ∀ c, P.hi c = some (hiVal c))
      (hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c)
      (Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
      (betaWs thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (Rm : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ Rm) m ∧
      ValidatedProb ps pb P ∧ P.ng = 0 ∧ Reg.RhoWellSeparated ∧
      (betaPtr ≠ 0#64 → betaWs.length = P.p) ∧
      thetaWs.length = P.n ∧
      (∀ i : Fin P.n,
        f64IsFinite (thetaWs.getD i.val 0#64) = true ∧
        (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ Reg.M_rHat) ∧
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      ∀ (out' : BwenCertOutStruct) (m' : Mem 64),
        out'.P_hi = out0.P_hi → out'.gap_hi = out0.gap_hi → out'.rad_hi = out0.rad_hi →
        out'.certified = out0.certified → out'.screenedCount = out0.screenedCount →
        (ProbMem probPtr ps pb ⋆
          (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
          array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr out' ⋆ Rm) m' →
        f64IsFinite out'.D_lo = true →
        (∃ C : Fin P.effNg → Rat,
          f64ValRat out'.D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C ∧
          ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) →
        B.dualObj θ - Reg.E_dual_lo ≤ f64ValRat out'.D_lo →
        f64ValRat out'.D_lo ≤ B.dualObj θ →
        Q (true, ()) m'

@[expose] public def bwenRescaleKaczmarzCompSpec : Spec [i64, i64, i64] [] :=
  fun (probPtr, thetaOutPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (loVal hiVal : RVec P.p)
      (_hlo : ∀ c, P.lo c = some (loVal c)) (_hhi : ∀ c, P.hi c = some (hiVal c))
      (thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (Rm : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ Rm) m ∧
      ValidatedProb ps pb P ∧ P.ng = 0 ∧ thetaWs.length = P.n ∧
      Q () m

@[expose] public def bwenRescaleComputeAlphaCompSpec : Spec [i64, i64, i64] [f64] :=
  fun (probPtr, thetaOutPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (loVal hiVal : RVec P.p)
      (_hlo : ∀ c, P.lo c = some (loVal c)) (_hhi : ∀ c, P.hi c = some (hiVal c))
      (thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (Rm : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ Rm) m ∧
      ValidatedProb ps pb P ∧ P.ng = 0 ∧ thetaWs.length = P.n ∧
      (∃ c : Fin P.p, 0 < P.rho c ∨ loVal c ≠ 0 ∨ hiVal c ≠ 0) ∧
      Q (0x3FF0000000000000#64, ()) m

@[expose] public def bwenRescaleDualForBetaCompSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, betaPtr, rPtr, thetaOutPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (loVal hiVal : RVec P.p)
      (hlo : ∀ c, P.lo c = some (loVal c)) (hhi : ∀ c, P.hi c = some (hiVal c))
      (hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c)
      (Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
      (betaWs rWs thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (Rm : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr out0 ⋆ Rm) m ∧
      ValidatedProb ps pb P ∧ P.ng = 0 ∧ Reg.RhoWellSeparated ∧
      (∃ c : Fin P.p, 0 < P.rho c ∨ loVal c ≠ 0 ∨ hiVal c ≠ 0) ∧
      (betaPtr ≠ 0#64 → betaWs.length = P.p) ∧
      rWs.length = P.n ∧ thetaWs.length = P.n ∧
      (∀ i : Fin P.n,
        f64IsFinite (rWs.getD i.val 0#64) = true ∧
        (f64ValRat (rWs.getD i.val 0#64)).abs ≤ Reg.M_rHat) ∧
      ∀ (thetaWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
        thetaWs'.length = P.n →
        (ProbMem probPtr ps pb ⋆
          (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
          array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs' ⋆ BwenCertOutMem outPtr out' ⋆ Rm) m' →
        (∀ i : Fin P.n,
          f64IsFinite (thetaWs'.getD i.val 0#64) = true ∧
          f64ValRat (thetaWs'.getD i.val 0#64) = f64ValRat (rWs.getD i.val 0#64)) →
        Q (true, ()) m'

@[expose] public def bwenCheckCertValidatedCompSpec : Spec [i64, i64, i64, f64, i64, i64] [.bool] :=
  fun (probPtr, betaPtr, thetaPtr, tol, work2nPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (loVal hiVal : RVec P.p)
      (hlo : ∀ c, P.lo c = some (loVal c)) (hhi : ∀ c, P.hi c = some (hiVal c))
      (hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c)
      (Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
      (βstar : RVec P.p)
      (betaWs thetaWs w2nWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (Rm : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        array64 work2nPtr w2nWs ⋆ BwenCertOutMem outPtr out0 ⋆ Rm) m ∧
      ValidatedProb ps pb P ∧ P.ng = 0 ∧ Reg.RhoWellSeparated ∧
      betaPtr ≠ 0#64 ∧ thetaPtr ≠ 0#64 ∧ work2nPtr ≠ 0#64 ∧
      f64IsFinite tol = true ∧ 0 ≤ f64ValRat tol ∧
      betaWs.length = P.p ∧ thetaWs.length = P.n ∧ w2nWs.length = 2 * P.n ∧
      (∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true) ∧
      (∀ i : Fin P.n, f64IsFinite (thetaWs.getD i.val 0#64) = true) ∧
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      B.BoxFeas β ∧ B.BoxFeas βstar ∧ (∀ γ, B.BoxFeas γ → B.obj βstar ≤ B.obj γ) ∧
      (∀ i : Fin P.n, (θ i - B.res β i).abs ≤ Reg.δ_r0) ∧
      ((0 < Reg.ρMin ∧ B.obj β - B.obj βstar ≤ Reg.primalTargetRho (f64ValRat tol)) ∨
       (Reg.E_cert_box_base < f64ValRat tol ∧
          B.obj β - B.obj βstar ≤ Reg.primalTargetBox (f64ValRat tol))) ∧
      ∀ (w2nWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
        w2nWs'.length = 2 * P.n →
        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
          array64 work2nPtr w2nWs' ⋆ BwenCertOutMem outPtr out' ⋆ Rm) m' →
        out'.certified = 1#64 → out'.errCode = bwenErrOk →
        (f64IsFinite out'.rad_hi = true →
          0 ≤ f64ValRat out'.rad_hi ∧
          2 * f64ValRat out'.gap_hi ≤ ratSq (f64ValRat out'.rad_hi)) →
        (∃ C : Fin P.effNg → Rat,
          f64ValRat out'.D_lo ≤ dot P.y θ - (1 / 2) * normSq θ - finSum C ∧
          ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g)) →
        UnifiedCertWitness P betaWs tol out'.D_lo out'.P_hi out'.gap_hi →
        Q (true, ()) m'

/-! ## 4. Solver Tier-1 Dual-Gap Termination Contracts (`2` Functions) -/

/-- Shared Regime A (`ρMin > 0`, `ρMin ≤ cMin`) or Regime B (`ρ = 0`, finite box) hypothesis
guaranteeing that `bwen_vsolv_solve_core` returns `true` (`rc = 1#64`)! -/
@[expose] public def DualGapBudgetOk (P : UnifiedProb) (tolBits : BitVec 64)
    (maxItersEff : Nat) : Prop :=
  P.ng = 0 ∧
  f64IsFinite tolBits = true ∧
  0 ≤ f64ValRat tolBits ∧
  maxItersEff < 2 ^ 63 ∧
  ∃ (loVal hiVal : RVec P.p)
    (hlo : ∀ c, P.lo c = some (loVal c)) (hhi : ∀ c, P.hi c = some (hiVal c))
    (hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c)
    (Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
    (βstar : RVec P.p) (H0 : Rat),
    let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
    Reg.RhoWellSeparated ∧
    B.BoxFeas βstar ∧ (∀ γ, B.BoxFeas γ → B.obj βstar ≤ B.obj γ) ∧
    B.obj (bwenZeroClamp B) - B.obj βstar ≤ H0 ∧ 0 ≤ H0 ∧
    ((0 < Reg.ρMin ∧ Reg.ρMin ≤ Reg.cMin ∧
        Reg.E_cyc / (1 - bwenCycleFactorQ P.p Reg.ρMin Reg.L) <
          Reg.primalTargetRho (f64ValRat tolBits) ∧
        Reg.bwenDualGapIterBoundRho H0 (f64ValRat tolBits) ≤ maxItersEff) ∨
     (0 < Reg.D_box2 ∧ 0 < Reg.L ∧ 0 < H0 ∧
        Reg.E_cert_box_base < f64ValRat tolBits ∧
        0 < Reg.primalTargetBox (f64ValRat tolBits) ∧
        4 * Reg.E_w ≤ Reg.primalTargetBox (f64ValRat tolBits) ∧
        4 * Reg.E_floor_rho0 ≤ Reg.a_ccd * ratSq (Reg.primalTargetBox (f64ValRat tolBits)) ∧
        Reg.bwenDualGapIterBoundBox H0 (f64ValRat tolBits) ≤ maxItersEff))

@[expose] public def bwenVsolvSolveCoreCompSpec : Spec [i64, i64, i64] [.bool] :=
  fun (probPtr, cfgPtr, stPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (cfg : BwenVsolvCfgStruct) (st : BwenVsolvStateStruct) (sb : VsolvBufs) (Rm : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ BwenVsolvCfgMem cfgPtr cfg ⋆ VsolvStateMem stPtr st sb ⋆ Rm) m ∧
      probPtr ≠ 0#64 ∧ cfgPtr ≠ 0#64 ∧ stPtr ≠ 0#64 ∧
      st.pBeta ≠ 0#64 ∧ st.pTheta ≠ 0#64 ∧ st.pWork2n ≠ 0#64 ∧
      ValidatedProb ps pb P ∧ VsolvBufsWf P.n P.p P.ng st sb ∧
      DualGapBudgetOk P cfg.tol (bwenVsolvMaxItersEff cfg) ∧
      ∀ (st' : BwenVsolvStateStruct) (sb' : VsolvBufs) (m' : Mem 64),
        st'.pBeta = st.pBeta → st'.pTheta = st.pTheta → st'.pScreen = st.pScreen →
        st'.pColNorm2 = st.pColNorm2 → st'.pColNormHi = st.pColNormHi →
        st'.pGrpFrob = st.pGrpFrob → st'.pR = st.pR → st'.pWork2n = st.pWork2n →
        st'.pBetaPrev = st.pBetaPrev → st'.pBetaTmp = st.pBetaTmp →
        st'.pRTmp = st.pRTmp →
        VsolvBufsWf P.n P.p P.ng st' sb' →
        (ProbMem probPtr ps pb ⋆ BwenVsolvCfgMem cfgPtr cfg ⋆
          VsolvStateMem stPtr st' sb' ⋆ Rm) m' →
        st'.cert.certified = 1#64 → st'.cert.errCode = bwenErrOk →
        UnifiedCertWitness P sb'.betaWs cfg.tol st'.cert.D_lo st'.cert.P_hi st'.cert.gap_hi →
        Q (true, ()) m'

/-- Byte-level guaranteed-certification witness: whenever the solver completed (`ows[6] ≠ 0`,
witnessing 8-byte pointer alignment and `workLen ≥ bwenVsolvWorkBytes P.n P.p P.ng`) under
`DualGapBudgetOk` (works for BOTH default `enable_screen = 1` AND `enable_screen = 0`, and ANY
`aux` length `alen ≥ 0`), `rc = 1#64` IS GUARANTEED together with `BwenVsolvBytesWitness`! -/
@[expose] public def BwenVsolvDualGapWitness (pb ab wb' : List UInt8) (rc : BitVec 64) : Prop :=
  ∀ (pws aws : List (BitVec 64)) (P : UnifiedProb),
    bytes64 pws = pb → decodeProbWords pws = some P → bytes64 aws = ab →
    DualGapBudgetOk P (vsolvEffTolBits aws) (vsolvEffMaxIters aws) →
    rc = 1#64 ∧ BwenVsolvBytesWitness pb ab wb'

@[expose] public def bwenVerifiedSolveArenaCompSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, plen, auxPtr, alen, workPtr, wlen, ()) m Q _ =>
    ∃ (pb ab wb : List UInt8) (Rm : Mem 64 → Prop),
      (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb ⋆ Rm) m ∧
      plen.toNat = pb.length ∧ alen.toNat = ab.length ∧ wlen.toNat = wb.length ∧
      pb.length < 2 ^ 60 ∧ ab.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length →
        (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb' ⋆ Rm) m' →
        (rc = 1#64 → BwenVsolvBytesWitness pb ab wb') →
        ((∃ ows : List (BitVec 64),
            bytes64 ows = wb'.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64) →
          wb = List.replicate wb.length 0 →
          workPtr.toNat + wb.length < 2 ^ 64 →
          probPtr.toNat + pb.length < 2 ^ 64 →
          BwenVsolvConvergeWitness pb ab wb' ∧ BwenVsolvDualGapWitness pb ab wb' rc) →
        (workPtr.toNat + wb.length < 2 ^ 64 →
          probPtr.toNat + pb.length < 2 ^ 64 →
          (wlen &&& 7#64) = 0#64 →
          (plen &&& 7#64) = 0#64 →
          (alen ≠ 0#64 → (alen &&& 7#64) = 0#64) →
          ∀ (pws : List (BitVec 64)) (P : UnifiedProb),
            bytes64 pws = pb → decodeProbWords pws = some P →
            bwenVsolvWorkBytes P.n P.p P.ng ≤ wb.length →
            ∃ ows : List (BitVec 64),
              bytes64 ows = wb'.take bwenOutHdrBytes ∧ ows.getD 6 0#64 = BitVec.ofNat 64 P.n) →
        Q (rc, ()) m'

@[expose] public def bwenVsolvSolveAndCheckBytesCompSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, plen, auxPtr, alen, workPtr, wlen, ()) m Q _ =>
    ∃ (pb ab wb : List UInt8) (Rm : Mem 64 → Prop),
      (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb ⋆ Rm) m ∧
      plen.toNat = pb.length ∧ alen.toNat = ab.length ∧ wlen.toNat = wb.length ∧
      pb.length < 2 ^ 60 ∧ ab.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length →
        (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb' ⋆ Rm) m' →
        (rc = 1#64 → BwenVsolvBytesWitness pb ab wb') →
        ((∃ ows : List (BitVec 64),
            bytes64 ows = wb'.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64) →
          wb = List.replicate wb.length 0 →
          workPtr.toNat + wb.length < 2 ^ 64 →
          probPtr.toNat + pb.length < 2 ^ 64 →
          BwenVsolvConvergeWitness pb ab wb' ∧ BwenVsolvDualGapWitness pb ab wb' rc) →
        Q (rc, ()) m'

/-! ## 5. Combined 55-Function Spec Table & Environment (`bwenDualGapSpecs`, `bwenDualGapEnv`) -/

@[expose] public def dualGapIv64Specs : List SpecEntry :=
  [⟨"f64_next_up", [f64], [f64], f64NextUpSpec, true⟩,
   ⟨"f64_next_dn", [f64], [f64], f64NextDnSpec, true⟩,
   ⟨"f64_add_lo", [f64, f64], [f64], specOr f64AddLoSpec f64AddLoCompSpec, true⟩,
   ⟨"f64_add_hi", [f64, f64], [f64], specOr f64AddHiSpec f64AddHiCompSpec, true⟩,
   ⟨"f64_sub_lo", [f64, f64], [f64], specOr f64SubLoSpec f64SubLoCompSpec, true⟩,
   ⟨"f64_sub_hi", [f64, f64], [f64], specOr f64SubHiSpec f64SubHiCompSpec, true⟩,
   ⟨"f64_mul_lo", [f64, f64], [f64], specOr f64MulLoSpec f64MulLoCompSpec, true⟩,
   ⟨"f64_mul_hi", [f64, f64], [f64], specOr f64MulHiSpec f64MulHiCompSpec, true⟩,
   ⟨"f64_div_lo", [f64, f64], [f64], specOr f64DivLoSpec f64DivLoCompSpec, true⟩,
   ⟨"f64_div_hi", [f64, f64], [f64], specOr f64DivHiSpec f64DivHiCompSpec, true⟩,
   ⟨"f64_sqrt_lo", [f64], [f64], f64SqrtLoSpec, true⟩,
   ⟨"f64_sqrt_hi", [f64], [f64], specOr f64SqrtHiSpec f64SqrtHiCompSpec, true⟩,
   ⟨"iv_dot_f64", [i64, i64, i64, i64, i64], [.bool], specOr ivDotF64Spec ivDotF64CompSpec, true⟩,
   ⟨"iv_norm2_sq_f64", [i64, i64, i64, i64], [.bool],
     specOr ivNorm2SqF64Spec ivNorm2SqF64CompSpec, true⟩,
   ⟨"iv_dot_norm_f64", [i64, i64, i64, f64, i64, i64], [.bool], ivDotNormF64Spec, true⟩,
   ⟨"iv_dot_and_norm_f64", [i64, i64, i64, i64, i64], [.bool],
     specOr ivDotAndNormF64Spec ivDotAndNormF64CompSpec, true⟩,
   ⟨"iv_norm_dot_err_hi", [f64, f64, f64, f64], [f64],
     specOr ivNormDotErrHiSpec ivNormDotErrHiCompSpec, true⟩,
   ⟨"iv_norm_enclose_pair", [f64, f64, f64, i64, i64], [.bool],
     specOr ivNormEnclosePairSpec ivNormEnclosePairCompSpec, true⟩]

@[expose] public def dualGapCheckerCoreSpecs : List SpecEntry :=
  [⟨"bwen_prob_bytes_size", [i64, i64, i64], [i64], bwenProbBytesSizeSpec, true⟩,
   ⟨"bwen_validate_prob", [i64], [.bool], bwenValidateProbSpec, true⟩,
   ⟨"bwen_half_conj_hi", [f64, f64, f64, f64], [f64],
     specOr bwenHalfConjHiSpec bwenHalfConjHiCompSpec, true⟩,
   ⟨"bwen_coord_conj_hi_p", [i64, i64, f64, f64], [f64],
     specOr bwenCoordConjHiPSpec bwenCoordConjHiPCompSpec, true⟩,
   ⟨"bwen_group_is_pure", [i64, i64, i64], [.bool], bwenGroupIsPureSpec, true⟩,
   ⟨"bwen_primal_upper", [i64, i64, i64, i64], [.bool],
     specOr bwenPrimalUpperSpec bwenPrimalUpperCompSpec, true⟩,
   ⟨"bwen_group_conj_hi", [i64, i64, i64, i64, i64, f64], [f64],
     specOr bwenGroupConjHiSpec bwenGroupConjHiCompSpec, true⟩,
   ⟨"bwen_dual_lower", [i64, i64, i64, i64], [.bool],
     specOr bwenDualLowerSpec bwenDualLowerCompSpec, true⟩]

@[expose] public def dualGapCheckerEntrySpecs : List SpecEntry :=
  [⟨"bwen_sgl_term_sq", [f64, f64, f64, f64, f64], [f64], bwenSglTermSqSpec, true⟩,
   ⟨"bwen_sgl_bisect_alpha", [i64, i64, i64, f64, i64], [f64], bwenSglBisectAlphaSpec, true⟩,
   ⟨"bwen_rescale_kaczmarz_project", [i64, i64, i64], [],
     specOr bwenRescaleKaczmarzProjectSpec bwenRescaleKaczmarzCompSpec, true⟩,
   ⟨"bwen_rescale_compute_alpha", [i64, i64, i64], [f64],
     specOr bwenRescaleComputeAlphaSpec bwenRescaleComputeAlphaCompSpec, true⟩,
   ⟨"bwen_rescale_dual_for_beta", [i64, i64, i64, i64, i64], [.bool],
     specOr bwenRescaleDualForBetaSpec bwenRescaleDualForBetaCompSpec, true⟩,
   ⟨"bwen_rescale_dual", [i64, i64, i64, i64], [.bool], bwenRescaleDualSpec, true⟩,
   ⟨"bwen_check_cert_validated", [i64, i64, i64, f64, i64, i64], [.bool],
     specOr bwenCheckCertValidatedSpec bwenCheckCertValidatedCompSpec, true⟩,
   ⟨"bwen_check_cert", [i64, i64, i64, f64, i64, i64], [.bool], bwenCheckCertSpec, true⟩,
   ⟨"bwen_cert_screen", [i64, i64, i64, i64, i64], [i64], bwenCertScreenSpec, true⟩,
   ⟨"bwen_parse_prob_bytes", [i64, i64, i64], [.bool], bwenParseProbBytesSpec, true⟩,
   ⟨"bwen_check_work_bytes", [i64], [i64], bwenCheckWorkBytesSpec, true⟩,
   ⟨"bwen_finalize_gap", [f64, f64, i64], [.bool], bwenFinalizeGapSpec, true⟩,
   ⟨"bwen_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], bwenCheckBytesSpec, true⟩]

@[expose] public def dualGapSolverSpecs : List SpecEntry :=
  [⟨"bwen_vsolv_work_bytes", [i64, i64, i64], [i64], bwenVsolvWorkBytesSpec, true⟩,
   ⟨"bwen_vsolv_dot", [i64, i64, i64], [f64], bwenVsolvDotSpec, true⟩,
   ⟨"bwen_vsolv_axpy", [i64, i64, f64, i64], [], bwenVsolvAxpySpec, true⟩,
   ⟨"bwen_vsolv_refresh_residual", [i64, i64, i64], [], bwenVsolvRefreshResidualSpec, true⟩,
   ⟨"bwen_vsolv_primal_lower", [i64, i64, i64], [f64], bwenVsolvPrimalLowerSpec, true⟩,
   ⟨"bwen_vsolv_precompute_norms", [i64, i64], [.bool], bwenVsolvPrecomputeNormsSpec, true⟩,
   ⟨"bwen_vsolv_monotone_ccd_cycle", [i64, i64, i64, i64], [f64],
     bwenVsolvMonotoneCcdCycleSpec, true⟩,
   ⟨"bwen_vsolv_update_group_elitist", [i64, i64, i64], [f64],
     bwenVsolvUpdateGroupElitistSpec, true⟩,
   ⟨"bwen_vsolv_sgl_bisect_t", [i64, i64, i64, f64, f64], [f64],
     bwenVsolvSglBisectTSpec, true⟩,
   ⟨"bwen_vsolv_update_group_sgl", [i64, i64, i64], [f64],
     bwenVsolvUpdateGroupSglSpec, true⟩,
   ⟨"bwen_vsolv_monotone_block_cycle", [i64, i64], [f64],
     bwenVsolvMonotoneBlockCycleSpec, true⟩,
   ⟨"bwen_vsolv_apply_screen_pins", [i64, i64], [.bool],
     bwenVsolvApplyScreenPinsSpec, true⟩,
   ⟨"bwen_vsolv_init_state", [i64, i64, i64, i64], [.bool],
     bwenVsolvInitStateSpec, true⟩,
   ⟨"bwen_vsolv_safeguarded_start", [i64, i64, i64], [.bool],
     bwenVsolvSafeguardedStartSpec, true⟩,
   ⟨"bwen_vsolv_solve_core", [i64, i64, i64], [.bool],
     specOr bwenVsolvSolveCoreSpec bwenVsolvSolveCoreCompSpec, true⟩,
   ⟨"bwen_vsolv_parse_prob_arena", [i64, i64, i64], [.bool], bwenVsolvParseProbArenaSpec, true⟩,
   ⟨"bwen_vsolv_init_state_arena", [i64, i64, i64, i64], [.bool],
     bwenVsolvInitStateArenaSpec, true⟩,
   ⟨"bwen_verified_solve_arena", [i64, i64, i64, i64, i64, i64], [i64],
     specOr bwenVerifiedSolveArenaSpec bwenVerifiedSolveArenaCompSpec, true⟩,
   ⟨"bwen_vsolv_solve_and_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
     specOr bwenVsolvSolveAndCheckBytesSpec bwenVsolvSolveAndCheckBytesCompSpec, true⟩]

@[expose] public def dualGapCheckerSpecs : List SpecEntry :=
  dualGapIv64Specs ++ dualGapCheckerCoreSpecs ++ dualGapCheckerEntrySpecs

@[expose] public def bwenDualGapSpecs : List SpecEntry :=
  dualGapCheckerSpecs ++ dualGapSolverSpecs

@[expose] public def bwenDualGapEnv : Env :=
  Env.ofTable bwenDualGapSpecs

public theorem dualGapIv64Specs_sigs :
    dualGapIv64Specs.map SpecEntry.sig = iv64Fns.map Fn.sig := rfl

public theorem dualGapCheckerCoreSpecs_sigs :
    dualGapCheckerCoreSpecs.map SpecEntry.sig = checkerCoreFns.map Fn.sig := rfl

public theorem dualGapCheckerEntrySpecs_sigs :
    dualGapCheckerEntrySpecs.map SpecEntry.sig = checkerEntryFns.map Fn.sig := rfl

public theorem dualGapSolverSpecs_sigs :
    dualGapSolverSpecs.map SpecEntry.sig = verifiedSolverFns.map Fn.sig := rfl

public theorem dualGapCheckerSpecs_sigs :
    dualGapCheckerSpecs.map SpecEntry.sig = Src.Checker.bwenCheckerMod.fns.map Fn.sig := by
  rw [bwenCheckerFns_eq]
  simp only [dualGapCheckerSpecs, List.map_append, dualGapIv64Specs_sigs,
    dualGapCheckerCoreSpecs_sigs, dualGapCheckerEntrySpecs_sigs]

public theorem bwenDualGapSpecs_sigs :
    bwenDualGapSpecs.map SpecEntry.sig =
      Src.VerifiedSolver.bwenVerifiedSolverMod.fns.map Fn.sig := by
  rw [bwenVerifiedSolverFns_eq]
  simp only [bwenDualGapSpecs, List.map_append, dualGapCheckerSpecs_sigs, dualGapSolverSpecs_sigs]

public theorem bwenDualGapSpecs_names :
    bwenDualGapSpecs.map SpecEntry.name =
      Src.VerifiedSolver.bwenVerifiedSolverMod.fns.map Fn.name :=
  names_eq_of_sigs_eq bwenDualGapSpecs_sigs

public theorem bwenDualGapSpecs_nodup :
    (bwenDualGapSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie bwenVerifiedSolverMod_checkAcyclicTrie bwenDualGapSpecs_names

public theorem bwenDualGapEnv_sat :
    bwenDualGapEnv.Sat bwenDualGapSpecs :=
  Env.Sat.ofTable bwenDualGapSpecs_nodup (fun _ h => h)

public theorem bwenDualGapEnv_has_verified_solve_arena_comp :
    bwenDualGapEnv.Has "bwen_verified_solve_arena"
      bwenVerifiedSolveArenaCompSpec :=
  has_of_specOr_right
    (Env.Sat.has
      (e := ⟨"bwen_verified_solve_arena", [i64, i64, i64, i64, i64, i64], [i64],
        specOr bwenVerifiedSolveArenaSpec bwenVerifiedSolveArenaCompSpec, true⟩)
      bwenDualGapEnv_sat (by simp [bwenDualGapSpecs, dualGapSolverSpecs])
      (by intro _ _ _ _ _ h; exact h))

public theorem bwenDualGapEnv_has_solve_and_check_bytes_comp :
    bwenDualGapEnv.Has "bwen_vsolv_solve_and_check_bytes"
      bwenVsolvSolveAndCheckBytesCompSpec :=
  has_of_specOr_right
    (Env.Sat.has
      (e := ⟨"bwen_vsolv_solve_and_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
        specOr bwenVsolvSolveAndCheckBytesSpec bwenVsolvSolveAndCheckBytesCompSpec, true⟩)
      bwenDualGapEnv_sat (by simp [bwenDualGapSpecs, dualGapSolverSpecs])
      (by intro _ _ _ _ _ h; exact h))

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
