/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Native.Machine
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0SupportRecovery
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512
public import LeanQbe.T.Examples.NumOpt.Amd64.PwqChecker
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed x86-64 Certified Support Identification & Sharp `2 * tol` Primal Recovery (`<= std3`)

Connects Tier-0 Top-`M` unique-support & sharp `2 * tol` primal/residual recovery theory
(`Spec/L0/L0SupportRecovery.lean`) directly to the closed host-free x86-64 `Eventually byteStep1`
machine-code executions of ALL THREE proof-tree checkers over **EVERY `[ArchimedeanField R]`**
with **ZERO** finite-box `hlo`/`hhi`/`hcurv` restriction (arbitrary `Option Rat` bounds including
nonnegative `[0, +∞)^p` and zero-curvature columns, `0` `sorry`, `<= std3`):

1. **AVX2 `L0C1` Proof-Tree Checker (`bwenL0CardCheckerImg`)**:
   - `bwenL0CardCheckerX64_wp_unique_support_ridge`: unique-support identification + sharp
     `‖X(β̂₀ - β*)‖₂² + ρ_S ‖β̂₀ - β*‖₂² ≤ 2 * tol`.
   - `bwenL0CardCheckerX64_wp_unique_support_rsc`: unique-support identification + sharp
     `μ_K ‖β̂₀ - β*‖₂² ≤ 2 * tol` even at `ρ = 0` under `UnifiedRscR`.
   - `bwenL0CardCheckerX64_wp_unique_support_psd`: unique-support identification + sharp
     `‖Lᵀ (β̂₀ - β*)_S‖₂² + ρ'_min ‖β̂₀ - β*‖₂² ≤ 2 * tol` under a certified subspace PSD split.
2. **EVEX-512 `L0C1` Proof-Tree Checker (`bwenL0CardCheckerAvx512Img`)**:
   - `bwenL0CardCheckerAvx512X64_wp_unique_support_ridge`
   - `bwenL0CardCheckerAvx512X64_wp_unique_support_rsc`
   - `bwenL0CardCheckerAvx512X64_wp_unique_support_psd`
3. **Standalone Piecewise-Quadratic `PWC1` Checker (`bwenPwqL0CheckerImg`)**:
   - `bwenPwqL0CheckerX64_wp_unique_support_ridge`: unconditional across ALL Tobit / Huber /
     Expectile / `ℓ₂` channels (`ρ_S ‖β̂₀ - β*‖₂² ≤ 2 * tol`).
   - `bwenPwqL0CheckerX64_wp_unique_support_rsc`: weighted unclipped-channel RSC
     (`μQuad ‖β̂₀ - β*‖₂² ≤ 2 * tol`) even at `ρ = 0`.
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Amd64.SupportRecovery

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native
open Kraken.X64
open LeanQbe.T.Examples.NumOpt
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanField
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ArchimedeanLift
  (L0C1UnboundedFeasR l0c1_rashomon_unbounded_lift_to_archimedean)
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.ArchimedeanLift (PwqFeasR)
open LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512
open LeanQbe.T.Examples.NumOpt.Amd64.PwqChecker
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Transparent Certified Unique-Support & Sharp `2 * tol` Recovery Predicates -/

@[expose] public section

/-- Wire-checkable unique-support identification condition on a certified Top-`M` pool:
either `pool.len ≥ 2` with strict rational gap `pool.pHi 1 - pool.pHi 0 > tol`, OR a non-full
singleton pool (`pool.len = 1 ∧ 2 ≤ poolM`). -/
def TopMWireUniqueHyp {p : Nat} (poolM : Nat) (pool : TopMPool p) (tol : Rat) : Prop :=
  (2 ≤ pool.len ∧ tol < pool.pHi 1 - pool.pHi 0) ∨ (pool.len = 1 ∧ 2 ≤ poolM)

/-- `L0C1` unique-support + sharp `2 * tol` residual & active-support ridge recovery over EVERY
`[ArchimedeanField R]` (ZERO `hlo`/`hhi`/`hcurv` restriction). -/
def L0C1UniqueSuppRidgeR.{v} (P : UnifiedProb) (lam0 : RVec P.p)
    (flagsBit kBit dminBit tolBit : BitVec 64) (compId : Fin P.p → Nat)
    (poolM : Nat) (pool : TopMPool P.p) : Prop :=
  ∀ {R : Type v} [ArchimedeanField R],
    let FeasR := L0C1UnboundedFeasR (R := R) P flagsBit kBit.toNat (f64ValRat dminBit) compId
    let βHat : Fin P.p → R := fun j => ofRat (pool.beta 0 j)
    TopMWireUniqueHyp poolM pool (f64ValRat tolBit) →
    ∀ (βStar : Fin P.p → R), FeasR βStar →
      (∀ z : Fin P.p → R, FeasR z → P.l0ObjR lam0 βStar ≤ P.l0ObjR lam0 z) →
      suppEqR βStar βHat ∧
      ((l0c1HasMinEff flagsBit = false ∨ NonnegBox P ∨
        (∀ j, 0 ≤ ofRat (pool.beta 0 j) * βStar j) ∨ SameSuppRayFeas FeasR βHat βStar) →
        ∀ (ρS : Rat), (∀ j : Fin P.p, pool.beta 0 j ≠ 0 → ρS ≤ P.rho j) →
          normSqR (P.matVecR (fun j => βHat j - βStar j)) +
            ofRat ρS * normSqR (fun j => βHat j - βStar j) ≤
              ofRat (2 * f64ValRat tolBit) ∧
          (0 < ρS → normSqR (fun j => βHat j - βStar j) ≤
            ofRat (2 * f64ValRat tolBit / ρS)))

/-- `L0C1` unique-support + sharp `2 * tol` RSC recovery (`ρ = 0` Pure BSS capable) over EVERY
`[ArchimedeanField R]` (ZERO `hlo`/`hhi`/`hcurv` restriction). -/
def L0C1UniqueSuppRscR.{v} (P : UnifiedProb) (lam0 : RVec P.p)
    (flagsBit kBit dminBit tolBit : BitVec 64) (compId : Fin P.p → Nat)
    (poolM : Nat) (pool : TopMPool P.p) : Prop :=
  ∀ {R : Type v} [ArchimedeanField R],
    let FeasR := L0C1UnboundedFeasR (R := R) P flagsBit kBit.toNat (f64ValRat dminBit) compId
    let βHat : Fin P.p → R := fun j => ofRat (pool.beta 0 j)
    TopMWireUniqueHyp poolM pool (f64ValRat tolBit) →
    ∀ (βStar : Fin P.p → R), FeasR βStar →
      (∀ z : Fin P.p → R, FeasR z → P.l0ObjR lam0 βStar ≤ P.l0ObjR lam0 z) →
      suppEqR βStar βHat ∧
      ((l0c1HasMinEff flagsBit = false ∨ NonnegBox P ∨
        (∀ j, 0 ≤ ofRat (pool.beta 0 j) * βStar j) ∨ SameSuppRayFeas FeasR βHat βStar) →
        ∀ (μK : Rat), UnifiedRscR (R := R) P kBit.toNat μK →
          ofRat (R := R) μK * normSqR (fun j => βHat j - βStar j) ≤
            ofRat (2 * f64ValRat tolBit) ∧
          normSqR (fun j => βHat j - βStar j) ≤ ofRat (2 * f64ValRat tolBit / μK))

/-- `L0C1` unique-support + sharp `2 * tol` subspace Depth-PSD recovery (`ρ = 0` capable via
`sdd_psd_split_quad_ge_R`) over EVERY `[ArchimedeanField R]`. -/
def L0C1UniqueSuppPsdR.{v} (P : UnifiedProb) (lam0 : RVec P.p)
    (flagsBit kBit dminBit tolBit : BitVec 64) (compId : Fin P.p → Nat)
    (poolM : Nat) (pool : TopMPool P.p) : Prop :=
  ∀ {R : Type v} [ArchimedeanField R],
    let FeasR := L0C1UnboundedFeasR (R := R) P flagsBit kBit.toNat (f64ValRat dminBit) compId
    let βHat : Fin P.p → R := fun j => ofRat (pool.beta 0 j)
    TopMWireUniqueHyp poolM pool (f64ValRat tolBit) →
    ∀ (βStar : Fin P.p → R), FeasR βStar →
      (∀ z : Fin P.p → R, FeasR z → P.l0ObjR lam0 βStar ≤ P.l0ObjR lam0 z) →
      suppEqR βStar βHat ∧
      ((l0c1HasMinEff flagsBit = false ∨ NonnegBox P ∨
        (∀ j, 0 ≤ ofRat (pool.beta 0 j) * βStar j) ∨ SameSuppRayFeas FeasR βHat βStar) →
        ∀ {m : Nat} (cols : Fin m → Fin P.p),
          SortedCols cols → SupportedOnCols cols (pool.beta 0) →
          ∀ (L e : Fin m → Fin m → R) (B_diag rho_eff : Fin m → R) (ρMinEff : Rat),
            (∀ a b : Fin m,
              absR (subGramR cols (fun i j => ofRat (P.X i j)) a b -
                (if a = b then B_diag a else 0) - matMulTR L a b) ≤ e a b) →
            (∀ a b : Fin m, e a b = e b a) →
            (∀ a : Fin m, rho_eff a ≤ ofRat (P.rho (cols a)) + B_diag a - rowErrR e a) →
            (∀ a : Fin m, ofRat (R := R) ρMinEff ≤ rho_eff a) →
            normSqR (matTVecR L (subVecR cols (fun j => βHat j - βStar j))) +
              ofRat ρMinEff * normSqR (fun j => βHat j - βStar j) ≤
                ofRat (2 * f64ValRat tolBit) ∧
            (0 < ρMinEff → normSqR (fun j => βHat j - βStar j) ≤
              ofRat (2 * f64ValRat tolBit / ρMinEff)))

/-- Decoded `L0C1` arena output witness parameterized by a recovery predicate `Pred`. -/
def L0C1OutputRecovery (P : UnifiedProb) (cws : List (BitVec 64)) (poolM : Nat)
    (dmem : Mem 64) (scrBufs : List (BitVec 64 × List UInt8)) (abi : NativeAbi)
    (Pred : ∀ (P : UnifiedProb), RVec P.p → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      (Fin P.p → Nat) → Nat → TopMPool P.p → Prop) : Prop :=
  ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
    (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64) (poolLen : Nat),
    ArenaReadsOuts dmem scrBufs abi.outs #[outBs] ∧
    bytes64 ows = outBs.take bwenOutHdrBytes ∧
    bytes64 pHiWs = (outBs.drop bwenOutHdrBytes).take (8 * poolM) ∧
    bytes64 pBetaWs = (outBs.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
    cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
    cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
    cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
    ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧ ows.getD 4 0#64 = 0#64 ∧
    ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧ ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
    pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
    1 ≤ poolLen ∧ poolLen ≤ poolM ∧ PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
    let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (l0c1HdrWords + j.val) 0#64)
    let compId : Fin P.p → Nat := fun j =>
      if l0c1HasCompDist flagsBit then (cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat else 0
    let pool := decodePool P.p pHiWs pBetaWs poolLen
    L0C1ValidProb P lam0 flagsBit nCompsBit.toNat compId ∧
    Pred P lam0 flagsBit kBit dminBit tolBit compId poolM pool

/-- `PWC1` unconditional Tobit/Huber/Expectile unique-support + sharp `2 * tol` ridge recovery
over EVERY `[ArchimedeanField R]` (ZERO `hlo`/`hhi`/`hcurv`, ZERO residual-clipping hypotheses). -/
def PwqUniqueSuppRidgeR.{v} (P : UnifiedProb) (ch : PwqChannels P.n) (lam0 : RVec P.p)
    (flagsBit kBit dminBit tolBit : BitVec 64) (compId : Fin P.p → Nat)
    (poolM : Nat) (pool : TopMPool P.p) : Prop :=
  ∀ {R : Type v} [ArchimedeanField R],
    let FeasR := PwqFeasR (R := R) P flagsBit kBit.toNat (f64ValRat dminBit) compId
    let βHat : Fin P.p → R := fun j => ofRat (pool.beta 0 j)
    TopMWireUniqueHyp poolM pool (f64ValRat tolBit) →
    ∀ (βStar : Fin P.p → R), FeasR βStar →
      (∀ z : Fin P.p → R, FeasR z → pwqL0ObjR P ch lam0 βStar ≤ pwqL0ObjR P ch lam0 z) →
      suppEqR βStar βHat ∧
      ((pwq1HasMinEff flagsBit = false ∨ NonnegBox P ∨
        (∀ j, 0 ≤ ofRat (pool.beta 0 j) * βStar j) ∨ SameSuppRayFeas FeasR βHat βStar) →
        ∀ (ρS : Rat), (∀ j : Fin P.p, pool.beta 0 j ≠ 0 → ρS ≤ P.rho j) →
          ofRat (R := R) ρS * normSqR (fun j => βHat j - βStar j) ≤
            ofRat (2 * f64ValRat tolBit) ∧
          (0 < ρS → normSqR (fun j => βHat j - βStar j) ≤
            ofRat (2 * f64ValRat tolBit / ρS)))

/-- `PWC1` unique-support + sharp `2 * tol` weighted unclipped-channel RSC recovery (`ρ = 0`
capable) over EVERY `[ArchimedeanField R]`. -/
def PwqUniqueSuppRscR.{v} (P : UnifiedProb) (ch : PwqChannels P.n) (lam0 : RVec P.p)
    (flagsBit kBit dminBit tolBit : BitVec 64) (compId : Fin P.p → Nat)
    (poolM : Nat) (pool : TopMPool P.p) : Prop :=
  ∀ {R : Type v} [ArchimedeanField R],
    let FeasR := PwqFeasR (R := R) P flagsBit kBit.toNat (f64ValRat dminBit) compId
    let βHat : Fin P.p → R := fun j => ofRat (pool.beta 0 j)
    TopMWireUniqueHyp poolM pool (f64ValRat tolBit) →
    ∀ (βStar : Fin P.p → R), FeasR βStar →
      (∀ z : Fin P.p → R, FeasR z → pwqL0ObjR P ch lam0 βStar ≤ pwqL0ObjR P ch lam0 z) →
      suppEqR βStar βHat ∧
      ((pwq1HasMinEff flagsBit = false ∨ NonnegBox P ∨
        (∀ j, 0 ≤ ofRat (pool.beta 0 j) * βStar j) ∨ SameSuppRayFeas FeasR βHat βStar) →
        ∀ (w : Fin P.n → Rat) (μQuad : Rat),
          PwqWeightedRscR (R := R) P w kBit.toNat μQuad →
          (∀ i : Fin P.n,
            PwqQuadModulusAtR (ch.wPos i) (ch.wNeg i) (ch.dLo i) (ch.dHi i)
              (P.resR βStar i) (P.resR βHat i) (w i)) →
          ofRat (R := R) μQuad * normSqR (fun j => βHat j - βStar j) ≤
            ofRat (2 * f64ValRat tolBit) ∧
          normSqR (fun j => βHat j - βStar j) ≤ ofRat (2 * f64ValRat tolBit / μQuad))

/-- Decoded `PWC1` arena output witness parameterized by a recovery predicate `Pred`. -/
def PwqOutputRecovery (D : PwqProbData) (cws : List (BitVec 64)) (poolM : Nat)
    (dmem : Mem 64) (scrBufs : List (BitVec 64 × List UInt8)) (abi : NativeAbi)
    (Pred : ∀ (P : UnifiedProb), PwqChannels P.n → RVec P.p → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → (Fin P.p → Nat) → Nat → TopMPool P.p → Prop) : Prop :=
  ∃ (outBs : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64))
    (tolBit flagsBit kBit dminBit nCompsBit nEventsBit : BitVec 64) (poolLen : Nat),
    let P := D.prob
    let ch := D.ch
    ArenaReadsOuts dmem scrBufs abi.outs #[outBs] ∧
    bytes64 ows = outBs.take pwq1OutHdrBytes ∧
    bytes64 pHiWs = (outBs.drop pwq1OutHdrBytes).take (8 * poolM) ∧
    bytes64 pBetaWs = (outBs.drop (pwq1OutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
    cws.getD 2 0#64 = tolBit ∧ cws.getD 3 0#64 = flagsBit ∧
    cws.getD 4 0#64 = kBit ∧ cws.getD 5 0#64 = dminBit ∧
    cws.getD 6 0#64 = nCompsBit ∧ cws.getD 7 0#64 = nEventsBit ∧
    ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧ ows.getD 4 0#64 = 0#64 ∧
    ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧ ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
    pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
    1 ≤ poolLen ∧ poolLen ≤ poolM ∧ PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
    let lam0 : RVec P.p := fun j => f64ValRat (cws.getD (pwc1HdrWords + j.val) 0#64)
    let compId : Fin P.p → Nat := fun j =>
      if pwq1HasCompDist flagsBit then (cws.getD (pwc1HdrWords + P.p + j.val) 0#64).toNat else 0
    let pool := decodePool P.p pHiWs pBetaWs poolLen
    PwqValidProb P ch lam0 flagsBit nCompsBit.toNat compId ∧
    Pred P ch lam0 flagsBit kBit dminBit tolBit compId poolM pool

end

/-! ## 2. Shared Postcondition-to-`TopMRashomonCertR` & Ray-Feasibility Helpers -/

private theorem bytes64_inj_sr {xs ys : List (BitVec 64)} (h : bytes64 xs = bytes64 ys) :
    xs = ys :=
  bytesOf64_inj ((bytesOf_i64_eq_bytes64 xs).trans (h.trans (bytesOf_i64_eq_bytes64 ys).symm))

private theorem take_prefix_of_take_sr {α : Type} (xs : List α) {k n : Nat} (h : k ≤ n) :
    (xs.take n).take k = xs.take k := by
  rw [List.take_take, Nat.min_eq_left h]

private theorem drop_take_of_take_sr {α : Type} (xs : List α) {d k n : Nat} (h : d + k ≤ n) :
    ((xs.take n).drop d).take k = (xs.drop d).take k := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left (Nat.le_sub_of_add_le' h)]

private theorem l0c1CardMode_le {p : Nat} {flags : BitVec 64} {K : Nat} {β : RVec p}
    (hc : CardFeas (l0c1CardMode flags K) β) : supportCount β ≤ K := by
  unfold l0c1CardMode at hc; split at hc
  · exact Nat.le_of_eq hc
  · exact hc

private theorem pwq1CardMode_le {p : Nat} {flags : BitVec 64} {K : Nat} {β : RVec p}
    (hc : CardFeas (pwq1CardMode flags K) β) : supportCount β ≤ K := by
  unfold pwq1CardMode at hc; split at hc
  · exact Nat.le_of_eq hc
  · exact hc

private theorem topm_wire_unique_hyp_R {R : Type u} [ArchimedeanField R] {p M : Nat}
    {FeasR : (Fin p → R) → Prop} {objR : (Fin p → R) → R} {pool : TopMPool p} {tol : Rat}
    (cert : TopMRashomonCertR FeasR objR M pool tol) (hwire : TopMWireUniqueHyp M pool tol) :
    TopMUniqueSuppHypR (R := R) objR M pool tol := by
  rcases hwire with ⟨h2, hg⟩ | h1
  · exact topm_unique_supp_hyp_of_wire_gap_R cert h2 hg
  · exact Or.inr h1

private theorem checker_sameSuppRayFeas_auto {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (mode : CardMode) (useMinEff useCompDist : Bool)
    (dmin : Rat) (compId : Fin P.p → Nat) {β βStar : Fin P.p → R}
    (hsupp : suppEqR β βStar)
    (hβ : P.BoxFeasR β ∧ CardFeasR mode β ∧ (useMinEff = true → MinEffectFeasR dmin β) ∧
      (useCompDist = true → ∀ j₁ j₂ : Fin P.p, j₁ ≠ j₂ → compId j₁ = compId j₂ →
        β j₁ = 0 ∨ β j₂ = 0))
    (hStar : P.BoxFeasR βStar ∧ CardFeasR mode βStar ∧
      (useMinEff = true → MinEffectFeasR dmin βStar) ∧
      (useCompDist = true → ∀ j₁ j₂ : Fin P.p, j₁ ≠ j₂ → compId j₁ = compId j₂ →
        βStar j₁ = 0 ∨ βStar j₂ = 0))
    (hauto : useMinEff = false ∨ NonnegBox P ∨ (∀ j : Fin P.p, 0 ≤ β j * βStar j) ∨
      SameSuppRayFeas (fun z => P.BoxFeasR z ∧ CardFeasR mode z ∧
        (useMinEff = true → MinEffectFeasR dmin z) ∧
        (useCompDist = true → ∀ j₁ j₂ : Fin P.p, j₁ ≠ j₂ → compId j₁ = compId j₂ →
          z j₁ = 0 ∨ z j₂ = 0)) β βStar) :
    SameSuppRayFeas (fun z => P.BoxFeasR z ∧ CardFeasR mode z ∧
      (useMinEff = true → MinEffectFeasR dmin z) ∧
      (useCompDist = true → ∀ j₁ j₂ : Fin P.p, j₁ ≠ j₂ → compId j₁ = compId j₂ →
        z j₁ = 0 ∨ z j₂ = 0)) β βStar := by
  have hcomp_tr : ∀ {z : Fin P.p → R}, suppEqR z βStar →
      (useCompDist = true → ∀ j₁ j₂ : Fin P.p, j₁ ≠ j₂ → compId j₁ = compId j₂ →
        z j₁ = 0 ∨ z j₂ = 0) :=
    fun hst hcd j₁ j₂ hne heq =>
      (hStar.2.2.2 hcd j₁ j₂ hne heq).elim (fun h => Or.inl ((hst j₁).mpr h))
        (fun h => Or.inr ((hst j₂).mpr h))
  rcases hauto with hNoMe | hnn | hsign | hray
  · rcases sameSuppRayFeas_box_card_R P mode hsupp hβ.1 hStar.1 hStar.2.1 with
      ⟨t0, ht0, h1, hall⟩
    refine ⟨t0, ht0, h1, fun t htp htt => ?_⟩
    obtain ⟨⟨hB, hC⟩, hst⟩ := hall t htp htt
    exact ⟨⟨hB, hC, (fun h => by rw [hNoMe] at h; cases h), hcomp_tr hst⟩, hst⟩
  · by_cases hme : useMinEff = true
    · rcases sameSuppRayFeas_nonneg_box_card_min_effect_R P mode dmin hnn hsupp
        hβ.1 (hβ.2.2.1 hme) hStar.1 hStar.2.1 (hStar.2.2.1 hme) with ⟨t0, ht0, h1, hall⟩
      refine ⟨t0, ht0, h1, fun t htp htt => ?_⟩
      obtain ⟨⟨hB, hC, hM⟩, hst⟩ := hall t htp htt
      exact ⟨⟨hB, hC, fun _ => hM, hcomp_tr hst⟩, hst⟩
    · rcases sameSuppRayFeas_box_card_R P mode hsupp hβ.1 hStar.1 hStar.2.1 with
        ⟨t0, ht0, h1, hall⟩
      refine ⟨t0, ht0, h1, fun t htp htt => ?_⟩
      obtain ⟨⟨hB, hC⟩, hst⟩ := hall t htp htt
      exact ⟨⟨hB, hC, fun h => absurd h hme, hcomp_tr hst⟩, hst⟩
  · by_cases hme : useMinEff = true
    · rcases sameSuppRayFeas_same_sign_min_effect_R P mode id dmin hsupp hsign
        hβ.1 (hβ.2.2.1 hme) hStar.1 hStar.2.1 (fun _ _ hne heq => absurd heq hne)
        (hStar.2.2.1 hme) with ⟨t0, ht0, h1, hall⟩
      refine ⟨t0, ht0, h1, fun t htp htt => ?_⟩
      obtain ⟨⟨hB, hC, _, hM⟩, hst⟩ := hall t htp htt
      exact ⟨⟨hB, hC, fun _ => hM, hcomp_tr hst⟩, hst⟩
    · rcases sameSuppRayFeas_box_card_R P mode hsupp hβ.1 hStar.1 hStar.2.1 with
        ⟨t0, ht0, h1, hall⟩
      refine ⟨t0, ht0, h1, fun t htp htt => ?_⟩
      obtain ⟨⟨hB, hC⟩, hst⟩ := hall t htp htt
      exact ⟨⟨hB, hC, fun h => absurd h hme, hcomp_tr hst⟩, hst⟩
  · exact hray

private theorem l0c1_cert_to_ridge {P : UnifiedProb} {lam0 : RVec P.p}
    {flagsBit kBit dminBit tolBit : BitVec 64} {compId : Fin P.p → Nat}
    {poolM : Nat} {pool : TopMPool P.p} (hpos0 : 0 < pool.len)
    (hCert : ∀ {R : Type u} [ArchimedeanField R],
      TopMRashomonCertR (R := R)
        (L0C1UnboundedFeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId)
        (P.l0ObjR lam0) poolM pool (f64ValRat tolBit)) :
    L0C1UniqueSuppRidgeR.{u} P lam0 flagsBit kBit dminBit tolBit compId poolM pool := by
  intro R _
  dsimp only
  intro hwire βStar hStar hmin
  have cert := hCert (R := R)
  have huniq := topm_wire_unique_hyp_R cert hwire
  have ⟨_, hsupp, _⟩ := topm_unique_support_R cert huniq hStar (hmin _ (cert.entry_feas 0 hpos0))
  refine ⟨hsupp, fun hauto ρS hρS => ?_⟩
  have hray := checker_sameSuppRayFeas_auto P (l0c1CardMode flagsBit kBit.toNat)
    (l0c1HasMinEff flagsBit) (l0c1HasCompDist flagsBit) (f64ValRat dminBit) compId
    (fun j => (hsupp j).symm) (cert.entry_feas 0 hpos0) hStar hauto
  exact (unified_l0_topm_unique_opt_recovery_R P lam0 cert huniq hStar hmin hray hρS).2

private theorem l0c1_cert_to_rsc {P : UnifiedProb} {lam0 : RVec P.p}
    {flagsBit kBit dminBit tolBit : BitVec 64} {compId : Fin P.p → Nat}
    {poolM : Nat} {pool : TopMPool P.p} (hpos0 : 0 < pool.len)
    (hcard0 : supportCount (pool.beta 0) ≤ kBit.toNat)
    (hCert : ∀ {R : Type u} [ArchimedeanField R],
      TopMRashomonCertR (R := R)
        (L0C1UnboundedFeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId)
        (P.l0ObjR lam0) poolM pool (f64ValRat tolBit)) :
    L0C1UniqueSuppRscR.{u} P lam0 flagsBit kBit dminBit tolBit compId poolM pool := by
  intro R _
  dsimp only
  intro hwire βStar hStar hmin
  have cert := hCert (R := R)
  have huniq := topm_wire_unique_hyp_R cert hwire
  have ⟨_, hsupp, _⟩ := topm_unique_support_R cert huniq hStar (hmin _ (cert.entry_feas 0 hpos0))
  refine ⟨hsupp, fun hauto μK hrsc => ?_⟩
  have hray := checker_sameSuppRayFeas_auto P (l0c1CardMode flagsBit kBit.toNat)
    (l0c1HasMinEff flagsBit) (l0c1HasCompDist flagsBit) (f64ValRat dminBit) compId
    (fun j => (hsupp j).symm) (cert.entry_feas 0 hpos0) hStar hauto
  exact (unified_l0_topm_unique_opt_recovery_rsc_R P lam0 cert huniq hrsc hcard0 hStar hmin hray).2

private theorem l0c1_cert_to_psd {P : UnifiedProb} {lam0 : RVec P.p}
    {flagsBit kBit dminBit tolBit : BitVec 64} {compId : Fin P.p → Nat}
    {poolM : Nat} {pool : TopMPool P.p} (hpos0 : 0 < pool.len)
    (hCert : ∀ {R : Type u} [ArchimedeanField R],
      TopMRashomonCertR (R := R)
        (L0C1UnboundedFeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId)
        (P.l0ObjR lam0) poolM pool (f64ValRat tolBit)) :
    L0C1UniqueSuppPsdR.{u} P lam0 flagsBit kBit dminBit tolBit compId poolM pool := by
  intro R _
  dsimp only
  intro hwire βStar hStar hmin
  have cert := hCert (R := R)
  have huniq := topm_wire_unique_hyp_R cert hwire
  have ⟨_, hsupp, _⟩ := topm_unique_support_R cert huniq hStar (hmin _ (cert.entry_feas 0 hpos0))
  refine ⟨hsupp, fun hauto {m} cols hsort hcov L e B_diag rho_eff ρMinEff
      he heSym hrhoEff hrhoMin => ?_⟩
  have hray := checker_sameSuppRayFeas_auto P (l0c1CardMode flagsBit kBit.toNat)
    (l0c1HasMinEff flagsBit) (l0c1HasCompDist flagsBit) (f64ValRat dminBit) compId
    (fun j => (hsupp j).symm) (cert.entry_feas 0 hpos0) hStar hauto
  exact (unified_l0_topm_unique_opt_recovery_psd_R P lam0 cert huniq cols hsort hcov
    L e B_diag rho_eff he heSym hrhoEff hrhoMin hStar hmin hray).2

private theorem l0c1_wp_recovery_of_spec
    {Pred : ∀ (P : UnifiedProb), RVec P.p → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      (Fin P.p → Nat) → Nat → TopMPool P.p → Prop}
    (hPred : ∀ {P : UnifiedProb} {lam0 : RVec P.p} {flagsBit kBit dminBit tolBit : BitVec 64}
      {compId : Fin P.p → Nat} {poolM : Nat} {pool : TopMPool P.p},
      0 < pool.len → supportCount (pool.beta 0) ≤ kBit.toNat →
      (∀ {R : Type u} [ArchimedeanField R],
        TopMRashomonCertR (R := R)
          (L0C1UnboundedFeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId)
          (P.l0ObjR lam0) poolM pool (f64ValRat tolBit)) →
      Pred P lam0 flagsBit kBit dminBit tolBit compId poolM pool)
    {img : CodeImage} {dom : NativeDom} {fn : Sym} {abi : NativeAbi} {outLen : Nat}
    (hspec : img.Spec byteSem dom fn abi (bwenL0CardCheckerPost outLen))
    {ins : Array (List UInt8)} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM : poolM = l0c1PoolM (cws.getD 3 0#64))
    (hNoShard : l0c1IsSharded (cws.getD 3 0#64) = false)
    (houtFit : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outLen)
    (hdom : dom ins = true)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (off : Nat) (hent : img.entry? fn = some off) (hoff : off < img.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 img baseAddr)
      (fun st =>
        st.pc = ra ∧
        x64Machine.abi.calleeSavedOk s st.data ∧
        x64Machine.abi.spRestored s st.data ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 1#64) ∧
        (st.data.regs.get64 .rax = 1#64 →
          L0C1OutputRecovery P cws poolM st.data.dmem scrBufs abi Pred))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  rcases hspec.2.2 with ⟨_, bound, hle, hM, _, hcall⟩
  obtain ⟨R', hconfB⟩ := hconf.shrink_bound hle hM
  have hev := hcall baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconfB
  exact eventually_weaken _ _ _ _
    (fun st ⟨hpc, hcal, hsp, ⟨outs, houts, hq⟩, _⟩ =>
      ⟨hpc, hcal, hsp, hq.1, fun hrc => by
        obtain ⟨_, outBs, wb', hO, houtEq, hW⟩ := hq
        obtain ⟨pws', cws', ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit,
          nEventsBit, poolLen, poolM', _, hpB', hcB', hows', _, _, _, hTolW, hFlagsW, hKW, hDmW,
          hNcW, hNeW, _, _, _, hM', _, _, _, _, hDmOk, howL, how0, _, _, _, how4, _, how6, how7,
          hpl1, hplM, hForP⟩ := hW hrc hi
        have hpwsEq : pws' = pws := bytes64_inj_sr (hpB'.trans hpBytes.symm)
        have hcwsEq : cws' = cws := bytes64_inj_sr (hcB'.trans hcBytes.symm)
        subst hpwsEq; subst hcwsEq
        have hMEq : poolM' = poolM := by rw [hM', ← hFlagsW, ← hpoolM]
        subst hMEq
        have hNoShF : l0c1IsSharded flagsBit = false := by rwa [← hFlagsW]
        obtain ⟨hpHiB, hpBetaB, hpHiL, hpBetaL, _, _, hPFin, hValid, _, hInv⟩ := hForP P hdecP
        have hr := l0c1_empty_to_rashomon_opt (l0c1_poolInv_unsharded hFlagsW hNoShF hInv)
        have hdmin : l0c1HasMinEff flagsBit = true → 0 ≤ f64ValRat dminBit := fun hmf => by
          simp only [hmf, ↓reduceIte] at hDmOk; exact Rat.le_of_lt hDmOk.2
        have hpos0 : 0 < (decodePool P.p pHiWs pBetaWs poolLen).len := by
          simp only [decodePool, TopMPool.len, List.length_map, List.length_range]; omega
        have hcard0 : supportCount ((decodePool P.p pHiWs pBetaWs poolLen).beta 0) ≤ kBit.toNat :=
          l0c1CardMode_le (hr.1.2.1 0 hpos0).1.2.1
        dsimp only at hO; rw [hO] at houts
        refine ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
          poolLen, houts, ?_, ?_, ?_, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW, howL, how0, how4,
          how6, how7, hpHiL, hpBetaL, hpl1, hplM, hPFin, hValid,
          hPred hpos0 hcard0 fun {R} _ => ?_⟩
        · rw [houtEq, take_prefix_of_take_sr wb' (by omega)]; exact hows'
        · rw [houtEq, drop_take_of_take_sr wb' (by omega)]; exact hpHiB
        · rw [houtEq, drop_take_of_take_sr wb' (by omega)]; exact hpBetaB
        · have hArch := l0c1_rashomon_unbounded_lift_to_archimedean (R := R)
            hValid hdmin hr.1 hr.2.1 hr.2.2.1
          exact {
            len_le := hr.1.1
            entry_feas := fun a ha => (hArch.1 a ha).1
            entry_pHi := fun a ha => (hArch.1 a ha).2
            distinct_supp := hr.1.2.2.1
            sorted_pHi := hr.1.2.2.2
            in_pool_opt := fun a ha β hβ hs => (hArch.2.2 a ha β hβ hs).1
            out_pool_opt := fun β hβ hnot =>
              let r := hArch.2.1 β hβ hnot; ⟨r.1, r.2.1, r.2.2.1⟩ }⟩)
    hev

private theorem pwq_cert_to_ridge {P : UnifiedProb} {ch : PwqChannels P.n}
    (hValid : PwqValidChannels ch) {lam0 : RVec P.p}
    {flagsBit kBit dminBit tolBit : BitVec 64} {compId : Fin P.p → Nat}
    {poolM : Nat} {pool : TopMPool P.p} (hpos0 : 0 < pool.len)
    (hCert : ∀ {R : Type u} [ArchimedeanField R],
      TopMRashomonCertR (R := R)
        (PwqFeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId)
        (pwqL0ObjR P ch lam0) poolM pool (f64ValRat tolBit)) :
    PwqUniqueSuppRidgeR.{u} P ch lam0 flagsBit kBit dminBit tolBit compId poolM pool := by
  intro R _
  dsimp only
  intro hwire βStar hStar hmin
  have cert := hCert (R := R)
  have huniq := topm_wire_unique_hyp_R cert hwire
  have ⟨_, hsupp, _⟩ := topm_unique_support_R cert huniq hStar (hmin _ (cert.entry_feas 0 hpos0))
  refine ⟨hsupp, fun hauto ρS hρS => ?_⟩
  have hray := checker_sameSuppRayFeas_auto P (pwq1CardMode flagsBit kBit.toNat)
    (pwq1HasMinEff flagsBit) (pwq1HasCompDist flagsBit) (f64ValRat dminBit) compId
    (fun j => (hsupp j).symm) (cert.entry_feas 0 hpos0) hStar hauto
  exact (pwq_l0_topm_unique_opt_recovery_ridge_R P ch lam0 hValid cert huniq hStar hmin hray hρS).2

private theorem pwq_cert_to_rsc {P : UnifiedProb} {ch : PwqChannels P.n}
    (hValid : PwqValidChannels ch) {lam0 : RVec P.p}
    {flagsBit kBit dminBit tolBit : BitVec 64} {compId : Fin P.p → Nat}
    {poolM : Nat} {pool : TopMPool P.p} (hpos0 : 0 < pool.len)
    (hcard0 : supportCount (pool.beta 0) ≤ kBit.toNat)
    (hCert : ∀ {R : Type u} [ArchimedeanField R],
      TopMRashomonCertR (R := R)
        (PwqFeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId)
        (pwqL0ObjR P ch lam0) poolM pool (f64ValRat tolBit)) :
    PwqUniqueSuppRscR.{u} P ch lam0 flagsBit kBit dminBit tolBit compId poolM pool := by
  intro R _
  dsimp only
  intro hwire βStar hStar hmin
  have cert := hCert (R := R)
  have huniq := topm_wire_unique_hyp_R cert hwire
  have ⟨_, hsupp, _⟩ := topm_unique_support_R cert huniq hStar (hmin _ (cert.entry_feas 0 hpos0))
  refine ⟨hsupp, fun hauto w μQuad hrsc hmod => ?_⟩
  have hray := checker_sameSuppRayFeas_auto P (pwq1CardMode flagsBit kBit.toNat)
    (pwq1HasMinEff flagsBit) (pwq1HasCompDist flagsBit) (f64ValRat dminBit) compId
    (fun j => (hsupp j).symm) (cert.entry_feas 0 hpos0) hStar hauto
  exact (pwq_l0_topm_unique_opt_recovery_rsc_R P ch lam0 hValid cert huniq hrsc hcard0
    hStar hmin hray hmod).2

private theorem pwq_wp_recovery_of_spec (workLen outLen : Nat) (hout : outLen ≤ workLen)
    {Pred : ∀ (P : UnifiedProb), PwqChannels P.n → RVec P.p → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → (Fin P.p → Nat) → Nat → TopMPool P.p → Prop}
    (hPred : ∀ {P : UnifiedProb} {ch : PwqChannels P.n}
      {lam0 : RVec P.p} {flagsBit kBit dminBit tolBit : BitVec 64}
      {compId : Fin P.p → Nat} {poolM : Nat} {pool : TopMPool P.p},
      PwqValidChannels ch → 0 < pool.len → supportCount (pool.beta 0) ≤ kBit.toNat →
      (∀ {R : Type u} [ArchimedeanField R],
        TopMRashomonCertR (R := R)
          (PwqFeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId)
          (pwqL0ObjR P ch lam0) poolM pool (f64ValRat tolBit)) →
      Pred P ch lam0 flagsBit kBit dminBit tolBit compId poolM pool)
    {ins : Array (List UInt8)} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {D : PwqProbData} {poolM : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodePwqProbWords pws = some D)
    (hcBytes : bytes64 cws = ins[1])
    (hpoolM : poolM = pwq1PoolM (cws.getD 3 0#64))
    (houtFit : pwq1OutHdrBytes + 8 * poolM + 8 * (poolM * D.prob.p) ≤ outLen)
    (hdom : bwenPwqL0CheckerDom workLen outLen ins = true)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + bwenPwqL0CheckerImg.text.size < 2 ^ 64)
    (off : Nat)
    (hent : bwenPwqL0CheckerImg.entry? "bwen_pwq_l0_check_bytes" = some off)
    (hoff : off < bwenPwqL0CheckerImg.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenPwqL0CheckerImg baseAddr
      (bwenPwqL0CheckerAbi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenPwqL0CheckerImg baseAddr)
      (fun st =>
        st.pc = ra ∧
        x64Machine.abi.calleeSavedOk s st.data ∧
        x64Machine.abi.spRestored s st.data ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 1#64) ∧
        (st.data.regs.get64 .rax = 1#64 →
          PwqOutputRecovery D cws poolM st.data.dmem scrBufs
            (bwenPwqL0CheckerAbi workLen outLen) Pred))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  have hspec := bwenPwqL0CheckerX64_spec workLen outLen hout
  rcases hspec.2.2 with ⟨_, bound, hle, hM, _, hcall⟩
  obtain ⟨R', hconfB⟩ := hconf.shrink_bound hle hM
  have hev := hcall baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconfB
  exact eventually_weaken _ _ _ _
    (fun st ⟨hpc, hcal, hsp, ⟨outs, houts, hq⟩, _⟩ =>
      ⟨hpc, hcal, hsp, hq.1, fun hrc => by
        obtain ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
          poolLen, hO, hows, hpHi, hpBeta, hpHiL, hpBetaL, _, _, hTolW, hFlagsW, hKW, hDmW, hNcW,
          hNeW, _, _, _, howL, how0, how4, _, _, _, _, how6, how7, hpl1, hplM, hPFin, _, hValid,
          hPV, hArch⟩ :=
          (bwenPwqL0CheckerPost_to_arch.{u} hq).2 hrc hi pws cws D poolM hpBytes hdecP hcBytes
            hpoolM houtFit
        have hpos0 : 0 < (decodePool D.prob.p pHiWs pBetaWs poolLen).len := by
          simp only [decodePool, TopMPool.len, List.length_map, List.length_range]; omega
        have hcard0 :
            supportCount ((decodePool D.prob.p pHiWs pBetaWs poolLen).beta 0) ≤ kBit.toNat :=
          pwq1CardMode_le (hPV.2.1 0 hpos0).1.2.1
        dsimp only at hO; rw [hO] at houts
        refine ⟨outBs, ows, pHiWs, pBetaWs, tolBit, flagsBit, kBit, dminBit, nCompsBit, nEventsBit,
          poolLen, houts, hows, hpHi, hpBeta, hTolW, hFlagsW, hKW, hDmW, hNcW, hNeW,
          howL, how0, how4, how6, how7, hpHiL, hpBetaL, hpl1, hplM, hPFin, hValid,
          hPred D.hValid hpos0 hcard0 fun {R} _ => ?_⟩
        have hR := hArch (R := R)
        exact {
          len_le := hPV.1
          entry_feas := fun a ha => (hR.1 a ha).1
          entry_pHi := fun a ha => (hR.1 a ha).2
          distinct_supp := hPV.2.2.1
          sorted_pHi := hPV.2.2.2
          in_pool_opt := fun a ha β hβ hs => (hR.2.2 a ha β hβ hs).1
          out_pool_opt := fun β hβ hnot =>
            let r := hR.2.1 β hβ hnot; ⟨r.1, r.2.1, r.2.2.1⟩ }⟩)
    hev

/-! ## 3. AVX2 `bwenL0CardCheckerImg` Certified Unique-Support & Primal Recovery (`<= std3`) -/

/-- **AVX2 `L0C1` Closed x86-64 `Wp` — Unique-Support + Sharp `2 * tol` Residual & Ridge Recovery
over EVERY `[ArchimedeanField R]` (ZERO `hlo`/`hhi`/`hcurv`, `<= std3`).** -/
public theorem bwenL0CardCheckerX64_wp_unique_support_ridge (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) {ins : Array (List UInt8)} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1]) (hpoolM : poolM = l0c1PoolM (cws.getD 3 0#64))
    (hNoShard : l0c1IsSharded (cws.getD 3 0#64) = false)
    (houtFit : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outLen)
    (hdom : bwenL0CardCheckerDom workLen outLen ins = true) (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + bwenL0CardCheckerImg.text.size < 2 ^ 64) (off : Nat)
    (hent : bwenL0CardCheckerImg.entry? "bwen_l0_card_check_bytes" = some off)
    (hoff : off < bwenL0CardCheckerImg.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenL0CardCheckerImg baseAddr
      (bwenL0CardCheckerAbi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenL0CardCheckerImg baseAddr)
      (fun st =>
        st.pc = ra ∧ x64Machine.abi.calleeSavedOk s st.data ∧ x64Machine.abi.spRestored s st.data ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 1#64) ∧
        (st.data.regs.get64 .rax = 1#64 →
          L0C1OutputRecovery P cws poolM st.data.dmem scrBufs
            (bwenL0CardCheckerAbi workLen outLen) L0C1UniqueSuppRidgeR.{u}))
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
  l0c1_wp_recovery_of_spec.{u} (Pred := L0C1UniqueSuppRidgeR.{u})
    (fun hpos0 _ hCert => l0c1_cert_to_ridge.{u} hpos0 (fun {_R} _ => hCert))
    (bwenL0CardCheckerX64_spec workLen outLen hout)
    hi hpBytes hdecP hcBytes hpoolM hNoShard houtFit hdom baseAddr hfit off hent hoff
    inBufs scrBufs s ra Rframe hconf

/-- **AVX2 `L0C1` Closed x86-64 `Wp` — Unique-Support + Sharp `2 * tol` RSC Recovery (`ρ = 0`
Pure BSS Capable) over EVERY `[ArchimedeanField R]` (ZERO `hlo`/`hhi`/`hcurv`, `<= std3`).** -/
public theorem bwenL0CardCheckerX64_wp_unique_support_rsc (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) {ins : Array (List UInt8)} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1]) (hpoolM : poolM = l0c1PoolM (cws.getD 3 0#64))
    (hNoShard : l0c1IsSharded (cws.getD 3 0#64) = false)
    (houtFit : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outLen)
    (hdom : bwenL0CardCheckerDom workLen outLen ins = true) (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + bwenL0CardCheckerImg.text.size < 2 ^ 64) (off : Nat)
    (hent : bwenL0CardCheckerImg.entry? "bwen_l0_card_check_bytes" = some off)
    (hoff : off < bwenL0CardCheckerImg.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenL0CardCheckerImg baseAddr
      (bwenL0CardCheckerAbi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenL0CardCheckerImg baseAddr)
      (fun st =>
        st.pc = ra ∧ x64Machine.abi.calleeSavedOk s st.data ∧ x64Machine.abi.spRestored s st.data ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 1#64) ∧
        (st.data.regs.get64 .rax = 1#64 →
          L0C1OutputRecovery P cws poolM st.data.dmem scrBufs
            (bwenL0CardCheckerAbi workLen outLen) L0C1UniqueSuppRscR.{u}))
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
  l0c1_wp_recovery_of_spec.{u} (Pred := L0C1UniqueSuppRscR.{u})
    (fun hpos0 hcard0 hCert => l0c1_cert_to_rsc.{u} hpos0 hcard0 (fun {_R} _ => hCert))
    (bwenL0CardCheckerX64_spec workLen outLen hout)
    hi hpBytes hdecP hcBytes hpoolM hNoShard houtFit hdom baseAddr hfit off hent hoff
    inBufs scrBufs s ra Rframe hconf

/-- **AVX2 `L0C1` Closed x86-64 `Wp` — Unique-Support + Sharp `2 * tol` Subspace Depth-PSD
Recovery (`ρ = 0` Capable via `sdd_psd_split_quad_ge_R`) over EVERY `[ArchimedeanField R]`
(ZERO `hlo`/`hhi`/`hcurv`, `<= std3`).** -/
public theorem bwenL0CardCheckerX64_wp_unique_support_psd (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) {ins : Array (List UInt8)} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1]) (hpoolM : poolM = l0c1PoolM (cws.getD 3 0#64))
    (hNoShard : l0c1IsSharded (cws.getD 3 0#64) = false)
    (houtFit : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outLen)
    (hdom : bwenL0CardCheckerDom workLen outLen ins = true) (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + bwenL0CardCheckerImg.text.size < 2 ^ 64) (off : Nat)
    (hent : bwenL0CardCheckerImg.entry? "bwen_l0_card_check_bytes" = some off)
    (hoff : off < bwenL0CardCheckerImg.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenL0CardCheckerImg baseAddr
      (bwenL0CardCheckerAbi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenL0CardCheckerImg baseAddr)
      (fun st =>
        st.pc = ra ∧ x64Machine.abi.calleeSavedOk s st.data ∧ x64Machine.abi.spRestored s st.data ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 1#64) ∧
        (st.data.regs.get64 .rax = 1#64 →
          L0C1OutputRecovery P cws poolM st.data.dmem scrBufs
            (bwenL0CardCheckerAbi workLen outLen) L0C1UniqueSuppPsdR.{u}))
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
  l0c1_wp_recovery_of_spec.{u} (Pred := L0C1UniqueSuppPsdR.{u})
    (fun hpos0 _ hCert => l0c1_cert_to_psd.{u} hpos0 (fun {_R} _ => hCert))
    (bwenL0CardCheckerX64_spec workLen outLen hout)
    hi hpBytes hdecP hcBytes hpoolM hNoShard houtFit hdom baseAddr hfit off hent hoff
    inBufs scrBufs s ra Rframe hconf

/-! ## 4. EVEX-512 `bwenL0CardCheckerAvx512Img` Certified Unique-Support & Recovery (`<= std3`) -/

/-- **EVEX-512 `L0C1` Closed x86-64 `Wp` — Unique-Support + Sharp `2 * tol` Residual & Ridge
Recovery over EVERY `[ArchimedeanField R]` (ZERO `hlo`/`hhi`/`hcurv`, `<= std3`).** -/
public theorem bwenL0CardCheckerAvx512X64_wp_unique_support_ridge (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) {ins : Array (List UInt8)} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1]) (hpoolM : poolM = l0c1PoolM (cws.getD 3 0#64))
    (hNoShard : l0c1IsSharded (cws.getD 3 0#64) = false)
    (houtFit : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outLen)
    (hdom : bwenL0CardCheckerAvx512Dom workLen outLen ins = true) (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + bwenL0CardCheckerAvx512Img.text.size < 2 ^ 64) (off : Nat)
    (hent : bwenL0CardCheckerAvx512Img.entry? "bwen_l0_card_check_v8_bytes" = some off)
    (hoff : off < bwenL0CardCheckerAvx512Img.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenL0CardCheckerAvx512Img baseAddr
      (bwenL0CardCheckerAvx512Abi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenL0CardCheckerAvx512Img baseAddr)
      (fun st =>
        st.pc = ra ∧ x64Machine.abi.calleeSavedOk s st.data ∧ x64Machine.abi.spRestored s st.data ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 1#64) ∧
        (st.data.regs.get64 .rax = 1#64 →
          L0C1OutputRecovery P cws poolM st.data.dmem scrBufs
            (bwenL0CardCheckerAvx512Abi workLen outLen) L0C1UniqueSuppRidgeR.{u}))
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
  l0c1_wp_recovery_of_spec.{u} (Pred := L0C1UniqueSuppRidgeR.{u})
    (fun hpos0 _ hCert => l0c1_cert_to_ridge.{u} hpos0 (fun {_R} _ => hCert))
    (bwenL0CardCheckerAvx512X64_spec workLen outLen hout)
    hi hpBytes hdecP hcBytes hpoolM hNoShard houtFit hdom baseAddr hfit off hent hoff
    inBufs scrBufs s ra Rframe hconf

/-- **EVEX-512 `L0C1` Closed x86-64 `Wp` — Unique-Support + Sharp `2 * tol` RSC Recovery (`ρ = 0`
Pure BSS Capable) over EVERY `[ArchimedeanField R]` (ZERO `hlo`/`hhi`/`hcurv`, `<= std3`).** -/
public theorem bwenL0CardCheckerAvx512X64_wp_unique_support_rsc (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) {ins : Array (List UInt8)} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1]) (hpoolM : poolM = l0c1PoolM (cws.getD 3 0#64))
    (hNoShard : l0c1IsSharded (cws.getD 3 0#64) = false)
    (houtFit : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outLen)
    (hdom : bwenL0CardCheckerAvx512Dom workLen outLen ins = true) (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + bwenL0CardCheckerAvx512Img.text.size < 2 ^ 64) (off : Nat)
    (hent : bwenL0CardCheckerAvx512Img.entry? "bwen_l0_card_check_v8_bytes" = some off)
    (hoff : off < bwenL0CardCheckerAvx512Img.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenL0CardCheckerAvx512Img baseAddr
      (bwenL0CardCheckerAvx512Abi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenL0CardCheckerAvx512Img baseAddr)
      (fun st =>
        st.pc = ra ∧ x64Machine.abi.calleeSavedOk s st.data ∧ x64Machine.abi.spRestored s st.data ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 1#64) ∧
        (st.data.regs.get64 .rax = 1#64 →
          L0C1OutputRecovery P cws poolM st.data.dmem scrBufs
            (bwenL0CardCheckerAvx512Abi workLen outLen) L0C1UniqueSuppRscR.{u}))
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
  l0c1_wp_recovery_of_spec.{u} (Pred := L0C1UniqueSuppRscR.{u})
    (fun hpos0 hcard0 hCert => l0c1_cert_to_rsc.{u} hpos0 hcard0 (fun {_R} _ => hCert))
    (bwenL0CardCheckerAvx512X64_spec workLen outLen hout)
    hi hpBytes hdecP hcBytes hpoolM hNoShard houtFit hdom baseAddr hfit off hent hoff
    inBufs scrBufs s ra Rframe hconf

/-- **EVEX-512 `L0C1` Closed x86-64 `Wp` — Unique-Support + Sharp `2 * tol` Subspace Depth-PSD
Recovery (`ρ = 0` Capable via `sdd_psd_split_quad_ge_R`) over EVERY `[ArchimedeanField R]`
(ZERO `hlo`/`hhi`/`hcurv`, `<= std3`).** -/
public theorem bwenL0CardCheckerAvx512X64_wp_unique_support_psd (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) {ins : Array (List UInt8)} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = ins[1]) (hpoolM : poolM = l0c1PoolM (cws.getD 3 0#64))
    (hNoShard : l0c1IsSharded (cws.getD 3 0#64) = false)
    (houtFit : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outLen)
    (hdom : bwenL0CardCheckerAvx512Dom workLen outLen ins = true) (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + bwenL0CardCheckerAvx512Img.text.size < 2 ^ 64) (off : Nat)
    (hent : bwenL0CardCheckerAvx512Img.entry? "bwen_l0_card_check_v8_bytes" = some off)
    (hoff : off < bwenL0CardCheckerAvx512Img.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenL0CardCheckerAvx512Img baseAddr
      (bwenL0CardCheckerAvx512Abi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenL0CardCheckerAvx512Img baseAddr)
      (fun st =>
        st.pc = ra ∧ x64Machine.abi.calleeSavedOk s st.data ∧ x64Machine.abi.spRestored s st.data ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 1#64) ∧
        (st.data.regs.get64 .rax = 1#64 →
          L0C1OutputRecovery P cws poolM st.data.dmem scrBufs
            (bwenL0CardCheckerAvx512Abi workLen outLen) L0C1UniqueSuppPsdR.{u}))
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
  l0c1_wp_recovery_of_spec.{u} (Pred := L0C1UniqueSuppPsdR.{u})
    (fun hpos0 _ hCert => l0c1_cert_to_psd.{u} hpos0 (fun {_R} _ => hCert))
    (bwenL0CardCheckerAvx512X64_spec workLen outLen hout)
    hi hpBytes hdecP hcBytes hpoolM hNoShard houtFit hdom baseAddr hfit off hent hoff
    inBufs scrBufs s ra Rframe hconf

/-! ## 5. Standalone PWQ `bwenPwqL0CheckerImg` Certified Unique-Support & Recovery (`<= std3`) -/

/-- **Piecewise-Quadratic `PWC1` Closed x86-64 `Wp` — Unconditional Tobit/Huber/Expectile
Unique-Support + Sharp `2 * tol` Ridge Recovery over EVERY `[ArchimedeanField R]` (ZERO
`hlo`/`hhi`/`hcurv`, ZERO residual-clipping hypotheses, `<= std3`).** -/
public theorem bwenPwqL0CheckerX64_wp_unique_support_ridge (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) {ins : Array (List UInt8)} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {D : PwqProbData} {poolM : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodePwqProbWords pws = some D)
    (hcBytes : bytes64 cws = ins[1]) (hpoolM : poolM = pwq1PoolM (cws.getD 3 0#64))
    (houtFit : pwq1OutHdrBytes + 8 * poolM + 8 * (poolM * D.prob.p) ≤ outLen)
    (hdom : bwenPwqL0CheckerDom workLen outLen ins = true) (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + bwenPwqL0CheckerImg.text.size < 2 ^ 64) (off : Nat)
    (hent : bwenPwqL0CheckerImg.entry? "bwen_pwq_l0_check_bytes" = some off)
    (hoff : off < bwenPwqL0CheckerImg.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenPwqL0CheckerImg baseAddr
      (bwenPwqL0CheckerAbi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenPwqL0CheckerImg baseAddr)
      (fun st =>
        st.pc = ra ∧ x64Machine.abi.calleeSavedOk s st.data ∧ x64Machine.abi.spRestored s st.data ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 1#64) ∧
        (st.data.regs.get64 .rax = 1#64 →
          PwqOutputRecovery D cws poolM st.data.dmem scrBufs
            (bwenPwqL0CheckerAbi workLen outLen) PwqUniqueSuppRidgeR.{u}))
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
  pwq_wp_recovery_of_spec.{u} workLen outLen hout (Pred := PwqUniqueSuppRidgeR.{u})
    (fun hValid hpos0 _ hCert => pwq_cert_to_ridge.{u} hValid hpos0 (fun {_R} _ => hCert))
    hi hpBytes hdecP hcBytes hpoolM houtFit hdom baseAddr hfit off hent hoff
    inBufs scrBufs s ra Rframe hconf

/-- **Piecewise-Quadratic `PWC1` Closed x86-64 `Wp` — Unique-Support + Sharp `2 * tol` Weighted
Unclipped-Channel RSC Recovery (`ρ = 0` Capable) over EVERY `[ArchimedeanField R]` (ZERO
`hlo`/`hhi`/`hcurv`, `<= std3`).** -/
public theorem bwenPwqL0CheckerX64_wp_unique_support_rsc (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) {ins : Array (List UInt8)} (hi : 1 < ins.size)
    {pws cws : List (BitVec 64)} {D : PwqProbData} {poolM : Nat}
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodePwqProbWords pws = some D)
    (hcBytes : bytes64 cws = ins[1]) (hpoolM : poolM = pwq1PoolM (cws.getD 3 0#64))
    (houtFit : pwq1OutHdrBytes + 8 * poolM + 8 * (poolM * D.prob.p) ≤ outLen)
    (hdom : bwenPwqL0CheckerDom workLen outLen ins = true) (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + bwenPwqL0CheckerImg.text.size < 2 ^ 64) (off : Nat)
    (hent : bwenPwqL0CheckerImg.entry? "bwen_pwq_l0_check_bytes" = some off)
    (hoff : off < bwenPwqL0CheckerImg.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (Rframe : Mem 64 → Prop)
    (hconf : X64ConformingCall bwenPwqL0CheckerImg baseAddr
      (bwenPwqL0CheckerAbi workLen outLen) ins inBufs scrBufs s ra maxNativeStack Rframe) :
    Eventually (byteStep1 bwenPwqL0CheckerImg baseAddr)
      (fun st =>
        st.pc = ra ∧ x64Machine.abi.calleeSavedOk s st.data ∧ x64Machine.abi.spRestored s st.data ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 1#64) ∧
        (st.data.regs.get64 .rax = 1#64 →
          PwqOutputRecovery D cws poolM st.data.dmem scrBufs
            (bwenPwqL0CheckerAbi workLen outLen) PwqUniqueSuppRscR.{u}))
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
  pwq_wp_recovery_of_spec.{u} workLen outLen hout (Pred := PwqUniqueSuppRscR.{u})
    (fun hValid hpos0 hcard0 hCert => pwq_cert_to_rsc.{u} hValid hpos0 hcard0 (fun {_R} _ => hCert))
    hi hpBytes hdecP hcBytes hpoolM houtFit hdom baseAddr hfit off hent hoff
    inBufs scrBufs s ra Rframe hconf

/-! ## 6. Strict `<= std3` Kernel Axiom Guards -/

#assert_std3 TopMWireUniqueHyp
#assert_std3 L0C1UniqueSuppRidgeR
#assert_std3 L0C1UniqueSuppRscR
#assert_std3 L0C1UniqueSuppPsdR
#assert_std3 L0C1OutputRecovery
#assert_std3 PwqUniqueSuppRidgeR
#assert_std3 PwqUniqueSuppRscR
#assert_std3 PwqOutputRecovery
#assert_std3 bwenL0CardCheckerX64_wp_unique_support_ridge
#assert_std3 bwenL0CardCheckerX64_wp_unique_support_rsc
#assert_std3 bwenL0CardCheckerX64_wp_unique_support_psd
#assert_std3 bwenL0CardCheckerAvx512X64_wp_unique_support_ridge
#assert_std3 bwenL0CardCheckerAvx512X64_wp_unique_support_rsc
#assert_std3 bwenL0CardCheckerAvx512X64_wp_unique_support_psd
#assert_std3 bwenPwqL0CheckerX64_wp_unique_support_ridge
#assert_std3 bwenPwqL0CheckerX64_wp_unique_support_rsc

end LeanQbe.T.Examples.NumOpt.Amd64.SupportRecovery
