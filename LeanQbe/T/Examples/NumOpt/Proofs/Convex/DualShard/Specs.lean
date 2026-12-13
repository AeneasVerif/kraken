/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Src.Convex.DualShard
public import LeanQbe.T.Examples.NumOpt.Spec.WireShard
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.ProjectElab

/-!
# `NumOpt.Proofs.DualShard.Specs`: Hoisted Canonical Specs for `bwen_dual_shard.h` (`44` Fns)

Decouples all parallel `Proofs/Convex/DualShard/*` proof leaves by hosting:
1. Exact LP64 struct layout (`BwenDsOutStruct`, `BwenDsOutMem`, `21 × 8 = 168` bytes) alongside
   `BwenProbStruct`/`ProbBufs`/`ProbMem`/`ParsedProbLayout` reused from `Common`/`CheckerSpecs`.
2. Decomposed 1-pass validation predicates (`ValidatedMeta`, `ValidatedColMeta`, `ValidatedColX`,
   `ColBoxFeas`) allowing each shard worker to certify its own column slice `[j0, j1)` with ZERO
   separate `bwen_validate_prob` scan of `X`.
3. Byte-level certified witnesses (`BwenDsWorkerWitness`, `BwenDsReduceWitness`,
   `BwenDsSingleWitness`) and canonical `Spec`s for all `26` fns on top of `iv64Specs` (`18` fns).
4. `bwenDualShardSpecs`, `bwenDualShardEnv`, `bwenDualShardFns_eq` (`c0_kernel_rfl`),
   acyclicity, well-formedness, and `O(1)` capability extractors.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.DualShard
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs

@[expose] public section

/-! ## 1. Constants & Exact LP64 `BwenDsOut` Struct Layout -/

def bwenDsShardHdrBytes : Nat := 64
def bwenDsReqHdrBytes : Nat := 32
def bwenDsRedHdrBytes : Nat := 24
def bwenDsFixedWorkBytes : Nat := 400
def bwenDsFlagColMode : BitVec 64 := 1#64
def bwenDsFlagScreen : BitVec 64 := 2#64

/-- Pure 21-word model of `BwenDsOut` (`bwen_dual_shard.h`, `sizeof = 168`). -/
structure BwenDsOutStruct where
  D_lo : BitVec 64
  P_hi : BitVec 64
  gap_hi : BitVec 64
  rad_hi : BitVec 64
  tmp_lo : BitVec 64
  tmp_hi : BitVec 64
  inv_1mc_hi : BitVec 64
  ct_hi : BitVec 64
  eta_n : BitVec 64
  partial_conj_hi : BitVec 64
  partial_reg_hi : BitVec 64
  pS4 : BitVec 64
  pA2_4 : BitVec 64
  pCacheVlo : BitVec 64
  pCacheVhi : BitVec 64
  pCacheCn : BitVec 64
  pScreenOut : BitVec 64
  screenBase : BitVec 64
  certified : BitVec 64
  screenedCount : BitVec 64
  errCode : BitVec 64
  deriving DecidableEq, Repr

def BwenDsOutStruct.toWords (s : BwenDsOutStruct) : List (BitVec 64) :=
  [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi, s.tmp_lo, s.tmp_hi,
   s.inv_1mc_hi, s.ct_hi, s.eta_n, s.partial_conj_hi, s.partial_reg_hi,
   s.pS4, s.pA2_4, s.pCacheVlo, s.pCacheVhi, s.pCacheCn,
   s.pScreenOut, s.screenBase, s.certified, s.screenedCount, s.errCode]

def BwenDsOutMem (addr : BitVec 64) (s : BwenDsOutStruct) : Mem 64 → Prop :=
  array64 addr s.toWords

theorem bwenDsOutStruct_toWords_length (s : BwenDsOutStruct) : s.toWords.length = 21 := rfl

/-! ## 2. Decomposed 1-Pass Validation & Context Predicates -/

/-- `O(n + ng)` metadata validity (ZERO scan of `X`): dimensions, non-null pointers, backing array
lengths, `y[0..n)` finiteness, and valid strictly increasing group partition when `ng > 0`. -/
def ValidatedMeta (ps : BwenProbStruct) (pb : ProbBufs) : Prop :=
  1 ≤ ps.n.toNat ∧ ps.n.toNat ≤ bwenMaxDim ∧
  1 ≤ ps.p.toNat ∧ ps.p.toNat ≤ bwenMaxDim ∧
  ps.nGroups.toNat ≤ ps.p.toNat ∧
  ps.pX ≠ 0#64 ∧ ps.pY ≠ 0#64 ∧ ps.pLamPos ≠ 0#64 ∧ ps.pLamNeg ≠ 0#64 ∧
  ps.pRho ≠ 0#64 ∧ ps.pLo ≠ 0#64 ∧ ps.pHi ≠ 0#64 ∧
  pb.xWs.length = ps.n.toNat * ps.p.toNat ∧
  pb.yWs.length = ps.n.toNat ∧
  pb.lpWs.length = ps.p.toNat ∧ pb.lnWs.length = ps.p.toNat ∧
  pb.rhoWs.length = ps.p.toNat ∧ pb.loWs.length = ps.p.toNat ∧ pb.hiWs.length = ps.p.toNat ∧
  (∀ i : Fin ps.n.toNat, f64IsFinite (pb.yWs.getD i.val 0#64) = true) ∧
  (ps.nGroups.toNat > 0 →
    ps.pGroupPtr ≠ 0#64 ∧ ps.pGroupKind ≠ 0#64 ∧ ps.pGroupW ≠ 0#64 ∧
    pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
    pb.gKindWs.length = ps.nGroups.toNat ∧
    pb.gWws.length = ps.nGroups.toNat ∧
    (pb.gPtrWs.getD 0 0#32).toNat = 0 ∧
    (pb.gPtrWs.getD ps.nGroups.toNat 0#32).toNat = ps.p.toNat ∧
    ∀ g : Fin ps.nGroups.toNat,
      (pb.gPtrWs.getD g.val 0#32).toNat < (pb.gPtrWs.getD (g.val + 1) 0#32).toNat ∧
      (pb.gPtrWs.getD (g.val + 1) 0#32).toNat ≤ ps.p.toNat ∧
      (decodeBlockKind (pb.gKindWs.getD g.val 0#32).toNat).isSome = true ∧
      f64IsFinite (pb.gWws.getD g.val 0#64) = true ∧
      0 ≤ f64ValRat (pb.gWws.getD g.val 0#64))

/-- Effective group count of a `BwenProbStruct` (`1` when `nGroups = 0`, else `nGroups`). -/
def psEffNg (ps : BwenProbStruct) : Nat :=
  if ps.nGroups.toNat == 0 then 1 else ps.nGroups.toNat

/-- Start column index of group `g` in `(ps, pb)`. -/
def psGrpStart (ps : BwenProbStruct) (pb : ProbBufs) (g : Nat) : Nat :=
  if ps.nGroups.toNat == 0 then 0 else (pb.gPtrWs.getD g 0#32).toNat

/-- Exclusive end column index of group `g` in `(ps, pb)`. -/
def psGrpEnd (ps : BwenProbStruct) (pb : ProbBufs) (g : Nat) : Nat :=
  if ps.nGroups.toNat == 0 then ps.p.toNat else (pb.gPtrWs.getD (g + 1) 0#32).toNat

/-- Per-column parameter validity (finite nonnegative `lp, ln, rho`, valid ordered `[lo, hi]`). -/
def ValidatedColMeta (pb : ProbBufs) (j : Nat) : Prop :=
  let wLp := pb.lpWs.getD j 0#64
  let wLn := pb.lnWs.getD j 0#64
  let wRh := pb.rhoWs.getD j 0#64
  let wLo := pb.loWs.getD j 0#64
  let wHi := pb.hiWs.getD j 0#64
  f64IsFinite wLp = true ∧ 0 ≤ f64ValRat wLp ∧
  f64IsFinite wLn = true ∧ 0 ≤ f64ValRat wLn ∧
  f64IsFinite wRh = true ∧ 0 ≤ f64ValRat wRh ∧
  ∃ loO hiO : Option Rat,
    decodeLoBound wLo = some loO ∧ decodeHiBound wHi = some hiO ∧
    optBoundLe loO hiO = true

/-- Per-column `X[:, j]` finiteness (`n` entries certified finite by `iv_dot4_and_norm`). -/
def ValidatedColX (pb : ProbBufs) (n j : Nat) : Prop :=
  ∀ i : Fin n, f64IsFinite (pb.xWs.getD (j * n + i.val) 0#64) = true

/-- Per-coordinate primal finiteness and box feasibility relative to `pb.loWs[j], pb.hiWs[j]`. -/
def ColBoxFeas (pb : ProbBufs) (j : Nat) (bj : BitVec 64) : Prop :=
  f64IsFinite bj = true ∧
  ∃ loO hiO : Option Rat,
    decodeLoBound (pb.loWs.getD j 0#64) = some loO ∧
    decodeHiBound (pb.hiWs.getD j 0#64) = some hiO ∧
    loSat loO (f64ValRat bj) ∧ hiSat hiO (f64ValRat bj)

/-- Sound Cauchy-Schwarz error context stored in `BwenDsOutStruct` for `thetaWs` of length `n`. -/
def DualCtxSound (n : Nat) (thetaWs : List (BitVec 64)) (out : BwenDsOutStruct) : Prop :=
  thetaWs.length = n ∧
  (∀ i : Fin n, f64IsFinite (thetaWs.getD i.val 0#64) = true) ∧
  f64IsFinite out.inv_1mc_hi = true ∧ 0 ≤ f64ValRat out.inv_1mc_hi ∧
  f64IsFinite out.ct_hi = true ∧ 0 ≤ f64ValRat out.ct_hi ∧
  f64IsFinite out.eta_n = true ∧ 0 ≤ f64ValRat out.eta_n ∧
  ∃ (tau_hi nu_hi denom_lo coeff_hi one_m_c_lo : BitVec 64),
    f64IsFinite tau_hi = true ∧ 0 ≤ f64ValRat tau_hi ∧
    normSq (fun i : Fin n => f64ValRat (thetaWs.getD i.val 0#64)) ≤ ratSq (f64ValRat tau_hi) ∧
    (n : Rat) * u64 ≤ f64ValRat nu_hi ∧
    f64ValRat denom_lo ≤ 1 - f64ValRat nu_hi ∧ 0 < f64ValRat denom_lo ∧
    f64ValRat nu_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi ∧
    ((n : Rat) * eta64) / f64ValRat denom_lo ≤ f64ValRat out.eta_n ∧
    f64ValRat one_m_c_lo ≤ 1 - f64ValRat coeff_hi ∧ 0 < f64ValRat one_m_c_lo ∧
    1 / f64ValRat one_m_c_lo ≤ f64ValRat out.inv_1mc_hi ∧
    f64ValRat coeff_hi * f64ValRat tau_hi ≤ f64ValRat out.ct_hi

/-- Scratch/optional-array footprint attached to `BwenDsOutStruct` (s4, a2_4, optional cache &
inline screen). -/
structure DsAuxBufs where
  s4Ws : List (BitVec 64)
  a2Ws : List (BitVec 64)
  vloWs : List (BitVec 64)
  vhiWs : List (BitVec 64)
  cnWs : List (BitVec 64)
  scrBs : List (BitVec 8)

def DsAuxMem (out : BwenDsOutStruct) (ab : DsAuxBufs) : Mem 64 → Prop :=
  array64 out.pS4 ab.s4Ws ⋆
  array64 out.pA2_4 ab.a2Ws ⋆
  (if out.pCacheVlo = 0#64 then emp
   else array64 out.pCacheVlo ab.vloWs ⋆ array64 out.pCacheVhi ab.vhiWs ⋆
        array64 out.pCacheCn ab.cnWs) ⋆
  (if out.pScreenOut = 0#64 then emp else array (t := i8) out.pScreenOut ab.scrBs)

/-- Preserves immutable pointer & dual-ctx fields of `BwenDsOutStruct`. -/
def DsOutMetaEq (a b : BwenDsOutStruct) : Prop :=
  a.inv_1mc_hi = b.inv_1mc_hi ∧ a.ct_hi = b.ct_hi ∧ a.eta_n = b.eta_n ∧
  a.pS4 = b.pS4 ∧ a.pA2_4 = b.pA2_4 ∧
  a.pCacheVlo = b.pCacheVlo ∧ a.pCacheVhi = b.pCacheVhi ∧ a.pCacheCn = b.pCacheCn ∧
  a.pScreenOut = b.pScreenOut ∧ a.screenBase = b.screenBase

/-- Validated column-slice conjugate & regularizer witness for a BWEN slice `[j0, j1)`. -/
def BwenSliceCertified (P : UnifiedProb) (betaWs thetaWs : List (BitVec 64))
    (j0 j1 : Nat) (conjHi regHi : BitVec 64) : Prop :=
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  f64IsFinite conjHi = true ∧ f64IsFinite regHi = true ∧
  (∃ c : Fin P.p → Rat,
    (∀ j : Fin P.p, j0 ≤ j.val → j.val < j1 →
      ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
        P.xtVec θ j * z ≤ P.penCoord j z + c j) ∧
    rangeSum j0 j1 c ≤ f64ValRat conjHi) ∧
  rangeSum j0 j1 (fun j => P.penCoord j (β j)) ≤ f64ValRat regHi

/-- Validated single-group conjugate & block-penalty witness for group `g`. -/
def GroupCertified (P : UnifiedProb) (betaWs thetaWs : List (BitVec 64))
    (g : Fin P.effNg) (conjHi regHi : BitVec 64) : Prop :=
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  f64IsFinite conjHi = true ∧ f64IsFinite regHi = true ∧
  P.BlockConjBound g (P.xtVec θ) (f64ValRat conjHi) ∧
  ∃ sg : Rat,
    0 ≤ sg ∧ rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) ≤ ratSq sg ∧
    P.blockPen g β sg ≤ f64ValRat regHi

/-- Validated multi-group slice `[g0, g1)` conjugate & block-penalty witness. -/
def GroupSliceCertified (P : UnifiedProb) (betaWs thetaWs : List (BitVec 64))
    (g0 g1 : Nat) (conjHi regHi : BitVec 64) : Prop :=
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  f64IsFinite conjHi = true ∧ f64IsFinite regHi = true ∧
  ShardConjBound P θ g0 g1 (f64ValRat conjHi) ∧
  ∃ sβ : Fin P.effNg → Rat,
    (∀ g : Fin P.effNg, g0 ≤ g.val → g.val < g1 →
      0 ≤ sβ g ∧ rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) ≤ ratSq (sβ g)) ∧
    rangeSum g0 g1 (fun g => P.blockPen g β (sβ g)) ≤ f64ValRat regHi

/-! ## 3. Canonical Function Specs (`26` Functions in `bwen_dual_shard.h`) -/

/-- `iv_dot4_and_norm_f64`: 4-column AVX2 `v4f64` fused dot + self-norm-squared with free
finiteness of all `4 * n` entries of `X_base`. -/
def ivDot4AndNormF64Spec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (xBasePtr, thPtr, n, s4Ptr, a2Ptr, ()) m Q _ =>
    ∃ (x4Ws thWs s4_0 a2_0 : List (BitVec 64)) (R : Mem 64 → Prop),
      (array64 s4Ptr s4_0 ⋆ array64 a2Ptr a2_0 ⋆ R) m ∧
      (∀ mR, R mR →
        (∃ Rx, (array64 xBasePtr x4Ws ⋆ Rx) mR) ∧
        (∃ Rt, (array64 thPtr thWs ⋆ Rt) mR)) ∧
      x4Ws.length = 4 * n.toNat ∧ thWs.length = n.toNat ∧
      s4_0.length = 4 ∧ a2_0.length = 4 ∧ n.toNat < 2 ^ 58 ∧
      ∀ (ok : Bool) (s4' a2' : List (BitVec 64)) (m' : Mem 64),
        s4'.length = 4 → a2'.length = 4 →
        (array64 s4Ptr s4' ⋆ array64 a2Ptr a2' ⋆ R) m' →
        (ok = true →
          (∀ i : Fin n.toNat, f64IsFinite (thWs.getD i.val 0#64) = true) ∧
          ∀ k : Fin 4,
            let sk := s4'.getD k.val 0#64
            let a2k := a2'.getD k.val 0#64
            let xkVec : RVec n.toNat :=
              fun i => f64ValRat (x4Ws.getD (k.val * n.toNat + i.val) 0#64)
            let tVec : RVec n.toNat := fun i => f64ValRat (thWs.getD i.val 0#64)
            f64IsFinite sk = true ∧ f64IsFinite a2k = true ∧ 0 ≤ f64ValRat a2k ∧
            (∀ i : Fin n.toNat, f64IsFinite (x4Ws.getD (k.val * n.toNat + i.val) 0#64) = true) ∧
            (∃ d c_eta, d ≤ n.toNat ∧ c_eta ≤ (n.toNat : Rat) * ratPow (1 + u64) d ∧
              (f64ValRat sk - dot xkVec tVec).abs ≤
                (ratPow (1 + u64) d - 1) * finSum (fun i => (xkVec i * tVec i).abs) +
                  c_eta * eta64) ∧
            (∃ d c_eta, d ≤ n.toNat ∧ c_eta ≤ (n.toNat : Rat) * ratPow (1 + u64) d ∧
              (f64ValRat a2k - normSq xkVec).abs ≤
                (ratPow (1 + u64) d - 1) * normSq xkVec + c_eta * eta64)) →
        Q (ok, ()) m'

def bwenDsValidateMetaSpec : Spec [i64] [.bool] :=
  fun (probPtr, ()) m Q _ =>
    (probPtr = 0#64 → Q (false, ()) m) ∧
    (probPtr ≠ 0#64 →
      ∃ (ps : BwenProbStruct) (pb : ProbBufs) (R : Mem 64 → Prop),
        (ProbMem probPtr ps pb ⋆ R) m ∧
        (ps.n.toNat ≤ bwenMaxDim → ps.p.toNat ≤ bwenMaxDim →
          pb.xWs.length = ps.n.toNat * ps.p.toNat ∧ pb.yWs.length = ps.n.toNat ∧
          pb.lpWs.length = ps.p.toNat ∧ pb.lnWs.length = ps.p.toNat ∧
          pb.rhoWs.length = ps.p.toNat ∧ pb.loWs.length = ps.p.toNat ∧
          pb.hiWs.length = ps.p.toNat ∧
          (ps.nGroups.toNat > 0 → ps.nGroups.toNat ≤ ps.p.toNat →
            pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
            pb.gKindWs.length = ps.nGroups.toNat ∧
            pb.gWws.length = ps.nGroups.toNat)) ∧
        ∀ ok : Bool, (ok = true → ValidatedMeta ps pb) → Q (ok, ()) m)

def bwenDsValidateColMetaSpec : Spec [i64, i64, f64] [.bool] :=
  fun (probPtr, j, bj, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ R) m ∧
      ValidatedMeta ps pb ∧ j.toNat < ps.p.toNat ∧
      ∀ ok : Bool,
        (ok = true → ValidatedColMeta pb j.toNat ∧ ColBoxFeas pb j.toNat bj) →
        Q (ok, ()) m

def bwenDsCoordRegHiSpec : Spec [i64, i64, f64] [f64] :=
  fun (probPtr, j, bj, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ R) m ∧
      ValidatedMeta ps pb ∧ j.toNat < ps.p.toNat ∧
      ValidatedColMeta pb j.toNat ∧ f64IsFinite bj = true ∧
      ∀ r : BitVec 64,
        (f64IsFinite r = true →
          ∀ (P : UnifiedProb), ValidatedProb ps pb P →
            ∀ hj : j.toNat < P.p, P.penCoord ⟨j.toNat, hj⟩ (f64ValRat bj) ≤ f64ValRat r) →
        Q (r, ()) m

def bwenDsSetupDualCtxSpec : Spec [i64, i64, i64] [.bool] :=
  fun (probPtr, thetaPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (thetaWs : List (BitVec 64))
      (out0 : BwenDsOutStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out0 ⋆ R) m ∧
      ValidatedMeta ps pb ∧ thetaWs.length = ps.n.toNat ∧
      ∀ (ok : Bool) (out' : BwenDsOutStruct) (m' : Mem 64),
        out'.pS4 = out0.pS4 → out'.pA2_4 = out0.pA2_4 →
        out'.pCacheVlo = out0.pCacheVlo → out'.pCacheVhi = out0.pCacheVhi →
        out'.pCacheCn = out0.pCacheCn →
        out'.pScreenOut = out0.pScreenOut → out'.screenBase = out0.screenBase →
        (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out' ⋆ R) m' →
        (ok = true → DualCtxSound ps.n.toNat thetaWs out') →
        Q (ok, ()) m'

def bwenDsDualFitLoSpec : Spec [i64, i64, i64] [f64] :=
  fun (probPtr, thetaPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (thetaWs : List (BitVec 64))
      (out0 : BwenDsOutStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out0 ⋆ R) m ∧
      ValidatedMeta ps pb ∧ thetaWs.length = ps.n.toNat ∧
      ∀ (fitLo : BitVec 64) (out' : BwenDsOutStruct) (m' : Mem 64),
        DsOutMetaEq out' out0 →
        (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out' ⋆ R) m' →
        (f64IsFinite fitLo = true →
          (∀ i : Fin ps.n.toNat, f64IsFinite (thetaWs.getD i.val 0#64) = true) ∧
          ∀ (P : UnifiedProb), ValidatedProb ps pb P →
            let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
            f64ValRat fitLo ≤ dot P.y θ - (1 / 2) * normSq θ) →
        Q (fitLo, ()) m'

def bwenDsEncloseColSpec : Spec [f64, f64, i64] [f64] :=
  fun (s, a2, outPtr, ()) m Q _ =>
    ∃ (out0 : BwenDsOutStruct) (R : Mem 64 → Prop),
      (BwenDsOutMem outPtr out0 ⋆ R) m ∧
      ∀ (cn : BitVec 64) (out' : BwenDsOutStruct) (m' : Mem 64),
        DsOutMetaEq out' out0 →
        out'.rad_hi = out0.rad_hi → out'.screenedCount = out0.screenedCount →
        out'.partial_reg_hi = out0.partial_reg_hi →
        (BwenDsOutMem outPtr out' ⋆ R) m' →
        (f64IsFinite cn = true →
          f64IsFinite out'.tmp_lo = true ∧ f64IsFinite out'.tmp_hi = true ∧
          0 ≤ f64ValRat cn ∧
          (0 ≤ f64ValRat out0.inv_1mc_hi → 0 ≤ f64ValRat out0.ct_hi →
            ∃ errHi : BitVec 64,
              f64IsFinite errHi = true ∧
              f64ValRat out0.inv_1mc_hi * (f64ValRat a2 + f64ValRat out0.eta_n) ≤
                ratSq (f64ValRat cn) ∧
              f64ValRat out0.ct_hi * f64ValRat cn + f64ValRat out0.eta_n ≤ f64ValRat errHi ∧
              f64ValRat out'.tmp_lo ≤ f64ValRat s - f64ValRat errHi ∧
              f64ValRat s + f64ValRat errHi ≤ f64ValRat out'.tmp_hi)) →
        Q (cn, ()) m'

def bwenDsEncloseCacheSpec : Spec [f64, f64, i64, i64] [.bool] :=
  fun (s, a2, j, outPtr, ()) m Q _ =>
    ∃ (out0 : BwenDsOutStruct) (vloWs vhiWs cnWs : List (BitVec 64)) (R : Mem 64 → Prop),
      (BwenDsOutMem outPtr out0 ⋆
        (if out0.pCacheVlo = 0#64 then emp
         else array64 out0.pCacheVlo vloWs ⋆ array64 out0.pCacheVhi vhiWs ⋆
              array64 out0.pCacheCn cnWs) ⋆ R) m ∧
      (out0.pCacheVlo ≠ 0#64 → j.toNat < vloWs.length ∧ vhiWs.length = vloWs.length ∧
        cnWs.length = vloWs.length) ∧
      ∀ (ok : Bool) (out' : BwenDsOutStruct) (vlo' vhi' cn' : List (BitVec 64)) (m' : Mem 64),
        DsOutMetaEq out' out0 →
        out'.partial_reg_hi = out0.partial_reg_hi →
        vlo'.length = vloWs.length → vhi'.length = vhiWs.length → cn'.length = cnWs.length →
        (BwenDsOutMem outPtr out' ⋆
          (if out0.pCacheVlo = 0#64 then emp
           else array64 out0.pCacheVlo vlo' ⋆ array64 out0.pCacheVhi vhi' ⋆
                array64 out0.pCacheCn cn') ⋆ R) m' →
        (ok = true →
          f64IsFinite out'.tmp_lo = true ∧ f64IsFinite out'.tmp_hi = true ∧
          (0 ≤ f64ValRat out0.inv_1mc_hi → 0 ≤ f64ValRat out0.ct_hi →
            ∃ errHi ca : BitVec 64,
              f64IsFinite errHi = true ∧ f64IsFinite ca = true ∧ 0 ≤ f64ValRat ca ∧
              f64ValRat out0.inv_1mc_hi * (f64ValRat a2 + f64ValRat out0.eta_n) ≤
                ratSq (f64ValRat ca) ∧
              f64ValRat out0.ct_hi * f64ValRat ca + f64ValRat out0.eta_n ≤ f64ValRat errHi ∧
              f64ValRat out'.tmp_lo ≤ f64ValRat s - f64ValRat errHi ∧
              f64ValRat s + f64ValRat errHi ≤ f64ValRat out'.tmp_hi)) →
        Q (ok, ()) m'

def bwenDsCoordConjHiSpec : Spec [i64, i64, f64, f64] [f64] :=
  fun (probPtr, j, vLo, vHi, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ R) m ∧
      ValidatedMeta ps pb ∧ j.toNat < ps.p.toNat ∧ ValidatedColMeta pb j.toNat ∧
      ∀ r : BitVec 64,
        (f64IsFinite r = true →
          f64IsFinite vLo = true ∧ f64IsFinite vHi = true ∧
          ∀ (P : UnifiedProb), ValidatedProb ps pb P →
            ∀ (hj : j.toNat < P.p) (v z : Rat),
              f64ValRat vLo ≤ v → v ≤ f64ValRat vHi →
              loSat (P.lo ⟨j.toNat, hj⟩) z → hiSat (P.hi ⟨j.toNat, hj⟩) z →
              v * z ≤ P.penCoord ⟨j.toNat, hj⟩ z + f64ValRat r) →
        Q (r, ()) m

def bwenDsGroupIsPureSpec : Spec [i64, i64, i64] [.bool] :=
  fun (probPtr, g0, g1, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ R) m ∧
      ValidatedMeta ps pb ∧ g0.toNat ≤ g1.toNat ∧ g1.toNat ≤ ps.p.toNat ∧
      ∀ ok : Bool,
        (ok = true → ∀ (P : UnifiedProb), ValidatedProb ps pb P →
          ∀ j : Fin P.p, g0.toNat ≤ j.val → j.val < g1.toNat →
            P.rho j = 0 ∧ P.lo j = none ∧ P.hi j = none) →
        Q (ok, ()) m

def bwenDsScreenCoordBwenSpec : Spec [i64, i64, f64, f64, f64, i64] [i8] :=
  fun (probPtr, j, _vLo, _vHi, _cnHi, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (out0 : BwenDsOutStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ BwenDsOutMem outPtr out0 ⋆ R) m ∧
      ValidatedMeta ps pb ∧ j.toNat < ps.p.toNat ∧
      ∀ r : BitVec 8, Q (r, ()) m

def bwenDsBwenColFinishSpec : Spec [i64, i64, f64, f64, i64, i64] [f64] :=
  fun (probPtr, j, s, a2, thetaPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (thetaWs : List (BitVec 64))
      (out0 : BwenDsOutStruct) (ab : DsAuxBufs) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out0 ⋆ DsAuxMem out0 ab ⋆ R) m ∧
      ValidatedMeta ps pb ∧ DualCtxSound ps.n.toNat thetaWs out0 ∧
      j.toNat < ps.p.toNat ∧ ValidatedColMeta pb j.toNat ∧ ValidatedColX pb ps.n.toNat j.toNat ∧
      (out0.pCacheVlo ≠ 0#64 →
        ab.vloWs.length = ps.p.toNat ∧ ab.vhiWs.length = ps.p.toNat ∧
        ab.cnWs.length = ps.p.toNat) ∧
      (out0.pScreenOut ≠ 0#64 →
        out0.screenBase.toNat ≤ j.toNat ∧ j.toNat - out0.screenBase.toNat < ab.scrBs.length) ∧
      (f64IsFinite s = true ∧ f64IsFinite a2 = true ∧ 0 ≤ f64ValRat a2 ∧
        let xVec : RVec ps.n.toNat :=
          fun i => f64ValRat (pb.xWs.getD (j.toNat * ps.n.toNat + i.val) 0#64)
        let tVec : RVec ps.n.toNat := fun i => f64ValRat (thetaWs.getD i.val 0#64)
        (∃ d c_eta, d ≤ ps.n.toNat ∧ c_eta ≤ (ps.n.toNat : Rat) * ratPow (1 + u64) d ∧
          (f64ValRat s - dot xVec tVec).abs ≤
            (ratPow (1 + u64) d - 1) * finSum (fun i => (xVec i * tVec i).abs) +
              c_eta * eta64) ∧
        (∃ d c_eta, d ≤ ps.n.toNat ∧ c_eta ≤ (ps.n.toNat : Rat) * ratPow (1 + u64) d ∧
          (f64ValRat a2 - normSq xVec).abs ≤
            (ratPow (1 + u64) d - 1) * normSq xVec + c_eta * eta64)) ∧
      ∀ (cj : BitVec 64) (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
        DsOutMetaEq out' out0 →
        ab'.s4Ws = ab.s4Ws → ab'.a2Ws = ab.a2Ws →
        ab'.vloWs.length = ab.vloWs.length → ab'.vhiWs.length = ab.vhiWs.length →
        ab'.cnWs.length = ab.cnWs.length → ab'.scrBs.length = ab.scrBs.length →
        (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
          BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
        (f64IsFinite cj = true →
          ∀ (P : UnifiedProb), ValidatedProb ps pb P →
            ∀ (hj : j.toNat < P.p) (z : Rat),
              let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
              loSat (P.lo ⟨j.toNat, hj⟩) z → hiSat (P.hi ⟨j.toNat, hj⟩) z →
              P.xtVec θ ⟨j.toNat, hj⟩ * z ≤ P.penCoord ⟨j.toNat, hj⟩ z + f64ValRat cj) →
        Q (cj, ()) m'

def bwenDsBwenSliceEvalSpec : Spec [i64, i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, j0, j1, betaPtr, thetaPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (betaWs thetaWs : List (BitVec 64))
      (out0 : BwenDsOutStruct) (ab : DsAuxBufs) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out0 ⋆ DsAuxMem out0 ab ⋆ R) m ∧
      ValidatedMeta ps pb ∧ DualCtxSound ps.n.toNat thetaWs out0 ∧
      betaWs.length = ps.p.toNat ∧ j0.toNat ≤ j1.toNat ∧ j1.toNat ≤ ps.p.toNat ∧
      ab.s4Ws.length = 4 ∧ ab.a2Ws.length = 4 ∧
      (out0.pCacheVlo ≠ 0#64 →
        ab.vloWs.length = ps.p.toNat ∧ ab.vhiWs.length = ps.p.toNat ∧
        ab.cnWs.length = ps.p.toNat) ∧
      (out0.pScreenOut ≠ 0#64 →
        out0.screenBase.toNat ≤ j0.toNat ∧ j1.toNat - out0.screenBase.toNat ≤ ab.scrBs.length) ∧
      ∀ (ok : Bool) (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
        DsOutMetaEq out' out0 →
        ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
        ab'.vloWs.length = ab.vloWs.length → ab'.vhiWs.length = ab.vhiWs.length →
        ab'.cnWs.length = ab.cnWs.length → ab'.scrBs.length = ab.scrBs.length →
        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
          BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
        (ok = true →
          f64IsFinite out'.partial_conj_hi = true ∧ f64IsFinite out'.partial_reg_hi = true ∧
          (∀ j : Nat, j0.toNat ≤ j → j < j1.toNat →
            ValidatedColMeta pb j ∧ ValidatedColX pb ps.n.toNat j ∧
            ColBoxFeas pb j (betaWs.getD j 0#64)) ∧
          ∀ (P : UnifiedProb), ValidatedProb ps pb P →
            BwenSliceCertified P betaWs thetaWs j0.toNat j1.toNat
              out'.partial_conj_hi out'.partial_reg_hi) →
        Q (ok, ()) m'

def bwenDsElitistGroupEvalSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, g, betaPtr, thetaPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (betaWs thetaWs : List (BitVec 64))
      (out0 : BwenDsOutStruct) (ab : DsAuxBufs) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out0 ⋆ DsAuxMem out0 ab ⋆ R) m ∧
      ValidatedMeta ps pb ∧ DualCtxSound ps.n.toNat thetaWs out0 ∧
      betaWs.length = ps.p.toNat ∧ g.toNat < psEffNg ps ∧
      ps.nGroups ≠ 0#64 ∧
      (pb.gKindWs.getD g.toNat 0#32).toNat = bwenKindElitist ∧
      0 < f64ValRat (pb.gWws.getD g.toNat 0#64) ∧
      ab.s4Ws.length = 4 ∧ ab.a2Ws.length = 4 ∧
      (out0.pCacheVlo ≠ 0#64 →
        ab.vloWs.length = ps.p.toNat ∧ ab.vhiWs.length = ps.p.toNat ∧
        ab.cnWs.length = ps.p.toNat) ∧
      ∀ (ok : Bool) (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
        DsOutMetaEq out' out0 →
        ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
        ab'.vloWs.length = ab.vloWs.length → ab'.vhiWs.length = ab.vhiWs.length →
        ab'.cnWs.length = ab.cnWs.length → ab'.scrBs = ab.scrBs →
        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
          BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
        (ok = true →
          (∀ j : Nat, psGrpStart ps pb g.toNat ≤ j → j < psGrpEnd ps pb g.toNat →
            ValidatedColMeta pb j ∧ ValidatedColX pb ps.n.toNat j ∧
            ColBoxFeas pb j (betaWs.getD j 0#64)) ∧
          ∀ (P : UnifiedProb), ValidatedProb ps pb P →
            ∀ hg : g.toNat < P.effNg,
              GroupCertified P betaWs thetaWs ⟨g.toNat, hg⟩
                out'.partial_conj_hi out'.partial_reg_hi) →
        Q (ok, ()) m'

def bwenDsSglPureEvalSpec : Spec [i64, i64, i64, f64, i64, i64] [.bool] :=
  fun (probPtr, g0, g1, gw, thetaPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (thetaWs : List (BitVec 64))
      (out0 : BwenDsOutStruct) (ab : DsAuxBufs) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out0 ⋆ DsAuxMem out0 ab ⋆ R) m ∧
      ValidatedMeta ps pb ∧ DualCtxSound ps.n.toNat thetaWs out0 ∧
      g0.toNat < g1.toNat ∧ g1.toNat ≤ ps.p.toNat ∧
      (∀ j : Nat, g0.toNat ≤ j → j < g1.toNat → ValidatedColMeta pb j) ∧
      f64IsFinite gw = true ∧ 0 ≤ f64ValRat gw ∧
      ab.s4Ws.length = 4 ∧ ab.a2Ws.length = 4 ∧
      (out0.pCacheVlo ≠ 0#64 →
        ab.vloWs.length = ps.p.toNat ∧ ab.vhiWs.length = ps.p.toNat ∧
        ab.cnWs.length = ps.p.toNat) ∧
      ∀ (ok : Bool) (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
        DsOutMetaEq out' out0 →
        out'.partial_reg_hi = out0.partial_reg_hi →
        ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
        ab'.vloWs.length = ab.vloWs.length → ab'.vhiWs.length = ab.vhiWs.length →
        ab'.cnWs.length = ab.cnWs.length → ab'.scrBs = ab.scrBs →
        (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
          BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
        (ok = true →
          out'.partial_conj_hi = 0#64 ∧
          (∀ j : Nat, g0.toNat ≤ j → j < g1.toNat → ValidatedColX pb ps.n.toNat j) ∧
          ∀ (P : UnifiedProb), ValidatedProb ps pb P →
            ∀ (g : Fin P.effNg), P.g0 g = g0.toNat → P.g1 g = g1.toNat →
              P.gKind g = .groupSgl → P.gWeight g = f64ValRat gw →
              let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
              P.BlockConjBound g (P.xtVec θ) 0) →
        Q (ok, ()) m'

def bwenDsSglGenEvalSpec : Spec [i64, i64, i64, i64, f64, i64] [.bool] :=
  fun (probPtr, g, betaPtr, thetaPtr, _bnorm2, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (betaWs thetaWs : List (BitVec 64))
      (out0 : BwenDsOutStruct) (ab : DsAuxBufs) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out0 ⋆ DsAuxMem out0 ab ⋆ R) m ∧
      ValidatedMeta ps pb ∧ DualCtxSound ps.n.toNat thetaWs out0 ∧
      betaWs.length = ps.p.toNat ∧ g.toNat < psEffNg ps ∧
      ps.nGroups ≠ 0#64 ∧
      (pb.gKindWs.getD g.toNat 0#32).toNat = bwenKindGroupSgl ∧
      (∀ j : Nat, psGrpStart ps pb g.toNat ≤ j → j < psGrpEnd ps pb g.toNat →
        ValidatedColMeta pb j ∧ ColBoxFeas pb j (betaWs.getD j 0#64)) ∧
      ab.s4Ws.length = 4 ∧ ab.a2Ws.length = 4 ∧
      (out0.pCacheVlo ≠ 0#64 →
        ab.vloWs.length = ps.p.toNat ∧ ab.vhiWs.length = ps.p.toNat ∧
        ab.cnWs.length = ps.p.toNat) ∧
      ∀ (ok : Bool) (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
        DsOutMetaEq out' out0 →
        out'.partial_reg_hi = out0.partial_reg_hi →
        ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
        ab'.vloWs.length = ab.vloWs.length → ab'.vhiWs.length = ab.vhiWs.length →
        ab'.cnWs.length = ab.cnWs.length → ab'.scrBs = ab.scrBs →
        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
          BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
        (ok = true →
          f64IsFinite out'.partial_conj_hi = true ∧
          (∀ j : Nat, psGrpStart ps pb g.toNat ≤ j → j < psGrpEnd ps pb g.toNat →
            ValidatedColX pb ps.n.toNat j) ∧
          ∀ (P : UnifiedProb), ValidatedProb ps pb P →
            ∀ hg : g.toNat < P.effNg,
              let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
              P.BlockConjBound ⟨g.toNat, hg⟩ (P.xtVec θ) (f64ValRat out'.partial_conj_hi)) →
        Q (ok, ()) m'

def bwenDsGroupEvalSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (probPtr, g, betaPtr, thetaPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (betaWs thetaWs : List (BitVec 64))
      (out0 : BwenDsOutStruct) (ab : DsAuxBufs) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out0 ⋆ DsAuxMem out0 ab ⋆ R) m ∧
      ValidatedMeta ps pb ∧ DualCtxSound ps.n.toNat thetaWs out0 ∧
      betaWs.length = ps.p.toNat ∧ g.toNat < psEffNg ps ∧
      out0.pScreenOut = 0#64 ∧
      ab.s4Ws.length = 4 ∧ ab.a2Ws.length = 4 ∧
      (out0.pCacheVlo ≠ 0#64 →
        ab.vloWs.length = ps.p.toNat ∧ ab.vhiWs.length = ps.p.toNat ∧
        ab.cnWs.length = ps.p.toNat) ∧
      ∀ (ok : Bool) (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
        DsOutMetaEq out' out0 →
        ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
        ab'.vloWs.length = ab.vloWs.length → ab'.vhiWs.length = ab.vhiWs.length →
        ab'.cnWs.length = ab.cnWs.length → ab'.scrBs = ab.scrBs →
        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
          BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
        (ok = true →
          (∀ j : Nat, psGrpStart ps pb g.toNat ≤ j → j < psGrpEnd ps pb g.toNat →
            ValidatedColMeta pb j ∧ ValidatedColX pb ps.n.toNat j ∧
            ColBoxFeas pb j (betaWs.getD j 0#64)) ∧
          ∀ (P : UnifiedProb), ValidatedProb ps pb P →
            ∀ hg : g.toNat < P.effNg,
              GroupCertified P betaWs thetaWs ⟨g.toNat, hg⟩
                out'.partial_conj_hi out'.partial_reg_hi) →
        Q (ok, ()) m'

def bwenDsPrimalFitHiSpec : Spec [i64, i64, i64, i64] [f64] :=
  fun (probPtr, betaPtr, work2nPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (betaWs w2nWs : List (BitVec 64))
      (out0 : BwenDsOutStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr w2nWs ⋆ BwenDsOutMem outPtr out0 ⋆ R) m ∧
      ValidatedMeta ps pb ∧ betaWs.length = ps.p.toNat ∧ w2nWs.length = 2 * ps.n.toNat ∧
      ∀ (fitHi : BitVec 64) (w2nWs' : List (BitVec 64)) (out' : BwenDsOutStruct) (m' : Mem 64),
        w2nWs'.length = 2 * ps.n.toNat →
        DsOutMetaEq out' out0 →
        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
          array64 work2nPtr w2nWs' ⋆ BwenDsOutMem outPtr out' ⋆ R) m' →
        (f64IsFinite fitHi = true →
          (∀ j : Nat, j < ps.p.toNat →
            ValidatedColMeta pb j ∧ ColBoxFeas pb j (betaWs.getD j 0#64)) ∧
          ∀ (P : UnifiedProb), ValidatedProb ps pb P →
            let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
            (1 / 2) * normSq (P.res β) ≤ f64ValRat fitHi) →
        Q (fitHi, ()) m'

def bwenDsScreenCachedSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, vloPtr, vhiPtr, cnPtr, scrPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (vloWs vhiWs cnWs : List (BitVec 64))
      (scrBs : List (BitVec 8)) (out0 : BwenDsOutStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆
        array64 cnPtr cnWs ⋆ array (t := i8) scrPtr scrBs ⋆ BwenDsOutMem outPtr out0 ⋆ R) m ∧
      ValidatedMeta ps pb ∧
      vloWs.length = ps.p.toNat ∧ vhiWs.length = ps.p.toNat ∧ cnWs.length = ps.p.toNat ∧
      scrBs.length = ps.p.toNat ∧
      ∀ (cnt : BitVec 64) (scrBs' : List (BitVec 8)) (out' : BwenDsOutStruct) (m' : Mem 64),
        scrBs'.length = ps.p.toNat →
        out'.D_lo = out0.D_lo → out'.P_hi = out0.P_hi → out'.gap_hi = out0.gap_hi →
        out'.rad_hi = out0.rad_hi → out'.certified = out0.certified →
        out'.errCode = out0.errCode → out'.screenedCount = cnt →
        (ProbMem probPtr ps pb ⋆ array64 vloPtr vloWs ⋆ array64 vhiPtr vhiWs ⋆
          array64 cnPtr cnWs ⋆ array (t := i8) scrPtr scrBs' ⋆ BwenDsOutMem outPtr out' ⋆ R) m' →
        Q (cnt, ()) m'

def bwenDsFinalizeGapSpec : Spec [f64, f64, f64, i64] [.bool] :=
  fun (pHi, dLo, tol, outPtr, ()) m Q _ =>
    ∃ (out0 : BwenDsOutStruct) (R : Mem 64 → Prop),
      (BwenDsOutMem outPtr out0 ⋆ R) m ∧
      ∀ (ok : Bool) (out' : BwenDsOutStruct) (m' : Mem 64),
        DsOutMetaEq out' out0 →
        (BwenDsOutMem outPtr out' ⋆ R) m' →
        (ok = true →
          out'.P_hi = pHi ∧ out'.D_lo = dLo ∧
          out'.certified = 1#64 ∧ out'.errCode = bwenErrOk ∧
          f64IsFinite out'.gap_hi = true ∧ 0 ≤ f64ValRat out'.gap_hi ∧
          f64IsFinite pHi = true ∧ f64IsFinite dLo = true ∧
          f64ValRat pHi - f64ValRat dLo ≤ f64ValRat out'.gap_hi ∧
          (f64IsFinite tol = true → f64ValRat out'.gap_hi ≤ f64ValRat tol)) →
        Q (ok, ()) m'

/-! ## 4. Top-Level Byte-Buffer Witnesses (`Worker`, `Reducer`, `Single`) -/

/-- Decoded 64-byte worker shard summary header (`work[0..64)`). -/
structure ShardHdr where
  status : BitVec 64
  sStart : BitVec 64
  sEnd : BitVec 64
  modeFlag : BitVec 64
  conjHi : BitVec 64
  regHi : BitVec 64
  screened : BitVec 64
  errCode : BitVec 64
  deriving DecidableEq, Repr

def decodeShardHdr (ws : List (BitVec 64)) : Option ShardHdr :=
  if ws.length < 8 then none
  else some ⟨ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, ws.getD 3 0#64,
             ws.getD 4 0#64, ws.getD 5 0#64, ws.getD 6 0#64, ws.getD 7 0#64⟩

/-- Pure extraction of `ProbBufs` from `BWN1` word list `pws` for dimensions `(n, p, ng)`. -/
def dsProbBufsOfWords (pws : List (BitVec 64)) (n p ng : Nat) : ProbBufs :=
  let offX := 8; let offY := offX + n * p; let offLp := offY + n
  let offLn := offLp + p; let offRho := offLn + p
  let offLo := offRho + p; let offHi := offLo + p
  let offGPtr := offHi + p
  let wGPtr := bwenAlign8 ((ng + 1) * 4) / 8
  let offGKind := offGPtr + wGPtr
  let wGKind := bwenAlign8 (ng * 4) / 8
  let offGW := offGKind + wGKind
  { xWs := (pws.drop offX).take (n * p)
    yWs := (pws.drop offY).take n
    lpWs := (pws.drop offLp).take p
    lnWs := (pws.drop offLn).take p
    rhoWs := (pws.drop offRho).take p
    loWs := (pws.drop offLo).take p
    hiWs := (pws.drop offHi).take p
    gPtrWs := if ng > 0 then (unpackU64ToU32 ((pws.drop offGPtr).take wGPtr)).take (ng + 1) else []
    gKindWs := if ng > 0 then (unpackU64ToU32 ((pws.drop offGKind).take wGKind)).take ng else []
    gWws := if ng > 0 then (pws.drop offGW).take ng else [] }

/-- Byte-level witness produced when `bwen_dual_shard_worker_bytes` returns `1#64`. -/
def BwenDsWorkerWitness (pb rb wb' : List UInt8) : Prop :=
  ∃ (pws rws ows : List (BitVec 64)) (probPtr : BitVec 64)
    (ps : BwenProbStruct) (pbuf : ProbBufs) (hdr : ShardHdr),
    bytes64 pws = pb ∧
    bytes64 rws = rb ∧
    bytes64 ows = wb'.take bwenDsShardHdrBytes ∧
    decodeShardHdr ows = some hdr ∧
    ParsedProbLayout probPtr pws ps pbuf ∧
    ValidatedMeta ps pbuf ∧
    rws.length = 4 + ps.p.toNat + ps.n.toNat ∧
    hdr.status = 1#64 ∧ hdr.errCode = bwenErrOk ∧
    hdr.sStart = rws.getD 0 0#64 ∧ hdr.sEnd = rws.getD 1 0#64 ∧
    hdr.modeFlag = (rws.getD 2 0#64 &&& 1#64) ∧
    hdr.sStart.toNat < hdr.sEnd.toNat ∧
    f64IsFinite hdr.conjHi = true ∧ f64IsFinite hdr.regHi = true ∧
    let betaWs := (rws.drop 4).take ps.p.toNat
    let thetaWs := (rws.drop (4 + ps.p.toNat)).take ps.n.toNat
    (∀ i : Fin ps.n.toNat, f64IsFinite (thetaWs.getD i.val 0#64) = true) ∧
    ((hdr.modeFlag = 1#64 ∧ ps.nGroups = 0#64 ∧ hdr.sEnd.toNat ≤ ps.p.toNat ∧
      (∀ j : Nat, hdr.sStart.toNat ≤ j → j < hdr.sEnd.toNat →
        ValidatedColMeta pbuf j ∧ ValidatedColX pbuf ps.n.toNat j ∧
        ColBoxFeas pbuf j (betaWs.getD j 0#64)) ∧
      (∀ (P : UnifiedProb), ValidatedProb ps pbuf P →
        BwenSliceCertified P betaWs thetaWs hdr.sStart.toNat hdr.sEnd.toNat
          hdr.conjHi hdr.regHi)) ∨
     (hdr.modeFlag = 0#64 ∧ hdr.sEnd.toNat ≤ psEffNg ps ∧
      (∀ g : Nat, hdr.sStart.toNat ≤ g → g < hdr.sEnd.toNat →
        ∀ j : Nat, psGrpStart ps pbuf g ≤ j → j < psGrpEnd ps pbuf g →
          ValidatedColMeta pbuf j ∧ ValidatedColX pbuf ps.n.toNat j ∧
          ColBoxFeas pbuf j (betaWs.getD j 0#64)) ∧
      (∀ (P : UnifiedProb), ValidatedProb ps pbuf P →
        GroupSliceCertified P betaWs thetaWs hdr.sStart.toNat hdr.sEnd.toNat
          hdr.conjHi hdr.regHi)))

/-- Byte-level witness produced when `bwen_dual_shard_reduce_bytes` returns `1#64`. -/
def BwenDsReduceWitness (pb rb wb' : List UInt8) : Prop :=
  ∃ (pws rws ows : List (BitVec 64)) (probPtr : BitVec 64)
    (ps : BwenProbStruct) (pbuf : ProbBufs) (hdr : OutHdr),
    bytes64 pws = pb ∧
    bytes64 rws = rb ∧
    bytes64 ows = wb'.take bwenOutHdrBytes ∧
    decodeOutHdr ows = some hdr ∧
    ParsedProbLayout probPtr pws ps pbuf ∧
    ValidatedMeta ps pbuf ∧
    hdr.status = 1#64 ∧ hdr.errCode = bwenErrOk ∧
    hdr.n = ps.n ∧ hdr.p = ps.p ∧
    let tolBits := rws.getD 0 0#64
    let nShards := (rws.getD 1 0#64).toNat
    let modeFlag := rws.getD 2 0#64
    let targetN := if modeFlag = 1#64 then ps.p.toNat else psEffNg ps
    let betaOff := 3 + 8 * nShards
    let betaWs := (rws.drop betaOff).take ps.p.toNat
    let thetaWs := (rws.drop (betaOff + ps.p.toNat)).take ps.n.toNat
    f64IsFinite tolBits = true ∧ 0 ≤ f64ValRat tolBits ∧
    (modeFlag = 0#64 ∨ (modeFlag = 1#64 ∧ ps.nGroups = 0#64)) ∧
    1 ≤ nShards ∧ nShards ≤ targetN ∧
    rws.length = betaOff + ps.p.toNat + ps.n.toNat ∧
    f64IsFinite hdr.D_lo = true ∧ f64IsFinite hdr.P_hi = true ∧ f64IsFinite hdr.gap_hi = true ∧
    0 ≤ f64ValRat hdr.gap_hi ∧ f64ValRat hdr.gap_hi ≤ f64ValRat tolBits ∧
    f64ValRat hdr.P_hi - f64ValRat hdr.D_lo ≤ f64ValRat hdr.gap_hi ∧
    (∀ i : Fin ps.n.toNat, f64IsFinite (thetaWs.getD i.val 0#64) = true) ∧
    (∀ j : Nat, j < ps.p.toNat →
      ValidatedColMeta pbuf j ∧ ColBoxFeas pbuf j (betaWs.getD j 0#64)) ∧
    ∃ (sp : ShardPartition targetN nShards) (omegaHi regHi fitHi dualFitLo : BitVec 64),
      f64IsFinite omegaHi = true ∧ f64IsFinite regHi = true ∧
      f64IsFinite fitHi = true ∧ f64IsFinite dualFitLo = true ∧
      (∀ t : Fin nShards,
        ∃ sh : ShardHdr,
          decodeShardHdr ((rws.drop (3 + 8 * t.val)).take 8) = some sh ∧
          sh.status = 1#64 ∧ sh.modeFlag = modeFlag ∧
          sh.sStart.toNat = sp.start t ∧ sh.sEnd.toNat = sp.stop t ∧
          f64IsFinite sh.conjHi = true ∧ f64IsFinite sh.regHi = true) ∧
      finSum (fun t : Fin nShards => f64ValRat (rws.getD (3 + 8 * t.val + 4) 0#64)) ≤
        f64ValRat omegaHi ∧
      finSum (fun t : Fin nShards => f64ValRat (rws.getD (3 + 8 * t.val + 5) 0#64)) ≤
        f64ValRat regHi ∧
      f64ValRat hdr.D_lo ≤ f64ValRat dualFitLo - f64ValRat omegaHi ∧
      f64ValRat fitHi + f64ValRat regHi ≤ f64ValRat hdr.P_hi ∧
      ∀ (P : UnifiedProb), ValidatedProb ps pbuf P →
        let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
        let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
        f64ValRat dualFitLo ≤ dot P.y θ - (1 / 2) * normSq θ ∧
        (1 / 2) * normSq (P.res β) ≤ f64ValRat fitHi

/-- Byte-level witness produced when `bwen_dual_shard_check_single_bytes` returns `1#64`:
matches `BwenCheckBytesWitness` verbatim (allowing `flags = 1` or `flags = 3`)! -/
def BwenDsSingleWitness (pb cb wb' : List UInt8) : Prop :=
  ∃ (pws cws ows : List (BitVec 64)) (P : UnifiedProb) (hdr : OutHdr),
    bytes64 pws = pb ∧
    decodeProbWords pws = some P ∧
    bytes64 cws = cb ∧
    cws.length = 2 + P.p + P.n ∧
    (cws.getD 1 0#64 = 1#64 ∨ cws.getD 1 0#64 = 3#64) ∧
    bytes64 ows = wb'.take bwenOutHdrBytes ∧
    decodeOutHdr ows = some hdr ∧
    hdr.status = 1#64 ∧ hdr.errCode = bwenErrOk ∧
    hdr.n.toNat = P.n ∧ hdr.p.toNat = P.p ∧
    UnifiedCertWitness P ((cws.drop 2).take P.p) (cws.getD 0 0#64) hdr.D_lo hdr.P_hi hdr.gap_hi

def bwenDualShardWorkerBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, plen, reqPtr, rlen, workPtr, wlen, ()) m Q _ =>
    ∃ (pb rb wb : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ bytes workPtr wb ⋆ R) m ∧
      plen.toNat = pb.length ∧ rlen.toNat = rb.length ∧ wlen.toNat = wb.length ∧
      pb.length < 2 ^ 60 ∧ rb.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length →
        (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes reqPtr rb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenDsWorkerWitness pb rb wb') →
        Q (rc, ()) m'

def bwenDualShardReduceBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, plen, redPtr, rlen, workPtr, wlen, ()) m Q _ =>
    ∃ (pb rb wb : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb ⋆ R) m ∧
      plen.toNat = pb.length ∧ rlen.toNat = rb.length ∧ wlen.toNat = wb.length ∧
      pb.length < 2 ^ 60 ∧ rb.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length →
        (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes redPtr rb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenDsReduceWitness pb rb wb') →
        Q (rc, ()) m'

def bwenDualShardCheckSingleBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, plen, certPtr, clen, workPtr, wlen, ()) m Q _ =>
    ∃ (pb cb wb : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb ⋆ R) m ∧
      plen.toNat = pb.length ∧ clen.toNat = cb.length ∧ wlen.toNat = wb.length ∧
      pb.length < 2 ^ 60 ∧ cb.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length →
        (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenDsSingleWitness pb cb wb') →
        Q (rc, ()) m'

/-! ## 5. Canonical Segment Lists, Environment, & `O(1)` Capability Extractors -/

def dualShardFns : List Fn :=
  [iv_dot4_and_norm_f64, bwen_ds_prob_bytes_size, bwen_ds_parse_prob_bytes,
   bwen_ds_validate_meta, bwen_ds_validate_col_meta, bwen_ds_coord_reg_hi,
   bwen_ds_setup_dual_ctx, bwen_ds_dual_fit_lo, bwen_ds_enclose_col, bwen_ds_enclose_cache,
   bwen_ds_half_conj_hi, bwen_ds_coord_conj_hi, bwen_ds_group_is_pure,
   bwen_ds_screen_coord_bwen, bwen_ds_bwen_col_finish, bwen_ds_bwen_slice_eval,
   bwen_ds_elitist_group_eval, bwen_ds_sgl_pure_eval, bwen_ds_sgl_gen_eval,
   bwen_ds_group_eval, bwen_ds_primal_fit_hi, bwen_ds_screen_cached, bwen_ds_finalize_gap,
   bwen_dual_shard_worker_bytes, bwen_dual_shard_reduce_bytes,
   bwen_dual_shard_check_single_bytes]

def dualShardSpecs : List SpecEntry :=
  [⟨"iv_dot4_and_norm_f64", [i64, i64, i64, i64, i64], [.bool], ivDot4AndNormF64Spec, true⟩,
   ⟨"bwen_ds_prob_bytes_size", [i64, i64, i64], [i64], bwenProbBytesSizeSpec, true⟩,
   ⟨"bwen_ds_parse_prob_bytes", [i64, i64, i64], [.bool], bwenParseProbBytesSpec, true⟩,
   ⟨"bwen_ds_validate_meta", [i64], [.bool], bwenDsValidateMetaSpec, true⟩,
   ⟨"bwen_ds_validate_col_meta", [i64, i64, f64], [.bool], bwenDsValidateColMetaSpec, true⟩,
   ⟨"bwen_ds_coord_reg_hi", [i64, i64, f64], [f64], bwenDsCoordRegHiSpec, true⟩,
   ⟨"bwen_ds_setup_dual_ctx", [i64, i64, i64], [.bool], bwenDsSetupDualCtxSpec, true⟩,
   ⟨"bwen_ds_dual_fit_lo", [i64, i64, i64], [f64], bwenDsDualFitLoSpec, true⟩,
   ⟨"bwen_ds_enclose_col", [f64, f64, i64], [f64], bwenDsEncloseColSpec, true⟩,
   ⟨"bwen_ds_enclose_cache", [f64, f64, i64, i64], [.bool], bwenDsEncloseCacheSpec, true⟩,
   ⟨"bwen_ds_half_conj_hi", [f64, f64, f64, f64], [f64], bwenHalfConjHiSpec, true⟩,
   ⟨"bwen_ds_coord_conj_hi", [i64, i64, f64, f64], [f64], bwenDsCoordConjHiSpec, true⟩,
   ⟨"bwen_ds_group_is_pure", [i64, i64, i64], [.bool], bwenDsGroupIsPureSpec, true⟩,
   ⟨"bwen_ds_screen_coord_bwen", [i64, i64, f64, f64, f64, i64], [i8],
     bwenDsScreenCoordBwenSpec, true⟩,
   ⟨"bwen_ds_bwen_col_finish", [i64, i64, f64, f64, i64, i64], [f64],
     bwenDsBwenColFinishSpec, true⟩,
   ⟨"bwen_ds_bwen_slice_eval", [i64, i64, i64, i64, i64, i64], [.bool],
     bwenDsBwenSliceEvalSpec, true⟩,
   ⟨"bwen_ds_elitist_group_eval", [i64, i64, i64, i64, i64], [.bool],
     bwenDsElitistGroupEvalSpec, true⟩,
   ⟨"bwen_ds_sgl_pure_eval", [i64, i64, i64, f64, i64, i64], [.bool],
     bwenDsSglPureEvalSpec, true⟩,
   ⟨"bwen_ds_sgl_gen_eval", [i64, i64, i64, i64, f64, i64], [.bool],
     bwenDsSglGenEvalSpec, true⟩,
   ⟨"bwen_ds_group_eval", [i64, i64, i64, i64, i64], [.bool], bwenDsGroupEvalSpec, true⟩,
   ⟨"bwen_ds_primal_fit_hi", [i64, i64, i64, i64], [f64], bwenDsPrimalFitHiSpec, true⟩,
   ⟨"bwen_ds_screen_cached", [i64, i64, i64, i64, i64, i64], [i64],
     bwenDsScreenCachedSpec, true⟩,
   ⟨"bwen_ds_finalize_gap", [f64, f64, f64, i64], [.bool], bwenDsFinalizeGapSpec, true⟩,
   ⟨"bwen_dual_shard_worker_bytes", [i64, i64, i64, i64, i64, i64], [i64],
     bwenDualShardWorkerBytesSpec, true⟩,
   ⟨"bwen_dual_shard_reduce_bytes", [i64, i64, i64, i64, i64, i64], [i64],
     bwenDualShardReduceBytesSpec, true⟩,
   ⟨"bwen_dual_shard_check_single_bytes", [i64, i64, i64, i64, i64, i64], [i64],
     bwenDualShardCheckSingleBytesSpec, true⟩]

def bwenDualShardSpecs : List SpecEntry :=
  iv64Specs ++ dualShardSpecs

def bwenDualShardEnv : Env :=
  Env.ofTable bwenDualShardSpecs

end

public theorem dualShardSpecs_sigs :
    dualShardSpecs.map SpecEntry.sig = dualShardFns.map Fn.sig := rfl

public theorem bwenDualShardFns_eq :
    Src.DualShard.bwenDualShardMod.fns = iv64Fns ++ dualShardFns := by
  c0_kernel_rfl

public theorem bwenDualShardSpecs_sigs :
    bwenDualShardSpecs.map SpecEntry.sig =
      Src.DualShard.bwenDualShardMod.fns.map Fn.sig := by
  rw [bwenDualShardFns_eq]
  simp only [bwenDualShardSpecs, List.map_append, iv64Specs_sigs, dualShardSpecs_sigs]

public theorem bwenDualShardSpecs_names :
    bwenDualShardSpecs.map SpecEntry.name =
      Src.DualShard.bwenDualShardMod.fns.map Fn.name :=
  names_eq_of_sigs_eq bwenDualShardSpecs_sigs

public theorem bwenDualShardMod_checkAcyclicTrie :
    Src.DualShard.bwenDualShardMod.checkAcyclicTrie = true := by
  t_kernel_rfl

public theorem bwenDualShardMod_allWf :
    AllFns Fn.Wf Src.DualShard.bwenDualShardMod.fns :=
  allFns_of_mem Src.DualShard.fns_wf

public theorem bwenDualShardSpecs_nodup :
    (bwenDualShardSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie bwenDualShardMod_checkAcyclicTrie bwenDualShardSpecs_names

public theorem bwenDualShardEnv_sat :
    bwenDualShardEnv.Sat bwenDualShardSpecs :=
  Env.Sat.ofTable bwenDualShardSpecs_nodup (fun _ h => h)

public theorem bwenDualShardEnv_has_worker_bytes :
    bwenDualShardEnv.Has "bwen_dual_shard_worker_bytes" bwenDualShardWorkerBytesSpec :=
  Env.Sat.has
    (e := ⟨"bwen_dual_shard_worker_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      bwenDualShardWorkerBytesSpec, true⟩)
    bwenDualShardEnv_sat (by simp [bwenDualShardSpecs, dualShardSpecs]) (by xfree)

public theorem bwenDualShardEnv_has_reduce_bytes :
    bwenDualShardEnv.Has "bwen_dual_shard_reduce_bytes" bwenDualShardReduceBytesSpec :=
  Env.Sat.has
    (e := ⟨"bwen_dual_shard_reduce_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      bwenDualShardReduceBytesSpec, true⟩)
    bwenDualShardEnv_sat (by simp [bwenDualShardSpecs, dualShardSpecs]) (by xfree)

public theorem bwenDualShardEnv_has_check_single_bytes :
    bwenDualShardEnv.Has "bwen_dual_shard_check_single_bytes" bwenDualShardCheckSingleBytesSpec :=
  Env.Sat.has
    (e := ⟨"bwen_dual_shard_check_single_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      bwenDualShardCheckSingleBytesSpec, true⟩)
    bwenDualShardEnv_sat (by simp [bwenDualShardSpecs, dualShardSpecs]) (by xfree)

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
