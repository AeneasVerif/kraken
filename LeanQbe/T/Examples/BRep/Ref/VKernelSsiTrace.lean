/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Ref.VKernelCurvedBool

/-!
# Pure Mathematical Reference Model for Extension 3 `NativeBRepVKernelSsiTrace`
  (`BRep/Ref/VKernelSsiTrace.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems/lemmas, `0` C0/Spec/Proof/Src
imports, `100%` `@[expose]`, all `CReal`/`Rat` value defs marked `noncomputable def`, all public
declarations prefixed `vkst*` / `Vkst*` for `[M7]`) backing `NativeBRepVKernelSsiTrace`:
1. Exact 5-surface implicit value `F_s(p)` & analytical gradient `∇F_s(p)` in `ℤ³` & `CReal³`.
2. Exact SSI tangent `T = ∇F_A(p) × ∇F_B(p)` & transversality/singularity classification.
3. Exact 2x2 Gram-matrix normal-plane Newton projector onto `F_A = 0 ∧ F_B = 0`.
4. Bounded certified SSI predictor-corrector curve marcher with closed-loop, AABB, & singularity
   stopping criteria.
5. Exact plane-crossing & tangency branch splitter emitting strictly ascending split indices.
6. Exact rational cubic Hermite-to-Bezier segment fitter & convex-hull 3D AABB.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Overflow-Safe Constants & Status Codes -/

abbrev vkstCoordBound : Int := 16384
abbrev vkstMaxQ : Nat := 256
abbrev vkstMaxQS : Nat := 4096
abbrev vkstGradBound : Int := 268435456
abbrev vkstValBound : Int := 1073741824
abbrev vkstMaxTol : Nat := 1048576
abbrev vkstMaxNewtonIters : Nat := 8
abbrev vkstMaxH : Nat := 65536
abbrev vkstMaxSteps : Nat := 256
abbrev vkstMaxChain : Nat := 257
abbrev vkstMaxStepSq : Nat := 1073741824
abbrev vkstMaxPlanes : Nat := 64
abbrev vkstPlaneABound : Int := 1024
abbrev vkstPlaneDBound : Int := 268435456
abbrev vkstMaxCScale : Nat := 1024
abbrev vkstPredShiftLim : Nat := 16777216
abbrev vkstDivCap : Nat := 8388608
abbrev vkstDivSentinel : Int := 16777216

abbrev vkstOk : Nat := 1
abbrev vkstErrDegenerate : Nat := 3
abbrev vkstErrCapacity : Nat := 5
abbrev vkstErrCertFail : Nat := 6

abbrev vkstTanTransverse : Nat := 1
abbrev vkstTanSingular : Nat := 2

abbrev vkstStopClosedLoop : Nat := 1
abbrev vkstStopBoundaryBox : Nat := 2
abbrev vkstStopSingular : Nat := 3
abbrev vkstStopMaxSteps : Nat := 4
abbrev vkstStopCorrectorFail : Nat := 5

abbrev vkstSplitPlaneCross : Nat := 1
abbrev vkstSplitSingular : Nat := 2

abbrev vkstInI64 (v : Int) : Prop := -(2 ^ 63 : Int) ≤ v ∧ v < 2 ^ 63
abbrev vkstInI128 (v : Int) : Prop := -(2 ^ 127 : Int) ≤ v ∧ v < 2 ^ 127
abbrev vkstInCoord (v : Int) : Prop := -vkstCoordBound ≤ v ∧ v ≤ vkstCoordBound
abbrev vkstInGrad (v : Int) : Prop := -vkstGradBound ≤ v ∧ v ≤ vkstGradBound
abbrev vkstInVal (v : Int) : Prop := -vkstValBound ≤ v ∧ v ≤ vkstValBound
abbrev vkstInPlaneA (v : Int) : Prop := -vkstPlaneABound ≤ v ∧ v ≤ vkstPlaneABound
abbrev vkstInPlaneD (v : Int) : Prop := -vkstPlaneDBound ≤ v ∧ v ≤ vkstPlaneDBound
abbrev vkstInScaledQ (q : Nat) (v : Int) : Prop :=
  -(vkstCoordBound * (q : Int)) ≤ v ∧ v ≤ vkstCoordBound * (q : Int)

def vkstIntSign (v : Int) : Int :=
  if v < 0 then -1 else if 0 < v then 1 else 0

def vkstUmul64Hi (ua ub : Nat) : Nat := (ua * ub) / (2 ^ 64)
def vkstMul128Hi (a b : Int) : Int := Int.ediv (a * b) (2 ^ 64 : Int)

/-- Exact 32-step restoring binary integer square root matching `brep_vkst_isqrt64`. -/
def vkstIsqrt64Step (res rem bit : Nat) : Nat × Nat × Nat :=
  let t := res + bit
  if t ≤ rem then ((res / 2) + bit, rem - t, bit / 4)
  else (res / 2, rem, bit / 4)

def vkstIsqrt64Loop : Nat → Nat → Nat → Nat → Nat
  | 0, res, _, _ => res
  | k + 1, res, rem, bit =>
    let (res', rem', bit') := vkstIsqrt64Step res rem bit
    vkstIsqrt64Loop k res' rem' bit'

def vkstIsqrt64 (n : Nat) : Nat :=
  vkstIsqrt64Loop 32 0 n (2 ^ 62)

/-- Exact signed floor division `⌊num / den⌋` for `den > 0`. -/
def vkstFloorDivU64 (num : Int) (den : Nat) : Int :=
  if 0 ≤ num then Int.ofNat (num.toNat / den)
  else -Int.ofNat (((-num).toNat + den - 1) / den)

/-- Exact signed ceil division `⌈num / den⌉` for `den > 0`. -/
def vkstCeilDivU64 (num : Int) (den : Nat) : Int :=
  -vkstFloorDivU64 (-num) den

/-- Exact round-half-away-from-zero signed 128-bit division, capped at `vkstDivCap`
(returning `±vkstDivSentinel` on overflow so the caller fails closed). -/
def vkstDivRound128 (num den : Int) : Int :=
  let u := num.natAbs
  let d := den.natAbs
  let q := u / d
  let r := u % d
  if vkstDivCap < q then
    if num < 0 then -vkstDivSentinel else vkstDivSentinel
  else
    let qr := if d ≤ 2 * r then q + 1 else q
    if num < 0 then -(qr : Int) else (qr : Int)

/-- Exact 128-bit residual tolerance predicate `|val| * tolDen ≤ tolNum * qScale`. -/
def vkstAbsLeTolB (val : Int) (qScale tolNum tolDen : Nat) : Bool :=
  decide (val.natAbs * tolDen ≤ tolNum * qScale)

/-! ## 2. Layer 1: Exact 5-Surface Value/Gradient & SSI Tangent Models -/

/-- Exact 32-byte rational 3D point `(xQ/q, yQ/q, zQ/q)`. -/
structure VkstRatPt3Model where
  xQ : Int
  yQ : Int
  zQ : Int
  q  : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact 96-byte 5-surface value & gradient output (`BrepVkstSurfGradOut`). -/
structure VkstSurfGradOutModel where
  val    : VkabI128Model
  gx     : VkabI128Model
  gy     : VkabI128Model
  gz     : VkabI128Model
  valSgn : Int
  qScale : Nat
  gScale : Nat
  gradNz : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact `BrepVkstTangentOut` core fields (excluding embedded scratch). -/
structure VkstTangentOutModel where
  gax     : Int
  gay     : Int
  gaz     : Int
  gbx     : Int
  gby     : Int
  gbz     : Int
  tx      : Int
  ty      : Int
  tz      : Int
  normSq  : VkabI128Model
  status  : Nat
  gaScale : Nat
  gbScale : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact `CReal³` embedding of `VkstRatPt3Model`. -/
noncomputable def vkstRatPt3Real (pt : VkstRatPt3Model) : Pt3 :=
  vkcbRatPt3Real pt.xQ pt.yQ pt.zQ pt.q

/-- Exact `CReal` 3D dot product. -/
noncomputable def vkstDot3Real (a b : Pt3) : CReal :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

/-- Exact `CReal` 3D cross product. -/
noncomputable def vkstCross3Real (a b : Pt3) : Pt3 :=
  ( a.2.1 * b.2.2 - a.2.2 * b.2.1
  , a.2.2 * b.1 - a.1 * b.2.2
  , a.1 * b.2.1 - a.2.1 * b.1 )

/-- Exact `CReal` 3D squared norm. -/
noncomputable def vkstNormSq3Real (a : Pt3) : CReal :=
  vkstDot3Real a a

/-- Exact `CReal³` affine ray `p + t * v`. -/
noncomputable def vkstAddScale3Real (p v : Pt3) (t : CReal) : Pt3 :=
  (p.1 + t * v.1, p.2.1 + t * v.2.1, p.2.2 + t * v.2.2)

/-- Exact `CReal³` analytical gradient `∇F_s(p)` of `vkabSurfEvalReal s` at `p : Pt3`. -/
noncomputable def vkstSurfGradReal (s : VkabSurfModel) (p : Pt3) : Pt3 :=
  let ofI (v : Int) : CReal := CReal.ofRat (v : Rat)
  let dx := p.1 - ofI s.cx
  let dy := p.2.1 - ofI s.cy
  let dz := p.2.2 - ofI s.cz
  let lx := dx * ofI s.ux + dy * ofI s.uy + dz * ofI s.uz
  let ly := dx * ofI s.vx + dy * ofI s.vy + dz * ofI s.vz
  let lz := dx * ofI s.wx + dy * ofI s.wy + dz * ofI s.wz
  let sc := ofI (s.frameScale : Int)
  let (glx, gly, glz) : Pt3 :=
    if s.kind = vkabSurfPlane then
      ((0 : CReal), (0 : CReal), (1 : CReal))
    else if s.kind = vkabSurfCylinder then
      ((2 : CReal) * lx, (2 : CReal) * ly, (0 : CReal))
    else if s.kind = vkabSurfCone then
      let r1 := ofI s.r1; let r2 := ofI s.r2
      ((2 : CReal) * (r2 * r2) * lx, (2 : CReal) * (r2 * r2) * ly,
       -((2 : CReal) * (r1 * r1) * lz))
    else if s.kind = vkabSurfSphere then
      ((2 : CReal) * lx, (2 : CReal) * ly, (2 : CReal) * lz)
    else
      let sr1 := sc * ofI s.r1; let sr2 := sc * ofI s.r2
      let d2 := lx * lx + ly * ly + lz * lz
      let qxy := d2 - sr1 * sr1 - sr2 * sr2
      let qz := d2 + sr1 * sr1 - sr2 * sr2
      ((4 : CReal) * lx * qxy, (4 : CReal) * ly * qxy, (4 : CReal) * lz * qz)
  ( glx * ofI s.ux + gly * ofI s.vx + glz * ofI s.wx
  , glx * ofI s.uy + gly * ofI s.vy + glz * ofI s.wy
  , glx * ofI s.uz + gly * ofI s.vz + glz * ofI s.wz )

/-- Exact gradient denominator scale `q^(deg(s) - 1)`. -/
def vkstSurfGScale (kind q : Nat) : Nat :=
  if kind = vkabSurfPlane then 1
  else if kind = vkabSurfTorus then q * q * q
  else q

/-- Exact domain predicate for `brep_vkst_eval_surf_grad_q`. -/
def VkstSurfEvalQValid (s : VkabSurfModel) (pt : VkstRatPt3Model) : Prop :=
  VkabSurfValid s ∧ 1 ≤ pt.q ∧ pt.q ≤ vkstMaxQ ∧ pt.q * s.frameScale ≤ vkstMaxQS ∧
  vkstInScaledQ pt.q pt.xQ ∧ vkstInScaledQ pt.q pt.yQ ∧ vkstInScaledQ pt.q pt.zQ

/-- Exact integer analytical gradient `q^(deg - 1) * ∇F_real(p)` across all 5 surfaces. -/
def vkstSurfGradRawQ (s : VkabSurfModel) (pt : VkstRatPt3Model) : Int × Int × Int :=
  let (lx, ly, lz) := vkcbSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q
  let qsc : Int := (pt.q : Int) * (s.frameScale : Int)
  let uvlx := lx * s.ux + ly * s.vx
  let uvly := lx * s.uy + ly * s.vy
  let uvlz := lx * s.uz + ly * s.vz
  let wlzx := lz * s.wx
  let wlzy := lz * s.wy
  let wlzz := lz * s.wz
  if s.kind = vkabSurfPlane then
    (s.wx, s.wy, s.wz)
  else if s.kind = vkabSurfCylinder then
    (2 * uvlx, 2 * uvly, 2 * uvlz)
  else if s.kind = vkabSurfCone then
    let r2_2 := s.r2 * s.r2
    let r1_2 := s.r1 * s.r1
    ( uvlx * (2 * r2_2) + wlzx * (-(2 * r1_2))
    , uvly * (2 * r2_2) + wlzy * (-(2 * r1_2))
    , uvlz * (2 * r2_2) + wlzz * (-(2 * r1_2)) )
  else if s.kind = vkabSurfSphere then
    (2 * (uvlx + wlzx), 2 * (uvly + wlzy), 2 * (uvlz + wlzz))
  else
    let rho2 := lx * lx + ly * ly
    let lz2 := lz * lz
    let qsr1 := qsc * s.r1
    let qsr2 := qsc * s.r2
    let qsr1_2 := qsr1 * qsr1
    let qsr2_2 := qsr2 * qsr2
    let d2 := rho2 + lz2
    let qv := d2 + qsr1_2 - qsr2_2
    let qxy := d2 - qsr1_2 - qsr2_2
    ( (4 * uvlx) * qxy + (4 * wlzx) * qv
    , (4 * uvly) * qxy + (4 * wlzy) * qv
    , (4 * uvlz) * qxy + (4 * wlzz) * qv )

/-- Exact `VkstSurfGradOutModel` produced by `brep_vkst_eval_surf_grad_q`. -/
def vkstEvalSurfGradOut (s : VkabSurfModel) (pt : VkstRatPt3Model) : VkstSurfGradOutModel :=
  let v := vkcbSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q
  let (gx, gy, gz) := vkstSurfGradRawQ s pt
  { val := vkabI128OfInt v
    gx := vkabI128OfInt gx
    gy := vkabI128OfInt gy
    gz := vkabI128OfInt gz
    valSgn := vkstIntSign v
    qScale := vkcbQScale s.kind pt.q
    gScale := vkstSurfGScale s.kind pt.q
    gradNz := if gx ≠ 0 ∨ gy ≠ 0 ∨ gz ≠ 0 then 1 else 0 }

/-- Exact pure model of `brep_vkst_ssi_tangent_q` returning `(rc, out)`. -/
def vkstSsiTangentEval (sa sb : VkabSurfModel) (pt : VkstRatPt3Model) :
    Nat × VkstTangentOutModel :=
  let (gax, gay, gaz) := vkstSurfGradRawQ sa pt
  let (gbx, gby, gbz) := vkstSurfGradRawQ sb pt
  if !(decide (vkstInGrad gax) && decide (vkstInGrad gay) && decide (vkstInGrad gaz) &&
       decide (vkstInGrad gbx) && decide (vkstInGrad gby) && decide (vkstInGrad gbz)) then
    (vkstErrCertFail, default)
  else
    let tx := gay * gbz - gaz * gby
    let ty := gaz * gbx - gax * gbz
    let tz := gax * gby - gay * gbx
    let nsq := tx * tx + ty * ty + tz * tz
    let st := if nsq = 0 then vkstTanSingular else vkstTanTransverse
    (vkstOk,
     { gax := gax, gay := gay, gaz := gaz
       gbx := gbx, gby := gby, gbz := gbz
       tx := tx, ty := ty, tz := tz
       normSq := vkabI128OfInt nsq
       status := st
       gaScale := vkstSurfGScale sa.kind pt.q
       gbScale := vkstSurfGScale sb.kind pt.q })

/-! ## 3. Layer 2: Exact 2x2 Gram-Matrix Normal-Plane Newton Projector Models -/

/-- Exact 48-byte Newton projector config (`BrepVkstNewtonCfg`). -/
structure VkstNewtonCfgModel where
  qOut     : Nat
  tolANum  : Nat
  tolADen  : Nat
  tolBNum  : Nat
  tolBDen  : Nat
  maxIters : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact core fields of `BrepVkstNewtonOut` (excluding embedded scratch). -/
structure VkstNewtonOutModel where
  pOut      : VkstRatPt3Model
  detG      : VkabI128Model
  alphaNum  : VkabI128Model
  betaNum   : VkabI128Model
  itersUsed : Nat
  certified : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact config + surface validity predicate for `brep_vkst_newton_project_step`. -/
def VkstNewtonCfgValid (sa sb : VkabSurfModel) (cfg : VkstNewtonCfgModel) : Prop :=
  1 ≤ cfg.qOut ∧ cfg.qOut ≤ vkstMaxQ ∧
  1 ≤ cfg.maxIters ∧ cfg.maxIters ≤ vkstMaxNewtonIters ∧
  cfg.tolANum ≤ vkstMaxTol ∧ 1 ≤ cfg.tolADen ∧ cfg.tolADen ≤ vkstMaxTol ∧
  cfg.tolBNum ≤ vkstMaxTol ∧ 1 ≤ cfg.tolBDen ∧ cfg.tolBDen ≤ vkstMaxTol ∧
  VkabSurfValid sa ∧ VkabSurfValid sb ∧
  cfg.qOut * sa.frameScale ≤ vkstMaxQS ∧ cfg.qOut * sb.frameScale ≤ vkstMaxQS

/-- Exact round-half-away-from-zero coordinate rescaling from `qCur` to `qOut`. -/
def vkstRescaleCoord (v : Int) (qCur qOut : Nat) : Int :=
  if qCur = qOut then v
  else
    let s := v * (qOut : Int)
    let u := s.natAbs
    let r := (u + qCur / 2) / qCur
    if s < 0 then -(r : Int) else (r : Int)

/-- Pure 2x2 Gram-matrix Cramer solution for a single Newton iteration. -/
def vkstGramCramer (fa fb gax gay gaz gbx gby gbz : Int) : Int × Int × Int :=
  let gaa := gax * gax + gay * gay + gaz * gaz
  let gab := gax * gbx + gay * gby + gaz * gbz
  let gbb := gbx * gbx + gby * gby + gbz * gbz
  let detG := gaa * gbb - gab * gab
  let alphaNum := gbb * fa - gab * fb
  let betaNum := gaa * fb - gab * fa
  (detG, alphaNum, betaNum)

/-- Exact pure model of the Newton projection iteration loop (assuming valid config & surfaces). -/
def vkstNewtonLoop (sa sb : VkabSurfModel) (cfg : VkstNewtonCfgModel) :
    Nat → Nat → VkstRatPt3Model → VkstNewtonOutModel → Nat × VkstNewtonOutModel
  | 0, it, cur, lastOut =>
    (vkstErrCertFail, { lastOut with pOut := { cur with q := cfg.qOut },
                                     itersUsed := it, certified := 0 })
  | fuel + 1, it, cur, _ =>
    if !(decide (1 ≤ cur.q) && decide (cur.q ≤ vkstMaxQ) &&
         decide (cur.q * sa.frameScale ≤ vkstMaxQS) &&
         decide (cur.q * sb.frameScale ≤ vkstMaxQS) &&
         decide (vkstInScaledQ cur.q cur.xQ) &&
         decide (vkstInScaledQ cur.q cur.yQ) &&
         decide (vkstInScaledQ cur.q cur.zQ)) then
      (vkstErrDegenerate, default)
    else
      let fa := vkcbSurfEvalRawQ sa cur.xQ cur.yQ cur.zQ cur.q
      let fb := vkcbSurfEvalRawQ sb cur.xQ cur.yQ cur.zQ cur.q
      let (gax, gay, gaz) := vkstSurfGradRawQ sa cur
      let (gbx, gby, gbz) := vkstSurfGradRawQ sb cur
      if !(decide (vkstInVal fa) && decide (vkstInVal fb) &&
           decide (vkstInGrad gax) && decide (vkstInGrad gay) && decide (vkstInGrad gaz) &&
           decide (vkstInGrad gbx) && decide (vkstInGrad gby) && decide (vkstInGrad gbz)) then
        (vkstErrCertFail, default)
      else
        let (detG, alphaNum, betaNum) := vkstGramCramer fa fb gax gay gaz gbx gby gbz
        if detG ≤ 0 then
          (vkstErrDegenerate, default)
        else
          let denQ := detG * (cur.q : Int)
          let dxQ := vkstDivRound128 ((alphaNum * gax + betaNum * gbx) * (cfg.qOut : Int)) denQ
          let dyQ := vkstDivRound128 ((alphaNum * gay + betaNum * gby) * (cfg.qOut : Int)) denQ
          let dzQ := vkstDivRound128 ((alphaNum * gaz + betaNum * gbz) * (cfg.qOut : Int)) denQ
          let nx := vkstRescaleCoord cur.xQ cur.q cfg.qOut - dxQ
          let ny := vkstRescaleCoord cur.yQ cur.q cfg.qOut - dyQ
          let nz := vkstRescaleCoord cur.zQ cur.q cfg.qOut - dzQ
          if !(decide (vkstInScaledQ cfg.qOut nx) &&
               decide (vkstInScaledQ cfg.qOut ny) &&
               decide (vkstInScaledQ cfg.qOut nz)) then
            (vkstErrCertFail, default)
          else
            let nxt : VkstRatPt3Model := ⟨nx, ny, nz, cfg.qOut⟩
            let fa2 := vkcbSurfEvalRawQ sa nx ny nz cfg.qOut
            let fb2 := vkcbSurfEvalRawQ sb nx ny nz cfg.qOut
            let qa2 := vkcbQScale sa.kind cfg.qOut
            let qb2 := vkcbQScale sb.kind cfg.qOut
            let outStep : VkstNewtonOutModel :=
              { pOut := nxt
                detG := vkabI128OfInt detG
                alphaNum := vkabI128OfInt alphaNum
                betaNum := vkabI128OfInt betaNum
                itersUsed := it + 1
                certified := 1 }
            if vkstAbsLeTolB fa2 qa2 cfg.tolANum cfg.tolADen &&
               vkstAbsLeTolB fb2 qb2 cfg.tolBNum cfg.tolBDen then
              (vkstOk, outStep)
            else
              vkstNewtonLoop sa sb cfg fuel (it + 1) nxt outStep

/-- Exact pure model of `brep_vkst_newton_project_step` (given valid config & surfaces). -/
def vkstNewtonProjectEval (sa sb : VkabSurfModel) (p0 : VkstRatPt3Model)
    (cfg : VkstNewtonCfgModel) : Nat × VkstNewtonOutModel :=
  vkstNewtonLoop sa sb cfg cfg.maxIters 0 p0 default

/-! ## 4. Layer 3: Bounded Certified SSI Predictor-Corrector Curve Marcher Models -/

/-- Exact 176-byte marcher config (`BrepVkstMarchCfg`). -/
structure VkstMarchCfgModel where
  pStart      : VkstRatPt3Model
  dirSgn      : Int
  hNum        : Nat
  hDen        : Nat
  xmin        : Int
  ymin        : Int
  zmin        : Int
  xmax        : Int
  ymax        : Int
  zmax        : Int
  maxSteps    : Nat
  stepMaxSq   : Nat
  closeTolSq  : Nat
  tolANum     : Nat
  tolADen     : Nat
  tolBNum     : Nat
  tolBDen     : Nat
  newtonIters : Nat
  outCap      : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact core fields of `BrepVkstMarchOut` (excluding embedded scratch). -/
structure VkstMarchOutModel where
  nPts       : Nat
  stopReason : Nat
  lastTx     : Int
  lastTy     : Int
  lastTz     : Int
  closedFlag : Nat
  pad0       : Nat
  pad1       : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Downshift magnitude vector `(ax, ay, az)` until `mx ≤ vkstPredShiftLim`. -/
def vkstShiftDownLoop : Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, ax, ay, az, _ => (ax, ay, az)
  | fuel + 1, ax, ay, az, mx =>
    if mx ≤ vkstPredShiftLim then (ax, ay, az)
    else vkstShiftDownLoop fuel (ax / 2) (ay / 2) (az / 2) (mx / 2)

/-- Exact pure predictor step matching `brep_vkst_predict_step`. -/
def vkstPredictStepEval (cur : VkstRatPt3Model) (tx ty tz dirSgn : Int) (hNum hDen : Nat) :
    Option VkstRatPt3Model :=
  let otx := if dirSgn < 0 then -tx else tx
  let oty := if dirSgn < 0 then -ty else ty
  let otz := if dirSgn < 0 then -tz else tz
  let ax0 := otx.natAbs
  let ay0 := oty.natAbs
  let az0 := otz.natAbs
  let mx0 := max (max ax0 ay0) az0
  let (ax, ay, az) := vkstShiftDownLoop 64 ax0 ay0 az0 mx0
  let nsq := ax * ax + ay * ay + az * az
  let nrm := vkstIsqrt64 nsq
  if nrm = 0 then none
  else
    let den := hDen * nrm
    let hq := hNum * cur.q
    let half := den / 2
    let sx := (ax * hq + half) / den
    let sy := (ay * hq + half) / den
    let sz := (az * hq + half) / den
    let px := if otx < 0 then cur.xQ - (sx : Int) else cur.xQ + (sx : Int)
    let py := if oty < 0 then cur.yQ - (sy : Int) else cur.yQ + (sy : Int)
    let pz := if otz < 0 then cur.zQ - (sz : Int) else cur.zQ + (sz : Int)
    some ⟨px, py, pz, cur.q⟩

/-- Exact dot-product positivity predicate `dirSgn * (T · d) > 0`. -/
def vkstDot3PosB (tx ty tz dirSgn dx dy dz : Int) : Bool :=
  let otx := if dirSgn < 0 then -tx else tx
  let oty := if dirSgn < 0 then -ty else ty
  let otz := if dirSgn < 0 then -tz else tz
  decide (0 < otx * dx + oty * dy + otz * dz)

/-- Point inside AABB `[xmin..zmax]` in `q`-scaled coordinates. -/
def vkstInAabbQB (cfg : VkstMarchCfgModel) (xQ yQ zQ : Int) : Bool :=
  let qi : Int := (cfg.pStart.q : Int)
  decide (cfg.xmin * qi ≤ xQ) && decide (xQ ≤ cfg.xmax * qi) &&
  decide (cfg.ymin * qi ≤ yQ) && decide (yQ ≤ cfg.ymax * qi) &&
  decide (cfg.zmin * qi ≤ zQ) && decide (zQ ≤ cfg.zmax * qi)

/-- Exact config validity predicate for `brep_vkst_march_ssi_segment` (excludes `outCap=0`). -/
def VkstMarchCfgValid (sa sb : VkabSurfModel) (cfg : VkstMarchCfgModel) : Prop :=
  (cfg.dirSgn = 1 ∨ cfg.dirSgn = -1) ∧
  1 ≤ cfg.hNum ∧ cfg.hNum ≤ vkstMaxH ∧ 1 ≤ cfg.hDen ∧ cfg.hDen ≤ vkstMaxH ∧
  vkstInCoord cfg.xmin ∧ vkstInCoord cfg.ymin ∧ vkstInCoord cfg.zmin ∧
  vkstInCoord cfg.xmax ∧ vkstInCoord cfg.ymax ∧ vkstInCoord cfg.zmax ∧
  cfg.xmin ≤ cfg.xmax ∧ cfg.ymin ≤ cfg.ymax ∧ cfg.zmin ≤ cfg.zmax ∧
  1 ≤ cfg.maxSteps ∧ cfg.maxSteps ≤ vkstMaxSteps ∧
  1 ≤ cfg.stepMaxSq ∧ cfg.stepMaxSq ≤ vkstMaxStepSq ∧
  cfg.closeTolSq ≤ vkstMaxStepSq ∧
  cfg.tolANum ≤ vkstMaxTol ∧ 1 ≤ cfg.tolADen ∧ cfg.tolADen ≤ vkstMaxTol ∧
  cfg.tolBNum ≤ vkstMaxTol ∧ 1 ≤ cfg.tolBDen ∧ cfg.tolBDen ≤ vkstMaxTol ∧
  1 ≤ cfg.newtonIters ∧ cfg.newtonIters ≤ vkstMaxNewtonIters ∧
  VkabSurfValid sa ∧ VkabSurfValid sb ∧
  1 ≤ cfg.pStart.q ∧ cfg.pStart.q ≤ vkstMaxQ ∧
  cfg.pStart.q * sa.frameScale ≤ vkstMaxQS ∧ cfg.pStart.q * sb.frameScale ≤ vkstMaxQS

/-- Exact start-point certification predicate for `brep_vkst_march_ssi_segment`. -/
def VkstMarchStartOk (sa sb : VkabSurfModel) (cfg : VkstMarchCfgModel) : Prop :=
  vkstInAabbQB cfg cfg.pStart.xQ cfg.pStart.yQ cfg.pStart.zQ = true ∧
  vkstAbsLeTolB (vkcbSurfEvalRawQ sa cfg.pStart.xQ cfg.pStart.yQ cfg.pStart.zQ cfg.pStart.q)
    (vkcbQScale sa.kind cfg.pStart.q) cfg.tolANum cfg.tolADen = true ∧
  vkstAbsLeTolB (vkcbSurfEvalRawQ sb cfg.pStart.xQ cfg.pStart.yQ cfg.pStart.zQ cfg.pStart.q)
    (vkcbQScale sb.kind cfg.pStart.q) cfg.tolBNum cfg.tolBDen = true

/-- Single non-recursive step of `brep_vkst_march_ssi_segment` (returns `.inl done` on stop or
`.inr (acc', ltx', lty', ltz')` to continue). -/
def vkstMarchOneStep (sa sb : VkabSurfModel) (cfg : VkstMarchCfgModel)
    (step : Nat) (acc : List VkstRatPt3Model) (ltx lty ltz : Int) :
    Sum (Nat × List VkstRatPt3Model × VkstMarchOutModel)
        (List VkstRatPt3Model × Int × Int × Int) :=
  let cur := acc.getD step cfg.pStart
  let (trc, tout) := vkstSsiTangentEval sa sb cur
  if trc ≠ vkstOk ∨ tout.status = vkstTanSingular then
    Sum.inl (vkstOk, acc, ⟨step + 1, vkstStopSingular, ltx, lty, ltz, 0, 0, 0⟩)
  else
    match vkstPredictStepEval cur tout.tx tout.ty tout.tz cfg.dirSgn cfg.hNum cfg.hDen with
    | none => Sum.inl (vkstOk, acc, ⟨step + 1, vkstStopSingular, ltx, lty, ltz, 0, 0, 0⟩)
    | some pred =>
      if !vkstInAabbQB cfg pred.xQ pred.yQ pred.zQ then
        Sum.inl (vkstOk, acc, ⟨step + 1, vkstStopBoundaryBox, ltx, lty, ltz, 0, 0, 0⟩)
      else
        let ncfg : VkstNewtonCfgModel :=
          ⟨cfg.pStart.q, cfg.tolANum, cfg.tolADen, cfg.tolBNum, cfg.tolBDen, cfg.newtonIters⟩
        let (nrc, nout) := vkstNewtonProjectEval sa sb pred ncfg
        if nrc = vkstErrDegenerate then
          Sum.inl (vkstOk, acc, ⟨step + 1, vkstStopSingular, ltx, lty, ltz, 0, 0, 0⟩)
        else if nrc ≠ vkstOk then
          Sum.inl (vkstOk, acc, ⟨step + 1, vkstStopCorrectorFail, ltx, lty, ltz, 0, 0, 0⟩)
        else
          let nxt := nout.pOut
          if !vkstInAabbQB cfg nxt.xQ nxt.yQ nxt.zQ then
            Sum.inl (vkstOk, acc, ⟨step + 1, vkstStopBoundaryBox, ltx, lty, ltz, 0, 0, 0⟩)
          else
            let ddx := nxt.xQ - cur.xQ
            let ddy := nxt.yQ - cur.yQ
            let ddz := nxt.zQ - cur.zQ
            let d2 := (ddx * ddx + ddy * ddy + ddz * ddz).toNat
            let qq := cfg.pStart.q * cfg.pStart.q
            if d2 = 0 ∨ cfg.stepMaxSq * qq < d2 ∨
               !vkstDot3PosB tout.tx tout.ty tout.tz cfg.dirSgn ddx ddy ddz then
              Sum.inl (vkstOk, acc, ⟨step + 1, vkstStopCorrectorFail, ltx, lty, ltz, 0, 0, 0⟩)
            else if cfg.outCap ≤ step + 1 then
              Sum.inl (vkstErrCapacity, acc, ⟨step + 1, 0, ltx, lty, ltz, 0, 0, 0⟩)
            else
              let ltx' := if cfg.dirSgn < 0 then -tout.tx else tout.tx
              let lty' := if cfg.dirSgn < 0 then -tout.ty else tout.ty
              let ltz' := if cfg.dirSgn < 0 then -tout.tz else tout.tz
              let acc' := acc ++ [nxt]
              let step' := step + 1
              if 3 ≤ step' then
                let cx := nxt.xQ - cfg.pStart.xQ
                let cy := nxt.yQ - cfg.pStart.yQ
                let cz := nxt.zQ - cfg.pStart.zQ
                let cd2 := (cx * cx + cy * cy + cz * cz).toNat
                if cd2 ≤ cfg.closeTolSq * qq then
                  Sum.inl (vkstOk, acc', ⟨step' + 1, vkstStopClosedLoop, ltx', lty', ltz', 1, 0, 0⟩)
                else
                  Sum.inr (acc', ltx', lty', ltz')
              else
                Sum.inr (acc', ltx', lty', ltz')

/-- Exact pure step loop of `brep_vkst_march_ssi_segment`. -/
def vkstMarchLoop (sa sb : VkabSurfModel) (cfg : VkstMarchCfgModel) :
    Nat → Nat → List VkstRatPt3Model → Int → Int → Int →
      Nat × List VkstRatPt3Model × VkstMarchOutModel
  | 0, step, acc, ltx, lty, ltz =>
    (vkstOk, acc, ⟨step + 1, vkstStopMaxSteps, ltx, lty, ltz, 0, 0, 0⟩)
  | fuel + 1, step, acc, ltx, lty, ltz =>
    match vkstMarchOneStep sa sb cfg step acc ltx lty ltz with
    | Sum.inl done => done
    | Sum.inr (acc', ltx', lty', ltz') =>
      vkstMarchLoop sa sb cfg fuel (step + 1) acc' ltx' lty' ltz'

/-- Exact pure model of `brep_vkst_march_ssi_segment` (given valid config & certified start). -/
def vkstMarchSsiEval (sa sb : VkabSurfModel) (cfg : VkstMarchCfgModel) :
    Nat × List VkstRatPt3Model × VkstMarchOutModel :=
  vkstMarchLoop sa sb cfg cfg.maxSteps 0 [cfg.pStart] 0 0 0

/-! ## 5. Layer 4: Branch/Plane Splitter & Exact Hermite-to-Bezier Models -/

/-- Exact 32-byte plane model `ax*x + ay*y + az*z + d = 0`. -/
structure VkstPlaneModel where
  ax : Int
  ay : Int
  az : Int
  d  : Int
  deriving DecidableEq, Repr, Inhabited

/-- Exact 32-byte split event output model. -/
structure VkstSplitEvtModel where
  sampleIdx : Nat
  kind      : Nat
  planeIdx  : Nat
  pad       : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Single plane validity predicate. -/
def VkstPlaneValid (pl : VkstPlaneModel) : Prop :=
  vkstInPlaneA pl.ax ∧ vkstInPlaneA pl.ay ∧ vkstInPlaneA pl.az ∧ vkstInPlaneD pl.d ∧
  ¬(pl.ax = 0 ∧ pl.ay = 0 ∧ pl.az = 0)

/-- Exact `q`-scaled integer plane evaluation `q * F_plane(pt)`. -/
def vkstPlaneEvalQ (pl : VkstPlaneModel) (pt : VkstRatPt3Model) : Int :=
  pl.ax * pt.xQ + pl.ay * pt.yQ + pl.az * pt.zQ + pl.d * (pt.q : Int)

/-- Exact sign-change crossing predicate `F_plane(p0) * F_plane(p1) ≤ 0`. -/
def vkstPlaneCrossesB (pl : VkstPlaneModel) (p0 p1 : VkstRatPt3Model) : Bool :=
  let f0 := vkstPlaneEvalQ pl p0
  let f1 := vkstPlaneEvalQ pl p1
  decide (f0 = 0 ∨ f1 = 0 ∨ (f0 < 0 ∧ 0 < f1) ∨ (0 < f0 ∧ f1 < 0))

/-- Find first crossing plane index `j < planes.length` between `p0` and `p1`. -/
def vkstFindCrossPlane (planes : List VkstPlaneModel) (p0 p1 : VkstRatPt3Model) : Option Nat :=
  let rec go : Nat → List VkstPlaneModel → Option Nat
    | _, [] => none
    | j, pl :: rest =>
      if vkstPlaneCrossesB pl p0 p1 then some j else go (j + 1) rest
  go 0 planes

/-- Exact pure loop of `brep_vkst_detect_branch_and_split` (given valid inputs). -/
def vkstDetectSplitLoop (sa sb : VkabSurfModel) (pts : List VkstRatPt3Model)
    (planes : List VkstPlaneModel) (outCap : Nat) :
    Nat → Nat → List VkstSplitEvtModel → Nat × List VkstSplitEvtModel
  | 0, _, acc => (vkstOk, acc)
  | fuel + 1, k, acc =>
    let pt := pts.getD k default
    let (trc, tout) := vkstSsiTangentEval sa sb pt
    if trc ≠ vkstOk then (trc, acc)
    else if tout.status = vkstTanSingular then
      if outCap ≤ acc.length then (vkstErrCapacity, acc)
      else vkstDetectSplitLoop sa sb pts planes outCap fuel (k + 1)
             (acc ++ [⟨k, vkstSplitSingular, 0, 0⟩])
    else if k + 1 < pts.length then
      let pt1 := pts.getD (k + 1) default
      match vkstFindCrossPlane planes pt pt1 with
      | none => vkstDetectSplitLoop sa sb pts planes outCap fuel (k + 1) acc
      | some j =>
        if outCap ≤ acc.length then (vkstErrCapacity, acc)
        else vkstDetectSplitLoop sa sb pts planes outCap fuel (k + 1)
               (acc ++ [⟨k, vkstSplitPlaneCross, j, 0⟩])
    else
      vkstDetectSplitLoop sa sb pts planes outCap fuel (k + 1) acc

/-- Exact pure model of `brep_vkst_detect_branch_and_split`. -/
def vkstDetectSplitEval (sa sb : VkabSurfModel) (pts : List VkstRatPt3Model)
    (planes : List VkstPlaneModel) (outCap : Nat) : Nat × List VkstSplitEvtModel :=
  vkstDetectSplitLoop sa sb pts planes outCap pts.length 0 []

/-- Exact 144-byte Hermite-to-Bezier input model (`BrepVkstHermiteIn`). -/
structure VkstHermiteInModel where
  p0   : VkstRatPt3Model
  t0x  : Int
  t0y  : Int
  t0z  : Int
  pad0 : Nat
  p1   : VkstRatPt3Model
  t1x  : Int
  t1y  : Int
  t1z  : Int
  cNum : Nat
  cDen : Nat
  pad1 : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact 160-byte cubic Bezier output model (`BrepVkstBezierOut`). -/
structure VkstBezierOutModel where
  b0x  : Int
  b0y  : Int
  b0z  : Int
  b1x  : Int
  b1y  : Int
  b1z  : Int
  b2x  : Int
  b2y  : Int
  b2z  : Int
  b3x  : Int
  b3y  : Int
  b3z  : Int
  wDen : Nat
  minX : Int
  minY : Int
  minZ : Int
  maxX : Int
  maxY : Int
  maxZ : Int
  pad  : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact input validity predicate for `brep_vkst_fit_hermite_bezier_seg`. -/
def VkstHermiteInValid (inp : VkstHermiteInModel) : Prop :=
  1 ≤ inp.p0.q ∧ inp.p0.q ≤ vkstMaxQ ∧ 1 ≤ inp.p1.q ∧ inp.p1.q ≤ vkstMaxQ ∧
  1 ≤ inp.cNum ∧ inp.cNum ≤ vkstMaxCScale ∧ 1 ≤ inp.cDen ∧ inp.cDen ≤ vkstMaxCScale ∧
  vkstInScaledQ inp.p0.q inp.p0.xQ ∧ vkstInScaledQ inp.p0.q inp.p0.yQ ∧
  vkstInScaledQ inp.p0.q inp.p0.zQ ∧
  vkstInScaledQ inp.p1.q inp.p1.xQ ∧ vkstInScaledQ inp.p1.q inp.p1.yQ ∧
  vkstInScaledQ inp.p1.q inp.p1.zQ ∧
  vkstInGrad inp.t0x ∧ vkstInGrad inp.t0y ∧ vkstInGrad inp.t0z ∧
  vkstInGrad inp.t1x ∧ vkstInGrad inp.t1y ∧ vkstInGrad inp.t1z ∧
  ¬(inp.t0x = 0 ∧ inp.t0y = 0 ∧ inp.t0z = 0) ∧
  ¬(inp.t1x = 0 ∧ inp.t1y = 0 ∧ inp.t1z = 0)

/-- Exact pure model of `brep_vkst_fit_hermite_bezier_seg`. -/
def vkstFitHermiteBezier (inp : VkstHermiteInModel) : VkstBezierOutModel :=
  let w := 3 * inp.p0.q * inp.p1.q * inp.cDen
  let k0 : Int := (3 * inp.p1.q * inp.cDen : Nat)
  let k1 : Int := (3 * inp.p0.q * inp.cDen : Nat)
  let kt : Int := (inp.p0.q * inp.p1.q * inp.cNum : Nat)
  let b0x := k0 * inp.p0.xQ; let b0y := k0 * inp.p0.yQ; let b0z := k0 * inp.p0.zQ
  let b1x := b0x + kt * inp.t0x; let b1y := b0y + kt * inp.t0y; let b1z := b0z + kt * inp.t0z
  let b3x := k1 * inp.p1.xQ; let b3y := k1 * inp.p1.yQ; let b3z := k1 * inp.p1.zQ
  let b2x := b3x - kt * inp.t1x; let b2y := b3y - kt * inp.t1y; let b2z := b3z - kt * inp.t1z
  let mnx := min (min (min b0x b1x) b2x) b3x
  let mny := min (min (min b0y b1y) b2y) b3y
  let mnz := min (min (min b0z b1z) b2z) b3z
  let mxx := max (max (max b0x b1x) b2x) b3x
  let mxy := max (max (max b0y b1y) b2y) b3y
  let mxz := max (max (max b0z b1z) b2z) b3z
  { b0x := b0x, b0y := b0y, b0z := b0z
    b1x := b1x, b1y := b1y, b1z := b1z
    b2x := b2x, b2y := b2y, b2z := b2z
    b3x := b3x, b3y := b3y, b3z := b3z
    wDen := w
    minX := vkstFloorDivU64 mnx w
    minY := vkstFloorDivU64 mny w
    minZ := vkstFloorDivU64 mnz w
    maxX := vkstCeilDivU64 mxx w
    maxY := vkstCeilDivU64 mxy w
    maxZ := vkstCeilDivU64 mxz w
    pad := 0 }

/-- Exact `CReal³` evaluation of the rational cubic Bezier curve `B(t)` at `t : CReal`. -/
noncomputable def vkstCubicBezierReal (b : VkstBezierOutModel) (t : CReal) : Pt3 :=
  let s := (1 : CReal) - t
  let w : CReal := CReal.ofRat ((b.wDen : Int) : Rat)
  let c0 := s * s * s
  let c1 := (3 : CReal) * s * s * t
  let c2 := (3 : CReal) * s * t * t
  let c3 := t * t * t
  let ofI (z : Int) : CReal := CReal.ofRat (z : Rat)
  ( (c0 * ofI b.b0x + c1 * ofI b.b1x + c2 * ofI b.b2x + c3 * ofI b.b3x) / w
  , (c0 * ofI b.b0y + c1 * ofI b.b1y + c2 * ofI b.b2y + c3 * ofI b.b3y) / w
  , (c0 * ofI b.b0z + c1 * ofI b.b1z + c2 * ofI b.b2z + c3 * ofI b.b3z) / w )

/-- Exact `CReal³` derivative `B'(t) = 3 * Σ_{j=0}^2 B_{2,j}(t) (B_{j+1} - B_j) / W`. -/
noncomputable def vkstCubicBezierDerivReal (b : VkstBezierOutModel) (t : CReal) : Pt3 :=
  let s := (1 : CReal) - t
  let w : CReal := CReal.ofRat ((b.wDen : Int) : Rat)
  let d0 := (3 : CReal) * s * s
  let d1 := (6 : CReal) * s * t
  let d2 := (3 : CReal) * t * t
  let ofI (z : Int) : CReal := CReal.ofRat (z : Rat)
  ( (d0 * (ofI b.b1x - ofI b.b0x) + d1 * (ofI b.b2x - ofI b.b1x) +
     d2 * (ofI b.b3x - ofI b.b2x)) / w
  , (d0 * (ofI b.b1y - ofI b.b0y) + d1 * (ofI b.b2y - ofI b.b1y) +
     d2 * (ofI b.b3y - ofI b.b2y)) / w
  , (d0 * (ofI b.b1z - ofI b.b0z) + d1 * (ofI b.b2z - ofI b.b1z) +
     d2 * (ofI b.b3z - ofI b.b2z)) / w )

/-- Exact `CReal³` AABB containment predicate. -/
noncomputable def vkstPtInAabbReal (minX minY minZ maxX maxY maxZ : Int) (p : Pt3) : Prop :=
  CReal.ofRat (minX : Rat) ≤ p.1 ∧ p.1 ≤ CReal.ofRat (maxX : Rat) ∧
  CReal.ofRat (minY : Rat) ≤ p.2.1 ∧ p.2.1 ≤ CReal.ofRat (maxY : Rat) ∧
  CReal.ofRat (minZ : Rat) ≤ p.2.2 ∧ p.2.2 ≤ CReal.ofRat (maxZ : Rat)

/-! ## 6. Concrete Non-Vacuity Witnesses (Plane∩Cylinder Ellipse & Steinmetz Cyl∩Cyl) -/

/-- Tilted plane `3y + 4z = 0` (`frameScale = 5`, `U=(5,0,0), V=(0,4,-3), W=(0,3,4)`). -/
def witVkstTiltPlane : VkabSurfModel :=
  ⟨0, vkabSurfPlane, 5, 0, 0, 0, 5, 0, 0, 0, 4, -3, 0, 3, 4, 0, 0⟩

/-- Vertical cylinder `x^2 + y^2 = 25` (`R = 5`, `frameScale = 1`). -/
def witVkstCylZ5 : VkabSurfModel :=
  ⟨1, vkabSurfCylinder, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 5, 0⟩

/-- Exact point `(5, 0, 0)` on `witVkstTiltPlane ∩ witVkstCylZ5` ellipse. -/
def witVkstEllPt : VkstRatPt3Model := ⟨5, 0, 0, 1⟩

/-- Horizontal cylinder `y^2 + z^2 = 100` (`R = 10`, `U=(0,1,0), V=(0,0,1), W=(1,0,0)`). -/
def witVkstCylX10 : VkabSurfModel :=
  ⟨2, vkabSurfCylinder, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 10, 0⟩

/-- Vertical cylinder `x^2 + y^2 = 100` (`R = 10`, `U=(1,0,0), V=(0,1,0), W=(0,0,1)`). -/
def witVkstCylZ10 : VkabSurfModel :=
  ⟨3, vkabSurfCylinder, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 10, 0⟩

/-- Steinmetz `CylX(R=10) ∩ CylZ(R=10)` march config starting at `(6, 8, 6)` (`q = 16`, 4 steps). -/
def witVkstSteinmetzCfg : VkstMarchCfgModel :=
  { pStart := ⟨96, 128, 96, 16⟩
    dirSgn := 1
    hNum := 1
    hDen := 2
    xmin := -12, ymin := -12, zmin := -12
    xmax := 12, ymax := 12, zmax := 12
    maxSteps := 4
    stepMaxSq := 4
    closeTolSq := 1
    tolANum := 2, tolADen := 1
    tolBNum := 2, tolBDen := 1
    newtonIters := 4
    outCap := 8 }

end

end LeanQbe.T.Examples.BRep.Ref
