/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.AnalyticTotal
public import LeanQbe.T.Examples.BRep.Ref.VKernelAnalyticBool

/-!
# Pure Mathematical Reference Model for Wave G4 `NativeBRepVKernelCad3D`
  (`BRep/Ref/VKernelCad3D.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems/lemmas, `0` C0/Spec/Proof/Src
imports, `100%` `@[expose]`, all `CReal`/`Rat` value defs marked `noncomputable def`, all public
declarations prefixed `vkCad3d*` / `VkCad3d*` for `[M7]`) backing `NativeBRepVKernelCad3D`:
1. Exact 128-bit arithmetic, 5-surface rational-point evaluator (`1 ≤ q ≤ 4`), & CSG DAG sign.
2. Stage 1 (`3D → 2D → 1D`) pairwise z-projection, rational x-event collection, & exact 128-bit
   sort/dedup; Stage 2 (`1D → 2D`) alternating base cell complex & exact `q = 2` samples.
3. Stage 3 (`2D → 3D`) cylindrical stack lifting, exact `(sigmaA, sigmaB)` sign evaluation,
   lower-dim adjacency & separating-sheet construction; Stage 4 Requicha `cl(int(RawOp))`
   regularization, boundary extraction, `2k`-sheet pinch decomposition, & `d ≥ 3` vertex-star
   link balance + constructive `CReal³` cylindrical cell regions `vkCad3dCellRegion`.
4. Gap-4a verified host-glue replacement models:
   - exact closed-form convex containment `vkCad3dCheckConvexContainment` + `vkCad3dPrimToSolidDesc`
   - exact `VkPolyShell` + `Bsp3D` → `BrepPbtArena` promoter `vkCad3dPromotePolyToPbt`
   - exact 2D line/arc/circle loop simplicity & hole-nesting checker `vkCad3dCheck2dLoopSimple`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Exact Overflow-Safe Bounds, Tags, & Return Codes -/

abbrev vkCad3dCoordBound : Int := 16384
abbrev vkCad3dMaxQ : Nat := 4
abbrev vkCad3dZRootBound : Int := 16383
abbrev vkCad3dZInf : Int := 16384
abbrev vkCad3dMaxDen : Nat := 1048576
abbrev vkCad3dMaxNum : Int := 1099511627776
abbrev vkCad3dMaxSurfsProj : Nat := 64
abbrev vkCad3dMaxEvents : Nat := 2048
abbrev vkCad3dMaxFibers : Nat := 2048
abbrev vkCad3dMaxYPerFiber : Nat := 256
abbrev vkCad3dMaxZRoots : Nat := 256
abbrev vkCad3dMaxBase : Nat := 4096
abbrev vkCad3dMaxCells : Nat := 16384
abbrev vkCad3dMaxAdjs : Nat := 16384
abbrev vkCad3dMaxSheets : Nat := 16384
abbrev vkCad3dMaxBranches : Nat := 4096
abbrev vkCad3dMaxSectors : Nat := 16384
abbrev vkCad3dMaxVerts : Nat := 4096
abbrev vkCad3dMaxIncids : Nat := 16384
abbrev vkCad3dMaxPoly : Nat := 16384
abbrev vkCad3dMaxLoops2d : Nat := 256
abbrev vkCad3dMaxSegs2d : Nat := 4096
abbrev vkCad3dSlabBound : Int := 1125899906842624

abbrev vkCad3dEvalErr : Int := 2
abbrev vkCad3dOk : Nat := 1
abbrev vkCad3dErrDegenerate : Nat := 3
abbrev vkCad3dErrCapacity : Nat := 5
abbrev vkCad3dErrCertFail : Nat := 6
abbrev vkCad3dCtxActive : Nat := 1

abbrev vkCad3dPrimBox : Nat := 0
abbrev vkCad3dPrimCylinder : Nat := 1
abbrev vkCad3dPrimCone : Nat := 2
abbrev vkCad3dPrimSphere : Nat := 3
abbrev vkCad3dPrimTorus : Nat := 4

abbrev vkCad3dSegLine : Nat := 0
abbrev vkCad3dSegArc : Nat := 1
abbrev vkCad3dSegCircle : Nat := 2

def vkCad3dInI64 (v : Int) : Prop := -(2 ^ 63 : Int) ≤ v ∧ v < 2 ^ 63
def vkCad3dInI32 (v : Int) : Prop := -(2 ^ 31 : Int) ≤ v ∧ v < 2 ^ 31
def vkCad3dInCoord (v : Int) : Prop := -vkCad3dCoordBound ≤ v ∧ v ≤ vkCad3dCoordBound
def vkCad3dInZRoot (v : Int) : Prop := -vkCad3dZRootBound ≤ v ∧ v ≤ vkCad3dZRootBound
def vkCad3dInSlab (v : Int) : Prop := -vkCad3dSlabBound ≤ v ∧ v ≤ vkCad3dSlabBound
def vkCad3dInScaledQ (q : Nat) (v : Int) : Prop :=
  -(vkCad3dCoordBound * (q : Int)) ≤ v ∧ v ≤ vkCad3dCoordBound * (q : Int)

def vkCad3dIntSign (v : Int) : Int :=
  if v < 0 then -1 else if 0 < v then 1 else 0

/-! ## 2. Group 1: Exact 128-Bit Arithmetic, Rational 5-Surface Evaluator, & CSG DAG -/

def vkCad3dUmul64Hi (ua ub : Nat) : Nat := (ua * ub) / (2 ^ 64)
def vkCad3dMul128Hi (a b : Int) : Int := Int.ediv (a * b) (2 ^ 64 : Int)
def vkCad3dCmpMul128 (a b c d : Int) : Int := vkCad3dIntSign (a * b - c * d)

structure VkCad3dRatPt3Model where
  xQ : Int
  yQ : Int
  zQ : Int
  q  : Nat
  deriving DecidableEq, Repr, Inhabited

def vkCad3dRatPt3Valid (pt : VkCad3dRatPt3Model) : Prop :=
  1 ≤ pt.q ∧ pt.q ≤ vkCad3dMaxQ ∧
  vkCad3dInScaledQ pt.q pt.xQ ∧ vkCad3dInScaledQ pt.q pt.yQ ∧ vkCad3dInScaledQ pt.q pt.zQ

def vkCad3dSurfLocalQ (s : VkabSurfModel) (px py pz : Int) (q : Nat) : Int × Int × Int :=
  let qi : Int := (q : Int)
  let dx := px - qi * s.cx
  let dy := py - qi * s.cy
  let dz := pz - qi * s.cz
  ( dx * s.ux + dy * s.uy + dz * s.uz
  , dx * s.vx + dy * s.vy + dz * s.vz
  , dx * s.wx + dy * s.wy + dz * s.wz )

def vkCad3dSurfEvalRawQ (s : VkabSurfModel) (px py pz : Int) (q : Nat) : Int :=
  let (lx, ly, lz) := vkCad3dSurfLocalQ s px py pz q
  let qsc : Int := (q : Int) * (s.frameScale : Int)
  if s.kind = vkabSurfPlane then
    lz
  else if s.kind = vkabSurfCylinder then
    let qsr1 := qsc * s.r1
    (lx * lx + ly * ly) - qsr1 * qsr1
  else if s.kind = vkabSurfCone then
    (s.r2 * s.r2) * (lx * lx + ly * ly) - (s.r1 * s.r1) * (lz * lz)
  else if s.kind = vkabSurfSphere then
    let qsr1 := qsc * s.r1
    (lx * lx + ly * ly + lz * lz) - qsr1 * qsr1
  else
    let rho2 := lx * lx + ly * ly
    let lz2 := lz * lz
    let qsr1 := qsc * s.r1
    let qsr2 := qsc * s.r2
    let qsr1_2 := qsr1 * qsr1
    let qsr2_2 := qsr2 * qsr2
    let qv := rho2 + lz2 + qsr1_2 - qsr2_2
    qv * qv - (4 * qsr1_2) * rho2

def vkCad3dSurfEvalSignQ (s : VkabSurfModel) (px py pz : Int) (q inward : Nat) : Int :=
  let sgn := vkCad3dIntSign (vkCad3dSurfEvalRawQ s px py pz q)
  if inward = 0 then sgn else -sgn

def VkCad3dCsgNodeValid (nSurfs i : Nat) (nd : VkabCsgNodeModel) : Prop :=
  if nd.op = vkabCsgLeaf then
    nd.leftIdx < nSurfs ∧ nd.rightIdx ≤ 1 ∧ nd.hasSlab ≤ 1 ∧
    (nd.hasSlab = 1 → vkCad3dInSlab nd.zLo ∧ vkCad3dInSlab nd.zHi ∧ nd.zLo < nd.zHi)
  else if nd.op = vkabCsgUnion ∨ nd.op = vkabCsgInter ∨ nd.op = vkabCsgDiff then
    nd.leftIdx < i ∧ nd.rightIdx < i
  else if nd.op = vkabCsgComp then
    nd.leftIdx < i
  else False

def VkCad3dSolidDescValid (sol : VkabSolidDescModel) : Prop :=
  0 < sol.surfs.length ∧ sol.surfs.length ≤ vkabMaxCount ∧
  0 < sol.nodes.length ∧ sol.nodes.length ≤ vkabMaxNodes ∧
  ∀ (i : Nat) (hi : i < sol.nodes.length),
    let nd := sol.nodes[i]'hi
    VkCad3dCsgNodeValid sol.surfs.length i nd ∧
    (nd.op = vkabCsgLeaf → VkabSurfValid (sol.surfs.getD nd.leftIdx default))

def vkCad3dEvalCsgNodeStepQ (surfs : List VkabSurfModel) (pt : VkCad3dRatPt3Model)
    (acc : List Int) (nd : VkabCsgNodeModel) : Int :=
  if nd.op = vkabCsgLeaf then
    let s := surfs.getD nd.leftIdx default
    let base := vkCad3dSurfEvalSignQ s pt.xQ pt.yQ pt.zQ pt.q nd.rightIdx
    if nd.hasSlab = 0 then base
    else
      let (_, _, lz) := vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q
      let qi : Int := (pt.q : Int)
      let qzlo := qi * nd.zLo
      let qzhi := qi * nd.zHi
      let slabS : Int :=
        if lz < qzlo ∨ qzhi < lz then 1
        else if lz = qzlo ∨ lz = qzhi then 0
        else -1
      if base < slabS then slabS else base
  else if nd.op = vkabCsgUnion then
    let sa := acc.getD nd.leftIdx 1
    let sb := acc.getD nd.rightIdx 1
    if sb < sa then sb else sa
  else if nd.op = vkabCsgInter then
    let sa := acc.getD nd.leftIdx 1
    let sb := acc.getD nd.rightIdx 1
    if sa < sb then sb else sa
  else if nd.op = vkabCsgDiff then
    let sa := acc.getD nd.leftIdx 1
    let nsb := -(acc.getD nd.rightIdx 1)
    if sa < nsb then nsb else sa
  else
    -(acc.getD nd.leftIdx 1)

def vkCad3dEvalCsgAuxQ (surfs : List VkabSurfModel) (pt : VkCad3dRatPt3Model)
    (nodes : List VkabCsgNodeModel) (acc : List Int) : List Int :=
  match nodes with
  | [] => acc
  | nd :: rest =>
    vkCad3dEvalCsgAuxQ surfs pt rest (acc ++ [vkCad3dEvalCsgNodeStepQ surfs pt acc nd])

def vkCad3dClassifyCsgQ (sol : VkabSolidDescModel) (pt : VkCad3dRatPt3Model) : Int :=
  let vals := vkCad3dEvalCsgAuxQ sol.surfs pt sol.nodes []
  vals.getD (sol.nodes.length - 1) 1

noncomputable def vkCad3dRatPt3ToPt3 (pt : VkCad3dRatPt3Model) : Pt3 :=
  let qR : CReal := CReal.ofRat ((pt.q : Int) : Rat)
  ( CReal.ofRat (pt.xQ : Rat) / qR
  , CReal.ofRat (pt.yQ : Rat) / qR
  , CReal.ofRat (pt.zQ : Rat) / qR )

/-! ## 3. Group 2: Stage 1 (`3D→2D→1D`) Projection/Event Sort & Stage 2 (`1D→2D`) Base Complex -/

structure VkCad3dRatEventModel where
  num     : Int
  den     : Nat
  srcMask : Nat
  kind    : Nat
  deriving DecidableEq, Repr, Inhabited

structure VkCad3dProjInfoModel where
  a2          : Int
  b2          : Int
  nEmitted    : Nat
  hasRadPlane : Nat
  radNum      : Int
  radDen      : Nat
  deriving DecidableEq, Repr, Inhabited

def vkCad3dRatEventValid (e : VkCad3dRatEventModel) : Prop :=
  1 ≤ e.den ∧ e.den ≤ vkCad3dMaxDen ∧ -vkCad3dMaxNum ≤ e.num ∧ e.num ≤ vkCad3dMaxNum

def vkCad3dSurfZLead (s : VkabSurfModel) : Int :=
  if s.kind = vkabSurfPlane then 0
  else if s.kind = vkabSurfCylinder then s.uz * s.uz + s.vz * s.vz
  else if s.kind = vkabSurfCone then
    (s.r2 * s.r2) * (s.uz * s.uz + s.vz * s.vz) - (s.r1 * s.r1) * (s.wz * s.wz)
  else
    let sc : Int := (s.frameScale : Int)
    sc * sc

def vkCad3dProjectSurfEvents (s : VkabSurfModel) (srcMask : Nat) : List VkCad3dRatEventModel :=
  let c0 : VkCad3dRatEventModel := { num := s.cx, den := 1, srcMask := srcMask, kind := 0 }
  if s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere then
    [ c0
    , { num := s.cx - s.r1, den := 1, srcMask := srcMask, kind := 1 }
    , { num := s.cx + s.r1, den := 1, srcMask := srcMask, kind := 1 } ]
  else if s.kind = vkabSurfTorus then
    let ro := s.r1 + s.r2
    let ri := s.r1 - s.r2
    [ c0
    , { num := s.cx - ro, den := 1, srcMask := srcMask, kind := 1 }
    , { num := s.cx - ri, den := 1, srcMask := srcMask, kind := 1 }
    , { num := s.cx + ri, den := 1, srcMask := srcMask, kind := 1 }
    , { num := s.cx + ro, den := 1, srcMask := srcMask, kind := 1 } ]
  else
    [c0]

def vkCad3dPairRadPlane (sa sb : VkabSurfModel) : Option (Int × Nat) :=
  if (sa.kind = vkabSurfSphere ∨ sa.kind = vkabSurfCylinder) ∧
     (sb.kind = vkabSurfSphere ∨ sb.kind = vkabSurfCylinder) ∧
     sa.cx ≠ sb.cx then
    let dx := sb.cx - sa.cx
    let rawN := sb.cx * sb.cx - sa.cx * sa.cx + sa.r1 * sa.r1 - sb.r1 * sb.r1
    if 0 < dx then some (rawN, (2 * dx).toNat)
    else some (-rawN, (2 * (-dx)).toNat)
  else none

def vkCad3dProjectZPairEvents (sa sb : VkabSurfModel) : List VkCad3dRatEventModel :=
  let ea := vkCad3dProjectSurfEvents sa 1
  let eb := vkCad3dProjectSurfEvents sb 2
  match vkCad3dPairRadPlane sa sb with
  | none => ea ++ eb
  | some (rn, rd) => ea ++ eb ++ [{ num := rn, den := rd, srcMask := 3, kind := 2 }]

def vkCad3dProjectZPairInfo (sa sb : VkabSurfModel) : VkCad3dProjInfoModel :=
  let evs := vkCad3dProjectZPairEvents sa sb
  match vkCad3dPairRadPlane sa sb with
  | none =>
    { a2 := vkCad3dSurfZLead sa, b2 := vkCad3dSurfZLead sb
      nEmitted := evs.length, hasRadPlane := 0, radNum := 0, radDen := 1 }
  | some (rn, rd) =>
    { a2 := vkCad3dSurfZLead sa, b2 := vkCad3dSurfZLead sb
      nEmitted := evs.length, hasRadPlane := 1, radNum := rn, radDen := rd }

def vkCad3dCollectXEvents (solA solB : VkabSolidDescModel)
    (extra : List VkCad3dRatEventModel) : List VkCad3dRatEventModel :=
  let pairEvs := solA.surfs.flatMap fun sa =>
    solB.surfs.flatMap fun sb => vkCad3dProjectZPairEvents sa sb
  pairEvs ++ extra

def vkCad3dRatEventCmp (a b : VkCad3dRatEventModel) : Int :=
  vkCad3dCmpMul128 a.num (b.den : Int) b.num (a.den : Int)

def vkCad3dRatEventLt (a b : VkCad3dRatEventModel) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

def vkCad3dRatEventEq (a b : VkCad3dRatEventModel) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

def vkCad3dSwapEv (xs : List VkCad3dRatEventModel) (i j : Nat) : List VkCad3dRatEventModel :=
  let vi := xs.getD i default
  let vj := xs.getD j default
  (xs.set i vj).set j vi

def vkCad3dInsertDownEv : List VkCad3dRatEventModel → Nat → List VkCad3dRatEventModel
  | xs, 0 => xs
  | xs, j + 1 =>
    let prv := xs.getD j default
    let cur := xs.getD (j + 1) default
    if vkCad3dRatEventCmp prv cur > 0 then
      vkCad3dInsertDownEv (vkCad3dSwapEv xs j (j + 1)) j
    else xs

def vkCad3dSortEventsAux (xs : List VkCad3dRatEventModel) :
    Nat → Nat → List VkCad3dRatEventModel
  | _, 0 => xs
  | i, rem + 1 => vkCad3dSortEventsAux (vkCad3dInsertDownEv xs i) (i + 1) rem

def vkCad3dSortEvents (xs : List VkCad3dRatEventModel) : List VkCad3dRatEventModel :=
  if xs.length ≤ 1 then xs else vkCad3dSortEventsAux xs 1 (xs.length - 1)

def vkCad3dDedupEventsAux (acc : List VkCad3dRatEventModel) :
    List VkCad3dRatEventModel → List VkCad3dRatEventModel
  | [] => acc
  | e :: rest =>
    match acc.getLast? with
    | none => vkCad3dDedupEventsAux [e] rest
    | some last =>
      if vkCad3dRatEventCmp last e = 0 then
        let merged := { last with srcMask := last.srcMask ||| e.srcMask }
        vkCad3dDedupEventsAux (acc.dropLast ++ [merged]) rest
      else
        vkCad3dDedupEventsAux (acc ++ [e]) rest

def vkCad3dSortDedupEvents (xs : List VkCad3dRatEventModel) : List VkCad3dRatEventModel :=
  vkCad3dDedupEventsAux [] (vkCad3dSortEvents xs)

def VkCad3dEventsStrictlySorted (xs : List VkCad3dRatEventModel) : Prop :=
  ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j →
    vkCad3dRatEventLt (xs[i]'hi) (xs[j]'hj)

structure VkCad3dFiber2DInModel where
  sxQ   : Int
  dimX  : Nat
  yVals : List Int
  deriving DecidableEq, Repr, Inhabited

structure VkCad3dBaseSample2DModel where
  sxQ      : Int
  syQ      : Int
  q        : Nat
  fiberIdx : Nat
  yPos     : Nat
  dim2     : Nat
  deriving DecidableEq, Repr, Inhabited

def VkCad3dFibersValid (fibers : List VkCad3dFiber2DInModel) : Prop :=
  1 ≤ fibers.length ∧ fibers.length ≤ vkCad3dMaxFibers ∧ fibers.length % 2 = 1 ∧
  (fibers.foldl (fun acc f => acc + (2 * f.yVals.length + 1)) 0 ≤ vkCad3dMaxBase) ∧
  ∀ (f : Nat) (hf : f < fibers.length),
    let fi := fibers[f]'hf
    (-32768 : Int) ≤ fi.sxQ ∧ fi.sxQ ≤ 32768 ∧
    fi.dimX = 1 - f % 2 ∧
    (∀ (hp : 0 < f),
      (fibers[f - 1]'(Nat.lt_trans (Nat.sub_lt hp Nat.zero_lt_one) hf)).sxQ < fi.sxQ) ∧
    fi.yVals.length ≤ vkCad3dMaxYPerFiber ∧
    ∀ (k : Nat) (hk : k < fi.yVals.length),
      vkCad3dInZRoot (fi.yVals[k]'hk) ∧
      ∀ (hkp : 0 < k),
        (fi.yVals[k - 1]'(Nat.lt_trans (Nat.sub_lt hkp Nat.zero_lt_one) hk)) < (fi.yVals[k]'hk)

def vkCad3dFiberSampleY (yVals : List Int) (j : Nat) : Int :=
  let ny := yVals.length
  let nPos := 2 * ny + 1
  if ny = 0 then 0
  else if j = 0 then 2 * yVals.getD 0 0 - 2
  else if j + 1 = nPos then 2 * yVals.getD (ny - 1) 0 + 2
  else if j % 2 = 1 then 2 * yVals.getD (j / 2) 0
  else yVals.getD (j / 2 - 1) 0 + yVals.getD (j / 2) 0

def vkCad3dBuildBase2DAux (fibers : List VkCad3dFiber2DInModel) (fIdx bStart : Nat) :
    List AtotalBaseCell2DModel × List VkCad3dBaseSample2DModel :=
  match fibers with
  | [] => ([], [])
  | fi :: rest =>
    let nPos := 2 * fi.yVals.length + 1
    let bs := (List.range nPos).map fun j =>
      let d2 := fi.dimX + (1 - j % 2)
      { baseId := bStart + j, dim2 := d2, stackFirst := 0, stackLen := 1
        cad2dCell := bStart + j, flags := atotalFlagActive, pad := 0 : AtotalBaseCell2DModel }
    let ss := (List.range nPos).map fun j =>
      let d2 := fi.dimX + (1 - j % 2)
      { sxQ := fi.sxQ, syQ := vkCad3dFiberSampleY fi.yVals j, q := 2
        fiberIdx := fIdx, yPos := j, dim2 := d2 : VkCad3dBaseSample2DModel }
    let (bsR, ssR) := vkCad3dBuildBase2DAux rest (fIdx + 1) (bStart + nPos)
    (bs ++ bsR, ss ++ ssR)

def vkCad3dBuildBase2D (fibers : List VkCad3dFiber2DInModel) :
    List AtotalBaseCell2DModel × List VkCad3dBaseSample2DModel :=
  vkCad3dBuildBase2DAux fibers 0 0

/-! ## 4. Group 3: Stage 3 (`2D→3D`) Stack Lifting, Adjacencies/Sheets, & Stage 4 Pipeline -/

structure VkCad3dZRootModel where
  zVal   : Int
  surfId : Nat
  deriving DecidableEq, Repr, Inhabited

structure VkCad3dZStackInModel where
  roots : List VkCad3dZRootModel
  deriving DecidableEq, Repr, Inhabited

def VkCad3dZStackValid (zs : VkCad3dZStackInModel) : Prop :=
  zs.roots.length ≤ vkCad3dMaxZRoots ∧
  ∀ (i : Nat) (hi : i < zs.roots.length),
    let r := zs.roots[i]'hi
    vkCad3dInZRoot r.zVal ∧ r.surfId < 2 ^ 32 ∧
    ∀ (hp : 0 < i),
      (zs.roots[i - 1]'(Nat.lt_trans (Nat.sub_lt hp Nat.zero_lt_one) hi)).zVal < r.zVal

def vkCad3dLiftOneCell (solA solB : VkabSolidDescModel) (sm : VkCad3dBaseSample2DModel)
    (roots : List VkCad3dZRootModel) (baseIdx stackFirst k : Nat) :
    Option AtotalCadCell3Model :=
  let nr := roots.length
  let sl := 2 * nr + 1
  let cid := stackFirst + k
  let isSec := k % 2
  if k = 0 then
    let zhi := if nr > 0 then (roots.getD 0 default).zVal else vkCad3dZInf
    some { cellId := cid, baseId := baseIdx, stackPos := k, isSection := isSec
           sigmaA := 1, sigmaB := 1, inA := 0, inB := 0, zLo := -vkCad3dZInf, zHi := zhi
           surfId := 0, keep3d := 0, inClosure := 0, flags := atotalFlagUnbounded }
  else if k + 1 = sl then
    let zlo := (roots.getD (nr - 1) default).zVal
    some { cellId := cid, baseId := baseIdx, stackPos := k, isSection := isSec
           sigmaA := 1, sigmaB := 1, inA := 0, inB := 0, zLo := zlo, zHi := vkCad3dZInf
           surfId := 0, keep3d := 0, inClosure := 0, flags := atotalFlagUnbounded }
  else if isSec = 1 then
    let r := roots.getD (k / 2) default
    let pt : VkCad3dRatPt3Model := { xQ := sm.sxQ, yQ := sm.syQ, zQ := 2 * r.zVal, q := 2 }
    let sa := vkCad3dClassifyCsgQ solA pt
    let sb := vkCad3dClassifyCsgQ solB pt
    let ina := if sa ≤ 0 then 1 else 0
    let inb := if sb ≤ 0 then 1 else 0
    some { cellId := cid, baseId := baseIdx, stackPos := k, isSection := 1
           sigmaA := sa, sigmaB := sb, inA := ina, inB := inb, zLo := r.zVal, zHi := r.zVal
           surfId := r.surfId, keep3d := 0, inClosure := 0, flags := atotalFlagActive }
  else
    let r0 := roots.getD (k / 2 - 1) default
    let r1 := roots.getD (k / 2) default
    let pt : VkCad3dRatPt3Model := { xQ := sm.sxQ, yQ := sm.syQ, zQ := r0.zVal + r1.zVal, q := 2 }
    let sa := vkCad3dClassifyCsgQ solA pt
    let sb := vkCad3dClassifyCsgQ solB pt
    if sa = 0 ∨ sb = 0 then none
    else
      let ina := if sa < 0 then 1 else 0
      let inb := if sb < 0 then 1 else 0
      some { cellId := cid, baseId := baseIdx, stackPos := k, isSection := 0
             sigmaA := sa, sigmaB := sb, inA := ina, inB := inb, zLo := r0.zVal, zHi := r1.zVal
             surfId := 0, keep3d := 0, inClosure := 0, flags := atotalFlagActive }

def vkCad3dLiftOneStackAux (solA solB : VkabSolidDescModel) (sm : VkCad3dBaseSample2DModel)
    (roots : List VkCad3dZRootModel) (baseIdx stackFirst : Nat) :
    Nat → Nat → Option (List AtotalCadCell3Model)
  | _, 0 => some []
  | k, rem + 1 =>
    match vkCad3dLiftOneCell solA solB sm roots baseIdx stackFirst k,
          vkCad3dLiftOneStackAux solA solB sm roots baseIdx stackFirst (k + 1) rem with
    | some c, some rest => some (c :: rest)
    | _, _ => none

def vkCad3dLiftOneStack (solA solB : VkabSolidDescModel) (sm : VkCad3dBaseSample2DModel)
    (zs : VkCad3dZStackInModel) (baseIdx stackFirst : Nat) :
    Option (List AtotalCadCell3Model) :=
  vkCad3dLiftOneStackAux solA solB sm zs.roots baseIdx stackFirst 0 (2 * zs.roots.length + 1)

def vkCad3dLiftAllStacksAux (solA solB : VkabSolidDescModel)
    (base : List AtotalBaseCell2DModel) (samps : List VkCad3dBaseSample2DModel)
    (zStacks : List VkCad3dZStackInModel) :
    Nat → Nat → Nat → Option (List AtotalBaseCell2DModel × List AtotalCadCell3Model)
  | _, _, 0 => some ([], [])
  | b, cur, rem + 1 =>
    let bc := base.getD b default
    let sm := samps.getD b default
    let zs := zStacks.getD b default
    match vkCad3dLiftOneStack solA solB sm zs b cur with
    | none => none
    | some cs =>
      let bc' := { bc with stackFirst := cur, stackLen := cs.length }
      match vkCad3dLiftAllStacksAux solA solB base samps zStacks (b + 1) (cur + cs.length) rem with
      | none => none
      | some (bsR, csR) => some (bc' :: bsR, cs ++ csR)

def vkCad3dLiftAllStacks (solA solB : VkabSolidDescModel)
    (base : List AtotalBaseCell2DModel) (samps : List VkCad3dBaseSample2DModel)
    (zStacks : List VkCad3dZStackInModel) :
    Option (List AtotalBaseCell2DModel × List AtotalCadCell3Model) :=
  vkCad3dLiftAllStacksAux solA solB base samps zStacks 0 0 base.length

def vkCad3dSecAdjsForBase (bc : AtotalBaseCell2DModel) : List AtotalCadAdjModel :=
  if bc.dim2 = 2 then
    (List.range (bc.stackLen / 2)).flatMap fun i =>
      let cid := bc.stackFirst + 2 * i + 1
      [ { lowCell := cid, openCell := cid - 1, adjKind := 0, flags := atotalFlagActive
          pad0 := 0, pad1 := 0 }
      , { lowCell := cid, openCell := cid + 1, adjKind := 1, flags := atotalFlagActive
          pad0 := 0, pad1 := 0 } ]
  else []

def vkCad3dSecSheetsForBase (cells : List AtotalCadCell3Model)
    (bc : AtotalBaseCell2DModel) (shStart : Nat) : List AtotalSheetModel :=
  if bc.dim2 = 2 then
    (List.range (bc.stackLen / 2)).map fun i =>
      let cid := bc.stackFirst + 2 * i + 1
      let ns := shStart + i
      { sheetId := ns, cellId := cid, surfId := (cells.getD cid default).surfId
        cellBelow := cid - 1, cellAbove := cid + 1, uvLoopId := ns + 1
        flags := atotalFlagActive, pad := 0 }
  else []

def vkCad3dBuildSecSheetsAux (cells : List AtotalCadCell3Model) :
    List AtotalBaseCell2DModel → Nat → List AtotalSheetModel
  | [], _ => []
  | bc :: rest, shStart =>
    let shs := vkCad3dSecSheetsForBase cells bc shStart
    shs ++ vkCad3dBuildSecSheetsAux cells rest (shStart + shs.length)

def vkCad3dBuildAdjsAndSheets (base : List AtotalBaseCell2DModel)
    (cells : List AtotalCadCell3Model) (extraAdjs : List AtotalCadAdjModel)
    (extraSheets : List AtotalSheetModel) :
    List AtotalCadAdjModel × List AtotalSheetModel :=
  let autoAdjs := base.flatMap vkCad3dSecAdjsForBase
  let autoSheets := vkCad3dBuildSecSheetsAux cells base 0
  let renumExtra := (List.range extraSheets.length).map fun i =>
    let s := extraSheets.getD i default
    { s with sheetId := autoSheets.length + i, pad := 0 }
  (autoAdjs ++ extraAdjs.map (fun a => { a with flags := atotalFlagActive, pad0 := 0, pad1 := 0 }),
   autoSheets ++ renumExtra)

def VkCad3dExtraAdjsValid (base : List AtotalBaseCell2DModel)
    (cells : List AtotalCadCell3Model) (extraAdjs : List AtotalCadAdjModel) : Prop :=
  extraAdjs.length ≤ vkCad3dMaxAdjs ∧
  ∀ (a : Nat) (ha : a < extraAdjs.length),
    let ad := extraAdjs[a]'ha
    ad.lowCell < cells.length ∧ ad.openCell < cells.length ∧
    ad.adjKind ≤ 5 ∧ ad.flags = atotalFlagActive ∧
    atotalIsOpen3DCell base cells ad.openCell ∧
    ¬ atotalIsOpen3DCell base cells ad.lowCell

def VkCad3dExtraSheetsValid (nCells : Nat) (extraSheets : List AtotalSheetModel) : Prop :=
  extraSheets.length ≤ vkCad3dMaxSheets ∧
  ∀ (s : Nat) (hs : s < extraSheets.length),
    let sh := extraSheets[s]'hs
    sh.cellId < nCells ∧ sh.cellBelow < nCells ∧ sh.cellAbove < nCells ∧
    sh.cellBelow ≠ sh.cellAbove ∧ sh.uvLoopId ≠ 0 ∧
    (sh.flags &&& 1#32) = 1#32 ∧ sh.flags.toNat ≤ 7

def vkCad3dCountKilledLow (base : List AtotalBaseCell2DModel)
    (cells : List AtotalCadCell3Model) : Nat :=
  (cells.filter fun cl =>
    decide (((base.getD cl.baseId default).dim2 < 2 ∨ cl.isSection ≠ 0) ∧ cl.inClosure = 0)).length

/-- Composite branch ring-partition validity matching `AtotalAllBranchRingsWf`. -/
def VkCad3dAllBranchRingsWf (cells : List AtotalCadCell3Model)
    (branches : List AtotalBranchModel) (sectors : List AtotalJetSectorModel) : Prop :=
  1 ≤ cells.length ∧ cells.length ≤ atotalMaxCells ∧
  branches.length ≤ atotalMaxBranches ∧ sectors.length ≤ atotalMaxSectors ∧
  (∀ (b : Nat) (hb : b < branches.length),
    let br := branches[b]'hb
    br.sectorFirst = atotalBranchSecPrefix branches b ∧
    2 ≤ br.sectorDeg ∧ br.sectorFirst + br.sectorDeg ≤ sectors.length ∧
    AtotalBranchRingWf cells sectors br.sectorFirst br.sectorDeg) ∧
  atotalBranchSecPrefix branches branches.length = sectors.length

/-- Complete constructive 3D Collins CAD complex produced from `(A, B, fibers, zStacks)`. -/
structure VkCad3dComplexModel where
  base     : List AtotalBaseCell2DModel
  samples  : List VkCad3dBaseSample2DModel
  cells3   : List AtotalCadCell3Model
  adjs     : List AtotalCadAdjModel
  sheets   : List AtotalSheetModel
  deriving DecidableEq, Repr

def vkCad3dBuildComplex (solA solB : VkabSolidDescModel)
    (fibers : List VkCad3dFiber2DInModel) (zStacks : List VkCad3dZStackInModel)
    (extraAdjs : List AtotalCadAdjModel) (extraSheets : List AtotalSheetModel) :
    Option VkCad3dComplexModel :=
  let (base0, samps) := vkCad3dBuildBase2D fibers
  match vkCad3dLiftAllStacks solA solB base0 samps zStacks with
  | none => none
  | some (base1, cells) =>
    let (adjs, sheets) := vkCad3dBuildAdjsAndSheets base1 cells extraAdjs extraSheets
    some { base := base1, samples := samps, cells3 := cells, adjs := adjs, sheets := sheets }

def vkCad3dRunBoolean (solA solB : VkabSolidDescModel)
    (fibers : List VkCad3dFiber2DInModel) (zStacks : List VkCad3dZStackInModel)
    (extraAdjs : List AtotalCadAdjModel) (extraSheets : List AtotalSheetModel)
    (branches : List AtotalBranchModel) (sectors : List AtotalJetSectorModel)
    (op : Nat) : Option AtotalPipelineResult :=
  match vkCad3dBuildComplex solA solB fibers zStacks extraAdjs extraSheets with
  | none => none
  | some cx =>
    atotalRunPipeline cx.base cx.cells3 cx.adjs cx.sheets branches sectors op

/-! ## 5. Constructive 3D Collins CAD Continuous Fiber Geometry (`CReal³`) -/

/-- Open 1D x-interval for even fiber `f = 2 * i`. -/
noncomputable def vkCad3dOpenXInterval (xEv : List CReal) (f : Nat) (x : CReal) : Prop :=
  let i := f / 2
  (∀ (_ : 0 < i) (hlt : i - 1 < xEv.length), xEv[i - 1]'hlt < x) ∧
  (∀ (hhi : i < xEv.length), x < xEv[i]'hhi)

/-- Open 2D cylindrical sector over `(f, j)` with `f, j` even. -/
noncomputable def vkCad3dOpenBaseRegion (xEv : List CReal) (ySec : Nat → List (CReal → CReal))
    (f j : Nat) (x y : CReal) : Prop :=
  f % 2 = 0 ∧ j % 2 = 0 ∧ vkCad3dOpenXInterval xEv f x ∧
  let ys := ySec f
  let r := j / 2
  (∀ (_ : 0 < r) (hlt : r - 1 < ys.length), (ys[r - 1]'hlt) x < y) ∧
  (∀ (hhi : r < ys.length), y < (ys[r]'hhi) x)

/-- Local open-region 3D Collins CAD fiber-delineability witness over `(A, B)`:
* `xEv : List CReal` — strictly increasing 1D x-projection events (`2*m + 1` fibers),
* `ySec f : List (CReal → CReal)` — continuous, strictly ordered 2D y-sections on the open 1D
  x-interval `vkCad3dOpenXInterval xEv f` (for even `f`),
* `zSec b : List (CReal × CReal → CReal)` — continuous, strictly ordered 3D z-sections on the
  open 2D base cell `vkCad3dOpenBaseRegion xEv ySec sm.fiberIdx sm.yPos` (for `dim2 = 2` base
  cells `b` where `sm = (vkCad3dBuildBase2D fibers).2.getD b default`).
Continuity and strict ordering are required ONLY on the open regions (never at silhouette
boundaries or critical fibers), avoiding global-domain vacuity on curved surfaces. -/
structure VkCad3dFiberGeomWitness (solA solB : VkabSolidDescModel)
    (fibers : List VkCad3dFiber2DInModel) (zStacks : List VkCad3dZStackInModel) where
  xEv     : List CReal
  ySec    : Nat → List (CReal → CReal)
  zSec    : Nat → List (CReal × CReal → CReal)
  hxLen   : fibers.length = 2 * xEv.length + 1
  hxInc   : ∀ (i j : Nat) (hi : i < xEv.length) (hj : j < xEv.length), i < j →
              xEv[i]'hi < xEv[j]'hj
  hyLen   : ∀ (f : Nat) (hf : f < fibers.length), (ySec f).length = (fibers[f]'hf).yVals.length
  hyCont  : ∀ (f j : Nat) (_ : f < fibers.length) (_ : f % 2 = 0)
              (hj : j < (ySec f).length) (x : CReal),
              vkCad3dOpenXInterval xEv f x →
              ∀ ε : CReal, (0 : CReal) < ε → ∃ δ : CReal, (0 : CReal) < δ ∧
                ∀ x' : CReal, vkCad3dOpenXInterval xEv f x' →
                  (x' - x) * (x' - x) < δ * δ →
                  (((ySec f)[j]'hj) x' - ((ySec f)[j]'hj) x) *
                  (((ySec f)[j]'hj) x' - ((ySec f)[j]'hj) x) < ε * ε
  hyInc   : ∀ (f i j : Nat) (_ : f < fibers.length) (_ : f % 2 = 0)
              (hi : i < (ySec f).length) (hj : j < (ySec f).length) (x : CReal),
              vkCad3dOpenXInterval xEv f x →
              i < j → ((ySec f)[i]'hi) x < ((ySec f)[j]'hj) x
  hzLen   : ∀ (b : Nat) (hb : b < zStacks.length), (zSec b).length = (zStacks[b]'hb).roots.length
  hzCont  : ∀ (b k : Nat) (_ : b < zStacks.length) (hk : k < (zSec b).length) (x y : CReal),
              let sm := (vkCad3dBuildBase2D fibers).2.getD b default
              sm.dim2 = 2 → vkCad3dOpenBaseRegion xEv ySec sm.fiberIdx sm.yPos x y →
              ∀ ε : CReal, (0 : CReal) < ε → ∃ δ : CReal, (0 : CReal) < δ ∧
                ∀ x' y' : CReal, vkCad3dOpenBaseRegion xEv ySec sm.fiberIdx sm.yPos x' y' →
                  (x' - x) * (x' - x) + (y' - y) * (y' - y) < δ * δ →
                  (((zSec b)[k]'hk) (x', y') - ((zSec b)[k]'hk) (x, y)) *
                  (((zSec b)[k]'hk) (x', y') - ((zSec b)[k]'hk) (x, y)) < ε * ε
  hzInc   : ∀ (b i j : Nat) (_ : b < zStacks.length)
              (hi : i < (zSec b).length) (hj : j < (zSec b).length) (x y : CReal),
              let sm := (vkCad3dBuildBase2D fibers).2.getD b default
              sm.dim2 = 2 → vkCad3dOpenBaseRegion xEv ySec sm.fiberIdx sm.yPos x y →
              i < j → ((zSec b)[i]'hi) (x, y) < ((zSec b)[j]'hj) (x, y)

/-- Constructive open 3D cylindrical cell region for cell `c` in `cx`. -/
noncomputable def vkCad3dCellRegion (xEv : List CReal) (ySec : Nat → List (CReal → CReal))
    (zSec : Nat → List (CReal × CReal → CReal)) (cx : VkCad3dComplexModel) (c : Nat) : Set3 :=
  fun p =>
    ∃ (hc : c < cx.cells3.length),
      let cl := cx.cells3[c]'hc
      ∃ (hb : cl.baseId < cx.samples.length),
        let sm := cx.samples[cl.baseId]'hb
        cl.isSection = 0 ∧ sm.dim2 = 2 ∧
        vkCad3dOpenBaseRegion xEv ySec sm.fiberIdx sm.yPos p.1 p.2.1 ∧
        let zs := zSec cl.baseId
        let m := cl.stackPos / 2
        (∀ (_ : 0 < m) (hlt : m - 1 < zs.length), (zs[m - 1]'hlt) (p.1, p.2.1) < p.2.2) ∧
        (∀ (hhi : m < zs.length), p.2.2 < (zs[m]'hhi) (p.1, p.2.1))

/-- Lower-dimensional CAD skeleton `K`: exact complement of the union of all open 3D cells. -/
noncomputable def vkCad3dSkeletonK (xEv : List CReal) (ySec : Nat → List (CReal → CReal))
    (zSec : Nat → List (CReal × CReal → CReal)) (cx : VkCad3dComplexModel) : Set3 :=
  fun p => ¬ ∃ c : Nat, atotalIsOpen3DCell cx.base cx.cells3 c ∧
    vkCad3dCellRegion xEv ySec zSec cx c p

/-- Exact sign-invariance / delineability condition on every open 3D cylindrical cell `c`:
* unbounded z-sectors (`stackPos = 0` or `stackPos + 1 = stackLen`) lie outside both `A` and `B`,
* every interior open 3D cell `c` contains its constructive sample point `sampPt(c)` and every
  leaf surface of `A` and `B` is sign-constant (never flips sign) on `vkCad3dCellRegion ... c`! -/
def VkCad3dDelineable (solA solB : VkabSolidDescModel) (cx : VkCad3dComplexModel)
    (cellRegion : Nat → Set3) : Prop :=
  ∀ (c : Nat) (hc : c < cx.cells3.length), atotalIsOpen3DCell cx.base cx.cells3 c →
    let cl := cx.cells3[c]'hc
    let sm := cx.samples.getD cl.baseId default
    let bc := cx.base.getD cl.baseId default
    ((cl.stackPos = 0 ∨ cl.stackPos + 1 = bc.stackLen) →
      ∀ p : Pt3, cellRegion c p → ¬ vkabSolidSet3 solA p ∧ ¬ vkabSolidSet3 solB p) ∧
    ((0 < cl.stackPos ∧ cl.stackPos + 1 < bc.stackLen) →
      let sampPt : VkCad3dRatPt3Model :=
        { xQ := sm.sxQ, yQ := sm.syQ, zQ := cl.zLo + cl.zHi, q := 2 }
      let p0 := vkCad3dRatPt3ToPt3 sampPt
      cellRegion c p0 ∧
      (∀ p : Pt3, cellRegion c p →
        (vkabSolidSet3 solA p ↔ vkabSolidSet3 solA p0) ∧
        (vkabSolidSet3 solB p ↔ vkabSolidSet3 solB p0)) ∧
      (∀ s ∈ solA.surfs, ∀ p : Pt3, cellRegion c p →
        vkabSurfEvalReal s p ≠ (0 : CReal)) ∧
      (∀ s ∈ solB.surfs, ∀ p : Pt3, cellRegion c p →
        vkabSurfEvalReal s p ≠ (0 : CReal)))

/-! ## 6. Group 4: Gap-4a Verified Host-Glue Replacement Models -/

/-! ### 6a. Exact Closed-Form Convex Containment (`brep_vkcad3d_check_convex_containment`) -/

structure VkCad3dPrimDescModel where
  kind       : Nat
  frameScale : Nat
  cx         : Int
  cy         : Int
  cz         : Int
  ux         : Int
  uy         : Int
  uz         : Int
  vx         : Int
  vy         : Int
  vz         : Int
  wx         : Int
  wy         : Int
  wz         : Int
  r1         : Int
  r2         : Int
  z0         : Int
  z1         : Int
  bminX      : Int
  bminY      : Int
  bminZ      : Int
  bmaxX      : Int
  bmaxY      : Int
  bmaxZ      : Int
  deriving DecidableEq, Repr, Inhabited

def vkCad3dPrimCoordsBounded (p : VkCad3dPrimDescModel) : Prop :=
  1 ≤ p.frameScale ∧ p.frameScale ≤ vkabFrameScaleMax ∧
  vkCad3dInCoord p.cx ∧ vkCad3dInCoord p.cy ∧ vkCad3dInCoord p.cz ∧
  vkCad3dInCoord p.r1 ∧ vkCad3dInCoord p.r2 ∧
  vkCad3dInCoord p.z0 ∧ vkCad3dInCoord p.z1 ∧
  vkCad3dInCoord p.bminX ∧ vkCad3dInCoord p.bmaxX ∧
  vkCad3dInCoord p.bminY ∧ vkCad3dInCoord p.bmaxY ∧
  vkCad3dInCoord p.bminZ ∧ vkCad3dInCoord p.bmaxZ

def vkCad3dPrimFrameOrtho (p : VkCad3dPrimDescModel) : Prop :=
  vkabInFrame p.ux ∧ vkabInFrame p.uy ∧ vkabInFrame p.uz ∧
  vkabInFrame p.vx ∧ vkabInFrame p.vy ∧ vkabInFrame p.vz ∧
  vkabInFrame p.wx ∧ vkabInFrame p.wy ∧ vkabInFrame p.wz ∧
  let s : Int := (p.frameScale : Int)
  let s2 := s * s
  p.ux * p.ux + p.uy * p.uy + p.uz * p.uz = s2 ∧
  p.vx * p.vx + p.vy * p.vy + p.vz * p.vz = s2 ∧
  p.wx * p.wx + p.wy * p.wy + p.wz * p.wz = s2 ∧
  p.ux * p.vx + p.uy * p.vy + p.uz * p.vz = 0 ∧
  p.vx * p.wx + p.vy * p.wy + p.vz * p.wz = 0 ∧
  p.wx * p.ux + p.wy * p.uy + p.wz * p.uz = 0

def vkCad3dPtInConvexPrimBool (a : VkCad3dPrimDescModel)
    (px py pz margin : Int) (scPt : Nat) : Bool :=
  if scPt == 0 || scPt > vkabFrameScaleMax || margin < 0 || margin > vkCad3dCoordBound then
    false
  else
    let sp : Int := (scPt : Int)
    if a.kind == vkCad3dPrimBox then
      decide (sp * (a.bminX + margin) < px ∧ px < sp * (a.bmaxX - margin) ∧
              sp * (a.bminY + margin) < py ∧ py < sp * (a.bmaxY - margin) ∧
              sp * (a.bminZ + margin) < pz ∧ pz < sp * (a.bmaxZ - margin))
    else if a.kind == vkCad3dPrimSphere then
      let dx := px - sp * a.cx; let dy := py - sp * a.cy; let dz := pz - sp * a.cz
      let lim := sp * (a.r1 - margin)
      decide (margin < a.r1 ∧ dx * dx + dy * dy + dz * dz < lim * lim)
    else if a.kind == vkCad3dPrimCylinder then
      let dx := px - sp * a.cx; let dy := py - sp * a.cy; let dz := pz - sp * a.cz
      let spsa := sp * (a.frameScale : Int)
      let lx := dx * a.ux + dy * a.uy + dz * a.uz
      let ly := dx * a.vx + dy * a.vy + dz * a.vz
      let lz := dx * a.wx + dy * a.wy + dz * a.wz
      let lim := spsa * (a.r1 - margin)
      decide (margin < a.r1 ∧ spsa * (a.z0 + margin) < lz ∧ lz < spsa * (a.z1 - margin) ∧
              lx * lx + ly * ly < lim * lim)
    else false

def vkCad3dPrimValidA (a : VkCad3dPrimDescModel) : Prop :=
  vkCad3dPrimCoordsBounded a ∧
  ((a.kind = vkCad3dPrimBox ∧ a.bminX < a.bmaxX ∧ a.bminY < a.bmaxY ∧ a.bminZ < a.bmaxZ) ∨
   (a.kind = vkCad3dPrimSphere ∧ 0 < a.r1) ∨
   (a.kind = vkCad3dPrimCylinder ∧ 0 < a.r1 ∧ a.z0 < a.z1 ∧ vkCad3dPrimFrameOrtho a))

def vkCad3dPrimBBoxEncloses (b : VkCad3dPrimDescModel) : Prop :=
  if b.kind = vkCad3dPrimTorus then
    let rad := b.r1 + b.r2
    b.bminX ≤ b.cx - rad ∧ b.cx + rad ≤ b.bmaxX ∧
    b.bminY ≤ b.cy - rad ∧ b.cy + rad ≤ b.bmaxY ∧
    b.bminZ ≤ b.cz - rad ∧ b.cz + rad ≤ b.bmaxZ
  else if b.kind = vkCad3dPrimCylinder ∨ b.kind = vkCad3dPrimCone then
    let sb : Int := (b.frameScale : Int)
    let rNum := if b.kind = vkCad3dPrimCone then b.r1 * max (Int.natAbs b.z0) (Int.natAbs b.z1)
                else b.r1
    let rDen := if b.kind = vkCad3dPrimCone then b.r2 else 1
    let lxmin := min (b.z0 * b.wx) (b.z1 * b.wx); let lxmax := max (b.z0 * b.wx) (b.z1 * b.wx)
    let lymin := min (b.z0 * b.wy) (b.z1 * b.wy); let lymax := max (b.z0 * b.wy) (b.z1 * b.wy)
    let lzmin := min (b.z0 * b.wz) (b.z1 * b.wz); let lzmax := max (b.z0 * b.wz) (b.z1 * b.wz)
    sb * rDen * (b.bminX - b.cx) ≤ rDen * lxmin - sb * rNum ∧
    rDen * lxmax + sb * rNum ≤ sb * rDen * (b.bmaxX - b.cx) ∧
    sb * rDen * (b.bminY - b.cy) ≤ rDen * lymin - sb * rNum ∧
    rDen * lymax + sb * rNum ≤ sb * rDen * (b.bmaxY - b.cy) ∧
    sb * rDen * (b.bminZ - b.cz) ≤ rDen * lzmin - sb * rNum ∧
    rDen * lzmax + sb * rNum ≤ sb * rDen * (b.bmaxZ - b.cz)
  else True

def vkCad3dAll8CornersIn (a b : VkCad3dPrimDescModel) (eps : Int) : Prop :=
  ∀ ix iy iz : Bool,
    let px := if ix then b.bmaxX else b.bminX
    let py := if iy then b.bmaxY else b.bminY
    let pz := if iz then b.bmaxZ else b.bminZ
    vkCad3dPtInConvexPrimBool a px py pz eps 1 = true

def VkCad3dConvexContained (a b : VkCad3dPrimDescModel) (eps : Int) : Prop :=
  0 ≤ eps ∧ eps ≤ vkCad3dCoordBound ∧
  vkCad3dPrimValidA a ∧ vkCad3dPrimCoordsBounded b ∧ b.kind ≤ vkCad3dPrimTorus ∧
  if b.kind = vkCad3dPrimBox then
    b.bminX < b.bmaxX ∧ b.bminY < b.bmaxY ∧ b.bminZ < b.bmaxZ ∧
    vkCad3dAll8CornersIn a b eps
  else if b.kind = vkCad3dPrimSphere then
    0 < b.r1 ∧ vkCad3dPtInConvexPrimBool a b.cx b.cy b.cz (b.r1 + eps) 1 = true
  else if b.kind = vkCad3dPrimTorus then
    0 < b.r2 ∧ b.r2 < b.r1 ∧
    if a.kind = vkCad3dPrimSphere then
      b.r1 + b.r2 + eps ≤ vkCad3dCoordBound ∧
      vkCad3dPtInConvexPrimBool a b.cx b.cy b.cz (b.r1 + b.r2 + eps) 1 = true
    else
      vkCad3dPrimBBoxEncloses b ∧ vkCad3dAll8CornersIn a b eps
  else
    let sb : Int := (b.frameScale : Int)
    0 < b.r1 ∧ b.z0 < b.z1 ∧
    (b.kind = vkCad3dPrimCone → 0 < b.r2) ∧
    vkabInFrame b.wx ∧ vkabInFrame b.wy ∧ vkabInFrame b.wz ∧
    b.wx * b.wx + b.wy * b.wy + b.wz * b.wz = sb * sb ∧
    if b.kind = vkCad3dPrimCylinder ∧ a.kind ≠ vkCad3dPrimBox then
      b.r1 + eps ≤ vkCad3dCoordBound ∧
      vkCad3dPtInConvexPrimBool a (sb * b.cx + b.z0 * b.wx) (sb * b.cy + b.z0 * b.wy)
        (sb * b.cz + b.z0 * b.wz) (b.r1 + eps) b.frameScale = true ∧
      vkCad3dPtInConvexPrimBool a (sb * b.cx + b.z1 * b.wx) (sb * b.cy + b.z1 * b.wy)
        (sb * b.cz + b.z1 * b.wz) (b.r1 + eps) b.frameScale = true
    else
      vkCad3dPrimBBoxEncloses b ∧ vkCad3dAll8CornersIn a b eps

/-- Canonical `VkabSolidDescModel` represented by a primitive `p : VkCad3dPrimDescModel`
(mapping `BOX` → 6-plane CSG intersection and `CYL/CONE/SPHERE/TORUS` → 1-leaf CSG solid). -/
def vkCad3dPrimToSolidDesc (p : VkCad3dPrimDescModel) : VkabSolidDescModel :=
  if p.kind = vkCad3dPrimBox then
    let mkPl (id : Nat) (cx cy cz ux uy uz vx vy vz wx wy wz : Int) : VkabSurfModel :=
      { surfId := id, kind := vkabSurfPlane, frameScale := 1
        cx := cx, cy := cy, cz := cz, ux := ux, uy := uy, uz := uz
        vx := vx, vy := vy, vz := vz, wx := wx, wy := wy, wz := wz, r1 := 0, r2 := 0 }
    let s0 := mkPl 0 p.bminX 0 0 0 1 0 0 0 1 (-1) 0 0
    let s1 := mkPl 1 p.bmaxX 0 0 0 0 1 0 1 0 1 0 0
    let s2 := mkPl 2 0 p.bminY 0 0 0 1 1 0 0 0 (-1) 0
    let s3 := mkPl 3 0 p.bmaxY 0 1 0 0 0 0 1 0 1 0
    let s4 := mkPl 4 0 0 p.bminZ 1 0 0 0 (-1) 0 0 0 (-1)
    let s5 := mkPl 5 0 0 p.bmaxZ 1 0 0 0 1 0 0 0 1
    let leaf (i : Nat) : VkabCsgNodeModel :=
      { op := vkabCsgLeaf, leftIdx := i, rightIdx := 0, hasSlab := 0, zLo := 0, zHi := 0 }
    let inter (l r : Nat) : VkabCsgNodeModel :=
      { op := vkabCsgInter, leftIdx := l, rightIdx := r, hasSlab := 0, zLo := 0, zHi := 0 }
    { surfs := [s0, s1, s2, s3, s4, s5]
      nodes := [leaf 0, leaf 1, inter 0 1, leaf 2, inter 2 3, leaf 3, inter 4 5,
                leaf 4, inter 6 7, leaf 5, inter 8 9] }
  else
    let sKind :=
      if p.kind = vkCad3dPrimCylinder then vkabSurfCylinder
      else if p.kind = vkCad3dPrimCone then vkabSurfCone
      else if p.kind = vkCad3dPrimSphere then vkabSurfSphere
      else vkabSurfTorus
    let sf : VkabSurfModel :=
      { surfId := 0, kind := sKind, frameScale := p.frameScale
        cx := p.cx, cy := p.cy, cz := p.cz
        ux := p.ux, uy := p.uy, uz := p.uz
        vx := p.vx, vy := p.vy, vz := p.vz
        wx := p.wx, wy := p.wy, wz := p.wz, r1 := p.r1, r2 := p.r2 }
    let hasSl := if p.kind = vkCad3dPrimCylinder ∨ p.kind = vkCad3dPrimCone then 1 else 0
    let sc : Int := (p.frameScale : Int)
    { surfs := [sf]
      nodes := [{ op := vkabCsgLeaf, leftIdx := 0, rightIdx := 0, hasSlab := hasSl
                  zLo := sc * p.z0, zHi := sc * p.z1 }] }

/-! ### 6b. Exact `VkPolyShell` + `Bsp3D` → `BrepPbtArena` Promoter Models -/

structure VkCad3dPolyVertModel where
  x : Int
  y : Int
  z : Int
  w : Int
  deriving DecidableEq, Repr, Inhabited

structure VkCad3dPolySurfModel where
  kind   : Nat
  p0     : Int
  p1     : Int
  p2     : Int
  p3     : Int
  orient : Int
  tag0   : Nat
  tag1   : Nat
  deriving DecidableEq, Repr, Inhabited

structure VkCad3dPolyFaceModel where
  surfId    : Nat
  firstLoop : Nat
  nLoops    : Nat
  topoTag   : Nat
  deriving DecidableEq, Repr, Inhabited

structure VkCad3dPolyLoopModel where
  faceId  : Nat
  firstHe : Nat
  nHes    : Nat
  isHole  : Nat
  deriving DecidableEq, Repr, Inhabited

structure VkCad3dPolyHeModel where
  v0     : Nat
  v1     : Nat
  twin   : Nat
  next   : Nat
  prev   : Nat
  loopId : Nat
  deriving DecidableEq, Repr, Inhabited

structure VkCad3dPolyHdrModel where
  nVerts   : Nat
  nSurfs   : Nat
  nFaces   : Nat
  nLoops   : Nat
  nHes     : Nat
  scaleDen : Int
  nShells  : Nat
  flags    : Nat
  deriving DecidableEq, Repr, Inhabited

structure VkCad3dBspNodeModel where
  a        : Int
  b        : Int
  c        : Int
  d        : Int
  isLeaf   : Nat
  solid    : Nat
  childNeg : Nat
  childPos : Nat
  deriving DecidableEq, Repr, Inhabited

structure VkCad3dPbtNumModel where
  off : Nat
  len : Nat
  neg : Nat
  pad : Nat
  deriving DecidableEq, Repr, Inhabited

structure VkCad3dPbtHomPtModel where
  x : VkCad3dPbtNumModel
  y : VkCad3dPbtNumModel
  z : VkCad3dPbtNumModel
  w : VkCad3dPbtNumModel
  deriving DecidableEq, Repr, Inhabited

structure VkCad3dPbtPlaneModel where
  a : VkCad3dPbtNumModel
  b : VkCad3dPbtNumModel
  c : VkCad3dPbtNumModel
  d : VkCad3dPbtNumModel
  deriving DecidableEq, Repr, Inhabited

structure VkCad3dPbtBspNodeModel where
  isLeaf   : Nat
  solid    : Nat
  planeId  : Nat
  childNeg : Nat
  childPos : Nat
  deriving DecidableEq, Repr, Inhabited

structure VkCad3dPbtPolyModel where
  planeId  : Nat
  vStart   : Nat
  vCount   : Nat
  srcSolid : Nat
  faceId   : Nat
  flipped  : Nat
  deriving DecidableEq, Repr, Inhabited

def vkCad3dPbtLimbsOfI64 (v : Int) : List Nat × Nat :=
  if v = 0 then ([], 0)
  else
    let neg := if v < 0 then 1 else 0
    let mag := Int.natAbs v
    let lo := mag % (2 ^ 32)
    let hi := mag / (2 ^ 32)
    if hi = 0 then ([lo], neg) else ([lo, hi], neg)

def vkCad3dPbtPushI64 (limbs : List Nat) (v : Int) : List Nat × VkCad3dPbtNumModel :=
  let (ls, neg) := vkCad3dPbtLimbsOfI64 v
  (limbs ++ ls, { off := limbs.length, len := ls.length, neg := neg, pad := 0 })

def vkCad3dPbtEvalNum (limbs : List Nat) (n : VkCad3dPbtNumModel) : Int :=
  let mag :=
    if n.len = 0 then 0
    else if n.len = 1 then limbs.getD n.off 0
    else limbs.getD n.off 0 + (2 ^ 32) * limbs.getD (n.off + 1) 0
  if n.neg = 1 then -(mag : Int) else (mag : Int)

structure VkCad3dPromoteRes where
  limbs    : List Nat
  verts    : List VkCad3dPbtHomPtModel
  planes   : List VkCad3dPbtPlaneModel
  pbtNodes : List VkCad3dPbtBspNodeModel
  pbtPolys : List VkCad3dPbtPolyModel
  deriving DecidableEq, Repr

def vkCad3dPromoteNodesAux (limbs : List Nat) (planes : List VkCad3dPbtPlaneModel) :
    List VkCad3dBspNodeModel →
    Option (List Nat × List VkCad3dPbtPlaneModel × List VkCad3dPbtBspNodeModel)
  | [] => some (limbs, planes, [])
  | nd :: rest =>
    if nd.isLeaf = 1 then
      if nd.solid ≤ 1 then
        match vkCad3dPromoteNodesAux limbs planes rest with
        | none => none
        | some (l', p', ns') =>
          some (l', p', { isLeaf := 1, solid := nd.solid, planeId := 0,
                          childNeg := 0, childPos := 0 } :: ns')
      else none
    else if nd.isLeaf = 0 then
      let pid := planes.length
      let (l1, na) := vkCad3dPbtPushI64 limbs nd.a
      let (l2, nb) := vkCad3dPbtPushI64 l1 nd.b
      let (l3, nc) := vkCad3dPbtPushI64 l2 nd.c
      let (l4, ndd) := vkCad3dPbtPushI64 l3 nd.d
      let pl : VkCad3dPbtPlaneModel := { a := na, b := nb, c := nc, d := ndd }
      match vkCad3dPromoteNodesAux l4 (planes ++ [pl]) rest with
      | none => none
      | some (l', p', ns') =>
        some (l', p', { isLeaf := 0, solid := 0, planeId := pid,
                        childNeg := nd.childNeg, childPos := nd.childPos } :: ns')
    else none

def vkCad3dFindPlaneInBsp (bspNodes : List VkCad3dBspNodeModel)
    (pbtNodes : List VkCad3dPbtBspNodeModel) (pa pb pc pd : Int) : Nat → Option Nat
  | 0 => none
  | n + 1 =>
    let j := bspNodes.length - (n + 1)
    let bn := bspNodes.getD j default
    if bn.isLeaf = 0 ∧ bn.a = pa ∧ bn.b = pb ∧ bn.c = pc ∧ bn.d = pd then
      some (pbtNodes.getD j default).planeId
    else vkCad3dFindPlaneInBsp bspNodes pbtNodes pa pb pc pd n

def vkCad3dPromoteLoopVerts (verts : List VkCad3dPolyVertModel) (hes : List VkCad3dPolyHeModel)
    (limbs : List Nat) (pVerts : List VkCad3dPbtHomPtModel) (cur : Nat) :
    Nat → Option (List Nat × List VkCad3dPbtHomPtModel)
  | 0 => some (limbs, pVerts)
  | k + 1 =>
    if cur < hes.length then
      let he := hes.getD cur default
      if he.v0 < verts.length then
        let v := verts.getD he.v0 default
        let (l1, nx) := vkCad3dPbtPushI64 limbs v.x
        let (l2, ny) := vkCad3dPbtPushI64 l1 v.y
        let (l3, nz) := vkCad3dPbtPushI64 l2 v.z
        let (l4, nw) := vkCad3dPbtPushI64 l3 v.w
        vkCad3dPromoteLoopVerts verts hes l4 (pVerts ++ [{ x := nx, y := ny, z := nz, w := nw }])
          he.next k
      else none
    else none

def vkCad3dPromoteFacesAux (verts : List VkCad3dPolyVertModel)
    (surfs : List VkCad3dPolySurfModel) (faces : List VkCad3dPolyFaceModel)
    (loops : List VkCad3dPolyLoopModel) (hes : List VkCad3dPolyHeModel)
    (bspNodes : List VkCad3dBspNodeModel) (pbtNodes : List VkCad3dPbtBspNodeModel)
    (solidId : Nat) (limbs : List Nat) (pVerts : List VkCad3dPbtHomPtModel)
    (planes : List VkCad3dPbtPlaneModel) :
    Nat → Nat →
    Option (List Nat × List VkCad3dPbtHomPtModel × List VkCad3dPbtPlaneModel ×
            List VkCad3dPbtPolyModel)
  | _, 0 => some (limbs, pVerts, planes, [])
  | f, rem + 1 =>
    let fc := faces.getD f default
    if fc.surfId < surfs.length ∧ fc.firstLoop < loops.length ∧ 0 < fc.nLoops then
      let sf := surfs.getD fc.surfId default
      if sf.orient = 0 ∨ (sf.orient < 0 ∧
          (sf.p0 = -(2 ^ 63 : Int) ∨ sf.p1 = -(2 ^ 63 : Int) ∨
           sf.p2 = -(2 ^ 63 : Int) ∨ sf.p3 = -(2 ^ 63 : Int))) then none
      else
        let pa := if sf.orient < 0 then -sf.p0 else sf.p0
        let pb := if sf.orient < 0 then -sf.p1 else sf.p1
        let pc := if sf.orient < 0 then -sf.p2 else sf.p2
        let pd := if sf.orient < 0 then -sf.p3 else sf.p3
        let (pid, lA, plA) :=
          match vkCad3dFindPlaneInBsp bspNodes pbtNodes pa pb pc pd bspNodes.length with
          | some id => (id, limbs, planes)
          | none =>
            let (l1, na) := vkCad3dPbtPushI64 limbs pa
            let (l2, nb) := vkCad3dPbtPushI64 l1 pb
            let (l3, nc) := vkCad3dPbtPushI64 l2 pc
            let (l4, ndd) := vkCad3dPbtPushI64 l3 pd
            (planes.length, l4, planes ++ [{ a := na, b := nb, c := nc, d := ndd }])
        let lp := loops.getD fc.firstLoop default
        if 3 ≤ lp.nHes ∧ lp.nHes ≤ vkCad3dMaxPoly then
          let vs := pVerts.length
          match vkCad3dPromoteLoopVerts verts hes lA pVerts lp.firstHe lp.nHes with
          | none => none
          | some (lB, vB) =>
            match vkCad3dPromoteFacesAux verts surfs faces loops hes bspNodes pbtNodes solidId
                    lB vB plA (f + 1) rem with
            | none => none
            | some (l', v', pl', ps') =>
              some (l', v', pl',
                { planeId := pid, vStart := vs, vCount := lp.nHes,
                  srcSolid := solidId, faceId := f, flipped := 0 } :: ps')
        else none
    else none

def vkCad3dPromotePolyToPbt (verts : List VkCad3dPolyVertModel)
    (surfs : List VkCad3dPolySurfModel) (faces : List VkCad3dPolyFaceModel)
    (loops : List VkCad3dPolyLoopModel) (hes : List VkCad3dPolyHeModel)
    (bspNodes : List VkCad3dBspNodeModel) (solidId : Nat)
    (initLimbs : List Nat) (initVerts : List VkCad3dPbtHomPtModel)
    (initPlanes : List VkCad3dPbtPlaneModel) : Option VkCad3dPromoteRes :=
  match vkCad3dPromoteNodesAux initLimbs initPlanes bspNodes with
  | none => none
  | some (l1, pl1, pnds) =>
    match vkCad3dPromoteFacesAux verts surfs faces loops hes bspNodes pnds solidId
            l1 initVerts pl1 0 faces.length with
    | none => none
    | some (l2, v2, pl2, pps) =>
      some { limbs := l2, verts := v2, planes := pl2, pbtNodes := pnds, pbtPolys := pps }

/-! ### 6c. Exact 2D Line/Arc/Circle Loop Simplicity & Non-Intersection Models -/

structure VkCad3dSeg2DModel where
  kind   : Nat
  loopId : Nat
  x0     : Int
  y0     : Int
  x1     : Int
  y1     : Int
  cx     : Int
  cy     : Int
  r      : Int
  ccw    : Nat
  deriving DecidableEq, Repr, Inhabited

structure VkCad3dLoop2DModel where
  segStart : Nat
  segCount : Nat
  isHole   : Nat
  deriving DecidableEq, Repr, Inhabited

def vkCad3dOrient2D (ax ay bx by_ cx cy : Int) : Int :=
  (bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax)

def vkCad3dSeg2dPairOk (a b : VkCad3dSeg2DModel) (adj twoSeg : Bool) : Bool :=
  if a.kind == vkCad3dSegLine && b.kind == vkCad3dSegLine then
    let adx := a.x1 - a.x0; let ady := a.y1 - a.y0
    let bdx := b.x1 - b.x0; let bdy := b.y1 - b.y0
    let o1 := adx * (b.y0 - a.y0) - ady * (b.x0 - a.x0)
    let o2 := adx * (b.y1 - a.y0) - ady * (b.x1 - a.x0)
    let o3 := bdx * (a.y0 - b.y0) - bdy * (a.x0 - b.x0)
    let o4 := bdx * (a.y1 - b.y0) - bdy * (a.x1 - b.x0)
    if ((o1 < 0 && o2 > 0) || (o1 > 0 && o2 < 0)) &&
       ((o3 < 0 && o4 > 0) || (o3 > 0 && o4 < 0)) then false
    else if o1 == 0 && o2 == 0 then
      if adj then
        if twoSeg then false else decide (0 ≤ adx * bdx + ady * bdy)
      else
        let ax0 := min a.x0 a.x1; let ax1 := max a.x0 a.x1
        let bx0 := min b.x0 b.x1; let bx1 := max b.x0 b.x1
        let ay0 := min a.y0 a.y1; let ay1 := max a.y0 a.y1
        let by0 := min b.y0 b.y1; let by1 := max b.y0 b.y1
        !(decide (ax1 ≥ bx0 ∧ bx1 ≥ ax0 ∧ ay1 ≥ by0 ∧ by1 ≥ ay0))
    else if adj then true
    else
      let ax0 := min a.x0 a.x1; let ax1 := max a.x0 a.x1
      let ay0 := min a.y0 a.y1; let ay1 := max a.y0 a.y1
      let bx0 := min b.x0 b.x1; let bx1 := max b.x0 b.x1
      let by0 := min b.y0 b.y1; let by1 := max b.y0 b.y1
      if (o1 == 0 && ax0 ≤ b.x0 && b.x0 ≤ ax1 && ay0 ≤ b.y0 && b.y0 ≤ ay1) ||
         (o2 == 0 && ax0 ≤ b.x1 && b.x1 ≤ ax1 && ay0 ≤ b.y1 && b.y1 ≤ ay1) ||
         (o3 == 0 && bx0 ≤ a.x0 && a.x0 ≤ bx1 && by0 ≤ a.y0 && a.y0 ≤ by1) ||
         (o4 == 0 && bx0 ≤ a.x1 && a.x1 ≤ bx1 && by0 ≤ a.y1 && a.y1 ≤ by1) then false
      else true
  else if a.kind == vkCad3dSegLine || b.kind == vkCad3dSegLine then
    let ln := if b.kind == vkCad3dSegLine then b else a
    let ac := if b.kind == vkCad3dSegLine then a else b
    let dx := ln.x1 - ln.x0; let dy := ln.y1 - ln.y0
    let fx := ln.x0 - ac.cx; let fy := ln.y0 - ac.cy
    let aq := dx * dx + dy * dy
    let bq := fx * dx + fy * dy
    let cq := fx * fx + fy * fy - ac.r * ac.r
    if bq * bq < aq * cq then true
    else
      let f0 := cq; let f1 := aq + 2 * bq + cq
      if f0 < 0 && f1 < 0 then true
      else if !adj then
        if (f0 ≤ 0 && f1 ≥ 0) || (f0 ≥ 0 && f1 ≤ 0) ||
           (f0 > 0 && f1 > 0 && bq < 0 && -bq < aq) then false
        else true
      else if twoSeg then true
      else if f0 == 0 && f1 == 0 then false
      else if f0 == 0 then !(decide (bq < 0 ∧ -2 * bq ≤ aq))
      else if f1 == 0 then !(decide (aq + bq > 0 ∧ aq + 2 * bq ≤ 0))
      else false
  else
    let dx := b.cx - a.cx; let dy := b.cy - a.cy
    let d2 := dx * dx + dy * dy
    let rs := a.r + b.r; let rd := a.r - b.r
    if d2 > rs * rs || d2 < rd * rd then true
    else if adj then
      if (d2 > 0 && (d2 == rs * rs || d2 == rd * rd || twoSeg)) ||
         (d2 == 0 && twoSeg && a.ccw == b.ccw) then true
      else false
    else false

def vkCad3dLoop2dArea2 (segs : List VkCad3dSeg2DModel) (st cnt : Nat) : Int :=
  if cnt = 1 ∧ (segs.getD st default).kind = vkCad3dSegCircle then
    if (segs.getD st default).ccw = 1 then 1 else -1
  else
    ((List.range cnt).map fun k =>
      let s := segs.getD (st + k) default
      s.x0 * s.y1 - s.x1 * s.y0).foldl (· + ·) 0

def vkCad3dPtInOuterLoop2D (segs : List VkCad3dSeg2DModel) (oc : Nat) (px py : Int) : Bool :=
  if (segs.getD 0 default).kind == vkCad3dSegCircle then
    let s0 := segs.getD 0 default
    let rx := px - s0.cx; let ry := py - s0.cy
    decide (rx * rx + ry * ry < s0.r * s0.r)
  else
    let flip := (List.range oc).foldl (fun inside k =>
      let s := segs.getD k default
      let in1 :=
        if s.y0 ≤ py ∧ py < s.y1 then
          if (s.x1 - s.x0) * (py - s.y0) > (px - s.x0) * (s.y1 - s.y0) then !inside else inside
        else if s.y1 ≤ py ∧ py < s.y0 then
          if (s.x0 - s.x1) * (py - s.y1) > (px - s.x1) * (s.y0 - s.y1) then !inside else inside
        else inside
      if s.kind == vkCad3dSegArc then
        let rx := px - s.cx; let ry := py - s.cy
        if rx * rx + ry * ry < s.r * s.r then
          let ov := (s.x1 - s.x0) * (py - s.y0) - (s.y1 - s.y0) * (px - s.x0)
          let onSide :=
            if s.ccw == 1 then
              decide (ov < 0 ∨ (ov = 0 ∧ (s.y1 > s.y0 ∨ (s.y1 = s.y0 ∧ s.x1 < s.x0))))
            else
              decide (ov > 0 ∨ (ov = 0 ∧ (s.y1 < s.y0 ∨ (s.y1 = s.y0 ∧ s.x1 > s.x0))))
          if onSide then !in1 else in1
        else in1
      else in1) false
    flip

def VkCad3dLoops2DSimple (loops : List VkCad3dLoop2DModel) (segs : List VkCad3dSeg2DModel)
    (reqPosArea : Nat) : Prop :=
  reqPosArea ≤ 1 ∧
  1 ≤ loops.length ∧ loops.length ≤ vkCad3dMaxLoops2d ∧
  1 ≤ segs.length ∧ segs.length ≤ vkCad3dMaxSegs2d ∧
  (loops.foldl (fun a l => a + l.segCount) 0 = segs.length) ∧
  (∀ (l : Nat) (hl : l < loops.length),
    let lp := loops[l]'hl
    lp.segStart = (loops.take l).foldl (fun a x => a + x.segCount) 0 ∧
    1 ≤ lp.segCount ∧ lp.segStart + lp.segCount ≤ segs.length ∧
    (l = 0 → lp.isHole = 0) ∧ (0 < l → lp.isHole = 1) ∧
    (∀ k, k < lp.segCount →
      let s := segs.getD (lp.segStart + k) default
      s.loopId = l ∧ s.kind ≤ vkCad3dSegCircle ∧ s.ccw ≤ 1 ∧
      vkCad3dInCoord s.x0 ∧ vkCad3dInCoord s.y0 ∧
      vkCad3dInCoord s.x1 ∧ vkCad3dInCoord s.y1 ∧
      vkCad3dInCoord s.cx ∧ vkCad3dInCoord s.cy ∧
      (s.kind = vkCad3dSegCircle →
        lp.segCount = 1 ∧ 0 < s.r ∧ s.r ≤ vkCad3dCoordBound ∧
        s.x0 = s.x1 ∧ s.y0 = s.y1 ∧
        (s.x0 - s.cx) * (s.x0 - s.cx) + (s.y0 - s.cy) * (s.y0 - s.cy) = s.r * s.r) ∧
      (s.kind ≠ vkCad3dSegCircle →
        2 ≤ lp.segCount ∧ (s.x0 ≠ s.x1 ∨ s.y0 ≠ s.y1) ∧
        let nk := if k + 1 = lp.segCount then 0 else k + 1
        let sn := segs.getD (lp.segStart + nk) default
        s.x1 = sn.x0 ∧ s.y1 = sn.y0 ∧
        (s.kind = vkCad3dSegArc →
          0 < s.r ∧ s.r ≤ vkCad3dCoordBound ∧
          (s.x0 - s.cx) * (s.x0 - s.cx) + (s.y0 - s.cy) * (s.y0 - s.cy) = s.r * s.r ∧
          (s.x1 - s.cx) * (s.x1 - s.cx) + (s.y1 - s.cy) * (s.y1 - s.cy) = s.r * s.r))) ∧
    (l = 0 → reqPosArea = 1 → 0 < vkCad3dLoop2dArea2 segs lp.segStart lp.segCount) ∧
    (0 < l → reqPosArea = 1 → vkCad3dLoop2dArea2 segs lp.segStart lp.segCount < 0)) ∧
  (∀ (i j : Nat) (hi : i < segs.length) (hj : j < segs.length), i < j →
    let sa := segs[i]'hi
    let sb := segs[j]'hj
    let lp := loops.getD sa.loopId default
    let same := sa.loopId = sb.loopId
    let two := same ∧ lp.segCount = 2
    let adj := same ∧ 2 ≤ lp.segCount ∧
      (i - lp.segStart + 1 = j - lp.segStart ∨
       (i = lp.segStart ∧ j - lp.segStart + 1 = lp.segCount))
    vkCad3dSeg2dPairOk sa sb (decide adj) (decide two) = true) ∧
  (∀ (h : Nat) (hh : h < loops.length), 0 < h →
    let s := segs.getD (loops[h]'hh).segStart default
    vkCad3dPtInOuterLoop2D segs (loops.getD 0 default).segCount s.x0 s.y0 = true)

/-- Exact `CReal²` point set of a 2D line segment or supporting circle (`VkCad3dSeg2DModel`). -/
noncomputable def vkCad3dSeg2dSet2 (s : VkCad3dSeg2DModel) (p : CReal × CReal) : Prop :=
  let ofI (v : Int) : CReal := CReal.ofRat (v : Rat)
  if s.kind = vkCad3dSegLine then
    ∃ t : CReal, (0 : CReal) ≤ t ∧ t ≤ (1 : CReal) ∧
      p.1 = ofI s.x0 + t * (ofI s.x1 - ofI s.x0) ∧
      p.2 = ofI s.y0 + t * (ofI s.y1 - ofI s.y0)
  else
    let dx := p.1 - ofI s.cx
    let dy := p.2 - ofI s.cy
    dx * dx + dy * dy = ofI s.r * ofI s.r

/-! ## 7. Group 5: Self-Contained Autonomous Verified 3D Collins CAD Reference Models -/

/-- One restoring binary `isqrt64` iteration (`bit = 4^t`). -/
def vkCad3dIsqrt64Step (res rem bit : Nat) : Nat × Nat :=
  let cand := res + bit
  if cand ≤ rem then ((res / 2) + bit, rem - cand)
  else (res / 2, rem)

/-- Structural `32`-step restoring binary integer square root matching `brep_vkcad3d_isqrt64`. -/
def vkCad3dIsqrt64Aux : Nat → Nat → Nat → Nat → Nat
  | 0, res, _, _ => res
  | k + 1, res, rem, bit =>
    let (res', rem') := vkCad3dIsqrt64Step res rem bit
    vkCad3dIsqrt64Aux k res' rem' (bit / 4)

/-- Exact floor integer square root `floor(√n)` for all `n < 2^64`. -/
def vkCad3dIsqrt64 (n : Nat) : Nat :=
  vkCad3dIsqrt64Aux 32 0 n (4 ^ 31)

/-- Exact floor division `floor(num / den)` for `den > 0` (`0` if `den = 0`). -/
def vkCad3dFloorDiv (num : Int) (den : Nat) : Int :=
  if den = 0 then 0
  else if 0 ≤ num then ((num.natAbs / den : Nat) : Int)
  else
    let mag := num.natAbs
    let q := mag / den
    let r := mag - q * den
    let q' := if r ≠ 0 then q + 1 else q
    Int.neg (q' : Int)

/-- Outward half-width `ceil(√D / 2)` for `D > 0` (exact when `D = (2h)^2`). -/
def vkCad3dQuadCeilHalf (d : Nat) : Nat :=
  let rt := vkCad3dIsqrt64 d
  if rt * rt = d ∧ rt % 2 = 0 then rt / 2 else (rt + 2) / 2

/-- In-place insertion step for `List Int`. -/
def vkCad3dInsertDownI64 : List Int → Nat → List Int
  | xs, 0 => xs
  | xs, j + 1 =>
    let prv := xs.getD j 0
    let cur := xs.getD (j + 1) 0
    if cur < prv then
      vkCad3dInsertDownI64 ((xs.set j cur).set (j + 1) prv) j
    else xs

/-- Structural insertion sort on `List Int`. -/
def vkCad3dSortI64Aux (xs : List Int) : Nat → Nat → List Int
  | _, 0 => xs
  | i, rem + 1 => vkCad3dSortI64Aux (vkCad3dInsertDownI64 xs i) (i + 1) rem

def vkCad3dSortI64 (xs : List Int) : List Int :=
  if xs.length ≤ 1 then xs else vkCad3dSortI64Aux xs 1 (xs.length - 1)

/-- Deduplicate an already sorted `List Int`. -/
def vkCad3dDedupI64Aux (acc : List Int) : List Int → List Int
  | [] => acc
  | v :: rest =>
    match acc.getLast? with
    | none => vkCad3dDedupI64Aux [v] rest
    | some last =>
      if last = v then vkCad3dDedupI64Aux acc rest
      else vkCad3dDedupI64Aux (acc ++ [v]) rest

/-- Exact sort & deduplicate on `List Int` matching `brep_vkcad3d_sort_dedup_i64`. -/
def vkCad3dSortDedupI64 (xs : List Int) : List Int :=
  vkCad3dDedupI64Aux [] (vkCad3dSortI64 xs)

/-- Push `v` into an integer list iff `|v| ≤ 16383` (`vkCad3dZRootBound`). -/
def vkCad3dPushIfInZRoot (v : Int) : List Int :=
  if -vkCad3dZRootBound ≤ v ∧ v ≤ vkCad3dZRootBound then [v] else []

/-- Autonomous critical `y`-events of a single surface `s` at `q = 2` x-sample `sxQ`. -/
def vkCad3dSurfFiberY (s : VkabSurfModel) (sxQ : Int) : List Int :=
  let dx := sxQ - 2 * s.cx
  if s.kind = vkabSurfPlane then
    if s.wz = 0 ∧ s.wy ≠ 0 then
      let rawNum := 2 * s.wy * s.cy - s.wx * dx
      let rawDen := 2 * s.wy
      let num := if rawDen < 0 then -rawNum else rawNum
      let den := if rawDen < 0 then (-rawDen).natAbs else rawDen.natAbs
      vkCad3dPushIfInZRoot (vkCad3dFloorDiv num den)
    else []
  else if s.kind = vkabSurfSphere then
    let d4 := 4 * s.r1 * s.r1 - dx * dx
    if d4 < 0 then []
    else if d4 = 0 then vkCad3dPushIfInZRoot s.cy
    else
      let h : Int := (vkCad3dQuadCeilHalf d4.natAbs : Int)
      vkCad3dPushIfInZRoot (s.cy - h) ++ vkCad3dPushIfInZRoot (s.cy + h)
  else if s.kind = vkabSurfCylinder then
    let az := s.uz * s.uz + s.vz * s.vz
    if az = 0 then
      let d4 := 4 * s.r1 * s.r1 - dx * dx
      if d4 < 0 then []
      else if d4 = 0 then vkCad3dPushIfInZRoot s.cy
      else
        let h : Int := (vkCad3dQuadCeilHalf d4.natAbs : Int)
        vkCad3dPushIfInZRoot (s.cy - h) ++ vkCad3dPushIfInZRoot (s.cy + h)
    else if s.wx ≠ 0 then
      let dVal := 4 * az * s.r1 * s.r1
      let rt : Int := (vkCad3dIsqrt64 dVal.natAbs : Int)
      let rAdj : Int := if rt * rt = dVal then rt else rt + 1
      let rawDen := 2 * s.wx
      let den := if rawDen < 0 then (-rawDen).natAbs else rawDen.natAbs
      let n1 := 2 * s.wx * s.cy + s.wy * dx - rAdj
      let n2 := 2 * s.wx * s.cy + s.wy * dx + rAdj
      let num1 := if rawDen < 0 then -n1 else n1
      let num2 := if rawDen < 0 then -n2 else n2
      vkCad3dPushIfInZRoot (vkCad3dFloorDiv num1 den) ++
        vkCad3dPushIfInZRoot (vkCad3dFloorDiv num2 den)
    else []
  else if s.kind = vkabSurfCone then
    vkCad3dPushIfInZRoot s.cy
  else
    let ro := s.r1 + s.r2
    vkCad3dPushIfInZRoot (s.cy - ro) ++ vkCad3dPushIfInZRoot s.cy ++
      vkCad3dPushIfInZRoot (s.cy + ro)

/-- Autonomous slab-cap `y`-events for a CSG leaf node at `q = 2` x-sample `sxQ`. -/
def vkCad3dNodeSlabFiberY (surfs : List VkabSurfModel) (nd : VkabCsgNodeModel)
    (sxQ : Int) : List Int :=
  if nd.op = vkabCsgLeaf ∧ nd.hasSlab = 1 ∧ nd.leftIdx < surfs.length then
    let s := surfs.getD nd.leftIdx default
    if s.wz = 0 ∧ s.wy ≠ 0 then
      let dx := sxQ - 2 * s.cx
      let rawDen := 2 * s.wy
      let den := if rawDen < 0 then (-rawDen).natAbs else rawDen.natAbs
      let mk (zc : Int) : List Int :=
        let rawNum := 2 * s.wy * s.cy + 2 * zc - s.wx * dx
        let num := if rawDen < 0 then -rawNum else rawNum
        vkCad3dPushIfInZRoot (vkCad3dFloorDiv num den)
      mk nd.zLo ++ mk nd.zHi
    else []
  else []

/-- All autonomous `y`-events for a solid at `q = 2` x-sample `sxQ` (unsorted). -/
def vkCad3dCollectFiberY (sol : VkabSolidDescModel) (sxQ : Int) : List Int :=
  sol.surfs.flatMap (fun s => vkCad3dSurfFiberY s sxQ) ++
    sol.nodes.flatMap (fun nd => vkCad3dNodeSlabFiberY sol.surfs nd sxQ)

/-- Extract bounding integer `x`-events from sorted rational events `evs`. -/
def vkCad3dExtractXInts (evs : List VkCad3dRatEventModel) : List Int :=
  evs.flatMap fun e =>
    if e.den = 0 then []
    else if e.den = 1 then vkCad3dPushIfInZRoot e.num
    else
      let q := vkCad3dFloorDiv e.num e.den
      let rem := e.num - q * (e.den : Int)
      vkCad3dPushIfInZRoot q ++ (if rem ≠ 0 then vkCad3dPushIfInZRoot (q + 1) else [])

/-- Autonomous `q = 2` fiber `sxQ` coordinate at fiber index `f` over sorted unique `xInts`. -/
def vkCad3dAutoFiberSxQ (xInts : List Int) (f : Nat) : Int :=
  let m := xInts.length
  let nf := 2 * m + 1
  if m = 0 then 0
  else if f = 0 then 2 * xInts.getD 0 0 - 2
  else if f + 1 = nf then 2 * xInts.getD (m - 1) 0 + 2
  else if f % 2 = 1 then 2 * xInts.getD (f / 2) 0
  else xInts.getD (f / 2 - 1) 0 + xInts.getD (f / 2) 0

/-- Autonomous Stage-2 fiber table builder from `(solA, solB, evs)`. -/
def vkCad3dBuildAutonomousFibers (solA solB : VkabSolidDescModel)
    (evs : List VkCad3dRatEventModel) : List VkCad3dFiber2DInModel :=
  let xInts := vkCad3dSortDedupI64 (vkCad3dExtractXInts evs)
  if xInts.isEmpty then []
  else
    let nf := 2 * xInts.length + 1
    (List.range nf).map fun f =>
      let sx := vkCad3dAutoFiberSxQ xInts f
      let yv := if f % 2 = 1 then []
        else vkCad3dSortDedupI64
          (vkCad3dCollectFiberY solA sx ++ vkCad3dCollectFiberY solB sx)
      { sxQ := sx, dimX := 1 - f % 2, yVals := yv }

/-- Push `(z, sid)` into a z-root list iff `|z| ≤ 16383`. -/
def vkCad3dPushZRootIfIn (z : Int) (sid : Nat) : List VkCad3dZRootModel :=
  if -vkCad3dZRootBound ≤ z ∧ z ≤ vkCad3dZRootBound then [{ zVal := z, surfId := sid }] else []

/-- Autonomous exact/isolated `z`-roots of a single surface `s` at `q = 2` sample `(sxQ, syQ)`. -/
def vkCad3dSurfCellZ (s : VkabSurfModel) (sxQ syQ : Int) : List VkCad3dZRootModel :=
  let dx := sxQ - 2 * s.cx
  let dy := syQ - 2 * s.cy
  let lx0 := dx * s.ux + dy * s.uy
  let ly0 := dx * s.vx + dy * s.vy
  let lz0 := dx * s.wx + dy * s.wy
  if s.kind = vkabSurfPlane then
    if s.wz ≠ 0 then
      let rawNum := 2 * s.cz * s.wz - lz0
      let rawDen := 2 * s.wz
      let num := if rawDen < 0 then -rawNum else rawNum
      let den := if rawDen < 0 then (-rawDen).natAbs else rawDen.natAbs
      vkCad3dPushZRootIfIn (vkCad3dFloorDiv num den) s.surfId
    else []
  else if s.kind = vkabSurfSphere then
    let d := 4 * s.r1 * s.r1 - dx * dx - dy * dy
    if d < 0 then []
    else if d = 0 then vkCad3dPushZRootIfIn s.cz s.surfId
    else
      let h : Int := (vkCad3dQuadCeilHalf d.natAbs : Int)
      vkCad3dPushZRootIfIn (s.cz - h) s.surfId ++ vkCad3dPushZRootIfIn (s.cz + h) s.surfId
  else if s.kind = vkabSurfCylinder then
    let a := s.uz * s.uz + s.vz * s.vz
    if 0 < a then
      let bHalf := lx0 * s.uz + ly0 * s.vz
      let cross := s.wx * dy - s.wy * dx
      let dCyl := 4 * a * s.r1 * s.r1 - cross * cross
      let den := (2 * a).natAbs
      if dCyl < 0 then []
      else if dCyl = 0 then
        vkCad3dPushZRootIfIn (vkCad3dFloorDiv (2 * a * s.cz - bHalf) den) s.surfId
      else
        let rt : Int := (vkCad3dIsqrt64 dCyl.natAbs : Int)
        let rAdj : Int := if rt * rt = dCyl then rt else rt + 1
        let scRt : Int := (s.frameScale : Int) * rAdj
        let zLo := vkCad3dFloorDiv (2 * a * s.cz - bHalf - scRt) den
        let numHi := 2 * a * s.cz - bHalf + scRt
        let qHi := vkCad3dFloorDiv numHi den
        let zHi := if qHi * (den : Int) = numHi then qHi else qHi + 1
        vkCad3dPushZRootIfIn zLo s.surfId ++ vkCad3dPushZRootIfIn zHi s.surfId
    else []
  else if s.kind = vkabSurfCone then
    if s.uz = 0 ∧ s.vz = 0 ∧ s.wz ≠ 0 ∧ 0 < s.r1 then
      let dCone := s.r2 * s.r2 * (dx * dx + dy * dy)
      if dCone = 0 then vkCad3dPushZRootIfIn s.cz s.surfId
      else
        let rt := vkCad3dIsqrt64 dCone.natAbs
        let rAdj := if rt * rt = dCone.natAbs then rt else rt + 1
        let den := (2 * s.r1).natAbs
        let q := (rAdj + den - 1) / den
        vkCad3dPushZRootIfIn (s.cz - (q : Int)) s.surfId ++
          vkCad3dPushZRootIfIn (s.cz + (q : Int)) s.surfId
    else []
  else []

/-- Autonomous slab-cap `z`-roots for a CSG leaf node at `q = 2` sample `(sxQ, syQ)`. -/
def vkCad3dNodeSlabCellZ (surfs : List VkabSurfModel) (nd : VkabCsgNodeModel)
    (sxQ syQ : Int) : List VkCad3dZRootModel :=
  if nd.op = vkabCsgLeaf ∧ nd.hasSlab = 1 ∧ nd.leftIdx < surfs.length then
    let s := surfs.getD nd.leftIdx default
    if s.wz ≠ 0 then
      let dx := sxQ - 2 * s.cx
      let dy := syQ - 2 * s.cy
      let lz0 := dx * s.wx + dy * s.wy
      let rawDen := 2 * s.wz
      let den := if rawDen < 0 then (-rawDen).natAbs else rawDen.natAbs
      let mk (zc : Int) : List VkCad3dZRootModel :=
        let rawNum := 2 * s.cz * s.wz + 2 * zc - lz0
        let num := if rawDen < 0 then -rawNum else rawNum
        vkCad3dPushZRootIfIn (vkCad3dFloorDiv num den) s.surfId
      mk nd.zLo ++ mk nd.zHi
    else []
  else []

/-- All autonomous `z`-roots for a solid at `(sxQ, syQ)` (unsorted). -/
def vkCad3dCollectCellZ (sol : VkabSolidDescModel) (sxQ syQ : Int) : List VkCad3dZRootModel :=
  sol.surfs.flatMap (fun s => vkCad3dSurfCellZ s sxQ syQ) ++
    sol.nodes.flatMap (fun nd => vkCad3dNodeSlabCellZ sol.surfs nd sxQ syQ)

/-- In-place insertion step for `List VkCad3dZRootModel` by `zVal`. -/
def vkCad3dInsertDownZRoot : List VkCad3dZRootModel → Nat → List VkCad3dZRootModel
  | xs, 0 => xs
  | xs, j + 1 =>
    let prv := xs.getD j default
    let cur := xs.getD (j + 1) default
    if cur.zVal < prv.zVal then
      vkCad3dInsertDownZRoot ((xs.set j cur).set (j + 1) prv) j
    else xs

def vkCad3dSortZRootsAux (xs : List VkCad3dZRootModel) : Nat → Nat → List VkCad3dZRootModel
  | _, 0 => xs
  | i, rem + 1 => vkCad3dSortZRootsAux (vkCad3dInsertDownZRoot xs i) (i + 1) rem

def vkCad3dSortZRoots (xs : List VkCad3dZRootModel) : List VkCad3dZRootModel :=
  if xs.length ≤ 1 then xs else vkCad3dSortZRootsAux xs 1 (xs.length - 1)

def vkCad3dDedupZRootsAux (acc : List VkCad3dZRootModel) :
    List VkCad3dZRootModel → List VkCad3dZRootModel
  | [] => acc
  | r :: rest =>
    match acc.getLast? with
    | none => vkCad3dDedupZRootsAux [r] rest
    | some last =>
      if last.zVal = r.zVal then vkCad3dDedupZRootsAux acc rest
      else vkCad3dDedupZRootsAux (acc ++ [r]) rest

/-- Exact sort & deduplicate on `List VkCad3dZRootModel` matching `solve_z_stack_autonomous`. -/
def vkCad3dSortDedupZRoots (xs : List VkCad3dZRootModel) : List VkCad3dZRootModel :=
  vkCad3dDedupZRootsAux [] (vkCad3dSortZRoots xs)

/-- Autonomous Stage-3 z-stack solver over a 2D base sample `(sxQ, syQ)` (`[]` on `dim2 < 2`). -/
def vkCad3dSolveZStackAuto (solA solB : VkabSolidDescModel)
    (sm : VkCad3dBaseSample2DModel) : VkCad3dZStackInModel :=
  if sm.dim2 < 2 then { roots := [] }
  else
    { roots := vkCad3dSortDedupZRoots
        (vkCad3dCollectCellZ solA sm.sxQ sm.syQ ++ vkCad3dCollectCellZ solB sm.sxQ sm.syQ) }

/-- Autonomous CAD surface-support predicate: planes, cylinders, spheres, and vertical cones
(`uz = 0 ∧ vz = 0`). Tori (`kind = 4`) and tilted cones (`uz ≠ 0 ∨ vz ≠ 0`) fail closed. -/
def vkCad3dAutoSurfSupported (s : VkabSurfModel) : Bool :=
  s.kind < vkabSurfTorus &&
    !(s.kind == vkabSurfCone && (s.uz != 0 || s.vz != 0))

/-- Solid-level autonomous support check: every surface of `sol` is supported (fail-closed
otherwise). -/
def vkCad3dAutoSolidSupported (sol : VkabSolidDescModel) : Bool :=
  sol.surfs.all vkCad3dAutoSurfSupported

/-- Complete autonomous 3D Collins CAD cell complex built directly from `(solA, solB)` with
ZERO caller-supplied fibers or z-root tables (fail-closed on tori & tilted cones). -/
def vkCad3dBuildComplexAuto (solA solB : VkabSolidDescModel)
    (extraEv : List VkCad3dRatEventModel) : Option VkCad3dComplexModel :=
  if !vkCad3dAutoSolidSupported solA || !vkCad3dAutoSolidSupported solB then
    none
  else
    let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB extraEv)
    let fibers := vkCad3dBuildAutonomousFibers solA solB evs
    if fibers.isEmpty then none
    else
      let (_, samps) := vkCad3dBuildBase2D fibers
      let zStacks := samps.map (vkCad3dSolveZStackAuto solA solB)
      vkCad3dBuildComplex solA solB fibers zStacks [] []

/-- Complete autonomous regularized 3D Boolean pipeline from `(solA, solB, op)` alone. -/
def vkCad3dBuildAutonomous (solA solB : VkabSolidDescModel)
    (extraEv : List VkCad3dRatEventModel) (op : Nat) : Option AtotalPipelineResult :=
  match vkCad3dBuildComplexAuto solA solB extraEv with
  | none => none
  | some cx => atotalRunPipeline cx.base cx.cells3 cx.adjs cx.sheets [] [] op

/-- Axis-aligned plane predicate: `s` is a valid plane whose normal aligns with `±X`, `±Y`, or `±Z`
and whose coordinate lies in `[-16382, 16382]` (`surfId < 2^32`). -/
def VkCad3dAxisPlane (s : VkabSurfModel) : Prop :=
  VkabSurfValid s ∧ s.kind = vkabSurfPlane ∧ s.surfId < 2 ^ 32 ∧
  -(vkCad3dZRootBound - 1) ≤ s.cx ∧ s.cx ≤ vkCad3dZRootBound - 1 ∧
  -(vkCad3dZRootBound - 1) ≤ s.cy ∧ s.cy ≤ vkCad3dZRootBound - 1 ∧
  -(vkCad3dZRootBound - 1) ≤ s.cz ∧ s.cz ≤ vkCad3dZRootBound - 1 ∧
  ((s.wy = 0 ∧ s.wz = 0 ∧ s.wx ≠ 0) ∨
   (s.wx = 0 ∧ s.wz = 0 ∧ s.wy ≠ 0) ∨
   (s.wx = 0 ∧ s.wy = 0 ∧ s.wz ≠ 0))

/-- Valid autonomous planar CSG pair `(solA, solB)`:
every surface of both solids is an axis-aligned plane (no slabs on planes), both CSG DAGs are valid,
surface counts fit within projection/CAD bounds, and both solids are bounded inside their
outermost plane coordinates (automatically true for any box or CSG combination of boxes!). -/
def VkCad3dAutoPlanarPairValid (solA solB : VkabSolidDescModel) : Prop :=
  VkCad3dSolidDescValid solA ∧ VkCad3dSolidDescValid solB ∧
  solA.surfs.length ≤ vkCad3dMaxSurfsProj ∧ solB.surfs.length ≤ vkCad3dMaxSurfsProj ∧
  (∀ s ∈ solA.surfs, VkCad3dAxisPlane s) ∧
  (∀ s ∈ solB.surfs, VkCad3dAxisPlane s) ∧
  (∀ nd ∈ solA.nodes, nd.op = vkabCsgLeaf → nd.hasSlab = 0) ∧
  (∀ nd ∈ solB.nodes, nd.op = vkabCsgLeaf → nd.hasSlab = 0) ∧
  let allSurfs := solA.surfs ++ solB.surfs
  let xEvs := vkCad3dSortDedupI64 (vkCad3dExtractXInts
    (vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])))
  let yEvs := vkCad3dSortDedupI64
    (vkCad3dCollectFiberY solA 0 ++ vkCad3dCollectFiberY solB 0)
  let zEvs := vkCad3dSortDedupZRoots
    (vkCad3dCollectCellZ solA 0 0 ++ vkCad3dCollectCellZ solB 0 0)
  0 < xEvs.length ∧ 0 < yEvs.length ∧ 0 < zEvs.length ∧
  (2 * xEvs.length + 1) ≤ vkCad3dMaxFibers ∧
  yEvs.length ≤ vkCad3dMaxYPerFiber ∧
  zEvs.length ≤ vkCad3dMaxZRoots ∧
  (2 * xEvs.length + 1) * (2 * yEvs.length + 1) ≤ vkCad3dMaxBase ∧
  (2 * xEvs.length + 1) * (2 * yEvs.length + 1) * (2 * zEvs.length + 1) ≤ atotalMaxCells ∧
  2 * ((xEvs.length + 1) * (yEvs.length + 1) * zEvs.length) ≤ atotalMaxAdjs ∧
  ((xEvs.length + 1) * (yEvs.length + 1) * zEvs.length) ≤ atotalMaxSheets ∧
  (∀ p : Pt3,
    (p.1 < CReal.ofRat (xEvs.getD 0 0 : Rat) ∨
     CReal.ofRat (xEvs.getD (xEvs.length - 1) 0 : Rat) < p.1 ∨
     p.2.1 < CReal.ofRat (yEvs.getD 0 0 : Rat) ∨
     CReal.ofRat (yEvs.getD (yEvs.length - 1) 0 : Rat) < p.2.1 ∨
     p.2.2 < CReal.ofRat ((zEvs.getD 0 default).zVal : Rat) ∨
     CReal.ofRat ((zEvs.getD (zEvs.length - 1) default).zVal : Rat) < p.2.2) →
    ¬ vkabSolidSet3 solA p ∧ ¬ vkabSolidSet3 solB p) ∧
  (allSurfs.length ≤ 2 * vkCad3dMaxSurfsProj)

end

end LeanQbe.T.Examples.BRep.Ref
