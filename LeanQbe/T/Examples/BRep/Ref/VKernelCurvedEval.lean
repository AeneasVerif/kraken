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
# Pure Mathematical Reference Model for Track C `NativeBRepVKernelCurvedEval`
  (`BRep/Ref/VKernelCurvedEval.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems/lemmas, `0` C0/Spec/Proof/Src
imports, `100%` `@[expose]`, all `CReal`/`Rat` value defs marked `noncomputable def`, all public
declarations prefixed `vkce*` / `Vkce*` for `[M7]`) backing `NativeBRepVKernelCurvedEval`:
1. Layer 1: Exact 2D periodic-UV planar half-edge arrangement builder, non-crossing verifier,
   cyclic CCW ordering, closed face-loop doubled signed area, & multi-hole point-in-UV-loop
   exact winding classifier.
2. Layer 2: Exact 5-surface SSI monotone chain, bounded step-chord, exact endpoint incidence,
   and cubic Bezier convex-hull AABB certifier.
3. Layer 3: Exact 128-bit Gauss-divergence volume (`6 * V = Σ det(v0, v1, v2)`) & certified
   volume/area error bracket accumulator, plus multi-shell outer/cavity (`BREP_WITH_VOIDS`)
   aggregator.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Overflow-Safe Constants & Status Codes -/

abbrev vkceUvBound : Int := 268435456
abbrev vkceMaxSegs : Nat := 512
abbrev vkceMaxRings : Nat := 256
abbrev vkceMaxPolyPts : Nat := 4096
abbrev vkceCoordBound : Int := 16384
abbrev vkceCurveMaxQ : Nat := 256
abbrev vkceMaxQS : Nat := 8192
abbrev vkceMaxTol : Nat := 1048576
abbrev vkceMaxSamples : Nat := 4096
abbrev vkceMaxStepSq : Nat := 1073741824
abbrev vkceMaxTris : Nat := 16384
abbrev vkceMaxShells : Nat := 1024
abbrev vkceShellHiMax : Int := 1125899906842624

abbrev vkceOk : Nat := 1
abbrev vkceErrDegenerate : Nat := 3
abbrev vkceErrCapacity : Nat := 5
abbrev vkceErrCertFail : Nat := 6
abbrev vkceErrIntersect : Nat := 7

abbrev vkceWindOutside : Nat := 0
abbrev vkceWindInside : Nat := 1
abbrev vkceWindOnBoundary : Nat := 2
abbrev vkceWindErr : Nat := 3

abbrev vkceInI64 (v : Int) : Prop := -(2 ^ 63 : Int) ≤ v ∧ v < 2 ^ 63
abbrev vkceInI128 (v : Int) : Prop := -(2 ^ 127 : Int) ≤ v ∧ v < 2 ^ 127
abbrev vkceInUv (v : Int) : Prop := -vkceUvBound ≤ v ∧ v ≤ vkceUvBound
abbrev vkceInCoord (v : Int) : Prop := -vkceCoordBound ≤ v ∧ v ≤ vkceCoordBound
abbrev vkceInScaledQ (q : Nat) (v : Int) : Prop :=
  -(vkceCoordBound * (q : Int)) ≤ v ∧ v ≤ vkceCoordBound * (q : Int)

def vkceIntSign (v : Int) : Int :=
  if v < 0 then -1 else if 0 < v then 1 else 0

def vkceUmul64Hi (ua ub : Nat) : Nat := (ua * ub) / (2 ^ 64)
def vkceMul128Hi (a b : Int) : Int := Int.ediv (a * b) (2 ^ 64 : Int)
def vkceCmpMul128 (a b c d : Int) : Int := vkceIntSign (a * b - c * d)

/-- Exact floor division `⌊num / den⌋` for `den > 0`. -/
def vkceFloorDiv (num : Int) (den : Nat) : Int :=
  if 0 ≤ num then Int.ofNat (num.toNat / den)
  else -Int.ofNat (((-num).toNat + den - 1) / den)

/-- Exact ceil division `⌈num / den⌉` for `den > 0`. -/
def vkceCeilDiv (num : Int) (den : Nat) : Int :=
  -vkceFloorDiv (-num) den

/-- Exact 32-step restoring binary integer square root matching `brep_vkce_isqrt64`. -/
def vkceIsqrt64Step (res rem bit : Nat) : Nat × Nat × Nat :=
  let t := res + bit
  if t ≤ rem then ((res / 2) + bit, rem - t, bit / 4)
  else (res / 2, rem, bit / 4)

def vkceIsqrt64Loop : Nat → Nat → Nat → Nat → Nat
  | 0, res, _, _ => res
  | k + 1, res, rem, bit =>
    let (res', rem', bit') := vkceIsqrt64Step res rem bit
    vkceIsqrt64Loop k res' rem' bit'

def vkceIsqrt64 (n : Nat) : Nat :=
  vkceIsqrt64Loop 32 0 n (2 ^ 62)

/-- Exact 2D orientation sign `sign((du1 * dv2) - (dv1 * du2)) ∈ {-1, 0, +1}`. -/
def vkceOrient2d (du1 dv1 du2 dv2 : Int) : Int :=
  vkceCmpMul128 du1 dv2 dv1 du2

/-- Exact half-plane tag (`0` for angles `[0, π)`, `1` for angles `[π, 2π)`). -/
def vkceHalfPlane (du dv : Int) : Nat :=
  if 0 < dv ∨ (dv = 0 ∧ 0 < du) then 0 else 1

/-- Exact 128-bit CCW cyclic angle comparator in `{-1, 0, +1}` on non-zero vectors. -/
def vkceCmpAngle (du1 dv1 du2 dv2 : Int) : Int :=
  let h1 := vkceHalfPlane du1 dv1
  let h2 := vkceHalfPlane du2 dv2
  if h1 < h2 then -1
  else if h2 < h1 then 1
  else -vkceCmpMul128 du1 dv2 dv1 du2

/-! ## 2. Layer 1: Exact 2D Periodic-UV Planar Arrangement & Multi-Hole Winding -/

/-- Exact 16-byte 2D UV point model. -/
structure VkceUvPtModel where
  u : Int
  v : Int
  deriving DecidableEq, Repr, Inhabited

/-- Exact 48-byte 2D UV directed segment model. -/
structure VkceUvSegModel where
  u0       : Int
  v0       : Int
  u1       : Int
  v1       : Int
  curveTag : Nat
  flags    : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact 32-byte UV arrangement descriptor model. -/
structure VkceUvArrDescModel where
  nSegs   : Nat
  uPeriod : Int
  heCap   : Nat
  loopCap : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact 64-byte UV arrangement half-edge output model. -/
structure VkceUvHeModel where
  v0       : Nat
  v1       : Nat
  twin     : Nat
  next     : Nat
  prev     : Nat
  faceLoop : Nat
  segId    : Nat
  dirSense : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact 48-byte UV arrangement closed loop output model. -/
structure VkceUvLoopModel where
  firstHe : Nat
  nEdges  : Nat
  area2   : VkabI128Model
  areaSgn : Int
  pad     : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Canonical periodic-u coordinate (`u == uPeriod -> 0` when `uPeriod > 0`). -/
def vkceCanonU (u uPeriod : Int) : Int :=
  if 0 < uPeriod ∧ u = uPeriod then 0 else u

/-- Point `(pu, pv)` strictly inside open segment `(x0, y0) -- (x1, y1)` assuming collinearity. -/
def vkceOnOpenSegB (x0 y0 x1 y1 pu pv : Int) : Bool :=
  let minU := if x1 < x0 then x1 else x0
  let maxU := if x1 < x0 then x0 else x1
  let minV := if y1 < y0 then y1 else y0
  let maxV := if y1 < y0 then y0 else y1
  !(pu == x0 && pv == y0) && !(pu == x1 && pv == y1) &&
    decide (minU ≤ pu) && decide (pu ≤ maxU) &&
    decide (minV ≤ pv) && decide (pv ≤ maxV)

/-- Exact non-crossing, non-overlap, & non-duplicate check on two UV segments. -/
def vkceSegsNoncrossingB (a b : VkceUvSegModel) (uPeriod : Int) : Bool :=
  if (a.u0 == b.u0 && a.v0 == b.v0 && a.u1 == b.u1 && a.v1 == b.v1) ||
     (a.u0 == b.u1 && a.v0 == b.v1 && a.u1 == b.u0 && a.v1 == b.v0) then
    false
  else
    let dupPer :=
      if decide (0 < uPeriod) then
        let au0c := vkceCanonU a.u0 uPeriod
        let au1c := vkceCanonU a.u1 uPeriod
        let bu0c := vkceCanonU b.u0 uPeriod
        let bu1c := vkceCanonU b.u1 uPeriod
        (au0c == bu0c && a.v0 == b.v0 && au1c == bu1c && a.v1 == b.v1) ||
        (au0c == bu1c && a.v0 == b.v1 && au1c == bu0c && a.v1 == b.v0)
      else false
    if dupPer then false
    else
      let adu := a.u1 - a.u0
      let adv := a.v1 - a.v0
      let bdu := b.u1 - b.u0
      let bdv := b.v1 - b.v0
      let o1 := vkceCmpMul128 adu (b.v0 - a.v0) adv (b.u0 - a.u0)
      let o2 := vkceCmpMul128 adu (b.v1 - a.v0) adv (b.u1 - a.u0)
      let o3 := vkceCmpMul128 bdu (a.v0 - b.v0) bdv (a.u0 - b.u0)
      let o4 := vkceCmpMul128 bdu (a.v1 - b.v0) bdv (a.u1 - b.u0)
      if decide (o1 * o2 < 0) && decide (o3 * o4 < 0) then false
      else if o1 == 0 && vkceOnOpenSegB a.u0 a.v0 a.u1 a.v1 b.u0 b.v0 then false
      else if o2 == 0 && vkceOnOpenSegB a.u0 a.v0 a.u1 a.v1 b.u1 b.v1 then false
      else if o3 == 0 && vkceOnOpenSegB b.u0 b.v0 b.u1 b.v1 a.u0 a.v0 then false
      else if o4 == 0 && vkceOnOpenSegB b.u0 b.v0 b.u1 b.v1 a.u1 a.v1 then false
      else true

/-- Single segment validity predicate. -/
def VkceUvSegValid (uPeriod : Int) (s : VkceUvSegModel) : Prop :=
  vkceInUv s.u0 ∧ vkceInUv s.v0 ∧ vkceInUv s.u1 ∧ vkceInUv s.v1 ∧
  ¬(s.u0 = s.u1 ∧ s.v0 = s.v1) ∧
  (0 < uPeriod → 0 ≤ s.u0 ∧ s.u0 ≤ uPeriod ∧ 0 ≤ s.u1 ∧ s.u1 ≤ uPeriod)

/-- Pairwise non-crossing predicate over a list of segments. -/
def VkceSegsPairwiseNoncrossing (uPeriod : Int) (segs : List VkceUvSegModel) : Prop :=
  ∀ i j, (hi : i < segs.length) → (hj : j < segs.length) → i < j →
    vkceSegsNoncrossingB segs[i] segs[j] uPeriod = true

/-- Directed vector `(du, dv)` of half-edge `h` from `segs`. -/
def vkceHeDir (segs : List VkceUvSegModel) (he : VkceUvHeModel) : Int × Int :=
  let s := segs.getD he.segId default
  if he.dirSense = 0 then (s.u1 - s.u0, s.v1 - s.v0)
  else (s.u0 - s.u1, s.v0 - s.v1)

/-- Directed endpoints `(ua, va, ub, vb)` of half-edge `h` from `segs`. -/
def vkceHePts (segs : List VkceUvSegModel) (he : VkceUvHeModel) : Int × Int × Int × Int :=
  let s := segs.getD he.segId default
  if he.dirSense = 0 then (s.u0, s.v0, s.u1, s.v1)
  else (s.u1, s.v1, s.u0, s.v0)

/-- Signed doubled-area contribution `(ua - ub) * (va + vb)` of one directed half-edge. -/
def vkceHeArea2Contrib (segs : List VkceUvSegModel) (he : VkceUvHeModel) : Int :=
  let (ua, va, ub, vb) := vkceHePts segs he
  (ua - ub) * (va + vb)

/-- Find or insert a canonical vertex in the vertex table. -/
def vkceFindVert (verts : List VkceUvPtModel) (pt : VkceUvPtModel) : Option Nat :=
  let rec go : Nat → List VkceUvPtModel → Option Nat
    | _, [] => none
    | idx, v :: vs => if v == pt then some idx else go (idx + 1) vs
  go 0 verts

def vkceInsertVert (verts : List VkceUvPtModel) (vertCap : Nat) (pt : VkceUvPtModel) :
    Option (Nat × List VkceUvPtModel) :=
  match vkceFindVert verts pt with
  | some id => some (id, verts)
  | none =>
    if verts.length < vertCap then some (verts.length, verts ++ [pt])
    else none

/-- Build vertex table & initial twin half-edge list from `segs`. -/
def vkceBuildInitHes (segs : List VkceUvSegModel) (uPeriod : Int) (vertCap : Nat) :
    Option (List VkceUvPtModel × List VkceUvHeModel) :=
  let rec go (i : Nat) (verts : List VkceUvPtModel) (hes : List VkceUvHeModel) :
      List VkceUvSegModel → Option (List VkceUvPtModel × List VkceUvHeModel)
    | [] => some (verts, hes)
    | s :: rest =>
      let p0 : VkceUvPtModel := ⟨vkceCanonU s.u0 uPeriod, s.v0⟩
      let p1 : VkceUvPtModel := ⟨vkceCanonU s.u1 uPeriod, s.v1⟩
      match vkceInsertVert verts vertCap p0 with
      | none => none
      | some (id0, verts1) =>
        match vkceInsertVert verts1 vertCap p1 with
        | none => none
        | some (id1, verts2) =>
          let h0 := 2 * i
          let h1 := h0 + 1
          let he0 : VkceUvHeModel := ⟨id0, id1, h1, h0, h0, 0, i, 0⟩
          let he1 : VkceUvHeModel := ⟨id1, id0, h0, h1, h1, 0, i, 1⟩
          go (i + 1) verts2 (hes ++ [he0, he1]) rest
  go 0 [] [] segs

/-- Insertion sort one outgoing half-edge into a strictly CCW-sorted prefix (returns `none` on
equal angle `cmp == 0`). -/
def vkceInsertAngle (segs : List VkceUvSegModel) (hes : List VkceUvHeModel)
    (keyH : Nat) : List Nat → Option (List Nat)
  | [] => some [keyH]
  | hd :: tl =>
    let (kdu, kdv) := vkceHeDir segs (hes.getD keyH default)
    let (hdu, hdv) := vkceHeDir segs (hes.getD hd default)
    let c := vkceCmpAngle hdu hdv kdu kdv
    if c == 0 then none
    else if decide (c < 0) then
      match vkceInsertAngle segs hes keyH tl with
      | none => none
      | some rest => some (hd :: rest)
    else some (keyH :: hd :: tl)

/-- Sort outgoing half-edges at vertex `v` in strict CCW angular order. -/
def vkceSortVertexStar (segs : List VkceUvSegModel) (hes : List VkceUvHeModel)
    (v : Nat) : Option (List Nat) :=
  let outHes := (List.range hes.length).filter fun h => (hes.getD h default).v0 == v
  outHes.foldlM (fun acc h => vkceInsertAngle segs hes h acc) []

/-- Link `next`/`prev` around one sorted vertex star `ord`. -/
def vkceLinkStar (hes : List VkceUvHeModel) (ord : List Nat) : List VkceUvHeModel :=
  let deg := ord.length
  let rec go : Nat → Nat → List VkceUvHeModel → List VkceUvHeModel
    | 0, _, acc => acc
    | fuel + 1, k, acc =>
      let eCur := ord.getD k 0
      let prevIdx := if k = 0 then deg - 1 else k - 1
      let eCw := ord.getD prevIdx 0
      let inH := (acc.getD eCur default).twin
      let acc1 := acc.set inH { acc.getD inH default with next := eCw }
      let acc2 := acc1.set eCw { acc1.getD eCw default with prev := inH }
      go fuel (k + 1) acc2
  go deg 0 hes

/-- Link all vertices `0 .. nVerts - 1` into DCEL `next`/`prev` cycles. -/
def vkceLinkAllVerts (segs : List VkceUvSegModel) (hes : List VkceUvHeModel)
    (nVerts : Nat) : Option (List VkceUvHeModel) :=
  let rec go : Nat → Nat → List VkceUvHeModel → Option (List VkceUvHeModel)
    | 0, _, acc => some acc
    | fuel + 1, v, acc =>
      match vkceSortVertexStar segs acc v with
      | none => none
      | some ord => go fuel (v + 1) (vkceLinkStar acc ord)
  go nVerts 0 hes

/-- Trace one closed face loop starting at `startH`, returning updated `vis`, `hes`, and loop. -/
def vkceTraceOneLoop (segs : List VkceUvSegModel) (loopId startH : Nat) :
    Nat → Nat → List Bool → List VkceUvHeModel → Nat → Int →
      List Bool × List VkceUvHeModel × VkceUvLoopModel
  | 0, _, vis, hes, cnt, area2 =>
    (vis, hes, ⟨startH, cnt, vkabI128OfInt area2, vkceIntSign area2, 0⟩)
  | fuel + 1, cur, vis, hes, cnt, area2 =>
    if vis.getD cur true then
      (vis, hes, ⟨startH, cnt, vkabI128OfInt area2, vkceIntSign area2, 0⟩)
    else
      let vis1 := vis.set cur true
      let he := hes.getD cur default
      let hes1 := hes.set cur { he with faceLoop := loopId }
      let area2' := area2 + vkceHeArea2Contrib segs he
      vkceTraceOneLoop segs loopId startH fuel he.next vis1 hes1 (cnt + 1) area2'

/-- Trace all closed face loops across `0 .. hes.length - 1`. -/
def vkceTraceAllLoops (segs : List VkceUvSegModel) (hes : List VkceUvHeModel)
    (loopCap : Nat) : Option (List VkceUvHeModel × List VkceUvLoopModel) :=
  let nHes := hes.length
  let rec go : Nat → Nat → List Bool → List VkceUvHeModel → List VkceUvLoopModel →
      Option (List VkceUvHeModel × List VkceUvLoopModel)
    | 0, _, _, curHes, loops => some (curHes, loops)
    | fuel + 1, h, vis, curHes, loops =>
      if vis.getD h true then go fuel (h + 1) vis curHes loops
      else if loops.length < loopCap then
        let (vis1, hes1, lp) :=
          vkceTraceOneLoop segs loops.length h nHes h vis curHes 0 0
        go fuel (h + 1) vis1 hes1 (loops ++ [lp])
      else none
  go nHes 0 (List.replicate nHes false) hes []

/-- Exact total result of `brep_vkce_arrange_uv_2d` (returning `(rc, verts, hes, loops)`). -/
def vkceArrangeUv2dEval (desc : VkceUvArrDescModel) (segs : List VkceUvSegModel)
    (vertCap : Nat) :
    Nat × List VkceUvPtModel × List VkceUvHeModel × List VkceUvLoopModel :=
  if desc.nSegs = 0 ∨ vkceMaxSegs < desc.nSegs ∨ desc.nSegs ≠ segs.length then
    (vkceErrDegenerate, [], [], [])
  else if desc.uPeriod < 0 ∨ vkceUvBound < desc.uPeriod then
    (vkceErrDegenerate, [], [], [])
  else if desc.heCap < 2 * desc.nSegs ∨ desc.loopCap = 0 then
    (vkceErrCapacity, [], [], [])
  else if !(segs.all fun s =>
      decide (vkceInUv s.u0) && decide (vkceInUv s.v0) &&
      decide (vkceInUv s.u1) && decide (vkceInUv s.v1) &&
      !(s.u0 == s.u1 && s.v0 == s.v1) &&
      (if decide (0 < desc.uPeriod) then
         decide (0 ≤ s.u0) && decide (s.u0 ≤ desc.uPeriod) &&
         decide (0 ≤ s.u1) && decide (s.u1 ≤ desc.uPeriod)
       else true)) then
    (vkceErrDegenerate, [], [], [])
  else
    let allNonCross :=
      (List.range desc.nSegs).all fun i =>
        (List.range desc.nSegs).all fun j =>
          if i < j then
            vkceSegsNoncrossingB (segs.getD i default) (segs.getD j default) desc.uPeriod
          else true
    if !allNonCross then
      (vkceErrIntersect, [], [], [])
    else
      match vkceBuildInitHes segs desc.uPeriod vertCap with
      | none => (vkceErrCapacity, [], [], [])
      | some (verts, hes0) =>
        match vkceLinkAllVerts segs hes0 verts.length with
        | none => (vkceErrIntersect, verts, hes0, [])
        | some hes1 =>
          match vkceTraceAllLoops segs hes1 desc.loopCap with
          | none => (vkceErrCapacity, verts, hes1, [])
          | some (hes2, loops) => (vkceOk, verts, hes2, loops)

/-- Exact closed-ring slice model (16 bytes). -/
structure VkceUvRingSpanModel where
  start : Nat
  count : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Point `(qu, qv)` on closed segment `(au, av) -- (bu, bv)`. -/
def vkcePtOnClosedSegB (au av bu bv qu qv : Int) : Bool :=
  let o := vkceCmpMul128 (bu - au) (qv - av) (bv - av) (qu - au)
  let minU := if bu < au then bu else au
  let maxU := if bu < au then au else bu
  let minV := if bv < av then bv else av
  let maxV := if bv < av then av else bv
  o == 0 && decide (minU ≤ qu) && decide (qu ≤ maxU) &&
    decide (minV ≤ qv) && decide (qv ≤ maxV)

/-- Single edge winding delta (`+1` upward left, `-1` downward right, `0` otherwise). -/
def vkceEdgeWindDelta (au av bu bv qu qv : Int) : Int :=
  let o := vkceCmpMul128 (bu - au) (qv - av) (bv - av) (qu - au)
  if av ≤ qv then
    if qv < bv ∧ 0 < o then 1 else 0
  else
    if bv ≤ qv ∧ o < 0 then -1 else 0

/-- Exact winding evaluation over a single closed ring `ring` (returning `none` on boundary). -/
def vkceRingWindEval (pts : List VkceUvPtModel) (r : VkceUvRingSpanModel)
    (q : VkceUvPtModel) : Option Int :=
  let rec go : Nat → Nat → Int → Option Int
    | 0, _, w => some w
    | fuel + 1, k, w =>
      let nxt := if k + 1 = r.count then 0 else k + 1
      let a := pts.getD (r.start + k) default
      let b := pts.getD (r.start + nxt) default
      if vkcePtOnClosedSegB a.u a.v b.u b.v q.u q.v then none
      else go fuel (k + 1) (w + vkceEdgeWindDelta a.u a.v b.u b.v q.u q.v)
  go r.count 0 0

/-- Exact winding evaluation across all rings (`none` iff on any ring boundary). -/
def vkceMultiRingWindEval (pts : List VkceUvPtModel) (rings : List VkceUvRingSpanModel)
    (q : VkceUvPtModel) : Option Int :=
  rings.foldlM (fun acc r =>
    match vkceRingWindEval pts r q with
    | none => none
    | some dw => some (acc + dw)) 0

/-- Validity predicate for `brep_vkce_uv_point_winding`. -/
def VkceUvWindInputValid (pts : List VkceUvPtModel) (rings : List VkceUvRingSpanModel)
    (q : VkceUvPtModel) : Prop :=
  1 ≤ rings.length ∧ rings.length ≤ vkceMaxRings ∧
  vkceInUv q.u ∧ vkceInUv q.v ∧
  (∀ r ∈ rings, 3 ≤ r.count ∧ r.start + r.count ≤ pts.length ∧
    r.start + r.count ≤ vkceMaxPolyPts ∧
    ∀ k < r.count,
      let p := pts.getD (r.start + k) default
      vkceInUv p.u ∧ vkceInUv p.v)

/-- Exact classification return pair `(rc, winding)` for `brep_vkce_uv_point_winding`. -/
def vkceUvPointWindingRes (pts : List VkceUvPtModel) (rings : List VkceUvRingSpanModel)
    (q : VkceUvPtModel) : Nat × Int :=
  match vkceMultiRingWindEval pts rings q with
  | none => (vkceWindOnBoundary, 0)
  | some w => (if w ≠ 0 then vkceWindInside else vkceWindOutside, w)

/-! ## 3. Layer 2: Exact 5-Surface SSI Monotone Chain & Cubic Bezier Certifier -/

/-- Exact 64-byte 3D+UV rational curve sample model. -/
structure VkceSsiSampleModel where
  xQ  : Int
  yQ  : Int
  zQ  : Int
  q   : Nat
  u   : Int
  v   : Int
  t   : Int
  pad : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact 80-byte SSI certifier configuration model. -/
structure VkceSsiCertCfgModel where
  nPts         : Nat
  tolANum      : Nat
  tolADen      : Nat
  tolBNum      : Nat
  tolBDen      : Nat
  maxStepSq    : Nat
  hasEndpoints : Nat
  hasBezier    : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact 64-byte SSI certifier output model. -/
structure VkceSsiCertOutModel where
  minX        : Int
  minY        : Int
  minZ        : Int
  maxX        : Int
  maxY        : Int
  maxZ        : Int
  nChecked    : Nat
  bezEnclosed : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Convert `VkceSsiSampleModel` to `VkcbCurveSampleModel` to reuse `VKernelCurvedBool` math! -/
def vkceSampleToVkcb (pt : VkceSsiSampleModel) : VkcbCurveSampleModel :=
  ⟨pt.xQ, pt.yQ, pt.zQ, pt.q⟩

/-- Exact rational equality of two 3D sample points `(x0/q0, y0/q0, z0/q0) == (x1/q1, ...)` . -/
def VkceRatPtEq (a b : VkceSsiSampleModel) : Prop :=
  a.xQ * (b.q : Int) = b.xQ * (a.q : Int) ∧
  a.yQ * (b.q : Int) = b.yQ * (a.q : Int) ∧
  a.zQ * (b.q : Int) = b.zQ * (a.q : Int)

/-- Exact rational squared step chord check `0 < ||p1 - p0||^2 <= maxStepSq`. -/
def VkceStepChordOk (p0 p1 : VkceSsiSampleModel) (maxStepSq : Nat) : Prop :=
  let dx := p1.xQ * (p0.q : Int) - p0.xQ * (p1.q : Int)
  let dy := p1.yQ * (p0.q : Int) - p0.yQ * (p1.q : Int)
  let dz := p1.zQ * (p0.q : Int) - p0.zQ * (p1.q : Int)
  let d2 := (dx * dx + dy * dy + dz * dz).toNat
  let qq := p1.q * p0.q
  0 < d2 ∧ d2 ≤ maxStepSq * (qq * qq)

/-- Integer floor/ceil AABB over a non-empty list of rational 3D samples. -/
def vkceSamplesAabb (pts : List VkceSsiSampleModel) : Int × Int × Int × Int × Int × Int :=
  match pts with
  | [] => (0, 0, 0, 0, 0, 0)
  | p0 :: rest =>
    let init :=
      (vkceFloorDiv p0.xQ p0.q, vkceFloorDiv p0.yQ p0.q, vkceFloorDiv p0.zQ p0.q,
       vkceCeilDiv p0.xQ p0.q, vkceCeilDiv p0.yQ p0.q, vkceCeilDiv p0.zQ p0.q)
    rest.foldl (fun (mnX, mnY, mnZ, mxX, mxY, mxZ) p =>
      let fx := vkceFloorDiv p.xQ p.q
      let fy := vkceFloorDiv p.yQ p.q
      let fz := vkceFloorDiv p.zQ p.q
      let cx := vkceCeilDiv p.xQ p.q
      let cy := vkceCeilDiv p.yQ p.q
      let cz := vkceCeilDiv p.zQ p.q
      (if fx < mnX then fx else mnX,
       if fy < mnY then fy else mnY,
       if fz < mnZ then fz else mnZ,
       if mxX < cx then cx else mxX,
       if mxY < cy then cy else mxY,
       if mxZ < cz then cz else mxZ)) init

/-- Exact `CReal³` embedding of a rational `VkceSsiSampleModel`. -/
noncomputable def vkceSampleReal (pt : VkceSsiSampleModel) : Pt3 :=
  vkcbRatPt3Real pt.xQ pt.yQ pt.zQ pt.q

/-- Exact `CReal³` cubic Bezier curve `B(t) = Σ_{j=0}^3 B_{3,j}(t) P_j`. -/
noncomputable def vkceCubicBezierReal (p0 p1 p2 p3 : Pt3) (t : CReal) : Pt3 :=
  let s := (1 : CReal) - t
  let b0 := s * s * s
  let b1 := (3 : CReal) * s * s * t
  let b2 := (3 : CReal) * s * t * t
  let b3 := t * t * t
  ( b0 * p0.1 + b1 * p1.1 + b2 * p2.1 + b3 * p3.1
  , b0 * p0.2.1 + b1 * p1.2.1 + b2 * p2.2.1 + b3 * p3.2.1
  , b0 * p0.2.2 + b1 * p1.2.2 + b2 * p2.2.2 + b3 * p3.2.2 )

/-- Exact `CReal³` AABB containment predicate. -/
noncomputable def vkcePtInAabbReal (minX minY minZ maxX maxY maxZ : Int) (p : Pt3) : Prop :=
  CReal.ofRat (minX : Rat) ≤ p.1 ∧ p.1 ≤ CReal.ofRat (maxX : Rat) ∧
  CReal.ofRat (minY : Rat) ≤ p.2.1 ∧ p.2.1 ≤ CReal.ofRat (maxY : Rat) ∧
  CReal.ofRat (minZ : Rat) ≤ p.2.2 ∧ p.2.2 ≤ CReal.ofRat (maxZ : Rat)

/-- Exact biconditional validity predicate for `brep_vkce_certify_ssi_monotone_chain`. -/
def VkceSsiChainCertOk (sa sb : VkabSurfModel) (pts : List VkceSsiSampleModel)
    (cfg : VkceSsiCertCfgModel) (eps : List VkceSsiSampleModel)
    (bz : List VkceSsiSampleModel) : Prop :=
  2 ≤ cfg.nPts ∧ cfg.nPts ≤ vkceMaxSamples ∧ cfg.nPts = pts.length ∧
  cfg.tolANum ≤ vkceMaxTol ∧ 1 ≤ cfg.tolADen ∧ cfg.tolADen ≤ vkceMaxTol ∧
  cfg.tolBNum ≤ vkceMaxTol ∧ 1 ≤ cfg.tolBDen ∧ cfg.tolBDen ≤ vkceMaxTol ∧
  1 ≤ cfg.maxStepSq ∧ cfg.maxStepSq ≤ vkceMaxStepSq ∧
  cfg.hasEndpoints ≤ 1 ∧ cfg.hasBezier ≤ 1 ∧
  VkabSurfValid sa ∧ VkabSurfValid sb ∧
  (∀ k, (hk : k < pts.length) →
    vkceInUv pts[k].u ∧ vkceInUv pts[k].v ∧ vkceInUv pts[k].t ∧
    VkcbSurfTolOkQ sa (vkceSampleToVkcb pts[k]) cfg.tolANum cfg.tolADen ∧
    VkcbSurfTolOkQ sb (vkceSampleToVkcb pts[k]) cfg.tolBNum cfg.tolBDen) ∧
  (∀ k, (hk : k + 1 < pts.length) →
    pts[k].t < pts[k + 1].t ∧ VkceStepChordOk pts[k] pts[k + 1] cfg.maxStepSq) ∧
  (cfg.hasEndpoints = 1 →
    2 ≤ eps.length ∧
    1 ≤ eps[0]!.q ∧ eps[0]!.q ≤ vkceCurveMaxQ ∧
    1 ≤ eps[1]!.q ∧ eps[1]!.q ≤ vkceCurveMaxQ ∧
    vkceInScaledQ eps[0]!.q eps[0]!.xQ ∧ vkceInScaledQ eps[0]!.q eps[0]!.yQ ∧
    vkceInScaledQ eps[0]!.q eps[0]!.zQ ∧
    vkceInScaledQ eps[1]!.q eps[1]!.xQ ∧ vkceInScaledQ eps[1]!.q eps[1]!.yQ ∧
    vkceInScaledQ eps[1]!.q eps[1]!.zQ ∧
    VkceRatPtEq pts[0]! eps[0]! ∧ VkceRatPtEq pts[pts.length - 1]! eps[1]!) ∧
  (cfg.hasBezier = 1 →
    4 ≤ bz.length ∧
    (∀ j < 4,
      let c := bz.getD j default
      1 ≤ c.q ∧ c.q ≤ vkceCurveMaxQ ∧
      vkceInScaledQ c.q c.xQ ∧ vkceInScaledQ c.q c.yQ ∧ vkceInScaledQ c.q c.zQ) ∧
    VkceRatPtEq pts[0]! bz[0]! ∧ VkceRatPtEq pts[pts.length - 1]! bz[3]! ∧
    let (sMnX, sMnY, sMnZ, sMxX, sMxY, sMxZ) := vkceSamplesAabb pts
    let (bMnX, bMnY, bMnZ, bMxX, bMxY, bMxZ) := vkceSamplesAabb (bz.take 4)
    bMnX ≤ sMnX ∧ sMxX ≤ bMxX ∧ bMnY ≤ sMnY ∧ sMxY ≤ bMxY ∧ bMnZ ≤ sMnZ ∧ sMxZ ≤ bMxZ)

/-- Exact certified output produced on success by `brep_vkce_certify_ssi_monotone_chain`. -/
def vkceSsiChainCertOut (pts : List VkceSsiSampleModel) (cfg : VkceSsiCertCfgModel)
    (bz : List VkceSsiSampleModel) : VkceSsiCertOutModel :=
  let (mnX, mnY, mnZ, mxX, mxY, mxZ) :=
    if cfg.hasBezier = 1 then vkceSamplesAabb (bz.take 4) else vkceSamplesAabb pts
  ⟨mnX, mnY, mnZ, mxX, mxY, mxZ, pts.length, cfg.hasBezier⟩

/-! ## 4. Layer 3: Exact 128-Bit Gauss-Divergence Quadrature & Multi-Shell Merger -/

/-- Exact 80-byte oriented 3D triangle with chord-deviation bound. -/
structure VkceTri3Model where
  x0       : Int
  y0       : Int
  z0       : Int
  x1       : Int
  y1       : Int
  z1       : Int
  x2       : Int
  y2       : Int
  z2       : Int
  epsChord : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact 128-byte volume/area accumulator model. -/
structure VkceVolAreaAccModel where
  vol6    : VkabI128Model
  vol6Lo  : VkabI128Model
  vol6Hi  : VkabI128Model
  area2Sq : VkabI128Model
  area2Lo : VkabI128Model
  area2Hi : VkabI128Model
  vol6Err : VkabI128Model
  nTris   : Nat
  pad     : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Triangle coordinate & chord-bound validity. -/
def VkceTri3Valid (t : VkceTri3Model) : Prop :=
  vkceInCoord t.x0 ∧ vkceInCoord t.y0 ∧ vkceInCoord t.z0 ∧
  vkceInCoord t.x1 ∧ vkceInCoord t.y1 ∧ vkceInCoord t.z1 ∧
  vkceInCoord t.x2 ∧ vkceInCoord t.y2 ∧ vkceInCoord t.z2 ∧
  t.epsChord ≤ vkceCoordBound.toNat

/-- Exact signed 3x3 determinant `det(v0, v1, v2) = v0 · (v1 × v2) = 6 * Vol_signed(0,v0,v1,v2)`. -/
def vkceTriDet (t : VkceTri3Model) : Int :=
  t.x0 * (t.y1 * t.z2 - t.z1 * t.y2) +
  t.y0 * (t.z1 * t.x2 - t.x1 * t.z2) +
  t.z0 * (t.x1 * t.y2 - t.y1 * t.x2)

/-- Exact squared doubled area `||(v1 - v0) × (v2 - v0)||^2 = 4 * Area(T)^2`. -/
def vkceTriNormSq (t : VkceTri3Model) : Nat :=
  let ax := t.x1 - t.x0; let ay := t.y1 - t.y0; let az := t.z1 - t.z0
  let bx := t.x2 - t.x0; let by_ := t.y2 - t.y0; let bz := t.z2 - t.z0
  let nx := ay * bz - az * by_
  let ny := az * bx - ax * bz
  let nz := ax * by_ - ay * bx
  (nx * nx + ny * ny + nz * nz).toNat

/-- Exact `floor(||n||)` via `vkceIsqrt64`. -/
def vkceTriArea2Lo (t : VkceTri3Model) : Nat :=
  vkceIsqrt64 (vkceTriNormSq t)

/-- Exact `ceil(||n||)` from `vkceIsqrt64`. -/
def vkceTriArea2Ceil (t : VkceTri3Model) : Nat :=
  let nsq := vkceTriNormSq t
  let s := vkceIsqrt64 nsq
  if s * s < nsq then s + 1 else s

/-- Exact certified volume error contribution `3 * eps_chord * ceil(||n||)` (in `6 * V` units). -/
def vkceTriVol6Err (t : VkceTri3Model) : Nat :=
  3 * t.epsChord * vkceTriArea2Ceil t

/-- Exact certified upper area contribution `ceil(||n||) + 2 * eps_chord * L1(a, b)`. -/
def vkceTriArea2Hi (t : VkceTri3Model) : Nat :=
  let l1 :=
    (t.x1 - t.x0).natAbs + (t.y1 - t.y0).natAbs + (t.z1 - t.z0).natAbs +
    (t.x2 - t.x0).natAbs + (t.y2 - t.y0).natAbs + (t.z2 - t.z0).natAbs
  vkceTriArea2Ceil t + 2 * t.epsChord * l1

/-- Exact pure accumulator update over a list of triangles. -/
noncomputable def vkceAccPolyVolArea (init : VkceVolAreaAccModel) (tris : List VkceTri3Model)
    (resetAcc : Nat) : VkceVolAreaAccModel :=
  let baseV6 := if resetAcc = 1 then 0 else vkabI128Val init.vol6
  let baseErr := if resetAcc = 1 then 0 else vkabI128Val init.vol6Err
  let baseSq := if resetAcc = 1 then 0 else vkabI128Val init.area2Sq
  let baseLo := if resetAcc = 1 then 0 else vkabI128Val init.area2Lo
  let baseHi := if resetAcc = 1 then 0 else vkabI128Val init.area2Hi
  let baseN := if resetAcc = 1 then 0 else init.nTris
  let v6 := tris.foldl (fun a t => a + vkceTriDet t) baseV6
  let err := tris.foldl (fun a t => a + (vkceTriVol6Err t : Int)) baseErr
  let sq := tris.foldl (fun a t => a + (vkceTriNormSq t : Int)) baseSq
  let lo := tris.foldl (fun a t => a + (vkceTriArea2Lo t : Int)) baseLo
  let hi := tris.foldl (fun a t => a + (vkceTriArea2Hi t : Int)) baseHi
  { vol6 := vkabI128OfInt v6
    vol6Lo := vkabI128OfInt (v6 - err)
    vol6Hi := vkabI128OfInt (v6 + err)
    area2Sq := vkabI128OfInt sq
    area2Lo := vkabI128OfInt lo
    area2Hi := vkabI128OfInt hi
    vol6Err := vkabI128OfInt err
    nTris := baseN + tris.length
    pad := if resetAcc = 1 then 0 else init.pad }

/-- Existing accumulator validity when `resetAcc = 0`. -/
def VkceAccInRange (acc : VkceVolAreaAccModel) : Prop :=
  -vkceShellHiMax ≤ acc.vol6.hi ∧ acc.vol6.hi ≤ vkceShellHiMax ∧
  0 ≤ acc.vol6Err.hi ∧ acc.vol6Err.hi ≤ vkceShellHiMax ∧
  0 ≤ acc.area2Sq.hi ∧ acc.area2Sq.hi ≤ vkceShellHiMax ∧
  0 ≤ acc.area2Lo.hi ∧ acc.area2Lo.hi ≤ vkceShellHiMax ∧
  0 ≤ acc.area2Hi.hi ∧ acc.area2Hi.hi ≤ vkceShellHiMax

/-- Exact 128-byte per-shell volume/area & AABB descriptor model. -/
structure VkceShellDescModel where
  vol6     : VkabI128Model
  vol6Err  : VkabI128Model
  area2Lo  : VkabI128Model
  area2Hi  : VkabI128Model
  minX     : Int
  minY     : Int
  minZ     : Int
  maxX     : Int
  maxY     : Int
  maxZ     : Int
  isCavity : Nat
  pad      : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact 144-byte merged multi-shell solid output model. -/
structure VkceMergedSolidModel where
  totalVol6    : VkabI128Model
  totalVol6Lo  : VkabI128Model
  totalVol6Hi  : VkabI128Model
  totalArea2Lo : VkabI128Model
  totalArea2Hi : VkabI128Model
  minX         : Int
  minY         : Int
  minZ         : Int
  maxX         : Int
  maxY         : Int
  maxZ         : Int
  nOuter       : Nat
  nCavity      : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Single shell basic range validity (returns `ERR_DEGENERATE` if violated). -/
def VkceShellRangeValid (sh : VkceShellDescModel) : Prop :=
  sh.isCavity ≤ 1 ∧
  -vkceShellHiMax ≤ sh.vol6.hi ∧ sh.vol6.hi ≤ vkceShellHiMax ∧
  0 ≤ sh.vol6Err.hi ∧ sh.vol6Err.hi ≤ vkceShellHiMax ∧
  0 ≤ sh.area2Lo.hi ∧ sh.area2Lo.hi ≤ vkceShellHiMax ∧
  0 ≤ sh.area2Hi.hi ∧ sh.area2Hi.hi ≤ vkceShellHiMax ∧
  vkabI128Val sh.area2Lo ≤ vkabI128Val sh.area2Hi ∧
  vkceInUv sh.minX ∧ vkceInUv sh.minY ∧ vkceInUv sh.minZ ∧
  vkceInUv sh.maxX ∧ vkceInUv sh.maxY ∧ vkceInUv sh.maxZ ∧
  sh.minX ≤ sh.maxX ∧ sh.minY ≤ sh.maxY ∧ sh.minZ ≤ sh.maxZ

/-- Pure multi-shell merge result `(rc, out)` matching `brep_vkce_merge_shell_vol_bounds`. -/
def vkceMergeShellsEval (shells : List VkceShellDescModel) : Nat × VkceMergedSolidModel :=
  if shells.isEmpty ∨ vkceMaxShells < shells.length then
    (vkceErrDegenerate, default)
  else
    let rec pass1 (v6 err al ah mnX mnY mnZ mxX mxY mxZ : Int) (nOut nCav : Nat) :
        List VkceShellDescModel →
        Nat × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Nat × Nat
      | [] => (vkceOk, v6, err, al, ah, mnX, mnY, mnZ, mxX, mxY, mxZ, nOut, nCav)
      | sh :: rest =>
        if !(decide (sh.isCavity ≤ 1) &&
             decide (-vkceShellHiMax ≤ sh.vol6.hi) && decide (sh.vol6.hi ≤ vkceShellHiMax) &&
             decide (0 ≤ sh.vol6Err.hi) && decide (sh.vol6Err.hi ≤ vkceShellHiMax) &&
             decide (0 ≤ sh.area2Lo.hi) && decide (sh.area2Lo.hi ≤ vkceShellHiMax) &&
             decide (0 ≤ sh.area2Hi.hi) && decide (sh.area2Hi.hi ≤ vkceShellHiMax) &&
             decide (vkabI128Val sh.area2Lo ≤ vkabI128Val sh.area2Hi) &&
             decide (vkceInUv sh.minX) && decide (vkceInUv sh.minY) &&
             decide (vkceInUv sh.minZ) && decide (vkceInUv sh.maxX) &&
             decide (vkceInUv sh.maxY) && decide (vkceInUv sh.maxZ) &&
             decide (sh.minX ≤ sh.maxX) && decide (sh.minY ≤ sh.maxY) &&
             decide (sh.minZ ≤ sh.maxZ)) then
          (vkceErrDegenerate, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
        else if sh.isCavity = 0 then
          if vkabI128Val sh.vol6 ≤ 0 then
            (vkceErrCertFail, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
          else
            let mnX' := if nOut = 0 then sh.minX else if sh.minX < mnX then sh.minX else mnX
            let mnY' := if nOut = 0 then sh.minY else if sh.minY < mnY then sh.minY else mnY
            let mnZ' := if nOut = 0 then sh.minZ else if sh.minZ < mnZ then sh.minZ else mnZ
            let mxX' := if nOut = 0 then sh.maxX else if mxX < sh.maxX then sh.maxX else mxX
            let mxY' := if nOut = 0 then sh.maxY else if mxY < sh.maxY then sh.maxY else mxY
            let mxZ' := if nOut = 0 then sh.maxZ else if mxZ < sh.maxZ then sh.maxZ else mxZ
            pass1 (v6 + vkabI128Val sh.vol6) (err + vkabI128Val sh.vol6Err)
              (al + vkabI128Val sh.area2Lo) (ah + vkabI128Val sh.area2Hi)
              mnX' mnY' mnZ' mxX' mxY' mxZ' (nOut + 1) nCav rest
        else
          if 0 ≤ vkabI128Val sh.vol6 then
            (vkceErrCertFail, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
          else
            pass1 (v6 + vkabI128Val sh.vol6) (err + vkabI128Val sh.vol6Err)
              (al + vkabI128Val sh.area2Lo) (ah + vkabI128Val sh.area2Hi)
              mnX mnY mnZ mxX mxY mxZ nOut (nCav + 1) rest
    let (rc1, v6, err, al, ah, mnX, mnY, mnZ, mxX, mxY, mxZ, nOut, nCav) :=
      pass1 0 0 0 0 0 0 0 0 0 0 0 0 shells
    if rc1 ≠ vkceOk then (rc1, default)
    else if nOut = 0 ∨ v6 ≤ 0 then (vkceErrCertFail, default)
    else
      let cavsOk := shells.all fun sh =>
        if sh.isCavity = 1 then
          decide (mnX ≤ sh.minX) && decide (sh.maxX ≤ mxX) &&
          decide (mnY ≤ sh.minY) && decide (sh.maxY ≤ mxY) &&
          decide (mnZ ≤ sh.minZ) && decide (sh.maxZ ≤ mxZ)
        else true
      if !cavsOk then (vkceErrCertFail, default)
      else
        (vkceOk,
         { totalVol6 := vkabI128OfInt v6
           totalVol6Lo := vkabI128OfInt (v6 - err)
           totalVol6Hi := vkabI128OfInt (v6 + err)
           totalArea2Lo := vkabI128OfInt al
           totalArea2Hi := vkabI128OfInt ah
           minX := mnX, minY := mnY, minZ := mnZ
           maxX := mxX, maxY := mxY, maxZ := mxZ
           nOuter := nOut, nCavity := nCav })

end

end LeanQbe.T.Examples.BRep.Ref
