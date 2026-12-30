/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.VKernelAnalyticBool

/-!
# Pure Mathematical Reference Model for Verified Thin-Wall Shelling, 3D Analytic Offset,
  2D Wire Offset, & Face Drafting (`BRep/Ref/ShellOffset.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems/lemmas, `0` C0/Src/Spec/Proof
imports, `100%` `@[expose]`, all `CReal`/`Rat` value defs `noncomputable def`, all public decls
prefixed `shoff*` / `Shoff*`) backing `NativeBRepShellOffset`:
1. Exact analytic 3D surface constant-distance offset (`shoffOffsetSurf`) across ALL 5 surface
   kinds (`Plane`, `Cylinder`, `Cone`, `Sphere`, `Torus`) and exact `CReal³` unit-normal offset
   semantics.
2. Exact bottom-up CSG solid DAG offset (`shoffOffsetCsg`) with exact finite-slab adjustment.
3. Exact 2D closed CCW polygon & line+arc contour miter offset (`shoffOffsetWire2D`) with exact
   Cramer intersection, common positive denominator, strict edge non-inversion, and exact 128-bit
   positive signed doubled area.
4. Verified constant-thickness thin-wall box shelling (`shoffShellBox`) supporting `k ∈ {0, 1, 2}`
   open faces and optional stepped interlocking inner seam lip.
5. Exact parting-plane planar face drafting (`shoffDraftPlane`) and cylindrical boss/hole-to-cone
   drafting (`shoffDraftCylToCone`) with `CReal³` hinge incidence, draft slope, and frustum radii.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Overflow-Safe Bounds & Exact Integer Helpers -/

abbrev shoffSlabBound : Int := 281474976710656
abbrev shoffMiterBound : Int := 32768
abbrev shoffMaxCommonDen : Nat := 1048576
abbrev shoffMaxWireSegs : Nat := 256
abbrev shoffDraftBound : Int := 1024

/-- Exact slab coordinate bound `|v| ≤ 2^48`. -/
def shoffInSlab (v : Int) : Prop :=
  -shoffSlabBound ≤ v ∧ v ≤ shoffSlabBound

/-- Exact draft numerator/denominator bound `|v| ≤ 1024`. -/
def shoffInDraft (v : Int) : Prop :=
  -shoffDraftBound ≤ v ∧ v ≤ shoffDraftBound

/-- Exact signed truncation-toward-zero division by a positive `Nat` divisor. -/
def shoffSDivPos (v : Int) (d : Nat) : Int :=
  if v < 0 then -((v.natAbs / d : Nat) : Int) else ((v.natAbs / d : Nat) : Int)

/-- Exact integer square root via 20-step binary search matching `brep_shoff_isqrt_u64`. -/
def shoffIsqrtAux (n lo hi : Nat) : Nat → Nat
  | 0 => lo
  | fuel + 1 =>
    if lo + 1 < hi then
      let mid := (lo + hi) / 2
      if mid * mid ≤ n then shoffIsqrtAux n mid hi fuel
      else shoffIsqrtAux n lo mid fuel
    else lo

/-- Exact integer square root `floor(sqrt(n))` for `n < 2^32`. -/
def shoffIsqrt (n : Nat) : Nat :=
  if n = 0 then 0 else shoffIsqrtAux n 0 65536 20

/-- Exact 6-bit popcount of `mask < 64`. -/
def shoffPop6 (m : Nat) : Nat :=
  (m % 2) + ((m / 2) % 2) + ((m / 4) % 2) + ((m / 8) % 2) + ((m / 16) % 2) + ((m / 32) % 2)

/-- Exact 2D real point `CReal²`. -/
abbrev ShoffPt2 : Type := CReal × CReal

/-- Exact `CReal` coercion from `Int`. -/
noncomputable def shoffOfInt (v : Int) : CReal :=
  CReal.ofRat (v : Rat)

/-- Exact `CReal` coercion from `Nat`. -/
noncomputable def shoffOfNat (n : Nat) : CReal :=
  CReal.ofRat (n : Rat)

/-- Exact `CReal³` vector dot product. -/
noncomputable def shoffDot3 (a b : Pt3) : CReal :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

/-- Exact `CReal³` vector cross product. -/
noncomputable def shoffCross3 (a b : Pt3) : Pt3 :=
  ( a.2.1 * b.2.2 - a.2.2 * b.2.1
  , a.2.2 * b.1 - a.1 * b.2.2
  , a.1 * b.2.1 - a.2.1 * b.1 )

/-- Exact `CReal³` vector addition `a + t * b`. -/
noncomputable def shoffAddScaled3 (a : Pt3) (t : CReal) (b : Pt3) : Pt3 :=
  (a.1 + t * b.1, a.2.1 + t * b.2.1, a.2.2 + t * b.2.2)

/-- Exact `CReal³` squared norm `‖v‖²`. -/
noncomputable def shoffNormSq3 (v : Pt3) : CReal :=
  shoffDot3 v v

/-! ## 2. Export 1: Exact 3D Analytic Surface Constant-Distance Offset -/

/-- Exact offset surface produced by `brep_shoff_offset_analytic_surf` for `t = tNum / tDen`. -/
def shoffOffsetSurf (s : VkabSurfModel) (tNum : Int) (tDen : Nat) : VkabSurfModel :=
  if s.kind = vkabSurfPlane then
    let den := tDen * s.frameScale
    { s with
      cx := s.cx + shoffSDivPos (tNum * s.wx) den
      cy := s.cy + shoffSDivPos (tNum * s.wy) den
      cz := s.cz + shoffSDivPos (tNum * s.wz) den }
  else if s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere then
    { s with r1 := s.r1 + shoffSDivPos tNum tDen }
  else if s.kind = vkabSurfTorus then
    { s with r2 := s.r2 + shoffSDivPos tNum tDen }
  else
    let h := shoffIsqrt (s.r1.natAbs * s.r1.natAbs + s.r2.natAbs * s.r2.natAbs)
    let den := tDen * s.r1.natAbs * s.frameScale
    let num := -(tNum * (h : Int))
    { s with
      cx := s.cx + shoffSDivPos (num * s.wx) den
      cy := s.cy + shoffSDivPos (num * s.wy) den
      cz := s.cz + shoffSDivPos (num * s.wz) den }

/-- Exact domain & divisibility predicate for `brep_shoff_offset_analytic_surf`. -/
def ShoffOffsetSurfOk (s : VkabSurfModel) (tNum : Int) (tDen : Nat) : Prop :=
  VkabSurfValid s ∧ vkabInCoord tNum ∧ 1 ≤ tDen ∧ tDen ≤ vkabFrameScaleMax ∧
  if s.kind = vkabSurfPlane then
    let den := tDen * s.frameScale
    let dx := shoffSDivPos (tNum * s.wx) den
    let dy := shoffSDivPos (tNum * s.wy) den
    let dz := shoffSDivPos (tNum * s.wz) den
    dx * (den : Int) = tNum * s.wx ∧
    dy * (den : Int) = tNum * s.wy ∧
    dz * (den : Int) = tNum * s.wz ∧
    vkabInCoord (s.cx + dx) ∧ vkabInCoord (s.cy + dy) ∧ vkabInCoord (s.cz + dz)
  else if s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere then
    let dt := shoffSDivPos tNum tDen
    dt * (tDen : Int) = tNum ∧ 0 < s.r1 + dt ∧ s.r1 + dt ≤ vkabCoordBound
  else if s.kind = vkabSurfTorus then
    let dt := shoffSDivPos tNum tDen
    dt * (tDen : Int) = tNum ∧ 0 < s.r2 + dt ∧ s.r2 + dt < s.r1
  else
    let h2 := s.r1.natAbs * s.r1.natAbs + s.r2.natAbs * s.r2.natAbs
    let h := shoffIsqrt h2
    let den := tDen * s.r1.natAbs * s.frameScale
    let num := -(tNum * (h : Int))
    let dx := shoffSDivPos (num * s.wx) den
    let dy := shoffSDivPos (num * s.wy) den
    let dz := shoffSDivPos (num * s.wz) den
    h * h = h2 ∧ 0 < h ∧
    dx * (den : Int) = num * s.wx ∧
    dy * (den : Int) = num * s.wy ∧
    dz * (den : Int) = num * s.wz ∧
    vkabInCoord (s.cx + dx) ∧ vkabInCoord (s.cy + dy) ∧ vkabInCoord (s.cz + dz)

/-- Unit outward normal predicate `ShoffUnitNormal s p n` in `CReal³` for all 5 analytic surfaces.
On `Plane`, `n = W / s`; on `Cylinder`, radial outward; on `Sphere`, radial outward; on `Cone`
(positive nappe `lz > 0`), outward perpendicular to generator; on `Torus`, outward from spine
circle of radius `R = r1` at tube radius `r = r2`. -/
noncomputable def ShoffUnitNormal (s : VkabSurfModel) (p n : Pt3) : Prop :=
  let sc := shoffOfNat s.frameScale
  let invSc := sc⁻¹
  let u : Pt3 := (invSc * shoffOfInt s.ux, invSc * shoffOfInt s.uy, invSc * shoffOfInt s.uz)
  let v : Pt3 := (invSc * shoffOfInt s.vx, invSc * shoffOfInt s.vy, invSc * shoffOfInt s.vz)
  let w : Pt3 := (invSc * shoffOfInt s.wx, invSc * shoffOfInt s.wy, invSc * shoffOfInt s.wz)
  let d : Pt3 := (p.1 - shoffOfInt s.cx, p.2.1 - shoffOfInt s.cy, p.2.2 - shoffOfInt s.cz)
  let x := shoffDot3 d u
  let y := shoffDot3 d v
  let z := shoffDot3 d w
  shoffNormSq3 n = (1 : CReal) ∧
  if s.kind = vkabSurfPlane then
    n = w
  else if s.kind = vkabSurfCylinder then
    let r1 := shoffOfInt s.r1
    shoffDot3 n u * r1 = x ∧ shoffDot3 n v * r1 = y ∧ shoffDot3 n w = (0 : CReal)
  else if s.kind = vkabSurfSphere then
    let r1 := shoffOfInt s.r1
    shoffDot3 n u * r1 = x ∧ shoffDot3 n v * r1 = y ∧ shoffDot3 n w * r1 = z
  else if s.kind = vkabSurfCone then
    let r1 := shoffOfInt s.r1
    let r2 := shoffOfInt s.r2
    let h := shoffOfNat (shoffIsqrt (s.r1.natAbs * s.r1.natAbs + s.r2.natAbs * s.r2.natAbs))
    (0 : CReal) < z ∧
    shoffDot3 n u * (r1 * h * z) = r2 * r2 * x ∧
    shoffDot3 n v * (r1 * h * z) = r2 * r2 * y ∧
    shoffDot3 n w * h = -r1
  else
    let r1 := shoffOfInt s.r1
    let r2 := shoffOfInt s.r2
    ∃ rho : CReal, (0 : CReal) < rho ∧ rho * rho = x * x + y * y ∧
      (rho - r1) * (rho - r1) + z * z = r2 * r2 ∧
      shoffDot3 n u * (r2 * rho) = (rho - r1) * x ∧
      shoffDot3 n v * (r2 * rho) = (rho - r1) * y ∧
      shoffDot3 n w * r2 = z

/-! ## 3. Export 2: Exact Bottom-Up CSG Solid DAG Offset -/

/-- Exact offset CSG node adjusting axial slab bounds `[zLo, zHi]` by `± sc * t - shiftLz`. -/
def shoffOffsetCsgNode (inSurfs : List VkabSurfModel) (tNum : Int) (tDen : Nat)
    (nd : VkabCsgNodeModel) : VkabCsgNodeModel :=
  if nd.op = vkabCsgLeaf ∧ nd.hasSlab = 1 then
    let sIn := inSurfs.getD nd.leftIdx default
    let sOut := shoffOffsetSurf sIn tNum tDen
    let dtSc := shoffSDivPos (tNum * (sIn.frameScale : Int)) tDen
    let effDt := if nd.rightIdx = 0 then dtSc else -dtSc
    let shiftLz := (sOut.cx - sIn.cx) * sIn.wx + (sOut.cy - sIn.cy) * sIn.wy +
      (sOut.cz - sIn.cz) * sIn.wz
    { nd with
      zLo := nd.zLo - effDt - shiftLz
      zHi := nd.zHi + effDt - shiftLz }
  else nd

/-- Exact offset CSG solid descriptor produced by `brep_shoff_offset_csg_solid`. -/
def shoffOffsetCsg (sol : VkabSolidDescModel) (tNum : Int) (tDen : Nat) : VkabSolidDescModel :=
  { surfs := sol.surfs.map (fun s => shoffOffsetSurf s tNum tDen)
    nodes := sol.nodes.map (shoffOffsetCsgNode sol.surfs tNum tDen) }

/-- Exact per-node validity & slab non-collapse predicate for `brep_shoff_offset_csg_solid`. -/
def ShoffOffsetCsgNodeOk (inSurfs : List VkabSurfModel) (tNum : Int) (tDen i : Nat)
    (nd : VkabCsgNodeModel) : Prop :=
  VkabCsgNodeValid inSurfs.length i nd ∧
  (nd.op = vkabCsgLeaf → nd.hasSlab = 1 →
    let sIn := inSurfs.getD nd.leftIdx default
    let dtSc := shoffSDivPos (tNum * (sIn.frameScale : Int)) tDen
    let outNd := shoffOffsetCsgNode inSurfs tNum tDen nd
    shoffInSlab nd.zLo ∧ shoffInSlab nd.zHi ∧
    dtSc * (tDen : Int) = tNum * (sIn.frameScale : Int) ∧
    shoffInSlab outNd.zLo ∧ shoffInSlab outNd.zHi ∧ outNd.zLo < outNd.zHi)

/-- Exact total-correctness precondition for `brep_shoff_offset_csg_solid`. -/
def ShoffOffsetCsgOk (sol : VkabSolidDescModel) (tNum : Int) (tDen sCap nCap : Nat) : Prop :=
  vkabInCoord tNum ∧ 1 ≤ tDen ∧ tDen ≤ vkabFrameScaleMax ∧
  0 < sol.surfs.length ∧ sol.surfs.length ≤ vkabMaxCount ∧
  0 < sol.nodes.length ∧ sol.nodes.length ≤ vkabMaxNodes ∧
  sol.surfs.length ≤ sCap ∧ sol.nodes.length ≤ nCap ∧
  (∀ (i : Nat) (hi : i < sol.surfs.length), ShoffOffsetSurfOk (sol.surfs[i]'hi) tNum tDen) ∧
  (∀ (i : Nat) (hi : i < sol.nodes.length),
    ShoffOffsetCsgNodeOk sol.surfs tNum tDen i (sol.nodes[i]'hi))

/-! ## 4. Export 3: Exact 2D Closed Polygon & Line+Arc Miter Offset -/

/-- 48-byte 2D wire vertex + outgoing edge outward unit normal (`BrepShoffWireSeg2D`). -/
structure ShoffWireSeg2DModel where
  vx     : Int
  vy     : Int
  nx     : Int
  ny     : Int
  nScale : Nat
  arcR   : Int
  deriving DecidableEq, Repr, Inhabited

/-- 32-byte 2D rational offset vertex output (`BrepShoffWireOutPt`). -/
structure ShoffWireOutPtModel where
  xNum : Int
  yNum : Int
  den  : Nat
  arcR : Int
  deriving DecidableEq, Repr, Inhabited

/-- Full output model of `brep_shoff_offset_2d_wire_miter`. -/
structure ShoffWireOutModel where
  pts       : List ShoffWireOutPtModel
  commonDen : Nat
  area2     : VkabI128Model
  deriving DecidableEq, Repr, Inhabited

/-- Signed doubled area of the input 2D polygon `segs` (`Σ (x_i y_{i+1} - x_{i+1} y_i)`). -/
def shoffWireInArea2Aux (segs : List ShoffWireSeg2DModel) : Nat → Int → Int
  | 0, acc => acc
  | k + 1, acc =>
    let i := segs.length - (k + 1)
    let j := if i + 1 < segs.length then i + 1 else 0
    let si := segs.getD i default
    let sj := segs.getD j default
    shoffWireInArea2Aux segs k (acc + (si.vx * sj.vy - sj.vx * si.vy))

/-- Total input signed doubled area `2A_in`. -/
def shoffWireInArea2 (segs : List ShoffWireSeg2DModel) : Int :=
  shoffWireInArea2Aux segs segs.length 0

/-- Exact input validity predicate for `brep_shoff_wire_check_in`. -/
def ShoffWireInputValid (segs : List ShoffWireSeg2DModel) (tNum : Int) (tDen : Nat) : Prop :=
  3 ≤ segs.length ∧ segs.length ≤ shoffMaxWireSegs ∧
  vkabInCoord tNum ∧ 1 ≤ tDen ∧ tDen ≤ vkabFrameScaleMax ∧
  0 < shoffWireInArea2 segs ∧
  ∀ (i : Nat) (hi : i < segs.length),
    let s := segs[i]'hi
    let nxt := segs.getD (if i + 1 < segs.length then i + 1 else 0) default
    let dx := nxt.vx - s.vx
    let dy := nxt.vy - s.vy
    vkabInCoord s.vx ∧ vkabInCoord s.vy ∧
    vkabInFrame s.nx ∧ vkabInFrame s.ny ∧
    1 ≤ s.nScale ∧ s.nScale ≤ vkabFrameScaleMax ∧
    s.nx * s.nx + s.ny * s.ny = (s.nScale : Int) * (s.nScale : Int) ∧
    dx * s.nx + dy * s.ny = 0 ∧
    0 < s.nx * dy - s.ny * dx ∧
    0 ≤ s.arcR ∧ s.arcR ≤ vkabCoordBound ∧
    (0 < s.arcR →
      let dt := shoffSDivPos tNum tDen
      dt * (tDen : Int) = tNum ∧ 0 < s.arcR + dt ∧ s.arcR + dt ≤ vkabCoordBound)

/-- Exact shifted line RHS `tDen * (n · V) + nScale * tNum` for edge `s`. -/
def shoffLineRhs (s : ShoffWireSeg2DModel) (tNum : Int) (tDen : Nat) : Int :=
  (tDen : Int) * (s.nx * s.vx + s.ny * s.vy) + (s.nScale : Int) * tNum

/-- Reduced Cramer miter vertex `(rx, ry, rq, outArcR)` at corner `i` (`L_{i-1}' ∩ L_i'`). -/
def shoffWireMiterRaw (segs : List ShoffWireSeg2DModel) (tNum : Int) (tDen i : Nat) :
    ShoffWireOutPtModel :=
  let prev := if i = 0 then segs.length - 1 else i - 1
  let sp := segs.getD prev default
  let sc := segs.getD i default
  let d := sp.nx * sc.ny - sp.ny * sc.nx
  let rp := shoffLineRhs sp tNum tDen
  let rc := shoffLineRhs sc tNum tDen
  let nx0 := rp * sc.ny - sp.ny * rc
  let ny0 := sp.nx * rc - rp * sc.nx
  let nx1 := if d < 0 then -nx0 else nx0
  let ny1 := if d < 0 then -ny0 else ny0
  let qi := d.natAbs * tDen
  let g := Nat.gcd (Nat.gcd qi nx1.natAbs) ny1.natAbs
  let orad := if 0 < sc.arcR then sc.arcR + shoffSDivPos tNum tDen else 0
  if g = 0 then { xNum := 0, yNum := 0, den := 0, arcR := orad }
  else { xNum := shoffSDivPos nx1 g, yNum := shoffSDivPos ny1 g, den := qi / g, arcR := orad }

/-- Iterative LCM across reduced vertex denominators `rq_0..rq_{k-1}`. -/
def shoffWireLcmPrefix (segs : List ShoffWireSeg2DModel) (tNum : Int) (tDen : Nat) :
    Nat → Nat
  | 0 => 1
  | k + 1 =>
    let lPrev := shoffWireLcmPrefix segs tNum tDen k
    let rq := (shoffWireMiterRaw segs tNum tDen k).den
    let g := Nat.gcd lPrev rq
    if g = 0 then 0 else lPrev * (rq / g)

/-- Pass-1 success predicate: all adjacent normals non-parallel, all miters bounded by
`±32768`, and every prefix LCM `≤ 1048576`. -/
def ShoffWirePass1Ok (segs : List ShoffWireSeg2DModel) (tNum : Int) (tDen : Nat) : Prop :=
  ∀ (i : Nat) (_hi : i < segs.length),
    let prev := if i = 0 then segs.length - 1 else i - 1
    let sp := segs.getD prev default
    let sc := segs.getD i default
    let d := sp.nx * sc.ny - sp.ny * sc.nx
    let raw := shoffWireMiterRaw segs tNum tDen i
    let lim : Int := shoffMiterBound * (raw.den : Int)
    let lPrev := shoffWireLcmPrefix segs tNum tDen i
    let g := Nat.gcd lPrev raw.den
    d ≠ 0 ∧ -lim ≤ raw.xNum ∧ raw.xNum ≤ lim ∧ -lim ≤ raw.yNum ∧ raw.yNum ≤ lim ∧
    lPrev ≤ shoffMaxCommonDen / (raw.den / g)

/-- Common-denominator rescaled vertex `i`. -/
def shoffWireScaledPt (segs : List ShoffWireSeg2DModel) (tNum : Int) (tDen i : Nat) :
    ShoffWireOutPtModel :=
  let L := shoffWireLcmPrefix segs tNum tDen segs.length
  let raw := shoffWireMiterRaw segs tNum tDen i
  let mul := if raw.den = 0 then 0 else L / raw.den
  { xNum := raw.xNum * (mul : Int), yNum := raw.yNum * (mul : Int), den := L, arcR := raw.arcR }

/-- Exact rescaled vertex list of length `segs.length`. -/
def shoffWireScaledPts (segs : List ShoffWireSeg2DModel) (tNum : Int) (tDen : Nat) :
    List ShoffWireOutPtModel :=
  (List.range segs.length).map (shoffWireScaledPt segs tNum tDen)

/-- Exact mathematical signed doubled area `2A_out * L^2` of the rescaled polygon. -/
def shoffWireOutArea2Aux (pts : List ShoffWireOutPtModel) : Nat → Int → Int
  | 0, acc => acc
  | k + 1, acc =>
    let i := pts.length - (k + 1)
    let j := if i + 1 < pts.length then i + 1 else 0
    let pi := pts.getD i default
    let pj := pts.getD j default
    shoffWireOutArea2Aux pts k (acc + (pi.xNum * pj.yNum - pj.xNum * pi.yNum))

/-- Total exact integer `2A_out * L^2`. -/
def shoffWireOutArea2 (segs : List ShoffWireSeg2DModel) (tNum : Int) (tDen : Nat) : Int :=
  shoffWireOutArea2Aux (shoffWireScaledPts segs tNum tDen) segs.length 0

/-- Pass-2 success predicate: strict edge non-inversion on every edge + strictly positive area. -/
def ShoffWirePass2Ok (segs : List ShoffWireSeg2DModel) (tNum : Int) (tDen : Nat) : Prop :=
  0 < shoffWireOutArea2 segs tNum tDen ∧
  ∀ (i : Nat) (hi : i < segs.length),
    let j := if i + 1 < segs.length then i + 1 else 0
    let si := segs[i]'hi
    let sj := segs.getD j default
    let pi := shoffWireScaledPt segs tNum tDen i
    let pj := shoffWireScaledPt segs tNum tDen j
    0 < (pj.xNum - pi.xNum) * (sj.vx - si.vx) + (pj.yNum - pi.yNum) * (sj.vy - si.vy)

/-- Exact total output model of `brep_shoff_offset_2d_wire_miter`. -/
def shoffOffsetWire2D (segs : List ShoffWireSeg2DModel) (tNum : Int) (tDen : Nat) :
    ShoffWireOutModel :=
  { pts := shoffWireScaledPts segs tNum tDen
    commonDen := shoffWireLcmPrefix segs tNum tDen segs.length
    area2 := vkabI128OfInt (shoffWireOutArea2 segs tNum tDen) }

/-- Exact total-correctness precondition for `brep_shoff_offset_2d_wire_miter`. -/
def ShoffWireOffsetOk (segs : List ShoffWireSeg2DModel) (tNum : Int) (tDen ptsCap : Nat) : Prop :=
  ShoffWireInputValid segs tNum tDen ∧ segs.length ≤ ptsCap ∧
  ShoffWirePass1Ok segs tNum tDen ∧ ShoffWirePass2Ok segs tNum tDen

/-- Exact `CReal²` point represented by `p : ShoffWireOutPtModel`. -/
noncomputable def shoffWirePtReal (p : ShoffWireOutPtModel) : ShoffPt2 :=
  let invD := (shoffOfNat p.den)⁻¹
  (shoffOfInt p.xNum * invD, shoffOfInt p.yNum * invD)

/-- Exact `CReal` signed perpendicular distance from `q : ShoffPt2` to input edge `s`. -/
noncomputable def shoffEdgeSignedDistReal (s : ShoffWireSeg2DModel) (q : ShoffPt2) : CReal :=
  ((q.1 - shoffOfInt s.vx) * shoffOfInt s.nx + (q.2 - shoffOfInt s.vy) * shoffOfInt s.ny) *
    (shoffOfNat s.nScale)⁻¹

/-! ## 5. Export 4: Verified Constant-Thickness Thin-Wall Box Shelling -/

/-- 96-byte thin-wall box shelling input (`BrepShoffBoxShellIn`). -/
structure ShoffBoxShellInModel where
  xmin     : Int
  xmax     : Int
  ymin     : Int
  ymax     : Int
  zmin     : Int
  zmax     : Int
  wallT    : Int
  openMask : Nat
  lipH     : Int
  lipW     : Int
  deriving DecidableEq, Repr, Inhabited

/-- 128-byte thin-wall box shelling output (`BrepShoffBoxShellOut`). -/
structure ShoffBoxShellOutModel where
  inXmin     : Int
  inXmax     : Int
  inYmin     : Int
  inYmax     : Int
  inZmin     : Int
  inZmax     : Int
  lipXmin    : Int
  lipXmax    : Int
  lipYmin    : Int
  lipYmax    : Int
  lipZmin    : Int
  lipZmax    : Int
  volOuter   : Nat
  volInner   : Nat
  volShell   : Nat
  minWallClr : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact validity predicate for `brep_shoff_shell_box_wall_cavities`. -/
def ShoffBoxShellOk (inp : ShoffBoxShellInModel) : Prop :=
  vkabInCoord inp.xmin ∧ vkabInCoord inp.xmax ∧
  vkabInCoord inp.ymin ∧ vkabInCoord inp.ymax ∧
  vkabInCoord inp.zmin ∧ vkabInCoord inp.zmax ∧
  inp.xmin < inp.xmax ∧ inp.ymin < inp.ymax ∧ inp.zmin < inp.zmax ∧
  0 < inp.wallT ∧ inp.wallT ≤ vkabCoordBound ∧
  2 * inp.wallT < inp.xmax - inp.xmin ∧
  2 * inp.wallT < inp.ymax - inp.ymin ∧
  2 * inp.wallT < inp.zmax - inp.zmin ∧
  inp.openMask < 64 ∧ shoffPop6 inp.openMask ≤ 2 ∧
  0 ≤ inp.lipH ∧ 0 ≤ inp.lipW ∧
  (inp.lipH = 0 → inp.lipW = 0) ∧
  (0 < inp.lipH →
    inp.openMask = 32 ∧ inp.lipH < (inp.zmax - inp.zmin) - inp.wallT ∧
    0 < inp.lipW ∧ inp.lipW < inp.wallT)

/-- Exact thin-wall shell cavity, stepped lip, volume, and wall-clearance output model. -/
def shoffShellBox (inp : ShoffBoxShellInModel) : ShoffBoxShellOutModel :=
  let ix0 := if inp.openMask % 2 = 1 then inp.xmin else inp.xmin + inp.wallT
  let ix1 := if (inp.openMask / 2) % 2 = 1 then inp.xmax else inp.xmax - inp.wallT
  let iy0 := if (inp.openMask / 4) % 2 = 1 then inp.ymin else inp.ymin + inp.wallT
  let iy1 := if (inp.openMask / 8) % 2 = 1 then inp.ymax else inp.ymax - inp.wallT
  let iz0 := if (inp.openMask / 16) % 2 = 1 then inp.zmin else inp.zmin + inp.wallT
  let iz1 := if (inp.openMask / 32) % 2 = 1 then inp.zmax else inp.zmax - inp.wallT
  let lx0 := if 0 < inp.lipH then ix0 - inp.lipW else ix0
  let lx1 := if 0 < inp.lipH then ix1 + inp.lipW else ix1
  let ly0 := if 0 < inp.lipH then iy0 - inp.lipW else iy0
  let ly1 := if 0 < inp.lipH then iy1 + inp.lipW else iy1
  let lz0 := if 0 < inp.lipH then inp.zmax - inp.lipH else iz1
  let lz1 := if 0 < inp.lipH then inp.zmax else iz1
  let vo := (inp.xmax - inp.xmin).toNat * (inp.ymax - inp.ymin).toNat * (inp.zmax - inp.zmin).toNat
  let vm := (ix1 - ix0).toNat * (iy1 - iy0).toNat * (iz1 - iz0).toNat
  let vl := if 0 < inp.lipH then
      ((lx1 - lx0).toNat * (ly1 - ly0).toNat - (ix1 - ix0).toNat * (iy1 - iy0).toNat) *
        inp.lipH.toNat
    else 0
  let vi := vm + vl
  { inXmin := ix0, inXmax := ix1, inYmin := iy0, inYmax := iy1, inZmin := iz0, inZmax := iz1
    lipXmin := lx0, lipXmax := lx1, lipYmin := ly0, lipYmax := ly1, lipZmin := lz0, lipZmax := lz1
    volOuter := vo, volInner := vi, volShell := vo - vi
    minWallClr := (inp.wallT - inp.lipW).toNat }

/-! ## 6. Exports 5 & 6: Parting-Plane Planar & Cylindrical Boss/Hole Face Drafting -/

/-- 80-byte parting-plane & pull-direction draft specification (`BrepShoffDraftSpec`). -/
structure ShoffDraftSpecModel where
  partX : Int
  partY : Int
  partZ : Int
  pullX : Int
  pullY : Int
  pullZ : Int
  pullS : Nat
  dNum  : Int
  dDen  : Int
  deriving DecidableEq, Repr, Inhabited

/-- Exact validity predicate checked by `brep_shoff_check_draft_spec`. -/
def ShoffDraftSpecValid (dr : ShoffDraftSpecModel) : Prop :=
  vkabInCoord dr.partX ∧ vkabInCoord dr.partY ∧ vkabInCoord dr.partZ ∧
  vkabInFrame dr.pullX ∧ vkabInFrame dr.pullY ∧ vkabInFrame dr.pullZ ∧
  1 ≤ dr.pullS ∧ dr.pullS ≤ vkabFrameScaleMax ∧
  dr.pullX * dr.pullX + dr.pullY * dr.pullY + dr.pullZ * dr.pullZ =
    (dr.pullS : Int) * (dr.pullS : Int) ∧
  shoffInDraft dr.dNum ∧ dr.dNum ≠ 0 ∧ 1 ≤ dr.dDen ∧ dr.dDen ≤ shoffDraftBound

/-- Exact GCD factor reducing the drafted plane frame `(S_raw, U_raw, V_raw, W_raw)`. -/
def shoffDraftPlaneGcd (s : VkabSurfModel) (dr : ShoffDraftSpecModel) (h : Nat) : Nat :=
  let sc : Int := (s.frameScale : Int)
  let ps : Int := (dr.pullS : Int)
  let hi : Int := (h : Int)
  let ux := hi * (dr.pullY * s.wz - dr.pullZ * s.wy)
  let uy := hi * (dr.pullZ * s.wx - dr.pullX * s.wz)
  let uz := hi * (dr.pullX * s.wy - dr.pullY * s.wx)
  let vx := dr.dDen * sc * dr.pullX - dr.dNum * ps * s.wx
  let vy := dr.dDen * sc * dr.pullY - dr.dNum * ps * s.wy
  let vz := dr.dDen * sc * dr.pullZ - dr.dNum * ps * s.wz
  let wx := dr.dNum * sc * dr.pullX + dr.dDen * ps * s.wx
  let wy := dr.dNum * sc * dr.pullY + dr.dDen * ps * s.wy
  let wz := dr.dNum * sc * dr.pullZ + dr.dDen * ps * s.wz
  let g0 := h * dr.pullS * s.frameScale
  let g1 := Nat.gcd g0 ux.natAbs
  let g2 := Nat.gcd g1 uy.natAbs
  let g3 := Nat.gcd g2 uz.natAbs
  let g4 := Nat.gcd g3 vx.natAbs
  let g5 := Nat.gcd g4 vy.natAbs
  let g6 := Nat.gcd g5 vz.natAbs
  let g7 := Nat.gcd g6 wx.natAbs
  let g8 := Nat.gcd g7 wy.natAbs
  Nat.gcd g8 wz.natAbs

/-- Exact drafted plane surface produced by `brep_shoff_draft_plane_face`. -/
def shoffDraftPlane (s : VkabSurfModel) (dr : ShoffDraftSpecModel) : VkabSurfModel :=
  let h := shoffIsqrt (dr.dNum.natAbs * dr.dNum.natAbs + dr.dDen.natAbs * dr.dDen.natAbs)
  let sc : Int := (s.frameScale : Int)
  let ps : Int := (dr.pullS : Int)
  let ps2 : Nat := dr.pullS * dr.pullS
  let proj := (s.cx - dr.partX) * dr.pullX + (s.cy - dr.partY) * dr.pullY +
    (s.cz - dr.partZ) * dr.pullZ
  let hx := s.cx - shoffSDivPos (proj * dr.pullX) ps2
  let hy := s.cy - shoffSDivPos (proj * dr.pullY) ps2
  let hz := s.cz - shoffSDivPos (proj * dr.pullZ) ps2
  let hi : Int := (h : Int)
  let ux := hi * (dr.pullY * s.wz - dr.pullZ * s.wy)
  let uy := hi * (dr.pullZ * s.wx - dr.pullX * s.wz)
  let uz := hi * (dr.pullX * s.wy - dr.pullY * s.wx)
  let vx := dr.dDen * sc * dr.pullX - dr.dNum * ps * s.wx
  let vy := dr.dDen * sc * dr.pullY - dr.dNum * ps * s.wy
  let vz := dr.dDen * sc * dr.pullZ - dr.dNum * ps * s.wz
  let wx := dr.dNum * sc * dr.pullX + dr.dDen * ps * s.wx
  let wy := dr.dNum * sc * dr.pullY + dr.dDen * ps * s.wy
  let wz := dr.dNum * sc * dr.pullZ + dr.dDen * ps * s.wz
  let g := shoffDraftPlaneGcd s dr h
  { surfId := s.surfId
    kind := vkabSurfPlane
    frameScale := (h * dr.pullS * s.frameScale) / g
    cx := hx, cy := hy, cz := hz
    ux := shoffSDivPos ux g, uy := shoffSDivPos uy g, uz := shoffSDivPos uz g
    vx := shoffSDivPos vx g, vy := shoffSDivPos vy g, vz := shoffSDivPos vz g
    wx := shoffSDivPos wx g, wy := shoffSDivPos wy g, wz := shoffSDivPos wz g
    r1 := 0, r2 := 0 }

/-- Exact total-correctness precondition for `brep_shoff_draft_plane_face`. -/
def ShoffDraftPlaneOk (s : VkabSurfModel) (dr : ShoffDraftSpecModel) : Prop :=
  VkabSurfValid s ∧ s.kind = vkabSurfPlane ∧ ShoffDraftSpecValid dr ∧
  s.wx * dr.pullX + s.wy * dr.pullY + s.wz * dr.pullZ = 0 ∧
  let h2 := dr.dNum.natAbs * dr.dNum.natAbs + dr.dDen.natAbs * dr.dDen.natAbs
  let h := shoffIsqrt h2
  let ps2 : Nat := dr.pullS * dr.pullS
  let proj := (s.cx - dr.partX) * dr.pullX + (s.cy - dr.partY) * dr.pullY +
    (s.cz - dr.partZ) * dr.pullZ
  let qx := shoffSDivPos (proj * dr.pullX) ps2
  let qy := shoffSDivPos (proj * dr.pullY) ps2
  let qz := shoffSDivPos (proj * dr.pullZ) ps2
  let out := shoffDraftPlane s dr
  h * h = h2 ∧ 1 ≤ h ∧ h ≤ vkabFrameScaleMax ∧
  qx * (ps2 : Int) = proj * dr.pullX ∧
  qy * (ps2 : Int) = proj * dr.pullY ∧
  qz * (ps2 : Int) = proj * dr.pullZ ∧
  vkabInCoord out.cx ∧ vkabInCoord out.cy ∧ vkabInCoord out.cz ∧
  1 ≤ out.frameScale ∧ out.frameScale ≤ vkabFrameScaleMax

/-- 176-byte drafted cylinder-to-cone output (`BrepShoffDraftConeOut`). -/
structure ShoffDraftConeOutModel where
  cone    : VkabSurfModel
  cPartX  : Int
  cPartY  : Int
  cPartZ  : Int
  rBotNum : Int
  rTopNum : Int
  rDen    : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact drafted cone output produced by `brep_shoff_draft_cyl_to_cone`. -/
def shoffDraftCylToCone (s : VkabSurfModel) (dr : ShoffDraftSpecModel)
    (hBot hTop : Int) : ShoffDraftConeOutModel :=
  let sc2 : Nat := s.frameScale * s.frameScale
  let proj := (s.cx - dr.partX) * s.wx + (s.cy - dr.partY) * s.wy + (s.cz - dr.partZ) * s.wz
  let px := s.cx - shoffSDivPos (proj * s.wx) sc2
  let py := s.cy - shoffSDivPos (proj * s.wy) sc2
  let pz := s.cz - shoffSDivPos (proj * s.wz) sc2
  let sgn : Int := if 0 < dr.dNum then 1 else -1
  let absDn : Nat := dr.dNum.natAbs
  let numA := sgn * s.r1 * dr.dDen
  let denA := absDn * s.frameScale
  let cxC := px + shoffSDivPos (numA * s.wx) denA
  let cyC := py + shoffSDivPos (numA * s.wy) denA
  let czC := pz + shoffSDivPos (numA * s.wz) denA
  let (vxC, vyC, vzC, wxC, wyC, wzC) :=
    if 0 < dr.dNum then (-s.vx, -s.vy, -s.vz, -s.wx, -s.wy, -s.wz)
    else (s.vx, s.vy, s.vz, s.wx, s.wy, s.wz)
  { cone :=
      { surfId := s.surfId, kind := vkabSurfCone, frameScale := s.frameScale
        cx := cxC, cy := cyC, cz := czC
        ux := s.ux, uy := s.uy, uz := s.uz
        vx := vxC, vy := vyC, vz := vzC
        wx := wxC, wy := wyC, wz := wzC
        r1 := (absDn : Int), r2 := dr.dDen }
    cPartX := px, cPartY := py, cPartZ := pz
    rBotNum := s.r1 * dr.dDen - hBot * dr.dNum
    rTopNum := s.r1 * dr.dDen - hTop * dr.dNum
    rDen := dr.dDen.toNat }

/-- Exact total-correctness precondition for `brep_shoff_draft_cyl_to_cone`. -/
def ShoffDraftCylToConeOk (s : VkabSurfModel) (dr : ShoffDraftSpecModel)
    (hBot hTop : Int) : Prop :=
  VkabSurfValid s ∧ s.kind = vkabSurfCylinder ∧ ShoffDraftSpecValid dr ∧
  s.wx * dr.pullX + s.wy * dr.pullY + s.wz * dr.pullZ = (s.frameScale : Int) * (dr.pullS : Int) ∧
  vkabInCoord hBot ∧ vkabInCoord hTop ∧ hBot < hTop ∧
  let sc2 : Nat := s.frameScale * s.frameScale
  let proj := (s.cx - dr.partX) * s.wx + (s.cy - dr.partY) * s.wy + (s.cz - dr.partZ) * s.wz
  let qx := shoffSDivPos (proj * s.wx) sc2
  let qy := shoffSDivPos (proj * s.wy) sc2
  let qz := shoffSDivPos (proj * s.wz) sc2
  let sgn : Int := if 0 < dr.dNum then 1 else -1
  let absDn : Nat := dr.dNum.natAbs
  let numA := sgn * s.r1 * dr.dDen
  let denA := absDn * s.frameScale
  let ax := shoffSDivPos (numA * s.wx) denA
  let ay := shoffSDivPos (numA * s.wy) denA
  let az := shoffSDivPos (numA * s.wz) denA
  let out := shoffDraftCylToCone s dr hBot hTop
  0 < out.rBotNum ∧ 0 < out.rTopNum ∧
  qx * (sc2 : Int) = proj * s.wx ∧
  qy * (sc2 : Int) = proj * s.wy ∧
  qz * (sc2 : Int) = proj * s.wz ∧
  vkabInCoord out.cPartX ∧ vkabInCoord out.cPartY ∧ vkabInCoord out.cPartZ ∧
  ax * (denA : Int) = numA * s.wx ∧
  ay * (denA : Int) = numA * s.wy ∧
  az * (denA : Int) = numA * s.wz ∧
  vkabInCoord out.cone.cx ∧ vkabInCoord out.cone.cy ∧ vkabInCoord out.cone.cz

end

end LeanQbe.T.Examples.BRep.Ref
