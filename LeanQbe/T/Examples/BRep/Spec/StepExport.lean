/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes

/-!
# Arch-Free `Spec.XFree` Contracts & Pure Reference Encoder for STEP AP214 Ed.3 / AP242 Export
  (`BRep/Spec/StepExport.lean`)

Pure Lean specification of the canonical `GeomVert`-ID-keyed ISO-10303-21 / AP214 Ed.3 / AP242
serializer (v2) and exit-insensitive (`Spec.XFree`) separation-logic contracts for all `33`
pure-GPR dual-arch (`Amd64` + `Arm64`) functions in `BRep/Src/StepExport.lean`:
* Full `#1..#17` AP214 Ed.3 / AP242 root context + `ABSR` / `SDR` root entities.
* Closed-form 6-tier pairwise-disjoint canonical STEP entity IDs (`cp_id(i) = 20 + 2*i`,
  `vp_id(i) = 20 + 2*i + 1`, disjoint from `#1..#17`, zero vertex aliasing!).
* ISO 10303-42 `CONICAL_SURFACE` `(radius, semi_angle_rad)` emission.
* Pure byte-level ISO-10303-21 AP214 Ed.3 / AP242 ASCII reference encoder (`stepExportBytes`).
* Sticky overflow-sentinel buffer state (`StepBufState`) forming an exact monoid homomorphism
  with strict `[buf, buf + cap)` bounds safety.

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports,
`0` blanket `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T

/-! ## 1. Constants & Pure Data Models -/

/-- Sticky overflow sentinel returned by low-level emitters on capacity exhaustion. -/
@[expose] public def stepOvf : BitVec 64 := 0xFFFFFFFFFFFFFFFF#64

/-- Upper bound on each entity table count (`< 2^28`), ensuring all 6-tier IDs stay `< 2^33`. -/
@[expose] public def stepMaxCount : Nat := 0x0FFFFFFF

/-- Upper bound on caller buffer capacity (`< 2^60`), strictly disjoint from `stepOvf`. -/
@[expose] public def stepMaxCap : Nat := 0x0FFFFFFFFFFFFFFF

/-- Canonical `GeomVert` model (`BrepStepVert`, 32 bytes). -/
public structure StepVertModel where
  geomVertId : Nat
  xUm        : Int
  yUm        : Int
  zUm        : Int
  deriving Inhabited

/-- Canonical `GeomEdge` model (`BrepStepEdge`, 64 bytes). -/
public structure StepEdgeModel where
  geomEdgeId : Nat
  vStart     : Nat
  vEnd       : Nat
  dirXUm     : Int
  dirYUm     : Int
  dirZUm     : Int
  lenUm      : Nat
  curveKind  : Nat
  flags      : Nat
  deriving Inhabited

/-- Canonical oriented half-edge model (`BrepStepHe`, 16 bytes). -/
public structure StepHeModel where
  geomEdgeId : Nat
  sense      : Nat
  loopId     : Nat
  deriving Inhabited

/-- Canonical edge-loop model (`BrepStepLoop`, 16 bytes). -/
public structure StepLoopModel where
  heStart : Nat
  heCnt   : Nat
  isOuter : Nat
  faceId  : Nat
  deriving Inhabited

/-- Canonical face + analytic surface frame model (`BrepStepFace`, 128 bytes). -/
public structure StepFaceModel where
  faceId    : Nat
  sheetId   : Nat
  surfKind  : Nat
  orient    : Nat
  loopStart : Nat
  loopCnt   : Nat
  origXUm   : Int
  origYUm   : Int
  origZUm   : Int
  axXUm     : Int
  axYUm     : Int
  axZUm     : Int
  refXUm    : Int
  refYUm    : Int
  refZUm    : Int
  rMajorUm  : Nat
  rMinorUm  : Nat
  deriving Inhabited

/-- Top-level B-Rep STEP export scene model (`BrepStepDesc`, 96 bytes). -/
public structure StepSceneModel where
  verts   : List StepVertModel
  edges   : List StepEdgeModel
  hes     : List StepHeModel
  loops   : List StepLoopModel
  faces   : List StepFaceModel
  nSheets : Nat
  flags   : Nat
  deriving Inhabited

/-! ## 2. Closed-Form 6-Tier Canonical STEP Entity ID Bijection -/

/-- Tier 1a: canonical `CARTESIAN_POINT` entity ID for `GeomVert i` (`20 + 2*i`, `> 17`). -/
@[expose] public def stepCpId (i : Nat) : Nat := 20 + 2 * i

/-- Tier 1b: canonical `VERTEX_POINT` entity ID for `GeomVert i` (`20 + 2*i + 1`). -/
@[expose] public def stepVpId (i : Nat) : Nat := 20 + 2 * i + 1

/-- Explicit inverse mapping a Tier-1 `CARTESIAN_POINT` entity ID back to its `GeomVert` index. -/
@[expose] public def geomVertOfCpId (id : Nat) : Option Nat :=
  if 20 ≤ id ∧ (id - 20) % 2 = 0 then some ((id - 20) / 2) else none

/-- Explicit inverse mapping a Tier-1 `VERTEX_POINT` entity ID back to its `GeomVert` index. -/
@[expose] public def geomVertOfVpId (id : Nat) : Option Nat :=
  if 20 ≤ id ∧ (id - 20) % 2 = 1 then some ((id - 20) / 2) else none

/-- Base ID for Tier 2 (edges: `DIRECTION`, `VECTOR`, `LINE`, `EDGE_CURVE`). -/
@[expose] public def stepEdgeBase (nv : Nat) : Nat := 20 + 2 * nv

@[expose] public def stepEdgeDirId (nv e : Nat) : Nat := stepEdgeBase nv + 4 * e
@[expose] public def stepEdgeVecId (nv e : Nat) : Nat := stepEdgeBase nv + 4 * e + 1
@[expose] public def stepEdgeCrvId (nv e : Nat) : Nat := stepEdgeBase nv + 4 * e + 2
@[expose] public def stepEdgeEcId (nv e : Nat) : Nat := stepEdgeBase nv + 4 * e + 3

/-- Base ID for Tier 3 (half-edges: `ORIENTED_EDGE`). -/
@[expose] public def stepHeBase (nv ne : Nat) : Nat := stepEdgeBase nv + 4 * ne

@[expose] public def stepOeId (nv ne h : Nat) : Nat := stepHeBase nv ne + h

/-- Base ID for Tier 4 (loops: `EDGE_LOOP`, `FACE_OUTER_BOUND`/`FACE_BOUND`). -/
@[expose] public def stepLoopBase (nv ne nh : Nat) : Nat := stepHeBase nv ne + nh

@[expose] public def stepElId (nv ne nh l : Nat) : Nat := stepLoopBase nv ne nh + 2 * l
@[expose] public def stepFbId (nv ne nh l : Nat) : Nat := stepLoopBase nv ne nh + 2 * l + 1

/-- Base ID for Tier 5 (faces: frame + surface + `ADVANCED_FACE`). -/
@[expose] public def stepFaceBase (nv ne nh nl : Nat) : Nat := stepLoopBase nv ne nh + 2 * nl

@[expose] public def stepFaceCpId (nv ne nh nl f : Nat) : Nat :=
  stepFaceBase nv ne nh nl + 6 * f

@[expose] public def stepFaceAxId (nv ne nh nl f : Nat) : Nat :=
  stepFaceBase nv ne nh nl + 6 * f + 1

@[expose] public def stepFaceRefId (nv ne nh nl f : Nat) : Nat :=
  stepFaceBase nv ne nh nl + 6 * f + 2

@[expose] public def stepFaceAx2Id (nv ne nh nl f : Nat) : Nat :=
  stepFaceBase nv ne nh nl + 6 * f + 3

@[expose] public def stepFaceSurfId (nv ne nh nl f : Nat) : Nat :=
  stepFaceBase nv ne nh nl + 6 * f + 4

@[expose] public def stepFaceAfId (nv ne nh nl f : Nat) : Nat :=
  stepFaceBase nv ne nh nl + 6 * f + 5

/-- Base ID for Tier 6 (shells: `CLOSED_SHELL`, `MANIFOLD_SOLID_BREP`). -/
@[expose] public def stepShellBase (nv ne nh nl nf : Nat) : Nat :=
  stepFaceBase nv ne nh nl + 6 * nf

@[expose] public def stepCsId (nv ne nh nl nf s : Nat) : Nat :=
  stepShellBase nv ne nh nl nf + 2 * s

@[expose] public def stepMsbId (nv ne nh nl nf s : Nat) : Nat :=
  stepShellBase nv ne nh nl nf + 2 * s + 1

/-- Root `ADVANCED_BREP_SHAPE_REPRESENTATION` entity ID (`shellBase + 2 * ns`). -/
@[expose] public def stepAbsrId (nv ne nh nl nf ns : Nat) : Nat :=
  stepShellBase nv ne nh nl nf + 2 * ns

/-- Root `SHAPE_DEFINITION_REPRESENTATION` entity ID (`shellBase + 2 * ns + 1`). -/
@[expose] public def stepSdrId (nv ne nh nl nf ns : Nat) : Nat :=
  stepAbsrId nv ne nh nl nf ns + 1

/-! ## 3. Pure Byte-Level STEP AP214 ASCII Reference Encoder -/

/-- Decode `len` little-endian bytes from a packed 64-bit word (`len ≤ 8`). -/
@[expose] public def chunkBytesLE (w : Nat) : Nat → List UInt8
  | 0 => []
  | n + 1 => UInt8.ofNat (w % 256) :: chunkBytesLE (w / 256) n

/-- Convert a pure ASCII `String` to raw `List UInt8` bytes. -/
@[expose] public def asciiBytes (s : String) : List UInt8 :=
  s.toList.map fun c => UInt8.ofNat c.toNat

/-- Fixed-width zero-padded base-10 ASCII encoding of `n mod 10^d` (MSB first). -/
@[expose] public def decFixedBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | d + 1, n => decFixedBytes d (n / 10) ++ [UInt8.ofNat (48 + n % 10)]

/-- Fuel-bounded digit counter for base-10 natural numbers (`21` suffices for all `u64`). -/
@[expose] public def decNatLenAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else 1 + decNatLenAux fuel (n / 10)

/-- Number of base-10 ASCII digits of `n` (`decNatLen 0 = 1`, exact for all `n < 10^21`). -/
@[expose] public def decNatLen (n : Nat) : Nat :=
  if n < 10 then 1 else decNatLenAux 21 n

/-- Base-10 ASCII digits of `n` (MSB first, `"0"` for `0`). -/
@[expose] public def decNatBytes (n : Nat) : List UInt8 :=
  decFixedBytes (decNatLen n) n

/-- Unsigned fixed-point STEP `REAL` (`mag / 10^6` with 6 decimal digits). -/
@[expose] public def fixed6U64Bytes (mag : Nat) : List UInt8 :=
  decNatBytes (mag / 1000000) ++ asciiBytes "." ++ decFixedBytes 6 (mag % 1000000)

/-- Signed fixed-point STEP `REAL` (`v / 10^6` with optional `-` and 6 decimal digits). -/
@[expose] public def fixed6I64Bytes (v : Int) : List UInt8 :=
  if v < 0 then asciiBytes "-" ++ fixed6U64Bytes v.natAbs else fixed6U64Bytes v.natAbs

/-- STEP entity reference token `#<id>`. -/
@[expose] public def stepRefBytes (id : Nat) : List UInt8 :=
  asciiBytes "#" ++ decNatBytes id

/-- STEP Boolean literal `.T.` (nonzero) or `.F.` (zero). -/
@[expose] public def stepBoolBytes (b : Nat) : List UInt8 :=
  if b ≠ 0 then asciiBytes ".T." else asciiBytes ".F."

/-- STEP 3D coordinate/vector tuple `(<x>,<y>,<z>)`. -/
@[expose] public def stepVec3Bytes (x y z : Int) : List UInt8 :=
  asciiBytes "(" ++ fixed6I64Bytes x ++ asciiBytes "," ++ fixed6I64Bytes y ++
  asciiBytes "," ++ fixed6I64Bytes z ++ asciiBytes ")"

/-- Concatenate `f 0 ++ f 1 ++ ... ++ f (n - 1)`. -/
@[expose] public def stepRangeBytes (n : Nat) (f : Nat → List UInt8) : List UInt8 :=
  (List.range n).flatMap f

/-- Shared AP214 Ed.3 / AP242 product entities `#3..#8` (`261` bytes). -/
@[expose] public def stepRootProdBytes : List UInt8 :=
  asciiBytes
    ("#3=PRODUCT_CONTEXT('',#1,'mechanical');\n" ++
     "#4=PRODUCT('brep','brep','',(#3));\n" ++
     "#5=PRODUCT_DEFINITION_FORMATION('','',#4);\n" ++
     "#6=PRODUCT_DEFINITION_CONTEXT('part definition',#1,'design');\n" ++
     "#7=PRODUCT_DEFINITION('design','',#5,#6);\n" ++
     "#8=PRODUCT_DEFINITION_SHAPE('','',#7);\n")

/-- Shared ASCII-sorted SI unit & uncertainty entities `#9..#12` (`285` bytes). -/
@[expose] public def stepRootUnitsBytes : List UInt8 :=
  asciiBytes
    ("#9=(LENGTH_UNIT()NAMED_UNIT(*)SI_UNIT(.MILLI.,.METRE.));\n" ++
     "#10=(NAMED_UNIT(*)PLANE_ANGLE_UNIT()SI_UNIT($,.RADIAN.));\n" ++
     "#11=(NAMED_UNIT(*)SI_UNIT($,.STERADIAN.)SOLID_ANGLE_UNIT());\n" ++
     "#12=UNCERTAINTY_MEASURE_WITH_UNIT(LENGTH_MEASURE(1.E-07),#9," ++
       "'distance_accuracy_value','confusion accuracy');\n")

/-- Shared ASCII-sorted 3D context & origin placement entities `#13..#17` (`312` bytes). -/
@[expose] public def stepRootOriginBytes : List UInt8 :=
  asciiBytes
    ("#13=(GEOMETRIC_REPRESENTATION_CONTEXT(3)" ++
       "GLOBAL_UNCERTAINTY_ASSIGNED_CONTEXT((#12))" ++
       "GLOBAL_UNIT_ASSIGNED_CONTEXT((#9,#10,#11))" ++
       "REPRESENTATION_CONTEXT('Context #1','3D Context'));\n" ++
     "#14=CARTESIAN_POINT('',(0.,0.,0.));\n" ++
     "#15=DIRECTION('',(0.,0.,1.));\n" ++
     "#16=DIRECTION('',(1.,0.,0.));\n" ++
     "#17=AXIS2_PLACEMENT_3D('',#14,#15,#16);\n")

/-- AP214 Ed.3 header prefix (`ISO-10303-21;`..`DATA;` + `#1..#2`, `347` bytes). -/
@[expose] public def stepHeaderAp214PrefixBytes : List UInt8 :=
  asciiBytes
    ("ISO-10303-21;\n" ++
     "HEADER;\n" ++
     "FILE_DESCRIPTION(('LeanQbe BRep AP214'),'2;1');\n" ++
     "FILE_NAME('brep.stp','2026-12-14T00:00:00',('brep'),(''),'','','');\n" ++
     "FILE_SCHEMA(('AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }'));\n" ++
     "ENDSEC;\n" ++
     "DATA;\n" ++
     "#1=APPLICATION_CONTEXT('automotive design');\n" ++
     "#2=APPLICATION_PROTOCOL_DEFINITION('international standard','automotive_design',2009,#1);\n")

/-- AP242 header prefix (`ISO-10303-21;`..`DATA;` + `#1..#2`, `417` bytes). -/
@[expose] public def stepHeaderAp242PrefixBytes : List UInt8 :=
  asciiBytes
    ("ISO-10303-21;\n" ++
     "HEADER;\n" ++
     "FILE_DESCRIPTION(('LeanQbe BRep AP242'),'2;1');\n" ++
     "FILE_NAME('brep.stp','2026-12-14T00:00:00',('brep'),(''),'','','');\n" ++
     "FILE_SCHEMA(('AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF " ++
       "{ 1 0 10303 442 1 1 4 }'));\n" ++
     "ENDSEC;\n" ++
     "DATA;\n" ++
     "#1=APPLICATION_CONTEXT('managed model based 3d engineering');\n" ++
     "#2=APPLICATION_PROTOCOL_DEFINITION('international standard'," ++
       "'ap242_managed_model_based_3d_engineering',2013,#1);\n")

/-- Canonical ISO-10303-21 / AP214 Ed.3 header + `DATA;` + `#1..#17` context (`1205` bytes). -/
@[expose] public def stepHeaderBytes : List UInt8 :=
  stepHeaderAp214PrefixBytes ++ stepRootProdBytes ++ stepRootUnitsBytes ++ stepRootOriginBytes

/-- Canonical ISO-10303-21 / AP242 header + `DATA;` + `#1..#17` context (`1275` bytes). -/
@[expose] public def stepHeaderAp242Bytes : List UInt8 :=
  stepHeaderAp242PrefixBytes ++ stepRootProdBytes ++ stepRootUnitsBytes ++ stepRootOriginBytes

/-- Schema-selected header bytes for scene `sc` (`flags % 2 = 1` selects AP242, else AP214 Ed.3). -/
@[expose] public def stepSceneHeaderBytes (sc : StepSceneModel) : List UInt8 :=
  if sc.flags % 2 = 1 then stepHeaderAp242Bytes else stepHeaderBytes

/-- Canonical ISO-10303-21 footer (`26` bytes). -/
@[expose] public def stepFooterBytes : List UInt8 :=
  asciiBytes "ENDSEC;\nEND-ISO-10303-21;\n"

/-- Emit `CARTESIAN_POINT('gv_<i>',...)` + `VERTEX_POINT('vp_<i>',#<cp>)` for `GeomVert i`. -/
@[expose] public def stepVertOneBytes (i : Nat) (v : StepVertModel) : List UInt8 :=
  let cp := stepCpId i
  let vp := stepVpId i
  stepRefBytes cp ++ asciiBytes "=CARTESIAN_POINT('gv_" ++ decNatBytes i ++
    asciiBytes "'," ++ stepVec3Bytes v.xUm v.yUm v.zUm ++ asciiBytes ");\n" ++
  stepRefBytes vp ++ asciiBytes "=VERTEX_POINT('vp_" ++ decNatBytes i ++
    asciiBytes "'," ++ stepRefBytes cp ++ asciiBytes ");\n"

@[expose] public def stepVertsBytes (sc : StepSceneModel) : List UInt8 :=
  stepRangeBytes sc.verts.length fun i => stepVertOneBytes i (sc.verts.getD i default)

/-- Emit `DIRECTION` + `VECTOR` + `LINE` + `EDGE_CURVE` for canonical `GeomEdge e`. -/
@[expose] public def stepEdgeOneBytes (nv e : Nat) (ed : StepEdgeModel) : List UInt8 :=
  let dId := stepEdgeDirId nv e
  let vId := stepEdgeVecId nv e
  let cId := stepEdgeCrvId nv e
  let ecId := stepEdgeEcId nv e
  stepRefBytes dId ++ asciiBytes "=DIRECTION(''," ++
    stepVec3Bytes ed.dirXUm ed.dirYUm ed.dirZUm ++ asciiBytes ");\n" ++
  stepRefBytes vId ++ asciiBytes "=VECTOR(''," ++ stepRefBytes dId ++
    asciiBytes "," ++ fixed6U64Bytes ed.lenUm ++ asciiBytes ");\n" ++
  stepRefBytes cId ++ asciiBytes "=LINE('gc_" ++ decNatBytes e ++ asciiBytes "'," ++
    stepRefBytes (stepCpId ed.vStart) ++ asciiBytes "," ++ stepRefBytes vId ++
    asciiBytes ");\n" ++
  stepRefBytes ecId ++ asciiBytes "=EDGE_CURVE('ec_" ++ decNatBytes e ++ asciiBytes "'," ++
    stepRefBytes (stepVpId ed.vStart) ++ asciiBytes "," ++
    stepRefBytes (stepVpId ed.vEnd) ++ asciiBytes "," ++
    stepRefBytes cId ++ asciiBytes ",.T.);\n"

@[expose] public def stepEdgesBytes (sc : StepSceneModel) : List UInt8 :=
  stepRangeBytes sc.edges.length fun e =>
    stepEdgeOneBytes sc.verts.length e (sc.edges.getD e default)

/-- Emit `ORIENTED_EDGE` for half-edge `h`. -/
@[expose] public def stepHeOneBytes (nv ne h : Nat) (he : StepHeModel) : List UInt8 :=
  let oeId := stepOeId nv ne h
  let ecId := stepEdgeEcId nv he.geomEdgeId
  stepRefBytes oeId ++ asciiBytes "=ORIENTED_EDGE('',*,*," ++ stepRefBytes ecId ++
    asciiBytes "," ++ stepBoolBytes he.sense ++ asciiBytes ");\n"

@[expose] public def stepHesBytes (sc : StepSceneModel) : List UInt8 :=
  stepRangeBytes sc.hes.length fun h =>
    stepHeOneBytes sc.verts.length sc.edges.length h (sc.hes.getD h default)

/-- Comma-separated `#id` references for `cnt` consecutive IDs starting at `base`. -/
@[expose] public def stepIdSeqBytes (base stride cnt : Nat) : List UInt8 :=
  stepRangeBytes cnt fun k =>
    (if k = 0 then [] else asciiBytes ",") ++ stepRefBytes (base + stride * k)

/-- Emit `EDGE_LOOP` + `FACE_OUTER_BOUND`/`FACE_BOUND` for loop `l`. -/
@[expose] public def stepLoopOneBytes (nv ne nh l : Nat) (lp : StepLoopModel) : List UInt8 :=
  let elId := stepElId nv ne nh l
  let fbId := stepFbId nv ne nh l
  let oeStart := stepOeId nv ne lp.heStart
  let boundKw := if lp.isOuter ≠ 0 then "=FACE_OUTER_BOUND(''," else "=FACE_BOUND('',"
  stepRefBytes elId ++ asciiBytes "=EDGE_LOOP('',(" ++
    stepIdSeqBytes oeStart 1 lp.heCnt ++ asciiBytes "));\n" ++
  stepRefBytes fbId ++ asciiBytes boundKw ++ stepRefBytes elId ++ asciiBytes ",.T.);\n"

@[expose] public def stepLoopsBytes (sc : StepSceneModel) : List UInt8 :=
  stepRangeBytes sc.loops.length fun l =>
    stepLoopOneBytes sc.verts.length sc.edges.length sc.hes.length l (sc.loops.getD l default)

/-- Emit 3D surface placement frame (`CARTESIAN_POINT`, 2×`DIRECTION`, `AXIS2_PLACEMENT_3D`). -/
@[expose] public def stepFaceFrameBytes (nv ne nh nl f : Nat) (fc : StepFaceModel) :
    List UInt8 :=
  let fcp := stepFaceCpId nv ne nh nl f
  let fax := stepFaceAxId nv ne nh nl f
  let fref := stepFaceRefId nv ne nh nl f
  let fax2 := stepFaceAx2Id nv ne nh nl f
  stepRefBytes fcp ++ asciiBytes "=CARTESIAN_POINT(''," ++
    stepVec3Bytes fc.origXUm fc.origYUm fc.origZUm ++ asciiBytes ");\n" ++
  stepRefBytes fax ++ asciiBytes "=DIRECTION(''," ++
    stepVec3Bytes fc.axXUm fc.axYUm fc.axZUm ++ asciiBytes ");\n" ++
  stepRefBytes fref ++ asciiBytes "=DIRECTION(''," ++
    stepVec3Bytes fc.refXUm fc.refYUm fc.refZUm ++ asciiBytes ");\n" ++
  stepRefBytes fax2 ++ asciiBytes "=AXIS2_PLACEMENT_3D(''," ++ stepRefBytes fcp ++
    asciiBytes "," ++ stepRefBytes fax ++ asciiBytes "," ++ stepRefBytes fref ++
    asciiBytes ");\n"

/-- Emit analytic surface record (`PLANE` / `CYLINDRICAL_` / `SPHERICAL_` / `CONICAL_` /
`TOROIDAL_SURFACE` / generic `SURFACE`) for face `f`. -/
@[expose] public def stepFaceSurfBytes (nv ne nh nl f : Nat) (fc : StepFaceModel) :
    List UInt8 :=
  let fax2 := stepFaceAx2Id nv ne nh nl f
  let fsurf := stepFaceSurfId nv ne nh nl f
  if fc.surfKind = 1 then
    stepRefBytes fsurf ++ asciiBytes "=PLANE('f_" ++ decNatBytes f ++ asciiBytes "'," ++
      stepRefBytes fax2 ++ asciiBytes ");\n"
  else if fc.surfKind = 2 then
    stepRefBytes fsurf ++ asciiBytes "=CYLINDRICAL_SURFACE('f_" ++ decNatBytes f ++
      asciiBytes "'," ++ stepRefBytes fax2 ++ asciiBytes "," ++
      fixed6U64Bytes fc.rMajorUm ++ asciiBytes ");\n"
  else if fc.surfKind = 3 then
    stepRefBytes fsurf ++ asciiBytes "=SPHERICAL_SURFACE('f_" ++ decNatBytes f ++
      asciiBytes "'," ++ stepRefBytes fax2 ++ asciiBytes "," ++
      fixed6U64Bytes fc.rMajorUm ++ asciiBytes ");\n"
  else if fc.surfKind = 4 then
    stepRefBytes fsurf ++ asciiBytes "=CONICAL_SURFACE('f_" ++ decNatBytes f ++
      asciiBytes "'," ++ stepRefBytes fax2 ++ asciiBytes "," ++
      fixed6U64Bytes fc.rMajorUm ++ asciiBytes "," ++
      fixed6U64Bytes fc.rMinorUm ++ asciiBytes ");\n"
  else if fc.surfKind = 5 then
    stepRefBytes fsurf ++ asciiBytes "=TOROIDAL_SURFACE('f_" ++ decNatBytes f ++
      asciiBytes "'," ++ stepRefBytes fax2 ++ asciiBytes "," ++
      fixed6U64Bytes fc.rMajorUm ++ asciiBytes "," ++
      fixed6U64Bytes fc.rMinorUm ++ asciiBytes ");\n"
  else
    stepRefBytes fsurf ++ asciiBytes "=SURFACE('f_" ++ decNatBytes f ++ asciiBytes "');\n"

/-- Emit full face block (frame + surface + `ADVANCED_FACE`) for face `f`. -/
@[expose] public def stepFaceOneBytes (nv ne nh nl f : Nat) (fc : StepFaceModel) : List UInt8 :=
  let fsurf := stepFaceSurfId nv ne nh nl f
  let faf := stepFaceAfId nv ne nh nl f
  let fbStart := stepFbId nv ne nh fc.loopStart
  stepFaceFrameBytes nv ne nh nl f fc ++
  stepFaceSurfBytes nv ne nh nl f fc ++
  stepRefBytes faf ++ asciiBytes "=ADVANCED_FACE('af_" ++ decNatBytes f ++ asciiBytes "',(" ++
    stepIdSeqBytes fbStart 2 fc.loopCnt ++ asciiBytes ")," ++ stepRefBytes fsurf ++
    asciiBytes "," ++ stepBoolBytes fc.orient ++ asciiBytes ");\n"

@[expose] public def stepFacesBytes (sc : StepSceneModel) : List UInt8 :=
  stepRangeBytes sc.faces.length fun f =>
    stepFaceOneBytes sc.verts.length sc.edges.length sc.hes.length sc.loops.length f
      (sc.faces.getD f default)

/-- Accumulator for comma-separated `#<af>` references belonging to sheet `si` across `[0, k)`. -/
@[expose] public def stepShellFaceRefsAux (sc : StepSceneModel) (si : Nat) :
    Nat → List UInt8 × Bool
  | 0 => ([], true)
  | k + 1 =>
    let (pref, first) := stepShellFaceRefsAux sc si k
    let fc := sc.faces.getD k default
    if fc.sheetId = si then
      let sep := if first then [] else asciiBytes ","
      let afId := stepFaceAfId sc.verts.length sc.edges.length sc.hes.length sc.loops.length k
      (pref ++ sep ++ stepRefBytes afId, false)
    else
      (pref, first)

/-- Emit `CLOSED_SHELL` + `MANIFOLD_SOLID_BREP` for sheet `si`. -/
@[expose] public def stepShellOneBytes (sc : StepSceneModel) (si : Nat) : List UInt8 :=
  let csId := stepCsId sc.verts.length sc.edges.length sc.hes.length sc.loops.length
    sc.faces.length si
  let msbId := stepMsbId sc.verts.length sc.edges.length sc.hes.length sc.loops.length
    sc.faces.length si
  let refs := (stepShellFaceRefsAux sc si sc.faces.length).1
  stepRefBytes csId ++ asciiBytes "=CLOSED_SHELL('sheet_" ++ decNatBytes si ++
    asciiBytes "',(" ++ refs ++ asciiBytes "));\n" ++
  stepRefBytes msbId ++ asciiBytes "=MANIFOLD_SOLID_BREP('solid_" ++ decNatBytes si ++
    asciiBytes "'," ++ stepRefBytes csId ++ asciiBytes ");\n"

/-- Emit `ADVANCED_BREP_SHAPE_REPRESENTATION` + `SHAPE_DEFINITION_REPRESENTATION` roots. -/
@[expose] public def stepAbsrSdrBytes (sc : StepSceneModel) : List UInt8 :=
  let absrId := stepAbsrId sc.verts.length sc.edges.length sc.hes.length sc.loops.length
    sc.faces.length sc.nSheets
  let sdrId := stepSdrId sc.verts.length sc.edges.length sc.hes.length sc.loops.length
    sc.faces.length sc.nSheets
  stepRefBytes absrId ++ asciiBytes "=ADVANCED_BREP_SHAPE_REPRESENTATION('brep',(#17" ++
    stepRangeBytes sc.nSheets (fun k =>
      asciiBytes "," ++ stepRefBytes (stepMsbId sc.verts.length sc.edges.length sc.hes.length
        sc.loops.length sc.faces.length k)) ++
    asciiBytes "),#13);\n" ++
  stepRefBytes sdrId ++ asciiBytes "=SHAPE_DEFINITION_REPRESENTATION(#8," ++
    stepRefBytes absrId ++ asciiBytes ");\n"

@[expose] public def stepShellsBytes (sc : StepSceneModel) : List UInt8 :=
  (stepRangeBytes sc.nSheets fun s => stepShellOneBytes sc s) ++ stepAbsrSdrBytes sc

/-- Complete canonical ISO-10303-21 / AP214 Ed.3 or AP242 ASCII byte stream for scene `sc`. -/
@[expose] public def stepExportBytes (sc : StepSceneModel) : List UInt8 :=
  stepSceneHeaderBytes sc ++
  stepVertsBytes sc ++
  stepEdgesBytes sc ++
  stepHesBytes sc ++
  stepLoopsBytes sc ++
  stepFacesBytes sc ++
  stepShellsBytes sc ++
  stepFooterBytes

/-! ## 4. Topological & Canonical Entity-ID Validity Predicates -/

@[expose] public def StepCountsValid (sc : StepSceneModel) : Prop :=
  0 < sc.verts.length ∧ sc.verts.length ≤ stepMaxCount ∧
  0 < sc.edges.length ∧ sc.edges.length ≤ stepMaxCount ∧
  0 < sc.hes.length ∧ sc.hes.length ≤ stepMaxCount ∧
  0 < sc.loops.length ∧ sc.loops.length ≤ stepMaxCount ∧
  0 < sc.faces.length ∧ sc.faces.length ≤ stepMaxCount ∧
  0 < sc.nSheets ∧ sc.nSheets ≤ stepMaxCount

@[expose] public def StepVertsEdgesValid (sc : StepSceneModel) : Prop :=
  StepCountsValid sc ∧
  (∀ (i : Nat) (hi : i < sc.verts.length), (sc.verts[i]'hi).geomVertId = i) ∧
  (∀ (e : Nat) (he : e < sc.edges.length),
    let ed := sc.edges[e]'he
    ed.geomEdgeId = e ∧ ed.vStart < sc.verts.length ∧ ed.vEnd < sc.verts.length ∧
    ed.vStart ≠ ed.vEnd ∧ 0 < ed.lenUm)

@[expose] public def StepTopoValid (sc : StepSceneModel) : Prop :=
  StepVertsEdgesValid sc ∧
  (∀ (h : Nat) (hh : h < sc.hes.length),
    let he := sc.hes[h]'hh
    he.geomEdgeId < sc.edges.length ∧ he.sense ≤ 1 ∧ he.loopId < sc.loops.length) ∧
  (∀ (l : Nat) (hl : l < sc.loops.length),
    let lp := sc.loops[l]'hl
    2 ≤ lp.heCnt ∧ lp.heStart + lp.heCnt ≤ sc.hes.length ∧
    lp.isOuter ≤ 1 ∧ lp.faceId < sc.faces.length) ∧
  (∀ (f : Nat) (hf : f < sc.faces.length),
    let fc := sc.faces[f]'hf
    fc.faceId = f ∧ fc.sheetId < sc.nSheets ∧ fc.orient ≤ 1 ∧
    1 ≤ fc.loopCnt ∧ fc.loopStart + fc.loopCnt ≤ sc.loops.length)

/-- Canonical `GeomVert` start index of oriented half-edge `h`. -/
@[expose] public def stepHeStartVert (sc : StepSceneModel) (h : Nat) : Nat :=
  let he := sc.hes.getD h default
  let ed := sc.edges.getD he.geomEdgeId default
  if he.sense ≠ 0 then ed.vStart else ed.vEnd

/-- Canonical `GeomVert` end index of oriented half-edge `h`. -/
@[expose] public def stepHeEndVert (sc : StepSceneModel) (h : Nat) : Nat :=
  let he := sc.hes.getD h default
  let ed := sc.edges.getD he.geomEdgeId default
  if he.sense ≠ 0 then ed.vEnd else ed.vStart

/-- Every `EDGE_LOOP` forms a strictly closed canonical `GeomVert` chain (`0` broken loops). -/
@[expose] public def StepLoopsClosedValid (sc : StepSceneModel) : Prop :=
  ∀ (l : Nat) (hl : l < sc.loops.length),
    let lp := sc.loops[l]'hl
    ∀ (k : Nat), k < lp.heCnt →
      let h0 := lp.heStart + k
      let h1 := lp.heStart + (if k + 1 = lp.heCnt then 0 else k + 1)
      stepHeEndVert sc h0 = stepHeStartVert sc h1

@[expose] public def StepSceneValid (sc : StepSceneModel) : Prop :=
  StepTopoValid sc ∧ StepLoopsClosedValid sc

/-! ## 5. Heap Predicates (`StepBufState` & Read-Only `StepSceneAt`) -/

/-- Bounded append-only output buffer state with sticky overflow sentinel `stepOvf`.
When `emitted.length ≤ cap`, `bufPtr[0..emitted.length)` holds `emitted` and the tail is a
writable `region`; otherwise `pos = stepOvf` and `[bufPtr, bufPtr + cap)` stays a `region`. -/
@[expose] public def StepBufState (bufPtr : BitVec 64) (cap : Nat) (pos : BitVec 64)
    (emitted : List UInt8) (m : Mem 64) : Prop :=
  cap ≤ stepMaxCap ∧
  if emitted.length ≤ cap then
    pos = BitVec.ofNat 64 emitted.length ∧
    (bytes bufPtr emitted ⋆
      region (bufPtr + BitVec.ofNat 64 emitted.length) (cap - emitted.length)) m
  else
    pos = stepOvf ∧ region bufPtr cap m

@[expose] public def I64InBounds (x : Int) : Prop :=
  -(2 ^ 63 : Int) ≤ x ∧ x < 2 ^ 63

@[expose] public def StepVertAt (p : BitVec 64) (v : StepVertModel) (m : Mem 64) : Prop :=
  v.geomVertId < 2 ^ 64 ∧ I64InBounds v.xUm ∧ I64InBounds v.yUm ∧ I64InBounds v.zUm ∧
  loadVal m i64 p = some (BitVec.ofNat 64 v.geomVertId) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 v.xUm) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 v.yUm) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 v.zUm)

@[expose] public def StepVertArrayAt (base : BitVec 64) (vs : List StepVertModel)
    (m : Mem 64) : Prop :=
  vs.length < 2 ^ 56 ∧
  ∀ (i : Nat) (hi : i < vs.length),
    StepVertAt (base + BitVec.ofNat 64 (32 * i)) (vs[i]'hi) m

@[expose] public def StepEdgeAt (p : BitVec 64) (e : StepEdgeModel) (m : Mem 64) : Prop :=
  e.geomEdgeId < 2 ^ 64 ∧ e.vStart < 2 ^ 32 ∧ e.vEnd < 2 ^ 32 ∧
  I64InBounds e.dirXUm ∧ I64InBounds e.dirYUm ∧ I64InBounds e.dirZUm ∧
  e.lenUm < 2 ^ 64 ∧ e.curveKind < 2 ^ 32 ∧ e.flags < 2 ^ 32 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 e.geomEdgeId) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 e.vStart) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 e.vEnd) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 e.dirXUm) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 e.dirYUm) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 e.dirZUm) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 e.lenUm) ∧
  loadVal m i32 (p + 48#64) = some (BitVec.ofNat 32 e.curveKind) ∧
  loadVal m i32 (p + 52#64) = some (BitVec.ofNat 32 e.flags)

@[expose] public def StepEdgeArrayAt (base : BitVec 64) (es : List StepEdgeModel)
    (m : Mem 64) : Prop :=
  es.length < 2 ^ 55 ∧
  ∀ (i : Nat) (hi : i < es.length),
    StepEdgeAt (base + BitVec.ofNat 64 (64 * i)) (es[i]'hi) m

@[expose] public def StepHeAt (p : BitVec 64) (h : StepHeModel) (m : Mem 64) : Prop :=
  h.geomEdgeId < 2 ^ 32 ∧ h.sense < 2 ^ 32 ∧ h.loopId < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 h.geomEdgeId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 h.sense) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 h.loopId)

@[expose] public def StepHeArrayAt (base : BitVec 64) (hs : List StepHeModel)
    (m : Mem 64) : Prop :=
  hs.length < 2 ^ 57 ∧
  ∀ (i : Nat) (hi : i < hs.length),
    StepHeAt (base + BitVec.ofNat 64 (16 * i)) (hs[i]'hi) m

@[expose] public def StepLoopAt (p : BitVec 64) (lp : StepLoopModel) (m : Mem 64) : Prop :=
  lp.heStart < 2 ^ 32 ∧ lp.heCnt < 2 ^ 32 ∧ lp.isOuter < 2 ^ 32 ∧ lp.faceId < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 lp.heStart) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 lp.heCnt) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 lp.isOuter) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 lp.faceId)

@[expose] public def StepLoopArrayAt (base : BitVec 64) (lps : List StepLoopModel)
    (m : Mem 64) : Prop :=
  lps.length < 2 ^ 57 ∧
  ∀ (i : Nat) (hi : i < lps.length),
    StepLoopAt (base + BitVec.ofNat 64 (16 * i)) (lps[i]'hi) m

@[expose] public def StepFaceAt (p : BitVec 64) (fc : StepFaceModel) (m : Mem 64) : Prop :=
  fc.faceId < 2 ^ 32 ∧ fc.sheetId < 2 ^ 32 ∧ fc.surfKind < 2 ^ 32 ∧ fc.orient < 2 ^ 32 ∧
  fc.loopStart < 2 ^ 32 ∧ fc.loopCnt < 2 ^ 32 ∧
  I64InBounds fc.origXUm ∧ I64InBounds fc.origYUm ∧ I64InBounds fc.origZUm ∧
  I64InBounds fc.axXUm ∧ I64InBounds fc.axYUm ∧ I64InBounds fc.axZUm ∧
  I64InBounds fc.refXUm ∧ I64InBounds fc.refYUm ∧ I64InBounds fc.refZUm ∧
  fc.rMajorUm < 2 ^ 64 ∧ fc.rMinorUm < 2 ^ 64 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 fc.faceId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 fc.sheetId) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 fc.surfKind) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 fc.orient) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 fc.loopStart) ∧
  loadVal m i32 (p + 20#64) = some (BitVec.ofNat 32 fc.loopCnt) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 fc.origXUm) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 fc.origYUm) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 fc.origZUm) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 fc.axXUm) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 fc.axYUm) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 fc.axZUm) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 fc.refXUm) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofInt 64 fc.refYUm) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 fc.refZUm) ∧
  loadVal m i64 (p + 96#64) = some (BitVec.ofNat 64 fc.rMajorUm) ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofNat 64 fc.rMinorUm)

@[expose] public def StepFaceArrayAt (base : BitVec 64) (fcs : List StepFaceModel)
    (m : Mem 64) : Prop :=
  fcs.length < 2 ^ 54 ∧
  ∀ (i : Nat) (hi : i < fcs.length),
    StepFaceAt (base + BitVec.ofNat 64 (128 * i)) (fcs[i]'hi) m

/-- Read-only heap footprint of `BrepStepDesc` and all five canonical entity arrays. -/
@[expose] public def StepSceneAt (descPtr : BitVec 64) (sc : StepSceneModel)
    (m : Mem 64) : Prop :=
  sc.nSheets < 2 ^ 64 ∧ sc.flags < 2 ^ 64 ∧
  ∃ vPtr ePtr hPtr lPtr fPtr : BitVec 64,
    loadVal m i64 descPtr = some vPtr ∧
    loadVal m i64 (descPtr + 8#64) = some (BitVec.ofNat 64 sc.verts.length) ∧
    loadVal m i64 (descPtr + 16#64) = some ePtr ∧
    loadVal m i64 (descPtr + 24#64) = some (BitVec.ofNat 64 sc.edges.length) ∧
    loadVal m i64 (descPtr + 32#64) = some hPtr ∧
    loadVal m i64 (descPtr + 40#64) = some (BitVec.ofNat 64 sc.hes.length) ∧
    loadVal m i64 (descPtr + 48#64) = some lPtr ∧
    loadVal m i64 (descPtr + 56#64) = some (BitVec.ofNat 64 sc.loops.length) ∧
    loadVal m i64 (descPtr + 64#64) = some fPtr ∧
    loadVal m i64 (descPtr + 72#64) = some (BitVec.ofNat 64 sc.faces.length) ∧
    loadVal m i64 (descPtr + 80#64) = some (BitVec.ofNat 64 sc.nSheets) ∧
    loadVal m i64 (descPtr + 88#64) = some (BitVec.ofNat 64 sc.flags) ∧
    StepVertArrayAt vPtr sc.verts m ∧
    StepEdgeArrayAt ePtr sc.edges m ∧
    StepHeArrayAt hPtr sc.hes m ∧
    StepLoopArrayAt lPtr sc.loops m ∧
    StepFaceArrayAt fPtr sc.faces m

/-! ## 6. `Spec.XFree` Contracts — Tier A/B Byte & Decimal Primitives (`1`–`10`) -/

/-- 1. `brep_step_put_chunk(buf, cap, pos, packed, len) -> pos'` appends `chunkBytesLE`. -/
@[expose] public def brepStepPutChunkSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (bufPtr, capBv, posBv, packedBv, lenBv, ()) m Q _ =>
    ∃ (emitted : List UInt8) (R : Mem 64 → Prop),
      lenBv.toNat ≤ 8 ∧
      (StepBufState bufPtr capBv.toNat posBv emitted ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepBufState bufPtr capBv.toNat pos'
          (emitted ++ chunkBytesLE packedBv.toNat lenBv.toNat) ⋆ R) m' →
        Q (pos', ()) m'

/-- 2. `brep_step_put_str16(buf, cap, pos, w0, w1) -> pos'` appends 16 packed ASCII bytes. -/
@[expose] public def brepStepPutStr16Spec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (bufPtr, capBv, posBv, w0Bv, w1Bv, ()) m Q _ =>
    ∃ (emitted : List UInt8) (R : Mem 64 → Prop),
      (StepBufState bufPtr capBv.toNat posBv emitted ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepBufState bufPtr capBv.toNat pos'
          (emitted ++ chunkBytesLE w0Bv.toNat 8 ++ chunkBytesLE w1Bv.toNat 8) ⋆ R) m' →
        Q (pos', ()) m'

/-- 3. `brep_step_dec_len(v) -> len` returns exact base-10 digit count `decNatLen v.toNat`. -/
@[expose] public def brepStepDecLenSpec : Spec [i64] [i64] :=
  fun (vBv, ()) m Q _ =>
    Q (BitVec.ofNat 64 (decNatLen vBv.toNat), ()) m

/-- 4. `brep_step_put_u64(buf, cap, pos, v) -> pos'` appends `decNatBytes v.toNat`. -/
@[expose] public def brepStepPutU64Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (bufPtr, capBv, posBv, vBv, ()) m Q _ =>
    ∃ (emitted : List UInt8) (R : Mem 64 → Prop),
      (StepBufState bufPtr capBv.toNat posBv emitted ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepBufState bufPtr capBv.toNat pos' (emitted ++ decNatBytes vBv.toNat) ⋆ R) m' →
        Q (pos', ()) m'

/-- 5. `brep_step_put_u64_zpad6(buf, cap, pos, v) -> pos'` appends `decFixedBytes 6 v.toNat`. -/
@[expose] public def brepStepPutU64Zpad6Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (bufPtr, capBv, posBv, vBv, ()) m Q _ =>
    ∃ (emitted : List UInt8) (R : Mem 64 → Prop),
      (StepBufState bufPtr capBv.toNat posBv emitted ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepBufState bufPtr capBv.toNat pos' (emitted ++ decFixedBytes 6 vBv.toNat) ⋆ R) m' →
        Q (pos', ()) m'

/-- 6. `brep_step_put_u64_fixed6(buf, cap, pos, mag) -> pos'` appends `fixed6U64Bytes`. -/
@[expose] public def brepStepPutU64Fixed6Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (bufPtr, capBv, posBv, magBv, ()) m Q _ =>
    ∃ (emitted : List UInt8) (R : Mem 64 → Prop),
      (StepBufState bufPtr capBv.toNat posBv emitted ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepBufState bufPtr capBv.toNat pos'
          (emitted ++ fixed6U64Bytes magBv.toNat) ⋆ R) m' →
        Q (pos', ()) m'

/-- 7. `brep_step_put_fixed6(buf, cap, pos, v) -> pos'` appends `fixed6I64Bytes v.toInt`. -/
@[expose] public def brepStepPutFixed6Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (bufPtr, capBv, posBv, vBv, ()) m Q _ =>
    ∃ (emitted : List UInt8) (R : Mem 64 → Prop),
      (StepBufState bufPtr capBv.toNat posBv emitted ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepBufState bufPtr capBv.toNat pos'
          (emitted ++ fixed6I64Bytes vBv.toInt) ⋆ R) m' →
        Q (pos', ()) m'

/-- 8. `brep_step_put_ref(buf, cap, pos, id) -> pos'` appends `#<id>`. -/
@[expose] public def brepStepPutRefSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (bufPtr, capBv, posBv, idBv, ()) m Q _ =>
    ∃ (emitted : List UInt8) (R : Mem 64 → Prop),
      (StepBufState bufPtr capBv.toNat posBv emitted ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepBufState bufPtr capBv.toNat pos' (emitted ++ stepRefBytes idBv.toNat) ⋆ R) m' →
        Q (pos', ()) m'

/-- 9. `brep_step_put_fixed6_sep(buf, cap, pos, v, sep) -> pos'` appends `[sep] ++ fixed6`. -/
@[expose] public def brepStepPutFixed6SepSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (bufPtr, capBv, posBv, vBv, sepBv, ()) m Q _ =>
    ∃ (emitted : List UInt8) (R : Mem 64 → Prop),
      (StepBufState bufPtr capBv.toNat posBv emitted ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepBufState bufPtr capBv.toNat pos'
          (emitted ++ chunkBytesLE sepBv.toNat 1 ++ fixed6I64Bytes vBv.toInt) ⋆ R) m' →
        Q (pos', ()) m'

/-- 10. `brep_step_put_bool(buf, cap, pos, b) -> pos'` appends `.T.` or `.F.`. -/
@[expose] public def brepStepPutBoolSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (bufPtr, capBv, posBv, bBv, ()) m Q _ =>
    ∃ (emitted : List UInt8) (R : Mem 64 → Prop),
      (StepBufState bufPtr capBv.toNat posBv emitted ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepBufState bufPtr capBv.toNat pos' (emitted ++ stepBoolBytes bBv.toNat) ⋆ R) m' →
        Q (pos', ()) m'

/-! ## 7. `Spec.XFree` Contracts — Tier C Framing & Validation (`11`–`15`) -/

/-- 11a. `brep_step_emit_root_prod(buf, cap, pos) -> pos'` appends `stepRootProdBytes`. -/
@[expose] public def brepStepEmitRootProdSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, capBv, posBv, ()) m Q _ =>
    ∃ (emitted : List UInt8) (R : Mem 64 → Prop),
      (StepBufState bufPtr capBv.toNat posBv emitted ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepBufState bufPtr capBv.toNat pos' (emitted ++ stepRootProdBytes) ⋆ R) m' →
        Q (pos', ()) m'

/-- 11b. `brep_step_emit_root_units(buf, cap, pos) -> pos'` appends `stepRootUnitsBytes`. -/
@[expose] public def brepStepEmitRootUnitsSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, capBv, posBv, ()) m Q _ =>
    ∃ (emitted : List UInt8) (R : Mem 64 → Prop),
      (StepBufState bufPtr capBv.toNat posBv emitted ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepBufState bufPtr capBv.toNat pos' (emitted ++ stepRootUnitsBytes) ⋆ R) m' →
        Q (pos', ()) m'

/-- 11c. `brep_step_emit_root_origin(buf, cap, pos) -> pos'` appends `stepRootOriginBytes`. -/
@[expose] public def brepStepEmitRootOriginSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, capBv, posBv, ()) m Q _ =>
    ∃ (emitted : List UInt8) (R : Mem 64 → Prop),
      (StepBufState bufPtr capBv.toNat posBv emitted ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepBufState bufPtr capBv.toNat pos' (emitted ++ stepRootOriginBytes) ⋆ R) m' →
        Q (pos', ()) m'

/-- 11. `brep_step_emit_header(buf, cap, pos) -> pos'` appends `stepHeaderBytes` (AP214 Ed.3). -/
@[expose] public def brepStepEmitHeaderSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, capBv, posBv, ()) m Q _ =>
    ∃ (emitted : List UInt8) (R : Mem 64 → Prop),
      (StepBufState bufPtr capBv.toNat posBv emitted ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepBufState bufPtr capBv.toNat pos' (emitted ++ stepHeaderBytes) ⋆ R) m' →
        Q (pos', ()) m'

/-- 11d. `brep_step_emit_header_ap242(buf, cap, pos) -> pos'` appends `stepHeaderAp242Bytes`. -/
@[expose] public def brepStepEmitHeaderAp242Spec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, capBv, posBv, ()) m Q _ =>
    ∃ (emitted : List UInt8) (R : Mem 64 → Prop),
      (StepBufState bufPtr capBv.toNat posBv emitted ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepBufState bufPtr capBv.toNat pos' (emitted ++ stepHeaderAp242Bytes) ⋆ R) m' →
        Q (pos', ()) m'

/-- 12. `brep_step_emit_footer(buf, cap, pos) -> pos'` appends `stepFooterBytes`. -/
@[expose] public def brepStepEmitFooterSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, capBv, posBv, ()) m Q _ =>
    ∃ (emitted : List UInt8) (R : Mem 64 → Prop),
      (StepBufState bufPtr capBv.toNat posBv emitted ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepBufState bufPtr capBv.toNat pos' (emitted ++ stepFooterBytes) ⋆ R) m' →
        Q (pos', ()) m'

/-- 13. `brep_step_validate_verts_edges(desc) -> {1, 6}` decides `StepVertsEdgesValid`
(sound & complete: `rc = 1#64 → StepVertsEdgesValid sc` and `rc = 6#64 → ¬ StepVertsEdgesValid sc`).
-/
@[expose] public def brepStepValidateVertsEdgesSpec : Spec [i64] [i64] :=
  fun (descPtr, ()) m Q _ =>
    ∃ (sc : StepSceneModel) (R : Mem 64 → Prop),
      (StepSceneAt descPtr sc ⋆ R) m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 → StepVertsEdgesValid sc) →
        (rc = 6#64 → ¬ StepVertsEdgesValid sc) →
        Q (rc, ()) m

/-- 14. `brep_step_validate_topo(desc) -> {1, 6}` decides `StepTopoValid` given verts/edges
(sound and complete: `rc = 1#64 → StepTopoValid sc` and `rc = 6#64 → ¬ StepTopoValid sc`). -/
@[expose] public def brepStepValidateTopoSpec : Spec [i64] [i64] :=
  fun (descPtr, ()) m Q _ =>
    ∃ (sc : StepSceneModel) (R : Mem 64 → Prop),
      StepVertsEdgesValid sc ∧
      (StepSceneAt descPtr sc ⋆ R) m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 → StepTopoValid sc) →
        (rc = 6#64 → ¬ StepTopoValid sc) →
        Q (rc, ()) m

/-- 15. `brep_step_validate_loops(desc) -> {1, 6}` decides closed `EDGE_LOOP` chains
(sound and complete: `rc = 1#64 → StepLoopsClosedValid sc` and
`rc = 6#64 → ¬ StepLoopsClosedValid sc`). -/
@[expose] public def brepStepValidateLoopsSpec : Spec [i64] [i64] :=
  fun (descPtr, ()) m Q _ =>
    ∃ (sc : StepSceneModel) (R : Mem 64 → Prop),
      StepTopoValid sc ∧
      (StepSceneAt descPtr sc ⋆ R) m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 → StepLoopsClosedValid sc) →
        (rc = 6#64 → ¬ StepLoopsClosedValid sc) →
        Q (rc, ()) m

/-! ## 8. `Spec.XFree` Contracts — Tier D Per-Entity & Section Emitters (`16`–`28`) -/

/-- 16. `brep_step_emit_vert_one(desc, vi, buf, cap, pos) -> pos'`. -/
@[expose] public def brepStepEmitVertOneSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (descPtr, viBv, bufPtr, capBv, posBv, ()) m Q _ =>
    ∃ (sc : StepSceneModel) (emitted : List UInt8) (R : Mem 64 → Prop),
      StepSceneValid sc ∧ viBv.toNat < sc.verts.length ∧
      (StepBufState bufPtr capBv.toNat posBv emitted ⋆ StepSceneAt descPtr sc ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepBufState bufPtr capBv.toNat pos'
          (emitted ++ stepVertOneBytes viBv.toNat (sc.verts.getD viBv.toNat default)) ⋆
          StepSceneAt descPtr sc ⋆ R) m' →
        Q (pos', ()) m'

/-- 17. `brep_step_emit_verts(desc, buf, cap, pos) -> pos'`. -/
@[expose] public def brepStepEmitVertsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (descPtr, bufPtr, capBv, posBv, ()) m Q _ =>
    ∃ (sc : StepSceneModel) (emitted : List UInt8) (R : Mem 64 → Prop),
      StepSceneValid sc ∧
      (StepBufState bufPtr capBv.toNat posBv emitted ⋆ StepSceneAt descPtr sc ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepBufState bufPtr capBv.toNat pos' (emitted ++ stepVertsBytes sc) ⋆
          StepSceneAt descPtr sc ⋆ R) m' →
        Q (pos', ()) m'

/-- 18. `brep_step_emit_edge_one(desc, ei, buf, cap, pos) -> pos'`. -/
@[expose] public def brepStepEmitEdgeOneSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (descPtr, eiBv, bufPtr, capBv, posBv, ()) m Q _ =>
    ∃ (sc : StepSceneModel) (emitted : List UInt8) (R : Mem 64 → Prop),
      StepSceneValid sc ∧ eiBv.toNat < sc.edges.length ∧
      (StepBufState bufPtr capBv.toNat posBv emitted ⋆ StepSceneAt descPtr sc ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepBufState bufPtr capBv.toNat pos'
          (emitted ++ stepEdgeOneBytes sc.verts.length eiBv.toNat
            (sc.edges.getD eiBv.toNat default)) ⋆
          StepSceneAt descPtr sc ⋆ R) m' →
        Q (pos', ()) m'

/-- 19. `brep_step_emit_edges(desc, buf, cap, pos) -> pos'`. -/
@[expose] public def brepStepEmitEdgesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (descPtr, bufPtr, capBv, posBv, ()) m Q _ =>
    ∃ (sc : StepSceneModel) (emitted : List UInt8) (R : Mem 64 → Prop),
      StepSceneValid sc ∧
      (StepBufState bufPtr capBv.toNat posBv emitted ⋆ StepSceneAt descPtr sc ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepBufState bufPtr capBv.toNat pos' (emitted ++ stepEdgesBytes sc) ⋆
          StepSceneAt descPtr sc ⋆ R) m' →
        Q (pos', ()) m'

/-- 20. `brep_step_emit_hes(desc, buf, cap, pos) -> pos'`. -/
@[expose] public def brepStepEmitHesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (descPtr, bufPtr, capBv, posBv, ()) m Q _ =>
    ∃ (sc : StepSceneModel) (emitted : List UInt8) (R : Mem 64 → Prop),
      StepSceneValid sc ∧
      (StepBufState bufPtr capBv.toNat posBv emitted ⋆ StepSceneAt descPtr sc ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepBufState bufPtr capBv.toNat pos' (emitted ++ stepHesBytes sc) ⋆
          StepSceneAt descPtr sc ⋆ R) m' →
        Q (pos', ()) m'

/-- 21. `brep_step_emit_loop_one(desc, li, buf, cap, pos) -> pos'`. -/
@[expose] public def brepStepEmitLoopOneSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (descPtr, liBv, bufPtr, capBv, posBv, ()) m Q _ =>
    ∃ (sc : StepSceneModel) (emitted : List UInt8) (R : Mem 64 → Prop),
      StepSceneValid sc ∧ liBv.toNat < sc.loops.length ∧
      (StepBufState bufPtr capBv.toNat posBv emitted ⋆ StepSceneAt descPtr sc ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepBufState bufPtr capBv.toNat pos'
          (emitted ++ stepLoopOneBytes sc.verts.length sc.edges.length sc.hes.length
            liBv.toNat (sc.loops.getD liBv.toNat default)) ⋆
          StepSceneAt descPtr sc ⋆ R) m' →
        Q (pos', ()) m'

/-- 22. `brep_step_emit_loops(desc, buf, cap, pos) -> pos'`. -/
@[expose] public def brepStepEmitLoopsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (descPtr, bufPtr, capBv, posBv, ()) m Q _ =>
    ∃ (sc : StepSceneModel) (emitted : List UInt8) (R : Mem 64 → Prop),
      StepSceneValid sc ∧
      (StepBufState bufPtr capBv.toNat posBv emitted ⋆ StepSceneAt descPtr sc ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepBufState bufPtr capBv.toNat pos' (emitted ++ stepLoopsBytes sc) ⋆
          StepSceneAt descPtr sc ⋆ R) m' →
        Q (pos', ()) m'

/-- 23. `brep_step_emit_face_frame(desc, fi, buf, cap, pos) -> pos'`. -/
@[expose] public def brepStepEmitFaceFrameSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (descPtr, fiBv, bufPtr, capBv, posBv, ()) m Q _ =>
    ∃ (sc : StepSceneModel) (emitted : List UInt8) (R : Mem 64 → Prop),
      StepSceneValid sc ∧ fiBv.toNat < sc.faces.length ∧
      (StepBufState bufPtr capBv.toNat posBv emitted ⋆ StepSceneAt descPtr sc ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepBufState bufPtr capBv.toNat pos'
          (emitted ++ stepFaceFrameBytes sc.verts.length sc.edges.length sc.hes.length
            sc.loops.length fiBv.toNat (sc.faces.getD fiBv.toNat default)) ⋆
          StepSceneAt descPtr sc ⋆ R) m' →
        Q (pos', ()) m'

/-- 24. `brep_step_emit_face_surf(desc, fi, buf, cap, pos) -> pos'`. -/
@[expose] public def brepStepEmitFaceSurfSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (descPtr, fiBv, bufPtr, capBv, posBv, ()) m Q _ =>
    ∃ (sc : StepSceneModel) (emitted : List UInt8) (R : Mem 64 → Prop),
      StepSceneValid sc ∧ fiBv.toNat < sc.faces.length ∧
      (StepBufState bufPtr capBv.toNat posBv emitted ⋆ StepSceneAt descPtr sc ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepBufState bufPtr capBv.toNat pos'
          (emitted ++ stepFaceSurfBytes sc.verts.length sc.edges.length sc.hes.length
            sc.loops.length fiBv.toNat (sc.faces.getD fiBv.toNat default)) ⋆
          StepSceneAt descPtr sc ⋆ R) m' →
        Q (pos', ()) m'

/-- 25. `brep_step_emit_face_one(desc, fi, buf, cap, pos) -> pos'`. -/
@[expose] public def brepStepEmitFaceOneSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (descPtr, fiBv, bufPtr, capBv, posBv, ()) m Q _ =>
    ∃ (sc : StepSceneModel) (emitted : List UInt8) (R : Mem 64 → Prop),
      StepSceneValid sc ∧ fiBv.toNat < sc.faces.length ∧
      (StepBufState bufPtr capBv.toNat posBv emitted ⋆ StepSceneAt descPtr sc ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepBufState bufPtr capBv.toNat pos'
          (emitted ++ stepFaceOneBytes sc.verts.length sc.edges.length sc.hes.length
            sc.loops.length fiBv.toNat (sc.faces.getD fiBv.toNat default)) ⋆
          StepSceneAt descPtr sc ⋆ R) m' →
        Q (pos', ()) m'

/-- 26. `brep_step_emit_faces(desc, buf, cap, pos) -> pos'`. -/
@[expose] public def brepStepEmitFacesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (descPtr, bufPtr, capBv, posBv, ()) m Q _ =>
    ∃ (sc : StepSceneModel) (emitted : List UInt8) (R : Mem 64 → Prop),
      StepSceneValid sc ∧
      (StepBufState bufPtr capBv.toNat posBv emitted ⋆ StepSceneAt descPtr sc ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepBufState bufPtr capBv.toNat pos' (emitted ++ stepFacesBytes sc) ⋆
          StepSceneAt descPtr sc ⋆ R) m' →
        Q (pos', ()) m'

/-- 27. `brep_step_emit_shell_one(desc, si, buf, cap, pos) -> pos'`. -/
@[expose] public def brepStepEmitShellOneSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (descPtr, siBv, bufPtr, capBv, posBv, ()) m Q _ =>
    ∃ (sc : StepSceneModel) (emitted : List UInt8) (R : Mem 64 → Prop),
      StepSceneValid sc ∧ siBv.toNat < sc.nSheets ∧
      (StepBufState bufPtr capBv.toNat posBv emitted ⋆ StepSceneAt descPtr sc ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepBufState bufPtr capBv.toNat pos' (emitted ++ stepShellOneBytes sc siBv.toNat) ⋆
          StepSceneAt descPtr sc ⋆ R) m' →
        Q (pos', ()) m'

/-- 28. `brep_step_emit_shells(desc, buf, cap, pos) -> pos'`. -/
@[expose] public def brepStepEmitShellsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (descPtr, bufPtr, capBv, posBv, ()) m Q _ =>
    ∃ (sc : StepSceneModel) (emitted : List UInt8) (R : Mem 64 → Prop),
      StepSceneValid sc ∧
      (StepBufState bufPtr capBv.toNat posBv emitted ⋆ StepSceneAt descPtr sc ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepBufState bufPtr capBv.toNat pos' (emitted ++ stepShellsBytes sc) ⋆
          StepSceneAt descPtr sc ⋆ R) m' →
        Q (pos', ()) m'

/-! ## 9. `Spec.XFree` Contract — Tier E Top-Level Canonical Exporter (`29`) -/

/-- 29. `brep_step_export_canonical(desc, buf, cap, out_len) -> {0, 1, 6}`:
* `1` (`BREP_OK`): `StepSceneValid sc`, `(stepExportBytes sc).length ≤ cap`,
  `*out_len = (stepExportBytes sc).length`, and `buf[0..out_len)` holds exact `stepExportBytes sc`.
* `0` (`BREP_ERR_OOM`): capacity exceeded (`cap > stepMaxCap ∨ cap < (stepExportBytes sc).length`),
  `*out_len = 0`, `[buf, buf + cap)` preserved as a bounded `region`.
* `6` (`BREP_ERR_CERT_FAIL`): scene failed canonical topology/loop validation, `*out_len = 0`,
  `[buf, buf + cap)` preserved untouched as a `region`. -/
@[expose] public def brepStepExportCanonicalSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (descPtr, bufPtr, capBv, outLenPtr, ()) m Q _ =>
    ∃ (sc : StepSceneModel) (oldLen : BitVec 64) (R : Mem 64 → Prop),
      (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆ StepSceneAt descPtr sc ⋆ R) m ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 0#64 ∨ rc = 6#64) →
        (rc = 1#64 →
          StepSceneValid sc ∧
          capBv.toNat ≤ stepMaxCap ∧
          (stepExportBytes sc).length ≤ capBv.toNat ∧
          (bytes bufPtr (stepExportBytes sc) ⋆
            region (bufPtr + BitVec.ofNat 64 (stepExportBytes sc).length)
              (capBv.toNat - (stepExportBytes sc).length) ⋆
            cell64 outLenPtr (BitVec.ofNat 64 (stepExportBytes sc).length) ⋆
            StepSceneAt descPtr sc ⋆ R) m') →
        (rc = 0#64 →
          (stepMaxCap < capBv.toNat ∨
            (StepSceneValid sc ∧ capBv.toNat < (stepExportBytes sc).length)) ∧
          (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64 ⋆
            StepSceneAt descPtr sc ⋆ R) m') →
        (rc = 6#64 →
          capBv.toNat ≤ stepMaxCap ∧
          ¬ StepSceneValid sc ∧
          (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64 ⋆
            StepSceneAt descPtr sc ⋆ R) m') →
        Q (rc, ()) m'

/-- Full ordered specification table matching `brepStepExport_fns` (`29` functions). -/
@[expose] public def brepStepExportSpecs : List SpecEntry :=
  [ { name := "brep_step_put_chunk", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepStepPutChunkSpec }
  , { name := "brep_step_put_str16", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepStepPutStr16Spec }
  , { name := "brep_step_dec_len", as := [i64], rs := [i64],
      spec := brepStepDecLenSpec }
  , { name := "brep_step_put_u64", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepPutU64Spec }
  , { name := "brep_step_put_u64_zpad6", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepPutU64Zpad6Spec }
  , { name := "brep_step_put_u64_fixed6", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepPutU64Fixed6Spec }
  , { name := "brep_step_put_fixed6", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepPutFixed6Spec }
  , { name := "brep_step_put_ref", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepPutRefSpec }
  , { name := "brep_step_put_fixed6_sep", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepStepPutFixed6SepSpec }
  , { name := "brep_step_put_bool", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepPutBoolSpec }
  , { name := "brep_step_emit_root_prod", as := [i64, i64, i64], rs := [i64],
      spec := brepStepEmitRootProdSpec }
  , { name := "brep_step_emit_root_units", as := [i64, i64, i64], rs := [i64],
      spec := brepStepEmitRootUnitsSpec }
  , { name := "brep_step_emit_root_origin", as := [i64, i64, i64], rs := [i64],
      spec := brepStepEmitRootOriginSpec }
  , { name := "brep_step_emit_header", as := [i64, i64, i64], rs := [i64],
      spec := brepStepEmitHeaderSpec }
  , { name := "brep_step_emit_header_ap242", as := [i64, i64, i64], rs := [i64],
      spec := brepStepEmitHeaderAp242Spec }
  , { name := "brep_step_emit_footer", as := [i64, i64, i64], rs := [i64],
      spec := brepStepEmitFooterSpec }
  , { name := "brep_step_validate_verts_edges", as := [i64], rs := [i64],
      spec := brepStepValidateVertsEdgesSpec }
  , { name := "brep_step_validate_topo", as := [i64], rs := [i64],
      spec := brepStepValidateTopoSpec }
  , { name := "brep_step_validate_loops", as := [i64], rs := [i64],
      spec := brepStepValidateLoopsSpec }
  , { name := "brep_step_emit_vert_one", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepStepEmitVertOneSpec }
  , { name := "brep_step_emit_verts", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepEmitVertsSpec }
  , { name := "brep_step_emit_edge_one", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepStepEmitEdgeOneSpec }
  , { name := "brep_step_emit_edges", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepEmitEdgesSpec }
  , { name := "brep_step_emit_hes", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepEmitHesSpec }
  , { name := "brep_step_emit_loop_one", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepStepEmitLoopOneSpec }
  , { name := "brep_step_emit_loops", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepEmitLoopsSpec }
  , { name := "brep_step_emit_face_frame", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepStepEmitFaceFrameSpec }
  , { name := "brep_step_emit_face_surf", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepStepEmitFaceSurfSpec }
  , { name := "brep_step_emit_face_one", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepStepEmitFaceOneSpec }
  , { name := "brep_step_emit_faces", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepEmitFacesSpec }
  , { name := "brep_step_emit_shell_one", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepStepEmitShellOneSpec }
  , { name := "brep_step_emit_shells", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepEmitShellsSpec }
  , { name := "brep_step_export_canonical", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepExportCanonicalSpec }
  ]

end LeanQbe.T.Examples.BRep.Spec
