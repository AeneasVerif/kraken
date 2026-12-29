/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Ref.StepExportV3

/-!
# Pure Mathematical Reference Model for `NativeBRepStepImport`
  (`BRep/Ref/StepImport.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems/lemmas, `0` C0/Spec/Proof/ISA
imports, `100%` `@[expose]`, all `Rat` value defs marked `noncomputable def`, Lean 4.39
forward-compat) for the Dual-Arch Verified Pure-GPR ISO 10303-21 STEP Parser & Importer:
1. Exact `Rat` / `Int` fixed-point `S6` (`10^-6` mm) real-literal semantics with half-away-from-zero
   rounding (`stepImpRealExactRat`, `stepImpRoundHalfAwayS6`, `stepImpParseFixedS6Core`).
2. Single-pass ISO 10303-21 framing & sorted unique entity table indexer
   (`stepImpIndexEntitiesPure`, `StepImpEntSorted`, `StepImpIndexValid`).
3. 3D point/direction, `AXIS2_PLACEMENT_3D`, analytic/B-spline surface, `EDGE_CURVE` (with
   transparent `SURFACE_CURVE`/`SEAM_CURVE`/`BOUNDARY_CURVE` unwrapping), and top-level scene
   extraction models (`stepImpParsePoint3Pure`, `stepImpParseAx2Pure`, `stepImpParseSurfPure`,
   `stepImpParseEdgeCurvePure`, `stepImpExtractScenePure`, `StepImpSceneValid`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

@[expose] public section

/-! ## 1. Constants, Return Codes, Bounds & Entity-Kind Tags -/

def stepImpErr : BitVec 64 := 0xFFFFFFFFFFFFFFFF#64
def stepImpOkRc : Nat := 1
def stepImpErrCapRc : Nat := 5
def stepImpErrSyntaxRc : Nat := 6

def stepImpMaxLen : Nat := 0x04000000
def stepImpMaxEnts : Nat := 0x00100000
def stepImpMaxOut : Nat := 0x00100000
def stepImpMaxS6 : Nat := 999999999999999999
def stepImpMaxS6Div10 : Nat := 99999999999999999
def stepImpNoneIdx : Nat := 0xFFFFFFFF

def stepImpKNone : Nat := 0
def stepImpKOther : Nat := 1
def stepImpKCartesianPoint : Nat := 2
def stepImpKDirection : Nat := 3
def stepImpKVector : Nat := 4
def stepImpKAxis2Placement3D : Nat := 5
def stepImpKVertexPoint : Nat := 6
def stepImpKLine : Nat := 7
def stepImpKCircle : Nat := 8
def stepImpKEllipse : Nat := 9
def stepImpKBSplineCurve : Nat := 10
def stepImpKSurfaceCurve : Nat := 11
def stepImpKEdgeCurve : Nat := 12
def stepImpKOrientedEdge : Nat := 13
def stepImpKEdgeLoop : Nat := 14
def stepImpKFaceOuterBound : Nat := 15
def stepImpKFaceBound : Nat := 16
def stepImpKPlane : Nat := 17
def stepImpKCylindricalSurface : Nat := 18
def stepImpKConicalSurface : Nat := 19
def stepImpKSphericalSurface : Nat := 20
def stepImpKToroidalSurface : Nat := 21
def stepImpKBSplineSurface : Nat := 22
def stepImpKSurfaceOther : Nat := 23
def stepImpKAdvancedFace : Nat := 24
def stepImpKClosedShell : Nat := 25
def stepImpKOrientedClosedShell : Nat := 26
def stepImpKManifoldSolidBrep : Nat := 27
def stepImpKBrepWithVoids : Nat := 28
def stepImpKItemDefinedXform : Nat := 29
def stepImpKNauo : Nat := 30
def stepImpKRepRelXform : Nat := 31
def stepImpKProductDefinition : Nat := 32
def stepImpKStyledItem : Nat := 33
def stepImpKColourRgb : Nat := 34
def stepImpKOpenShell : Nat := 35

/-! ## 2. Pure Data Models (Mirroring LP64 C0 Structs) -/

/-- Sorted entity index record (`BrepStepImpEnt`, 16 B). -/
structure StepImpEntModel where
  entityId : Nat
  kind : Nat
  payloadOff : Nat
  payloadLen : Nat
  deriving Inhabited, DecidableEq

/-- 3D `S6` (`10^-6` mm) vector/point (`BrepStepImpVec3`, 24 B). -/
structure StepImpVec3Model where
  xS6 : Int
  yS6 : Int
  zS6 : Int
  deriving Inhabited, DecidableEq

/-- `AXIS2_PLACEMENT_3D` frame (`BrepStepImpAx2`, 72 B). -/
structure StepImpAx2Model where
  orig : StepImpVec3Model
  ax : StepImpVec3Model
  refDir : StepImpVec3Model
  deriving Inhabited, DecidableEq

/-- Canonical resolved surface (`BrepStepImpSurf`, 104 B). -/
structure StepImpSurfModel where
  kind : Nat
  auxU : Nat
  auxV : Nat
  ax2 : StepImpAx2Model
  r1S6 : Int
  r2S6 : Int
  deriving Inhabited, DecidableEq

/-- Canonical resolved `EDGE_CURVE` (`BrepStepImpEdge`, 160 B). -/
structure StepImpEdgeModel where
  entityId : Nat
  curveKind : Nat
  sameSense : Nat
  bsDeg : Nat
  v0 : StepImpVec3Model
  v1 : StepImpVec3Model
  ax2 : StepImpAx2Model
  r1S6 : Int
  r2S6 : Int
  v0Id : Nat
  v1Id : Nat
  deriving Inhabited, DecidableEq

/-- Extracted `VERTEX_POINT` (`BrepStepImpVert`, 32 B). -/
structure StepImpVertModel where
  entityId : Nat
  cpId : Nat
  pt : StepImpVec3Model
  deriving Inhabited, DecidableEq

/-- Extracted `ADVANCED_FACE` (`BrepStepImpFace`, 128 B). -/
structure StepImpFaceModel where
  entityId : Nat
  shellIdx : Nat
  sameSense : Nat
  nBounds : Nat
  nEdges : Nat
  edgeStart : Nat
  surf : StepImpSurfModel
  deriving Inhabited, DecidableEq

/-- Extracted shell (`BrepStepImpShell`, 24 B). -/
structure StepImpShellModel where
  entityId : Nat
  solidIdx : Nat
  isVoid : Nat
  orient : Nat
  faceStart : Nat
  faceCnt : Nat
  deriving Inhabited, DecidableEq

/-- Extracted solid (`BrepStepImpSolid`, 16 B). -/
structure StepImpSolidModel where
  entityId : Nat
  isVoids : Nat
  shellStart : Nat
  shellCnt : Nat
  deriving Inhabited, DecidableEq

/-- Extracted `ITEM_DEFINED_TRANSFORMATION` (`BrepStepImpXform`, 160 B). -/
structure StepImpXformModel where
  entityId : Nat
  fromId : Nat
  toId : Nat
  fromAx2 : StepImpAx2Model
  toAx2 : StepImpAx2Model
  deriving Inhabited, DecidableEq

/-- Top-level extracted scene result (`BrepStepImpSceneOut`, 144 B). -/
structure StepImpSceneOutModel where
  verts : List StepImpVertModel
  edges : List StepImpEdgeModel
  faces : List StepImpFaceModel
  shells : List StepImpShellModel
  solids : List StepImpSolidModel
  xforms : List StepImpXformModel
  deriving Inhabited, DecidableEq

/-- Output buffer capacity descriptor for `brep_stepimp_extract_scene`. -/
structure StepImpSceneCaps where
  capVerts : Nat
  capEdges : Nat
  capFaces : Nat
  capShells : Nat
  capSolids : Nat
  capXforms : Nat
  deriving Inhabited, DecidableEq

/-- Extraction result status (ok / capacity / syntax). -/
inductive StepImpRes (α : Type) where
  | ok (val : α)
  | errCap
  | errSyntax
  deriving Inhabited, DecidableEq

/-! ## 3. Pure Lexical & Real-Literal Mathematical Semantics -/

def stepImpByteAt (raw : List UInt8) (i : Nat) : Nat :=
  (raw.getD i 0).toNat

def stepImpSkipCmtFuel (raw : List UInt8) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, pc =>
    if pc + 1 < raw.length then
      if stepImpByteAt raw pc == 42 && stepImpByteAt raw (pc + 1) == 47 then
        some (pc + 2)
      else stepImpSkipCmtFuel raw fuel (pc + 1)
    else none

def stepImpSkipWsFuel (raw : List UInt8) : Nat → Nat → Option Nat
  | 0, pos => some pos
  | fuel + 1, pos =>
    if pos < raw.length then
      let c := stepImpByteAt raw pos
      if c == 32 || c == 9 || c == 13 || c == 10 then
        stepImpSkipWsFuel raw fuel (pos + 1)
      else if c == 47 && pos + 1 < raw.length && stepImpByteAt raw (pos + 1) == 42 then
        match stepImpSkipCmtFuel raw (raw.length - (pos + 2)) (pos + 2) with
        | none => none
        | some pc' => stepImpSkipWsFuel raw fuel pc'
      else some pos
    else some pos

def stepImpSkipWs (raw : List UInt8) (pos : Nat) : Option Nat :=
  stepImpSkipWsFuel raw (raw.length - pos) pos

def stepImpSkipStrFuel (raw : List UInt8) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, pos =>
    if pos < raw.length then
      if stepImpByteAt raw pos == 39 then
        if pos + 1 < raw.length && stepImpByteAt raw (pos + 1) == 39 then
          stepImpSkipStrFuel raw fuel (pos + 2)
        else some (pos + 1)
      else stepImpSkipStrFuel raw fuel (pos + 1)
    else none

def stepImpSkipStr (raw : List UInt8) (pos : Nat) : Option Nat :=
  if pos < raw.length && stepImpByteAt raw pos == 39 then
    stepImpSkipStrFuel raw (raw.length - (pos + 1)) (pos + 1)
  else none

def stepImpSkipParensFuel (raw : List UInt8) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, pos, depth =>
    if depth == 0 then some pos
    else if pos < raw.length then
      let c := stepImpByteAt raw pos
      if c == 39 then
        match stepImpSkipStr raw pos with
        | none => none
        | some p' => stepImpSkipParensFuel raw fuel p' depth
      else if c == 47 && pos + 1 < raw.length && stepImpByteAt raw (pos + 1) == 42 then
        match stepImpSkipWs raw pos with
        | none => none
        | some p' => stepImpSkipParensFuel raw fuel p' depth
      else if c == 40 then
        stepImpSkipParensFuel raw fuel (pos + 1) (depth + 1)
      else if c == 41 then
        if depth == 1 then some (pos + 1)
        else stepImpSkipParensFuel raw fuel (pos + 1) (depth - 1)
      else stepImpSkipParensFuel raw fuel (pos + 1) depth
    else none

def stepImpSkipParens (raw : List UInt8) (pos : Nat) : Option Nat :=
  if pos < raw.length && stepImpByteAt raw pos == 40 then
    stepImpSkipParensFuel raw (raw.length - (pos + 1) + 1) (pos + 1) 1
  else none

def stepImpMatchChunkAux (raw : List UInt8) (pos packed : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | k, rem + 1 =>
    stepImpByteAt raw (pos + k) == (packed % 256) &&
    stepImpMatchChunkAux raw pos (packed / 256) (k + 1) rem

def stepImpMatchChunk (raw : List UInt8) (pos packed n : Nat) : Option Nat :=
  if n ≤ 8 && n ≤ raw.length && pos ≤ raw.length - n &&
     stepImpMatchChunkAux raw pos packed 0 n then
    some (pos + n)
  else none

def stepImpU64EndFuel (raw : List UInt8) (st : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, pos =>
    if pos < raw.length && 48 ≤ stepImpByteAt raw pos && stepImpByteAt raw pos ≤ 57 then
      if pos + 1 - st > 18 then none
      else stepImpU64EndFuel raw st fuel (pos + 1)
    else if pos == st then none
    else some pos

def stepImpU64End (raw : List UInt8) (pos : Nat) : Option Nat :=
  stepImpU64EndFuel raw pos 19 pos

def stepImpU64ValAux (raw : List UInt8) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, i, acc =>
    stepImpU64ValAux raw n (i + 1) (acc * 10 + (stepImpByteAt raw i - 48))

def stepImpU64Val (raw : List UInt8) (st en : Nat) : Nat :=
  stepImpU64ValAux raw (en - st) st 0

/-- Exact signed `Rat` value of a parsed decimal literal `(neg, intDigits, fracDigits, exp10)`
where `intDigits` and `fracDigits` are MSB-first decimal digits in `0..9`. -/
noncomputable def stepImpDigitsNat (ds : List Nat) : Nat :=
  ds.foldl (fun acc d => acc * 10 + d) 0

noncomputable def stepImpPow10Rat (e : Int) : Rat :=
  if e ≥ 0 then ((10 ^ e.toNat : Nat) : Rat)
  else (1 : Rat) / ((10 ^ (-e).toNat : Nat) : Rat)

noncomputable def stepImpRealExactRat (neg : Bool) (intDs fracDs : List Nat) (exp10 : Int) : Rat :=
  let magNum : Nat := stepImpDigitsNat (intDs ++ fracDs)
  let magRat : Rat := (magNum : Rat) * stepImpPow10Rat (exp10 - (fracDs.length : Int))
  if neg then -magRat else magRat

/-- Exact half-away-from-zero rounding of `q : Rat` to `10^-6` (`S6`) integer units:
`sign(q) * floor(|q| * 10^6 + 1/2)`. -/
noncomputable def stepImpRoundHalfAwayNat (q : Rat) : Nat :=
  let scaled := q * (1000000 : Rat) + (1 : Rat) / (2 : Rat)
  if scaled.num ≤ 0 then 0 else scaled.num.toNat / scaled.den

noncomputable def stepImpRoundHalfAwayS6 (q : Rat) : Int :=
  if q < 0 then -((stepImpRoundHalfAwayNat (-q) : Nat) : Int)
  else ((stepImpRoundHalfAwayNat q : Nat) : Int)

/-- Internal scanner state for `stepImpParseFixedS6Core` mirroring the C0 loops exactly. -/
structure StepImpRealScan where
  pos : Nat
  intDigits : Nat
  sig : Nat
  sigLen : Nat
  roundDg : Nat
  extra : Nat
  lsdExp : Int
  deriving Inhabited, DecidableEq

def stepImpScanIntFuel (raw : List UInt8) : Nat → StepImpRealScan → StepImpRealScan
  | 0, st => st
  | fuel + 1, st =>
    if st.pos < raw.length then
      let c := stepImpByteAt raw st.pos
      if 48 ≤ c && c ≤ 57 then
        let dg := c - 48
        let st' : StepImpRealScan :=
          if st.sigLen == 0 then
            if dg != 0 then
              { st with
                pos := st.pos + 1, intDigits := st.intDigits + 1,
                sig := dg, sigLen := 1, lsdExp := 0 }
            else { st with pos := st.pos + 1, intDigits := st.intDigits + 1 }
          else if st.sigLen < 18 then
            { st with
              pos := st.pos + 1, intDigits := st.intDigits + 1,
              sig := st.sig * 10 + dg, sigLen := st.sigLen + 1 }
          else
            { st with
              pos := st.pos + 1, intDigits := st.intDigits + 1,
              roundDg := if st.extra == 0 then dg else st.roundDg,
              extra := st.extra + 1, lsdExp := st.lsdExp + 1 }
        stepImpScanIntFuel raw fuel st'
      else st
    else st

def stepImpScanFracFuel (raw : List UInt8) : Nat → Int → StepImpRealScan → StepImpRealScan
  | 0, _, st => st
  | fuel + 1, fracPos, st =>
    if st.pos < raw.length then
      let c := stepImpByteAt raw st.pos
      if 48 ≤ c && c ≤ 57 then
        let dg := c - 48
        let fp' := fracPos + 1
        let st' : StepImpRealScan :=
          if st.sigLen == 0 then
            if dg != 0 then
              { st with pos := st.pos + 1, sig := dg, sigLen := 1, lsdExp := -fp' }
            else { st with pos := st.pos + 1 }
          else if st.sigLen < 18 then
            { st with
              pos := st.pos + 1, sig := st.sig * 10 + dg,
              sigLen := st.sigLen + 1, lsdExp := st.lsdExp - 1 }
          else
            { st with
              pos := st.pos + 1,
              roundDg := if st.extra == 0 then dg else st.roundDg,
              extra := st.extra + 1 }
        stepImpScanFracFuel raw fuel fp' st'
      else st
    else st

def stepImpScanExpFuel (raw : List UInt8) :
    Nat → Nat → Nat → Nat → Nat → Bool → (Nat × Nat × Nat × Bool)
  | 0, pos, ed, _, ev, huge => (pos, ed, ev, huge)
  | fuel + 1, pos, ed, esc, ev, huge =>
    if pos < raw.length then
      let c := stepImpByteAt raw pos
      if 48 ≤ c && c ≤ 57 then
        let dg := c - 48
        if esc > 0 || dg != 0 then
          if esc < 9 then
            stepImpScanExpFuel raw fuel (pos + 1) (ed + 1) (esc + 1) (ev * 10 + dg) huge
          else
            stepImpScanExpFuel raw fuel (pos + 1) (ed + 1) esc ev true
        else
          stepImpScanExpFuel raw fuel (pos + 1) (ed + 1) esc ev huge
      else (pos, ed, ev, huge)
    else (pos, ed, ev, huge)

def stepImpMulPow10Checked (sig : Nat) : Nat → Option Nat
  | 0 => some sig
  | k + 1 =>
    if sig > stepImpMaxS6Div10 then none
    else stepImpMulPow10Checked (sig * 10) k

def stepImpDivPow10 (sig : Nat) : Nat → Nat
  | 0 => sig
  | k + 1 => stepImpDivPow10 (sig / 10) k

/-- Pure reference model of `brep_stepimp_parse_fixed_s6_into`. -/
def stepImpParseFixedS6Core (raw : List UInt8) (pos0 : Nat) : Option (Int × Nat) :=
  if pos0 ≥ raw.length then none
  else
    let c0 := stepImpByteAt raw pos0
    let (neg, pos1) :=
      if c0 == 45 then (true, pos0 + 1)
      else if c0 == 43 then (false, pos0 + 1)
      else (false, pos0)
    let st1 := stepImpScanIntFuel raw (raw.length - pos1)
      { pos := pos1, intDigits := 0, sig := 0, sigLen := 0, roundDg := 0, extra := 0, lsdExp := 0 }
    if st1.intDigits == 0 then none
    else
      let st2 :=
        if st1.pos < raw.length && stepImpByteAt raw st1.pos == 46 then
          let pDot := st1.pos + 1
          stepImpScanFracFuel raw (raw.length - pDot) 0 { st1 with pos := pDot }
        else st1
      let expRes : Option (Nat × Int × Bool × Bool) :=
        if st2.pos < raw.length &&
           (stepImpByteAt raw st2.pos == 69 || stepImpByteAt raw st2.pos == 101) then
          let pe0 := st2.pos + 1
          let (eneg, pe1) :=
            if pe0 < raw.length && stepImpByteAt raw pe0 == 45 then (true, pe0 + 1)
            else if pe0 < raw.length && stepImpByteAt raw pe0 == 43 then (false, pe0 + 1)
            else (false, pe0)
          let (pe2, ed, ev, huge) := stepImpScanExpFuel raw (raw.length - pe1) pe1 0 0 0 false
          if ed == 0 then none
          else some (pe2, if eneg then -(ev : Int) else (ev : Int), eneg, huge)
        else some (st2.pos, 0, false, false)
      match expRes with
      | none => none
      | some (posEnd, eVal, eneg, huge) =>
        if st2.sigLen == 0 then some (0, posEnd)
        else if huge then
          if eneg then some (0, posEnd) else none
        else
          let shift : Int := st2.lsdExp + eVal + 6
          let magOpt : Option Nat :=
            if shift > 0 then
              if st2.sigLen == 18 || shift > 18 then none
              else stepImpMulPow10Checked st2.sig shift.toNat
            else if shift == 0 then
              if st2.roundDg ≥ 5 then
                if st2.sig ≥ stepImpMaxS6 then none else some (st2.sig + 1)
              else some st2.sig
            else
              let k := (-shift).toNat
              if k ≥ 19 then some 0
              else
                let s := stepImpDivPow10 st2.sig (k - 1)
                let q := s / 10
                let rem := s % 10
                some (if rem ≥ 5 then q + 1 else q)
          match magOpt with
          | none => none
          | some mag =>
            let val : Int := if neg && mag != 0 then -(mag : Int) else (mag : Int)
            some (val, posEnd)

/-! ## 4. Pure Keyword Classification, Framing & Sorted Entity Indexing -/

def stepImpPackKwAux (raw : List UInt8) (base : Nat) : Nat → Nat → Nat → Nat
  | _, 0, acc => acc
  | k, rem + 1, acc =>
    stepImpPackKwAux raw base (k + 1) rem (acc ||| (stepImpByteAt raw (base + k) <<< (k * 8)))

def stepImpPackKw (raw : List UInt8) (st kl widx : Nat) : Nat :=
  let base := widx * 8
  if base ≥ kl then 0
  else
    let rem := min 8 (kl - base)
    stepImpPackKwAux raw (st + base) 0 rem 0

def stepImpKwEndFuel (raw : List UInt8) : Nat → Nat → Nat
  | 0, pos => pos
  | fuel + 1, pos =>
    if pos < raw.length then
      let c := stepImpByteAt raw pos
      if (65 ≤ c && c ≤ 90) || (48 ≤ c && c ≤ 57) || c == 95 then
        stepImpKwEndFuel raw fuel (pos + 1)
      else pos
    else pos

def stepImpKwEnd (raw : List UInt8) (pos : Nat) : Option Nat :=
  if pos < raw.length then
    let c0 := stepImpByteAt raw pos
    if (65 ≤ c0 && c0 ≤ 90) || c0 == 95 then
      some (stepImpKwEndFuel raw (raw.length - (pos + 1)) (pos + 1))
    else none
  else none

def stepImpClassifyGeomKw (raw : List UInt8) (st kl : Nat) : Nat :=
  let w0 := stepImpPackKw raw st kl 0
  let w1 := stepImpPackKw raw st kl 1
  let w2 := stepImpPackKw raw st kl 2
  let w3 := stepImpPackKw raw st kl 3
  if kl == 15 && w0 == 0x4149534554524143 && w1 == 0x00544E494F505F4E then stepImpKCartesianPoint
  else if kl == 9 && w0 == 0x4F49544345524944 && w1 == 0x000000000000004E then stepImpKDirection
  else if kl == 6 && w0 == 0x0000524F54434556 then stepImpKVector
  else if kl == 18 && w0 == 0x4C505F3253495841 && w1 == 0x5F544E454D454341 &&
          w2 == 0x0000000000004433 then stepImpKAxis2Placement3D
  else if kl == 12 && w0 == 0x505F584554524556 && w1 == 0x00000000544E494F then
    stepImpKVertexPoint
  else if kl == 4 && w0 == 0x00000000454E494C then stepImpKLine
  else if kl == 6 && w0 == 0x0000454C43524943 then stepImpKCircle
  else if kl == 7 && w0 == 0x00455350494C4C45 then stepImpKEllipse
  else if kl == 25 && w0 == 0x454E494C50535F42 && w1 == 0x575F45565255435F &&
          w2 == 0x544F4E4B5F485449 && w3 == 0x0000000000000053 then stepImpKBSplineCurve
  else if kl == 13 && w0 == 0x5F45434146525553 && w1 == 0x0000004556525543 then
    stepImpKSurfaceCurve
  else if kl == 10 && w0 == 0x5255435F4D414553 && w1 == 0x0000000000004556 then
    stepImpKSurfaceCurve
  else if kl == 14 && w0 == 0x595241444E554F42 && w1 == 0x000045565255435F then
    stepImpKSurfaceCurve
  else if kl == 5 && w0 == 0x000000454E414C50 then stepImpKPlane
  else if kl == 19 && w0 == 0x4952444E494C5943 && w1 == 0x465255535F4C4143 &&
          w2 == 0x0000000000454341 then stepImpKCylindricalSurface
  else if kl == 15 && w0 == 0x5F4C4143494E4F43 && w1 == 0x0045434146525553 then
    stepImpKConicalSurface
  else if kl == 17 && w0 == 0x4143495245485053 && w1 == 0x4341465255535F4C &&
          w2 == 0x0000000000000045 then stepImpKSphericalSurface
  else if kl == 16 && w0 == 0x4C4144494F524F54 && w1 == 0x454341465255535F then
    stepImpKToroidalSurface
  else if kl == 27 && w0 == 0x454E494C50535F42 && w1 == 0x454341465255535F &&
          w2 == 0x4E4B5F485449575F && w3 == 0x000000000053544F then stepImpKBSplineSurface
  else if kl == 27 && w0 == 0x5F45434146525553 && w1 == 0x41454E494C5F464F &&
          w2 == 0x5355525458455F52 && w3 == 0x00000000004E4F49 then stepImpKSurfaceOther
  else if kl == 21 && w0 == 0x5F45434146525553 && w1 == 0x4C4F5645525F464F &&
          w2 == 0x0000004E4F495455 then stepImpKSurfaceOther
  else 0

def stepImpClassifyKw (raw : List UInt8) (st kl : Nat) : Nat :=
  let gk := stepImpClassifyGeomKw raw st kl
  if gk != 0 then gk
  else
    let w0 := stepImpPackKw raw st kl 0
    let w1 := stepImpPackKw raw st kl 1
    let w2 := stepImpPackKw raw st kl 2
    let w3 := stepImpPackKw raw st kl 3
    let w4 := stepImpPackKw raw st kl 4
    let w5 := stepImpPackKw raw st kl 5
    if kl == 10 && w0 == 0x5255435F45474445 && w1 == 0x0000000000004556 then stepImpKEdgeCurve
    else if kl == 13 && w0 == 0x4445544E4549524F && w1 == 0x000000454744455F then
      stepImpKOrientedEdge
    else if kl == 9 && w0 == 0x4F4F4C5F45474445 && w1 == 0x0000000000000050 then stepImpKEdgeLoop
    else if kl == 16 && w0 == 0x54554F5F45434146 && w1 == 0x444E554F425F5245 then
      stepImpKFaceOuterBound
    else if kl == 10 && w0 == 0x554F425F45434146 && w1 == 0x000000000000444E then
      stepImpKFaceBound
    else if kl == 13 && w0 == 0x4445434E41564441 && w1 == 0x000000454341465F then
      stepImpKAdvancedFace
    else if kl == 12 && w0 == 0x535F4445534F4C43 && w1 == 0x000000004C4C4548 then
      stepImpKClosedShell
    else if kl == 21 && w0 == 0x4445544E4549524F && w1 == 0x5F4445534F4C435F &&
            w2 == 0x0000004C4C454853 then stepImpKOrientedClosedShell
    else if kl == 10 && w0 == 0x4548535F4E45504F && w1 == 0x0000000000004C4C then
      stepImpKOpenShell
    else if kl == 19 && w0 == 0x444C4F46494E414D && w1 == 0x425F44494C4F535F &&
            w2 == 0x0000000000504552 then stepImpKManifoldSolidBrep
    else if kl == 15 && w0 == 0x5449575F50455242 && w1 == 0x005344494F565F48 then
      stepImpKBrepWithVoids
    else if kl == 27 && w0 == 0x4645445F4D455449 && w1 == 0x4152545F44454E49 &&
            w2 == 0x54414D524F46534E && w3 == 0x00000000004E4F49 then stepImpKItemDefinedXform
    else if kl == 30 && w0 == 0x5353415F5458454E && w1 == 0x53555F594C424D45 &&
            w2 == 0x5543434F5F454741 && w3 == 0x000045434E455252 then stepImpKNauo
    else if kl == 47 && w0 == 0x4E45534552504552 && w1 == 0x525F4E4F49544154 &&
            w2 == 0x534E4F4954414C45 && w3 == 0x485449575F504948 &&
            w4 == 0x4F46534E4152545F && w5 == 0x004E4F4954414D52 then stepImpKRepRelXform
    else if kl == 18 && w0 == 0x5F544355444F5250 && w1 == 0x4954494E49464544 &&
            w2 == 0x0000000000004E4F then stepImpKProductDefinition
    else if kl == 11 && w0 == 0x495F44454C595453 && w1 == 0x00000000004D4554 then
      stepImpKStyledItem
    else if kl == 10 && w0 == 0x525F52554F4C4F43 && w1 == 0x0000000000004247 then
      stepImpKColourRgb
    else stepImpKOther

def stepImpClassifyComplexFuel (raw : List UInt8) (lim : Nat) : Nat → Nat → Nat → Nat
  | 0, _, kind => kind
  | fuel + 1, pos, kind =>
    if pos < lim then
      match stepImpSkipWs raw pos with
      | none => kind
      | some p =>
        if p ≥ lim then kind
        else
          match stepImpKwEnd raw p with
          | none => stepImpKNone
          | some kwEn =>
            if kwEn > lim then stepImpKNone
            else
              let kl := kwEn - p
              let ck := stepImpClassifyKw raw p kl
              let kind' :=
                if ck == stepImpKBSplineCurve || ck == stepImpKBSplineSurface ||
                   ck == stepImpKRepRelXform then ck
                else if kl == 14 &&
                        stepImpPackKw raw p kl 0 == 0x454E494C50535F42 &&
                        stepImpPackKw raw p kl 1 == 0x000045565255435F then
                  if kind == stepImpKOther then stepImpKBSplineCurve else kind
                else if kl == 16 &&
                        stepImpPackKw raw p kl 0 == 0x454E494C50535F42 &&
                        stepImpPackKw raw p kl 1 == 0x454341465255535F then
                  if kind == stepImpKOther then stepImpKBSplineSurface else kind
                else kind
              match stepImpSkipWs raw kwEn with
              | none => stepImpKNone
              | some ap =>
                if ap ≥ lim || stepImpByteAt raw ap != 40 then stepImpKNone
                else
                  match stepImpSkipParens raw ap with
                  | none => stepImpKNone
                  | some apEn =>
                    if apEn > lim then stepImpKNone
                    else stepImpClassifyComplexFuel raw lim fuel apEn kind'
    else kind

def stepImpClassifyComplex (raw : List UInt8) (st en : Nat) : Nat :=
  stepImpClassifyComplexFuel raw (en - 1) (en - st) (st + 1) stepImpKOther

def stepImpHdrLoopFuel (raw : List UInt8) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, pos =>
    match stepImpSkipWs raw pos with
    | none => none
    | some p =>
      if p ≥ raw.length then none
      else
        match stepImpMatchChunk raw p 0x003B434553444E45 7 with
        | some pEnd => some pEnd
        | none =>
          match stepImpKwEnd raw p with
          | none => none
          | some kwEn =>
            match stepImpSkipWs raw kwEn with
            | none => none
            | some p1 =>
              match stepImpSkipParens raw p1 with
              | none => none
              | some p2 =>
                match stepImpSkipWs raw p2 with
                | none => none
                | some p3 =>
                  match stepImpMatchChunk raw p3 59 1 with
                  | none => none
                  | some p4 => stepImpHdrLoopFuel raw fuel p4

def stepImpCheckFraming (raw : List UInt8) : Option Nat := do
  let p0 ← stepImpSkipWs raw 0
  let p1 ← stepImpMatchChunk raw p0 0x303330312D4F5349 8
  let p2 ← stepImpMatchChunk raw p1 0x0000003B31322D33 5
  let p3 ← stepImpSkipWs raw p2
  let p4 ← stepImpMatchChunk raw p3 0x003B524544414548 7
  let p5 ← stepImpHdrLoopFuel raw (raw.length - p4 + 1) p4
  let p6 ← stepImpSkipWs raw p5
  stepImpMatchChunk raw p6 0x0000003B41544144 5

/-- Strictly ascending `entityId` invariant over an entity index table. -/
def StepImpEntSorted (ents : List StepImpEntModel) : Prop :=
  ∀ i j, i < j → j < ents.length →
    (ents.getD i default).entityId < (ents.getD j default).entityId

/-- In-bounds payload slice invariant for every indexed entity record. -/
def StepImpEntSlicesOk (len : Nat) (ents : List StepImpEntModel) : Prop :=
  ∀ i, i < ents.length →
    let e := ents.getD i default
    1 ≤ e.entityId ∧ e.entityId < 2 ^ 32 ∧
    e.kind ≠ stepImpKNone ∧
    e.payloadOff + e.payloadLen ≤ len

/-- Complete structural validity of an entity index over `raw`. -/
def StepImpIndexValid (raw : List UInt8) (ents : List StepImpEntModel) : Prop :=
  raw.length ≤ stepImpMaxLen ∧ ents.length ≤ stepImpMaxEnts ∧
  StepImpEntSorted ents ∧ StepImpEntSlicesOk raw.length ents

def stepImpFindEntityFuel (ents : List StepImpEntModel) (eid : Nat) :
    Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := lo + (hi - lo) / 2
      let midId := (ents.getD mid default).entityId
      if midId == eid then some mid
      else if midId < eid then stepImpFindEntityFuel ents eid fuel (mid + 1) hi
      else stepImpFindEntityFuel ents eid fuel lo mid
    else none

def stepImpFindEntity (ents : List StepImpEntModel) (eid : Nat) : Option Nat :=
  stepImpFindEntityFuel ents eid (ents.length + 1) 0 ents.length

def stepImpInsertSorted (ents : List StepImpEntModel) (e : StepImpEntModel) :
    Option (List StepImpEntModel) :=
  match ents with
  | [] => some [e]
  | x :: xs =>
    if x.entityId == e.entityId then none
    else if x.entityId < e.entityId then
      (stepImpInsertSorted xs e).map (x :: ·)
    else some (e :: x :: xs)

def stepImpIndexLoopFuel (raw : List UInt8) (cap : Nat) :
    Nat → Nat → List StepImpEntModel → StepImpRes (List StepImpEntModel)
  | 0, _, _ => .errSyntax
  | fuel + 1, pos, acc =>
    match stepImpSkipWs raw pos with
    | none => .errSyntax
    | some p =>
      if p ≥ raw.length then .errSyntax
      else if stepImpByteAt raw p == 35 then
        match stepImpU64End raw (p + 1) with
        | none => .errSyntax
        | some idEn =>
          let eid := stepImpU64Val raw (p + 1) idEn
          if eid == 0 || eid > 0xFFFFFFFF then .errSyntax
          else
            match (do
              let p1 ← stepImpSkipWs raw idEn
              let p2 ← stepImpMatchChunk raw p1 61 1
              stepImpSkipWs raw p2) with
            | none => .errSyntax
            | some pBody =>
              if pBody ≥ raw.length then .errSyntax
              else
                let recRes : Option (Nat × Nat × Nat) :=
                  if stepImpByteAt raw pBody == 40 then
                    match stepImpSkipParens raw pBody with
                    | none => none
                    | some pEn =>
                      let k := stepImpClassifyComplex raw pBody pEn
                      if k == stepImpKNone then none else some (k, pBody, pEn)
                  else
                    match stepImpKwEnd raw pBody with
                    | none => none
                    | some kwEn =>
                      let k := stepImpClassifyKw raw pBody (kwEn - pBody)
                      match stepImpSkipWs raw kwEn with
                      | none => none
                      | some pOff =>
                        match stepImpSkipParens raw pOff with
                        | none => none
                        | some pEn => some (k, pOff, pEn)
                match recRes with
                | none => .errSyntax
                | some (k, pOff, pEn) =>
                  match (do
                    let p3 ← stepImpSkipWs raw pEn
                    stepImpMatchChunk raw p3 59 1) with
                  | none => .errSyntax
                  | some pNext =>
                    if acc.length ≥ cap then .errCap
                    else
                      let ent : StepImpEntModel :=
                        { entityId := eid, kind := k, payloadOff := pOff,
                          payloadLen := pEn - pOff }
                      match stepImpInsertSorted acc ent with
                      | none => .errSyntax
                      | some acc' => stepImpIndexLoopFuel raw cap fuel pNext acc'
      else
        match (do
          let p1 ← stepImpMatchChunk raw p 0x003B434553444E45 7
          let p2 ← stepImpSkipWs raw p1
          let p3 ← stepImpMatchChunk raw p2 0x2D4F53492D444E45 8
          let p4 ← stepImpMatchChunk raw p3 0x31322D3330333031 8
          let p5 ← stepImpMatchChunk raw p4 59 1
          stepImpSkipWs raw p5) with
        | some pFin => if pFin == raw.length then .ok acc else .errSyntax
        | none => .errSyntax

def stepImpIndexEntitiesPure (raw : List UInt8) (cap : Nat) : StepImpRes (List StepImpEntModel) :=
  if raw.length > stepImpMaxLen || cap > stepImpMaxEnts then .errSyntax
  else
    match stepImpCheckFraming raw with
    | none => .errSyntax
    | some pData => stepImpIndexLoopFuel raw cap (raw.length - pData + 1) pData []

/-! ## 5. Pure Geometric Parsers & Scene Extractor -/

def stepImpSkipOpenName (raw : List UInt8) (pos : Nat) : Option Nat := do
  let p0 ← stepImpSkipWs raw pos
  let p1 ← stepImpMatchChunk raw p0 40 1
  let p2 ← stepImpSkipWs raw p1
  let p3 ← stepImpSkipStr raw p2
  let p4 ← stepImpSkipWs raw p3
  let p5 ← stepImpMatchChunk raw p4 44 1
  stepImpSkipWs raw p5

def stepImpParseRef (raw : List UInt8) (pos : Nat) : Option (Nat × Nat) := do
  let p0 ← stepImpSkipWs raw pos
  if p0 ≥ raw.length || stepImpByteAt raw p0 != 35 then none
  else
    let en ← stepImpU64End raw (p0 + 1)
    let id := stepImpU64Val raw (p0 + 1) en
    if id == 0 || id > 0xFFFFFFFF then none else some (id, en)

def stepImpParseBool (raw : List UInt8) (pos : Nat) : Option (Nat × Nat) := do
  let p0 ← stepImpSkipWs raw pos
  if p0 + 3 > raw.length then none
  else if stepImpByteAt raw p0 != 46 || stepImpByteAt raw (p0 + 2) != 46 then none
  else
    let ch := stepImpByteAt raw (p0 + 1)
    if ch == 84 then some (1, p0 + 3)
    else if ch == 70 then some (0, p0 + 3)
    else none

def stepImpFindComplexBSplineFuel (raw : List UInt8) (lim : Nat) (isSurf : Bool) :
    Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, pos =>
    if pos < lim then
      match stepImpSkipWs raw pos with
      | none => none
      | some p =>
        if p ≥ lim then none
        else
          match stepImpKwEnd raw p with
          | none => none
          | some kwEn =>
            if kwEn > lim then none
            else
              let kl := kwEn - p
              match stepImpSkipWs raw kwEn with
              | none => none
              | some ap =>
                if ap ≥ lim || stepImpByteAt raw ap != 40 then none
                else if !isSurf && kl == 14 &&
                        stepImpPackKw raw p kl 0 == 0x454E494C50535F42 &&
                        stepImpPackKw raw p kl 1 == 0x000045565255435F then
                  some (ap + 1)
                else if isSurf && kl == 16 &&
                        stepImpPackKw raw p kl 0 == 0x454E494C50535F42 &&
                        stepImpPackKw raw p kl 1 == 0x454341465255535F then
                  some (ap + 1)
                else
                  match stepImpSkipParens raw ap with
                  | none => none
                  | some apEn =>
                    if apEn > lim then none
                    else stepImpFindComplexBSplineFuel raw lim isSurf fuel apEn
    else none

def stepImpFindComplexBSpline (raw : List UInt8) (st en : Nat) (isSurf : Bool) : Option Nat :=
  stepImpFindComplexBSplineFuel raw (en - 1) isSurf (en - st) (st + 1)

def stepImpParsePoint3Pure (raw : List UInt8) (off : Nat) : Option StepImpVec3Model := do
  if raw.length > stepImpMaxLen || off ≥ raw.length then none
  let p0 ← stepImpSkipWs raw off
  if p0 ≥ raw.length then none
  let p1 ← if stepImpByteAt raw p0 != 40 then stepImpKwEnd raw p0 else some p0
  let p2 ← stepImpSkipOpenName raw p1
  let p3 ← stepImpMatchChunk raw p2 40 1
  let p4 ← stepImpSkipWs raw p3
  let (x, p5) ← stepImpParseFixedS6Core raw p4
  let p6 ← stepImpSkipWs raw p5
  let p7 ← stepImpMatchChunk raw p6 44 1
  let p8 ← stepImpSkipWs raw p7
  let (y, p9) ← stepImpParseFixedS6Core raw p8
  let p10 ← stepImpSkipWs raw p9
  let p11 ← stepImpMatchChunk raw p10 44 1
  let p12 ← stepImpSkipWs raw p11
  let (z, p13) ← stepImpParseFixedS6Core raw p12
  let p14 ← stepImpSkipWs raw p13
  let p15 ← stepImpMatchChunk raw p14 41 1
  let p16 ← stepImpSkipWs raw p15
  let _ ← stepImpMatchChunk raw p16 41 1
  some { xS6 := x, yS6 := y, zS6 := z }

def stepImpDefaultAx : StepImpVec3Model := { xS6 := 0, yS6 := 0, zS6 := 1000000 }
def stepImpDefaultRef : StepImpVec3Model := { xS6 := 1000000, yS6 := 0, zS6 := 0 }

def stepImpParseAx2Pure (raw : List UInt8) (ents : List StepImpEntModel) (eid : Nat) :
    Option StepImpAx2Model := do
  if raw.length > stepImpMaxLen || ents.length > stepImpMaxEnts then none
  let ei ← stepImpFindEntity ents eid
  let ent := ents.getD ei default
  if ent.kind != stepImpKAxis2Placement3D then none
  let p0 ← stepImpSkipOpenName raw ent.payloadOff
  let (locId, p1) ← stepImpParseRef raw p0
  let locI ← stepImpFindEntity ents locId
  let locEnt := ents.getD locI default
  if locEnt.kind != stepImpKCartesianPoint then none
  let orig ← stepImpParsePoint3Pure raw locEnt.payloadOff
  let p2 ← stepImpSkipWs raw p1
  if p2 ≥ raw.length then none
  if stepImpByteAt raw p2 == 41 then
    some { orig := orig, ax := stepImpDefaultAx, refDir := stepImpDefaultRef }
  else
    let p3 ← stepImpMatchChunk raw p2 44 1
    let p4 ← stepImpSkipWs raw p3
    if p4 ≥ raw.length then none
    let (ax, p5) ←
      if stepImpByteAt raw p4 == 36 then some (stepImpDefaultAx, p4 + 1)
      else do
        let (axId, pAx) ← stepImpParseRef raw p4
        let axI ← stepImpFindEntity ents axId
        let axEnt := ents.getD axI default
        if axEnt.kind != stepImpKDirection then none
        let v ← stepImpParsePoint3Pure raw axEnt.payloadOff
        some (v, pAx)
    let p6 ← stepImpSkipWs raw p5
    if p6 ≥ raw.length then none
    if stepImpByteAt raw p6 == 41 then
      some { orig := orig, ax := ax, refDir := stepImpDefaultRef }
    else
      let p7 ← stepImpMatchChunk raw p6 44 1
      let p8 ← stepImpSkipWs raw p7
      if p8 ≥ raw.length then none
      let (refDir, p9) ←
        if stepImpByteAt raw p8 == 36 then some (stepImpDefaultRef, p8 + 1)
        else do
          let (rId, pR) ← stepImpParseRef raw p8
          let rI ← stepImpFindEntity ents rId
          let rEnt := ents.getD rI default
          if rEnt.kind != stepImpKDirection then none
          let v ← stepImpParsePoint3Pure raw rEnt.payloadOff
          some (v, pR)
      let p10 ← stepImpSkipWs raw p9
      let _ ← stepImpMatchChunk raw p10 41 1
      some { orig := orig, ax := ax, refDir := refDir }

def stepImpZeroAx2 : StepImpAx2Model :=
  { orig := { xS6 := 0, yS6 := 0, zS6 := 0 },
    ax := { xS6 := 0, yS6 := 0, zS6 := 0 },
    refDir := { xS6 := 0, yS6 := 0, zS6 := 0 } }

def stepImpParseSurfPure (raw : List UInt8) (ents : List StepImpEntModel) (eid : Nat) :
    Option StepImpSurfModel := do
  if raw.length > stepImpMaxLen || ents.length > stepImpMaxEnts then none
  let ei ← stepImpFindEntity ents eid
  let ent := ents.getD ei default
  let k := ent.kind
  if k == stepImpKPlane || k == stepImpKCylindricalSurface ||
     k == stepImpKConicalSurface || k == stepImpKSphericalSurface ||
     k == stepImpKToroidalSurface then
    let p0 ← stepImpSkipOpenName raw ent.payloadOff
    let (axId, p1) ← stepImpParseRef raw p0
    let ax2 ← stepImpParseAx2Pure raw ents axId
    let p2 ← stepImpSkipWs raw p1
    if k == stepImpKPlane then
      let _ ← stepImpMatchChunk raw p2 41 1
      some { kind := k, auxU := 0, auxV := 0, ax2 := ax2, r1S6 := 0, r2S6 := 0 }
    else
      let p3 ← stepImpMatchChunk raw p2 44 1
      let p4 ← stepImpSkipWs raw p3
      let (r1, p5) ← stepImpParseFixedS6Core raw p4
      let p6 ← stepImpSkipWs raw p5
      if k == stepImpKConicalSurface || k == stepImpKToroidalSurface then
        let p7 ← stepImpMatchChunk raw p6 44 1
        let p8 ← stepImpSkipWs raw p7
        let (r2, p9) ← stepImpParseFixedS6Core raw p8
        let p10 ← stepImpSkipWs raw p9
        let _ ← stepImpMatchChunk raw p10 41 1
        some { kind := k, auxU := 0, auxV := 0, ax2 := ax2, r1S6 := r1, r2S6 := r2 }
      else
        let _ ← stepImpMatchChunk raw p6 41 1
        some { kind := k, auxU := 0, auxV := 0, ax2 := ax2, r1S6 := r1, r2S6 := 0 }
  else if k == stepImpKBSplineSurface then
    let p0 ←
      match stepImpSkipOpenName raw ent.payloadOff with
      | some p => some p
      | none =>
        if ent.payloadOff + ent.payloadLen ≤ raw.length && ent.payloadLen ≥ 2 then
          stepImpFindComplexBSpline raw ent.payloadOff (ent.payloadOff + ent.payloadLen) true
        else none
    let p1 ← stepImpSkipWs raw p0
    let uEn ← stepImpU64End raw p1
    let ud := stepImpU64Val raw p1 uEn
    let p2 ← stepImpSkipWs raw uEn
    let p3 ← stepImpMatchChunk raw p2 44 1
    let p4 ← stepImpSkipWs raw p3
    let vEn ← stepImpU64End raw p4
    let vd := stepImpU64Val raw p4 vEn
    some { kind := k, auxU := ud % 2 ^ 32, auxV := vd % 2 ^ 32,
           ax2 := stepImpZeroAx2, r1S6 := 0, r2S6 := 0 }
  else if k == stepImpKSurfaceOther then
    let p0 ← stepImpSkipOpenName raw ent.payloadOff
    let (id1, p1) ← stepImpParseRef raw p0
    let p2 ← stepImpSkipWs raw p1
    let p3 ← stepImpMatchChunk raw p2 44 1
    let (id2, _) ← stepImpParseRef raw p3
    some { kind := k, auxU := id1, auxV := id2,
           ax2 := stepImpZeroAx2, r1S6 := 0, r2S6 := 0 }
  else none

def stepImpParseEdgeCurvePure (raw : List UInt8) (ents : List StepImpEntModel) (eid : Nat) :
    Option StepImpEdgeModel := do
  if raw.length > stepImpMaxLen || ents.length > stepImpMaxEnts then none
  let ei ← stepImpFindEntity ents eid
  let ent := ents.getD ei default
  if ent.kind != stepImpKEdgeCurve then none
  let p0 ← stepImpSkipOpenName raw ent.payloadOff
  let (v0Id, p1) ← stepImpParseRef raw p0
  let p2 ← stepImpSkipWs raw p1
  let p3 ← stepImpMatchChunk raw p2 44 1
  let (v1Id, p4) ← stepImpParseRef raw p3
  let p5 ← stepImpSkipWs raw p4
  let p6 ← stepImpMatchChunk raw p5 44 1
  let (gId, p7) ← stepImpParseRef raw p6
  let p8 ← stepImpSkipWs raw p7
  let p9 ← stepImpMatchChunk raw p8 44 1
  let (ss, p10) ← stepImpParseBool raw p9
  let p11 ← stepImpSkipWs raw p10
  let _ ← stepImpMatchChunk raw p11 41 1
  let v0I ← stepImpFindEntity ents v0Id
  let v1I ← stepImpFindEntity ents v1Id
  let v0E := ents.getD v0I default
  let v1E := ents.getD v1I default
  if v0E.kind != stepImpKVertexPoint || v1E.kind != stepImpKVertexPoint then none
  let (cp0Id, _) ← stepImpSkipOpenName raw v0E.payloadOff >>= stepImpParseRef raw
  let (cp1Id, _) ← stepImpSkipOpenName raw v1E.payloadOff >>= stepImpParseRef raw
  let cp0I ← stepImpFindEntity ents cp0Id
  let cp1I ← stepImpFindEntity ents cp1Id
  let cp0E := ents.getD cp0I default
  let cp1E := ents.getD cp1I default
  if cp0E.kind != stepImpKCartesianPoint || cp1E.kind != stepImpKCartesianPoint then none
  let v0 ← stepImpParsePoint3Pure raw cp0E.payloadOff
  let v1 ← stepImpParsePoint3Pure raw cp1E.payloadOff
  let gi0 ← stepImpFindEntity ents gId
  let gEnt0 := ents.getD gi0 default
  let gi ←
    if gEnt0.kind == stepImpKSurfaceCurve then do
      let (scId, _) ← stepImpSkipOpenName raw gEnt0.payloadOff >>= stepImpParseRef raw
      stepImpFindEntity ents scId
    else some gi0
  let gEnt := ents.getD gi default
  let gk := gEnt.kind
  if gk == stepImpKLine then
    let lp0 ← stepImpSkipOpenName raw gEnt.payloadOff
    let (ptId, lp1) ← stepImpParseRef raw lp0
    let lp2 ← stepImpSkipWs raw lp1
    let lp3 ← stepImpMatchChunk raw lp2 44 1
    let (vecId, _) ← stepImpParseRef raw lp3
    let ptI ← stepImpFindEntity ents ptId
    let vecI ← stepImpFindEntity ents vecId
    let ptE := ents.getD ptI default
    let vecE := ents.getD vecI default
    if ptE.kind != stepImpKCartesianPoint || vecE.kind != stepImpKVector then none
    let orig ← stepImpParsePoint3Pure raw ptE.payloadOff
    let vp0 ← stepImpSkipOpenName raw vecE.payloadOff
    let (dirId, vp1) ← stepImpParseRef raw vp0
    let dirI ← stepImpFindEntity ents dirId
    let dirE := ents.getD dirI default
    if dirE.kind != stepImpKDirection then none
    let ax ← stepImpParsePoint3Pure raw dirE.payloadOff
    let vp2 ← stepImpSkipWs raw vp1
    let vp3 ← stepImpMatchChunk raw vp2 44 1
    let vp4 ← stepImpSkipWs raw vp3
    let (mag, _) ← stepImpParseFixedS6Core raw vp4
    some { entityId := eid, curveKind := gk, sameSense := ss, bsDeg := 0,
           v0 := v0, v1 := v1,
           ax2 := { orig := orig, ax := ax, refDir := { xS6 := 0, yS6 := 0, zS6 := 0 } },
           r1S6 := mag, r2S6 := 0, v0Id := v0Id, v1Id := v1Id }
  else if gk == stepImpKCircle || gk == stepImpKEllipse then
    let cp0 ← stepImpSkipOpenName raw gEnt.payloadOff
    let (axId, cp1) ← stepImpParseRef raw cp0
    let ax2 ← stepImpParseAx2Pure raw ents axId
    let cp2 ← stepImpSkipWs raw cp1
    let cp3 ← stepImpMatchChunk raw cp2 44 1
    let cp4 ← stepImpSkipWs raw cp3
    let (r1, cp5) ← stepImpParseFixedS6Core raw cp4
    let cp6 ← stepImpSkipWs raw cp5
    if gk == stepImpKEllipse then
      let cp7 ← stepImpMatchChunk raw cp6 44 1
      let cp8 ← stepImpSkipWs raw cp7
      let (r2, cp9) ← stepImpParseFixedS6Core raw cp8
      let cp10 ← stepImpSkipWs raw cp9
      let _ ← stepImpMatchChunk raw cp10 41 1
      some { entityId := eid, curveKind := gk, sameSense := ss, bsDeg := 0,
             v0 := v0, v1 := v1, ax2 := ax2, r1S6 := r1, r2S6 := r2,
             v0Id := v0Id, v1Id := v1Id }
    else
      let _ ← stepImpMatchChunk raw cp6 41 1
      some { entityId := eid, curveKind := gk, sameSense := ss, bsDeg := 0,
             v0 := v0, v1 := v1, ax2 := ax2, r1S6 := r1, r2S6 := 0,
             v0Id := v0Id, v1Id := v1Id }
  else if gk == stepImpKBSplineCurve then
    let bp0 ←
      match stepImpSkipOpenName raw gEnt.payloadOff with
      | some p => some p
      | none =>
        if gEnt.payloadOff + gEnt.payloadLen ≤ raw.length && gEnt.payloadLen ≥ 2 then
          stepImpFindComplexBSpline raw gEnt.payloadOff (gEnt.payloadOff + gEnt.payloadLen) false
        else none
    let bp1 ← stepImpSkipWs raw bp0
    let dEn ← stepImpU64End raw bp1
    let deg := stepImpU64Val raw bp1 dEn
    some { entityId := eid, curveKind := gk, sameSense := ss, bsDeg := deg % 2 ^ 32,
           v0 := v0, v1 := v1, ax2 := stepImpZeroAx2, r1S6 := 0, r2S6 := 0,
           v0Id := v0Id, v1Id := v1Id }
  else none

def stepImpExtractLoopEdgesFuel (raw : List UInt8) (ents : List StepImpEntModel)
    (caps : StepImpSceneCaps) :
    Nat → Nat → StepImpSceneOutModel → StepImpRes StepImpSceneOutModel
  | 0, _, _ => .errSyntax
  | fuel + 1, elP, st =>
    match stepImpParseRef raw elP with
    | none => .errSyntax
    | some (oeId, pAfterRef) =>
      match stepImpFindEntity ents oeId with
      | none => .errSyntax
      | some oeI =>
        let oeE := ents.getD oeI default
        if oeE.kind != stepImpKOrientedEdge then .errSyntax
        else
          match (do
            let oep0 ← stepImpSkipOpenName raw oeE.payloadOff
            let oep1 ← stepImpMatchChunk raw oep0 42 1
            let oep2 ← stepImpSkipWs raw oep1
            let oep3 ← stepImpMatchChunk raw oep2 44 1
            let oep4 ← stepImpSkipWs raw oep3
            let oep5 ← stepImpMatchChunk raw oep4 42 1
            let oep6 ← stepImpSkipWs raw oep5
            let oep7 ← stepImpMatchChunk raw oep6 44 1
            let (ecId, oep8) ← stepImpParseRef raw oep7
            let oep9 ← stepImpSkipWs raw oep8
            let oep10 ← stepImpMatchChunk raw oep9 44 1
            let (oeb, _) ← stepImpParseBool raw oep10
            some (ecId, oeb)) with
          | none => .errSyntax
          | some (ecId, oeb) =>
            if st.edges.length ≥ caps.capEdges then .errCap
            else
              match stepImpParseEdgeCurvePure raw ents ecId with
              | none => .errSyntax
              | some ed0 =>
                let ed := if oeb == 0 then { ed0 with sameSense := 1 - ed0.sameSense } else ed0
                let st' := { st with edges := st.edges ++ [ed] }
                match stepImpSkipWs raw pAfterRef with
                | none => .errSyntax
                | some pNext =>
                  if pNext ≥ raw.length then .errSyntax
                  else if stepImpByteAt raw pNext == 44 then
                    stepImpExtractLoopEdgesFuel raw ents caps fuel (pNext + 1) st'
                  else if stepImpByteAt raw pNext == 41 then .ok st'
                  else .errSyntax

def stepImpExtractBoundsFuel (raw : List UInt8) (ents : List StepImpEntModel)
    (caps : StepImpSceneCaps) :
    Nat → Nat → Nat → StepImpSceneOutModel → StepImpRes (Nat × StepImpSceneOutModel)
  | 0, _, _, _ => .errSyntax
  | fuel + 1, bp, nBnds, st =>
    match stepImpParseRef raw bp with
    | none => .errSyntax
    | some (bId, pAfterRef) =>
      match stepImpFindEntity ents bId with
      | none => .errSyntax
      | some bi =>
        let bE := ents.getD bi default
        if bE.kind != stepImpKFaceOuterBound && bE.kind != stepImpKFaceBound then .errSyntax
        else
          match (stepImpSkipOpenName raw bE.payloadOff >>= stepImpParseRef raw) with
          | none => .errSyntax
          | some (lpId, _) =>
            match stepImpFindEntity ents lpId with
            | none => .errSyntax
            | some lpI =>
              let lpE := ents.getD lpI default
              let stRes : StepImpRes StepImpSceneOutModel :=
                if lpE.kind == stepImpKEdgeLoop then
                  match (stepImpSkipOpenName raw lpE.payloadOff >>=
                         fun p => stepImpMatchChunk raw p 40 1) with
                  | none => .errSyntax
                  | some elP =>
                    stepImpExtractLoopEdgesFuel raw ents caps (raw.length - elP + 1) elP st
                else .ok st
              match stRes with
              | .errCap => .errCap
              | .errSyntax => .errSyntax
              | .ok st' =>
                match stepImpSkipWs raw pAfterRef with
                | none => .errSyntax
                | some pNext =>
                  if pNext ≥ raw.length then .errSyntax
                  else if stepImpByteAt raw pNext == 44 then
                    stepImpExtractBoundsFuel raw ents caps fuel (pNext + 1) (nBnds + 1) st'
                  else if stepImpByteAt raw pNext == 41 then .ok (nBnds + 1, st')
                  else .errSyntax

def stepImpExtractFacePure (raw : List UInt8) (ents : List StepImpEntModel)
    (caps : StepImpSceneCaps) (afId shellIdx : Nat) (st : StepImpSceneOutModel) :
    StepImpRes StepImpSceneOutModel :=
  match stepImpFindEntity ents afId with
  | none => .errSyntax
  | some afI =>
    let afE := ents.getD afI default
    if afE.kind != stepImpKAdvancedFace then .errSyntax
    else if st.faces.length ≥ caps.capFaces then .errCap
    else
      match (do
        let p0 ← stepImpSkipOpenName raw afE.payloadOff
        if p0 ≥ raw.length || stepImpByteAt raw p0 != 40 then none
        let bndEnd ← stepImpSkipParens raw p0
        let p1 ← stepImpSkipWs raw bndEnd
        let p2 ← stepImpMatchChunk raw p1 44 1
        let (surfId, p3) ← stepImpParseRef raw p2
        let p4 ← stepImpSkipWs raw p3
        let p5 ← stepImpMatchChunk raw p4 44 1
        let (ss, p6) ← stepImpParseBool raw p5
        let p7 ← stepImpSkipWs raw p6
        let _ ← stepImpMatchChunk raw p7 41 1
        let surf ← stepImpParseSurfPure raw ents surfId
        some (p0 + 1, ss, surf)) with
      | none => .errSyntax
      | some (bp, ss, surf) =>
        let edgeStart := st.edges.length
        match stepImpExtractBoundsFuel raw ents caps (raw.length - bp + 1) bp 0 st with
        | .errCap => .errCap
        | .errSyntax => .errSyntax
        | .ok (nBnds, st') =>
          let fc : StepImpFaceModel :=
            { entityId := afId, shellIdx := shellIdx, sameSense := ss,
              nBounds := nBnds, nEdges := st'.edges.length - edgeStart,
              edgeStart := edgeStart, surf := surf }
          .ok { st' with faces := st'.faces ++ [fc] }

def stepImpExtractShellFacesFuel (raw : List UInt8) (ents : List StepImpEntModel)
    (caps : StepImpSceneCaps) (nsh : Nat) :
    Nat → Nat → StepImpSceneOutModel → StepImpRes StepImpSceneOutModel
  | 0, _, _ => .errSyntax
  | fuel + 1, pos, st =>
    match stepImpParseRef raw pos with
    | none => .errSyntax
    | some (afId, pAfterRef) =>
      match stepImpExtractFacePure raw ents caps afId nsh st with
      | .errCap => .errCap
      | .errSyntax => .errSyntax
      | .ok st' =>
        match stepImpSkipWs raw pAfterRef with
        | none => .errSyntax
        | some pNext =>
          if pNext ≥ raw.length then .errSyntax
          else if stepImpByteAt raw pNext == 44 then
            stepImpExtractShellFacesFuel raw ents caps nsh fuel (pNext + 1) st'
          else if stepImpByteAt raw pNext == 41 then .ok st'
          else .errSyntax

def stepImpExtractShellPure (raw : List UInt8) (ents : List StepImpEntModel)
    (caps : StepImpSceneCaps) (csId solidIdx flagsVo : Nat) (st : StepImpSceneOutModel) :
    StepImpRes StepImpSceneOutModel :=
  match stepImpFindEntity ents csId with
  | none => .errSyntax
  | some csI =>
    let csE := ents.getD csI default
    if csE.kind != stepImpKClosedShell && csE.kind != stepImpKOpenShell then .errSyntax
    else if st.shells.length ≥ caps.capShells then .errCap
    else
      let nsh := st.shells.length
      let faceStart := st.faces.length
      match (stepImpSkipOpenName raw csE.payloadOff >>= fun p => stepImpMatchChunk raw p 40 1) with
      | none => .errSyntax
      | some p0 =>
        match stepImpExtractShellFacesFuel raw ents caps nsh (raw.length - p0 + 1) p0 st with
        | .errCap => .errCap
        | .errSyntax => .errSyntax
        | .ok st' =>
          let sh : StepImpShellModel :=
            { entityId := csId, solidIdx := solidIdx,
              isVoid := (flagsVo / 2) % 2, orient := flagsVo % 2,
              faceStart := faceStart, faceCnt := st'.faces.length - faceStart }
          .ok { st' with shells := st'.shells ++ [sh] }

def stepImpExtractVoidsFuel (raw : List UInt8) (ents : List StepImpEntModel)
    (caps : StepImpSceneCaps) (nsol : Nat) :
    Nat → Nat → StepImpSceneOutModel → StepImpRes StepImpSceneOutModel
  | 0, _, _ => .errSyntax
  | fuel + 1, sp, st =>
    match stepImpParseRef raw sp with
    | none => .errSyntax
    | some (ocsId, pAfterRef) =>
      match stepImpFindEntity ents ocsId with
      | none => .errSyntax
      | some ocsI =>
        let ocsE := ents.getD ocsI default
        if ocsE.kind != stepImpKOrientedClosedShell then .errSyntax
        else
          match (do
            let op0 ← stepImpSkipOpenName raw ocsE.payloadOff
            let op1 ← stepImpMatchChunk raw op0 42 1
            let op2 ← stepImpSkipWs raw op1
            let op3 ← stepImpMatchChunk raw op2 44 1
            let (vcsId, op4) ← stepImpParseRef raw op3
            let op5 ← stepImpSkipWs raw op4
            let op6 ← stepImpMatchChunk raw op5 44 1
            let (ob, _) ← stepImpParseBool raw op6
            some (vcsId, 2 + ob)) with
          | none => .errSyntax
          | some (vcsId, fvo) =>
            match stepImpExtractShellPure raw ents caps vcsId nsol fvo st with
            | .errCap => .errCap
            | .errSyntax => .errSyntax
            | .ok st' =>
              match stepImpSkipWs raw pAfterRef with
              | none => .errSyntax
              | some pNext =>
                if pNext ≥ raw.length then .errSyntax
                else if stepImpByteAt raw pNext == 44 then
                  stepImpExtractVoidsFuel raw ents caps nsol fuel (pNext + 1) st'
                else if stepImpByteAt raw pNext == 41 then .ok st'
                else .errSyntax

def stepImpExtractSceneStep (raw : List UInt8) (ents : List StepImpEntModel)
    (caps : StepImpSceneCaps) (ent : StepImpEntModel) (st : StepImpSceneOutModel) :
    StepImpRes StepImpSceneOutModel :=
  let k := ent.kind
  if k == stepImpKVertexPoint then
    if st.verts.length ≥ caps.capVerts then .errCap
    else
      match (do
        let (cpId, _) ← stepImpSkipOpenName raw ent.payloadOff >>= stepImpParseRef raw
        let cpI ← stepImpFindEntity ents cpId
        let cpE := ents.getD cpI default
        if cpE.kind != stepImpKCartesianPoint then none
        let pt ← stepImpParsePoint3Pure raw cpE.payloadOff
        some ({ entityId := ent.entityId, cpId := cpId, pt := pt } : StepImpVertModel)) with
      | none => .errSyntax
      | some v => .ok { st with verts := st.verts ++ [v] }
  else if k == stepImpKManifoldSolidBrep || k == stepImpKBrepWithVoids then
    if st.solids.length ≥ caps.capSolids then .errCap
    else
      let nsol := st.solids.length
      let shStart := st.shells.length
      match (stepImpSkipOpenName raw ent.payloadOff >>= stepImpParseRef raw) with
      | none => .errSyntax
      | some (outerId, pAfterOuter) =>
        match stepImpExtractShellPure raw ents caps outerId nsol 1 st with
        | .errCap => .errCap
        | .errSyntax => .errSyntax
        | .ok st1 =>
          let st2Res : StepImpRes StepImpSceneOutModel :=
            if k == stepImpKBrepWithVoids then
              match (do
                let sp0 ← stepImpSkipWs raw pAfterOuter
                let sp1 ← stepImpMatchChunk raw sp0 44 1
                let sp2 ← stepImpSkipWs raw sp1
                stepImpMatchChunk raw sp2 40 1) with
              | none => .errSyntax
              | some sp3 =>
                stepImpExtractVoidsFuel raw ents caps nsol (raw.length - sp3 + 1) sp3 st1
            else .ok st1
          match st2Res with
          | .errCap => .errCap
          | .errSyntax => .errSyntax
          | .ok st2 =>
            let sol : StepImpSolidModel :=
              { entityId := ent.entityId,
                isVoids := if k == stepImpKBrepWithVoids then 1 else 0,
                shellStart := shStart, shellCnt := st2.shells.length - shStart }
            .ok { st2 with solids := st2.solids ++ [sol] }
  else if k == stepImpKOpenShell then
    stepImpExtractShellPure raw ents caps ent.entityId stepImpNoneIdx 1 st
  else if k == stepImpKItemDefinedXform then
    if st.xforms.length ≥ caps.capXforms then .errCap
    else
      match (do
        let xp0 ← stepImpSkipOpenName raw ent.payloadOff
        let xp1 ← stepImpSkipStr raw xp0
        let xp2 ← stepImpSkipWs raw xp1
        let xp3 ← stepImpMatchChunk raw xp2 44 1
        let (fromId, xp4) ← stepImpParseRef raw xp3
        let xp5 ← stepImpSkipWs raw xp4
        let xp6 ← stepImpMatchChunk raw xp5 44 1
        let (toId, _) ← stepImpParseRef raw xp6
        let fromAx ← stepImpParseAx2Pure raw ents fromId
        let toAx ← stepImpParseAx2Pure raw ents toId
        some ({ entityId := ent.entityId, fromId := fromId, toId := toId,
                fromAx2 := fromAx, toAx2 := toAx } : StepImpXformModel)) with
      | none => .errSyntax
      | some xf => .ok { st with xforms := st.xforms ++ [xf] }
  else .ok st

def stepImpExtractSceneLoop (raw : List UInt8) (ents : List StepImpEntModel)
    (caps : StepImpSceneCaps) :
    Nat → StepImpSceneOutModel → StepImpRes StepImpSceneOutModel
  | 0, st => .ok st
  | n + 1, st =>
    match stepImpExtractSceneLoop raw ents caps n st with
    | .errCap => .errCap
    | .errSyntax => .errSyntax
    | .ok st' => stepImpExtractSceneStep raw ents caps (ents.getD n default) st'

def stepImpEmptySceneOut : StepImpSceneOutModel :=
  { verts := [], edges := [], faces := [], shells := [], solids := [], xforms := [] }

def stepImpCapsValid (caps : StepImpSceneCaps) : Prop :=
  caps.capVerts ≤ stepImpMaxOut ∧ caps.capEdges ≤ stepImpMaxOut ∧
  caps.capFaces ≤ stepImpMaxOut ∧ caps.capShells ≤ stepImpMaxOut ∧
  caps.capSolids ≤ stepImpMaxOut ∧ caps.capXforms ≤ stepImpMaxOut

def stepImpExtractScenePure (raw : List UInt8) (ents : List StepImpEntModel)
    (caps : StepImpSceneCaps) : StepImpRes StepImpSceneOutModel :=
  if raw.length > stepImpMaxLen || ents.length > stepImpMaxEnts ||
     caps.capVerts > stepImpMaxOut || caps.capEdges > stepImpMaxOut ||
     caps.capFaces > stepImpMaxOut || caps.capShells > stepImpMaxOut ||
     caps.capSolids > stepImpMaxOut || caps.capXforms > stepImpMaxOut then
    .errSyntax
  else
    stepImpExtractSceneLoop raw ents caps ents.length stepImpEmptySceneOut

/-- High-level geometric & topological consistency predicate for an extracted scene against
the indexed STEP entity graph `(raw, ents)`. -/
def StepImpSceneValid (raw : List UInt8) (ents : List StepImpEntModel)
    (out : StepImpSceneOutModel) : Prop :=
  StepImpIndexValid raw ents ∧
  (∀ v ∈ out.verts,
    ∃ vi cpi,
      stepImpFindEntity ents v.entityId = some vi ∧
      (ents.getD vi default).kind = stepImpKVertexPoint ∧
      stepImpFindEntity ents v.cpId = some cpi ∧
      (ents.getD cpi default).kind = stepImpKCartesianPoint ∧
      stepImpParsePoint3Pure raw (ents.getD cpi default).payloadOff = some v.pt) ∧
  (∀ f ∈ out.faces,
    ∃ fi,
      stepImpFindEntity ents f.entityId = some fi ∧
      (ents.getD fi default).kind = stepImpKAdvancedFace ∧
      f.edgeStart + f.nEdges ≤ out.edges.length ∧
      f.sameSense ≤ 1) ∧
  (∀ sh ∈ out.shells,
    ∃ shi,
      stepImpFindEntity ents sh.entityId = some shi ∧
      ((ents.getD shi default).kind = stepImpKClosedShell ∨
       (ents.getD shi default).kind = stepImpKOpenShell) ∧
      sh.faceStart + sh.faceCnt ≤ out.faces.length ∧
      sh.isVoid ≤ 1 ∧ sh.orient ≤ 1) ∧
  (∀ sol ∈ out.solids,
    ∃ soli,
      stepImpFindEntity ents sol.entityId = some soli ∧
      ((ents.getD soli default).kind = stepImpKManifoldSolidBrep ∨
       (ents.getD soli default).kind = stepImpKBrepWithVoids) ∧
      sol.shellStart + sol.shellCnt ≤ out.shells.length ∧
      sol.isVoids ≤ 1) ∧
  (∀ xf ∈ out.xforms,
    ∃ xfi,
      stepImpFindEntity ents xf.entityId = some xfi ∧
      (ents.getD xfi default).kind = stepImpKItemDefinedXform ∧
      stepImpParseAx2Pure raw ents xf.fromId = some xf.fromAx2 ∧
      stepImpParseAx2Pure raw ents xf.toId = some xf.toAx2)

end

end LeanQbe.T.Examples.BRep.Ref
