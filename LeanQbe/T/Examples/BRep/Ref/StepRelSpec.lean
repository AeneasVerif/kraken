/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Geom

/-!
# Formal 5-Layer Relational STEP AP214 Ed.3 / AP242 B-Rep Spec (`BRep/Ref/StepRelSpec.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems, `0` C0/Spec/Proof imports)
defining the five-layer relational specification `StoresBRep (bytes : ByteArray) (B : BRepSpec)
(ε : CReal) : Prop` over the 56-entity ISO 10303-21:2002 / ISO 10303-42 / AIC 511 / AIC 514
Advanced B-Rep profile (dual AP214 Ed.3 + AP242 compatible):
1. **R1 (`Part21Parses`)**: Exact ISO 10303-21:2002 tokenization, envelope, mandatory header order,
   exact `Rat` decimal real interpretation (zero IEEE floats), pairwise-distinct positive `#id ≥ 1`,
   and strict ASCII lexicographic ordering on complex entity records.
2. **R2 (`StepSchemaWf`)**: Protocol/product/unit/uncertainty/ABSR/SDR root chain, AIC 514
   `WR1–WR6` (including `WR5`: void `ORIENTED_CLOSED_SHELL.orient = false`), AIC 511 `WR1–WR10`,
   exact `VERTEX_POINT` `:=:` `EDGE_LOOP` closure, closed-shell degree-2 opposite-sense 2-manifold
   edge pairing, geometric parameter positivity (radii, `0 < semi_angle < π/2`, NURBS weights &
   knot multiplicities), zero dangling `#id` references, and AP242 global rules.
3. **R3 (`StepDenotes*`)**: Exact `CReal³` frame, surface, curve, optional `PCURVE` consistency,
   topological outward/void normal sense, and `StepGeomBoundary`.
4. **R4 (`StepRefines`)**: Injective witness maps (`GeomVert ↔ VERTEX_POINT`,
   `TopoEdge ↔ EDGE_CURVE`, `HalfEdge ↔ ORIENTED_EDGE`, `Sheet ↔ CLOSED_SHELL` / cavity
   `ORIENTED_CLOSED_SHELL(.F.)`) with exact topological bijection and `ε`-accurate `CReal³` geom.
5. **Top-Level (`StoresBRep` & `StoresBRepSet3`)**: Composes R1–R4 (and `RepresentsWith` on `Set3`).

All pure-math `CReal` and `Rat` value definitions are marked `noncomputable def` for strict `std3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Exact Part 21 Values, 56-Entity Profile & File AST -/

abbrev EntityId := Nat
abbrev BRepSpec := BRepRef

/-- Supported STEP Application Protocol schemas (AP214 Ed.3 and AP242 MIM LF). -/
inductive StepSchemaKind where
  | ap214Ed3
  | ap242
  | ap214Legacy
  deriving DecidableEq, Repr

/-- Exact Part 21 parameter values (all `REAL`s represented as exact `Rat`, zero floats). -/
inductive StepVal where
  | omitted
  | derived
  | int   (v : Int)
  | real  (v : Rat)
  | str   (s : String)
  | enum  (name : String)
  | ref   (id : EntityId)
  | list  (xs : List StepVal)
  | typed (kw : String) (v : StepVal)

/-- Mandatory ISO 10303-21 `HEADER` metadata (`FILE_DESCRIPTION`, `FILE_NAME`, `FILE_SCHEMA`). -/
structure StepHeader where
  description : List String
  implLevel   : String
  fileName    : String
  timeStamp   : String
  schemaIds   : List String
  schemaKind  : StepSchemaKind
  deriving DecidableEq, Repr

/-- Typed ISO 10303-41/42/43/44 + AIC 511 + AIC 514 entity profile (56+ core entities). -/
inductive StepEntity where
  -- Context, Product, Units, Uncertainty & Assembly Roots
  | appContext      (app : String)
  | appProtoDef     (status schema : String) (year : Int) (ctx : EntityId)
  | prodContext     (name : String) (ctx : EntityId) (discipline : String)
  | product         (id name : String) (ctxs : List EntityId)
  | prodCategory    (name : String) (prods : List EntityId)
  | prodDefForm     (id : String) (prod : EntityId)
  | prodDefCtx      (name : String) (ctx : EntityId) (stage : String)
  | prodDef         (id : String) (form ctx : EntityId)
  | prodDefShape    (name : String) (defId : EntityId)
  | geomCtx3D       (dim : Nat) (units unc : List EntityId)
  | paramCtx2D      (dim : Nat)
  | siUnit          (kind prefixName unitName : String)
  | convUnit        (kind name : String) (factor : EntityId)
  | uncertainty     (val : Rat) (unit : EntityId) (name : String)
  | advBrepRep      (name : String) (items : List EntityId) (ctx : EntityId)
  | shapeRep        (name : String) (items : List EntityId) (ctx : EntityId)
  | shapeDefRep     (pds rep : EntityId)
  | repMap          (origin mappedRep : EntityId)
  | mappedItem      (name : String) (source target : EntityId)
  | nauo            (id name : String) (parentPd childPd : EntityId)
  | itemDefXform    (name : String) (item1 item2 : EntityId)
  | cdsr            (repRel pds : EntityId)
  -- Topology (ISO 10303-42 / AIC 511 / AIC 514)
  | vertexPoint     (name : String) (pt : EntityId)
  | edgeCurve       (name : String) (vStart vEnd crv : EntityId) (sameSense : Bool)
  | orientedEdge    (name : String) (edge : EntityId) (orient : Bool)
  | edgeLoop        (name : String) (edges : List EntityId)
  | vertexLoop      (name : String) (vert : EntityId)
  | faceBound       (name : String) (loop : EntityId) (orient isOuter : Bool)
  | advancedFace    (name : String) (bounds : List EntityId) (surf : EntityId) (sameSense : Bool)
  | closedShell     (name : String) (faces : List EntityId)
  | orientShell     (name : String) (shell : EntityId) (orient : Bool)
  | manifoldBrep    (name : String) (outer : EntityId)
  | brepWithVoids   (name : String) (outer : EntityId) (voids : List EntityId)
  -- Geometry: Points, Directions, Vectors & Placements
  | cartesianPt     (coords : List Rat)
  | direction       (ratios : List Rat)
  | vector          (dir : EntityId) (mag : Rat)
  | axis1           (loc : EntityId) (ax : Option EntityId)
  | axis2_2d        (loc : EntityId) (ref : Option EntityId)
  | axis2_3d        (loc : EntityId) (ax ref : Option EntityId)
  -- Geometry: Curves & 2D Parametric Curves
  | line            (pnt vec : EntityId)
  | circle          (pos : EntityId) (r : Rat)
  | ellipse         (pos : EntityId) (a b : Rat)
  | polyline        (pts : List EntityId)
  | pcurve          (surf defRep : EntityId)
  | defRep          (items : List EntityId) (ctx : EntityId)
  | surfaceCurve    (crv3d : EntityId) (pcurves : List EntityId) (master : String)
  | bSplineCrv      (deg : Nat) (pts : List EntityId) (mults : List Nat) (knots : List Rat)
  | ratBSplineCrv   (deg : Nat) (pts : List EntityId) (mults : List Nat)
                    (knots : List Rat) (weights : List Rat)
  -- Geometry: Surfaces (Elementary, Swept, B-Spline & Rational B-Spline)
  | plane           (pos : EntityId)
  | cylSurf         (pos : EntityId) (r : Rat)
  | coneSurf        (pos : EntityId) (r0 semiAngle : Rat)
  | sphereSurf      (pos : EntityId) (r : Rat)
  | torusSurf       (pos : EntityId) (rMaj rMin : Rat)
  | degTorusSurf    (pos : EntityId) (rMaj rMin : Rat) (selectOuter : Bool)
  | revSurf         (sweptCrv axis1 : EntityId)
  | extSurf         (sweptCrv vec : EntityId)
  | bSplineSurf     (du dv : Nat) (pts : List (List EntityId))
                    (mu mv : List Nat) (ku kv : List Rat)
  | ratBSplineSurf  (du dv : Nat) (pts : List (List EntityId))
                    (mu mv : List Nat) (ku kv : List Rat) (weights : List (List Rat))
  -- Generic complex/auxiliary fallback record preserving exact sub-record keyword order
  | rawComplex      (records : List (String × List StepVal))

/-- Parsed Part 21 entity binding `#id = <entity>;` plus optional complex keyword list. -/
structure StepRecord where
  id          : EntityId
  entity      : StepEntity
  complexKws  : Option (List String)

/-- Parsed ISO 10303-21 clear-text file (`HEADER` + `DATA` record list). -/
structure StepFile where
  header  : StepHeader
  records : List StepRecord

abbrev StepEnv := EntityId → Option StepEntity

/-- Lookup map induced by a `StepFile`'s `DATA` records (first matching `#id`). -/
def StepFile.env (F : StepFile) (id : EntityId) : Option StepEntity :=
  match F.records.find? fun r => r.id == id with
  | some r => some r.entity
  | none => none

/-- Relational `#id` reference occurrence inside a `StepVal` (structural, zero `_unsafe_rec`). -/
inductive StepValHasRef : StepVal → EntityId → Prop where
  | ref (id : EntityId) : StepValHasRef (.ref id) id
  | list {v : StepVal} {vs : List StepVal} {id : EntityId} :
      v ∈ vs → StepValHasRef v id → StepValHasRef (.list vs) id
  | typed {kw : String} {v : StepVal} {id : EntityId} :
      StepValHasRef v id → StepValHasRef (.typed kw v) id

/-- Relational `#id` reference occurrence inside a `StepEntity`. -/
def StepEntityHasRef (e : StepEntity) (refId : EntityId) : Prop :=
  match e with
  | .appContext _ => False
  | .appProtoDef _ _ _ ctx => refId = ctx
  | .prodContext _ ctx _ => refId = ctx
  | .product _ _ ctxs => refId ∈ ctxs
  | .prodCategory _ prods => refId ∈ prods
  | .prodDefForm _ prod => refId = prod
  | .prodDefCtx _ ctx _ => refId = ctx
  | .prodDef _ form ctx => refId = form ∨ refId = ctx
  | .prodDefShape _ d => refId = d
  | .geomCtx3D _ units unc => refId ∈ units ∨ refId ∈ unc
  | .paramCtx2D _ => False
  | .siUnit _ _ _ => False
  | .convUnit _ _ factor => refId = factor
  | .uncertainty _ unit _ => refId = unit
  | .advBrepRep _ items ctx => refId = ctx ∨ refId ∈ items
  | .shapeRep _ items ctx => refId = ctx ∨ refId ∈ items
  | .shapeDefRep pds rep => refId = pds ∨ refId = rep
  | .repMap o mr => refId = o ∨ refId = mr
  | .mappedItem _ s t => refId = s ∨ refId = t
  | .nauo _ _ p c => refId = p ∨ refId = c
  | .itemDefXform _ a b => refId = a ∨ refId = b
  | .cdsr r p => refId = r ∨ refId = p
  | .vertexPoint _ pt => refId = pt
  | .edgeCurve _ vs ve crv _ => refId = vs ∨ refId = ve ∨ refId = crv
  | .orientedEdge _ e _ => refId = e
  | .edgeLoop _ es => refId ∈ es
  | .vertexLoop _ v => refId = v
  | .faceBound _ l _ _ => refId = l
  | .advancedFace _ bs s _ => refId = s ∨ refId ∈ bs
  | .closedShell _ fs => refId ∈ fs
  | .orientShell _ s _ => refId = s
  | .manifoldBrep _ o => refId = o
  | .brepWithVoids _ o vs => refId = o ∨ refId ∈ vs
  | .cartesianPt _ => False
  | .direction _ => False
  | .vector d _ => refId = d
  | .axis1 l ax => refId = l ∨ ax = some refId
  | .axis2_2d l r => refId = l ∨ r = some refId
  | .axis2_3d l ax r => refId = l ∨ ax = some refId ∨ r = some refId
  | .line p v => refId = p ∨ refId = v
  | .circle p _ => refId = p
  | .ellipse p _ _ => refId = p
  | .polyline pts => refId ∈ pts
  | .pcurve s dr => refId = s ∨ refId = dr
  | .defRep items ctx => refId = ctx ∨ refId ∈ items
  | .surfaceCurve c pcs _ => refId = c ∨ refId ∈ pcs
  | .bSplineCrv _ pts _ _ => refId ∈ pts
  | .ratBSplineCrv _ pts _ _ _ => refId ∈ pts
  | .plane p => refId = p
  | .cylSurf p _ => refId = p
  | .coneSurf p _ _ => refId = p
  | .sphereSurf p _ => refId = p
  | .torusSurf p _ _ => refId = p
  | .degTorusSurf p _ _ _ => refId = p
  | .revSurf c a => refId = c ∨ refId = a
  | .extSurf c v => refId = c ∨ refId = v
  | .bSplineSurf _ _ pts _ _ _ _ => ∃ row ∈ pts, refId ∈ row
  | .ratBSplineSurf _ _ pts _ _ _ _ _ => ∃ row ∈ pts, refId ∈ row
  | .rawComplex recs => ∃ p ∈ recs, ∃ v ∈ p.2, StepValHasRef v refId

/-! ## 2. Layer R1: ISO 10303-21:2002 Lexical & Structural Parsing Relation -/

/-- Exact rational value of base-10 STEP `REAL` `[sign] intPart . fracPart ['E' exp10]`. -/
noncomputable def decRealRat (neg : Bool) (intPart fracPart fracDigits : Nat)
    (exp10 : Int) : Rat :=
  let base : Rat := (intPart : Rat) + (fracPart : Rat) / ((10 : Rat) ^ fracDigits)
  let scaled : Rat :=
    if 0 ≤ exp10 then base * ((10 : Rat) ^ exp10.toNat)
    else base / ((10 : Rat) ^ (-exp10).toNat)
  if neg then -scaled else scaled

/-- Strict ASCII byte lexicographic order on keyword strings (ISO 10303-21 external mapping). -/
def stepAsciiBytesLt : List UInt8 → List UInt8 → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a.toNat < b.toNat then true
    else if b.toNat < a.toNat then false
    else stepAsciiBytesLt as bs

def stepAsciiLt (s1 s2 : String) : Prop :=
  stepAsciiBytesLt s1.toUTF8.toList s2.toUTF8.toList = true

/-- Strictly increasing ASCII lexicographic ordering of complex-entity component keywords
(e.g., `BOUNDED_SURFACE` < `B_SPLINE_SURFACE` since ASCII `'O' (79) < '_' (95)`). -/
def StepComplexSorted : List String → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => stepAsciiLt a b ∧ StepComplexSorted (b :: rest)

/-- ISO 10303-21 clear-text lexical tokens. -/
inductive Part21Tok where
  | isoStart
  | isoEnd
  | headerKw
  | dataKw
  | endSecKw
  | kw      (name : String)
  | eid     (id : EntityId)
  | intLit  (v : Int)
  | realLit (v : Rat)
  | strLit  (s : String)
  | enumLit (name : String)
  | lparen
  | rparen
  | comma
  | semi
  | eq
  | dollar
  | star
  deriving DecidableEq, Repr

/-- ASCII whitespace byte predicate (`' '`, `'\t'`, `'\r'`, `'\n'`). -/
def isStepWsByte (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 13 || b == 10

/-- ASCII decimal digit byte predicate (`'0'..'9'`). -/
def isStepDigitByte (b : UInt8) : Bool :=
  48 ≤ b.toNat && b.toNat ≤ 57

/-- ASCII keyword character predicate (`'A'..'Z'`, `'0'..'9'`, `'_'`). -/
def isStepKwChar (b : UInt8) : Bool :=
  (65 ≤ b.toNat && b.toNat ≤ 90) || (48 ≤ b.toNat && b.toNat ≤ 57) || b.toNat == 95

/-- Pure ASCII byte list of a string. -/
def stepAsciiOfStr (s : String) : List UInt8 :=
  s.toList.map fun c => UInt8.ofNat c.toNat

/-- Base-10 natural value of a non-empty ASCII digit byte list. -/
def parseDecDigitsNat : List UInt8 → Nat
  | [] => 0
  | ds => ds.foldl (fun acc b => acc * 10 + (b.toNat - 48)) 0

/-- Valid C-style Part 21 comment `/* ... */` with no premature `*/`. -/
def IsStepComment (bs : List UInt8) : Prop :=
  ∃ body : List UInt8,
    bs = [47, 42] ++ body ++ [42, 47] ∧
    ∀ p s : List UInt8, body ≠ p ++ [42, 47] ++ s

/-- Separator bytes between Part 21 tokens: arbitrary ASCII whitespace and `/* ... */` comments. -/
inductive StepTrivia : List UInt8 → Prop where
  | nil : StepTrivia []
  | ws (b : UInt8) (rest : List UInt8) :
      isStepWsByte b = true → StepTrivia rest → StepTrivia (b :: rest)
  | comment (c rest : List UInt8) :
      IsStepComment c → StepTrivia rest → StepTrivia (c ++ rest)

/-- Part 21 single-quoted string encoding (`''` escapes `'`, `\\` escapes `\`). -/
inductive StepStrBody : List UInt8 → List Char → Prop where
  | nil : StepStrBody [] []
  | escQuote (bs : List UInt8) (cs : List Char) :
      StepStrBody bs cs → StepStrBody (39 :: 39 :: bs) ('\'' :: cs)
  | escSlash (bs : List UInt8) (cs : List Char) :
      StepStrBody bs cs → StepStrBody (92 :: 92 :: bs) ('\\' :: cs)
  | char (b : UInt8) (bs : List UInt8) (cs : List Char) :
      32 ≤ b.toNat → b.toNat ≤ 126 → b.toNat ≠ 39 → b.toNat ≠ 92 →
      StepStrBody bs cs → StepStrBody (b :: bs) (Char.ofNat b.toNat :: cs)

/-- Exact Part 21:2002 byte encoding of a single lexical token. -/
def Part21TokBytes : Part21Tok → List UInt8 → Prop
  | .isoStart, bs => bs = stepAsciiOfStr "ISO-10303-21;"
  | .isoEnd, bs => bs = stepAsciiOfStr "END-ISO-10303-21;"
  | .headerKw, bs => bs = stepAsciiOfStr "HEADER;"
  | .dataKw, bs => bs = stepAsciiOfStr "DATA;"
  | .endSecKw, bs => bs = stepAsciiOfStr "ENDSEC;"
  | .lparen, bs => bs = [40]
  | .rparen, bs => bs = [41]
  | .comma, bs => bs = [44]
  | .semi, bs => bs = [59]
  | .eq, bs => bs = [61]
  | .dollar, bs => bs = [36]
  | .star, bs => bs = [42]
  | .kw name, bs =>
      bs = stepAsciiOfStr name ∧ bs.length ≥ 1 ∧
      (∀ b ∈ bs, isStepKwChar b = true) ∧
      (∃ b0 rest, bs = b0 :: rest ∧ ((65 ≤ b0.toNat ∧ b0.toNat ≤ 90) ∨ b0.toNat = 95))
  | .eid id, bs =>
      ∃ ds : List UInt8, ds.length ≥ 1 ∧ (∀ b ∈ ds, isStepDigitByte b = true) ∧
        bs = 35 :: ds ∧ id = parseDecDigitsNat ds ∧ id ≥ 1
  | .intLit v, bs =>
      ∃ (sgn : List UInt8) (ds : List UInt8),
        (sgn = [] ∨ sgn = [43] ∨ sgn = [45]) ∧
        ds.length ≥ 1 ∧ (∀ b ∈ ds, isStepDigitByte b = true) ∧
        bs = sgn ++ ds ∧
        v = (if sgn = [45] then -(Int.ofNat (parseDecDigitsNat ds))
             else Int.ofNat (parseDecDigitsNat ds))
  | .realLit q, bs =>
      ∃ (sgn : List UInt8) (ids fds : List UInt8) (expPart : List UInt8) (eVal : Int),
        (sgn = [] ∨ sgn = [43] ∨ sgn = [45]) ∧
        ids.length ≥ 1 ∧ (∀ b ∈ ids, isStepDigitByte b = true) ∧
        (∀ b ∈ fds, isStepDigitByte b = true) ∧
        ((expPart = [] ∧ eVal = 0) ∨
          (∃ (esgn : List UInt8) (eds : List UInt8),
            (esgn = [] ∨ esgn = [43] ∨ esgn = [45]) ∧
            eds.length ≥ 1 ∧ (∀ b ∈ eds, isStepDigitByte b = true) ∧
            expPart = 69 :: esgn ++ eds ∧
            eVal = (if esgn = [45] then -(Int.ofNat (parseDecDigitsNat eds))
                    else Int.ofNat (parseDecDigitsNat eds)))) ∧
        bs = sgn ++ ids ++ [46] ++ fds ++ expPart ∧
        q = decRealRat (sgn = [45]) (parseDecDigitsNat ids) (parseDecDigitsNat fds) fds.length eVal
  | .strLit s, bs =>
      ∃ body cs, bs = [39] ++ body ++ [39] ∧ StepStrBody body cs ∧ s = String.ofList cs
  | .enumLit name, bs =>
      bs = [46] ++ stepAsciiOfStr name ++ [46] ∧ name.length ≥ 1 ∧
      (∀ b ∈ stepAsciiOfStr name, isStepKwChar b = true)

/-- Tokenization relation `Part21Lex bs toks`: `bs` decomposes into `toks` with `StepTrivia`. -/
inductive Part21Lex : List UInt8 → List Part21Tok → Prop where
  | nil (tr : List UInt8) : StepTrivia tr → Part21Lex tr []
  | cons (tr tBytes rest : List UInt8) (t : Part21Tok) (ts : List Part21Tok) :
      StepTrivia tr → Part21TokBytes t tBytes → Part21Lex rest ts →
      Part21Lex (tr ++ tBytes ++ rest) (t :: ts)

/-- Relational parameter parsing from Part 21 token stream to `StepVal`. -/
inductive Part21ParseVal : List Part21Tok → StepVal → List Part21Tok → Prop where
  | omitted (r) : Part21ParseVal (.dollar :: r) .omitted r
  | derived (r) : Part21ParseVal (.star :: r) .derived r
  | int (v r) : Part21ParseVal (.intLit v :: r) (.int v) r
  | real (v r) : Part21ParseVal (.realLit v :: r) (.real v) r
  | str (s r) : Part21ParseVal (.strLit s :: r) (.str s) r
  | enum (e r) : Part21ParseVal (.enumLit e :: r) (.enum e) r
  | ref (id r) : Part21ParseVal (.eid id :: r) (.ref id) r
  | typed (kw v r1 r2) :
      Part21ParseVal r1 v (.rparen :: r2) →
      Part21ParseVal (.kw kw :: .lparen :: r1) (.typed kw v) r2
  | emptyList (r) : Part21ParseVal (.lparen :: .rparen :: r) (.list []) r
  | consList (v vs r1 r2 r3) :
      Part21ParseVal r1 v (.comma :: r2) →
      Part21ParseVal (.lparen :: r2) (.list vs) r3 →
      Part21ParseVal (.lparen :: r1) (.list (v :: vs)) r3
  | singleList (v r1 r2) :
      Part21ParseVal r1 v (.rparen :: r2) →
      Part21ParseVal (.lparen :: r1) (.list [v]) r2

/-- Schema-identifier classifier for AP214 Ed.3 and AP242 MIM LF. -/
def StepSchemaIdMatches (s : String) : StepSchemaKind → Prop
  | .ap214Ed3 => s = "AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }"
  | .ap242 =>
      s.startsWith "AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF" = true
  | .ap214Legacy =>
      s = "AUTOMOTIVE_DESIGN { 1 0 10303 214 1 1 1 1 }" ∨
      s = "AUTOMOTIVE_DESIGN { 1 0 10303 214 2 1 1 }"

/-- Relational decoding of a simple Part 21 record `KW(args)` to a typed `StepEntity`. -/
def StepSimpleRecordDecodes (kw : String) (args : List StepVal) (e : StepEntity) : Prop :=
  match kw, args, e with
  | "APPLICATION_CONTEXT", [.str a], .appContext a' => a = a'
  | "APPLICATION_PROTOCOL_DEFINITION", [.str st, .str sc, .int yr, .ref ctx],
      .appProtoDef st' sc' yr' ctx' => st = st' ∧ sc = sc' ∧ yr = yr' ∧ ctx = ctx'
  | "PRODUCT_CONTEXT", [.str nm, .ref ctx, .str d], .prodContext nm' ctx' d' =>
      nm = nm' ∧ ctx = ctx' ∧ d = d'
  | "PRODUCT", [.str i, .str nm, _, .list cs], .product i' nm' cs' =>
      i = i' ∧ nm = nm' ∧ cs = cs'.map StepVal.ref
  | "PRODUCT_RELATED_PRODUCT_CATEGORY", [.str nm, _, .list ps], .prodCategory nm' ps' =>
      nm = nm' ∧ ps = ps'.map StepVal.ref
  | "PRODUCT_DEFINITION_FORMATION", [.str i, _, .ref p], .prodDefForm i' p' => i = i' ∧ p = p'
  | "PRODUCT_DEFINITION_CONTEXT", [.str nm, .ref c, .str st], .prodDefCtx nm' c' st' =>
      nm = nm' ∧ c = c' ∧ st = st'
  | "PRODUCT_DEFINITION", [.str i, _, .ref f, .ref c], .prodDef i' f' c' =>
      i = i' ∧ f = f' ∧ c = c'
  | "PRODUCT_DEFINITION_SHAPE", [.str nm, _, .ref d], .prodDefShape nm' d' => nm = nm' ∧ d = d'
  | "UNCERTAINTY_MEASURE_WITH_UNIT",
      [.typed "LENGTH_MEASURE" (.real v), .ref u, .str nm, _], .uncertainty v' u' nm' =>
      v = v' ∧ u = u' ∧ nm = nm'
  | "ADVANCED_BREP_SHAPE_REPRESENTATION", [.str nm, .list its, .ref ctx],
      .advBrepRep nm' its' ctx' => nm = nm' ∧ its = its'.map StepVal.ref ∧ ctx = ctx'
  | "SHAPE_REPRESENTATION", [.str nm, .list its, .ref ctx], .shapeRep nm' its' ctx' =>
      nm = nm' ∧ its = its'.map StepVal.ref ∧ ctx = ctx'
  | "SHAPE_DEFINITION_REPRESENTATION", [.ref pds, .ref rep], .shapeDefRep pds' rep' =>
      pds = pds' ∧ rep = rep'
  | "REPRESENTATION_MAP", [.ref o, .ref mr], .repMap o' mr' => o = o' ∧ mr = mr'
  | "MAPPED_ITEM", [.str nm, .ref s, .ref t], .mappedItem nm' s' t' =>
      nm = nm' ∧ s = s' ∧ t = t'
  | "NEXT_ASSEMBLY_USAGE_OCCURRENCE", [.str i, .str nm, _, .ref p, .ref c, _],
      .nauo i' nm' p' c' => i = i' ∧ nm = nm' ∧ p = p' ∧ c = c'
  | "ITEM_DEFINED_TRANSFORMATION", [.str nm, _, .ref a, .ref b], .itemDefXform nm' a' b' =>
      nm = nm' ∧ a = a' ∧ b = b'
  | "CONTEXT_DEPENDENT_SHAPE_REPRESENTATION", [.ref r, .ref p], .cdsr r' p' => r = r' ∧ p = p'
  | "VERTEX_POINT", [.str nm, .ref pt], .vertexPoint nm' pt' => nm = nm' ∧ pt = pt'
  | "EDGE_CURVE", [.str nm, .ref vs, .ref ve, .ref c, .enum s],
      .edgeCurve nm' vs' ve' c' ss =>
      nm = nm' ∧ vs = vs' ∧ ve = ve' ∧ c = c' ∧
      ((s = "T" ∧ ss = true) ∨ (s = "F" ∧ ss = false))
  | "ORIENTED_EDGE", [.str nm, .derived, .derived, .ref ec, .enum s],
      .orientedEdge nm' ec' ori =>
      nm = nm' ∧ ec = ec' ∧ ((s = "T" ∧ ori = true) ∨ (s = "F" ∧ ori = false))
  | "EDGE_LOOP", [.str nm, .list oes], .edgeLoop nm' oes' =>
      nm = nm' ∧ oes = oes'.map StepVal.ref
  | "VERTEX_LOOP", [.str nm, .ref vp], .vertexLoop nm' vp' => nm = nm' ∧ vp = vp'
  | "FACE_BOUND", [.str nm, .ref lp, .enum s], .faceBound nm' lp' ori false =>
      nm = nm' ∧ lp = lp' ∧ ((s = "T" ∧ ori = true) ∨ (s = "F" ∧ ori = false))
  | "FACE_OUTER_BOUND", [.str nm, .ref lp, .enum s], .faceBound nm' lp' ori true =>
      nm = nm' ∧ lp = lp' ∧ ((s = "T" ∧ ori = true) ∨ (s = "F" ∧ ori = false))
  | "ADVANCED_FACE", [.str nm, .list bs, .ref sf, .enum s], .advancedFace nm' bs' sf' ss =>
      nm = nm' ∧ bs = bs'.map StepVal.ref ∧ sf = sf' ∧
      ((s = "T" ∧ ss = true) ∨ (s = "F" ∧ ss = false))
  | "CLOSED_SHELL", [.str nm, .list fs], .closedShell nm' fs' =>
      nm = nm' ∧ fs = fs'.map StepVal.ref
  | "ORIENTED_CLOSED_SHELL", [.str nm, .derived, .ref cs, .enum s], .orientShell nm' cs' ori =>
      nm = nm' ∧ cs = cs' ∧ ((s = "T" ∧ ori = true) ∨ (s = "F" ∧ ori = false))
  | "MANIFOLD_SOLID_BREP", [.str nm, .ref cs], .manifoldBrep nm' cs' => nm = nm' ∧ cs = cs'
  | "BREP_WITH_VOIDS", [.str nm, .ref cs, .list vs], .brepWithVoids nm' cs' vs' =>
      nm = nm' ∧ cs = cs' ∧ vs = vs'.map StepVal.ref
  | "CARTESIAN_POINT", [_, .list cs], .cartesianPt cs' => cs = cs'.map StepVal.real
  | "DIRECTION", [_, .list ds], .direction ds' => ds = ds'.map StepVal.real
  | "VECTOR", [_, .ref d, .real m], .vector d' m' => d = d' ∧ m = m'
  | "AXIS1_PLACEMENT", [_, .ref l, axV], .axis1 l' ax' =>
      l = l' ∧ ((axV = .omitted ∧ ax' = none) ∨ (∃ a, axV = .ref a ∧ ax' = some a))
  | "AXIS2_PLACEMENT_2D", [_, .ref l, rV], .axis2_2d l' r' =>
      l = l' ∧ ((rV = .omitted ∧ r' = none) ∨ (∃ a, rV = .ref a ∧ r' = some a))
  | "AXIS2_PLACEMENT_3D", [_, .ref l, axV, rV], .axis2_3d l' ax' r' =>
      l = l' ∧
      ((axV = .omitted ∧ ax' = none) ∨ (∃ a, axV = .ref a ∧ ax' = some a)) ∧
      ((rV = .omitted ∧ r' = none) ∨ (∃ b, rV = .ref b ∧ r' = some b))
  | "LINE", [_, .ref p, .ref v], .line p' v' => p = p' ∧ v = v'
  | "CIRCLE", [_, .ref p, .real r], .circle p' r' => p = p' ∧ r = r'
  | "ELLIPSE", [_, .ref p, .real a, .real b], .ellipse p' a' b' => p = p' ∧ a = a' ∧ b = b'
  | "POLYLINE", [_, .list pts], .polyline pts' => pts = pts'.map StepVal.ref
  | "PCURVE", [_, .ref s, .ref dr], .pcurve s' dr' => s = s' ∧ dr = dr'
  | "DEFINITIONAL_REPRESENTATION", [_, .list its, .ref c], .defRep its' c' =>
      its = its'.map StepVal.ref ∧ c = c'
  | "SURFACE_CURVE", [_, .ref c, .list pcs, .enum m], .surfaceCurve c' pcs' m' =>
      c = c' ∧ pcs = pcs'.map StepVal.ref ∧ m = m'
  | "B_SPLINE_CURVE_WITH_KNOTS",
      [_, .int deg, .list pts, _, _, _, .list ms, .list ks, _],
      .bSplineCrv deg' pts' ms' ks' =>
      deg = Int.ofNat deg' ∧ pts = pts'.map StepVal.ref ∧
      ms = ms'.map (fun n => StepVal.int (Int.ofNat n)) ∧ ks = ks'.map StepVal.real
  | "PLANE", [_, .ref p], .plane p' => p = p'
  | "CYLINDRICAL_SURFACE", [_, .ref p, .real r], .cylSurf p' r' => p = p' ∧ r = r'
  | "CONICAL_SURFACE", [_, .ref p, .real r0, .real a], .coneSurf p' r0' a' =>
      p = p' ∧ r0 = r0' ∧ a = a'
  | "SPHERICAL_SURFACE", [_, .ref p, .real r], .sphereSurf p' r' => p = p' ∧ r = r'
  | "TOROIDAL_SURFACE", [_, .ref p, .real rM, .real rm], .torusSurf p' rM' rm' =>
      p = p' ∧ rM = rM' ∧ rm = rm'
  | "DEGENERATE_TOROIDAL_SURFACE", [_, .ref p, .real rM, .real rm, .enum s],
      .degTorusSurf p' rM' rm' so =>
      p = p' ∧ rM = rM' ∧ rm = rm' ∧ ((s = "T" ∧ so = true) ∨ (s = "F" ∧ so = false))
  | "SURFACE_OF_REVOLUTION", [_, .ref c, .ref a], .revSurf c' a' => c = c' ∧ a = a'
  | "SURFACE_OF_LINEAR_EXTRUSION", [_, .ref c, .ref v], .extSurf c' v' => c = c' ∧ v = v'
  | "B_SPLINE_SURFACE_WITH_KNOTS",
      [_, .int du, .int dv, .list rows, _, _, _, _, .list mu, .list mv, .list ku, .list kv, _],
      .bSplineSurf du' dv' pts' mu' mv' ku' kv' =>
      du = Int.ofNat du' ∧ dv = Int.ofNat dv' ∧
      rows = pts'.map (fun r => StepVal.list (r.map StepVal.ref)) ∧
      mu = mu'.map (fun n => StepVal.int (Int.ofNat n)) ∧
      mv = mv'.map (fun n => StepVal.int (Int.ofNat n)) ∧
      ku = ku'.map StepVal.real ∧ kv = kv'.map StepVal.real
  | _, _, _ => False

/-- Relational decoding of an external-mapping complex entity `(KW_1(...) ... KW_m(...))`.
Requires `StepComplexSorted` on the component keywords! -/
def StepComplexRecordDecodes (comps : List (String × List StepVal)) (e : StepEntity) : Prop :=
  StepComplexSorted (comps.map Prod.fst) ∧
  match e with
  | .geomCtx3D dim units unc =>
      comps.length ≥ 3 ∧
      (∃ u1 u2 n1 n2,
        comps =
          [ ("GEOMETRIC_REPRESENTATION_CONTEXT", [.int (Int.ofNat dim)])
          , ("GLOBAL_UNCERTAINTY_ASSIGNED_CONTEXT", [.list (unc.map StepVal.ref)])
          , ("GLOBAL_UNIT_ASSIGNED_CONTEXT", [.list (units.map StepVal.ref)])
          , ("REPRESENTATION_CONTEXT", [.str n1, .str n2]) ] ∨
        (u1 = units ∧ u2 = unc ∧
          ("GEOMETRIC_REPRESENTATION_CONTEXT", [.int (Int.ofNat dim)]) ∈ comps ∧
          ("GLOBAL_UNCERTAINTY_ASSIGNED_CONTEXT", [.list (unc.map StepVal.ref)]) ∈ comps ∧
          ("GLOBAL_UNIT_ASSIGNED_CONTEXT", [.list (units.map StepVal.ref)]) ∈ comps))
  | .paramCtx2D dim =>
      ("GEOMETRIC_REPRESENTATION_CONTEXT", [.int (Int.ofNat dim)]) ∈ comps ∧
      ("PARAMETRIC_REPRESENTATION_CONTEXT", []) ∈ comps
  | .siUnit "LENGTH_UNIT" pfx nm =>
      let pV := if pfx = "" then StepVal.omitted else StepVal.enum pfx
      comps = [("LENGTH_UNIT", []), ("NAMED_UNIT", [.derived]),
        ("SI_UNIT", [pV, .enum nm])]
  | .siUnit "PLANE_ANGLE_UNIT" pfx nm =>
      let pV := if pfx = "" then StepVal.omitted else StepVal.enum pfx
      comps = [("NAMED_UNIT", [.derived]), ("PLANE_ANGLE_UNIT", []),
        ("SI_UNIT", [pV, .enum nm])]
  | .siUnit "SOLID_ANGLE_UNIT" pfx nm =>
      let pV := if pfx = "" then StepVal.omitted else StepVal.enum pfx
      comps = [("NAMED_UNIT", [.derived]), ("SI_UNIT", [pV, .enum nm]),
        ("SOLID_ANGLE_UNIT", [])]
  | .ratBSplineCrv deg pts mults knots weights =>
      ∃ cf cl si ks nm,
        comps =
          [ ("BOUNDED_CURVE", [])
          , ("B_SPLINE_CURVE", [.int (Int.ofNat deg), .list (pts.map StepVal.ref), cf, cl, si])
          , ("B_SPLINE_CURVE_WITH_KNOTS",
              [.list (mults.map fun n => StepVal.int (Int.ofNat n)),
               .list (knots.map StepVal.real), ks])
          , ("CURVE", [])
          , ("GEOMETRIC_REPRESENTATION_ITEM", [])
          , ("RATIONAL_B_SPLINE_CURVE", [.list (weights.map StepVal.real)])
          , ("REPRESENTATION_ITEM", [.str nm]) ]
  | .ratBSplineSurf du dv pts mu mv ku kv weights =>
      ∃ sf uc vc si ks nm,
        comps =
          [ ("BOUNDED_SURFACE", [])
          , ("B_SPLINE_SURFACE",
              [.int (Int.ofNat du), .int (Int.ofNat dv),
               .list (pts.map fun r => StepVal.list (r.map StepVal.ref)), sf, uc, vc, si])
          , ("B_SPLINE_SURFACE_WITH_KNOTS",
              [.list (mu.map fun n => StepVal.int (Int.ofNat n)),
               .list (mv.map fun n => StepVal.int (Int.ofNat n)),
               .list (ku.map StepVal.real), .list (kv.map StepVal.real), ks])
          , ("GEOMETRIC_REPRESENTATION_ITEM", [])
          , ("RATIONAL_B_SPLINE_SURFACE",
              [.list (weights.map fun r => StepVal.list (r.map StepVal.real))])
          , ("REPRESENTATION_ITEM", [.str nm])
          , ("SURFACE", []) ]
  | .rawComplex recs => comps = recs
  | _ => False

/-- Parse a single simple record `KW(arg_1, ..., arg_k)` from a token stream. -/
def Part21ParseSimpleRec (toks : List Part21Tok) (kw : String) (args : List StepVal)
    (rest : List Part21Tok) : Prop :=
  ∃ r0, toks = .kw kw :: r0 ∧ Part21ParseVal r0 (.list args) rest

/-- Parse a non-empty list of simple records inside a complex `( ... )` record. -/
inductive Part21ParseCompList :
    List Part21Tok → List (String × List StepVal) → List Part21Tok → Prop where
  | one (kw args toks rest) :
      Part21ParseSimpleRec toks kw args rest →
      Part21ParseCompList toks [(kw, args)] rest
  | cons (kw args cs toks mid rest) :
      Part21ParseSimpleRec toks kw args mid →
      Part21ParseCompList mid cs rest →
      Part21ParseCompList toks ((kw, args) :: cs) rest

/-- Parse one `DATA` entity instance (`#id = simple;` or `#id = (complex);`). -/
def Part21ParseRecord (toks : List Part21Tok) (rec : StepRecord) (rest : List Part21Tok) : Prop :=
  ∃ r0, toks = .eid rec.id :: .eq :: r0 ∧
    ((rec.complexKws = none ∧ ∃ kw args,
        Part21ParseSimpleRec r0 kw args (.semi :: rest) ∧
        StepSimpleRecordDecodes kw args rec.entity) ∨
     (∃ comps, rec.complexKws = some (comps.map Prod.fst) ∧
        (∃ r1, r0 = .lparen :: r1 ∧
          Part21ParseCompList r1 comps (.rparen :: .semi :: rest)) ∧
        StepComplexRecordDecodes comps rec.entity))

/-- Parse the sequence of `DATA` records terminating at `ENDSEC; END-ISO-10303-21;`. -/
inductive Part21ParseRecords : List Part21Tok → List StepRecord → Prop where
  | done : Part21ParseRecords [.endSecKw, .isoEnd] []
  | cons (r : StepRecord) (rs : List StepRecord) (toks rest : List Part21Tok) :
      Part21ParseRecord toks r rest →
      Part21ParseRecords rest rs →
      Part21ParseRecords toks (r :: rs)

/-- Parse mandatory Part 21 `HEADER` (`ISO-10303-21; HEADER; FILE_DESCRIPTION; FILE_NAME;
FILE_SCHEMA; ENDSEC; DATA;`). -/
def Part21ParseHeader (toks : List Part21Tok) (hdr : StepHeader) (dataToks : List Part21Tok) :
    Prop :=
  ∃ r1 r2 r3 fdArgs fnArgs fsArgs,
    toks = .isoStart :: .headerKw :: r1 ∧
    Part21ParseSimpleRec r1 "FILE_DESCRIPTION" fdArgs (.semi :: r2) ∧
    Part21ParseSimpleRec r2 "FILE_NAME" fnArgs (.semi :: r3) ∧
    Part21ParseSimpleRec r3 "FILE_SCHEMA" fsArgs (.semi :: .endSecKw :: .dataKw :: dataToks) ∧
    fdArgs = [.list (hdr.description.map StepVal.str), .str hdr.implLevel] ∧
    (∃ auth org pre orig authz,
      fnArgs = [.str hdr.fileName, .str hdr.timeStamp, auth, org, pre, orig, authz]) ∧
    fsArgs = [.list (hdr.schemaIds.map StepVal.str)] ∧
    hdr.schemaIds.length ≥ 1 ∧
    (∃ sid ∈ hdr.schemaIds, StepSchemaIdMatches sid hdr.schemaKind)

/-- **Relation R1 (`Part21Parses`):** raw `.step` `ByteArray` parses cleanly as `F : StepFile`
under ISO 10303-21:2002 with unique positive `#id ≥ 1` and strictly sorted complex entities. -/
def Part21Parses (bytes : ByteArray) (F : StepFile) : Prop :=
  ∃ toks dataToks,
    Part21Lex bytes.toList toks ∧
    Part21ParseHeader toks F.header dataToks ∧
    Part21ParseRecords dataToks F.records ∧
    (F.records.map StepRecord.id).Nodup ∧
    (∀ r ∈ F.records, r.id ≥ 1) ∧
    (∀ r ∈ F.records, ∀ kws, r.complexKws = some kws → StepComplexSorted kws)

/-! ## 3. Layer R2: ISO 10303-42 + AIC 511 + AIC 514 + AP242 Schema Well-Formedness -/

/-- Effective `(start_vp, end_vp)` `EntityId` pair of an `ORIENTED_EDGE` (Part 42 DERIVE). -/
def stepEffEndpoints (env : StepEnv) (oeId : EntityId) : Option (EntityId × EntityId) :=
  match env oeId with
  | some (.orientedEdge _ ecId orient) =>
    match env ecId with
    | some (.edgeCurve _ vs ve _ _) => some (if orient then (vs, ve) else (ve, vs))
    | _ => none
  | _ => none

/-- ISO 10303-42 `path_head_to_tail` + `edge_loop.WR1` exact `VERTEX_POINT` identity (`:=:`). -/
def StepEdgeLoopClosed (env : StepEnv) (oes : List EntityId) : Prop :=
  oes.length ≥ 1 ∧ oes.Nodup ∧
  ∀ i (hi : i < oes.length),
    let j := (i + 1) % oes.length
    have hj : j < oes.length := Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
    ∃ vs1 ve1 vs2 ve2,
      stepEffEndpoints env (oes[i]'hi) = some (vs1, ve1) ∧
      stepEffEndpoints env (oes[j]'hj) = some (vs2, ve2) ∧
      ve1 = vs2

/-- Collect all `(edgeCurveId, effectiveSense)` half-edge uses in a `CLOSED_SHELL`. -/
def stepShellEdgeUses (env : StepEnv) (faces : List EntityId) : List (EntityId × Bool) :=
  faces.flatMap fun afId =>
    match env afId with
    | some (.advancedFace _ bounds _ _) =>
      bounds.flatMap fun fbId =>
        match env fbId with
        | some (.faceBound _ loopId fbOrient _) =>
          match env loopId with
          | some (.edgeLoop _ oes) =>
            oes.filterMap fun oeId =>
              match env oeId with
              | some (.orientedEdge _ ecId oeOrient) =>
                some (ecId, fbOrient == oeOrient)
              | _ => none
          | _ => []
        | _ => []
    | _ => []

/-- Closed 2-manifold pairing per `CLOSED_SHELL`: every referenced `EDGE_CURVE` appears
exactly once with effective sense `true` and once with effective sense `false` (`0` naked edges). -/
def StepShellManifoldClosed (env : StepEnv) (csId : EntityId) : Prop :=
  ∃ nm faces, env csId = some (.closedShell nm faces) ∧ faces.length ≥ 1 ∧
    let uses := stepShellEdgeUses env faces
    ∀ ecId s, (ecId, s) ∈ uses →
      (uses.count (ecId, true) = 1 ∧ uses.count (ecId, false) = 1)

/-- Strict positive NURBS weights & `constraints_param_b_spline` validation in 1D. -/
def StepBSpline1DWf (deg nCtrl : Nat) (mults : List Nat) (knots : List Rat) : Prop :=
  deg ≥ 1 ∧ nCtrl ≥ deg + 1 ∧ knots.length ≥ 2 ∧ mults.length = knots.length ∧
  (∀ i (hi : i < mults.length),
    let k := mults[i]'hi
    1 ≤ k ∧ (if i = 0 ∨ i + 1 = mults.length then k ≤ deg + 1 else k ≤ deg)) ∧
  (mults.foldl (· + ·) 0 = deg + nCtrl + 1) ∧
  (∀ i (hi : i + 1 < knots.length),
    knots[i]'(Nat.lt_trans (Nat.lt_succ_self i) hi) < knots[i + 1]'hi)

/-- Strict positivity of a `Rat` list (NURBS curve weights). -/
def StepRatAllPos (ws : List Rat) : Prop :=
  ∀ w ∈ ws, (0 : Rat) < w

/-- Valid `VERTEX_POINT` referencing a 3D `CARTESIAN_POINT` (AIC 511 `WR4`, `WR7`). -/
def StepVertexPoint3DWf (env : StepEnv) (vpId : EntityId) : Prop :=
  ∃ nm cpId x y z,
    env vpId = some (.vertexPoint nm cpId) ∧
    env cpId = some (.cartesianPt [x, y, z])

/-- Valid 3D `AXIS2_PLACEMENT_3D` with nonzero non-collinear `axis × ref_direction`. -/
def StepAx2_3DWf (env : StepEnv) (ax2Id : EntityId) : Prop :=
  ∃ locId axOpt refOpt ox oy oz,
    env ax2Id = some (.axis2_3d locId axOpt refOpt) ∧
    env locId = some (.cartesianPt [ox, oy, oz]) ∧
    (∀ aId, axOpt = some aId → ∃ ax ay az,
      env aId = some (.direction [ax, ay, az]) ∧ (0 : Rat) < ax * ax + ay * ay + az * az) ∧
    (∀ rId, refOpt = some rId → ∃ rx ry rz,
      env rId = some (.direction [rx, ry, rz]) ∧ (0 : Rat) < rx * rx + ry * ry + rz * rz) ∧
    (∀ aId rId ax ay az rx ry rz,
      axOpt = some aId → refOpt = some rId →
      env aId = some (.direction [ax, ay, az]) →
      env rId = some (.direction [rx, ry, rz]) →
      let cx := ay * rz - az * ry
      let cy := az * rx - ax * rz
      let cz := ax * ry - ay * rx
      (0 : Rat) < cx * cx + cy * cy + cz * cz)

/-- Valid 2D `PCURVE` in a 2D `PARAMETRIC_REPRESENTATION_CONTEXT` (AIC 511 `WR9`). -/
def StepPcurveWf (env : StepEnv) (pcId : EntityId) : Prop :=
  ∃ surfId drId crv2d ctxId,
    env pcId = some (.pcurve surfId drId) ∧
    (env surfId).isSome ∧
    env drId = some (.defRep [crv2d] ctxId) ∧
    env ctxId = some (.paramCtx2D 2) ∧
    (env crv2d).isSome

/-- Valid 3D edge curve geometry under AIC 511 `WR3`, `WR9`, `WR10`. -/
def StepCurve3DWf (env : StepEnv) (crvId : EntityId) : Prop :=
  match env crvId with
  | some (.line pId vId) =>
      ∃ x y z dId mag dx dy dz,
        env pId = some (.cartesianPt [x, y, z]) ∧
        env vId = some (.vector dId mag) ∧ (0 : Rat) ≤ mag ∧
        env dId = some (.direction [dx, dy, dz]) ∧ (0 : Rat) < dx * dx + dy * dy + dz * dz
  | some (.circle posId r) => StepAx2_3DWf env posId ∧ (0 : Rat) < r
  | some (.ellipse posId a b) => StepAx2_3DWf env posId ∧ (0 : Rat) < a ∧ (0 : Rat) < b
  | some (.polyline pts) =>
      pts.length ≥ 3 ∧ ∀ pid ∈ pts, ∃ x y z, env pid = some (.cartesianPt [x, y, z])
  | some (.bSplineCrv deg pts mults knots) =>
      StepBSpline1DWf deg pts.length mults knots ∧
      ∀ pid ∈ pts, ∃ x y z, env pid = some (.cartesianPt [x, y, z])
  | some (.ratBSplineCrv deg pts mults knots ws) =>
      StepBSpline1DWf deg pts.length mults knots ∧
      ws.length = pts.length ∧ StepRatAllPos ws ∧
      ∀ pid ∈ pts, ∃ x y z, env pid = some (.cartesianPt [x, y, z])
  | some (.surfaceCurve c3d pcs master) =>
      (master = "CURVE_3D" ∨ master = "PCURVE_S1" ∨ master = "PCURVE_S2") ∧
      pcs.length ≥ 1 ∧ pcs.length ≤ 2 ∧
      (∀ pcId ∈ pcs, StepPcurveWf env pcId) ∧
      (match env c3d with
       | some (.pcurve _ _) => False
       | some (.surfaceCurve _ _ _) => False
       | some _ => True
       | none => False)
  | _ => False

/-- Valid AIC 511 `WR1` surface (`ELEMENTARY_SURFACE`, `SWEPT_SURFACE`, or `B_SPLINE_SURFACE`)
with strict parameter positivity (`radius > 0`, `CONICAL_SURFACE` `0 < semiAngle < π/2`,
`w > 0`). -/
def StepSurfaceWf (env : StepEnv) (surfId : EntityId) : Prop :=
  match env surfId with
  | some (.plane posId) => StepAx2_3DWf env posId
  | some (.cylSurf posId r) => StepAx2_3DWf env posId ∧ (0 : Rat) < r
  | some (.coneSurf posId r0 ang) =>
      StepAx2_3DWf env posId ∧ (0 : Rat) ≤ r0 ∧
      (0 : CReal) < CReal.ofRat ang ∧ CReal.ofRat ang < cPi / (2 : CReal)
  | some (.sphereSurf posId r) => StepAx2_3DWf env posId ∧ (0 : Rat) < r
  | some (.torusSurf posId rM rm) =>
      StepAx2_3DWf env posId ∧ (0 : Rat) < rM ∧ (0 : Rat) < rm
  | some (.degTorusSurf posId rM rm _) =>
      StepAx2_3DWf env posId ∧ (0 : Rat) < rM ∧ (0 : Rat) < rm ∧ rM < rm
  | some (.revSurf cId ax1Id) =>
      StepCurve3DWf env cId ∧
      ∃ lId axOpt x y z, env ax1Id = some (.axis1 lId axOpt) ∧
        env lId = some (.cartesianPt [x, y, z])
  | some (.extSurf cId vId) =>
      StepCurve3DWf env cId ∧
      ∃ dId mag dx dy dz, env vId = some (.vector dId mag) ∧ (0 : Rat) ≤ mag ∧
        env dId = some (.direction [dx, dy, dz]) ∧ (0 : Rat) < dx * dx + dy * dy + dz * dz
  | some (.bSplineSurf du dv pts mu mv ku kv) =>
      ∃ nv, nv ≥ dv + 1 ∧
        StepBSpline1DWf du pts.length mu ku ∧
        StepBSpline1DWf dv nv mv kv ∧
        (∀ row ∈ pts, row.length = nv ∧
          ∀ pid ∈ row, ∃ x y z, env pid = some (.cartesianPt [x, y, z]))
  | some (.ratBSplineSurf du dv pts mu mv ku kv ws) =>
      ∃ nv, nv ≥ dv + 1 ∧
        StepBSpline1DWf du pts.length mu ku ∧
        StepBSpline1DWf dv nv mv kv ∧
        ws.length = pts.length ∧
        (∀ row ∈ pts, row.length = nv ∧
          ∀ pid ∈ row, ∃ x y z, env pid = some (.cartesianPt [x, y, z])) ∧
        (∀ wrow ∈ ws, wrow.length = nv ∧ StepRatAllPos wrow)
  | _ => False

/-- AIC 511 `WR1–WR10` + Part 42 `face.WR2` + `StepEdgeLoopClosed` for an `ADVANCED_FACE`. -/
def StepAic511FaceWf (env : StepEnv) (afId : EntityId) : Prop :=
  ∃ nm bounds surfId sameSense,
    env afId = some (.advancedFace nm bounds surfId sameSense) ∧
    bounds.length ≥ 1 ∧
    StepSurfaceWf env surfId ∧
    (bounds.filter fun fbId =>
      match env fbId with | some (.faceBound _ _ _ true) => true | _ => false).length ≤ 1 ∧
    ∀ fbId ∈ bounds,
      ∃ fnm loopId fbOri isOuter,
        env fbId = some (.faceBound fnm loopId fbOri isOuter) ∧
        ((∃ lnm oes, env loopId = some (.edgeLoop lnm oes) ∧
            StepEdgeLoopClosed env oes ∧
            ∀ oeId ∈ oes, ∃ onm ecId oeOri,
              env oeId = some (.orientedEdge onm ecId oeOri) ∧
              ∃ enm vs ve crv ss,
                env ecId = some (.edgeCurve enm vs ve crv ss) ∧
                StepVertexPoint3DWf env vs ∧ StepVertexPoint3DWf env ve ∧
                StepCurve3DWf env crv) ∨
         (∃ vnm vpId, env loopId = some (.vertexLoop vnm vpId) ∧
            StepVertexPoint3DWf env vpId))

/-- AIC 514 `WR1–WR6` for an `ADVANCED_BREP_SHAPE_REPRESENTATION` (including `WR5`:
every void `ORIENTED_CLOSED_SHELL` MUST have `orientation = false`!). -/
def StepAic514Wf (env : StepEnv) (absrId : EntityId) : Prop :=
  ∃ nm items ctxId,
    env absrId = some (.advBrepRep nm items ctxId) ∧
    items.length ≥ 1 ∧
    -- WR2: at least one MANIFOLD_SOLID_BREP, BREP_WITH_VOIDS, or MAPPED_ITEM
    (∃ it ∈ items,
      match env it with
      | some (.manifoldBrep _ _) => True
      | some (.brepWithVoids _ _ _) => True
      | some (.mappedItem _ _ _) => True
      | _ => False) ∧
    -- WR1, WR3, WR4, WR5, WR6 for every item
    (∀ it ∈ items,
      match env it with
      | some (.axis2_3d _ _ _) => StepAx2_3DWf env it
      | some (.manifoldBrep _ outerId) =>
          -- WR4: plain CLOSED_SHELL (never ORIENTED_CLOSED_SHELL) + WR3 + 2-manifold
          StepShellManifoldClosed env outerId ∧
          ∃ snm fs, env outerId = some (.closedShell snm fs) ∧
            ∀ afId ∈ fs, StepAic511FaceWf env afId
      | some (.brepWithVoids _ outerId voids) =>
          -- WR4 + WR3 on outer
          StepShellManifoldClosed env outerId ∧
          (∃ snm fs, env outerId = some (.closedShell snm fs) ∧
            ∀ afId ∈ fs, StepAic511FaceWf env afId) ∧
          -- WR5 (CRITICAL): every void is ORIENTED_CLOSED_SHELL with orient = false (.F.)!
          voids.length ≥ 1 ∧
          ∀ vId ∈ voids,
            ∃ vnm csId,
              env vId = some (.orientShell vnm csId false) ∧
              StepShellManifoldClosed env csId ∧
              ∃ cnm cfs, env csId = some (.closedShell cnm cfs) ∧
                ∀ afId ∈ cfs, StepAic511FaceWf env afId
      | some (.mappedItem _ rmId targetId) =>
          -- WR6: MAPPED_ITEM targets another ADVANCED_BREP_SHAPE_REPRESENTATION
          StepAx2_3DWf env targetId ∧
          ∃ origId targetRep,
            env rmId = some (.repMap origId targetRep) ∧
            StepAx2_3DWf env origId ∧
            ∃ rnm rits rctx, env targetRep = some (.advBrepRep rnm rits rctx)
      | _ => False)

/-- Global product, protocol, 3D context, units & unique-uncertainty rules (AP214 + AP242). -/
def StepRootsWf (F : StepFile) (roots : List EntityId) : Prop :=
  let env := F.env
  (F.header.implLevel = "2;1" ∨ F.header.implLevel = "3;1") ∧
  -- AP214/AP242 application_protocol_definition_required
  (∃ apdId acId st sc yr app,
    env apdId = some (.appProtoDef st sc yr acId) ∧
    env acId = some (.appContext app)) ∧
  roots.length ≥ 1 ∧
  ∀ absrId ∈ roots,
    -- Linked via SHAPE_DEFINITION_REPRESENTATION <- PRODUCT_DEFINITION_SHAPE <- PRODUCT_DEFINITION
    (∃ sdrId pdsId pdId pdfId pdcId prodId pdsNm pdI pdfI prodI prodNm pcs,
      env sdrId = some (.shapeDefRep pdsId absrId) ∧
      env pdsId = some (.prodDefShape pdsNm pdId) ∧
      env pdId = some (.prodDef pdI pdfId pdcId) ∧
      env pdfId = some (.prodDefForm pdfI prodId) ∧
      env prodId = some (.product prodI prodNm pcs) ∧
      pcs.length ≥ 1) ∧
    -- 3D geometric context with length/angle units and unique positive uncertainty
    (∃ nm items ctxId units unc,
      env absrId = some (.advBrepRep nm items ctxId) ∧
      env ctxId = some (.geomCtx3D 3 units unc) ∧
      (∃ lu ∈ units, ∃ pfx unm, env lu = some (.siUnit "LENGTH_UNIT" pfx unm)) ∧
      (∃ au ∈ units, ∃ pfx unm, env au = some (.siUnit "PLANE_ANGLE_UNIT" pfx unm)) ∧
      unc.length ≥ 1 ∧
      (∀ uId ∈ unc, ∃ val unitId unm,
        env uId = some (.uncertainty val unitId unm) ∧ (0 : Rat) < val) ∧
      (unc.filterMap fun uId =>
        match env uId with | some (.uncertainty _ _ unm) => some unm | _ => none).Nodup) ∧
    StepAic514Wf env absrId

/-- Zero dangling `#id` references across all records in `F`. -/
def StepNoDanglingRefs (F : StepFile) : Prop :=
  ∀ r ∈ F.records, ∀ refId, StepEntityHasRef r.entity refId → (F.env refId).isSome

/-- **Relation R2 (`StepSchemaWf`):** full ISO 10303-42 + AIC 511 + AIC 514 + AP242 conformance. -/
def StepSchemaWf (F : StepFile) (roots : List EntityId) : Prop :=
  StepNoDanglingRefs F ∧ StepRootsWf F roots

/-! ## 4. Layer R3: Exact Mathematical Denotation Over `CReal³` -/

noncomputable def stepPt3Add (a b : Pt3) : Pt3 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

noncomputable def stepPt3Sub (a b : Pt3) : Pt3 :=
  (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

noncomputable def stepPt3Scale (s : CReal) (v : Pt3) : Pt3 :=
  (s * v.1, s * v.2.1, s * v.2.2)

noncomputable def stepPt3Neg (v : Pt3) : Pt3 :=
  (-v.1, -v.2.1, -v.2.2)

noncomputable def stepPt3Dot (a b : Pt3) : CReal :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

noncomputable def stepPt3Cross (a b : Pt3) : Pt3 :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1,
   a.2.2 * b.1 - a.1 * b.2.2,
   a.1 * b.2.1 - a.2.1 * b.1)

noncomputable def stepPt3NormSq (v : Pt3) : CReal :=
  stepPt3Dot v v

/-- `L_∞` coordinate-wise proximity `‖p - q‖_∞ ≤ ε` over `CReal³`. -/
def Pt3DistInfLe (p q : Pt3) (ε : CReal) : Prop :=
  -ε ≤ p.1 - q.1 ∧ p.1 - q.1 ≤ ε ∧
  -ε ≤ p.2.1 - q.2.1 ∧ p.2.1 - q.2.1 ≤ ε ∧
  -ε ≤ p.2.2 - q.2.2 ∧ p.2.2 - q.2.2 ≤ ε

/-- Length scale factor in mm from an SI length unit (`MILLI METRE → 1`, `METRE → 1000`). -/
noncomputable def siLengthScaleMm (pfx unitName : String) : CReal :=
  if unitName == "METRE" then
    if pfx == "MILLI" then (1 : CReal)
    else if pfx == "" then CReal.ofRat (1000 : Rat)
    else (1 : CReal)
  else (1 : CReal)

/-- Exact `CReal³` point denoted by a 3D `CARTESIAN_POINT` scaled by `sL`. -/
def StepDenotePt (env : StepEnv) (sL : CReal) (cpId : EntityId) (p : Pt3) : Prop :=
  ∃ x y z, env cpId = some (.cartesianPt [x, y, z]) ∧
    p = (sL * CReal.ofRat x, sL * CReal.ofRat y, sL * CReal.ofRat z)

/-- Exact `CReal³` point denoted by a `VERTEX_POINT`. -/
def StepDenoteVp (env : StepEnv) (sL : CReal) (vpId : EntityId) (p : Pt3) : Prop :=
  ∃ nm cpId, env vpId = some (.vertexPoint nm cpId) ∧ StepDenotePt env sL cpId p

/-- Exact `SO(3)` right-handed orthonormal frame `(X, Y, Z)` built from `AXIS2_PLACEMENT_3D`
via ISO 10303-42 `build_axes` + `first_proj_axis`. -/
def StepRightHandedFrame (a r X Y Z : Pt3) : Prop :=
  stepPt3NormSq X = 1 ∧ stepPt3NormSq Y = 1 ∧ stepPt3NormSq Z = 1 ∧
  stepPt3Dot X Y = 0 ∧ stepPt3Dot X Z = 0 ∧ stepPt3Dot Y Z = 0 ∧
  stepPt3Cross Z X = Y ∧
  (∃ ka : CReal, (0 : CReal) < ka ∧ a = stepPt3Scale ka Z) ∧
  (∃ kr : CReal, (0 : CReal) < kr ∧
    stepPt3Sub r (stepPt3Scale (stepPt3Dot r Z) Z) = stepPt3Scale kr X)

/-- Relational frame denotation for `AXIS2_PLACEMENT_3D`. -/
def StepDenoteAx2_3D (env : StepEnv) (sL : CReal) (ax2Id : EntityId) (O X Y Z : Pt3) : Prop :=
  ∃ locId axOpt refOpt a r,
    env ax2Id = some (.axis2_3d locId axOpt refOpt) ∧
    StepDenotePt env sL locId O ∧
    (match axOpt with
     | none => a = ((0 : CReal), (0 : CReal), (1 : CReal))
     | some aId => ∃ ax ay az, env aId = some (.direction [ax, ay, az]) ∧
         a = (CReal.ofRat ax, CReal.ofRat ay, CReal.ofRat az)) ∧
    (match refOpt with
     | none =>
         (stepPt3NormSq (stepPt3Cross a ((1 : CReal), (0 : CReal), (0 : CReal))) ≠ 0 ∧
           r = ((1 : CReal), (0 : CReal), (0 : CReal))) ∨
         (stepPt3NormSq (stepPt3Cross a ((1 : CReal), (0 : CReal), (0 : CReal))) = 0 ∧
           r = ((0 : CReal), (1 : CReal), (0 : CReal)))
     | some rId => ∃ rx ry rz, env rId = some (.direction [rx, ry, rz]) ∧
         r = (CReal.ofRat rx, CReal.ofRat ry, CReal.ofRat rz)) ∧
    StepRightHandedFrame a r X Y Z

/-- Exact `CReal³` parametric surface `(S, N_geom)` denotation (ISO 10303-42).
Formalized in closed form for elementary analytic surfaces (`PLANE`, `CYLINDRICAL_SURFACE`,
`CONICAL_SURFACE`, `SPHERICAL_SURFACE`, `TOROIDAL_SURFACE`); freeform NURBS, swept, and
degenerate-torus arms are structural well-formedness placeholders (`True`) whose parameter
positivity and complex-entity ordering are checked in `StepSchemaWf`. -/
def StepDenoteSurf (env : StepEnv) (sL : CReal) (surfId : EntityId)
    (S Ngeom : CReal → CReal → Pt3) : Prop :=
  match env surfId with
  | some (.plane posId) =>
      ∃ O X Y Z, StepDenoteAx2_3D env sL posId O X Y Z ∧
        (∀ u v, S u v = stepPt3Add O (stepPt3Add (stepPt3Scale u X) (stepPt3Scale v Y))) ∧
        (∀ u v, Ngeom u v = Z)
  | some (.cylSurf posId r) =>
      ∃ O X Y Z, StepDenoteAx2_3D env sL posId O X Y Z ∧
        let R := sL * CReal.ofRat r
        (∀ u v, S u v = stepPt3Add O (stepPt3Add
          (stepPt3Scale R (stepPt3Add (stepPt3Scale (cCos u) X) (stepPt3Scale (cSin u) Y)))
          (stepPt3Scale v Z))) ∧
        (∀ u v, Ngeom u v = stepPt3Add (stepPt3Scale (cCos u) X) (stepPt3Scale (cSin u) Y))
  | some (.coneSurf posId r0 ang) =>
      ∃ O X Y Z, StepDenoteAx2_3D env sL posId O X Y Z ∧
        let R0 := sL * CReal.ofRat r0
        let al := CReal.ofRat ang
        (∀ u v, S u v = stepPt3Add O (stepPt3Add
          (stepPt3Scale (R0 + v * cSin al)
            (stepPt3Add (stepPt3Scale (cCos u) X) (stepPt3Scale (cSin u) Y)))
          (stepPt3Scale (v * cCos al) Z))) ∧
        (∀ u v, Ngeom u v = stepPt3Sub
          (stepPt3Scale (cCos al)
            (stepPt3Add (stepPt3Scale (cCos u) X) (stepPt3Scale (cSin u) Y)))
          (stepPt3Scale (cSin al) Z))
  | some (.sphereSurf posId r) =>
      ∃ O X Y Z, StepDenoteAx2_3D env sL posId O X Y Z ∧
        let R := sL * CReal.ofRat r
        (∀ u v, S u v = stepPt3Add O (stepPt3Add
          (stepPt3Scale (R * cCos v)
            (stepPt3Add (stepPt3Scale (cCos u) X) (stepPt3Scale (cSin u) Y)))
          (stepPt3Scale (R * cSin v) Z))) ∧
        (∀ u v, Ngeom u v = stepPt3Add
          (stepPt3Scale (cCos v)
            (stepPt3Add (stepPt3Scale (cCos u) X) (stepPt3Scale (cSin u) Y)))
          (stepPt3Scale (cSin v) Z))
  | some (.torusSurf posId rMaj rMin) =>
      ∃ O X Y Z, StepDenoteAx2_3D env sL posId O X Y Z ∧
        let R := sL * CReal.ofRat rMaj
        let r := sL * CReal.ofRat rMin
        (∀ u v, S u v = stepPt3Add O (stepPt3Add
          (stepPt3Scale (R + r * cCos v)
            (stepPt3Add (stepPt3Scale (cCos u) X) (stepPt3Scale (cSin u) Y)))
          (stepPt3Scale (r * cSin v) Z))) ∧
        (∀ u v, Ngeom u v = stepPt3Add
          (stepPt3Scale (cCos v)
            (stepPt3Add (stepPt3Scale (cCos u) X) (stepPt3Scale (cSin u) Y)))
          (stepPt3Scale (cSin v) Z))
  | some (.bSplineSurf _ _ _ _ _ _ _) => True
  | some (.ratBSplineSurf _ _ _ _ _ _ _ _) => True
  | some (.revSurf _ _) => True
  | some (.extSurf _ _) => True
  | some (.degTorusSurf _ _ _ _) => True
  | _ => False

/-- Topological face normal `N_topo = ±N_geom` (flipped when `sameSense = false` or inside
a void `ORIENTED_CLOSED_SHELL(..., .F.)`). -/
noncomputable def stepEffectiveNormal (sameSense shellOrient : Bool) (Ngeom : Pt3) : Pt3 :=
  if sameSense == shellOrient then Ngeom else stepPt3Neg Ngeom

/-- Optional `PCURVE` consistency: whenever an `EDGE_CURVE` carries a `SURFACE_CURVE` with
2D `PCURVE`s, every attached `PCURVE` `C_2D(t)` maps via its basis surface `S_f` within `ε`
of the 3D curve `C_3D(t)` on `[t0, t1]`. -/
def StepPcurveConsistent (env : StepEnv) (sL ε : CReal) (crvId : EntityId)
    (C3d : CReal → Pt3) (t0 t1 : CReal) : Prop :=
  match env crvId with
  | some (.surfaceCurve _ pcs _) =>
      ∀ pcId ∈ pcs, ∀ surfId drId,
        env pcId = some (.pcurve surfId drId) →
        ∃ (S Ngeom : CReal → CReal → Pt3) (C2d : CReal → CReal × CReal),
          StepDenoteSurf env sL surfId S Ngeom ∧
          ∀ t, (t0 ≤ t ∧ t ≤ t1) ∨ (t1 ≤ t ∧ t ≤ t0) →
            Pt3DistInfLe (S (C2d t).1 (C2d t).2) (C3d t) ε
  | _ => True

/-- Exact `CReal³` parametric curve denotation for primitive 3D curves (non-`SURFACE_CURVE`).
Formalized in closed form for elementary analytic curves (`LINE`, `CIRCLE`, `ELLIPSE`);
B-spline and polyline arms are structural well-formedness placeholders (`True`) whose
parameters, weights, and `>= 3` point counts are enforced by `StepSchemaWf`. -/
def StepDenoteBasicCurve (env : StepEnv) (sL : CReal) (crvId : EntityId)
    (C : CReal → Pt3) : Prop :=
  match env crvId with
  | some (.line pId vId) =>
      ∃ P0 dId mag dx dy dz du,
        StepDenotePt env sL pId P0 ∧
        env vId = some (.vector dId mag) ∧
        env dId = some (.direction [dx, dy, dz]) ∧
        stepPt3NormSq du = 1 ∧
        (∃ k : CReal, (0 : CReal) < k ∧
          (CReal.ofRat dx, CReal.ofRat dy, CReal.ofRat dz) = stepPt3Scale k du) ∧
        ∀ t, C t = stepPt3Add P0 (stepPt3Scale (t * (sL * CReal.ofRat mag)) du)
  | some (.circle posId r) =>
      ∃ O X Y Z, StepDenoteAx2_3D env sL posId O X Y Z ∧
        let R := sL * CReal.ofRat r
        ∀ t, C t = stepPt3Add O
          (stepPt3Scale R (stepPt3Add (stepPt3Scale (cCos t) X) (stepPt3Scale (cSin t) Y)))
  | some (.ellipse posId a b) =>
      ∃ O X Y Z, StepDenoteAx2_3D env sL posId O X Y Z ∧
        let A := sL * CReal.ofRat a
        let B := sL * CReal.ofRat b
        ∀ t, C t = stepPt3Add O
          (stepPt3Add (stepPt3Scale (A * cCos t) X) (stepPt3Scale (B * cSin t) Y))
  | some (.bSplineCrv _ _ _ _) => True
  | some (.ratBSplineCrv _ _ _ _ _) => True
  | some (.polyline _) => True
  | _ => False

/-- Exact `CReal³` parametric curve denotation (unwrapping `SURFACE_CURVE` to its 3D curve). -/
def StepDenoteCurve (env : StepEnv) (sL : CReal) (crvId : EntityId) (C : CReal → Pt3) : Prop :=
  match env crvId with
  | some (.surfaceCurve c3d _ _) => StepDenoteBasicCurve env sL c3d C
  | _ => StepDenoteBasicCurve env sL crvId C

/-- `EDGE_CURVE` endpoint & optional `PCURVE` `ε`-consistency. -/
def StepEdgeCurveConsistent (env : StepEnv) (sL ε : CReal) (ecId : EntityId) : Prop :=
  ∃ nm vs ve crv ss ps pe C t0 t1,
    env ecId = some (.edgeCurve nm vs ve crv ss) ∧
    StepDenoteVp env sL vs ps ∧ StepDenoteVp env sL ve pe ∧
    StepDenoteCurve env sL crv C ∧
    (if ss then t0 < t1 else t1 < t0) ∧
    Pt3DistInfLe (C t0) ps ε ∧ Pt3DistInfLe (C t1) pe ε ∧
    StepPcurveConsistent env sL ε crv C t0 t1

/-- All `CLOSED_SHELL` IDs reachable from root `ADVANCED_BREP_SHAPE_REPRESENTATION`s
together with their effective shell orientation (`true` for outer, `false` for void). -/
def StepRootShells (env : StepEnv) (roots : List EntityId) (csId : EntityId)
    (shellOrient : Bool) : Prop :=
  ∃ absrId ∈ roots, ∃ nm items ctxId it,
    env absrId = some (.advBrepRep nm items ctxId) ∧ it ∈ items ∧
    ((∃ snm, env it = some (.manifoldBrep snm csId) ∧ shellOrient = true) ∨
     (∃ snm voids, env it = some (.brepWithVoids snm csId voids) ∧ shellOrient = true) ∨
     (∃ snm outer voids vId vnm,
        env it = some (.brepWithVoids snm outer voids) ∧ vId ∈ voids ∧
        env vId = some (.orientShell vnm csId shellOrient)))

/-- Abstract trimmed-face point-set family associated with a STEP `StepFile` (maps each
`ADVANCED_FACE` entity ID to its exact trimmed subset of `CReal³` lying on `StepDenoteSurf`). -/
abbrev StepFaceDomMap := EntityId → Set3

/-- Admissibility of a face-domain interpretation `dom` for `F` at length scale `sL`:
every point in `dom afId` lies on `afId`'s denoted STEP surface. -/
def StepFaceDomValid (env : StepEnv) (sL : CReal) (dom : StepFaceDomMap) : Prop :=
  ∀ afId nm bs surfId ss,
    env afId = some (.advancedFace nm bs surfId ss) →
    ∃ S Ngeom, StepDenoteSurf env sL surfId S Ngeom ∧
      ∀ p, dom afId p → ∃ u v, S u v = p

/-- Total geometric boundary `Set3` denoted by all reachable faces of `(F, roots)` under `dom`. -/
def StepGeomBoundary (env : StepEnv) (roots : List EntityId) (dom : StepFaceDomMap) : Set3 :=
  fun p => ∃ csId ori snm faces afId,
    StepRootShells env roots csId ori ∧
    env csId = some (.closedShell snm faces) ∧
    afId ∈ faces ∧ dom afId p

/-! ## 5. Layer R4: Witness Bijection & Top-Level `StoresBRep` -/

/-- Witness maps relating a kernel `BRepSpec` (`BRepRef`) to a well-formed STEP `StepEnv`. -/
structure StepStorageWitness where
  scaleMm  : CReal
  faceDom  : StepFaceDomMap
  phiVert  : Nat → EntityId          -- GeomVert idx    -> VERTEX_POINT id
  phiShell : Nat → EntityId          -- Sheet idx       -> CLOSED_SHELL id
  phiVoid  : Nat → Option EntityId   -- Cavity sheet    -> ORIENTED_CLOSED_SHELL id
  phiFace  : Nat → Nat → EntityId    -- (sheet, face)   -> ADVANCED_FACE id
  phiEdge  : Nat → Nat → EntityId    -- (sheet, te)     -> EDGE_CURVE id
  phiHe    : Nat → Nat → EntityId    -- (sheet, he)     -> ORIENTED_EDGE id
  phiFb    : Nat → Nat → EntityId    -- (sheet, he)     -> enclosing FACE_BOUND id

/-- Bidirectional `ε`-Hausdorff proximity between two `Set3` surfaces in `L_∞`. -/
def Set3EpsClose (A B : Set3) (ε : CReal) : Prop :=
  (∀ p, A p → ∃ q, B q ∧ Pt3DistInfLe p q ε) ∧
  (∀ q, B q → ∃ p, A p ∧ Pt3DistInfLe p q ε)

/-- Per-sheet topological bijection between `SheetRef` `s` and STEP `CLOSED_SHELL` `csId`. -/
def StepSheetRefines (env : StepEnv) (w : StepStorageWitness) (si : Nat) (s : SheetRef)
    (ε : CReal) : Prop :=
  let csId := w.phiShell si
  let n := s.halfEdges.length
  let d : HalfEdgeRef := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, false⟩
  -- Combinatorial size & Euler invariants linked to kernel sheet
  0 < n ∧ n ≤ 0x1FFFFFFF ∧ 0 < s.numTopoVerts ∧ 0 < s.numTopoEdges ∧ 0 < s.faces.length ∧
  (s.halfEdges.filter fun h => !h.isPoleEdge).length = 2 * s.numTopoEdges ∧
  s.eulerChar ≤ 2 ∧ s.eulerChar % 2 = 0 ∧
  -- Exact bijection between sheet faces and CLOSED_SHELL.cfs_faces
  (∃ snm afs, env csId = some (.closedShell snm afs) ∧
    afs.length = s.faces.length ∧
    (∀ f (hf : f < s.faces.length), w.phiFace si f ∈ afs ∧
      Set3EpsClose (s.faces[f]'hf).PointSet (w.faceDom (w.phiFace si f)) ε) ∧
    (∀ af ∈ afs, ∃ f : Nat, f < s.faces.length ∧ w.phiFace si f = af)) ∧
  -- Exact half-edge, loop-chain, TopoEdge & twin-involution bijection
  (∀ i, i < n →
    let h := s.halfEdges.getD i d
    h.srcVert < s.numTopoVerts ∧ h.dstVert < s.numTopoVerts ∧
    h.topoEdge < s.numTopoEdges ∧ h.faceIdx < s.faces.length ∧
    h.next < n ∧ h.prev < n ∧ h.next ≠ i ∧ h.prev ≠ i ∧
    let hn := s.halfEdges.getD h.next d
    let hp := s.halfEdges.getD h.prev d
    hn.prev = i ∧ hp.next = i ∧
    hn.srcVert = h.dstVert ∧ hn.geomVertS = h.geomVertD ∧ hn.faceIdx = h.faceIdx ∧
    (h.isPoleEdge = true → h.geomVertS = h.geomVertD) ∧
    (h.isPoleEdge = false →
      -- Non-pole half-edge maps to ORIENTED_EDGE on phiEdge(si, h.topoEdge)
      -- AND is bound via w.phiFb(si, i) into w.phiFace(si, h.faceIdx)'s EDGE_LOOP!
      (∃ fnm fbs fsf fss bnm lpId fbOri isOut elNm oes,
        env (w.phiFace si h.faceIdx) = some (.advancedFace fnm fbs fsf fss) ∧
        w.phiFb si i ∈ fbs ∧
        env (w.phiFb si i) = some (.faceBound bnm lpId fbOri isOut) ∧
        env lpId = some (.edgeLoop elNm oes) ∧
        w.phiHe si i ∈ oes) ∧
      (∃ onm oeOri enm vs ve crv ss,
        env (w.phiHe si i) = some (.orientedEdge onm (w.phiEdge si h.topoEdge) oeOri) ∧
        env (w.phiEdge si h.topoEdge) = some (.edgeCurve enm vs ve crv ss) ∧
        (if oeOri then vs else ve) = w.phiVert h.geomVertS ∧
        (if oeOri then ve else vs) = w.phiVert h.geomVertD ∧
        StepEdgeCurveConsistent env w.scaleMm ε (w.phiEdge si h.topoEdge)) ∧
      -- Twin involution preserved literally on the same EDGE_CURVE with opposite orientation
      h.twin < n ∧ h.twin ≠ i ∧
      let tw := s.halfEdges.getD h.twin d
      tw.isPoleEdge = false ∧ tw.twin = i ∧
      tw.srcVert = h.dstVert ∧ tw.dstVert = h.srcVert ∧
      tw.geomVertS = h.geomVertD ∧ tw.geomVertD = h.geomVertS ∧
      tw.topoEdge = h.topoEdge ∧ tw.geomCurve = h.geomCurve ∧
      (∀ onm1 o1 onm2 o2,
        env (w.phiHe si i) = some (.orientedEdge onm1 (w.phiEdge si h.topoEdge) o1) →
        env (w.phiHe si h.twin) = some (.orientedEdge onm2 (w.phiEdge si h.topoEdge) o2) →
        o1 = !o2) ∧
      -- Strict degree-2 uniqueness per TopoEdge within sheet
      (∀ j, j < n → j ≠ i → j ≠ h.twin →
        let hj := s.halfEdges.getD j d
        hj.isPoleEdge = false → hj.topoEdge ≠ h.topoEdge)))

/-- **Relation R4 (`StepRefines`):** exact topological bijection + `ε`-accurate `CReal³`
geometry refinement between well-formed `(F, roots)` and kernel B-Rep `B`. -/
def StepRefines (F : StepFile) (roots : List EntityId) (w : StepStorageWitness)
    (B : BRepSpec) (ε : CReal) : Prop :=
  let env := F.env
  (0 : CReal) < w.scaleMm ∧ (0 : CReal) ≤ ε ∧
  StepFaceDomValid env w.scaleMm w.faceDom ∧
  -- Injective GeomVert <-> VERTEX_POINT map (zero vertex aliasing!) + ε-accurate coordinates
  (∀ i j, i < B.geomVerts.length → j < B.geomVerts.length →
    w.phiVert i = w.phiVert j → i = j) ∧
  (∀ i (hi : i < B.geomVerts.length),
    ∃ pStep, StepDenoteVp env w.scaleMm (w.phiVert i) pStep ∧
      Pt3DistInfLe pStep (B.geomVerts[i]'hi) ε) ∧
  -- Exact bijection between B.sheets and root shells (outer = true, cavity void = false)
  (∀ si (hsi : si < B.sheets.length),
    (∃ ori, StepRootShells env roots (w.phiShell si) ori ∧
      (ori = false ↔ (w.phiVoid si).isSome)) ∧
    (∀ vId, w.phiVoid si = some vId →
      ∃ vnm, env vId = some (.orientShell vnm (w.phiShell si) false)) ∧
    StepSheetRefines env w si (B.sheets[si]'hsi) ε) ∧
  (∀ csId ori, StepRootShells env roots csId ori →
    ∃ si : Nat, si < B.sheets.length ∧ w.phiShell si = csId)

/-- **Top-Level Relational Specification (`StoresBRep`):**
`bytes` is a valid ISO 10303-21:2002 / Part 42 / AIC 511 / AIC 514 (dual AP214 Ed.3 + AP242)
STEP file storing kernel B-Rep `B` with exact topological bijection and `ε`-accurate `CReal³`
geometry. -/
def StoresBRep (bytes : ByteArray) (B : BRepSpec) (ε : CReal) : Prop :=
  ∃ F roots w,
    Part21Parses bytes F ∧
    StepSchemaWf F roots ∧
    StepRefines F roots w B ε

/-- **Top-Level Relational Solid Specification (`StoresBRepSet3`):**
links serialized `.step` `bytes` all the way to Requicha regularized point-set solid `S : Set3`. -/
def StoresBRepSet3 (SignedWindingRel : BRepRef → Pt3 → Nat → Int → Prop)
    (bytes : ByteArray) (B : BRepSpec) (S : Set3) (ε : CReal) : Prop :=
  StoresBRep bytes B ε ∧ RepresentsWith SignedWindingRel B S

end

end LeanQbe.T.Examples.BRep.Ref
