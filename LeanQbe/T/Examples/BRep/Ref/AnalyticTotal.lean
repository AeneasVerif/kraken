/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.QuadricSsi

/-!
# Pure Mathematical Reference Model for Verified Analytic CAD Total Booleans (`T2b`)
  (`BRep/Ref/AnalyticTotal.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems/lemmas, `0` C0/Spec/Proof
imports, `100%` `@[expose]`, all `CReal`/`Rat` value definitions marked `noncomputable def`) for
`NativeBRepAnalyticTotal` — closing conditional geometric totality for ALL analytic CAD solids
bounded by planes, cylinders, cones, spheres, and tori (degree `<= 4`):
1. **Arbitrary-Order Local Contact-Jet Ordering (`jet_ord <= 8`)**:
   `AtotalJetSectorModel`, `atotalJetValid`, `atotalJetVecLt`, `atotalJetLt`, `atotalSameJet`,
   `atotalJetSectorOfQssi` (strict generalization of `QuadricSsi.qssiSectorJetLt`), and exact
   in-place insertion-sort model `atotalSortJetSectors`.
2. **Exact 3D Collins CAD Cylindrical Cell-Stack Model (`3D -> 2D -> 1D`)**:
   `AtotalBaseCell2DModel`, `AtotalCadCell3Model`, `AtotalCadAdjModel`, `AtotalSheetModel`,
   `AtotalCadWf`, `atotalClassifyOpenCells`, `atotalPropagateClosure`, `atotalRegularizeBool3D`,
   and `Set3` cell-decomposition semantics (`AtotalCad3DSemantic`, `atotalKeptSolidSet3`).
3. **Regularized 2-Chain Boundary Extraction, `2k`-Sheet Cellular Pinch Twin Involution, &
   Triple-Surface (`d >= 3`) Vertex-Star Link Balance**:
   `AtotalBndFaceModel`, `atotalExtractRegBoundary`, `atotalCellSheetFlux`,
   `atotalExtractedSheetFlux`, `AtotalBranchModel`, `AtotalPinchTwinModel`,
   `atotalDecomposeBranchPinch`, `AtotalVertStarModel`, `AtotalVertIncidModel`,
   `AtotalVertStarOk`, and end-to-end total pipeline `atotalRunPipeline`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Fixed Pure-GPR Bounds, Op Codes, & Flag Constants -/

abbrev atotalMaxJetOrd : Nat := 8
abbrev atotalMaxCoord : Int := 1048576
abbrev atotalMaxCoordNat : Nat := 1048576
abbrev atotalMaxBase : Nat := 4096
abbrev atotalMaxCells : Nat := 16384
abbrev atotalMaxAdjs : Nat := 16384
abbrev atotalMaxSheets : Nat := 16384
abbrev atotalMaxBranches : Nat := 4096
abbrev atotalMaxSectors : Nat := 16384
abbrev atotalMaxVerts : Nat := 4096
abbrev atotalMaxIncids : Nat := 16384

abbrev atotalFlagActive : BitVec 32 := 1#32
abbrev atotalFlagUnbounded : BitVec 32 := 3#32
abbrev atotalCtxActive : Nat := 1

/-- Exact symmetric coordinate & Taylor/Puiseux jet-coefficient bound `|v| ≤ 2^20`. -/
def atotalCoordBounded (v : Int) : Prop :=
  -atotalMaxCoord ≤ v ∧ v ≤ atotalMaxCoord

/-- Decode numeric C0 Boolean opcode (`0=UNION, 1=INTER, 2=DIFF`) to `BoolOp`. -/
def atotalOpOfNat (op : Nat) : BoolOp :=
  match op with
  | 0 => .union
  | 1 => .inter
  | _ => .diff

/-- Exact 3-bit Boolean operation on `{0, 1}` cell membership bits (`0=UNION, 1=INTER, 2=DIFF`). -/
def atotalBoolOpBit (op inA inB : Nat) : Nat :=
  if op = 0 then
    if inA = 1 ∨ inB = 1 then 1 else 0
  else if op = 1 then
    if inA = 1 ∧ inB = 1 then 1 else 0
  else
    if inA = 1 ∧ inB = 0 then 1 else 0

/-- Exact `Set3` raw (unregularized) Boolean operation matching `op ∈ {0, 1, 2}`. -/
def atotalRawSet3Op (op : Nat) (A B : Set3) : Set3 :=
  if op = 0 then fun p => A p ∨ B p
  else if op = 1 then fun p => A p ∧ B p
  else fun p => A p ∧ ¬ B p

/-! ## 2. LP64 Struct Models -/

/-- Pure mathematical model of 128-byte `BrepAtotalJetSector` (arbitrary-order `K ≤ 8` jet). -/
structure AtotalJetSectorModel where
  tx        : Int
  ty        : Int
  jetC      : List Int
  jetOrd    : Nat
  surfId    : Nat
  sideFlag  : Nat
  cellBelow : Nat
  cellAbove : Nat
  faceId    : Nat
  orientBit : Nat
  flags     : BitVec 32
  branchId  : Nat
  pad       : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Pure mathematical model of 32-byte `BrepAtotalBaseCell2D`. -/
structure AtotalBaseCell2DModel where
  baseId     : Nat
  dim2       : Nat
  stackFirst : Nat
  stackLen   : Nat
  cad2dCell  : Nat
  flags      : BitVec 32
  pad        : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Pure mathematical model of 64-byte `BrepAtotalCadCell3`. -/
structure AtotalCadCell3Model where
  cellId    : Nat
  baseId    : Nat
  stackPos  : Nat
  isSection : Nat
  sigmaA    : Int
  sigmaB    : Int
  inA       : Nat
  inB       : Nat
  zLo       : Int
  zHi       : Int
  surfId    : Nat
  keep3d    : Nat
  inClosure : Nat
  flags     : BitVec 32
  deriving DecidableEq, Repr, Inhabited

/-- Pure mathematical model of 32-byte `BrepAtotalCadAdj`. -/
structure AtotalCadAdjModel where
  lowCell  : Nat
  openCell : Nat
  adjKind  : Nat
  flags    : BitVec 32
  pad0     : Nat
  pad1     : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Pure mathematical model of 32-byte `BrepAtotalSheet`. -/
structure AtotalSheetModel where
  sheetId   : Nat
  cellId    : Nat
  surfId    : Nat
  cellBelow : Nat
  cellAbove : Nat
  uvLoopId  : Nat
  flags     : BitVec 32
  pad       : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Pure mathematical model of 32-byte `BrepAtotalBndFace` (emitted boundary face). -/
structure AtotalBndFaceModel where
  outId    : Nat
  sheetId  : Nat
  surfId   : Nat
  cellIn   : Nat
  cellOut  : Nat
  orient   : Int
  uvLoopId : Nat
  flags    : BitVec 32
  deriving DecidableEq, Repr, Inhabited

/-- Pure mathematical model of 32-byte `BrepAtotalBranch`. -/
structure AtotalBranchModel where
  branchId    : Nat
  sectorFirst : Nat
  sectorDeg   : Nat
  v0          : Nat
  v1          : Nat
  flags       : BitVec 32
  pad         : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Pure mathematical model of 32-byte `BrepAtotalPinchTwin` (emitted manifold twin pair). -/
structure AtotalPinchTwinModel where
  branchId  : Nat
  slotIdx   : Nat
  sectorIdx : Nat
  faceId    : Nat
  twinSlot  : Nat
  twinSec   : Nat
  shellPair : Nat
  orient    : Int
  deriving DecidableEq, Repr, Inhabited

/-- Pure mathematical model of 32-byte `BrepAtotalVertStar`. -/
structure AtotalVertStarModel where
  vertId      : Nat
  surfValence : Nat
  incFirst    : Nat
  incCount    : Nat
  vertKind    : Nat
  flags       : BitVec 32
  pad         : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Pure mathematical model of 32-byte `BrepAtotalVertIncid`. -/
structure AtotalVertIncidModel where
  vertId   : Nat
  branchId : Nat
  sheetId  : Nat
  dirIn    : Nat
  pairIdx  : Nat
  flags    : BitVec 32
  pad      : Nat
  deriving DecidableEq, Repr, Inhabited

/-! ## 3. Arbitrary-Order (`K ≤ 8`) Local Contact-Jet Sector Ordering & Sorter -/

/-- Exact half-plane classification for nonzero 2D radial tangent `(tx, ty)`:
`0` for upper half-plane (`ty > 0 ∨ (ty = 0 ∧ tx > 0)`), `1` for lower half-plane. -/
def atotalHalfPlane (tx ty : Int) : Nat :=
  if 0 < ty ∨ (ty = 0 ∧ 0 < tx) then 0 else 1

/-- Sector jet validity: `jetC.length = 8`, `1 ≤ jetOrd ≤ 8`, `|tx|, |ty|, |jetC[k]| ≤ 2^20`,
`(tx, ty) ≠ (0, 0)`, and trailing coefficients `k ≥ jetOrd` are canonical `0`. -/
def atotalJetValid (s : AtotalJetSectorModel) : Prop :=
  s.jetC.length = atotalMaxJetOrd ∧
  1 ≤ s.jetOrd ∧ s.jetOrd ≤ atotalMaxJetOrd ∧
  atotalCoordBounded s.tx ∧ atotalCoordBounded s.ty ∧
  (s.tx ≠ 0 ∨ s.ty ≠ 0) ∧
  (∀ k : Nat, k < atotalMaxJetOrd → atotalCoordBounded (s.jetC.getD k 0)) ∧
  (∀ k : Nat, s.jetOrd ≤ k → k < atotalMaxJetOrd → s.jetC.getD k 0 = 0)

/-- Strict lexicographic order on the first `rem` jet coefficients starting at index `k`. -/
def atotalJetVecLtFrom (a b : List Int) : Nat → Nat → Bool
  | _, 0 => false
  | k, rem + 1 =>
      let va := a.getD k 0
      let vb := b.getD k 0
      if va < vb then true
      else if vb < va then false
      else atotalJetVecLtFrom a b (k + 1) rem

/-- Boolean strict order-8 contact-jet comparator matching `brep_atotal_jet_lt`. -/
def atotalJetLtBool (a b : AtotalJetSectorModel) : Bool :=
  let ha := atotalHalfPlane a.tx a.ty
  let hb := atotalHalfPlane b.tx b.ty
  if ha != hb then
    decide (ha < hb)
  else
    let cross := a.tx * b.ty - a.ty * b.tx
    if 0 < cross then true
    else if cross < 0 then false
    else atotalJetVecLtFrom a.jetC b.jetC 0 atotalMaxJetOrd

/-- Propositional strict arbitrary-order (`K ≤ 8`) contact-jet comparator. -/
def atotalJetLt (a b : AtotalJetSectorModel) : Prop :=
  atotalJetLtBool a b = true

/-- Identical tangent ray & identical order-8 contact jet (colliding sheets). -/
def atotalSameJet (a b : AtotalJetSectorModel) : Prop :=
  atotalHalfPlane a.tx a.ty = atotalHalfPlane b.tx b.ty ∧
  a.tx * b.ty - a.ty * b.tx = 0 ∧
  ∀ k : Nat, k < atotalMaxJetOrd → a.jetC.getD k 0 = b.jetC.getD k 0

/-- Embed a Phase-5b 2nd-order `QssiSectorModel` into `AtotalJetSectorModel` (`jetOrd = 1`,
`jetC = [kappa, 0, 0, 0, 0, 0, 0, 0]`). -/
def atotalJetSectorOfQssi (s : QssiSectorModel) : AtotalJetSectorModel :=
  { tx := s.tx
    ty := s.ty
    jetC := [s.kappa, 0, 0, 0, 0, 0, 0, 0]
    jetOrd := 1
    surfId := s.surfId
    sideFlag := 0
    cellBelow := s.cellCw
    cellAbove := s.cellCcw
    faceId := s.faceId
    orientBit := s.orientBit
    flags := s.flags
    branchId := s.branchId
    pad := s.pad }

/-- Strictly sorted list of sectors under `atotalJetLt`. -/
def AtotalStrictlySorted (xs : List AtotalJetSectorModel) : Prop :=
  ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j →
    atotalJetLt (xs[i]'hi) (xs[j]'hj)

/-- Swap elements at indices `i` and `j` of a list (for insertion-sort model). -/
def atotalSwapAt (xs : List AtotalJetSectorModel) (i j : Nat) : List AtotalJetSectorModel :=
  let vi := xs.getD i default
  let vj := xs.getD j default
  (xs.set i vj).set j vi

/-- Inner insertion-sort bubble-down loop matching `brep_atotal_sort_jet_sectors`
(returns `none` on colliding identical jets). -/
def atotalInsertDown : List AtotalJetSectorModel → Nat → Option (List AtotalJetSectorModel)
  | xs, 0 => some xs
  | xs, j + 1 =>
      let prev := xs.getD j default
      let cur := xs.getD (j + 1) default
      if atotalJetLtBool prev cur then
        some xs
      else if atotalJetLtBool cur prev then
        atotalInsertDown (atotalSwapAt xs j (j + 1)) j
      else
        none

/-- Outer insertion-sort pass over indices `i .. xs.length - 1`. -/
def atotalInsertLoop (xs : List AtotalJetSectorModel) :
    Nat → Nat → Option (List AtotalJetSectorModel)
  | _, 0 => some xs
  | i, rem + 1 =>
      match atotalInsertDown xs i with
      | none => none
      | some xs' => atotalInsertLoop xs' (i + 1) rem

/-- Complete pure insertion-sort model matching `brep_atotal_sort_jet_sectors`
(`some out` iff valid, length in `[2, 16384]`, and pairwise distinct jets). -/
def atotalSortJetSectors (xs : List AtotalJetSectorModel) : Option (List AtotalJetSectorModel) :=
  if xs.length < 2 || xs.length > atotalMaxSectors then
    none
  else
    atotalInsertLoop xs 1 (xs.length - 1)

/-- Pairwise distinctness of contact jets across a list of sectors. -/
def AtotalJetsDistinct (xs : List AtotalJetSectorModel) : Prop :=
  ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j →
    ¬ atotalSameJet (xs[i]'hi) (xs[j]'hj)

/-! ## 4. Exact 3D Collins CAD Cylindrical Cell-Stack & Regularized Boolean Model -/

/-- Prefix sum of `stackLen` over the first `n` 2D base cells. -/
def atotalStackPrefixSum (base : List AtotalBaseCell2DModel) : Nat → Nat
  | 0 => 0
  | n + 1 =>
      atotalStackPrefixSum base n +
        match base[n]? with
        | none => 0
        | some b => b.stackLen

/-- Predicate: cell `c` is a full-dimensional open 3D cylindrical cell
(`dim2(base(c)) = 2 ∧ isSection(c) = 0`). -/
def atotalIsOpen3DCell (base : List AtotalBaseCell2DModel) (cells : List AtotalCadCell3Model)
    (c : Nat) : Prop :=
  ∃ (hc : c < cells.length),
    let cl := cells[c]'hc
    ∃ (hb : cl.baseId < base.length),
      (base[cl.baseId]'hb).dim2 = 2 ∧ cl.isSection = 0

/-- Per-cell sign, flag & membership consistency (`mode = 0` unbounded end, `1` interior open,
`2` section sheet). -/
def AtotalCellSignsOk (fl : Nat) (sa sb : Int) (ia ib mode : Nat) : Prop :=
  (mode = 0 →
    fl = atotalFlagUnbounded.toNat ∧ sa = 1 ∧ sb = 1 ∧ ia = 0 ∧ ib = 0) ∧
  (mode = 1 →
    fl = atotalFlagActive.toNat ∧ (sa = -1 ∨ sa = 1) ∧ (sb = -1 ∨ sb = 1) ∧
    ia = (if sa = -1 then 1 else 0) ∧ ib = (if sb = -1 then 1 else 0)) ∧
  (mode = 2 →
    fl = atotalFlagActive.toNat ∧
    (sa = -1 ∨ sa = 0 ∨ sa = 1) ∧ (sb = -1 ∨ sb = 0 ∨ sb = 1) ∧ ia ≤ 1 ∧ ib ≤ 1)

/-- Single vertical z-stack well-formedness over 2D base cell `baseId`. -/
def AtotalOneStackWf (cells : List AtotalCadCell3Model) (sf sl baseId : Nat) : Prop :=
  1 ≤ sl ∧ sl % 2 = 1 ∧ sf + sl ≤ cells.length ∧ cells.length ≤ atotalMaxCells ∧
  ∀ (k : Nat) (_ : k < sl) (hidx : sf + k < cells.length),
    let cl := cells[sf + k]'hidx
    cl.cellId = sf + k ∧ cl.baseId = baseId ∧ cl.stackPos = k ∧
    cl.isSection = k % 2 ∧
    atotalCoordBounded cl.zLo ∧ atotalCoordBounded cl.zHi ∧
    (cl.isSection = 0 → cl.zLo < cl.zHi) ∧
    (cl.isSection = 1 → cl.zLo = cl.zHi) ∧
    (∀ (_ : 0 < k) (hprv : sf + k - 1 < cells.length),
      (cells[sf + k - 1]'hprv).zHi = cl.zLo) ∧
    ((k = 0 ∨ k + 1 = sl) →
      cl.flags = atotalFlagUnbounded ∧ cl.sigmaA = 1 ∧ cl.sigmaB = 1 ∧
      cl.inA = 0 ∧ cl.inB = 0) ∧
    ((0 < k ∧ k + 1 < sl ∧ cl.isSection = 0) →
      cl.flags = atotalFlagActive ∧
      (cl.sigmaA = -1 ∨ cl.sigmaA = 1) ∧ (cl.sigmaB = -1 ∨ cl.sigmaB = 1) ∧
      cl.inA = (if cl.sigmaA = -1 then 1 else 0) ∧
      cl.inB = (if cl.sigmaB = -1 then 1 else 0)) ∧
    (cl.isSection = 1 →
      cl.flags = atotalFlagActive ∧
      (cl.sigmaA = -1 ∨ cl.sigmaA = 0 ∨ cl.sigmaA = 1) ∧
      (cl.sigmaB = -1 ∨ cl.sigmaB = 0 ∨ cl.sigmaB = 1) ∧
      cl.inA ≤ 1 ∧ cl.inB ≤ 1)

/-- Full 3D Collins CAD cylindrical cell-stack well-formedness (`brep_atotal_check_cad3d_wf`). -/
def AtotalCadWf (base : List AtotalBaseCell2DModel) (cells : List AtotalCadCell3Model)
    (adjs : List AtotalCadAdjModel) : Prop :=
  1 ≤ base.length ∧ base.length ≤ atotalMaxBase ∧
  1 ≤ cells.length ∧ cells.length ≤ atotalMaxCells ∧
  adjs.length ≤ atotalMaxAdjs ∧
  (∀ (b : Nat) (hb : b < base.length),
    let bc := base[b]'hb
    bc.baseId = b ∧ bc.dim2 ≤ 2 ∧ bc.flags = atotalFlagActive ∧
    bc.stackFirst = atotalStackPrefixSum base b ∧
    1 ≤ bc.stackLen ∧ bc.stackLen % 2 = 1 ∧ bc.stackFirst + bc.stackLen ≤ cells.length ∧
    AtotalOneStackWf cells bc.stackFirst bc.stackLen b) ∧
  atotalStackPrefixSum base base.length = cells.length ∧
  ∀ (a : Nat) (ha : a < adjs.length),
    let ad := adjs[a]'ha
    ad.lowCell < cells.length ∧ ad.openCell < cells.length ∧
    ad.adjKind ≤ 5 ∧ ad.flags = atotalFlagActive ∧
    atotalIsOpen3DCell base cells ad.openCell ∧
    ¬ atotalIsOpen3DCell base cells ad.lowCell

/-- Step 1 of `regularize_bool_3d`: classify every full-dimensional open 3D cell using
`atotalBoolOpBit op inA inB` and zero all lower-dimensional cells. -/
def atotalClassifyCell (base : List AtotalBaseCell2DModel) (op : Nat)
    (cl : AtotalCadCell3Model) : AtotalCadCell3Model :=
  let dim2 := (base.getD cl.baseId default).dim2
  if dim2 == 2 && cl.isSection == 0 then
    let k := atotalBoolOpBit op cl.inA cl.inB
    { cl with keep3d := k, inClosure := k }
  else
    { cl with keep3d := 0, inClosure := 0 }

/-- Full open-3D-cell classification pass matching `brep_atotal_classify_open_cells_3d`. -/
def atotalClassifyOpenCells (base : List AtotalBaseCell2DModel)
    (cells : List AtotalCadCell3Model) (op : Nat) : List AtotalCadCell3Model :=
  cells.map (atotalClassifyCell base op)

/-- One closure-propagation step for adjacency `ad`. -/
def atotalPropAdjStep (cells : List AtotalCadCell3Model) (ad : AtotalCadAdjModel) :
    List AtotalCadCell3Model :=
  if (cells.getD ad.openCell default).keep3d != 0 then
    let lc := cells.getD ad.lowCell default
    cells.set ad.lowCell { lc with inClosure := 1 }
  else
    cells

/-- Full closure-propagation pass matching `brep_atotal_propagate_closure_3d`. -/
def atotalPropagateClosure (cells : List AtotalCadCell3Model)
    (adjs : List AtotalCadAdjModel) : List AtotalCadCell3Model :=
  adjs.foldl atotalPropAdjStep cells

/-- Composite regularized 3D Boolean classification (`classify` followed by `propagate`). -/
def atotalRegularizeBool3D (base : List AtotalBaseCell2DModel)
    (cells : List AtotalCadCell3Model) (adjs : List AtotalCadAdjModel)
    (op : Nat) : List AtotalCadCell3Model :=
  atotalPropagateClosure (atotalClassifyOpenCells base cells op) adjs

/-! ## 5. Exact `Set3` Semantics of a Sign-Invariant 3D Collins CAD Decomposition -/

/-- Sign-invariant 3D Collins CAD semantic partition of `ℝ³ \ K` into disjoint open 3D cells
for regular-closed analytic solids `A, B`. -/
structure AtotalCad3DSemantic (base : List AtotalBaseCell2DModel)
    (cells : List AtotalCadCell3Model) (A B K : Set3) (cellRegion : Nat → Set3) : Prop where
  regA     : IsRegularClosed A
  regB     : IsRegularClosed B
  closedK  : IsClosed3 K
  emptyK   : EmptyInterior3 K
  cellOpen : ∀ c : Nat, atotalIsOpen3DCell base cells c →
               ∀ p : Pt3, cellRegion c p → Interior (cellRegion c) p
  disjK    : ∀ c : Nat, atotalIsOpen3DCell base cells c →
               SetDisjoint3 (cellRegion c) K
  pairwise : ∀ c1 c2 : Nat, atotalIsOpen3DCell base cells c1 →
               atotalIsOpen3DCell base cells c2 → c1 ≠ c2 →
               SetDisjoint3 (cellRegion c1) (cellRegion c2)
  coverOffK : ∀ p : Pt3, ¬ K p →
               ∃ c : Nat, atotalIsOpen3DCell base cells c ∧ cellRegion c p
  signInv  : ∀ (c : Nat) (hc : c < cells.length), atotalIsOpen3DCell base cells c →
               ∀ p : Pt3, cellRegion c p →
                 (A p ↔ (cells[c]'hc).inA = 1) ∧ (B p ↔ (cells[c]'hc).inB = 1)

/-- Open union of all kept full-dimensional 3D cells (`keep3d = 1`). -/
def atotalKeptOpenSet3 (base : List AtotalBaseCell2DModel)
    (cells : List AtotalCadCell3Model) (cellRegion : Nat → Set3) : Set3 :=
  fun p =>
    ∃ (c : Nat) (hc : c < cells.length),
      atotalIsOpen3DCell base cells c ∧ (cells[c]'hc).keep3d = 1 ∧ cellRegion c p

/-- Regularized solid reconstructed as the closure of the kept open 3D cells. -/
def atotalKeptSolidSet3 (base : List AtotalBaseCell2DModel)
    (cells : List AtotalCadCell3Model) (cellRegion : Nat → Set3) : Set3 :=
  Closure (atotalKeptOpenSet3 base cells cellRegion)

/-! ## 6. Regularized Boundary Sheet Extraction & 2-Chain Flux Conservation -/

/-- Well-formedness of a single 2D sheet separating two open 3D cells. -/
def AtotalSheetWf (nCells s : Nat) (sh : AtotalSheetModel) : Prop :=
  sh.sheetId = s ∧ sh.cellId < nCells ∧
  sh.cellBelow < nCells ∧ sh.cellAbove < nCells ∧ sh.cellBelow ≠ sh.cellAbove ∧
  sh.uvLoopId ≠ 0 ∧ (sh.flags &&& 1#32) = 1#32 ∧ sh.flags.toNat ≤ 7

/-- Well-formedness of all sheets & `{0, 1}` `keep3d` bits on `cells`. -/
def AtotalSheetsWf (cells : List AtotalCadCell3Model) (sheets : List AtotalSheetModel) : Prop :=
  1 ≤ cells.length ∧ cells.length ≤ atotalMaxCells ∧
  sheets.length ≤ atotalMaxSheets ∧
  (∀ (c : Nat) (hc : c < cells.length), (cells[c]'hc).keep3d ≤ 1) ∧
  ∀ (s : Nat) (hs : s < sheets.length), AtotalSheetWf cells.length s (sheets[s]'hs)

/-- Pure list-producing model matching `brep_atotal_extract_reg_boundary`:
emits an oriented boundary face iff `keep3d(cellBelow) ≠ keep3d(cellAbove)` and drops all
internal/osculating walls (`keep3d(cellBelow) = keep3d(cellAbove)`). -/
def atotalExtractRegBoundaryAux (cells : List AtotalCadCell3Model) :
    List AtotalSheetModel → Nat → List AtotalBndFaceModel
  | [], _ => []
  | sh :: rest, outIdx =>
      let kb := (cells.getD sh.cellBelow default).keep3d
      let ka := (cells.getD sh.cellAbove default).keep3d
      if kb != ka then
        let fc : AtotalBndFaceModel :=
          if kb == 1 then
            { outId := outIdx, sheetId := sh.sheetId, surfId := sh.surfId,
              cellIn := sh.cellBelow, cellOut := sh.cellAbove, orient := 1,
              uvLoopId := sh.uvLoopId, flags := atotalFlagActive }
          else
            { outId := outIdx, sheetId := sh.sheetId, surfId := sh.surfId,
              cellIn := sh.cellAbove, cellOut := sh.cellBelow, orient := -1,
              uvLoopId := sh.uvLoopId, flags := atotalFlagActive }
        fc :: atotalExtractRegBoundaryAux cells rest (outIdx + 1)
      else
        atotalExtractRegBoundaryAux cells rest outIdx

def atotalExtractRegBoundary (cells : List AtotalCadCell3Model)
    (sheets : List AtotalSheetModel) : List AtotalBndFaceModel :=
  atotalExtractRegBoundaryAux cells sheets 0

/-- Signed 2-chain flux contribution of sheet `sh` summed across its two adjacent 3D cells
(`+fluxVal` out of `cellBelow` when kept, `-fluxVal` out of `cellAbove` when kept). -/
noncomputable def atotalCellSheetFlux (cells : List AtotalCadCell3Model)
    (sh : AtotalSheetModel) (fluxVal : CReal) : CReal :=
  let kb := (cells.getD sh.cellBelow default).keep3d
  let ka := (cells.getD sh.cellAbove default).keep3d
  (if kb = 1 then fluxVal else (0 : CReal)) +
    (if ka = 1 then -fluxVal else (0 : CReal))

/-- Signed 2-chain flux of an emitted boundary face (`+fluxVal` if `orient = 1`, else `-fluxVal`).
-/
noncomputable def atotalBndFaceFlux (fc : AtotalBndFaceModel) (fluxVal : CReal) : CReal :=
  if fc.orient = 1 then fluxVal else -fluxVal

/-- Total 2-chain flux over all kept 3D cells across `sheets`. -/
noncomputable def atotalTotalCellsFlux (cells : List AtotalCadCell3Model)
    (fluxFn : Nat → CReal) : List AtotalSheetModel → CReal
  | [] => (0 : CReal)
  | sh :: rest => atotalCellSheetFlux cells sh (fluxFn sh.sheetId) +
      atotalTotalCellsFlux cells fluxFn rest

/-- Total 2-chain flux over the extracted oriented boundary faces. -/
noncomputable def atotalTotalBoundaryFlux (fluxFn : Nat → CReal) :
    List AtotalBndFaceModel → CReal
  | [] => (0 : CReal)
  | fc :: rest => atotalBndFaceFlux fc (fluxFn fc.sheetId) +
      atotalTotalBoundaryFlux fluxFn rest

/-! ## 7. `2k`-Sheet Cellular Pinch Decomposition & Triple-Surface Vertex-Star Balance -/

/-- Prefix sum of `sectorDeg` across the first `n` branches. -/
def atotalBranchSecPrefix (branches : List AtotalBranchModel) : Nat → Nat
  | 0 => 0
  | n + 1 =>
      atotalBranchSecPrefix branches n +
        match branches[n]? with
        | none => 0
        | some br => br.sectorDeg

/-- Branch partition WF over `sectors[]` (allows `n_branches = 0 ∧ n_sectors = 0`). -/
def AtotalBranchesWf (branches : List AtotalBranchModel) (nSectors nVerts : Nat) : Prop :=
  branches.length ≤ atotalMaxBranches ∧ nSectors ≤ atotalMaxSectors ∧
  nVerts ≤ atotalMaxVerts ∧
  (∀ (b : Nat) (hb : b < branches.length),
    let br := branches[b]'hb
    br.branchId = b ∧ br.sectorFirst = atotalBranchSecPrefix branches b ∧
    2 ≤ br.sectorDeg ∧ br.sectorFirst + br.sectorDeg ≤ nSectors ∧
    br.v0 < nVerts ∧ br.v1 < nVerts ∧
    (br.flags &&& 1#32) = 1#32 ∧ br.flags.toNat ≤ 7) ∧
  atotalBranchSecPrefix branches branches.length = nSectors

/-- Cyclic 3-cell alternation & strict order on one branch's sorted sector slice. -/
def AtotalBranchRingWf (cells : List AtotalCadCell3Model)
    (sectors : List AtotalJetSectorModel) (sf sd : Nat) : Prop :=
  1 ≤ cells.length ∧ cells.length ≤ atotalMaxCells ∧
  2 ≤ sd ∧ sf + sd ≤ sectors.length ∧ sectors.length ≤ atotalMaxSectors ∧
  (∀ (k : Nat) (_ : k < sd) (hidx : sf + k < sectors.length),
    let s := sectors[sf + k]'hidx
    s.cellBelow < cells.length ∧ s.cellAbove < cells.length ∧ s.cellBelow ≠ s.cellAbove ∧
    (cells.getD s.cellBelow default).keep3d ≤ 1 ∧
    (cells.getD s.cellAbove default).keep3d ≤ 1 ∧
    atotalJetValid s ∧
    (∀ (_ : k + 1 < sd) (hidx2 : sf + k + 1 < sectors.length),
      let sn := sectors[sf + k + 1]'hidx2
      atotalJetLt s sn ∧ s.cellAbove = sn.cellBelow)) ∧
  (∀ (hlast : sf + sd - 1 < sectors.length) (hfirst : sf < sectors.length),
    (sectors[sf + sd - 1]'hlast).cellAbove = (sectors[sf]'hfirst).cellBelow)

/-- Raw surviving boundary sectors collected along slice `sectors[sf .. sf + sd - 1]`:
each entry is `(sectorIdx, sector, kb, ka)`. -/
def atotalBranchSurviving (cells : List AtotalCadCell3Model)
    (sectors : List AtotalJetSectorModel) (sf : Nat) :
    Nat → List (Nat × AtotalJetSectorModel × Nat × Nat)
  | 0 => []
  | k + 1 =>
      let prev := atotalBranchSurviving cells sectors sf k
      let idx := sf + k
      let s := sectors.getD idx default
      let kb := (cells.getD s.cellBelow default).keep3d
      let ka := (cells.getD s.cellAbove default).keep3d
      if kb != ka then prev ++ [(idx, s, kb, ka)] else prev

/-- Canonical `2k`-sheet manifold twin-involution pairing for surviving list `surv` of even
length `m = 2k`: pairs `(2p, 2p+1)` when `firstKeepBelow = 0`, or `(2p+1, (2p+2)%m)` when
`firstKeepBelow = 1`, so every twin pair encloses an active `keep3d = 1` solid wedge! -/
def atotalPairSlot (m firstKb slot : Nat) : Nat :=
  if firstKb == 0 then
    if slot % 2 == 0 then slot + 1 else slot - 1
  else
    if slot == 0 then m - 1
    else if slot + 1 == m then 0
    else if slot % 2 == 1 then slot + 1
    else slot - 1

/-- Shell-pair index `0 .. m/2 - 1` assigned to `slot` under `atotalPairSlot`. -/
def atotalShellPairIdx (m firstKb slot : Nat) : Nat :=
  if firstKb == 0 then
    slot / 2
  else
    if slot == 0 then (m - 1) / 2
    else (slot - 1) / 2

/-- Pure pinch-twin emitter matching `brep_atotal_decompose_branch_pinch`. -/
def atotalDecomposeBranchPinch (cells : List AtotalCadCell3Model)
    (sectors : List AtotalJetSectorModel) (sf sd : Nat) : List AtotalPinchTwinModel :=
  let surv := atotalBranchSurviving cells sectors sf sd
  let m := surv.length
  let firstKb := match surv[0]? with | some (_, _, kb, _) => kb | none => 0
  (List.range m).map fun p =>
    let (idx, s, kb, _) := surv.getD p (0, default, 0, 0)
    let tw := atotalPairSlot m firstKb p
    let (twIdx, _, _, _) := surv.getD tw (0, default, 0, 0)
    { branchId := s.branchId
      slotIdx := p
      sectorIdx := idx
      faceId := s.faceId
      twinSlot := tw
      twinSec := twIdx
      shellPair := atotalShellPairIdx m firstKb p
      orient := if kb == 1 then 1 else -1 }

/-- Exact manifold twin-involution certificate predicate on a branch's emitted pinch twins. -/
def AtotalPinchTwinsValid (twins : List AtotalPinchTwinModel) : Prop :=
  twins.length % 2 = 0 ∧
  ∀ (p : Nat) (hp : p < twins.length),
    let t := twins[p]'hp
    t.slotIdx = p ∧ t.twinSlot < twins.length ∧ t.twinSlot ≠ p ∧
    (t.orient = 1 ∨ t.orient = -1) ∧
    ∀ (htw : t.twinSlot < twins.length),
      let tp := twins[t.twinSlot]'htw
      tp.twinSlot = p ∧ tp.twinSec = t.sectorIdx ∧
      tp.shellPair = t.shellPair ∧ tp.orient = -t.orient

/-- Prefix sum of `incCount` across the first `n` vertex stars. -/
def atotalVertIncPrefix (verts : List AtotalVertStarModel) : Nat → Nat
  | 0 => 0
  | n + 1 =>
      atotalVertIncPrefix verts n +
        match verts[n]? with
        | none => 0
        | some v => v.incCount

/-- Single triple/high-valence (`d ≥ 3`) vertex-star link-sphere balance predicate matching
`brep_atotal_check_one_vertex_star`. -/
def AtotalOneVertStarOk (cells : List AtotalCadCell3Model) (sheets : List AtotalSheetModel)
    (nBranches : Nat) (vt : AtotalVertStarModel) (incids : List AtotalVertIncidModel)
    (vIdx : Nat) : Prop :=
  vt.vertId = vIdx ∧ 2 ≤ vt.surfValence ∧ vt.vertKind ≤ 3 ∧ vt.flags = atotalFlagActive ∧
  vt.incFirst + vt.incCount ≤ incids.length ∧ incids.length ≤ atotalMaxIncids ∧
  ∀ (j : Nat) (_ : j < vt.incCount) (hidx : vt.incFirst + j < incids.length),
    let inc := incids[vt.incFirst + j]'hidx
    inc.vertId = vIdx ∧ inc.branchId < nBranches ∧ inc.sheetId < sheets.length ∧
    inc.dirIn ≤ 1 ∧ inc.flags = atotalFlagActive ∧
    ∀ (hs : inc.sheetId < sheets.length),
      let sh := sheets[inc.sheetId]'hs
      sh.cellBelow < cells.length ∧ sh.cellAbove < cells.length ∧ sh.cellBelow ≠ sh.cellAbove ∧
      let kb := (cells.getD sh.cellBelow default).keep3d
      let ka := (cells.getD sh.cellAbove default).keep3d
      kb ≤ 1 ∧ ka ≤ 1 ∧
      (kb ≠ ka →
        inc.pairIdx < vt.incCount ∧ inc.pairIdx ≠ j ∧
        ∀ (hp : vt.incFirst + inc.pairIdx < incids.length),
          let pr := incids[vt.incFirst + inc.pairIdx]'hp
          pr.vertId = vIdx ∧ pr.sheetId = inc.sheetId ∧
          pr.dirIn = 1 - inc.dirIn ∧ pr.pairIdx = j)

/-- Vertex-star link-sphere balance across all vertices (`brep_atotal_check_triple_vertex_star`). -/
def AtotalVertStarsOk (cells : List AtotalCadCell3Model) (sheets : List AtotalSheetModel)
    (nBranches : Nat) (verts : List AtotalVertStarModel)
    (incids : List AtotalVertIncidModel) : Prop :=
  1 ≤ cells.length ∧ cells.length ≤ atotalMaxCells ∧
  sheets.length ≤ atotalMaxSheets ∧ nBranches ≤ atotalMaxBranches ∧
  verts.length ≤ atotalMaxVerts ∧ incids.length ≤ atotalMaxIncids ∧
  (∀ (v : Nat) (hv : v < verts.length),
    let vt := verts[v]'hv
    vt.incFirst = atotalVertIncPrefix verts v ∧
    AtotalOneVertStarOk cells sheets nBranches vt incids v) ∧
  atotalVertIncPrefix verts verts.length = incids.length

/-- Sort every branch's contiguous slice of `sectors[]` independently. -/
def atotalSortAllBranchesAux (sectors : List AtotalJetSectorModel) :
    List AtotalBranchModel → Option (List AtotalJetSectorModel)
  | [] => some []
  | br :: rest =>
      let slice := (sectors.drop br.sectorFirst).take br.sectorDeg
      match atotalSortJetSectors slice, atotalSortAllBranchesAux sectors rest with
      | some s', some r' => some (s' ++ r')
      | _, _ => none

/-- Decompose cellular pinches across all branches on the sorted `sectors[]`. -/
def atotalDecomposeAllPinches (cells : List AtotalCadCell3Model)
    (branches : List AtotalBranchModel) (sectors : List AtotalJetSectorModel) :
    List AtotalPinchTwinModel :=
  branches.flatMap fun br =>
    atotalDecomposeBranchPinch cells sectors br.sectorFirst br.sectorDeg

/-- End-to-end pure output state of `brep_atotal_run_boolean_pipeline`. -/
structure AtotalPipelineResult where
  cells3   : List AtotalCadCell3Model
  sectors  : List AtotalJetSectorModel
  bndFaces : List AtotalBndFaceModel
  twins    : List AtotalPinchTwinModel
  deriving DecidableEq, Repr

/-- End-to-end pure functional model matching `brep_atotal_run_boolean_pipeline`. -/
def atotalRunPipeline
    (base : List AtotalBaseCell2DModel) (cells : List AtotalCadCell3Model)
    (adjs : List AtotalCadAdjModel) (sheets : List AtotalSheetModel)
    (branches : List AtotalBranchModel) (sectors : List AtotalJetSectorModel)
    (op : Nat) : Option AtotalPipelineResult :=
  let cells' := atotalRegularizeBool3D base cells adjs op
  match atotalSortAllBranchesAux sectors branches with
  | none => none
  | some sectors' =>
      let bnd := atotalExtractRegBoundary cells' sheets
      let twins := atotalDecomposeAllPinches cells' branches sectors'
      some { cells3 := cells', sectors := sectors', bndFaces := bnd, twins := twins }

end

end LeanQbe.T.Examples.BRep.Ref
