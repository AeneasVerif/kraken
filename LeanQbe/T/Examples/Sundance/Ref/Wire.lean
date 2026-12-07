/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes

/-!
# Sundance `eLRAT+` / `CPC1` Pure Wire Formats & Decoders (`Sundance.Ref.Wire`)

Layer-A `[P-Ref]` pure wire specification (`0` theorems, `0` `meta import`, `0` C0/Logic/Proof
imports). All roundtrip and alignment lemmas live in `Sundance.Proofs.Lib.WireLemmas`.

Key invariants:
- Reuses `Cpc.Wire.Format` (`ProbHeader`, `CertHeader`, `SortRec`, `SymRec`, `NodeRec`,
  `StepHeader`) and `Cpc.Wire.Opcodes` (`NodeOp`, `StepOp`) verbatim with zero duplication.
- **Magic-byte collision disambiguation:** Both `GrindCheckers.BvPoly` (64-bit word stream)
  and `Bitblast` (32-bit word stream) start with magic `0x31505642` (`"BVP1"`). Routing in
  `routeAuxSubKind` is driven STRICTLY by `(StepHeader.opc, StepHeader.flags)` — NEVER by
  sniffing payload magic bytes!
- **Reserved `Cutsat` slot:** `StepOp.subLia` (`0x0087`) with `flags = 0` routes to the
  Phase-1 iterative B&B split-tree checker (`AuxSubKind.liaBb`); `flags = 1` is reserved as
  `AuxSubKind.liaCutsat` for `GrindCheckers.Cutsat`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Sundance.Ref

open LeanQbe.T.Examples.Cpc.Wire

/-! ## 1. Sub-Checker Magic & Geometry Constants -/

/-- `GrindCheckers.CC` (`CC01`) magic word (`"CC01"` LE = `0x31304343`). -/
def cc01Magic : UInt32 := 0x31304343

/-- `GrindCheckers.Linarith` (`LFK1`) magic word (`"LFK1"` LE = `0x314B464C`). -/
def lfk1Magic : UInt32 := 0x314B464C

/-- `GrindCheckers.Linarith` (`ORD1`) magic word (`"ORD1"` LE = `0x3144524F`). -/
def ord1Magic : UInt32 := 0x3144524F

/-- Shared `"BVP1"` magic (`0x31505642`): used by BOTH 64-bit `BvPoly` AND 32-bit `Bitblast`.
NEVER sniff this magic to dispatch; always route by `StepHeader.opc` (`subBvp` vs `subArt`). -/
def bvp1Magic : UInt32 := 0x31505642

/-- Byte size of `SundanceCheckState` header at the start of `work` (`16 × u64 = 128` B). -/
def sundanceStateHeaderBytes : Nat := cpcStateHeaderBytes

/-- Byte size of one `LitMapEntry` (`varId : u32, termId : u32`). -/
def litMapEntryBytes : Nat := 8

/-- Number of `u32` words per `BbTreeNode` (`6 × u32 = 24` B). -/
def bbNodeWords : Nat := 6

/-- Byte size of one `BbTreeNode` (`24` B). -/
def bbNodeBytes : Nat := 24

/-- Phase-1 `StepHeader.flags` value for LFK1 Farkas (`subLfk`) and B&B split-tree (`subLia`). -/
def subFlagDefault : UInt16 := 0

/-- `StepHeader.flags` value for `ORD1` difference-logic (`subLfk`) and reserved `Cutsat`
(`subLia`). -/
def subFlagAlt : UInt16 := 1

/-! ## 2. Opcode-Driven Sub-Checker Routing (`AuxSubKind`) -/

/-- Disambiguated auxiliary sub-checker payload kind, routed strictly by `(opc, flags)`. -/
inductive AuxSubKind where
  /-- `StepOp.subCc` (`0x0082`, `flags = 0`): `CC01` 32-bit stream -> `cc_solve_bytes`. -/
  | cc01
  /-- `StepOp.subLfk` (`0x0084`, `flags = 0`): `LFK1` 64-bit stream -> `lfk_check_bytes`. -/
  | lfk1
  /-- `StepOp.subLfk` (`0x0084`, `flags = 1`): `ORD1` 64-bit stream -> `order_check_unsat_bytes`. -/
  | ord1
  /-- `StepOp.subBvp` (`0x0085`, `flags = 0`): `BVP1` 64-bit stream -> `bvpoly_check_bytes`. -/
  | bvp1_64
  /-- `StepOp.subLia` (`0x0087`, `flags = 0`): iterative B&B split tree + `lfk_check_bytes`. -/
  | liaBb
  /-- `StepOp.subLia` (`0x0087`, `flags = 1`): reserved slot for `GrindCheckers.Cutsat`. -/
  | liaCutsat
  /-- `StepOp.subArt` (`0x0088`, `flags = 0`): `BVP1` 32-bit AIG stream -> `bv_solve_bytes`. -/
  | bvp1_32
  /-- `StepOp.subLrat` (`0x0083`, `flags = 0`): `LitMap` + DIMACS + LRAT -> `lrat_check_bytes`. -/
  | lrat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Exhaustive list of all `AuxSubKind` constructors. -/
def AuxSubKind.all : List AuxSubKind :=
  [.cc01, .lfk1, .ord1, .bvp1_64, .liaBb, .liaCutsat, .bvp1_32, .lrat]

/-- Route a step's `(opc, flags)` header strictly by opcode/flags (ZERO magic-byte sniffing!). -/
def routeAuxSubKind (opc : UInt16) (flags : UInt16) : Option AuxSubKind :=
  match StepOp.ofUInt16? opc, flags with
  | some .subCc,   0 => some .cc01
  | some .subLfk,  0 => some .lfk1
  | some .subLfk,  1 => some .ord1
  | some .subBvp,  0 => some .bvp1_64
  | some .subLia,  0 => some .liaBb
  | some .subLia,  1 => some .liaCutsat
  | some .subArt,  0 => some .bvp1_32
  | some .subLrat, 0 => some .lrat
  | _,             _ => none

/-- Inverse mapping from `AuxSubKind` back to canonical `(StepHeader.opc, StepHeader.flags)`. -/
def AuxSubKind.toOpcFlags : AuxSubKind → UInt16 × UInt16
  | .cc01      => (StepOp.subCc.toUInt16,   0)
  | .lfk1      => (StepOp.subLfk.toUInt16,  0)
  | .ord1      => (StepOp.subLfk.toUInt16,  1)
  | .bvp1_64   => (StepOp.subBvp.toUInt16,  0)
  | .liaBb     => (StepOp.subLia.toUInt16,  0)
  | .liaCutsat => (StepOp.subLia.toUInt16,  1)
  | .bvp1_32   => (StepOp.subArt.toUInt16,  0)
  | .lrat      => (StepOp.subLrat.toUInt16, 0)

/-- True iff `k` is implemented in Phase 1 (`.liaCutsat` is reserved for future plug-in). -/
def AuxSubKind.isActivePhase1 : AuxSubKind → Bool
  | .liaCutsat => false
  | _          => true

/-- True iff `opc` is one of the 22 Tseitin CNF axiom opcodes (`0x0040..0x0054`). -/
def isTseitinStepOp (opc : StepOp) : Bool :=
  match opc with
  | .cnfAndPos | .cnfAndNeg | .cnfOrPos | .cnfOrNeg
  | .cnfImpliesPos | .cnfImpliesNeg1 | .cnfImpliesNeg2
  | .cnfEquivPos1 | .cnfEquivPos2 | .cnfEquivNeg1 | .cnfEquivNeg2
  | .cnfXorPos1 | .cnfXorPos2 | .cnfXorNeg1 | .cnfXorNeg2
  | .cnfItePos1 | .cnfItePos2 | .cnfItePos3
  | .cnfIteNeg1 | .cnfIteNeg2 | .cnfIteNeg3 => true
  | _ => false

/-- True iff `opc` is a Sundance Phase-1 datatype axiom (`0x00D0..0x00D8`, excl. `dtUpdater*`). -/
def isDtStepOp (opc : StepOp) : Bool :=
  match opc with
  | .dtSplit | .dtInjective | .dtClash | .dtCollapseSelector
  | .dtCollapseTester | .dtCycle | .dtTesterSplit | .dtConsEq => true
  | _ => false

/-- True iff `opc` is a Sundance Phase-1 quantifier/Skolem rule (`0x00C0..0x00C2`). -/
def isQuantStepOp (opc : StepOp) : Bool :=
  match opc with
  | .instantiate | .skolemize | .skolemIntro => true
  | _ => false

/-- True iff `opc` is a Phase-1 integer tightening / trichotomy rule (`0x0093..0x0095`). -/
def isIntTightStepOp (opc : StepOp) : Bool :=
  match opc with
  | .intTightUb | .intTightLb | .arithTrichotomy => true
  | _ => false

/-! ## 3. `LitMapEntry`, `BbTreeNode`, and `PROB.DT` Wire Records -/

/-- 8-byte `LitMap` entry mapping a positive DIMACS variable id (`1 ≤ varId`) to a Boolean DAG
`TermId` for `StepOp.subLrat`. -/
structure LitMapEntry where
  varId  : UInt32
  termId : TermId
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Encode a `LitMapEntry` as 8 little-endian bytes. -/
def LitMapEntry.toBytesLE (e : LitMapEntry) : List UInt8 :=
  u32ToBytesLE e.varId ++ u32ToBytesLE e.termId

/-- Decode 8 little-endian bytes into a `LitMapEntry`. -/
def LitMapEntry.ofBytesLE? : List UInt8 → Option LitMapEntry
  | [b0, b1, b2, b3, b4, b5, b6, b7] => do
    let v ← u32OfBytesLE? [b0, b1, b2, b3]
    let t ← u32OfBytesLE? [b4, b5, b6, b7]
    some ⟨v, t⟩
  | _ => none

/-- Tag of a node in a post-order binary Branch-and-Bound split tree
(`StepOp.subLia`, `flags = 0`). -/
inductive BbNodeTag where
  /-- `0`: Farkas leaf refuted by `LFK1` (`lfk_check_bytes`). -/
  | leafLfk
  /-- `1`: Integer branch split `x ≤ k` (`intTightUb`) vs `k + 1 ≤ x` (`intTightLb`). -/
  | splitInt
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Wire `u32` tag for `BbNodeTag`. -/
def BbNodeTag.toUInt32 : BbNodeTag → UInt32
  | .leafLfk  => 0
  | .splitInt => 1

/-- Decode a wire `u32` tag into `BbNodeTag`. -/
def BbNodeTag.ofUInt32? : UInt32 → Option BbNodeTag
  | 0 => some .leafLfk
  | 1 => some .splitInt
  | _ => none

/-- 24-byte (`6 × u32`) node in a post-order topological LIA/LIRA Branch-and-Bound split tree.
- When `tag = .leafLfk`:
  `w1 = auxProbOff`, `w2 = auxProbLen`, `w3 = auxCertOff`, `w4 = auxCertLen`, `w5 = lfkFlags`.
- When `tag = .splitInt`:
  `w1 = varNode` (integer-sorted `TermId`), `w2 = floorLitIdx` (`LIT`/`LITX` limb index for `k`),
  `w3 = splitSign` (`0` = nonneg `k`, `1` = negative `-k`),
  `w4 = leftIdx` (`< self`, branch `x ≤ k`), `w5 = rightIdx` (`< self`, branch `k + 1 ≤ x`). -/
structure BbTreeNode where
  tag : BbNodeTag
  w1  : UInt32
  w2  : UInt32
  w3  : UInt32
  w4  : UInt32
  w5  : UInt32
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Encode a `BbTreeNode` as 24 little-endian bytes. -/
def BbTreeNode.toBytesLE (n : BbTreeNode) : List UInt8 :=
  u32ToBytesLE n.tag.toUInt32 ++ u32ToBytesLE n.w1 ++ u32ToBytesLE n.w2 ++
    u32ToBytesLE n.w3 ++ u32ToBytesLE n.w4 ++ u32ToBytesLE n.w5

/-- Decode 24 little-endian bytes into a `BbTreeNode`. -/
def BbTreeNode.ofBytesLE? : List UInt8 → Option BbTreeNode
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11,
     b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] => do
    let tRaw ← u32OfBytesLE? [b0, b1, b2, b3]
    let tag  ← BbNodeTag.ofUInt32? tRaw
    let w1   ← u32OfBytesLE? [b4, b5, b6, b7]
    let w2   ← u32OfBytesLE? [b8, b9, b10, b11]
    let w3   ← u32OfBytesLE? [b12, b13, b14, b15]
    let w4   ← u32OfBytesLE? [b16, b17, b18, b19]
    let w5   ← u32OfBytesLE? [b20, b21, b22, b23]
    some ⟨tag, w1, w2, w3, w4, w5⟩
  | _ => none

/-- Wire descriptor for one algebraic datatype constructor in `PROB.DT`. -/
structure DtCtorWire where
  ctorSym : SymId
  selSyms : Array SymId
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Wire descriptor for one algebraic datatype sort in `PROB.DT`. -/
structure DtDeclWire where
  sortId : SortId
  ctors  : Array DtCtorWire
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Encode one `DtCtorWire` into `[ctorSym, nSels, sel_0, ..., sel_{k-1}]`. -/
def encodeDtCtorWords (c : DtCtorWire) : List UInt32 :=
  c.ctorSym :: UInt32.ofNat c.selSyms.size :: c.selSyms.toList

/-- Encode one `DtDeclWire` into `[sortId, nCtors, ctor_0..., ...]`. -/
def encodeDtDeclWords (d : DtDeclWire) : List UInt32 :=
  d.sortId :: UInt32.ofNat d.ctors.size :: (d.ctors.toList.flatMap encodeDtCtorWords)

/-- Encode an array of datatype descriptors into the flat `PROB.DT` `u32` word table. -/
def encodeDtTable (dts : Array DtDeclWire) : Array UInt32 :=
  (dts.toList.flatMap encodeDtDeclWords).toArray

/-- Decode `nSels` selector `SymId`s from `ws` starting at word index `pos`. -/
def decodeSymSlice? (ws : Array UInt32) (pos count : Nat) : Option (Array SymId × Nat) :=
  if pos + count ≤ ws.size then
    some (ws.extract pos (pos + count), pos + count)
  else
    none

/-- Decode `rem` datatype constructors starting at word offset `pos`. -/
def decodeDtCtorsAux (ws : Array UInt32) :
    Nat → Nat → List DtCtorWire → Option (Array DtCtorWire × Nat)
  | 0, pos, acc => some (acc.reverse.toArray, pos)
  | k + 1, pos, acc =>
    if h1 : pos + 1 < ws.size then
      let ctorSym := ws[pos]
      let nSels := ws[pos + 1].toNat
      match decodeSymSlice? ws (pos + 2) nSels with
      | some (sels, pos') => decodeDtCtorsAux ws k pos' (⟨ctorSym, sels⟩ :: acc)
      | none => none
    else
      none

/-- Decode all datatype descriptors from `PROB.DT` `ws` with explicit fuel `fuel`. -/
def decodeDtTableAux (ws : Array UInt32) :
    Nat → Nat → List DtDeclWire → Option (Array DtDeclWire)
  | 0, pos, acc =>
    if pos == ws.size then some acc.reverse.toArray else none
  | fuel + 1, pos, acc =>
    if pos == ws.size then
      some acc.reverse.toArray
    else if h1 : pos + 1 < ws.size then
      let sortId := ws[pos]
      let nCtors := ws[pos + 1].toNat
      match decodeDtCtorsAux ws nCtors (pos + 2) [] with
      | some (ctors, pos') =>
        if pos < pos' then
          decodeDtTableAux ws fuel pos' (⟨sortId, ctors⟩ :: acc)
        else
          none
      | none => none
    else
      none

/-- Decode a flat `PROB.DT` `u32` array into structured `DtDeclWire` descriptors. -/
def decodeDtTable? (ws : Array UInt32) : Option (Array DtDeclWire) :=
  decodeDtTableAux ws ws.size 0 []

/-! ## 4. Structured `SundanceProb` and `SundanceCert` Containers -/

/-- Decoded proof step: 16B `StepHeader`, `nPrem` premise `FactId`s, and `nArg` `u32` args. -/
structure DecodedStep where
  hdr   : StepHeader
  prems : Array FactId
  args  : Array UInt32
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Decoded `CPC1` problem buffer (`PROB`, magic `"CPC1"`). -/
structure SundanceProb where
  hdr     : ProbHeader
  sorts   : Array SortRec
  syms    : Array SymRec
  nodes   : Array NodeRec
  pool    : Array UInt32
  lits    : Array UInt64
  asserts : Array TermId
  lemmas  : Array TermId
  dtRaw   : Array UInt32
  dts     : Array DtDeclWire
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Decoded `eLRAT+` / `CPC1` certificate buffer (`CERT`, magic `"CPCP"`). -/
structure SundanceCert where
  hdr    : CertHeader
  sortsX : Array SortRec
  symsX  : Array SymRec
  nodesX : Array NodeRec
  poolX  : Array UInt32
  litX   : Array UInt64
  steps  : Array DecodedStep
  aux    : List UInt8
  deriving DecidableEq, Repr, BEq, Inhabited

/-! ## 5. Low-Level Little-Endian Section Decoders & Encoders -/

/-- Extract a contiguous byte slice `[off, off + len)` from `bs`. -/
def sliceBytes (bs : List UInt8) (off len : Nat) : List UInt8 :=
  (bs.drop off).take len

/-- Pad `bs` with zero bytes to the next multiple of 8 bytes. -/
def pad8 (bs : List UInt8) : List UInt8 :=
  let rem := bs.length % 8
  if rem == 0 then bs else bs ++ List.replicate (8 - rem) 0

/-- Encode a `List UInt32` into little-endian bytes. -/
def encodeU32List (ws : List UInt32) : List UInt8 :=
  ws.flatMap u32ToBytesLE

/-- Encode a `List UInt64` into little-endian bytes. -/
def encodeU64List (ws : List UInt64) : List UInt8 :=
  ws.flatMap u64ToBytesLE

/-- Decode `count` consecutive little-endian `UInt32` values from `bs` (exact `4 * count` B). -/
def decodeU32ListAux : Nat → List UInt8 → List UInt32 → Option (List UInt32)
  | 0, [], acc => some acc.reverse
  | 0, _ :: _, _ => none
  | k + 1, b0 :: b1 :: b2 :: b3 :: rest, acc =>
    match u32OfBytesLE? [b0, b1, b2, b3] with
    | some w => decodeU32ListAux k rest (w :: acc)
    | none => none
  | _ + 1, _, _ => none

/-- Decode `count` little-endian `UInt32` words starting at byte offset `off`. -/
def decodeU32Array? (bs : List UInt8) (off count : Nat) : Option (Array UInt32) :=
  if off + 4 * count ≤ bs.length then
    (decodeU32ListAux count (sliceBytes bs off (4 * count)) []).map List.toArray
  else
    none

/-- Decode `count` consecutive little-endian `UInt64` values from `bs` (exact `8 * count` B). -/
def decodeU64ListAux : Nat → List UInt8 → List UInt64 → Option (List UInt64)
  | 0, [], acc => some acc.reverse
  | 0, _ :: _, _ => none
  | k + 1, b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, acc =>
    match u64OfBytesLE? [b0, b1, b2, b3, b4, b5, b6, b7] with
    | some w => decodeU64ListAux k rest (w :: acc)
    | none => none
  | _ + 1, _, _ => none

/-- Decode `count` little-endian `UInt64` limbs starting at byte offset `off`. -/
def decodeU64Array? (bs : List UInt8) (off count : Nat) : Option (Array UInt64) :=
  if off + 8 * count ≤ bs.length then
    (decodeU64ListAux count (sliceBytes bs off (8 * count)) []).map List.toArray
  else
    none

/-- Decode `count` fixed-width 16-byte records using element decoder `f`. -/
def decodeRec16ListAux {α : Type} (f : List UInt8 → Option α) :
    Nat → List UInt8 → List α → Option (List α)
  | 0, [], acc => some acc.reverse
  | 0, _ :: _, _ => none
  | k + 1, bs, acc =>
    if bs.length < 16 then
      none
    else
      match f (bs.take 16) with
      | some r => decodeRec16ListAux f k (bs.drop 16) (r :: acc)
      | none => none

/-- Decode `count` `SortRec` records starting at byte offset `off`. -/
def decodeSortRecs? (bs : List UInt8) (off count : Nat) : Option (Array SortRec) :=
  if off + recordBytes * count ≤ bs.length then
    (decodeRec16ListAux SortRec.ofBytesLE? count
      (sliceBytes bs off (recordBytes * count)) []).map List.toArray
  else
    none

/-- Decode `count` `SymRec` records starting at byte offset `off`. -/
def decodeSymRecs? (bs : List UInt8) (off count : Nat) : Option (Array SymRec) :=
  if off + recordBytes * count ≤ bs.length then
    (decodeRec16ListAux SymRec.ofBytesLE? count
      (sliceBytes bs off (recordBytes * count)) []).map List.toArray
  else
    none

/-- Decode `count` `NodeRec` records starting at byte offset `off`. -/
def decodeNodeRecs? (bs : List UInt8) (off count : Nat) : Option (Array NodeRec) :=
  if off + recordBytes * count ≤ bs.length then
    (decodeRec16ListAux NodeRec.ofBytesLE? count
      (sliceBytes bs off (recordBytes * count)) []).map List.toArray
  else
    none

/-- Decode `count` `LitMapEntry` records from `aux` starting at byte offset `off`. -/
def decodeLitMapAux : Nat → List UInt8 → List LitMapEntry → Option (List LitMapEntry)
  | 0, [], acc => some acc.reverse
  | 0, _ :: _, _ => none
  | k + 1, bs, acc =>
    if bs.length < litMapEntryBytes then
      none
    else
      match LitMapEntry.ofBytesLE? (bs.take litMapEntryBytes) with
      | some e => decodeLitMapAux k (bs.drop litMapEntryBytes) (e :: acc)
      | none => none

/-- Decode `count` `LitMapEntry` records from `aux` at byte offset `off`. -/
def decodeLitMap? (aux : List UInt8) (off count : Nat) : Option (Array LitMapEntry) :=
  if off + litMapEntryBytes * count ≤ aux.length then
    (decodeLitMapAux count (sliceBytes aux off (litMapEntryBytes * count)) []).map List.toArray
  else
    none

/-- Encode an array of `LitMapEntry` records into little-endian bytes. -/
def encodeLitMap (entries : Array LitMapEntry) : List UInt8 :=
  entries.toList.flatMap LitMapEntry.toBytesLE

/-- Decode `count` `BbTreeNode` records from `aux` starting at byte offset `off`. -/
def decodeBbTreeAux : Nat → List UInt8 → List BbTreeNode → Option (List BbTreeNode)
  | 0, [], acc => some acc.reverse
  | 0, _ :: _, _ => none
  | k + 1, bs, acc =>
    if bs.length < bbNodeBytes then
      none
    else
      match BbTreeNode.ofBytesLE? (bs.take bbNodeBytes) with
      | some n => decodeBbTreeAux k (bs.drop bbNodeBytes) (n :: acc)
      | none => none

/-- Decode `count` post-order `BbTreeNode` records from `aux` at byte offset `off`. -/
def decodeBbTree? (aux : List UInt8) (off count : Nat) : Option (Array BbTreeNode) :=
  if off + bbNodeBytes * count ≤ aux.length then
    (decodeBbTreeAux count (sliceBytes aux off (bbNodeBytes * count)) []).map List.toArray
  else
    none

/-- Encode an array of `BbTreeNode` records into little-endian bytes. -/
def encodeBbTree (nodes : Array BbTreeNode) : List UInt8 :=
  nodes.toList.flatMap BbTreeNode.toBytesLE

/-! ## 6. Step Stream, `PROB`, and `CERT` Decoders & Encoders -/

/-- Decode `rem` proof steps sequentially from `stepWs` starting at word index `pos`. -/
def decodeStepsAux (stepWs : Array UInt32) :
    Nat → Nat → List DecodedStep → Option (Array DecodedStep)
  | 0, pos, acc =>
    if pos == stepWs.size then some acc.reverse.toArray else none
  | k + 1, pos, acc =>
    if h3 : pos + 3 < stepWs.size then
      let raw : RawRecord :=
        ⟨stepWs[pos], stepWs[pos + 1], stepWs[pos + 2], stepWs[pos + 3]⟩
      let hdr := StepHeader.ofRaw raw
      let np := hdr.nPrem.toNat
      let na := hdr.nArg.toNat
      let premStart := pos + 4
      let argStart := premStart + np
      let nextPos := argStart + na
      if nextPos ≤ stepWs.size then
        let prems := stepWs.extract premStart argStart
        let args := stepWs.extract argStart nextPos
        decodeStepsAux stepWs k nextPos (⟨hdr, prems, args⟩ :: acc)
      else
        none
    else
      none

/-- Decode `nSteps` proof steps consuming the exact `stepWs` array. -/
def decodeSteps? (stepWs : Array UInt32) (nSteps : Nat) : Option (Array DecodedStep) :=
  decodeStepsAux stepWs nSteps 0 []

/-- Encode one `DecodedStep` into its `4 + nPrem + nArg` `u32` words. -/
def encodeStepWords (s : DecodedStep) : List UInt32 :=
  let raw := s.hdr.toRaw
  [raw.w0, raw.w1, raw.w2, raw.w3] ++ s.prems.toList ++ s.args.toList

/-- Encode an array of `DecodedStep`s into the flat `CERT.STEP` `u32` word array. -/
def encodeStepsWords (steps : Array DecodedStep) : Array UInt32 :=
  (steps.toList.flatMap encodeStepWords).toArray

/-- Decode a complete `CPC1` `PROB` byte stream into `SundanceProb`. -/
def decodeProbBytes? (bs : List UInt8) : Option SundanceProb := do
  let hdrWs ← decodeU32Array? bs 0 probHeaderWords
  let hdr ← ProbHeader.ofWords? hdrWs
  if !hdr.headerValid then none
  let lay := hdr.layout
  if hdr.probBytes.toNat != lay.totalBytes then none
  if bs.length != lay.totalBytes then none
  let sorts   ← decodeSortRecs? bs lay.sortOff hdr.nSorts.toNat
  let syms    ← decodeSymRecs? bs lay.symOff hdr.nSyms.toNat
  let nodes   ← decodeNodeRecs? bs lay.nodeOff hdr.nNodes.toNat
  let pool    ← decodeU32Array? bs lay.poolOff hdr.nPool.toNat
  let lits    ← decodeU64Array? bs lay.litOff hdr.nLit.toNat
  let asserts ← decodeU32Array? bs lay.assertOff hdr.nAsserts.toNat
  let lemmas  ← decodeU32Array? bs lay.lemmaOff hdr.nLemmas.toNat
  let dtRaw   ← decodeU32Array? bs lay.dtOff hdr.nDt.toNat
  let dts     ← decodeDtTable? dtRaw
  some { hdr, sorts, syms, nodes, pool, lits, asserts, lemmas, dtRaw, dts }

/-- Encode a `SundanceProb` into canonical 8B-aligned `CPC1` `PROB` bytes. -/
def encodeProbBytes (p : SundanceProb) : List UInt8 :=
  pad8 (encodeU32List p.hdr.toWords.toList) ++
    pad8 (p.sorts.toList.flatMap SortRec.toBytesLE) ++
    pad8 (p.syms.toList.flatMap SymRec.toBytesLE) ++
    pad8 (p.nodes.toList.flatMap NodeRec.toBytesLE) ++
    pad8 (encodeU32List p.pool.toList) ++
    pad8 (encodeU64List p.lits.toList) ++
    pad8 (encodeU32List p.asserts.toList) ++
    pad8 (encodeU32List p.lemmas.toList) ++
    pad8 (encodeU32List p.dtRaw.toList)

/-- Construct a well-sized `SundanceProb` from component arrays, computing `ProbHeader` sizes. -/
def mkSundanceProb (sorts : Array SortRec) (syms : Array SymRec) (nodes : Array NodeRec)
    (pool : Array UInt32) (lits : Array UInt64) (asserts lemmas : Array TermId)
    (dts : Array DtDeclWire := #[]) : SundanceProb :=
  let dtRaw := encodeDtTable dts
  let hdr0 : ProbHeader :=
    { nSorts    := UInt32.ofNat sorts.size
      nSyms     := UInt32.ofNat syms.size
      nNodes    := UInt32.ofNat nodes.size
      nPool     := UInt32.ofNat pool.size
      nLit      := UInt32.ofNat lits.size
      nAsserts  := UInt32.ofNat asserts.size
      nLemmas   := UInt32.ofNat lemmas.size
      nDt       := UInt32.ofNat dtRaw.size
      probBytes := 0
      romBytes  := 0 }
  let hdr := { hdr0 with probBytes := UInt32.ofNat hdr0.layout.totalBytes }
  { hdr, sorts, syms, nodes, pool, lits, asserts, lemmas, dtRaw, dts }

/-- Decode a complete `eLRAT+` / `CPC1` `CERT` byte stream into `SundanceCert`. -/
def decodeCertBytes? (bs : List UInt8) : Option SundanceCert := do
  let hdrWs ← decodeU32Array? bs 0 certHeaderWords
  let hdr ← CertHeader.ofWords? hdrWs
  if !hdr.headerValid then none
  let lay := hdr.layout
  if bs.length != lay.totalBytes then none
  let sortsX ← decodeSortRecs? bs lay.sortXOff hdr.nSortsX.toNat
  let symsX  ← decodeSymRecs? bs lay.symXOff hdr.nSymsX.toNat
  let nodesX ← decodeNodeRecs? bs lay.nodeXOff hdr.nNodesX.toNat
  let poolX  ← decodeU32Array? bs lay.poolXOff hdr.nPoolX.toNat
  let litX   ← decodeU64Array? bs lay.litXOff hdr.nLitX.toNat
  let stepWs ← decodeU32Array? bs lay.stepOff hdr.stepWords.toNat
  let steps  ← decodeSteps? stepWs hdr.nSteps.toNat
  let aux := sliceBytes bs lay.auxOff hdr.auxBytes.toNat
  some { hdr, sortsX, symsX, nodesX, poolX, litX, steps, aux }

/-- Encode a `SundanceCert` into canonical 8B-aligned `CPCP` `CERT` bytes. -/
def encodeCertBytes (c : SundanceCert) : List UInt8 :=
  let stepWs := encodeStepsWords c.steps
  pad8 (encodeU32List c.hdr.toWords.toList) ++
    pad8 (c.sortsX.toList.flatMap SortRec.toBytesLE) ++
    pad8 (c.symsX.toList.flatMap SymRec.toBytesLE) ++
    pad8 (c.nodesX.toList.flatMap NodeRec.toBytesLE) ++
    pad8 (encodeU32List c.poolX.toList) ++
    pad8 (encodeU64List c.litX.toList) ++
    pad8 (encodeU32List stepWs.toList) ++
    pad8 c.aux

/-- Construct a well-sized `SundanceCert` from component arrays, computing `CertHeader` sizes. -/
def mkSundanceCert (sortsX : Array SortRec) (symsX : Array SymRec) (nodesX : Array NodeRec)
    (poolX : Array UInt32) (litX : Array UInt64) (steps : Array DecodedStep)
    (aux : List UInt8) (maxDepth scratchBytes : UInt32 := 0) : SundanceCert :=
  let stepWs := encodeStepsWords steps
  let hdr : CertHeader :=
    { nSortsX      := UInt32.ofNat sortsX.size
      nSymsX       := UInt32.ofNat symsX.size
      nNodesX      := UInt32.ofNat nodesX.size
      nPoolX       := UInt32.ofNat poolX.size
      nLitX        := UInt32.ofNat litX.size
      nSteps       := UInt32.ofNat steps.size
      stepWords    := UInt32.ofNat stepWs.size
      maxDepth     := maxDepth
      scratchBytes := scratchBytes
      auxBytes     := UInt32.ofNat aux.length }
  { hdr, sortsX, symsX, nodesX, poolX, litX, steps, aux }

/-! ## 7. Sub-Checker Argument Structs & `work` Buffer Layout -/

/-- Decoded `StepOp.subCc` (`0x0082`) step arguments `[auxOff, auxLen, nodeMapOff, nCcNodes]`. -/
structure SubCcArgs where
  auxOff     : Nat
  auxLen     : Nat
  nodeMapOff : Nat
  nCcNodes   : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Extract `SubCcArgs` from a `StepOp.subCc` step's `args` array. -/
def DecodedStep.subCcArgs? (s : DecodedStep) : Option SubCcArgs :=
  if h : s.args.size = 4 then
    some ⟨s.args[0].toNat, s.args[1].toNat, s.args[2].toNat, s.args[3].toNat⟩
  else
    none

/-- Decoded `StepOp.subLfk` (`0x0084`) step arguments `[probOff, probLen, certOff, certLen]`. -/
structure SubLfkArgs where
  probOff : Nat
  probLen : Nat
  certOff : Nat
  certLen : Nat
  isOrd1  : Bool
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Extract `SubLfkArgs` from a `StepOp.subLfk` step's `args` array (`flags ∈ {0, 1}`). -/
def DecodedStep.subLfkArgs? (s : DecodedStep) : Option SubLfkArgs :=
  if h : s.args.size = 4 then
    if s.hdr.flags == 0 then
      some ⟨s.args[0].toNat, s.args[1].toNat, s.args[2].toNat, s.args[3].toNat, false⟩
    else if s.hdr.flags == 1 && s.args[3] == 0 then
      some ⟨s.args[0].toNat, s.args[1].toNat, s.args[2].toNat, 0, true⟩
    else
      none
  else
    none

/-- Decoded `StepOp.subBvp` (`0x0085`) step arguments `[probOff, probLen, certOff, certLen]`. -/
structure SubBvpArgs where
  probOff : Nat
  probLen : Nat
  certOff : Nat
  certLen : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Extract `SubBvpArgs` from a `StepOp.subBvp` step (`flags == 0`). -/
def DecodedStep.subBvpArgs? (s : DecodedStep) : Option SubBvpArgs :=
  if h : s.args.size = 4 then
    if s.hdr.flags == 0 then
      some ⟨s.args[0].toNat, s.args[1].toNat, s.args[2].toNat, s.args[3].toNat⟩
    else
      none
  else
    none

/-- Decoded `StepOp.subLia` (`0x0087`, `flags = 0`) arguments `[treeOff, nNodes, rootIdx]`. -/
structure SubLiaBbArgs where
  treeOff : Nat
  nNodes  : Nat
  rootIdx : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Extract `SubLiaBbArgs` from a `StepOp.subLia` step (`flags == 0` active; `flags == 1`
reserved for `GrindCheckers.Cutsat`). -/
def DecodedStep.subLiaBbArgs? (s : DecodedStep) : Option SubLiaBbArgs :=
  if h : s.args.size = 3 then
    if s.hdr.flags == 0 then
      some ⟨s.args[0].toNat, s.args[1].toNat, s.args[2].toNat⟩
    else
      none
  else
    none

/-- Decoded `StepOp.subArt` (`0x0088`) step arguments `[progOff, progLen]`. -/
structure SubArtArgs where
  progOff : Nat
  progLen : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Extract `SubArtArgs` from a `StepOp.subArt` step (`flags == 0`). -/
def DecodedStep.subArtArgs? (s : DecodedStep) : Option SubArtArgs :=
  if h : s.args.size = 2 then
    if s.hdr.flags == 0 then
      some ⟨s.args[0].toNat, s.args[1].toNat⟩
    else
      none
  else
    none

/-- Decoded `StepOp.subLrat` (`0x0083`) step arguments
`[litMapOff, nLits, dimacsOff, dimacsLen, lratOff, lratLen]`. -/
structure SubLratArgs where
  litMapOff : Nat
  nLits     : Nat
  dimacsOff : Nat
  dimacsLen : Nat
  lratOff   : Nat
  lratLen   : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Extract `SubLratArgs` from a `StepOp.subLrat` step (`flags == 0`). -/
def DecodedStep.subLratArgs? (s : DecodedStep) : Option SubLratArgs :=
  if h : s.args.size = 6 then
    if s.hdr.flags == 0 then
      some ⟨s.args[0].toNat, s.args[1].toNat, s.args[2].toNat,
            s.args[3].toNat, s.args[4].toNat, s.args[5].toNat⟩
    else
      none
  else
    none

/-- Deterministic zero-allocation `work` buffer carve-up for `sundance_check_bytes`:
`[SundanceCheckState (128B) | fact_term | scope | lit_map | sub_work]`. -/
structure SundanceWorkLayout where
  factOff    : Nat
  scopeOff   : Nat
  litMapOff  : Nat
  subWorkOff : Nat
  totalBytes : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Compute the 8B-aligned `work` layout for `sundance_check_bytes`. -/
def computeSundanceWorkLayout (nSteps maxDepth maxLits subWorkBytes : Nat) :
    SundanceWorkLayout :=
  let factOff    := sundanceStateHeaderBytes
  let scopeOff   := align8 (factOff + nSteps * 4)
  let litMapOff  := align8 (scopeOff + maxDepth * scopeEntryBytes)
  let subWorkOff := align8 (litMapOff + maxLits * litMapEntryBytes)
  let totalBytes := align8 (subWorkOff + subWorkBytes)
  { factOff, scopeOff, litMapOff, subWorkOff, totalBytes }

end LeanQbe.T.Examples.Sundance.Ref

end
