/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.Codec

/-!
# Pure `[P-Ref]` Auxiliary Sub-Checker Wire Records & Routing (`Cpc.Wire.AuxWire`)

100% pure computable (`0` theorems, `0` `meta import`, `0` C0/Kraken/Spec/Proof imports)
sub-checker magic constants, opcode-strict routing (`AuxSubKind`, `routeAuxSubKind`),
`LitMapEntry` (`8` B), `BbTreeNode` (`24` B), and decoded sub-checker argument structs shared
verbatim between `Cpc` and `Sundance`.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false

namespace LeanQbe.T.Examples.Cpc.Wire

@[expose] public section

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

/-- `GrindCheckers.AC` (`AC01`) magic word (`"AC01"` LE = `0x31304341`). -/
def ac01Magic : UInt32 := 0x31304341

/-- `GrindCheckers.CommRing` (`CRP1`) magic word (`"CRP1"` LE = `0x31505243`). -/
def crp1Magic : UInt32 := 0x31505243

/-- Byte size of one `LitMapEntry` (`varId : u32, termId : u32`). -/
def litMapEntryBytes : Nat := 8

/-- Number of `u32` words per `BbTreeNode` (`6 × u32 = 24` B). -/
def bbNodeWords : Nat := 6

/-- Byte size of one `BbTreeNode` (`24` B). -/
def bbNodeBytes : Nat := 24

/-- Default `StepHeader.flags` value for LFK1 Farkas (`subLfk`) and B&B split-tree (`subLia`). -/
def subFlagDefault : UInt16 := 0

/-- Alternate `StepHeader.flags` value for `ORD1` difference-logic (`subLfk`) and `Cutsat`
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
  deriving DecidableEq, BEq, Inhabited

end

public section

/-- Exhaustive list of all `AuxSubKind` constructors. -/
def AuxSubKind.all : List AuxSubKind :=
  [.cc01, .lfk1, .ord1, .bvp1_64, .liaBb, .liaCutsat, .bvp1_32, .lrat]

end

@[expose] public section

set_option backward.match.sparseCases true in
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
def AuxSubKind.toOpcFlags (k : AuxSubKind) : UInt16 × UInt16 :=
  AuxSubKind.casesOn k
    (StepOp.subCc.toUInt16, 0) (StepOp.subLfk.toUInt16, 0) (StepOp.subLfk.toUInt16, 1)
    (StepOp.subBvp.toUInt16, 0) (StepOp.subLia.toUInt16, 0) (StepOp.subLia.toUInt16, 1)
    (StepOp.subArt.toUInt16, 0) (StepOp.subLrat.toUInt16, 0)

/-- True iff `k` is implemented in Phase 1 (`.liaCutsat` is reserved for future plug-in). -/
def AuxSubKind.isActivePhase1 (k : AuxSubKind) : Bool :=
  AuxSubKind.casesOn k true true true true true false true true

/-- True iff `opc` is one of the 21 Tseitin CNF axiom opcodes (`0x0040..0x0054`). -/
def isTseitinStepOp (opc : StepOp) : Bool :=
  opc == .cnfAndPos || opc == .cnfAndNeg || opc == .cnfOrPos || opc == .cnfOrNeg ||
  opc == .cnfImpliesPos || opc == .cnfImpliesNeg1 || opc == .cnfImpliesNeg2 ||
  opc == .cnfEquivPos1 || opc == .cnfEquivPos2 || opc == .cnfEquivNeg1 || opc == .cnfEquivNeg2 ||
  opc == .cnfXorPos1 || opc == .cnfXorPos2 || opc == .cnfXorNeg1 || opc == .cnfXorNeg2 ||
  opc == .cnfItePos1 || opc == .cnfItePos2 || opc == .cnfItePos3 ||
  opc == .cnfIteNeg1 || opc == .cnfIteNeg2 || opc == .cnfIteNeg3

/-- True iff `opc` is a Phase-1 datatype axiom (`0x00D0..0x00D8`, excl. `dtUpdater*`). -/
def isDtStepOp (opc : StepOp) : Bool :=
  opc == .dtSplit || opc == .dtInjective || opc == .dtClash || opc == .dtCollapseSelector ||
  opc == .dtCollapseTester || opc == .dtCycle || opc == .dtTesterSplit || opc == .dtConsEq

/-- True iff `opc` is a Phase-1 quantifier/Skolem rule (`0x00C0..0x00C2`). -/
def isQuantStepOp (opc : StepOp) : Bool :=
  opc == .instantiate || opc == .skolemize || opc == .skolemIntro

/-- True iff `opc` is an integer tightening / trichotomy rule (`0x0093..0x0095`). -/
def isIntTightStepOp (opc : StepOp) : Bool :=
  opc == .intTightUb || opc == .intTightLb || opc == .arithTrichotomy

/-! ## 3. `LitMapEntry` (`8` B) and `BbTreeNode` (`24` B) Wire Records -/

/-- 8-byte `LitMap` entry mapping a positive DIMACS variable id (`1 ≤ varId`) to a Boolean DAG
`TermId` for `StepOp.subLrat`. -/
structure LitMapEntry where
  varId  : UInt32
  termId : TermId

/-- Encode a `LitMapEntry` as 8 little-endian bytes. -/
def LitMapEntry.toBytesLE (e : LitMapEntry) : List UInt8 :=
  u32ToBytesLE e.varId ++ u32ToBytesLE e.termId

/-- Decode 8 little-endian bytes into a `LitMapEntry`. -/
def LitMapEntry.ofBytesLE? (bs : List UInt8) : Option LitMapEntry :=
  List.casesOn bs none fun b0 bs => List.casesOn bs none fun b1 bs =>
  List.casesOn bs none fun b2 bs => List.casesOn bs none fun b3 bs =>
  List.casesOn bs none fun b4 bs => List.casesOn bs none fun b5 bs =>
  List.casesOn bs none fun b6 bs => List.casesOn bs none fun b7 bs =>
  List.casesOn bs
    (u32OfBytesLE? [b0, b1, b2, b3] >>= fun v =>
      u32OfBytesLE? [b4, b5, b6, b7] >>= fun t => some ⟨v, t⟩)
    fun _ _ => none

/-- Tag of a node in a post-order binary Branch-and-Bound split tree
(`StepOp.subLia`, `flags = 0`). -/
inductive BbNodeTag where
  /-- `0`: Farkas leaf refuted by `LFK1` (`lfk_check_bytes`). -/
  | leafLfk
  /-- `1`: Integer branch split `x ≤ k` (`intTightUb`) vs `k + 1 ≤ x` (`intTightLb`). -/
  | splitInt
  deriving DecidableEq, BEq, Inhabited

/-- Wire `u32` tag for `BbNodeTag`. -/
def BbNodeTag.toUInt32 (t : BbNodeTag) : UInt32 :=
  BbNodeTag.casesOn t 0 1

/-- Decode a wire `u32` tag into `BbNodeTag`. -/
def BbNodeTag.ofUInt32? (w : UInt32) : Option BbNodeTag :=
  if w == 0 then some .leafLfk else if w == 1 then some .splitInt else none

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

/-- Encode a `BbTreeNode` as 24 little-endian bytes. -/
def BbTreeNode.toBytesLE (n : BbTreeNode) : List UInt8 :=
  u32ToBytesLE n.tag.toUInt32 ++ u32ToBytesLE n.w1 ++ u32ToBytesLE n.w2 ++
    u32ToBytesLE n.w3 ++ u32ToBytesLE n.w4 ++ u32ToBytesLE n.w5

/-- Decode 24 little-endian bytes into a `BbTreeNode`. -/
def BbTreeNode.ofBytesLE? (bs : List UInt8) : Option BbTreeNode :=
  List.casesOn bs none fun b0 bs => List.casesOn bs none fun b1 bs =>
  List.casesOn bs none fun b2 bs => List.casesOn bs none fun b3 bs =>
  List.casesOn bs none fun b4 bs => List.casesOn bs none fun b5 bs =>
  List.casesOn bs none fun b6 bs => List.casesOn bs none fun b7 bs =>
  List.casesOn bs none fun b8 bs => List.casesOn bs none fun b9 bs =>
  List.casesOn bs none fun b10 bs => List.casesOn bs none fun b11 bs =>
  List.casesOn bs none fun b12 bs => List.casesOn bs none fun b13 bs =>
  List.casesOn bs none fun b14 bs => List.casesOn bs none fun b15 bs =>
  List.casesOn bs none fun b16 bs => List.casesOn bs none fun b17 bs =>
  List.casesOn bs none fun b18 bs => List.casesOn bs none fun b19 bs =>
  List.casesOn bs none fun b20 bs => List.casesOn bs none fun b21 bs =>
  List.casesOn bs none fun b22 bs => List.casesOn bs none fun b23 bs =>
  List.casesOn bs
    (u32OfBytesLE? [b0, b1, b2, b3] >>= fun tRaw =>
      BbNodeTag.ofUInt32? tRaw >>= fun tag =>
      u32OfBytesLE? [b4, b5, b6, b7] >>= fun w1 =>
      u32OfBytesLE? [b8, b9, b10, b11] >>= fun w2 =>
      u32OfBytesLE? [b12, b13, b14, b15] >>= fun w3 =>
      u32OfBytesLE? [b16, b17, b18, b19] >>= fun w4 =>
      u32OfBytesLE? [b20, b21, b22, b23] >>= fun w5 => some ⟨tag, w1, w2, w3, w4, w5⟩)
    fun _ _ => none

/-! ## 4. Byte-Slice Encoders & Decoders for `LitMap` & `BbTree` -/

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

/-- Decode `count` `LitMapEntry` records from `aux` starting at byte offset `off`. -/
def decodeLitMapAux : Nat → List UInt8 → List LitMapEntry → Option (List LitMapEntry)
  | 0, [], acc => some acc.reverse
  | 0, _ :: _, _ => none
  | k + 1, bs, acc =>
    if bs.length < litMapEntryBytes then none
    else
      match LitMapEntry.ofBytesLE? (bs.take litMapEntryBytes) with
      | some e => decodeLitMapAux k (bs.drop litMapEntryBytes) (e :: acc)
      | none => none

/-- Decode `count` `LitMapEntry` records from `aux` at byte offset `off`. -/
def decodeLitMap? (aux : List UInt8) (off count : Nat) : Option (Array LitMapEntry) :=
  if off + litMapEntryBytes * count ≤ aux.length then
    (decodeLitMapAux count (sliceBytes aux off (litMapEntryBytes * count)) []).map List.toArray
  else none

/-- Encode an array of `LitMapEntry` records into little-endian bytes. -/
def encodeLitMap (entries : Array LitMapEntry) : List UInt8 :=
  entries.toList.flatMap LitMapEntry.toBytesLE

/-- Decode `count` `BbTreeNode` records from `aux` starting at byte offset `off`. -/
def decodeBbTreeAux : Nat → List UInt8 → List BbTreeNode → Option (List BbTreeNode)
  | 0, [], acc => some acc.reverse
  | 0, _ :: _, _ => none
  | k + 1, bs, acc =>
    if bs.length < bbNodeBytes then none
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

/-! ## 5. Sub-Checker Argument Structs & `StepRec` Extractors -/

/-- Decoded `StepOp.subCc` (`0x0082`) step arguments `[auxOff, auxLen, nodeMapOff, nCcNodes]`. -/
structure SubCcArgs where
  auxOff     : Nat
  auxLen     : Nat
  nodeMapOff : Nat
  nCcNodes   : Nat

/-- Decoded `StepOp.subLfk` (`0x0084`) step arguments `[probOff, probLen, certOff, certLen]`. -/
structure SubLfkArgs where
  probOff : Nat
  probLen : Nat
  certOff : Nat
  certLen : Nat
  isOrd1  : Bool

/-- Decoded `StepOp.subBvp` (`0x0085`) step arguments `[probOff, probLen, certOff, certLen]`. -/
structure SubBvpArgs where
  probOff : Nat
  probLen : Nat
  certOff : Nat
  certLen : Nat

/-- Decoded `StepOp.subLia` (`0x0087`, `flags = 0`) arguments `[treeOff, nNodes, rootIdx]`. -/
structure SubLiaBbArgs where
  treeOff : Nat
  nNodes  : Nat
  rootIdx : Nat

/-- Decoded `StepOp.subArt` (`0x0088`) step arguments `[progOff, progLen]`. -/
structure SubArtArgs where
  progOff : Nat
  progLen : Nat

/-- Decoded `StepOp.subLrat` (`0x0083`) step arguments
`[litMapOff, nLits, dimacsOff, dimacsLen, lratOff, lratLen]`. -/
structure SubLratArgs where
  litMapOff : Nat
  nLits     : Nat
  dimacsOff : Nat
  dimacsLen : Nat
  lratOff   : Nat
  lratLen   : Nat

/-- Extract `SubCcArgs` from a `StepRec` (`args.size = 4`). -/
def StepRec.subCcArgs? (s : StepRec) : Option SubCcArgs :=
  if h : s.args.size = 4 then
    some ⟨(s.args[0]'(h ▸ Nat.le_of_ble_eq_true rfl)).toNat,
          (s.args[1]'(h ▸ Nat.le_of_ble_eq_true rfl)).toNat,
          (s.args[2]'(h ▸ Nat.le_of_ble_eq_true rfl)).toNat,
          (s.args[3]'(h ▸ Nat.le_of_ble_eq_true rfl)).toNat⟩
  else
    none

/-- Extract `SubLfkArgs` from a `StepRec` (`flags ∈ {0, 1}`). -/
def StepRec.subLfkArgs? (s : StepRec) : Option SubLfkArgs :=
  if h : s.args.size = 4 then
    let a0 := (s.args[0]'(h ▸ Nat.le_of_ble_eq_true rfl)).toNat
    let a1 := (s.args[1]'(h ▸ Nat.le_of_ble_eq_true rfl)).toNat
    let a2 := (s.args[2]'(h ▸ Nat.le_of_ble_eq_true rfl)).toNat
    let a3 := s.args[3]'(h ▸ Nat.le_of_ble_eq_true rfl)
    if s.header.flags == 0 then
      some ⟨a0, a1, a2, a3.toNat, false⟩
    else if s.header.flags == 1 && a3 == 0 then
      some ⟨a0, a1, a2, 0, true⟩
    else
      none
  else
    none

/-- Extract `SubBvpArgs` from a `StepRec` (`flags == 0`). -/
def StepRec.subBvpArgs? (s : StepRec) : Option SubBvpArgs :=
  if h : s.args.size = 4 then
    if s.header.flags == 0 then
      some ⟨(s.args[0]'(h ▸ Nat.le_of_ble_eq_true rfl)).toNat,
            (s.args[1]'(h ▸ Nat.le_of_ble_eq_true rfl)).toNat,
            (s.args[2]'(h ▸ Nat.le_of_ble_eq_true rfl)).toNat,
            (s.args[3]'(h ▸ Nat.le_of_ble_eq_true rfl)).toNat⟩
    else
      none
  else
    none

/-- Extract `SubLiaBbArgs` from a `StepRec` (`flags == 0`). -/
def StepRec.subLiaBbArgs? (s : StepRec) : Option SubLiaBbArgs :=
  if h : s.args.size = 3 then
    if s.header.flags == 0 then
      some ⟨(s.args[0]'(h ▸ Nat.le_of_ble_eq_true rfl)).toNat,
            (s.args[1]'(h ▸ Nat.le_of_ble_eq_true rfl)).toNat,
            (s.args[2]'(h ▸ Nat.le_of_ble_eq_true rfl)).toNat⟩
    else
      none
  else
    none

/-- Extract `SubArtArgs` from a `StepRec` (`flags == 0`). -/
def StepRec.subArtArgs? (s : StepRec) : Option SubArtArgs :=
  if h : s.args.size = 2 then
    if s.header.flags == 0 then
      some ⟨(s.args[0]'(h ▸ Nat.le_of_ble_eq_true rfl)).toNat,
            (s.args[1]'(h ▸ Nat.le_of_ble_eq_true rfl)).toNat⟩
    else
      none
  else
    none

/-- Extract `SubLratArgs` from a `StepRec` (`flags == 0`). -/
def StepRec.subLratArgs? (s : StepRec) : Option SubLratArgs :=
  if h : s.args.size = 6 then
    if s.header.flags == 0 then
      some ⟨(s.args[0]'(h ▸ Nat.le_of_ble_eq_true rfl)).toNat,
            (s.args[1]'(h ▸ Nat.le_of_ble_eq_true rfl)).toNat,
            (s.args[2]'(h ▸ Nat.le_of_ble_eq_true rfl)).toNat,
            (s.args[3]'(h ▸ Nat.le_of_ble_eq_true rfl)).toNat,
            (s.args[4]'(h ▸ Nat.le_of_ble_eq_true rfl)).toNat,
            (s.args[5]'(h ▸ Nat.le_of_ble_eq_true rfl)).toNat⟩
    else
      none
  else
    none

end

public section

instance : Inhabited LitMapEntry := ⟨⟨0, 0⟩⟩
instance : Inhabited BbTreeNode := ⟨⟨.leafLfk, 0, 0, 0, 0, 0⟩⟩
instance : Inhabited SubCcArgs := ⟨⟨0, 0, 0, 0⟩⟩
instance : Inhabited SubLfkArgs := ⟨⟨0, 0, 0, 0, false⟩⟩
instance : Inhabited SubBvpArgs := ⟨⟨0, 0, 0, 0⟩⟩
instance : Inhabited SubLiaBbArgs := ⟨⟨0, 0, 0⟩⟩
instance : Inhabited SubArtArgs := ⟨⟨0, 0⟩⟩
instance : Inhabited SubLratArgs := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

def LitMapEntry.beq (a b : LitMapEntry) : Bool := a.varId == b.varId && a.termId == b.termId
def BbTreeNode.beq (a b : BbTreeNode) : Bool :=
  a.tag == b.tag && a.w1 == b.w1 && a.w2 == b.w2 && a.w3 == b.w3 && a.w4 == b.w4 && a.w5 == b.w5
def SubCcArgs.beq (a b : SubCcArgs) : Bool :=
  a.auxOff == b.auxOff && a.auxLen == b.auxLen &&
  a.nodeMapOff == b.nodeMapOff && a.nCcNodes == b.nCcNodes
def SubLfkArgs.beq (a b : SubLfkArgs) : Bool :=
  a.probOff == b.probOff && a.probLen == b.probLen &&
  a.certOff == b.certOff && a.certLen == b.certLen && a.isOrd1 == b.isOrd1
def SubBvpArgs.beq (a b : SubBvpArgs) : Bool :=
  a.probOff == b.probOff && a.probLen == b.probLen &&
  a.certOff == b.certOff && a.certLen == b.certLen
def SubLiaBbArgs.beq (a b : SubLiaBbArgs) : Bool :=
  a.treeOff == b.treeOff && a.nNodes == b.nNodes && a.rootIdx == b.rootIdx
def SubArtArgs.beq (a b : SubArtArgs) : Bool := a.progOff == b.progOff && a.progLen == b.progLen
def SubLratArgs.beq (a b : SubLratArgs) : Bool :=
  a.litMapOff == b.litMapOff && a.nLits == b.nLits && a.dimacsOff == b.dimacsOff &&
  a.dimacsLen == b.dimacsLen && a.lratOff == b.lratOff && a.lratLen == b.lratLen

instance : BEq LitMapEntry := ⟨LitMapEntry.beq⟩
instance : BEq BbTreeNode := ⟨BbTreeNode.beq⟩
instance : BEq SubCcArgs := ⟨SubCcArgs.beq⟩
instance : BEq SubLfkArgs := ⟨SubLfkArgs.beq⟩
instance : BEq SubBvpArgs := ⟨SubBvpArgs.beq⟩
instance : BEq SubLiaBbArgs := ⟨SubLiaBbArgs.beq⟩
instance : BEq SubArtArgs := ⟨SubArtArgs.beq⟩
instance : BEq SubLratArgs := ⟨SubLratArgs.beq⟩

def LitMapEntry.decEq (a b : LitMapEntry) : Decidable (a = b) :=
  LitMapEntry.casesOn a fun a1 a2 => LitMapEntry.casesOn b fun b1 b2 =>
    decEqField LitMapEntry.varId fun (h1 : a1 = b1) =>
    decEqField LitMapEntry.termId fun (h2 : a2 = b2) => isTrue (h1 ▸ h2 ▸ rfl)
def BbTreeNode.decEq (a b : BbTreeNode) : Decidable (a = b) :=
  BbTreeNode.casesOn a fun a1 a2 a3 a4 a5 a6 => BbTreeNode.casesOn b fun b1 b2 b3 b4 b5 b6 =>
    decEqField BbTreeNode.tag fun (h1 : a1 = b1) => decEqField BbTreeNode.w1 fun (h2 : a2 = b2) =>
    decEqField BbTreeNode.w2 fun (h3 : a3 = b3) => decEqField BbTreeNode.w3 fun (h4 : a4 = b4) =>
    decEqField BbTreeNode.w4 fun (h5 : a5 = b5) => decEqField BbTreeNode.w5 fun (h6 : a6 = b6) =>
      isTrue (h1 ▸ h2 ▸ h3 ▸ h4 ▸ h5 ▸ h6 ▸ rfl)
def SubCcArgs.decEq (a b : SubCcArgs) : Decidable (a = b) :=
  SubCcArgs.casesOn a fun a1 a2 a3 a4 => SubCcArgs.casesOn b fun b1 b2 b3 b4 =>
    decEqField SubCcArgs.auxOff fun (h1 : a1 = b1) =>
    decEqField SubCcArgs.auxLen fun (h2 : a2 = b2) =>
    decEqField SubCcArgs.nodeMapOff fun (h3 : a3 = b3) =>
    decEqField SubCcArgs.nCcNodes fun (h4 : a4 = b4) => isTrue (h1 ▸ h2 ▸ h3 ▸ h4 ▸ rfl)
def SubLfkArgs.decEq (a b : SubLfkArgs) : Decidable (a = b) :=
  SubLfkArgs.casesOn a fun a1 a2 a3 a4 a5 => SubLfkArgs.casesOn b fun b1 b2 b3 b4 b5 =>
    decEqField SubLfkArgs.probOff fun (h1 : a1 = b1) =>
    decEqField SubLfkArgs.probLen fun (h2 : a2 = b2) =>
    decEqField SubLfkArgs.certOff fun (h3 : a3 = b3) =>
    decEqField SubLfkArgs.certLen fun (h4 : a4 = b4) =>
    decEqField SubLfkArgs.isOrd1 fun (h5 : a5 = b5) => isTrue (h1 ▸ h2 ▸ h3 ▸ h4 ▸ h5 ▸ rfl)
def SubBvpArgs.decEq (a b : SubBvpArgs) : Decidable (a = b) :=
  SubBvpArgs.casesOn a fun a1 a2 a3 a4 => SubBvpArgs.casesOn b fun b1 b2 b3 b4 =>
    decEqField SubBvpArgs.probOff fun (h1 : a1 = b1) =>
    decEqField SubBvpArgs.probLen fun (h2 : a2 = b2) =>
    decEqField SubBvpArgs.certOff fun (h3 : a3 = b3) =>
    decEqField SubBvpArgs.certLen fun (h4 : a4 = b4) => isTrue (h1 ▸ h2 ▸ h3 ▸ h4 ▸ rfl)
def SubLiaBbArgs.decEq (a b : SubLiaBbArgs) : Decidable (a = b) :=
  SubLiaBbArgs.casesOn a fun a1 a2 a3 => SubLiaBbArgs.casesOn b fun b1 b2 b3 =>
    decEqField SubLiaBbArgs.treeOff fun (h1 : a1 = b1) =>
    decEqField SubLiaBbArgs.nNodes fun (h2 : a2 = b2) =>
    decEqField SubLiaBbArgs.rootIdx fun (h3 : a3 = b3) => isTrue (h1 ▸ h2 ▸ h3 ▸ rfl)
def SubArtArgs.decEq (a b : SubArtArgs) : Decidable (a = b) :=
  SubArtArgs.casesOn a fun a1 a2 => SubArtArgs.casesOn b fun b1 b2 =>
    decEqField SubArtArgs.progOff fun (h1 : a1 = b1) =>
    decEqField SubArtArgs.progLen fun (h2 : a2 = b2) => isTrue (h1 ▸ h2 ▸ rfl)
def SubLratArgs.decEq (a b : SubLratArgs) : Decidable (a = b) :=
  SubLratArgs.casesOn a fun a1 a2 a3 a4 a5 a6 => SubLratArgs.casesOn b fun b1 b2 b3 b4 b5 b6 =>
    decEqField SubLratArgs.litMapOff fun (h1 : a1 = b1) =>
    decEqField SubLratArgs.nLits fun (h2 : a2 = b2) =>
    decEqField SubLratArgs.dimacsOff fun (h3 : a3 = b3) =>
    decEqField SubLratArgs.dimacsLen fun (h4 : a4 = b4) =>
    decEqField SubLratArgs.lratOff fun (h5 : a5 = b5) =>
    decEqField SubLratArgs.lratLen fun (h6 : a6 = b6) =>
      isTrue (h1 ▸ h2 ▸ h3 ▸ h4 ▸ h5 ▸ h6 ▸ rfl)

instance : DecidableEq LitMapEntry := LitMapEntry.decEq
instance : DecidableEq BbTreeNode := BbTreeNode.decEq
instance : DecidableEq SubCcArgs := SubCcArgs.decEq
instance : DecidableEq SubLfkArgs := SubLfkArgs.decEq
instance : DecidableEq SubBvpArgs := SubBvpArgs.decEq
instance : DecidableEq SubLiaBbArgs := SubLiaBbArgs.decEq
instance : DecidableEq SubArtArgs := SubArtArgs.decEq
instance : DecidableEq SubLratArgs := SubLratArgs.decEq

end

end LeanQbe.T.Examples.Cpc.Wire
