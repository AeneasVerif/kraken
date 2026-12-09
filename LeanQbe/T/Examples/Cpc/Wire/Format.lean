/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# `CPC1` Binary Wire Format & Record Layouts (`Cpc.Wire.Format`)

Exact 16-byte record layouts, little-endian `u32` header definitions, 8-byte section alignment
rules, id-space helpers, and sort/symbol/arity/scope tags for the `CPC1` proof-checking wire
format (Ruling 2 of `final_cpc_phased_plan_fable.md`).

All integers are little-endian `u32` unless noted. Every section begins 8-byte aligned.
Records (`SortRec`, `SymRec`, `NodeRec`, `StepHeader`) are exactly 16 bytes (4 × `u32`).
In `NodeRec`, children `(a0, a1)` occupy the low 64 bits (`w0, w1`) for high-entropy hashing.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Wire

@[expose] public section

/-! ## 1. Core Constants, Alignment, Magic Numbers, and Id Aliases -/

/-- Sort identifier (`< n_sorts` in `PROB.SORT`, else `s - n_sorts` in `CERT.SORTX`). -/
abbrev SortId := UInt32

/-- Symbol identifier (`< n_syms` in `PROB.SYM`, else `s - n_syms` in `CERT.SYMX`). -/
abbrev SymId := UInt32

/-- DAG node / term identifier (`< n_nodes` in `PROB.NODE`, else `t - n_nodes` in `CERT.NODEX`). -/
abbrev TermId := UInt32

/-- Fact identifier (0-based index of the producing proof step). -/
abbrev FactId := UInt32

/-- Byte alignment of every section boundary in `PROB`, `CERT`, and `ROM`. -/
def sectionAlignBytes : Nat := 8

/-- Number of 32-bit words per fixed-size record (`SortRec`, `SymRec`, `NodeRec`, `StepHeader`). -/
def recordWords : Nat := 4

/-- Byte size of every fixed-size record (`4 * 4 = 16` B). -/
def recordBytes : Nat := 16

/-- Number of 32-bit words in `PROB` header (`16` words = `64` B). -/
abbrev probHeaderWords : Nat := 16

/-- Byte size of `PROB` header (`64` B). -/
abbrev probHeaderBytes : Nat := 64

/-- Number of 32-bit words in `CERT` header (`16` words = `64` B). -/
abbrev certHeaderWords : Nat := 16

/-- Byte size of `CERT` header (`64` B). -/
abbrev certHeaderBytes : Nat := 64

/-- Number of 32-bit words in `ROM` header (`4` words = `16` B). -/
abbrev romHeaderWords : Nat := 4

/-- Byte size of `ROM` header (`16` B). -/
abbrev romHeaderBytes : Nat := 16

/-- Byte size of one `ROM` rule index entry (`{off: u32, len: u16, n_prem: u8, n_list: u8}`). -/
def romIndexEntryBytes : Nat := 8

/-- Byte size of one scope stack entry `(hypTermId: u32, startStep: u32)` in `work`. -/
def scopeEntryBytes : Nat := 8

/-- Byte size of `CpcState` header at the start of `work`. -/
def cpcStateHeaderBytes : Nat := 128

/-- Little-endian ASCII `"CPC1"` (`0x31435043`), `PROB` header magic. -/
def probMagic : UInt32 := 0x31435043

/-- Little-endian ASCII `"CPCP"` (`0x50435043`), `CERT` header magic. -/
def certMagic : UInt32 := 0x50435043

/-- Little-endian ASCII `"CPCR"` (`0x52435043`), RARE `ROM` header magic. -/
def romMagic : UInt32 := 0x52435043

/-- Current wire format version (`1`). -/
def formatVersion : UInt32 := 1

/-- Sentinel `NONE` id (`0xFFFFFFFF`) for absent `TermId` / popped `FactId` slots. -/
def noneId : UInt32 := 0xFFFFFFFF

/-- Exclusive upper bound on valid bit-vector widths (`1 ≤ width < 2^28`). -/
def maxBvWidth : Nat := 1 <<< 28

/-- Reserved default step flags (`0`). -/
def stepFlagNone : UInt16 := 0

/-- Round `n` up to the next multiple of `8` bytes. -/
def align8 (n : Nat) : Nat :=
  ((n + 7) / 8) * 8

/-- True iff `id` belongs to the `PROB` half of a split `PROB`/`CERT` id space. -/
def isProbId (nProb : UInt32) (id : UInt32) : Bool :=
  id < nProb

/-- Local index inside `CERT.*X` when `id ≥ nProb`. -/
def certLocalIdx (nProb : UInt32) (id : UInt32) : Option UInt32 :=
  if id < nProb then none else some (id - nProb)

/-! ## 2. Little-Endian Byte Packing Helpers (`u32` / `u64`) -/

/-- Encode a `UInt32` as 4 little-endian bytes. -/
def u32ToBytesLE (x : UInt32) : List UInt8 :=
  [ x.toUInt8,
    (x >>> 8).toUInt8,
    (x >>> 16).toUInt8,
    (x >>> 24).toUInt8 ]

/-- Decode 4 little-endian bytes into a `UInt32`. -/
def u32OfBytesLE? : List UInt8 → Option UInt32
  | [b0, b1, b2, b3] =>
    some (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24))
  | _ => none

/-- Encode a `UInt64` as 8 little-endian bytes. -/
def u64ToBytesLE (x : UInt64) : List UInt8 :=
  u32ToBytesLE x.toUInt32 ++ u32ToBytesLE (x >>> 32).toUInt32

/-- Decode 8 little-endian bytes into a `UInt64`. -/
def u64OfBytesLE? : List UInt8 → Option UInt64
  | [b0, b1, b2, b3, b4, b5, b6, b7] => do
    let lo ← u32OfBytesLE? [b0, b1, b2, b3]
    let hi ← u32OfBytesLE? [b4, b5, b6, b7]
    some (lo.toUInt64 ||| (hi.toUInt64 <<< 32))
  | _ => none

/-! ## 3. Sort, Symbol, Arity, and Scope Tags -/

/-- `CPC1` sort kind tag stored in `SortRec.w1` (Ruling 2). -/
inductive SortKind where
  | bool    -- `0`: Bool (denotes `Prop`)
  | int     -- `1`: Int
  | real    -- `2`: Real (abstract `RealField`)
  | bv      -- `3`: BitVec(`a = width`, `1 ≤ a < 2^28`)
  | array   -- `4`: Array(`a = idx SortId`, `b = elem SortId`)
  | usort   -- `5`: Uninterpreted sort(`a = ordinal`)
  | seq     -- `6`: Seq(`a = elem SortId`)
  | char    -- `7`: SmtChar (`Fin 0x30000`)
  | reglan  -- `8`: RegLan
  | dt      -- `9`: Algebraic datatype(`a = ordinal`)
  deriving DecidableEq, Repr, BEq, Inhabited

end

public section

/-- Exhaustive list of all `SortKind` constructors. -/
def SortKind.all : List SortKind :=
  [.bool, .int, .real, .bv, .array, .usort, .seq, .char, .reglan, .dt]

end

@[expose] public section

/-- Wire `u32` tag for `SortKind`. -/
def SortKind.toUInt32 : SortKind → UInt32
  | .bool   => 0
  | .int    => 1
  | .real   => 2
  | .bv     => 3
  | .array  => 4
  | .usort  => 5
  | .seq    => 6
  | .char   => 7
  | .reglan => 8
  | .dt     => 9

/-- Decode a wire `u32` tag into `SortKind`. -/
def SortKind.ofUInt32? : UInt32 → Option SortKind
  | 0 => some .bool
  | 1 => some .int
  | 2 => some .real
  | 3 => some .bv
  | 4 => some .array
  | 5 => some .usort
  | 6 => some .seq
  | 7 => some .char
  | 8 => some .reglan
  | 9 => some .dt
  | _ => none

/-- `CPC1` symbol kind tag stored in low 8 bits of `SymRec.w1` (Ruling 2). -/
inductive SymKind where
  | funSym  -- `0`: declared constant or function (part of model)
  | varSym  -- `1`: bound or eigenvariable (Phase 3)
  | ctorSym -- `2`: datatype constructor (Phase 3)
  | selSym  -- `3`: datatype selector (Phase 3)
  deriving DecidableEq, Repr, BEq, Inhabited

end

public section

/-- Exhaustive list of all `SymKind` constructors. -/
def SymKind.all : List SymKind :=
  [.funSym, .varSym, .ctorSym, .selSym]

end

@[expose] public section

/-- Wire `u8` tag for `SymKind`. -/
def SymKind.toUInt8 : SymKind → UInt8
  | .funSym  => 0
  | .varSym  => 1
  | .ctorSym => 2
  | .selSym  => 3

/-- Decode a wire `u8` tag into `SymKind`. -/
def SymKind.ofUInt8? : UInt8 → Option SymKind
  | 0 => some .funSym
  | 1 => some .varSym
  | 2 => some .ctorSym
  | 3 => some .selSym
  | _ => none

/-- `CPC1` node arity code `ar` stored in upper 16 bits of `NodeRec.w2` (Ruling 2). -/
inductive ArityCode where
  | inline0 -- `0`: 0 inline children (`a0 = a1 = 0`)
  | inline1 -- `1`: 1 inline child in `a0` (`a1 = 0`)
  | inline2 -- `2`: 2 inline children in `(a0, a1)`
  | pooled  -- `3`: pooled children (`a0` = pool offset, `a1` = count)
  | literal -- `4`: literal payload (`a0` = limb offset, `a1` = limb count)
  | symRef  -- `5`: symbol reference (`a0` = symbol id, `a1 = 0`)
  | symApp  -- `6`: symbol application (`a0` = pool offset of `[sym, arg_1..arg_k]`, `a1` = count)
  deriving DecidableEq, Repr, BEq, Inhabited

end

public section

/-- Exhaustive list of all `ArityCode` constructors. -/
def ArityCode.all : List ArityCode :=
  [.inline0, .inline1, .inline2, .pooled, .literal, .symRef, .symApp]

end

@[expose] public section

/-- Wire `u16` tag for `ArityCode`. -/
def ArityCode.toUInt16 : ArityCode → UInt16
  | .inline0 => 0
  | .inline1 => 1
  | .inline2 => 2
  | .pooled  => 3
  | .literal => 4
  | .symRef  => 5
  | .symApp  => 6

/-- Decode a wire `u16` tag into `ArityCode`. -/
def ArityCode.ofUInt16? : UInt16 → Option ArityCode
  | 0 => some .inline0
  | 1 => some .inline1
  | 2 => some .inline2
  | 3 => some .pooled
  | 4 => some .literal
  | 5 => some .symRef
  | 6 => some .symApp
  | _ => none

/-- Scope transition tag for proof replay (`PUSH` opens a scope, `POP` closes and discharges). -/
inductive ScopeTag where
  | push -- open scope with hypothesis `F`
  | pop  -- close scope, conclude `F => G`, overwrite scope fact range with `noneId`
  deriving DecidableEq, BEq, Inhabited

/-- 8-byte scope stack entry stored in `work.scope[0..D-1]`. -/
structure ScopeEntry where
  hypTermId : TermId
  startStep : FactId
  deriving DecidableEq, BEq, Inhabited

/-- Encode a `ScopeEntry` into 8 little-endian bytes. -/
def ScopeEntry.toBytesLE (e : ScopeEntry) : List UInt8 :=
  u32ToBytesLE e.hypTermId ++ u32ToBytesLE e.startStep

/-- Decode 8 little-endian bytes into a `ScopeEntry`. -/
def ScopeEntry.ofBytesLE? : List UInt8 → Option ScopeEntry
  | [b0, b1, b2, b3, b4, b5, b6, b7] => do
    let h ← u32OfBytesLE? [b0, b1, b2, b3]
    let s ← u32OfBytesLE? [b4, b5, b6, b7]
    some ⟨h, s⟩
  | _ => none

/-! ## 4. Exact 16-Byte Records (`RawRecord`, `SortRec`, `SymRec`, `NodeRec`, `StepHeader`) -/

/-- Raw 16-byte record (`4 × u32`). -/
structure RawRecord where
  w0 : UInt32
  w1 : UInt32
  w2 : UInt32
  w3 : UInt32
  deriving DecidableEq, BEq, Inhabited

/-- Encode a `RawRecord` as 16 little-endian bytes. -/
def RawRecord.toBytesLE (r : RawRecord) : List UInt8 :=
  u32ToBytesLE r.w0 ++ u32ToBytesLE r.w1 ++ u32ToBytesLE r.w2 ++ u32ToBytesLE r.w3

/-- Decode 16 little-endian bytes into a `RawRecord`. -/
def RawRecord.ofBytesLE? : List UInt8 → Option RawRecord
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] => do
    let w0 ← u32OfBytesLE? [b0, b1, b2, b3]
    let w1 ← u32OfBytesLE? [b4, b5, b6, b7]
    let w2 ← u32OfBytesLE? [b8, b9, b10, b11]
    let w3 ← u32OfBytesLE? [b12, b13, b14, b15]
    some ⟨w0, w1, w2, w3⟩
  | _ => none

/-- 16-byte `Sort` record: `w0 = self`, `w1 = kind`, `w2 = a`, `w3 = b`. -/
structure SortRec where
  self : SortId
  kind : SortKind
  a    : UInt32
  b    : UInt32
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Pack a `SortRec` into a 16-byte `RawRecord`. -/
def SortRec.toRaw (r : SortRec) : RawRecord :=
  ⟨r.self, r.kind.toUInt32, r.a, r.b⟩

/-- Unpack a `RawRecord` into a `SortRec`, failing closed on invalid `SortKind`. -/
def SortRec.ofRaw? (raw : RawRecord) : Option SortRec := do
  let kind ← SortKind.ofUInt32? raw.w1
  some ⟨raw.w0, kind, raw.w2, raw.w3⟩

/-- Encode a `SortRec` as 16 little-endian bytes. -/
def SortRec.toBytesLE (r : SortRec) : List UInt8 :=
  r.toRaw.toBytesLE

/-- Decode 16 little-endian bytes into a `SortRec`. -/
def SortRec.ofBytesLE? (bs : List UInt8) : Option SortRec :=
  RawRecord.ofBytesLE? bs >>= SortRec.ofRaw?

/-- 16-byte `Symbol` record:
`w0 = self`, `w1 = kind + (arity << 8)`, `w2 = retSort`, `w3 = argPoolOff`. -/
structure SymRec where
  self       : SymId
  kind       : SymKind
  /-- Argument count (`< 2^24`, stored in bits `8..31` of `w1`). -/
  arity      : UInt32
  retSort    : SortId
  argPoolOff : UInt32
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Valid arity bound for `SymRec` (`arity < 2^24`). -/
def SymRec.arityValid (arity : UInt32) : Bool :=
  arity < 0x01000000

/-- Pack a `SymRec` into a 16-byte `RawRecord`. -/
def SymRec.toRaw (r : SymRec) : RawRecord :=
  ⟨r.self, r.kind.toUInt8.toUInt32 ||| (r.arity <<< 8), r.retSort, r.argPoolOff⟩

/-- Unpack a `RawRecord` into a `SymRec`, failing closed on invalid `SymKind`. -/
def SymRec.ofRaw? (raw : RawRecord) : Option SymRec := do
  let kind ← SymKind.ofUInt8? raw.w1.toUInt8
  let arity := raw.w1 >>> 8
  some ⟨raw.w0, kind, arity, raw.w2, raw.w3⟩

/-- Encode a `SymRec` as 16 little-endian bytes. -/
def SymRec.toBytesLE (r : SymRec) : List UInt8 :=
  r.toRaw.toBytesLE

/-- Decode 16 little-endian bytes into a `SymRec`. -/
def SymRec.ofBytesLE? (bs : List UInt8) : Option SymRec :=
  RawRecord.ofBytesLE? bs >>= SymRec.ofRaw?

/-- 16-byte `Node` record (children first for low-64-bit entropy):
`w0 = a0`, `w1 = a1`, `w2 = op + (ar << 16)`, `w3 = sortId`. -/
structure NodeRec where
  a0     : UInt32
  a1     : UInt32
  op     : UInt16
  ar     : ArityCode
  sortId : SortId
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Pack a `NodeRec` into a 16-byte `RawRecord`. -/
def NodeRec.toRaw (r : NodeRec) : RawRecord :=
  ⟨r.a0, r.a1, r.op.toUInt32 ||| (r.ar.toUInt16.toUInt32 <<< 16), r.sortId⟩

/-- Unpack a `RawRecord` into a `NodeRec`, failing closed on invalid `ArityCode`. -/
def NodeRec.ofRaw? (raw : RawRecord) : Option NodeRec := do
  let op := raw.w2.toUInt16
  let ar ← ArityCode.ofUInt16? (raw.w2 >>> 16).toUInt16
  some ⟨raw.w0, raw.w1, op, ar, raw.w3⟩

/-- Encode a `NodeRec` as 16 little-endian bytes. -/
def NodeRec.toBytesLE (r : NodeRec) : List UInt8 :=
  r.toRaw.toBytesLE

/-- Decode 16 little-endian bytes into a `NodeRec`. -/
def NodeRec.ofBytesLE? (bs : List UInt8) : Option NodeRec :=
  RawRecord.ofBytesLE? bs >>= NodeRec.ofRaw?

/-- 16-byte `Step` header record:
`w0 = opc + (flags << 16)`, `w1 = concl` (`TermId` or `noneId`), `w2 = nPrem`, `w3 = nArg`.
Followed immediately by `nPrem` `FactId`s and `nArg` `u32` arguments. -/
structure StepHeader where
  opc   : UInt16
  flags : UInt16
  concl : TermId
  nPrem : UInt32
  nArg  : UInt32
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Number of body `u32` words following a `StepHeader`. -/
def StepHeader.bodyWords (s : StepHeader) : Nat :=
  s.nPrem.toNat + s.nArg.toNat

/-- Total `u32` words occupied by a step (`4 + nPrem + nArg`). -/
def StepHeader.totalWords (s : StepHeader) : Nat :=
  recordWords + s.bodyWords

/-- Pack a `StepHeader` into a 16-byte `RawRecord`. -/
def StepHeader.toRaw (s : StepHeader) : RawRecord :=
  ⟨s.opc.toUInt32 ||| (s.flags.toUInt32 <<< 16), s.concl, s.nPrem, s.nArg⟩

/-- Unpack a `RawRecord` into a `StepHeader`. -/
def StepHeader.ofRaw (raw : RawRecord) : StepHeader :=
  ⟨raw.w0.toUInt16, (raw.w0 >>> 16).toUInt16, raw.w1, raw.w2, raw.w3⟩

/-- Encode a `StepHeader` as 16 little-endian bytes. -/
def StepHeader.toBytesLE (s : StepHeader) : List UInt8 :=
  s.toRaw.toBytesLE

/-- Decode 16 little-endian bytes into a `StepHeader`. -/
def StepHeader.ofBytesLE? (bs : List UInt8) : Option StepHeader :=
  (RawRecord.ofBytesLE? bs).map StepHeader.ofRaw

/-! ## 5. 16-Word `PROB` Header, 16-Word `CERT` Header, and `ROM` Header -/

/-- 16-word (64-byte) `PROB` header (Ruling 2).
Sections in order (each 8-byte aligned):
`SORT`, `SYM`, `NODE`, `POOL`, `LIT`, `ASSERT`, `LEMMA`, `DT`. -/
structure ProbHeader where
  magic     : UInt32 := probMagic
  version   : UInt32 := formatVersion
  nSorts    : UInt32
  nSyms     : UInt32
  nNodes    : UInt32
  nPool     : UInt32 -- `u32` words
  nLit      : UInt32 -- `u64` limbs
  nAsserts  : UInt32
  nLemmas   : UInt32
  nDt       : UInt32 -- `u32` words (0 before Phase 3)
  probBytes : UInt32
  romBytes  : UInt32
  reserved0 : UInt32 := 0
  reserved1 : UInt32 := 0
  reserved2 : UInt32 := 0
  reserved3 : UInt32 := 0
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Serialize a `ProbHeader` to 16 `UInt32` words. -/
def ProbHeader.toWords (h : ProbHeader) : Array UInt32 :=
  #[h.magic, h.version, h.nSorts, h.nSyms, h.nNodes, h.nPool, h.nLit, h.nAsserts,
    h.nLemmas, h.nDt, h.probBytes, h.romBytes,
    h.reserved0, h.reserved1, h.reserved2, h.reserved3]

/-- Deserialize 16 `UInt32` words into a `ProbHeader`. -/
def ProbHeader.ofWords? (ws : Array UInt32) : Option ProbHeader :=
  if _ : ws.size = 16 then
    some {
      magic     := ws[0]
      version   := ws[1]
      nSorts    := ws[2]
      nSyms     := ws[3]
      nNodes    := ws[4]
      nPool     := ws[5]
      nLit      := ws[6]
      nAsserts  := ws[7]
      nLemmas   := ws[8]
      nDt       := ws[9]
      probBytes := ws[10]
      romBytes  := ws[11]
      reserved0 := ws[12]
      reserved1 := ws[13]
      reserved2 := ws[14]
      reserved3 := ws[15]
    }
  else
    none

/-- Basic header-word check (`magic == probMagic`, `version == 1`, reserved zeros). -/
def ProbHeader.headerValid (h : ProbHeader) : Bool :=
  h.magic == probMagic && h.version == formatVersion &&
  h.reserved0 == 0 && h.reserved1 == 0 && h.reserved2 == 0 && h.reserved3 == 0

/-- Exact 8-byte-aligned byte offsets of every section in a `PROB` buffer. -/
structure ProbSectionLayout where
  sortOff    : Nat
  symOff     : Nat
  nodeOff    : Nat
  poolOff    : Nat
  litOff     : Nat
  assertOff  : Nat
  lemmaOff   : Nat
  dtOff      : Nat
  totalBytes : Nat
  deriving DecidableEq, BEq, Inhabited

/-- Compute the canonical 8-byte-aligned section layout of a `PROB` buffer. -/
def ProbHeader.layout (h : ProbHeader) : ProbSectionLayout :=
  let sortOff   := probHeaderBytes
  let symOff    := align8 (sortOff + h.nSorts.toNat * recordBytes)
  let nodeOff   := align8 (symOff + h.nSyms.toNat * recordBytes)
  let poolOff   := align8 (nodeOff + h.nNodes.toNat * recordBytes)
  let litOff    := align8 (poolOff + h.nPool.toNat * 4)
  let assertOff := align8 (litOff + h.nLit.toNat * 8)
  let lemmaOff  := align8 (assertOff + h.nAsserts.toNat * 4)
  let dtOff     := align8 (lemmaOff + h.nLemmas.toNat * 4)
  let total     := align8 (dtOff + h.nDt.toNat * 4)
  { sortOff, symOff, nodeOff, poolOff, litOff, assertOff, lemmaOff, dtOff, totalBytes := total }

/-- 16-word (64-byte) `CERT` header (Ruling 2).
Sections in order (each 8-byte aligned):
`SORTX`, `SYMX`, `NODEX`, `POOLX`, `LITX`, `STEP`, `AUX`. -/
structure CertHeader where
  magic        : UInt32 := certMagic
  version      : UInt32 := formatVersion
  nSortsX      : UInt32
  nSymsX       : UInt32
  nNodesX      : UInt32
  nPoolX       : UInt32 -- `u32` words
  nLitX        : UInt32 -- `u64` limbs
  nSteps       : UInt32
  stepWords    : UInt32
  maxDepth     : UInt32
  scratchBytes : UInt32
  auxBytes     : UInt32
  reserved0    : UInt32 := 0
  reserved1    : UInt32 := 0
  reserved2    : UInt32 := 0
  reserved3    : UInt32 := 0
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Serialize a `CertHeader` to 16 `UInt32` words. -/
def CertHeader.toWords (h : CertHeader) : Array UInt32 :=
  #[h.magic, h.version, h.nSortsX, h.nSymsX, h.nNodesX, h.nPoolX, h.nLitX, h.nSteps,
    h.stepWords, h.maxDepth, h.scratchBytes, h.auxBytes,
    h.reserved0, h.reserved1, h.reserved2, h.reserved3]

/-- Deserialize 16 `UInt32` words into a `CertHeader`. -/
def CertHeader.ofWords? (ws : Array UInt32) : Option CertHeader :=
  if _ : ws.size = 16 then
    some {
      magic        := ws[0]
      version      := ws[1]
      nSortsX      := ws[2]
      nSymsX       := ws[3]
      nNodesX      := ws[4]
      nPoolX       := ws[5]
      nLitX        := ws[6]
      nSteps       := ws[7]
      stepWords    := ws[8]
      maxDepth     := ws[9]
      scratchBytes := ws[10]
      auxBytes     := ws[11]
      reserved0    := ws[12]
      reserved1    := ws[13]
      reserved2    := ws[14]
      reserved3    := ws[15]
    }
  else
    none

/-- Basic header-word check (`magic == certMagic`, `version == 1`, reserved zeros). -/
def CertHeader.headerValid (h : CertHeader) : Bool :=
  h.magic == certMagic && h.version == formatVersion &&
  h.reserved0 == 0 && h.reserved1 == 0 && h.reserved2 == 0 && h.reserved3 == 0

/-- Exact 8-byte-aligned byte offsets of every section in a `CERT` buffer. -/
structure CertSectionLayout where
  sortXOff   : Nat
  symXOff    : Nat
  nodeXOff   : Nat
  poolXOff   : Nat
  litXOff    : Nat
  stepOff    : Nat
  auxOff     : Nat
  totalBytes : Nat
  deriving DecidableEq, BEq, Inhabited

/-- Compute the canonical 8-byte-aligned section layout of a `CERT` buffer. -/
def CertHeader.layout (h : CertHeader) : CertSectionLayout :=
  let sortXOff := certHeaderBytes
  let symXOff  := align8 (sortXOff + h.nSortsX.toNat * recordBytes)
  let nodeXOff := align8 (symXOff + h.nSymsX.toNat * recordBytes)
  let poolXOff := align8 (nodeXOff + h.nNodesX.toNat * recordBytes)
  let litXOff  := align8 (poolXOff + h.nPoolX.toNat * 4)
  let stepOff  := align8 (litXOff + h.nLitX.toNat * 8)
  let auxOff   := align8 (stepOff + h.stepWords.toNat * 4)
  let total    := align8 (auxOff + h.auxBytes.toNat)
  { sortXOff, symXOff, nodeXOff, poolXOff, litXOff, stepOff, auxOff, totalBytes := total }

/-- Fixed `work` buffer carve-up (Ruling 1):
`CpcState` (128 B) + `fact : u32[T]` + `scope : (u32,u32)[D]` + `mark : u32[N]` + `scratch`. -/
structure WorkLayout where
  factOff    : Nat
  scopeOff   : Nat
  markOff    : Nat
  scratchOff : Nat
  totalBytes : Nat
  deriving DecidableEq, BEq, Inhabited

/-- Compute the canonical 8-byte-aligned carve-up of `work` from `PROB`/`CERT` counts. -/
def computeWorkLayout (nProbNodes : Nat) (ch : CertHeader) : WorkLayout :=
  let totalNodes := nProbNodes + ch.nNodesX.toNat
  let factOff    := cpcStateHeaderBytes
  let scopeOff   := align8 (factOff + ch.nSteps.toNat * 4)
  let markOff    := align8 (scopeOff + ch.maxDepth.toNat * scopeEntryBytes)
  let scratchOff := align8 (markOff + totalNodes * 4)
  let total      := align8 (scratchOff + ch.scratchBytes.toNat)
  { factOff, scopeOff, markOff, scratchOff, totalBytes := total }

/-- 4-word (16-byte) RARE `ROM` header (Ruling 4). -/
structure RomHeader where
  magic     : UInt32 := romMagic
  version   : UInt32 := formatVersion
  nRules    : UInt32
  codeWords : UInt32
  deriving DecidableEq, BEq, Inhabited

/-- Serialize a `RomHeader` to 4 `UInt32` words. -/
def RomHeader.toWords (h : RomHeader) : Array UInt32 :=
  #[h.magic, h.version, h.nRules, h.codeWords]

/-- Deserialize 4 `UInt32` words into a `RomHeader`. -/
def RomHeader.ofWords? (ws : Array UInt32) : Option RomHeader :=
  if _ : ws.size = 4 then
    some { magic := ws[0], version := ws[1], nRules := ws[2], codeWords := ws[3] }
  else
    none

/-- 8-byte RARE `ROM` rule index entry: `{off: u32, len: u16, n_prem: u8, n_list: u8}`. -/
structure RomIndexEntry where
  off   : UInt32
  len   : UInt16
  nPrem : UInt8
  nList : UInt8
  deriving DecidableEq, BEq, Inhabited

/-- Encode a `RomIndexEntry` as 8 little-endian bytes. -/
def RomIndexEntry.toBytesLE (e : RomIndexEntry) : List UInt8 :=
  let w1 : UInt32 :=
    e.len.toUInt32 ||| (e.nPrem.toUInt32 <<< 16) ||| (e.nList.toUInt32 <<< 24)
  u32ToBytesLE e.off ++ u32ToBytesLE w1

/-- Decode 8 little-endian bytes into a `RomIndexEntry`. -/
def RomIndexEntry.ofBytesLE? : List UInt8 → Option RomIndexEntry
  | [b0, b1, b2, b3, b4, b5, b6, b7] => do
    let off ← u32OfBytesLE? [b0, b1, b2, b3]
    let w1  ← u32OfBytesLE? [b4, b5, b6, b7]
    some ⟨off, w1.toUInt16, (w1 >>> 16).toUInt8, (w1 >>> 24).toUInt8⟩
  | _ => none

end

end LeanQbe.T.Examples.Cpc.Wire
