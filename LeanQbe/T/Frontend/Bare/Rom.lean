/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Bare.Denote

/-!
# BARE (`draft-devault-bare-15`) Schema Bytecode ROM (`Frontend.Bare.Rom`)

Flat 8-byte-aligned `"BAR1"` binary schema ROM compiler, validator, binary codec, and
two-way round-trip + canonicality theorems (`<= std3`):

* **24-byte Header:** `magic = "BAR1"` (`0x31524142`), `nTypes`, `maxDepth`, `nFields`,
  `nTags`, `romBytes` (`6 × u32`).
* **Type Node Table (`nTypes × 16` B):** topologically sorted (`child < self`), each entry
  `{ opc : u8, flags : u8, minBytes : u16, a : u32, b : u64 }`.
* **`TAGS` Pool (`nTags × 8` B, 8B-aligned):** strictly ascending `u64` enum values and
  `(tag : u64, armTid : u32, _pad : u32)` union arm descriptors.
* **`FIELDS` Pool (`nFields × 4` B):** `OP_MAP` `(keyTid, valTid)` pairs and `OP_STRUCT`
  field `tid`s.
* **Verified Theorems (`<= std3`):** `decodeRom_encodeRom`, `encodeRom_of_decodeRom`,
  `decodeRom_encodeRom_inj`, `decodeRom_encodeRom_iff`, `romNode_child_lt`,
  `compileResolvedTy_wf`, and `compileSchema_wf`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Frontend.Bare

/-- `"BAR1"` magic word (`'B' | 'A'<<8 | 'R'<<16 | '1'<<24` in little-endian). -/
def bareRomMagic : UInt32 := 0x31524142

/-- Exclusive upper bound `2^32` for `UInt32` header counts and byte sizes. -/
def u32Limit : Nat := 2 ^ 32

def opUint : UInt8 := 0x00
def opInt : UInt8 := 0x01
def opFixed : UInt8 := 0x02
def opBool : UInt8 := 0x03
def opVoid : UInt8 := 0x04
def opStr : UInt8 := 0x05
def opDataVar : UInt8 := 0x06
def opEnum : UInt8 := 0x07
def opOpt : UInt8 := 0x08
def opListVar : UInt8 := 0x09
def opListFixed : UInt8 := 0x0A
def opMap : UInt8 := 0x0B
def opUnion : UInt8 := 0x0C
def opStruct : UInt8 := 0x0D

def fixedFlagUint : UInt8 := 0
def fixedFlagSint : UInt8 := 1
def fixedFlagFloat : UInt8 := 2
def fixedFlagData : UInt8 := 3

/-- Compilation or ROM decoding error. -/
structure RomError where
  detail : String
  deriving DecidableEq, Repr, Inhabited

/-- 24-byte `"BAR1"` header record (`6 × u32`). -/
structure RomHeader where
  magic : UInt32
  nTypes : UInt32
  maxDepth : UInt32
  nFields : UInt32
  nTags : UInt32
  romBytes : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- 16-byte flat schema type node record `{ opc, flags, minBytes, a, b }`. -/
structure RomNode where
  opc : UInt8
  flags : UInt8
  minBytes : UInt16
  a : UInt32
  b : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Immutable flat `"BAR1"` schema ROM image. -/
structure BareRom where
  maxDepth : UInt32
  nodes : Array RomNode
  tags : Array UInt64
  fields : Array UInt32
  deriving DecidableEq, Repr, Inhabited

/-- Compiled schema ROM paired with `(declName, rootTid)` table in schema declaration order. -/
structure CompiledSchema where
  rom : BareRom
  declTids : List (String × Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Exact byte size of a `"BAR1"` ROM container. -/
def romByteSize (r : BareRom) : Nat :=
  24 + 16 * r.nodes.size + 8 * r.tags.size + 4 * r.fields.size

/-- Construct the canonical 24-byte header for a `BareRom`. -/
def romHeaderOf (r : BareRom) : RomHeader :=
  { magic := bareRomMagic
    nTypes := UInt32.ofNat r.nodes.size
    maxDepth := r.maxDepth
    nFields := UInt32.ofNat r.fields.size
    nTags := UInt32.ofNat r.tags.size
    romBytes := UInt32.ofNat (romByteSize r) }

/-- Saturating conversion of a wire bound into `UInt16` (`min n 65535`). -/
def satU16 (n : Nat) : UInt16 :=
  UInt16.ofNat (min n 65535)

/-- True iff `n : RomNode` is a legal BARE `map` key node (`draft-devault-bare-15` §2.4). -/
def nodeIsKeyB (n : RomNode) : Bool :=
  n.opc == opUint || n.opc == opInt || n.opc == opBool || n.opc == opStr ||
    n.opc == opEnum ||
    (n.opc == opFixed && (n.flags == fixedFlagUint || n.flags == fixedFlagSint) &&
      (n.b == 1 || n.b == 2 || n.b == 4 || n.b == 8))

/-- Check strictly ascending `UInt64` tag slice `tags[off .. off + cnt)`. -/
def strictlySortedU64SliceAux (tags : Array UInt64) (off : Nat) :
    Nat → Nat → UInt64 → Bool
  | 0, _, _ => true
  | k + 1, idx, prev =>
    if h : idx < tags.size then
      (prev < tags[idx]) && strictlySortedU64SliceAux tags off k (idx + 1) tags[idx]
    else false

/-- Check `cnt ≥ 1` and strictly ascending `UInt64` slice `tags[off .. off + cnt)`. -/
def strictlySortedU64SliceB (tags : Array UInt64) (off cnt : Nat) : Bool :=
  match cnt with
  | 0 => false
  | k + 1 =>
    if h : off + (k + 1) ≤ tags.size then
      strictlySortedU64SliceAux tags off k (off + 1) (tags[off]'(by omega))
    else false

/-- Check strictly ascending union `(tag, armTid)` pairs in `tags[off .. off + 2 * cnt)`. -/
def unionArmsSliceAux (tags : Array UInt64) (tid : Nat) :
    Nat → Nat → UInt64 → Bool
  | 0, _, _ => true
  | k + 1, idx, prev =>
    if h : idx + 1 < tags.size then
      let tag := tags[idx]'(by omega)
      let armWord := tags[idx + 1]
      (prev < tag) && (armWord >>> 32 == 0) && ((armWord &&& 0xFFFFFFFF).toNat < tid) &&
        unionArmsSliceAux tags tid k (idx + 2) tag
    else false

/-- Check `cnt ≥ 1`, bounds, `armTid < tid`, and sorted unique union tags. -/
def unionArmsSliceB (tags : Array UInt64) (off cnt tid : Nat) : Bool :=
  match cnt with
  | 0 => false
  | k + 1 =>
    if h : off + 2 * (k + 1) ≤ tags.size then
      let tag := tags[off]'(by omega)
      let armWord := tags[off + 1]'(by omega)
      (armWord >>> 32 == 0) && ((armWord &&& 0xFFFFFFFF).toNat < tid) &&
        unionArmsSliceAux tags tid k (off + 2) tag
    else false

/-- Check struct `FIELDS[off .. off + cnt)`: all child `tid < self` and non-void. -/
def structFieldsSliceAux (fields : Array UInt32) (nodes : Array RomNode) (tid : Nat) :
    Nat → Nat → Bool
  | 0, _ => true
  | k + 1, idx =>
    if h : idx < fields.size then
      let ftid := fields[idx].toNat
      if hlt : ftid < tid then
        if hn : ftid < nodes.size then
          (nodes[ftid].opc != opVoid) && structFieldsSliceAux fields nodes tid k (idx + 1)
        else false
      else false
    else false

/-- Check `cnt ≥ 1`, bounds, `ftid < tid`, and non-void children for struct fields. -/
def structFieldsSliceB (fields : Array UInt32) (nodes : Array RomNode)
    (off cnt tid : Nat) : Bool :=
  cnt ≥ 1 && off + cnt ≤ fields.size && structFieldsSliceAux fields nodes tid cnt off

/-- Validate one node at index `tid` against `nodes`, `tags`, `fields`. -/
def romNodeWfB (nodes : Array RomNode) (tags : Array UInt64) (fields : Array UInt32)
    (tid : Nat) (n : RomNode) : Bool :=
  if n.opc == opUint || n.opc == opInt || n.opc == opBool ||
      n.opc == opStr || n.opc == opDataVar then
    n.flags == 0 && n.minBytes == 1 && n.a == 0 && n.b == 0
  else if n.opc == opVoid then
    n.flags == 0 && n.minBytes == 0 && n.a == 0 && n.b == 0
  else if n.opc == opFixed then
    n.a == 0 && decide (1 ≤ n.b.toNat) && n.minBytes == satU16 n.b.toNat &&
    (if n.flags == fixedFlagUint || n.flags == fixedFlagSint then
      n.b == 1 || n.b == 2 || n.b == 4 || n.b == 8
    else if n.flags == fixedFlagFloat then n.b == 4 || n.b == 8
    else n.flags == fixedFlagData)
  else if n.opc == opEnum then
    n.flags == 0 && n.minBytes == 1 && strictlySortedU64SliceB tags n.a.toNat n.b.toNat
  else if n.opc == opOpt then
    n.flags == 0 && n.minBytes == 1 && n.b == 0 &&
    (if h1 : n.a.toNat < tid then
      if h2 : n.a.toNat < nodes.size then nodes[n.a.toNat].opc != opVoid else false
    else false)
  else if n.opc == opListVar then
    n.flags == 0 && n.minBytes == 1 && decide (1 ≤ n.b.toNat) &&
    (if h1 : n.a.toNat < tid then
      if h2 : n.a.toNat < nodes.size then nodes[n.a.toNat].opc != opVoid else false
    else false)
  else if n.opc == opListFixed then
    n.flags == 0 && decide (1 ≤ n.b.toNat) && decide (1 ≤ n.minBytes.toNat) &&
    (if h1 : n.a.toNat < tid then
      if h2 : n.a.toNat < nodes.size then nodes[n.a.toNat].opc != opVoid else false
    else false)
  else if n.opc == opMap then
    n.flags == 0 && n.minBytes == 1 && decide (2 ≤ n.b.toNat) &&
    (if hbd : n.a.toNat + 2 ≤ fields.size then
      let ktid := (fields[n.a.toNat]'(by omega)).toNat
      let vtid := (fields[n.a.toNat + 1]'(by omega)).toNat
      if hk1 : ktid < tid then
        if hv1 : vtid < tid then
          if hk2 : ktid < nodes.size then
            if hv2 : vtid < nodes.size then
              nodeIsKeyB nodes[ktid] && (nodes[vtid].opc != opVoid)
            else false
          else false
        else false
      else false
    else false)
  else if n.opc == opUnion then
    n.flags == 0 && n.minBytes == 1 && unionArmsSliceB tags n.a.toNat n.b.toNat tid
  else if n.opc == opStruct then
    n.flags == 0 && decide (1 ≤ n.minBytes.toNat) &&
      structFieldsSliceB fields nodes n.a.toNat n.b.toNat tid
  else false

/-- Check `romNodeWfB` for every node `i ∈ [0 .. n)`. -/
def allRomNodesWfB (nodes : Array RomNode) (tags : Array UInt64) (fields : Array UInt32) :
    Nat → Bool
  | 0 => true
  | k + 1 =>
    (if h : k < nodes.size then romNodeWfB nodes tags fields k nodes[k] else false) &&
      allRomNodesWfB nodes tags fields k

/-- Structural union-arm maximum depth loop parameterized by child depth function. -/
def maxUnionDepthLoop (tags : Array UInt64) (tid off : Nat)
    (getDepth : (t : Nat) → t < tid → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let idx := off + 2 * k + 1
    let d :=
      if hidx : idx < tags.size then
        let armTid := (tags[idx] &&& 0xFFFFFFFF).toNat
        if hlt : armTid < tid then getDepth armTid hlt else 0
      else 0
    max d (maxUnionDepthLoop tags tid off getDepth k)

/-- Structural struct-field maximum depth loop parameterized by child depth function. -/
def maxStructDepthLoop (fields : Array UInt32) (tid off : Nat)
    (getDepth : (t : Nat) → t < tid → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let idx := off + k
    let d :=
      if hidx : idx < fields.size then
        let ftid := fields[idx].toNat
        if hlt : ftid < tid then getDepth ftid hlt else 0
      else 0
    max d (maxStructDepthLoop fields tid off getDepth k)

/-- Recursive structural DAG depth of ROM node `tid` (terminates via child `< tid`). -/
def romNodeDepth (nodes : Array RomNode) (tags : Array UInt64) (fields : Array UInt32)
    (tid : Nat) : Nat :=
  if h : tid < nodes.size then
    let n := nodes[tid]
    if n.opc == opOpt || n.opc == opListVar || n.opc == opListFixed then
      if hlt : n.a.toNat < tid then 1 + romNodeDepth nodes tags fields n.a.toNat else 0
    else if n.opc == opMap then
      if hbd : n.a.toNat + 1 < fields.size then
        let ktid := (fields[n.a.toNat]'(by omega)).toNat
        let vtid := fields[n.a.toNat + 1].toNat
        let dk := if h1 : ktid < tid then romNodeDepth nodes tags fields ktid else 0
        let dv := if h2 : vtid < tid then romNodeDepth nodes tags fields vtid else 0
        1 + max dk dv
      else 0
    else if n.opc == opUnion then
      1 + maxUnionDepthLoop tags tid n.a.toNat
        (fun t _ => romNodeDepth nodes tags fields t) n.b.toNat
    else if n.opc == opStruct then
      1 + maxStructDepthLoop fields tid n.a.toNat
        (fun t _ => romNodeDepth nodes tags fields t) n.b.toNat
    else 0
  else 0
termination_by tid

def maxUnionDepth (nodes : Array RomNode) (tags : Array UInt64) (fields : Array UInt32)
    (tid off k : Nat) : Nat :=
  maxUnionDepthLoop tags tid off (fun t _ => romNodeDepth nodes tags fields t) k

def maxStructDepth (nodes : Array RomNode) (tags : Array UInt64) (fields : Array UInt32)
    (tid off k : Nat) : Nat :=
  maxStructDepthLoop fields tid off (fun t _ => romNodeDepth nodes tags fields t) k

/-- Maximum DAG depth check across nodes `[0 .. k)`. -/
def allRomNodesDepthLeB (nodes : Array RomNode) (tags : Array UInt64) (fields : Array UInt32)
    (lim : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    decide (romNodeDepth nodes tags fields k ≤ lim) &&
      allRomNodesDepthLeB nodes tags fields lim k

/-- Decidable full well-formedness predicate on `BareRom`. -/
def romWfB (r : BareRom) : Bool :=
  decide (0 < r.nodes.size) &&
  decide (r.nodes.size < u32Limit) &&
  decide (r.tags.size < u32Limit) &&
  decide (r.fields.size < u32Limit) &&
  decide (romByteSize r < u32Limit) &&
  allRomNodesWfB r.nodes r.tags r.fields r.nodes.size &&
  allRomNodesDepthLeB r.nodes r.tags r.fields r.maxDepth.toNat r.nodes.size

/-- Propositional ROM well-formedness (`romWfB r = true`). -/
def BareRom.Wf (r : BareRom) : Prop :=
  romWfB r = true

/-! ### `"BAR1"` Wire Encoding & Decoding -/

/-- Encode a 24-byte `"BAR1"` header. -/
def encodeRomHeader (h : RomHeader) : ByteArray :=
  encodeU32 h.magic ++ encodeU32 h.nTypes ++ encodeU32 h.maxDepth ++
    encodeU32 h.nFields ++ encodeU32 h.nTags ++ encodeU32 h.romBytes

/-- Decode a 24-byte `"BAR1"` header starting at byte offset `pos`. -/
def decodeRomHeaderAt (bs : ByteArray) (pos : Nat) : Option (RomHeader × Nat) :=
  match decodeU32At bs pos with
  | some (magic, p1) =>
    match decodeU32At bs p1 with
    | some (nTypes, p2) =>
      match decodeU32At bs p2 with
      | some (maxDepth, p3) =>
        match decodeU32At bs p3 with
        | some (nFields, p4) =>
          match decodeU32At bs p4 with
          | some (nTags, p5) =>
            match decodeU32At bs p5 with
            | some (romBytes, p6) =>
              some ({ magic := magic, nTypes := nTypes, maxDepth := maxDepth,
                      nFields := nFields, nTags := nTags, romBytes := romBytes }, p6)
            | none => none
          | none => none
        | none => none
      | none => none
    | none => none
  | none => none

/-- Encode one 16-byte `RomNode`. -/
def encodeRomNode (n : RomNode) : ByteArray :=
  encodeU8 n.opc ++ encodeU8 n.flags ++ encodeU16 n.minBytes ++ encodeU32 n.a ++ encodeU64 n.b

/-- Decode one 16-byte `RomNode` starting at byte offset `pos`. -/
def decodeRomNodeAt (bs : ByteArray) (pos : Nat) : Option (RomNode × Nat) :=
  match decodeU8At bs pos with
  | some (opc, p1) =>
    match decodeU8At bs p1 with
    | some (flags, p2) =>
      match decodeU16At bs p2 with
      | some (minB, p3) =>
        match decodeU32At bs p3 with
        | some (aVal, p4) =>
          match decodeU64At bs p4 with
          | some (bVal, p5) =>
            some ({ opc := opc, flags := flags, minBytes := minB, a := aVal, b := bVal }, p5)
          | none => none
        | none => none
      | none => none
    | none => none
  | none => none

/-- Encode a homogeneous list of fixed-size records sequentially. -/
def encodeSeq {α : Type} (enc : α → ByteArray) : List α → ByteArray
  | [] => ByteArray.empty
  | x :: xs => enc x ++ encodeSeq enc xs

/-- Decode `n` fixed-size records sequentially using element decoder `dec`. -/
def decodeSeqAt {α : Type} (dec : ByteArray → Nat → Option (α × Nat)) :
    Nat → ByteArray → Nat → Option (List α × Nat)
  | 0, bs, pos => if pos ≤ bs.size then some ([], pos) else none
  | k + 1, bs, pos =>
    match dec bs pos with
    | some (x, mid) =>
      match decodeSeqAt dec k bs mid with
      | some (xs, endPos) => some (x :: xs, endPos)
      | none => none
    | none => none

/-- Serialize a `BareRom` to its exact `"BAR1"` little-endian binary image. -/
def encodeRom (r : BareRom) : ByteArray :=
  encodeRomHeader (romHeaderOf r) ++
  encodeSeq encodeRomNode r.nodes.toList ++
  encodeSeq encodeU64 r.tags.toList ++
  encodeSeq encodeU32 r.fields.toList

/-- Strictly parse and validate a `"BAR1"` ROM container, rejecting bad magic, size
mismatches, cyclic child references, unsorted tag pools, and trailing bytes. -/
def decodeRom (bs : ByteArray) : Option BareRom :=
  match decodeRomHeaderAt bs 0 with
  | some (hdr, pHdr) =>
    let expBytes :=
      24 + 16 * hdr.nTypes.toNat + 8 * hdr.nTags.toNat + 4 * hdr.nFields.toNat
    if hdr.magic != bareRomMagic || hdr.romBytes.toNat != expBytes ||
        bs.size != hdr.romBytes.toNat then none
    else
      match decodeSeqAt decodeRomNodeAt hdr.nTypes.toNat bs pHdr with
      | some (ns, pNodes) =>
        match decodeSeqAt decodeU64At hdr.nTags.toNat bs pNodes with
        | some (ts, pTags) =>
          match decodeSeqAt decodeU32At hdr.nFields.toNat bs pTags with
          | some (fs, pEnd) =>
            if pEnd != bs.size then none else
            let rom : BareRom :=
              { maxDepth := hdr.maxDepth
                nodes := Array.mk ns
                tags := Array.mk ts
                fields := Array.mk fs }
            if romWfB rom then some rom else none
          | none => none
        | none => none
      | none => none
  | none => none

/-! ### ROM Lookup & Type Reconstruction -/

/-- `O(log cnt)` binary search over sorted `u64` tag table `[off + lo .. off + hi)`. -/
def romEnumSearch (tags : Array UInt64) (off : Nat) (target : UInt64)
    (lo hi : Nat) : Bool :=
  if h : lo < hi then
    let mid := lo + (hi - lo) / 2
    if hbd : off + mid < tags.size then
      let v := tags[off + mid]
      if target == v then true
      else if target < v then romEnumSearch tags off target lo mid
      else romEnumSearch tags off target (mid + 1) hi
    else false
  else false
termination_by hi - lo
decreasing_by all_goals omega

/-- `O(log cnt)` sorted tag membership test for an `opEnum` ROM node. -/
def romEnumHasTagB (r : BareRom) (node : RomNode) (tag : UInt64) : Bool :=
  if node.opc == opEnum then romEnumSearch r.tags node.a.toNat tag 0 node.b.toNat else false

/-- `O(log cnt)` sorted arm search for an `opUnion` ROM node. -/
def romUnionSearch (tags : Array UInt64) (off : Nat) (target : UInt64)
    (lo hi : Nat) : Option Nat :=
  if h : lo < hi then
    let mid := lo + (hi - lo) / 2
    if hbd : off + 2 * mid + 1 < tags.size then
      let v := tags[off + 2 * mid]'(by omega)
      if target == v then some (tags[off + 2 * mid + 1] &&& 0xFFFFFFFF).toNat
      else if target < v then romUnionSearch tags off target lo mid
      else romUnionSearch tags off target (mid + 1) hi
    else none
  else none
termination_by hi - lo
decreasing_by all_goals omega

/-- Lookup union payload `tid` for `tag` in an `opUnion` ROM node. -/
def romUnionFindTag? (r : BareRom) (node : RomNode) (tag : UInt64) : Option Nat :=
  if node.opc == opUnion then romUnionSearch r.tags node.a.toNat tag 0 node.b.toNat else none

def collectEnumTags (tags : Array UInt64) (off cnt k : Nat) : List (String × UInt64) :=
  if h : k < cnt then
    if hidx : off + k < tags.size then
      (s!"V{k}", tags[off + k]) :: collectEnumTags tags off cnt (k + 1)
    else []
  else []
termination_by cnt - k

/-- Structural union-arm reconstruction loop parameterized by child type lookup. -/
def collectUnionArmsLoop (tags : Array UInt64) (tid off : Nat)
    (getTy : Nat → Option ResolvedTy) : Nat → Nat → Option (List (UInt64 × ResolvedTy))
  | 0, _ => some []
  | rem + 1, k =>
    if hidx : off + 2 * k + 1 < tags.size then
      let tag := tags[off + 2 * k]'(by omega)
      let armTid := (tags[off + 2 * k + 1] &&& 0xFFFFFFFF).toNat
      if _ : armTid < tid then
        match getTy armTid, collectUnionArmsLoop tags tid off getTy rem (k + 1) with
        | some ty, some rest => some ((tag, ty) :: rest)
        | _, _ => none
      else none
    else none

/-- Structural struct-field reconstruction loop parameterized by child type lookup. -/
def collectStructFieldsLoop (fields : Array UInt32) (tid off : Nat)
    (getTy : Nat → Option ResolvedTy) : Nat → Nat → Option (List (String × ResolvedTy))
  | 0, _ => some []
  | rem + 1, k =>
    if hidx : off + k < fields.size then
      let ftid := fields[off + k].toNat
      if _ : ftid < tid then
        match getTy ftid, collectStructFieldsLoop fields tid off getTy rem (k + 1) with
        | some ty, some rest => some ((s!"f{k}", ty) :: rest)
        | _, _ => none
      else none
    else none

/-- Single-step ROM type reconstruction parameterized by recursive child lookup `getTy`. -/
def romToResolvedTyStep (r : BareRom) (getTy : Nat → Option ResolvedTy) (tid : Nat) :
    Option ResolvedTy :=
  if h : tid < r.nodes.size then
    let n := r.nodes[tid]
    if n.opc == opUint then some .uint
    else if n.opc == opInt then some .int
    else if n.opc == opBool then some .bool
    else if n.opc == opVoid then some .void
    else if n.opc == opStr then some .str
    else if n.opc == opDataVar then some (.data none)
    else if n.opc == opFixed then
      if n.flags == fixedFlagUint then
        if n.b == 1 then some .u8 else if n.b == 2 then some .u16
        else if n.b == 4 then some .u32 else if n.b == 8 then some .u64 else none
      else if n.flags == fixedFlagSint then
        if n.b == 1 then some .i8 else if n.b == 2 then some .i16
        else if n.b == 4 then some .i32 else if n.b == 8 then some .i64 else none
      else if n.flags == fixedFlagFloat then
        if n.b == 4 then some .f32 else if n.b == 8 then some .f64 else none
      else if n.flags == fixedFlagData then some (.data (some n.b)) else none
    else if n.opc == opEnum then
      if n.a.toNat + n.b.toNat ≤ r.tags.size then
        some (.enum (collectEnumTags r.tags n.a.toNat n.b.toNat 0))
      else none
    else if n.opc == opOpt then
      if _ : n.a.toNat < tid then
        (getTy n.a.toNat).map .optional
      else none
    else if n.opc == opListVar then
      if _ : n.a.toNat < tid then
        (getTy n.a.toNat).map fun et => .list et none
      else none
    else if n.opc == opListFixed then
      if _ : n.a.toNat < tid then
        (getTy n.a.toNat).map fun et => .list et (some n.b)
      else none
    else if n.opc == opMap then
      if hbd : n.a.toNat + 1 < r.fields.size then
        let ktid := (r.fields[n.a.toNat]'(by omega)).toNat
        let vtid := r.fields[n.a.toNat + 1].toNat
        if _ : ktid < tid then
          if _ : vtid < tid then
            match getTy ktid, getTy vtid with
            | some kt, some vt => kt.asKeyTy?.map fun k => .map k vt
            | _, _ => none
          else none
        else none
      else none
    else if n.opc == opUnion then
      collectUnionArmsLoop r.tags tid n.a.toNat getTy n.b.toNat 0 |>.map .union
    else if n.opc == opStruct then
      collectStructFieldsLoop r.fields tid n.a.toNat getTy n.b.toNat 0 |>.map .struct
    else none
  else none

/-- Structurally recursive fuel-bounded worker for `romToResolvedTy?` (`tid < fuel`). -/
def romToResolvedTyFuel (r : BareRom) : Nat → Nat → Option ResolvedTy
  | 0, _ => none
  | fuel + 1, tid => romToResolvedTyStep r (romToResolvedTyFuel r fuel) tid

/-- Reconstruct a `ResolvedTy` from a well-ordered ROM node `tid`. -/
def romToResolvedTy? (r : BareRom) (tid : Nat) : Option ResolvedTy :=
  romToResolvedTyFuel r (tid + 1) tid

def collectUnionArms (r : BareRom) (tid off cnt k : Nat) :
    Option (List (UInt64 × ResolvedTy)) :=
  collectUnionArmsLoop r.tags tid off (romToResolvedTy? r) (cnt - k) k

def collectStructFields (r : BareRom) (tid off cnt k : Nat) :
    Option (List (String × ResolvedTy)) :=
  collectStructFieldsLoop r.fields tid off (romToResolvedTy? r) (cnt - k) k

end LeanQbe.T.Frontend.Bare

end

public section

namespace LeanQbe.T.Frontend.Bare

private theorem collectUnionArmsLoop_congr (tags : Array UInt64) (tid off : Nat)
    {g1 g2 : Nat → Option ResolvedTy} (h : ∀ t < tid, g1 t = g2 t) :
    ∀ rem k, collectUnionArmsLoop tags tid off g1 rem k =
      collectUnionArmsLoop tags tid off g2 rem k
  | 0, _ => rfl
  | rem + 1, k => by
    dsimp only [collectUnionArmsLoop]
    by_cases hidx : off + 2 * k + 1 < tags.size
    · simp only [hidx, ↓reduceDIte]
      by_cases hlt : (tags[off + 2 * k + 1] &&& 0xFFFFFFFF).toNat < tid
      · simp only [hlt, ↓reduceDIte, h _ hlt, collectUnionArmsLoop_congr tags tid off h rem (k + 1)]
      · simp only [hlt, ↓reduceDIte]
    · simp only [hidx, ↓reduceDIte]

private theorem collectStructFieldsLoop_congr (fields : Array UInt32) (tid off : Nat)
    {g1 g2 : Nat → Option ResolvedTy} (h : ∀ t < tid, g1 t = g2 t) :
    ∀ rem k, collectStructFieldsLoop fields tid off g1 rem k =
      collectStructFieldsLoop fields tid off g2 rem k
  | 0, _ => rfl
  | rem + 1, k => by
    dsimp only [collectStructFieldsLoop]
    by_cases hidx : off + k < fields.size
    · simp only [hidx, ↓reduceDIte]
      by_cases hlt : fields[off + k].toNat < tid
      · simp only [hlt, ↓reduceDIte, h _ hlt,
          collectStructFieldsLoop_congr fields tid off h rem (k + 1)]
      · simp only [hlt, ↓reduceDIte]
    · simp only [hidx, ↓reduceDIte]

private theorem romToResolvedTyStep_congr (r : BareRom) (tid : Nat)
    {g1 g2 : Nat → Option ResolvedTy} (h : ∀ t < tid, g1 t = g2 t) :
    romToResolvedTyStep r g1 tid = romToResolvedTyStep r g2 tid := by
  dsimp only [romToResolvedTyStep]
  by_cases htid : tid < r.nodes.size
  · simp only [htid, ↓reduceDIte]
    by_cases h0 : r.nodes[tid].opc == opUint; · simp only [h0, ↓reduceIte]
    simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : r.nodes[tid].opc == opInt; · simp only [h1, ↓reduceIte]
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : r.nodes[tid].opc == opBool; · simp only [h2, ↓reduceIte]
    simp only [h2, Bool.false_eq_true, ↓reduceIte]
    by_cases h3 : r.nodes[tid].opc == opVoid; · simp only [h3, ↓reduceIte]
    simp only [h3, Bool.false_eq_true, ↓reduceIte]
    by_cases h4 : r.nodes[tid].opc == opStr; · simp only [h4, ↓reduceIte]
    simp only [h4, Bool.false_eq_true, ↓reduceIte]
    by_cases h5 : r.nodes[tid].opc == opDataVar; · simp only [h5, ↓reduceIte]
    simp only [h5, Bool.false_eq_true, ↓reduceIte]
    by_cases h6 : r.nodes[tid].opc == opFixed; · simp only [h6, ↓reduceIte]
    simp only [h6, Bool.false_eq_true, ↓reduceIte]
    by_cases h7 : r.nodes[tid].opc == opEnum; · simp only [h7, ↓reduceIte]
    simp only [h7, Bool.false_eq_true, ↓reduceIte]
    by_cases h8 : r.nodes[tid].opc == opOpt
    · simp only [h8, ↓reduceIte]
      by_cases hlt : r.nodes[tid].a.toNat < tid
      · simp only [hlt, ↓reduceDIte, h _ hlt]
      · simp only [hlt, ↓reduceDIte]
    simp only [h8, Bool.false_eq_true, ↓reduceIte]
    by_cases h9 : r.nodes[tid].opc == opListVar
    · simp only [h9, ↓reduceIte]
      by_cases hlt : r.nodes[tid].a.toNat < tid
      · simp only [hlt, ↓reduceDIte, h _ hlt]
      · simp only [hlt, ↓reduceDIte]
    simp only [h9, Bool.false_eq_true, ↓reduceIte]
    by_cases h10 : r.nodes[tid].opc == opListFixed
    · simp only [h10, ↓reduceIte]
      by_cases hlt : r.nodes[tid].a.toNat < tid
      · simp only [hlt, ↓reduceDIte, h _ hlt]
      · simp only [hlt, ↓reduceDIte]
    simp only [h10, Bool.false_eq_true, ↓reduceIte]
    by_cases h11 : r.nodes[tid].opc == opMap
    · simp only [h11, ↓reduceIte]
      by_cases hbd : r.nodes[tid].a.toNat + 1 < r.fields.size
      · simp only [hbd, ↓reduceDIte]
        by_cases hk : (r.fields[r.nodes[tid].a.toNat]'(by omega)).toNat < tid
        · simp only [hk, ↓reduceDIte]
          by_cases hv : r.fields[r.nodes[tid].a.toNat + 1].toNat < tid
          · simp only [hv, ↓reduceDIte, h _ hk, h _ hv]
          · simp only [hv, ↓reduceDIte]
        · simp only [hk, ↓reduceDIte]
      · simp only [hbd, ↓reduceDIte]
    simp only [h11, Bool.false_eq_true, ↓reduceIte]
    by_cases h12 : r.nodes[tid].opc == opUnion
    · simp only [h12, ↓reduceIte]
      rw [collectUnionArmsLoop_congr r.tags tid _ h]
    simp only [h12, Bool.false_eq_true, ↓reduceIte]
    by_cases h13 : r.nodes[tid].opc == opStruct
    · simp only [h13, ↓reduceIte]
      rw [collectStructFieldsLoop_congr r.fields tid _ h]
    simp only [h13, Bool.false_eq_true, ↓reduceIte]
  · simp only [htid, ↓reduceDIte]

private theorem romToResolvedTyFuel_eq_of_lt (r : BareRom) :
    ∀ (fuel₁ fuel₂ tid : Nat), tid < fuel₁ → tid < fuel₂ →
      romToResolvedTyFuel r fuel₁ tid = romToResolvedTyFuel r fuel₂ tid
  | 0, _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _, 0, _, _, h2 => absurd h2 (Nat.not_lt_zero _)
  | fuel₁ + 1, fuel₂ + 1, tid, h1, h2 =>
    romToResolvedTyStep_congr r tid fun t ht =>
      romToResolvedTyFuel_eq_of_lt r fuel₁ fuel₂ t (Nat.lt_of_lt_of_le ht (Nat.lt_succ_iff.mp h1))
        (Nat.lt_of_lt_of_le ht (Nat.lt_succ_iff.mp h2))

/-- One-step unfolding equation for `romToResolvedTy?` (replacing WF `.eq_def`). -/
theorem romToResolvedTy?_unfold (r : BareRom) (tid : Nat) :
    romToResolvedTy? r tid =
      if h : tid < r.nodes.size then
        let n := r.nodes[tid]
        if n.opc == opUint then some .uint
        else if n.opc == opInt then some .int
        else if n.opc == opBool then some .bool
        else if n.opc == opVoid then some .void
        else if n.opc == opStr then some .str
        else if n.opc == opDataVar then some (.data none)
        else if n.opc == opFixed then
          if n.flags == fixedFlagUint then
            if n.b == 1 then some .u8 else if n.b == 2 then some .u16
            else if n.b == 4 then some .u32 else if n.b == 8 then some .u64 else none
          else if n.flags == fixedFlagSint then
            if n.b == 1 then some .i8 else if n.b == 2 then some .i16
            else if n.b == 4 then some .i32 else if n.b == 8 then some .i64 else none
          else if n.flags == fixedFlagFloat then
            if n.b == 4 then some .f32 else if n.b == 8 then some .f64 else none
          else if n.flags == fixedFlagData then some (.data (some n.b)) else none
        else if n.opc == opEnum then
          if n.a.toNat + n.b.toNat ≤ r.tags.size then
            some (.enum (collectEnumTags r.tags n.a.toNat n.b.toNat 0))
          else none
        else if n.opc == opOpt then
          if _ : n.a.toNat < tid then
            (romToResolvedTy? r n.a.toNat).map .optional
          else none
        else if n.opc == opListVar then
          if _ : n.a.toNat < tid then
            (romToResolvedTy? r n.a.toNat).map fun et => .list et none
          else none
        else if n.opc == opListFixed then
          if _ : n.a.toNat < tid then
            (romToResolvedTy? r n.a.toNat).map fun et => .list et (some n.b)
          else none
        else if n.opc == opMap then
          if hbd : n.a.toNat + 1 < r.fields.size then
            let ktid := (r.fields[n.a.toNat]'(by omega)).toNat
            let vtid := r.fields[n.a.toNat + 1].toNat
            if _ : ktid < tid then
              if _ : vtid < tid then
                match romToResolvedTy? r ktid, romToResolvedTy? r vtid with
                | some kt, some vt => kt.asKeyTy?.map fun k => .map k vt
                | _, _ => none
              else none
            else none
          else none
        else if n.opc == opUnion then
          collectUnionArms r tid n.a.toNat n.b.toNat 0 |>.map .union
        else if n.opc == opStruct then
          collectStructFields r tid n.a.toNat n.b.toNat 0 |>.map .struct
        else none
      else none := by
  have hstep := romToResolvedTyStep_congr r tid (g1 := romToResolvedTyFuel r tid)
    (g2 := romToResolvedTy? r)
    fun t ht => romToResolvedTyFuel_eq_of_lt r tid (t + 1) t ht (Nat.lt_succ_self t)
  exact hstep

/-- One-step unfolding equation for `collectUnionArms` (replacing WF `.eq_def`). -/
theorem collectUnionArms_unfold (r : BareRom) (tid off cnt k : Nat) :
    collectUnionArms r tid off cnt k =
      if _ : k < cnt then
        if hidx : off + 2 * k + 1 < r.tags.size then
          let tag := r.tags[off + 2 * k]'(by omega)
          let armTid := (r.tags[off + 2 * k + 1] &&& 0xFFFFFFFF).toNat
          if _ : armTid < tid then
            match romToResolvedTy? r armTid, collectUnionArms r tid off cnt (k + 1) with
            | some ty, some rest => some ((tag, ty) :: rest)
            | _, _ => none
          else none
        else none
      else some [] := by
  unfold collectUnionArms
  by_cases hk : k < cnt
  · have hsub : cnt - k = (cnt - (k + 1)) + 1 := by omega
    rw [hsub]; simp only [hk, ↓reduceDIte, collectUnionArmsLoop]
  · have hsub : cnt - k = 0 := by omega
    rw [hsub]; simp only [hk, ↓reduceDIte, collectUnionArmsLoop]

/-- One-step unfolding equation for `collectStructFields` (replacing WF `.eq_def`). -/
theorem collectStructFields_unfold (r : BareRom) (tid off cnt k : Nat) :
    collectStructFields r tid off cnt k =
      if _ : k < cnt then
        if hidx : off + k < r.fields.size then
          let ftid := r.fields[off + k].toNat
          if _ : ftid < tid then
            match romToResolvedTy? r ftid, collectStructFields r tid off cnt (k + 1) with
            | some ty, some rest => some ((s!"f{k}", ty) :: rest)
            | _, _ => none
          else none
        else none
      else some [] := by
  unfold collectStructFields
  by_cases hk : k < cnt
  · have hsub : cnt - k = (cnt - (k + 1)) + 1 := by omega
    rw [hsub]; simp only [hk, ↓reduceDIte, collectStructFieldsLoop]
  · have hsub : cnt - k = 0 := by omega
    rw [hsub]; simp only [hk, ↓reduceDIte, collectStructFieldsLoop]

end LeanQbe.T.Frontend.Bare

end

/-! ### Schema & Type Compilation to `"BAR1"` ROM -/

public section

namespace LeanQbe.T.Frontend.Bare

private def satU64 (n : Nat) : UInt64 :=
  UInt64.ofNat (min n (u64Limit - 1))

private def insertSortedU64 (x : UInt64) : List UInt64 → List UInt64
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else y :: insertSortedU64 x ys

def sortU64List : List UInt64 → List UInt64
  | [] => []
  | x :: xs => insertSortedU64 x (sortU64List xs)

private def insertSortedArm (p : UInt64 × Nat) : List (UInt64 × Nat) → List (UInt64 × Nat)
  | [] => [p]
  | q :: qs => if p.1 < q.1 then p :: q :: qs else q :: insertSortedArm p qs

private def sortUnionArms : List (UInt64 × Nat) → List (UInt64 × Nat)
  | [] => []
  | p :: ps => insertSortedArm p (sortUnionArms ps)

/-- Embed a `KeyTy` into `NormTy`. -/
private def KeyTy.toNormTy : KeyTy → NormTy
  | .uint => .uint
  | .int => .int
  | .u8 => .u8
  | .u16 => .u16
  | .u32 => .u32
  | .u64 => .u64
  | .i8 => .i8
  | .i16 => .i16
  | .i32 => .i32
  | .i64 => .i64
  | .bool => .bool
  | .str => .str
  | .enum vs => .enum vs

/-- Embed a `ResolvedTy` into `NormTy` for unified ROM emission. -/
private def ResolvedTy.toNormTy : ResolvedTy → NormTy
  | .uint => .uint
  | .int => .int
  | .u8 => .u8
  | .u16 => .u16
  | .u32 => .u32
  | .u64 => .u64
  | .i8 => .i8
  | .i16 => .i16
  | .i32 => .i32
  | .i64 => .i64
  | .f32 => .f32
  | .f64 => .f64
  | .bool => .bool
  | .str => .str
  | .data len? => .data len?
  | .void => .void
  | .enum vs => .enum vs
  | .optional inner => .optional inner.toNormTy
  | .list elem len? => .list elem.toNormTy len?
  | .map key val => .map key.toNormTy val.toNormTy
  | .union arms => .union (mapArms arms)
  | .struct fields => .struct (mapFields fields)
where
  mapArms : List (UInt64 × ResolvedTy) → List (UInt64 × NormTy)
    | [] => []
    | (t, ty) :: rest => (t, ty.toNormTy) :: mapArms rest
  mapFields : List (String × ResolvedTy) → List (String × NormTy)
    | [] => []
    | (nm, ty) :: rest => (nm, ty.toNormTy) :: mapFields rest

/-- Incremental builder state for flat `"BAR1"` ROM emission. -/
private structure RomBuild where
  nodes : Array RomNode := #[]
  tags : Array UInt64 := #[]
  fields : Array UInt32 := #[]
  maxDepth : Nat := 0
  deriving DecidableEq, Repr, Inhabited

private def emitRomNode (st : RomBuild) (n : RomNode) (depth : Nat) :
    Except RomError (Nat × RomBuild) :=
  let tid := st.nodes.size
  if tid + 1 < u32Limit then
    .ok (tid, { st with nodes := st.nodes.push n, maxDepth := max st.maxDepth depth })
  else .error { detail := "ROM node table exceeds UInt32 limit" }

private def appendRomTags (st : RomBuild) (ts : List UInt64) : Except RomError (Nat × RomBuild) :=
  let off := st.tags.size
  if off + ts.length < u32Limit then
    .ok (off, { st with tags := st.tags ++ Array.mk ts })
  else .error { detail := "ROM TAGS pool exceeds UInt32 limit" }

private def appendRomFields (st : RomBuild) (fs : List UInt32) : Except RomError (Nat × RomBuild) :=
  let off := st.fields.size
  if off + fs.length < u32Limit then
    .ok (off, { st with fields := st.fields ++ Array.mk fs })
  else .error { detail := "ROM FIELDS pool exceeds UInt32 limit" }

private def unionPairsToTags : List (UInt64 × Nat) → List UInt64
  | [] => []
  | (tag, tid) :: rest => tag :: UInt64.ofNat tid :: unionPairsToTags rest

private def natListToU32 : List Nat → Except RomError (List UInt32)
  | [] => .ok []
  | x :: xs =>
    if x < u32Limit then do
      let rest ← natListToU32 xs
      .ok (UInt32.ofNat x :: rest)
    else .error { detail := "child tid exceeds UInt32 limit" }

mutual
  /-- DAG-sharing post-order compiler for `NormTy` against previously compiled `declTids`. -/
  private def compileNormAux (declTids : Array Nat) (nt : NormTy) (st : RomBuild) :
      Except RomError (Nat × RomBuild) :=
    match nt with
    | .userRef refName idx =>
      if h : idx < declTids.size then
        let tid := declTids[idx]
        if tid < st.nodes.size then .ok (tid, st)
        else .error { detail := s!"internal userRef tid out of range for '{refName}'" }
      else .error { detail := s!"internal userRef index out of range for '{refName}'" }
    | .uint => emitRomNode st ⟨opUint, 0, 1, 0, 0⟩ 0
    | .int => emitRomNode st ⟨opInt, 0, 1, 0, 0⟩ 0
    | .u8 => emitRomNode st ⟨opFixed, fixedFlagUint, 1, 0, 1⟩ 0
    | .u16 => emitRomNode st ⟨opFixed, fixedFlagUint, 2, 0, 2⟩ 0
    | .u32 => emitRomNode st ⟨opFixed, fixedFlagUint, 4, 0, 4⟩ 0
    | .u64 => emitRomNode st ⟨opFixed, fixedFlagUint, 8, 0, 8⟩ 0
    | .i8 => emitRomNode st ⟨opFixed, fixedFlagSint, 1, 0, 1⟩ 0
    | .i16 => emitRomNode st ⟨opFixed, fixedFlagSint, 2, 0, 2⟩ 0
    | .i32 => emitRomNode st ⟨opFixed, fixedFlagSint, 4, 0, 4⟩ 0
    | .i64 => emitRomNode st ⟨opFixed, fixedFlagSint, 8, 0, 8⟩ 0
    | .f32 => emitRomNode st ⟨opFixed, fixedFlagFloat, 4, 0, 4⟩ 0
    | .f64 => emitRomNode st ⟨opFixed, fixedFlagFloat, 8, 0, 8⟩ 0
    | .bool => emitRomNode st ⟨opBool, 0, 1, 0, 0⟩ 0
    | .void => emitRomNode st ⟨opVoid, 0, 0, 0, 0⟩ 0
    | .str => emitRomNode st ⟨opStr, 0, 1, 0, 0⟩ 0
    | .data none => emitRomNode st ⟨opDataVar, 0, 1, 0, 0⟩ 0
    | .data (some n) =>
      if n == 0 then .error { detail := "data[N] requires N >= 1" }
      else emitRomNode st ⟨opFixed, fixedFlagData, satU16 n.toNat, 0, n⟩ 0
    | .enum vs =>
      if vs.isEmpty then .error { detail := "enum MUST have at least one value" }
      else
        let rawTags := vs.map Prod.snd
        if !hasNoDupsB rawTags then .error { detail := "duplicate enum tag" }
        else do
          let sorted := sortU64List rawTags
          let (off, st1) ← appendRomTags st sorted
          emitRomNode st1 ⟨opEnum, 0, 1, UInt32.ofNat off, UInt64.ofNat sorted.length⟩ 0
    | .optional inner => do
      let (inTid, st1) ← compileNormAux declTids inner st
      let d := 1 + romNodeDepth st1.nodes st1.tags st1.fields inTid
      emitRomNode st1 ⟨opOpt, 0, 1, UInt32.ofNat inTid, 0⟩ d
    | .list elem len? => do
      let (elTid, st1) ← compileNormAux declTids elem st
      let d := 1 + romNodeDepth st1.nodes st1.tags st1.fields elTid
      match len? with
      | none =>
        let elMin :=
          if h : elTid < st1.nodes.size then satU64 (max 1 st1.nodes[elTid].minBytes.toNat)
          else 1
        emitRomNode st1 ⟨opListVar, 0, 1, UInt32.ofNat elTid, elMin⟩ d
      | some n =>
        if n == 0 then .error { detail := "list<T>[N] requires N >= 1" }
        else
          let elMin :=
            if h : elTid < st1.nodes.size then max 1 st1.nodes[elTid].minBytes.toNat else 1
          let totMin := satU16 (max 1 (elMin * n.toNat))
          emitRomNode st1 ⟨opListFixed, 0, totMin, UInt32.ofNat elTid, n⟩ d
    | .map key val => do
      let (ktid, st1) ← compileNormAux declTids key st
      let (vtid, st2) ← compileNormAux declTids val st1
      let fs ← natListToU32 [ktid, vtid]
      let (off, st3) ← appendRomFields st2 fs
      let kmin :=
        if h : ktid < st3.nodes.size then max 1 st3.nodes[ktid].minBytes.toNat else 1
      let vmin :=
        if h : vtid < st3.nodes.size then max 1 st3.nodes[vtid].minBytes.toNat else 1
      let dk := romNodeDepth st3.nodes st3.tags st3.fields ktid
      let dv := romNodeDepth st3.nodes st3.tags st3.fields vtid
      emitRomNode st3 ⟨opMap, 0, 1, UInt32.ofNat off, satU64 (max 2 (kmin + vmin))⟩
        (1 + max dk dv)
    | .union arms => do
      let (pairs, st1) ← compileNormUnionArms declTids arms st
      let sorted := sortUnionArms pairs
      let (off, st2) ← appendRomTags st1 (unionPairsToTags sorted)
      let md := sorted.foldl
        (fun acc p => max acc (romNodeDepth st2.nodes st2.tags st2.fields p.2)) 0
      emitRomNode st2 ⟨opUnion, 0, 1, UInt32.ofNat off, UInt64.ofNat sorted.length⟩ (1 + md)
    | .struct fields => do
      let (ftids, st1) ← compileNormStructFields declTids fields st
      let fs ← natListToU32 ftids
      let (off, st2) ← appendRomFields st1 fs
      let totSum := ftids.foldl
        (fun acc ftid =>
          acc + (if h : ftid < st2.nodes.size then st2.nodes[ftid].minBytes.toNat else 1)) 0
      let md := ftids.foldl
        (fun acc ftid => max acc (romNodeDepth st2.nodes st2.tags st2.fields ftid)) 0
      emitRomNode st2 ⟨opStruct, 0, satU16 (max 1 totSum), UInt32.ofNat off,
        UInt64.ofNat fs.length⟩ (1 + md)
  termination_by structural nt

  private def compileNormUnionArms (declTids : Array Nat) (arms : List (UInt64 × NormTy))
      (st : RomBuild) : Except RomError (List (UInt64 × Nat) × RomBuild) :=
    match arms with
    | [] => .ok ([], st)
    | (tag, ty) :: rest => do
      let (armTid, st1) ← compileNormAux declTids ty st
      let (tail, st2) ← compileNormUnionArms declTids rest st1
      .ok ((tag, armTid) :: tail, st2)
  termination_by structural arms

  private def compileNormStructFields (declTids : Array Nat)
      (fs : List (String × NormTy)) (st : RomBuild) : Except RomError (List Nat × RomBuild) :=
    match fs with
    | [] => .ok ([], st)
    | (_, ft) :: rest => do
      let (ftid, st1) ← compileNormAux declTids ft st
      let (tail, st2) ← compileNormStructFields declTids rest st1
      .ok (ftid :: tail, st2)
  termination_by structural fs
end

private def finalizeRomBuild (st : RomBuild) : Except RomError BareRom :=
  if st.maxDepth < u32Limit then
    let rom : BareRom :=
      { maxDepth := UInt32.ofNat st.maxDepth
        nodes := st.nodes
        tags := st.tags
        fields := st.fields }
    if romWfB rom then .ok rom
    else .error { detail := "internal ROM invariant violation" }
  else .error { detail := "ROM maxDepth exceeds UInt32 limit" }

/-- Compile a standalone `ResolvedTy` into a validated `"BAR1"` ROM and its root `tid`. -/
def compileResolvedTy (t : ResolvedTy) : Except RomError (BareRom × Nat) := do
  let (rootTid, st) ← compileNormAux #[] t.toNormTy {}
  let rom ← finalizeRomBuild st
  .ok (rom, rootTid)

private def compileDeclsAux :
    List ResolvedDecl → Array Nat → RomBuild → Except RomError (List (String × Nat) × RomBuild)
  | [], _, st => .ok ([], st)
  | d :: ds, declTids, st => do
    let (tid, st1) ← compileNormAux declTids d.normTy st
    let (rest, st2) ← compileDeclsAux ds (declTids.push tid) st1
    .ok ((d.name, tid) :: rest, st2)

/-- Compile a full validated `ResolvedSchema` into a DAG-shared `"BAR1"` ROM. -/
def compileSchema (rs : ResolvedSchema) : Except RomError CompiledSchema := do
  let (pairs, st) ← compileDeclsAux rs.decls #[] {}
  let rom ← finalizeRomBuild st
  .ok { rom := rom, declTids := pairs }

end LeanQbe.T.Frontend.Bare

end

/-! ## Binary ROM Bijection, Canonicality & Topological Invariants (`<= std3`) -/

public section

namespace LeanQbe.T.Frontend.Bare

private theorem ba_split2_rom (bs0 x y bs1 : ByteArray) :
    bs0 ++ (x ++ y) ++ bs1 = bs0 ++ x ++ (y ++ bs1) := by simp only [ByteArray.append_assoc]

private theorem ba_split2_rom' (bs0 x y bs1 : ByteArray) :
    bs0 ++ x ++ (y ++ bs1) = (bs0 ++ x) ++ y ++ bs1 := by simp only [ByteArray.append_assoc]

private theorem encodeU8_sz (x : UInt8) : (encodeU8 x).size = 1 := by
  rw [encodeU8, encodeFixedLE_size]

private theorem encodeU16_sz (x : UInt16) : (encodeU16 x).size = 2 := by
  rw [encodeU16, encodeFixedLE_size]

private theorem encodeU32_sz (x : UInt32) : (encodeU32 x).size = 4 := by
  rw [encodeU32, encodeFixedLE_size]

private theorem encodeU64_sz (x : UInt64) : (encodeU64 x).size = 8 := by
  rw [encodeU64, encodeFixedLE_size]

private theorem u32_toNat_of_lt {n : Nat} (h : n < u32Limit) : (UInt32.ofNat n).toNat = n := by
  rw [UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

private theorem decodeU8At_exact (x : UInt8) (bs0 bs1 : ByteArray) :
    decodeU8At (bs0 ++ encodeU8 x ++ bs1) bs0.size = some (x, bs0.size + 1) :=
  decodeU8At_encodeU8_append x bs0 bs1

private theorem decodeU16At_exact (x : UInt16) (bs0 bs1 : ByteArray) :
    decodeU16At (bs0 ++ encodeU16 x ++ bs1) bs0.size = some (x, bs0.size + 2) :=
  decodeU16At_encodeU16_append x bs0 bs1

private theorem decodeU32At_exact (x : UInt32) (bs0 bs1 : ByteArray) :
    decodeU32At (bs0 ++ encodeU32 x ++ bs1) bs0.size = some (x, bs0.size + 4) :=
  decodeU32At_encodeU32_append x bs0 bs1

private theorem decodeU64At_exact (x : UInt64) (bs0 bs1 : ByteArray) :
    decodeU64At (bs0 ++ encodeU64 x ++ bs1) bs0.size = some (x, bs0.size + 8) :=
  decodeU64At_encodeU64_append x bs0 bs1

theorem encodeRomHeader_size (h : RomHeader) : (encodeRomHeader h).size = 24 := by
  simp only [encodeRomHeader, ByteArray.size_append, encodeU32_sz]

theorem decodeRomHeaderAt_encode_append (hdr : RomHeader) (bs0 bs1 : ByteArray) :
    decodeRomHeaderAt (bs0 ++ encodeRomHeader hdr ++ bs1) bs0.size = some (hdr, bs0.size + 24) := by
  rcases hdr with ⟨m, nt, md, nf, ng, rb⟩
  unfold decodeRomHeaderAt encodeRomHeader; dsimp only
  have h1 := decodeU32At_exact m bs0
    (encodeU32 nt ++ encodeU32 md ++ encodeU32 nf ++ encodeU32 ng ++ encodeU32 rb ++ bs1)
  have h2 := decodeU32At_exact nt (bs0 ++ encodeU32 m)
    (encodeU32 md ++ encodeU32 nf ++ encodeU32 ng ++ encodeU32 rb ++ bs1)
  have h3 := decodeU32At_exact md (bs0 ++ encodeU32 m ++ encodeU32 nt)
    (encodeU32 nf ++ encodeU32 ng ++ encodeU32 rb ++ bs1)
  have h4 := decodeU32At_exact nf (bs0 ++ encodeU32 m ++ encodeU32 nt ++ encodeU32 md)
    (encodeU32 ng ++ encodeU32 rb ++ bs1)
  have h5 := decodeU32At_exact ng
    (bs0 ++ encodeU32 m ++ encodeU32 nt ++ encodeU32 md ++ encodeU32 nf) (encodeU32 rb ++ bs1)
  have h6 := decodeU32At_exact rb
    (bs0 ++ encodeU32 m ++ encodeU32 nt ++ encodeU32 md ++ encodeU32 nf ++ encodeU32 ng) bs1
  simp only [ByteArray.size_append, encodeU32_sz] at h2 h3 h4 h5 h6
  simp only [ByteArray.append_assoc] at h1 h2 h3 h4 h5 h6 ⊢
  rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]; dsimp only
  rw [h4]; dsimp only; rw [h5]; dsimp only; rw [h6]

theorem encodeRomHeader_of_decodeRomHeaderAt {bs : ByteArray} {pos endPos : Nat}
    {hdr : RomHeader} (h : decodeRomHeaderAt bs pos = some (hdr, endPos)) :
    endPos = pos + 24 ∧ endPos ≤ bs.size ∧ bs.extract pos endPos = encodeRomHeader hdr := by
  unfold decodeRomHeaderAt at h; peel_opt h
  simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
  rcases encodeU32_of_decodeU32At (pos := pos) (by assumption) with ⟨rfl, _, ex1⟩
  rcases encodeU32_of_decodeU32At (pos := pos + 4) (by assumption) with ⟨rfl, _, ex2⟩
  rcases encodeU32_of_decodeU32At (pos := pos + 8) (by assumption) with ⟨rfl, _, ex3⟩
  rcases encodeU32_of_decodeU32At (pos := pos + 12) (by assumption) with ⟨rfl, _, ex4⟩
  rcases encodeU32_of_decodeU32At (pos := pos + 16) (by assumption) with ⟨rfl, _, ex5⟩
  rcases encodeU32_of_decodeU32At (pos := pos + 20) (by assumption) with ⟨rfl, hle, ex6⟩
  refine ⟨rfl, hle, ?_⟩
  rw [ByteArray.extract_eq_extract_append_extract (pos + 20) (Nat.le_add_right pos 20)
      (Nat.le_add_right _ 4),
    ByteArray.extract_eq_extract_append_extract (pos + 16) (Nat.le_add_right pos 16)
      (Nat.add_le_add_left (by decide) pos),
    ByteArray.extract_eq_extract_append_extract (pos + 12) (Nat.le_add_right pos 12)
      (Nat.add_le_add_left (by decide) pos),
    ByteArray.extract_eq_extract_append_extract (pos + 8) (Nat.le_add_right pos 8)
      (Nat.add_le_add_left (by decide) pos),
    ByteArray.extract_eq_extract_append_extract (pos + 4) (Nat.le_add_right pos 4)
      (Nat.add_le_add_left (by decide) pos),
    ex1, ex2, ex3, ex4, ex5, ex6]; rfl

theorem encodeRomNode_size (n : RomNode) : (encodeRomNode n).size = 16 := by
  simp only [encodeRomNode, ByteArray.size_append, encodeU8_sz, encodeU16_sz, encodeU32_sz,
    encodeU64_sz]

theorem decodeRomNodeAt_encode_append (n : RomNode) (bs0 bs1 : ByteArray) :
    decodeRomNodeAt (bs0 ++ encodeRomNode n ++ bs1) bs0.size = some (n, bs0.size + 16) := by
  rcases n with ⟨opc, flags, minB, a, b⟩
  unfold decodeRomNodeAt encodeRomNode; dsimp only
  have h1 := decodeU8At_exact opc bs0
    (encodeU8 flags ++ encodeU16 minB ++ encodeU32 a ++ encodeU64 b ++ bs1)
  have h2 := decodeU8At_exact flags (bs0 ++ encodeU8 opc)
    (encodeU16 minB ++ encodeU32 a ++ encodeU64 b ++ bs1)
  have h3 := decodeU16At_exact minB (bs0 ++ encodeU8 opc ++ encodeU8 flags)
    (encodeU32 a ++ encodeU64 b ++ bs1)
  have h4 := decodeU32At_exact a (bs0 ++ encodeU8 opc ++ encodeU8 flags ++ encodeU16 minB)
    (encodeU64 b ++ bs1)
  have h5 := decodeU64At_exact b
    (bs0 ++ encodeU8 opc ++ encodeU8 flags ++ encodeU16 minB ++ encodeU32 a) bs1
  simp only [ByteArray.size_append, encodeU8_sz, encodeU16_sz, encodeU32_sz] at h2 h3 h4 h5
  simp only [ByteArray.append_assoc] at h1 h2 h3 h4 h5 ⊢
  rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]; dsimp only
  rw [h4]; dsimp only; rw [h5]

theorem encodeRomNode_of_decodeRomNodeAt {bs : ByteArray} {pos endPos : Nat} {n : RomNode}
    (h : decodeRomNodeAt bs pos = some (n, endPos)) :
    endPos = pos + 16 ∧ endPos ≤ bs.size ∧ bs.extract pos endPos = encodeRomNode n := by
  unfold decodeRomNodeAt at h; peel_opt h
  simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
  rcases encodeU8_of_decodeU8At (pos := pos) (by assumption) with ⟨rfl, _, ex1⟩
  rcases encodeU8_of_decodeU8At (pos := pos + 1) (by assumption) with ⟨rfl, _, ex2⟩
  rcases encodeU16_of_decodeU16At (pos := pos + 2) (by assumption) with ⟨rfl, _, ex3⟩
  rcases encodeU32_of_decodeU32At (pos := pos + 4) (by assumption) with ⟨rfl, _, ex4⟩
  rcases encodeU64_of_decodeU64At (pos := pos + 8) (by assumption) with ⟨rfl, hle, ex5⟩
  refine ⟨rfl, hle, ?_⟩
  rw [ByteArray.extract_eq_extract_append_extract (pos + 8) (Nat.le_add_right pos 8)
      (Nat.le_add_right _ 8),
    ByteArray.extract_eq_extract_append_extract (pos + 4) (Nat.le_add_right pos 4)
      (Nat.add_le_add_left (by decide) pos),
    ByteArray.extract_eq_extract_append_extract (pos + 2) (Nat.le_add_right pos 2)
      (Nat.add_le_add_left (by decide) pos),
    ByteArray.extract_eq_extract_append_extract (pos + 1) (Nat.le_add_right pos 1)
      (Nat.add_le_add_left (by decide) pos),
    ex1, ex2, ex3, ex4, ex5]; rfl

theorem encodeSeq_size {α : Type} (w : Nat) (enc : α → ByteArray) (hw : ∀ x, (enc x).size = w) :
    ∀ xs : List α, (encodeSeq enc xs).size = w * xs.length
  | [] => rfl
  | x :: xs => by
    simp only [encodeSeq, ByteArray.size_append, List.length_cons, hw x,
      encodeSeq_size w enc hw xs, Nat.mul_add, Nat.mul_one, Nat.add_comm]

private theorem decodeSeqAt_encode_append {α : Type} (w : Nat) (enc : α → ByteArray)
    (dec : ByteArray → Nat → Option (α × Nat)) (hw : ∀ x, (enc x).size = w)
    (hrt : ∀ x bs0 bs1, dec (bs0 ++ enc x ++ bs1) bs0.size = some (x, bs0.size + w)) :
    ∀ (xs : List α) (bs0 bs1 : ByteArray),
      decodeSeqAt dec xs.length (bs0 ++ encodeSeq enc xs ++ bs1) bs0.size =
        some (xs, bs0.size + w * xs.length)
  | [], bs0, bs1 => by
    have hle : bs0.size ≤ (bs0 ++ ByteArray.empty ++ bs1).size := by
      simp only [ByteArray.size_append]; omega
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, encodeSeq, decodeSeqAt,
      hle, ↓reduceIte]
  | x :: xs, bs0, bs1 => by
    have hx := hrt x bs0 (encodeSeq enc xs ++ bs1)
    have hxs := decodeSeqAt_encode_append w enc dec hw hrt xs (bs0 ++ enc x) bs1
    rw [ByteArray.size_append, hw x, ← ba_split2_rom' bs0 (enc x) (encodeSeq enc xs) bs1]
      at hxs
    unfold decodeSeqAt; simp only [List.length_cons, encodeSeq]
    rw [ba_split2_rom, hx]; dsimp only; rw [hxs]
    simp only [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Option.some.injEq, Prod.mk.injEq,
      true_and]
    rw [Nat.add_comm w]

theorem encodeSeq_of_decodeSeqAt {α : Type} (w : Nat) (enc : α → ByteArray)
    (dec : ByteArray → Nat → Option (α × Nat))
    (hcan : ∀ bs pos x e, dec bs pos = some (x, e) →
      e = pos + w ∧ e ≤ bs.size ∧ bs.extract pos e = enc x) :
    ∀ (k : Nat) (bs : ByteArray) (pos endPos : Nat) (xs : List α),
      decodeSeqAt dec k bs pos = some (xs, endPos) →
      xs.length = k ∧ endPos = pos + w * k ∧ endPos ≤ bs.size ∧
        bs.extract pos endPos = encodeSeq enc xs
  | 0, bs, pos, endPos, xs, h => by
    unfold decodeSeqAt at h; by_cases hle : pos ≤ bs.size
    · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, (Nat.add_zero pos).symm, hle, ?_⟩
      apply ByteArray.ext; apply Array.ext'; apply List.eq_nil_of_length_eq_zero
      change (bs.extract pos pos).size = 0
      simp only [ByteArray.size_extract]; omega
    · simp only [hle, ↓reduceIte, reduceCtorEq] at h
  | k + 1, bs, pos, endPos, xs, h => by
    unfold decodeSeqAt at h; peel_opt h
    rcases hcan bs pos _ _ (by assumption) with ⟨rfl, _, ex1⟩
    rcases encodeSeq_of_decodeSeqAt w enc dec hcan k bs (pos + w) _ _ (by assumption) with
      ⟨hlen, rfl, hle, ex2⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    have hmul : pos + w + w * k = pos + w * (k + 1) := by
      rw [Nat.mul_succ, Nat.add_right_comm pos w (w * k), Nat.add_assoc]
    refine ⟨congrArg Nat.succ hlen, hmul, hle, ?_⟩
    rw [ByteArray.extract_eq_extract_append_extract (pos + w) (Nat.le_add_right pos w)
        (hmul ▸ Nat.le_add_right (pos + w) (w * k)),
      ex1, ex2]; rfl

/-- Exact byte length of `encodeRom r` (`= romByteSize r`). -/
theorem encodeRom_size (r : BareRom) : (encodeRom r).size = romByteSize r := by
  simp only [encodeRom, romByteSize, ByteArray.size_append, encodeRomHeader_size,
    encodeSeq_size 16 encodeRomNode encodeRomNode_size,
    encodeSeq_size 8 encodeU64 encodeU64_sz,
    encodeSeq_size 4 encodeU32 encodeU32_sz, Array.length_toList]

/-- Round-trip of `"BAR1"` ROM decoding: `decodeRom (encodeRom r) = some r` (`<= std3`). -/
theorem decodeRom_encodeRom {r : BareRom} (hwf : r.Wf) : decodeRom (encodeRom r) = some r := by
  have hw := hwf
  simp only [BareRom.Wf, romWfB, Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with ⟨⟨⟨⟨⟨⟨_, hn32⟩, ht32⟩, hf32⟩, hrb32⟩, _⟩, _⟩
  have hn_nat : (UInt32.ofNat r.nodes.size).toNat = r.nodes.size := u32_toNat_of_lt hn32
  have ht_nat : (UInt32.ofNat r.tags.size).toNat = r.tags.size := u32_toNat_of_lt ht32
  have hf_nat : (UInt32.ofNat r.fields.size).toNat = r.fields.size := u32_toNat_of_lt hf32
  have hrb_nat : (UInt32.ofNat (romByteSize r)).toNat = romByteSize r := u32_toNat_of_lt hrb32
  have hhdr := decodeRomHeaderAt_encode_append (romHeaderOf r) ByteArray.empty
    (encodeSeq encodeRomNode r.nodes.toList ++ encodeSeq encodeU64 r.tags.toList ++
      encodeSeq encodeU32 r.fields.toList)
  have hns := decodeSeqAt_encode_append 16 encodeRomNode decodeRomNodeAt encodeRomNode_size
    decodeRomNodeAt_encode_append r.nodes.toList (encodeRomHeader (romHeaderOf r))
    (encodeSeq encodeU64 r.tags.toList ++ encodeSeq encodeU32 r.fields.toList)
  have hts := decodeSeqAt_encode_append 8 encodeU64 decodeU64At encodeU64_sz decodeU64At_exact
    r.tags.toList (encodeRomHeader (romHeaderOf r) ++ encodeSeq encodeRomNode r.nodes.toList)
    (encodeSeq encodeU32 r.fields.toList)
  have hfs := decodeSeqAt_encode_append 4 encodeU32 decodeU32At encodeU32_sz decodeU32At_exact
    r.fields.toList (encodeRomHeader (romHeaderOf r) ++
      encodeSeq encodeRomNode r.nodes.toList ++ encodeSeq encodeU64 r.tags.toList)
    ByteArray.empty
  simp only [ByteArray.empty_append, ByteArray.append_empty, ByteArray.size_empty,
    ByteArray.size_append, encodeRomHeader_size, encodeSeq_size 16 encodeRomNode encodeRomNode_size,
    encodeSeq_size 8 encodeU64 encodeU64_sz, Array.length_toList] at hhdr hns hts hfs
  have hsz' : (encodeRomHeader (romHeaderOf r) ++ (encodeSeq encodeRomNode r.nodes.toList ++
      (encodeSeq encodeU64 r.tags.toList ++ encodeSeq encodeU32 r.fields.toList))).size =
      romByteSize r := by
    simp only [ByteArray.size_append, encodeRomHeader_size, encodeSeq_size 16 encodeRomNode
      encodeRomNode_size, encodeSeq_size 8 encodeU64 encodeU64_sz, encodeSeq_size 4 encodeU32
      encodeU32_sz, Array.length_toList, romByteSize]; omega
  have hnt' : (romHeaderOf r).nTypes.toNat = r.nodes.size := by
    simp only [romHeaderOf]; exact hn_nat
  have hng' : (romHeaderOf r).nTags.toNat = r.tags.size := by
    simp only [romHeaderOf]; exact ht_nat
  have hnf' : (romHeaderOf r).nFields.toNat = r.fields.size := by
    simp only [romHeaderOf]; exact hf_nat
  have hmd' : (romHeaderOf r).maxDepth = r.maxDepth := rfl
  have hrb' : (romHeaderOf r).romBytes.toNat = romByteSize r := by
    simp only [romHeaderOf]; exact hrb_nat
  have hchk0 : ((romHeaderOf r).magic != bareRomMagic || (romHeaderOf r).romBytes.toNat !=
      24 + 16 * (romHeaderOf r).nTypes.toNat + 8 * (romHeaderOf r).nTags.toNat +
        4 * (romHeaderOf r).nFields.toNat || (encodeRomHeader (romHeaderOf r) ++
      (encodeSeq encodeRomNode r.nodes.toList ++ (encodeSeq encodeU64 r.tags.toList ++
        encodeSeq encodeU32 r.fields.toList))).size != (romHeaderOf r).romBytes.toNat) = false := by
    have hm : ((romHeaderOf r).magic != bareRomMagic) = false := by
      simp only [romHeaderOf]; exact bne_self_eq_false _
    have hb : ((romHeaderOf r).romBytes.toNat != 24 + 16 * (romHeaderOf r).nTypes.toNat +
        8 * (romHeaderOf r).nTags.toNat + 4 * (romHeaderOf r).nFields.toNat) = false := by
      rw [hrb', hnt', hng', hnf', romByteSize]; exact bne_self_eq_false _
    have hs : ((encodeRomHeader (romHeaderOf r) ++ (encodeSeq encodeRomNode r.nodes.toList ++
        (encodeSeq encodeU64 r.tags.toList ++ encodeSeq encodeU32 r.fields.toList))).size !=
        (romHeaderOf r).romBytes.toNat) = false := by rw [hsz', hrb']; exact bne_self_eq_false _
    simp only [hm, hb, hs, Bool.or_self]
  have hmkt : ∀ {α : Type} (arr : Array α), Array.mk arr.toList = arr := fun a => rfl
  unfold decodeRom
  simp only [encodeRom, ByteArray.append_assoc] at hhdr hns hts hfs ⊢
  rw [hhdr]; dsimp only
  simp only [hchk0, Bool.false_eq_true, ↓reduceIte]
  simp only [hnt', hng', hnf', hmd', Nat.zero_add]
  rw [hns]; dsimp only; rw [hts]; dsimp only; rw [hfs]; dsimp only
  have hend : (24 + 16 * r.nodes.size + 8 * r.tags.size + 4 * r.fields.size !=
      (encodeRomHeader (romHeaderOf r) ++ (encodeSeq encodeRomNode r.nodes.toList ++
        (encodeSeq encodeU64 r.tags.toList ++ encodeSeq encodeU32 r.fields.toList))).size) =
      false := by rw [hsz', romByteSize]; exact bne_self_eq_false _
  have hwf' : romWfB (BareRom.mk r.maxDepth r.nodes r.tags r.fields) = true := hwf
  simp only [hend, Bool.false_eq_true, ↓reduceIte, hmkt, hwf']

private theorem encodeRom_mk_helper (hdr : RomHeader) (ns : List RomNode)
    (ts : List UInt64) (fs : List UInt32) (bs : ByteArray)
    (hm : hdr.magic = bareRomMagic)
    (hrb : hdr.romBytes.toNat =
      24 + 16 * hdr.nTypes.toNat + 8 * hdr.nTags.toNat + 4 * hdr.nFields.toNat)
    (hsz : bs.size = hdr.romBytes.toNat)
    (exH : bs.extract 0 24 = encodeRomHeader hdr)
    (hnL : ns.length = hdr.nTypes.toNat)
    (exN : bs.extract 24 (24 + 16 * hdr.nTypes.toNat) = encodeSeq encodeRomNode ns)
    (htL : ts.length = hdr.nTags.toNat)
    (exT : bs.extract (24 + 16 * hdr.nTypes.toNat)
      (24 + 16 * hdr.nTypes.toNat + 8 * hdr.nTags.toNat) = encodeSeq encodeU64 ts)
    (hfL : fs.length = hdr.nFields.toNat)
    (exF : bs.extract (24 + 16 * hdr.nTypes.toNat + 8 * hdr.nTags.toNat)
      (24 + 16 * hdr.nTypes.toNat + 8 * hdr.nTags.toNat + 4 * hdr.nFields.toNat) =
      encodeSeq encodeU32 fs) :
    encodeRom (BareRom.mk hdr.maxDepth (Array.mk ns) (Array.mk ts) (Array.mk fs)) = bs := by
  let rom0 : BareRom :=
    { maxDepth := hdr.maxDepth, nodes := Array.mk ns, tags := Array.mk ts, fields := Array.mk fs }
  have hdrEq : romHeaderOf rom0 = hdr := by
    rcases hdr with ⟨m, nt, md, nf, ng, rb⟩
    dsimp only at hm hrb hnL htL hfL
    have hrb' : UInt32.ofNat (romByteSize rom0) = rb := by
      have h0 : romByteSize rom0 = rb.toNat := by
        simp only [rom0, romByteSize]
        change 24 + 16 * ns.length + 8 * ts.length + 4 * fs.length = rb.toNat
        rw [hnL, htL, hfL, hrb]
      rw [h0]; exact UInt32.ofNat_toNat
    simp only [romHeaderOf, rom0, hm, hrb']
    change RomHeader.mk bareRomMagic (UInt32.ofNat ns.length) md
      (UInt32.ofNat fs.length) (UInt32.ofNat ts.length) rb = _
    rw [hnL, htL, hfL, UInt32.ofNat_toNat, UInt32.ofNat_toNat, UInt32.ofNat_toNat]
  have hwhole := ByteArray.extract_zero_size (b := bs)
  have hcat : bs.extract 0 bs.size = encodeRom rom0 := by
    rw [hsz, hrb]
    rw [ByteArray.extract_eq_extract_append_extract
      (24 + 16 * hdr.nTypes.toNat + 8 * hdr.nTags.toNat) (Nat.zero_le _)
      (Nat.le_add_right _ _),
      ByteArray.extract_eq_extract_append_extract
        (24 + 16 * hdr.nTypes.toNat) (Nat.zero_le _) (Nat.le_add_right _ _),
      ByteArray.extract_eq_extract_append_extract 24 (Nat.zero_le _) (Nat.le_add_right _ _),
      exH, exN, exT, exF, ← hdrEq]
    simp only [encodeRom, rom0, ByteArray.append_assoc]
  exact (hwhole ▸ hcat).symm

/-- Exact ROM canonicality: any `bs` accepted by `decodeRom` satisfies `r.Wf` and
`encodeRom r = bs` (`<= std3`). -/
theorem encodeRom_of_decodeRom {bs : ByteArray} {r : BareRom} (h : decodeRom bs = some r) :
    r.Wf ∧ encodeRom r = bs := by
  unfold decodeRom at h
  cases hh : decodeRomHeaderAt bs 0 with
  | none => simp only [hh, reduceCtorEq] at h
  | some p =>
    rcases p with ⟨hdr, pHdr⟩; simp only [hh] at h
    peel_opt h
    simp only [Option.some.injEq] at h; subst h
    have hchk0 : (hdr.magic != bareRomMagic ||
        hdr.romBytes.toNat !=
          24 + 16 * hdr.nTypes.toNat + 8 * hdr.nTags.toNat + 4 * hdr.nFields.toNat ||
        bs.size != hdr.romBytes.toNat) = false := Bool.eq_false_iff.mpr (by assumption)
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hchk0
    rcases encodeRomHeader_of_decodeRomHeaderAt hh with ⟨rfl, _, exH⟩
    rcases encodeSeq_of_decodeSeqAt 16 encodeRomNode decodeRomNodeAt
      (fun _ _ _ _ he => encodeRomNode_of_decodeRomNodeAt he)
      hdr.nTypes.toNat bs 24 _ _ (by assumption) with ⟨hnL, rfl, _, exN⟩
    rcases encodeSeq_of_decodeSeqAt 8 encodeU64 decodeU64At
      (fun _ _ _ _ he => encodeU64_of_decodeU64At he)
      hdr.nTags.toNat bs (24 + 16 * hdr.nTypes.toNat) _ _ (by assumption) with ⟨htL, rfl, _, exT⟩
    rcases encodeSeq_of_decodeSeqAt 4 encodeU32 decodeU32At
      (fun _ _ _ _ he => encodeU32_of_decodeU32At he)
      hdr.nFields.toNat bs (24 + 16 * hdr.nTypes.toNat + 8 * hdr.nTags.toNat) _ _
      (by assumption) with ⟨hfL, rfl, _, exF⟩
    exact ⟨(by assumption), encodeRom_mk_helper hdr _ _ _ bs hchk0.1.1 hchk0.1.2 hchk0.2
      exH hnL exN htL exT hfL exF⟩

/-- Injectivity of `encodeRom` on well-formed ROMs (`<= std3`). -/
theorem decodeRom_encodeRom_inj {r1 r2 : BareRom} (h1 : r1.Wf) (h2 : r2.Wf)
    (heq : encodeRom r1 = encodeRom r2) : r1 = r2 := by
  have hd1 := decodeRom_encodeRom h1; have hd2 := decodeRom_encodeRom h2
  rw [heq, hd2] at hd1; simp only [Option.some.injEq] at hd1; exact hd1.symm

/-- Bidirectional ROM equivalence: `decodeRom bs = some r ↔ r.Wf ∧ encodeRom r = bs` (`<= std3`). -/
theorem decodeRom_encodeRom_iff {bs : ByteArray} {r : BareRom} :
    decodeRom bs = some r ↔ r.Wf ∧ encodeRom r = bs :=
  ⟨encodeRom_of_decodeRom, fun ⟨hwf, heq⟩ => heq ▸ decodeRom_encodeRom hwf⟩

/-! ### Topological `child < self` & Schema Compilation Correctness -/

private theorem allRomNodesWfB_get {nodes : Array RomNode} {tags : Array UInt64}
    {fields : Array UInt32} :
    ∀ k tid, (htid : tid < k) → (hk : k ≤ nodes.size) →
      allRomNodesWfB nodes tags fields k = true →
      romNodeWfB nodes tags fields tid (nodes[tid]'(by omega)) = true
  | 0, _, hlt, _, _ => by omega
  | k + 1, tid, hlt, hsz, hall => by
    simp only [allRomNodesWfB, Bool.and_eq_true] at hall
    have hk : k < nodes.size := by omega
    by_cases heq : tid = k
    · subst heq; simp only [hk] at hall; exact hall.1
    · exact allRomNodesWfB_get k tid (by omega) (by omega) hall.2

/-- Every well-formed `"BAR1"` ROM satisfies strict topological order (`child < self`) on
`opOpt`, `opListVar`, `opListFixed`, and `opMap` references (`<= std3`). -/
private theorem opc_child_lt {nodes : Array RomNode} {tags : Array UInt64}
    {fields : Array UInt32} {tid : Nat} {n : RomNode}
    (heq : n.opc = opOpt ∨ n.opc = opListVar ∨ n.opc = opListFixed)
    (hn : romNodeWfB nodes tags fields tid n = true) : n.a.toNat < tid := by
  have hpre : (n.opc == opUint || n.opc == opInt || n.opc == opBool ||
      n.opc == opStr || n.opc == opDataVar) = false ∧ (n.opc == opVoid) = false ∧
      (n.opc == opFixed) = false ∧ (n.opc == opEnum) = false := by
    rcases heq with h | h | h <;> rw [h] <;> decide
  unfold romNodeWfB at hn
  simp only [hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2, Bool.false_eq_true, ↓reduceIte] at hn
  have hc : (if h1 : n.a.toNat < tid then
      if h2 : n.a.toNat < nodes.size then nodes[n.a.toNat].opc != opVoid else false
    else false) = true := by
    rcases heq with h | h | h <;> rw [h] at hn
    · simp only [(by decide : (opOpt == opOpt) = true), ↓reduceIte, Bool.and_eq_true] at hn
      exact hn.2
    · simp only [(by decide : (opListVar == opOpt) = false),
        (by decide : (opListVar == opListVar) = true),
        Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hn
      exact hn.2
    · simp only [(by decide : (opListFixed == opOpt) = false),
        (by decide : (opListFixed == opListVar) = false),
        (by decide : (opListFixed == opListFixed) = true),
        Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hn
      exact hn.2
  split at hc <;> first | assumption | contradiction

private theorem opc_map_bounds {nodes : Array RomNode} {tags : Array UInt64}
    {fields : Array UInt32} {tid : Nat} {n : RomNode}
    (heq : n.opc = opMap) (hn : romNodeWfB nodes tags fields tid n = true) :
    n.a.toNat + 2 ≤ fields.size ∧
    fields[n.a.toNat]!.toNat < tid ∧ fields[n.a.toNat + 1]!.toNat < tid := by
  have hpre : (n.opc == opUint || n.opc == opInt || n.opc == opBool ||
      n.opc == opStr || n.opc == opDataVar) = false ∧ (n.opc == opVoid) = false ∧
      (n.opc == opFixed) = false ∧ (n.opc == opEnum) = false ∧
      (n.opc == opOpt) = false ∧ (n.opc == opListVar) = false ∧
      (n.opc == opListFixed) = false ∧ (n.opc == opMap) = true := by
    rw [heq]; decide
  unfold romNodeWfB at hn
  simp only [hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.1, hpre.2.2.2.2.1,
    hpre.2.2.2.2.2.1, hpre.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2,
    Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hn
  have hc := hn.2
  split at hc
  · rename_i hbd; split at hc
    · rename_i hk1; split at hc
      · rename_i hv1
        have hbd0 : n.a.toNat < fields.size := by omega
        have hbd1 : n.a.toNat + 1 < fields.size := by omega
        exact ⟨hbd, by rw [getElem!_pos fields n.a.toNat hbd0]; exact hk1,
          by rw [getElem!_pos fields (n.a.toNat + 1) hbd1]; exact hv1⟩
      · cases hc
    · cases hc
  · cases hc

/-- Every well-formed `"BAR1"` ROM satisfies strict topological order (`child < self`) on
`opOpt`, `opListVar`, `opListFixed`, and `opMap` references (`<= std3`). -/
theorem romNode_child_lt {r : BareRom} (hwf : r.Wf) {tid : Nat} (htid : tid < r.nodes.size) :
    (let n := r.nodes[tid]
     ((n.opc == opOpt || n.opc == opListVar || n.opc == opListFixed) → n.a.toNat < tid) ∧
     (n.opc == opMap →
       n.a.toNat + 2 ≤ r.fields.size ∧
       r.fields[n.a.toNat]!.toNat < tid ∧ r.fields[n.a.toNat + 1]!.toNat < tid)) := by
  have hwfAll : allRomNodesWfB r.nodes r.tags r.fields r.nodes.size = true := by
    simp only [BareRom.Wf, romWfB, Bool.and_eq_true] at hwf; exact hwf.1.2
  have hn := allRomNodesWfB_get r.nodes.size tid htid (Nat.le_refl _) hwfAll
  refine ⟨fun hop => ?_, fun hmap => opc_map_bounds (beq_iff_eq.mp hmap) hn⟩
  simp only [Bool.or_eq_true, beq_iff_eq] at hop
  rcases hop with (h | h) | h
  · exact opc_child_lt (Or.inl h) hn
  · exact opc_child_lt (Or.inr (Or.inl h)) hn
  · exact opc_child_lt (Or.inr (Or.inr h)) hn

private theorem except_bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β}
    {b : β} (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e =>
    have hfalse : (Except.error e >>= f) = .error e := rfl
    rw [hfalse] at h; cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem emitRomNode_bounds {st st' : RomBuild} {n : RomNode} {d tid : Nat}
    (h : emitRomNode st n d = .ok (tid, st')) :
    tid = st.nodes.size ∧ st.nodes.size ≤ st'.nodes.size ∧ tid < st'.nodes.size := by
  unfold emitRomNode at h; dsimp only at h; peel_except h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
  refine ⟨rfl, ?_, ?_⟩ <;> simp only [Array.size_push, Nat.le_succ, Nat.lt_succ_self]

private theorem appendRomTags_nodes {st st' : RomBuild} {ts : List UInt64} {off : Nat}
    (h : appendRomTags st ts = .ok (off, st')) : st'.nodes = st.nodes := by
  unfold appendRomTags at h; dsimp only at h; peel_except h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]

private theorem appendRomFields_nodes {st st' : RomBuild} {fs : List UInt32} {off : Nat}
    (h : appendRomFields st fs = .ok (off, st')) : st'.nodes = st.nodes := by
  unfold appendRomFields at h; dsimp only at h; peel_except h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]

private theorem finalizeRomBuild_wf {st : RomBuild} {r : BareRom}
    (h : finalizeRomBuild st = .ok r) : r.Wf ∧ r.nodes = st.nodes := by
  unfold finalizeRomBuild at h; peel_except h
  simp only [Except.ok.injEq] at h; subst h; exact ⟨(by assumption), rfl⟩

mutual
  private theorem compileNormAux_bounds (declTids : Array Nat) (nt : NormTy)
      (st st' : RomBuild) (tid : Nat) (h : compileNormAux declTids nt st = .ok (tid, st')) :
      st.nodes.size ≤ st'.nodes.size ∧ tid < st'.nodes.size := by
    cases nt <;> unfold compileNormAux at h <;> try dsimp only at h
    case userRef refName idx =>
      peel_except h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨Nat.le_refl _, by assumption⟩
    case uint | int | u8 | u16 | u32 | u64 | i8 | i16 | i32 | i64
        | f32 | f64 | bool | void | str =>
      rcases emitRomNode_bounds h with ⟨_, hle, hlt⟩; exact ⟨hle, hlt⟩
    case data len? =>
      cases len? <;> dsimp only at h <;> peel_except h <;>
        (rcases emitRomNode_bounds h with ⟨_, hle, hlt⟩; exact ⟨hle, hlt⟩)
    case enum vs =>
      peel_except h
      rcases emitRomNode_bounds (by assumption) with ⟨_, hle, hlt⟩
      rw [appendRomTags_nodes (by assumption)] at hle; exact ⟨hle, hlt⟩
    case optional inner =>
      peel_except h
      have ih := compileNormAux_bounds declTids inner st _ _ (by assumption)
      rcases emitRomNode_bounds (by assumption) with ⟨_, hle, hlt⟩
      exact ⟨Nat.le_trans ih.1 hle, hlt⟩
    case list elem len? =>
      rcases except_bind_eq_ok h with ⟨⟨elTid, st1⟩, h1, h2⟩
      have ih := compileNormAux_bounds declTids elem st st1 elTid h1
      cases len? <;> dsimp only at h2 <;> peel_except h2 <;>
        (rcases emitRomNode_bounds h2 with ⟨_, hle, hlt⟩; exact ⟨Nat.le_trans ih.1 hle, hlt⟩)
    case map key val =>
      rcases except_bind_eq_ok h with ⟨⟨ktid, st1⟩, h1, h⟩
      rcases except_bind_eq_ok h with ⟨⟨vtid, st2⟩, h2, h⟩
      rcases except_bind_eq_ok h with ⟨fs, _, h⟩
      rcases except_bind_eq_ok h with ⟨⟨off, st3⟩, h4, h5⟩
      have ih1 := compileNormAux_bounds declTids key st st1 ktid h1
      have ih2 := compileNormAux_bounds declTids val st1 st2 vtid h2
      rcases emitRomNode_bounds h5 with ⟨_, hle, hlt⟩
      rw [appendRomFields_nodes h4] at hle
      exact ⟨Nat.le_trans ih1.1 (Nat.le_trans ih2.1 hle), hlt⟩
    case union arms =>
      rcases except_bind_eq_ok h with ⟨⟨pairs, st1⟩, h1, h⟩
      rcases except_bind_eq_ok h with ⟨⟨off, st2⟩, h2, h3⟩
      have ih1 := compileNormUnionArms_bounds declTids arms st st1 pairs h1
      rcases emitRomNode_bounds h3 with ⟨_, hle, hlt⟩
      rw [appendRomTags_nodes h2] at hle; exact ⟨Nat.le_trans ih1 hle, hlt⟩
    case struct fields =>
      rcases except_bind_eq_ok h with ⟨⟨ftids, st1⟩, h1, h⟩
      rcases except_bind_eq_ok h with ⟨fs, _, h⟩
      rcases except_bind_eq_ok h with ⟨⟨off, st2⟩, h3, h4⟩
      have ih1 := compileNormStructFields_bounds declTids fields st st1 ftids h1
      rcases emitRomNode_bounds h4 with ⟨_, hle, hlt⟩
      rw [appendRomFields_nodes h3] at hle; exact ⟨Nat.le_trans ih1 hle, hlt⟩
  termination_by sizeOf nt

  private theorem compileNormUnionArms_bounds (declTids : Array Nat)
      (arms : List (UInt64 × NormTy)) (st st' : RomBuild) (pairs : List (UInt64 × Nat))
      (h : compileNormUnionArms declTids arms st = .ok (pairs, st')) :
      st.nodes.size ≤ st'.nodes.size := by match arms with
    | [] =>
      simp only [compileNormUnionArms, Except.ok.injEq, Prod.mk.injEq] at h
      rw [h.2]; exact Nat.le_refl _
    | (_, ty) :: rest =>
      unfold compileNormUnionArms at h; dsimp only at h
      rcases except_bind_eq_ok h with ⟨⟨armTid, st1⟩, h1, h⟩
      rcases except_bind_eq_ok h with ⟨⟨tail, st2⟩, h2, h3⟩
      simp only [Except.ok.injEq, Prod.mk.injEq] at h3; rw [← h3.2]
      exact Nat.le_trans (compileNormAux_bounds declTids ty st st1 armTid h1).1
        (compileNormUnionArms_bounds declTids rest st1 st2 tail h2)
  termination_by sizeOf arms

  private theorem compileNormStructFields_bounds (declTids : Array Nat)
      (fs : List (String × NormTy)) (st st' : RomBuild) (ftids : List Nat)
      (h : compileNormStructFields declTids fs st = .ok (ftids, st')) :
      st.nodes.size ≤ st'.nodes.size := by match fs with
    | [] =>
      simp only [compileNormStructFields, Except.ok.injEq, Prod.mk.injEq] at h
      rw [h.2]; exact Nat.le_refl _
    | (_, ft) :: rest =>
      unfold compileNormStructFields at h; dsimp only at h
      rcases except_bind_eq_ok h with ⟨⟨ftid, st1⟩, h1, h⟩
      rcases except_bind_eq_ok h with ⟨⟨tail, st2⟩, h2, h3⟩
      simp only [Except.ok.injEq, Prod.mk.injEq] at h3; rw [← h3.2]
      exact Nat.le_trans (compileNormAux_bounds declTids ft st st1 ftid h1).1
        (compileNormStructFields_bounds declTids rest st1 st2 tail h2)
  termination_by sizeOf fs
end

private theorem compileDeclsAux_bounds :
    ∀ (ds : List ResolvedDecl) (declTids : Array Nat) (st st' : RomBuild)
      (out : List (String × Nat)),
      compileDeclsAux ds declTids st = .ok (out, st') →
      st.nodes.size ≤ st'.nodes.size ∧ out.length = ds.length ∧
        ∀ p ∈ out, p.2 < st'.nodes.size
  | [], _, st, st', out, h => by
    simp only [compileDeclsAux, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨Nat.le_refl _, rfl, fun _ hp => by cases hp⟩
  | d :: ds, declTids, st, st', out, h => by
    unfold compileDeclsAux at h; dsimp only at h
    rcases except_bind_eq_ok h with ⟨⟨tid, st1⟩, h1, h⟩
    rcases except_bind_eq_ok h with ⟨⟨rest, st2⟩, h2, h3⟩
    simp only [Except.ok.injEq, Prod.mk.injEq] at h3; rcases h3 with ⟨rfl, rfl⟩
    have hb1 := compileNormAux_bounds declTids d.normTy st st1 tid h1
    have hb2 := compileDeclsAux_bounds ds (declTids.push tid) st1 st2 rest h2
    refine ⟨Nat.le_trans hb1.1 hb2.1, congrArg Nat.succ hb2.2.1, ?_⟩
    intro p hp; rcases List.mem_cons.mp hp with rfl | hm
    · exact Nat.lt_of_lt_of_le hb1.2 hb2.1
    · exact hb2.2.2 p hm

/-- Soundness of `compileResolvedTy`: compiled ROM is well-formed (`r.Wf`) and `rootTid`
is in bounds (`<= std3`). -/
theorem compileResolvedTy_wf {t : ResolvedTy} {r : BareRom} {rootTid : Nat}
    (h : compileResolvedTy t = .ok (r, rootTid)) :
    r.Wf ∧ rootTid < r.nodes.size := by
  unfold compileResolvedTy at h; peel_except h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
  rcases finalizeRomBuild_wf (by assumption) with ⟨hwf, hnodes⟩
  exact ⟨hwf, by rw [hnodes]; exact (compileNormAux_bounds #[] t.toNormTy {} _ _ (by assumption)).2⟩

/-- Soundness of `compileSchema`: compiled `"BAR1"` ROM is well-formed (`cs.rom.Wf`),
preserves declaration count, and every compiled root `tid` is in bounds (`<= std3`). -/
theorem compileSchema_wf {rs : ResolvedSchema} {cs : CompiledSchema}
    (h : compileSchema rs = .ok cs) :
    cs.rom.Wf ∧ cs.declTids.length = rs.decls.length ∧
      ∀ p ∈ cs.declTids, p.2 < cs.rom.nodes.size := by
  unfold compileSchema at h; peel_except h
  simp only [Except.ok.injEq] at h; subst h
  rcases finalizeRomBuild_wf (by assumption) with ⟨hwf, hnodes⟩
  rcases compileDeclsAux_bounds rs.decls #[] {} _ _ (by assumption) with ⟨_, hlen, hmem⟩
  exact ⟨hwf, hlen, fun p hp => hnodes ▸ hmem p hp⟩

end LeanQbe.T.Frontend.Bare

end
