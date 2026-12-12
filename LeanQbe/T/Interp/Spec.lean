module

public import LeanQbe.T.Native.InterpCodec

/-!
# Canonical Pure Structurally-Recursive `InterpSpec` (`LeanQbe.T.Interp.Spec`)

Tier-0 (`<= std3`, `0` ISA imports, `0` `FastInterp`/`LeanQbeNative` imports, `0` `unsafe`,
`0` `partial`, `0` `WellFounded.fix`/`Acc.rec` in executable definitions) canonical kernel
reduction specification for verified JIT-accelerated Lean 4 kernel reduction (`LK-1`):

- **Wire Codecs (`SizedBytes`, `FlatModule`, `.rodata`, `LQB0\x01`):**
  Pure structurally-recursive decoding over length-sentineled `SizedBytes` (`decodeFlatBytes`)
  and `LQB0\x01`-framed envelopes (`lqb0Magic`, `decodeLqb0FlatBytes`), with optional trailing
  immutable `.rodata` sections (`rodataSectionTag = 0x52`, supporting `RO-1..5` tables), zero
  `Std.HashMap`, and zero `Nat.log2` in the executable decoder.
- **Pure Linear Arena (`SpecArena`):**
  Structurally-recursive `List`-backed page-strided linear memory holding input/scratch `regions`
  (inputs read-only in Mode S via `storeMemSfi`), immutable `.rodata` `roRegions` (SLRO: loadable
  via `.roAddr` + `.load`, writes fault cleanly), and lexical `.stackalloc` `stackRegions`
  (`SA-1..4`, aligned downward from `defaultGuestSp` with mandatory `stackGuardBytes` (`4096` B)
  inter-frame guard gaps and cumulative `defaultSfiStackBytes` (`32768` B) budget).
- **Mode V (`runVerifiedFlatNat` / `runVerifiedLqb0Nat`, Proof-Carrying Zero-SFI):**
  Backedge/call-fuelled nested structural interpreter (`evalStraight` over `TFlat.rec` +
  `interpBackedge` over `Nat.rec`) supporting arbitrary-arity (`>6`-arg, `IC-5`) internal callees,
  `.rodata`, and lexical `.stackalloc`, accepting an erased `Prop` UB-freedom witness
  `FlatCallSafe`.
- **Mode S (`runSafeFlatNat` / `runSafeLqb0Nat`, Total SFI Sandbox):**
  UB-free bounds-checked linear memory (`.trapped .oobMem`, including `.rodata` writes, input-slice
  writes, inter-frame/straddling stack accesses, and stack-byte budget overflow), trapping
  div/rem-by-zero and `INT_MIN / -1` (`.trapped .divByZero`), bounded call-stack depth
  (`.trapped .callDepth`), and trapping illegal ops (`.trapped .illegalOp`).
- **Monotone-Fuel Upper-Bound & Mode S → Mode V Theorems:**
  `runFlatNat_mono`, `runSafeFlatNat_mono`, `runVerifiedFlatNat_never_ub`,
  `runSafeFlatNat_ok_implies_backedge`, and `flatCallSafe_of_runSafeFlatNat_ok`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Interp

open LeanQbe.T LeanQbe.T.Native

/-! ## 1. Wire Format Decoding (`FlatModule`, `.rodata`, & `LQB0\x01` Over `SizedBytes`) -/

/-- Canonical 5-byte `LQB0` version-1 magic header (`"LQB0\x01"`). -/
@[expose] public def lqb0Magic : List UInt8 :=
  [0x4c, 0x51, 0x42, 0x30, 0x01]

/-- Tag byte (`'R' = 0x52`) introducing an optional trailing immutable `.rodata` section table. -/
@[expose] public def rodataSectionTag : UInt8 := 0x52

/-- Immutable read-only data section entry `(sym, bytes)` in decoded wire format. -/
public abbrev SpecRodataEntry := Sym × List UInt8

/-- Decoded first-order flat module payload (`fns` + optional immutable `.rodata` sections). -/
public structure DecodedFlatModule where
  fns : List FlatFn
  rodata : List SpecRodataEntry := []

/-- Pure structural byte-prefix test. -/
@[expose] public def hasBytePrefix : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, b :: bs => (p == b) && hasBytePrefix ps bs

/-- Strip the 5-byte `LQB0\x01` magic header if present. -/
@[expose] public def stripLqb0Header (bs : List UInt8) : Option (List UInt8) :=
  if hasBytePrefix lqb0Magic bs then
    some (bs.drop lqb0Magic.length)
  else
    none

/-- Pure structural raw byte reader for `.rodata` payloads. -/
@[expose] public def readRawBytesAux : Nat → ByteArray → Nat → List UInt8 →
    Option (List UInt8 × Nat)
  | 0, _, pos, acc => some (acc.reverse, pos)
  | k + 1, ba, pos, acc =>
    match readByte ba pos with
    | none => none
    | some (b, pos1) => readRawBytesAux k ba pos1 (b :: acc)

/-- Pure structural `.rodata` section table decoder (`k` `(sym, len, rawBytes)` entries). -/
@[expose] public def decodeRodataListAux :
    Nat → ByteArray → Nat → List SpecRodataEntry → Option (List SpecRodataEntry × Nat)
  | 0, _, pos, acc => some (acc.reverse, pos)
  | k + 1, ba, pos, acc => do
    let (name, pos1) ← decodeSym ba pos
    let (len, pos2) ← decodeVarNat ba pos1
    let (bs, pos3) ← readRawBytesAux len ba pos2 []
    decodeRodataListAux k ba pos3 ((name, bs) :: acc)

/-- Decode an optional trailing `0x52` `.rodata` section table starting at `pos` through EOF.
When `pos == ba.size` (all legacy `InterpCodec` blobs), decodes to `some []`. -/
@[expose] public def decodeRodataSection (ba : ByteArray) (pos : Nat) :
    Option (List SpecRodataEntry) :=
  if pos == ba.size then
    some []
  else
    match readByte ba pos with
    | some (tag, pos1) =>
      if tag == rodataSectionTag then
        match decodeVarNat ba pos1 with
        | some (nRo, pos2) =>
          match decodeRodataListAux nRo ba pos2 [] with
          | some (ro, pos3) =>
            if pos3 == ba.size then some ro else none
          | none => none
        | none => none
      else
        none
    | none => none

/-- Pure structurally-recursive decoder from `InterpCodec` `FlatFn`-list bytes (+ optional
trailing `0x52` `.rodata` section table) to `DecodedFlatModule`.
When `pos2 == ba.size` (all legacy `InterpCodec` blobs), decodes with `rodata = []`. -/
@[expose] public def decodeFlatModuleBytes (bs : List UInt8) : Option DecodedFlatModule :=
  let ba : ByteArray := ⟨bs.toArray⟩
  match decodeVarNat ba 0 with
  | none => none
  | some (len, pos1) =>
    match decodeFlatFnListAux len ba pos1 (Array.emptyWithCapacity len) with
    | none => none
    | some (fns, pos2) =>
      match decodeRodataSection ba pos2 with
      | some ro => some ⟨fns.toList, ro⟩
      | none => none

/-- Decode a canonical `SizedBytes`-encoded `FlatModule` payload (verifying the sentinel bit
`prog.n >>> (8 * prog.len) = 1` in one native shift). -/
@[expose] public def decodeFlatBytes (prog : SizedBytes) : Option DecodedFlatModule :=
  if prog.valid then
    decodeFlatModuleBytes prog.toList
  else
    none

/-- Decode an `LQB0\x01`-framed `SizedBytes`-encoded `FlatModule` payload. -/
@[expose] public def decodeLqb0FlatBytes (prog : SizedBytes) : Option DecodedFlatModule :=
  if prog.valid then
    match stripLqb0Header prog.toList with
    | some payload => decodeFlatModuleBytes payload
    | none => none
  else
    none

/-- Emit one `(sym, bytes)` `.rodata` entry into a `ChunkWriter`. -/
@[expose] public def emitRodataEntry (e : SpecRodataEntry) (w : ChunkWriter) : ChunkWriter :=
  emitRawBytes e.2 (emitVarNat e.2.length (emitSym e.1 w))

/-- Emit a list of `.rodata` entries into a `ChunkWriter`. -/
@[expose] public def emitRodataElems : List SpecRodataEntry → ChunkWriter → ChunkWriter
  | [], w => w
  | e :: rest, w => emitRodataElems rest (emitRodataEntry e w)

/-- Emit an optional trailing `.rodata` section (`[]` emits zero bytes for full backward
compatibility with `InterpCodec.encodeModuleToNat`). -/
@[expose] public def emitOptionalRodata (ro : List SpecRodataEntry) (w : ChunkWriter) :
    ChunkWriter :=
  match ro with
  | [] => w
  | _ :: _ => emitRodataElems ro (emitVarNat ro.length (w.emitRawByte rodataSectionTag.toNat))

/-- Encode `fns : List FlatFn` + optional `ro : List SpecRodataEntry` into an `O(N log N)`
balanced `ByteChunk` (`@[expose]` kernel-fast). -/
@[expose] public def encodeFlatModuleChunk (fns : List FlatFn)
    (ro : List SpecRodataEntry := []) : ByteChunk :=
  (emitOptionalRodata ro (emitFlatFnElems fns (emitVarNat fns.length ChunkWriter.empty))).toChunk

/-- Encode a list of `FlatFn`s into an `O(N log N)` balanced `ByteChunk`. -/
@[expose] public def encodeFlatFnListChunk (fns : List FlatFn) : ByteChunk :=
  encodeFlatModuleChunk fns []

/-- Encode a list of `FlatFn`s into canonical `SizedBytes` (`rfl`-equal to `encodeFlatFnList`). -/
@[expose] public def encodeFlatFnListSized (fns : List FlatFn) : SizedBytes :=
  let c := encodeFlatFnListChunk fns
  ⟨c.len, c.finish⟩

/-- Materialize `M.rodata : List RodataDef` into wire `.rodata` entries. -/
@[expose] public def moduleRodataEntries (M : Module) : List SpecRodataEntry :=
  M.rodata.map fun d => (d.name, d.evalBytes)

/-- Fail-closed `.rodata` materialization: returns `none` if any `.rodata` entry carries
`.fnPtr` or `.roPtr` relocations (unsupported in the plain wire format). -/
@[expose] public def moduleRodataEntries? (M : Module) : Option (List SpecRodataEntry) :=
  if M.rodata.any RodataDef.hasRelocs then none else some (moduleRodataEntries M)

/-- Encode a PHOAS `Module` (including any relocation-free `M.rodata` sections) directly into
canonical `SizedBytes`. Fails closed to an undecodable empty payload when any `.rodata` entry
carries `.fnPtr`/`.roPtr` relocations. When `M.rodata = []`, `.n` is definitionally equal (`rfl`)
to `encodeModuleToNat M`. -/
@[expose] public def encodeModuleToSizedBytes (M : Module) : SizedBytes :=
  if M.rodata.any RodataDef.hasRelocs then SizedBytes.ofList []
  else
    let c := encodeFlatModuleChunk (M.fns.map FlatFn.ofFn) (moduleRodataEntries M)
    ⟨c.len, c.finish⟩

/-- Fail-closed `Option` encoder for PHOAS `Module`: returns `none` on relocatable `.rodata`. -/
@[expose] public def encodeModuleToSizedBytes? (M : Module) : Option SizedBytes :=
  (moduleRodataEntries? M).map fun ro =>
    let c := encodeFlatModuleChunk (M.fns.map FlatFn.ofFn) ro
    ⟨c.len, c.finish⟩

/-- Encode `fns` + optional `rodata` into an `LQB0\x01`-framed `SizedBytes` blob (`O(N log N)`). -/
@[expose] public def encodeLqb0FlatModule (fns : List FlatFn)
    (ro : List SpecRodataEntry := []) : SizedBytes :=
  let c := ByteChunk.append (ByteChunk.ofBytes lqb0Magic) (encodeFlatModuleChunk fns ro)
  ⟨c.len, c.finish⟩

/-- Encode a list of `FlatFn`s into an `LQB0\x01`-framed `SizedBytes` blob. -/
@[expose] public def encodeLqb0FlatFnList (fns : List FlatFn) : SizedBytes :=
  encodeLqb0FlatModule fns []

/-- Encode a PHOAS `Module` (including any relocation-free `M.rodata`) into an `LQB0\x01`-framed
`SizedBytes` blob. Fails closed to an undecodable header-only payload on relocatable `.rodata`. -/
@[expose] public def encodeLqb0Module (M : Module) : SizedBytes :=
  if M.rodata.any RodataDef.hasRelocs then SizedBytes.ofList lqb0Magic
  else encodeLqb0FlatModule (M.fns.map FlatFn.ofFn) (moduleRodataEntries M)

/-- Fail-closed `Option` `LQB0\x01` encoder for PHOAS `Module`: returns `none` on relocatable
`.rodata`. -/
@[expose] public def encodeLqb0Module? (M : Module) : Option SizedBytes :=
  (moduleRodataEntries? M).map fun ro => encodeLqb0FlatModule (M.fns.map FlatFn.ofFn) ro

/-! ## 2. Pure Structurally-Recursive Linear Arena With `.rodata` & `.stackalloc` (`SpecArena`) -/

/-- One contiguous linear-memory region `(baseAddr, bytes)` in pure list representation. -/
public abbrev SpecRegion := UInt64 × List UInt8

/-- One named immutable `.rodata` region `(sym, baseAddr, bytes)`. -/
public abbrev SpecRoRegion := Sym × UInt64 × List UInt8

/-- Default cumulative `.stackalloc` byte budget matching `maxNativeStack` (`32768` B). -/
@[expose] public def defaultSfiStackBytes : Nat := maxNativeStack

/-- Mandatory unmapped guard gap (`4096` B, 1 page) separating adjacent `.stackalloc` frames
and separating the lowest stack frame from `arenaLimit`. -/
@[expose] public def stackGuardBytes : Nat := 4096

/-- Deterministically allocate a 16-byte aligned lexical `.stackalloc` frame separated from the
outer frame starting at `sp` by at least `stackGuardBytes` (`4096` B) of unmapped space. -/
@[expose] public def nextSpecStackSp (sp size : Nat) : Option (Nat × BitVec 64) :=
  if stackGuardBytes + size ≤ sp && sp ≤ 0xFFFFFFFFFFFFFFFF then
    let sp' := ((sp - stackGuardBytes - size) / 16) * 16
    some (sp', BitVec.ofNat 64 sp')
  else
    none

/-- Pure structurally-recursive multi-region linear arena supporting:
- `regions` (`numInputRegions` input slices read-only in Mode S + mutable scratch buffers),
- immutable `roRegions` (SLRO `.rodata` tables: loadable, never storable),
- lexical `stackRegions` + guest `sp` + cumulative `stackUsed` (guard-gapped downward-growing
  `.stackalloc` frames above `arenaLimit + stackGuardBytes`). -/
public structure SpecArena where
  regions : List SpecRegion
  roRegions : List SpecRoRegion := []
  stackRegions : List SpecRegion := []
  sp : Nat := defaultGuestSp
  arenaLimit : Nat := arenaBaseAddr
  numInputRegions : Nat := 0
  stackUsed : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Lay out input byte lists at `arenaStride` spacing starting from `cursor`. -/
@[expose] public def initInputRegions (cursor : Nat) : List (List UInt8) → Nat × List SpecRegion
  | [] => (cursor, [])
  | bs :: rest =>
    let (cEnd, tail) := initInputRegions (cursor + arenaStride bs.length) rest
    (cEnd, (UInt64.ofNat cursor, bs) :: tail)

/-- Lay out zero-initialized scratch byte lists at `arenaStride` spacing starting from `cursor`. -/
@[expose] public def initScratchRegions (cursor : Nat) : List Nat → Nat × List SpecRegion
  | [] => (cursor, [])
  | sz :: rest =>
    let (cEnd, tail) := initScratchRegions (cursor + arenaStride sz) rest
    (cEnd, (UInt64.ofNat cursor, List.replicate sz 0) :: tail)

/-- Lay out immutable `.rodata` entries at `arenaStride` spacing starting from `cursor`. -/
@[expose] public def initRodataRegions (cursor : Nat) :
    List SpecRodataEntry → Nat × List SpecRoRegion
  | [] => (cursor, [])
  | (sym, bs) :: rest =>
    let (cEnd, tail) := initRodataRegions (cursor + arenaStride bs.length) rest
    (cEnd, (sym, UInt64.ofNat cursor, bs) :: tail)

/-- Compute total static arena end address after inputs, scratch, and `.rodata`. -/
@[expose] public def arenaEndRodataList : List SpecRodataEntry → Nat → Nat
  | [], cursor => cursor
  | (_, bs) :: rest, cursor => arenaEndRodataList rest (cursor + arenaStride bs.length)

/-- Decidable check that inputs, scratch, and `.rodata` fit strictly below `2^64`. -/
@[expose] public def arenaFitsWithRodata (inputs : NativeInputs) (scratch : ScratchSpec)
    (ro : List SpecRodataEntry) : Bool :=
  decide (arenaEndRodataList ro (arenaEndList inputs scratch) < 2 ^ 64)

/-- Initialize a page-strided `SpecArena` holding `ins`, zeroed `scratch`, and immutable `ro`. -/
@[expose] public def SpecArena.init (ins : List (List UInt8)) (scratch : List Nat)
    (ro : List SpecRodataEntry := []) : SpecArena :=
  let (c1, inRegs) := initInputRegions arenaBaseAddr ins
  let (c2, scrRegs) := initScratchRegions c1 scratch
  let (c3, roRegs) := initRodataRegions c2 ro
  { regions := inRegs ++ scrRegs
    roRegions := roRegs
    stackRegions := []
    sp := defaultGuestSp
    arenaLimit := c3
    numInputRegions := inRegs.length
    stackUsed := 0 }

/-- Pure structural lookup of a `.rodata` symbol's base address. -/
@[expose] public def SpecArena.lookupRoAddr (arena : SpecArena) (sym : Sym) : Option (BitVec 64) :=
  let rec go : List SpecRoRegion → Option (BitVec 64)
    | [] => none
    | (name, base, _) :: rest => if name == sym then some base.toBitVec else go rest
  go arena.roRegions

/-- Push a fresh zero-initialized lexical `.stackalloc` frame at `sp'`, charging `size` bytes
against `stackUsed`. -/
@[expose] public def SpecArena.pushStackFrame (arena : SpecArena) (sp' size : Nat) : SpecArena :=
  { arena with
    stackRegions := (UInt64.ofNat sp', List.replicate size 0) :: arena.stackRegions
    sp := sp'
    stackUsed := arena.stackUsed + size }

/-- Pop the innermost lexical `.stackalloc` frame and restore outer `(oldSp, oldUsed)`. -/
@[expose] public def SpecArena.popStackFrame (arena : SpecArena) (oldSp oldUsed : Nat) :
    SpecArena :=
  { arena with
    stackRegions := arena.stackRegions.tail
    sp := oldSp
    stackUsed := oldUsed }

/-- Pure structural exact-length prefix extraction (`none` if `bs.length < len`). -/
@[expose] public def listTakeExact : List UInt8 → Nat → Option (List UInt8)
  | _, 0 => some []
  | [], _ + 1 => none
  | b :: rest, k + 1 => (listTakeExact rest k).map (b :: ·)

/-- Pure structural slice read `bs[off .. off + len)` (`none` if out of bounds). -/
@[expose] public def listReadSlice : List UInt8 → Nat → Nat → Option (List UInt8)
  | bs, 0, len => listTakeExact bs len
  | [], _ + 1, _ => none
  | _ :: rest, off + 1, len => listReadSlice rest off len

/-- Pure structural little-endian overwrite of the first `k` bytes of `bs` with `raw`. -/
@[expose] public def listOverwriteLE : List UInt8 → Nat → Nat → Option (List UInt8)
  | bs, 0, _ => some bs
  | [], _ + 1, _ => none
  | _ :: rest, k + 1, raw =>
    (listOverwriteLE rest k (raw / 256)).map (UInt8.ofNat (raw % 256) :: ·)

/-- Pure structural little-endian overwrite of `len` bytes starting at `off` (`none` if OOB). -/
@[expose] public def listWriteSlice : List UInt8 → Nat → Nat → Nat → Option (List UInt8)
  | bs, 0, len, raw => listOverwriteLE bs len raw
  | [], _ + 1, _, _ => none
  | b :: rest, off + 1, len, raw =>
    (listWriteSlice rest off len raw).map (b :: ·)

/-- Locate the region containing `addr` and read `nb` bytes structurally (`none` if OOB). -/
@[expose] public def loadBytesRegions (regions : List SpecRegion) (addr : UInt64) (nb : Nat) :
    Option (List UInt8) :=
  match regions with
  | [] => none
  | (base, bs) :: rest =>
    if base ≤ addr then
      let off := (addr - base).toNat
      if off < bs.length then
        listReadSlice bs off nb
      else
        loadBytesRegions rest addr nb
    else
      loadBytesRegions rest addr nb

/-- Locate an immutable `.rodata` region containing `addr` and read `nb` bytes structurally. -/
@[expose] public def loadBytesRoRegions (roRegions : List SpecRoRegion) (addr : UInt64)
    (nb : Nat) : Option (List UInt8) :=
  match roRegions with
  | [] => none
  | (_, base, bs) :: rest =>
    if base ≤ addr then
      let off := (addr - base).toNat
      if off < bs.length then
        listReadSlice bs off nb
      else
        loadBytesRoRegions rest addr nb
    else
      loadBytesRoRegions rest addr nb

/-- Locate the mutable region containing `addr` and write `nb` LE bytes of `raw` structurally. -/
@[expose] public def storeBytesRegions (regions : List SpecRegion) (addr : UInt64)
    (nb raw : Nat) : Option (List SpecRegion) :=
  match regions with
  | [] => none
  | (base, bs) :: rest =>
    if base ≤ addr then
      let off := (addr - base).toNat
      if off < bs.length then
        (listWriteSlice bs off nb raw).map fun bs' => (base, bs') :: rest
      else
        (storeBytesRegions rest addr nb raw).map fun rest' => (base, bs) :: rest'
    else
      (storeBytesRegions rest addr nb raw).map fun rest' => (base, bs) :: rest'

/-- Read `nb` bytes from `arena` (searching mutable `regions`, active `stackRegions`, and
immutable `roRegions`). -/
@[expose] public def SpecArena.loadBytes (arena : SpecArena) (addr : UInt64) (nb : Nat) :
    Option (List UInt8) :=
  match loadBytesRegions arena.regions addr nb with
  | some bs => some bs
  | none =>
    match loadBytesRegions arena.stackRegions addr nb with
    | some bs => some bs
    | none => loadBytesRoRegions arena.roRegions addr nb

/-- Pure structural typed load matching `LeanQbe.T.loadVal` / `ArenaMem.loadVal` (+ SLRO &
`.stackalloc` frames). -/
@[expose] public def SpecArena.loadVal (arena : SpecArena) (t : Ty) (addr : BitVec 64) :
    Option (Val t) :=
  let nb := t.bytes
  if nb == 0 then
    match t with
    | .bool => none
    | .bits n => some (ofBits (.bits n) (BitVec.ofNat n 0))
    | .float f => some (ofBits (.float f) (BitVec.ofNat f.width 0))
    | .pair x y => some (ofBits (.pair x y) (BitVec.ofNat (x.size + y.size) 0))
  else
    match arena.loadBytes (UInt64.ofBitVec addr) nb with
    | none => none
    | some bs =>
      match t with
      | .bool =>
        match bs with
        | [b] =>
          if b == 0 then some false
          else if b == 1 then some true
          else none
        | _ => none
      | .bits n => some (ofBits (.bits n) (BitVec.ofNat n (littleEndian bs)))
      | .float f => some (ofBits (.float f) (BitVec.ofNat f.width (littleEndian bs)))
      | .pair x y =>
        some (ofBits (.pair x y) (BitVec.ofNat (x.size + y.size) (littleEndian bs)))

/-- Check whether `addr` falls inside any of the first `skip` regions (read-only input slices). -/
@[expose] public def addrInInputRegions : Nat → List SpecRegion → UInt64 → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => false
  | skip + 1, (base, bs) :: rest, addr =>
    if base ≤ addr && (addr - base).toNat < bs.length then
      true
    else
      addrInInputRegions skip rest addr

/-- Locate the mutable region containing `addr` (rejecting read-only input regions with
`idx < skip`) and write `nb` LE bytes of `raw` structurally. -/
@[expose] public def storeBytesRegionsFrom (skip idx : Nat) (regions : List SpecRegion)
    (addr : UInt64) (nb raw : Nat) : Option (List SpecRegion) :=
  match regions with
  | [] => none
  | (base, bs) :: rest =>
    if base ≤ addr then
      let off := (addr - base).toNat
      if off < bs.length then
        if idx < skip then
          none
        else
          (listWriteSlice bs off nb raw).map fun bs' => (base, bs') :: rest
      else
        (storeBytesRegionsFrom skip (idx + 1) rest addr nb raw).map fun rest' =>
          (base, bs) :: rest'
    else
      (storeBytesRegionsFrom skip (idx + 1) rest addr nb raw).map fun rest' =>
        (base, bs) :: rest'

/-- Pure structural typed store matching `LeanQbe.T.storeMem` / `ArenaMem.storeMem`.
Strictly targets mutable `regions` and active `stackRegions`; writes to immutable `roRegions`
return `none` (SLRO). -/
@[expose] public def SpecArena.storeMem (arena : SpecArena) (t : Ty) (addr : BitVec 64)
    (v : Val t) : Option SpecArena :=
  let nb := t.bytes
  if nb == 0 then
    some arena
  else
    let raw := (toBits t v).toNat
    let uaddr := UInt64.ofBitVec addr
    match storeBytesRegions arena.regions uaddr nb raw with
    | some regs' => some { arena with regions := regs' }
    | none =>
      match storeBytesRegions arena.stackRegions uaddr nb raw with
      | some sregs' => some { arena with stackRegions := sregs' }
      | none => none

/-- Mode S SFI typed store: identical to `SpecArena.storeMem`, except writes targeting read-only
input slices (`idx < arena.numInputRegions`) always fail with `none` (trapping `.oobMem`). -/
@[expose] public def SpecArena.storeMemSfi (arena : SpecArena) (t : Ty) (addr : BitVec 64)
    (v : Val t) : Option SpecArena :=
  let nb := t.bytes
  if nb == 0 then
    some arena
  else
    let uaddr := UInt64.ofBitVec addr
    if addrInInputRegions arena.numInputRegions arena.regions uaddr then
      none
    else
      let raw := (toBits t v).toNat
      match storeBytesRegionsFrom arena.numInputRegions 0 arena.regions uaddr nb raw with
      | some regs' => some { arena with regions := regs' }
      | none =>
        match storeBytesRegions arena.stackRegions uaddr nb raw with
        | some sregs' => some { arena with stackRegions := sregs' }
        | none => none

/-- Evaluate a C ABI argument against `SpecArena`. -/
@[expose] public def SpecArena.evalNativeArg (arena : SpecArena) (numInputs : Nat) :
    NativeArg → BitVec 64
  | .imm v => v.toBitVec
  | .ptr i =>
    if i < numInputs then
      match listGet? arena.regions i with
      | some (p, _) => p.toBitVec
      | none => 0#64
    else 0#64
  | .len i =>
    if i < numInputs then
      match listGet? arena.regions i with
      | some (_, bs) => BitVec.ofNat 64 bs.length
      | none => 0#64
    else 0#64
  | .scratchPtr j =>
    match listGet? arena.regions (numInputs + j) with
    | some (p, _) => p.toBitVec
    | none => 0#64
  | .scratchLen j =>
    match listGet? arena.regions (numInputs + j) with
    | some (_, bs) => BitVec.ofNat 64 bs.length
    | none => 0#64

/-- Evaluate all C ABI arguments against `SpecArena`. -/
@[expose] public def SpecArena.evalNativeArgs (arena : SpecArena) (numInputs : Nat) :
    (args : List NativeArg) → Tup Val (nativeSig args)
  | [] => ()
  | a :: rest => (arena.evalNativeArg numInputs a, arena.evalNativeArgs numInputs rest)

/-- Pure structural read-back of scratch output slices `(scratchIdx, byteLen)`. -/
@[expose] public def SpecArena.readOutsList (arena : SpecArena) (numInputs : Nat) :
    List (Nat × Nat) → Option (List (List UInt8))
  | [] => some []
  | (j, len) :: rest =>
    match listGet? arena.regions (numInputs + j) with
    | none => none
    | some (_, bs) =>
      match listTakeExact bs len with
      | none => none
      | some out => (arena.readOutsList numInputs rest).map (out :: ·)

/-- Read back ABI output slices as `NativeOutputs`. -/
@[expose] public def SpecArena.readOuts (arena : SpecArena) (numInputs : Nat)
    (outsSpec : Array (Nat × Nat)) : Option NativeOutputs :=
  (arena.readOutsList numInputs outsSpec.toList).map List.toArray

/-- Pure structural linear function lookup over `List FlatFn` (supports arbitrary arity `>6`
internal callees; zero `termination_by`/`HashMap`). -/
@[expose] public def lookupFnList (fns : List FlatFn) (f : Sym) (as bs : List Ty) :
    Option (TFlat bs) :=
  match fns with
  | [] => none
  | fn :: rest =>
    if fn.name == f then
      if Ty.listBeq fn.as as && Ty.listBeq fn.rs bs then
        match listTyDecEq fn.rs bs with
        | isTrue hrs => some (hrs ▸ fn.body)
        | isFalse _ => none
      else none
    else
      lookupFnList rest f as bs

/-! ## 3. Mode V: Pure Structurally-Recursive Backedge/Call-Fuelled Interpreter -/

/-- Internal execution result of `interpBackedge` over `SpecArena` (including lexical
`.stackalloc` `done` continuation exits matching `FlatInterp.CoreResult`). -/
public inductive BackedgeResult (rs : List Ty) where
  | ok (res : Tup Val rs) (arena : SpecArena)
  | done (ts : List Ty) (args : Tup Val ts) (arena : SpecArena)
  | outOfFuel
  | ub
  | exit (f : Sym) {as : List Ty} (args : Tup Val as) (arena : SpecArena)

/-- Pure structural straight-line executor over `TFlat rs` (`TFlat.rec`, zero fuel decrement on
straight-line ops; supports `.roAddr`, lexical `.stackalloc`, and arbitrary-arity `.call` /
`.callTable`; delegates `.jump` to `onJump` and `.call`/`.callTable` to `onCall`). -/
@[expose] public def evalStraight {rs : List Ty}
    (onJump : Option (List Ty) → List (GroupFrame rs) → List ((t : Ty) × Val t) → TFlat rs →
      SpecArena → BackedgeResult rs)
    (onCall : Sym → (as bs : List Ty) → Tup Val as → SpecArena → BackedgeResult bs)
    (doneSig? : Option (List Ty)) (ls : List (GroupFrame rs))
    (vs : List ((t : Ty) × Val t)) (arena : SpecArena) :
    TFlat rs → BackedgeResult rs
  | .let_ op k =>
    match specEvalOp vs op with
    | some r => evalStraight onJump onCall doneSig? ls (pushTup r vs) arena k
    | none => .ub
  | .roAddr sym k =>
    match arena.lookupRoAddr sym with
    | some p => evalStraight onJump onCall doneSig? ls (⟨i64, p⟩ :: vs) arena k
    | none => .ub
  | .load t a k =>
    match specEvalArg vs a with
    | some a_val =>
      match arena.loadVal t a_val with
      | some v => evalStraight onJump onCall doneSig? ls (⟨t, v⟩ :: vs) arena k
      | none => .ub
    | none => .ub
  | .store (t := t) v a k =>
    match specEvalArg vs v, specEvalArg vs a with
    | some v_val, some a_val =>
      match arena.storeMem t a_val v_val with
      | some arena' => evalStraight onJump onCall doneSig? ls vs arena' k
      | none => .ub
    | _, _ => .ub
  | .call f (as := as) bs args k _ =>
    match specEvalArgs vs args with
    | some vargs =>
      match onCall f as bs vargs arena with
      | .ok rets arena' => evalStraight onJump onCall doneSig? ls (pushTup rets vs) arena' k
      | .done _ _ _ => .ub
      | .outOfFuel => .outOfFuel
      | .ub => .ub
      | .exit sym eargs arena' => .exit sym eargs arena'
    | none => .ub
  | .callTable tbl (as := as) bs idx args k =>
    match specEvalArg vs idx, specEvalArgs vs args with
    | some vidx, some vargs =>
      match listGet? tbl.targets vidx.toNat with
      | some f =>
        match onCall f as bs vargs arena with
        | .ok rets arena' => evalStraight onJump onCall doneSig? ls (pushTup rets vs) arena' k
        | .done _ _ _ => .ub
        | .outOfFuel => .outOfFuel
        | .ub => .ub
        | .exit sym eargs arena' => .exit sym eargs arena'
      | none => .ub
    | _, _ => .ub
  | .stackalloc size align ts body k =>
    if checkStackAllocOk size align then
      match nextSpecStackSp arena.sp size with
      | some (sp', p) =>
        if arena.arenaLimit + stackGuardBytes ≤ sp' &&
           arena.stackUsed + size ≤ defaultSfiStackBytes then
          let arenaAll := arena.pushStackFrame sp' size
          match evalStraight onJump onCall (some ts) [] (⟨i64, p⟩ :: vs) arenaAll body with
          | .done ts' vargs arenaOut =>
            let arenaPop := arenaOut.popStackFrame arena.sp arena.stackUsed
            match listTyDecEq ts' ts with
            | isTrue hts =>
              let vargs' : Tup Val ts := hts ▸ vargs
              evalStraight onJump onCall doneSig? ls (pushTup vargs' vs) arenaPop k
            | isFalse _ => .ub
          | .ok rets arenaOut => .ok rets (arenaOut.popStackFrame arena.sp arena.stackUsed)
          | .outOfFuel => .outOfFuel
          | .ub => .ub
          | .exit sym eargs arenaOut =>
            .exit sym eargs (arenaOut.popStackFrame arena.sp arena.stackUsed)
        else .outOfFuel
      | none => .outOfFuel
    else .ub
  | .jnz c t e =>
    match specEvalArg vs c with
    | some true => evalStraight onJump onCall doneSig? ls vs arena t
    | some false => evalStraight onJump onCall doneSig? ls vs arena e
    | none => .ub
  | .jump (ts := ts) j args =>
    match specEvalArgs vs args with
    | some vargs =>
      match specLookupLabel ls j with
      | some ⟨ts', b, vs_tgt, ls_tgt⟩ =>
        match listTyDecEq ts' ts with
        | isTrue hts =>
          let vargs' : Tup Val ts' := hts ▸ vargs
          onJump doneSig? ls_tgt (pushTup vargs' vs_tgt) b arena
        | isFalse _ => .ub
      | none =>
        match doneSig? with
        | some tsDone =>
          if j == frameEntriesCount ls then
            match listTyDecEq tsDone ts with
            | isTrue hts => .done tsDone (hts ▸ vargs) arena
            | isFalse _ => .ub
          else .ub
        | none => .ub
    | none => .ub
  | .ret vs' =>
    match specEvalArgs vs vs' with
    | some rets => .ok rets arena
    | none => .ub
  | .exit f args =>
    match specEvalArgs vs args with
    | some eargs => .exit f eargs arena
    | none => .ub
  | .hlt | .fnAddr _ _ | .callInd _ _ _ _ => .ub
  | .group bodies k =>
    let frame := specGroupFrame bodies vs
    evalStraight onJump onCall doneSig? (frame :: ls) vs arena k

/-- Pure structurally-recursive backedge/call-fuelled interpreter (`Nat.rec` outer fuel,
`TFlat.rec` inner straight-line execution). Decrements `fuel` strictly on `.jump`, `.call`,
and `.callTable`. -/
@[expose] public def interpBackedge (fns : List FlatFn) :
    Nat → {rs : List Ty} → Option (List Ty) → List (GroupFrame rs) →
    List ((t : Ty) × Val t) → TFlat rs → SpecArena → BackedgeResult rs
  | 0, _, doneSig?, ls, vs, tf, arena =>
    evalStraight (fun _ _ _ _ _ => .outOfFuel) (fun _ _ _ _ _ => .outOfFuel)
      doneSig? ls vs arena tf
  | fuel + 1, _, doneSig?, ls, vs, tf, arena =>
    evalStraight
      (fun d' ls' vs' b' arena' => interpBackedge fns fuel d' ls' vs' b' arena')
      (fun f as bs vargs arena' =>
        match lookupFnList fns f as bs with
        | some calleeTf => interpBackedge fns fuel none [] (pushTup vargs []) calleeTf arena'
        | none => .ub)
      doneSig? ls vs arena tf

/-- Execute a decoded `DecodedFlatModule` entry point under Mode V backedge/call fuel. -/
@[expose] public def interpBackedgeCall (dm : DecodedFlatModule) (fn : Sym) (abi : NativeAbi)
    (ins : Array SizedBytes) (fuel : Nat) : InterpCallResult :=
  let inLists := ins.toList.map SizedBytes.toList
  let inArr : NativeInputs := inLists.toArray
  if abi.wellFormed inArr.size && arenaFitsWithRodata inArr abi.scratch dm.rodata then
    match lookupFnList dm.fns fn (nativeSig abi.args.toList) [i64] with
    | some body =>
      let arena0 := SpecArena.init inLists abi.scratch.toList dm.rodata
      let args := arena0.evalNativeArgs inLists.length abi.args.toList
      match interpBackedge dm.fns fuel none [] (pushTup args []) body arena0 with
      | .ok rets arena' =>
        match arena'.readOuts inLists.length abi.outs with
        | some outs => .ok ⟨rets.1, outs⟩
        | none => .badAbi
      | .done _ _ _ => .ub
      | .outOfFuel => .outOfFuel
      | .ub => .ub
      | .exit _ _ _ => .ub
    | none => .badAbi
  else
    .badAbi

/-- Backedge/call-fuelled structural interpreter on `FlatModule` bytes over `SizedBytes`. -/
@[expose] public def interpFlatBytesBackedge (prog : SizedBytes) (fn : Sym) (abi : NativeAbi)
    (ins : Array SizedBytes) (fuel : Nat) : InterpCallResult :=
  match decodeFlatBytes prog with
  | some dm => interpBackedgeCall dm fn abi ins fuel
  | none => .badAbi

/-- Backedge/call-fuelled structural interpreter on `LQB0\x01`-framed `SizedBytes`. -/
@[expose] public def interpLqb0BytesBackedge (prog : SizedBytes) (fn : Sym) (abi : NativeAbi)
    (ins : Array SizedBytes) (fuel : Nat) : InterpCallResult :=
  match decodeLqb0FlatBytes prog with
  | some dm => interpBackedgeCall dm fn abi ins fuel
  | none => .badAbi

/-- Mode V proof-carrying UB-freedom witness: `(prog, fn, abi, ins)` terminates cleanly with
`.ok obs` at some finite backedge/call fuel (by `interpFlatBytesBackedge_mono`, this rules out
`.ub` and `.badAbi` at EVERY fuel budget). -/
@[expose] public def FlatCallSafe (prog : SizedBytes) (fn : Sym) (abi : NativeAbi)
    (ins : Array SizedBytes) : Prop :=
  ∃ (k : Nat) (obs : NativeObs), interpFlatBytesBackedge prog fn abi ins k = .ok obs

/-- Mode V proof-carrying UB-freedom witness for `LQB0\x01`-framed programs. -/
@[expose] public def Lqb0CallSafe (prog : SizedBytes) (fn : Sym) (abi : NativeAbi)
    (ins : Array SizedBytes) : Prop :=
  ∃ (k : Nat) (obs : NativeObs), interpLqb0BytesBackedge prog fn abi ins k = .ok obs

/-- **Mode V Canonical Trigger (`runVerifiedFlatNat`, Zero-SFI Proof-Carrying):**
Accepts an erased `Prop` UB-freedom witness `_hSafe : FlatCallSafe prog fn abi ins`.
Reduces by pure $\beta\delta\iota\zeta$ identically to `interpFlatBytesBackedge`. -/
@[expose] public def runVerifiedFlatNat (prog : SizedBytes) (fn : Sym) (abi : NativeAbi)
    (ins : Array SizedBytes) (fuel : Nat)
    (_hSafe : FlatCallSafe prog fn abi ins) : InterpCallResult :=
  interpFlatBytesBackedge prog fn abi ins fuel

/-- **Mode V `LQB0\x01` Trigger (`runVerifiedLqb0Nat`):**
`LQB0\x01`-framed counterpart of `runVerifiedFlatNat`. -/
@[expose] public def runVerifiedLqb0Nat (prog : SizedBytes) (fn : Sym) (abi : NativeAbi)
    (ins : Array SizedBytes) (fuel : Nat)
    (_hSafe : Lqb0CallSafe prog fn abi ins) : InterpCallResult :=
  interpLqb0BytesBackedge prog fn abi ins fuel

/-! ## 4. Mode S: Total SFI Sandboxed Interpreter (Zero UB by Type) -/

/-- Explicit trap classification for Mode S total SFI execution. -/
public inductive SfiTrapKind where
  | oobMem
  | divByZero
  | callDepth
  | illegalOp
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Internal execution result of Mode S SFI interpreter (no `.ub` constructor!). -/
public inductive SfiExecResult (rs : List Ty) where
  | ok (res : Tup Val rs) (arena : SpecArena)
  | done (ts : List Ty) (args : Tup Val ts) (arena : SpecArena)
  | trapped (kind : SfiTrapKind)
  | outOfFuel

/-- Top-level call outcome of Mode S total SFI execution (no `.ub` constructor!). -/
public inductive SfiCallResult where
  | ok (obs : NativeObs)
  | trapped (kind : SfiTrapKind)
  | outOfFuel
  | badAbi
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Default SFI call-stack depth bound for `runSafeFlatNat`. -/
@[expose] public def defaultSfiCallDepth : Nat := 256

/-- Classify an undefined `OpCode` trap as `.divByZero` (for `udiv`/`sdiv`/`urem`/`srem`) or
`.illegalOp`. -/
@[expose] public def classifyOpTrap {sig rs : List Ty} : OpCode sig rs → SfiTrapKind
  | .udiv _ | .sdiv _ | .urem _ | .srem _ => .divByZero
  | _ => .illegalOp

/-- Total SFI operation evaluation distinguishing div-by-zero/overflow from illegal ops. -/
@[expose] public def sfiEvalOp (vs : List ((t : Ty) × Val t)) {rs : List Ty} (op : Op K rs) :
    Except SfiTrapKind (Tup Val rs) :=
  match specEvalArgs vs op.args with
  | none => .error .illegalOp
  | some args =>
    match op.code.eval? args with
    | some r => .ok r
    | none => .error (classifyOpTrap op.code)

/-- Pure structural straight-line SFI executor (`TFlat.rec`, zero UB: OOB / `.rodata` writes /
stack overflow trap `.oobMem`, div/rem-by-zero & `INT_MIN / -1` trap `.divByZero`, call-stack
limit traps `.callDepth`). -/
@[expose] public def evalStraightSfi {rs : List Ty} (depth : Nat)
    (onJump : Option (List Ty) → List (GroupFrame rs) → List ((t : Ty) × Val t) → TFlat rs →
      SpecArena → SfiExecResult rs)
    (onCall : Nat → Sym → (as bs : List Ty) → Tup Val as → SpecArena → SfiExecResult bs)
    (doneSig? : Option (List Ty)) (ls : List (GroupFrame rs))
    (vs : List ((t : Ty) × Val t)) (arena : SpecArena) :
    TFlat rs → SfiExecResult rs
  | .let_ op k =>
    match sfiEvalOp vs op with
    | .ok r => evalStraightSfi depth onJump onCall doneSig? ls (pushTup r vs) arena k
    | .error kind => .trapped kind
  | .roAddr sym k =>
    match arena.lookupRoAddr sym with
    | some p => evalStraightSfi depth onJump onCall doneSig? ls (⟨i64, p⟩ :: vs) arena k
    | none => .trapped .illegalOp
  | .load t a k =>
    match specEvalArg vs a with
    | some a_val =>
      match arena.loadVal t a_val with
      | some v => evalStraightSfi depth onJump onCall doneSig? ls (⟨t, v⟩ :: vs) arena k
      | none => .trapped .oobMem
    | none => .trapped .illegalOp
  | .store (t := t) v a k =>
    match specEvalArg vs v, specEvalArg vs a with
    | some v_val, some a_val =>
      match arena.storeMemSfi t a_val v_val with
      | some arena' => evalStraightSfi depth onJump onCall doneSig? ls vs arena' k
      | none => .trapped .oobMem
    | _, _ => .trapped .illegalOp
  | .call f (as := as) bs args k _ =>
    match specEvalArgs vs args with
    | none => .trapped .illegalOp
    | some vargs =>
      match depth with
      | 0 => .trapped .callDepth
      | depth' + 1 =>
        match onCall depth' f as bs vargs arena with
        | .ok rets arena' =>
          evalStraightSfi depth onJump onCall doneSig? ls (pushTup rets vs) arena' k
        | .done _ _ _ => .trapped .illegalOp
        | .trapped kind => .trapped kind
        | .outOfFuel => .outOfFuel
  | .callTable tbl (as := as) bs idx args k =>
    match specEvalArg vs idx, specEvalArgs vs args with
    | some vidx, some vargs =>
      match listGet? tbl.targets vidx.toNat with
      | none => .trapped .illegalOp
      | some f =>
        match depth with
        | 0 => .trapped .callDepth
        | depth' + 1 =>
          match onCall depth' f as bs vargs arena with
          | .ok rets arena' =>
            evalStraightSfi depth onJump onCall doneSig? ls (pushTup rets vs) arena' k
          | .done _ _ _ => .trapped .illegalOp
          | .trapped kind => .trapped kind
          | .outOfFuel => .outOfFuel
    | _, _ => .trapped .illegalOp
  | .stackalloc size align ts body k =>
    if checkStackAllocOk size align then
      match nextSpecStackSp arena.sp size with
      | some (sp', p) =>
        if arena.arenaLimit + stackGuardBytes ≤ sp' &&
           arena.stackUsed + size ≤ defaultSfiStackBytes then
          let arenaAll := arena.pushStackFrame sp' size
          match evalStraightSfi depth onJump onCall (some ts) [] (⟨i64, p⟩ :: vs) arenaAll body with
          | .done ts' vargs arenaOut =>
            let arenaPop := arenaOut.popStackFrame arena.sp arena.stackUsed
            match listTyDecEq ts' ts with
            | isTrue hts =>
              let vargs' : Tup Val ts := hts ▸ vargs
              evalStraightSfi depth onJump onCall doneSig? ls (pushTup vargs' vs) arenaPop k
            | isFalse _ => .trapped .illegalOp
          | .ok rets arenaOut => .ok rets (arenaOut.popStackFrame arena.sp arena.stackUsed)
          | .trapped kind => .trapped kind
          | .outOfFuel => .outOfFuel
        else .trapped .oobMem
      | none => .trapped .oobMem
    else .trapped .illegalOp
  | .jnz c t e =>
    match specEvalArg vs c with
    | some true => evalStraightSfi depth onJump onCall doneSig? ls vs arena t
    | some false => evalStraightSfi depth onJump onCall doneSig? ls vs arena e
    | none => .trapped .illegalOp
  | .jump (ts := ts) j args =>
    match specEvalArgs vs args with
    | some vargs =>
      match specLookupLabel ls j with
      | some ⟨ts', b, vs_tgt, ls_tgt⟩ =>
        match listTyDecEq ts' ts with
        | isTrue hts =>
          let vargs' : Tup Val ts' := hts ▸ vargs
          onJump doneSig? ls_tgt (pushTup vargs' vs_tgt) b arena
        | isFalse _ => .trapped .illegalOp
      | none =>
        match doneSig? with
        | some tsDone =>
          if j == frameEntriesCount ls then
            match listTyDecEq tsDone ts with
            | isTrue hts => .done tsDone (hts ▸ vargs) arena
            | isFalse _ => .trapped .illegalOp
          else .trapped .illegalOp
        | none => .trapped .illegalOp
    | none => .trapped .illegalOp
  | .ret vs' =>
    match specEvalArgs vs vs' with
    | some rets => .ok rets arena
    | none => .trapped .illegalOp
  | .exit _ _ => .trapped .illegalOp
  | .hlt | .fnAddr _ _ | .callInd _ _ _ _ => .trapped .illegalOp
  | .group bodies k =>
    let frame := specGroupFrame bodies vs
    evalStraightSfi depth onJump onCall doneSig? (frame :: ls) vs arena k

/-- Pure structurally-recursive Mode S total SFI interpreter (`Nat.rec` on `fuel`,
`TFlat.rec` on `tf`, with bounded call depth `depth`). -/
@[expose] public def interpSfiBackedge (fns : List FlatFn) :
    Nat → Nat → {rs : List Ty} → Option (List Ty) → List (GroupFrame rs) →
    List ((t : Ty) × Val t) → TFlat rs → SpecArena → SfiExecResult rs
  | 0, depth, _, doneSig?, ls, vs, tf, arena =>
    evalStraightSfi depth
      (fun _ _ _ _ _ => .outOfFuel) (fun _ _ _ _ _ _ => .outOfFuel) doneSig? ls vs arena tf
  | fuel + 1, depth, _, doneSig?, ls, vs, tf, arena =>
    evalStraightSfi depth
      (fun d' ls' vs' b' arena' => interpSfiBackedge fns fuel depth d' ls' vs' b' arena')
      (fun depth' f as bs vargs arena' =>
        match lookupFnList fns f as bs with
        | some calleeTf =>
          interpSfiBackedge fns fuel depth' none [] (pushTup vargs []) calleeTf arena'
        | none => .trapped .illegalOp)
      doneSig? ls vs arena tf

/-- Execute a decoded `DecodedFlatModule` entry point under Mode S total SFI semantics. -/
@[expose] public def interpSfiBackedgeCall (dm : DecodedFlatModule) (fn : Sym) (abi : NativeAbi)
    (ins : Array SizedBytes) (fuel : Nat) (maxDepth : Nat := defaultSfiCallDepth) :
    SfiCallResult :=
  let inLists := ins.toList.map SizedBytes.toList
  let inArr : NativeInputs := inLists.toArray
  if abi.wellFormed inArr.size && arenaFitsWithRodata inArr abi.scratch dm.rodata then
    match lookupFnList dm.fns fn (nativeSig abi.args.toList) [i64] with
    | some body =>
      let arena0 := SpecArena.init inLists abi.scratch.toList dm.rodata
      let args := arena0.evalNativeArgs inLists.length abi.args.toList
      match interpSfiBackedge dm.fns fuel maxDepth none [] (pushTup args []) body arena0 with
      | .ok rets arena' =>
        match arena'.readOuts inLists.length abi.outs with
        | some outs => .ok ⟨rets.1, outs⟩
        | none => .badAbi
      | .done _ _ _ => .trapped .illegalOp
      | .trapped kind => .trapped kind
      | .outOfFuel => .outOfFuel
    | none => .badAbi
  else
    .badAbi

/-- Total SFI interpreter on `FlatModule` bytes over `SizedBytes` with explicit call-depth bound. -/
@[expose] public def interpFlatBytesSfiBackedge (prog : SizedBytes) (fn : Sym) (abi : NativeAbi)
    (ins : Array SizedBytes) (fuel : Nat) (maxDepth : Nat := defaultSfiCallDepth) :
    SfiCallResult :=
  match decodeFlatBytes prog with
  | some dm => interpSfiBackedgeCall dm fn abi ins fuel maxDepth
  | none => .badAbi

/-- Total SFI interpreter on `LQB0\x01`-framed `SizedBytes` with explicit call-depth bound. -/
@[expose] public def interpLqb0BytesSfiBackedge (prog : SizedBytes) (fn : Sym) (abi : NativeAbi)
    (ins : Array SizedBytes) (fuel : Nat) (maxDepth : Nat := defaultSfiCallDepth) :
    SfiCallResult :=
  match decodeLqb0FlatBytes prog with
  | some dm => interpSfiBackedgeCall dm fn abi ins fuel maxDepth
  | none => .badAbi

/-- **Mode S Canonical Trigger (`runSafeFlatNat`, Sandboxed Total SFI):**
Requires ZERO user safety proofs; traps cleanly on OOB / `.rodata` writes / stack overflow,
div-by-zero/overflow, call-stack overflow, and illegal operations. -/
@[expose] public def runSafeFlatNat (prog : SizedBytes) (fn : Sym) (abi : NativeAbi)
    (ins : Array SizedBytes) (fuel : Nat) : SfiCallResult :=
  interpFlatBytesSfiBackedge prog fn abi ins fuel defaultSfiCallDepth

/-- **Mode S `LQB0\x01` Trigger (`runSafeLqb0Nat`):**
`LQB0\x01`-framed counterpart of `runSafeFlatNat`. -/
@[expose] public def runSafeLqb0Nat (prog : SizedBytes) (fn : Sym) (abi : NativeAbi)
    (ins : Array SizedBytes) (fuel : Nat) : SfiCallResult :=
  interpLqb0BytesSfiBackedge prog fn abi ins fuel defaultSfiCallDepth

/-! ## 5. Monotone-Fuel Upper-Bound & Mode S ↔ Mode V Theorems (`<= std3`) -/

private theorem evalStraight_mono {rs : List Ty}
    {onJump₁ onJump₂ : Option (List Ty) → List (GroupFrame rs) → List ((t : Ty) × Val t) →
      TFlat rs → SpecArena → BackedgeResult rs}
    {onCall₁ onCall₂ : Sym → (as bs : List Ty) → Tup Val as → SpecArena → BackedgeResult bs}
    (hJump : ∀ d ls vs b a, onJump₁ d ls vs b a ≠ .outOfFuel →
      onJump₂ d ls vs b a = onJump₁ d ls vs b a)
    (hCall : ∀ f as bs vargs a, onCall₁ f as bs vargs a ≠ .outOfFuel →
      onCall₂ f as bs vargs a = onCall₁ f as bs vargs a) :
    ∀ (tf : TFlat rs) (doneSig? : Option (List Ty)) (ls : List (GroupFrame rs))
      (vs : List ((t : Ty) × Val t)) (arena : SpecArena),
      evalStraight onJump₁ onCall₁ doneSig? ls vs arena tf ≠ .outOfFuel →
      evalStraight onJump₂ onCall₂ doneSig? ls vs arena tf =
        evalStraight onJump₁ onCall₁ doneSig? ls vs arena tf
  | .let_ op k, d, ls, vs, arena, hne => by
    dsimp only [evalStraight] at hne ⊢
    cases h : specEvalOp vs op with
    | none => rfl
    | some r => rw [h] at hne; exact evalStraight_mono hJump hCall k d _ _ _ hne
  | .roAddr sym k, d, ls, vs, arena, hne => by
    dsimp only [evalStraight] at hne ⊢
    cases h : arena.lookupRoAddr sym with
    | none => rfl
    | some p => rw [h] at hne; exact evalStraight_mono hJump hCall k d _ _ _ hne
  | .load t a k, d, ls, vs, arena, hne => by
    dsimp only [evalStraight] at hne ⊢
    cases ha : specEvalArg vs a with
    | none => rfl
    | some av =>
      rw [ha] at hne; dsimp only at hne ⊢
      cases hl : arena.loadVal t av with
      | none => rfl
      | some v => rw [hl] at hne; exact evalStraight_mono hJump hCall k d _ _ _ hne
  | .store v a k, d, ls, vs, arena, hne => by
    dsimp only [evalStraight] at hne ⊢
    cases hv : specEvalArg vs v with
    | none => rfl
    | some vv =>
      cases ha : specEvalArg vs a with
      | none => rfl
      | some av =>
        rw [hv, ha] at hne; dsimp only at hne ⊢
        cases hs : arena.storeMem _ av vv with
        | none => rfl
        | some arena' => rw [hs] at hne; exact evalStraight_mono hJump hCall k d _ _ _ hne
  | .call f bs args k _, d, ls, vs, arena, hne => by
    dsimp only [evalStraight] at hne ⊢
    cases ha : specEvalArgs vs args with
    | none => rfl
    | some vargs =>
      rw [ha] at hne; dsimp only at hne ⊢
      cases hc : onCall₁ f _ bs vargs arena with
      | outOfFuel => rw [hc] at hne; exact False.elim (hne rfl)
      | ub | done _ _ _ | exit _ _ _ =>
        rw [hCall f _ bs vargs arena (by rw [hc]; intro h; cases h), hc]
      | ok rets arena' =>
        rw [hc] at hne
        rw [hCall f _ bs vargs arena (by rw [hc]; intro h; cases h), hc]
        exact evalStraight_mono hJump hCall k d _ _ _ hne
  | .callTable tbl bs idx args k, d, ls, vs, arena, hne => by
    dsimp only [evalStraight] at hne ⊢
    cases hi : specEvalArg vs idx with
    | none => rfl
    | some vidx =>
      cases ha : specEvalArgs vs args with
      | none => rfl
      | some vargs =>
        rw [hi, ha] at hne; dsimp only at hne ⊢
        cases htgt : listGet? tbl.targets vidx.toNat with
        | none => rfl
        | some f =>
          rw [htgt] at hne; dsimp only at hne ⊢
          cases hc : onCall₁ f _ bs vargs arena with
          | outOfFuel => rw [hc] at hne; exact False.elim (hne rfl)
          | ub | done _ _ _ | exit _ _ _ =>
            rw [hCall f _ bs vargs arena (by rw [hc]; intro h; cases h), hc]
          | ok rets arena' =>
            rw [hc] at hne
            rw [hCall f _ bs vargs arena (by rw [hc]; intro h; cases h), hc]
            exact evalStraight_mono hJump hCall k d _ _ _ hne
  | .stackalloc size align ts body k, d, ls, vs, arena, hne => by
    dsimp only [evalStraight] at hne ⊢
    by_cases hchk : checkStackAllocOk size align = true
    · rw [ite_true_of hchk] at hne
      rw [ite_true_of hchk, ite_true_of hchk]
      cases hsp : nextSpecStackSp arena.sp size with
      | none => rfl
      | some pair =>
        rcases pair with ⟨sp', p⟩
        rw [hsp] at hne; dsimp only at hne ⊢
        by_cases hlim :
            (decide (arena.arenaLimit + stackGuardBytes ≤ sp') &&
              decide (arena.stackUsed + size ≤ defaultSfiStackBytes)) = true
        · rw [ite_true_of hlim] at hne
          rw [ite_true_of hlim, ite_true_of hlim]
          cases hb : evalStraight onJump₁ onCall₁ (some ts) [] (⟨i64, p⟩ :: vs)
              (arena.pushStackFrame sp' size) body with
          | outOfFuel => rw [hb] at hne; exact False.elim (hne rfl)
          | ub | ok _ _ | exit _ _ _ =>
            rw [evalStraight_mono hJump hCall body (some ts) [] _ _ (by rw [hb]; intro h; cases h),
              hb]
          | done ts' vargs arenaOut =>
            rw [hb] at hne
            rw [evalStraight_mono hJump hCall body (some ts) [] _ _ (by rw [hb]; intro h; cases h),
              hb]
            dsimp only at hne ⊢
            cases hdec : listTyDecEq ts' ts with
            | isFalse _ => rfl
            | isTrue hts =>
              rw [hdec] at hne; dsimp only at hne ⊢
              exact evalStraight_mono hJump hCall k d _ _ _ hne
        · rw [ite_false_of hlim] at hne; exact False.elim (hne rfl)
    · rw [ite_false_of hchk, ite_false_of hchk]
  | .jnz c t e, d, ls, vs, arena, hne => by
    dsimp only [evalStraight] at hne ⊢
    cases hc : specEvalArg vs c with
    | none => rfl
    | some b =>
      rw [hc] at hne
      cases b <;> exact evalStraight_mono hJump hCall _ d _ _ _ hne
  | .jump j args, d, ls, vs, arena, hne => by
    dsimp only [evalStraight] at hne ⊢
    cases ha : specEvalArgs vs args with
    | none => rfl
    | some vargs =>
      rw [ha] at hne; dsimp only at hne ⊢
      cases hl : specLookupLabel ls j with
      | none => rfl
      | some entry =>
        rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
        rw [hl] at hne; dsimp only at hne ⊢
        cases hdec : listTyDecEq ts' _ with
        | isFalse _ => rfl
        | isTrue hts =>
          rw [hdec] at hne; dsimp only at hne ⊢
          exact hJump d ls_tgt (pushTup (hts ▸ vargs) vs_tgt) b arena hne
  | .ret _, _, _, _, _, _ => rfl
  | .exit _ _, _, _, _, _, _ => rfl
  | .hlt, _, _, _, _, _ | .fnAddr _ _, _, _, _, _, _ | .callInd _ _ _ _, _, _, _, _, _ => rfl
  | .group bodies k, d, ls, vs, arena, hne => by
    dsimp only [evalStraight] at hne ⊢
    exact evalStraight_mono hJump hCall k d _ _ _ hne

/-- Core fuel monotonicity for `interpBackedge`: any non-`.outOfFuel` result at `fuel₁`
is preserved identically at every `fuel₂ ≥ fuel₁`. -/
public theorem interpBackedge_mono (fns : List FlatFn) :
    ∀ {fuel₁ fuel₂ : Nat}, fuel₁ ≤ fuel₂ →
      ∀ {rs : List Ty} (doneSig? : Option (List Ty)) (ls : List (GroupFrame rs))
        (vs : List ((t : Ty) × Val t)) (tf : TFlat rs) (arena : SpecArena),
        interpBackedge fns fuel₁ doneSig? ls vs tf arena ≠ .outOfFuel →
        interpBackedge fns fuel₂ doneSig? ls vs tf arena =
          interpBackedge fns fuel₁ doneSig? ls vs tf arena
  | 0, 0, _, _, _, _, _, _, _, _ => rfl
  | 0, fuel₂ + 1, _, _, d, ls, vs, tf, arena, hne => by
    dsimp only [interpBackedge] at hne ⊢
    exact evalStraight_mono (fun _ _ _ _ _ h => False.elim (h rfl))
      (fun _ _ _ _ _ h => False.elim (h rfl)) tf d ls vs arena hne
  | fuel₁ + 1, 0, hle, _, _, _, _, _, _, _ => by omega
  | fuel₁ + 1, fuel₂ + 1, hle, _, d, ls, vs, tf, arena, hne => by
    have hf : fuel₁ ≤ fuel₂ := Nat.le_of_succ_le_succ hle
    dsimp only [interpBackedge] at hne ⊢
    refine evalStraight_mono
      (fun d' ls' vs' b' arena' h => interpBackedge_mono fns hf d' ls' vs' b' arena' h)
      (fun f as bs vargs arena' h => ?_) tf d ls vs arena hne
    cases hl : lookupFnList fns f as bs with
    | none => rfl
    | some calleeTf =>
      rw [hl] at h
      exact interpBackedge_mono fns hf none [] (pushTup vargs []) calleeTf arena' h

/-- Monotonicity of `interpBackedgeCall` for all non-`.outOfFuel` outcomes. -/
public theorem interpBackedgeCall_mono {dm : DecodedFlatModule} {fn : Sym} {abi : NativeAbi}
    {ins : Array SizedBytes} {k fuel : Nat} (hle : k ≤ fuel)
    (hne : interpBackedgeCall dm fn abi ins k ≠ .outOfFuel) :
    interpBackedgeCall dm fn abi ins fuel = interpBackedgeCall dm fn abi ins k := by
  unfold interpBackedgeCall at hne ⊢
  dsimp only at hne ⊢
  by_cases hguard :
      (abi.wellFormed (ins.toList.map SizedBytes.toList).toArray.size &&
        arenaFitsWithRodata (ins.toList.map SizedBytes.toList).toArray abi.scratch dm.rodata) = true
  · rw [ite_true_of hguard] at hne
    rw [ite_true_of hguard, ite_true_of hguard]
    cases hlook : lookupFnList dm.fns fn (nativeSig abi.args.toList) [i64] with
    | none => rfl
    | some body =>
      rw [hlook] at hne; dsimp only at hne ⊢
      let inLists := ins.toList.map SizedBytes.toList
      let arena0 := SpecArena.init inLists abi.scratch.toList dm.rodata
      let args := arena0.evalNativeArgs inLists.length abi.args.toList
      have hne_body :
          interpBackedge dm.fns k none [] (pushTup args []) body arena0 ≠ .outOfFuel := by
        intro hof; rw [hof] at hne; exact hne rfl
      rw [interpBackedge_mono dm.fns hle none _ _ _ _ hne_body]
  · rw [ite_false_of hguard, ite_false_of hguard]

/-- Monotone-fuel upper-bound theorem for `interpFlatBytesBackedge`. -/
public theorem interpFlatBytesBackedge_mono {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
    {ins : Array SizedBytes} {k fuel : Nat} (hle : k ≤ fuel)
    (hne : interpFlatBytesBackedge prog fn abi ins k ≠ .outOfFuel) :
    interpFlatBytesBackedge prog fn abi ins fuel = interpFlatBytesBackedge prog fn abi ins k := by
  unfold interpFlatBytesBackedge at hne ⊢
  cases hdec : decodeFlatBytes prog with
  | none => rfl
  | some dm =>
    rw [hdec] at hne
    exact interpBackedgeCall_mono hle hne

/-- Monotone-fuel upper-bound theorem for `interpLqb0BytesBackedge`. -/
public theorem interpLqb0BytesBackedge_mono {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
    {ins : Array SizedBytes} {k fuel : Nat} (hle : k ≤ fuel)
    (hne : interpLqb0BytesBackedge prog fn abi ins k ≠ .outOfFuel) :
    interpLqb0BytesBackedge prog fn abi ins fuel = interpLqb0BytesBackedge prog fn abi ins k := by
  unfold interpLqb0BytesBackedge at hne ⊢
  cases hdec : decodeLqb0FlatBytes prog with
  | none => rfl
  | some dm =>
    rw [hdec] at hne
    exact interpBackedgeCall_mono hle hne

/-- **Monotone-Fuel Upper-Bound Theorem (Mode V Headline):**
If `runVerifiedFlatNat` produces `.ok obs` at backedge/call fuel `k ≤ fuel`, then it produces
the exact same `.ok obs` at `fuel`. -/
public theorem runFlatNat_mono {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
    {ins : Array SizedBytes} {k fuel : Nat} {obs : NativeObs}
    {hSafe : FlatCallSafe prog fn abi ins}
    (hle : k ≤ fuel)
    (hok : runVerifiedFlatNat prog fn abi ins k hSafe = .ok obs) :
    runVerifiedFlatNat prog fn abi ins fuel hSafe = .ok obs := by
  unfold runVerifiedFlatNat at hok ⊢
  rw [interpFlatBytesBackedge_mono hle (by rw [hok]; intro h; cases h), hok]

/-- Uniqueness of non-`.outOfFuel` outcomes of `interpFlatBytesBackedge` across all fuel budgets. -/
public theorem interpFlatBytesBackedge_det {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
    {ins : Array SizedBytes} {f₁ f₂ : Nat} {r₁ r₂ : InterpCallResult}
    (h1 : interpFlatBytesBackedge prog fn abi ins f₁ = r₁) (hne1 : r₁ ≠ .outOfFuel)
    (h2 : interpFlatBytesBackedge prog fn abi ins f₂ = r₂) (hne2 : r₂ ≠ .outOfFuel) :
    r₁ = r₂ := by
  rcases Nat.le_total f₁ f₂ with hle | hle
  · rw [← h2, interpFlatBytesBackedge_mono hle (h1 ▸ hne1), h1]
  · rw [← h1, interpFlatBytesBackedge_mono hle (h2 ▸ hne2), h2]

/-- Mode V UB-freedom guarantee: `FlatCallSafe` rules out `.ub` and `.badAbi` at EVERY fuel. -/
public theorem runVerifiedFlatNat_never_ub {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
    {ins : Array SizedBytes} (fuel : Nat) (hSafe : FlatCallSafe prog fn abi ins) :
    runVerifiedFlatNat prog fn abi ins fuel hSafe ≠ .ub ∧
    runVerifiedFlatNat prog fn abi ins fuel hSafe ≠ .badAbi := by
  obtain ⟨k, obs, hk⟩ := hSafe
  constructor
  · intro hub
    have heq := interpFlatBytesBackedge_det hk (by intro h; cases h) hub (by intro h; cases h)
    cases heq
  · intro hbad
    have heq := interpFlatBytesBackedge_det hk (by intro h; cases h) hbad (by intro h; cases h)
    cases heq

/-- Mode V uniqueness across any two fuel budgets returning `.ok`. -/
public theorem runVerifiedFlatNat_unique {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
    {ins : Array SizedBytes} {f₁ f₂ : Nat} {obs₁ obs₂ : NativeObs}
    {hSafe : FlatCallSafe prog fn abi ins}
    (h1 : runVerifiedFlatNat prog fn abi ins f₁ hSafe = .ok obs₁)
    (h2 : runVerifiedFlatNat prog fn abi ins f₂ hSafe = .ok obs₂) :
    obs₁ = obs₂ := by
  have heq := interpFlatBytesBackedge_det h1 (by intro h; cases h) h2 (by intro h; cases h)
  cases heq; rfl

/-- Monotone-fuel upper-bound theorem for `runVerifiedLqb0Nat`. -/
public theorem runVerifiedLqb0Nat_mono {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
    {ins : Array SizedBytes} {k fuel : Nat} {obs : NativeObs}
    {hSafe : Lqb0CallSafe prog fn abi ins}
    (hle : k ≤ fuel)
    (hok : runVerifiedLqb0Nat prog fn abi ins k hSafe = .ok obs) :
    runVerifiedLqb0Nat prog fn abi ins fuel hSafe = .ok obs := by
  unfold runVerifiedLqb0Nat at hok ⊢
  rw [interpLqb0BytesBackedge_mono hle (by rw [hok]; intro h; cases h), hok]

/-! ### Mode S Monotonicity & Mode S → Mode V Agreement -/

private theorem evalStraightSfi_mono {rs : List Ty} (depth : Nat)
    {onJump₁ onJump₂ : Option (List Ty) → List (GroupFrame rs) → List ((t : Ty) × Val t) →
      TFlat rs → SpecArena → SfiExecResult rs}
    {onCall₁ onCall₂ : Nat → Sym → (as bs : List Ty) → Tup Val as → SpecArena → SfiExecResult bs}
    (hJump : ∀ d ls vs b a, onJump₁ d ls vs b a ≠ .outOfFuel →
      onJump₂ d ls vs b a = onJump₁ d ls vs b a)
    (hCall : ∀ dep f as bs vargs a, onCall₁ dep f as bs vargs a ≠ .outOfFuel →
      onCall₂ dep f as bs vargs a = onCall₁ dep f as bs vargs a) :
    ∀ (tf : TFlat rs) (doneSig? : Option (List Ty)) (ls : List (GroupFrame rs))
      (vs : List ((t : Ty) × Val t)) (arena : SpecArena),
      evalStraightSfi depth onJump₁ onCall₁ doneSig? ls vs arena tf ≠ .outOfFuel →
      evalStraightSfi depth onJump₂ onCall₂ doneSig? ls vs arena tf =
        evalStraightSfi depth onJump₁ onCall₁ doneSig? ls vs arena tf
  | .let_ op k, d, ls, vs, arena, hne => by
    dsimp only [evalStraightSfi] at hne ⊢
    cases h : sfiEvalOp vs op with
    | error _ => rfl
    | ok r => rw [h] at hne; exact evalStraightSfi_mono depth hJump hCall k d _ _ _ hne
  | .roAddr sym k, d, ls, vs, arena, hne => by
    dsimp only [evalStraightSfi] at hne ⊢
    cases h : arena.lookupRoAddr sym with
    | none => rfl
    | some p => rw [h] at hne; exact evalStraightSfi_mono depth hJump hCall k d _ _ _ hne
  | .load t a k, d, ls, vs, arena, hne => by
    dsimp only [evalStraightSfi] at hne ⊢
    cases ha : specEvalArg vs a with
    | none => rfl
    | some av =>
      rw [ha] at hne; dsimp only at hne ⊢
      cases hl : arena.loadVal t av with
      | none => rfl
      | some v => rw [hl] at hne; exact evalStraightSfi_mono depth hJump hCall k d _ _ _ hne
  | .store v a k, d, ls, vs, arena, hne => by
    dsimp only [evalStraightSfi] at hne ⊢
    cases hv : specEvalArg vs v with
    | none => rfl
    | some vv =>
      cases ha : specEvalArg vs a with
      | none => rfl
      | some av =>
        rw [hv, ha] at hne; dsimp only at hne ⊢
        cases hs : arena.storeMemSfi _ av vv with
        | none => rfl
        | some arena' => rw [hs] at hne; exact evalStraightSfi_mono depth hJump hCall k d _ _ _ hne
  | .call f bs args k _, d, ls, vs, arena, hne => by
    dsimp only [evalStraightSfi] at hne ⊢
    cases ha : specEvalArgs vs args with
    | none => rfl
    | some vargs =>
      rw [ha] at hne; dsimp only at hne ⊢
      cases depth with
      | zero => rfl
      | succ depth' =>
        dsimp only at hne ⊢
        cases hc : onCall₁ depth' f _ bs vargs arena with
        | outOfFuel => rw [hc] at hne; exact False.elim (hne rfl)
        | trapped _ | done _ _ _ =>
          rw [hCall depth' f _ bs vargs arena (by rw [hc]; intro h; cases h), hc]
        | ok rets arena' =>
          rw [hc] at hne
          rw [hCall depth' f _ bs vargs arena (by rw [hc]; intro h; cases h), hc]
          exact evalStraightSfi_mono (depth' + 1) hJump hCall k d _ _ _ hne
  | .callTable tbl bs idx args k, d, ls, vs, arena, hne => by
    dsimp only [evalStraightSfi] at hne ⊢
    cases hi : specEvalArg vs idx with
    | none => rfl
    | some vidx =>
      cases ha : specEvalArgs vs args with
      | none => rfl
      | some vargs =>
        rw [hi, ha] at hne; dsimp only at hne ⊢
        cases htgt : listGet? tbl.targets vidx.toNat with
        | none => rfl
        | some f =>
          rw [htgt] at hne; dsimp only at hne ⊢
          cases depth with
          | zero => rfl
          | succ depth' =>
            dsimp only at hne ⊢
            cases hc : onCall₁ depth' f _ bs vargs arena with
            | outOfFuel => rw [hc] at hne; exact False.elim (hne rfl)
            | trapped _ | done _ _ _ =>
              rw [hCall depth' f _ bs vargs arena (by rw [hc]; intro h; cases h), hc]
            | ok rets arena' =>
              rw [hc] at hne
              rw [hCall depth' f _ bs vargs arena (by rw [hc]; intro h; cases h), hc]
              exact evalStraightSfi_mono (depth' + 1) hJump hCall k d _ _ _ hne
  | .stackalloc size align ts body k, d, ls, vs, arena, hne => by
    dsimp only [evalStraightSfi] at hne ⊢
    by_cases hchk : checkStackAllocOk size align = true
    · rw [ite_true_of hchk] at hne
      rw [ite_true_of hchk, ite_true_of hchk]
      cases hsp : nextSpecStackSp arena.sp size with
      | none => rfl
      | some pair =>
        rcases pair with ⟨sp', p⟩
        rw [hsp] at hne; dsimp only at hne ⊢
        by_cases hlim :
            (decide (arena.arenaLimit + stackGuardBytes ≤ sp') &&
              decide (arena.stackUsed + size ≤ defaultSfiStackBytes)) = true
        · rw [ite_true_of hlim] at hne
          rw [ite_true_of hlim, ite_true_of hlim]
          cases hb : evalStraightSfi depth onJump₁ onCall₁ (some ts) [] (⟨i64, p⟩ :: vs)
              (arena.pushStackFrame sp' size) body with
          | outOfFuel => rw [hb] at hne; exact False.elim (hne rfl)
          | trapped _ | ok _ _ =>
            rw [evalStraightSfi_mono depth hJump hCall body (some ts) [] _ _
              (by rw [hb]; intro h; cases h), hb]
          | done ts' vargs arenaOut =>
            rw [hb] at hne
            rw [evalStraightSfi_mono depth hJump hCall body (some ts) [] _ _
              (by rw [hb]; intro h; cases h), hb]
            dsimp only at hne ⊢
            cases hdec : listTyDecEq ts' ts with
            | isFalse _ => rfl
            | isTrue hts =>
              rw [hdec] at hne; dsimp only at hne ⊢
              exact evalStraightSfi_mono depth hJump hCall k d _ _ _ hne
        · rw [ite_false_of hlim, ite_false_of hlim]
    · rw [ite_false_of hchk, ite_false_of hchk]
  | .jnz c t e, d, ls, vs, arena, hne => by
    dsimp only [evalStraightSfi] at hne ⊢
    cases hc : specEvalArg vs c with
    | none => rfl
    | some b =>
      rw [hc] at hne
      cases b <;> exact evalStraightSfi_mono depth hJump hCall _ d _ _ _ hne
  | .jump j args, d, ls, vs, arena, hne => by
    dsimp only [evalStraightSfi] at hne ⊢
    cases ha : specEvalArgs vs args with
    | none => rfl
    | some vargs =>
      rw [ha] at hne; dsimp only at hne ⊢
      cases hl : specLookupLabel ls j with
      | none => rfl
      | some entry =>
        rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
        rw [hl] at hne; dsimp only at hne ⊢
        cases hdec : listTyDecEq ts' _ with
        | isFalse _ => rfl
        | isTrue hts =>
          rw [hdec] at hne; dsimp only at hne ⊢
          exact hJump d ls_tgt (pushTup (hts ▸ vargs) vs_tgt) b arena hne
  | .ret _, _, _, _, _, _ => rfl
  | .exit _ _, _, _, _, _, _ => rfl
  | .hlt, _, _, _, _, _ | .fnAddr _ _, _, _, _, _, _ | .callInd _ _ _ _, _, _, _, _, _ => rfl
  | .group bodies k, d, ls, vs, arena, hne => by
    dsimp only [evalStraightSfi] at hne ⊢
    exact evalStraightSfi_mono depth hJump hCall k d _ _ _ hne

/-- Core fuel monotonicity for `interpSfiBackedge` (preserves BOTH `.ok` and `.trapped`). -/
public theorem interpSfiBackedge_mono (fns : List FlatFn) :
    ∀ {fuel₁ fuel₂ : Nat}, fuel₁ ≤ fuel₂ →
      ∀ (depth : Nat) {rs : List Ty} (doneSig? : Option (List Ty))
        (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
        (tf : TFlat rs) (arena : SpecArena),
        interpSfiBackedge fns fuel₁ depth doneSig? ls vs tf arena ≠ .outOfFuel →
        interpSfiBackedge fns fuel₂ depth doneSig? ls vs tf arena =
          interpSfiBackedge fns fuel₁ depth doneSig? ls vs tf arena
  | 0, 0, _, _, _, _, _, _, _, _, _ => rfl
  | 0, fuel₂ + 1, _, depth, _, d, ls, vs, tf, arena, hne => by
    dsimp only [interpSfiBackedge] at hne ⊢
    exact evalStraightSfi_mono depth (fun _ _ _ _ _ h => False.elim (h rfl))
      (fun _ _ _ _ _ _ h => False.elim (h rfl)) tf d ls vs arena hne
  | fuel₁ + 1, 0, hle, _, _, _, _, _, _, _, _ => by omega
  | fuel₁ + 1, fuel₂ + 1, hle, depth, _, d, ls, vs, tf, arena, hne => by
    have hf : fuel₁ ≤ fuel₂ := Nat.le_of_succ_le_succ hle
    dsimp only [interpSfiBackedge] at hne ⊢
    refine evalStraightSfi_mono depth
      (fun d' ls' vs' b' arena' h => interpSfiBackedge_mono fns hf depth d' ls' vs' b' arena' h)
      (fun depth' f as bs vargs arena' h => ?_) tf d ls vs arena hne
    cases hl : lookupFnList fns f as bs with
    | none => rfl
    | some calleeTf =>
      rw [hl] at h
      exact interpSfiBackedge_mono fns hf depth' none [] (pushTup vargs []) calleeTf arena' h

/-- Monotonicity of `interpSfiBackedgeCall` for all non-`.outOfFuel` outcomes (`.ok`/`.trapped`). -/
public theorem interpSfiBackedgeCall_mono {dm : DecodedFlatModule} {fn : Sym} {abi : NativeAbi}
    {ins : Array SizedBytes} {k fuel maxDepth : Nat} (hle : k ≤ fuel)
    (hne : interpSfiBackedgeCall dm fn abi ins k maxDepth ≠ .outOfFuel) :
    interpSfiBackedgeCall dm fn abi ins fuel maxDepth =
      interpSfiBackedgeCall dm fn abi ins k maxDepth := by
  unfold interpSfiBackedgeCall at hne ⊢
  dsimp only at hne ⊢
  by_cases hguard :
      (abi.wellFormed (ins.toList.map SizedBytes.toList).toArray.size &&
        arenaFitsWithRodata (ins.toList.map SizedBytes.toList).toArray abi.scratch dm.rodata) = true
  · rw [ite_true_of hguard] at hne
    rw [ite_true_of hguard, ite_true_of hguard]
    cases hlook : lookupFnList dm.fns fn (nativeSig abi.args.toList) [i64] with
    | none => rfl
    | some body =>
      rw [hlook] at hne; dsimp only at hne ⊢
      let inLists := ins.toList.map SizedBytes.toList
      let arena0 := SpecArena.init inLists abi.scratch.toList dm.rodata
      let args := arena0.evalNativeArgs inLists.length abi.args.toList
      have hne_body :
          interpSfiBackedge dm.fns k maxDepth none [] (pushTup args []) body arena0 ≠
            .outOfFuel := by
        intro hof; rw [hof] at hne; exact hne rfl
      rw [interpSfiBackedge_mono dm.fns hle maxDepth none _ _ _ _ hne_body]
  · rw [ite_false_of hguard, ite_false_of hguard]

/-- **Monotone-Fuel Upper-Bound Theorem (Mode S Headline):**
Any non-`.outOfFuel` outcome (`.ok obs` or `.trapped kind`) of `runSafeFlatNat` at `k ≤ fuel`
is preserved identically at `fuel`. -/
public theorem runSafeFlatNat_mono {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
    {ins : Array SizedBytes} {k fuel : Nat} {r : SfiCallResult}
    (hle : k ≤ fuel) (hne : r ≠ .outOfFuel)
    (hrun : runSafeFlatNat prog fn abi ins k = r) :
    runSafeFlatNat prog fn abi ins fuel = r := by
  unfold runSafeFlatNat interpFlatBytesSfiBackedge at hrun ⊢
  cases hdec : decodeFlatBytes prog with
  | none => rw [hdec] at hrun; exact hrun
  | some dm =>
    rw [hdec] at hrun; dsimp only at hrun ⊢
    rw [interpSfiBackedgeCall_mono hle (hrun ▸ hne), hrun]

/-- Mode S `LQB0\x01` monotonicity theorem. -/
public theorem runSafeLqb0Nat_mono {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
    {ins : Array SizedBytes} {k fuel : Nat} {r : SfiCallResult}
    (hle : k ≤ fuel) (hne : r ≠ .outOfFuel)
    (hrun : runSafeLqb0Nat prog fn abi ins k = r) :
    runSafeLqb0Nat prog fn abi ins fuel = r := by
  unfold runSafeLqb0Nat interpLqb0BytesSfiBackedge at hrun ⊢
  cases hdec : decodeLqb0FlatBytes prog with
  | none => rw [hdec] at hrun; exact hrun
  | some dm =>
    rw [hdec] at hrun; dsimp only at hrun ⊢
    rw [interpSfiBackedgeCall_mono hle (hrun ▸ hne), hrun]

/-- Any successful `storeBytesRegionsFrom` write produces the exact same result under
`storeBytesRegions` (unconditional, no gappedness hypothesis required). -/
public theorem storeBytesRegionsFrom_some_implies_storeBytesRegions :
    ∀ (skip idx : Nat) (regions : List SpecRegion) (addr : UInt64) (nb raw : Nat)
      {regs' : List SpecRegion},
      storeBytesRegionsFrom skip idx regions addr nb raw = some regs' →
      storeBytesRegions regions addr nb raw = some regs'
  | _, _, [], _, _, _, _, h => by cases h
  | skip, idx, (base, bs) :: rest, addr, nb, raw, regs', h => by
    unfold storeBytesRegionsFrom at h
    unfold storeBytesRegions
    by_cases hle : base ≤ addr
    · rw [ite_true_of hle] at h ⊢
      by_cases hoff : (addr - base).toNat < bs.length
      · rw [ite_true_of hoff] at h ⊢
        by_cases hsk : idx < skip
        · rw [ite_true_of hsk] at h; cases h
        · rw [ite_false_of hsk] at h; exact h
      · rw [ite_false_of hoff] at h ⊢
        cases hrec : storeBytesRegionsFrom skip (idx + 1) rest addr nb raw with
        | none => rw [hrec] at h; cases h
        | some rest' =>
          rw [hrec] at h
          rw [storeBytesRegionsFrom_some_implies_storeBytesRegions skip (idx + 1) rest addr nb raw
            hrec]
          exact h
    · rw [ite_false_of hle] at h ⊢
      cases hrec : storeBytesRegionsFrom skip (idx + 1) rest addr nb raw with
      | none => rw [hrec] at h; cases h
      | some rest' =>
        rw [hrec] at h
        rw [storeBytesRegionsFrom_some_implies_storeBytesRegions skip (idx + 1) rest addr nb raw
          hrec]
        exact h

private theorem storeBytesRegionsFrom_eq_of_not_in :
    ∀ (skip idx : Nat) (regions : List SpecRegion) (addr : UInt64) (nb raw : Nat),
      addrInInputRegions (skip - idx) regions addr = false →
      storeBytesRegionsFrom skip idx regions addr nb raw =
        storeBytesRegions regions addr nb raw
  | _, _, [], _, _, _, _ => rfl
  | skip, idx, (base, bs) :: rest, addr, nb, raw, hnot => by
    unfold storeBytesRegionsFrom storeBytesRegions
    by_cases hsk : idx < skip
    · have hsub : skip - idx = (skip - (idx + 1)) + 1 := by omega
      rw [hsub] at hnot
      unfold addrInInputRegions at hnot
      by_cases hhit : (decide (base ≤ addr) && decide ((addr - base).toNat < bs.length)) = true
      · rw [ite_true_of hhit] at hnot; cases hnot
      · rw [ite_false_of hhit] at hnot
        have ih := storeBytesRegionsFrom_eq_of_not_in skip (idx + 1) rest addr nb raw hnot
        by_cases hle : base ≤ addr
        · have hnotoff : ¬ (addr - base).toNat < bs.length := by
            intro hoff
            exact hhit (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hle, decide_eq_true hoff⟩)
          rw [ite_true_of hle, ite_true_of hle, ite_false_of hnotoff, ite_false_of hnotoff, ih]
        · rw [ite_false_of hle, ite_false_of hle, ih]
    · have hsub0 : skip - (idx + 1) = 0 := by omega
      have ih := storeBytesRegionsFrom_eq_of_not_in skip (idx + 1) rest addr nb raw
        (by rw [hsub0]; rfl)
      by_cases hle : base ≤ addr
      · rw [ite_true_of hle, ite_true_of hle]
        by_cases hoff : (addr - base).toNat < bs.length
        · rw [ite_true_of hoff, ite_true_of hoff, ite_false_of hsk]
        · rw [ite_false_of hoff, ite_false_of hoff, ih]
      · rw [ite_false_of hle, ite_false_of hle, ih]

/-- Every successful Mode S `SpecArena.storeMemSfi` produces the exact same `SpecArena` under
Mode V `SpecArena.storeMem` (unconditional). -/
public theorem SpecArena.storeMemSfi_some_implies_storeMem {arena arena' : SpecArena}
    {t : Ty} {addr : BitVec 64} {v : Val t}
    (h : arena.storeMemSfi t addr v = some arena') :
    arena.storeMem t addr v = some arena' := by
  unfold SpecArena.storeMemSfi at h
  unfold SpecArena.storeMem
  by_cases hz : (t.bytes == 0) = true
  · rw [ite_true_of hz] at h ⊢; exact h
  · rw [ite_false_of hz] at h ⊢; dsimp only at h ⊢
    by_cases hin : addrInInputRegions arena.numInputRegions arena.regions (UInt64.ofBitVec addr) =
        true
    · rw [ite_true_of hin] at h; cases h
    · have hinF : addrInInputRegions (arena.numInputRegions - 0) arena.regions
          (UInt64.ofBitVec addr) = false := by
        simpa [Nat.sub_zero] using Bool.eq_false_iff.mpr hin
      rw [ite_false_of hin] at h
      rw [storeBytesRegionsFrom_eq_of_not_in arena.numInputRegions 0 arena.regions _ _ _ hinF] at h
      exact h

private theorem sfiEvalOp_ok_eq_specEvalOp {vs : List ((t : Ty) × Val t)} {rs : List Ty}
    {op : Op K rs} {r : Tup Val rs} (h : sfiEvalOp vs op = .ok r) :
    specEvalOp vs op = some r := by
  unfold sfiEvalOp at h
  unfold specEvalOp
  cases ha : specEvalArgs vs op.args with
  | none => rw [ha] at h; cases h
  | some args =>
    rw [ha] at h; dsimp only [bind, Option.bind] at h ⊢
    cases he : op.code.eval? args with
    | none => rw [he] at h; cases h
    | some r' => rw [he] at h; cases h; rfl

/-- Result agreement for non-trapping Mode S executions (`.ok` and `.done`). -/
private def SfiMatchesBackedge {rs : List Ty} : SfiExecResult rs → BackedgeResult rs → Prop
  | .ok r a, .ok r' a' => r = r' ∧ a = a'
  | .done ts xs a, .done ts' xs' a' => ∃ h : ts = ts', (h ▸ xs) = xs' ∧ a = a'
  | _, _ => False

private theorem evalStraightSfi_ok_done_implies_straight {rs : List Ty} (depth : Nat)
    {onJumpS : Option (List Ty) → List (GroupFrame rs) → List ((t : Ty) × Val t) → TFlat rs →
      SpecArena → SfiExecResult rs}
    {onJumpV : Option (List Ty) → List (GroupFrame rs) → List ((t : Ty) × Val t) → TFlat rs →
      SpecArena → BackedgeResult rs}
    {onCallS : Nat → Sym → (as bs : List Ty) → Tup Val as → SpecArena → SfiExecResult bs}
    {onCallV : Sym → (as bs : List Ty) → Tup Val as → SpecArena → BackedgeResult bs}
    (hJump : ∀ d ls vs b a,
      (onJumpS d ls vs b a matches .ok _ _ | .done _ _ _) →
      SfiMatchesBackedge (onJumpS d ls vs b a) (onJumpV d ls vs b a))
    (hCall : ∀ dep f as bs vargs a res a', onCallS dep f as bs vargs a = .ok res a' →
      onCallV f as bs vargs a = .ok res a') :
    ∀ (tf : TFlat rs) (doneSig? : Option (List Ty)) (ls : List (GroupFrame rs))
      (vs : List ((t : Ty) × Val t)) (arena : SpecArena),
      (evalStraightSfi depth onJumpS onCallS doneSig? ls vs arena tf matches
        .ok _ _ | .done _ _ _) →
      SfiMatchesBackedge
        (evalStraightSfi depth onJumpS onCallS doneSig? ls vs arena tf)
        (evalStraight onJumpV onCallV doneSig? ls vs arena tf)
  | .let_ op k, d, ls, vs, arena, h => by
    dsimp only [evalStraightSfi] at h ⊢
    cases hop : sfiEvalOp vs op with
    | error _ => rw [hop] at h; cases h
    | ok r =>
      rw [hop] at h
      dsimp only [evalStraight]; rw [sfiEvalOp_ok_eq_specEvalOp hop]
      exact evalStraightSfi_ok_done_implies_straight depth hJump hCall k d _ _ _ h
  | .roAddr sym k, d, ls, vs, arena, h => by
    dsimp only [evalStraightSfi] at h ⊢
    cases hro : arena.lookupRoAddr sym with
    | none => rw [hro] at h; cases h
    | some p =>
      rw [hro] at h
      dsimp only [evalStraight]; rw [hro]
      exact evalStraightSfi_ok_done_implies_straight depth hJump hCall k d _ _ _ h
  | .load t a k, d, ls, vs, arena, h => by
    dsimp only [evalStraightSfi] at h ⊢
    cases ha : specEvalArg vs a with
    | none => rw [ha] at h; cases h
    | some av =>
      rw [ha] at h; dsimp only at h
      cases hl : arena.loadVal t av with
      | none => rw [hl] at h; cases h
      | some v =>
        rw [hl] at h
        dsimp only [evalStraight]; rw [ha]; dsimp only; rw [hl]
        exact evalStraightSfi_ok_done_implies_straight depth hJump hCall k d _ _ _ h
  | .store v a k, d, ls, vs, arena, h => by
    dsimp only [evalStraightSfi] at h ⊢
    cases hv : specEvalArg vs v with
    | none => rw [hv] at h; cases h
    | some vv =>
      cases ha : specEvalArg vs a with
      | none => rw [hv, ha] at h; cases h
      | some av =>
        rw [hv, ha] at h; dsimp only at h ⊢
        cases hs : arena.storeMemSfi _ av vv with
        | none => rw [hs] at h; cases h
        | some a1 =>
          rw [hs] at h
          dsimp only [evalStraight]; rw [hv, ha]; dsimp only
          rw [SpecArena.storeMemSfi_some_implies_storeMem hs]
          exact evalStraightSfi_ok_done_implies_straight depth hJump hCall k d _ _ _ h
  | .call f bs args k _, d, ls, vs, arena, h => by
    dsimp only [evalStraightSfi] at h ⊢
    cases ha : specEvalArgs vs args with
    | none => rw [ha] at h; cases h
    | some vargs =>
      rw [ha] at h; dsimp only at h
      cases depth with
      | zero => cases h
      | succ depth' =>
        dsimp only at h
        cases hc : onCallS depth' f _ bs vargs arena with
        | outOfFuel | trapped _ | done _ _ _ => rw [hc] at h; cases h
        | ok rets a1 =>
          dsimp only at h ⊢
          rw [hc] at h ⊢; dsimp only at h ⊢
          dsimp only [evalStraight]; rw [ha]; dsimp only
          rw [hCall depth' f _ bs vargs arena rets a1 hc]
          dsimp only
          exact evalStraightSfi_ok_done_implies_straight (depth' + 1) hJump hCall k d _ _ _ h
  | .callTable tbl bs idx args k, d, ls, vs, arena, h => by
    dsimp only [evalStraightSfi] at h ⊢
    cases hi : specEvalArg vs idx with
    | none => rw [hi] at h; cases h
    | some vidx =>
      cases ha : specEvalArgs vs args with
      | none => rw [hi, ha] at h; cases h
      | some vargs =>
        rw [hi, ha] at h; dsimp only at h
        cases htgt : listGet? tbl.targets vidx.toNat with
        | none => rw [htgt] at h; cases h
        | some f =>
          rw [htgt] at h; dsimp only at h
          cases depth with
          | zero => cases h
          | succ depth' =>
            dsimp only at h
            cases hc : onCallS depth' f _ bs vargs arena with
            | outOfFuel | trapped _ | done _ _ _ => rw [hc] at h; cases h
            | ok rets a1 =>
              dsimp only at h ⊢
              rw [htgt] at ⊢; dsimp only at ⊢
              rw [hc] at h ⊢; dsimp only at h ⊢
              dsimp only [evalStraight]; rw [hi, ha]; dsimp only; rw [htgt]; dsimp only
              rw [hCall depth' f _ bs vargs arena rets a1 hc]
              dsimp only
              exact evalStraightSfi_ok_done_implies_straight (depth' + 1) hJump hCall k d _ _ _ h
  | .stackalloc size align ts body k, d, ls, vs, arena, h => by
    dsimp only [evalStraightSfi] at h ⊢
    by_cases hchk : checkStackAllocOk size align = true
    · rw [ite_true_of hchk] at h ⊢
      cases hsp : nextSpecStackSp arena.sp size with
      | none => rw [hsp] at h; cases h
      | some pair =>
        rcases pair with ⟨sp', p⟩
        rw [hsp] at h; dsimp only at h ⊢
        by_cases hlim :
            (decide (arena.arenaLimit + stackGuardBytes ≤ sp') &&
              decide (arena.stackUsed + size ≤ defaultSfiStackBytes)) = true
        · rw [ite_true_of hlim] at h ⊢
          dsimp only [evalStraight]; rw [ite_true_of hchk, hsp]; dsimp only; rw [ite_true_of hlim]
          cases hb : evalStraightSfi depth onJumpS onCallS (some ts) [] (⟨i64, p⟩ :: vs)
              (arena.pushStackFrame sp' size) body with
          | outOfFuel | trapped _ => rw [hb] at h; cases h
          | ok rets aOut =>
            have hmb := evalStraightSfi_ok_done_implies_straight depth hJump hCall body (some ts)
              [] (⟨i64, p⟩ :: vs) (arena.pushStackFrame sp' size) (by rw [hb])
            rw [hb] at hmb
            cases hbv : evalStraight onJumpV onCallV (some ts) [] (⟨i64, p⟩ :: vs)
                (arena.pushStackFrame sp' size) body with
            | ok rets' aOut' =>
              rw [hbv] at hmb; rcases hmb with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
            | done _ _ _ | outOfFuel | ub | exit _ _ _ => rw [hbv] at hmb; exact False.elim hmb
          | done ts' vargs aOut =>
            rw [hb] at h; dsimp only at h ⊢
            have hmb := evalStraightSfi_ok_done_implies_straight depth hJump hCall body (some ts)
              [] (⟨i64, p⟩ :: vs) (arena.pushStackFrame sp' size) (by rw [hb])
            rw [hb] at hmb
            cases hbv : evalStraight onJumpV onCallV (some ts) [] (⟨i64, p⟩ :: vs)
                (arena.pushStackFrame sp' size) body with
            | done ts'' vargs'' aOut'' =>
              rw [hbv] at hmb; rcases hmb with ⟨rfl, rfl, rfl⟩
              dsimp only
              cases hdec : listTyDecEq ts' ts with
              | isFalse _ => rw [hdec] at h; cases h
              | isTrue hts =>
                rw [hdec] at h; dsimp only at h ⊢
                exact evalStraightSfi_ok_done_implies_straight depth hJump hCall k d _ _ _ h
            | ok _ _ | outOfFuel | ub | exit _ _ _ => rw [hbv] at hmb; exact False.elim hmb
        · rw [ite_false_of hlim] at h; cases h
    · rw [ite_false_of hchk] at h; cases h
  | .jnz c t e, d, ls, vs, arena, h => by
    dsimp only [evalStraightSfi] at h ⊢
    cases hc : specEvalArg vs c with
    | none => rw [hc] at h; cases h
    | some b =>
      rw [hc] at h; dsimp only [evalStraight]; rw [hc]
      cases b <;> exact evalStraightSfi_ok_done_implies_straight depth hJump hCall _ d _ _ _ h
  | .jump (ts := ts) j args, d, ls, vs, arena, h => by
    dsimp only [evalStraightSfi] at h ⊢
    cases ha : specEvalArgs vs args with
    | none => rw [ha] at h; cases h
    | some vargs =>
      rw [ha] at h; dsimp only at h
      cases hl : specLookupLabel ls j with
      | none =>
        rw [hl] at h; dsimp only at h
        dsimp only [evalStraight]; rw [ha]; dsimp only; rw [hl]; dsimp only
        cases d with
        | none => cases h
        | some tsDone =>
          dsimp only at h ⊢
          by_cases hj : (j == frameEntriesCount ls) = true
          · rw [ite_true_of hj] at h
            rw [ite_true_of hj, ite_true_of hj]
            cases hdec : listTyDecEq tsDone ts with
            | isFalse _ => rw [hdec] at h; cases h
            | isTrue hts => exact ⟨rfl, rfl, rfl⟩
          · rw [ite_false_of hj] at h; cases h
      | some entry =>
        rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
        rw [hl] at h; dsimp only at h
        cases hdec : listTyDecEq ts' ts with
        | isFalse _ => rw [hdec] at h; cases h
        | isTrue hts =>
          rw [hdec] at h; dsimp only at h
          dsimp only [evalStraight]; rw [ha]; dsimp only; rw [hl]; dsimp only; rw [hdec]
          exact hJump d ls_tgt (pushTup (hts ▸ vargs) vs_tgt) b arena h
  | .ret vs', _, ls, vs, arena, h => by
    dsimp only [evalStraightSfi] at h ⊢; dsimp only [evalStraight]
    cases ha : specEvalArgs vs vs' with
    | none => rw [ha] at h; cases h
    | some rets => exact ⟨rfl, rfl⟩
  | .exit _ _, _, _, _, _, h => by cases h
  | .hlt, _, _, _, _, h | .fnAddr _ _, _, _, _, _, h | .callInd _ _ _ _, _, _, _, _, h => by cases h
  | .group bodies k, d, ls, vs, arena, h => by
    dsimp only [evalStraightSfi] at h ⊢; dsimp only [evalStraight]
    exact evalStraightSfi_ok_done_implies_straight depth hJump hCall k d _ _ _ h

private theorem interpSfiBackedge_matches_backedge (fns : List FlatFn) :
    ∀ (fuel depth : Nat) {rs : List Ty} (doneSig? : Option (List Ty))
      (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
      (tf : TFlat rs) (arena : SpecArena),
      (interpSfiBackedge fns fuel depth doneSig? ls vs tf arena matches .ok _ _ | .done _ _ _) →
      SfiMatchesBackedge
        (interpSfiBackedge fns fuel depth doneSig? ls vs tf arena)
        (interpBackedge fns fuel doneSig? ls vs tf arena)
  | 0, depth, _, d, ls, vs, tf, arena, h => by
    dsimp only [interpSfiBackedge] at h ⊢; dsimp only [interpBackedge]
    exact evalStraightSfi_ok_done_implies_straight depth
      (fun _ _ _ _ _ h' => by cases h') (fun _ _ _ _ _ _ _ _ h' => by cases h')
      tf d ls vs arena h
  | fuel + 1, depth, _, d, ls, vs, tf, arena, h => by
    dsimp only [interpSfiBackedge] at h ⊢; dsimp only [interpBackedge]
    refine evalStraightSfi_ok_done_implies_straight depth
      (fun d' ls' vs' b' a1 h' =>
        interpSfiBackedge_matches_backedge fns fuel depth d' ls' vs' b' a1 h')
      (fun dep' f as bs vargs a1 r1 a2 h' => ?_) tf d ls vs arena h
    cases hl : lookupFnList fns f as bs with
    | none => rw [hl] at h'; cases h'
    | some calleeTf =>
      rw [hl] at h'; dsimp only at h'
      have hm := interpSfiBackedge_matches_backedge fns fuel dep' none [] (pushTup vargs [])
        calleeTf a1 (by rw [h'])
      rw [h'] at hm
      cases hv : interpBackedge fns fuel none [] (pushTup vargs []) calleeTf a1 with
      | ok r2 a3 => rw [hv] at hm; rcases hm with ⟨rfl, rfl⟩; exact hv
      | done _ _ _ | outOfFuel | ub | exit _ _ _ => rw [hv] at hm; exact False.elim hm

/-- Every `.ok` execution of Mode S (`interpSfiBackedge`) agrees identically with Mode V
(`interpBackedge`) at the exact same backedge/call fuel. -/
public theorem interpSfiBackedge_ok_implies_backedge (fns : List FlatFn)
    (fuel depth : Nat) {rs : List Ty} (doneSig? : Option (List Ty))
    (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
    (tf : TFlat rs) (arena : SpecArena) (res : Tup Val rs) (arena' : SpecArena)
    (h : interpSfiBackedge fns fuel depth doneSig? ls vs tf arena = .ok res arena') :
    interpBackedge fns fuel doneSig? ls vs tf arena = .ok res arena' := by
  have hm := interpSfiBackedge_matches_backedge fns fuel depth doneSig? ls vs tf arena
    (by rw [h])
  rw [h] at hm
  cases hv : interpBackedge fns fuel doneSig? ls vs tf arena with
  | ok r2 a2 => rw [hv] at hm; rcases hm with ⟨rfl, rfl⟩; rfl
  | done _ _ _ | outOfFuel | ub | exit _ _ _ => rw [hv] at hm; exact False.elim hm

/-- Any `.ok obs` call of Mode S (`interpSfiBackedgeCall`) produces the exact same `.ok obs`
under Mode V (`interpBackedgeCall`). -/
public theorem interpSfiBackedgeCall_ok_implies_backedge {dm : DecodedFlatModule} {fn : Sym}
    {abi : NativeAbi} {ins : Array SizedBytes} {fuel maxDepth : Nat} {obs : NativeObs}
    (h : interpSfiBackedgeCall dm fn abi ins fuel maxDepth = .ok obs) :
    interpBackedgeCall dm fn abi ins fuel = .ok obs := by
  unfold interpSfiBackedgeCall at h
  unfold interpBackedgeCall
  dsimp only at h ⊢
  by_cases hguard :
      (abi.wellFormed (ins.toList.map SizedBytes.toList).toArray.size &&
        arenaFitsWithRodata (ins.toList.map SizedBytes.toList).toArray abi.scratch dm.rodata) = true
  · rw [ite_true_of hguard] at h ⊢
    cases hl : lookupFnList dm.fns fn (nativeSig abi.args.toList) [i64] with
    | none => rw [hl] at h; cases h
    | some body =>
      rw [hl] at h; dsimp only at h ⊢
      let inLists := ins.toList.map SizedBytes.toList
      let arena0 := SpecArena.init inLists abi.scratch.toList dm.rodata
      let args := arena0.evalNativeArgs inLists.length abi.args.toList
      cases hrun : interpSfiBackedge dm.fns fuel maxDepth none [] (pushTup args []) body arena0
      with
      | outOfFuel | trapped _ | done _ _ _ => rw [hrun] at h; cases h
      | ok rets arena' =>
        rw [hrun] at h; dsimp only at h
        rw [interpSfiBackedge_ok_implies_backedge dm.fns fuel maxDepth none _ _ _ _ _ _ hrun]
        dsimp only
        cases hro : arena'.readOuts inLists.length abi.outs with
        | none => rw [hro] at h; cases h
        | some outs => rw [hro] at h; cases h; rfl
  · rw [ite_false_of hguard] at h; cases h

/-- Mode S `.ok obs` implies Mode V `interpFlatBytesBackedge = .ok obs` at the same fuel. -/
public theorem runSafeFlatNat_ok_implies_backedge {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
    {ins : Array SizedBytes} {fuel : Nat} {obs : NativeObs}
    (h : runSafeFlatNat prog fn abi ins fuel = .ok obs) :
    interpFlatBytesBackedge prog fn abi ins fuel = .ok obs := by
  unfold runSafeFlatNat interpFlatBytesSfiBackedge at h
  unfold interpFlatBytesBackedge
  cases hdec : decodeFlatBytes prog with
  | none => rw [hdec] at h; cases h
  | some dm => rw [hdec] at h; exact interpSfiBackedgeCall_ok_implies_backedge h

/-- Mode S `.ok obs` automatically discharges Mode V's `FlatCallSafe` UB-freedom witness! -/
public theorem flatCallSafe_of_runSafeFlatNat_ok {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
    {ins : Array SizedBytes} {fuel : Nat} {obs : NativeObs}
    (h : runSafeFlatNat prog fn abi ins fuel = .ok obs) :
    FlatCallSafe prog fn abi ins :=
  ⟨fuel, obs, runSafeFlatNat_ok_implies_backedge h⟩

/-- Mode S `.ok obs` agrees identically with Mode V `runVerifiedFlatNat` for any `hSafe`. -/
public theorem runSafeFlatNat_ok_eq_verified {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
    {ins : Array SizedBytes} {fuel : Nat} {obs : NativeObs}
    (h : runSafeFlatNat prog fn abi ins fuel = .ok obs)
    (hSafe : FlatCallSafe prog fn abi ins) :
    runVerifiedFlatNat prog fn abi ins fuel hSafe = .ok obs :=
  runSafeFlatNat_ok_implies_backedge h

/-- Mode S `LQB0\x01` `.ok obs` implies Mode V `interpLqb0BytesBackedge = .ok obs`. -/
public theorem runSafeLqb0Nat_ok_implies_backedge {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
    {ins : Array SizedBytes} {fuel : Nat} {obs : NativeObs}
    (h : runSafeLqb0Nat prog fn abi ins fuel = .ok obs) :
    interpLqb0BytesBackedge prog fn abi ins fuel = .ok obs := by
  unfold runSafeLqb0Nat interpLqb0BytesSfiBackedge at h
  unfold interpLqb0BytesBackedge
  cases hdec : decodeLqb0FlatBytes prog with
  | none => rw [hdec] at h; cases h
  | some dm => rw [hdec] at h; exact interpSfiBackedgeCall_ok_implies_backedge h

/-- Mode S `LQB0\x01` `.ok obs` discharges `Lqb0CallSafe`. -/
public theorem lqb0CallSafe_of_runSafeLqb0Nat_ok {prog : SizedBytes} {fn : Sym} {abi : NativeAbi}
    {ins : Array SizedBytes} {fuel : Nat} {obs : NativeObs}
    (h : runSafeLqb0Nat prog fn abi ins fuel = .ok obs) :
    Lqb0CallSafe prog fn abi ins :=
  ⟨fuel, obs, runSafeLqb0Nat_ok_implies_backedge h⟩

end LeanQbe.T.Interp
