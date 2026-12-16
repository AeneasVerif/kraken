/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Asm.Elf64
public import LeanQbe.T.Asm.EmitElf
public import LeanQbe.T.PrintC
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.RodataLemmas

/-!
# Shared Read-Only Constant & `.rodata` Module Descriptor (`RodataModule`)

Pure, target-neutral read-only constant and `.rodata` image layer bridging:
1. **`WordLoop`-aligned scalar `letconst` chains** (`RoWordOp`, `RoWordBody`, `RoWordMod`,
   `RoWordMod.toT`, `RoWordMod.toT_ok`, and `RoConst.word64` materialization).
2. **Raw byte blobs & string pools** (`RoConst.blob`, compatible with `c0_rodata_blob!`).
3. **BoringSSL-style typed immutable struct tables** (`RoConst.structTable`, backing
   `c0_rodata_struct_table!` / `c0_rodata_table!`).
4. **`RoDataImage`**: deterministic aligned `.rodata` `ByteArray` packer with exact symbol offsets
   (`offsetOf`), alignment invariants, FrameCalc separation-logic slice projection
   (`rodata_slice_of_image`, `roTable_at_mem`, `roTable_load_field_wp`), linear/binary-search
   lookup specifications, `PrintC` `static const` C99 emission, and `Asm.Elf64` `.rodata`
   serialization.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.C0

open Std Std.ExtHashMap
open LeanQbe.T

/-! ## 1. Read-Only Constant Descriptors & Aligned `.rodata` Image Packer -/

/-- Round `n` up to the next multiple of `a` (`a ≤ 1` leaves `n` unchanged). -/
@[expose] public def alignRo (n a : Nat) : Nat :=
  if a ≤ 1 then n else ((n + a - 1) / a) * a

/-- Encode a 64-bit word into an 8-byte little-endian `ByteArray`. -/
@[expose] public def word64ToByteArray (v : BitVec 64) : ByteArray :=
  ByteArray.mk (Int.toBytes 8 v.toInt).toArray

/-- A single read-only constant symbol in a module's `.rodata` descriptor. -/
public inductive RoConst where
  /-- Scalar 64-bit word constant (matching `WordLoop.Module.letconst`). -/
  | word64 (sym : Sym) (val : BitVec 64)
  /-- Raw immutable byte blob / packed string pool (matching `c0_rodata_blob!`). -/
  | blob (sym : Sym) (align : Nat) (data : ByteArray)
  /-- Typed immutable struct table `static const <cTypeName> <sym>[<count>]` (BoringSSL style). -/
  | structTable (sym : Sym) (cTypeName : String) (elemSize elemAlign count : Nat)
      (data : ByteArray) (cInits : List String := [])
  deriving Inhabited

/-- Symbol name of a `RoConst`. -/
@[expose] public def RoConst.sym : RoConst → Sym
  | .word64 s _ => s
  | .blob s _ _ => s
  | .structTable s _ _ _ _ _ _ => s

/-- Required byte alignment (always `≥ 1`) of a `RoConst`. -/
@[expose] public def RoConst.align : RoConst → Nat
  | .word64 _ _ => 8
  | .blob _ a _ => max 1 a
  | .structTable _ _ _ a _ _ _ => max 1 a

/-- True iff the declared alignment of `rc` is a positive power of two. -/
@[expose] public def RoConst.isPow2Align (rc : RoConst) : Bool :=
  let a := match rc with
    | .word64 _ _ => 8
    | .blob _ a _ => a
    | .structTable _ _ _ a _ _ _ => a
  0 < a && (a &&& (a - 1)) == 0

/-- Backing little-endian `ByteArray` payload of a `RoConst`. -/
@[expose] public def RoConst.bytes : RoConst → ByteArray
  | .word64 _ v => word64ToByteArray v
  | .blob _ _ d => d
  | .structTable _ _ _ _ _ d _ => d

/-- Byte length of a `RoConst` payload (`O(1)` without materializing `.word64` bytes). -/
@[expose] public def RoConst.byteSize : RoConst → Nat
  | .word64 _ _ => 8
  | .blob _ _ d => d.size
  | .structTable _ _ _ _ _ d _ => d.size

/-- Backing `List UInt8` view of a `RoConst`. -/
@[expose] public def RoConst.byteList (rc : RoConst) : List UInt8 :=
  rc.bytes.data.toList

/-- Resolved placement record of one symbol inside a packed `RoDataImage`. -/
public structure RoEntry where
  sym : Sym
  offset : Nat
  size : Nat
  align : Nat
  deriving BEq, DecidableEq, Inhabited

/-- Deterministic aligned `.rodata` image together with its symbol directory. -/
public structure RoDataImage where
  bytes : ByteArray
  entries : List RoEntry
  consts : List RoConst
  deriving Inhabited

/-- Helper step accumulating `(curSize, curArr, revEntries)` during `RoDataImage.pack`.
Tracking `curSize` explicitly makes `entries` and `offsetOf` independent of `curArr` reduction. -/
@[expose] public def packRoStep (st : Nat × Array UInt8 × List RoEntry) (rc : RoConst) :
    Nat × Array UInt8 × List RoEntry :=
  let (curSize, curArr, acc) := st
  let al := rc.align
  let off := alignRo curSize al
  let padded := curArr ++ Array.replicate (off - curSize) (0 : UInt8)
  let payload := rc.bytes.data
  let pSize := rc.byteSize
  let entry : RoEntry := { sym := rc.sym, offset := off, size := pSize, align := al }
  (off + pSize, padded ++ payload, entry :: acc)

/-- Pack a list of `RoConst` descriptors deterministically into a single aligned `.rodata` image. -/
@[expose] public def RoDataImage.pack (consts : List RoConst) : RoDataImage :=
  let (_, arr, revEntries) := consts.foldl packRoStep (0, #[], [])
  { bytes := ByteArray.mk arr, entries := revEntries.reverse, consts }

/-- Validate that all descriptors in `consts` have non-empty unique symbols and power-of-two
alignments. -/
public def validateRoConsts (consts : List RoConst) : Except String Unit := do
  let mut seen : Std.HashMap Sym Unit := {}
  for rc in consts do
    if rc.sym.isEmpty then
      throw "RoDataImage.packChecked: empty symbol name"
    if seen.contains rc.sym then
      throw s!"RoDataImage.packChecked: duplicate symbol '{rc.sym}'"
    if !rc.isPow2Align then
      throw s!"RoDataImage.packChecked: non-power-of-two alignment {rc.align} for '{rc.sym}'"
    seen := seen.insert rc.sym ()

/-- Pack `consts` deterministically after validating unique symbols and power-of-two alignments. -/
@[expose] public def RoDataImage.packChecked (consts : List RoConst) :
    Except String RoDataImage :=
  match validateRoConsts consts with
  | .error e => .error e
  | .ok () => .ok (RoDataImage.pack consts)

/-- Validate an already-packed `RoDataImage` for unique symbol names and power-of-two alignments. -/
public def RoDataImage.validate (img : RoDataImage) : Except String RoDataImage := do
  let mut seen : Std.HashMap Sym Unit := {}
  for e in img.entries do
    if e.sym.isEmpty then
      throw "RoDataImage.validate: empty symbol name"
    if seen.contains e.sym then
      throw s!"RoDataImage.validate: duplicate symbol '{e.sym}'"
    if !(0 < e.align && (e.align &&& (e.align - 1)) == 0) then
      throw s!"RoDataImage.validate: non-power-of-two alignment {e.align} for '{e.sym}'"
    seen := seen.insert e.sym ()
  validateRoConsts img.consts
  pure img

/-- Maximum alignment across all entries in `img` (at least `8`). -/
@[expose] public def RoDataImage.maxAlign (img : RoDataImage) : Nat :=
  img.entries.foldl (fun acc e => max acc e.align) 8

/-- `List UInt8` byte view of an entire `RoDataImage`. -/
public def RoDataImage.byteList (img : RoDataImage) : List UInt8 :=
  img.bytes.data.toList

/-- Convert a `RoConst` descriptor into a first-class PIC `LeanQbe.T.RodataDef`. -/
@[expose] public def RoConst.toRodataDef (rc : RoConst) (isGlobal : Bool := false) : RodataDef :=
  RodataDef.ofBytes rc.sym rc.bytes rc.align isGlobal

/-- Convert all constants of a `RoDataImage` into first-class PIC `LeanQbe.T.RodataDef`s. -/
@[expose] public def RoDataImage.toRodataDefs (img : RoDataImage) (isGlobal : Bool := false) :
    List RodataDef :=
  img.consts.map (·.toRodataDef isGlobal)

/-- Look up the `RoEntry` of symbol `s` in `img`. -/
@[expose] public def RoDataImage.findEntry? (img : RoDataImage) (s : Sym) : Option RoEntry :=
  img.entries.find? (·.sym == s)

/-- Exact `.rodata` byte offset of symbol `s` in `img`, if present. -/
@[expose] public def RoDataImage.offsetOf (img : RoDataImage) (s : Sym) : Option Nat :=
  (img.findEntry? s).map RoEntry.offset

/-- Exact `.rodata` byte size of symbol `s` in `img`, if present. -/
public def RoDataImage.sizeOf (img : RoDataImage) (s : Sym) : Option Nat :=
  (img.findEntry? s).map RoEntry.size

/-- Predicate asserting `sub` sits inside `img.byteList` at exact byte offset `off`. -/
public def RoDataImage.HasSlice (img : RoDataImage) (off : Nat) (sub : List UInt8) :
    Prop :=
  off + sub.length ≤ img.byteList.length ∧ (img.byteList.drop off).take sub.length = sub

/-- Pointwise relation pairing input `RoConst` descriptors with packed `RoEntry` records. -/
public inductive RoPackRel (R : RoConst → RoEntry → Prop) : List RoConst → List RoEntry → Prop
  | nil : RoPackRel R [] []
  | cons {rc : RoConst} {e : RoEntry} {cs : List RoConst} {es : List RoEntry} :
      R rc e → RoPackRel R cs es → RoPackRel R (rc :: cs) (e :: es)

/-- Slice of row `i` (of width `elemSize` bytes) from a packed struct-table byte list `bs`. -/
public def roTableEntryBytes (bs : List UInt8) (elemSize i : Nat) : List UInt8 :=
  (bs.drop (elemSize * i)).take elemSize

/-! ## 2. Linear-Lookup & Binary-Search Pure Specification Functions -/

/-- First index `i < count` whose key equals `target`, matching linear scan & sorted `bsearch`. -/
public def roLinearFind {β : Type} [BEq β] (count : Nat) (keyAt : Nat → β)
    (target : β) : Option Nat :=
  (List.range count).find? (fun i => keyAt i == target)

/-- Strict key monotonicity across `[0, count)` for sorted BoringSSL tables (e.g. `kCiphers[]`). -/
@[expose] public def RoSortedKeys {w : Nat} (count : Nat) (keyAt : Nat → BitVec w) : Prop :=
  ∀ i j, i < j → j < count → keyAt i < keyAt j

/-! ## 3. `PrintC` `static const` C99 Emission & `Asm.Elf64` `.rodata` Bridges -/

/-- Format a single byte as a 2-digit lowercase C99 hex literal `0x..U`. -/
private def ppHexByteC99 (b : UInt8) : String :=
  let hexDigit (n : Nat) : Char :=
    if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + n - 10)
  let v := b.toNat
  String.ofList ['0', 'x', hexDigit (v >>> 4), hexDigit (v &&& 0xf), 'U']

/-- Format a `ByteArray` as a C99 brace-enclosed comma-separated byte initializer. -/
private def ppByteArrayC99Init (ba : ByteArray) : String :=
  if ba.isEmpty then "{ 0x00U }"
  else
    let items := ba.data.toList.map ppHexByteC99
    "{ " ++ String.intercalate ", " items ++ " }"

/-- Portable alignment attribute macro for C99/C11/C++20 emitted `.rodata` arrays. -/
private def c99AlignasMacro : String :=
  "#ifndef TQBE_C_ALIGNAS\n" ++
  "#  if defined(__cplusplus) && (__cplusplus >= 201103L)\n" ++
  "#    define TQBE_C_ALIGNAS(n) alignas(n)\n" ++
  "#  elif defined(__STDC_VERSION__) && (__STDC_VERSION__ >= 201112L)\n" ++
  "#    define TQBE_C_ALIGNAS(n) _Alignas(n)\n" ++
  "#  elif defined(__GNUC__) || defined(__clang__)\n" ++
  "#    define TQBE_C_ALIGNAS(n) __attribute__((aligned(n)))\n" ++
  "#  elif defined(_MSC_VER)\n" ++
  "#    define TQBE_C_ALIGNAS(n) __declspec(align(n))\n" ++
  "#  else\n" ++
  "#    define TQBE_C_ALIGNAS(n)\n" ++
  "#  endif\n" ++
  "#endif\n"

/-- Emit a standalone C99 `static const` declaration for one `RoConst`. -/
public def RoConst.ppC99 (rc : RoConst) : String :=
  match rc with
  | .word64 sym val =>
    let ident := PrintC.baseMangle sym
    s!"static const uint64_t {ident} = {val.toNat}ULL;\n"
  | .blob sym al data =>
    let ident := PrintC.baseMangle sym
    let n := max 1 data.size
    let effAl := max 1 al
    let alignAttr := if effAl > 1 then s!"TQBE_C_ALIGNAS({effAl}) " else ""
    s!"static {alignAttr}const uint8_t {ident}[{n}] = {ppByteArrayC99Init data};\n"
  | .structTable sym cTypeName _ elemAlign count data cInits =>
    let ident := PrintC.baseMangle sym
    let effAl := max 1 elemAlign
    let alignAttr := if effAl > 1 then s!"TQBE_C_ALIGNAS({effAl}) " else ""
    let bytesDecl :=
      s!"static {alignAttr}const uint8_t {ident}_robytes[{max 1 data.size}] = " ++
      s!"{ppByteArrayC99Init data};\n"
    if cInits.isEmpty || cTypeName.isEmpty then
      bytesDecl
    else
      let rows := String.intercalate ",\n  " cInits
      let typedDecl :=
        s!"static {alignAttr}const {cTypeName} {ident}[{count}] = \{\n  {rows}\n};\n"
      typedDecl ++ bytesDecl

/-- Emit C99 `static const` declarations for all constants in `img`. -/
public def RoDataImage.ppC99Consts (img : RoDataImage) : String :=
  let pfx := if img.consts.any (fun rc => rc.align > 1) then c99AlignasMacro else ""
  pfx ++ String.join (img.consts.map RoConst.ppC99)

/-- Emit the packed `.rodata` byte image array and `#define <SYM>_RODATA_OFFSET` macros in C99. -/
public def RoDataImage.ppC99Image (img : RoDataImage) (ident : String := "rodata_image") : String :=
  let macros := String.join <| img.entries.map fun e =>
    let mSym := (PrintC.baseMangle e.sym).toUpper
    s!"#define {mSym}_RODATA_OFFSET {e.offset}ULL\n" ++
    s!"#define {mSym}_RODATA_SIZE {e.size}ULL\n"
  let n := max 1 img.bytes.size
  let maxAl := img.maxAlign
  let pfx := if maxAl > 1 then c99AlignasMacro else ""
  let alignAttr := if maxAl > 1 then s!"TQBE_C_ALIGNAS({maxAl}) " else ""
  let arr := s!"static {alignAttr}const uint8_t {ident}[{n}] = {ppByteArrayC99Init img.bytes};\n"
  pfx ++ macros ++ arr

/-- Render a `LeanQbe.T.Module` via `PrintC.ppTModule` together with `cPreamble`, typed
`static const` declarations, and the packed `.rodata` byte array. -/
public def RoDataImage.ppTModuleWithRodata (img : RoDataImage) (M : LeanQbe.T.Module)
    (cPreamble : String := "") (imageIdent : String := "rodata_image") :
    Except String String := do
  let baseC ← PrintC.ppTModule M
  let roBlock :=
    (if cPreamble.isEmpty then "" else cPreamble ++ "\n") ++
    img.ppC99Consts ++ "\n" ++
    img.ppC99Image imageIdent ++ "\n"
  let hdr := "#include \"tqbe_rt.h\"\n\n"
  if baseC.startsWith hdr then
    pure (hdr ++ roBlock ++ (baseC.drop hdr.length).toString)
  else
    pure (roBlock ++ baseC)

/-- Build an `Asm.Elf64Input` pairing `.text` symbols/relocations with `img.bytes` in `.rodata`. -/
public def RoDataImage.toElf64Input (img : RoDataImage) (mach : Asm.ElfMach) (text : ByteArray)
    (syms : List Asm.ElfSymDef) (relocs : List Asm.ElfReloc := [])
    (mapSyms : List Asm.ElfMapSym := []) (textAlign : Nat := 16) : Asm.Elf64Input :=
  { mach
    text
    textAlign
    rodata := img.bytes
    rodataAlign := img.maxAlign
    syms
    mapSyms
    relocs
    emitTextSectionSym := true }

/-- Serialize `.text` + `img` `.rodata` directly into an ELF64 `ET_REL` `.o` byte array. -/
public def RoDataImage.serializeElf64 (img : RoDataImage) (mach : Asm.ElfMach) (text : ByteArray)
    (syms : List Asm.ElfSymDef) (relocs : List Asm.ElfReloc := [])
    (mapSyms : List Asm.ElfMapSym := []) (textAlign : Nat := 16) : Except String ByteArray := do
  let _ ← img.validate
  Asm.serializeElf64 (img.toElf64Input mach text syms relocs mapSyms textAlign)

/-- Partition a list of `RodataDef`s into relocation-free `.rodata` and relocatable
`.data.rel.ro` + `.rela.data.rel.ro` (`R_X86_64_64` / `R_AARCH64_ABS64`) and build an
`Asm.Elf64Input` via `Asm.mkElf64InputPartitionedRodata`. -/
public def rodataDefsToElf64Input (ds : List RodataDef) (mach : Asm.ElfMach) (text : ByteArray)
    (labels : List Asm.ElfLabel) (textRelocs : List Asm.ElfReloc := [])
    (mapSyms : List Asm.ElfMapSym := []) (textAlign : Nat := 16)
    (exportSyms? : Option (List String) := none) : Except String Asm.Elf64Input :=
  Asm.mkElf64InputPartitionedRodata mach text textAlign text.size labels textRelocs ds
    mapSyms exportSyms?

/-- Partition `ds` into `.rodata` / `.data.rel.ro` and serialize directly into an ELF64 `ET_REL`
object byte array. -/
public def serializeRodataDefsElf64 (ds : List RodataDef) (mach : Asm.ElfMach) (text : ByteArray)
    (labels : List Asm.ElfLabel) (textRelocs : List Asm.ElfReloc := [])
    (mapSyms : List Asm.ElfMapSym := []) (textAlign : Nat := 16)
    (exportSyms? : Option (List String) := none) : Except String ByteArray := do
  let inp ← rodataDefsToElf64Input ds mach text labels textRelocs mapSyms textAlign exportSyms?
  Asm.serializeElf64 inp

/-! ## 4. `WordLoop`-Aligned PHOAS `letconst` Language & `LeanQbe.T` Lowering -/

/-- Logical right shift on 64-bit words matching `WordLoop.lshr64`. -/
@[expose] public def roLshr64 (a b : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (a.toNat >>> b.toNat)

/-- Tuple of `n` PHOAS variables of type `V`. -/
@[expose] public def RoVars (V : Type) : Nat → Type
  | 0 => Unit
  | n + 1 => V × RoVars V n

/-- Tuple of exported function handles indexed by their arities. -/
@[expose] public def RoFns (F : Nat → Type) : List Nat → Type
  | [] => Unit
  | a :: as => F a × RoFns F as

/-- Pure 64-bit word operations matching `WordLoop.Op` (`.const`, `.add`, `.ceq`, `.cult`,
`.shl`, `.lshr`). -/
public inductive RoWordOp : Nat → Type
  | const : BitVec 64 → RoWordOp 0
  | add : RoWordOp 2
  | ceq : RoWordOp 2
  | cult : RoWordOp 2
  | shl : RoWordOp 2
  | lshr : RoWordOp 2

/-- PHOAS function body matching `WordLoop.Body`. -/
public inductive RoWordBody (V : Type) (L : Nat → Type) (F : Nat → Type) : Type
  | ret : V → RoWordBody V L F
  | call : ∀ {a}, F a → RoVars V a → (V → RoWordBody V L F) → RoWordBody V L F
  | letin : ∀ (a : Nat), RoVars V a → RoWordOp a → (V → RoWordBody V L F) → RoWordBody V L F
  | ifnz : V → RoWordBody V L F → RoWordBody V L F → RoWordBody V L F
  | goto : ∀ {a}, RoVars V a → L a → RoWordBody V L F
  | loop : ∀ {ac ab : Nat},
      RoVars V ac →
      (L ac → L ab → RoVars V ac → RoWordBody V L F) →
      (RoVars V ab → RoWordBody V L F) →
      RoWordBody V L F
  | unreach : RoWordBody V L F

/-- PHOAS module with arbitrary chained `letconst`s, `letfn`s, and `export_` matching
`WordLoop.Module`. -/
public inductive RoWordMod (V : Type) (L : Nat → Type) (F : Nat → Type) (sig : List Nat) : Type
  | letconst : ∀ (a : Nat), RoVars V a → RoWordOp a →
      (V → RoWordMod V L F sig) → RoWordMod V L F sig
  | letfn : ∀ (a : Nat), (RoVars V a → RoWordBody V L F) →
      (F a → RoWordMod V L F sig) → RoWordMod V L F sig
  | export_ : RoFns F sig → RoWordMod V L F sig

public abbrev RoPre (n : Nat) : Type := RoVars (BitVec 64) n → Prop
public abbrev RoFnWp (n : Nat) : Type := RoVars (BitVec 64) n → (BitVec 64 → Prop) → Prop

/-- `WordLoop.Op.Wp` weakest precondition (preserving shift-by-`≥ 64` underspecification). -/
@[expose] public def RoWordOp.Wp :
    {a : Nat} → RoWordOp a → RoVars (BitVec 64) a → (BitVec 64 → Prop) → Prop
  | _, .const c, (), Q => Q c
  | _, .add, (x, y, ()), Q => Q (x + y)
  | _, .ceq, (x, y, ()), Q => Q (if x = y then 1 else 0)
  | _, .cult, (x, y, ()), Q => Q (if x < y then 1 else 0)
  | _, .shl, (x, y, ()), Q => ∀ r, (y.toNat < 64 → r = x <<< y) → Q r
  | _, .lshr, (x, y, ()), Q => ∀ r, (y.toNat < 64 → r = roLshr64 x y) → Q r

/-- Exact value computed by `RoWordOp.toT` in `LeanQbe.T` (shift amounts masked mod 64). -/
@[expose] public def RoWordOp.evalT : {a : Nat} → RoWordOp a → RoVars (BitVec 64) a → BitVec 64
  | _, .const c, () => c
  | _, .add, (x, y, ()) => x + y
  | _, .ceq, (x, y, ()) => if x = y then 1 else 0
  | _, .cult, (x, y, ()) => if x < y then 1 else 0
  | _, .shl, (x, y, ()) => x <<< (y.toNat % 64)
  | _, .lshr, (x, y, ()) => x >>> (y.toNat % 64)

/-- Weakest precondition of `RoWordBody` matching `WordLoop.Body.Wp`. -/
public inductive RoWordBody.Wp :
    RoWordBody (BitVec 64) RoPre RoFnWp → (BitVec 64 → Prop) → Prop
  | ret {Q v} : Q v → Wp (.ret v) Q
  | call {a} {f : RoFnWp a} {x k Q Q'} :
      f x Q' → (∀ r, Q' r → Wp (k r) Q) → Wp (.call f x k) Q
  | letin {a args} {op : RoWordOp a} {k Q Q'} :
      op.Wp args Q' → (∀ x, Q' x → Wp (k x) Q) → Wp (.letin a args op k) Q
  | ifnz {c eT eF Q} :
      (c ≠ 0 → Wp eT Q) → (c = 0 → Wp eF Q) → Wp (.ifnz c eT eF) Q
  | goto {a} {l : RoPre a} {arg Q} : l arg → Wp (.goto arg l) Q
  | loop {ac ab : Nat} {arg body after Q} (Pc : RoPre ac) (Pb : RoPre ab) :
      Wp (body Pc Pb arg) Q →
      (∀ argC, Pc argC → Wp (.loop argC body after) Q) →
      (∀ argB, Pb argB → Wp (after argB) Q) →
      Wp (.loop arg body after) Q

/-- Relational lifting over `RoFns`. -/
public inductive RoFnsRel {F₁ F₂ : Nat → Type} (RF : ∀ a, F₁ a → F₂ a → Prop) :
    ∀ sig : List Nat, RoFns F₁ sig → RoFns F₂ sig → Prop
  | nil : RoFnsRel RF [] () ()
  | cons {a : Nat} {as : List Nat} {f₁ : F₁ a} {f₂ : F₂ a}
      {r₁ : RoFns F₁ as} {r₂ : RoFns F₂ as} :
      RF a f₁ f₂ → RoFnsRel RF as r₁ r₂ → RoFnsRel RF (a :: as) (f₁, r₁) (f₂, r₂)

/-- Parametricity simulation for `RoWordBody`. -/
public inductive RoWordBody.Sim {V : Type} {L₁ L₂ : Nat → Type} {F₁ F₂ : Nat → Type}
    (RL : ∀ a, L₁ a → L₂ a → Prop) (RF : ∀ a, F₁ a → F₂ a → Prop) :
    RoWordBody V L₁ F₁ → RoWordBody V L₂ F₂ → Prop
  | ret {v} : Sim RL RF (.ret v) (.ret v)
  | call {a} {f₁ : F₁ a} {f₂ : F₂ a} {x : RoVars V a} {k₁ k₂} :
      RF a f₁ f₂ → (∀ r, Sim RL RF (k₁ r) (k₂ r)) → Sim RL RF (.call f₁ x k₁) (.call f₂ x k₂)
  | letin {a} {args : RoVars V a} {op : RoWordOp a} {k₁ k₂} :
      (∀ r, Sim RL RF (k₁ r) (k₂ r)) → Sim RL RF (.letin a args op k₁) (.letin a args op k₂)
  | ifnz {c a₁ b₁ a₂ b₂} :
      Sim RL RF a₁ a₂ → Sim RL RF b₁ b₂ → Sim RL RF (.ifnz c a₁ b₁) (.ifnz c a₂ b₂)
  | goto {a} {arg : RoVars V a} {l₁ : L₁ a} {l₂ : L₂ a} :
      RL a l₁ l₂ → Sim RL RF (.goto arg l₁) (.goto arg l₂)
  | loop {ac ab} {init : RoVars V ac} {body₁ body₂ after₁ after₂} :
      (∀ c₁ c₂ b₁ b₂, RL ac c₁ c₂ → RL ab b₁ b₂ →
        ∀ x, Sim RL RF (body₁ c₁ b₁ x) (body₂ c₂ b₂ x)) →
      (∀ y, Sim RL RF (after₁ y) (after₂ y)) →
      Sim RL RF (.loop init body₁ after₁) (.loop init body₂ after₂)
  | unreach : Sim RL RF .unreach .unreach

/-- Parametricity simulation for `RoWordMod`. -/
public inductive RoWordMod.Sim {V : Type} {L₁ L₂ : Nat → Type} {F₁ F₂ : Nat → Type}
    (RF : ∀ a, F₁ a → F₂ a → Prop) {sig : List Nat} :
    RoWordMod V L₁ F₁ sig → RoWordMod V L₂ F₂ sig → Prop
  | letconst {a} {args : RoVars V a} {op : RoWordOp a} {k₁ k₂} :
      (∀ r, Sim RF (k₁ r) (k₂ r)) →
      Sim RF (.letconst a args op k₁) (.letconst a args op k₂)
  | letfn {a} {f₁ : RoVars V a → RoWordBody V L₁ F₁} {f₂ : RoVars V a → RoWordBody V L₂ F₂}
      {k₁ k₂} :
      (∀ (RL : ∀ n, L₁ n → L₂ n → Prop) args, RoWordBody.Sim RL RF (f₁ args) (f₂ args)) →
      (∀ g₁ g₂, RF a g₁ g₂ → Sim RF (k₁ g₁) (k₂ g₂)) →
      Sim RF (.letfn a f₁ k₁) (.letfn a f₂ k₂)
  | export_ {fs₁ fs₂} :
      RoFnsRel RF sig fs₁ fs₂ → Sim RF (.export_ fs₁) (.export_ fs₂)

/-- Replicate `i64` `n` times for an `n`-word signature. -/
@[expose, reducible] public def roWordTys (n : Nat) : List Ty :=
  List.replicate n i64

public abbrev RoTLabel (L : List Ty → Type) : Nat → Type := fun n => L (roWordTys n)
public abbrev RoTFn : Nat → Type := fun _ => Sym

/-- Convert `RoVars (V i64) n` into IR `Tup (Arg V) (roWordTys n)`. -/
@[expose] public def roToArgs {V : Ty → Type} :
    (n : Nat) → RoVars (V i64) n → Tup (Arg V) (roWordTys n)
  | 0, () => ()
  | n + 1, (x, xs) => (.var x, roToArgs n xs)

/-- Convert IR `Tup V (roWordTys n)` into `RoVars (V i64) n`. -/
@[expose] public def roOfTup {V : Ty → Type} : (n : Nat) → Tup V (roWordTys n) → RoVars (V i64) n
  | 0, () => ()
  | n + 1, (x, xs) => (x, roOfTup n xs)

/-- Lower one `RoWordOp` to `LeanQbe.T.Expr`. -/
@[expose] public def RoWordOp.toT {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    {a : Nat} → RoWordOp a → RoVars (V i64) a → (V i64 → Expr V L rs) → Expr V L rs
  | _, .const c, (), k => .let_ (op1 (.copy i64) (.imm c)) fun r => k r.1
  | _, .add, (x, y, ()), k => .let_ (op2 (.add i64) (.var x) (.var y)) fun r => k r.1
  | _, .ceq, (x, y, ()), k =>
    .let_ (op2 (.eq i64) (.var x) (.var y)) fun c =>
    .let_ (op1 (.ofBool 64) (.var c.1)) fun r => k r.1
  | _, .cult, (x, y, ()), k =>
    .let_ (op2 (.ult i64) (.var x) (.var y)) fun c =>
    .let_ (op1 (.ofBool 64) (.var c.1)) fun r => k r.1
  | _, .shl, (x, y, ()), k => .let_ (op2 (.shl i64) (.var x) (.var y)) fun r => k r.1
  | _, .lshr, (x, y, ()), k => .let_ (op2 (.lshr i64) (.var x) (.var y)) fun r => k r.1

/-- Lower a `RoWordBody` to `LeanQbe.T.Expr`. -/
@[expose] public def RoWordBody.toT {V : Ty → Type} {L : List Ty → Type} :
    RoWordBody (V i64) (RoTLabel L) RoTFn → Expr V L [i64]
  | .ret v => .ret (.var v, ())
  | .call (a := a) f x k =>
    .call f (as := roWordTys a) (bs := [i64]) (roToArgs a x) fun r => toT (k r.1)
  | .letin _ args op k => op.toT args fun r => toT (k r)
  | .ifnz c eT eF =>
    .let_ (op2 (.ne i64) (.var c) (.imm 0#64)) fun nz =>
    .jnz (.var nz.1) (toT eT) (toT eF)
  | .goto (a := a) arg l => .jump l (roToArgs a arg)
  | .loop (ac := ac) (ab := ab) init body after =>
    .group (sig := [roWordTys ac, roWordTys ab])
      (fun Js => .cons (fun xs => toT (body Js.1 Js.2.1 (roOfTup ac xs)))
        (.cons (fun xs => toT (after (roOfTup ab xs))) .nil))
      (fun Js => .jump Js.1 (roToArgs ac init))
  | .unreach => .hlt

/-- Collect function arities across a `RoWordMod` (evaluating `letconst` chains via `evalT`). -/
@[expose] public def RoWordMod.fnArities {L : Nat → Type} {sig : List Nat} (names : List Sym) :
    Nat → RoWordMod (BitVec 64) L RoTFn sig → List Nat
  | j, .letconst _ args op k => fnArities names j (k (op.evalT args))
  | j, .letfn a _ k => a :: fnArities names (j + 1) (k (names.getD j ""))
  | _, .export_ _ => []

/-- Resolve exported function names across a `RoWordMod` (supporting arbitrary `letconst`s). -/
@[expose] public def RoWordMod.exportNames {L : Nat → Type} {sig : List Nat} (names : List Sym) :
    Nat → RoWordMod (BitVec 64) L RoTFn sig → RoFns RoTFn sig
  | j, .letconst _ args op k => exportNames names j (k (op.evalT args))
  | j, .letfn _ _ k => exportNames names (j + 1) (k (names.getD j ""))
  | _, .export_ fs => fs

/-- Extract all `letconst`-bound 64-bit constants in module order as `RoConst.word64` entries. -/
@[expose] public def RoWordMod.toRoConsts {L : Nat → Type} {sig : List Nat}
    (fnNames constNames : List Sym) :
    Nat → Nat → RoWordMod (BitVec 64) L RoTFn sig → List RoConst
  | j, cIdx, .letconst _ args op k =>
    let v := op.evalT args
    let sym := constNames.getD cIdx s!"k_const_{cIdx}"
    .word64 sym v :: toRoConsts fnNames constNames j (cIdx + 1) (k v)
  | j, cIdx, .letfn _ _ k =>
    toRoConsts fnNames constNames (j + 1) cIdx (k (fnNames.getD j ""))
  | _, _, .export_ _ => []

/-- Translate the body of function `i` (materializing all enclosing `letconst` bindings). -/
@[expose] public def RoWordMod.fnBody {V : Ty → Type} {L : List Ty → Type} {sig : List Nat}
    (names : List Sym) (arity : Nat) (xs : Tup V (roWordTys arity)) (i : Nat) :
    Nat → RoWordMod (V i64) (RoTLabel L) RoTFn sig → Expr V L [i64]
  | j, .letconst _ args op k =>
    op.toT args fun r => fnBody names arity xs i j (k r)
  | j, .letfn a f k =>
    if j = i then
      if h : a = arity then (f (roOfTup a (h ▸ xs))).toT else .hlt
    else fnBody names arity xs i (j + 1) (k (names.getD j ""))
  | _, .export_ _ => .hlt

/-- Lower a parametric `RoWordMod` (with arbitrary `letconst` chains) to `LeanQbe.T.Module`. -/
@[expose] public def RoWordMod.toT {sig : List Nat} (names : List Sym)
    (m : ∀ (V : Ty → Type) (L : List Ty → Type),
      RoWordMod (V i64) (RoTLabel L) RoTFn sig) : LeanQbe.T.Module where
  fns := (RoWordMod.fnArities names 0 (m Val Cont)).zipIdx.map fun (arity, i) =>
    ⟨names.getD i "", roWordTys arity, [i64],
      fun V L xs => RoWordMod.fnBody names arity xs i 0 (m V L)⟩

/-- Function specification paired with its arity. -/
public structure RoAnySpec where
  arity : Nat
  F : RoFnWp arity

/-- Module WP paired with the ordered list of `letfn` specs (supporting arbitrary `letconst`s). -/
@[expose] public def RoWordMod.WpWith {sig : List Nat} :
    List RoAnySpec → RoWordMod (BitVec 64) RoPre RoFnWp sig → RoFns RoFnWp sig → Prop
  | Fs, .letconst _ args op k, specs =>
    ∃ Q', op.Wp args Q' ∧ WpWith Fs (k (op.evalT args)) specs
  | S :: Fs, .letfn a f k, specs =>
    ∃ F : RoFnWp a, S = ⟨a, F⟩ ∧ (∀ args Q, F args Q → RoWordBody.Wp (f args) Q) ∧
      WpWith Fs (k F) specs
  | [], .export_ funcs, specs =>
    RoFnsRel (fun _ spec f => ∀ args Q, spec args Q → f args Q) sig specs funcs
  | _, _, _ => False

/-- Convert `RoVars (BitVec 64) n` to IR `Tup Val (roWordTys n)`. -/
@[expose] public def roToTup (n : Nat) (a : RoVars (BitVec 64) n) : Tup Val (roWordTys n) :=
  vals (roToArgs (V := Val) n a)

/-- Contract environment giving function `i` its specification `Fs[i]`. -/
@[expose] public def roEnvOf (names : List Sym) (Fs : List RoAnySpec) : Env :=
  fun f as bs xs m Q _ =>
    ∃ (i : Nat) (S : RoAnySpec) (args : RoVars (BitVec 64) S.arity) (Q' : BitVec 64 → Prop),
      Fs[i]? = some S ∧ f = names.getD i "" ∧ S.F args Q' ∧
      (⟨as, bs, xs, Q⟩ : (as : List Ty) × (bs : List Ty) × (Tup Val as × Post bs)) =
        ⟨roWordTys S.arity, [i64], roToTup S.arity args, fun r m' => Q' r.1 ∧ m' = m⟩

/-- Label soundness invariant in memory `m`. -/
public def RoLabelOk (m : Mem 64) : ∀ n, RoPre n → Cont (roWordTys n) → Prop :=
  fun n P J => ∀ a, P a → J (roToTup n a) m

/-- Function contract satisfaction in `Γ`. -/
public def RoFnOk (Γ : Env) : ∀ n, RoFnWp n → Sym → Prop :=
  fun n F f => ∀ args (Q : BitVec 64 → Prop) (m : Mem 64), F args Q →
    Γ f (roWordTys n) [i64] (roToTup n args) m (fun r m' => Q r.1 ∧ m' = m) (fun _ _ _ _ => False)

/-! ## 5. Alignment, `.rodata` Slice-Projection, & Struct-Table Read Lemmas (`<= std3`) -/

public theorem alignRo_dvd (n a : Nat) (ha : 0 < a) : a ∣ alignRo n a := by
  unfold alignRo
  by_cases h1 : a ≤ 1
  · have : a = 1 := by omega
    subst this
    exact Nat.one_dvd n
  · simp only [h1, ↓reduceIte]
    exact ⟨(n + a - 1) / a, Nat.mul_comm _ _⟩

public theorem le_alignRo (n a : Nat) : n ≤ alignRo n a := by
  unfold alignRo
  by_cases h1 : a ≤ 1
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    have ha : 0 < a := by omega
    have hdiv := Nat.div_add_mod (n + a - 1) a
    rw [Nat.mul_comm] at hdiv
    have hmod : (n + a - 1) % a < a := Nat.mod_lt _ ha
    omega

public theorem word64ToByteArray_byteList (v : BitVec 64) :
    (word64ToByteArray v).data.toList = Int.toBytes 8 v.toInt := rfl

public theorem word64ToByteArray_size (v : BitVec 64) :
    (word64ToByteArray v).size = 8 := by
  change (word64ToByteArray v).data.toList.length = 8
  rw [word64ToByteArray_byteList]
  exact Int.toBytes_length 8 v.toInt

public theorem RoConst.align_pos (rc : RoConst) : 0 < rc.align := by
  cases rc <;> dsimp only [RoConst.align] <;> omega

public theorem RoConst.byteSize_eq (rc : RoConst) : rc.byteSize = rc.byteList.length := by
  cases rc with
  | word64 _ v => exact (word64ToByteArray_size v).symm
  | blob _ _ d => rfl
  | structTable _ _ _ _ _ d _ => rfl

private theorem drop_take_append_prefix {α : Type} {xs ys sub : List α} {off : Nat}
    (hfit : off + sub.length ≤ xs.length)
    (hsub : (xs.drop off).take sub.length = sub) :
    ((xs ++ ys).drop off).take sub.length = sub := by
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  exact hsub

private theorem RoPackRel.imp {R₁ R₂ : RoConst → RoEntry → Prop}
    {cs : List RoConst} {es : List RoEntry}
    (h : RoPackRel R₁ cs es) (hf : ∀ rc e, R₁ rc e → R₂ rc e) :
    RoPackRel R₂ cs es := by
  induction h with
  | nil => exact .nil
  | cons hHead _ ih => exact .cons (hf _ _ hHead) ih

private theorem RoPackRel.append {R : RoConst → RoEntry → Prop}
    {cs₁ cs₂ : List RoConst} {es₁ es₂ : List RoEntry}
    (h₁ : RoPackRel R cs₁ es₁) (h₂ : RoPackRel R cs₂ es₂) :
    RoPackRel R (cs₁ ++ cs₂) (es₁ ++ es₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hHead _ ih => exact .cons hHead ih

private theorem RoPackRel.mem_right {R : RoConst → RoEntry → Prop}
    {cs : List RoConst} {es : List RoEntry} {e : RoEntry}
    (h : RoPackRel R cs es) (he : e ∈ es) : ∃ rc ∈ cs, R rc e := by
  induction h with
  | nil => cases he
  | cons hHead _ ih =>
    rcases List.mem_cons.mp he with rfl | hTail
    · exact ⟨_, List.mem_cons_self, hHead⟩
    · obtain ⟨rc, hMem, hR⟩ := ih hTail
      exact ⟨rc, List.mem_cons_of_mem _ hMem, hR⟩

private theorem foldl_packRoStep_spec :
    ∀ (cs : List RoConst) (curSize : Nat) (curArr : Array UInt8) (revAcc : List RoEntry)
      (prevCs : List RoConst),
      curArr.toList.length = curSize →
      RoPackRel
        (fun rc e =>
          e.sym = rc.sym ∧ e.align = rc.align ∧ e.size = rc.byteList.length ∧
            0 < e.align ∧ e.align ∣ e.offset ∧
            e.offset + rc.byteList.length ≤ curArr.toList.length ∧
            (curArr.toList.drop e.offset).take rc.byteList.length = rc.byteList)
        prevCs revAcc.reverse →
      let res := cs.foldl packRoStep (curSize, curArr, revAcc)
      res.2.1.toList.length = res.1 ∧
      RoPackRel
        (fun rc e =>
          e.sym = rc.sym ∧ e.align = rc.align ∧ e.size = rc.byteList.length ∧
            0 < e.align ∧ e.align ∣ e.offset ∧
            e.offset + rc.byteList.length ≤ res.2.1.toList.length ∧
            (res.2.1.toList.drop e.offset).take rc.byteList.length = rc.byteList)
        (prevCs ++ cs) res.2.2.reverse
  | [], _, _, _, _, hSz, hPrev => by
    rw [List.append_nil]
    exact ⟨hSz, hPrev⟩
  | rc :: cs, curSize, curArr, revAcc, prevCs, hCurSz, hPrev => by
    let al := rc.align
    let off := alignRo curSize al
    let padded := curArr ++ Array.replicate (off - curSize) (0 : UInt8)
    let payload := rc.bytes.data
    let pSize := rc.byteSize
    let entry : RoEntry := { sym := rc.sym, offset := off, size := pSize, align := al }
    let nextArr := padded ++ payload
    have hLe : curSize ≤ off := le_alignRo curSize al
    have hPaddedList :
        padded.toList = curArr.toList ++ List.replicate (off - curSize) 0 := by
      dsimp only [padded]
      rw [Array.toList_append, Array.toList_replicate]
    have hPaddedLen : padded.toList.length = off := by
      rw [hPaddedList, List.length_append, hCurSz, List.length_replicate]
      omega
    have hNextList : nextArr.toList = padded.toList ++ rc.byteList := by
      dsimp only [nextArr, payload, RoConst.byteList]
      rw [Array.toList_append]
    have hByteSz : pSize = rc.byteList.length := rc.byteSize_eq
    have hNextSz : nextArr.toList.length = off + pSize := by
      rw [hNextList, List.length_append, hPaddedLen, hByteSz]
    have hPrevExt :
        RoPackRel
          (fun r e =>
            e.sym = r.sym ∧ e.align = r.align ∧ e.size = r.byteList.length ∧
              0 < e.align ∧ e.align ∣ e.offset ∧
              e.offset + r.byteList.length ≤ nextArr.toList.length ∧
              (nextArr.toList.drop e.offset).take r.byteList.length = r.byteList)
          prevCs revAcc.reverse := by
      refine hPrev.imp fun r e ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ?_
      have hNextSuffix :
          nextArr.toList =
            curArr.toList ++ (List.replicate (off - curSize) 0 ++ rc.byteList) := by
        rw [hNextList, hPaddedList, List.append_assoc]
      refine ⟨h1, h2, h3, h4, h5, ?_, ?_⟩
      · rw [hNextSuffix, List.length_append]; omega
      · rw [hNextSuffix]; exact drop_take_append_prefix h6 h7
    have hEntrySpec :
        entry.sym = rc.sym ∧ entry.align = rc.align ∧ entry.size = rc.byteList.length ∧
          0 < entry.align ∧ entry.align ∣ entry.offset ∧
          entry.offset + rc.byteList.length ≤ nextArr.toList.length ∧
          (nextArr.toList.drop entry.offset).take rc.byteList.length = rc.byteList := by
      have hAlPos : 0 < al := rc.align_pos
      refine ⟨rfl, rfl, hByteSz, hAlPos, alignRo_dvd curSize al hAlPos, ?_, ?_⟩
      · rw [hNextList, List.length_append, hPaddedLen]; exact Nat.le_refl _
      · rw [hNextList]
        have hDrop : (padded.toList ++ rc.byteList).drop off = rc.byteList := by
          rw [← hPaddedLen, List.drop_left]
        dsimp only [entry]
        rw [hDrop, List.take_of_length_le (Nat.le_refl _)]
    have hCombined :
        RoPackRel
          (fun r e =>
            e.sym = r.sym ∧ e.align = r.align ∧ e.size = r.byteList.length ∧
              0 < e.align ∧ e.align ∣ e.offset ∧
              e.offset + r.byteList.length ≤ nextArr.toList.length ∧
              (nextArr.toList.drop e.offset).take r.byteList.length = r.byteList)
          (prevCs ++ [rc]) (entry :: revAcc).reverse := by
      rw [List.reverse_cons]
      exact hPrevExt.append (.cons hEntrySpec .nil)
    have hRec :=
      foldl_packRoStep_spec cs (off + pSize) nextArr (entry :: revAcc) (prevCs ++ [rc])
        hNextSz hCombined
    rw [List.append_assoc, List.singleton_append] at hRec
    exact hRec

/-- Exact byte length of `(RoDataImage.pack consts).byteList` matches the final packed cursor. -/
public theorem RoDataImage.pack_byteList_length (consts : List RoConst) :
    (RoDataImage.pack consts).byteList.length = (consts.foldl packRoStep (0, #[], [])).1 :=
  (foldl_packRoStep_spec consts 0 #[] [] [] rfl .nil).1

/-- Master soundness theorem of `RoDataImage.pack`: every `RoConst` in `consts` is placed at an
aligned offset (`e.align ∣ e.offset`) and its exact byte payload sits at `HasSlice e.offset`. -/
public theorem RoDataImage.pack_spec (consts : List RoConst) :
    RoPackRel
      (fun rc e =>
        e.sym = rc.sym ∧ e.align = rc.align ∧ e.size = rc.byteList.length ∧
          0 < e.align ∧ e.align ∣ e.offset ∧
          (RoDataImage.pack consts).HasSlice e.offset rc.byteList)
      consts (RoDataImage.pack consts).entries := by
  have h := (foldl_packRoStep_spec consts 0 #[] [] [] rfl .nil).2
  rw [List.nil_append] at h
  exact h.imp fun _ _ ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- Every entry in `(RoDataImage.pack consts).entries` satisfies `0 < e.align ∧ e.align ∣ e.offset`
and lies in bounds of `(RoDataImage.pack consts).byteList`. -/
public theorem RoDataImage.pack_entry_aligned {consts : List RoConst} {e : RoEntry}
    (he : e ∈ (RoDataImage.pack consts).entries) :
    0 < e.align ∧ e.align ∣ e.offset ∧
      e.offset + e.size ≤ (RoDataImage.pack consts).byteList.length := by
  obtain ⟨_, _, _, _, hSz, hPos, hDvd, hFit, _⟩ :=
    (RoDataImage.pack_spec consts).mem_right he
  exact ⟨hPos, hDvd, hSz ▸ hFit⟩

/-- `RoDataImage.packChecked` returns the exact `RoDataImage.pack` result when validation passes. -/
public theorem RoDataImage.packChecked_eq_pack {consts : List RoConst} {img : RoDataImage}
    (h : RoDataImage.packChecked consts = .ok img) :
    img = RoDataImage.pack consts := by
  unfold RoDataImage.packChecked at h
  cases hc : validateRoConsts consts with
  | error e => simp [hc] at h
  | ok u =>
    simp [hc] at h
    exact h.symm

/-- Soundness theorem for `RoDataImage.packChecked`: every packed entry matches
`RoDataImage.pack_spec`. -/
public theorem RoDataImage.packChecked_spec {consts : List RoConst} {img : RoDataImage}
    (h : RoDataImage.packChecked consts = .ok img) :
    RoPackRel
      (fun rc e =>
        e.sym = rc.sym ∧ e.align = rc.align ∧ e.size = rc.byteList.length ∧
          0 < e.align ∧ e.align ∣ e.offset ∧
          img.HasSlice e.offset rc.byteList)
      consts img.entries := by
  rcases RoDataImage.packChecked_eq_pack h with rfl
  exact RoDataImage.pack_spec consts

/-- Exact separation-logic decomposition of a packed `.rodata` image `imgBytes` into a sub-slice
`sub` at byte offset `off`, together with its prefix and suffix frames. -/
public theorem rodata_slice_eq {base : BitVec 64} {imgBytes sub : List UInt8} {off : Nat}
    (hlen : imgBytes.length ≤ 2 ^ 64)
    (hoff : off + sub.length ≤ imgBytes.length)
    (hsub : (imgBytes.drop off).take sub.length = sub) :
    bytes base imgBytes =
      (bytes (base + BitVec.ofNat 64 off) sub ⋆
        (bytes base (imgBytes.take off) ⋆
          bytes (base + BitVec.ofNat 64 (off + sub.length))
            (imgBytes.drop (off + sub.length)))) := by
  have hsplit :
      imgBytes =
        imgBytes.take off ++
          ((imgBytes.drop off).take sub.length ++ imgBytes.drop (off + sub.length)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have htk : (imgBytes.take off).length = off := List.length_take_of_le (by omega)
  have hsl : ((imgBytes.drop off).take sub.length).length = sub.length :=
    List.length_take_of_le (by simp; omega)
  change Eq (imgBytes.At base) =
    (Eq (sub.At (base + BitVec.ofNat 64 off)) ⋆
      (Eq ((imgBytes.take off).At base) ⋆
        Eq ((imgBytes.drop (off + sub.length)).At
          (base + BitVec.ofNat 64 (off + sub.length)))))
  have haddr :
      base + BitVec.ofNat 64 off + BitVec.ofNat 64 sub.length =
        base + BitVec.ofNat 64 (off + sub.length) := by
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]
  conv => lhs; rw [hsplit]
  rw [eq_append_At base (imgBytes.take off) _ (by simp [htk, hsl]; omega),
    htk,
    eq_append_At (base + BitVec.ofNat 64 off) ((imgBytes.drop off).take sub.length) _
      (by simp [hsl]; omega),
    hsl, hsub, haddr]
  ac_rfl

/-- Project a sub-slice `sub` at offset `off` out of `(bytes base imgBytes ⋆ R) m`. -/
public theorem rodata_slice_of_image {base : BitVec 64} {imgBytes sub : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : imgBytes.length ≤ 2 ^ 64)
    (hoff : off + sub.length ≤ imgBytes.length)
    (hsub : (imgBytes.drop off).take sub.length = sub)
    (hm : (bytes base imgBytes ⋆ R) m) :
    (bytes (base + BitVec.ofNat 64 off) sub ⋆
      ((bytes base (imgBytes.take off) ⋆
        bytes (base + BitVec.ofNat 64 (off + sub.length))
          (imgBytes.drop (off + sub.length))) ⋆ R)) m := by
  rw [rodata_slice_eq hlen hoff hsub] at hm
  exact sep_cast hm (by ac_rfl)

/-- Recombine a projected `.rodata` sub-slice back into `(bytes base imgBytes ⋆ R) m`. -/
public theorem rodata_unslice_of_image {base : BitVec 64} {imgBytes sub : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : imgBytes.length ≤ 2 ^ 64)
    (hoff : off + sub.length ≤ imgBytes.length)
    (hsub : (imgBytes.drop off).take sub.length = sub)
    (hm : (bytes (base + BitVec.ofNat 64 off) sub ⋆
      ((bytes base (imgBytes.take off) ⋆
        bytes (base + BitVec.ofNat 64 (off + sub.length))
          (imgBytes.drop (off + sub.length))) ⋆ R)) m) :
    (bytes base imgBytes ⋆ R) m := by
  rw [rodata_slice_eq hlen hoff hsub]
  exact sep_cast hm (by ac_rfl)

/-- Reversible focus on a `.rodata` sub-slice `img.HasSlice off sub` inside `img.byteList`. -/
public theorem RoDataImage.focus_slice (img : RoDataImage) {base : BitVec 64} {off : Nat}
    {sub : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : img.byteList.length ≤ 2 ^ 64)
    (hslice : img.HasSlice off sub)
    (hm : (LeanQbe.T.bytes base img.byteList ⋆ R) m) :
    ∃ R' : Mem 64 → Prop,
      (LeanQbe.T.bytes (base + BitVec.ofNat 64 off) sub ⋆ R') m ∧
      ∀ m', (LeanQbe.T.bytes (base + BitVec.ofNat 64 off) sub ⋆ R') m' →
        (LeanQbe.T.bytes base img.byteList ⋆ R) m' :=
  ⟨_, rodata_slice_of_image hlen hslice.1 hslice.2 hm,
    fun _ hm' => rodata_unslice_of_image hlen hslice.1 hslice.2 hm'⟩

public theorem roTableEntryBytes_length {bs : List UInt8} {count elemSize i : Nat}
    (hlen : bs.length = count * elemSize) (hi : i < count) :
    (roTableEntryBytes bs elemSize i).length = elemSize := by
  unfold roTableEntryBytes
  apply List.length_take_of_le
  rw [List.length_drop, hlen]
  have hle : (i + 1) * elemSize ≤ count * elemSize := Nat.mul_le_mul_right elemSize hi
  rw [Nat.succ_mul, Nat.mul_comm i elemSize] at hle
  omega

/-- Generic `O(1)` separation-logic focus on struct row `i` of a packed struct table. -/
public theorem roTable_at_mem {S : Type} {base : BitVec 64} {bs : List UInt8}
    {count elemSize : Nat} {toBytes : S → List UInt8} {fromBytes : List UInt8 → S}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hTblLen : bs.length = count * elemSize)
    (hBound : count * elemSize ≤ 2 ^ 64)
    (hToFrom : ∀ rowBs, rowBs.length = elemSize → toBytes (fromBytes rowBs) = rowBs)
    (hm : (bytes base bs ⋆ R) m) (i : Nat) (hi : i < count) :
    let row := fromBytes (roTableEntryBytes bs elemSize i)
    (bytes (base + BitVec.ofNat 64 (elemSize * i)) (toBytes row) ⋆
      ((bytes base (bs.take (elemSize * i)) ⋆
        bytes (base + BitVec.ofNat 64 (elemSize * i + elemSize))
          (bs.drop (elemSize * i + elemSize))) ⋆ R)) m := by
  dsimp only
  have hRowLen := roTableEntryBytes_length hTblLen hi
  have hRowEq := hToFrom (roTableEntryBytes bs elemSize i) hRowLen
  have hToLen : (toBytes (fromBytes (roTableEntryBytes bs elemSize i))).length = elemSize := by
    rw [hRowEq]; exact hRowLen
  have hOffFit : elemSize * i + elemSize ≤ bs.length := by
    rw [hTblLen]
    have hle : (i + 1) * elemSize ≤ count * elemSize := Nat.mul_le_mul_right elemSize hi
    rw [Nat.succ_mul, Nat.mul_comm i elemSize] at hle
    exact hle
  have hSub :
      (bs.drop (elemSize * i)).take
          (toBytes (fromBytes (roTableEntryBytes bs elemSize i))).length =
        toBytes (fromBytes (roTableEntryBytes bs elemSize i)) := by
    rw [hToLen, hRowEq]; rfl
  have hm' := rodata_slice_of_image (by omega) (by rw [hToLen]; exact hOffFit) hSub hm
  simpa only [hToLen] using hm'

/-- Reversible focus on row `i` (indexed by `Nat`) of a packed struct table. -/
public theorem roTable_focus_nat {S : Type} {base : BitVec 64} {bs : List UInt8}
    {count elemSize : Nat} {toBytes : S → List UInt8} {fromBytes : List UInt8 → S}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hTblLen : bs.length = count * elemSize)
    (hBound : count * elemSize ≤ 2 ^ 64)
    (hToFrom : ∀ rowBs, rowBs.length = elemSize → toBytes (fromBytes rowBs) = rowBs)
    (hm : (bytes base bs ⋆ R) m) (i : Nat) (hi : i < count) :
    let row := fromBytes (roTableEntryBytes bs elemSize i)
    ∃ R' : Mem 64 → Prop,
      (bytes (base + BitVec.ofNat 64 (elemSize * i)) (toBytes row) ⋆ R') m ∧
      ∀ m', (bytes (base + BitVec.ofNat 64 (elemSize * i)) (toBytes row) ⋆ R') m' →
        (bytes base bs ⋆ R) m' := by
  dsimp only
  have hRowLen := roTableEntryBytes_length hTblLen hi
  have hRowEq := hToFrom (roTableEntryBytes bs elemSize i) hRowLen
  have hToLen : (toBytes (fromBytes (roTableEntryBytes bs elemSize i))).length = elemSize := by
    rw [hRowEq]; exact hRowLen
  have hOffFit :
      elemSize * i + (toBytes (fromBytes (roTableEntryBytes bs elemSize i))).length ≤
        bs.length := by
    rw [hToLen, hTblLen]
    have hle : (i + 1) * elemSize ≤ count * elemSize := Nat.mul_le_mul_right elemSize hi
    rw [Nat.succ_mul, Nat.mul_comm i elemSize] at hle
    exact hle
  have hSub :
      (bs.drop (elemSize * i)).take
          (toBytes (fromBytes (roTableEntryBytes bs elemSize i))).length =
        toBytes (fromBytes (roTableEntryBytes bs elemSize i)) := by
    rw [hToLen, hRowEq]; rfl
  exact ⟨_, rodata_slice_of_image (by omega) hOffFit hSub hm,
    fun _ hm' => rodata_unslice_of_image (by omega) hOffFit hSub hm'⟩

/-- Reversible focus on row `idx : BitVec 64` at C0 pointer `base + idx * elemSize`. -/
public theorem roTable_focus_u64 {S : Type} {base : BitVec 64} {bs : List UInt8}
    {count elemSize : Nat} {toBytes : S → List UInt8} {fromBytes : List UInt8 → S}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hTblLen : bs.length = count * elemSize)
    (hBound : count * elemSize ≤ 2 ^ 64)
    (hToFrom : ∀ rowBs, rowBs.length = elemSize → toBytes (fromBytes rowBs) = rowBs)
    (hm : (bytes base bs ⋆ R) m) (idx : BitVec 64) (hi : idx.toNat < count) :
    let row := fromBytes (roTableEntryBytes bs elemSize idx.toNat)
    ∃ R' : Mem 64 → Prop,
      (bytes (base + idx * BitVec.ofNat 64 elemSize) (toBytes row) ⋆ R') m ∧
      ∀ m', (bytes (base + idx * BitVec.ofNat 64 elemSize) (toBytes row) ⋆ R') m' →
        (bytes base bs ⋆ R) m' := by
  have hmul : idx * BitVec.ofNat 64 elemSize = BitVec.ofNat 64 (elemSize * idx.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod, Nat.mul_comm]
  rw [hmul]
  exact roTable_focus_nat hTblLen hBound hToFrom hm idx.toNat hi

/-- Reversible focus on row `idx : BitVec 32` at C0 pointer `base + idx.setWidth 64 * elemSize`. -/
public theorem roTable_focus_u32 {S : Type} {base : BitVec 64} {bs : List UInt8}
    {count elemSize : Nat} {toBytes : S → List UInt8} {fromBytes : List UInt8 → S}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hTblLen : bs.length = count * elemSize)
    (hBound : count * elemSize ≤ 2 ^ 64)
    (hToFrom : ∀ rowBs, rowBs.length = elemSize → toBytes (fromBytes rowBs) = rowBs)
    (hm : (bytes base bs ⋆ R) m) (idx : BitVec 32) (hi : idx.toNat < count) :
    let row := fromBytes (roTableEntryBytes bs elemSize idx.toNat)
    ∃ R' : Mem 64 → Prop,
      (bytes (base + idx.setWidth 64 * BitVec.ofNat 64 elemSize) (toBytes row) ⋆ R') m ∧
      ∀ m', (bytes (base + idx.setWidth 64 * BitVec.ofNat 64 elemSize) (toBytes row) ⋆ R') m' →
        (bytes base bs ⋆ R) m' := by
  have hi64 : (idx.setWidth 64).toNat = idx.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
    exact Nat.lt_trans idx.isLt (by decide)
  have h := roTable_focus_u64 hTblLen hBound hToFrom hm (idx.setWidth 64) (hi64 ▸ hi)
  simpa only [hi64] using h

private theorem drop_take_subslice {α : Type} (xs : List α) (a m off k : Nat)
    (hfit : off + k ≤ m) :
    (((xs.drop a).take m).drop off).take k = (xs.drop (a + off)).take k := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]

/-- Direct `loadVal` theorem for any scalar field `proj : S → BitVec bits` of row `i` in a
packed struct table (`O(1)` proof term, zero `List UInt8` unfolding). -/
public theorem roTable_loadVal_field {S : Type} {bits : Nat} {base addr : BitVec 64}
    {bs : List UInt8} {count elemSize fOff : Nat}
    {toBytes : S → List UInt8} {fromBytes : List UInt8 → S}
    {proj : S → BitVec bits} {R : Mem 64 → Prop} {m : Mem 64}
    (hByteBound : (Ty.bits bits).bytes ≤ 2 ^ 64)
    (hTblLen : bs.length = count * elemSize)
    (hBound : count * elemSize ≤ 2 ^ 64)
    (hToFrom : ∀ rowBs, rowBs.length = elemSize → toBytes (fromBytes rowBs) = rowBs)
    (hSlice : ∀ s : S,
      ((toBytes s).drop fOff).take (Ty.bits bits).bytes =
        Int.toBytes (Ty.bits bits).bytes (proj s).toInt)
    (hfFit : fOff + (Ty.bits bits).bytes ≤ elemSize)
    (hm : (bytes base bs ⋆ R) m)
    (i : Nat) (hi : i < count)
    (hAddr : addr = base + BitVec.ofNat 64 (elemSize * i + fOff)) :
    loadVal m (.bits bits) addr =
      some (proj (fromBytes (roTableEntryBytes bs elemSize i))) := by
  subst hAddr
  let row := fromBytes (roTableEntryBytes bs elemSize i)
  have hRowLen := roTableEntryBytes_length hTblLen hi
  have hRowEq : toBytes row = roTableEntryBytes bs elemSize i := hToFrom _ hRowLen
  have hFieldBytes :
      (bs.drop (elemSize * i + fOff)).take (Ty.bits bits).bytes =
        Int.toBytes (Ty.bits bits).bytes (proj row).toInt := by
    rw [← drop_take_subslice bs (elemSize * i) elemSize fOff (Ty.bits bits).bytes hfFit]
    change (((roTableEntryBytes bs elemSize i).drop fOff).take (Ty.bits bits).bytes) = _
    rw [← hRowEq]
    exact hSlice row
  have hValLen : (Int.toBytes (Ty.bits bits).bytes (proj row).toInt).length =
      (Ty.bits bits).bytes :=
    Int.toBytes_length _ _
  have hAbsFit :
      (elemSize * i + fOff) +
          (Int.toBytes (Ty.bits bits).bytes (proj row).toInt).length ≤
        bs.length := by
    rw [hValLen, hTblLen]
    have hle : (i + 1) * elemSize ≤ count * elemSize := Nat.mul_le_mul_right elemSize hi
    rw [Nat.succ_mul, Nat.mul_comm i elemSize] at hle
    omega
  have hSub :
      (bs.drop (elemSize * i + fOff)).take
          (Int.toBytes (Ty.bits bits).bytes (proj row).toInt).length =
        Int.toBytes (Ty.bits bits).bytes (proj row).toInt := by
    rw [hValLen]; exact hFieldBytes
  have hmSlice := rodata_slice_of_image (by omega) hAbsFit hSub hm
  change (Eq ((Int.toBytes (Ty.bits bits).bytes (proj row).toInt).At
    (base + BitVec.ofNat 64 (elemSize * i + fOff))) ⋆ _) m at hmSlice
  rw [loadVal_toBytes_bits hByteBound hmSlice, BitVec.ofInt_toInt]

/-- Direct `LeanQbe.T.wp` step theorem for loading any scalar field of row `i` in a packed
struct table. -/
public theorem roTable_load_field_wp {S : Type} {bits : Nat} {Γ : Env} {rs : List Ty}
    {Q : Post rs} {X : XPost} {base : BitVec 64} {a : Arg Val i64}
    {k : Val (.bits bits) → Expr Val Cont rs}
    {bs : List UInt8} {count elemSize fOff : Nat}
    {toBytes : S → List UInt8} {fromBytes : List UInt8 → S}
    {proj : S → BitVec bits} {R : Mem 64 → Prop} {m : Mem 64}
    (hByteBound : (Ty.bits bits).bytes ≤ 2 ^ 64)
    (hTblLen : bs.length = count * elemSize)
    (hBound : count * elemSize ≤ 2 ^ 64)
    (hToFrom : ∀ rowBs, rowBs.length = elemSize → toBytes (fromBytes rowBs) = rowBs)
    (hSlice : ∀ s : S,
      ((toBytes s).drop fOff).take (Ty.bits bits).bytes =
        Int.toBytes (Ty.bits bits).bytes (proj s).toInt)
    (hfFit : fOff + (Ty.bits bits).bytes ≤ elemSize)
    (hm : (bytes base bs ⋆ R) m)
    (i : Nat) (hi : i < count)
    (hAddr : a.val = base + BitVec.ofNat 64 (elemSize * i + fOff))
    (hk : wp Γ Q X (k (proj (fromBytes (roTableEntryBytes bs elemSize i)))) m) :
    wp Γ Q X (.load (.bits bits) a k) m := by
  rw [wp_load]
  exact ⟨_,
    roTable_loadVal_field hByteBound hTblLen hBound hToFrom hSlice hfFit hm i hi hAddr, hk⟩

/-! ## 6. Linear-Lookup & Binary-Search Specification Theorems (`<= std3`) -/

public theorem roLinearFind_some {β : Type} [BEq β] [LawfulBEq β]
    {count : Nat} {keyAt : Nat → β} {target : β} {idx : Nat}
    (h : roLinearFind count keyAt target = some idx) :
    idx < count ∧ keyAt idx = target ∧ ∀ j < idx, keyAt j ≠ target := by
  unfold roLinearFind at h
  obtain ⟨hpred, xs, ys, hrange, hnot⟩ := List.find?_eq_some_iff_append.mp h
  rw [beq_iff_eq] at hpred
  have hmemRange : idx ∈ List.range count := by
    rw [hrange]; simp
  have hlt : idx < count := List.mem_range.mp hmemRange
  refine ⟨hlt, hpred, fun j hj hEq => ?_⟩
  have hjRange : j ∈ List.range count := List.mem_range.mpr (Nat.lt_trans hj hlt)
  rw [hrange, List.mem_append, List.mem_cons] at hjRange
  rcases hjRange with hjXs | rfl | hjYs
  · have hne := hnot j hjXs
    simp [hEq] at hne
  · exact Nat.lt_irrefl _ hj
  · have hlt_tail : ∀ y ∈ ys, idx < y := by
      have hord : List.Pairwise (· < ·) (xs ++ idx :: ys) := hrange ▸ List.pairwise_lt_range
      have hord2 := (List.pairwise_append.mp hord).2.1
      exact (List.pairwise_cons.mp hord2).1
    exact absurd (hlt_tail j hjYs) (Nat.not_lt.mpr (Nat.le_of_lt hj))

public theorem roLinearFind_none {β : Type} [BEq β] [LawfulBEq β]
    {count : Nat} {keyAt : Nat → β} {target : β}
    (h : roLinearFind count keyAt target = none) :
    ∀ j < count, keyAt j ≠ target := by
  unfold roLinearFind at h
  intro j hj hEq
  have hall := List.find?_eq_none.mp h j (List.mem_range.mpr hj)
  simp [hEq] at hall

public theorem roLinearFind_eq_some_of_first {β : Type} [BEq β] [LawfulBEq β]
    {count : Nat} {keyAt : Nat → β} {target : β} {idx : Nat}
    (hIdx : idx < count) (hHit : keyAt idx = target)
    (hFirst : ∀ j < idx, keyAt j ≠ target) :
    roLinearFind count keyAt target = some idx := by
  cases h : roLinearFind count keyAt target with
  | none =>
    exact absurd hHit (roLinearFind_none h idx hIdx)
  | some k =>
    obtain ⟨_, hkEq, hkFirst⟩ := roLinearFind_some h
    have h1 : ¬(k < idx) := fun hlt => hFirst k hlt hkEq
    have h2 : ¬(idx < k) := fun hlt => hkFirst idx hlt hHit
    have : k = idx := by omega
    subst this
    rfl

public theorem roLinearFind_eq_none_of_all_ne {β : Type} [BEq β] [LawfulBEq β]
    {count : Nat} {keyAt : Nat → β} {target : β}
    (hMiss : ∀ j < count, keyAt j ≠ target) :
    roLinearFind count keyAt target = none := by
  cases h : roLinearFind count keyAt target with
  | none => rfl
  | some k =>
    obtain ⟨hk, hkEq, _⟩ := roLinearFind_some h
    exact absurd hkEq (hMiss k hk)

/-- Lower-bound binary search step (`keyAt mid < target` advances `lo := mid + 1`). -/
public theorem roBsearch_lower_step_lt {w : Nat} {count : Nat} {keyAt : Nat → BitVec w}
    {target : BitVec w} {mid : Nat}
    (hSorted : RoSortedKeys count keyAt) (hMid : mid < count)
    (hLt : keyAt mid < target) :
    ∀ j ≤ mid, keyAt j < target := by
  intro j hj
  rcases Nat.eq_or_lt_of_le hj with rfl | hlt
  · exact hLt
  · have h1 := hSorted j mid hlt hMid
    exact BitVec.lt_def.mpr (Nat.lt_trans (BitVec.lt_def.mp h1) (BitVec.lt_def.mp hLt))

/-- Lower-bound binary search step (`target ≤ keyAt mid` shrinks `hi := mid`). -/
public theorem roBsearch_lower_step_ge {w : Nat} {count : Nat} {keyAt : Nat → BitVec w}
    {target : BitVec w} {mid : Nat}
    (hSorted : RoSortedKeys count keyAt)
    (hGe : ¬(keyAt mid < target)) :
    ∀ j, mid ≤ j → j < count → ¬(keyAt j < target) := by
  intro j hj hjCount hBad
  rcases Nat.eq_or_lt_of_le hj with rfl | hlt
  · exact hGe hBad
  · have h1 := hSorted mid j hlt hjCount
    exact hGe (BitVec.lt_def.mpr (Nat.lt_trans (BitVec.lt_def.mp h1) (BitVec.lt_def.mp hBad)))

/-- On a strictly sorted table, lower-bound convergence (`lo = hi`, `∀ j < lo, keyAt j < target`,
`∀ j, lo ≤ j → j < count → ¬(keyAt j < target)`) agrees identically with `roLinearFind`. -/
public theorem roBsearch_converged_eq_linear {w : Nat} {count : Nat} {keyAt : Nat → BitVec w}
    {target : BitVec w} {lo : Nat}
    (hSorted : RoSortedKeys count keyAt)
    (hLoLe : lo ≤ count)
    (hBelow : ∀ j < lo, keyAt j < target)
    (hAbove : ∀ j, lo ≤ j → j < count → ¬(keyAt j < target)) :
    roLinearFind count keyAt target =
      if lo < count then
        if keyAt lo = target then some lo else none
      else none := by
  by_cases hlt : lo < count
  · simp only [hlt, ↓reduceIte]
    by_cases hEq : keyAt lo = target
    · simp only [hEq, ↓reduceIte]
      refine roLinearFind_eq_some_of_first hlt hEq fun j hj hBad => ?_
      have h1 := BitVec.lt_def.mp (hBelow j hj)
      rw [hBad] at h1
      exact Nat.lt_irrefl _ h1
    · simp only [hEq, ↓reduceIte]
      refine roLinearFind_eq_none_of_all_ne fun j hj hBad => ?_
      by_cases hjLo : j < lo
      · have h1 := BitVec.lt_def.mp (hBelow j hjLo)
        rw [hBad] at h1
        exact Nat.lt_irrefl _ h1
      · rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp hjLo) with rfl | hgt
        · exact hEq hBad
        · have h1 := BitVec.lt_def.mp (hSorted lo j hgt hj)
          have h2 : target.toNat ≤ (keyAt lo).toNat := by
            have := hAbove lo (Nat.le_refl lo) hlt
            rw [BitVec.lt_def] at this
            omega
          rw [hBad] at h1
          omega
  · simp only [hlt, ↓reduceIte]
    have hEqCount : lo = count := by omega
    subst hEqCount
    refine roLinearFind_eq_none_of_all_ne fun j hj hBad => ?_
    have h1 := BitVec.lt_def.mp (hBelow j hj)
    rw [hBad] at h1
    exact Nat.lt_irrefl _ h1

/-! ## 7. Correctness of `RoWordMod.toT` with Chained `letconst` (`<= std3`) -/

public theorem roLshr64_eq (a b : BitVec 64) : roLshr64 a b = a >>> b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) a.isLt)

public theorem roOfNat_decide (p : Prop) [Decidable p] :
    BitVec.ofNat 64 (decide p).toNat = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]

public theorem roOfTup_roToTup : ∀ (n : Nat) (a : RoVars (BitVec 64) n),
    roOfTup n (roToTup n a) = a
  | 0, () => rfl
  | n + 1, (x, xs) => congrArg (Prod.mk x) (roOfTup_roToTup n xs)

public theorem RoWordOp.Wp_evalT {a : Nat} (op : RoWordOp a) (args : RoVars (BitVec 64) a)
    (Q : BitVec 64 → Prop) (h : op.Wp args Q) : Q (op.evalT args) := by
  cases op with
  | const =>
    rcases args with ⟨⟩
    exact h
  | add | ceq | cult =>
    rcases args with ⟨_, _, ⟨⟩⟩
    exact h
  | shl =>
    rcases args with ⟨x, y, ⟨⟩⟩
    exact h _ fun hlt => by
      dsimp only [RoWordOp.evalT]
      rw [Nat.mod_eq_of_lt hlt]
      rfl
  | lshr =>
    rcases args with ⟨x, y, ⟨⟩⟩
    exact h _ fun hlt => by
      dsimp only [RoWordOp.evalT]
      rw [Nat.mod_eq_of_lt hlt, roLshr64_eq]
      rfl

public theorem RoWordOp.toT_evalT_wp {Γ : Env} {X : XPost} {rs : List Ty} {R : Post rs}
    {m : Mem 64} {a : Nat} (op : RoWordOp a) (args : RoVars (BitVec 64) a)
    {k : BitVec 64 → Expr Val Cont rs}
    (hk : wp Γ R X (k (op.evalT args)) m) :
    wp Γ R X (op.toT args k) m := by
  cases op with
  | const =>
    rcases args with ⟨⟩
    exact hk
  | add | shl | lshr =>
    rcases args with ⟨_, _, ⟨⟩⟩
    exact hk
  | ceq =>
    rcases args with ⟨x, y, ⟨⟩⟩
    show wp Γ R X (k (BitVec.ofNat 64 (decide (x = y)).toNat)) m
    rw [roOfNat_decide]
    exact hk
  | cult =>
    rcases args with ⟨x, y, ⟨⟩⟩
    show wp Γ R X (k (BitVec.ofNat 64 (x.ult y).toNat)) m
    rw [show x.ult y = decide (x < y) from rfl, roOfNat_decide]
    exact hk

public theorem RoWordOp.toT_wp {Γ : Env} {X : XPost} {rs : List Ty} {R : Post rs} {m : Mem 64}
    {a : Nat} (op : RoWordOp a) (args : RoVars (BitVec 64) a) {Q' : BitVec 64 → Prop}
    {k : BitVec 64 → Expr Val Cont rs} (hop : op.Wp args Q')
    (hk : ∀ r, Q' r → wp Γ R X (k r) m) :
    wp Γ R X (op.toT args k) m :=
  op.toT_evalT_wp args (hk _ (op.Wp_evalT args Q' hop))

public theorem RoWordBody.Wp.loop_induction {ac ab : Nat}
    {body : RoPre ac → RoPre ab → RoVars (BitVec 64) ac → RoWordBody (BitVec 64) RoPre RoFnWp}
    {after : RoVars (BitVec 64) ab → RoWordBody (BitVec 64) RoPre RoFnWp}
    {Q : BitVec 64 → Prop} {motive : RoVars (BitVec 64) ac → Prop}
    (step : ∀ (Pc : RoPre ac) (Pb : RoPre ab) a, RoWordBody.Wp (body Pc Pb a) Q →
      (∀ a', Pc a' → motive a') → (∀ b, Pb b → RoWordBody.Wp (after b) Q) → motive a)
    {a : RoVars (BitVec 64) ac} (h : RoWordBody.Wp (.loop a body after) Q) : motive a := by
  generalize hl : RoWordBody.loop a body after = l at h
  induction h generalizing a with
  | loop Pc Pb hbody _ hafter _ ih _ =>
    cases hl
    exact step Pc Pb a hbody (fun a' ha' => ih a' ha' step rfl) hafter
  | _ => cases hl

public theorem RoWordBody.toT_wp {Γ : Env} {m : Mem 64} {X : XPost} {Q : BitVec 64 → Prop}
    {b₁ : RoWordBody (BitVec 64) RoPre RoFnWp}
    {b₂ : RoWordBody (BitVec 64) (RoTLabel Cont) RoTFn}
    (h : RoWordBody.Sim (RoLabelOk m) (RoFnOk Γ) b₁ b₂) (hw : RoWordBody.Wp b₁ Q) :
    wp Γ (fun (r : Tup Val [i64]) m' => Q r.1 ∧ m' = m) X b₂.toT m := by
  induction h with
  | ret => cases hw with | ret hq => exact ⟨hq, rfl⟩
  | call hf _ ih =>
    cases hw with | call hfx hk =>
    exact ⟨_, _, hf _ _ m hfx, fun r m' ⟨hr, hm⟩ => hm ▸ ih r.1 (hk r.1 hr),
      fun _ _ _ _ h => h.elim⟩
  | letin _ ih =>
    cases hw with | letin hop hk =>
    exact RoWordOp.toT_wp _ _ hop fun r hr => ih r (hk r hr)
  | ifnz _ _ iha ihb =>
    cases hw with | ifnz ht hf =>
    exact ⟨fun hc => iha (ht (of_decide_eq_true hc)),
      fun hc => ihb (hf (Decidable.of_not_not (of_decide_eq_false hc)))⟩
  | goto hl => cases hw with | goto hp => exact hl _ hp
  | @loop ac ab init body₁ body₂ after₁ after₂ _ _ ihbody ihafter =>
    intro Js ⟨hc, hb, _⟩
    refine RoWordBody.Wp.loop_induction (motive := fun a => Js.1 (roToTup ac a) m) ?_ hw
    intro Pc Pb a hbody ih hafter
    have hbreak : RoLabelOk m ab Pb Js.2.1 := fun b hb' => hb _ m (by
      show wp Γ _ X (after₂ (roOfTup ab (roToTup ab b))).toT m
      rw [roOfTup_roToTup]
      exact ihafter b (hafter b hb'))
    refine hc _ m ?_
    show wp Γ _ X (body₂ Js.1 Js.2.1 (roOfTup ac (roToTup ac a))).toT m
    rw [roOfTup_roToTup]
    exact ihbody _ _ _ _ ih hbreak a hbody
  | unreach => cases hw

public theorem RoWordMod.WpWith.letconst' {sig : List Nat} {Fs : List RoAnySpec}
    {a : Nat} {args : RoVars (BitVec 64) a} {op : RoWordOp a}
    {k : BitVec 64 → RoWordMod (BitVec 64) RoPre RoFnWp sig} {specs : RoFns RoFnWp sig}
    (h : op.Wp args fun x => RoWordMod.WpWith Fs (k x) specs) :
    RoWordMod.WpWith Fs (.letconst a args op k) specs :=
  ⟨_, h, op.Wp_evalT args _ h⟩

public theorem roEnvOf_fnOk {names : List Sym} {Fs : List RoAnySpec} {i : Nat} {a : Nat}
    {F : RoFnWp a} (h : Fs[i]? = some ⟨a, F⟩) :
    RoFnOk (roEnvOf names Fs) a F (names.getD i "") :=
  fun args Q _ hq => ⟨i, _, args, Q, h, rfl, hq, rfl⟩

public theorem RoFnsRel.trans_fnOk {Γ : Env} {sig : List Nat} {specs fs₁ : RoFns RoFnWp sig}
    {fs₂ : RoFns RoTFn sig}
    (hw : RoFnsRel (fun _ spec f => ∀ args Q, spec args Q → f args Q) sig specs fs₁)
    (hs : RoFnsRel (RoFnOk Γ) sig fs₁ fs₂) : RoFnsRel (RoFnOk Γ) sig specs fs₂ := by
  induction hs with
  | nil => cases hw; exact .nil
  | cons hf _ ih =>
    cases hw with | cons hab hrest =>
    exact .cons (fun args Q m hq => hf args Q m (hab args Q hq)) (ih hrest)

public theorem RoWordMod.toT_walk {sig : List Nat} {names : List Sym} {specs : RoFns RoFnWp sig}
    {FsAll : List RoAnySpec}
    {m₁ : RoWordMod (BitVec 64) RoPre RoFnWp sig}
    {m₂ : RoWordMod (BitVec 64) (RoTLabel Cont) RoTFn sig}
    (h : RoWordMod.Sim (RoFnOk (roEnvOf names FsAll)) m₁ m₂) :
    ∀ (j : Nat) (Fs : List RoAnySpec),
      (∀ k S, Fs[k]? = some S → FsAll[j + k]? = some S) →
      RoWordMod.WpWith Fs m₁ specs →
      RoWordMod.fnArities names j m₂ = Fs.map RoAnySpec.arity ∧
      (∀ k S, Fs[k]? = some S → ∀ (args : RoVars (BitVec 64) S.arity) (Q : BitVec 64 → Prop)
        (m : Mem 64) (X : XPost), S.F args Q →
        wp (roEnvOf names FsAll) (fun (r : Tup Val [i64]) m' => Q r.1 ∧ m' = m) X
          (RoWordMod.fnBody names S.arity (roToTup S.arity args) (j + k) j m₂) m) ∧
      RoFnsRel (RoFnOk (roEnvOf names FsAll)) sig specs (RoWordMod.exportNames names j m₂) := by
  induction h with
  | @letconst _ args op _ _ _ ih =>
    intro j Fs hsuf ⟨_, _, hw⟩
    obtain ⟨hs, hb, he⟩ := ih (op.evalT args) j Fs hsuf hw
    refine ⟨hs, ?_, he⟩
    intro k S hk fArgs Q m X hq
    exact op.toT_evalT_wp args (hb k S hk fArgs Q m X hq)
  | @letfn a f₁ f₂ k₁ k₂ hbody _ ih =>
    intro j Fs hsuf hw
    cases Fs with
    | nil => exact hw.elim
    | cons S Fs =>
      obtain ⟨F, rfl, hF, hw⟩ := hw
      have hok := roEnvOf_fnOk (names := names) (hsuf 0 _ rfl)
      obtain ⟨hs, hb, he⟩ := ih F (names.getD j "") hok (j + 1) Fs
        (fun k S hk => by
          have := hsuf (k + 1) S hk
          rwa [show j + (k + 1) = j + 1 + k by omega] at this)
        hw
      refine ⟨congrArg (a :: ·) hs, ?_, he⟩
      intro k S hk fArgs Q m X hq
      cases k with
      | zero =>
        cases hk
        have hwp := RoWordBody.toT_wp (X := X) (hbody (RoLabelOk m) fArgs) (hF fArgs Q hq)
        rw [← roOfTup_roToTup a fArgs] at hwp
        dsimp only [RoWordMod.fnBody]
        rw [ite_eq_left (Nat.add_zero j).symm, dite_eq_left rfl]
        exact hwp
      | succ k =>
        have hrec := hb k S hk fArgs Q m X hq
        dsimp only [RoWordMod.fnBody]
        rw [ite_eq_right (fun hEq => absurd hEq (by omega)),
          ← show j + 1 + k = j + (k + 1) by omega]
        exact hrec
  | export_ hfs =>
    intro j Fs _ hw
    cases Fs with
    | cons => exact hw.elim
    | nil =>
      refine ⟨rfl, fun _ _ hk => ?_, RoFnsRel.trans_fnOk hw hfs⟩
      rw [List.getElem?_nil] at hk
      cases hk

private theorem roNodup_getElem_inj {l : List Sym} (h : l.Nodup) :
    ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j := by
  induction l with
  | nil => intro i _ hi; cases hi
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
    intro i j hi hj e
    cases i <;> cases j <;> simp only [List.getElem_cons_zero, List.getElem_cons_succ] at e
    · rfl
    · exact absurd (e.symm ▸ List.getElem_mem _) ha
    · exact absurd (e ▸ List.getElem_mem _) ha
    · exact congrArg (· + 1) (ih hl _ _ e)

/-- **Soundness of `RoWordMod.toT` (`<= std3`)**: any `RoWordMod` with arbitrary chained
`letconst` bindings translates to a verified `LeanQbe.T.Module` satisfying `ModuleOk`. -/
public theorem RoWordMod.toT_ok {sig : List Nat} (names : List Sym) (Fs : List RoAnySpec)
    (m : ∀ V L F, RoWordMod V L F sig) {specs : RoFns RoFnWp sig}
    (hw : RoWordMod.WpWith Fs (m (BitVec 64) RoPre RoFnWp) specs)
    (hsim : ∀ RF : ∀ a, RoFnWp a → RoTFn a → Prop,
      RoWordMod.Sim RF (m (BitVec 64) RoPre RoFnWp) (m (BitVec 64) (RoTLabel Cont) RoTFn))
    (hwf : ∀ fn ∈
      (RoWordMod.toT names fun (V : Ty → Type) (L : List Ty → Type) =>
        m (V i64) (RoTLabel L) RoTFn).fns, fn.Wf)
    (hacyc :
      (RoWordMod.toT names fun (V : Ty → Type) (L : List Ty → Type) =>
        m (V i64) (RoTLabel L) RoTFn).checkAcyclic = true)
    (hnames : names.Nodup) (hlen : Fs.length ≤ names.length) :
    ModuleOk (roEnvOf names Fs)
        (RoWordMod.toT names fun (V : Ty → Type) (L : List Ty → Type) =>
          m (V i64) (RoTLabel L) RoTFn) ∧
      RoFnsRel (RoFnOk (roEnvOf names Fs)) sig specs
        (RoWordMod.exportNames names 0 (m (BitVec 64) (RoTLabel Cont) RoTFn)) := by
  obtain ⟨hsigs, hbodies, hexps⟩ :=
    RoWordMod.toT_walk (hsim _) 0 Fs (fun k S h => by rwa [Nat.zero_add]) hw
  refine ⟨Module.moduleOk_of_checkAcyclic hacyc hwf ?_, hexps⟩
  intro fn hfn xs mem Q X hΓ
  dsimp only [RoWordMod.toT] at hfn
  rw [List.mem_map] at hfn
  obtain ⟨⟨arity, i⟩, hmem, rfl⟩ := hfn
  have hi := List.mem_zipIdx_iff_getElem?.mp hmem
  rw [hsigs, List.getElem?_map] at hi
  obtain ⟨S, hS, rfl⟩ := Option.map_eq_some_iff.mp hi
  obtain ⟨i', S', args, Q', hS', hname, hF, heq⟩ := hΓ
  have hlt : ∀ {k S}, Fs[k]? = some S → k < names.length := fun h =>
    Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp h).1 hlen
  have hii : i' = i := by
    have h1 := hlt hS
    have h2 := hlt hS'
    have e1 : names.getD i "" = names[i] := by simp [h1]
    have e2 : names.getD i' "" = names[i'] := by simp [h2]
    exact (roNodup_getElem_inj hnames h1 h2 ((e1.symm.trans hname).trans e2)).symm
  subst hii
  cases Option.some.inj (hS'.symm.trans hS)
  dsimp only at xs Q heq ⊢
  obtain ⟨rfl, rfl⟩ : xs = roToTup S.arity args ∧ Q = fun r m' => Q' r.1 ∧ m' = mem := by
    simpa using heq
  have := hbodies i' S hS args Q' mem X hF
  rwa [Nat.zero_add] at this

/-! ## 8. NUL-Terminated C Strings & SLRO `wpRo` / `RoState.Conforms` Bridge (`RO-5`) -/

/-- UTF-8 bytes of `s` with a trailing NUL (`0`) terminator for C `const char *` `.rodata`. -/
@[expose] public def cstrBytes (s : String) : ByteArray :=
  ByteArray.mk (s.toUTF8.data.push 0)

public theorem cstrBytes_toList (s : String) :
    (cstrBytes s).data.toList = s.toUTF8.data.toList ++ [0] :=
  Array.toList_push

public theorem cstrBytes_length (s : String) :
    (cstrBytes s).data.toList.length = s.utf8ByteSize + 1 := by
  rw [cstrBytes_toList, List.length_append, List.length_singleton,
    String.toUTF8_eq_toByteArray, Array.length_toList]
  rfl

public theorem cstrBytes_nul_at_end (s : String) :
    (cstrBytes s).data.toList[s.utf8ByteSize]? = some 0 := by
  rw [cstrBytes_toList]
  have hlen : s.toUTF8.data.toList.length = s.utf8ByteSize := by
    rw [String.toUTF8_eq_toByteArray, Array.length_toList]
    rfl
  rw [← hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

public theorem cstrBytes_no_interior_nul (s : String)
    (hno : (0 : UInt8) ∉ s.toUTF8.data.toList) :
    ∀ i < s.utf8ByteSize, (cstrBytes s).data.toList[i]? ≠ some 0 := by
  intro i hi heq
  rw [cstrBytes_toList] at heq
  have hlen : s.toUTF8.data.toList.length = s.utf8ByteSize := by
    rw [String.toUTF8_eq_toByteArray, Array.length_toList]
    rfl
  have hlt : i < s.toUTF8.data.toList.length := hlen ▸ hi
  rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt, Option.some.injEq] at heq
  exact hno (heq ▸ List.getElem_mem hlt)

public theorem rawCStrBytes_nul_at_end (bs : List UInt8) :
    (bs ++ [0])[bs.length]? = some 0 := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

public theorem rawCStrBytes_no_interior_nul (bs : List UInt8)
    (hno : (0 : UInt8) ∉ bs) :
    ∀ i < bs.length, (bs ++ [0])[i]? ≠ some 0 := by
  intro i hi heq
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, Option.some.injEq] at heq
  exact hno (heq ▸ List.getElem_mem hi)

/-- Step `.roAddr` under `wpRo` given `ro.addr sym = some p`. -/
public theorem wpRo_roAddr_eq {ro : RoState} {Γ : Env} {rs : List Ty}
    {Q : Post rs} {X : XPost} {sym : Sym} {p : BitVec 64}
    {k : Val i64 → Expr Val Cont rs} {m : Mem 64}
    (haddr : ro.addr sym = some p) (hk : wpRo ro Γ Q X (k p) m) :
    wpRo ro Γ Q X (.roAddr sym k) m :=
  ⟨p, haddr, hk⟩

/-- Project address, alignment, bounds, and separation-logic byte slice from
`RoState.Conforms M ro`. -/
public theorem wpRo_roAddr_of_conforms {M : Module} {ro : RoState}
    (hconf : RoState.Conforms M ro) {d : RodataDef} (hd : d ∈ M.rodata) :
    ∃ (p : BitVec 64) (R_ro : Mem 64 → Prop),
      ro.addr d.name = some p ∧ 0 < d.align ∧ d.align ∣ p.toNat ∧
      p.toNat + d.byteSize < 2 ^ 64 ∧ (bytes p d.evalBytes ⋆ R_ro) ro.mem :=
  hconf.lookup hd

/-- Direct `wpRo` step for `.roAddr d.name k` from `RoState.Conforms M ro` and `d ∈ M.rodata`. -/
public theorem wpRo_roAddr_step_of_conforms {M : Module} {ro : RoState} {Γ : Env}
    {rs : List Ty} {Q : Post rs} {X : XPost} {d : RodataDef}
    {k : Val i64 → Expr Val Cont rs} {m : Mem 64}
    (hconf : RoState.Conforms M ro) (hd : d ∈ M.rodata)
    (hk : ∀ (p : BitVec 64) (R_ro : Mem 64 → Prop),
      ro.addr d.name = some p → 0 < d.align → d.align ∣ p.toNat →
      p.toNat + d.byteSize < 2 ^ 64 → (bytes p d.evalBytes ⋆ R_ro) ro.mem →
      wpRo ro Γ Q X (k p) m) :
    wpRo ro Γ Q X (.roAddr d.name k) m := by
  obtain ⟨p, R_ro, hp, hal, hdvd, hbound, hmem⟩ := hconf.lookup hd
  exact ⟨p, hp, hk p R_ro hp hal hdvd hbound hmem⟩

/-- Lift a `loadVal` fact proven on `(bytes base bs ⋆ R_ro)` into `roLoadMem ro.mem m`
whenever mutable `m` is disjoint from `ro.mem`. -/
public theorem roLoadVal_of_bytes_ro {ro : RoState} {m : Mem 64}
    {base addr : BitVec 64} {bs : List UInt8} {R_ro : Mem 64 → Prop}
    {t : Ty} {v : Val t}
    (hdisj : m.inter ro.mem = ∅)
    (hro : (bytes base bs ⋆ R_ro) ro.mem)
    (hload : ∀ rm, (bytes base bs ⋆ R_ro) rm → loadVal rm t addr = some v) :
    loadVal (roLoadMem ro.mem m) t addr = some v :=
  loadVal_roLoadMem_of_ro hdisj (hload ro.mem hro)

/-- Lift a direct `loadVal ro.mem t addr = some v` fact into `roLoadMem ro.mem m`. -/
public theorem roLoadVal_of_ro_load {ro : RoState} {m : Mem 64}
    {addr : BitVec 64} {t : Ty} {v : Val t}
    (hdisj : m.inter ro.mem = ∅)
    (hload : loadVal ro.mem t addr = some v) :
    loadVal (roLoadMem ro.mem m) t addr = some v :=
  loadVal_roLoadMem_of_ro hdisj hload

/-- SLRO `roLoadMem` counterpart of `roTable_loadVal_field`. -/
public theorem roTable_loadVal_roLoadMem {S : Type} {bits : Nat} {base addr : BitVec 64}
    {bs : List UInt8} {count elemSize fOff : Nat}
    {toBytes : S → List UInt8} {fromBytes : List UInt8 → S}
    {proj : S → BitVec bits} {R_ro : Mem 64 → Prop} {ro : RoState} {m : Mem 64}
    (hByteBound : (Ty.bits bits).bytes ≤ 2 ^ 64)
    (hTblLen : bs.length = count * elemSize)
    (hBound : count * elemSize ≤ 2 ^ 64)
    (hToFrom : ∀ rowBs, rowBs.length = elemSize → toBytes (fromBytes rowBs) = rowBs)
    (hSlice : ∀ s : S,
      ((toBytes s).drop fOff).take (Ty.bits bits).bytes =
        Int.toBytes (Ty.bits bits).bytes (proj s).toInt)
    (hfFit : fOff + (Ty.bits bits).bytes ≤ elemSize)
    (hdisj : m.inter ro.mem = ∅)
    (hro : (bytes base bs ⋆ R_ro) ro.mem)
    (i : Nat) (hi : i < count)
    (hAddr : addr = base + BitVec.ofNat 64 (elemSize * i + fOff)) :
    loadVal (roLoadMem ro.mem m) (.bits bits) addr =
      some (proj (fromBytes (roTableEntryBytes bs elemSize i))) :=
  loadVal_roLoadMem_of_ro hdisj
    (roTable_loadVal_field hByteBound hTblLen hBound hToFrom hSlice hfFit hro i hi hAddr)

/-- Direct `wpRo` step theorem for loading any scalar field of row `i` in a packed
`.rodata` struct table. -/
public theorem roTable_load_field_wpRo {S : Type} {bits : Nat} {ro : RoState}
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {base : BitVec 64}
    {a : Arg Val i64} {k : Val (.bits bits) → Expr Val Cont rs}
    {bs : List UInt8} {count elemSize fOff : Nat}
    {toBytes : S → List UInt8} {fromBytes : List UInt8 → S}
    {proj : S → BitVec bits} {R_ro : Mem 64 → Prop} {m : Mem 64}
    (hByteBound : (Ty.bits bits).bytes ≤ 2 ^ 64)
    (hTblLen : bs.length = count * elemSize)
    (hBound : count * elemSize ≤ 2 ^ 64)
    (hToFrom : ∀ rowBs, rowBs.length = elemSize → toBytes (fromBytes rowBs) = rowBs)
    (hSlice : ∀ s : S,
      ((toBytes s).drop fOff).take (Ty.bits bits).bytes =
        Int.toBytes (Ty.bits bits).bytes (proj s).toInt)
    (hfFit : fOff + (Ty.bits bits).bytes ≤ elemSize)
    (hdisj : m.inter ro.mem = ∅)
    (hro : (bytes base bs ⋆ R_ro) ro.mem)
    (i : Nat) (hi : i < count)
    (hAddr : a.val = base + BitVec.ofNat 64 (elemSize * i + fOff))
    (hk : wpRo ro Γ Q X (k (proj (fromBytes (roTableEntryBytes bs elemSize i)))) m) :
    wpRo ro Γ Q X (.load (.bits bits) a k) m :=
  ⟨_, roTable_loadVal_roLoadMem hByteBound hTblLen hBound hToFrom hSlice hfFit hdisj hro i hi hAddr,
    hk⟩

private theorem bv_ofInt_toInt_eq {w₁ w₂ : Nat} (h : w₁ = w₂) (x : Int) :
    (BitVec.ofInt w₁ x).toInt = (BitVec.ofInt w₂ x).toInt := by
  subst h; rfl

/-- SLRO `roLoadMem` scalar load theorem for `u8`/`u16`/`u32`/`u64` blobs in `ro.mem`. -/
public theorem roBlob_loadVal_roLoadMem {bits : Nat} {ro : RoState} {m : Mem 64}
    {base addr : BitVec 64} {bs : List UInt8} {off : Nat} {R_ro : Mem 64 → Prop}
    {v : BitVec bits}
    (hTyBytes : 8 * (Ty.bits bits).bytes = bits)
    (hByteBound : (Ty.bits bits).bytes ≤ 2 ^ 64)
    (hoff : off + (Ty.bits bits).bytes ≤ bs.length)
    (hlen : bs.length ≤ 2 ^ 64)
    (hdisj : m.inter ro.mem = ∅)
    (hro : (bytes base bs ⋆ R_ro) ro.mem)
    (hAddr : addr = base + BitVec.ofNat 64 off)
    (hdec : BitVec.ofInt bits (Int.ofBytes ((bs.drop off).take (Ty.bits bits).bytes)) = v) :
    loadVal (roLoadMem ro.mem m) (.bits bits) addr = some v := by
  subst hAddr
  let k := (Ty.bits bits).bytes
  have hSliceLen : ((bs.drop off).take k).length = k :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have hBytes : Int.toBytes k v.toInt = (bs.drop off).take k := by
    rw [← hdec, bv_ofInt_toInt_eq hTyBytes.symm _]
    exact LeanQbe.T.FC.toBytes_ofInt_ofBytes_eq k ((bs.drop off).take k) hSliceLen
  have hSubLen : (Int.toBytes k v.toInt).length = k := Int.toBytes_length k v.toInt
  have hOffFit : off + (Int.toBytes k v.toInt).length ≤ bs.length := by
    rw [hSubLen]; exact hoff
  have hSub : (bs.drop off).take (Int.toBytes k v.toInt).length = Int.toBytes k v.toInt := by
    rw [hSubLen, ← hBytes]
  have hmSlice := rodata_slice_of_image hlen hOffFit hSub hro
  change (Eq ((Int.toBytes (Ty.bits bits).bytes v.toInt).At (base + BitVec.ofNat 64 off)) ⋆ _)
    ro.mem at hmSlice
  have hload : loadVal ro.mem (.bits bits) (base + BitVec.ofNat 64 off) = some v := by
    rw [loadVal_toBytes_bits hByteBound hmSlice, BitVec.ofInt_toInt]
  exact loadVal_roLoadMem_of_ro hdisj hload

/-- Direct `wpRo` step theorem for loading a `u8`/`u16`/`u32`/`u64` value from a `.rodata`
blob in `ro.mem`. -/
public theorem roBlob_load_wpRo {bits : Nat} {ro : RoState} {Γ : Env} {rs : List Ty}
    {Q : Post rs} {X : XPost} {base : BitVec 64} {a : Arg Val i64}
    {k : Val (.bits bits) → Expr Val Cont rs}
    {bs : List UInt8} {off : Nat} {R_ro : Mem 64 → Prop} {m : Mem 64} {v : BitVec bits}
    (hTyBytes : 8 * (Ty.bits bits).bytes = bits)
    (hByteBound : (Ty.bits bits).bytes ≤ 2 ^ 64)
    (hoff : off + (Ty.bits bits).bytes ≤ bs.length)
    (hlen : bs.length ≤ 2 ^ 64)
    (hdisj : m.inter ro.mem = ∅)
    (hro : (bytes base bs ⋆ R_ro) ro.mem)
    (hAddr : a.val = base + BitVec.ofNat 64 off)
    (hdec : BitVec.ofInt bits (Int.ofBytes ((bs.drop off).take (Ty.bits bits).bytes)) = v)
    (hk : wpRo ro Γ Q X (k v) m) :
    wpRo ro Γ Q X (.load (.bits bits) a k) m :=
  ⟨v, roBlob_loadVal_roLoadMem hTyBytes hByteBound hoff hlen hdisj hro hAddr hdec, hk⟩

/-- SLRO `roLoadMem` byte load theorem for a NUL-terminated C string in `ro.mem`. -/
public theorem roCStr_loadByte_roLoadMem {ro : RoState} {m : Mem 64}
    {base addr : BitVec 64} {s : String} {R_ro : Mem 64 → Prop} {i : Nat}
    (hdisj : m.inter ro.mem = ∅)
    (hro : (bytes base (cstrBytes s).data.toList ⋆ R_ro) ro.mem)
    (hi : i < s.utf8ByteSize + 1)
    (hlen : s.utf8ByteSize + 1 ≤ 2 ^ 64)
    (hAddr : addr = base + BitVec.ofNat 64 i) :
    loadVal (roLoadMem ro.mem m) i8 addr =
      some (BitVec.ofNat 8 ((cstrBytes s).data.toList[i]'(by
        rw [cstrBytes_length]; exact hi)).toNat) := by
  subst hAddr
  have hi' : i < (cstrBytes s).data.toList.length := by rw [cstrBytes_length]; exact hi
  have hlen' : (cstrBytes s).data.toList.length ≤ 2 ^ 64 := by rw [cstrBytes_length]; exact hlen
  exact loadVal_roLoadMem_of_ro hdisj (load_bytes_at hi' hlen' hro)

/-- Direct `wpRo` step theorem for loading byte `i` of a NUL-terminated C string in `ro.mem`. -/
public theorem roCStr_loadByte_wpRo {ro : RoState} {Γ : Env} {rs : List Ty}
    {Q : Post rs} {X : XPost} {base : BitVec 64} {a : Arg Val i64}
    {k : Val i8 → Expr Val Cont rs} {s : String} {R_ro : Mem 64 → Prop} {m : Mem 64} {i : Nat}
    (hdisj : m.inter ro.mem = ∅)
    (hro : (bytes base (cstrBytes s).data.toList ⋆ R_ro) ro.mem)
    (hi : i < s.utf8ByteSize + 1)
    (hlen : s.utf8ByteSize + 1 ≤ 2 ^ 64)
    (hAddr : a.val = base + BitVec.ofNat 64 i)
    (hk : wpRo ro Γ Q X
      (k (BitVec.ofNat 8 ((cstrBytes s).data.toList[i]'(by
        rw [cstrBytes_length]; exact hi)).toNat)) m) :
    wpRo ro Γ Q X (.load i8 a k) m :=
  ⟨_, roCStr_loadByte_roLoadMem hdisj hro hi hlen hAddr, hk⟩

/-- Direct `wpRo` step theorem for loading the trailing NUL byte (`0#8`) of a C string. -/
public theorem roCStr_loadNul_wpRo {ro : RoState} {Γ : Env} {rs : List Ty}
    {Q : Post rs} {X : XPost} {base : BitVec 64} {a : Arg Val i64}
    {k : Val i8 → Expr Val Cont rs} {s : String} {R_ro : Mem 64 → Prop} {m : Mem 64}
    (hdisj : m.inter ro.mem = ∅)
    (hro : (bytes base (cstrBytes s).data.toList ⋆ R_ro) ro.mem)
    (hlen : s.utf8ByteSize + 1 ≤ 2 ^ 64)
    (hAddr : a.val = base + BitVec.ofNat 64 s.utf8ByteSize)
    (hk : wpRo ro Γ Q X (k 0#8) m) :
    wpRo ro Γ Q X (.load i8 a k) m := by
  have hi : s.utf8ByteSize < s.utf8ByteSize + 1 := Nat.lt_succ_self s.utf8ByteSize
  have hi' : s.utf8ByteSize < (cstrBytes s).data.toList.length := by
    rw [cstrBytes_length]; exact hi
  have hbyte : (cstrBytes s).data.toList[s.utf8ByteSize]'hi' = (0 : UInt8) := by
    have hget := cstrBytes_nul_at_end s
    rw [List.getElem?_eq_getElem hi', Option.some.injEq] at hget
    exact hget
  refine roCStr_loadByte_wpRo hdisj hro hi hlen hAddr ?_
  rw [hbyte]
  exact hk

/-- Mutable stores preserve disjointness from immutable `.rodata` memory `ro`. -/
public theorem storeMem_inter_empty_of_disjoint {m ro : Mem 64} (hdisj : m.inter ro = ∅)
    {t : Ty} {a : BitVec 64} {v : Val t} (hok : storeOk m t a) :
    (storeMem m t a v).inter ro = ∅ :=
  storeMem_inter_eq_empty_of_disjoint hdisj hok

end LeanQbe.T.Frontend.C0

namespace LeanQbe.T

/-- Construct a NUL-terminated UTF-8 C string `RodataDef` (1-byte aligned, PIC-clean). -/
@[expose] public def RodataDef.ofCStr (name : Sym) (s : String)
    (isGlobal : Bool := false) : RodataDef :=
  RodataDef.ofBytes name (Frontend.C0.cstrBytes s) 1 isGlobal

public theorem RodataDef.ofCStr_evalBytes (name : Sym) (s : String)
    (isGlobal : Bool := false) :
    (RodataDef.ofCStr name s isGlobal).evalBytes = s.toUTF8.data.toList ++ [0] := by
  simp [RodataDef.ofCStr, RodataDef.ofBytes, RodataDef.evalBytes,
    RodataItem.listEvalBytes, RodataItem.evalBytes, Frontend.C0.cstrBytes_toList]

public theorem RodataDef.ofCStr_evalBytes_eq (name : Sym) (s : String)
    (isGlobal : Bool := false) :
    (RodataDef.ofCStr name s isGlobal).evalBytes = (Frontend.C0.cstrBytes s).data.toList := by
  rw [RodataDef.ofCStr_evalBytes name s isGlobal, Frontend.C0.cstrBytes_toList]

public theorem RodataDef.ofCStr_byteSize (name : Sym) (s : String)
    (isGlobal : Bool := false) :
    (RodataDef.ofCStr name s isGlobal).byteSize = s.utf8ByteSize + 1 := by
  rw [← RodataDef.evalBytes_length, RodataDef.ofCStr_evalBytes name s isGlobal, List.length_append,
    List.length_singleton, String.toUTF8_eq_toByteArray, Array.length_toList]
  rfl

public theorem RodataDef.ofCStr_alignOk (name : Sym) (s : String)
    (isGlobal : Bool := false) :
    (RodataDef.ofCStr name s isGlobal).alignOk = true := by
  simp [RodataDef.ofCStr, RodataDef.ofBytes, RodataDef.alignOk]

/-- True iff a `RodataItem` requires zero pointer/function relocations (PIC-clean). -/
@[expose] public def RodataItem.isPic : RodataItem → Bool
  | .bytes _ => true
  | .zero _ => true
  | .fnPtr _ => false
  | .roPtr _ _ => false

/-- True iff every item in `d` is PIC-clean (zero relocations inside `.rodata`). -/
@[expose] public def RodataDef.isPic (d : RodataDef) : Bool :=
  d.items.all RodataItem.isPic

/-- True iff every `.rodata` object in `M` is PIC-clean. -/
@[expose] public def Module.rodataIsPic (M : Module) : Bool :=
  M.rodata.all RodataDef.isPic

public theorem RodataItem.isPic_eq_not_hasReloc (it : RodataItem) :
    it.isPic = !it.hasReloc := by
  cases it <;> rfl

public theorem RodataDef.isPic_eq_not_hasRelocs (d : RodataDef) :
    d.isPic = !d.hasRelocs := by
  unfold RodataDef.isPic RodataDef.hasRelocs
  induction d.items with
  | nil => rfl
  | cons it rest ih =>
    simp [RodataItem.isPic_eq_not_hasReloc, ih]

public theorem RodataDef.ofBytes_isPic (name : Sym) (bs : ByteArray) (align : Nat := 1)
    (isGlobal : Bool := false) :
    (RodataDef.ofBytes name bs align isGlobal).isPic = true := rfl

public theorem RodataDef.ofCStr_isPic (name : Sym) (s : String)
    (isGlobal : Bool := false) :
    (RodataDef.ofCStr name s isGlobal).isPic = true := rfl

public theorem Module.rodataIsPic_of_noRelocs {M : Module}
    (h : ∀ d ∈ M.rodata, d.hasRelocs = false) : M.rodataIsPic = true := by
  unfold Module.rodataIsPic
  rw [List.all_eq_true]
  intro d hd
  rw [RodataDef.isPic_eq_not_hasRelocs, h d hd]
  rfl

end LeanQbe.T
