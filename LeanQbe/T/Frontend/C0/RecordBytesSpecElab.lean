/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Parser
public import LeanQbe.T.Frontend.C0.Layout
public meta import LeanQbe.T.Frontend.C0.Parser
public meta import LeanQbe.T.Frontend.C0.Layout

/-!
# `c0_record_bytes!` Layout Model: Structs, Unions, Fixed Arrays, Bitfields, and `f64`

Data model and SysV LP64 slot/bitfield/overlay extraction for `RecordBytesElab`:
* `ElemCodec`: recursive codec descriptor for scalars (`u8`/`u16`/`u32`/`u64`/`bool`/ptrs/`f64`),
  named nested structs/unions, and fixed-size arrays `T[N]` (including multidimensional `T[M][N]`
  and arrays of structs/unions).
* `BitfieldSpec`: packed storage-unit bitfield projection/update descriptor (`c0BfGet` / `c0BfSet`).
* `OverlaySpec` / `OverlaySubSlice`: union member byte-overlay views and sub-width `@[fc_bytes]`
  slice/replace descriptors.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0

/-- Recursive byte-bijective element codec for struct fields and union overlays. -/
meta inductive ElemCodec where
  | scalar (bits : Nat)
  | nested (subName : String)
  | fixedArr (elem : ElemCodec) (elemBytes len : Nat)
  deriving Repr, Inhabited

/-- Collect named aggregate dependencies referenced inside an `ElemCodec`. -/
meta def ElemCodec.collectDeps (acc : Array String) : ElemCodec → Array String
  | .scalar _ => acc
  | .nested sub => if acc.contains sub then acc else acc.push sub
  | .fixedArr elem _ _ => elem.collectDeps acc

/-- Kind of a contiguous byte slot in a laid-out struct or union. -/
meta inductive SlotKind where
  | pad (bits : Nat)
  | data (codec : ElemCodec)
  deriving Repr, Inhabited

/-- A contiguous byte slot in a laid-out aggregate. -/
meta structure Slot where
  name : String
  off : Nat
  bytes : Nat
  kind : SlotKind
  deriving Repr, Inhabited

meta def Slot.isPad : Slot → Bool
  | { kind := .pad _, .. } => true
  | _ => false

/-- Balanced binary tree over contiguous aggregate slots (`depth ≤ ⌈log₂ N⌉`). -/
meta inductive BTree where
  | leaf (idx : Nat) (slot : Slot)
  | node (left right : BTree) (startOff leftBytes totalBytes : Nat)
  deriving Inhabited

meta def BTree.startOff : BTree → Nat
  | .leaf _ s => s.off
  | .node _ _ o _ _ => o

meta def BTree.totalBytes : BTree → Nat
  | .leaf _ s => s.bytes
  | .node _ _ _ _ t => t

meta partial def buildBTree (slots : Array Slot) (lo hi : Nat) : BTree :=
  if lo + 1 == hi then
    .leaf lo slots[lo]!
  else
    let mid := (lo + hi) / 2
    let l := buildBTree slots lo mid
    let r := buildBTree slots mid hi
    .node l r l.startOff l.totalBytes (l.totalBytes + r.totalBytes)

/-- Named bitfield projection/setter backed by a storage-unit scalar slot `slotName`. -/
meta structure BitfieldSpec where
  fieldName : String
  slotName : String
  slotBytes : Nat
  bitOff : Nat
  width : Nat
  deriving Repr, Inhabited

/-- Kind of a typed union/inline-union member overlay accessor. -/
meta inductive OverlayKind where
  | scalarOverlay (relByteOff mBytes : Nat)
  | bitfieldOverlay (totalBitOff width : Nat)
  | codecPrefix (codec : ElemCodec) (mBytes : Nat)
  deriving Repr, Inhabited

/-- Named union (or inline-union) member projection and setter over a scalar backing slot. -/
meta structure OverlaySpec where
  memberName : String
  slotName : String
  slotOff : Nat
  slotBytes : Nat
  kind : OverlayKind
  deriving Repr, Inhabited

/-- Distinct sub-width `(relByteOff, widthBytes)` `@[fc_bytes]` slice/replace rule on a union
backing slot (`widthBytes < slotBytes`). -/
meta structure OverlaySubSlice where
  slotName : String
  slotOff : Nat
  slotBytes : Nat
  relByteOff : Nat
  widthBytes : Nat
  deriving Repr, BEq, Inhabited

/-- Raw aggregate table extracted from `tu.decls` preserving named struct/union/typedef identities
before `resolveType` erases anonymous typedefs. -/
meta structure RawStructTable where
  order : Array String := #[]
  rawFields : Std.HashMap String (List FieldDecl) := {}
  layouts : Std.HashMap String AggregateLayout := {}
  tagToCanon : Std.HashMap String String := {}
  unionTagToCanon : Std.HashMap String String := {}
  typedefToCanon : Std.HashMap String String := {}

/-- Collect named structs, unions, their raw `FieldDecl`s, and canonical typedef/tag maps. -/
meta def collectRawStructs (tu : TranslationUnit) (env : LayoutEnv) :
    Except String RawStructTable := do
  let mut tbl : RawStructTable := {}
  let mut structTagFields : Std.HashMap String (List FieldDecl) := {}
  let mut unionTagFields : Std.HashMap String (List FieldDecl) := {}
  for d in tu.decls do
    if let .structDef sd := d then
      if sd.isUnion then
        unionTagFields := unionTagFields.insert sd.name sd.fields
      else
        structTagFields := structTagFields.insert sd.name sd.fields
  for d in tu.decls do
    match d with
    | .structDef sd =>
      if sd.isUnion then
        if let some lay := env.unions.get? sd.name then
          if !tbl.unionTagToCanon.contains sd.name && !tbl.layouts.contains sd.name then
            tbl := { tbl with
              order := tbl.order.push sd.name
              rawFields := tbl.rawFields.insert sd.name sd.fields
              layouts := tbl.layouts.insert sd.name lay
              unionTagToCanon := tbl.unionTagToCanon.insert sd.name sd.name
            }
      else
        if let some lay := env.structs.get? sd.name then
          if !tbl.tagToCanon.contains sd.name && !tbl.layouts.contains sd.name then
            tbl := { tbl with
              order := tbl.order.push sd.name
              rawFields := tbl.rawFields.insert sd.name sd.fields
              layouts := tbl.layouts.insert sd.name lay
              tagToCanon := tbl.tagToCanon.insert sd.name sd.name
            }
    | .typedef nm ty =>
      match ty with
      | .anonAggregate isU fields =>
        let lay ← layoutAggregate env isU fields
        let order := if tbl.layouts.contains nm then tbl.order else tbl.order.push nm
        tbl := { tbl with
          order
          rawFields := tbl.rawFields.insert nm fields
          layouts := tbl.layouts.insert nm lay
          typedefToCanon := tbl.typedefToCanon.insert nm nm
        }
      | .structRef tag =>
        if let some lay := env.structs.get? tag then
          match tbl.tagToCanon.get? tag with
          | some prev =>
            if prev != tag || tbl.typedefToCanon.contains prev then
              tbl := { tbl with typedefToCanon := tbl.typedefToCanon.insert nm prev }
            else
              let flds := structTagFields.getD tag []
              let order := (tbl.order.filter (· != tag)).push nm
              tbl := { tbl with
                order
                rawFields := tbl.rawFields.insert nm flds
                layouts := tbl.layouts.insert nm lay
                tagToCanon := tbl.tagToCanon.insert tag nm
                typedefToCanon := tbl.typedefToCanon.insert nm nm
              }
          | none =>
            let flds := structTagFields.getD tag []
            let order := (tbl.order.filter (· != tag)).push nm
            tbl := { tbl with
              order
              rawFields := tbl.rawFields.insert nm flds
              layouts := tbl.layouts.insert nm lay
              tagToCanon := tbl.tagToCanon.insert tag nm
              typedefToCanon := tbl.typedefToCanon.insert nm nm
            }
      | .unionRef tag =>
        if let some lay := env.unions.get? tag then
          match tbl.unionTagToCanon.get? tag with
          | some prev =>
            if prev != tag || tbl.typedefToCanon.contains prev then
              tbl := { tbl with typedefToCanon := tbl.typedefToCanon.insert nm prev }
            else
              let flds := unionTagFields.getD tag []
              let order := (tbl.order.filter (· != tag)).push nm
              tbl := { tbl with
                order
                rawFields := tbl.rawFields.insert nm flds
                layouts := tbl.layouts.insert nm lay
                unionTagToCanon := tbl.unionTagToCanon.insert tag nm
                typedefToCanon := tbl.typedefToCanon.insert nm nm
              }
          | none =>
            let flds := unionTagFields.getD tag []
            let order := (tbl.order.filter (· != tag)).push nm
            tbl := { tbl with
              order
              rawFields := tbl.rawFields.insert nm flds
              layouts := tbl.layouts.insert nm lay
              unionTagToCanon := tbl.unionTagToCanon.insert tag nm
              typedefToCanon := tbl.typedefToCanon.insert nm nm
            }
      | .typedefRef target =>
        if let some canon := tbl.typedefToCanon.get? target then
          tbl := { tbl with typedefToCanon := tbl.typedefToCanon.insert nm canon }
      | _ => pure ()
    | _ => pure ()
  return tbl

/-- Pre-padding struct field slot. -/
meta structure RawSlot where
  name : String
  off : Nat
  bytes : Nat
  kind : SlotKind

/-- Pending named bitfield before storage-unit grouping. -/
private meta structure PendingBitfield where
  fieldName : String
  absUnitOff : Nat
  unitBytes : Nat
  localBitOff : Nat
  width : Nat

/-- Resolve a named struct/union typedef/tag reference to its canonical `RawStructTable` name. -/
meta def resolveNamedAgg? (env : LayoutEnv) (tbl : RawStructTable) : Nat → C0Type → Option String
  | 0, _ => none
  | _, .structRef tag => tbl.tagToCanon.get? tag
  | _, .unionRef tag => tbl.unionTagToCanon.get? tag
  | fuel + 1, .typedefRef nm =>
    match tbl.typedefToCanon.get? nm with
    | some canon => some canon
    | none =>
      match env.typedefs.get? nm with
      | some ty' => resolveNamedAgg? env tbl fuel ty'
      | none => none
  | _, _ => none

/-- Bit width of an integer or pointer C0 scalar type. -/
private meta def recordScalarBits (env : LayoutEnv) (ty : C0Type) : Option Nat :=
  match resolveType env ty with
  | .ok (.int _ b) => if b == 8 || b == 16 || b == 32 || b == 64 then some b else none
  | .ok (.ptr _) => some 64
  | _ => none

/-- Peel outer `typedefRef` aliases without expanding typedefs inside `.array` element types. -/
private meta def peelOuterTypedef (env : LayoutEnv) : Nat → C0Type → Except String C0Type
  | 0, t => throw s!"cyclic typedef resolving {repr t}"
  | fuel + 1, .typedefRef nm => do
    match env.typedefs.get? nm with
    | some t' => peelOuterTypedef env fuel t'
    | none => throw s!"unknown typedef '{nm}'"
  | _, t => pure t

/-- Build an `ElemCodec` and its byte size for a standalone value/element C0 type `ty`. -/
meta partial def buildTypeCodec? (env : LayoutEnv) (tbl : RawStructTable)
    (fieldLabel : String) (ty : C0Type) : Except String (ElemCodec × Nat) := do
  if let some canon := resolveNamedAgg? env tbl 64 ty then
    let some subLay := tbl.layouts.get? canon
      | throw s!"incomplete or unknown aggregate '{canon}' for field '{fieldLabel}'"
    if subLay.size == 0 then
      throw s!"zero-size field '{fieldLabel}' of type '{canon}'"
    return (.nested canon, subLay.size)
  if let some b := recordScalarBits env ty then
    return (.scalar b, b / 8)
  match ← peelOuterTypedef env 64 ty with
  | .bool => return (.scalar 8, 1)
  | .f64 => return (.scalar 64, 8)
  | .array _ none =>
    throw s!"flexible array unsupported as element type in '{fieldLabel}'"
  | .array elemTy (some len) =>
    if len == 0 then
      throw s!"zero-length array field '{fieldLabel}' is unsupported"
    let (elemCodec, elemBytes) ← buildTypeCodec? env tbl fieldLabel elemTy
    return (.fixedArr elemCodec elemBytes len, elemBytes * len)
  | .structRef tag =>
    throw s!"incomplete or unknown struct '{tag}' for field '{fieldLabel}'"
  | .unionRef tag =>
    throw s!"incomplete or unknown union '{tag}' for field '{fieldLabel}'"
  | other =>
    throw s!"unsupported field '{fieldLabel}' of type {repr other}"

/-- Collect typed overlay views and sub-width `@[fc_bytes]` slices for union (or inline-union)
fields backed by scalar slot `slotName` (`slotBytes` bytes at `slotOff` in the outer struct). -/
meta partial def collectUnionOverlays (env : LayoutEnv) (tbl : RawStructTable)
    (slotName : String) (slotOff slotBytes : Nat) (pfx : String) (relBaseOff : Nat)
    (rawFlds : List FieldDecl) (lay : AggregateLayout) :
    Except String (Array OverlaySpec × Array OverlaySubSlice) := do
  let mut locMap : Std.HashMap String FieldLoc := {}
  for (nm, loc) in lay.fields do
    locMap := locMap.insert nm loc
  let mut overlays : Array OverlaySpec := #[]
  let mut subSlices : Array OverlaySubSlice := #[]
  let addSubSlice (ss : Array OverlaySubSlice) (rOff wBytes : Nat) : Array OverlaySubSlice :=
    if wBytes > 0 && wBytes < slotBytes && rOff + wBytes ≤ slotBytes then
      let cand : OverlaySubSlice := {
        slotName, slotOff, slotBytes, relByteOff := rOff, widthBytes := wBytes
      }
      if ss.contains cand then ss else ss.push cand
    else ss
  for f in rawFlds do
    if f.bitWidth == some 0 then continue
    let some nm := f.name | continue
    let full := if pfx.isEmpty then nm else s!"{pfx}_{nm}"
    let some loc := locMap.get? nm | throw s!"internal error: missing union layout for '{full}'"
    match loc with
    | .bitfield unitOff unitBytes localBitOff width _ =>
      if width == 0 then continue
      let rOff := relBaseOff + unitOff
      let totalBitOff := 8 * rOff + localBitOff
      if totalBitOff + width > 8 * slotBytes then
        throw s!"bitfield '{full}' exceeds union storage size"
      overlays := overlays.push {
        memberName := full
        slotName, slotOff, slotBytes
        kind := .bitfieldOverlay totalBitOff width
      }
      subSlices := addSubSlice subSlices rOff unitBytes
    | .regular off _ sz =>
      if sz == 0 then continue
      let rOff := relBaseOff + off
      let rty ← resolveType env f.ty
      match rty with
      | .anonAggregate isSubU subFlds =>
        if resolveNamedAgg? env tbl 64 f.ty |>.isNone then
          let subLay ← layoutAggregate env isSubU subFlds
          let (subOv, subSs) ← collectUnionOverlays env tbl slotName slotOff slotBytes
            full rOff subFlds subLay
          overlays := overlays ++ subOv
          for s in subSs do
            if !subSlices.contains s then subSlices := subSlices.push s
        else
          let (codec, mBytes) ← buildTypeCodec? env tbl full f.ty
          if rOff == 0 then
            overlays := overlays.push {
              memberName := full, slotName, slotOff, slotBytes
              kind := .codecPrefix codec mBytes
            }
      | _ =>
        let (codec, mBytes) ← buildTypeCodec? env tbl full f.ty
        match codec with
        | .scalar _ =>
          overlays := overlays.push {
            memberName := full, slotName, slotOff, slotBytes
            kind := .scalarOverlay rOff mBytes
          }
          subSlices := addSubSlice subSlices rOff mBytes
        | _ =>
          if rOff == 0 then
            overlays := overlays.push {
              memberName := full, slotName, slotOff, slotBytes
              kind := .codecPrefix codec mBytes
            }
  return (overlays, subSlices)

/-- Group pending bitfields into non-overlapping storage-unit slots (trimming the storage unit's
byte span only when a narrow regular field packs into trailing bytes of the same C unit). -/
private meta def materializeBitfieldUnits (rawSlots : List RawSlot)
    (pendingBfs : Array PendingBitfield) (usedNames0 : Std.HashSet String) :
    Except String (List RawSlot × Array BitfieldSpec) := do
  if pendingBfs.isEmpty then return (rawSlots, #[])
  let mut usedNames := usedNames0
  let allocBfName (off : Nat) (used : Std.HashSet String) : String × Std.HashSet String := Id.run do
    let base := s!"_bf_{off}"
    if !used.contains base then return (base, used.insert base)
    let mut k := 0
    while used.contains s!"{base}_{k}" do
      k := k + 1
    let nm := s!"{base}_{k}"
    return (nm, used.insert nm)
  -- Group bitfields by `(absUnitOff, unitBytes)` preserving declaration order.
  let mut unitKeys : Array (Nat × Nat) := #[]
  let mut unitMap : Std.HashMap (Nat × Nat) (Array PendingBitfield) := {}
  for bf in pendingBfs do
    let key := (bf.absUnitOff, bf.unitBytes)
    if !unitMap.contains key then
      unitKeys := unitKeys.push key
    unitMap := unitMap.insert key ((unitMap.getD key #[]).push bf)
  let mut extraSlots : List RawSlot := []
  let mut bfSpecs : Array BitfieldSpec := #[]
  for (uOff, uBytes) in unitKeys do
    let group := unitMap.get! (uOff, uBytes)
    -- Check whether any regular slot overlaps `[uOff, uOff + uBytes)` (e.g., `u32 a:5; u8 b;`).
    let overlapsRegular := rawSlots.any fun rs =>
      rs.off < uOff + uBytes && uOff < rs.off + rs.bytes
    let (slotStart, slotBytes) ←
      if !overlapsRegular then
        pure (uOff, uBytes)
      else
        let mut minByte := uOff + uBytes
        let mut maxByte := uOff
        for bf in group do
          let b0 := uOff + bf.localBitOff / 8
          let b1 := uOff + (bf.localBitOff + bf.width + 7) / 8
          if b0 < minByte then minByte := b0
          if b1 > maxByte then maxByte := b1
        if maxByte ≤ minByte then
          throw "internal error: empty bitfield cluster span"
        pure (minByte, maxByte - minByte)
    let (slotName, usedNames') := allocBfName slotStart usedNames
    usedNames := usedNames'
    extraSlots := extraSlots ++ [{
      name := slotName
      off := slotStart
      bytes := slotBytes
      kind := .data (.scalar (8 * slotBytes))
    }]
    let trimBits := 8 * (slotStart - uOff)
    for bf in group do
      if bf.localBitOff < trimBits || (bf.localBitOff - trimBits) + bf.width > 8 * slotBytes then
        throw s!"bitfield '{bf.fieldName}' straddles trimmed storage unit"
      bfSpecs := bfSpecs.push {
        fieldName := bf.fieldName
        slotName
        slotBytes
        bitOff := bf.localBitOff - trimBits
        width := bf.width
      }
  return (rawSlots ++ extraSlots, bfSpecs)

/-- Collect struct slots, bitfield descriptors, and inline-union overlay descriptors. -/
meta partial def collectStructFields? (env : LayoutEnv) (tbl : RawStructTable)
    (fields : List FieldDecl) (lay : AggregateLayout) :
    Except String
      (List RawSlot × Array BitfieldSpec × Array OverlaySpec × Array OverlaySubSlice) := do
  let (rawSlots, pendingBfs, overlays, subSlices) ← go 64 "" 0 fields lay
  let mut usedNames : Std.HashSet String := {}
  for rs in rawSlots do
    usedNames := usedNames.insert rs.name
  for bf in pendingBfs do
    usedNames := usedNames.insert bf.fieldName
  for ov in overlays do
    usedNames := usedNames.insert ov.memberName
  let (allSlots, bfSpecs) ← materializeBitfieldUnits rawSlots pendingBfs usedNames
  return (allSlots, bfSpecs, overlays, subSlices)
where
  go : Nat → String → Nat → List FieldDecl → AggregateLayout →
      Except String
        (List RawSlot × Array PendingBitfield × Array OverlaySpec × Array OverlaySubSlice)
    | 0, _, _, _, _ => throw "struct nesting depth exceeded"
    | fuel + 1, pfx, baseOff, rawFlds, curLay => do
      let mut locMap : Std.HashMap String FieldLoc := {}
      for (nm, loc) in curLay.fields do
        locMap := locMap.insert nm loc
      let mut outSlots : List RawSlot := []
      let mut outBfs : Array PendingBitfield := #[]
      let mut outOvs : Array OverlaySpec := #[]
      let mut outSs : Array OverlaySubSlice := #[]
      for f in rawFlds do
        if f.bitWidth.isSome && f.name.isNone then
          continue
        let some nm := f.name | throw "unsupported anonymous field"
        let full := if pfx.isEmpty then nm else s!"{pfx}_{nm}"
        let some loc := locMap.get? nm | throw s!"internal error: missing layout for '{full}'"
        match loc with
        | .bitfield unitOff unitBytes localBitOff width _ =>
          if width > 0 then
            outBfs := outBfs.push {
              fieldName := full
              absUnitOff := baseOff + unitOff
              unitBytes
              localBitOff
              width
            }
        | .regular off _ sz =>
          let absOff := baseOff + off
          if let some canon := resolveNamedAgg? env tbl 64 f.ty then
            if sz == 0 then
              throw s!"zero-size field '{full}'"
            outSlots := outSlots ++ [⟨full, absOff, sz, .data (.nested canon)⟩]
          else
            let rty ← resolveType env f.ty
            match rty with
            | .array _ none =>
              -- Trailing flexible array `T arr[]` contributes 0 bytes to `sizeof(S)`.
              pure ()
            | .anonAggregate false subFlds =>
              let subLay ← layoutAggregate env false subFlds
              let (sSlots, sBfs, sOvs, sSs) ← go fuel full absOff subFlds subLay
              outSlots := outSlots ++ sSlots
              outBfs := outBfs ++ sBfs
              outOvs := outOvs ++ sOvs
              for s in sSs do
                if !outSs.contains s then outSs := outSs.push s
            | .anonAggregate true subFlds =>
              if sz == 0 then
                throw s!"zero-size union field '{full}'"
              outSlots := outSlots ++ [⟨full, absOff, sz, .data (.scalar (8 * sz))⟩]
              let subLay ← layoutAggregate env true subFlds
              let (uOvs, uSs) ← collectUnionOverlays env tbl full absOff sz full 0 subFlds subLay
              outOvs := outOvs ++ uOvs
              for s in uSs do
                if !outSs.contains s then outSs := outSs.push s
            | _ =>
              let (codec, cBytes) ← buildTypeCodec? env tbl full f.ty
              if cBytes != sz then
                throw s!"internal error: field '{full}' size mismatch ({cBytes} vs {sz})"
              outSlots := outSlots ++ [⟨full, absOff, sz, .data codec⟩]
      return (outSlots, outBfs, outOvs, outSs)

/-- Sort fields by offset, verify non-overlap, and tile `[0, totalSize)` contiguously with
collision-free `_pad<k>` slots for alignment gaps and trailing padding. -/
meta def buildSlots? (structName : String) (totalSize : Nat)
    (reservedNames : Std.HashSet String) (fs : List RawSlot) :
    Except String (Array Slot) := do
  if totalSize == 0 then
    throw s!"struct '{structName}' has size 0"
  let sorted := fs.toArray.qsort (fun a b => a.off < b.off)
  let mut usedNames := reservedNames
  for f in sorted do
    usedNames := usedNames.insert f.name
  let mut curOff : Nat := 0
  let mut padIdx : Nat := 0
  let mut slots : Array Slot := #[]
  let nextPadName (idx : Nat) : String × Nat := Id.run do
    let mut k := idx
    while usedNames.contains s!"_pad{k}" do
      k := k + 1
    return (s!"_pad{k}", k + 1)
  for f in sorted do
    if f.bytes == 0 then
      throw s!"zero-size field '{f.name}' in struct '{structName}'"
    if let .data (.scalar bits) := f.kind then
      if bits != 8 * f.bytes then
        throw s!"unsupported field bit width {bits} for '{f.name}' in struct '{structName}'"
    if f.off < curOff then
      throw s!"overlapping fields in struct '{structName}' at offset {f.off} < {curOff}"
    if f.off > curOff then
      let gap := f.off - curOff
      let (pName, nextIdx) := nextPadName padIdx
      padIdx := nextIdx
      slots := slots.push { name := pName, off := curOff, bytes := gap, kind := .pad (8 * gap) }
    slots := slots.push { name := f.name, off := f.off, bytes := f.bytes, kind := f.kind }
    curOff := f.off + f.bytes
  if curOff > totalSize then
    throw s!"fields exceed struct '{structName}' size ({curOff} > {totalSize})"
  if curOff < totalSize then
    let gap := totalSize - curOff
    let (pName, _) := nextPadName padIdx
    slots := slots.push { name := pName, off := curOff, bytes := gap, kind := .pad (8 * gap) }
  if slots.isEmpty then
    throw s!"struct '{structName}' produced 0 slots"
  let mut checkOff : Nat := 0
  let mut seen : Std.HashSet String := {}
  for sl in slots do
    if sl.off != checkOff || sl.bytes == 0 then
      throw s!"internal error: non-contiguous slot '{sl.name}' in struct '{structName}'"
    if seen.contains sl.name then
      throw s!"duplicate field/slot name '{sl.name}' in struct '{structName}'"
    seen := seen.insert sl.name
    checkOff := checkOff + sl.bytes
  if checkOff != totalSize then
    throw s!"internal error: slots cover {checkOff} bytes, expected {totalSize} in '{structName}'"
  return slots

/-- Laid-out struct or union ready for topological sorting and emission. -/
meta structure StructSpec where
  name : String
  isUnion : Bool
  totalSize : Nat
  slots : Array Slot
  bitfields : Array BitfieldSpec
  overlays : Array OverlaySpec
  overlaySubSlices : Array OverlaySubSlice
  deps : Array String
  deriving Inhabited

/-- Build a complete `StructSpec` for a named struct or union `S`. -/
meta def buildStructSpec? (env : LayoutEnv) (tbl : RawStructTable) (S : String) :
    Except String StructSpec := do
  let some lay := tbl.layouts.get? S | throw s!"struct '{S}' not found"
  let rawFlds := tbl.rawFields.getD S []
  if lay.size == 0 then
    throw s!"struct '{S}' has size 0"
  if lay.isUnion then
    let mut memberNames : Std.HashSet String := {}
    for f in rawFlds do
      if let some nm := f.name then memberNames := memberNames.insert nm
    let backingName : String := Id.run do
      if !memberNames.contains "_bytes" then return "_bytes"
      let mut k := 0
      while memberNames.contains s!"_bytes{k}" do
        k := k + 1
      return s!"_bytes{k}"
    let slot : Slot := {
      name := backingName
      off := 0
      bytes := lay.size
      kind := .data (.scalar (8 * lay.size))
    }
    let (overlays, subSlices) ← collectUnionOverlays env tbl backingName 0 lay.size "" 0 rawFlds lay
    let mut deps : Array String := #[]
    for ov in overlays do
      if let .codecPrefix codec _ := ov.kind then
        deps := codec.collectDeps deps
    return {
      name := S
      isUnion := true
      totalSize := lay.size
      slots := #[slot]
      bitfields := #[]
      overlays
      overlaySubSlices := subSlices
      deps
    }
  else
    let (rawSlots, bfSpecs, overlays, subSlices) ← collectStructFields? env tbl rawFlds lay
    let mut reserved : Std.HashSet String := {}
    for bf in bfSpecs do reserved := reserved.insert bf.fieldName
    for ov in overlays do reserved := reserved.insert ov.memberName
    let slots ← buildSlots? S lay.size reserved rawSlots
    let mut deps : Array String := #[]
    for sl in slots do
      if let .data codec := sl.kind then
        deps := codec.collectDeps deps
    for ov in overlays do
      if let .codecPrefix codec _ := ov.kind then
        deps := codec.collectDeps deps
    return {
      name := S
      isUnion := false
      totalSize := lay.size
      slots
      bitfields := bfSpecs
      overlays
      overlaySubSlices := subSlices
      deps
    }

end LeanQbe.T.Frontend.C0
