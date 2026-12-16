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
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option backward.match.sparseCases false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

namespace LeanQbe.T.Frontend.C0

meta section

/-- Recursive byte-bijective element codec for struct fields and union overlays. -/
public inductive ElemCodec where
  | scalar (bits : Nat)
  | nested (subName : String)
  | fixedArr (elem : ElemCodec) (elemBytes len : Nat)

public instance instInhabitedElemCodec : Inhabited ElemCodec := ⟨.scalar 0⟩

private def strArrMem (arr : Array String) (s : String) : Nat → Nat → Bool
  | 0, _ => false
  | rem + 1, i =>
    if h : i < arr.size then
      if arr[i] == s then true else strArrMem arr s rem (i + 1)
    else false

private def pushUniqueStr (arr : Array String) (s : String) : Array String :=
  if strArrMem arr s arr.size 0 then arr else arr.push s

/-- Collect named aggregate dependencies referenced inside an `ElemCodec`. -/
private def ElemCodec.collectDeps (acc : Array String) : ElemCodec → Array String
  | .scalar _ => acc
  | .nested sub => pushUniqueStr acc sub
  | .fixedArr elem _ _ => elem.collectDeps acc

/-- Kind of a contiguous byte slot in a laid-out struct or union. -/
public inductive SlotKind where
  | pad (bits : Nat)
  | data (codec : ElemCodec)

public instance instInhabitedSlotKind : Inhabited SlotKind := ⟨.pad 0⟩

/-- A contiguous byte slot in a laid-out aggregate. -/
public structure Slot where
  name : String
  off : Nat
  bytes : Nat
  kind : SlotKind

public instance instInhabitedSlot : Inhabited Slot :=
  ⟨{ name := "", off := 0, bytes := 0, kind := .pad 0 }⟩

public def Slot.isPad (s : Slot) : Bool :=
  SlotKind.casesOn s.kind (fun _ => true) (fun _ => false)

/-- Balanced binary tree over contiguous aggregate slots (`depth ≤ ⌈log₂ N⌉`). -/
public inductive BTree where
  | leaf (idx : Nat) (slot : Slot)
  | node (left right : BTree) (startOff leftBytes totalBytes : Nat)

public instance instInhabitedBTree : Inhabited BTree := ⟨.leaf 0 default⟩

private def BTree.startOff : BTree → Nat
  | .leaf _ s => s.off
  | .node _ _ o _ _ => o

private def BTree.totalBytes : BTree → Nat
  | .leaf _ s => s.bytes
  | .node _ _ _ _ t => t

private def buildBTreeGo : Nat → Array Slot → Nat → Nat → BTree
  | 0, slots, lo, _ => .leaf lo (slots.getD lo default)
  | fuel + 1, slots, lo, hi =>
    if lo + 1 >= hi then
      .leaf lo (slots.getD lo default)
    else
      let mid := (lo + hi) / 2
      let l := buildBTreeGo fuel slots lo mid
      let r := buildBTreeGo fuel slots mid hi
      .node l r l.startOff l.totalBytes (l.totalBytes + r.totalBytes)

public def buildBTree (slots : Array Slot) (lo hi : Nat) : BTree :=
  buildBTreeGo (hi - lo + 1) slots lo hi

/-- Named bitfield projection/setter backed by a storage-unit scalar slot `slotName`. -/
public structure BitfieldSpec where
  fieldName : String
  slotName : String
  slotBytes : Nat
  bitOff : Nat
  width : Nat

public instance instInhabitedBitfieldSpec : Inhabited BitfieldSpec :=
  ⟨{ fieldName := "", slotName := "", slotBytes := 0, bitOff := 0, width := 0 }⟩

/-- Kind of a typed union/inline-union member overlay accessor. -/
public inductive OverlayKind where
  | scalarOverlay (relByteOff mBytes : Nat)
  | bitfieldOverlay (totalBitOff width : Nat)
  | codecPrefix (codec : ElemCodec) (mBytes : Nat)

public instance instInhabitedOverlayKind : Inhabited OverlayKind := ⟨.scalarOverlay 0 0⟩

/-- Named union (or inline-union) member projection and setter over a scalar backing slot. -/
public structure OverlaySpec where
  memberName : String
  slotName : String
  slotOff : Nat
  slotBytes : Nat
  kind : OverlayKind

public instance instInhabitedOverlaySpec : Inhabited OverlaySpec :=
  ⟨{ memberName := "", slotName := "", slotOff := 0, slotBytes := 0, kind := .scalarOverlay 0 0 }⟩

/-- Distinct sub-width `(relByteOff, widthBytes)` `@[fc_bytes]` slice/replace rule on a union
backing slot (`widthBytes < slotBytes`). -/
public structure OverlaySubSlice where
  slotName : String
  slotOff : Nat
  slotBytes : Nat
  relByteOff : Nat
  widthBytes : Nat

public def OverlaySubSlice.beq (a b : OverlaySubSlice) : Bool :=
  a.slotName == b.slotName && a.slotOff == b.slotOff && a.slotBytes == b.slotBytes &&
  a.relByteOff == b.relByteOff && a.widthBytes == b.widthBytes

public instance instBEqOverlaySubSlice : BEq OverlaySubSlice := ⟨OverlaySubSlice.beq⟩

public instance instInhabitedOverlaySubSlice : Inhabited OverlaySubSlice :=
  ⟨{ slotName := "", slotOff := 0, slotBytes := 0, relByteOff := 0, widthBytes := 0 }⟩

/-- Raw aggregate table extracted from `tu.decls` preserving named struct/union/typedef identities
before `resolveType` erases anonymous typedefs. -/
public structure RawStructTable where
  order : Array String := #[]
  rawFields : Std.HashMap String (List FieldDecl) := {}
  layouts : Std.HashMap String AggregateLayout := {}
  tagToCanon : Std.HashMap String String := {}
  unionTagToCanon : Std.HashMap String String := {}
  typedefToCanon : Std.HashMap String String := {}

private def assocStrGet? {α : Type} (k : String) : List (String × α) → Option α
  | [] => none
  | (x, v) :: rest => if x == k then some v else assocStrGet? k rest

private def assocStrSet {α : Type} (k : String) (v : α) :
    List (String × α) → List (String × α)
  | [] => [(k, v)]
  | (x, old) :: rest => if x == k then (k, v) :: rest else (x, old) :: assocStrSet k v rest

private def listStrMem (k : String) : List String → Bool
  | [] => false
  | x :: rest => x == k || listStrMem k rest

private def subSliceMem (arr : Array OverlaySubSlice) (s : OverlaySubSlice) : Nat → Nat → Bool
  | 0, _ => false
  | rem + 1, i =>
    if h : i < arr.size then
      if OverlaySubSlice.beq arr[i] s then true else subSliceMem arr s rem (i + 1)
    else false

private def mergeSubSlices (src : Array OverlaySubSlice) :
    Nat → Nat → Array OverlaySubSlice → Array OverlaySubSlice
  | 0, _, dst => dst
  | rem + 1, i, dst =>
    if h : i < src.size then
      let s := src[i]
      let dst' := if subSliceMem dst s dst.size 0 then dst else dst.push s
      mergeSubSlices src rem (i + 1) dst'
    else dst

private def filterOutStrArr (arr : Array String) (tag : String) :
    Nat → Nat → Array String → Array String
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if h : i < arr.size then
      let x := arr[i]
      let acc' := if x == tag then acc else acc.push x
      filterOutStrArr arr tag rem (i + 1) acc'
    else acc

@[noinline] private def hmStrGet? (m : Std.HashMap String String) (k : String) : Option String :=
  m.get? k

@[noinline] private def hmStrInsert (m : Std.HashMap String String) (k v : String) :
    Std.HashMap String String :=
  m.insert k v

@[noinline] private def hmStrContains (m : Std.HashMap String String) (k : String) : Bool :=
  m.contains k

@[noinline] private def hmLayGet? (m : Std.HashMap String AggregateLayout) (k : String) :
    Option AggregateLayout :=
  m.get? k

@[noinline] private def hmLayInsert (m : Std.HashMap String AggregateLayout) (k : String)
    (v : AggregateLayout) : Std.HashMap String AggregateLayout :=
  m.insert k v

@[noinline] private def hmLayContains (m : Std.HashMap String AggregateLayout) (k : String) :
    Bool :=
  m.contains k

@[noinline] private def hmFldsInsert (m : Std.HashMap String (List FieldDecl)) (k : String)
    (v : List FieldDecl) : Std.HashMap String (List FieldDecl) :=
  m.insert k v

@[noinline] private def hmFldsGetD (m : Std.HashMap String (List FieldDecl)) (k : String) :
    List FieldDecl :=
  m.getD k []

/-- Register a `typedef struct/union tag nm` alias or promote `tag` to canonical typedef `nm`. -/
private def registerTagTypedef (isUnion : Bool) (nm tag : String)
    (lay : AggregateLayout) (flds : List FieldDecl) (tbl : RawStructTable) : RawStructTable :=
  let canonMap := if isUnion then tbl.unionTagToCanon else tbl.tagToCanon
  let isAlias :=
    match hmStrGet? canonMap tag with
    | some prev => prev != tag || hmStrContains tbl.typedefToCanon prev
    | none => false
  if isAlias then
    let prev := (hmStrGet? canonMap tag).getD tag
    { tbl with typedefToCanon := hmStrInsert tbl.typedefToCanon nm prev }
  else
    let canonMap' := hmStrInsert canonMap tag nm
    { tbl with
      order := (filterOutStrArr tbl.order tag tbl.order.size 0 #[]).push nm
      rawFields := hmFldsInsert tbl.rawFields nm flds
      layouts := hmLayInsert tbl.layouts nm lay
      tagToCanon := if isUnion then tbl.tagToCanon else canonMap'
      unionTagToCanon := if isUnion then canonMap' else tbl.unionTagToCanon
      typedefToCanon := hmStrInsert tbl.typedefToCanon nm nm
    }

private def collectTagFields :
    List Decl → List (String × List FieldDecl) → List (String × List FieldDecl) →
    List (String × List FieldDecl) × List (String × List FieldDecl)
  | [], sf, uf => (sf, uf)
  | d :: rest, sf, uf =>
    match d with
    | .structDef sd =>
      if sd.isUnion then
        collectTagFields rest sf (assocStrSet sd.name sd.fields uf)
      else
        collectTagFields rest (assocStrSet sd.name sd.fields sf) uf
    | _ => collectTagFields rest sf uf

private def collectRawDecls (env : LayoutEnv)
    (structTagFields unionTagFields : List (String × List FieldDecl)) :
    List Decl → RawStructTable → Except String RawStructTable
  | [], tbl => .ok tbl
  | d :: rest, tbl =>
    match d with
    | .structDef sd =>
      let tbl' :=
        if sd.isUnion then
          match hmLayGet? env.unions sd.name with
          | some lay =>
            if !hmStrContains tbl.unionTagToCanon sd.name && !hmLayContains tbl.layouts sd.name then
              { tbl with
                order := tbl.order.push sd.name
                rawFields := hmFldsInsert tbl.rawFields sd.name sd.fields
                layouts := hmLayInsert tbl.layouts sd.name lay
                unionTagToCanon := hmStrInsert tbl.unionTagToCanon sd.name sd.name
              }
            else tbl
          | none => tbl
        else
          match hmLayGet? env.structs sd.name with
          | some lay =>
            if !hmStrContains tbl.tagToCanon sd.name && !hmLayContains tbl.layouts sd.name then
              { tbl with
                order := tbl.order.push sd.name
                rawFields := hmFldsInsert tbl.rawFields sd.name sd.fields
                layouts := hmLayInsert tbl.layouts sd.name lay
                tagToCanon := hmStrInsert tbl.tagToCanon sd.name sd.name
              }
            else tbl
          | none => tbl
      collectRawDecls env structTagFields unionTagFields rest tbl'
    | .typedef nm ty =>
      match ty with
      | .anonAggregate isU fields =>
        match layoutAggregate env isU fields with
        | .error err => .error err
        | .ok lay =>
          let order := if hmLayContains tbl.layouts nm then tbl.order else tbl.order.push nm
          let tbl' := { tbl with
            order
            rawFields := hmFldsInsert tbl.rawFields nm fields
            layouts := hmLayInsert tbl.layouts nm lay
            typedefToCanon := hmStrInsert tbl.typedefToCanon nm nm
          }
          collectRawDecls env structTagFields unionTagFields rest tbl'
      | .structRef tag =>
        let tbl' :=
          match hmLayGet? env.structs tag with
          | some lay =>
            let flds := (assocStrGet? tag structTagFields).getD []
            registerTagTypedef false nm tag lay flds tbl
          | none => tbl
        collectRawDecls env structTagFields unionTagFields rest tbl'
      | .unionRef tag =>
        let tbl' :=
          match hmLayGet? env.unions tag with
          | some lay =>
            let flds := (assocStrGet? tag unionTagFields).getD []
            registerTagTypedef true nm tag lay flds tbl
          | none => tbl
        collectRawDecls env structTagFields unionTagFields rest tbl'
      | .typedefRef target =>
        let tbl' :=
          match hmStrGet? tbl.typedefToCanon target with
          | some canon => { tbl with typedefToCanon := hmStrInsert tbl.typedefToCanon nm canon }
          | none => tbl
        collectRawDecls env structTagFields unionTagFields rest tbl'
      | _ => collectRawDecls env structTagFields unionTagFields rest tbl
    | _ => collectRawDecls env structTagFields unionTagFields rest tbl

/-- Collect named structs, unions, their raw `FieldDecl`s, and canonical typedef/tag maps. -/
public def collectRawStructs (tu : TranslationUnit) (env : LayoutEnv) :
    Except String RawStructTable :=
  let (sf, uf) := collectTagFields tu.decls [] []
  collectRawDecls env sf uf tu.decls {}

/-- Pre-padding struct field slot. -/
private structure RawSlot where
  name : String
  off : Nat
  bytes : Nat
  kind : SlotKind

/-- Pending named bitfield before storage-unit grouping. -/
private structure PendingBitfield where
  fieldName : String
  absUnitOff : Nat
  unitBytes : Nat
  localBitOff : Nat
  width : Nat

/-- Resolve a named struct/union typedef/tag reference to its canonical `RawStructTable` name. -/
private def resolveNamedAgg? (env : LayoutEnv) (tbl : RawStructTable) :
    Nat → C0Type → Option String
  | 0, _ => none
  | _, .structRef tag => hmStrGet? tbl.tagToCanon tag
  | _, .unionRef tag => hmStrGet? tbl.unionTagToCanon tag
  | fuel + 1, .typedefRef nm =>
    match hmStrGet? tbl.typedefToCanon nm with
    | some canon => some canon
    | none =>
      match env.typedefs.get? nm with
      | some ty' => resolveNamedAgg? env tbl fuel ty'
      | none => none
  | _, _ => none

/-- Bit width of an integer or pointer C0 scalar type. -/
private def recordScalarBits (env : LayoutEnv) (ty : C0Type) : Option Nat :=
  match resolveType env ty with
  | .ok (.int _ b) => if b == 8 || b == 16 || b == 32 || b == 64 then some b else none
  | .ok (.ptr _) | .ok (.fnPtr _ _) => some 64
  | _ => none

/-- Peel outer `typedefRef` aliases without expanding typedefs inside `.array` element types. -/
private def peelOuterTypedef (env : LayoutEnv) : Nat → C0Type → Except String C0Type
  | 0, t => .error ("cyclic typedef resolving " ++ reprStr t)
  | fuel + 1, .typedefRef nm =>
    match env.typedefs.get? nm with
    | some t' => peelOuterTypedef env fuel t'
    | none => .error ("unknown typedef '" ++ nm ++ "'")
  | _, t => .ok t

/-- Build an `ElemCodec` and its byte size for a standalone value/element C0 type `ty`. -/
private def buildTypeCodecGo (env : LayoutEnv) (tbl : RawStructTable)
    (fieldLabel : String) : Nat → C0Type → Except String (ElemCodec × Nat)
  | 0, _ => .error ("type nesting depth exceeded for field '" ++ fieldLabel ++ "'")
  | fuel + 1, ty =>
    match resolveNamedAgg? env tbl 64 ty with
    | some canon =>
      match hmLayGet? tbl.layouts canon with
      | none =>
        .error ("incomplete or unknown aggregate '" ++ canon ++ "' for field '" ++
          fieldLabel ++ "'")
      | some subLay =>
        if subLay.size == 0 then
          .error ("zero-size field '" ++ fieldLabel ++ "' of type '" ++ canon ++ "'")
        else
          .ok (.nested canon, subLay.size)
    | none =>
      match recordScalarBits env ty with
      | some b => .ok (.scalar b, b / 8)
      | none =>
        match peelOuterTypedef env 64 ty with
        | .error err => .error err
        | .ok .bool => .ok (.scalar 8, 1)
        | .ok .f64 => .ok (.scalar 64, 8)
        | .ok (.array _ none) =>
          .error ("flexible array unsupported as element type in '" ++ fieldLabel ++ "'")
        | .ok (.array elemTy (some len)) =>
          if len == 0 then
            .error ("zero-length array field '" ++ fieldLabel ++ "' is unsupported")
          else
            match buildTypeCodecGo env tbl fieldLabel fuel elemTy with
            | .error err => .error err
            | .ok (elemCodec, elemBytes) =>
              .ok (.fixedArr elemCodec elemBytes len, elemBytes * len)
        | .ok (.structRef tag) =>
          .error ("incomplete or unknown struct '" ++ tag ++ "' for field '" ++ fieldLabel ++ "'")
        | .ok (.unionRef tag) =>
          .error ("incomplete or unknown union '" ++ tag ++ "' for field '" ++ fieldLabel ++ "'")
        | .ok other =>
          .error ("unsupported field '" ++ fieldLabel ++ "' of type " ++ reprStr other)

private def addSubSlice (slotName : String) (slotOff slotBytes : Nat)
    (ss : Array OverlaySubSlice) (rOff wBytes : Nat) : Array OverlaySubSlice :=
  if wBytes > 0 && wBytes < slotBytes && rOff + wBytes ≤ slotBytes then
    let cand : OverlaySubSlice := {
      slotName, slotOff, slotBytes, relByteOff := rOff, widthBytes := wBytes
    }
    if subSliceMem ss cand ss.size 0 then ss else ss.push cand
  else ss

private def collectUnionFieldList (env : LayoutEnv) (tbl : RawStructTable)
    (slotName : String) (slotOff slotBytes : Nat) (pfx : String) (relBaseOff : Nat)
    (locList : List (String × FieldLoc))
    (recurse : String → Nat → List FieldDecl → AggregateLayout →
      Except String (Array OverlaySpec × Array OverlaySubSlice)) :
    List FieldDecl → Array OverlaySpec → Array OverlaySubSlice →
    Except String (Array OverlaySpec × Array OverlaySubSlice)
  | [], overlays, subSlices => .ok (overlays, subSlices)
  | f :: rest, overlays, subSlices =>
    if f.bitWidth == some 0 then
      collectUnionFieldList env tbl slotName slotOff slotBytes pfx relBaseOff locList recurse
        rest overlays subSlices
    else
      match f.name with
      | none =>
        collectUnionFieldList env tbl slotName slotOff slotBytes pfx relBaseOff locList recurse
          rest overlays subSlices
      | some nm =>
        let full := if pfx.isEmpty then nm else pfx ++ "_" ++ nm
        match assocStrGet? nm locList with
        | none => .error ("internal error: missing union layout for '" ++ full ++ "'")
        | some (.bitfield unitOff unitBytes localBitOff width _) =>
          if width == 0 then
            collectUnionFieldList env tbl slotName slotOff slotBytes pfx relBaseOff locList recurse
              rest overlays subSlices
          else
            let rOff := relBaseOff + unitOff
            let totalBitOff := 8 * rOff + localBitOff
            if totalBitOff + width > 8 * slotBytes then
              .error ("bitfield '" ++ full ++ "' exceeds union storage size")
            else
              let ov : OverlaySpec := {
                memberName := full, slotName, slotOff, slotBytes
                kind := .bitfieldOverlay totalBitOff width
              }
              let ss' := addSubSlice slotName slotOff slotBytes subSlices rOff unitBytes
              collectUnionFieldList env tbl slotName slotOff slotBytes pfx relBaseOff locList
                recurse rest (overlays.push ov) ss'
        | some (.regular off _ sz) =>
          if sz == 0 then
            collectUnionFieldList env tbl slotName slotOff slotBytes pfx relBaseOff locList recurse
              rest overlays subSlices
          else
            let rOff := relBaseOff + off
            match resolveType env f.ty with
            | .error err => .error err
            | .ok (.anonAggregate isSubU subFlds) =>
              if (resolveNamedAgg? env tbl 64 f.ty).isNone then
                match layoutAggregate env isSubU subFlds with
                | .error err => .error err
                | .ok subLay =>
                  match recurse full rOff subFlds subLay with
                  | .error err => .error err
                  | .ok (subOv, subSs) =>
                    let ovs' := overlays ++ subOv
                    let ss' := mergeSubSlices subSs subSs.size 0 subSlices
                    collectUnionFieldList env tbl slotName slotOff slotBytes pfx relBaseOff locList
                      recurse rest ovs' ss'
              else
                match buildTypeCodecGo env tbl full 65536 f.ty with
                | .error err => .error err
                | .ok (codec, mBytes) =>
                  let ovs' :=
                    if rOff == 0 then
                      overlays.push {
                        memberName := full, slotName, slotOff, slotBytes
                        kind := .codecPrefix codec mBytes
                      }
                    else overlays
                  collectUnionFieldList env tbl slotName slotOff slotBytes pfx relBaseOff locList
                    recurse rest ovs' subSlices
            | .ok _ =>
              match buildTypeCodecGo env tbl full 65536 f.ty with
              | .error err => .error err
              | .ok (codec, mBytes) =>
                match codec with
                | .scalar _ =>
                  let ovs' := overlays.push {
                    memberName := full, slotName, slotOff, slotBytes
                    kind := .scalarOverlay rOff mBytes
                  }
                  let ss' := addSubSlice slotName slotOff slotBytes subSlices rOff mBytes
                  collectUnionFieldList env tbl slotName slotOff slotBytes pfx relBaseOff locList
                    recurse rest ovs' ss'
                | _ =>
                  let ovs' :=
                    if rOff == 0 then
                      overlays.push {
                        memberName := full, slotName, slotOff, slotBytes
                        kind := .codecPrefix codec mBytes
                      }
                    else overlays
                  collectUnionFieldList env tbl slotName slotOff slotBytes pfx relBaseOff locList
                    recurse rest ovs' subSlices

/-- Collect typed overlay views and sub-width `@[fc_bytes]` slices for union (or inline-union)
fields backed by scalar slot `slotName` (`slotBytes` bytes at `slotOff` in the outer struct). -/
private def collectUnionOverlaysGo (env : LayoutEnv) (tbl : RawStructTable)
    (slotName : String) (slotOff slotBytes : Nat) :
    Nat → String → Nat → List FieldDecl → AggregateLayout →
    Except String (Array OverlaySpec × Array OverlaySubSlice)
  | 0, _, _, _, _ => .error "union nesting depth exceeded"
  | fuel + 1, pfx, relBaseOff, rawFlds, lay =>
    collectUnionFieldList env tbl slotName slotOff slotBytes pfx relBaseOff lay.fields
      (collectUnionOverlaysGo env tbl slotName slotOff slotBytes fuel) rawFlds #[] #[]

private def allocUniqueNameGo (base : String) (used : List String) :
    Nat → Nat → String × List String
  | 0, k =>
    let nm := base ++ "_" ++ toString k
    (nm, nm :: used)
  | fuel + 1, k =>
    let nm := base ++ "_" ++ toString k
    if listStrMem nm used then allocUniqueNameGo base used fuel (k + 1)
    else (nm, nm :: used)

private def allocBfName (off : Nat) (used : List String) : String × List String :=
  let base := "_bf_" ++ toString off
  if !listStrMem base used then (base, base :: used)
  else allocUniqueNameGo base used 65536 0

private def addPendingBfGroup (key : Nat × Nat) (bf : PendingBitfield) :
    List ((Nat × Nat) × Array PendingBitfield) → List ((Nat × Nat) × Array PendingBitfield)
  | [] => [(key, #[bf])]
  | (k, grp) :: rest =>
    if k.1 == key.1 && k.2 == key.2 then (k, grp.push bf) :: rest
    else (k, grp) :: addPendingBfGroup key bf rest

private def groupPendingBfs (bfs : Array PendingBitfield) :
    Nat → Nat → List ((Nat × Nat) × Array PendingBitfield) →
    List ((Nat × Nat) × Array PendingBitfield)
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if h : i < bfs.size then
      let bf := bfs[i]
      groupPendingBfs bfs rem (i + 1) (addPendingBfGroup (bf.absUnitOff, bf.unitBytes) bf acc)
    else acc

private def anyRawSlotOverlaps (uOff uBytes : Nat) : List RawSlot → Bool
  | [] => false
  | rs :: rest =>
    (rs.off < uOff + uBytes && uOff < rs.off + rs.bytes) || anyRawSlotOverlaps uOff uBytes rest

private def bfClusterSpan (uOff : Nat) (grp : Array PendingBitfield) :
    Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, minB, maxB => (minB, maxB)
  | rem + 1, i, minB, maxB =>
    if h : i < grp.size then
      let bf := grp[i]
      let b0 := uOff + bf.localBitOff / 8
      let b1 := uOff + (bf.localBitOff + bf.width + 7) / 8
      let minB' := if b0 < minB then b0 else minB
      let maxB' := if b1 > maxB then b1 else maxB
      bfClusterSpan uOff grp rem (i + 1) minB' maxB'
    else (minB, maxB)

private def emitBfGroupSpecs (slotName : String) (slotBytes trimBits : Nat)
    (grp : Array PendingBitfield) :
    Nat → Nat → Array BitfieldSpec → Except String (Array BitfieldSpec)
  | 0, _, acc => .ok acc
  | rem + 1, i, acc =>
    if h : i < grp.size then
      let bf := grp[i]
      if bf.localBitOff < trimBits || (bf.localBitOff - trimBits) + bf.width > 8 * slotBytes then
        .error ("bitfield '" ++ bf.fieldName ++ "' straddles trimmed storage unit")
      else
        let spec : BitfieldSpec := {
          fieldName := bf.fieldName, slotName, slotBytes
          bitOff := bf.localBitOff - trimBits, width := bf.width
        }
        emitBfGroupSpecs slotName slotBytes trimBits grp rem (i + 1) (acc.push spec)
    else .ok acc

private def materializeBfGroups (rawSlots : List RawSlot) :
    List ((Nat × Nat) × Array PendingBitfield) → List String → List RawSlot →
    Array BitfieldSpec → Except String (List RawSlot × Array BitfieldSpec)
  | [], _, extraSlots, bfSpecs => .ok (rawSlots ++ extraSlots, bfSpecs)
  | ((uOff, uBytes), grp) :: rest, usedNames, extraSlots, bfSpecs =>
    let spanRes : Except String (Nat × Nat) :=
      if !anyRawSlotOverlaps uOff uBytes rawSlots then
        .ok (uOff, uBytes)
      else
        let (minByte, maxByte) := bfClusterSpan uOff grp grp.size 0 (uOff + uBytes) uOff
        if maxByte ≤ minByte then .error "internal error: empty bitfield cluster span"
        else .ok (minByte, maxByte - minByte)
    match spanRes with
    | .error err => .error err
    | .ok (slotStart, slotBytes) =>
      let (slotName, usedNames') := allocBfName slotStart usedNames
      let newSlot : RawSlot := {
        name := slotName, off := slotStart, bytes := slotBytes
        kind := .data (.scalar (8 * slotBytes))
      }
      let trimBits := 8 * (slotStart - uOff)
      match emitBfGroupSpecs slotName slotBytes trimBits grp grp.size 0 bfSpecs with
      | .error err => .error err
      | .ok bfSpecs' =>
        materializeBfGroups rawSlots rest usedNames' (extraSlots ++ [newSlot]) bfSpecs'

/-- Group pending bitfields into non-overlapping storage-unit slots (trimming the storage unit's
byte span only when a narrow regular field packs into trailing bytes of the same C unit). -/
private def materializeBitfieldUnits (rawSlots : List RawSlot)
    (pendingBfs : Array PendingBitfield) (usedNames0 : List String) :
    Except String (List RawSlot × Array BitfieldSpec) :=
  if pendingBfs.isEmpty then .ok (rawSlots, #[])
  else
    let groups := groupPendingBfs pendingBfs pendingBfs.size 0 []
    materializeBfGroups rawSlots groups usedNames0 [] #[]

private def collectStructFieldList (env : LayoutEnv) (tbl : RawStructTable)
    (pfx : String) (baseOff : Nat) (locList : List (String × FieldLoc))
    (recurse : String → Nat → List FieldDecl → AggregateLayout →
      Except String
        (List RawSlot × Array PendingBitfield × Array OverlaySpec × Array OverlaySubSlice)) :
    List FieldDecl → List RawSlot → Array PendingBitfield → Array OverlaySpec →
    Array OverlaySubSlice →
    Except String
      (List RawSlot × Array PendingBitfield × Array OverlaySpec × Array OverlaySubSlice)
  | [], outSlots, outBfs, outOvs, outSs => .ok (outSlots, outBfs, outOvs, outSs)
  | f :: rest, outSlots, outBfs, outOvs, outSs =>
    if f.bitWidth.isSome && f.name.isNone then
      collectStructFieldList env tbl pfx baseOff locList recurse rest outSlots outBfs outOvs outSs
    else
      match f.name with
      | none => .error "unsupported anonymous field"
      | some nm =>
        let full := if pfx.isEmpty then nm else pfx ++ "_" ++ nm
        match assocStrGet? nm locList with
        | none => .error ("internal error: missing layout for '" ++ full ++ "'")
        | some (.bitfield unitOff unitBytes localBitOff width _) =>
          let outBfs' :=
            if width > 0 then
              outBfs.push {
                fieldName := full, absUnitOff := baseOff + unitOff
                unitBytes, localBitOff, width
              }
            else outBfs
          collectStructFieldList env tbl pfx baseOff locList recurse
            rest outSlots outBfs' outOvs outSs
        | some (.regular off _ sz) =>
          let absOff := baseOff + off
          match resolveNamedAgg? env tbl 64 f.ty with
          | some canon =>
            if sz == 0 then .error ("zero-size field '" ++ full ++ "'")
            else
              let outSlots' := outSlots ++ [⟨full, absOff, sz, .data (.nested canon)⟩]
              collectStructFieldList env tbl pfx baseOff locList recurse
                rest outSlots' outBfs outOvs outSs
          | none =>
            match resolveType env f.ty with
            | .error err => .error err
            | .ok (.array _ none) =>
              collectStructFieldList env tbl pfx baseOff locList recurse
                rest outSlots outBfs outOvs outSs
            | .ok (.anonAggregate false subFlds) =>
              match layoutAggregate env false subFlds with
              | .error err => .error err
              | .ok subLay =>
                match recurse full absOff subFlds subLay with
                | .error err => .error err
                | .ok (sSlots, sBfs, sOvs, sSs) =>
                  let outSs' := mergeSubSlices sSs sSs.size 0 outSs
                  collectStructFieldList env tbl pfx baseOff locList recurse rest
                    (outSlots ++ sSlots) (outBfs ++ sBfs) (outOvs ++ sOvs) outSs'
            | .ok (.anonAggregate true subFlds) =>
              if sz == 0 then .error ("zero-size union field '" ++ full ++ "'")
              else
                match layoutAggregate env true subFlds with
                | .error err => .error err
                | .ok subLay =>
                  match collectUnionOverlaysGo env tbl full absOff sz 65536
                      full 0 subFlds subLay with
                  | .error err => .error err
                  | .ok (uOvs, uSs) =>
                    let outSlots' := outSlots ++ [⟨full, absOff, sz, .data (.scalar (8 * sz))⟩]
                    let outSs' := mergeSubSlices uSs uSs.size 0 outSs
                    collectStructFieldList env tbl pfx baseOff locList recurse rest
                      outSlots' outBfs (outOvs ++ uOvs) outSs'
            | .ok _ =>
              match buildTypeCodecGo env tbl full 65536 f.ty with
              | .error err => .error err
              | .ok (codec, cBytes) =>
                if cBytes != sz then
                  .error ("internal error: field '" ++ full ++ "' size mismatch (" ++
                    toString cBytes ++ " vs " ++ toString sz ++ ")")
                else
                  let outSlots' := outSlots ++ [⟨full, absOff, sz, .data codec⟩]
                  collectStructFieldList env tbl pfx baseOff locList recurse
                    rest outSlots' outBfs outOvs outSs

private def collectStructFieldsGo (env : LayoutEnv) (tbl : RawStructTable) :
    Nat → String → Nat → List FieldDecl → AggregateLayout →
    Except String
      (List RawSlot × Array PendingBitfield × Array OverlaySpec × Array OverlaySubSlice)
  | 0, _, _, _, _ => .error "struct nesting depth exceeded"
  | fuel + 1, pfx, baseOff, rawFlds, curLay =>
    collectStructFieldList env tbl pfx baseOff curLay.fields
      (collectStructFieldsGo env tbl fuel) rawFlds [] #[] #[] #[]

private def addRawSlotNames : List RawSlot → List String → List String
  | [], acc => acc
  | rs :: rest, acc => addRawSlotNames rest (rs.name :: acc)

private def addPendingBfNames (arr : Array PendingBitfield) :
    Nat → Nat → List String → List String
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if h : i < arr.size then addPendingBfNames arr rem (i + 1) (arr[i].fieldName :: acc)
    else acc

private def addOverlayNames (arr : Array OverlaySpec) :
    Nat → Nat → List String → List String
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if h : i < arr.size then addOverlayNames arr rem (i + 1) (arr[i].memberName :: acc)
    else acc

private def addBfSpecNames (arr : Array BitfieldSpec) :
    Nat → Nat → List String → List String
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if h : i < arr.size then addBfSpecNames arr rem (i + 1) (arr[i].fieldName :: acc)
    else acc

/-- Collect struct slots, bitfield descriptors, and inline-union overlay descriptors. -/
private def collectStructFields? (env : LayoutEnv) (tbl : RawStructTable)
    (fields : List FieldDecl) (lay : AggregateLayout) :
    Except String
      (List RawSlot × Array BitfieldSpec × Array OverlaySpec × Array OverlaySubSlice) :=
  match collectStructFieldsGo env tbl 64 "" 0 fields lay with
  | .error err => .error err
  | .ok (rawSlots, pendingBfs, overlays, subSlices) =>
    let used0 := addRawSlotNames rawSlots []
    let used1 := addPendingBfNames pendingBfs pendingBfs.size 0 used0
    let used2 := addOverlayNames overlays overlays.size 0 used1
    match materializeBitfieldUnits rawSlots pendingBfs used2 with
    | .error err => .error err
    | .ok (allSlots, bfSpecs) => .ok (allSlots, bfSpecs, overlays, subSlices)

private def nextPadNameGo (used : List String) : Nat → Nat → String × Nat
  | 0, k => ("_pad" ++ toString k, k + 1)
  | fuel + 1, k =>
    let cand := "_pad" ++ toString k
    if listStrMem cand used then nextPadNameGo used fuel (k + 1)
    else (cand, k + 1)

private def addSortedNames (arr : Array RawSlot) : Nat → Nat → List String → List String
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if h : i < arr.size then addSortedNames arr rem (i + 1) (arr[i].name :: acc)
    else acc

private def tileSlotsGo (structName : String) (usedNames : List String) (sorted : Array RawSlot) :
    Nat → Nat → Nat → Nat → Array Slot → Except String (Nat × Nat × Array Slot)
  | 0, _, curOff, padIdx, slots => .ok (curOff, padIdx, slots)
  | rem + 1, i, curOff, padIdx, slots =>
    if h : i < sorted.size then
      let f := sorted[i]
      if f.bytes == 0 then
        .error ("zero-size field '" ++ f.name ++ "' in struct '" ++ structName ++ "'")
      else
        let badScalar :=
          match f.kind with
          | .data (.scalar bits) => if bits != 8 * f.bytes then some bits else none
          | _ => none
        match badScalar with
        | some bits =>
          .error ("unsupported field bit width " ++ toString bits ++ " for '" ++ f.name ++
            "' in struct '" ++ structName ++ "'")
        | none =>
          if f.off < curOff then
            .error ("overlapping fields in struct '" ++ structName ++ "' at offset " ++
              toString f.off ++ " < " ++ toString curOff)
          else
            let (padIdx', slots1) :=
              if f.off > curOff then
                let gap := f.off - curOff
                let (pName, nextIdx) := nextPadNameGo usedNames 65536 padIdx
                (nextIdx, slots.push {
                  name := pName, off := curOff, bytes := gap, kind := .pad (8 * gap)
                })
              else (padIdx, slots)
            let slots2 := slots1.push {
              name := f.name, off := f.off, bytes := f.bytes, kind := f.kind
            }
            tileSlotsGo structName usedNames sorted rem (i + 1) (f.off + f.bytes) padIdx' slots2
    else .ok (curOff, padIdx, slots)

private def checkSlotsContig (structName : String) (slots : Array Slot) :
    Nat → Nat → Nat → List String → Except String Nat
  | 0, _, checkOff, _ => .ok checkOff
  | rem + 1, i, checkOff, seen =>
    if h : i < slots.size then
      let sl := slots[i]
      if sl.off != checkOff || sl.bytes == 0 then
        .error ("internal error: non-contiguous slot '" ++ sl.name ++ "' in struct '" ++
          structName ++ "'")
      else if listStrMem sl.name seen then
        .error ("duplicate field/slot name '" ++ sl.name ++ "' in struct '" ++ structName ++ "'")
      else
        checkSlotsContig structName slots rem (i + 1) (checkOff + sl.bytes) (sl.name :: seen)
    else .ok checkOff

private def insertRawSlot (x : RawSlot) : List RawSlot → List RawSlot
  | [] => [x]
  | y :: ys => if x.off < y.off then x :: y :: ys else y :: insertRawSlot x ys

private def sortRawSlots : List RawSlot → List RawSlot → List RawSlot
  | [], acc => acc
  | x :: xs, acc => sortRawSlots xs (insertRawSlot x acc)

/-- Sort fields by offset, verify non-overlap, and tile `[0, totalSize)` contiguously with
collision-free `_pad<k>` slots for alignment gaps and trailing padding. -/
private def buildSlots? (structName : String) (totalSize : Nat)
    (reservedNames : List String) (fs : List RawSlot) :
    Except String (Array Slot) :=
  if totalSize == 0 then
    .error ("struct '" ++ structName ++ "' has size 0")
  else
    let sorted := (sortRawSlots fs []).toArray
    let usedNames := addSortedNames sorted sorted.size 0 reservedNames
    match tileSlotsGo structName usedNames sorted sorted.size 0 0 0 #[] with
    | .error err => .error err
    | .ok (curOff, padIdx, slots1) =>
      if curOff > totalSize then
        .error ("fields exceed struct '" ++ structName ++ "' size (" ++ toString curOff ++
          " > " ++ toString totalSize ++ ")")
      else
        let slots :=
          if curOff < totalSize then
            let gap := totalSize - curOff
            let (pName, _) := nextPadNameGo usedNames 65536 padIdx
            slots1.push { name := pName, off := curOff, bytes := gap, kind := .pad (8 * gap) }
          else slots1
        if slots.isEmpty then
          .error ("struct '" ++ structName ++ "' produced 0 slots")
        else
          match checkSlotsContig structName slots slots.size 0 0 [] with
          | .error err => .error err
          | .ok checkOff =>
            if checkOff != totalSize then
              .error ("internal error: slots cover " ++ toString checkOff ++
                " bytes, expected " ++ toString totalSize ++ " in '" ++ structName ++ "'")
            else .ok slots

/-- Laid-out struct or union ready for topological sorting and emission. -/
public structure StructSpec where
  name : String
  isUnion : Bool
  totalSize : Nat
  slots : Array Slot
  bitfields : Array BitfieldSpec
  overlays : Array OverlaySpec
  overlaySubSlices : Array OverlaySubSlice
  deps : Array String

public instance instInhabitedStructSpec : Inhabited StructSpec :=
  ⟨{ name := "", isUnion := false, totalSize := 0, slots := #[], bitfields := #[],
     overlays := #[], overlaySubSlices := #[], deps := #[] }⟩

private def fieldDeclNames : List FieldDecl → List String → List String
  | [], acc => acc
  | f :: rest, acc =>
    match f.name with
    | some nm => fieldDeclNames rest (nm :: acc)
    | none => fieldDeclNames rest acc

private def pickBackingNameGo (used : List String) : Nat → Nat → String
  | 0, k => "_bytes" ++ toString k
  | fuel + 1, k =>
    let cand := "_bytes" ++ toString k
    if listStrMem cand used then pickBackingNameGo used fuel (k + 1) else cand

private def collectOverlayDeps (ovs : Array OverlaySpec) :
    Nat → Nat → Array String → Array String
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if h : i < ovs.size then
      let acc' :=
        match ovs[i].kind with
        | .codecPrefix codec _ => codec.collectDeps acc
        | _ => acc
      collectOverlayDeps ovs rem (i + 1) acc'
    else acc

private def collectSlotDeps (slots : Array Slot) :
    Nat → Nat → Array String → Array String
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if h : i < slots.size then
      let acc' :=
        match slots[i].kind with
        | .data codec => codec.collectDeps acc
        | .pad _ => acc
      collectSlotDeps slots rem (i + 1) acc'
    else acc

/-- Build a complete `StructSpec` for a named struct or union `S`. -/
public def buildStructSpec? (env : LayoutEnv) (tbl : RawStructTable) (S : String) :
    Except String StructSpec :=
  match hmLayGet? tbl.layouts S with
  | none => .error ("struct '" ++ S ++ "' not found")
  | some lay =>
    let rawFlds := hmFldsGetD tbl.rawFields S
    if lay.size == 0 then
      .error ("struct '" ++ S ++ "' has size 0")
    else if lay.isUnion then
      let memberNames := fieldDeclNames rawFlds []
      let backingName :=
        if !listStrMem "_bytes" memberNames then "_bytes"
        else pickBackingNameGo memberNames 65536 0
      let slot : Slot := {
        name := backingName, off := 0, bytes := lay.size
        kind := .data (.scalar (8 * lay.size))
      }
      match collectUnionOverlaysGo env tbl backingName 0 lay.size 65536 "" 0 rawFlds lay with
      | .error err => .error err
      | .ok (overlays, subSlices) =>
        let deps := collectOverlayDeps overlays overlays.size 0 #[]
        .ok {
          name := S, isUnion := true, totalSize := lay.size, slots := #[slot]
          bitfields := #[], overlays, overlaySubSlices := subSlices, deps
        }
    else
      match collectStructFields? env tbl rawFlds lay with
      | .error err => .error err
      | .ok (rawSlots, bfSpecs, overlays, subSlices) =>
        let reserved := addOverlayNames overlays overlays.size 0
          (addBfSpecNames bfSpecs bfSpecs.size 0 [])
        match buildSlots? S lay.size reserved rawSlots with
        | .error err => .error err
        | .ok slots =>
          let deps := collectOverlayDeps overlays overlays.size 0
            (collectSlotDeps slots slots.size 0 #[])
          .ok {
            name := S, isUnion := false, totalSize := lay.size, slots
            bitfields := bfSpecs, overlays, overlaySubSlices := subSlices, deps
          }

end

end LeanQbe.T.Frontend.C0
