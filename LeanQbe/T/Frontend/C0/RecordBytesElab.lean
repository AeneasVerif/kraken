module

public import LeanQbe.T.Frontend.C0.Parser
public import LeanQbe.T.Frontend.C0.Layout
public import LeanQbe.T.Frontend.C0.Elab
public import LeanQbe.T.Frontend.C0.LayoutElab
public import LeanQbe.T.Logic.FrameCalc.Std.Bytes
public meta import LeanQbe.T.Frontend.C0.Parser
public meta import LeanQbe.T.Frontend.C0.Layout
public meta import LeanQbe.T.Frontend.C0.Elab
public meta import LeanQbe.T.Frontend.C0.LayoutElab
public meta import LeanQbe.T.Logic.FrameCalc.Std.Bytes
public meta import Lean.Elab.Command

/-!
# `c0_record_bytes!`: C0 struct-to-bytes views and `@[fc_bytes]` lemmas

Generates for each supported non-union C0 `struct S` (see `docs/framecalc_guide.md` for usage
patterns, cross-module header sharing, and hybrid legacy migration):
* `structure S` with `BitVec (8 * sizeof f)` scalar fields, structural nested fields `f : Sub` for
  named embedded non-union structs (flattening only truly anonymous inline `struct { ... }`), plus
  explicit `_pad<k> : BitVec _ := 0` slots tiling every alignment gap and trailing padding byte;
* `S.sizeof : Nat`, canonical `@[reducible]` `S.At (s : S) (a : BitVec 64) : Mem 64` (`Eq (s.At a)`
  is defEq to `bytes a (S.toBytes s)`), `S.toBytes : S → List UInt8` (balanced binary tree of
  `Int.toBytes` / `Sub.toBytes`), `S.fromBytes : List UInt8 → S`, and 2-arg `S.set_<path>` setters;
* Direct kernel-checked proof terms (depth `≤ ⌈log₂ N⌉` for direct fields, O(1) for nested paths):
  - `[grind hom] S.toBytes_length`
  - `@[fc_bytes] S.slice_<path>` and `@[fc_bytes] S.set_<path>_toBytes` for every direct field,
    whole nested struct, and recursive sub-path (rewriting to native `{ s with ... }` for small
    structs with `≤ 8` slots and compact 2-arg `S.set_<path>` for large structs with `> 8` slots;
    plus `whole_<f>` / `toBytes_eq` for 1-field unpadded structs)
  - `S.fromBytes_toBytes`, `S.toBytes_fromBytes`, `S.toBytes_inj`, `S.of_region`, and
    `S.of_region_frame`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0

open Lean Elab Command Meta

/-- Kind of a contiguous byte slot in a laid-out struct. -/
meta inductive SlotKind where
  | scalar (bits : Nat)
  | pad (bits : Nat)
  | nested (subName : String)
  deriving Repr, Inhabited

/-- A contiguous byte slot in a laid-out struct (scalar field, nested struct, or padding). -/
meta structure Slot where
  name : String
  off : Nat
  bytes : Nat
  kind : SlotKind
  deriving Repr, Inhabited

meta def Slot.isPad : Slot → Bool
  | { kind := .pad _, .. } => true
  | _ => false

/-- Balanced binary tree over contiguous struct slots (`depth ≤ ⌈log₂ N⌉`). -/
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

/-- Raw struct table extracted from `tu.decls` preserving named struct/typedef identities before
`resolveType` erases anonymous typedefs. -/
meta structure RawStructTable where
  order : Array String := #[]
  rawFields : Std.HashMap String (List FieldDecl) := {}
  layouts : Std.HashMap String AggregateLayout := {}
  tagToCanon : Std.HashMap String String := {}
  typedefToCanon : Std.HashMap String String := {}
  unions : Std.HashSet String := {}

/-- Collect named non-union structs, their raw `FieldDecl`s, canonical name maps, and union names
from a parsed translation unit. -/
meta def collectRawStructs (tu : TranslationUnit) (env : LayoutEnv) :
    Except String RawStructTable := do
  let mut tbl : RawStructTable := {}
  let mut tagFields : Std.HashMap String (List FieldDecl) := {}
  -- Pass 1: pre-populate tag field lists so forward typedefs see the real definition.
  for d in tu.decls do
    if let .structDef sd := d then
      if !sd.isUnion then
        tagFields := tagFields.insert sd.name sd.fields
  -- Pass 2: collect canonical struct/typedef entries and aliases.
  for d in tu.decls do
    match d with
    | .structDef sd =>
      if sd.isUnion then
        tbl := { tbl with unions := tbl.unions.insert sd.name }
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
      | .anonAggregate false fields =>
        let lay ← layoutAggregate env false fields
        let order := if tbl.layouts.contains nm then tbl.order else tbl.order.push nm
        tbl := { tbl with
          order
          rawFields := tbl.rawFields.insert nm fields
          layouts := tbl.layouts.insert nm lay
          typedefToCanon := tbl.typedefToCanon.insert nm nm
        }
      | .anonAggregate true _ | .unionRef _ =>
        tbl := { tbl with unions := tbl.unions.insert nm }
      | .structRef tag =>
        if let some lay := env.structs.get? tag then
          match tbl.tagToCanon.get? tag with
          | some prev =>
            if prev != tag || tbl.typedefToCanon.contains prev then
              tbl := { tbl with typedefToCanon := tbl.typedefToCanon.insert nm prev }
            else
              let flds := tagFields.getD tag []
              let order := (tbl.order.filter (· != tag)).push nm
              tbl := { tbl with
                order
                rawFields := tbl.rawFields.insert nm flds
                layouts := tbl.layouts.insert nm lay
                tagToCanon := tbl.tagToCanon.insert tag nm
                typedefToCanon := tbl.typedefToCanon.insert nm nm
              }
          | none =>
            let flds := tagFields.getD tag []
            let order := (tbl.order.filter (· != tag)).push nm
            tbl := { tbl with
              order
              rawFields := tbl.rawFields.insert nm flds
              layouts := tbl.layouts.insert nm lay
              tagToCanon := tbl.tagToCanon.insert tag nm
              typedefToCanon := tbl.typedefToCanon.insert nm nm
            }
      | .typedefRef target =>
        if tbl.unions.contains target then
          tbl := { tbl with unions := tbl.unions.insert nm }
        else if let some canon := tbl.typedefToCanon.get? target then
          tbl := { tbl with typedefToCanon := tbl.typedefToCanon.insert nm canon }
        else
          match resolveType env ty with
          | .ok (.anonAggregate true _) | .ok (.unionRef _) =>
            tbl := { tbl with unions := tbl.unions.insert nm }
          | _ => pure ()
      | _ =>
        match resolveType env ty with
        | .ok (.anonAggregate true _) | .ok (.unionRef _) =>
          tbl := { tbl with unions := tbl.unions.insert nm }
        | _ => pure ()
    | _ => pure ()
  return tbl

/-- Pre-padding struct field (scalar or named nested struct). -/
meta structure RawSlot where
  name : String
  off : Nat
  bytes : Nat
  kind : SlotKind

/-- Strict field collector preserving named nested structs and flattening only truly anonymous
inline `struct { ... }` fields. Rejects unions, floats, bitfields, and arrays. -/
meta def collectStructFields? (env : LayoutEnv) (tbl : RawStructTable)
    (fields : List FieldDecl) (lay : AggregateLayout) : Except String (List RawSlot) :=
  go 64 "" 0 fields lay
where
  resolveNamed? (fuel : Nat) (ty : C0Type) : Option String :=
    match fuel, ty with
    | 0, _ => none
    | _, .structRef tag => tbl.tagToCanon.get? tag
    | fuel + 1, .typedefRef nm =>
      match tbl.typedefToCanon.get? nm with
      | some canon => some canon
      | none =>
        match env.typedefs.get? nm with
        | some ty' => resolveNamed? fuel ty'
        | none => none
    | _, _ => none
  go : Nat → String → Nat → List FieldDecl → AggregateLayout → Except String (List RawSlot)
    | 0, _, _, _, _ => throw "struct nesting depth exceeded"
    | fuel + 1, pfx, baseOff, rawFlds, lay => do
      if lay.isUnion then throw "unsupported union aggregate"
      let mut locMap : Std.HashMap String FieldLoc := {}
      for (nm, loc) in lay.fields do
        locMap := locMap.insert nm loc
      let mut out : List RawSlot := []
      for f in rawFlds do
        if f.bitWidth.isSome then
          let nm := f.name.getD "<anon>"
          let full := if pfx.isEmpty then nm else s!"{pfx}_{nm}"
          throw s!"unsupported bitfield '{full}'"
        let some nm := f.name | throw "unsupported anonymous field"
        let full := if pfx.isEmpty then nm else s!"{pfx}_{nm}"
        let some loc := locMap.get? nm | throw s!"internal error: missing layout for '{full}'"
        match loc with
        | .bitfield .. => throw s!"unsupported bitfield '{full}'"
        | .regular off _ sz =>
          let absOff := baseOff + off
          if let some canon := resolveNamed? 64 f.ty then
            out := out ++ [⟨full, absOff, sz, .nested canon⟩]
          else
            match scalarBits env f.ty with
            | some b =>
              out := out ++ [⟨full, absOff, b / 8, .scalar b⟩]
            | none =>
              match ← resolveType env f.ty with
              | .bool =>
                out := out ++ [⟨full, absOff, 1, .scalar 8⟩]
              | .anonAggregate false subFlds =>
                let subLay ← layoutAggregate env false subFlds
                out := out ++ (← go fuel full absOff subFlds subLay)
              | .anonAggregate true _ =>
                throw s!"unsupported union field '{full}'"
              | .unionRef tag =>
                throw s!"unsupported union field '{full}' (union '{tag}')"
              | .structRef tag =>
                throw s!"incomplete or unknown struct '{tag}' for field '{full}'"
              | .array _ _ =>
                throw s!"unsupported array field '{full}'"
              | .f64 =>
                throw s!"unsupported float field '{full}'"
              | other =>
                throw s!"unsupported field '{full}' of type {repr other}"
      return out

/-- Sort fields by offset, verify non-overlap, and tile `[0, totalSize)` contiguously with
collision-free `_pad<k>` slots for alignment gaps and trailing padding. -/
meta def buildSlots? (structName : String) (totalSize : Nat) (fs : List RawSlot) :
    Except String (Array Slot) := do
  if totalSize == 0 then
    throw s!"struct '{structName}' has size 0"
  let sorted := fs.toArray.qsort (fun a b => a.off < b.off)
  let mut usedNames : Std.HashSet String := {}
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
    match f.kind with
    | .scalar bits =>
      if bits != 8 * f.bytes then
        throw s!"unsupported field bit width {bits} for '{f.name}' in struct '{structName}'"
    | _ => pure ()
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

/-- Laid-out struct ready for topological sorting and emission. -/
meta structure StructSpec where
  name : String
  totalSize : Nat
  slots : Array Slot
  deps : Array String
  deriving Inhabited

meta def buildStructSpec? (env : LayoutEnv) (tbl : RawStructTable) (S : String) :
    Except String StructSpec := do
  let some lay := tbl.layouts.get? S | throw s!"struct '{S}' not found"
  let rawFlds := tbl.rawFields.getD S []
  let fs ← collectStructFields? env tbl rawFlds lay
  let slots ← buildSlots? S lay.size fs
  let mut deps : Array String := #[]
  for sl in slots do
    if let .nested sub := sl.kind then
      if !deps.contains sub then deps := deps.push sub
  return { name := S, totalSize := lay.size, slots, deps }

private meta def q (s : String) : String := s!"«{s}»"

private meta def elabRecordCmd (src : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command src "<c0_record_bytes!>" with
  | .ok stx => elabCommand stx
  | .error err => throwError "c0_record_bytes!: generated code does not parse: {err}\n{src}"

/-- Pre-cached `Lean.Expr` constants and instances for fast O(1) proof-term construction. -/
private meta structure ProofCtx where
  u8Ty : Lean.Expr
  listU8Ty : Lean.Expr
  natTy : Lean.Expr
  boolTy : Lean.Expr
  instAppendU8 : Lean.Expr
  instAddNat : Lean.Expr
  instSubNat : Lean.Expr
  instLENat : Lean.Expr
  bvToIntC : Lean.Expr
  intToBytesC : Lean.Expr
  intOfBytesC : Lean.Expr
  bvOfIntC : Lean.Expr
  listTakeC : Lean.Expr
  listDropC : Lean.Expr
  listLenC : Lean.Expr

private meta def mkProofCtx : MetaM ProofCtx := do
  let u8Ty := mkConst ``UInt8
  let listU8Ty := mkApp (mkConst ``List [.zero]) u8Ty
  let natTy := mkConst ``Nat
  let boolTy := mkConst ``Bool
  let dummyL ← mkFreshExprMVar listU8Ty
  let dummyN ← mkFreshExprMVar natTy
  let appE ← mkAppM ``HAppend.hAppend #[dummyL, dummyL]
  let addE ← mkAppM ``HAdd.hAdd #[dummyN, dummyN]
  let subE ← mkAppM ``HSub.hSub #[dummyN, dummyN]
  let leE ← mkAppM ``LE.le #[dummyN, dummyN]
  return {
    u8Ty, listU8Ty, natTy, boolTy
    instAppendU8 := appE.getArg! 3
    instAddNat := addE.getArg! 3
    instSubNat := subE.getArg! 3
    instLENat := leE.getArg! 1
    bvToIntC := mkConst ``BitVec.toInt
    intToBytesC := mkConst ``Int.toBytes
    intOfBytesC := mkConst ``Int.ofBytes
    bvOfIntC := mkConst ``BitVec.ofInt
    listTakeC := mkApp (mkConst ``List.take [.zero]) u8Ty
    listDropC := mkApp (mkConst ``List.drop [.zero]) u8Ty
    listLenC := mkApp (mkConst ``List.length [.zero]) u8Ty
  }

namespace ProofCtx

private meta def mkAppend (c : ProofCtx) (a b : Lean.Expr) : Lean.Expr :=
  mkApp6 (mkConst ``HAppend.hAppend [.zero, .zero, .zero])
    c.listU8Ty c.listU8Ty c.listU8Ty c.instAppendU8 a b

private meta def mkAdd (c : ProofCtx) (a b : Lean.Expr) : Lean.Expr :=
  mkApp6 (mkConst ``HAdd.hAdd [.zero, .zero, .zero])
    c.natTy c.natTy c.natTy c.instAddNat a b

private meta def mkSub (c : ProofCtx) (a b : Lean.Expr) : Lean.Expr :=
  mkApp6 (mkConst ``HSub.hSub [.zero, .zero, .zero])
    c.natTy c.natTy c.natTy c.instSubNat a b

private meta def mkLE (c : ProofCtx) (a b : Lean.Expr) : Lean.Expr :=
  mkApp4 (mkConst ``LE.le [.zero]) c.natTy c.instLENat a b

private meta def mkTake (c : ProofCtx) (n l : Lean.Expr) : Lean.Expr :=
  mkApp2 c.listTakeC n l

private meta def mkDrop (c : ProofCtx) (n l : Lean.Expr) : Lean.Expr :=
  mkApp2 c.listDropC n l

private meta def mkLen (c : ProofCtx) (l : Lean.Expr) : Lean.Expr :=
  mkApp c.listLenC l

private meta def mkEqNat (c : ProofCtx) (a b : Lean.Expr) : Lean.Expr :=
  mkApp3 (mkConst ``Eq [.one]) c.natTy a b

private meta def mkEqList (c : ProofCtx) (a b : Lean.Expr) : Lean.Expr :=
  mkApp3 (mkConst ``Eq [.one]) c.listU8Ty a b

private meta def mkNatRefl (c : ProofCtx) (a : Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``Eq.refl [.one]) c.natTy a

private meta def mkTrans (_ : ProofCtx) (u : Level) (α a b c_e h1 h2 : Lean.Expr) : Lean.Expr :=
  mkApp6 (mkConst ``Eq.trans [u]) α a b c_e h1 h2

private meta def mkSymm (_ : ProofCtx) (u : Level) (α a b h : Lean.Expr) : Lean.Expr :=
  mkApp4 (mkConst ``Eq.symm [u]) α a b h

private meta def mkCongrArg (_ : ProofCtx) (u v : Level) (α β a1 a2 f h : Lean.Expr) :
    Lean.Expr :=
  mkApp6 (mkConst ``congrArg [u, v]) α β a1 a2 f h

private meta def mkNatLeProof (c : ProofCtx) (a b : Lean.Expr) : Lean.Expr :=
  let prop := c.mkLE a b
  let dec := mkApp2 (mkConst ``Nat.decLe) a b
  let eqRefl := mkApp2 (mkConst ``Eq.refl [.one]) c.boolTy (mkConst ``Bool.true)
  mkApp3 (mkConst ``of_decide_eq_true) prop dec eqRefl

/-- Rewrite `lhs ≤ rhs` using `h : rhs = rhs'` given a proof of `lhs ≤ rhs'`. -/
private meta def mkLeRightRw (c : ProofCtx) (lhs rhs rhs' hEq hLe : Lean.Expr) : Lean.Expr :=
  let p := mkLambda `n .default c.natTy (c.mkLE lhs (mkBVar 0))
  let hPropEq := mkApp6 (mkConst ``congrArg [.one, .one])
    c.natTy (mkSort .zero) rhs rhs' p hEq
  mkApp4 (mkConst ``Eq.mpr [.zero]) (c.mkLE lhs rhs) (c.mkLE lhs rhs') hPropEq hLe

/-- Rewrite `lhs ≤ rhs` using `h : lhs = lhs'` given a proof of `lhs' ≤ rhs`. -/
private meta def mkLeLeftRw (c : ProofCtx) (lhs lhs' rhs hEq hLe : Lean.Expr) : Lean.Expr :=
  let p := mkLambda `n .default c.natTy (c.mkLE (mkBVar 0) rhs)
  let hPropEq := mkApp6 (mkConst ``congrArg [.one, .one])
    c.natTy (mkSort .zero) lhs lhs' p hEq
  mkApp4 (mkConst ``Eq.mpr [.zero]) (c.mkLE lhs rhs) (c.mkLE lhs' rhs) hPropEq hLe

end ProofCtx

/-- Threshold on slot count at or below which `@[fc_bytes] S.set_<path>_toBytes` rewrites directly
to native `{ s with ... }` (`S.mk ...`) instead of the compact 2-arg `S.set_<path>` setter. -/
private meta def smallStructMaxSlots : Nat := 8

/-- One accessible field or recursive nested sub-path of an emitted struct `S`. -/
private meta structure SubPathInfo where
  pathName : String
  relOff : Nat
  bytes : Nat
  fieldTy : Lean.Expr
  isWhole : Bool
  sliceThm : Name
  setDef : Name
  setToBytesThm : Name
  mkProj : Lean.Expr → Lean.Expr
  mkSetExpr : Lean.Expr → Lean.Expr → Lean.Expr
  mkValBytes : ProofCtx → Lean.Expr → Lean.Expr

/-- Metadata for an already-emitted struct `S`, enabling O(1) nested-record composition. -/
private meta structure EmittedStructInfo where
  sName : Name
  totalSize : Nat
  isSingleUnpadded : Bool
  paths : Array SubPathInfo
  deriving Inhabited

private meta def mkSlotValBytes (c : ProofCtx) (emitted : Std.HashMap String EmittedStructInfo)
    (slot : Slot) (v : Lean.Expr) : Lean.Expr :=
  match slot.kind with
  | .scalar bits | .pad bits =>
    mkApp2 c.intToBytesC (mkNatLit slot.bytes) (mkApp2 c.bvToIntC (mkNatLit bits) v)
  | .nested subName =>
    mkApp (mkConst ((emitted.get! subName).sName ++ `toBytes)) v

private meta def mkSlotTy (emitted : Std.HashMap String EmittedStructInfo) (slot : Slot) :
    Lean.Expr :=
  match slot.kind with
  | .scalar bits | .pad bits => mkApp (mkConst ``BitVec) (mkNatLit bits)
  | .nested subName => mkConst (emitted.get! subName).sName

/-- Cached `Lean.Expr` and length proof for every node of a `BTree` instantiated at `s`. -/
private meta inductive BTreeInfo where
  | leaf (idx : Nat) (slot : Slot) (expr lenPf : Lean.Expr)
  | node (left right : BTreeInfo) (startOff leftBytes totalBytes : Nat) (expr lenPf : Lean.Expr)

private meta def BTreeInfo.expr : BTreeInfo → Lean.Expr
  | .leaf _ _ e _ => e
  | .node _ _ _ _ _ e _ => e

private meta def BTreeInfo.lenPf : BTreeInfo → Lean.Expr
  | .leaf _ _ _ p => p
  | .node _ _ _ _ _ _ p => p

private meta def buildBTreeInfo (c : ProofCtx) (emitted : Std.HashMap String EmittedStructInfo)
    (fieldVals : Array Lean.Expr) : BTree → BTreeInfo
  | .leaf idx slot =>
    let v := fieldVals[idx]!
    match slot.kind with
    | .scalar bits | .pad bits =>
      let vInt := mkApp2 c.bvToIntC (mkNatLit bits) v
      let e := mkApp2 c.intToBytesC (mkNatLit slot.bytes) vInt
      let pf := mkApp2 (mkConst ``Int.toBytes_length) (mkNatLit slot.bytes) vInt
      .leaf idx slot e pf
    | .nested subName =>
      let subSName := (emitted.get! subName).sName
      let e := mkApp (mkConst (subSName ++ `toBytes)) v
      let pf := mkApp (mkConst (subSName ++ `toBytes_length)) v
      .leaf idx slot e pf
  | .node l r startOff leftBytes totalBytes =>
    let li := buildBTreeInfo c emitted fieldVals l
    let ri := buildBTreeInfo c emitted fieldVals r
    let e := c.mkAppend li.expr ri.expr
    let h1 := mkApp3 (mkConst ``List.length_append [.zero]) c.u8Ty li.expr ri.expr
    let lLen := c.mkLen li.expr
    let rLen := c.mkLen ri.expr
    let lb := mkNatLit leftBytes
    let rb := mkNatLit (totalBytes - leftBytes)
    let fLeft := mkLambda `n .default c.natTy (c.mkAdd (mkBVar 0) rLen)
    let h2 := c.mkCongrArg .one .one c.natTy c.natTy lLen lb fLeft li.lenPf
    let fRight := mkLambda `n .default c.natTy (c.mkAdd lb (mkBVar 0))
    let h3 := c.mkCongrArg .one .one c.natTy c.natTy rLen rb fRight ri.lenPf
    let h23 := c.mkTrans .one c.natTy (c.mkAdd lLen rLen) (c.mkAdd lb rLen) (c.mkAdd lb rb) h2 h3
    let pf := c.mkTrans .one c.natTy (c.mkLen e) (c.mkAdd lLen rLen) (c.mkAdd lb rb) h1 h23
    .node li ri startOff leftBytes totalBytes e pf

/-- Build a kernel proof of `(tree.expr.take w = leaf)` (`isRootZero = true`) or
`((tree.expr.drop relOff).take w = leaf)` (`isRootZero = false`). -/
private meta def mkSliceProof (c : ProofCtx) (info : BTreeInfo)
    (relOff w : Nat) (isRootZero : Bool) : Lean.Expr :=
  match info with
  | .leaf _ _ e lenPf =>
    if isRootZero then
      mkApp4 (mkConst ``LeanQbe.T.FC.take_self [.zero]) c.u8Ty e (mkNatLit w) lenPf
    else
      mkApp4 (mkConst ``LeanQbe.T.FC.drop_take_self [.zero]) c.u8Ty e (mkNatLit w) lenPf
  | .node li ri _ leftBytes _ _ _ =>
    let wE := mkNatLit w
    let lbE := mkNatLit leftBytes
    if isRootZero then
      let hle := c.mkLeRightRw wE (c.mkLen li.expr) lbE li.lenPf (c.mkNatLeProof wE lbE)
      let h1 := mkApp5 (mkConst ``LeanQbe.T.FC.take_append_left [.zero])
        c.u8Ty li.expr ri.expr wE hle
      let h2 := mkSliceProof c li 0 w true
      let lhs := c.mkTake wE (c.mkAppend li.expr ri.expr)
      let mid := c.mkTake wE li.expr
      let rhs := mkLeafExprAt li 0
      c.mkTrans .one c.listU8Ty lhs mid rhs h1 h2
    else if relOff + w ≤ leftBytes then
      let offE := mkNatLit relOff
      let sumE := c.mkAdd offE wE
      let hle := c.mkLeRightRw sumE (c.mkLen li.expr) lbE li.lenPf (c.mkNatLeProof sumE lbE)
      let h1 := mkApp6 (mkConst ``LeanQbe.T.FC.drop_take_append_left [.zero])
        c.u8Ty li.expr ri.expr offE wE hle
      let h2 := mkSliceProof c li relOff w false
      let lhs := c.mkTake wE (c.mkDrop offE (c.mkAppend li.expr ri.expr))
      let mid := c.mkTake wE (c.mkDrop offE li.expr)
      let rhs := mkLeafExprAt li relOff
      c.mkTrans .one c.listU8Ty lhs mid rhs h1 h2
    else
      let offE := mkNatLit relOff
      let hle := c.mkLeLeftRw (c.mkLen li.expr) lbE offE li.lenPf (c.mkNatLeProof lbE offE)
      let h1 := mkApp6 (mkConst ``LeanQbe.T.FC.drop_take_append_right [.zero])
        c.u8Ty li.expr ri.expr offE wE hle
      let fSub := mkLambda `n .default c.natTy
        (c.mkTake wE (c.mkDrop (c.mkSub offE (mkBVar 0)) ri.expr))
      let h2 := c.mkCongrArg .one .one c.natTy c.listU8Ty (c.mkLen li.expr) lbE fSub li.lenPf
      let newOff := relOff - leftBytes
      let h3 := mkSliceProof c ri newOff w false
      let lhs := c.mkTake wE (c.mkDrop offE (c.mkAppend li.expr ri.expr))
      let m1 := c.mkTake wE (c.mkDrop (c.mkSub offE (c.mkLen li.expr)) ri.expr)
      let m2 := c.mkTake wE (c.mkDrop (c.mkSub offE lbE) ri.expr)
      let rhs := mkLeafExprAt ri newOff
      c.mkTrans .one c.listU8Ty lhs m2 rhs
        (c.mkTrans .one c.listU8Ty lhs m1 m2 h1 h2) h3
where
  mkLeafExprAt : BTreeInfo → Nat → Lean.Expr
    | .leaf _ _ e _, _ => e
    | .node li ri _ leftBytes _ _ _, rOff =>
      if rOff < leftBytes then mkLeafExprAt li rOff else mkLeafExprAt ri (rOff - leftBytes)

/-- Build a kernel proof of `vBytes ++ orig.drop w = upd` (`isRootZero = true`) or
`orig.take relOff ++ vBytes ++ orig.drop (relOff + w) = upd` (`isRootZero = false`). -/
private meta def mkSetProof (c : ProofCtx) (info : BTreeInfo)
    (relOff w : Nat) (vBytes : Lean.Expr) (isRootZero : Bool) : Lean.Expr × Lean.Expr :=
  match info with
  | .leaf _ _ e lenPf =>
    let pf :=
      if isRootZero then
        mkApp5 (mkConst ``LeanQbe.T.FC.prefix_replace_self [.zero])
          c.u8Ty e vBytes (mkNatLit w) lenPf
      else
        mkApp5 (mkConst ``LeanQbe.T.FC.replace_self [.zero])
          c.u8Ty e vBytes (mkNatLit w) lenPf
    (vBytes, pf)
  | .node li ri _ leftBytes _ _ _ =>
    let wE := mkNatLit w
    let lbE := mkNatLit leftBytes
    if isRootZero then
      let hle := c.mkLeRightRw wE (c.mkLen li.expr) lbE li.lenPf (c.mkNatLeProof wE lbE)
      let h1 := mkApp6 (mkConst ``LeanQbe.T.FC.prefix_replace_append_left [.zero])
        c.u8Ty li.expr ri.expr vBytes wE hle
      let (lUpd, h2) := mkSetProof c li 0 w vBytes true
      let lLhs := c.mkAppend vBytes (c.mkDrop wE li.expr)
      let fAppR := mkLambda `x .default c.listU8Ty (c.mkAppend (mkBVar 0) ri.expr)
      let h3 := c.mkCongrArg .one .one c.listU8Ty c.listU8Ty lLhs lUpd fAppR h2
      let lhs := c.mkAppend vBytes (c.mkDrop wE (c.mkAppend li.expr ri.expr))
      let mid := c.mkAppend lLhs ri.expr
      let rhs := c.mkAppend lUpd ri.expr
      (rhs, c.mkTrans .one c.listU8Ty lhs mid rhs h1 h3)
    else if relOff + w ≤ leftBytes then
      let offE := mkNatLit relOff
      let sumE := c.mkAdd offE wE
      let hle := c.mkLeRightRw sumE (c.mkLen li.expr) lbE li.lenPf (c.mkNatLeProof sumE lbE)
      let h1 := mkApp7 (mkConst ``LeanQbe.T.FC.replace_append_left [.zero])
        c.u8Ty li.expr ri.expr vBytes offE wE hle
      let (lUpd, h2) := mkSetProof c li relOff w vBytes false
      let lLhs := c.mkAppend (c.mkAppend (c.mkTake offE li.expr) vBytes) (c.mkDrop sumE li.expr)
      let fAppR := mkLambda `x .default c.listU8Ty (c.mkAppend (mkBVar 0) ri.expr)
      let h3 := c.mkCongrArg .one .one c.listU8Ty c.listU8Ty lLhs lUpd fAppR h2
      let origE := c.mkAppend li.expr ri.expr
      let lhs := c.mkAppend (c.mkAppend (c.mkTake offE origE) vBytes) (c.mkDrop sumE origE)
      let mid := c.mkAppend lLhs ri.expr
      let rhs := c.mkAppend lUpd ri.expr
      (rhs, c.mkTrans .one c.listU8Ty lhs mid rhs h1 h3)
    else
      let offE := mkNatLit relOff
      let sumE := c.mkAdd offE wE
      let hle := c.mkLeLeftRw (c.mkLen li.expr) lbE offE li.lenPf (c.mkNatLeProof lbE offE)
      let h1 := mkApp7 (mkConst ``LeanQbe.T.FC.replace_append_right [.zero])
        c.u8Ty li.expr ri.expr vBytes offE wE hle
      let fSub := mkLambda `n .default c.natTy (
        let d := c.mkSub offE (mkBVar 0)
        c.mkAppend li.expr
          (c.mkAppend (c.mkAppend (c.mkTake d ri.expr) vBytes) (c.mkDrop (c.mkAdd d wE) ri.expr)))
      let h2 := c.mkCongrArg .one .one c.natTy c.listU8Ty (c.mkLen li.expr) lbE fSub li.lenPf
      let newOff := relOff - leftBytes
      let (rUpd, h3) := mkSetProof c ri newOff w vBytes false
      let dLit := c.mkSub offE lbE
      let rLhs := c.mkAppend (c.mkAppend (c.mkTake dLit ri.expr) vBytes)
        (c.mkDrop (c.mkAdd dLit wE) ri.expr)
      let fAppL := mkLambda `x .default c.listU8Ty (c.mkAppend li.expr (mkBVar 0))
      let h4 := c.mkCongrArg .one .one c.listU8Ty c.listU8Ty rLhs rUpd fAppL h3
      let origE := c.mkAppend li.expr ri.expr
      let lhs := c.mkAppend (c.mkAppend (c.mkTake offE origE) vBytes) (c.mkDrop sumE origE)
      let dLen := c.mkSub offE (c.mkLen li.expr)
      let m1 := c.mkAppend li.expr
        (c.mkAppend (c.mkAppend (c.mkTake dLen ri.expr) vBytes)
          (c.mkDrop (c.mkAdd dLen wE) ri.expr))
      let m2 := c.mkAppend li.expr rLhs
      let rhs := c.mkAppend li.expr rUpd
      let h12 := c.mkTrans .one c.listU8Ty lhs m1 m2 h1 h2
      (rhs, c.mkTrans .one c.listU8Ty lhs m2 rhs h12 h4)

/-- Bottom-up proof over `BTree` that `subtree (fromBytes bs) = (bs.drop startOff).take len`. -/
private meta def mkToFromProof (c : ProofCtx) (emitted : Std.HashMap String EmittedStructInfo)
    (bs hLen : Lean.Expr) (totalSize : Nat) : BTree → Lean.Expr × Lean.Expr
  | .leaf _ slot =>
    let offE := mkNatLit slot.off
    let wE := mkNatLit slot.bytes
    let dropBs := c.mkDrop offE bs
    let slice := c.mkTake wE dropBs
    let hDrop := mkApp3 (mkConst ``List.length_drop [.zero]) c.u8Ty offE bs
    let fSub := mkLambda `n .default c.natTy (c.mkSub (mkBVar 0) offE)
    let hSub := c.mkCongrArg .one .one c.natTy c.natTy (c.mkLen bs) (mkNatLit totalSize) fSub hLen
    let hDropEq := c.mkTrans .one c.natTy (c.mkLen dropBs)
      (c.mkSub (c.mkLen bs) offE) (c.mkSub (mkNatLit totalSize) offE) hDrop hSub
    let hLe := c.mkLeRightRw wE (c.mkLen dropBs) (c.mkSub (mkNatLit totalSize) offE) hDropEq
      (c.mkNatLeProof wE (c.mkSub (mkNatLit totalSize) offE))
    let hSliceLen := mkApp4 (mkConst ``List.length_take_of_le [.zero]) wE c.u8Ty dropBs hLe
    match slot.kind with
    | .scalar bits | .pad bits =>
      let decoded := mkApp2 c.bvOfIntC (mkNatLit bits) (mkApp c.intOfBytesC slice)
      let subE := mkApp2 c.intToBytesC wE (mkApp2 c.bvToIntC (mkNatLit bits) decoded)
      let pf := mkApp3 (mkConst ``LeanQbe.T.FC.toBytes_ofInt_ofBytes_eq) wE slice hSliceLen
      (subE, pf)
    | .nested subName =>
      let subSName := (emitted.get! subName).sName
      let decoded := mkApp (mkConst (subSName ++ `fromBytes)) slice
      let subE := mkApp (mkConst (subSName ++ `toBytes)) decoded
      let pf := mkApp2 (mkConst (subSName ++ `toBytes_fromBytes)) slice hSliceLen
      (subE, pf)
  | .node l r startOff leftBytes totalBytes =>
    let (el, pfl) := mkToFromProof c emitted bs hLen totalSize l
    let (er, pfr) := mkToFromProof c emitted bs hLen totalSize r
    let rightBytes := totalBytes - leftBytes
    let offE := mkNatLit startOff
    let lbE := mkNatLit leftBytes
    let rbE := mkNatLit rightBytes
    let sumE := c.mkAdd lbE rbE
    let parentSlice := c.mkTake sumE (c.mkDrop offE bs)
    let fSub := mkLambda `n .default c.natTy (c.mkSub (mkBVar 0) offE)
    let hSub := c.mkCongrArg .one .one c.natTy c.natTy (c.mkLen bs) (mkNatLit totalSize) fSub hLen
    let hBound := c.mkLeRightRw sumE (c.mkSub (c.mkLen bs) offE)
      (c.mkSub (mkNatLit totalSize) offE) hSub
      (c.mkNatLeProof sumE (c.mkSub (mkNatLit totalSize) offE))
    let hLeft := mkApp6 (mkConst ``LeanQbe.T.FC.drop_take_of_take_eq [.zero])
      c.u8Ty bs offE lbE rbE hBound
    let hRight := mkApp6 (mkConst ``LeanQbe.T.FC.drop_drop_of_take_eq [.zero])
      c.u8Ty bs offE lbE rbE hBound
    let lSlice := c.mkTake lbE (c.mkDrop offE bs)
    let rSlice := c.mkTake rbE (c.mkDrop (c.mkAdd offE lbE) bs)
    let ha := c.mkTrans .one c.listU8Ty el lSlice (c.mkTake lbE parentSlice)
      pfl (c.mkSymm .one c.listU8Ty (c.mkTake lbE parentSlice) lSlice hLeft)
    let hb := c.mkTrans .one c.listU8Ty er rSlice (c.mkDrop lbE parentSlice)
      pfr (c.mkSymm .one c.listU8Ty (c.mkDrop lbE parentSlice) rSlice hRight)
    let pf := mkApp7 (mkConst ``LeanQbe.T.FC.append_take_drop_eq [.zero])
      c.u8Ty el er parentSlice lbE ha hb
    (c.mkAppend el er, pf)

/-- Build the `EmittedStructInfo` metadata for `spec` with resolved Lean name `sName`, validating
that no direct/nested path names collide. -/
private meta def buildStructInfo (spec : StructSpec) (sName : Name)
    (emitted : Std.HashMap String EmittedStructInfo) : Except String EmittedStructInfo := do
  let isSingle := spec.slots.size == 1 && !spec.slots[0]!.isPad
  let isSmall := spec.slots.size ≤ smallStructMaxSlots
  let mkC := mkConst (sName ++ `mk)
  let mut paths : Array SubPathInfo := #[]
  let mut seen : Std.HashSet String := {}
  for idx in [:spec.slots.size] do
    let sl := spec.slots[idx]!
    if sl.isPad then continue
    if seen.contains sl.name then
      throw s!"duplicate field/path name '{sl.name}' in struct '{spec.name}'"
    seen := seen.insert sl.name
    let fieldProjName := sName ++ Name.mkSimple sl.name
    let mkDirectProj := fun s => mkApp (mkConst fieldProjName) s
    let directSetDef := sName ++ Name.mkSimple ("set_" ++ sl.name)
    let mkDirectSet : Lean.Expr → Lean.Expr → Lean.Expr :=
      if isSmall then
        fun s v =>
          let fVals := spec.slots.map fun sl' =>
            mkApp (mkConst (sName ++ Name.mkSimple sl'.name)) s
          mkAppN mkC (fVals.set! idx v)
      else
        fun s v => mkApp2 (mkConst directSetDef) s v
    let mkDirectBytes := fun c v => mkSlotValBytes c emitted sl v
    paths := paths.push {
      pathName := sl.name
      relOff := sl.off
      bytes := sl.bytes
      fieldTy := mkSlotTy emitted sl
      isWhole := isSingle
      sliceThm := sName ++ Name.mkSimple ("slice_" ++ sl.name)
      setDef := directSetDef
      setToBytesThm := sName ++ Name.mkSimple ("set_" ++ sl.name ++ "_toBytes")
      mkProj := mkDirectProj
      mkSetExpr := mkDirectSet
      mkValBytes := mkDirectBytes
    }
    if let .nested subName := sl.kind then
      let subInfo := emitted.get! subName
      for sp in subInfo.paths do
        let fullName := sl.name ++ "_" ++ sp.pathName
        if seen.contains fullName then
          throw s!"path name collision '{fullName}' in struct '{spec.name}' \
            (conflicts with existing field or nested path)"
        seen := seen.insert fullName
        let fullSetDef := sName ++ Name.mkSimple ("set_" ++ fullName)
        let mkNestedSet : Lean.Expr → Lean.Expr → Lean.Expr :=
          if isSmall then
            fun s v => mkDirectSet s (sp.mkSetExpr (mkDirectProj s) v)
          else
            fun s v => mkApp2 (mkConst fullSetDef) s v
        paths := paths.push {
          pathName := fullName
          relOff := sl.off + sp.relOff
          bytes := sp.bytes
          fieldTy := sp.fieldTy
          isWhole := isSingle && sp.isWhole
          sliceThm := sName ++ Name.mkSimple ("slice_" ++ fullName)
          setDef := fullSetDef
          setToBytesThm := sName ++ Name.mkSimple ("set_" ++ fullName ++ "_toBytes")
          mkProj := fun s => sp.mkProj (mkDirectProj s)
          mkSetExpr := mkNestedSet
          mkValBytes := sp.mkValBytes
        }
  return { sName, totalSize := spec.totalSize, isSingleUnpadded := isSingle, paths }

/-- Precompute `ProofInstInfo` for the fixed function symbols appearing in generated `@[fc_bytes]`
theorem LHS patterns so `addFcBytesTheorem` avoids recomputing them per field. -/
private meta def mkFcFnInfos : MetaM (AssocList Name Sym.ProofInstInfo) := do
  let mut fcFnInfos : AssocList Name Sym.ProofInstInfo := {}
  for fnNm in #[``HAppend.hAppend, ``OfNat.ofNat, ``List.take, ``List.drop,
      ``Int.toBytes, ``BitVec.toInt] do
    if let some info ← Sym.mkProofInstInfo? fnNm then
      fcFnInfos := fcFnInfos.insertNew fnNm info
  return fcFnInfos

/-- Register a generated `@[fc_bytes]` theorem directly into `FC.Bytes.fcBytesExt` using precomputed
`fcFnInfos` (O(1) per theorem without repeating `mkProofInstInfoMapFor`). -/
private meta def addFcBytesTheorem (fcFnInfos : AssocList Name Sym.ProofInstInfo)
    (attrKind : AttributeKind) (nm : Name) : MetaM Unit := do
  let info ← getConstInfo nm
  let rec peel (ty : Lean.Expr) (vars : Array Lean.Expr) : Array Lean.Expr × Lean.Expr :=
    match ty with
    | .forallE _ d b _ => peel b (vars.push d)
    | _ => (vars, ty)
  let (varTypes, body) := peel info.type #[]
  let some (_, lhs, rhs) := body.eq?
    | Sym.Simp.addSymSimpTheorem FC.Bytes.fcBytesExt nm attrKind; return
  let pat : Sym.Pattern := {
    levelParams := []
    varTypes
    varInfos? := none
    pattern := lhs
    fnInfos := fcFnInfos
    checkTypeMask? := none
  }
  let thm : Sym.Simp.Theorem := {
    expr := mkConst nm
    pattern := pat
    rhs
    perm := false
    rhsVarMask := (1 <<< varTypes.size) - 1
  }
  FC.Bytes.fcBytesExt.add thm attrKind

/-- Emit `toBytes_fromBytes`, `toBytes_inj`, `of_region`, and `of_region_frame` for `sName`. -/
private meta def emitBijectionAndRegionTheorems (c : ProofCtx)
    (emitted : Std.HashMap String EmittedStructInfo) (sName : Name) (totalSize : Nat)
    (tree : BTree) : TermElabM Unit := do
  let sTy := mkConst sName
  let toBytesC := mkConst (sName ++ `toBytes)
  let fromBytesC := mkConst (sName ++ `fromBytes)
  -- (d) `«S».toBytes_fromBytes`
  let toFromName := sName ++ `toBytes_fromBytes
  withLocalDeclD `bs c.listU8Ty fun bs => do
    withLocalDeclD `h (c.mkEqNat (c.mkLen bs) (mkNatLit totalSize)) fun h => do
      let (rootE, pfRoot) := mkToFromProof c emitted bs h totalSize tree
      let pfDrop := mkApp4 (mkConst ``LeanQbe.T.FC.drop_take_self [.zero])
        c.u8Ty bs (mkNatLit totalSize) h
      let pfFinal := c.mkTrans .one c.listU8Ty rootE
        (c.mkTake (mkNatLit totalSize) (c.mkDrop (mkNatLit 0) bs)) bs pfRoot pfDrop
      let toFromTy ← mkForallFVars #[bs, h]
        (c.mkEqList (mkApp toBytesC (mkApp fromBytesC bs)) bs)
      let toFromVal ← mkLambdaFVars #[bs, h] pfFinal
      withCurrHeartbeats do
        addDecl <| .thmDecl {
          name := toFromName, levelParams := [], type := toFromTy, value := toFromVal
        }
  -- (e) `«S».toBytes_inj`
  let injName := sName ++ `toBytes_inj
  let fromToC := mkConst (sName ++ `fromBytes_toBytes)
  withLocalDecl `s₁ .implicit sTy fun s₁ => do
    withLocalDecl `s₂ .implicit sTy fun s₂ => do
      withLocalDeclD `h (c.mkEqList (mkApp toBytesC s₁) (mkApp toBytesC s₂)) fun h => do
        let h1 := c.mkSymm .one sTy (mkApp fromBytesC (mkApp toBytesC s₁)) s₁ (mkApp fromToC s₁)
        let h2 := c.mkCongrArg .one .one c.listU8Ty sTy
          (mkApp toBytesC s₁) (mkApp toBytesC s₂) fromBytesC h
        let h3 := mkApp fromToC s₂
        let h12 := c.mkTrans .one sTy s₁ (mkApp fromBytesC (mkApp toBytesC s₁))
          (mkApp fromBytesC (mkApp toBytesC s₂)) h1 h2
        let pf := c.mkTrans .one sTy s₁ (mkApp fromBytesC (mkApp toBytesC s₂)) s₂ h12 h3
        let injTy ← mkForallFVars #[s₁, s₂, h] (mkApp3 (mkConst ``Eq [.one]) sTy s₁ s₂)
        let injVal ← mkLambdaFVars #[s₁, s₂, h] pf
        withCurrHeartbeats do
          addDecl <| .thmDecl {
            name := injName, levelParams := [], type := injTy, value := injVal
          }
  -- (f) `«S».of_region` & `«S».of_region_frame`
  let bv64Ty := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let mem64Ty := mkApp (mkConst ``Mem) (mkNatLit 64)
  withLocalDecl `a .implicit bv64Ty fun a => do
    withLocalDecl `m .implicit mem64Ty fun m => do
      let regP := mkApp2 (mkConst ``LeanQbe.T.region) a (mkNatLit totalSize)
      withLocalDeclD `h (mkApp regP m) fun h => do
        let body := mkLambda `s .default sTy
          (mkApp3 (mkConst ``LeanQbe.T.bytes) a (mkApp toBytesC (mkBVar 0)) m)
        let exTy := mkApp2 (mkConst ``Exists [.one]) sTy body
        let pf := mkApp8 (mkConst ``LeanQbe.T.FC.bytes_of_region_bij)
          sTy toBytesC fromBytesC (mkNatLit totalSize) (mkConst toFromName) a m h
        let ofRegTy ← mkForallFVars #[a, m, h] exTy
        let ofRegVal ← mkLambdaFVars #[a, m, h] pf
        withCurrHeartbeats do
          addDecl <| .thmDecl {
            name := sName ++ `of_region, levelParams := [], type := ofRegTy, value := ofRegVal
          }
    let rTy ← mkArrow mem64Ty (mkSort .zero)
    withLocalDecl `R .implicit rTy fun R => do
      withLocalDecl `m .implicit mem64Ty fun m => do
        let regP := mkApp2 (mkConst ``LeanQbe.T.region) a (mkNatLit totalSize)
        let hypTy := mkApp (← mkAppM ``Std.ExtHashMap.sep #[regP, R]) m
        withLocalDeclD `h hypTy fun h => do
          let bytesP := mkApp2 (mkConst ``LeanQbe.T.bytes) a (mkApp toBytesC (mkBVar 0))
          let sepBytes ← mkAppM ``Std.ExtHashMap.sep #[bytesP, R]
          let exTy := mkApp2 (mkConst ``Exists [.one]) sTy
            (mkLambda `s .default sTy (mkApp sepBytes m))
          let pf := mkApp9 (mkConst ``LeanQbe.T.FC.bytes_of_region_bij_frame)
            sTy toBytesC fromBytesC (mkNatLit totalSize) (mkConst toFromName) a R m h
          let ofRegFTy ← mkForallFVars #[a, R, m, h] exTy
          let ofRegFVal ← mkLambdaFVars #[a, R, m, h] pf
          withCurrHeartbeats do
            addDecl <| .thmDecl {
              name := sName ++ `of_region_frame, levelParams := []
              type := ofRegFTy, value := ofRegFVal
            }

/-- Emit `structure S`, `S.sizeof`, `S.At`, `S.toBytes`, `S.fromBytes`, 2-arg `S.set_<path>`
setters, and all direct-proof theorems for a single laid-out struct `spec`. -/
private meta def emitStructRecordBytes (spec : StructSpec)
    (emitted : Std.HashMap String EmittedStructInfo) : CommandElabM EmittedStructInfo := do
  let S := spec.name
  let totalSize := spec.totalSize
  let slots := spec.slots
  let sQ := q S
  let tree := buildBTree slots 0 slots.size
  let isSingle := slots.size == 1 && !slots[0]!.isPad
  let isSmall := slots.size ≤ smallStructMaxSlots
  -- 1. `structure «S»`
  let fieldLines := slots.toList.map fun sl =>
    match sl.kind with
    | .pad bits => s!"  {q sl.name} : BitVec {bits} := 0"
    | .scalar bits => s!"  {q sl.name} : BitVec {bits}"
    | .nested subName => s!"  {q sl.name} : {q subName}"
  elabRecordCmd (s!"structure {sQ} where\n" ++ String.intercalate "\n" fieldLines)
  -- Resolve actual constant name & visibility (`public section` vs private `module`).
  let ns ← getCurrNamespace
  let env ← getEnv
  let pubName := ns ++ Name.mkSimple S
  let sName := if env.contains pubName then pubName else mkPrivateName env pubName
  let isPub := !isPrivateName sName
  let exposePfx := if isPub then "@[expose] " else ""
  let attrKind : AttributeKind := if isPub then .global else .local
  let structInfo ← match buildStructInfo spec sName emitted with
    | .ok i => pure i
    | .error err => throwError "c0_record_bytes!: {err}"
  -- 2. `def «S».sizeof`
  elabRecordCmd s!"{exposePfx}def {sQ}.sizeof : Nat := {totalSize}"
  -- 3. Direct `MetaM` emission for `toBytes`, `fromBytes`, 2-arg `set_<path>`, and all theorems.
  let toBytesName := sName ++ `toBytes
  let fromBytesName := sName ++ `fromBytes
  let mkName := sName ++ `mk
  liftTermElabM do
    let c ← mkProofCtx
    let sTy := mkConst sName
    let toBytesC := mkConst toBytesName
    let fromBytesC := mkConst fromBytesName
    let mkC := mkConst mkName
    let fcFnInfos ← mkFcFnInfos
    let addFcSimp (nm : Name) : TermElabM Unit := addFcBytesTheorem fcFnInfos attrKind nm
    -- `«S».fromBytes`
    let bBs := mkBVar 0
    let fromArgs := slots.map fun sl =>
      let slice :=
        if sl.off == 0 then c.mkTake (mkNatLit sl.bytes) bBs
        else c.mkTake (mkNatLit sl.bytes) (c.mkDrop (mkNatLit sl.off) bBs)
      match sl.kind with
      | .scalar bits | .pad bits =>
        mkApp2 c.bvOfIntC (mkNatLit bits) (mkApp c.intOfBytesC slice)
      | .nested subName =>
        mkApp (mkConst ((emitted.get! subName).sName ++ `fromBytes)) slice
    let fromBytesTy := mkForall `bs .default c.listU8Ty sTy
    let fromBytesVal := mkLambda `bs .default c.listU8Ty (mkAppN mkC fromArgs)
    let fromBytesH := getMaxHeight (← getEnv) fromBytesVal + 1
    withCurrHeartbeats do
      addDecl (.defnDecl {
        name := fromBytesName, levelParams := [], type := fromBytesTy, value := fromBytesVal
        hints := .regular fromBytesH, safety := .safe
      }) (forceExpose := isPub)
    -- (a) `«S».toBytes`, `«S».toBytes_length`, and 2-arg `«S».set_<path>` setters
    let lenThmName := sName ++ `toBytes_length
    withLocalDeclD `s sTy fun s => do
      let fieldVals := slots.map fun sl => mkApp (mkConst (sName ++ Name.mkSimple sl.name)) s
      let projVals := slots.mapIdx fun idx _ => Lean.Expr.proj sName idx s
      let info := buildBTreeInfo c emitted projVals tree
      let toBytesTy ← mkForallFVars #[s] c.listU8Ty
      let toBytesVal ← mkLambdaFVars #[s] info.expr
      let toBytesH := getMaxHeight (← getEnv) toBytesVal + 1
      withCurrHeartbeats do
        addDecl (.defnDecl {
          name := toBytesName, levelParams := [], type := toBytesTy, value := toBytesVal
          hints := .regular toBytesH, safety := .safe
        }) (forceExpose := isPub)
      -- Canonical `«S».At` abbrev (`Eq (s.At a)` is defEq to `bytes a (S.toBytes s)`).
      let atName := sName ++ `At
      let bv64Ty := mkApp (mkConst ``BitVec) (mkNatLit 64)
      let mem64Ty := mkApp (mkConst ``Mem) (mkNatLit 64)
      withLocalDeclD `a bv64Ty fun a => do
        let atBody ← mkAppM ``List.At #[mkApp toBytesC s, a]
        let atTy ← mkForallFVars #[s, a] mem64Ty
        let atVal ← mkLambdaFVars #[s, a] atBody
        withCurrHeartbeats do
          addDecl (.defnDecl {
            name := atName, levelParams := [], type := atTy, value := atVal
            hints := .abbrev, safety := .safe
          }) (forceExpose := isPub)
        setReducibleAttribute atName
      let bS := mkBVar 1
      let bV := mkBVar 0
      let baseProjs := slots.mapIdx fun j _ => Lean.Expr.proj sName j bS
      for idx in [:slots.size] do
        let sl := slots[idx]!
        if sl.isPad then continue
        let fTy := mkSlotTy emitted sl
        let setName := sName ++ Name.mkSimple ("set_" ++ sl.name)
        let setTy := mkForall `s .default sTy (mkForall `v .default fTy sTy)
        let setVal :=
          mkLambda `s .default sTy (mkLambda `v .default fTy (mkAppN mkC (baseProjs.set! idx bV)))
        let setH := getMaxHeight (← getEnv) setVal + 1
        withCurrHeartbeats do
          addDecl (.defnDecl {
            name := setName, levelParams := [], type := setTy, value := setVal
            hints := .regular setH, safety := .safe
          }) (forceExpose := isPub)
        if let .nested subName := sl.kind then
          let subInfo := emitted.get! subName
          let setOuterC := mkConst setName
          let subVal := projVals[idx]!
          for sp in subInfo.paths do
            let fullName := sl.name ++ "_" ++ sp.pathName
            let spSetName := sName ++ Name.mkSimple ("set_" ++ fullName)
            withLocalDeclD `v sp.fieldTy fun v => do
              let updSub := mkApp2 (mkConst sp.setDef) subVal v
              let setTy ← mkForallFVars #[s, v] sTy
              let setVal ← mkLambdaFVars #[s, v] (mkApp2 setOuterC s updSub)
              let spSetH := getMaxHeight (← getEnv) setVal + 1
              withCurrHeartbeats do
                addDecl (.defnDecl {
                  name := spSetName, levelParams := [], type := setTy, value := setVal
                  hints := .regular spSetH, safety := .safe
                }) (forceExpose := isPub)
      let sBytes := mkApp toBytesC s
      let thmTy ← mkForallFVars #[s] (c.mkEqNat (c.mkLen sBytes) (mkNatLit totalSize))
      let thmVal ← mkLambdaFVars #[s] info.lenPf
      withCurrHeartbeats do
        addDecl <| .thmDecl {
          name := lenThmName, levelParams := [], type := thmTy, value := thmVal
        }
      -- (b) `@[fc_bytes]` direct & nested slice/set lemmas
      if isSingle then
        let sl := slots[0]!
        let leafE := mkSlotValBytes c emitted sl fieldVals[0]!
        -- `toBytes_eq` (`[grind hom]` added below)
        let eqName := sName ++ `toBytes_eq
        let eqTy ← mkForallFVars #[s] (c.mkEqList sBytes leafE)
        let eqPf ← mkLambdaFVars #[s] (mkApp2 (mkConst ``Eq.refl [.one]) c.listU8Ty leafE)
        withCurrHeartbeats do
          addDecl <| .thmDecl { name := eqName, levelParams := [], type := eqTy, value := eqPf }
        -- `whole_<f>`
        let wholeName := sName ++ Name.mkSimple ("whole_" ++ sl.name)
        let wholeLhs := mkApp (mkConst ``LeanQbe.T.FC.wholeSlice) sBytes
        let wholeTy ← mkForallFVars #[s] (c.mkEqList wholeLhs leafE)
        let wholePf ← mkLambdaFVars #[s] (mkApp2 (mkConst ``Eq.refl [.one]) c.listU8Ty leafE)
        withCurrHeartbeats do
          addDecl <| .thmDecl {
            name := wholeName, levelParams := [], type := wholeTy, value := wholePf
          }
        addFcSimp wholeName
        -- `slice_<f>`
        let sliceThmName := sName ++ Name.mkSimple ("slice_" ++ sl.name)
        let sliceLhs := c.mkTake (mkNatLit totalSize) sBytes
        let sliceTy ← mkForallFVars #[s] (c.mkEqList sliceLhs leafE)
        let sliceVal ← mkLambdaFVars #[s] (mkSliceProof c info 0 totalSize true)
        withCurrHeartbeats do
          addDecl <| .thmDecl {
            name := sliceThmName, levelParams := [], type := sliceTy, value := sliceVal
          }
        addFcSimp sliceThmName
        -- `set_<f>_toBytes` (wholeReplace; 1-slot struct is always small so uses `S.mk v`)
        let setThmName := sName ++ Name.mkSimple ("set_" ++ sl.name ++ "_toBytes")
        let fTy := mkSlotTy emitted sl
        withLocalDeclD `v fTy fun v => do
          let vBytes := mkSlotValBytes c emitted sl v
          let setLhs := mkApp2 (mkConst ``LeanQbe.T.FC.wholeReplace) sBytes vBytes
          let setRhs := mkApp toBytesC (mkApp mkC v)
          let setTy ← mkForallFVars #[s, v] (c.mkEqList setLhs setRhs)
          let setVal ← mkLambdaFVars #[s, v] (mkApp2 (mkConst ``Eq.refl [.one]) c.listU8Ty vBytes)
          withCurrHeartbeats do
            addDecl <| .thmDecl {
              name := setThmName, levelParams := [], type := setTy, value := setVal
            }
          addFcSimp setThmName
        -- Recursive sub-paths when the single field is itself a nested struct
        if let .nested subName := sl.kind then
          let subInfo := emitted.get! subName
          let subVal := fieldVals[0]!
          for sp in subInfo.paths do
            let fullName := sl.name ++ "_" ++ sp.pathName
            let spSliceName := sName ++ Name.mkSimple ("slice_" ++ fullName)
            let spSliceLhs :=
              if sp.relOff == 0 then c.mkTake (mkNatLit sp.bytes) sBytes
              else c.mkTake (mkNatLit sp.bytes) (c.mkDrop (mkNatLit sp.relOff) sBytes)
            let spSliceRhs := sp.mkValBytes c (sp.mkProj subVal)
            let spSliceTy ← mkForallFVars #[s] (c.mkEqList spSliceLhs spSliceRhs)
            let spSliceVal ← mkLambdaFVars #[s] (mkApp (mkConst sp.sliceThm) subVal)
            withCurrHeartbeats do
              addDecl <| .thmDecl {
                name := spSliceName, levelParams := [], type := spSliceTy, value := spSliceVal
              }
            addFcSimp spSliceName
            let spSetName := sName ++ Name.mkSimple ("set_" ++ fullName ++ "_toBytes")
            withLocalDeclD `v sp.fieldTy fun v => do
              let vBytes := sp.mkValBytes c v
              let spSetLhs :=
                if sp.isWhole then mkApp2 (mkConst ``LeanQbe.T.FC.wholeReplace) sBytes vBytes
                else if sp.relOff == 0 then c.mkAppend vBytes (c.mkDrop (mkNatLit sp.bytes) sBytes)
                else c.mkAppend (c.mkAppend (c.mkTake (mkNatLit sp.relOff) sBytes) vBytes)
                  (c.mkDrop (mkNatLit (sp.relOff + sp.bytes)) sBytes)
              let spSetRhs := mkApp toBytesC (mkApp mkC (sp.mkSetExpr subVal v))
              let spSetTy ← mkForallFVars #[s, v] (c.mkEqList spSetLhs spSetRhs)
              let spSetVal ← mkLambdaFVars #[s, v] (mkApp2 (mkConst sp.setToBytesThm) subVal v)
              withCurrHeartbeats do
                addDecl <| .thmDecl {
                  name := spSetName, levelParams := [], type := spSetTy, value := spSetVal
                }
              addFcSimp spSetName
      else
        -- Multi-slot struct: direct fields + O(1) nested sub-paths
        for idx in [:slots.size] do
          let sl := slots[idx]!
          if sl.isPad then continue
          let isZero := sl.off == 0
          let sliceThmName := sName ++ Name.mkSimple ("slice_" ++ sl.name)
          let sliceLhs :=
            if isZero then c.mkTake (mkNatLit sl.bytes) sBytes
            else c.mkTake (mkNatLit sl.bytes) (c.mkDrop (mkNatLit sl.off) sBytes)
          let sliceRhs := mkSlotValBytes c emitted sl fieldVals[idx]!
          let sliceTy ← mkForallFVars #[s] (c.mkEqList sliceLhs sliceRhs)
          let sliceVal ← mkLambdaFVars #[s] (mkSliceProof c info sl.off sl.bytes isZero)
          withCurrHeartbeats do
            addDecl <| .thmDecl {
              name := sliceThmName, levelParams := [], type := sliceTy, value := sliceVal
            }
          addFcSimp sliceThmName
          let setThmName := sName ++ Name.mkSimple ("set_" ++ sl.name ++ "_toBytes")
          let setDefC := mkConst (sName ++ Name.mkSimple ("set_" ++ sl.name))
          let fTy := mkSlotTy emitted sl
          withLocalDeclD `v fTy fun v => do
            let vBytes := mkSlotValBytes c emitted sl v
            let setLhs :=
              if isZero then c.mkAppend vBytes (c.mkDrop (mkNatLit sl.bytes) sBytes)
              else c.mkAppend (c.mkAppend (c.mkTake (mkNatLit sl.off) sBytes) vBytes)
                (c.mkDrop (mkNatLit (sl.off + sl.bytes)) sBytes)
            let updStruct :=
              if isSmall then mkAppN mkC (fieldVals.set! idx v)
              else mkApp2 setDefC s v
            let setRhs := mkApp toBytesC updStruct
            let setTy ← mkForallFVars #[s, v] (c.mkEqList setLhs setRhs)
            let (_, setPf) := mkSetProof c info sl.off sl.bytes vBytes isZero
            let setVal ← mkLambdaFVars #[s, v] setPf
            withCurrHeartbeats do
              addDecl <| .thmDecl {
                name := setThmName, levelParams := [], type := setTy, value := setVal
              }
            addFcSimp setThmName
          -- O(1) nested sub-paths via `nested_*` helpers
          if let .nested subName := sl.kind then
            let subInfo := emitted.get! subName
            let subVal := fieldVals[idx]!
            let innerE := mkApp (mkConst (subInfo.sName ++ `toBytes)) subVal
            let outerOffE := mkNatLit sl.off
            let outerWE := mkNatLit sl.bytes
            let hOuter := mkApp (mkConst sliceThmName) s
            let hInnerLen := mkApp (mkConst (subInfo.sName ++ `toBytes_length)) subVal
            let hOuterLen := mkApp (mkConst lenThmName) s
            for sp in subInfo.paths do
              let fullName := sl.name ++ "_" ++ sp.pathName
              let absOff := sl.off + sp.relOff
              let subOffE := mkNatLit sp.relOff
              let subWE := mkNatLit sp.bytes
              let subIsZero := sp.relOff == 0
              -- `slice_<f>_<subpath>`
              let spSliceName := sName ++ Name.mkSimple ("slice_" ++ fullName)
              let spSliceLhs :=
                if absOff == 0 then c.mkTake subWE sBytes
                else c.mkTake subWE (c.mkDrop (mkNatLit absOff) sBytes)
              let spSliceRhs := sp.mkValBytes c (sp.mkProj subVal)
              let hSub := mkApp (mkConst sp.sliceThm) subVal
              let hNest :=
                if isZero && subIsZero then
                  mkApp7 (mkConst ``LeanQbe.T.FC.nested_prefix_from_prefix [.zero])
                    c.u8Ty sBytes innerE outerWE subWE hOuter (c.mkNatLeProof subWE outerWE)
                else if isZero then
                  mkApp8 (mkConst ``LeanQbe.T.FC.nested_slice_from_prefix [.zero])
                    c.u8Ty sBytes innerE outerWE subOffE subWE hOuter
                    (c.mkNatLeProof (c.mkAdd subOffE subWE) outerWE)
                else if subIsZero then
                  mkApp8 (mkConst ``LeanQbe.T.FC.nested_slice_from_slice_zero [.zero])
                    c.u8Ty sBytes innerE outerOffE outerWE subWE hOuter
                    (c.mkNatLeProof subWE outerWE)
                else
                  mkApp9 (mkConst ``LeanQbe.T.FC.nested_slice_from_slice [.zero])
                    c.u8Ty sBytes innerE outerOffE outerWE subOffE subWE hOuter
                    (c.mkNatLeProof (c.mkAdd subOffE subWE) outerWE)
              let midSlice :=
                if subIsZero then c.mkTake subWE innerE
                else c.mkTake subWE (c.mkDrop subOffE innerE)
              let spSlicePf := c.mkTrans .one c.listU8Ty spSliceLhs midSlice spSliceRhs hNest hSub
              let spSliceTy ← mkForallFVars #[s] (c.mkEqList spSliceLhs spSliceRhs)
              let spSliceVal ← mkLambdaFVars #[s] spSlicePf
              withCurrHeartbeats do
                addDecl <| .thmDecl {
                  name := spSliceName, levelParams := [], type := spSliceTy, value := spSliceVal
                }
              addFcSimp spSliceName
              -- `set_<f>_<subpath>_toBytes`
              let spSetName := sName ++ Name.mkSimple ("set_" ++ fullName ++ "_toBytes")
              let spSetDefC := mkConst (sName ++ Name.mkSimple ("set_" ++ fullName))
              withLocalDeclD `v sp.fieldTy fun v => do
                let vBytes := sp.mkValBytes c v
                let updSub := sp.mkSetExpr subVal v
                let inner' := mkApp (mkConst (subInfo.sName ++ `toBytes)) updSub
                let updOuter :=
                  if isSmall then mkAppN mkC (fieldVals.set! idx updSub)
                  else mkApp2 spSetDefC s v
                let l' := mkApp toBytesC updOuter
                let hInner := mkApp2 (mkConst sp.setToBytesThm) subVal v
                let hSetOuter := mkApp2 (mkConst setThmName) s updSub
                let spSetLhs :=
                  if absOff == 0 then c.mkAppend vBytes (c.mkDrop subWE sBytes)
                  else c.mkAppend (c.mkAppend (c.mkTake (mkNatLit absOff) sBytes) vBytes)
                    (c.mkDrop (mkNatLit (absOff + sp.bytes)) sBytes)
                let spSetPf :=
                  if sp.isWhole then
                    if isZero then
                      mkApp8 (mkConst ``LeanQbe.T.FC.nested_whole_prefix_replace [.zero])
                        c.u8Ty sBytes inner' vBytes l' outerWE hInner hSetOuter
                    else
                      mkApp9 (mkConst ``LeanQbe.T.FC.nested_whole_slice_replace [.zero])
                        c.u8Ty sBytes inner' vBytes l' outerOffE outerWE hInner hSetOuter
                  else if isZero && subIsZero then
                    mkAppN (mkConst ``LeanQbe.T.FC.nested_prefix_replace_from_prefix [.zero])
                      #[c.u8Ty, sBytes, innerE, inner', vBytes, l', outerWE, subWE,
                        hOuter, hInner, hSetOuter, c.mkNatLeProof subWE outerWE, hInnerLen]
                  else if isZero then
                    mkAppN (mkConst ``LeanQbe.T.FC.nested_replace_from_prefix [.zero])
                      #[c.u8Ty, sBytes, innerE, inner', vBytes, l', outerWE, subOffE, subWE,
                        hOuter, hInner, hSetOuter,
                        c.mkNatLeProof (c.mkAdd subOffE subWE) outerWE, hInnerLen]
                  else
                    let sumOuter := c.mkAdd outerOffE outerWE
                    let hFit := c.mkLeRightRw sumOuter (c.mkLen sBytes) (mkNatLit totalSize)
                      hOuterLen (c.mkNatLeProof sumOuter (mkNatLit totalSize))
                    if subIsZero then
                      mkAppN (mkConst ``LeanQbe.T.FC.nested_replace_from_slice_zero [.zero])
                        #[c.u8Ty, sBytes, innerE, inner', vBytes, l', outerOffE, outerWE, subWE,
                          hOuter, hInner, hSetOuter, c.mkNatLeProof subWE outerWE, hInnerLen, hFit]
                    else
                      mkAppN (mkConst ``LeanQbe.T.FC.nested_replace_from_slice [.zero])
                        #[c.u8Ty, sBytes, innerE, inner', vBytes, l', outerOffE, outerWE,
                          subOffE, subWE, hOuter, hInner, hSetOuter,
                          c.mkNatLeProof (c.mkAdd subOffE subWE) outerWE, hInnerLen, hFit]
                let spSetTy ← mkForallFVars #[s, v] (c.mkEqList spSetLhs l')
                let spSetVal ← mkLambdaFVars #[s, v] spSetPf
                withCurrHeartbeats do
                  addDecl <| .thmDecl {
                    name := spSetName, levelParams := [], type := spSetTy, value := spSetVal
                  }
                addFcSimp spSetName
      -- (c) `«S».fromBytes_toBytes`
      let fromToName := sName ++ `fromBytes_toBytes
      let fromToTy ← mkForallFVars #[s]
        (mkApp3 (mkConst ``Eq [.one]) sTy (mkApp fromBytesC sBytes) s)
      let mut accPf ← mkEqRefl mkC
      for idx in [:slots.size] do
        let sl := slots[idx]!
        let isZero := sl.off == 0
        let hSlice := mkSliceProof c info sl.off sl.bytes isZero
        let sliceE :=
          if isZero then c.mkTake (mkNatLit sl.bytes) info.expr
          else c.mkTake (mkNatLit sl.bytes) (c.mkDrop (mkNatLit sl.off) info.expr)
        let leafE := mkSlotValBytes c emitted sl fieldVals[idx]!
        let hField := match sl.kind with
          | .scalar bits | .pad bits =>
            let bvTy := mkApp (mkConst ``BitVec) (mkNatLit bits)
            let fDec := mkLambda `bs .default c.listU8Ty
              (mkApp2 c.bvOfIntC (mkNatLit bits) (mkApp c.intOfBytesC (mkBVar 0)))
            let h1 := c.mkCongrArg .one .one c.listU8Ty bvTy sliceE leafE fDec hSlice
            let h2 := mkApp4 (mkConst ``BitVec.ofInt_ofBytes_toBytes)
              (mkNatLit bits) (mkNatLit sl.bytes) (c.mkNatRefl (mkNatLit bits)) fieldVals[idx]!
            let decSlice := mkApp2 c.bvOfIntC (mkNatLit bits) (mkApp c.intOfBytesC sliceE)
            let decLeaf := mkApp2 c.bvOfIntC (mkNatLit bits) (mkApp c.intOfBytesC leafE)
            c.mkTrans .one bvTy decSlice decLeaf fieldVals[idx]! h1 h2
          | .nested subName =>
            let subSName := (emitted.get! subName).sName
            let subTy := mkConst subSName
            let subFromC := mkConst (subSName ++ `fromBytes)
            let h1 := c.mkCongrArg .one .one c.listU8Ty subTy sliceE leafE subFromC hSlice
            let h2 := mkApp (mkConst (subSName ++ `fromBytes_toBytes)) fieldVals[idx]!
            c.mkTrans .one subTy (mkApp subFromC sliceE) (mkApp subFromC leafE) fieldVals[idx]!
              h1 h2
        accPf ← mkCongr accPf hField
      let fromToVal ← mkLambdaFVars #[s] accPf
      withCurrHeartbeats do
        addDecl <| .thmDecl {
          name := fromToName, levelParams := [], type := fromToTy, value := fromToVal
        }
    emitBijectionAndRegionTheorems c emitted sName totalSize tree
  -- Register `[grind hom]` on `toBytes_length` (and `toBytes_eq` for 1-field unpadded structs).
  let grindAttr := if isPub then "grind hom" else "local grind hom"
  elabRecordCmd s!"attribute [{grindAttr}] {sQ}.toBytes_length"
  if isSingle then
    elabRecordCmd s!"attribute [{grindAttr}] {sQ}.toBytes_eq"
  return structInfo

/-- Look up an already-defined record-bytes struct `S` in the current namespace (public or private).
Throws if `S` exists in the environment without a matching `toBytes` helper. -/
private meta def findExistingStructName? (S : String) : CommandElabM (Option Name) := do
  let ns ← getCurrNamespace
  let env ← getEnv
  let pubName := ns ++ Name.mkSimple S
  let found? :=
    if env.contains pubName then some pubName
    else
      let privName := mkPrivateName env pubName
      if env.contains privName then some privName
      else none
  match found? with
  | none => return none
  | some existingName =>
    if env.contains (existingName ++ `toBytes) then
      return some existingName
    else
      throwError "c0_record_bytes!: existing '{S}' has no 'toBytes' helper (cannot reuse)"

/-- Elaborate record-to-bytes structures and theorems from C0 source `src`.
When `filter? = some names`, emit those structs plus any transitive nested dependencies in
topological order (skipping dependencies already defined in the current namespace).
When `filter? = none`, emit all supported structs in topological order. -/
meta def elabC0RecordBytes (filter? : Option (List String)) (src : String) :
    CommandElabM Unit := do
  let hdrMap := getC0Headers (← getEnv)
  let tu ← match parseC0 src hdrMap with
    | .ok tu => pure tu
    | .error err => throwError err
  let env ← match buildLayoutEnv tu with
    | .ok e => pure e
    | .error err => throwError err
  let tbl ← match collectRawStructs tu env with
    | .ok t => pure t
    | .error err => throwError "c0_record_bytes!: {err}"
  let mut emitted : Std.HashMap String EmittedStructInfo := {}
  match filter? with
  | some reqNames =>
    if reqNames.isEmpty then
      throwError "c0_record_bytes!: empty struct filter"
    let resolveReq (S : String) : String :=
      if let some c := tbl.typedefToCanon.get? S then c
      else if let some c := tbl.tagToCanon.get? S then c
      else S
    let canonReqs := reqNames.map resolveReq
    let reqSet : Std.HashSet String := canonReqs.foldl (·.insert ·) {}
    let stRef ← IO.mkRef
      (({} : Std.HashMap String StructSpec), (#[] : Array String),
       ({} : Std.HashSet String), ({} : Std.HashSet String))
    let rec visit : Nat → String → CommandElabM Unit
      | 0, S => throwError "c0_record_bytes!: struct dependency depth exceeded at '{S}'"
      | fuel + 1, S => do
        let (_, _, visiting, visited) ← stRef.get
        if visited.contains S then return
        if visiting.contains S then
          throwError "c0_record_bytes!: cyclic struct dependency involving '{S}'"
        if tbl.unions.contains S then
          throwError "c0_record_bytes!: '{S}' is a union (unions are unsupported)"
        let spec ← match buildStructSpec? env tbl S with
          | .ok sp => pure sp
          | .error err => throwError "c0_record_bytes!: struct '{S}': {err}"
        stRef.modify fun (sp, tp, vg, vd) => (sp, tp, vg.insert S, vd)
        for dep in spec.deps do
          visit fuel dep
        stRef.modify fun (sp, tp, vg, vd) =>
          (sp.insert S spec, tp.push S, vg.erase S, vd.insert S)
    for S in canonReqs do
      visit 256 S
    let (specs, topo, _, _) ← stRef.get
    for S in topo do
      let spec := specs.get! S
      if !reqSet.contains S then
        if let some existingName ← findExistingStructName? S then
          let info ← match buildStructInfo spec existingName emitted with
            | .ok i => pure i
            | .error err => throwError "c0_record_bytes!: {err}"
          emitted := emitted.insert S info
          continue
      let info ← emitStructRecordBytes spec emitted
      emitted := emitted.insert S info
  | none =>
    if tbl.order.isEmpty then
      throwError "c0_record_bytes!: no struct definitions found"
    let stRef ← IO.mkRef
      (({} : Std.HashMap String (Option StructSpec)), (#[] : Array String),
       ({} : Std.HashSet String))
    let rec tryVisit : Nat → String → CommandElabM Bool
      | 0, _ => return false
      | fuel + 1, S => do
        let (specs, _, visiting) ← stRef.get
        if let some res := specs.get? S then return res.isSome
        if visiting.contains S then return false
        let .ok spec := buildStructSpec? env tbl S |
          stRef.modify fun (sp, tp, vg) => (sp.insert S none, tp, vg)
          return false
        stRef.modify fun (sp, tp, vg) => (sp, tp, vg.insert S)
        let mut ok := true
        for dep in spec.deps do
          if !(← tryVisit fuel dep) then ok := false
        if ok then
          stRef.modify fun (sp, tp, vg) => (sp.insert S (some spec), tp.push S, vg.erase S)
          return true
        else
          stRef.modify fun (sp, tp, vg) => (sp.insert S none, tp, vg.erase S)
          return false
    for S in tbl.order do
      discard <| tryVisit 256 S
    let (specs, topo, _) ← stRef.get
    if topo.isEmpty then
      throwError "c0_record_bytes!: no supported struct definitions found"
    for S in topo do
      let spec := (specs.get! S).get!
      let info ← emitStructRecordBytes spec emitted
      emitted := emitted.insert S info

/-- Elaborate both `c0_record_bytes!` and `c0_decl!` from a single combined C0 source string. -/
meta def elabC0DeclAndRecordBytes (modPrefix? : Option Name) (filter? : Option (List String))
    (src : String) (exits : List Sym := []) (forceExpose : Bool := false)
    (registerShapes : Bool := true) (emitModule : Bool := true) : CommandElabM Unit := do
  elabC0RecordBytes filter? src
  elabC0Module modPrefix? src exits forceExpose registerShapes emitModule

/-- Elaborate `c0_record_bytes!` directly from a registered `c0_header!` header name. -/
meta def elabC0HeaderRecordBytes (filter? : Option (List String)) (hdrName : String) :
    CommandElabM Unit := do
  let hdrMap := getC0Headers (← getEnv)
  let some hdrSrc := hdrMap.get? hdrName
    | throwError "c0_header_record_bytes!: unknown C0 header '{hdrName}'"
  elabC0RecordBytes filter? hdrSrc

/-- `c0_record_bytes! [S1, S2] "<C0 source>"`: generate `toBytes`/`fromBytes` record views and
`@[fc_bytes]` / `[grind hom]` lemmas for C0 structs. -/
syntax "c0_record_bytes! " ("[" ident,* "]")? str : command

/-- `c0_decl_and_record_bytes! [pfx] [S1, S2] "<C0 source>"`: elaborate both `c0_record_bytes!`
and `c0_decl!` from a single combined C0 source string. -/
syntax "c0_decl_and_record_bytes! " (ident)? ("[" ident,* "]")? str : command

/-- `c0_header_record_bytes! [S1, S2] "<header.h>"`: generate record-to-bytes views and lemmas
directly from a registered `c0_header!` header. -/
syntax "c0_header_record_bytes! " ("[" ident,* "]")? str : command

elab_rules : command
  | `(c0_record_bytes! $[ [ $ss:ident,* ] ]? $src:str) =>
    elabC0RecordBytes (ss.map fun xs => xs.getElems.toList.map (·.getId.toString)) src.getString
  | `(c0_decl_and_record_bytes! $[$pfx:ident]? $[ [ $ss:ident,* ] ]? $src:str) =>
    elabC0DeclAndRecordBytes (pfx.map (·.getId))
      (ss.map fun xs => xs.getElems.toList.map (·.getId.toString)) src.getString
  | `(c0_header_record_bytes! $[ [ $ss:ident,* ] ]? $hdr:str) =>
    elabC0HeaderRecordBytes (ss.map fun xs => xs.getElems.toList.map (·.getId.toString))
      hdr.getString

end LeanQbe.T.Frontend.C0
