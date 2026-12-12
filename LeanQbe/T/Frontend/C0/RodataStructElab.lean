/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.RodataModule
public import LeanQbe.T.Frontend.C0.ConstStructLower
public import LeanQbe.T.Frontend.C0.BlobElab
public import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Frontend.C0.Elab
public meta import Lean.Elab.Command
public meta import LeanQbe.T.Frontend.C0.RodataModule
public meta import LeanQbe.T.Frontend.C0.ConstStructLower
public meta import LeanQbe.T.Frontend.C0.BlobElab
public meta import LeanQbe.T.Frontend.C0.RecordBytesElab
meta import LeanQbe.T.Frontend.C0.Elab

/-!
# BoringSSL-Style Typed `static const Struct kTable[]` & Slice-Pool Elaborator (`RodataStructElab`)

Provides the strictly additive `c0_rodata_struct_table!` (and alias `c0_rodata_table!`) command
elaborator (`0` `unsafe`, `O(1)` `.olean` `ByteArray`/hex backing — zero `List UInt8` AST growth):

* Supports immutable tables of `c0_record_bytes!` structs containing:
  1. Scalar fields (`u8`/`u16`/`u32`/`u64`/`i8`/`i16`/`i32`/`i64`/`bool`),
  2. Fixed inline arrays (`u8 oid[N]`, `u8 label[N]`, `u32 words[N]`, initialized from `[b0, ...]`
     or string literals `"tls13 "` zero-padded to `N`),
  3. Embedded `(offField, lenField)` slices (`slice(name_off, name_len) := "TLS_AES_..."` or
     `slice(oid_off, oid_len) := [0x60, ...]`) interned into a deduplicated `.rodata` byte/string
     pool (`Table.poolBa` / `Table.poolBytes`, NUL-terminated for strings with exact byte length).
* Emits:
  - `O(1)` packed `Table.ba`, `Table.bytes`, `[grind hom] Table.bytes_length`, `Table.TableWf`,
    `Table.bytes_wf`, plus `Table.poolBa`, `Table.poolBytes`, `Table.poolBytes_length`,
  - Typed pure accessors (`Table.get`, `Table.field_<f>`, `Table.slice`, `Table.slice_<name>`),
  - FrameCalc separation-logic row-focus & scalar-field read lemmas (`Table.at_mem`,
    `Table.at_mem_wf`, `Table.focus_nat`, `Table.focus_u64`, `Table.focus_u32`, `Table.load_<f>`,
    `Table.load_<f>_wp` — all `O(1)` proof terms delegating to `RodataModule`, `<= std3`),
  - Linear-lookup & binary-search specification lemmas (`Table.findBy_<key>`,
    `Table.findBy_<key>_some`, `Table.findBy_<key>_none`, `Table.bsearchBy_<key>_eq`),
  - `RoConst` / `RoDataImage` descriptors (`Table.roConst`, `Table.roConsts`, `Table.roImage`,
    `Table.ppC99`) for `PrintC` C99 `static const` emission and `Asm.Elf64` `.rodata` packing.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.C0

open Lean Elab Command Term Meta
open LeanQbe.T

/-! ## 1. `c0_record_bytes!` Struct Layout Introspection -/

private meta inductive RoSlotKind where
  | pad (bytes : Nat)
  | scalar (bits : Nat)
  | fixedArr (elemBits len : Nat)
  deriving Inhabited

private meta structure RoSlotDesc where
  name : String
  off : Nat
  bytes : Nat
  align : Nat
  kind : RoSlotKind
  deriving Inhabited

private meta structure RoStructDesc where
  sName : Name
  shortName : String
  elemSize : Nat
  elemAlign : Nat
  slots : Array RoSlotDesc
  deriving Inhabited

private meta def evalWhnfNat? (e : Lean.Expr) : MetaM (Option Nat) := do
  let e' ← whnf e
  if let some n := e'.rawNatLit? then
    return some n
  (Meta.evalNat e').run

private meta def decodeFieldType? (ty : Lean.Expr) : MetaM (Option (Nat × Option Nat)) := do
  let ty' ← whnf ty
  if ty'.isAppOfArity ``BitVec 1 then
    let some bits ← evalWhnfNat? (ty'.getArg! 0) | return none
    return some (bits, none)
  if ty'.isAppOfArity ``LeanQbe.T.FC.C0Arr 2 then
    let elemTy ← whnf (ty'.getArg! 0)
    if !elemTy.isAppOfArity ``BitVec 1 then
      return none
    let some elemBits ← evalWhnfNat? (elemTy.getArg! 0) | return none
    let some len ← evalWhnfNat? (ty'.getArg! 1) | return none
    return some (elemBits, some len)
  return none

private meta def resolveRecordStructName (sId : Syntax) : CommandElabM Name := do
  let env ← getEnv
  let ns ← getCurrNamespace
  let raw := sId.getId
  let cands := [ns ++ raw, raw, mkPrivateName env (ns ++ raw), mkPrivateName env raw]
  for cand in cands do
    if env.contains cand && env.contains (cand ++ `toBytes) then
      return cand
  let resolved ← liftCoreM <| realizeGlobalConstNoOverload sId
  if !(← getEnv).contains (resolved ++ `toBytes) then
    throwErrorAt sId
      "c0_rodata_struct_table!: '{resolved}' is not a `c0_record_bytes!` struct (missing `toBytes`)"
  return resolved

private meta def inspectRecordStruct (sId : Syntax) : CommandElabM RoStructDesc := do
  let sName ← resolveRecordStructName sId
  let env ← getEnv
  let some sInfo := getStructureInfo? env sName
    | throwErrorAt sId "c0_rodata_struct_table!: '{sName}' is not a structure"
  if !env.contains (sName ++ `fromBytes) || !env.contains (sName ++ `toBytes_fromBytes) then
    throwErrorAt sId
      "c0_rodata_struct_table!: '{sName}' is missing `fromBytes` or `toBytes_fromBytes`"
  let slots ← liftTermElabM do
    let mut curOff : Nat := 0
    let mut acc : Array RoSlotDesc := #[]
    for fName in sInfo.fieldNames do
      let fStr := fName.toString
      let projName := sName ++ fName
      let some pInfo := env.find? projName
        | throwError "c0_rodata_struct_table!: missing projection '{projName}'"
      let fieldTy ← forallTelescopeReducing pInfo.type fun _ body => pure body
      let some (bits, arrLen?) ← decodeFieldType? fieldTy
        | throwErrorAt sId
            ("c0_rodata_struct_table!: unsupported field '{fStr}' in '{sName}' " ++
              "(expected scalar BitVec 8/16/32/64 or fixed inline scalar array)")
      let hasSlice := env.contains (sName ++ Name.mkSimple ("slice_" ++ fStr))
      if !hasSlice then
        if arrLen?.isSome || bits == 0 || bits % 8 != 0 then
          throwErrorAt sId "c0_rodata_struct_table!: unexpected non-byte padding slot '{fStr}'"
        let padBytes := bits / 8
        acc := acc.push {
          name := fStr, off := curOff, bytes := padBytes, align := 1, kind := .pad padBytes
        }
        curOff := curOff + padBytes
      else
        if bits != 8 && bits != 16 && bits != 32 && bits != 64 then
          throwErrorAt sId
            "c0_rodata_struct_table!: unsupported bit width {bits} on field '{fStr}' in '{sName}'"
        match arrLen? with
        | none =>
          let b := bits / 8
          acc := acc.push {
            name := fStr, off := curOff, bytes := b, align := b, kind := .scalar bits
          }
          curOff := curOff + b
        | some len =>
          let elemB := bits / 8
          let totalB := elemB * len
          acc := acc.push {
            name := fStr, off := curOff, bytes := totalB, align := elemB,
            kind := .fixedArr bits len
          }
          curOff := curOff + totalB
    return acc
  if slots.isEmpty then
    throwErrorAt sId "c0_rodata_struct_table!: struct '{sName}' has 0 slots"
  let elemSize := slots.foldl (fun n sl => n + sl.bytes) 0
  let elemAlign := slots.foldl (fun a sl => max a sl.align) 1
  let shortName := match sName with
    | .str _ s => s
    | _ => sId.getId.toString
  return { sName, shortName, elemSize, elemAlign, slots }

/-! ## 2. Syntax & Pure Compile-Time Packer (Zero `unsafe`) -/

public section

/-- Value assigned to a struct field or `slice(off_fld, len_fld)` in `c0_rodata_struct_table!`. -/
declare_syntax_cat ro_init_val
syntax num : ro_init_val
syntax "-" num : ro_init_val
syntax str : ro_init_val
syntax "[" num,* "]" : ro_init_val
syntax "fn_ptr" "(" str ")" : ro_init_val
syntax "ro_ptr" "(" str ")" : ro_init_val
syntax "ro_ptr" "(" str "," num ")" : ro_init_val
syntax "ro_ptr" "(" str "," "-" num ")" : ro_init_val

/-- Single field or `(offset, len)` pool-slice assignment inside a struct table row. -/
syntax roFieldAssign := ident ("(" ident "," ident ")")? " := " ro_init_val

/-- One brace-enclosed struct row initializer `{ field := val, ... }`. -/
syntax roStructRow := "{" roFieldAssign,* "}"

/-- `c0_rodata_struct_table! TableName : StructType [(sym := "c_sym")] := #[ { ... }, ... ]` -/
syntax (name := c0RodataStructTableCmd)
  "c0_rodata_struct_table! " ident " : " ident ("(" &"sym" " := " str ")")?
    " := " "#[" roStructRow,* "]" : command

/-- Alias `c0_rodata_table!` for `c0_rodata_struct_table!`. -/
syntax (name := c0RodataTableAliasCmd)
  "c0_rodata_table! " ident " : " ident ("(" &"sym" " := " str ")")?
    " := " "#[" roStructRow,* "]" : command

end

private meta inductive ParsedVal where
  | intVal (v : Int)
  | strVal (s : String)
  | numList (ns : List Nat)
  | fnPtrVal (sym : String)
  | roPtrVal (sym : String) (addend : Int)

private meta def parseRoInitVal (stx : TSyntax `ro_init_val) : CommandElabM ParsedVal := do
  match stx with
  | `(ro_init_val| $n:num) => return .intVal (Int.ofNat n.getNat)
  | `(ro_init_val| -$n:num) => return .intVal (-Int.ofNat n.getNat)
  | `(ro_init_val| $s:str) => return .strVal s.getString
  | `(ro_init_val| [ $ns:num,* ]) => return .numList (ns.getElems.toList.map (·.getNat))
  | `(ro_init_val| fn_ptr ( $s:str )) => return .fnPtrVal s.getString
  | `(ro_init_val| ro_ptr ( $s:str )) => return .roPtrVal s.getString 0
  | `(ro_init_val| ro_ptr ( $s:str , $n:num )) =>
    return .roPtrVal s.getString (Int.ofNat n.getNat)
  | `(ro_init_val| ro_ptr ( $s:str , -$n:num )) =>
    return .roPtrVal s.getString (-Int.ofNat n.getNat)
  | _ => throwErrorAt stx "c0_rodata_struct_table!: invalid field initializer value"

private meta def writeScalarLE (buf : Array UInt8) (off bits : Nat) (v : Int) :
    Except String (Array UInt8 × Nat) := do
  let minSigned : Int := -(Int.ofNat (2 ^ (bits - 1)))
  let maxUnsigned : Int := Int.ofNat (2 ^ bits) - 1
  if v < minSigned || v > maxUnsigned then
    throw s!"value {v} out of {bits}-bit signed/unsigned range [{minSigned}, {maxUnsigned}]"
  let word := (BitVec.ofInt bits v).toNat
  let nBytes := bits / 8
  let mut out := buf
  for k in [:nBytes] do
    let byteVal := UInt8.ofNat ((word >>> (8 * k)) &&& 0xff)
    out := out.set! (off + k) byteVal
  return (out, word)

private meta structure PoolState where
  bytes : ByteArray := ByteArray.empty
  strOffsets : Std.HashMap String (Nat × Nat) := {}
  rawOffsets : Std.HashMap (List UInt8) (Nat × Nat) := {}

private meta def internPoolString (st : PoolState) (s : String) : (Nat × Nat) × PoolState :=
  match st.strOffsets.get? s with
  | some pair => (pair, st)
  | none =>
    let off := st.bytes.size
    let utf8 := s.toUTF8
    let len := utf8.size
    let bytes' := (st.bytes ++ utf8).push 0
    ((off, len), { st with bytes := bytes', strOffsets := st.strOffsets.insert s (off, len) })

private meta def internPoolBytes (st : PoolState) (bs : List UInt8) : (Nat × Nat) × PoolState :=
  match st.rawOffsets.get? bs with
  | some pair => (pair, st)
  | none =>
    let off := st.bytes.size
    let len := bs.length
    let bytes' := st.bytes ++ ByteArray.mk bs.toArray
    ((off, len), { st with bytes := bytes', rawOffsets := st.rawOffsets.insert bs (off, len) })

private meta def ppC99ScalarLit (bits word : Nat) : String :=
  if bits == 64 then s!"{word}ULL" else s!"{word}U"

private meta def elabRoCmd (src : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command src "<c0_rodata_struct_table!>" with
  | .ok stx => elabCommand stx
  | .error err =>
    throwError "c0_rodata_struct_table!: generated code failed to parse: {err}\n{src}"

private meta def addHiddenStringDecl (declName : Name) (s : String) : CommandElabM Unit := do
  let decl : Declaration := .defnDecl {
    name := declName
    levelParams := []
    type := mkConst ``String
    value := mkStrLit s
    hints := .regular 0
    safety := .safe
  }
  liftCoreM do
    addDecl decl (forceExpose := false)
    compileDecl decl
    enableRealizationsForConst declName

private meta def deriveSliceAccessorName (offFld lenFld : String) : String :=
  if offFld.endsWith "_off" && lenFld.endsWith "_len" then
    let p1 := String.ofList (offFld.toList.take (offFld.length - 4))
    let p2 := String.ofList (lenFld.toList.take (lenFld.length - 4))
    if !p1.isEmpty && p1 == p2 then p1 else s!"{offFld}_{lenFld}"
  else
    s!"{offFld}_{lenFld}"

private meta structure RoRowAssignState where
  assigned : Std.HashSet String := {}
  scalarVals : Std.HashMap String Int := {}
  arrVals : Std.HashMap String (List Nat) := {}
  relocVals : Std.HashMap String (Bool × String × Int) := {}

private meta def applyRoSliceAssign (desc : RoStructDesc)
    (slotMap : Std.HashMap String RoSlotDesc) (aStx : Syntax)
    (kw offId lenId : Syntax) (vStx : TSyntax `ro_init_val)
    (rowSt : RoRowAssignState) (poolSt : PoolState) (slicePairs : Array (String × String)) :
    CommandElabM (RoRowAssignState × PoolState × Array (String × String)) := do
  let kwStr := kw.getId.toString
  if kwStr != "slice" && kwStr != "bytes_slice" then
    throwErrorAt kw
      "c0_rodata_struct_table!: expected `slice(off_field, len_field) := ...`, got '{kwStr}'"
  let offName := offId.getId.toString
  let lenName := lenId.getId.toString
  if offName == lenName then
    throwErrorAt lenId "c0_rodata_struct_table!: slice offset and length fields must differ"
  let some offSl := slotMap.get? offName
    | throwErrorAt offId "c0_rodata_struct_table!: unknown field '{offName}' in '{desc.sName}'"
  let some lenSl := slotMap.get? lenName
    | throwErrorAt lenId "c0_rodata_struct_table!: unknown field '{lenName}' in '{desc.sName}'"
  if !(offSl.kind matches .scalar _) then
    throwErrorAt offId "c0_rodata_struct_table!: slice offset '{offName}' must be scalar"
  if !(lenSl.kind matches .scalar _) then
    throwErrorAt lenId "c0_rodata_struct_table!: slice length '{lenName}' must be scalar"
  if rowSt.assigned.contains offName || rowSt.assigned.contains lenName then
    throwErrorAt aStx
      "c0_rodata_struct_table!: duplicate assignment to '{offName}' or '{lenName}'"
  let pv ← parseRoInitVal vStx
  let mut nextPool := poolSt
  let (offVal, lenVal) ← match pv with
    | .strVal s =>
      if kwStr == "bytes_slice" then
        let (pair, st') := internPoolBytes poolSt s.toUTF8.data.toList
        nextPool := st'
        pure pair
      else
        let (pair, st') := internPoolString poolSt s
        nextPool := st'
        pure pair
    | .numList ns =>
      let mut bs : List UInt8 := []
      for b in ns do
        if b >= 256 then
          throwErrorAt vStx "c0_rodata_struct_table!: pool byte {b} exceeds 0..255"
        bs := bs ++ [UInt8.ofNat b]
      let (pair, st') := internPoolBytes poolSt bs
      nextPool := st'
      pure pair
    | .intVal _ | .fnPtrVal _ | .roPtrVal _ _ =>
      throwErrorAt vStx
        "c0_rodata_struct_table!: `slice(...)` expects a string literal or `[b0, ...]`"
  let rowSt' : RoRowAssignState := {
    assigned := rowSt.assigned.insert offName |>.insert lenName
    scalarVals := rowSt.scalarVals.insert offName (Int.ofNat offVal)
      |>.insert lenName (Int.ofNat lenVal)
    arrVals := rowSt.arrVals
    relocVals := rowSt.relocVals
  }
  let slicePairs' :=
    if slicePairs.contains (offName, lenName) then slicePairs
    else slicePairs.push (offName, lenName)
  return (rowSt', nextPool, slicePairs')

private meta def applyRoFieldAssign (desc : RoStructDesc)
    (slotMap : Std.HashMap String RoSlotDesc) (fId : Syntax) (vStx : TSyntax `ro_init_val)
    (rowSt : RoRowAssignState) : CommandElabM RoRowAssignState := do
  let fName := fId.getId.toString
  let some sl := slotMap.get? fName
    | throwErrorAt fId "c0_rodata_struct_table!: unknown field '{fName}' in '{desc.sName}'"
  if rowSt.assigned.contains fName then
    throwErrorAt fId "c0_rodata_struct_table!: duplicate assignment to field '{fName}'"
  let assigned' := rowSt.assigned.insert fName
  let pv ← parseRoInitVal vStx
  match sl.kind with
  | .pad _ => unreachable!
  | .scalar bits =>
    match pv with
    | .intVal v =>
      return { rowSt with assigned := assigned', scalarVals := rowSt.scalarVals.insert fName v }
    | .fnPtrVal sym =>
      if bits != 64 then
        throwErrorAt vStx
          "c0_rodata_struct_table!: `fn_ptr(...)` requires a 64-bit pointer field '{fName}'"
      return {
        rowSt with
        assigned := assigned', relocVals := rowSt.relocVals.insert fName (true, sym, 0)
      }
    | .roPtrVal sym addend =>
      if bits != 64 then
        throwErrorAt vStx
          "c0_rodata_struct_table!: `ro_ptr(...)` requires a 64-bit pointer field '{fName}'"
      return {
        rowSt with
        assigned := assigned', relocVals := rowSt.relocVals.insert fName (false, sym, addend)
      }
    | _ =>
      throwErrorAt vStx
        "c0_rodata_struct_table!: scalar field '{fName}' expects an integer or pointer literal"
  | .fixedArr elemBits len =>
    match pv with
    | .numList ns =>
      if ns.length > len then
        throwErrorAt vStx
          ("c0_rodata_struct_table!: array '{fName}' initializer has " ++
            s!"{ns.length} > {len} elements")
      let padded := ns ++ List.replicate (len - ns.length) 0
      return { rowSt with assigned := assigned', arrVals := rowSt.arrVals.insert fName padded }
    | .strVal s =>
      if elemBits != 8 then
        throwErrorAt vStx
          "c0_rodata_struct_table!: string initializer on '{fName}' requires 8-bit array"
      let raw := s.toUTF8.data.toList.map (·.toNat)
      if raw.length > len then
        throwErrorAt vStx
          ("c0_rodata_struct_table!: string literal ({raw.length} bytes) exceeds " ++
            s!"'{fName}[{len}]'")
      let padded := raw ++ List.replicate (len - raw.length) 0
      return { rowSt with assigned := assigned', arrVals := rowSt.arrVals.insert fName padded }
    | .intVal _ | .fnPtrVal _ | .roPtrVal _ _ =>
      throwErrorAt vStx
        "c0_rodata_struct_table!: array field '{fName}' expects `[...]` or string literal"

private meta def encodeRoRow (desc : RoStructDesc) (rowStx : Syntax)
    (rowSt : RoRowAssignState) : CommandElabM (Array UInt8 × String × List RoRelocEntry) := do
  let mut rowBuf : Array UInt8 := Array.replicate desc.elemSize 0
  let mut rowCFields : List String := []
  let mut rowRelocs : List RoRelocEntry := []
  for sl in desc.slots do
    match sl.kind with
    | .pad _ => pure ()
    | .scalar bits =>
      if let some (isCode, sym, addend) := rowSt.relocVals.get? sl.name then
        rowRelocs := rowRelocs ++ [{ off := sl.off, sym, isCode, addend := Int64.ofInt addend }]
        let cExpr :=
          if isCode then s!"(uint64_t)(uintptr_t)&{sym}"
          else if addend == 0 then s!"(uint64_t)(uintptr_t)&{sym}"
          else s!"(uint64_t)((uintptr_t)&{sym} + ({addend}LL))"
        rowCFields := rowCFields ++ [s!".{sl.name} = {cExpr}"]
      else
        let v := rowSt.scalarVals.getD sl.name 0
        match writeScalarLE rowBuf sl.off bits v with
        | .ok (rowBuf', word) =>
          rowBuf := rowBuf'
          rowCFields := rowCFields ++ [s!".{sl.name} = {ppC99ScalarLit bits word}"]
        | .error err =>
          throwErrorAt rowStx "c0_rodata_struct_table!: field '{sl.name}': {err}"
    | .fixedArr elemBits len =>
      let vals := rowSt.arrVals.getD sl.name (List.replicate len 0)
      let elemB := elemBits / 8
      let mut cElems : List String := []
      for idx in [:len] do
        let item := vals[idx]?.getD 0
        match writeScalarLE rowBuf (sl.off + elemB * idx) elemBits (Int.ofNat item) with
        | .ok (rowBuf', word) =>
          rowBuf := rowBuf'
          cElems := cElems ++ [ppC99ScalarLit elemBits word]
        | .error err =>
          throwErrorAt rowStx "c0_rodata_struct_table!: field '{sl.name}[{idx}]': {err}"
      rowCFields :=
        rowCFields ++ [s!".{sl.name} = " ++ "{ " ++ String.intercalate ", " cElems ++ " }"]
  return (rowBuf, "{ " ++ String.intercalate ", " rowCFields ++ " }", rowRelocs)

private meta def packRoTableRows (desc : RoStructDesc)
    (rowStxs : Array (TSyntax ``roStructRow)) :
    CommandElabM
      (ByteArray × ByteArray × List String × Array (String × String) × List RoRelocEntry) := do
  let mut slotMap : Std.HashMap String RoSlotDesc := {}
  for sl in desc.slots do
    if !(sl.kind matches .pad _) then
      slotMap := slotMap.insert sl.name sl
  let mut tableArr : Array UInt8 := #[]
  let mut poolSt : PoolState := {}
  let mut cInits : List String := []
  let mut slicePairs : Array (String × String) := #[]
  let mut allRelocs : List RoRelocEntry := []
  let mut rowIdx : Nat := 0
  for rowStx in rowStxs do
    let `(roStructRow| { $assigns:roFieldAssign,* }) := rowStx
      | throwErrorAt rowStx "c0_rodata_struct_table!: malformed row syntax"
    let mut rowSt : RoRowAssignState := {}
    for aStx in assigns.getElems do
      match aStx with
      | `(roFieldAssign| $kw:ident ( $offId:ident , $lenId:ident ) := $vStx:ro_init_val) =>
        let (rowSt', poolSt', slicePairs') ←
          applyRoSliceAssign desc slotMap aStx kw offId lenId vStx rowSt poolSt slicePairs
        rowSt := rowSt'
        poolSt := poolSt'
        slicePairs := slicePairs'
      | `(roFieldAssign| $fId:ident := $vStx:ro_init_val) =>
        rowSt ← applyRoFieldAssign desc slotMap fId vStx rowSt
      | _ => throwErrorAt aStx "c0_rodata_struct_table!: malformed field assignment"
    let (rowBuf, cInit, rowRelocs) ← encodeRoRow desc rowStx rowSt
    let rowBase := rowIdx * desc.elemSize
    allRelocs := allRelocs ++ rowRelocs.map fun r => { r with off := rowBase + r.off }
    tableArr := tableArr ++ rowBuf
    cInits := cInits ++ [cInit]
    rowIdx := rowIdx + 1
  return (ByteArray.mk tableArr, poolSt.bytes, cInits, slicePairs, allRelocs)

private meta def mkRoFocusThm (nm sRef suffix idxBinder addrExpr getIdx idxArg helper : String)
    (elemSize count : Nat) : String :=
  let _ := (elemSize, count)
  s!"theorem {nm}.{suffix} " ++ "{base : BitVec 64} {bs : List UInt8}\n" ++
  "    {R : Mem 64 → Prop} {m : Mem 64}\n" ++
  s!"    (hwf : {nm}.TableWf bs) (hm : (LeanQbe.T.bytes base bs ⋆ R) m)\n" ++
  s!"    {idxBinder} :\n" ++
  s!"    ∃ R' : Mem 64 → Prop,\n" ++
  s!"      (LeanQbe.T.bytes ({addrExpr})\n" ++
  s!"        ({sRef}.toBytes ({nm}.get {getIdx})) ⋆ R') m ∧\n" ++
  s!"      ∀ m', (LeanQbe.T.bytes ({addrExpr})\n" ++
  s!"        ({sRef}.toBytes ({nm}.get {getIdx})) ⋆ R') m' →\n" ++
  s!"        (LeanQbe.T.bytes base bs ⋆ R) m' := by\n" ++
  s!"  rw [hwf.eq_bytes] at hm ⊢\n" ++
  s!"  exact LeanQbe.T.Frontend.C0.{helper} {nm}.bytes_length (by decide)\n" ++
  s!"    {sRef}.toBytes_fromBytes hm {idxArg} hi"

private meta def emitRoTableCore (nm sRef : String) (desc : RoStructDesc) (count : Nat)
    (tableBa poolBa : ByteArray) : CommandElabM String := do
  let byteLen := count * desc.elemSize
  let poolByteLen := poolBa.size
  let ns ← getCurrNamespace
  let tblBaseName := ns ++ Name.mkSimple nm
  addHiddenStringDecl (Lean.Name.str tblBaseName "hex") (encodeHexLower tableBa)
  if poolByteLen > 0 then
    addHiddenStringDecl (Lean.Name.str tblBaseName "poolHex") (encodeHexLower poolBa)
  -- Emit `Table.ba` first so we can check whether the enclosing section is `public`.
  elabRoCmd <|
    s!"def {nm}.ba : ByteArray :=\n" ++
    s!"  LeanQbe.T.Frontend.C0.hexDecodeExact {byteLen} {nm}.hex"
  let isPub := (← getEnv).contains (tblBaseName ++ `ba)
  let exp := if isPub then "@[expose] " else ""
  let grindAttr := if isPub then "grind hom" else "local grind hom"
  let poolCmds : List String :=
    if poolByteLen > 0 then
      [ s!"def {nm}.poolBa : ByteArray :=\n" ++
        s!"  LeanQbe.T.Frontend.C0.hexDecodeExact {poolByteLen} {nm}.poolHex"
      , s!"def {nm}.poolBytes : List UInt8 := {nm}.poolBa.data.toList"
      , s!"@[reducible] def {nm}.poolByteLen : Nat := {poolByteLen}"
      , s!"theorem {nm}.poolBytes_length : {nm}.poolBytes.length = {poolByteLen} :=\n" ++
        s!"  LeanQbe.T.Frontend.C0.hexDecodeExact_toList_length {poolByteLen} {nm}.poolHex"
      , s!"attribute [{grindAttr}] {nm}.poolBytes_length"
      ]
    else
      [ s!"{exp}def {nm}.poolBa : ByteArray := ByteArray.empty"
      , s!"{exp}def {nm}.poolBytes : List UInt8 := []"
      , s!"@[reducible] def {nm}.poolByteLen : Nat := 0"
      , s!"theorem {nm}.poolBytes_length : {nm}.poolBytes.length = 0 := rfl"
      ]
  let slotDecodes : List String := desc.slots.toList.map fun sl =>
    let sliceExpr :=
      if sl.off == 0 then s!"(bs.take {sl.bytes})"
      else s!"((bs.drop {sl.off}).take {sl.bytes})"
    match sl.kind with
    | .pad padBytes => s!"(BitVec.ofInt {8 * padBytes} (Int.ofBytes {sliceExpr}))"
    | .scalar bits => s!"(BitVec.ofInt {bits} (Int.ofBytes {sliceExpr}))"
    | .fixedArr elemBits len =>
      s!"(LeanQbe.T.FC.c0ArrFromBytes (LeanQbe.T.FC.c0ScalarFromBytes {elemBits}) " ++
      s!"{elemBits / 8} {len} {sliceExpr})"
  let mkArgsStr := String.intercalate "\n    " slotDecodes
  let coreCmds : List String :=
    [ s!"def {nm}.bytes : List UInt8 := {nm}.ba.data.toList"
    , s!"@[reducible] def {nm}.count : Nat := {count}"
    , s!"@[reducible] def {nm}.elemSize : Nat := {desc.elemSize}"
    , s!"@[reducible] def {nm}.elemAlign : Nat := {desc.elemAlign}"
    , s!"@[reducible] def {nm}.byteLen : Nat := {byteLen}"
    , s!"theorem {nm}.bytes_length : {nm}.bytes.length = {byteLen} :=\n" ++
      s!"  LeanQbe.T.Frontend.C0.hexDecodeExact_toList_length {byteLen} {nm}.hex"
    , s!"attribute [{grindAttr}] {nm}.bytes_length"
    , s!"structure {nm}.TableWf (bs : List UInt8) : Prop where\n" ++
      s!"  eq_bytes : bs = {nm}.bytes"
    , s!"theorem {nm}.TableWf.length_eq " ++ "{bs : List UInt8} " ++
      s!"(h : {nm}.TableWf bs) :\n    bs.length = {byteLen} := by\n" ++
      s!"  rw [h.eq_bytes]; exact {nm}.bytes_length"
    , s!"theorem {nm}.bytes_wf : {nm}.TableWf {nm}.bytes := ⟨rfl⟩"
    ] ++ poolCmds ++
    [ s!"{exp}def {nm}.slice (off len : Nat) : List UInt8 :=\n" ++
      s!"  ({nm}.poolBytes.drop off).take len"
    , s!"{exp}def {nm}.entryBytes (i : Nat) : List UInt8 :=\n" ++
      s!"  LeanQbe.T.Frontend.C0.roTableEntryBytes {nm}.bytes {desc.elemSize} i"
    , s!"{exp}def {nm}.get (i : Nat) : {sRef} :=\n" ++
      s!"  let bs := {nm}.entryBytes i\n  {sRef}.mk\n    {mkArgsStr}"
    , s!"theorem {nm}.get_eq_fromBytes (i : Nat) :\n" ++
      s!"    {nm}.get i = {sRef}.fromBytes ({nm}.entryBytes i) := rfl"
    , s!"theorem {nm}.entryBytes_length (i : Nat) (hi : i < {count}) :\n" ++
      s!"    ({nm}.entryBytes i).length = {desc.elemSize} :=\n" ++
      s!"  LeanQbe.T.Frontend.C0.roTableEntryBytes_length {nm}.bytes_length hi"
    , s!"theorem {nm}.toBytes_get (i : Nat) (hi : i < {count}) :\n" ++
      s!"    {sRef}.toBytes ({nm}.get i) = {nm}.entryBytes i :=\n" ++
      s!"  {sRef}.toBytes_fromBytes ({nm}.entryBytes i) ({nm}.entryBytes_length i hi)"
    , s!"theorem {nm}.at_mem " ++ "{base : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}\n" ++
      s!"    (hm : (LeanQbe.T.bytes base {nm}.bytes ⋆ R) m) (i : Nat) (hi : i < {count}) :\n" ++
      s!"    (LeanQbe.T.bytes (base + BitVec.ofNat 64 ({desc.elemSize} * i))\n" ++
      s!"        ({sRef}.toBytes ({nm}.get i)) ⋆\n" ++
      s!"      ((LeanQbe.T.bytes base ({nm}.bytes.take ({desc.elemSize} * i)) ⋆\n" ++
      s!"        LeanQbe.T.bytes\n" ++
      s!"          (base + BitVec.ofNat 64 ({desc.elemSize} * i + {desc.elemSize}))\n" ++
      s!"          ({nm}.bytes.drop ({desc.elemSize} * i + {desc.elemSize}))) ⋆ R)) m :=\n" ++
      s!"  LeanQbe.T.Frontend.C0.roTable_at_mem {nm}.bytes_length (by decide)\n" ++
      s!"    {sRef}.toBytes_fromBytes hm i hi"
    , s!"theorem {nm}.at_mem_wf " ++ "{base : BitVec 64} {bs : List UInt8}\n" ++
      "    {R : Mem 64 → Prop} {m : Mem 64}\n" ++
      s!"    (hwf : {nm}.TableWf bs) (hm : (LeanQbe.T.bytes base bs ⋆ R) m)\n" ++
      s!"    (i : Nat) (hi : i < {count}) :\n" ++
      s!"    (LeanQbe.T.bytes (base + BitVec.ofNat 64 ({desc.elemSize} * i))\n" ++
      s!"        ({sRef}.toBytes ({nm}.get i)) ⋆\n" ++
      s!"      ((LeanQbe.T.bytes base (bs.take ({desc.elemSize} * i)) ⋆\n" ++
      s!"        LeanQbe.T.bytes\n" ++
      s!"          (base + BitVec.ofNat 64 ({desc.elemSize} * i + {desc.elemSize}))\n" ++
      s!"          (bs.drop ({desc.elemSize} * i + {desc.elemSize}))) ⋆ R)) m := by\n" ++
      s!"  rw [hwf.eq_bytes] at hm ⊢\n  exact {nm}.at_mem hm i hi"
    , mkRoFocusThm nm sRef "focus_nat" s!"(i : Nat) (hi : i < {count})"
        s!"base + BitVec.ofNat 64 ({desc.elemSize} * i)" "i" "i" "roTable_focus_nat"
        desc.elemSize count
    , mkRoFocusThm nm sRef "focus_u64" s!"(idx : BitVec 64) (hi : idx.toNat < {count})"
        s!"base + idx * BitVec.ofNat 64 {desc.elemSize}" "idx.toNat" "idx"
        "roTable_focus_u64" desc.elemSize count
    , mkRoFocusThm nm sRef "focus_u32" s!"(idx : BitVec 32) (hi : idx.toNat < {count})"
        s!"base + idx.setWidth 64 * BitVec.ofNat 64 {desc.elemSize}" "idx.toNat" "idx"
        "roTable_focus_u32" desc.elemSize count
    ]
  for cmdSrc in coreCmds do
    elabRoCmd cmdSrc
  return exp

private meta def emitRoFieldAndSliceDecls (nm sRef exp : String) (desc : RoStructDesc)
    (count : Nat) (slicePairs : Array (String × String)) :
    CommandElabM (Option (String × Nat)) := do
  let mut firstScalar? : Option (String × Nat) := none
  for sl in desc.slots do
    match sl.kind with
    | .pad _ => pure ()
    | .fixedArr elemBits len =>
      elabRoCmd <|
        s!"{exp}def {nm}.field_{sl.name} (i : Nat) :\n" ++
        s!"    LeanQbe.T.FC.C0Arr (BitVec {elemBits}) {len} :=\n" ++
        s!"  ({nm}.get i).{sl.name}"
    | .scalar bits =>
      if firstScalar?.isNone then
        firstScalar? := some (sl.name, bits)
      elabRoCmd <|
        s!"{exp}def {nm}.field_{sl.name} (i : Nat) : BitVec {bits} :=\n" ++
        s!"  ({nm}.get i).{sl.name}"
      let slicePfStr := s!"{sRef}.slice_{sl.name}"
      elabRoCmd <|
        s!"theorem {nm}.load_{sl.name} " ++
        "{base addr : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}\n" ++
        s!"    (hwf : {nm}.TableWf bs) (hm : (LeanQbe.T.bytes base bs ⋆ R) m)\n" ++
        s!"    (i : Nat) (hi : i < {count})\n" ++
        s!"    (hAddr : addr = base + BitVec.ofNat 64 ({desc.elemSize} * i + {sl.off})) :\n" ++
        s!"    LeanQbe.T.loadVal m (LeanQbe.T.Ty.bits {bits}) addr =\n" ++
        s!"      some ({nm}.field_{sl.name} i) := by\n" ++
        s!"  rw [hwf.eq_bytes] at hm\n" ++
        s!"  exact LeanQbe.T.Frontend.C0.roTable_loadVal_field (bits := {bits})\n" ++
        s!"    (fOff := {sl.off}) (proj := {sRef}.{sl.name}) (by decide) {nm}.bytes_length\n" ++
        s!"    (by decide) {sRef}.toBytes_fromBytes {slicePfStr} (by decide) hm i hi hAddr"
      elabRoCmd <|
        s!"theorem {nm}.load_{sl.name}_wp " ++
        "{Γ : LeanQbe.T.Env} {rs : List LeanQbe.T.Ty}\n" ++
        "    {Q : LeanQbe.T.Post rs} {X : LeanQbe.T.XPost} {base : BitVec 64}\n" ++
        "    {a : LeanQbe.T.Arg LeanQbe.T.Val LeanQbe.T.i64}\n" ++
        s!"    " ++ "{k : LeanQbe.T.Val (LeanQbe.T.Ty.bits " ++ s!"{bits}" ++ ") →\n" ++
        "      LeanQbe.T.Expr LeanQbe.T.Val LeanQbe.T.Cont rs}\n" ++
        "    {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}\n" ++
        s!"    (hwf : {nm}.TableWf bs) (hm : (LeanQbe.T.bytes base bs ⋆ R) m)\n" ++
        s!"    (i : Nat) (hi : i < {count})\n" ++
        s!"    (hAddr : a.val = base + BitVec.ofNat 64 ({desc.elemSize} * i + {sl.off}))\n" ++
        s!"    (hk : LeanQbe.T.wp Γ Q X (k ({nm}.field_{sl.name} i)) m) :\n" ++
        s!"    LeanQbe.T.wp Γ Q X (.load (LeanQbe.T.Ty.bits {bits}) a k) m := by\n" ++
        s!"  rw [hwf.eq_bytes] at hm\n" ++
        s!"  exact LeanQbe.T.Frontend.C0.roTable_load_field_wp (bits := {bits})\n" ++
        s!"    (fOff := {sl.off}) (proj := {sRef}.{sl.name}) (by decide) {nm}.bytes_length\n" ++
        s!"    (by decide) {sRef}.toBytes_fromBytes {slicePfStr} (by decide) hm i hi hAddr hk"
      elabRoCmd <|
        s!"theorem {nm}.load_{sl.name}_ro " ++
        "{ro : LeanQbe.T.RoState} {base addr : BitVec 64}\n" ++
        "    {bs : List UInt8} {R_ro : Mem 64 → Prop} {m : Mem 64}\n" ++
        s!"    (hwf : {nm}.TableWf bs) (hdisj : m.inter ro.mem = ∅)\n" ++
        "    (hro : (LeanQbe.T.bytes base bs ⋆ R_ro) ro.mem)\n" ++
        s!"    (i : Nat) (hi : i < {count})\n" ++
        s!"    (hAddr : addr = base + BitVec.ofNat 64 ({desc.elemSize} * i + {sl.off})) :\n" ++
        s!"    LeanQbe.T.loadVal (LeanQbe.T.roLoadMem ro.mem m) (LeanQbe.T.Ty.bits {bits}) " ++
        "addr =\n" ++
        s!"      some ({nm}.field_{sl.name} i) := by\n" ++
        s!"  rw [hwf.eq_bytes] at hro\n" ++
        s!"  exact LeanQbe.T.Frontend.C0.roTable_loadVal_roLoadMem (bits := {bits})\n" ++
        s!"    (fOff := {sl.off}) (proj := {sRef}.{sl.name}) (by decide) {nm}.bytes_length\n" ++
        s!"    (by decide) {sRef}.toBytes_fromBytes {slicePfStr} (by decide) hdisj hro i hi hAddr"
      elabRoCmd <|
        s!"theorem {nm}.load_{sl.name}_wpRo " ++
        "{ro : LeanQbe.T.RoState} {Γ : LeanQbe.T.Env}\n" ++
        "    {rs : List LeanQbe.T.Ty} {Q : LeanQbe.T.Post rs} {X : LeanQbe.T.XPost}\n" ++
        "    {base : BitVec 64} {a : LeanQbe.T.Arg LeanQbe.T.Val LeanQbe.T.i64}\n" ++
        s!"    " ++ "{k : LeanQbe.T.Val (LeanQbe.T.Ty.bits " ++ s!"{bits}" ++ ") →\n" ++
        "      LeanQbe.T.Expr LeanQbe.T.Val LeanQbe.T.Cont rs}\n" ++
        "    {bs : List UInt8} {R_ro : Mem 64 → Prop} {m : Mem 64}\n" ++
        s!"    (hwf : {nm}.TableWf bs) (hdisj : m.inter ro.mem = ∅)\n" ++
        "    (hro : (LeanQbe.T.bytes base bs ⋆ R_ro) ro.mem)\n" ++
        s!"    (i : Nat) (hi : i < {count})\n" ++
        s!"    (hAddr : a.val = base + BitVec.ofNat 64 ({desc.elemSize} * i + {sl.off}))\n" ++
        s!"    (hk : LeanQbe.T.wpRo ro Γ Q X (k ({nm}.field_{sl.name} i)) m) :\n" ++
        s!"    LeanQbe.T.wpRo ro Γ Q X (.load (LeanQbe.T.Ty.bits {bits}) a k) m := by\n" ++
        s!"  rw [hwf.eq_bytes] at hro\n" ++
        s!"  exact LeanQbe.T.Frontend.C0.roTable_load_field_wpRo (bits := {bits})\n" ++
        s!"    (fOff := {sl.off}) (proj := {sRef}.{sl.name}) (by decide) {nm}.bytes_length\n" ++
        s!"    (by decide) {sRef}.toBytes_fromBytes {slicePfStr} (by decide)\n" ++
        "    hdisj hro i hi hAddr hk"
  let mut usedSliceNames : Std.HashSet String := {}
  for (offFld, lenFld) in slicePairs do
    let baseAcc := deriveSliceAccessorName offFld lenFld
    let accName := if usedSliceNames.contains baseAcc then s!"{offFld}_{lenFld}" else baseAcc
    usedSliceNames := usedSliceNames.insert accName
    elabRoCmd <|
      s!"{exp}def {nm}.slice_{accName} (i : Nat) : List UInt8 :=\n" ++
      s!"  {nm}.slice ({nm}.field_{offFld} i).toNat ({nm}.field_{lenFld} i).toNat"
  return firstScalar?

private meta def formatRodataItemSrc : RodataItem → String
  | .bytes bs =>
    let hex := encodeHexLower bs
    s!"LeanQbe.T.RodataItem.bytes (LeanQbe.T.Frontend.C0.hexDecodeExact {bs.size} {reprStr hex})"
  | .zero n => s!"LeanQbe.T.RodataItem.zero {n}"
  | .fnPtr sym => s!"LeanQbe.T.RodataItem.fnPtr {reprStr sym}"
  | .roPtr sym add => s!"LeanQbe.T.RodataItem.roPtr {reprStr sym} (Int64.ofInt ({add.toInt}))"

private meta def emitRoLookupAndC99Decls (nm cSym exp : String) (desc : RoStructDesc)
    (count poolByteLen : Nat) (tableBa : ByteArray) (cInits : List String)
    (firstScalar? : Option (String × Nat)) (relocs : List RoRelocEntry) :
    CommandElabM Unit := do
  if let some (keyFld, keyBits) := firstScalar? then
    let findFn := s!"{nm}.findBy_{keyFld}"
    elabRoCmd <|
      s!"{exp}def {findFn} (target : BitVec {keyBits}) : Option Nat :=\n" ++
      s!"  LeanQbe.T.Frontend.C0.roLinearFind {count} {nm}.field_{keyFld} target"
    elabRoCmd <|
      s!"theorem {findFn}_some " ++ "{target : BitVec " ++ s!"{keyBits}" ++ "} {idx : Nat}\n" ++
      s!"    (h : {findFn} target = some idx) :\n" ++
      s!"    idx < {count} ∧ {nm}.field_{keyFld} idx = target ∧\n" ++
      s!"      ∀ j < idx, {nm}.field_{keyFld} j ≠ target :=\n" ++
      s!"  LeanQbe.T.Frontend.C0.roLinearFind_some h"
    elabRoCmd <|
      s!"theorem {findFn}_none " ++ "{target : BitVec " ++ s!"{keyBits}" ++ "}\n" ++
      s!"    (h : {findFn} target = none) :\n" ++
      s!"    ∀ j < {count}, {nm}.field_{keyFld} j ≠ target :=\n" ++
      s!"  LeanQbe.T.Frontend.C0.roLinearFind_none h"
    elabRoCmd <|
      s!"theorem {nm}.bsearchBy_{keyFld}_eq " ++
      "{target : BitVec " ++ s!"{keyBits}" ++ "} {lo : Nat}\n" ++
      s!"    (hSorted : LeanQbe.T.Frontend.C0.RoSortedKeys {count} {nm}.field_{keyFld})\n" ++
      s!"    (hLoLe : lo ≤ {count})\n" ++
      s!"    (hBelow : ∀ j < lo, {nm}.field_{keyFld} j < target)\n" ++
      s!"    (hAbove : ∀ j, lo ≤ j → j < {count} → ¬({nm}.field_{keyFld} j < target)) :\n" ++
      s!"    {findFn} target =\n" ++
      s!"      if lo < {count} then\n" ++
      s!"        if {nm}.field_{keyFld} lo = target then some lo else none\n" ++
      s!"      else none :=\n" ++
      s!"  LeanQbe.T.Frontend.C0.roBsearch_converged_eq_linear hSorted hLoLe hBelow hAbove"
  let cInitsListLit := "[" ++ String.intercalate ", " (cInits.map reprStr) ++ "]"
  let cSymLit := reprStr cSym
  let cTypeLit := reprStr desc.shortName
  let poolSymLit := reprStr (cSym ++ "_pool")
  elabRoCmd s!"{exp}def {nm}.cSym : String := {cSymLit}"
  elabRoCmd s!"{exp}def {nm}.cInits : List String := {cInitsListLit}"
  elabRoCmd <|
    s!"{exp}def {nm}.roConst : LeanQbe.T.Frontend.C0.RoConst :=\n" ++
    s!"  .structTable {cSymLit} {cTypeLit} {desc.elemSize} {desc.elemAlign}\n" ++
    s!"    {count} {nm}.ba {nm}.cInits"
  if poolByteLen > 0 then
    elabRoCmd <|
      s!"{exp}def {nm}.poolRoConst : LeanQbe.T.Frontend.C0.RoConst :=\n" ++
      s!"  .blob {poolSymLit} 1 {nm}.poolBa"
    elabRoCmd <|
      s!"{exp}def {nm}.roConsts : List LeanQbe.T.Frontend.C0.RoConst :=\n" ++
      s!"  [{nm}.roConst, {nm}.poolRoConst]"
  else
    elabRoCmd <|
      s!"{exp}def {nm}.roConsts : List LeanQbe.T.Frontend.C0.RoConst :=\n" ++
      s!"  [{nm}.roConst]"
  elabRoCmd <|
    s!"{exp}def {nm}.roImage : LeanQbe.T.Frontend.C0.RoDataImage :=\n" ++
    s!"  LeanQbe.T.Frontend.C0.RoDataImage.pack {nm}.roConsts"
  elabRoCmd <|
    s!"{exp}def {nm}.ppC99 : String :=\n" ++
    s!"  {nm}.roImage.ppC99Consts"
  if relocs.isEmpty then
    elabRoCmd <|
      s!"{exp}def {nm}.rodataDef : LeanQbe.T.RodataDef :=\n" ++
      s!"  LeanQbe.T.RodataDef.ofBytes {nm}.cSym {nm}.ba {desc.elemAlign} false"
  else
    let items ← match bytesAndRelocsToItems tableBa relocs with
      | .ok is => pure is
      | .error err => throwError "c0_rodata_struct_table!: {err}"
    let itemsSrc := "[" ++ String.intercalate ", " (items.map formatRodataItemSrc) ++ "]"
    elabRoCmd <|
      s!"{exp}def {nm}.rodataDef : LeanQbe.T.RodataDef :=\n" ++
      s!"  LeanQbe.T.RodataDef.mk {nm}.cSym {desc.elemAlign} {itemsSrc} false"
  if poolByteLen > 0 then
    elabRoCmd <|
      s!"{exp}def {nm}.poolRodataDef : LeanQbe.T.RodataDef :=\n" ++
      s!"  LeanQbe.T.RodataDef.ofBytes ({nm}.cSym ++ \"_pool\") {nm}.poolBa 1 false"
    elabRoCmd <|
      s!"{exp}def {nm}.rodataDefs : List LeanQbe.T.RodataDef :=\n" ++
      s!"  [{nm}.rodataDef, {nm}.poolRodataDef]"
  else
    elabRoCmd <|
      s!"{exp}def {nm}.rodataDefs : List LeanQbe.T.RodataDef :=\n" ++
      s!"  [{nm}.rodataDef]"
  if relocs.isEmpty then
    elabRoCmd <|
      s!"theorem {nm}.rodataDef_evalBytes : {nm}.rodataDef.evalBytes = {nm}.bytes := by\n" ++
      s!"  simp [{nm}.rodataDef, LeanQbe.T.RodataDef.ofBytes, LeanQbe.T.RodataDef.evalBytes,\n" ++
      s!"    LeanQbe.T.RodataItem.listEvalBytes, LeanQbe.T.RodataItem.evalBytes, {nm}.bytes]"
    elabRoCmd <|
      s!"theorem {nm}.rodataDef_alignOk : {nm}.rodataDef.alignOk = true := by\n" ++
      s!"  dsimp only [{nm}.rodataDef, LeanQbe.T.RodataDef.ofBytes]\n" ++
      "  decide"
  else
    elabRoCmd <|
      s!"theorem {nm}.rodataDef_alignOk : {nm}.rodataDef.alignOk = true := by\n" ++
      s!"  dsimp only [{nm}.rodataDef]\n" ++
      "  decide"
    elabRoCmd <|
      s!"theorem {nm}.rodataDef_hasRelocs : {nm}.rodataDef.hasRelocs = true := by\n" ++
      s!"  dsimp only [{nm}.rodataDef]\n" ++
      "  decide"

public meta def elabRodataStructTableCore (tblId sId : Syntax)
    (symOpt? : Option (TSyntax `str))
    (rowStxs : Array (TSyntax ``roStructRow)) : CommandElabM Unit := do
  let nm := tblId.getId.toString
  let cSym := match symOpt? with
    | some s => s.getString
    | none => nm
  if rowStxs.isEmpty then
    throwErrorAt tblId "c0_rodata_struct_table!: table '{nm}' must contain at least 1 row"
  let desc ← inspectRecordStruct sId
  let (tableBa, poolBa, cInits, slicePairs, relocs) ← packRoTableRows desc rowStxs
  let sRef := sId.getId.toString
  let exp ← emitRoTableCore nm sRef desc rowStxs.size tableBa poolBa
  let firstScalar? ← emitRoFieldAndSliceDecls nm sRef exp desc rowStxs.size slicePairs
  emitRoLookupAndC99Decls nm cSym exp desc rowStxs.size poolBa.size tableBa cInits
    firstScalar? relocs

@[command_elab c0RodataStructTableCmd]
public meta def elabC0RodataStructTable : CommandElab := fun stx => do
  let `(c0RodataStructTableCmd|
      c0_rodata_struct_table! $tblId:ident : $sId:ident
        $[(sym := $symStr?:str)]? := #[ $rows:roStructRow,* ]) := stx
    | throwUnsupportedSyntax
  elabRodataStructTableCore tblId sId symStr? rows.getElems

@[command_elab c0RodataTableAliasCmd]
public meta def elabC0RodataTableAlias : CommandElab := fun stx => do
  let `(c0RodataTableAliasCmd|
      c0_rodata_table! $tblId:ident : $sId:ident
        $[(sym := $symStr?:str)]? := #[ $rows:roStructRow,* ]) := stx
    | throwUnsupportedSyntax
  elabRodataStructTableCore tblId sId symStr? rows.getElems

end LeanQbe.T.Frontend.C0
