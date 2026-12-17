module

public import LeanQbe.T.Frontend.C0.LowerBase
import Std.Data.HashSet.Basic

/-!
# C0 Top-Level `static const` Struct & Relocatable `.data.rel.ro` Lowering

Packs top-level `static const` structs, unions, arrays, and function-pointer tables
(`Decl.constStruct` and struct/pointer/fn-ptr `Decl.constTable`s) into SysV LP64-exact `RodataDef`
items (`.bytes`, `.zero`, `.fnPtr`, `.roPtr`), and collects address-taken function symbols so
`pruneInline` retains them.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

namespace LeanQbe.T.Frontend.C0

open LeanQbe.T

public section

/-- A single 8-byte relocation entry within a flat byte buffer. -/
structure RoRelocEntry : Type where
  off : Nat
  sym : Sym
  isCode : Bool
  addend : Int64 := 0

end

/-! ## Compact Manual `Inhabited`, `BEq`, and `Repr` Instances (Opaque Bodies) -/

public instance instInhabitedRoRelocEntry : Inhabited RoRelocEntry :=
  ⟨{ off := 0, sym := "", isCode := false, addend := 0 }⟩

public def RoRelocEntry.beq (a b : RoRelocEntry) : Bool :=
  a.off == b.off && a.sym == b.sym && a.isCode == b.isCode && a.addend == b.addend

public instance instBEqRoRelocEntry : BEq RoRelocEntry := ⟨RoRelocEntry.beq⟩

public def RoRelocEntry.reprPrec (r : RoRelocEntry) (_ : Nat) : Std.Format :=
  .text s!"RoRelocEntry(off={r.off}, sym={r.sym}, code={r.isCode}, add={r.addend})"

public instance instReprRoRelocEntry : Repr RoRelocEntry := ⟨RoRelocEntry.reprPrec⟩

private def pushByteSliceRev (bs : ByteArray) (lo hi : Nat) (accRev : List RodataItem) :
    List RodataItem :=
  if hi ≤ lo then accRev
  else
    let slice := bs.extract lo hi
    if slice.data.all (· == 0) then .zero (hi - lo) :: accRev
    else .bytes slice :: accRev

private def relocsToItemsGo (bs : ByteArray) :
    List RoRelocEntry → Nat → List RodataItem → Except String (List RodataItem)
  | [], cursor, accRev => pure (pushByteSliceRev bs cursor bs.size accRev).reverse
  | r :: rest, cursor, accRev => do
    if r.off % 8 != 0 then
      throw s!"unaligned relocation at offset {r.off} (must be 8-byte aligned)"
    if r.off + 8 > bs.size then
      throw s!"relocation at offset {r.off} (+8) exceeds object size {bs.size}"
    if r.off < cursor then
      throw s!"overlapping relocations at offset {r.off} (previous ended at {cursor})"
    let acc1 := pushByteSliceRev bs cursor r.off accRev
    let item : RodataItem :=
      if r.isCode then .fnPtr r.sym
      else .roPtr r.sym r.addend
    relocsToItemsGo bs rest (r.off + 8) (item :: acc1)

/-- Convert a flat byte buffer plus 8-byte relocation entries into canonical `List RodataItem`,
validating alignment bounds and non-overlap. Reusable by both C0 and C++0 rodata pipelines. -/
public def bytesAndRelocsToItems (bs : ByteArray) (relocs : List RoRelocEntry) :
    Except String (List RodataItem) :=
  let sorted := (relocs.toArray.qsort fun a b => a.off < b.off).toList
  relocsToItemsGo bs sorted 0 []

private def writeLeNatGo (off val : Nat) : Nat → Nat → ByteArray → ByteArray
  | 0, _, buf => buf
  | rem + 1, k, buf =>
    let buf' :=
      if off + k < buf.size then
        buf.set! (off + k) (UInt8.ofNat ((val >>> (8 * k)) &&& 0xFF))
      else buf
    writeLeNatGo off val rem (k + 1) buf'

private def writeLeNat (buf : ByteArray) (off width val : Nat) : ByteArray :=
  writeLeNatGo off val width 0 buf

private def readLeNatGo (buf : ByteArray) (off : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, k, acc =>
    let b := if off + k < buf.size then (buf.get! (off + k)).toNat else 0
    readLeNatGo buf off rem (k + 1) (acc ||| (b <<< (8 * k)))

private def readLeNat (buf : ByteArray) (off width : Nat) : Nat :=
  readLeNatGo buf off width 0 0

private abbrev PackEnv :=
  LayoutEnv × Std.HashMap String Int × Std.HashMap String FnDef ×
    Std.HashMap String FnSig × List Sym × Std.HashMap String C0Type

private abbrev PackState :=
  ByteArray × List RoRelocEntry × List RodataDef × Std.HashSet String × Nat

private abbrev PackM := StateT PackState (Except String)

private def evalConstIntPack (pe : PackEnv) (e : Expr) : Except String Int :=
  evalConstIntExprWithVars pe.1 pe.2.1 (fun nm => pe.2.2.2.2.2.get? nm) e

private def resolveFnSig? (pe : PackEnv) (nm : String) :
    Option (C0Type × List C0Type) :=
  match pe.2.2.1.get? nm with
  | some fd => some (fd.retTy, fd.params.map (·.1))
  | none =>
    match pe.2.2.2.1.get? nm with
    | some sg => some (sg.retTy, sg.params.map (·.1))
    | none => none

private def unwrapCast (e : Expr) : Expr × Bool :=
  match e with
  | .cast _ inner => (inner, true)
  | _ => (e, false)

private def isNullExpr (pe : PackEnv) (e : Expr) : Bool :=
  match e with
  | .null => true
  | .cast _ inner => isNullExpr pe inner
  | _ =>
    match evalConstIntPack pe e with
    | .ok 0 => true
    | _ => false

private def internStringLiteral (pfx : String) (s : String) : PackM Sym := do
  let (buf, relocs, extra, addrTaken, strCounter) ← get
  let sym := s!"{pfx}__str_{strCounter}"
  let raw := s.toUTF8.push 0
  let rd := RodataDef.ofBytes sym raw 1 false
  set (buf, relocs, extra ++ [rd], addrTaken, strCounter + 1)
  pure sym

private def fieldByteOffsetAndType (env : LayoutEnv) (aggTy : C0Type) (fld : String) :
    Except String (Nat × C0Type) := do
  let baseTy ← match ← resolveType env aggTy with
    | .ptr inner => resolveType env inner
    | t => pure t
  let rec go (curTy : C0Type) (acc : Nat) : List String → Except String (Nat × C0Type)
    | [] => throw "empty field name"
    | [lastFld] => do
      match ← lookupField env curTy lastFld with
      | .regular off fty _ => pure (acc + off, ← resolveType env fty)
      | .bitfield _ _ _ _ _ => throw s!"cannot take address of bitfield '{lastFld}'"
    | f :: rest => do
      match ← lookupField env curTy f with
      | .regular off fty _ => go fty (acc + off) rest
      | .bitfield _ _ _ _ _ => throw s!"cannot take address of bitfield '{f}'"
  go baseTy 0 (fld.splitOn ".")

private def checkRoOffsetBounds (pe : PackEnv) (sym : Sym) (off : Int) : Except String Unit := do
  if let some ty := pe.2.2.2.2.2.get? sym then
    let (targetSz, _) ← typeSizeAlign pe.1 ty
    if off < 0 || off > Int.ofNat targetSz then
      throw s!"constant pointer offset {off} out of bounds [0, {targetSz}] for '{sym}'"

private def roPtrPointeeStep (env : LayoutEnv) (ptTy : C0Type) : Except String Nat := do
  match ← resolveType env ptTy with
  | .void => pure 1
  | rty =>
    let (sz, _) ← typeSizeAlign env rty
    if sz == 0 then throw s!"cannot scale pointer arithmetic by zero-sized type {repr rty}"
    pure sz

private def parseRoLval (pe : PackEnv) : Expr → Except String (Sym × Int × C0Type)
  | .var nm => do
    match pe.2.2.2.2.2.get? nm with
    | some ty => pure (nm, 0, ← resolveType pe.1 ty)
    | none => throw s!"unknown rodata symbol '{nm}' in constant pointer initializer"
  | .field base fld => do
    let (sym, baseOff, aggTy) ← parseRoLval pe base
    let (fldOff, fldTy) ← fieldByteOffsetAndType pe.1 aggTy fld
    pure (sym, baseOff + Int.ofNat fldOff, fldTy)
  | .index base idxE => do
    let (sym, baseOff, arrTy) ← parseRoLval pe base
    let elemTy ← match ← resolveType pe.1 arrTy with
      | .array el _ => resolveType pe.1 el
      | other => throw s!"cannot index non-array rodata expression of type {repr other}"
    let (elemSz, _) ← typeSizeAlign pe.1 elemTy
    let idx ← evalConstIntPack pe idxE
    pure (sym, baseOff + idx * Int.ofNat elemSz, elemTy)
  | other => throw s!"unsupported address-of constant pointer initializer: {repr other}"

private def parseRoPtrExprTyped (pe : PackEnv) : Expr → Except String (Sym × Int × C0Type)
  | .cast tgtTy inner => do
    let (sym, off, _) ← parseRoPtrExprTyped pe inner
    match ← resolveType pe.1 tgtTy with
    | .ptr pt => pure (sym, off, ← resolveType pe.1 pt)
    | other => throw s!"unsupported non-pointer cast {repr other} in constant pointer initializer"
  | .var nm => do
    match pe.2.2.2.2.2.get? nm with
    | some ty =>
      let ptTy ← match ← resolveType pe.1 ty with
        | .array el _ => resolveType pe.1 el
        | rty => pure rty
      pure (nm, 0, ptTy)
    | none => throw s!"unknown rodata symbol '{nm}' in constant pointer initializer"
  | .unary .addrOf sub => do
    let (sym, byteOff, subTy) ← parseRoLval pe sub
    checkRoOffsetBounds pe sym byteOff
    pure (sym, byteOff, subTy)
  | .binary .add lhs rhs => do
    let (sym, baseAdd, ptTy, delta) ←
      match parseRoPtrExprTyped pe lhs with
      | .ok (s, b, pt) =>
        let d ← evalConstIntPack pe rhs
        pure (s, b, pt, d)
      | .error errL =>
        match evalConstIntPack pe lhs with
        | .ok d =>
          let (s, b, pt) ← parseRoPtrExprTyped pe rhs
          pure (s, b, pt, d)
        | .error _ => throw errL
    let step ← roPtrPointeeStep pe.1 ptTy
    let totalOff := baseAdd + delta * Int.ofNat step
    checkRoOffsetBounds pe sym totalOff
    pure (sym, totalOff, ptTy)
  | .binary .sub lhs rhs => do
    let (sym, baseAdd, ptTy) ← parseRoPtrExprTyped pe lhs
    let delta ← evalConstIntPack pe rhs
    let step ← roPtrPointeeStep pe.1 ptTy
    let totalOff := baseAdd - delta * Int.ofNat step
    checkRoOffsetBounds pe sym totalOff
    pure (sym, totalOff, ptTy)
  | other => throw s!"unsupported constant pointer initializer expression: {repr other}"

private def parseRoPtrExpr (pe : PackEnv) (e : Expr) : Except String (Sym × Int64) := do
  let (sym, off, _) ← parseRoPtrExprTyped pe e
  pure (sym, Int64.ofInt off)

private def checkFnPtrInit (pe : PackEnv) (expRet : C0Type) (expParams : List C0Type)
    (e : Expr) : PackM (Option Sym) := do
  if isNullExpr pe e then
    return none
  let (inner, _wasCast) := unwrapCast e
  let fnNm ← match inner with
    | .var nm => pure nm
    | .unary .addrOf (.var nm) => pure nm
    | _ => throw s!"function pointer initializer must be NULL, fn, or &fn (got {repr e})"
  if pe.2.2.2.2.1.contains fnNm then
    throw s!"exit symbol '{fnNm}' cannot be stored in a function pointer"
  let (gotRet, gotParams) ← match resolveFnSig? pe fnNm with
    | some sig => pure sig
    | none => throw s!"unknown function '{fnNm}' in constant function-pointer initializer"
  let rExpRet ← MonadExcept.ofExcept (resolveType pe.1 expRet)
  let rExpPs ← MonadExcept.ofExcept (expParams.mapM (resolveType pe.1))
  let rGotRet ← MonadExcept.ofExcept (resolveType pe.1 gotRet)
  let rGotPs ← MonadExcept.ofExcept (gotParams.mapM (resolveType pe.1))
  if rExpRet != rGotRet || rExpPs != rGotPs then
    throw (s!"function pointer initializer '{fnNm}' signature mismatch: " ++
      s!"expected {repr (C0Type.fnPtr rExpRet rExpPs)}, " ++
      s!"got {repr (C0Type.fnPtr rGotRet rGotPs)}")
  let expAs ← MonadExcept.ofExcept (rExpPs.flatMapM (lowerParamTys pe.1))
  let expBs ← MonadExcept.ofExcept (lowerRetTys pe.1 rExpRet)
  let gotAs ← MonadExcept.ofExcept (rGotPs.flatMapM (lowerParamTys pe.1))
  let gotBs ← MonadExcept.ofExcept (lowerRetTys pe.1 rGotRet)
  if expAs != gotAs || expBs != gotBs then
    throw (s!"function pointer initializer '{fnNm}' ABI mismatch: " ++
      s!"expected ({repr expAs}) -> {repr expBs}, got ({repr gotAs}) -> {repr gotBs}")
  modify fun (b, rs, ex, at_, sc) => (b, rs, ex, at_.insert fnNm, sc)
  pure (some fnNm)

private def writeRawBytes (raw : ByteArray) (off : Nat) : Nat → Nat → ByteArray → ByteArray
  | 0, _, buf => buf
  | rem + 1, i, buf =>
    let b := (raw.get! i).toNat
    writeRawBytes raw off rem (i + 1) (writeLeNat buf (off + i) 1 b)

private def packArrayItems (objName : String) (elem : C0Type) (off elemSz : Nat)
    (packSub : C0Type → Nat → ConstInitVal → PackM Unit) :
    Nat → List (Option String × ConstInitVal) → PackM Unit
  | _, [] => pure ()
  | idx, (desig?, val) :: rest => do
    if desig?.isSome then
      throw s!"field designator not allowed on array element in constant '{objName}'"
    packSub elem (off + idx * elemSz) val
    packArrayItems objName elem off elemSz packSub (idx + 1) rest

private def packStructItems (pe : PackEnv) (objName : String) (lay : AggregateLayout) (off : Nat)
    (packSub : C0Type → Nat → ConstInitVal → PackM Unit) :
    Nat → List (Option String × ConstInitVal) → PackM Unit
  | _, [] => pure ()
  | cursor, (desig?, val) :: rest => do
    let fIdx ← match desig? with
      | some fld =>
        match lay.fields.findIdx? (fun (nm, _) => nm == fld) with
        | some idx => pure idx
        | none => throw s!"unknown field '{fld}' in initializer for '{objName}'"
      | none =>
        if cursor >= lay.fields.length then
          throw s!"excess field initializers in constant '{objName}'"
        pure cursor
    let (_, loc) := lay.fields[fIdx]!
    match loc with
    | .regular fOff fty _ => packSub fty (off + fOff) val
    | .bitfield unitOff unitBytes localBitOff width _ =>
      match val with
      | .expr e =>
        let v ← MonadExcept.ofExcept (evalConstIntPack pe e)
        let mask : Nat := (1 <<< width) - 1
        let masked : Nat := (BitVec.ofInt width v).toNat &&& mask
        let clearMask : Nat := (~~~(BitVec.ofNat 64 (mask <<< localBitOff))).toNat
        modify fun (b, rs, ex, at_, sc) =>
          let old := readLeNat b (off + unitOff) unitBytes
          let upd := (old &&& clearMask) ||| (masked <<< localBitOff)
          (writeLeNat b (off + unitOff) unitBytes upd, rs, ex, at_, sc)
      | _ => throw s!"bitfield initializer must be an integer constant in '{objName}'"
    packStructItems pe objName lay off packSub (fIdx + 1) rest

private def packConstInitGo (pe : PackEnv) (objName : String) :
    Nat → C0Type → Nat → ConstInitVal → PackM Unit
  | 0, _, _, _ => throw s!"constant initializer recursion limit exceeded in '{objName}'"
  | fuel + 1, ty, off, init => do
    let rty ← MonadExcept.ofExcept (resolveType pe.1 ty)
    match rty with
    | .bool =>
      match init with
      | .expr e =>
        let v ← MonadExcept.ofExcept (evalConstIntPack pe e)
        let bv : Nat := if v == 0 then 0 else 1
        modify fun (b, rs, ex, at_, sc) => (writeLeNat b off 1 bv, rs, ex, at_, sc)
      | .brace [] => pure ()
      | .brace [(none, sub)] => packConstInitGo pe objName fuel rty off sub
      | _ => throw s!"invalid bool initializer in constant '{objName}'"
    | .int _ bits =>
      let width := (bits + 7) / 8
      match init with
      | .expr e =>
        let v ← MonadExcept.ofExcept (evalConstIntPack pe e)
        let raw := (BitVec.ofInt bits v).toNat
        modify fun (b, rs, ex, at_, sc) => (writeLeNat b off width raw, rs, ex, at_, sc)
      | .brace [] => pure ()
      | .brace [(none, sub)] => packConstInitGo pe objName fuel rty off sub
      | _ => throw s!"invalid integer initializer in constant '{objName}'"
    | .f64 =>
      match init with
      | .expr (.floatLit bits) =>
        modify fun (b, rs, ex, at_, sc) => (writeLeNat b off 8 bits.toNat, rs, ex, at_, sc)
      | .expr e =>
        let v ← MonadExcept.ofExcept (evalConstIntPack pe e)
        if v == 0 then pure ()
        else throw s!"non-zero integer initializer for f64 in constant '{objName}'"
      | .brace [] => pure ()
      | .brace [(none, sub)] => packConstInitGo pe objName fuel rty off sub
      | _ => throw s!"invalid f64 initializer in constant '{objName}'"
    | .fnPtr ret ps =>
      match init with
      | .expr e =>
        if let some sym ← checkFnPtrInit pe ret ps e then
          modify fun (b, rs, ex, at_, sc) =>
            (b, rs ++ [{ off, sym, isCode := true, addend := 0 }], ex, at_, sc)
      | .brace [] => pure ()
      | .brace [(none, sub)] => packConstInitGo pe objName fuel rty off sub
      | _ => throw s!"invalid function-pointer initializer in constant '{objName}'"
    | .ptr _ =>
      match init with
      | .strLit s =>
        let sym ← internStringLiteral objName s
        modify fun (b, rs, ex, at_, sc) =>
          (b, rs ++ [{ off, sym, isCode := false, addend := 0 }], ex, at_, sc)
      | .expr e =>
        if !isNullExpr pe e then
          let (sym, addend) ← MonadExcept.ofExcept (parseRoPtrExpr pe e)
          modify fun (b, rs, ex, at_, sc) =>
            (b, rs ++ [{ off, sym, isCode := false, addend }], ex, at_, sc)
      | .brace [] => pure ()
      | .brace [(none, sub)] => packConstInitGo pe objName fuel rty off sub
      | _ => throw s!"invalid pointer initializer in constant '{objName}'"
    | .array elem (some len) =>
      let (elemSz, _) ← MonadExcept.ofExcept (typeSizeAlign pe.1 elem)
      match init with
      | .strLit s =>
        let rElem ← MonadExcept.ofExcept (resolveType pe.1 elem)
        match rElem with
        | .int _ 8 =>
          let raw := s.toUTF8
          if raw.size > len then
            throw s!"string literal too long ({raw.size} > {len}) in constant '{objName}'"
          modify fun (b, rs, ex, at_, sc) =>
            (writeRawBytes raw off raw.size 0 b, rs, ex, at_, sc)
        | _ => throw s!"string literal initializer requires 8-bit array element in '{objName}'"
      | .brace items =>
        if items.length > len then
          throw s!"excess array elements ({items.length} > {len}) in constant '{objName}'"
        packArrayItems objName elem off elemSz (packConstInitGo pe objName fuel) 0 items
      | _ => throw s!"array in constant '{objName}' requires brace or string initializer"
    | .structRef _ | .unionRef _ | .anonAggregate _ _ =>
      let lay ← MonadExcept.ofExcept (getAggregateLayout pe.1 rty)
      match init with
      | .brace items =>
        match items with
        | [] => pure ()
        | [(none, .expr (.intLit 0 _ _))] => pure ()
        | _ => packStructItems pe objName lay off (packConstInitGo pe objName fuel) 0 items
      | _ => throw s!"struct/union constant '{objName}' requires '\{...}' initializer"
    | other => throw s!"unsupported constant object type {repr other} for '{objName}'"

private def collectWorkConstDecls (env : LayoutEnv) :
    List Decl → List ConstStructDecl → Except String (List ConstStructDecl)
  | [], accRev => pure accRev.reverse
  | d :: rest, accRev => do
    match d with
    | .constStruct sd => collectWorkConstDecls env rest (sd :: accRev)
    | .constTable td =>
      if ← isConstStructElemTy env td.elemTy then
        let init : ConstInitVal := match td.init with
          | .exprs es => .brace (es.map fun e => (none, .expr e))
          | .strLit s => .strLit s
        let sd : ConstStructDecl := {
          ty := .array td.elemTy none
          name := td.name
          init
          lenExpr := td.lenExpr
        }
        collectWorkConstDecls env rest (sd :: accRev)
      else collectWorkConstDecls env rest accRev
    | _ => collectWorkConstDecls env rest accRev

private def resolveConstStructLoop (env : LayoutEnv) (enums : Std.HashMap String Int)
    (fns : Std.HashMap String FnDef) (externs : Std.HashMap String FnSig)
    (exits : List Sym) :
    List ConstStructDecl → Std.HashMap String C0Type → List ResolvedConstStruct →
    List RodataDef → Std.HashSet String → Nat →
    Except String (List ResolvedConstStruct × List RodataDef × Std.HashSet String)
  | [], _, outRev, extraRo, addrTaken, _ => pure (outRev.reverse, extraRo, addrTaken)
  | sd :: rest, roSyms, outRev, extraRo, addrTaken, strCounter => do
    let fullTy ← resolveConstStructTy env enums sd
    let (sz, al) ← typeSizeAlign env fullTy
    if sz == 0 then
      throw s!"constant object '{sd.name}' has zero size"
    let pe : PackEnv := (env, enums, fns, externs, exits, roSyms)
    let initSt : PackState := (ByteArray.mk (Array.replicate sz 0), [], [], {}, strCounter)
    let (_, (buf', relocs', extra', addr', sc')) ←
      (packConstInitGo pe sd.name 10000 fullTy 0 sd.init).run initSt
    let items ← bytesAndRelocsToItems buf' relocs'
    let rd : RodataDef := {
      name := sd.name
      align := max 1 al
      isGlobal := sd.isGlobal
      items
    }
    let addrTaken' := addr'.fold (fun acc f => acc.insert f) addrTaken
    resolveConstStructLoop env enums fns externs exits rest
      (roSyms.insert sd.name fullTy)
      ({ name := sd.name, ty := fullTy, rodata := rd } :: outRev)
      (extraRo ++ extra') addrTaken' sc'

/-- Resolve all top-level `Decl.constStruct` (and aggregate/pointer/fn-ptr `Decl.constTable`)
declarations in `tu`, returning resolved entries, extra interned string `RodataDef`s, and the
set of address-taken function symbols. -/
public def resolveConstStructs (env : LayoutEnv) (enums : Std.HashMap String Int)
    (fns : Std.HashMap String FnDef) (externs : Std.HashMap String FnSig)
    (exits : List Sym) (constTbls : Std.HashMap String ResolvedConstTable)
    (rodataTables : Bool) (tu : TranslationUnit) :
    Except String (List ResolvedConstStruct × List RodataDef × List String) := do
  let roSyms0 : Std.HashMap String C0Type :=
    if rodataTables then
      constTbls.fold (fun m nm tbl => m.insert nm (.array tbl.elemTy (some tbl.vals.length))) {}
    else {}
  let workDecls ← collectWorkConstDecls env tu.decls []
  let (cs, ro, addrTaken) ←
    resolveConstStructLoop env enums fns externs exits workDecls roSyms0 [] [] {} 0
  pure (cs, ro, addrTaken.toList)

/-! ## Address-Taken Function Collector (for `pruneInline`) -/

private def foldExprList (f : Expr → Std.HashSet String → Std.HashSet String)
    (acc : Std.HashSet String) : List Expr → Std.HashSet String
  | [] => acc
  | e :: rest => foldExprList f (f e acc) rest

private def collectAddrFnsExprGo (isKnownFn : String → Bool)
    (shadowed : Std.HashSet String) :
    Nat → Expr → Std.HashSet String → Std.HashSet String
  | 0, _, acc => acc
  | fuel + 1, e, acc =>
    match e with
    | .var nm =>
      if !shadowed.contains nm && isKnownFn nm then acc.insert nm else acc
    | .unary .addrOf (.var nm) =>
      if !shadowed.contains nm && isKnownFn nm then acc.insert nm else acc
    | .unary _ sub | .cast _ sub | .sizeofExpr sub | .field sub _ | .arrow sub _ =>
      collectAddrFnsExprGo isKnownFn shadowed fuel sub acc
    | .binary _ l r | .index l r =>
      collectAddrFnsExprGo isKnownFn shadowed fuel r
        (collectAddrFnsExprGo isKnownFn shadowed fuel l acc)
    | .ternary c t f =>
      let a1 := collectAddrFnsExprGo isKnownFn shadowed fuel c acc
      let a2 := collectAddrFnsExprGo isKnownFn shadowed fuel t a1
      collectAddrFnsExprGo isKnownFn shadowed fuel f a2
    | .call _ args =>
      foldExprList (collectAddrFnsExprGo isKnownFn shadowed fuel) acc args
    | .callInd callee args =>
      let a1 := collectAddrFnsExprGo isKnownFn shadowed fuel callee acc
      foldExprList (collectAddrFnsExprGo isKnownFn shadowed fuel) a1 args
    | _ => acc

private def collectAddrFnsExpr (isKnownFn : String → Bool)
    (shadowed : Std.HashSet String) (e : Expr) (acc : Std.HashSet String) :
    Std.HashSet String :=
  collectAddrFnsExprGo isKnownFn shadowed 100000 e acc

private def collectAddrFnsLVal (isKnownFn : String → Bool)
    (shadowed : Std.HashSet String) (lv : LVal) (acc : Std.HashSet String) :
    Std.HashSet String :=
  match lv with
  | .var _ => acc
  | .deref p | .arrow p _ => collectAddrFnsExpr isKnownFn shadowed p acc
  | .index a i =>
    collectAddrFnsExpr isKnownFn shadowed i (collectAddrFnsExpr isKnownFn shadowed a acc)
  | .dot b _ => collectAddrFnsLVal isKnownFn shadowed b acc

private def foldCallTargetsShadow (isKnownFn : String → Bool) :
    List CallTarget → Std.HashSet String → Std.HashSet String →
    Std.HashSet String × Std.HashSet String
  | [], acc, sh => (acc, sh)
  | tgt :: rest, acc, sh =>
    let (acc', sh') := match tgt with
      | .decl _ nm => (acc, sh.insert nm)
      | .lval lv => (collectAddrFnsLVal isKnownFn sh lv acc, sh)
      | .discard => (acc, sh)
    foldCallTargetsShadow isKnownFn rest acc' sh'

private def foldCallTargetsNoShadow (isKnownFn : String → Bool)
    (sh : Std.HashSet String) :
    List CallTarget → Std.HashSet String → Std.HashSet String
  | [], acc => acc
  | tgt :: rest, acc =>
    let acc' := match tgt with
      | .lval lv => collectAddrFnsLVal isKnownFn sh lv acc
      | _ => acc
    foldCallTargetsNoShadow isKnownFn sh rest acc'

private def collectAddrFnsStmtsWith (isKnownFn : String → Bool)
    (stmtFn : Std.HashSet String → Stmt → Std.HashSet String → Std.HashSet String) :
    Std.HashSet String → List Stmt → Std.HashSet String → Std.HashSet String
  | _, [], a => a
  | sh, s :: rest, a =>
    match s with
    | .decl _ nm init =>
      let a' := match init with
        | .zeroInit => a
        | .expr e => collectAddrFnsExpr isKnownFn sh e a
      collectAddrFnsStmtsWith isKnownFn stmtFn (sh.insert nm) rest a'
    | .callStmt lhs _ args =>
      let a1 := foldExprList (collectAddrFnsExpr isKnownFn sh) a args
      let (a2, sh') := foldCallTargetsShadow isKnownFn lhs a1 sh
      collectAddrFnsStmtsWith isKnownFn stmtFn sh' rest a2
    | .callIndStmt lhs callee args =>
      let a0 := collectAddrFnsExpr isKnownFn sh callee a
      let a1 := foldExprList (collectAddrFnsExpr isKnownFn sh) a0 args
      let (a2, sh') := foldCallTargetsShadow isKnownFn lhs a1 sh
      collectAddrFnsStmtsWith isKnownFn stmtFn sh' rest a2
    | _ => collectAddrFnsStmtsWith isKnownFn stmtFn sh rest (stmtFn sh s a)

private def collectAddrFnsStmtGo (isKnownFn : String → Bool) :
    Nat → Std.HashSet String → Stmt → Std.HashSet String → Std.HashSet String
  | 0, _, _, acc => acc
  | fuel + 1, shadowed, s, acc =>
    match s with
    | .empty | .breakStmt | .continueStmt | .gotoStmt _ | .staticAssertStmt _ _ => acc
    | .block ss =>
      collectAddrFnsStmtsWith isKnownFn (collectAddrFnsStmtGo isKnownFn fuel) shadowed ss acc
    | .decl _ _ .zeroInit => acc
    | .decl _ _ (.expr e) => collectAddrFnsExpr isKnownFn shadowed e acc
    | .assign lv _ rhs =>
      collectAddrFnsExpr isKnownFn shadowed rhs (collectAddrFnsLVal isKnownFn shadowed lv acc)
    | .incDec lv _ => collectAddrFnsLVal isKnownFn shadowed lv acc
    | .callStmt lhs _ args =>
      let a1 := foldExprList (collectAddrFnsExpr isKnownFn shadowed) acc args
      foldCallTargetsNoShadow isKnownFn shadowed lhs a1
    | .callIndStmt lhs callee args =>
      let a0 := collectAddrFnsExpr isKnownFn shadowed callee acc
      let a1 := foldExprList (collectAddrFnsExpr isKnownFn shadowed) a0 args
      foldCallTargetsNoShadow isKnownFn shadowed lhs a1
    | .ifStmt c t e? =>
      let a1 := collectAddrFnsExpr isKnownFn shadowed c acc
      let a2 := collectAddrFnsStmtGo isKnownFn fuel shadowed t a1
      match e? with
      | some e => collectAddrFnsStmtGo isKnownFn fuel shadowed e a2
      | none => a2
    | .whileStmt c b | .doWhileStmt b c =>
      let a1 := collectAddrFnsExpr isKnownFn shadowed c acc
      collectAddrFnsStmtGo isKnownFn fuel shadowed b a1
    | .forStmt init? cond? step? b =>
      let initList := match init? with
        | none => []
        | some (.block ss) => ss
        | some st => [st]
      let tailStmts : List Stmt :=
        (match cond? with | some c => [.assumeStmt c] | none => []) ++
        (match step? with | some st => [st] | none => []) ++
        [b]
      collectAddrFnsStmtsWith isKnownFn (collectAddrFnsStmtGo isKnownFn fuel)
        shadowed (initList ++ tailStmts) acc
    | .switchStmt sc arms =>
      let a1 := collectAddrFnsExpr isKnownFn shadowed sc acc
      arms.foldl (fun x a =>
        collectAddrFnsStmtsWith isKnownFn (collectAddrFnsStmtGo isKnownFn fuel)
          shadowed a.body x) a1
    | .retStmt es => foldExprList (collectAddrFnsExpr isKnownFn shadowed) acc es
    | .labelStmt _ inner => collectAddrFnsStmtGo isKnownFn fuel shadowed inner acc
    | .assumeStmt c | .checkStmt c _ | .assertStmt c _ =>
      collectAddrFnsExpr isKnownFn shadowed c acc

/-- Collect all function symbols whose address is taken anywhere in `fn.body`
(either via `&fn` or bare `fn` value decay), respecting parameter/local shadowing. -/
public def collectAddrTakenFnsInFn (isKnownFn : String → Bool) (fn : FnDef) :
    List String :=
  let initSh := fn.params.foldl (fun acc (_, nm) => acc.insert nm) ({} : Std.HashSet String)
  let s := collectAddrFnsStmtsWith isKnownFn (collectAddrFnsStmtGo isKnownFn 100000)
    initSh fn.body {}
  s.toList

end LeanQbe.T.Frontend.C0
