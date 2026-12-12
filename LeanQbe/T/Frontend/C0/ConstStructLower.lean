module

public import LeanQbe.T.Frontend.C0.LowerBase

/-!
# C0 Top-Level `static const` Struct & Relocatable `.data.rel.ro` Lowering

Packs top-level `static const` structs, unions, arrays, and function-pointer tables
(`Decl.constStruct` and struct/pointer/fn-ptr `Decl.constTable`s) into SysV LP64-exact `RodataDef`
items (`.bytes`, `.zero`, `.fnPtr`, `.roPtr`), and collects address-taken function symbols so
`pruneInline` retains them.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0

open LeanQbe.T

/-- A single 8-byte relocation entry within a flat byte buffer. -/
structure RoRelocEntry : Type where
  off : Nat
  sym : Sym
  isCode : Bool
  addend : Int64 := 0
  deriving Repr, BEq, Inhabited

private def pushByteSlice (bs : ByteArray) (lo hi : Nat) (acc : List RodataItem) :
    List RodataItem :=
  if hi ≤ lo then acc
  else
    let slice := bs.extract lo hi
    if slice.data.all (· == 0) then acc ++ [.zero (hi - lo)]
    else acc ++ [.bytes slice]

/-- Convert a flat byte buffer plus 8-byte relocation entries into canonical `List RodataItem`,
validating alignment bounds and non-overlap. Reusable by both C0 and C++0 rodata pipelines. -/
def bytesAndRelocsToItems (bs : ByteArray) (relocs : List RoRelocEntry) :
    Except String (List RodataItem) := do
  let sorted := (relocs.toArray.qsort fun a b => a.off < b.off).toList
  let mut cursor : Nat := 0
  let mut items : List RodataItem := []
  for r in sorted do
    if r.off % 8 != 0 then
      throw s!"unaligned relocation at offset {r.off} (must be 8-byte aligned)"
    if r.off + 8 > bs.size then
      throw s!"relocation at offset {r.off} (+8) exceeds object size {bs.size}"
    if r.off < cursor then
      throw s!"overlapping relocations at offset {r.off} (previous ended at {cursor})"
    items := pushByteSlice bs cursor r.off items
    let item : RodataItem :=
      if r.isCode then .fnPtr r.sym
      else .roPtr r.sym r.addend
    items := items ++ [item]
    cursor := r.off + 8
  items := pushByteSlice bs cursor bs.size items
  pure items

private def writeLeNat (buf : ByteArray) (off width val : Nat) : ByteArray :=
  (List.range width).foldl (fun acc k =>
    if off + k < acc.size then
      acc.set! (off + k) (UInt8.ofNat ((val >>> (8 * k)) &&& 0xFF))
    else acc) buf

private def readLeNat (buf : ByteArray) (off width : Nat) : Nat :=
  (List.range width).foldl (fun acc k =>
    let b := if off + k < buf.size then (buf.get! (off + k)).toNat else 0
    acc ||| (b <<< (8 * k))) 0

private structure PackEnv where
  layout : LayoutEnv
  enums : Std.HashMap String Int
  fns : Std.HashMap String FnDef
  externs : Std.HashMap String FnSig
  exits : List Sym
  roSyms : Std.HashMap String C0Type

private structure PackState where
  buf : ByteArray
  relocs : List RoRelocEntry := []
  extraRodata : List RodataDef := []
  addrTaken : Std.HashSet String := {}
  strCounter : Nat := 0

private abbrev PackM := StateT PackState (Except String)

private def evalConstIntPack (pe : PackEnv) (e : Expr) : Except String Int :=
  evalConstIntExprWithVars pe.layout pe.enums (fun nm => pe.roSyms.get? nm) e

private def resolveFnSig? (pe : PackEnv) (nm : String) :
    Option (C0Type × List C0Type) :=
  match pe.fns.get? nm with
  | some fd => some (fd.retTy, fd.params.map (·.1))
  | none =>
    match pe.externs.get? nm with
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
  let st ← get
  let sym := s!"{pfx}__str_{st.strCounter}"
  let raw := s.toUTF8.push 0
  let rd := RodataDef.ofBytes sym raw 1 false
  set { st with strCounter := st.strCounter + 1, extraRodata := st.extraRodata ++ [rd] }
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
  if let some ty := pe.roSyms.get? sym then
    let (targetSz, _) ← typeSizeAlign pe.layout ty
    if off < 0 || off > Int.ofNat targetSz then
      throw s!"constant pointer offset {off} out of bounds [0, {targetSz}] for '{sym}'"

private def roPtrPointeeStep (env : LayoutEnv) (ptTy : C0Type) : Except String Nat := do
  match ← resolveType env ptTy with
  | .void => pure 1
  | rty =>
    let (sz, _) ← typeSizeAlign env rty
    if sz == 0 then throw s!"cannot scale pointer arithmetic by zero-sized type {repr rty}"
    pure sz

private partial def parseRoLval (pe : PackEnv) (e : Expr) :
    Except String (Sym × Int × C0Type) := do
  match e with
  | .var nm =>
    match pe.roSyms.get? nm with
    | some ty => pure (nm, 0, ← resolveType pe.layout ty)
    | none => throw s!"unknown rodata symbol '{nm}' in constant pointer initializer"
  | .field base fld =>
    let (sym, baseOff, aggTy) ← parseRoLval pe base
    let (fldOff, fldTy) ← fieldByteOffsetAndType pe.layout aggTy fld
    pure (sym, baseOff + Int.ofNat fldOff, fldTy)
  | .index base idxE =>
    let (sym, baseOff, arrTy) ← parseRoLval pe base
    let elemTy ← match ← resolveType pe.layout arrTy with
      | .array el _ => resolveType pe.layout el
      | other => throw s!"cannot index non-array rodata expression of type {repr other}"
    let (elemSz, _) ← typeSizeAlign pe.layout elemTy
    let idx ← evalConstIntPack pe idxE
    pure (sym, baseOff + idx * Int.ofNat elemSz, elemTy)
  | other => throw s!"unsupported address-of constant pointer initializer: {repr other}"

/-- Resolve a pointer initializer expression referencing an existing `.rodata` symbol
(`sym`, `&sym`, `&sym[i]`, `sym + off`, `&sym.fld`, `&sym.arr[i] + off`, or casts thereof),
returning `(sym, byteAddend, resolvedPointeeType)` for accurate pointer-step scaling. -/
private partial def parseRoPtrExprTyped (pe : PackEnv) (e : Expr) :
    Except String (Sym × Int64 × C0Type) := do
  match e with
  | .cast tgtTy inner =>
    let (sym, off, _) ← parseRoPtrExprTyped pe inner
    match ← resolveType pe.layout tgtTy with
    | .ptr pt => pure (sym, off, ← resolveType pe.layout pt)
    | other => throw s!"unsupported non-pointer cast {repr other} in constant pointer initializer"
  | .var nm =>
    match pe.roSyms.get? nm with
    | some ty =>
      let ptTy ← match ← resolveType pe.layout ty with
        | .array el _ => resolveType pe.layout el
        | rty => pure rty
      pure (nm, 0, ptTy)
    | none => throw s!"unknown rodata symbol '{nm}' in constant pointer initializer"
  | .unary .addrOf sub =>
    let (sym, byteOff, subTy) ← parseRoLval pe sub
    checkRoOffsetBounds pe sym byteOff
    pure (sym, Int64.ofInt byteOff, subTy)
  | .binary .add lhs rhs =>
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
    let step ← roPtrPointeeStep pe.layout ptTy
    let totalOff := baseAdd.toInt + delta * Int.ofNat step
    checkRoOffsetBounds pe sym totalOff
    pure (sym, Int64.ofInt totalOff, ptTy)
  | .binary .sub lhs rhs =>
    let (sym, baseAdd, ptTy) ← parseRoPtrExprTyped pe lhs
    let delta ← evalConstIntPack pe rhs
    let step ← roPtrPointeeStep pe.layout ptTy
    let totalOff := baseAdd.toInt - delta * Int.ofNat step
    checkRoOffsetBounds pe sym totalOff
    pure (sym, Int64.ofInt totalOff, ptTy)
  | other => throw s!"unsupported constant pointer initializer expression: {repr other}"

private def parseRoPtrExpr (pe : PackEnv) (e : Expr) : Except String (Sym × Int64) := do
  let (sym, off, _) ← parseRoPtrExprTyped pe e
  pure (sym, off)

private def checkFnPtrInit (pe : PackEnv) (expRet : C0Type) (expParams : List C0Type)
    (e : Expr) : PackM (Option Sym) := do
  if isNullExpr pe e then
    return none
  let (inner, _wasCast) := unwrapCast e
  let fnNm ← match inner with
    | .var nm => pure nm
    | .unary .addrOf (.var nm) => pure nm
    | _ => throw s!"function pointer initializer must be NULL, fn, or &fn (got {repr e})"
  if pe.exits.contains fnNm then
    throw s!"exit symbol '{fnNm}' cannot be stored in a function pointer"
  let (gotRet, gotParams) ← match resolveFnSig? pe fnNm with
    | some sig => pure sig
    | none => throw s!"unknown function '{fnNm}' in constant function-pointer initializer"
  let rExpRet ← MonadExcept.ofExcept (resolveType pe.layout expRet)
  let rExpPs ← MonadExcept.ofExcept (expParams.mapM (resolveType pe.layout))
  let rGotRet ← MonadExcept.ofExcept (resolveType pe.layout gotRet)
  let rGotPs ← MonadExcept.ofExcept (gotParams.mapM (resolveType pe.layout))
  if rExpRet != rGotRet || rExpPs != rGotPs then
    throw (s!"function pointer initializer '{fnNm}' signature mismatch: " ++
      s!"expected {repr (C0Type.fnPtr rExpRet rExpPs)}, " ++
      s!"got {repr (C0Type.fnPtr rGotRet rGotPs)}")
  let expAs ← MonadExcept.ofExcept (rExpPs.flatMapM (lowerParamTys pe.layout))
  let expBs ← MonadExcept.ofExcept (lowerRetTys pe.layout rExpRet)
  let gotAs ← MonadExcept.ofExcept (rGotPs.flatMapM (lowerParamTys pe.layout))
  let gotBs ← MonadExcept.ofExcept (lowerRetTys pe.layout rGotRet)
  if expAs != gotAs || expBs != gotBs then
    throw (s!"function pointer initializer '{fnNm}' ABI mismatch: " ++
      s!"expected ({repr expAs}) -> {repr expBs}, got ({repr gotAs}) -> {repr gotBs}")
  modify fun st => { st with addrTaken := st.addrTaken.insert fnNm }
  pure (some fnNm)

private partial def packConstInit (pe : PackEnv) (objName : String) (ty : C0Type)
    (off : Nat) (init : ConstInitVal) : PackM Unit := do
  let rty ← MonadExcept.ofExcept (resolveType pe.layout ty)
  match rty with
  | .bool =>
    match init with
    | .expr e =>
      let v ← MonadExcept.ofExcept (evalConstIntPack pe e)
      let b : Nat := if v == 0 then 0 else 1
      modify fun st => { st with buf := writeLeNat st.buf off 1 b }
    | .brace [] => pure ()
    | .brace [(none, sub)] => packConstInit pe objName rty off sub
    | _ => throw s!"invalid bool initializer in constant '{objName}'"
  | .int _ bits =>
    let width := (bits + 7) / 8
    match init with
    | .expr e =>
      let v ← MonadExcept.ofExcept (evalConstIntPack pe e)
      let raw := (BitVec.ofInt bits v).toNat
      modify fun st => { st with buf := writeLeNat st.buf off width raw }
    | .brace [] => pure ()
    | .brace [(none, sub)] => packConstInit pe objName rty off sub
    | _ => throw s!"invalid integer initializer in constant '{objName}'"
  | .f64 =>
    match init with
    | .expr (.floatLit bits) =>
      modify fun st => { st with buf := writeLeNat st.buf off 8 bits.toNat }
    | .expr e =>
      let v ← MonadExcept.ofExcept (evalConstIntPack pe e)
      if v == 0 then pure ()
      else throw s!"non-zero integer initializer for f64 in constant '{objName}'"
    | .brace [] => pure ()
    | .brace [(none, sub)] => packConstInit pe objName rty off sub
    | _ => throw s!"invalid f64 initializer in constant '{objName}'"
  | .fnPtr ret ps =>
    match init with
    | .expr e =>
      if let some sym ← checkFnPtrInit pe ret ps e then
        modify fun st => {
          st with relocs := st.relocs ++ [{ off, sym, isCode := true, addend := 0 }]
        }
    | .brace [] => pure ()
    | .brace [(none, sub)] => packConstInit pe objName rty off sub
    | _ => throw s!"invalid function-pointer initializer in constant '{objName}'"
  | .ptr _ =>
    match init with
    | .strLit s =>
      let sym ← internStringLiteral objName s
      modify fun st => {
        st with relocs := st.relocs ++ [{ off, sym, isCode := false, addend := 0 }]
      }
    | .expr e =>
      if !isNullExpr pe e then
        let (sym, addend) ← MonadExcept.ofExcept (parseRoPtrExpr pe e)
        modify fun st => {
          st with relocs := st.relocs ++ [{ off, sym, isCode := false, addend }]
        }
    | .brace [] => pure ()
    | .brace [(none, sub)] => packConstInit pe objName rty off sub
    | _ => throw s!"invalid pointer initializer in constant '{objName}'"
  | .array elem (some len) =>
    let (elemSz, _) ← MonadExcept.ofExcept (typeSizeAlign pe.layout elem)
    match init with
    | .strLit s =>
      let rElem ← MonadExcept.ofExcept (resolveType pe.layout elem)
      match rElem with
      | .int _ 8 =>
        let raw := s.toUTF8
        if raw.size > len then
          throw s!"string literal too long ({raw.size} > {len}) in constant '{objName}'"
        for i in [:raw.size] do
          let b := (raw.get! i).toNat
          modify fun st => { st with buf := writeLeNat st.buf (off + i) 1 b }
      | _ => throw s!"string literal initializer requires 8-bit array element in '{objName}'"
    | .brace items =>
      if items.length > len then
        throw s!"excess array elements ({items.length} > {len}) in constant '{objName}'"
      for idx in [:items.length] do
        let (desig?, val) := items[idx]!
        if desig?.isSome then
          throw s!"field designator not allowed on array element in constant '{objName}'"
        packConstInit pe objName elem (off + idx * elemSz) val
    | _ => throw s!"array in constant '{objName}' requires brace or string initializer"
  | .structRef _ | .unionRef _ | .anonAggregate _ _ =>
    let lay ← MonadExcept.ofExcept (getAggregateLayout pe.layout rty)
    match init with
    | .brace items =>
      if items.isEmpty then pure ()
      else if items.length == 1 && items[0]!.1.isNone &&
          (match items[0]!.2 with | .expr (.intLit 0 _ _) => true | _ => false) then
        -- `{ 0 }` C99 zero-initializer idiom
        pure ()
      else
        let mut cursor : Nat := 0
        for (desig?, val) in items do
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
          | .regular fOff fty _ =>
            packConstInit pe objName fty (off + fOff) val
          | .bitfield unitOff unitBytes localBitOff width _ =>
            match val with
            | .expr e =>
              let v ← MonadExcept.ofExcept (evalConstIntPack pe e)
              let mask : Nat := (1 <<< width) - 1
              let masked : Nat := (BitVec.ofInt width v).toNat &&& mask
              let clearMask : Nat := (~~~(BitVec.ofNat 64 (mask <<< localBitOff))).toNat
              modify fun st =>
                let old := readLeNat st.buf (off + unitOff) unitBytes
                let upd := (old &&& clearMask) ||| (masked <<< localBitOff)
                { st with buf := writeLeNat st.buf (off + unitOff) unitBytes upd }
            | _ => throw s!"bitfield initializer must be an integer constant in '{objName}'"
          cursor := fIdx + 1
    | _ => throw s!"struct/union constant '{objName}' requires '\{...}' initializer"
  | other => throw s!"unsupported constant object type {repr other} for '{objName}'"

/-- Resolve all top-level `Decl.constStruct` (and aggregate/pointer/fn-ptr `Decl.constTable`)
declarations in `tu`, returning resolved entries, extra interned string `RodataDef`s, and the
set of address-taken function symbols. -/
def resolveConstStructs (env : LayoutEnv) (enums : Std.HashMap String Int)
    (fns : Std.HashMap String FnDef) (externs : Std.HashMap String FnSig)
    (exits : List Sym) (constTbls : Std.HashMap String ResolvedConstTable)
    (rodataTables : Bool) (tu : TranslationUnit) :
    Except String (List ResolvedConstStruct × List RodataDef × Std.HashSet String) := do
  let mut roSyms : Std.HashMap String C0Type := {}
  if rodataTables then
    for (nm, tbl) in constTbls.toList do
      roSyms := roSyms.insert nm (.array tbl.elemTy (some tbl.vals.length))
  let mut out : List ResolvedConstStruct := []
  let mut extraRo : List RodataDef := []
  let mut addrTaken : Std.HashSet String := {}
  let mut strCounter : Nat := 0
  let mut workDecls : List ConstStructDecl := []
  for d in tu.decls do
    match d with
    | .constStruct sd => workDecls := workDecls ++ [sd]
    | .constTable td =>
      if ← isConstStructElemTy env td.elemTy then
        let init : ConstInitVal := match td.init with
          | .exprs es => .brace (es.map fun e => (none, .expr e))
          | .strLit s => .strLit s
        workDecls := workDecls ++ [{
          ty := .array td.elemTy none
          name := td.name
          init
          lenExpr := td.lenExpr
        }]
    | _ => pure ()
  for sd in workDecls do
    let fullTy ← resolveConstStructTy env enums sd
    let (sz, al) ← typeSizeAlign env fullTy
    if sz == 0 then
      throw s!"constant object '{sd.name}' has zero size"
    let pe : PackEnv := { layout := env, enums, fns, externs, exits, roSyms }
    let initSt : PackState := {
      buf := ByteArray.mk (Array.replicate sz 0)
      strCounter
    }
    let (_, finalSt) ← (packConstInit pe sd.name fullTy 0 sd.init).run initSt
    let items ← bytesAndRelocsToItems finalSt.buf finalSt.relocs
    let rd : RodataDef := {
      name := sd.name
      align := max 1 al
      isGlobal := sd.isGlobal
      items
    }
    out := out ++ [{ name := sd.name, ty := fullTy, rodata := rd }]
    extraRo := extraRo ++ finalSt.extraRodata
    addrTaken := finalSt.addrTaken.fold (fun acc f => acc.insert f) addrTaken
    strCounter := finalSt.strCounter
    roSyms := roSyms.insert sd.name fullTy
  pure (out, extraRo, addrTaken)

/-! ## Address-Taken Function Collector (for `pruneInline`) -/

private partial def collectAddrFnsExpr (isKnownFn : String → Bool)
    (shadowed : Std.HashSet String) (e : Expr) (acc : Std.HashSet String) :
    Std.HashSet String :=
  match e with
  | .var nm =>
    if !shadowed.contains nm && isKnownFn nm then acc.insert nm else acc
  | .unary .addrOf (.var nm) =>
    if !shadowed.contains nm && isKnownFn nm then acc.insert nm else acc
  | .unary _ sub | .cast _ sub | .sizeofExpr sub | .field sub _ | .arrow sub _ =>
    collectAddrFnsExpr isKnownFn shadowed sub acc
  | .binary _ l r | .index l r =>
    collectAddrFnsExpr isKnownFn shadowed r (collectAddrFnsExpr isKnownFn shadowed l acc)
  | .ternary c t f =>
    let a1 := collectAddrFnsExpr isKnownFn shadowed c acc
    let a2 := collectAddrFnsExpr isKnownFn shadowed t a1
    collectAddrFnsExpr isKnownFn shadowed f a2
  | .call _ args =>
    args.foldl (fun a arg => collectAddrFnsExpr isKnownFn shadowed arg a) acc
  | .callInd callee args =>
    let a1 := collectAddrFnsExpr isKnownFn shadowed callee acc
    args.foldl (fun a arg => collectAddrFnsExpr isKnownFn shadowed arg a) a1
  | _ => acc

private partial def collectAddrFnsLVal (isKnownFn : String → Bool)
    (shadowed : Std.HashSet String) (lv : LVal) (acc : Std.HashSet String) :
    Std.HashSet String :=
  match lv with
  | .var _ => acc
  | .deref p | .arrow p _ => collectAddrFnsExpr isKnownFn shadowed p acc
  | .index a i =>
    collectAddrFnsExpr isKnownFn shadowed i (collectAddrFnsExpr isKnownFn shadowed a acc)
  | .dot b _ => collectAddrFnsLVal isKnownFn shadowed b acc

mutual
  private partial def collectAddrFnsStmts (isKnownFn : String → Bool)
      (shadowed : Std.HashSet String) (ss : List Stmt) (acc : Std.HashSet String) :
      Std.HashSet String :=
    let rec go (sh : Std.HashSet String) (a : Std.HashSet String) :
        List Stmt → Std.HashSet String
      | [] => a
      | s :: rest =>
        match s with
        | .decl _ nm init =>
          let a' := match init with
            | .zeroInit => a
            | .expr e => collectAddrFnsExpr isKnownFn sh e a
          go (sh.insert nm) a' rest
        | .callStmt lhs _ args =>
          let a1 := args.foldl (fun x arg => collectAddrFnsExpr isKnownFn sh arg x) a
          let (a2, sh') := lhs.foldl (fun (x, s0) tgt =>
            match tgt with
            | .decl _ nm => (x, s0.insert nm)
            | .lval lv => (collectAddrFnsLVal isKnownFn s0 lv x, s0)
            | .discard => (x, s0)) (a1, sh)
          go sh' a2 rest
        | .callIndStmt lhs callee args =>
          let a0 := collectAddrFnsExpr isKnownFn sh callee a
          let a1 := args.foldl (fun x arg => collectAddrFnsExpr isKnownFn sh arg x) a0
          let (a2, sh') := lhs.foldl (fun (x, s0) tgt =>
            match tgt with
            | .decl _ nm => (x, s0.insert nm)
            | .lval lv => (collectAddrFnsLVal isKnownFn s0 lv x, s0)
            | .discard => (x, s0)) (a1, sh)
          go sh' a2 rest
        | _ => go sh (collectAddrFnsStmt isKnownFn sh s a) rest
    go shadowed acc ss

  private partial def collectAddrFnsStmt (isKnownFn : String → Bool)
      (shadowed : Std.HashSet String) (s : Stmt) (acc : Std.HashSet String) :
      Std.HashSet String :=
    match s with
    | .empty | .breakStmt | .continueStmt | .gotoStmt _ | .staticAssertStmt _ _ => acc
    | .block ss => collectAddrFnsStmts isKnownFn shadowed ss acc
    | .decl _ _ .zeroInit => acc
    | .decl _ _ (.expr e) => collectAddrFnsExpr isKnownFn shadowed e acc
    | .assign lv _ rhs =>
      collectAddrFnsExpr isKnownFn shadowed rhs (collectAddrFnsLVal isKnownFn shadowed lv acc)
    | .incDec lv _ => collectAddrFnsLVal isKnownFn shadowed lv acc
    | .callStmt lhs _ args =>
      let a1 := args.foldl (fun x arg => collectAddrFnsExpr isKnownFn shadowed arg x) acc
      lhs.foldl (fun x tgt =>
        match tgt with
        | .lval lv => collectAddrFnsLVal isKnownFn shadowed lv x
        | _ => x) a1
    | .callIndStmt lhs callee args =>
      let a0 := collectAddrFnsExpr isKnownFn shadowed callee acc
      let a1 := args.foldl (fun x arg => collectAddrFnsExpr isKnownFn shadowed arg x) a0
      lhs.foldl (fun x tgt =>
        match tgt with
        | .lval lv => collectAddrFnsLVal isKnownFn shadowed lv x
        | _ => x) a1
    | .ifStmt c t e? =>
      let a1 := collectAddrFnsExpr isKnownFn shadowed c acc
      let a2 := collectAddrFnsStmt isKnownFn shadowed t a1
      match e? with
      | some e => collectAddrFnsStmt isKnownFn shadowed e a2
      | none => a2
    | .whileStmt c b | .doWhileStmt b c =>
      let a1 := collectAddrFnsExpr isKnownFn shadowed c acc
      collectAddrFnsStmt isKnownFn shadowed b a1
    | .forStmt init? cond? step? b =>
      let initList := match init? with
        | none => []
        | some (.block ss) => ss
        | some st => [st]
      let tailStmts : List Stmt :=
        (match cond? with | some c => [.assumeStmt c] | none => []) ++
        (match step? with | some st => [st] | none => []) ++
        [b]
      collectAddrFnsStmts isKnownFn shadowed (initList ++ tailStmts) acc
    | .switchStmt sc arms =>
      let a1 := collectAddrFnsExpr isKnownFn shadowed sc acc
      arms.foldl (fun x a => collectAddrFnsStmts isKnownFn shadowed a.body x) a1
    | .retStmt es => es.foldl (fun x e => collectAddrFnsExpr isKnownFn shadowed e x) acc
    | .labelStmt _ inner => collectAddrFnsStmt isKnownFn shadowed inner acc
    | .assumeStmt c | .checkStmt c _ | .assertStmt c _ =>
      collectAddrFnsExpr isKnownFn shadowed c acc
end

/-- Collect all function symbols whose address is taken anywhere in `fn.body`
(either via `&fn` or bare `fn` value decay), respecting parameter/local shadowing. -/
def collectAddrTakenFnsInFn (isKnownFn : String → Bool) (fn : FnDef) :
    Std.HashSet String :=
  let initSh := fn.params.foldl (fun acc (_, nm) => acc.insert nm) ({} : Std.HashSet String)
  collectAddrFnsStmts isKnownFn initSh fn.body {}

end LeanQbe.T.Frontend.C0
