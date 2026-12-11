/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Layout
public import LeanQbe.T.Frontend.C0.Lexer
public import LeanQbe.T.Frontend.C0.Parser
public import LeanQbe.T.Frontend.LexKit
public import LeanQbe.T.Rodata
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# BoringSSL Method-Struct Defunctionalization (`Obj.MethodStruct`)

Pure (non-`meta`) closed-world defunctionalization for C/BoringSSL method structs
(`EVP_MD`, `EVP_CIPHER`, `EVP_AEAD`, `BIO_METHOD`, `SSL_PROTOCOL_METHOD`, `EC_METHOD`):
1. `buildMethodStructPlan`: per-`(Struct, Field)` `CallTable` scoping, 1-based tags (`0` = NULL),
   non-nullable check, and x86-64 6-GPR (Arm64 8-GPR) ABI ceiling enforcement.
2. `desugarMethodStructsToC0`: parses `struct S` / `typedef struct [tag] S`, `static const`
   positional/designated initializers, rewrites fn-ptr fields to `uint32_t`, rewrites
   `p->m != NULL` / `== NULL` / `p->m(args...)`, and emits `call_table` + helpers.
3. `emitMethodStructRodata` / `compileMethodStructsToC0TU`: zero-relocation `RodataDef` serializer.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.LexKit

/-! ## 1. Core Data Model -/

/-- A field inside a BoringSSL-style C method struct.
For `.fnPtr`, `params` is a list of `(paramType, paramName)` pairs. -/
inductive MethodStructField : Type where
  | scalar (name : String) (ty : String)
  | fnPtr (name : String) (retTy : String) (params : List (String × String))
      (nullable : Bool := true)
  deriving Repr, BEq, Inhabited

/-- Return the field name of a `MethodStructField`. -/
def MethodStructField.fieldName : MethodStructField → String
  | .scalar nm _ => nm
  | .fnPtr nm _ _ _ => nm

/-- Schema of a C method struct (`EVP_MD`, `EVP_CIPHER`, `EVP_AEAD`, `BIO_METHOD`, etc.). -/
structure MethodStructDef : Type where
  name : String
  cTag? : Option String := none
  fields : List MethodStructField
  deriving Repr, BEq, Inhabited

/-- Initializer value assigned to one field of a `MethodStructInst`. -/
inductive MethodStructFieldVal : Type where
  | scalar (expr : String)
  | fnRef (fnName : String)
  | nullFn
  deriving Repr, BEq, Inhabited

/-- Static constant instance of a C method struct (`static const S inst = { ... };`). -/
structure MethodStructInst : Type where
  instName : String
  structName : String
  values : List (String × MethodStructFieldVal)
  deriving Repr, BEq, Inhabited

/-- Closed-world per-`(Struct, Field)` dense dispatch table specification.
`params` is a list of `(paramType, paramName)` pairs. -/
structure MethodStructTableSpec : Type where
  structName : String
  fieldName : String
  tableName : String
  retTy : String
  params : List (String × String)
  targets : List String
  deriving Repr, BEq, Inhabited

/-- Complete closed-world defunctionalization plan for all method structs and instances. -/
structure MethodStructPlan : Type where
  defs : List MethodStructDef := []
  insts : List MethodStructInst := []
  tables : List MethodStructTableSpec := []
  tagOf : Std.HashMap (String × String × String) Nat := {}
  instTags : Std.HashMap (String × String) Nat := {}
  deriving Inhabited

/-- Look up the 1-based dispatch tag of `fnName` in slot `(structName, fieldName)`. -/
def MethodStructPlan.getTag? (plan : MethodStructPlan)
    (structName fieldName fnName : String) : Option Nat :=
  plan.tagOf.get? (structName, fieldName, fnName)

/-- Look up the resolved slot tag (`0` for `NULL`, `1..K` for target) of `instName.fieldName`. -/
def MethodStructPlan.getInstTag? (plan : MethodStructPlan)
    (instName fieldName : String) : Option Nat :=
  plan.instTags.get? (instName, fieldName)

/-- Look up the `MethodStructTableSpec` for `(structName, fieldName)`. -/
def MethodStructPlan.getTable? (plan : MethodStructPlan)
    (structName fieldName : String) : Option MethodStructTableSpec :=
  plan.tables.find? fun t => t.structName == structName && t.fieldName == fieldName

private def stripWs (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

private def isVoidTypeStr (ty : String) : Bool := stripWs ty == "void"

private def isBoolTypeStr (ty : String) : Bool :=
  let t := stripWs ty
  t == "bool" || t == "_Bool"

private def emitOneC0CallTable (t : MethodStructTableSpec) : String :=
  let pStr := String.intercalate ", " (t.params.map fun (pt, _) => stripWs pt)
  let rStr := if isVoidTypeStr t.retTy then "()" else s!"({stripWs t.retTy})"
  let tgts := String.intercalate ", " t.targets
  s!"call_table {t.tableName} : ({pStr}) -> {rStr} = \{ {tgts} };"

/-- Emit C0 `call_table` declarations for all non-empty tables in `plan`. -/
def MethodStructPlan.toC0CallTables (plan : MethodStructPlan) : String :=
  let nonEmpty := plan.tables.filter fun t => !t.targets.isEmpty
  String.intercalate "\n" (nonEmpty.map emitOneC0CallTable)

/-! ## 2. Planning & ABI Validation (`buildMethodStructPlan`) -/

private def countCParamGprs (tyStr : String) : Nat :=
  let t := stripWs tyStr
  if t.contains '*' then 1
  else if t == "void" || t == "double" || t == "f64" || t == "v4f64" || t == "v8f64" then 0
  else 1

private def validateFnPtrAbi (structName fieldName : String)
    (params : List (String × String)) : Except String Unit := do
  let gprs := params.foldl (fun acc (pt, _) => acc + countCParamGprs pt) 0
  if gprs > 6 then
    throw (s!"method-struct slot '{structName}::{fieldName}' requires {gprs} GPR arguments, " ++
      "exceeding the x86-64 6-register ABI ceiling (Arm64 allows 8 GPRs); " ++
      "pack excess arguments into a caller-owned parameter-block struct pointer")

/-- Validate method-struct definitions and instances, enforce the 6-GPR ABI ceiling, and
build closed-world per-`(Struct, Field)` `call_table` plans with 1-based tags (`0` = `NULL`). -/
def buildMethodStructPlan (defs : List MethodStructDef) (insts : List MethodStructInst) :
    Except String MethodStructPlan := do
  let mut defMap : Std.HashMap String MethodStructDef := {}
  for d in defs do
    if d.name.isEmpty then throw "method-struct definition must have a non-empty name"
    if defMap.contains d.name then throw s!"duplicate method-struct definition '{d.name}'"
    let mut seenFields : Std.HashSet String := {}
    for f in d.fields do
      let fnm := f.fieldName
      if fnm.isEmpty then throw s!"method-struct '{d.name}' contains a field with empty name"
      if seenFields.contains fnm then throw s!"duplicate field '{fnm}' in '{d.name}'"
      seenFields := seenFields.insert fnm
      if let .fnPtr _ _ params _ := f then validateFnPtrAbi d.name fnm params
    defMap := defMap.insert d.name d
  let mut seenInsts : Std.HashSet String := {}
  let mut instValMaps : Std.HashMap String (Std.HashMap String MethodStructFieldVal) := {}
  for inst in insts do
    if inst.instName.isEmpty then throw "method-struct instance must have a non-empty name"
    if seenInsts.contains inst.instName then throw s!"duplicate instance '{inst.instName}'"
    seenInsts := seenInsts.insert inst.instName
    let some sd := defMap.get? inst.structName
      | throw s!"instance '{inst.instName}' references unknown struct '{inst.structName}'"
    let mut fldMap : Std.HashMap String MethodStructField := {}
    for f in sd.fields do fldMap := fldMap.insert f.fieldName f
    let mut valMap : Std.HashMap String MethodStructFieldVal := {}
    for (fldName, v) in inst.values do
      let some fld := fldMap.get? fldName
        | throw s!"unknown field '{fldName}' in '{inst.instName}' of '{sd.name}'"
      if valMap.contains fldName then throw s!"duplicate field '{fldName}' in '{inst.instName}'"
      match fld, v with
      | .scalar _ _, .scalar _ => pure ()
      | .scalar _ _, _ =>
        throw s!"scalar '{sd.name}::{fldName}' in '{inst.instName}' cannot take fn-ptr"
      | .fnPtr _ _ _ _, .fnRef fnName =>
        if fnName.isEmpty then
          throw s!"empty target for '{sd.name}::{fldName}' in '{inst.instName}'"
        if fnName == "c0_abort" then
          throw s!"'{sd.name}::{fldName}' in '{inst.instName}' cannot target 'c0_abort'"
      | .fnPtr _ _ _ false, .nullFn =>
        throw s!"non-nullable fn-ptr '{sd.name}::{fldName}' in '{inst.instName}' cannot be NULL"
      | .fnPtr _ _ _ true, .nullFn => pure ()
      | .fnPtr _ _ _ _, .scalar _ =>
        throw s!"fn-ptr '{sd.name}::{fldName}' in '{inst.instName}' cannot take scalar value"
      valMap := valMap.insert fldName v
    for f in sd.fields do
      if let .fnPtr fldName _ _ false := f then
        if !valMap.contains fldName then
          throw s!"non-nullable fn-ptr '{sd.name}::{fldName}' omitted in '{inst.instName}'"
    instValMaps := instValMaps.insert inst.instName valMap
  let mut tables : List MethodStructTableSpec := []
  let mut tagOf : Std.HashMap (String × String × String) Nat := {}
  let mut instTags : Std.HashMap (String × String) Nat := {}
  for d in defs do
    let matching := insts.filter fun i => i.structName == d.name
    for f in d.fields do
      if let .fnPtr fldName retTy params _ := f then
        let mut targets : List String := []
        for inst in matching do
          match (instValMaps.getD inst.instName {}).getD fldName .nullFn with
          | .fnRef fnName =>
            let tag ← match tagOf.get? (d.name, fldName, fnName) with
              | some t => pure t
              | none =>
                let t := targets.length + 1
                targets := targets ++ [fnName]
                tagOf := tagOf.insert (d.name, fldName, fnName) t
                pure t
            instTags := instTags.insert (inst.instName, fldName) tag
          | _ => instTags := instTags.insert (inst.instName, fldName) 0
        tables := tables ++ [{
          structName := d.name, fieldName := fldName
          tableName := s!"{d.name}__{fldName}_tbl", retTy, params, targets
        }]
  pure { defs, insts, tables, tagOf, instTags }

/-! ## 3. Source-Preserving C Lexer & Surgical Edit Engine -/

private inductive SrcTokKind : Type where
  | ident (s : String) | num (s : String) | sym (s : String)
  | strLit | charLit | preproc | eof
  deriving Repr, BEq, Inhabited

private structure SrcTok : Type where
  kind : SrcTokKind
  lo : Nat
  hi : Nat
  line : Nat
  nonnullBefore : Bool := false
  deriving Repr, Inhabited

private def sliceChars (chars : Array Char) (lo hi : Nat) : String :=
  String.ofList (chars.extract lo hi).toList

private def strContainsSub (haystack needle : String) : Bool :=
  let n := needle.toList
  if n.isEmpty then true
  else
    let rec go : List Char → Bool
      | [] => false
      | cs@(_ :: rest) => if cs.take n.length == n then true else go rest
    go haystack.toList

private def twoCharSym? (c1 c2 : Char) : Option String :=
  let s := String.ofList [c1, c2]
  if ["->", "==", "!=", "<=", ">=", "&&", "||", "<<", ">>", "++", "--",
      "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^="].contains s then some s else none

private def scanQuoted (chars : Array Char) (start : Nat) (quote : Char) (line0 : Nat) :
    Except String (Nat × Nat) := do
  let mut i := start + 1
  let mut line := line0
  while i < chars.size do
    let c := chars[i]!
    if c == '\\' then
      if i + 1 < chars.size && chars[i + 1]! == '\n' then line := line + 1
      i := i + 2
    else if c == quote then return (i + 1, line)
    else
      if c == '\n' then line := line + 1
      i := i + 1
  throw s!"unterminated literal at line {line0}"

private def lexCSrc (src : String) : Except String (Array SrcTok) := do
  let chars := src.toList.toArray
  let n := chars.size
  let mut i := 0; let mut line := 1; let mut atStart := true; let mut nonnull := false
  let mut toks : Array SrcTok := #[]
  while i < n do
    let c := chars[i]!
    if c.isWhitespace then
      if c == '\n' then line := line + 1; atStart := true
      i := i + 1
    else if c == '/' && i + 1 < n && chars[i + 1]! == '/' then
      let lo := i; i := i + 2
      while i < n && chars[i]! != '\n' do i := i + 1
      if strContainsSub (sliceChars chars lo i) "nonnull" then nonnull := true
      atStart := false
    else if c == '/' && i + 1 < n && chars[i + 1]! == '*' then
      let lo := i; i := i + 2; let mut closed := false
      while i + 1 < n do
        if chars[i]! == '*' && chars[i + 1]! == '/' then i := i + 2; closed := true; break
        if chars[i]! == '\n' then line := line + 1
        i := i + 1
      if !closed then throw s!"unterminated block comment at line {line}"
      if strContainsSub (sliceChars chars lo i) "nonnull" then nonnull := true
      atStart := false
    else if atStart && c == '#' then
      let lo := i
      while i < n do
        if chars[i]! == '\\' && i + 1 < n && chars[i + 1]! == '\n' then
          line := line + 1; i := i + 2
        else if chars[i]! == '\n' then break else i := i + 1
      toks := toks.push { kind := .preproc, lo, hi := i, line }; atStart := false
    else if c == '"' || c == '\'' then
      let (hi, line') ← scanQuoted chars i c line
      let k := if c == '"' then SrcTokKind.strLit else .charLit
      toks := toks.push { kind := k, lo := i, hi, line, nonnullBefore := nonnull }
      nonnull := false; i := hi; line := line'; atStart := false
    else if isIdentStart c then
      let lo := i; i := i + 1
      while i < n && isIdentCont chars[i]! do i := i + 1
      let s := sliceChars chars lo i
      toks := toks.push { kind := .ident s, lo, hi := i, line, nonnullBefore := nonnull }
      nonnull := false; atStart := false
    else if isAsciiDigit c then
      let lo := i; i := i + 1
      while i < n && (isIdentCont chars[i]! || chars[i]! == '.') do i := i + 1
      let s := sliceChars chars lo i
      toks := toks.push { kind := .num s, lo, hi := i, line, nonnullBefore := nonnull }
      nonnull := false; atStart := false
    else
      let (symStr, adv) :=
        if i + 2 < n && c == '.' && chars[i + 1]! == '.' && chars[i + 2]! == '.' then ("...", 3)
        else if i + 1 < n then
          match twoCharSym? c chars[i + 1]! with
          | some s => (s, 2) | none => (String.singleton c, 1)
        else (String.singleton c, 1)
      let symTok : SrcTok := {
        kind := .sym symStr, lo := i, hi := i + adv, line, nonnullBefore := nonnull
      }
      toks := toks.push symTok
      nonnull := false; i := i + adv; atStart := false
  pure (toks.push { kind := .eof, lo := n, hi := n, line, nonnullBefore := nonnull })

private structure SrcEdit : Type where
  lo : Nat
  hi : Nat
  text : String
  order : Nat
  deriving Inhabited

private def applySrcEdits (src : String) (edits : List SrcEdit) : Except String String := do
  let sorted := edits.toArray.qsort fun a b =>
    if a.lo != b.lo then a.lo < b.lo else if a.hi != b.hi then a.hi < b.hi else a.order < b.order
  let chars := src.toList.toArray; let mut out := ""; let mut pos := 0
  for ed in sorted do
    if ed.lo < pos then throw s!"internal error: overlapping source edit at offset {ed.lo} < {pos}"
    out := out ++ sliceChars chars pos ed.lo ++ ed.text; pos := ed.hi
  pure (out ++ sliceChars chars pos chars.size)

/-! ## 4. Struct, Field, & Initializer Parsing -/

private def tokText (chars : Array Char) (t : SrcTok) : String := sliceChars chars t.lo t.hi

private def findMatchingDelim (toks : Array SrcTok) (openIdx : Nat)
    (openSym closeSym : String) : Except String Nat := do
  let mut depth : Nat := 0; let mut i := openIdx
  while i < toks.size do
    match toks[i]!.kind with
    | .sym s =>
      if s == openSym then depth := depth + 1
      else if s == closeSym then depth := depth - 1; if depth == 0 then return i
    | .eof => break | _ => pure ()
    i := i + 1
  throw s!"unmatched '{openSym}' at line {toks[openIdx]!.line}"

private def splitTopLevelCommas (toks : Array SrcTok) (lo hi : Nat) : List (Nat × Nat) := Id.run do
  let mut res : List (Nat × Nat) := []
  let mut pD := 0; let mut bD := 0; let mut kD := 0; let mut seg := lo; let mut i := lo
  while i < hi do
    match toks[i]!.kind with
    | .sym "(" => pD := pD + 1 | .sym ")" => if pD > 0 then pD := pD - 1
    | .sym "[" => bD := bD + 1 | .sym "]" => if bD > 0 then bD := bD - 1
    | .sym "{" => kD := kD + 1 | .sym "}" => if kD > 0 then kD := kD - 1
    | .sym "," =>
      if pD == 0 && bD == 0 && kD == 0 then res := res ++ [(seg, i)]; seg := i + 1
    | _ => pure ()
    i := i + 1
  if seg < hi then res := res ++ [(seg, hi)]
  pure res

private def renderTypeTokens (chars : Array Char) (toks : Array SrcTok) (lo hi : Nat) : String :=
  Id.run do
    let mut out := ""
    let mut prevStar := false
    for idx in [lo:hi] do
      let t := tokText chars toks[idx]!
      if t == "*" then
        out := if out.isEmpty || prevStar then out ++ "*" else out ++ " *"
        prevStar := true
      else if t == "[" || t == "]" then
        out := out ++ t; prevStar := false
      else
        out := if out.isEmpty then t else out ++ " " ++ t
        prevStar := false
    pure (stripWs out)

private def isQualifierTok : SrcTokKind → Bool
  | .ident "const" | .ident "volatile" | .ident "restrict" => true
  | _ => false

private def stripQuals (toks : Array SrcTok) (lo hi : Nat) : Nat := Id.run do
  let mut i := lo
  while i < hi && isQualifierTok toks[i]!.kind do i := i + 1
  pure i

private def extractPtrTargetType? (toks : Array SrcTok) (lo hi : Nat) : Option String := Id.run do
  let mut i := stripQuals toks lo hi
  if i < hi && toks[i]!.kind == .ident "struct" then i := i + 1
  if i + 1 >= hi then return none
  let .ident tyNm := toks[i]!.kind | return none
  i := i + 1
  while i < hi && isQualifierTok toks[i]!.kind do i := i + 1
  if i < hi && toks[i]!.kind == .sym "*" then
    let mut j := i + 1
    while j < hi && isQualifierTok toks[j]!.kind do j := j + 1
    if j == hi then return some tyNm
  return none

private def c0BuiltinTypeWords : List String :=
  ["void", "bool", "_Bool", "char", "short", "int", "long", "signed", "unsigned",
   "double", "f64", "v4f64", "v8f64", "u8", "u16", "u32", "u64", "i8", "i16", "i32",
   "i64", "ref", "const", "volatile", "struct", "union", "enum", "uint8_t", "uint16_t",
   "uint32_t", "uint64_t", "int8_t", "int16_t", "int32_t", "int64_t", "size_t",
   "uintptr_t", "intptr_t", "ptrdiff_t"]

private def parseParamPair (chars : Array Char) (toks : Array SrcTok) (lo hi : Nat) :
    Except String (String × String) := do
  if lo >= hi then throw "empty parameter in function-pointer field"
  let (effHi, extraPtr) :=
    if hi >= lo + 2 && toks[hi - 2]!.kind == .sym "[" && toks[hi - 1]!.kind == .sym "]" then
      (hi - 2, true)
    else (hi, false)
  let mut tyHi := effHi; let mut pName := ""
  if effHi > lo + 1 then
    if let .ident nm := toks[effHi - 1]!.kind then
      let prev := toks[effHi - 2]!.kind
      let nonAgg := prev != .ident "struct" && prev != .ident "union" && prev != .ident "enum"
      if nonAgg && !isQualifierTok prev && !c0BuiltinTypeWords.contains nm then
        pName := nm; tyHi := effHi - 1
  let ty0 := renderTypeTokens chars toks lo tyHi
  pure (if extraPtr then s!"{ty0} *" else ty0, pName)

private def parseFnPtrParams (chars : Array Char) (toks : Array SrcTok)
    (openP closeP : Nat) : Except String (List (String × String)) := do
  if closeP == openP + 1 then return []
  if closeP == openP + 2 && toks[openP + 1]!.kind == .ident "void" then return []
  (splitTopLevelCommas toks (openP + 1) closeP).mapM fun (a, b) => parseParamPair chars toks a b

private def tryParseFnPtrField (chars : Array Char) (toks : Array SrcTok)
    (stmtLo stmtHi : Nat) (nonnull : Bool) : Except String (Option MethodStructField) := do
  if stmtHi < stmtLo + 6 then return none
  let mut pOpen? : Option Nat := none
  for i in [stmtLo : stmtHi - 1] do
    if toks[i]!.kind == .sym "(" && toks[i + 1]!.kind == .sym "*" then
      pOpen? := some i; break
  let some pOpen := pOpen? | return none
  let pClose ← findMatchingDelim toks pOpen "(" ")"
  if pClose >= stmtHi || pClose < pOpen + 3 then return none
  if pClose + 1 >= stmtHi || toks[pClose + 1]!.kind != .sym "(" then return none
  let argClose ← findMatchingDelim toks (pClose + 1) "(" ")"
  if argClose + 1 != stmtHi then return none
  let .ident fieldName := toks[pClose - 1]!.kind
    | throw s!"expected field name in function-pointer declarator at line {toks[pOpen]!.line}"
  let retTy := renderTypeTokens chars toks stmtLo pOpen
  if retTy.isEmpty then throw s!"missing return type for function-pointer field '{fieldName}'"
  let params ← parseFnPtrParams chars toks (pClose + 1) argClose
  pure (some (.fnPtr fieldName retTy params (!nonnull)))

private def checkTrailingNonnull (chars : Array Char) (toks : Array SrcTok)
    (semiIdx : Nat) : Bool :=
  let semiTok := toks[semiIdx]!
  let nextTok := toks[semiIdx + 1]!
  if nextTok.nonnullBefore && nextTok.line == semiTok.line then true
  else
    let lineText := sliceChars chars semiTok.hi (min chars.size (semiTok.hi + 80))
    strContainsSub (String.ofList (lineText.toList.takeWhile (· != '\n'))) "nonnull"

private structure ParsedStructBody : Type where
  fields : List MethodStructField
  fnPtrEdits : List (Nat × Nat × String)
  fieldPtrTargets : List (String × String)

private def stripTrailDims (toks : Array SrcTok) (s0 s1 : Nat) : Nat := Id.run do
  let mut nameEnd := s1
  while nameEnd > s0 + 2 && toks[nameEnd - 1]!.kind == .sym "]" do
    let mut k := nameEnd - 2
    while k > s0 && toks[k]!.kind != .sym "[" do k := k - 1
    if toks[k]!.kind == .sym "[" then nameEnd := k else break
  pure nameEnd

private def parseStructFields (chars : Array Char) (toks : Array SrcTok)
    (lbrace rbrace : Nat) : Except String ParsedStructBody := do
  let mut i := lbrace + 1; let mut fields : List MethodStructField := []
  let mut fnPtrEdits : List (Nat × Nat × String) := []
  let mut ptrTargets : List (String × String) := []
  while i < rbrace do
    if toks[i]!.kind == .preproc then i := i + 1; continue
    if toks[i]!.kind == .ident "_Static_assert" || toks[i]!.kind == .ident "static_assert" then
      let mut j := i + 1
      while j < rbrace && toks[j]!.kind != .sym ";" do j := j + 1
      i := j + 1; continue
    let stmtLo := i; let mut j := i; let mut pD := 0; let mut bD := 0; let mut kD := 0
    while j < rbrace do
      match toks[j]!.kind with
      | .sym "(" => pD := pD + 1 | .sym ")" => if pD > 0 then pD := pD - 1
      | .sym "[" => bD := bD + 1 | .sym "]" => if bD > 0 then bD := bD - 1
      | .sym "{" => kD := kD + 1 | .sym "}" => if kD > 0 then kD := kD - 1
      | .sym ";" => if pD == 0 && bD == 0 && kD == 0 then break
      | _ => pure ()
      j := j + 1
    if j >= rbrace then throw s!"missing ';' in struct field at line {toks[stmtLo]!.line}"
    let hasNonnull := (List.range (j - stmtLo)).any (fun k => toks[stmtLo + k]!.nonnullBefore) ||
      checkTrailingNonnull chars toks j
    match ← tryParseFnPtrField chars toks stmtLo j hasNonnull with
    | some fp =>
      fields := fields ++ [fp]
      fnPtrEdits := fnPtrEdits ++ [(toks[stmtLo]!.lo, toks[j]!.hi, s!"uint32_t {fp.fieldName};")]
    | none =>
      match splitTopLevelCommas toks stmtLo j with
      | [] => pure ()
      | [(s0, s1)] =>
        let nameEnd := stripTrailDims toks s0 s1
        if nameEnd > s0 + 1 then
          if let .ident fldNm := toks[nameEnd - 1]!.kind then
            let tyPre := renderTypeTokens chars toks s0 (nameEnd - 1)
            let dims := if nameEnd < s1 then renderTypeTokens chars toks nameEnd s1 else ""
            fields := fields ++ [.scalar fldNm (tyPre ++ dims)]
            if dims.isEmpty then
              if let some tgt := extractPtrTargetType? toks s0 (nameEnd - 1) then
                ptrTargets := ptrTargets ++ [(fldNm, tgt)]
      | (f0, f1) :: restSegs =>
        if f1 > f0 + 1 then
          if let .ident fld0 := toks[f1 - 1]!.kind then
            let mut baseEnd := f1 - 1
            while baseEnd > f0 && toks[baseEnd - 1]!.kind == .sym "*" do baseEnd := baseEnd - 1
            let baseTy := renderTypeTokens chars toks f0 baseEnd
            fields := fields ++ [.scalar fld0 (renderTypeTokens chars toks f0 (f1 - 1))]
            if let some tgt := extractPtrTargetType? toks f0 (f1 - 1) then
              ptrTargets := ptrTargets ++ [(fld0, tgt)]
            for (r0, r1) in restSegs do
              if r1 > r0 then
                if let .ident fldK := toks[r1 - 1]!.kind then
                  let stars := renderTypeTokens chars toks r0 (r1 - 1)
                  let tyK := if stars.isEmpty then baseTy else s!"{baseTy} {stars}"
                  fields := fields ++ [.scalar fldK tyK]
    i := j + 1
  pure { fields, fnPtrEdits, fieldPtrTargets := ptrTargets }

/-! ## 5. Instance Parsing & Helper Emission -/

private structure MethodStructMeta : Type where
  def_ : MethodStructDef
  hasTypedef : Bool
  structSemiHi : Nat
  fnPtrEdits : List (Nat × Nat × String)
  deriving Inhabited

private def MethodStructMeta.cTypeRef (m : MethodStructMeta) : String :=
  if m.hasTypedef then m.def_.name else s!"struct {m.def_.cTag?.getD m.def_.name}"

private structure ParsedInstMeta : Type where
  inst : MethodStructInst
  declLo : Nat
  semiHi : Nat
  deriving Inhabited

private structure ParsedFnMeta : Type where
  name : String
  retStruct? : Option String
  params : List (String × Option String)
  lbraceIdx : Nat
  rbraceIdx : Nat
  deriving Inhabited

private def isNullLiteralTokens (toks : Array SrcTok) (lo hi : Nat) : Bool :=
  if hi != lo + 1 then false
  else match toks[lo]!.kind with
    | .ident "NULL" | .ident "nullptr" => true
    | .num s => ["0", "0u", "0l", "0ul", "0ll", "0ull", "0x0", "0x0u"].contains s.toLower
    | _ => false

private def parseFieldInitVal (chars : Array Char) (toks : Array SrcTok) (lo hi : Nat)
    (fld : MethodStructField) (instName : String) : Except String MethodStructFieldVal := do
  if lo >= hi then throw s!"empty initializer for field '{fld.fieldName}' in '{instName}'"
  match fld with
  | .scalar _ _ =>
    let raw := stripWs (sliceChars chars toks[lo]!.lo toks[hi - 1]!.hi)
    pure (.scalar (if raw == "nullptr" then "NULL" else raw))
  | .fnPtr fldName _ _ _ =>
    let mut a := lo; let mut b := hi
    while b > a + 2 && toks[a]!.kind == .sym "(" && toks[b - 1]!.kind == .sym ")" do
      if (← findMatchingDelim toks a "(" ")") == b - 1 then a := a + 1; b := b - 1 else break
    if isNullLiteralTokens toks a b then return .nullFn
    if b >= a + 4 && toks[a]!.kind == .sym "(" then
      let m ← findMatchingDelim toks a "(" ")"
      if m + 1 < b && isNullLiteralTokens toks (m + 1) b then return .nullFn
    if b == a + 1 then
      if let .ident fnName := toks[a]!.kind then return .fnRef fnName
    if b == a + 2 && toks[a]!.kind == .sym "&" then
      if let .ident fnName := toks[a + 1]!.kind then return .fnRef fnName
    throw (s!"fn-ptr field '{fldName}' in '{instName}' requires a function name or NULL " ++
      s!"at line {toks[lo]!.line}")

private def parseMethodStructInit (chars : Array Char) (toks : Array SrcTok)
    (lbrace rbrace : Nat) (sd : MethodStructDef) (instName : String) :
    Except String (List (String × MethodStructFieldVal)) := do
  let segs := splitTopLevelCommas toks (lbrace + 1) rbrace
  let mut fieldMap : Std.HashMap String MethodStructField := {}
  for f in sd.fields do fieldMap := fieldMap.insert f.fieldName f
  if segs.any fun (a, b) => a < b && toks[a]!.kind == .sym "." then
    let mut vals : List (String × MethodStructFieldVal) := []
    for (a, b) in segs do
      if a >= b then continue
      if toks[a]!.kind != .sym "." || a + 2 >= b || toks[a + 2]!.kind != .sym "=" then
        throw (s!"expected '.field = value' in designated initializer of '{instName}' " ++
          s!"at line {toks[a]!.line}")
      let .ident fldName := toks[a + 1]!.kind
        | throw s!"expected field name after '.' in '{instName}' at line {toks[a + 1]!.line}"
      let some fld := fieldMap.get? fldName
        | throw s!"unknown field '{fldName}' in initializer of '{instName}' for '{sd.name}'"
      vals := vals ++ [(fldName, ← parseFieldInitVal chars toks (a + 3) b fld instName)]
    pure vals
  else
    if segs.length > sd.fields.length then
      throw (s!"too many positional initializers ({segs.length} > {sd.fields.length}) in " ++
        s!"instance '{instName}' of '{sd.name}'")
    (segs.zip sd.fields).mapM fun ((a, b), fld) => do
      if a >= b then throw s!"empty positional initializer for '{fld.fieldName}' in '{instName}'"
      pure (fld.fieldName, ← parseFieldInitVal chars toks a b fld instName)

private def emitZeroRetExpr (retTy : String) : String :=
  let r := stripWs retTy
  if r == "void" then "" else if isBoolTypeStr r then "false"
  else if r == "double" || r == "f64" then "0.0" else if r.contains '*' then "NULL" else s!"({r})0"

private def emitInstInitHelper (m : MethodStructMeta) (plan : MethodStructPlan)
    (inst : MethodStructInst) : String :=
  let enumItems := m.def_.fields.filterMap fun
    | .fnPtr fn _ _ _ =>
      let tag := plan.getInstTag? inst.instName fn |>.getD 0
      some s!"  {inst.instName}__TAG_{fn} = {tag}"
    | .scalar _ _ => none
  let enumBlk :=
    if enumItems.isEmpty then ""
    else s!"enum \{\n{String.intercalate ",\n" enumItems}\n};\n\n"
  let valMap : Std.HashMap String MethodStructFieldVal :=
    inst.values.foldl (fun acc (k, v) => acc.insert k v) {}
  let assigns := m.def_.fields.map fun
    | .scalar fn ty =>
      let e := match valMap.get? fn with
        | some (.scalar x) => x
        | _ => if isBoolTypeStr ty then "false" else "0"
      s!"  out->{fn} = {e};"
    | .fnPtr fn _ _ _ => s!"  out->{fn} = {plan.getInstTag? inst.instName fn |>.getD 0}U;"
  let body := String.intercalate "\n" assigns
  s!"{enumBlk}static inline void {inst.instName}__init({m.cTypeRef} *out) \{\n{body}\n}"

private def emitHasHelpers (m : MethodStructMeta) : String :=
  let ls := m.def_.fields.filterMap fun
    | .fnPtr fn _ _ _ =>
      some (s!"static inline bool {m.def_.name}__has_{fn}(const {m.cTypeRef} *self) \{\n" ++
        s!"  return self->{fn} != 0U;\n}")
    | .scalar _ _ => none
  String.intercalate "\n\n" ls

private def emitCallHelperAndTable (m : MethodStructMeta) (spec : MethodStructTableSpec) : String :=
  let named := (spec.params.zipIdx).map fun ((pt, pn), idx) =>
    let clean :=
      if pn.isEmpty then s!"arg{idx}" else if pn == "self" then s!"_arg_self_{idx}" else pn
    (stripWs pt, clean)
  let allP := (s!"const {m.cTypeRef} *self") ::
    (named.map fun (pt, pn) => if pt.endsWith "*" then s!"{pt}{pn}" else s!"{pt} {pn}")
  let sig := String.intercalate ", " allP
  let ret := stripWs spec.retTy
  let isV := isVoidTypeStr ret
  if spec.targets.isEmpty then
    let voids := ("  (void)self;") :: (named.map fun (_, pn) => s!"  (void){pn};")
    let retL := if isV then "  return;" else s!"  return {emitZeroRetExpr ret};"
    s!"static inline {ret} {m.def_.name}__call_{spec.fieldName}({sig}) \{\n" ++
    String.intercalate "\n" voids ++ "\n  check(false);\n" ++ retL ++ "\n}"
  else
    let args := String.intercalate ", " (named.map (·.2))
    let callE := s!"{spec.tableName}[self->{spec.fieldName} - 1U]({args})"
    let body := if isV then s!"  check(self->{spec.fieldName} != 0U);\n  {callE};\n  return;"
      else s!"  check(self->{spec.fieldName} != 0U);\n  return {callE};"
    let fn := s!"static inline {ret} {m.def_.name}__call_{spec.fieldName}({sig}) \{\n{body}\n}"
    s!"{emitOneC0CallTable spec}\n\n{fn}"

/-! ## 6. Scoped Function-Body Call & Null-Check Rewriter -/

private structure RewriteCtx : Type where
  chars : Array Char
  toks : Array SrcTok
  methodStructs : Std.HashMap String MethodStructDef
  fnPtrFields : Std.HashMap (String × String) (Option String)
  typeAliases : Std.HashMap String String
  structFields : Std.HashMap (String × String) String
  fnRetTypes : Std.HashMap String String

private def lookupVarScope (scopes : List (Std.HashMap String String)) (nm : String) :
    Option String :=
  scopes.findSome? (·.get? nm)

private def addVarToTopScope (scopes : List (Std.HashMap String String))
    (nm ty : String) : List (Std.HashMap String String) :=
  match scopes with
  | [] => [({} : Std.HashMap String String).insert nm ty]
  | s :: r => s.insert nm ty :: r

private def resolveFieldStruct (ctx : RewriteCtx) (structNm fld : String) : Option String :=
  let canon := ctx.typeAliases.getD structNm structNm
  (ctx.structFields.get? (canon, fld) <|> (ctx.fnPtrFields.get? (canon, fld)).join).map
    fun t => ctx.typeAliases.getD t t

private def isMethodFnPtr (ctx : RewriteCtx) (structNm? : Option String) (fld : String) :
    Option String :=
  structNm?.bind fun s =>
    let canon := ctx.typeAliases.getD s s
    if ctx.fnPtrFields.contains (canon, fld) then some canon else none

private def startsDeclAt (ctx : RewriteCtx) (idx limit : Nat) : Bool :=
  idx < limit && match ctx.toks[idx]!.kind with
    | .ident nm =>
      c0BuiltinTypeWords.contains nm || ctx.typeAliases.contains nm || ctx.methodStructs.contains nm
    | _ => false

private def scanLocalDeclVars (ctx : RewriteCtx) (scopes : List (Std.HashMap String String))
    (lo hi : Nat) : List (Std.HashMap String String) := Id.run do
  let mut sc := scopes
  let mut i := stripQuals ctx.toks lo hi
  if i < hi && (ctx.toks[i]!.kind == .ident "struct" || ctx.toks[i]!.kind == .ident "union") then
    i := i + 1
  let baseTy? := match ctx.toks[i]?.map (·.kind) with
    | some (.ident nm) => some (ctx.typeAliases.getD nm nm) | _ => none
  for (s0, s1) in splitTopLevelCommas ctx.toks (i + 1) hi do
    let mut eqIdx := s1; let mut k := s0; let mut pD := 0
    while k < s1 do
      match ctx.toks[k]!.kind with
      | .sym "(" => pD := pD + 1 | .sym ")" => if pD > 0 then pD := pD - 1
      | .sym "=" => if pD == 0 then eqIdx := k; break
      | _ => pure ()
      k := k + 1
    if eqIdx > s0 then
      let nameIdx := stripTrailDims ctx.toks s0 eqIdx - 1
      if nameIdx >= s0 then
        if let .ident varNm := ctx.toks[nameIdx]!.kind then
          let hasPtr := (List.range (nameIdx - s0)).any fun off =>
            ctx.toks[s0 + off]!.kind == .sym "*"
          if let some bTy := baseTy? then
            if hasPtr && (ctx.methodStructs.contains bTy ||
                ctx.structFields.toList.any fun ((sn, _), _) => sn == bTy) then
              sc := addVarToTopScope sc varNm bTy
  pure sc

mutual
  private partial def rewriteExprSlice (ctx : RewriteCtx)
      (scopes : List (Std.HashMap String String)) (lo hi : Nat) :
      Except String (String × Bool) := do
    if lo >= hi then return ("", false)
    let mut out := ""; let mut anyChg := false; let mut lastHi := ctx.toks[lo]!.lo; let mut i := lo
    while i < hi do
      let tok := ctx.toks[i]!
      if (tok.kind == .ident "NULL" || tok.kind == .ident "nullptr") && i + 2 < hi &&
          (ctx.toks[i + 1]!.kind == .sym "==" || ctx.toks[i + 1]!.kind == .sym "!=") then
        let opStr := tokText ctx.chars ctx.toks[i + 1]!
        let (rhsEnd, rhsTxt, rhsChg, rhsFnPtr?) ← rewritePostfixChain ctx scopes (i + 2) hi
        if rhsFnPtr?.isSome || rhsChg then
          let lhs := if rhsFnPtr?.isSome then "0U" else "NULL"
          let rep :=
            if rhsFnPtr?.isSome then s!"({lhs} {opStr} {rhsTxt})" else s!"{lhs} {opStr} {rhsTxt}"
          out := out ++ sliceChars ctx.chars lastHi tok.lo ++ rep
          anyChg := true; lastHi := ctx.toks[rhsEnd - 1]!.hi; i := rhsEnd; continue
      match tok.kind with
      | .ident _ | .sym "(" =>
        let (endIdx, chainText, changed, _) ← rewritePostfixChain ctx scopes i hi
        if changed then
          out := out ++ sliceChars ctx.chars lastHi tok.lo ++ chainText
          anyChg := true; lastHi := ctx.toks[endIdx - 1]!.hi
        i := endIdx
      | _ => i := i + 1
    if !anyChg then return (sliceChars ctx.chars ctx.toks[lo]!.lo ctx.toks[hi - 1]!.hi, false)
    pure (out ++ sliceChars ctx.chars lastHi ctx.toks[hi - 1]!.hi, true)

  private partial def rewritePostfixChain (ctx : RewriteCtx)
      (scopes : List (Std.HashMap String String)) (startIdx limit : Nat) :
      Except String (Nat × String × Bool × Option String) := do
    let t0 := ctx.toks[startIdx]!
    let mut curText := ""; let mut changed := false
    let mut curType : Option String := none; let mut idx := startIdx
    let mut trailingFnPtr? : Option String := none
    match t0.kind with
    | .ident nm =>
      curText := nm; curType := lookupVarScope scopes nm; idx := startIdx + 1
      if idx < limit && ctx.toks[idx]!.kind == .sym "(" then
        let closeP ← findMatchingDelim ctx.toks idx "(" ")"
        let mut argTexts : List String := []
        for (a0, a1) in splitTopLevelCommas ctx.toks (idx + 1) closeP do
          let (atxt, achg) ← rewriteExprSlice ctx scopes a0 a1
          if achg then changed := true
          argTexts := argTexts ++ [atxt]
        curText := s!"{nm}({String.intercalate ", " argTexts})"
        curType := ctx.fnRetTypes.get? nm; idx := closeP + 1
    | .sym "(" =>
      let closeP ← findMatchingDelim ctx.toks startIdx "(" ")"
      let castTy? := extractPtrTargetType? ctx.toks (startIdx + 1) closeP |>.map
        fun t => ctx.typeAliases.getD t t
      let hasOp := closeP + 1 < limit &&
        (ctx.toks[closeP + 1]!.kind matches .ident _ || ctx.toks[closeP + 1]!.kind == .sym "(")
      if let (some castTy, true) := (castTy?, hasOp) then
        let (opEnd, opText, opChg, _) ← rewritePostfixChain ctx scopes (closeP + 1) limit
        if opChg then changed := true
        curText := sliceChars ctx.chars t0.lo ctx.toks[closeP]!.hi ++ opText
        curType := some castTy; idx := opEnd
      else
        let (innerText, innerChg) ← rewriteExprSlice ctx scopes (startIdx + 1) closeP
        if innerChg then changed := true
        curText := s!"({innerText})"
        if closeP == startIdx + 2 then
          if let .ident innerNm := ctx.toks[startIdx + 1]!.kind then
            curType := lookupVarScope scopes innerNm
        idx := closeP + 1
    | _ => return (startIdx + 1, tokText ctx.chars t0, false, none)
    while idx < limit do
      match ctx.toks[idx]!.kind with
      | .sym "[" =>
        let closeB ← findMatchingDelim ctx.toks idx "[" "]"
        let (idxText, idxChg) ← rewriteExprSlice ctx scopes (idx + 1) closeB
        if idxChg then changed := true
        curText := s!"{curText}[{idxText}]"; curType := none; trailingFnPtr? := none
        idx := closeB + 1
      | .sym "." =>
        if idx + 1 < limit then
          if let .ident fld := ctx.toks[idx + 1]!.kind then
            curText := s!"{curText}.{fld}"; curType := curType.bind (resolveFieldStruct ctx · fld)
            trailingFnPtr? := none; idx := idx + 2
          else break
        else break
      | .sym "->" =>
        if idx + 1 >= limit then break
        let .ident fld := ctx.toks[idx + 1]!.kind | break
        if let some mStruct := isMethodFnPtr ctx curType fld then
          if idx + 2 < limit && ctx.toks[idx + 2]!.kind == .sym "(" then
            let closeP ← findMatchingDelim ctx.toks (idx + 2) "(" ")"
            let argTexts ← (splitTopLevelCommas ctx.toks (idx + 3) closeP).mapM fun (a0, a1) =>
              do pure (← rewriteExprSlice ctx scopes a0 a1).1
            curText := s!"{mStruct}__call_{fld}({String.intercalate ", " (curText :: argTexts)})"
            changed := true; trailingFnPtr? := none
            curType := (ctx.fnPtrFields.getD (mStruct, fld) none).map
              fun t => ctx.typeAliases.getD t t
            idx := closeP + 1
          else if idx + 3 < limit &&
              (ctx.toks[idx + 2]!.kind == .sym "==" || ctx.toks[idx + 2]!.kind == .sym "!=") &&
              (ctx.toks[idx + 3]!.kind == .ident "NULL" ||
               ctx.toks[idx + 3]!.kind == .ident "nullptr") then
            curText := s!"({curText}->{fld} {tokText ctx.chars ctx.toks[idx + 2]!} 0U)"
            changed := true; trailingFnPtr? := none; curType := none; idx := idx + 4
          else
            curText := s!"{curText}->{fld}"; trailingFnPtr? := some mStruct
            curType := none; idx := idx + 2
        else
          curText := s!"{curText}->{fld}"; curType := curType.bind (resolveFieldStruct ctx · fld)
          trailingFnPtr? := none; idx := idx + 2
      | _ => break
    pure (idx, curText, changed, trailingFnPtr?)
end

private def scanToDelim (toks : Array SrcTok) (startIdx limit : Nat)
    (stopSym : String) : Except String Nat := do
  let mut j := startIdx
  let mut pD := 0; let mut bD := 0
  while j < limit do
    match toks[j]!.kind with
    | .sym "(" => pD := pD + 1 | .sym ")" => if pD > 0 then pD := pD - 1
    | .sym "[" => bD := bD + 1 | .sym "]" => if bD > 0 then bD := bD - 1
    | .sym "{" => j ← findMatchingDelim toks j "{" "}"
    | .sym s => if s == stopSym && pD == 0 && bD == 0 then break
    | _ => pure ()
    j := j + 1
  pure j

private partial def rewriteBlockStmts (ctx : RewriteCtx)
    (initScopes : List (Std.HashMap String String)) (lbrace rbrace : Nat) :
    Except String (List SrcEdit) := do
  let mut scopes := initScopes; let mut edits : List SrcEdit := []; let mut i := lbrace + 1
  let addSlice := fun (eds : List SrcEdit) (sc : List (Std.HashMap String String))
      (loIdx hiIdx : Nat) => do
    let (txt, chg) ← rewriteExprSlice ctx sc loIdx hiIdx
    if chg && hiIdx > loIdx then
      pure (eds ++ [{ lo := ctx.toks[loIdx]!.lo, hi := ctx.toks[hiIdx - 1]!.hi,
                       text := txt, order := 0 }])
    else pure eds
  while i < rbrace do
    let k := ctx.toks[i]!.kind
    if k == .preproc || k == .sym ";" || k == .ident "else" || k == .ident "do" then i := i + 1
    else if k == .sym "{" then
      let closeB ← findMatchingDelim ctx.toks i "{" "}"
      edits := edits ++ (← rewriteBlockStmts ctx ({} :: scopes) i closeB); i := closeB + 1
    else if k == .ident "for" && i + 1 < rbrace && ctx.toks[i + 1]!.kind == .sym "(" then
      let closeP ← findMatchingDelim ctx.toks (i + 1) "(" ")"
      let mut loopScopes := {} :: scopes; let mut s1 := i + 2
      while s1 < closeP && ctx.toks[s1]!.kind != .sym ";" do s1 := s1 + 1
      if startsDeclAt ctx (i + 2) s1 then loopScopes := scanLocalDeclVars ctx loopScopes (i + 2) s1
      edits ← addSlice edits loopScopes (i + 2) closeP
      if closeP + 1 < rbrace && ctx.toks[closeP + 1]!.kind == .sym "{" then
        let closeB ← findMatchingDelim ctx.toks (closeP + 1) "{" "}"
        edits := edits ++ (← rewriteBlockStmts ctx loopScopes (closeP + 1) closeB); i := closeB + 1
      else
        let j ← scanToDelim ctx.toks (closeP + 1) rbrace ";"
        edits ← addSlice edits loopScopes (closeP + 1) j; i := j + 1
    else if (k == .ident "if" || k == .ident "while" || k == .ident "switch") &&
        i + 1 < rbrace && ctx.toks[i + 1]!.kind == .sym "(" then
      let closeP ← findMatchingDelim ctx.toks (i + 1) "(" ")"
      edits ← addSlice edits scopes (i + 2) closeP; i := closeP + 1
    else if k == .ident "case" || k == .ident "default" then
      while i < rbrace && ctx.toks[i]!.kind != .sym ":" do i := i + 1
      i := i + 1
    else if i + 1 < rbrace && ctx.toks[i + 1]!.kind == .sym ":" then i := i + 2
    else
      let j ← scanToDelim ctx.toks i rbrace ";"
      if startsDeclAt ctx i j then scopes := scanLocalDeclVars ctx scopes i j
      edits ← addSlice edits scopes i j; i := j + 1
  pure edits

/-! ## 7. Full Source Parser & Desugarer (`desugarMethodStructsToC0`) -/

private structure ScanState : Type where
  defsMeta : List MethodStructMeta := []
  byNameOrTag : Std.HashMap String MethodStructMeta := {}
  typeAliases : Std.HashMap String String := {}
  tagToTypedef : Std.HashMap String String := {}
  structFields : Std.HashMap (String × String) String := {}
  parsedInsts : List ParsedInstMeta := []
  parsedFns : List ParsedFnMeta := []
  fnEndPos : Std.HashMap String Nat := {}
  fnRetTypes : Std.HashMap String String := {}

private def registerStructBody (st0 : ScanState) (chars : Array Char) (toks : Array SrcTok)
    (lbrace rbrace semiIdx : Nat) (canon : String) (tag? : Option String)
    (hasTypedef : Bool) : Except String ScanState := do
  let body ← parseStructFields chars toks lbrace rbrace
  let mut st := {
    st0 with
    typeAliases := st0.typeAliases.insert canon canon
  }
  if let some tag := tag? then
    st := { st with typeAliases := st.typeAliases.insert tag canon }
    if hasTypedef then
      st := { st with tagToTypedef := st.tagToTypedef.insert tag canon }
  for (fldNm, tgt) in body.fieldPtrTargets do
    st := { st with structFields := st.structFields.insert (canon, fldNm) tgt }
  if body.fields.any (fun | .fnPtr _ _ _ _ => true | _ => false) then
    let sd : MethodStructDef := { name := canon, cTag? := tag?, fields := body.fields }
    let m : MethodStructMeta := {
      def_ := sd, hasTypedef, structSemiHi := toks[semiIdx]!.hi, fnPtrEdits := body.fnPtrEdits
    }
    let mut byNT := st.byNameOrTag.insert canon m
    if let some tag := tag? then byNT := byNT.insert tag m
    st := { st with defsMeta := st.defsMeta ++ [m], byNameOrTag := byNT }
  pure st

private def parseTopParamVar (toks : Array SrcTok) (lo hi : Nat) :
    Option (String × Option String) := Id.run do
  if lo >= hi || (hi == lo + 1 && toks[lo]!.kind == .ident "void") then return none
  let effHi :=
    if hi >= lo + 2 && toks[hi - 2]!.kind == .sym "[" && toks[hi - 1]!.kind == .sym "]" then
      hi - 2
    else hi
  if effHi == lo then return none
  if let .ident varNm := toks[effHi - 1]!.kind then
    if let some ptrTy := extractPtrTargetType? toks lo (effHi - 1) then
      return some (varNm, some ptrTy)
  return none

private def extractFnRetPtrTarget? (toks : Array SrcTok) (lo hi : Nat) : Option String := Id.run do
  let mut i := lo
  while i < hi && (isQualifierTok toks[i]!.kind ||
      toks[i]!.kind == .ident "static" || toks[i]!.kind == .ident "inline" ||
      toks[i]!.kind == .ident "__inline__") do
    i := i + 1
  extractPtrTargetType? toks i hi

/-- Desugar idiomatic BoringSSL C source with method-structs (`struct S { ... };` or
`typedef struct [tag] { ... } S;`), `static const [struct] S inst = { ... };`,
`p->m != NULL` / `p->m == NULL`, and `p->m(args...)` into pure Extended C0 + `MethodStructPlan`. -/
def desugarMethodStructsToC0 (src : String) : Except String (String × MethodStructPlan) := do
  let chars := src.toList.toArray
  let toks ← lexCSrc src
  let n := toks.size
  let mut st : ScanState := {}
  let mut i : Nat := 0
  while i < n && toks[i]!.kind != .eof do
    let tk := toks[i]!.kind
    if tk == .preproc || tk == .sym ";" then i := i + 1
    else if tk == .ident "typedef" then
      let isTdStruct := i + 2 < n && toks[i + 1]!.kind == .ident "struct" &&
        (toks[i + 2]!.kind == .sym "{" ||
          (i + 3 < n && (toks[i + 2]!.kind matches .ident _) && toks[i + 3]!.kind == .sym "{"))
      if isTdStruct then
        let (tag?, lbrace) := match toks[i + 2]!.kind with
          | .ident tag => (some tag, i + 3) | _ => (none, i + 2)
        let rbrace ← findMatchingDelim toks lbrace "{" "}"
        if rbrace + 1 >= n then
          throw s!"expected typedef alias after struct at line {toks[rbrace]!.line}"
        let .ident aliasNm := toks[rbrace + 1]!.kind
          | throw s!"expected typedef alias after struct at line {toks[rbrace]!.line}"
        if rbrace + 2 >= n || toks[rbrace + 2]!.kind != .sym ";" then
          throw s!"expected ';' after typedef '{aliasNm}' at line {toks[rbrace + 1]!.line}"
        st ← registerStructBody st chars toks lbrace rbrace (rbrace + 2) aliasNm tag? true
        i := rbrace + 3
      else
        let mut j := i + 1
        while j < n && toks[j]!.kind != .eof && toks[j]!.kind != .sym ";" do
          if toks[j]!.kind == .sym "{" then j ← findMatchingDelim toks j "{" "}"
          j := j + 1
        if j == i + 4 && toks[i + 1]!.kind == .ident "struct" then
          if let (.ident tag, .ident aliasNm) := (toks[i + 2]!.kind, toks[i + 3]!.kind) then
            st := { st with
              typeAliases := (st.typeAliases.insert tag aliasNm).insert aliasNm aliasNm
              tagToTypedef := st.tagToTypedef.insert tag aliasNm }
        i := j + 1
    else if tk == .ident "struct" && i + 2 < n && (toks[i + 1]!.kind matches .ident _) &&
        toks[i + 2]!.kind == .sym "{" then
      let .ident tag := toks[i + 1]!.kind | unreachable!
      let rbrace ← findMatchingDelim toks (i + 2) "{" "}"
      if rbrace + 1 >= n || toks[rbrace + 1]!.kind != .sym ";" then
        throw s!"expected ';' after struct '{tag}' at line {toks[rbrace]!.line}"
      let canon := st.tagToTypedef.getD tag tag
      st ← registerStructBody st chars toks (i + 2) rbrace (rbrace + 1) canon
        (some tag) (st.tagToTypedef.contains tag)
      i := rbrace + 2
    else
      let declLoIdx := i; let mut j := i; let mut parsedThis := false
      while j < n && toks[j]!.kind != .eof do
        let tj := toks[j]!.kind
        if tj == .sym "=" then
          if j >= declLoIdx + 2 && j + 1 < n && toks[j + 1]!.kind == .sym "{" then
            if let .ident instName := toks[j - 1]!.kind then
              let mut tyIdx := declLoIdx
              while tyIdx < j - 1 && (toks[tyIdx]!.kind == .ident "static" ||
                  toks[tyIdx]!.kind == .ident "const" || toks[tyIdx]!.kind == .ident "struct") do
                tyIdx := tyIdx + 1
              if tyIdx + 1 == j - 1 then
                if let .ident typeNm := toks[tyIdx]!.kind then
                  if let some m := st.byNameOrTag.get? typeNm then
                    let rbrace ← findMatchingDelim toks (j + 1) "{" "}"
                    if rbrace + 1 >= n || toks[rbrace + 1]!.kind != .sym ";" then
                      throw s!"expected ';' after '{instName}' at line {toks[rbrace]!.line}"
                    let vals ← parseMethodStructInit chars toks (j + 1) rbrace m.def_ instName
                    st := { st with parsedInsts := st.parsedInsts ++ [{
                      inst := { instName, structName := m.def_.name, values := vals }
                      declLo := toks[declLoIdx]!.lo, semiHi := toks[rbrace + 1]!.hi }] }
                    i := rbrace + 2; parsedThis := true; break
          j := j + 1
        else if tj == .sym ";" then i := j + 1; parsedThis := true; break
        else if tj == .sym "(" then
          let closeP ← findMatchingDelim toks j "(" ")"
          if closeP + 1 < n && toks[closeP + 1]!.kind == .sym "{" then
            let lbrace := closeP + 1; let rbrace ← findMatchingDelim toks lbrace "{" "}"
            let fnName := if j > declLoIdx then
              match toks[j - 1]!.kind with | .ident nm => nm | _ => ""
            else ""
            let retStruct? :=
              if j > declLoIdx then
                extractFnRetPtrTarget? toks declLoIdx (j - 1) |>.map
                  fun t => st.typeAliases.getD t t
              else none
            if !fnName.isEmpty then
              st := { st with fnEndPos := st.fnEndPos.insert fnName toks[rbrace]!.hi }
              if let some rt := retStruct? then
                st := { st with fnRetTypes := st.fnRetTypes.insert fnName rt }
            let params := (splitTopLevelCommas toks (j + 1) closeP).filterMap
              fun (a, b) => parseTopParamVar toks a b
            st := { st with parsedFns := st.parsedFns ++ [{
              name := fnName, retStruct?, params, lbraceIdx := lbrace, rbraceIdx := rbrace }] }
            i := rbrace + 1; parsedThis := true; break
          else j := closeP + 1
        else if tj == .sym "{" then j := (← findMatchingDelim toks j "{" "}") + 1
        else j := j + 1
      if !parsedThis then i := j + 1
  let defs := st.defsMeta.map (·.def_)
  let plan ← buildMethodStructPlan defs (st.parsedInsts.map (·.inst))
  let mut edits : List SrcEdit := []; let mut ord := 0
  let pushE := fun (eds : List SrcEdit) (o lo hi : Nat) (txt : String) =>
    (eds ++ [{ lo, hi, text := txt, order := o }], o + 1)
  let mut metaByName : Std.HashMap String MethodStructMeta := {}
  for m in st.defsMeta do
    metaByName := metaByName.insert m.def_.name m
    for (lo, hi, txt) in m.fnPtrEdits do
      let (e', o') := pushE edits ord lo hi txt; edits := e'; ord := o'
    let hasBlock := emitHasHelpers m
    if !hasBlock.isEmpty then
      let (e', o') := pushE edits ord m.structSemiHi m.structSemiHi ("\n\n" ++ hasBlock)
      edits := e'; ord := o'
  for pi in st.parsedInsts do
    let some m := metaByName.get? pi.inst.structName
      | throw s!"internal error: missing metadata for '{pi.inst.structName}'"
    let (e', o') := pushE edits ord pi.declLo pi.semiHi (emitInstInitHelper m plan pi.inst)
    edits := e'; ord := o'
  for spec in plan.tables do
    let some m := metaByName.get? spec.structName
      | throw s!"internal error: missing metadata for '{spec.structName}'"
    let insertPos := spec.targets.foldl (fun p t => max p (st.fnEndPos.getD t 0)) m.structSemiHi
    let (e', o') := pushE edits ord insertPos insertPos ("\n\n" ++ emitCallHelperAndTable m spec)
    edits := e'; ord := o'
  let mut fnPtrFields : Std.HashMap (String × String) (Option String) := {}
  let mut methodStructs : Std.HashMap String MethodStructDef := {}
  for d in defs do
    methodStructs := methodStructs.insert d.name d
    for f in d.fields do
      if let .fnPtr fldNm retTy _ _ := f then
        let retToks ← lexCSrc retTy
        fnPtrFields := fnPtrFields.insert (d.name, fldNm)
          (extractPtrTargetType? retToks 0 (retToks.size - 1))
  let rctx : RewriteCtx := {
    chars, toks, methodStructs, fnPtrFields
    typeAliases := st.typeAliases, structFields := st.structFields, fnRetTypes := st.fnRetTypes
  }
  for pfn in st.parsedFns do
    let sc0 := pfn.params.foldl (fun sc (pNm, pTy?) => match pTy? with
      | some t => sc.insert pNm (st.typeAliases.getD t t) | none => sc) {}
    for e in (← rewriteBlockStmts rctx [sc0] pfn.lbraceIdx pfn.rbraceIdx) do
      let (e', o') := pushE edits ord e.lo e.hi e.text; edits := e'; ord := o'
  pure (← applySrcEdits src edits, plan)

/-! ## 8. Pure Zero-Relocation `.rodata` Byte-Slab Serializer -/

private def evalScalarConstExpr (le : LayoutEnv) (exprStr : String) : Except String Int := do
  let toks ← tokenize exprStr
  let tdSet := Std.HashSet.ofList (le.typedefs.toList.map (·.1))
  let stSet := Std.HashSet.ofList (le.structs.toList.map (·.1))
  let expr ← parseConstExprToks (if toks.isEmpty then toks else toks.pop) {} tdSet stSet
  evalConstIntWith (fun _ => none) (fun
    | .null | .var "nullptr" => pure 0
    | .sizeofTy ty => do pure (Int.ofNat (← typeSizeAlign le ty).1)
    | .offsetof ty fld => do pure (Int.ofNat (← fieldByteOffset le ty fld))
    | e => throw s!"unsupported constant expression in .rodata: {repr e}") expr

private def writeUIntLE (buf : Array UInt8) (off nBytes val : Nat) : Array UInt8 := Id.run do
  let mut out := buf
  for k in [:nBytes] do
    out := out.set! (off + k) (UInt8.ofNat ((val >>> (8 * k)) &&& 0xFF))
  pure out

private def findStructLayoutForMethodStruct (le : LayoutEnv) (sd : MethodStructDef) :
    Except String AggregateLayout :=
  (sd.cTag?.bind le.structs.get?).orElse (fun () => le.structs.get? sd.name)
    |>.elim (getAggregateLayout le (.typedefRef sd.name)) pure

/-- Serialize `inst` into a zero-relocation little-endian `LeanQbe.T.RodataDef` matching the
exact SysV LP64 `LayoutEnv` offsets and alignment of `inst.structName`.
All omitted fields and alignment padding bytes are zero-filled; fn-ptr fields encode 4-byte
little-endian `uint32_t` slot tags (`0` for `NULL`, `1..K` for concrete targets). -/
def emitMethodStructRodata (plan : MethodStructPlan) (le : LayoutEnv)
    (inst : MethodStructInst) : Except String RodataDef := do
  let some sd := plan.defs.find? (·.name == inst.structName)
    | throw s!"unknown method-struct '{inst.structName}' for instance '{inst.instName}'"
  let lay ← findStructLayoutForMethodStruct le sd
  if lay.isUnion then throw s!"method-struct '{sd.name}' cannot be a union"
  let fldMap := sd.fields.foldl (fun m f => m.insert f.fieldName f) ({} : Std.HashMap String _)
  let valMap := inst.values.foldl (fun m (k, v) => m.insert k v) ({} : Std.HashMap String _)
  let mut buf : Array UInt8 := Array.replicate lay.size 0
  for (fldName, loc) in lay.fields do
    let some msField := fldMap.get? fldName
      | throw s!"layout field '{fldName}' missing from MethodStructDef '{sd.name}'"
    match loc with
    | .bitfield _ _ _ _ _ =>
      if valMap.contains fldName then
        throw s!"bitfield '{sd.name}::{fldName}' cannot be serialized in method-struct .rodata"
    | .regular byteOff fty fsz =>
      let rty ← resolveType le fty
      match msField with
      | .fnPtr _ _ _ _ =>
        if fsz != 4 then throw s!"fn-ptr '{sd.name}::{fldName}' must be 4-byte uint32_t, got {fsz}"
        buf := writeUIntLE buf byteOff 4 (plan.getInstTag? inst.instName fldName |>.getD 0)
      | .scalar _ _ =>
        if let some fv := valMap.get? fldName then
          let .scalar exprStr := fv
            | throw s!"scalar field '{sd.name}::{fldName}' in '{inst.instName}' has non-scalar val"
          let v ← evalScalarConstExpr le exprStr
          match rty with
          | .bool =>
            if fsz != 1 then throw s!"bool '{sd.name}::{fldName}' has unexpected size {fsz}"
            buf := buf.set! byteOff (if v == 0 then 0 else 1)
          | .int _ bits =>
            let minS : Int := -(Int.ofNat (2 ^ (bits - 1)))
            let maxU : Int := Int.ofNat (2 ^ bits) - 1
            if v < minS || v > maxU then
              throw (s!"value {v} for '{sd.name}::{fldName}' out of " ++
                s!"{bits}-bit range [{minS}, {maxU}]")
            buf := writeUIntLE buf byteOff fsz (BitVec.ofInt bits v).toNat
          | .ptr _ =>
            if v != 0 then
              throw (s!"non-null pointer '{exprStr}' in '{sd.name}::{fldName}' of " ++
                s!"'{inst.instName}' requires relocation and is disallowed in PIC .rodata")
          | _ =>
            if v != 0 then
              throw s!"non-zero aggregate '{sd.name}::{fldName}' unsupported in .rodata"
  pure (RodataDef.ofBytes inst.instName (ByteArray.mk buf) (max 1 lay.align))

/-- Serialize all `MethodStructInst`s in `plan` into zero-relocation `LeanQbe.T.RodataDef`s. -/
def emitAllMethodStructRodata (plan : MethodStructPlan) (le : LayoutEnv) :
    Except String (List RodataDef) :=
  plan.insts.mapM (emitMethodStructRodata plan le)

/-- End-to-end pure BoringSSL method-struct compilation helper:
desugars C method structs to Extended C0, parses the C0 `TranslationUnit`, builds the SysV LP64
`LayoutEnv`, and emits zero-relocation `RodataDef` blobs for all static const instances. -/
def compileMethodStructsToC0TU (src : String) :
    Except String (TranslationUnit × MethodStructPlan × List RodataDef) := do
  let (c0Src, plan) ← desugarMethodStructsToC0 src
  let tu ← parseC0 c0Src
  let le ← buildLayoutEnv tu
  let rodata ← emitAllMethodStructRodata plan le
  pure (tu, plan, rodata)

end LeanQbe.T.Frontend.C0.Cpp
