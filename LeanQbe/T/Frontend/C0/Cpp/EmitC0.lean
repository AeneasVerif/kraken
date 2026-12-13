/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax

/-!
# C0 Pretty-Printer (`LeanQbe.T.Frontend.C0.Cpp.EmitC0`)

Renders `C0.TranslationUnit` values into clean, re-parseable C0 source strings:
* `emitC0TU`: full translation unit printer (drives `#cpp0_desugar` and debugging).
* `emitC0StructsOnly`: emits only `typedef`, `struct`/`union`, and `enum` declarations so
  `ElabCore` can feed C++0 structs directly into existing `C0.elabC0RecordBytes` with zero
  modifications to `RecordBytesElab.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

private def indentStr (n : Nat) : String :=
  String.ofList (List.replicate (n * 2) ' ')

private def emitIntSuffix : IntSuffix → String
  | .none => ""
  | .u => "u"
  | .l => "L"
  | .ul => "UL"
  | .ll => "LL"
  | .ull => "ULL"

private def emitUnaryOp : UnaryOp → String
  | .neg => "-"
  | .pos => "+"
  | .bitnot => "~"
  | .lognot => "!"
  | .deref => "*"
  | .addrOf => "&"

private def emitBinOp : BinOp → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"
  | .div => "/"
  | .mod => "%"
  | .bitand => "&"
  | .bitor => "|"
  | .bitxor => "^"
  | .shl => "<<"
  | .shr => ">>"
  | .eq => "=="
  | .ne => "!="
  | .lt => "<"
  | .le => "<="
  | .gt => ">"
  | .ge => ">="
  | .logand => "&&"
  | .logor => "||"

private def escapeCString (s : String) : String := Id.run do
  let mut out : List Char := []
  for c in s.toList do
    match c with
    | '\\' => out := '\\' :: '\\' :: out
    | '"' => out := '"' :: '\\' :: out
    | '\n' => out := 'n' :: '\\' :: out
    | '\t' => out := 't' :: '\\' :: out
    | '\r' => out := 'r' :: '\\' :: out
    | _ => out := c :: out
  return String.ofList out.reverse

mutual
  /-- Pretty-print a `C0Type` in C0 syntax. -/
  partial def emitC0Type : C0Type → String
    | .void => "void"
    | .bool => "bool"
    | .int false 8 => "u8"
    | .int false 16 => "u16"
    | .int false 32 => "u32"
    | .int false 64 => "u64"
    | .int true 8 => "i8"
    | .int true 16 => "i16"
    | .int true 32 => "i32"
    | .int true 64 => "i64"
    | .int false n => s!"u{n}"
    | .int true n => s!"i{n}"
    | .f32 => "f32"
    | .f64 => "f64"
    | .v4f64 => "v4f64"
    | .v8f64 => "v8f64"
    | .ptr elem => s!"{emitC0Type elem} *"
    | .fnPtr ret ps =>
      let pStr := if ps.isEmpty then "void" else String.intercalate ", " (ps.map emitC0Type)
      s!"{emitC0Type ret} (*)({pStr})"
    | .array elem (some len) => s!"{emitC0Type elem}[{len}]"
    | .array elem none => s!"{emitC0Type elem}[]"
    | .structRef nm => s!"struct {nm}"
    | .unionRef nm => s!"union {nm}"
    | .typedefRef nm => nm
    | .anonAggregate isUnion fields =>
      let kw := if isUnion then "union" else "struct"
      let body := String.intercalate " " (fields.map fun f => emitFieldDecl 0 f)
      s!"{kw} \{ {body} }"
    | .tuple elems =>
      let parts := elems.map emitC0Type
      s!"({String.intercalate ", " parts})"

  /-- Split outer array dimensions so `T nm[N][M]` prints in valid C declarator syntax. -/
  private partial def splitArrayDims (ty : C0Type) : C0Type × List (Option Nat) :=
    match ty with
    | .array elem len? =>
      let (base, rest) := splitArrayDims elem
      (base, len? :: rest)
    | other => (other, [])

  /-- Render a C declarator `base [name][dims...]` (for fields, locals, typedefs, params). -/
  partial def emitDeclarator (ty : C0Type) (name? : Option String) : String :=
    let (base, dims) := splitArrayDims ty
    let dimStr := String.join <| dims.map fun
      | some n => s!"[{n}]"
      | none => "[]"
    match base with
    | .fnPtr ret ps =>
      let pStr := if ps.isEmpty then "void" else String.intercalate ", " (ps.map emitC0Type)
      let nmStr := name?.getD ""
      s!"{emitC0Type ret} (*{nmStr}{dimStr})({pStr})"
    | _ =>
      let baseStr := emitC0Type base
      let nameStr := match name? with
        | some nm => if baseStr.endsWith "*" then nm else " " ++ nm
        | none => ""
      s!"{baseStr}{nameStr}{dimStr}"

  /-- Render a struct or union `FieldDecl`. -/
  partial def emitFieldDecl (ind : Nat) (f : FieldDecl) : String :=
    let pad := indentStr ind
    let decl := emitDeclarator f.ty f.name
    let bf := match f.bitWidth with
      | some w => s!" : {w}"
      | none => ""
    s!"{pad}{decl}{bf};"
end

/-- Pretty-print a `C0.Expr`. -/
partial def emitC0Expr : Expr → String
  | .intLit v suf _ =>
    let lit := s!"{v}{emitIntSuffix suf}"
    if v < 0 then s!"({lit})" else lit
  | .floatLit bits => s!"c0_bits_to_f64({bits}ULL)"
  | .boolLit b => if b then "true" else "false"
  | .null => "NULL"
  | .var nm => nm
  | .cast ty e => s!"(({emitC0Type ty})({emitC0Expr e}))"
  | .sizeofTy ty => s!"sizeof({emitC0Type ty})"
  | .sizeofExpr e => s!"sizeof({emitC0Expr e})"
  | .offsetof ty fld => s!"offsetof({emitC0Type ty}, {fld})"
  | .unary op e => s!"({emitUnaryOp op}({emitC0Expr e}))"
  | .binary op l r => s!"({emitC0Expr l} {emitBinOp op} {emitC0Expr r})"
  | .ternary c t e => s!"({emitC0Expr c} ? {emitC0Expr t} : {emitC0Expr e})"
  | .field e fld => s!"({emitC0Expr e}).{fld}"
  | .arrow e fld => s!"({emitC0Expr e})->{fld}"
  | .index a i => s!"({emitC0Expr a})[{emitC0Expr i}]"
  | .call fn args =>
    match parseCallTableCallee? fn, args with
    | some tbl, idx :: rest =>
      let argStr := String.intercalate ", " (rest.map emitC0Expr)
      s!"{tbl}[{emitC0Expr idx}]({argStr})"
    | _, _ =>
      let argStr := String.intercalate ", " (args.map emitC0Expr)
      s!"{fn}({argStr})"
  | .callInd callee args =>
    let argStr := String.intercalate ", " (args.map emitC0Expr)
    s!"({emitC0Expr callee})({argStr})"

/-- Pretty-print a `C0.LVal`. -/
partial def emitC0LVal : LVal → String
  | .var nm => nm
  | .deref p => s!"(*({emitC0Expr p}))"
  | .arrow p fld => s!"({emitC0Expr p})->{fld}"
  | .index a i => s!"({emitC0Expr a})[{emitC0Expr i}]"
  | .dot b fld => s!"{emitC0LVal b}.{fld}"

private def emitCallTarget : CallTarget → String
  | .decl ty nm => emitDeclarator ty (some nm)
  | .lval lv => emitC0LVal lv
  | .discard => "_"

private def emitInlineStmt : Stmt → String
  | .decl ty nm (.expr e) => s!"{emitDeclarator ty (some nm)} = {emitC0Expr e}"
  | .decl ty nm .zeroInit => s!"{emitDeclarator ty (some nm)} = \{0}"
  | .assign lv none rhs => s!"{emitC0LVal lv} = {emitC0Expr rhs}"
  | .assign lv (some op) rhs => s!"{emitC0LVal lv} {emitBinOp op}= {emitC0Expr rhs}"
  | .incDec lv true => s!"{emitC0LVal lv}++"
  | .incDec lv false => s!"{emitC0LVal lv}--"
  | .block ss => String.intercalate ", " (ss.map emitInlineStmt)
  | _ => ""

/-- Pretty-print a `C0.Stmt` at indentation level `ind`. -/
partial def emitC0Stmt (ind : Nat) : Stmt → String
  | .empty => s!"{indentStr ind};"
  | .block stmts =>
    let pad := indentStr ind
    let inner := String.intercalate "\n" (stmts.map (emitC0Stmt (ind + 1)))
    if stmts.isEmpty then s!"{pad}\{}"
    else s!"{pad}\{\n{inner}\n{pad}}"
  | .decl ty nm (.expr e) =>
    s!"{indentStr ind}{emitDeclarator ty (some nm)} = {emitC0Expr e};"
  | .decl ty nm .zeroInit =>
    s!"{indentStr ind}{emitDeclarator ty (some nm)} = \{0};"
  | .assign lv none rhs =>
    s!"{indentStr ind}{emitC0LVal lv} = {emitC0Expr rhs};"
  | .assign lv (some op) rhs =>
    s!"{indentStr ind}{emitC0LVal lv} {emitBinOp op}= {emitC0Expr rhs};"
  | .incDec lv isInc =>
    let op := if isInc then "++" else "--"
    s!"{indentStr ind}{emitC0LVal lv}{op};"
  | .callStmt lhs fn args =>
    let pad := indentStr ind
    let callStr :=
      match parseCallTableCallee? fn, args with
      | some tbl, idx :: rest =>
        let argStr := String.intercalate ", " (rest.map emitC0Expr)
        s!"{tbl}[{emitC0Expr idx}]({argStr})"
      | _, _ =>
        let argStr := String.intercalate ", " (args.map emitC0Expr)
        s!"{fn}({argStr})"
    match lhs with
    | [] => s!"{pad}{callStr};"
    | [t] => s!"{pad}{emitCallTarget t} = {callStr};"
    | ts =>
      let lhsStr := String.intercalate ", " (ts.map emitCallTarget)
      s!"{pad}({lhsStr}) = {callStr};"
  | .callIndStmt lhs callee args =>
    let pad := indentStr ind
    let argStr := String.intercalate ", " (args.map emitC0Expr)
    let callStr := s!"({emitC0Expr callee})({argStr})"
    match lhs with
    | [] => s!"{pad}{callStr};"
    | [t] => s!"{pad}{emitCallTarget t} = {callStr};"
    | ts =>
      let lhsStr := String.intercalate ", " (ts.map emitCallTarget)
      s!"{pad}({lhsStr}) = {callStr};"
  | .ifStmt cond thn els? =>
    let pad := indentStr ind
    let thnStr := emitC0Stmt ind thn
    match els? with
    | none => s!"{pad}if ({emitC0Expr cond})\n{thnStr}"
    | some els => s!"{pad}if ({emitC0Expr cond})\n{thnStr}\n{pad}else\n{emitC0Stmt ind els}"
  | .whileStmt cond body =>
    s!"{indentStr ind}while ({emitC0Expr cond})\n{emitC0Stmt ind body}"
  | .doWhileStmt body cond =>
    s!"{indentStr ind}do\n{emitC0Stmt ind body}\n{indentStr ind}while ({emitC0Expr cond});"
  | .forStmt init? cond? step? body =>
    let iStr := init?.map emitInlineStmt |>.getD ""
    let cStr := cond?.map emitC0Expr |>.getD ""
    let sStr := step?.map emitInlineStmt |>.getD ""
    s!"{indentStr ind}for ({iStr}; {cStr}; {sStr})\n{emitC0Stmt ind body}"
  | .switchStmt scrut arms =>
    let pad := indentStr ind
    let armStrs := arms.map fun arm =>
      let lbls := (arm.vals.map fun v => s!"{indentStr (ind + 1)}case {v}:") ++
        (if arm.hasDefault then [s!"{indentStr (ind + 1)}default:"] else [])
      let bodyStrs := arm.body.map (emitC0Stmt (ind + 2))
      String.intercalate "\n" (lbls ++ bodyStrs)
    let inner := String.intercalate "\n" armStrs
    s!"{pad}switch ({emitC0Expr scrut}) \{\n{inner}\n{pad}}"
  | .breakStmt => s!"{indentStr ind}break;"
  | .continueStmt => s!"{indentStr ind}continue;"
  | .retStmt [] => s!"{indentStr ind}return;"
  | .retStmt [e] => s!"{indentStr ind}return {emitC0Expr e};"
  | .retStmt es =>
    let s := String.intercalate ", " (es.map emitC0Expr)
    s!"{indentStr ind}return ({s});"
  | .gotoStmt lbl => s!"{indentStr ind}goto {lbl};"
  | .labelStmt lbl s => s!"{indentStr ind}{lbl}:\n{emitC0Stmt ind s}"
  | .assumeStmt cond => s!"{indentStr ind}c0_assume({emitC0Expr cond});"
  | .checkStmt cond _ => s!"{indentStr ind}check({emitC0Expr cond});"
  | .assertStmt cond _ => s!"{indentStr ind}assert({emitC0Expr cond});"
  | .staticAssertStmt cond msg =>
    s!"{indentStr ind}_Static_assert({emitC0Expr cond}, \"{escapeCString msg}\");"

private def emitPragma : C0Pragma → String
  | .upstream loc (some fn) => s!"#pragma c0_upstream(\"{loc}\", \"{fn}\")"
  | .upstream loc none => s!"#pragma c0_upstream(\"{loc}\")"
  | .fidelity => "#pragma c0_fidelity"
  | .extension => "#pragma c0_extension"
  | .bounded r => s!"#pragma c0_bounded(\"{escapeCString r}\")"

private def emitStructDecl (sd : StructDecl) : String :=
  let kw := if sd.isUnion then "union" else "struct"
  let body := String.intercalate "\n" (sd.fields.map (emitFieldDecl 1))
  s!"{kw} {sd.name} \{\n{body}\n};"

private def emitEnumConsts (items : List (String × Int)) : String :=
  let body := String.intercalate ",\n" (items.map fun (nm, v) => s!"  {nm} = {v}")
  s!"enum \{\n{body}\n};"

private partial def emitConstInitVal : ConstInitVal → String
  | .expr e => emitC0Expr e
  | .strLit s => "\"" ++ escapeCString s ++ "\""
  | .brace items =>
    let parts := items.map fun
      | (some fld, v) => s!".{fld} = {emitConstInitVal v}"
      | (none, v) => emitConstInitVal v
    "{" ++ String.intercalate ", " parts ++ "}"

/-- Pretty-print a top-level `C0.Decl`. -/
def emitC0Decl : Decl → String
  | .typedef nm ty => s!"typedef {emitDeclarator ty (some nm)};"
  | .structDef sd => emitStructDecl sd
  | .enumConsts items => emitEnumConsts items
  | .fnDecl sig =>
    let pStr :=
      if sig.params.isEmpty then "void"
      else String.intercalate ", " (sig.params.map fun (t, nm?) => emitDeclarator t nm?)
    s!"extern {emitC0Type sig.retTy} {sig.name}({pStr});"
  | .fnDef fd =>
    let quals :=
      (if fd.isStatic then "static " else "") ++ (if fd.isInline then "inline " else "")
    let pStr :=
      if fd.params.isEmpty then "void"
      else String.intercalate ", " (fd.params.map fun (t, nm) => emitDeclarator t (some nm))
    let body := String.intercalate "\n" (fd.body.map (emitC0Stmt 1))
    s!"{quals}{emitC0Type fd.retTy} {fd.name}({pStr}) \{\n{body}\n}"
  | .constTable td =>
    let lenStr := td.lenExpr.map emitC0Expr |>.getD ""
    let initStr := match td.init with
      | .exprs es => "{" ++ String.intercalate ", " (es.map emitC0Expr) ++ "}"
      | .strLit s => "\"" ++ escapeCString s ++ "\""
    s!"static const {emitC0Type td.elemTy} {td.name}[{lenStr}] = {initStr};"
  | .constStruct sd =>
    let stKw := if sd.isGlobal then "const " else "static const "
    s!"{stKw}{emitDeclarator sd.ty (some sd.name)} = {emitConstInitVal sd.init};"
  | .staticAssert cond msg =>
    s!"_Static_assert({emitC0Expr cond}, \"{escapeCString msg}\");"
  | .pragma p => emitPragma p

/-- Pretty-print a top-level `C0.CallTableDecl`. -/
def emitC0CallTable (ct : CallTableDecl) : String :=
  let pStr :=
    if ct.paramTys.isEmpty then ""
    else String.intercalate ", " (ct.paramTys.map fun t => emitDeclarator t none)
  let retStr := match ct.retTy with
    | .void => "()"
    | .tuple ts => "(" ++ String.intercalate ", " (ts.map emitC0Type) ++ ")"
    | t => "(" ++ emitC0Type t ++ ")"
  let tgtStr :=
    if ct.targets.isEmpty then "{}"
    else "{ " ++ String.intercalate ", " ct.targets ++ " }"
  s!"call_table {ct.name} : ({pStr}) -> {retStr} = {tgtStr};"

/-- Pretty-print a full `C0.TranslationUnit` as readable, valid C0 source code. -/
public def emitC0TU (tu : TranslationUnit) : String :=
  if tu.callTables.isEmpty then
    String.intercalate "\n\n" (tu.decls.map emitC0Decl)
  else
    let isTypeDecl : Decl → Bool
      | .typedef _ _ | .structDef _ | .enumConsts _ | .constTable _ | .constStruct _ => true
      | _ => false
    let typeParts := (tu.decls.filter isTypeDecl).map emitC0Decl
    let fnParts := (tu.decls.filter fun d => !isTypeDecl d).map emitC0Decl
    let ctParts := tu.callTables.map emitC0CallTable
    String.intercalate "\n\n" (typeParts ++ ctParts ++ fnParts)

/-- Pretty-print only `typedef`, `struct`/`union`, and `enum` declarations of `tu`
for zero-diff integration with `C0.RecordBytesElab.elabC0RecordBytes`. -/
public def emitC0StructsOnly (tu : TranslationUnit) : String :=
  let typeDecls := tu.decls.filter fun
    | .typedef _ _ | .structDef _ | .enumConsts _ => true
    | _ => false
  String.intercalate "\n\n" (typeDecls.map emitC0Decl)

end LeanQbe.T.Frontend.C0.Cpp
