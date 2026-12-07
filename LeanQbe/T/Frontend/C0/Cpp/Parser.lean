/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Lexer
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# Self-Contained C++0 Recursive-Descent Parser (`LeanQbe.T.Frontend.C0.Cpp.Parser`)

Parses C++0 source strings (via `lexCpp0`) directly into the frozen `CppUnit` AST,
covering all Tier 1 grammar constructs and rejecting all Tier 2/3 constructs fail-closed
with actionable diagnostics:

* Namespaces (`namespace a::b`, reopened, global-anchored `::x`), `extern "C"` blocks and
  single declarations, `using namespace`, `using ns::sym`, `using Alias = T`, `typedef`.
* East & West `const` (`const T &`, `T const &`, `const T * const`), `nullptr`,
  `static_cast`, `reinterpret_cast`, `enum class`, `constexpr`, `static_assert`.
* `class`/`struct`/`union` (`public:`/`private:`, constructors with member-init lists,
  destructors `~C()`, `const`/`static`/`inline` methods, out-of-line `C::m`, `operator@`,
  `explicit operator bool() const`).
* Builtin templates `optional<T>`, `expected<T, E>`, `span<T>` with C++11 `>>` splitting,
  `auto`/`const auto`/`auto&`/`auto*`/`auto [a, b]`, range-`for`, `TRY`/`TRY_VOID`,
  default arguments, and `std::find`/`min`/`max`/`clamp`/`swap`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## Parser State & Primitives -/

private structure ParseState where
  toks : Array CppTok
  pos : Nat := 0
  knownTypes : Std.HashSet String
  pendingPragmas : List C0Pragma := []
  earlyConsts : Std.HashMap String Int := {}
  earlyConstexprFns : Std.HashMap String (List String × List CppStmt) := {}

private abbrev ParserM := StateT ParseState (Except String)

private def defaultKnownTypes : Std.HashSet String :=
  Std.HashSet.ofList
    [ "uint8_t", "uint16_t", "uint32_t", "uint64_t"
    , "int8_t", "int16_t", "int32_t", "int64_t"
    , "size_t", "uintptr_t", "intptr_t", "ptrdiff_t"
    , "c0_u64_bool", "c0_u64_u64", "c0_u32_bool", "c0_u32_u32"
    ]

private def peekTok (off : Nat := 0) : ParserM CppTok := do
  let st ← get
  pure (st.toks[st.pos + off]?.getD { kind := .eof, line := 0 })

private def nextTok : ParserM CppTok := do
  let tok ← peekTok
  modify fun st => { st with pos := st.pos + 1 }
  pure tok

private def tokDesc : CppTokKind → String
  | .ident s => s!"identifier '{s}'"
  | .intLit v _ _ => s!"integer literal {v}"
  | .floatLit _ => "float literal"
  | .strLit s => s!"string literal \"{s}\""
  | .kw s => s!"keyword '{s}'"
  | .cppKw s => s!"C++ keyword '{s}'"
  | .sym s => s!"symbol '{s}'"
  | .pragma p => s!"#pragma ({repr p})"
  | .eof => "end of file"

private def failAt {α : Type} (msg : String) : ParserM α := do
  let tok ← peekTok
  throw s!"C++0 parse error (line {tok.line}, at {tokDesc tok.kind}): {msg}"

private def expectSym (s : String) : ParserM Unit := do
  let tok ← peekTok
  if tok.kind == .sym s then
    let _ ← nextTok
  else
    failAt s!"expected '{s}', got {tokDesc tok.kind}"

private def matchSym (s : String) : ParserM Bool := do
  let tok ← peekTok
  if tok.kind == .sym s then
    let _ ← nextTok
    pure true
  else pure false

private def matchKw (s : String) : ParserM Bool := do
  let tok ← peekTok
  if tok.kind == .kw s then
    let _ ← nextTok
    pure true
  else pure false

private def matchCppKw (s : String) : ParserM Bool := do
  let tok ← peekTok
  if tok.kind == .cppKw s then
    let _ ← nextTok
    pure true
  else pure false

private def expectIdent : ParserM String := do
  let tok ← nextTok
  match tok.kind with
  | .ident s => pure s
  | _ => throw s!"C++0 parse error (line {tok.line}): expected identifier, got {tokDesc tok.kind}"

/-- Close a template argument list `>`, splitting a `>>` token into two `>` tokens (C++11). -/
private def expectTemplateClose : ParserM Unit := do
  let tok ← peekTok
  if tok.kind == .sym ">" then
    let _ ← nextTok
  else if tok.kind == .sym ">>" then
    modify fun st =>
      { st with toks := st.toks.setIfInBounds st.pos { kind := .sym ">", line := tok.line } }
  else
    failAt s!"expected '>' to close template arguments, got {tokDesc tok.kind}"

private def tryBacktrack {α : Type} (p : ParserM α) : ParserM (Option α) := do
  let saved ← get
  match p.run saved with
  | .ok (a, st') => set st'; pure (some a)
  | .error _ => set saved; pure none

private def registerKnownType (nm : String) : ParserM Unit :=
  modify fun st => { st with knownTypes := st.knownTypes.insert nm }

/-! ## Fail-Closed Tier 2 / Tier 3 Diagnostics -/

private def checkForbiddenKw (tok : CppTok) (allowDelete : Bool := false) : ParserM Unit := do
  match tok.kind with
  | .cppKw kw =>
    match kw with
    | "virtual" | "override" | "final" =>
      failAt (s!"C++0 Tier 2 unsupported keyword '{kw}': dynamic dispatch/vtables are " ++
        "deferred to Tier 2; use tagged 'enum class' + 'switch'")
    | "protected" =>
      failAt ("C++0 Tier 2 unsupported keyword 'protected': inheritance is deferred to " ++
        "Tier 2; use 'public:' or 'private:'")
    | "throw" | "try" | "catch" =>
      failAt (s!"C++0 Tier 3 unsupported keyword '{kw}': C++ exceptions are permanently " ++
        "out of scope; use 'expected<T, E>' + 'TRY(...)'")
    | "template" | "typename" | "concept" | "requires" =>
      failAt (s!"C++0 Tier 3 unsupported keyword '{kw}': general C++ templates are " ++
        "out of scope; use builtin optional/expected/span or Lean 4 metaprogramming")
    | "new" =>
      failAt ("C++0 Tier 3 unsupported keyword 'new': implicit heap allocation is out " ++
        "of scope; use explicit caller-owned 'T*'/'T&' storage")
    | "delete" =>
      if !allowDelete then
        failAt ("C++0 Tier 3 unsupported keyword 'delete': implicit heap deallocation is " ++
          "out of scope; use explicit caller-owned 'T*'/'T&' storage")
    | "const_cast" =>
      failAt ("C++0 Tier 3 unsupported keyword 'const_cast': casting away const violates " ++
        "compile-time const soundness and FrameCalc read-only guarantees")
    | "dynamic_cast" | "typeid" =>
      failAt s!"C++0 Tier 3 unsupported keyword '{kw}': RTTI is permanently out of scope"
    | "friend" | "mutable" | "thread_local" | "co_await" | "co_yield" | "co_return" =>
      failAt s!"C++0 unsupported keyword '{kw}' in Tier 1"
    | _ => pure ()
  | _ => pure ()

/-! ## Qualified Name & Builtin Type Helpers -/

private def parseQualName : ParserM (Bool × List String) := do
  let isGlobal ← matchSym "::"
  let first ← expectIdent
  let mut parts := [first]
  while (← peekTok).kind == .sym "::" do
    match (← peekTok 1).kind with
    | .ident _ =>
      let _ ← nextTok
      parts := parts ++ [← expectIdent]
    | _ => break
  pure (isGlobal, parts)

private def builtinScalarMap (s : String) : Option CppType :=
  match s with
  | "void" => some .void
  | "bool" | "_Bool" => some .bool
  | "u8" | "uint8_t" => some CppType.u8
  | "u16" | "uint16_t" => some CppType.u16
  | "u32" | "uint32_t" => some CppType.u32
  | "u64" | "uint64_t" | "size_t" | "uintptr_t" => some CppType.u64
  | "i8" | "int8_t" => some CppType.i8
  | "i16" | "int16_t" => some CppType.i16
  | "i32" | "int32_t" => some CppType.i32
  | "i64" | "int64_t" | "intptr_t" | "ptrdiff_t" => some CppType.i64
  | "f64" | "double" => some .f64
  | _ => none

private def isBuiltinTmplPath (parts : List String) : Option String :=
  match parts with
  | ["optional"] | ["std", "optional"] | ["cpp0", "optional"] => some "optional"
  | ["expected"] | ["std", "expected"] | ["cpp0", "expected"] => some "expected"
  | ["span"] | ["std", "span"] | ["cpp0", "span"] => some "span"
  | ["UniquePtr"] | ["bssl", "UniquePtr"] | ["cpp0", "UniquePtr"]
  | ["std", "unique_ptr"] => some "UniquePtr"
  | ["Array"] | ["bssl", "Array"] | ["cpp0", "Array"] => some "Array"
  | ["InplaceVector"] | ["bssl", "InplaceVector"] | ["cpp0", "InplaceVector"] =>
    some "InplaceVector"
  | _ => none

private def isStdMovePath (parts : List String) : Bool :=
  parts == ["std", "move"] || parts == ["cpp0", "move"]

private def isMakeUniquePath (parts : List String) : Bool :=
  parts == ["MakeUnique"] || parts == ["bssl", "MakeUnique"] ||
  parts == ["cpp0", "MakeUnique"] || parts == ["std", "make_unique"]

private def isMakeSpanPath (parts : List String) : Option Bool :=
  if parts == ["MakeSpan"] || parts == ["bssl", "MakeSpan"] || parts == ["cpp0", "MakeSpan"] then
    some false
  else if parts == ["MakeConstSpan"] || parts == ["bssl", "MakeConstSpan"] ||
      parts == ["cpp0", "MakeConstSpan"] then
    some true
  else none

private def isStdUtility (parts : List String) : Option String :=
  match parts with
  | ["std", fn] =>
    if fn == "find" || fn == "min" || fn == "max" || fn == "clamp" || fn == "swap" then
      some fn
    else none
  | _ => none

private def isNulloptPath (parts : List String) : Bool :=
  parts == ["std", "nullopt"] || parts == ["cpp0", "nullopt"] || parts == ["nullopt"]

private def c0RetArity? : CppTokKind → Option Nat
  | .ident "C0_RET2" => some 2
  | .ident "C0_RET3" => some 3
  | .ident "C0_RET4" => some 4
  | _ => none

private def c0TupArity? : CppTokKind → Option Nat
  | .ident "C0_TUP2" => some 2
  | .ident "C0_TUP3" => some 3
  | .ident "C0_TUP4" => some 4
  | _ => none

private def c0TieArity? : CppTokKind → Option Nat
  | .ident "C0_TIE2" => some 2
  | .ident "C0_TIE3" => some 3
  | .ident "C0_TIE4" => some 4
  | _ => none

private def parseCvQuals : ParserM Bool := do
  let mut isC := false
  while true do
    if ← matchKw "const" then isC := true
    else if ← matchKw "volatile" then pure ()
    else break
  pure isC

private def isCIntKw : CppTokKind → Bool
  | .kw "char" | .kw "short" | .kw "int" | .kw "long" | .kw "signed" | .kw "unsigned" => true
  | _ => false

private def parseCIntType : ParserM CppType := do
  let mut signed? : Option Bool := none
  let mut hasChar := false
  let mut hasShort := false
  let mut longCount : Nat := 0
  let mut any := false
  while isCIntKw (← peekTok).kind do
    any := true
    match (← nextTok).kind with
    | .kw "signed" => signed? := some true
    | .kw "unsigned" => signed? := some false
    | .kw "char" => hasChar := true
    | .kw "short" => hasShort := true
    | .kw "long" => longCount := longCount + 1
    | .kw "int" => pure ()
    | _ => pure ()
  if !any then failAt "expected integer type"
  let isSigned := signed?.getD true
  if hasChar then pure (.int isSigned 8)
  else if hasShort then pure (.int isSigned 16)
  else if longCount >= 1 then pure (.int isSigned 64)
  else pure (.int isSigned 32)

private def parseOverloadOp : ParserM OverloadOp := do
  if ← matchKw "bool" then
    pure .convBool
  else if ← matchSym "==" then pure .eq
  else if ← matchSym "!=" then pure .ne
  else if ← matchSym "<=" then pure .le
  else if ← matchSym ">=" then pure .ge
  else if ← matchSym "<<" then pure .shl
  else if ← matchSym ">>" then pure .shr
  else if ← matchSym "<" then pure .lt
  else if ← matchSym ">" then pure .gt
  else if ← matchSym "+" then pure .add
  else if ← matchSym "-" then pure .sub
  else if ← matchSym "*" then pure .mul
  else if ← matchSym "/" then pure .div
  else if ← matchSym "%" then pure .mod
  else if ← matchSym "&" then pure .bitand
  else if ← matchSym "|" then pure .bitor
  else if ← matchSym "^" then pure .bitxor
  else if ← matchSym "~" then pure .unaryBitnot
  else if ← matchSym "!" then pure .unaryLognot
  else if ← matchSym "[" then
    expectSym "]"
    pure .index
  else if ← matchSym "&&" then
    failAt "C++0 forbids overloading short-circuiting operator '&&'"
  else if ← matchSym "||" then
    failAt "C++0 forbids overloading short-circuiting operator '||'"
  else if ← matchSym "," then
    failAt "C++0 forbids overloading comma operator ','"
  else
    failAt s!"unsupported or invalid operator after 'operator', got {tokDesc (← peekTok).kind}"

private def refineOpArity (op : OverloadOp) (isMember : Bool) (nParams : Nat) : OverloadOp :=
  let isUnary := (isMember && nParams == 0) || (!isMember && nParams == 1)
  match op with
  | .sub => if isUnary then .unaryNeg else .sub
  | .mul => if isUnary then .unaryDeref else .mul
  | other => other

private def exprToLVal? : CppExpr → Option CppLVal
  | .var nm => some (.var nm)
  | .unary .deref p => some (.deref p)
  | .arrow p fld => some (.arrow p fld)
  | .index a i => some (.index a i)
  | .field base fld =>
    match exprToLVal? base with
    | some lv => some (.dot lv fld)
    | none => some (.exprDot base fld)
  | _ => none

private def evalEarlyBinOp (op : BinOp) (a b : Int) : Except String Int :=
  match op with
  | .add => pure (a + b)
  | .sub => pure (a - b)
  | .mul => pure (a * b)
  | .div => if b == 0 then throw "division by zero in constexpr" else pure (a.tdiv b)
  | .mod => if b == 0 then throw "modulo by zero in constexpr" else pure (a.tmod b)
  | .bitand =>
    if a >= 0 && b >= 0 then pure (Int.ofNat (Nat.land a.toNat b.toNat))
    else pure (Int.ofNat ((BitVec.ofInt 64 a &&& BitVec.ofInt 64 b).toNat))
  | .bitor =>
    if a >= 0 && b >= 0 then pure (Int.ofNat (Nat.lor a.toNat b.toNat))
    else pure (Int.ofNat ((BitVec.ofInt 64 a ||| BitVec.ofInt 64 b).toNat))
  | .bitxor =>
    if a >= 0 && b >= 0 then pure (Int.ofNat (Nat.xor a.toNat b.toNat))
    else pure (Int.ofNat ((BitVec.ofInt 64 a ^^^ BitVec.ofInt 64 b).toNat))
  | .shl =>
    if b >= 0 && b < 64 then pure (a * (2 ^ b.toNat))
    else throw "invalid shift count in constexpr"
  | .shr =>
    if b >= 0 && b < 64 && a >= 0 then pure (Int.ofNat (a.toNat >>> b.toNat))
    else throw "invalid right shift in constexpr"
  | .eq => pure (if a == b then 1 else 0)
  | .ne => pure (if a != b then 1 else 0)
  | .lt => pure (if a < b then 1 else 0)
  | .le => pure (if a ≤ b then 1 else 0)
  | .gt => pure (if a > b then 1 else 0)
  | .ge => pure (if a ≥ b then 1 else 0)
  | .logand => pure (if a != 0 && b != 0 then 1 else 0)
  | .logor => pure (if a != 0 || b != 0 then 1 else 0)

mutual
  private partial def evalEarlyConstInt (consts : Std.HashMap String Int)
      (fns : Std.HashMap String (List String × List CppStmt))
      (locals : Std.HashMap String Int) (fuel : Nat) (e : CppExpr) : Except String Int := do
    if fuel == 0 then throw "constexpr evaluation exceeded step limit"
    match e with
    | .intLit v _ _ => pure v
    | .boolLit b => pure (if b then 1 else 0)
    | .var nm =>
      if let some v := locals.get? nm then pure v
      else if let some v := consts.get? nm then pure v
      else throw s!"unknown constant '{nm}'"
    | .qualVar path _ =>
      let joined := String.intercalate "::" path
      if let some v := consts.get? joined then pure v
      else if let some last := path.getLast? then
        if let some v := consts.get? last then pure v
        else throw s!"unknown qualified constant '{joined}'"
      else throw "empty qualified constant"
    | .cast _ s | .staticCast _ s | .reinterpretCast _ s =>
      evalEarlyConstInt consts fns locals (fuel - 1) s
    | .unary .pos s => evalEarlyConstInt consts fns locals (fuel - 1) s
    | .unary .neg s => pure (-(← evalEarlyConstInt consts fns locals (fuel - 1) s))
    | .unary .bitnot s =>
      let v ← evalEarlyConstInt consts fns locals (fuel - 1) s
      pure (-(v + 1))
    | .unary .lognot s =>
      let v ← evalEarlyConstInt consts fns locals (fuel - 1) s
      pure (if v == 0 then 1 else 0)
    | .binary .logand l r =>
      let vl ← evalEarlyConstInt consts fns locals (fuel - 1) l
      if vl == 0 then pure 0
      else
        let vr ← evalEarlyConstInt consts fns locals (fuel - 1) r
        pure (if vr != 0 then 1 else 0)
    | .binary .logor l r =>
      let vl ← evalEarlyConstInt consts fns locals (fuel - 1) l
      if vl != 0 then pure 1
      else
        let vr ← evalEarlyConstInt consts fns locals (fuel - 1) r
        pure (if vr != 0 then 1 else 0)
    | .binary op l r =>
      let vl ← evalEarlyConstInt consts fns locals (fuel - 1) l
      let vr ← evalEarlyConstInt consts fns locals (fuel - 1) r
      evalEarlyBinOp op vl vr
    | .ternary c t f =>
      let vc ← evalEarlyConstInt consts fns locals (fuel - 1) c
      if vc != 0 then evalEarlyConstInt consts fns locals (fuel - 1) t
      else evalEarlyConstInt consts fns locals (fuel - 1) f
    | .call path _ args =>
      let key := String.intercalate "::" path
      let entry? := (fns.get? key).orElse fun () => path.getLast?.bind fns.get?
      let some (pNames, body) := entry?
        | throw s!"unknown constexpr function '{key}'"
      if pNames.length != args.length then
        throw s!"constexpr function '{key}' arity mismatch"
      let argVals ← args.mapM (evalEarlyConstInt consts fns locals (fuel - 1))
      let mut callLocs : Std.HashMap String Int := {}
      for (pn, av) in pNames.zip argVals do
        callLocs := callLocs.insert pn av
      let (ret?, _) ← evalEarlyStmts consts fns callLocs (fuel - 1) body
      match ret? with
      | some rv => pure rv
      | none => throw s!"constexpr function '{key}' reached end without returning a value"
    | _ => throw "expression is not an early compile-time integer constant"

  private partial def evalEarlyStmts (consts : Std.HashMap String Int)
      (fns : Std.HashMap String (List String × List CppStmt))
      (locals : Std.HashMap String Int) (fuel : Nat) (ss : List CppStmt) :
      Except String (Option Int × Std.HashMap String Int) := do
    if fuel == 0 then throw "constexpr evaluation exceeded step limit"
    let mut cur := locals
    for s in ss do
      let (ret?, next) ← evalEarlyStmt consts fns cur (fuel - 1) s
      cur := next
      if ret?.isSome then return (ret?, cur)
    pure (none, cur)

  private partial def evalEarlyStmt (consts : Std.HashMap String Int)
      (fns : Std.HashMap String (List String × List CppStmt))
      (locals : Std.HashMap String Int) (fuel : Nat) (s : CppStmt) :
      Except String (Option Int × Std.HashMap String Int) := do
    if fuel == 0 then throw "constexpr evaluation exceeded step limit"
    match s with
    | .empty | .usingStmt _ | .staticAssertStmt _ _ => pure (none, locals)
    | .block ss =>
      let (ret?, after) ← evalEarlyStmts consts fns locals (fuel - 1) ss
      let kept := locals.toList.foldl (fun m (k, v) => m.insert k (after.getD k v)) {}
      pure (ret?, kept)
    | .decl _ nm (.expr e) | .autoDecl _ nm e =>
      let v ← evalEarlyConstInt consts fns locals (fuel - 1) e
      pure (none, locals.insert nm v)
    | .decl _ nm .zeroInit =>
      pure (none, locals.insert nm 0)
    | .assign (.var nm) op? rhs =>
      let rv ← evalEarlyConstInt consts fns locals (fuel - 1) rhs
      let nv ← match op? with
        | none => pure rv
        | some bop => evalEarlyBinOp bop (locals.getD nm 0) rv
      pure (none, locals.insert nm nv)
    | .incDec (.var nm) isInc =>
      let prev := locals.getD nm 0
      pure (none, locals.insert nm (if isInc then prev + 1 else prev - 1))
    | .ifStmt c t e? | .ifConstexprStmt c t e? =>
      let vc ← evalEarlyConstInt consts fns locals (fuel - 1) c
      if vc != 0 then evalEarlyStmt consts fns locals (fuel - 1) t
      else match e? with
        | some e => evalEarlyStmt consts fns locals (fuel - 1) e
        | none => pure (none, locals)
    | .whileStmt c b =>
      let mut cur := locals
      let mut bud := fuel
      while bud > 0 do
        bud := bud - 1
        let vc ← evalEarlyConstInt consts fns cur bud c
        if vc == 0 then return (none, cur)
        let (ret?, next) ← evalEarlyStmt consts fns cur bud b
        cur := next
        if ret?.isSome then return (ret?, cur)
      throw "constexpr while loop exceeded step limit"
    | .forStmt i? c? st? b =>
      let (_, cur0) ← match i? with
        | some initS => evalEarlyStmt consts fns locals (fuel - 1) initS
        | none => pure (none, locals)
      let mut cur := cur0
      let mut bud := fuel
      while bud > 0 do
        bud := bud - 1
        if let some ce := c? then
          let vc ← evalEarlyConstInt consts fns cur bud ce
          if vc == 0 then return (none, cur)
        let (ret?, next1) ← evalEarlyStmt consts fns cur bud b
        if ret?.isSome then return (ret?, next1)
        let (_, next2) ← match st? with
          | some stS => evalEarlyStmt consts fns next1 bud stS
          | none => pure (none, next1)
        cur := next2
      throw "constexpr for loop exceeded step limit"
    | .retStmt [e] =>
      let v ← evalEarlyConstInt consts fns locals (fuel - 1) e
      pure (some v, locals)
    | _ => throw "unsupported statement in early constexpr function"
end

private def evalParserConstNat (e : CppExpr) : ParserM Nat := do
  let st ← get
  match evalEarlyConstInt st.earlyConsts st.earlyConstexprFns {} 512 e with
  | .ok v =>
    if v >= 0 then pure v.toNat
    else failAt "negative array/bitfield/container dimension"
  | .error err =>
    failAt s!"dimension must be a compile-time non-negative constant ({err})"

private def tryRecordEarlyConst (nm : String) (e : CppExpr) : ParserM Unit := do
  let st ← get
  if let .ok v := evalEarlyConstInt st.earlyConsts st.earlyConstexprFns {} 512 e then
    modify fun s => { s with earlyConsts := s.earlyConsts.insert nm v }

private def tryRecordEarlyConstexprFn (nm : String) (params : List ParamDecl)
    (body? : Option (List CppStmt)) : ParserM Unit := do
  if let some body := body? then
    if params.all (·.name.isSome) then
      let pNames := params.filterMap (·.name)
      modify fun s => { s with earlyConstexprFns := s.earlyConstexprFns.insert nm (pNames, body) }

/-! ## Mutually Recursive Type, Expression, Statement, and Declaration Parsers -/

mutual
  private partial def isKnownTypeStart : ParserM Bool := do
    let saved ← get
    let _ ← parseCvQuals
    let tok ← peekTok
    let res ← match tok.kind with
      | .kw "void" | .kw "bool" | .kw "_Bool" | .kw "char" | .kw "short" | .kw "int"
      | .kw "long" | .kw "signed" | .kw "unsigned" | .kw "double" | .kw "f64"
      | .kw "u8" | .kw "u16" | .kw "u32" | .kw "u64"
      | .kw "i8" | .kw "i16" | .kw "i32" | .kw "i64"
      | .kw "struct" | .kw "union" | .kw "enum" | .cppKw "auto" => pure true
      | .ident "C0_RET2" | .ident "C0_RET3" | .ident "C0_RET4" => pure true
      | .sym "::" | .ident _ =>
        match ← tryBacktrack parseQualName with
        | none => pure false
        | some (_, parts) =>
          let st ← get
          let last := parts.getLast!
          let isKnown := (builtinScalarMap last).isSome ||
            (isBuiltinTmplPath parts).isSome ||
            st.knownTypes.contains last ||
            st.knownTypes.contains (String.intercalate "::" parts)
          pure isKnown
      | _ => pure false
    set saved
    pure res

  /-- Syntactic lookahead distinguishing declarations (`T x = e;`, `ns::T const & r = ...`,
  `optional<T> o = ...;`, `Guard g(a, b);`) from expression statements (`Cls::m();`, `a * b;`). -/
  private partial def isStmtDeclStart : ParserM Bool := do
    let tok ← peekTok
    match tok.kind with
    | .kw "const" | .kw "volatile" | .cppKw "auto"
    | .kw "void" | .kw "bool" | .kw "_Bool" | .kw "char" | .kw "short" | .kw "int"
    | .kw "long" | .kw "signed" | .kw "unsigned" | .kw "double" | .kw "f64"
    | .kw "u8" | .kw "u16" | .kw "u32" | .kw "u64"
    | .kw "i8" | .kw "i16" | .kw "i32" | .kw "i64"
    | .kw "struct" | .kw "union" | .kw "enum" => return true
    | _ => pure ()
    let known ← isKnownTypeStart
    let saved ← get
    let isDecl ← match ← tryBacktrack parseType with
      | none => pure false
      | some ty =>
        let t1 ← peekTok
        match t1.kind with
        | .ident _ =>
          if known then pure true
          else
            let t2 ← peekTok 1
            pure (t2.kind == .sym "=" || t2.kind == .sym "(" ||
              t2.kind == .sym "[" || t2.kind == .sym "," ||
              (t2.kind == .sym ";" && !ty.isPtr && !ty.isRef) || ty.isConst)
        | _ => pure false
    set saved
    pure isDecl

  private partial def parseAnonFields (isUnion : Bool) : ParserM (List CppFieldDecl) := do
    expectSym "{"
    let mut fields : List CppFieldDecl := []
    while !(← matchSym "}") do
      if ← matchSym ";" then continue
      let baseTy ← parseType
      if (← peekTok).kind == .sym ";" then
        let _ ← nextTok
        fields := fields ++ [{ name := none, ty := baseTy }]
      else if ← matchSym ":" then
        let w ← evalParserConstNat (← parseExpr)
        expectSym ";"
        fields := fields ++ [{ name := none, ty := baseTy, bitWidth := some w }]
      else
        let mut more := true
        let mut first := true
        while more do
          let mut fty := baseTy
          if !first then
            fty ← parsePtrRefChain { baseTy with ty := stripOuterPtrs baseTy.ty }
          first := false
          let fnm ← expectIdent
          let mut dims : List (Option Nat) := []
          while ← matchSym "[" do
            if ← matchSym "]" then dims := dims ++ [none]
            else
              let n ← evalParserConstNat (← parseExpr)
              expectSym "]"
              dims := dims ++ [some n]
          for d in dims.reverse do
            fty := QualType.plain (.array fty d)
          let bw? ← if ← matchSym ":" then
              pure (some (← evalParserConstNat (← parseExpr)))
            else pure none
          fields := fields ++ [{ name := some fnm, ty := fty, bitWidth := bw? }]
          more ← matchSym ","
        expectSym ";"
    let _ := isUnion
    pure fields

  private partial def stripOuterPtrs : CppType → CppType
    | .ptr inner => stripOuterPtrs inner.ty
    | t => t

  private partial def parseBaseQualType : ParserM QualType := do
    let westConst ← parseCvQuals
    let tok ← peekTok
    checkForbiddenKw tok
    let baseTy : CppType ←
      if ← matchCppKw "auto" then
        pure .auto
      else if let some arity := c0RetArity? tok.kind then
        let _ ← nextTok
        expectSym "("
        let mut elems : List QualType := []
        for i in [:arity] do
          if i > 0 then expectSym ","
          elems := elems ++ [← parseType]
        expectSym ")"
        pure (.tuple elems)
      else if isCIntKw tok.kind then
        parseCIntType
      else if ← matchKw "struct" then
        if (← peekTok).kind == .sym "{" then
          pure (.anonAggregate false (← parseAnonFields false))
        else
          let (isG, parts) ← parseQualName
          if (← peekTok).kind == .sym "{" then
            let flds ← parseAnonFields false
            pure (.anonAggregate false flds)
          else
            pure (.structTag parts isG)
      else if ← matchKw "union" then
        if (← peekTok).kind == .sym "{" then
          pure (.anonAggregate true (← parseAnonFields true))
        else
          let (isG, parts) ← parseQualName
          if (← peekTok).kind == .sym "{" then
            let flds ← parseAnonFields true
            pure (.anonAggregate true flds)
          else
            pure (.unionTag parts isG)
      else if ← matchKw "enum" then
        let (isG, parts) ← parseQualName
        pure (.enumTag parts isG)
      else
        match tok.kind with
        | .kw s =>
          match builtinScalarMap s with
          | some bt => let _ ← nextTok; pure bt
          | none => failAt s!"expected type name, got {tokDesc tok.kind}"
        | .sym "::" | .ident _ =>
          let (isG, parts) ← parseQualName
          if !isG && parts.length == 1 then
            if let some bt := builtinScalarMap parts.head! then
              pure bt
            else if let some tmpl := isBuiltinTmplPath parts then
              parseBuiltinTmplArgs tmpl
            else
              pure (.named parts false)
          else if let some tmpl := isBuiltinTmplPath parts then
            parseBuiltinTmplArgs tmpl
          else
            pure (.named parts isG)
        | _ => failAt s!"expected type specifier, got {tokDesc tok.kind}"
    let eastConst ← parseCvQuals
    pure { ty := baseTy, isConst := westConst || eastConst }

  private partial def parseBuiltinTmplArgs (tmpl : String) : ParserM CppType := do
    expectSym "<"
    match tmpl with
    | "optional" =>
      let elem ← parseType
      expectTemplateClose
      pure (.optional elem)
    | "span" =>
      let elem ← parseType
      expectTemplateClose
      pure (.span elem)
    | "expected" =>
      let okTy ← parseType
      expectSym ","
      let errTy ← parseType
      expectTemplateClose
      pure (.expected okTy errTy)
    | "UniquePtr" =>
      let elem ← parseType
      expectTemplateClose
      pure (.uniquePtr elem)
    | "Array" =>
      let elem ← parseType
      expectTemplateClose
      pure (.boringArray elem)
    | "InplaceVector" =>
      let elem ← parseType
      expectSym ","
      let cap ← evalParserConstNat (← parseAdd)
      expectTemplateClose
      pure (.inplaceVector elem cap)
    | _ => failAt s!"unknown builtin template '{tmpl}'"

  private partial def parsePtrRefChain (start : QualType) : ParserM QualType := do
    let mut cur := start
    while true do
      if ← matchSym "*" then
        if cur.isAnyRef then
          failAt "cannot form pointer to reference ('T & *' or 'T && *')"
        let ptrConst ← parseCvQuals
        cur := { ty := .ptr cur, isConst := ptrConst }
      else if ← matchSym "&&" then
        if cur.isAnyRef then
          failAt "cannot form reference to reference ('T & &&' or 'T && &&')"
        let _ ← parseCvQuals
        cur := { ty := .rvalRef cur, isConst := false }
      else if ← matchSym "&" then
        if cur.isAnyRef then
          failAt "cannot form reference to reference ('T & &' or 'T && &')"
        let _ ← parseCvQuals
        cur := { ty := .ref cur, isConst := false }
      else
        break
    pure cur

  private partial def parseType : ParserM QualType := do
    let base ← parseBaseQualType
    parsePtrRefChain base

  private partial def parseArgList : ParserM (List CppExpr) := do
    expectSym "("
    if ← matchSym ")" then return []
    let mut args : List CppExpr := [← parseExpr]
    while ← matchSym "," do
      args := args ++ [← parseExpr]
    expectSym ")"
    pure args

  private partial def parsePrimary : ParserM CppExpr := do
    let tok ← peekTok
    checkForbiddenKw tok
    match tok.kind with
    | .intLit v suf isDec => let _ ← nextTok; pure (.intLit v suf isDec)
    | .floatLit bits => let _ ← nextTok; pure (.floatLit bits)
    | .kw "true" => let _ ← nextTok; pure (.boolLit true)
    | .kw "false" => let _ ← nextTok; pure (.boolLit false)
    | .kw "NULL" | .cppKw "nullptr" => let _ ← nextTok; pure .nullptr
    | .cppKw "this" => let _ ← nextTok; pure .thisExpr
    | .cppKw "static_cast" =>
      let _ ← nextTok
      expectSym "<"
      let ty ← parseType
      expectTemplateClose
      expectSym "("
      let e ← parseExpr
      expectSym ")"
      pure (.staticCast ty e)
    | .cppKw "reinterpret_cast" =>
      let _ ← nextTok
      expectSym "<"
      let ty ← parseType
      expectTemplateClose
      expectSym "("
      let e ← parseExpr
      expectSym ")"
      pure (.reinterpretCast ty e)
    | .sym "(" =>
      let _ ← nextTok
      let e ← parseExpr
      expectSym ")"
      pure e
    | .ident "C0_TUP2" | .ident "C0_TUP3" | .ident "C0_TUP4" =>
      let arity := (c0TupArity? tok.kind).getD 2
      let _ ← nextTok
      expectSym "("
      let _ ← parseType
      let mut es : List CppExpr := []
      for _ in [:arity] do
        expectSym ","
        es := es ++ [← parseExpr]
      expectSym ")"
      pure (.tupleLit es)
    | .sym "::" | .ident _ =>
      let (isG, parts) ← parseQualName
      if isNulloptPath parts then
        return .optNone none
      if isStdMovePath parts then
        if ← matchSym "<" then
          let _ ← parseType
          expectTemplateClose
        let args ← parseArgList
        match args with
        | [x] => return .stdMove x
        | _ => failAt "std::move expects exactly 1 argument"
      if isMakeUniquePath parts then
        expectSym "<"
        let elem ← parseType
        expectTemplateClose
        let args ← parseArgList
        return .stdCall "bssl_make_unique" [elem] args
      if let some isConstSp := isMakeSpanPath parts then
        let mut tyArgs : List QualType := []
        if ← matchSym "<" then
          tyArgs := [← parseType]
          expectTemplateClose
        let args ← parseArgList
        let tag := if isConstSp then "bssl_make_const_span" else "bssl_make_span"
        return .stdCall tag tyArgs args
      if let some tmpl := isBuiltinTmplPath parts then
        if (← peekTok).kind == .sym "<" then
          return ← parseBuiltinTmplExpr tmpl
      if let some stdFn := isStdUtility parts then
        let mut tyArgs : List QualType := []
        if ← matchSym "<" then
          tyArgs := [← parseType]
          while ← matchSym "," do
            tyArgs := tyArgs ++ [← parseType]
          expectTemplateClose
        let args ← parseArgList
        return .stdCall stdFn tyArgs args
      if (← peekTok).kind == .sym "(" then
        let args ← parseArgList
        pure (.call parts isG args)
      else if !isG && parts.length == 1 then
        pure (.var parts.head!)
      else
        pure (.qualVar parts isG)
    | _ => failAt s!"unexpected token in expression: {tokDesc tok.kind}"

  private partial def parseBuiltinTmplExpr (tmpl : String) : ParserM CppExpr := do
    match tmpl with
    | "optional" =>
      expectSym "<"
      let elem ← parseType
      expectTemplateClose
      if ← matchSym "::" then
        let meth ← expectIdent
        let args ← parseArgList
        if meth == "some" then
          match args with
          | [v] => pure (.optSome (some elem) v)
          | _ => failAt "optional<T>::some expects exactly 1 argument"
        else if meth == "none" then
          if args.isEmpty then pure (.optNone (some elem))
          else failAt "optional<T>::none expects 0 arguments"
        else failAt s!"unknown optional static helper '{meth}'"
      else
        let args ← parseArgList
        match args with
        | [] => pure (.optNone (some elem))
        | [v] => pure (.optSome (some elem) v)
        | _ => failAt "optional<T>(...) expects 0 or 1 argument"
    | "expected" =>
      expectSym "<"
      let okTy ← parseType
      expectSym ","
      let errTy ← parseType
      expectTemplateClose
      expectSym "::"
      let meth ← expectIdent
      let args ← parseArgList
      if meth == "ok" then
        match args with
        | [] => pure (.expOk (some okTy) (some errTy) none)
        | [v] => pure (.expOk (some okTy) (some errTy) (some v))
        | _ => failAt "expected<T, E>::ok expects 0 or 1 argument"
      else if meth == "err" then
        match args with
        | [e] => pure (.expErr (some okTy) (some errTy) e)
        | _ => failAt "expected<T, E>::err expects 1 argument"
      else failAt s!"unknown expected static helper '{meth}'"
    | "span" =>
      expectSym "<"
      let elem ← parseType
      expectTemplateClose
      let args ← parseArgList
      match args with
      | [p, len] => pure (.spanMake (some elem) p len)
      | _ => failAt "span<T>(ptr, len) expects exactly 2 arguments"
    | "UniquePtr" =>
      expectSym "<"
      let elem ← parseType
      expectTemplateClose
      let args ← parseArgList
      pure (.ctorCall (QualType.plain (.uniquePtr elem)) args)
    | "Array" =>
      expectSym "<"
      let elem ← parseType
      expectTemplateClose
      let args ← parseArgList
      pure (.ctorCall (QualType.plain (.boringArray elem)) args)
    | "InplaceVector" =>
      expectSym "<"
      let elem ← parseType
      expectSym ","
      let cap ← evalParserConstNat (← parseAdd)
      expectTemplateClose
      let args ← parseArgList
      pure (.ctorCall (QualType.plain (.inplaceVector elem cap)) args)
    | _ => failAt s!"unknown builtin template '{tmpl}'"

  private partial def parsePostfix : ParserM CppExpr := do
    let mut e ← parsePrimary
    while true do
      if ← matchSym "." then
        let fld ← expectIdent
        if (← peekTok).kind == .sym "(" then
          e := .methodCall e fld (← parseArgList)
        else
          e := .field e fld
      else if ← matchSym "->" then
        let fld ← expectIdent
        if (← peekTok).kind == .sym "(" then
          e := .arrowMethodCall e fld (← parseArgList)
        else
          e := .arrow e fld
      else if ← matchSym "[" then
        let idx ← parseExpr
        expectSym "]"
        e := .index e idx
      else if (← peekTok).kind == .sym "(" then
        failAt "indirect function-pointer calls are not supported in C++0"
      else
        break
    pure e

  private partial def parseUnary : ParserM CppExpr := do
    let tok ← peekTok
    checkForbiddenKw tok
    match tok.kind with
    | .sym "-" => let _ ← nextTok; pure (.unary .neg (← parseCast))
    | .sym "+" => let _ ← nextTok; pure (.unary .pos (← parseCast))
    | .sym "~" => let _ ← nextTok; pure (.unary .bitnot (← parseCast))
    | .sym "!" => let _ ← nextTok; pure (.unary .lognot (← parseCast))
    | .sym "*" => let _ ← nextTok; pure (.unary .deref (← parseCast))
    | .sym "&" => let _ ← nextTok; pure (.unary .addrOf (← parseCast))
    | .kw "sizeof" =>
      let _ ← nextTok
      if (← peekTok).kind == .sym "(" then
        let tyOpt ← tryBacktrack do
          expectSym "("
          unless ← isKnownTypeStart do failAt "not a type"
          let ty ← parseType
          expectSym ")"
          pure ty
        match tyOpt with
        | some ty => pure (.sizeofTy ty)
        | none =>
          expectSym "("
          let e ← parseExpr
          expectSym ")"
          pure (.sizeofExpr e)
      else
        pure (.sizeofExpr (← parseUnary))
    | .kw "offsetof" | .kw "__builtin_offsetof" =>
      let _ ← nextTok
      expectSym "("
      let ty ← parseType
      expectSym ","
      let mut fld ← expectIdent
      while ← matchSym "." do
        fld := fld ++ "." ++ (← expectIdent)
      expectSym ")"
      pure (.offsetof ty fld)
    | _ => parsePostfix

  private partial def parseCast : ParserM CppExpr := do
    if (← peekTok).kind == .sym "(" then
      let castOpt ← tryBacktrack do
        expectSym "("
        unless ← isKnownTypeStart do failAt "not a type"
        let ty ← parseType
        expectSym ")"
        let e ← parseCast
        pure (CppExpr.cast ty e)
      if let some ce := castOpt then
        return ce
    parseUnary

  private partial def parseMul : ParserM CppExpr := do
    let mut e ← parseCast
    while true do
      if ← matchSym "*" then e := .binary .mul e (← parseCast)
      else if ← matchSym "/" then e := .binary .div e (← parseCast)
      else if ← matchSym "%" then e := .binary .mod e (← parseCast)
      else break
    pure e

  private partial def parseAdd : ParserM CppExpr := do
    let mut e ← parseMul
    while true do
      if ← matchSym "+" then e := .binary .add e (← parseMul)
      else if ← matchSym "-" then e := .binary .sub e (← parseMul)
      else break
    pure e

  private partial def parseShift : ParserM CppExpr := do
    let mut e ← parseAdd
    while true do
      if ← matchSym "<<" then e := .binary .shl e (← parseAdd)
      else if ← matchSym ">>" then e := .binary .shr e (← parseAdd)
      else break
    pure e

  private partial def parseRel : ParserM CppExpr := do
    let mut e ← parseShift
    while true do
      if ← matchSym "<" then e := .binary .lt e (← parseShift)
      else if ← matchSym "<=" then e := .binary .le e (← parseShift)
      else if ← matchSym ">" then e := .binary .gt e (← parseShift)
      else if ← matchSym ">=" then e := .binary .ge e (← parseShift)
      else break
    pure e

  private partial def parseEq : ParserM CppExpr := do
    let mut e ← parseRel
    while true do
      if ← matchSym "==" then e := .binary .eq e (← parseRel)
      else if ← matchSym "!=" then e := .binary .ne e (← parseRel)
      else break
    pure e

  private partial def parseBitAnd : ParserM CppExpr := do
    let mut e ← parseEq
    while ← matchSym "&" do
      e := .binary .bitand e (← parseEq)
    pure e

  private partial def parseBitXor : ParserM CppExpr := do
    let mut e ← parseBitAnd
    while ← matchSym "^" do
      e := .binary .bitxor e (← parseBitAnd)
    pure e

  private partial def parseBitOr : ParserM CppExpr := do
    let mut e ← parseBitXor
    while ← matchSym "|" do
      e := .binary .bitor e (← parseBitXor)
    pure e

  private partial def parseLogAnd : ParserM CppExpr := do
    let mut e ← parseBitOr
    while ← matchSym "&&" do
      e := .binary .logand e (← parseBitOr)
    pure e

  private partial def parseLogOr : ParserM CppExpr := do
    let mut e ← parseLogAnd
    while ← matchSym "||" do
      e := .binary .logor e (← parseLogAnd)
    pure e

  private partial def parseExpr : ParserM CppExpr := do
    let c ← parseLogOr
    if ← matchSym "?" then
      let t ← parseExpr
      expectSym ":"
      let f ← parseExpr
      pure (.ternary c t f)
    else
      pure c

  private partial def parseStaticAssertArgs : ParserM (CppExpr × String) := do
    expectSym "("
    let cond ← parseExpr
    let mut msg := "static assertion failed"
    if ← matchSym "," then
      let msgTok ← nextTok
      match msgTok.kind with
      | .strLit s => msg := s
      | _ => failAt s!"expected string literal in static_assert, got {tokDesc msgTok.kind}"
    expectSym ")"
    expectSym ";"
    pure (cond, msg)

  private partial def parseUsingDecl : ParserM UsingDecl := do
    expectCppKw "using"
    if ← matchCppKw "namespace" then
      let (isG, path) ← parseQualName
      expectSym ";"
      pure (.namespaceDirective path isG)
    else
      if (← peekTok 1).kind == .sym "=" then
        let alias ← expectIdent
        expectSym "="
        let target ← parseType
        expectSym ";"
        registerKnownType alias
        pure (.typeAlias alias target)
      else
        let (isG, path) ← parseQualName
        expectSym ";"
        if let some shortNm := path.getLast? then
          registerKnownType shortNm
        pure (.symbolImport path isG)

  private partial def expectCppKw (s : String) : ParserM Unit := do
    let tok ← peekTok
    if tok.kind == .cppKw s then
      let _ ← nextTok
    else
      failAt s!"expected '{s}', got {tokDesc tok.kind}"

  private partial def parseCompoundAssignOp? : ParserM (Option (Option BinOp)) := do
    if ← matchSym "=" then pure (some none)
    else if ← matchSym "+=" then pure (some (some .add))
    else if ← matchSym "-=" then pure (some (some .sub))
    else if ← matchSym "*=" then pure (some (some .mul))
    else if ← matchSym "/=" then pure (some (some .div))
    else if ← matchSym "%=" then pure (some (some .mod))
    else if ← matchSym "&=" then pure (some (some .bitand))
    else if ← matchSym "|=" then pure (some (some .bitor))
    else if ← matchSym "^=" then pure (some (some .bitxor))
    else if ← matchSym "<<=" then pure (some (some .shl))
    else if ← matchSym ">>=" then pure (some (some .shr))
    else pure none

  private partial def parseSingleAction : ParserM CppStmt := do
    if ← matchSym "++" then
      let e ← parseUnary
      match exprToLVal? e with
      | some lv => pure (.incDec lv true)
      | none => failAt "operand of '++' must be an assignable lvalue"
    else if ← matchSym "--" then
      let e ← parseUnary
      match exprToLVal? e with
      | some lv => pure (.incDec lv false)
      | none => failAt "operand of '--' must be an assignable lvalue"
    else
      let e ← parseExpr
      if ← matchSym "++" then
        match exprToLVal? e with
        | some lv => pure (.incDec lv true)
        | none => failAt "operand of '++' must be an assignable lvalue"
      else if ← matchSym "--" then
        match exprToLVal? e with
        | some lv => pure (.incDec lv false)
        | none => failAt "operand of '--' must be an assignable lvalue"
      else if let some op? ← parseCompoundAssignOp? then
        match exprToLVal? e with
        | some lv => pure (.assign lv op? (← parseExpr))
        | none => failAt "left-hand side of assignment must be an assignable lvalue"
      else
        pure (.exprStmt e)

  private partial def parseActionList : ParserM CppStmt := do
    let first ← parseSingleAction
    let mut rest : List CppStmt := []
    while ← matchSym "," do
      rest := rest ++ [← parseSingleAction]
    if rest.isEmpty then pure first
    else pure (.block (first :: rest))

  private partial def parseCallTarget : ParserM CppCallTarget := do
    if (← peekTok).kind == .ident "_" then
      let _ ← nextTok
      pure .discard
    else if ← isStmtDeclStart then
      let ty ← parseType
      let nm ← expectIdent
      pure (.decl ty nm)
    else
      let e ← parseUnary
      match exprToLVal? e with
      | some lv => pure (.lval lv)
      | none => failAt "expected assignable lvalue or declaration in multi-return target"

  private partial def parseSimpleCall : ParserM (List String × Bool × List CppExpr) := do
    let (isG, path) ← parseQualName
    let args ← parseArgList
    pure (path, isG, args)

  private partial def parseAutoOrStructBind (needSemi : Bool) : ParserM (List CppStmt) := do
    let isConst0 ← parseCvQuals
    expectCppKw "auto"
    let isConst1 ← parseCvQuals
    let isConst := isConst0 || isConst1
    let mut isRef := false
    let mut ptrCount : Nat := 0
    if ← matchSym "&&" then
      failAt "C++0 Tier 2 unsupported rvalue reference 'auto &&'"
    else if ← matchSym "&" then
      isRef := true
    else
      while ← matchSym "*" do
        ptrCount := ptrCount + 1
    if ← matchSym "[" then
      if ptrCount > 0 then
        failAt "cannot combine pointer declarator with structured bindings 'auto [...]'"
      let mut vars : List StructBindVar := []
      while true do
        let nm ← expectIdent
        vars := vars ++ [{ name := nm, isDiscard := nm == "_" }]
        if !(← matchSym ",") then break
      expectSym "]"
      expectSym "="
      let init ← parseExpr
      if needSemi then expectSym ";"
      pure [.structBindDecl isConst isRef vars init]
    else
      let mut ty : QualType := { ty := .auto, isConst }
      for _ in [:ptrCount] do
        ty := QualType.plain (.ptr ty)
      if isRef then
        ty := QualType.plain (.ref ty)
      let nm ← expectIdent
      unless ← matchSym "=" do
        failAt s!"'auto' declaration '{nm}' requires an initializer"
      let init ← parseExpr
      if needSemi then expectSym ";"
      pure [.autoDecl ty nm init]

  private partial def parseLocalVarDecls (needSemi : Bool) : ParserM (List CppStmt) := do
    let saved ← get
    let westC ← parseCvQuals
    let isAutoHere := (← peekTok).kind == .cppKw "auto"
    set saved
    if isAutoHere then
      return ← parseAutoOrStructBind needSemi
    let _ := westC
    let base ← parseBaseQualType
    let mut stmts : List CppStmt := []
    let mut more := true
    while more do
      let mut ty ← parsePtrRefChain base
      let nm ← expectIdent
      let mut dims : List (Option Nat) := []
      while ← matchSym "[" do
        if ← matchSym "]" then dims := dims ++ [none]
        else
          let n ← evalParserConstNat (← parseExpr)
          expectSym "]"
          dims := dims ++ [some n]
      for d in dims.reverse do
        ty := QualType.plain (.array ty d)
      if (← peekTok).kind == .sym "(" then
        let args ← parseArgList
        stmts := stmts ++ [.ctorDecl ty nm args]
      else if ← matchSym "=" then
        if ← matchSym "{" then
          let z ← parseExpr
          match z with
          | .intLit 0 _ _ => pure ()
          | _ => failAt "only '= {0}' zero-initialization is supported in brace init"
          expectSym "}"
          stmts := stmts ++ [.decl ty nm .zeroInit]
        else
          let e ← parseExpr
          stmts := stmts ++ [.decl ty nm (.expr e)]
      else
        stmts := stmts ++ [.decl ty nm .zeroInit]
      more ← matchSym ","
    if needSemi then expectSym ";"
    pure stmts

  private partial def parseBlockStmts : ParserM (List CppStmt) := do
    expectSym "{"
    let mut out : List CppStmt := []
    while !(← matchSym "}") do
      if (← peekTok).kind == .eof then
        failAt "unterminated '{' block"
      out := out ++ (← parseStmtListItem)
    pure out

  private partial def parseStmtListItem : ParserM (List CppStmt) := do
    let tok ← peekTok
    checkForbiddenKw tok
    match tok.kind with
    | .pragma _ => let _ ← nextTok; pure []
    | .cppKw "using" => pure [.usingStmt (← parseUsingDecl)]
    | .cppKw "constexpr" =>
      let _ ← nextTok
      let ty ← parseType
      let nm ← expectIdent
      expectSym "="
      let init ← parseExpr
      expectSym ";"
      tryRecordEarlyConst nm init
      if ty.hasAuto then
        pure [.autoDecl { ty with isConst := true } nm init]
      else
        pure [.decl { ty with isConst := true } nm (.expr init)]
    | .cppKw "TRY" =>
      let _ ← nextTok
      expectSym "("
      let declTy ← parseType
      let varName ← expectIdent
      expectSym ","
      let expr ← parseExpr
      expectSym ")"
      expectSym ";"
      pure [.tryStmt declTy varName expr]
    | .cppKw "TRY_VOID" =>
      let _ ← nextTok
      expectSym "("
      let expr ← parseExpr
      expectSym ")"
      expectSym ";"
      pure [.tryVoidStmt expr]
    | _ =>
      if ← isStmtDeclStart then
        parseLocalVarDecls true
      else
        pure [← parseStmt]

  private partial def parseForStmt : ParserM CppStmt := do
    expectSym "("
    -- Try C++11 range-based `for (QualType x : range)` first
    let rangeOpt ← tryBacktrack do
      let elemTy ← parseType
      let varName ← expectIdent
      expectSym ":"
      let range ← parseExpr
      expectSym ")"
      pure (elemTy, varName, range)
    if let some (elemTy, varName, range) := rangeOpt then
      let body ← parseStmt
      return .rangeFor elemTy varName range body
    let init? ←
      if ← matchSym ";" then pure none
      else if ← isStmtDeclStart then
        match ← tryBacktrack (parseLocalVarDecls false) with
        | some [s] => expectSym ";"; pure (some s)
        | some ss => expectSym ";"; pure (some (.block ss))
        | none =>
          let s ← parseActionList
          expectSym ";"
          pure (some s)
      else
        let s ← parseActionList
        expectSym ";"
        pure (some s)
    let cond? ←
      if ← matchSym ";" then pure none
      else
        let c ← parseExpr
        expectSym ";"
        pure (some c)
    let step? ←
      if ← matchSym ")" then pure none
      else
        let s ← parseActionList
        expectSym ")"
        pure (some s)
    let body ← parseStmt
    pure (.forStmt init? cond? step? body)

  private partial def parseSwitchStmt : ParserM CppStmt := do
    expectSym "("
    let scrut ← parseExpr
    expectSym ")"
    expectSym "{"
    let mut arms : List CppSwitchArm := []
    while !(← matchSym "}") do
      let mut vals : List CppExpr := []
      let mut hasDef := false
      let mut anyLbl := false
      while true do
        if ← matchKw "case" then
          anyLbl := true
          vals := vals ++ [← parseExpr]
          expectSym ":"
        else if ← matchKw "default" then
          if hasDef then failAt "duplicate 'default' label in switch"
          anyLbl := true
          expectSym ":"
          hasDef := true
        else break
      unless anyLbl do
        failAt s!"expected 'case' or 'default' in switch, got {tokDesc (← peekTok).kind}"
      let mut body : List CppStmt := []
      while (← peekTok).kind != .sym "}" && (← peekTok).kind != .kw "case" &&
          (← peekTok).kind != .kw "default" do
        if ← matchKw "fallthrough" then
          expectSym ";"
        else
          body := body ++ (← parseStmtListItem)
      arms := arms ++ [{ vals, hasDefault := hasDef, body }]
    pure (.switchStmt scrut arms)

  private partial def parseReturnStmt : ParserM CppStmt := do
    if ← matchSym ";" then
      pure (.retStmt [])
    else if let some arity := c0TupArity? (← peekTok).kind then
      let _ ← nextTok
      expectSym "("
      let _ ← parseType
      let mut es : List CppExpr := []
      for _ in [:arity] do
        expectSym ","
        es := es ++ [← parseExpr]
      expectSym ")"
      expectSym ";"
      pure (.retStmt es)
    else
      let tupOpt ← tryBacktrack do
        expectSym "("
        let e0 ← parseExpr
        expectSym ","
        let mut es := [e0, ← parseExpr]
        while ← matchSym "," do
          es := es ++ [← parseExpr]
        expectSym ")"
        expectSym ";"
        pure es
      match tupOpt with
      | some es => pure (.retStmt es)
      | none =>
        let e ← parseExpr
        expectSym ";"
        pure (.retStmt [e])

  private partial def parseStmt : ParserM CppStmt := do
    let tok ← peekTok
    checkForbiddenKw tok
    match tok.kind with
    | .sym ";" => let _ ← nextTok; pure .empty
    | .sym "{" => pure (.block (← parseBlockStmts))
    | .kw "if" =>
      let _ ← nextTok
      let isCe ← matchCppKw "constexpr"
      expectSym "("
      let cond ← parseExpr
      expectSym ")"
      let thn ← parseStmt
      let els? ← if ← matchKw "else" then pure (some (← parseStmt)) else pure none
      if isCe then pure (.ifConstexprStmt cond thn els?)
      else pure (.ifStmt cond thn els?)
    | .kw "while" =>
      let _ ← nextTok
      expectSym "("
      let cond ← parseExpr
      expectSym ")"
      pure (.whileStmt cond (← parseStmt))
    | .kw "do" =>
      let _ ← nextTok
      let body ← parseStmt
      unless ← matchKw "while" do failAt "expected 'while' after 'do' body"
      expectSym "("
      let cond ← parseExpr
      expectSym ")"
      expectSym ";"
      pure (.doWhileStmt body cond)
    | .kw "for" => let _ ← nextTok; parseForStmt
    | .kw "switch" => let _ ← nextTok; parseSwitchStmt
    | .kw "break" => let _ ← nextTok; expectSym ";"; pure .breakStmt
    | .kw "continue" => let _ ← nextTok; expectSym ";"; pure .continueStmt
    | .kw "goto" =>
      let _ ← nextTok
      let lbl ← expectIdent
      expectSym ";"
      pure (.gotoStmt lbl)
    | .kw "return" => let _ ← nextTok; parseReturnStmt
    | .ident "c0_assume" =>
      let _ ← nextTok; expectSym "("; let c ← parseExpr; expectSym ")"; expectSym ";"
      pure (.assumeStmt c)
    | .ident "check" =>
      let ln := tok.line
      let _ ← nextTok; expectSym "("; let c ← parseExpr; expectSym ")"; expectSym ";"
      pure (.checkStmt c ln)
    | .ident "assert" =>
      let ln := tok.line
      let _ ← nextTok; expectSym "("; let c ← parseExpr; expectSym ")"; expectSym ";"
      pure (.assertStmt c ln)
    | .kw "static" =>
      failAt ("function-local 'static' variables are unsupported in C++0 " ++
        "(use 'constexpr' or explicit state)")
    | .kw "extern" =>
      failAt "block-scoped 'extern' declarations are unsupported in C++0"
    | .kw "_Static_assert" | .kw "static_assert" =>
      let _ ← nextTok
      let (c, msg) ← parseStaticAssertArgs
      pure (.staticAssertStmt c msg)
    | .ident "C0_TIE2" | .ident "C0_TIE3" | .ident "C0_TIE4" =>
      let arity := (c0TieArity? tok.kind).getD 2
      let _ ← nextTok
      expectSym "("
      let mut tgts : List CppCallTarget := []
      for _ in [:arity] do
        tgts := tgts ++ [← parseCallTarget]
        expectSym ","
      let (fn, isG, args) ← parseSimpleCall
      expectSym ")"
      expectSym ";"
      pure (.callStmt tgts fn isG args)
    | .ident lbl =>
      if (← peekTok 1).kind == .sym ":" then
        let _ ← nextTok; let _ ← nextTok
        pure (.labelStmt lbl (← parseStmt))
      else
        let s ← parseActionList
        expectSym ";"
        pure s
    | .sym "(" =>
      let tieOpt ← tryBacktrack do
        expectSym "("
        let t0 ← parseCallTarget
        expectSym ","
        let mut tgts := [t0, ← parseCallTarget]
        while ← matchSym "," do
          tgts := tgts ++ [← parseCallTarget]
        expectSym ")"
        expectSym "="
        let (fn, isG, args) ← parseSimpleCall
        expectSym ";"
        pure (CppStmt.callStmt tgts fn isG args)
      match tieOpt with
      | some s => pure s
      | none =>
        let s ← parseActionList
        expectSym ";"
        pure s
    | _ =>
      let s ← parseActionList
      expectSym ";"
      pure s

  -- Parameters, Classes, Enums & Top-Level Declarations

  private partial def parseParams : ParserM (List ParamDecl) := do
    expectSym "("
    if ← matchSym ")" then return []
    if (← peekTok).kind == .kw "void" && (← peekTok 1).kind == .sym ")" then
      let _ ← nextTok; let _ ← nextTok
      return []
    let mut ps : List ParamDecl := []
    let mut more := true
    while more do
      let ty ← parseType
      let nm? ← match (← peekTok).kind with
        | .ident s => let _ ← nextTok; pure (some s)
        | _ => pure none
      let defVal? ← if ← matchSym "=" then pure (some (← parseExpr)) else pure none
      ps := ps ++ [{ ty, name := nm?, defaultVal := defVal? }]
      more ← matchSym ","
    expectSym ")"
    pure ps

  private partial def parseMemberInitList : ParserM (List MemberInit) := do
    if !(← matchSym ":") then return []
    let mut inits : List MemberInit := []
    let mut more := true
    while more do
      let fld ← expectIdent
      let args ← parseArgList
      inits := inits ++ [{ fieldName := fld, args }]
      more ← matchSym ","
    pure inits

  private partial def parseEnumDecl : ParserM EnumClassDecl := do
    let isScoped ←
      if ← matchCppKw "class" then pure true
      else if ← matchKw "struct" then pure true
      else pure false
    let nm? ← match (← peekTok).kind with
      | .ident s => let _ ← nextTok; registerKnownType s; pure (some s)
      | _ => pure none
    let baseTy? ← if ← matchSym ":" then pure (some (← parseType)) else pure none
    if ← matchSym ";" then
      return { name := nm?, isScoped, baseTy := baseTy?, items := [] }
    expectSym "{"
    let mut items : List EnumItem := []
    let mut nextEnumVal : Int := 0
    while !(← matchSym "}") do
      let itemNm ← expectIdent
      let val? ← if ← matchSym "=" then pure (some (← parseExpr)) else pure none
      let curV ← match val? with
        | some ve =>
          let st ← get
          match evalEarlyConstInt st.earlyConsts st.earlyConstexprFns {} 512 ve with
          | .ok ev => pure ev
          | .error _ => pure nextEnumVal
        | none => pure nextEnumVal
      nextEnumVal := curV + 1
      modify fun st =>
        let c1 := if !isScoped then st.earlyConsts.insert itemNm curV else st.earlyConsts
        let c2 := match nm? with
          | some enm => c1.insert s!"{enm}::{itemNm}" curV
          | none => c1
        { st with earlyConsts := c2 }
      items := items ++ [{ name := itemNm, val := val? }]
      if !(← matchSym ",") then
        expectSym "}"
        break
    expectSym ";"
    pure { name := nm?, isScoped, baseTy := baseTy?, items }

  private partial def parseClassBody (clsName : String) (isClass isUnion : Bool)
      (baseClass : Option (Bool × List String) := none) : ParserM ClassDecl := do
    expectSym "{"
    let mut curAccess : Access := if isClass then .private_ else .public_
    let mut cd : ClassDecl := { name := clsName, isClass, isUnion, baseClass }
    while !(← matchSym "}") do
      let tok ← peekTok
      if tok.kind == .eof then failAt s!"unterminated class/struct '{clsName}'"
      if ← matchSym ";" then continue
      if ← matchCppKw "public" then expectSym ":"; curAccess := .public_; continue
      if ← matchCppKw "private" then expectSym ":"; curAccess := .private_; continue
      checkForbiddenKw tok
      -- Class-body `static_assert(cond, "msg");`
      if tok.kind == .kw "static_assert" || tok.kind == .kw "_Static_assert" then
        let _ ← nextTok
        let sa ← parseStaticAssertArgs
        cd := { cd with staticAsserts := cd.staticAsserts ++ [sa] }
        continue
      -- Class-body `using Alias = T;` or inheriting constructor `using Base::Base;`
      if ← matchCppKw "using" then
        if (← peekTok 1).kind == .sym "=" then
          let alias ← expectIdent
          expectSym "="
          let tgt ← parseType
          expectSym ";"
          registerKnownType alias
          registerKnownType s!"{clsName}::{alias}"
          cd := { cd with typeAliases := cd.typeAliases ++ [(alias, tgt)] }
        else
          let (isG, qpath) ← parseQualName
          expectSym ";"
          if qpath.length >= 2 && qpath.getLast! == qpath[qpath.length - 2]! then
            cd := { cd with inheritBaseCtors := cd.inheritBaseCtors ++ [(isG, qpath.dropLast)] }
          else
            failAt ("unsupported class-scope 'using' declaration " ++
              "(expected 'using Alias = T;' or 'using Base::Base;')")
        continue
      -- Class-body `typedef`
      if ← matchKw "typedef" then
        let tds ← parseTypedefDecl
        for td in tds do
          match td with
          | .typedefDecl anm _ => registerKnownType s!"{clsName}::{anm}"
          | .classDecl scd => registerKnownType s!"{clsName}::{scd.name}"
          | .enumDecl sed =>
            if let some enm := sed.name then registerKnownType s!"{clsName}::{enm}"
          | _ => pure ()
        cd := { cd with nestedDecls := cd.nestedDecls ++ tds }
        continue
      -- Nested `class Sub { ... };`
      if ← matchCppKw "class" then
        let ds ← parseClassOrStructDecl true false
        for nd in ds do
          if let .classDecl scd := nd then registerKnownType s!"{clsName}::{scd.name}"
        cd := { cd with nestedDecls := cd.nestedDecls ++ ds }
        continue
      -- Nested `struct Sub { ... };` or `union Sub { ... };`
      if tok.kind == .kw "struct" || tok.kind == .kw "union" then
        let isU := tok.kind == .kw "union"
        let isSubDef := ((← peekTok 1).kind matches .ident _) &&
          ((← peekTok 2).kind == .sym "{" || (← peekTok 2).kind == .sym ";" ||
           (!isU && (← peekTok 2).kind == .sym ":"))
        if isSubDef then
          if let some ds ← tryBacktrack (do let _ ← nextTok; parseClassOrStructDecl false isU) then
            for nd in ds do
              if let .classDecl scd := nd then registerKnownType s!"{clsName}::{scd.name}"
            cd := { cd with nestedDecls := cd.nestedDecls ++ ds }
            continue
      -- Nested `enum [class] E { ... };`
      if tok.kind == .kw "enum" then
        let isEnumDef := (← peekTok 1).kind == .cppKw "class" ||
          (← peekTok 1).kind == .kw "struct" ||
          (← peekTok 1).kind == .sym "{" ||
          (((← peekTok 1).kind matches .ident _) &&
            ((← peekTok 2).kind == .sym "{" || (← peekTok 2).kind == .sym ":" ||
             (← peekTok 2).kind == .sym ";"))
        if isEnumDef then
          let _ ← nextTok
          let ed ← parseEnumDecl
          if let some enm := ed.name then registerKnownType s!"{clsName}::{enm}"
          cd := { cd with nestedDecls := cd.nestedDecls ++ [.enumDecl ed] }
          continue
      -- Destructor `~Cls()`
      if (← peekTok).kind == .sym "~" ||
         ((← peekTok).kind == .kw "inline" && (← peekTok 1).kind == .sym "~") then
        let isInl ← matchKw "inline"
        expectSym "~"
        let dNm ← expectIdent
        if dNm != clsName then
          failAt s!"destructor '~{dNm}' does not match class '{clsName}'"
        expectSym "("; expectSym ")"
        if ← matchSym ";" then
          cd := {
            cd with
            dtor := some {
              className := clsName, body := none, access := curAccess, isInline := isInl
            }
          }
        else if ← matchSym "=" then
          if ← matchKw "default" then
            expectSym ";"
            cd := {
              cd with
              dtor := some {
                className := clsName, body := some [], access := curAccess
                isInline := true, isDefaulted := true
              }
            }
          else failAt "expected 'default' after '~Class() ='"
        else
          let body ← parseBlockStmts
          cd := {
            cd with
            dtor := some {
              className := clsName, body := some body, access := curAccess, isInline := true
            }
          }
        continue
      -- Member qualifiers
      let mut isStatic := false
      let mut isInline := false
      let mut isExplicit := false
      let mut isConstexpr := false
      while true do
        if ← matchKw "static" then isStatic := true
        else if ← matchKw "inline" then isInline := true
        else if ← matchKw "__inline__" then isInline := true
        else if ← matchCppKw "explicit" then isExplicit := true
        else if ← matchCppKw "constexpr" then isConstexpr := true
        else break
      checkForbiddenKw (← peekTok)
      -- `explicit operator bool() const`
      if (← peekTok).kind == .cppKw "operator" then
        let _ ← nextTok
        let op ← parseOverloadOp
        let params ← parseParams
        let isConst ← matchKw "const"
        let body? ← if ← matchSym ";" then pure none else pure (some (← parseBlockStmts))
        let op' := refineOpArity op true params.length
        cd := {
          cd with
          operators := cd.operators ++ [{
            op := op', retTy := QualType.plain .bool, params, body := body?
            access := curAccess, isConst, isStatic, isInline := isInline || isConstexpr, isExplicit
          }]
        }
        continue
      -- Constructor `Cls(params) [: inits] { ... }`
      if (← peekTok).kind == .ident clsName && (← peekTok 1).kind == .sym "(" then
        let _ ← nextTok
        let params ← parseParams
        let inits ← parseMemberInitList
        let newCtor ←
          if ← matchSym ";" then
            pure {
              className := clsName, params, inits, body := none
              access := curAccess, isExplicit, isInline := isInline || isConstexpr : CtorDecl
            }
          else if ← matchSym "=" then
            if ← matchKw "default" then
              expectSym ";"
              pure {
                className := clsName, params, inits, body := some []
                access := curAccess, isExplicit, isInline := true, isDefaulted := true
              }
            else if ← matchCppKw "delete" then
              expectSym ";"
              pure {
                className := clsName, params, inits, body := none
                access := curAccess, isExplicit, isDeleted := true
              }
            else failAt "expected 'default' or 'delete' after constructor '='"
          else
            let body ← parseBlockStmts
            pure {
              className := clsName, params, inits, body := some body
              access := curAccess, isExplicit, isInline := true
            }
        cd := { cd with ctors := cd.ctors ++ [newCtor] }
        continue
      -- Either member operator (including `operator=`), member method, `constexpr`, or data field
      let memberBase ← parseBaseQualType
      let memberTy ← parsePtrRefChain memberBase
      if ← matchCppKw "operator" then
        if ← matchSym "=" then
          let params ← parseParams
          let [param] := params
            | failAt s!"'{clsName}::operator=' expects exactly 1 parameter, got {params.length}"
          let newAop ←
            if ← matchSym ";" then
              pure {
                className := clsName, retTy := memberTy, param
                body := none, access := curAccess
                isInline := isInline || isConstexpr : AssignOpDecl
              }
            else if ← matchSym "=" then
              if ← matchKw "default" then
                expectSym ";"
                pure {
                  className := clsName, retTy := memberTy, param, body := some []
                  access := curAccess, isInline := true, isDefaulted := true
                }
              else if ← matchCppKw "delete" then
                expectSym ";"
                pure {
                  className := clsName, retTy := memberTy, param, body := none
                  access := curAccess, isDeleted := true
                }
              else failAt "expected 'default' or 'delete' after 'operator=(...) ='"
            else
              let body ← parseBlockStmts
              pure {
                className := clsName, retTy := memberTy, param, body := some body
                access := curAccess, isInline := true
              }
          cd := { cd with assignOps := cd.assignOps ++ [newAop] }
          continue
        let op ← parseOverloadOp
        let params ← parseParams
        let isConst ← matchKw "const"
        let body? ← if ← matchSym ";" then pure none else pure (some (← parseBlockStmts))
        let op' := refineOpArity op true params.length
        cd := {
          cd with
          operators := cd.operators ++ [{
            op := op', retTy := memberTy, params, body := body?
            access := curAccess, isConst, isStatic, isInline := isInline || isConstexpr, isExplicit
          }]
        }
        continue
      -- Anonymous nested struct/union or anonymous bitfield `: 0`
      if (← peekTok).kind == .sym ";" then
        let _ ← nextTok
        cd := {
          cd with fields := cd.fields ++ [{ name := none, ty := memberTy, access := curAccess }]
        }
        continue
      if ← matchSym ":" then
        let w ← evalParserConstNat (← parseExpr)
        expectSym ";"
        cd := {
          cd with
          fields := cd.fields ++ [{
            name := none, ty := memberTy, bitWidth := some w, access := curAccess
          }]
        }
        continue
      let nm ← expectIdent
      if (← peekTok).kind == .sym "(" then
        let params ← parseParams
        let isConst ← matchKw "const"
        checkForbiddenKw (← peekTok) (allowDelete := true)
        let mut isDel := false
        let body? ←
          if ← matchSym ";" then pure none
          else if ← matchSym "=" then
            if ← matchCppKw "delete" then
              expectSym ";"
              isDel := true
              pure none
            else failAt "expected 'delete' after method '='"
          else pure (some (← parseBlockStmts))
        if isConstexpr && isStatic then
          tryRecordEarlyConstexprFn nm params body?
          tryRecordEarlyConstexprFn s!"{clsName}::{nm}" params body?
        cd := {
          cd with
          methods := cd.methods ++ [{
            name := nm, retTy := memberTy, params, body := body?
            access := curAccess, isConst, isStatic
            isInline := isInline || isConstexpr, isConstexpr, isDeleted := isDel
          }]
        }
      else if isConstexpr then
        expectSym "="
        let init ← parseExpr
        expectSym ";"
        tryRecordEarlyConst nm init
        tryRecordEarlyConst s!"{clsName}::{nm}" init
        cd := {
          cd with
          consts := cd.consts ++ [{
            name := nm, ty := memberTy, init, access := curAccess, isStatic
          }]
        }
      else
        if isStatic then
          failAt (s!"non-constexpr static data member '{clsName}::{nm}' is unsupported in C++0 " ++
            "(use 'static constexpr' or pass explicit state via 'T&'/'T*')")
        let mut fty := memberTy
        let mut dims : List (Option Nat) := []
        while ← matchSym "[" do
          if ← matchSym "]" then dims := dims ++ [none]
          else
            let n ← evalParserConstNat (← parseExpr)
            expectSym "]"
            dims := dims ++ [some n]
        for d in dims.reverse do
          fty := QualType.plain (.array fty d)
        let bw? ← if ← matchSym ":" then
            pure (some (← evalParserConstNat (← parseExpr)))
          else pure none
        if ← matchSym "=" then
          let defE ← parseExpr
          cd := { cd with fieldDefaults := cd.fieldDefaults ++ [(nm, defE)] }
        cd := {
          cd with
          fields := cd.fields ++ [{
            name := some nm, ty := fty, bitWidth := bw?, access := curAccess
          }]
        }
        while ← matchSym "," do
          let mut fty2 ← parsePtrRefChain memberBase
          let nm2 ← expectIdent
          let mut dims2 : List (Option Nat) := []
          while ← matchSym "[" do
            if ← matchSym "]" then dims2 := dims2 ++ [none]
            else
              let n ← evalParserConstNat (← parseExpr)
              expectSym "]"
              dims2 := dims2 ++ [some n]
          for d in dims2.reverse do
            fty2 := QualType.plain (.array fty2 d)
          let bw2? ← if ← matchSym ":" then
              pure (some (← evalParserConstNat (← parseExpr)))
            else pure none
          cd := {
            cd with
            fields := cd.fields ++ [{
              name := some nm2, ty := fty2, bitWidth := bw2?, access := curAccess
            }]
          }
        expectSym ";"
    expectSym ";"
    pure cd

  private partial def parseClassOrStructDecl (isClass isUnion : Bool) : ParserM (List CppDecl) := do
    let clsName ← expectIdent
    registerKnownType clsName
    let mut baseCls? : Option (Bool × List String) := none
    if ← matchSym ":" then
      if isUnion then
        failAt s!"union '{clsName}' cannot inherit from a base class"
      let _ ← matchCppKw "public"
      if (← peekTok).kind == .cppKw "private" || (← peekTok).kind == .cppKw "protected" then
        failAt s!"only public single inheritance is supported in C++0 on '{clsName}'"
      checkForbiddenKw (← peekTok)
      let bp ← parseQualName
      if ← matchSym "," then
        failAt s!"multiple inheritance is unsupported in C++0 on '{clsName}'"
      baseCls? := some bp
    if ← matchSym ";" then
      if baseCls?.isSome then
        failAt s!"forward declaration of '{clsName}' cannot specify a base class"
      return [.classDecl { name := clsName, isClass, isUnion, isForwardDecl := true }]
    let cd ← parseClassBody clsName isClass isUnion baseCls?
    pure [.classDecl cd]

  private partial def parseTypedefDecl : ParserM (List CppDecl) := do
    if (← peekTok).kind == .kw "struct" || (← peekTok).kind == .kw "union" then
      let isUnion := (← peekTok).kind == .kw "union"
      let _ ← nextTok
      let tag? ← match (← peekTok).kind with
        | .ident s =>
          if (← peekTok 1).kind == .sym "{" then let _ ← nextTok; pure (some s)
          else pure none
        | _ => pure none
      if (← peekTok).kind == .sym "{" then
        let flds ← parseAnonFields isUnion
        let alias ← expectIdent
        expectSym ";"
        registerKnownType alias
        if let some tag := tag? then registerKnownType tag
        let sd : ClassDecl := {
          name := tag?.getD alias, isClass := false, isUnion, fields := flds
        }
        if tag?.isSome && tag? != some alias then
          pure [.classDecl sd, .typedefDecl alias (QualType.plain
            (if isUnion then .unionTag [tag?.get!] false else .structTag [tag?.get!] false))]
        else
          pure [.classDecl sd]
      else
        let (isG, path) ← parseQualName
        let base := QualType.plain (if isUnion then .unionTag path isG else .structTag path isG)
        let ty ← parsePtrRefChain base
        let alias ← expectIdent
        expectSym ";"
        registerKnownType alias
        pure [.typedefDecl alias ty]
    else if ← matchKw "enum" then
      let tag? ← match (← peekTok).kind with
        | .ident s =>
          if (← peekTok 1).kind == .sym "{" then let _ ← nextTok; pure (some s)
          else pure none
        | _ => pure none
      if (← peekTok).kind == .sym "{" then
        expectSym "{"
        let mut items : List EnumItem := []
        while !(← matchSym "}") do
          let itemNm ← expectIdent
          let val? ← if ← matchSym "=" then pure (some (← parseExpr)) else pure none
          items := items ++ [{ name := itemNm, val := val? }]
          if !(← matchSym ",") then expectSym "}"; break
        let alias ← expectIdent
        expectSym ";"
        registerKnownType alias
        pure [.enumDecl { name := tag?.orElse (fun () => some alias), isScoped := false, items }]
      else
        let (isG, path) ← parseQualName
        let alias ← expectIdent
        expectSym ";"
        registerKnownType alias
        pure [.typedefDecl alias (QualType.plain (.enumTag path isG))]
    else
      let ty ← parseType
      let alias ← expectIdent
      expectSym ";"
      registerKnownType alias
      pure [.typedefDecl alias ty]

  private partial def parseConstTableTail (isStatic isInline isConst : Bool)
      (elemTy : QualType) (name : String) : ParserM (List CppDecl) := do
    if isInline then failAt s!"unexpected 'inline' on array '{name}'"
    if !isConst && !elemTy.isConst then
      failAt s!"mutable global array '{name}' is unsupported in C++0; use 'static const'"
    let _ := isStatic
    expectSym "["
    let lenExpr? ← if ← matchSym "]" then pure none
      else let e ← parseExpr; expectSym "]"; pure (some e)
    expectSym "="
    let mut items : List CppExpr := []
    let mut strInit? : Option String := none
    if ← matchSym "{" then
      while !(← matchSym "}") do
        items := items ++ [← parseExpr]
        if !(← matchSym ",") then expectSym "}"; break
    else
      match (← peekTok).kind with
      | .strLit s => let _ ← nextTok; strInit? := some s
      | _ => failAt s!"expected initializer list or string literal for '{name}'"
    expectSym ";"
    pure [.constTable { elemTy, name, lenExpr := lenExpr?, init := items, strInit := strInit? }]

  private partial def parseFnOrOutOfLine (isExternC : Bool) : ParserM (List CppDecl) := do
    let mut isStatic := false
    let mut isInline := false
    let mut isExtern := false
    let mut isConstexpr := false
    while true do
      if ← matchKw "static" then isStatic := true
      else if ← matchKw "inline" then isInline := true
      else if ← matchKw "__inline__" then isInline := true
      else if ← matchKw "extern" then isExtern := true
      else if ← matchCppKw "constexpr" then isConstexpr := true
      else break
    checkForbiddenKw (← peekTok)
    if isConstexpr then
      if let some ceDecl ← tryBacktrack (do
          let ty ← parseType
          let nm ← expectIdent
          expectSym "="
          let init ← parseExpr
          expectSym ";"
          pure (nm, ty, init)) then
        let (nm, ty, init) := ceDecl
        tryRecordEarlyConst nm init
        return [.constexprDecl { name := nm, ty, init, isStatic }]
    -- Out-of-line destructor `Cls::~Cls() { ... }` or constructor `Cls::Cls(...)`
    let oolCtorDtor? ← tryBacktrack do
      let (_, qpath) ← parseQualName
      if ← matchSym "::" then
        if ← matchSym "~" then
          let dNm ← expectIdent
          expectSym "("; expectSym ")"
          let body ← parseBlockStmts
          pure (CppDecl.outOfLineDtor qpath
            { className := dNm, body := some body, isInline })
        else failAt "not out-of-line dtor"
      else if qpath.length >= 2 && qpath.getLast! == qpath[qpath.length - 2]! &&
              (← peekTok).kind == .sym "(" then
        let clsPath := qpath.dropLast
        let clsNm := qpath.getLast!
        let params ← parseParams
        let inits ← parseMemberInitList
        let body ← parseBlockStmts
        pure (CppDecl.outOfLineCtor clsPath
          { className := clsNm, params, inits, body := some body, isInline })
      else failAt "not out-of-line ctor/dtor"
    if let some d := oolCtorDtor? then
      return [d]
    -- Return type (including `(T0, T1)` multi-return)
    let retTy : QualType ←
      if (← peekTok).kind == .sym "(" then
        expectSym "("
        let t0 ← parseType
        let mut ts := [t0]
        while ← matchSym "," do
          ts := ts ++ [← parseType]
        expectSym ")"
        pure (QualType.plain (.tuple ts))
      else
        parseType
    -- Free operator `Ret operator@(Params) { ... }`
    if ← matchCppKw "operator" then
      let op ← parseOverloadOp
      let params ← parseParams
      let body? ← if ← matchSym ";" then pure none else pure (some (← parseBlockStmts))
      let op' := refineOpArity op false params.length
      return [.operatorDecl {
        op := op', retTy, params, body := body?
        isStatic := isStatic || isConstexpr, isInline := isInline || isConstexpr
      }]
    let (_, namePath) ← parseQualName
    -- Out-of-line member operator `Ret Cls::operator@(Params) [const] { ... }` or `operator=`
    if (← peekTok).kind == .sym "::" && (← peekTok 1).kind == .cppKw "operator" then
      let _ ← nextTok; let _ ← nextTok
      if ← matchSym "=" then
        let params ← parseParams
        let [param] := params
          | failAt "out-of-line 'operator=' expects exactly 1 parameter"
        let body ← parseBlockStmts
        let clsNm := namePath.getLastD ""
        return [.outOfLineAssignOp namePath {
          className := clsNm, retTy, param, body := some body, isInline := true
        }]
      let op ← parseOverloadOp
      let params ← parseParams
      let isConst ← matchKw "const"
      let body? ← if ← matchSym ";" then pure none else pure (some (← parseBlockStmts))
      let op' := refineOpArity op true params.length
      return [.operatorDecl {
        op := op', qualClass := some namePath, retTy, params, body := body?
        isConst, isStatic, isInline := isInline || isConstexpr
      }]
    let (qualClass?, fnName) :=
      if namePath.length == 1 then (none, namePath.head!)
      else (some namePath.dropLast, namePath.getLast!)
    if (← peekTok).kind == .sym "[" then
      if qualClass?.isSome then failAt "qualified array declaration is not supported"
      return ← parseConstTableTail isStatic (isInline && !isConstexpr)
        (retTy.isConst || isConstexpr) retTy fnName
    let nextK := (← peekTok).kind
    if nextK == .sym "=" || nextK == .sym ";" || nextK == .sym "," then
      failAt (s!"top-level mutable global variable '{fnName}' is unsupported in C++0 " ++
        "(use 'constexpr' for constants or pass explicit state pointer/ref)")
    let params ← parseParams
    let isConstMethod ← matchKw "const"
    checkForbiddenKw (← peekTok) (allowDelete := true)
    let pragmas := (← get).pendingPragmas
    modify fun st => { st with pendingPragmas := [] }
    let mut isDel := false
    let body? ←
      if ← matchSym ";" then pure none
      else if ← matchSym "=" then
        if ← matchCppKw "delete" then
          expectSym ";"
          isDel := true
          pure none
        else failAt "expected 'delete' after function '='"
      else pure (some (← parseBlockStmts))
    let _ := isExtern
    let effInline := isInline || (isConstexpr && !isExternC)
    let effStatic := isStatic || (isConstexpr && qualClass?.isNone && !isExternC)
    if isConstexpr && qualClass?.isNone then
      tryRecordEarlyConstexprFn fnName params body?
    pure [.fnDecl {
      name := fnName, qualClass := qualClass?, isStatic := effStatic, isInline := effInline
      isExternC, isConstMethod, isConstexpr, isDeleted := isDel
      retTy, params, body := body?, pragmas
    }]

  private partial def parseTopDecl (inExternC : Bool := false) : ParserM (List CppDecl) := do
    let tok ← peekTok
    checkForbiddenKw tok
    match tok.kind with
    | .sym ";" => let _ ← nextTok; pure []
    | .pragma p =>
      let _ ← nextTok
      modify fun st => { st with pendingPragmas := st.pendingPragmas ++ [p] }
      pure [.pragma p]
    | .kw "_Static_assert" | .kw "static_assert" =>
      let _ ← nextTok
      let (c, msg) ← parseStaticAssertArgs
      pure [.staticAssert c msg]
    | .cppKw "namespace" =>
      let _ ← nextTok
      let mut path : List String := []
      if (← peekTok).kind == .sym "{" then
        path := ["__anon_ns"]
      else
        let (_, ps) ← parseQualName
        path := ps
      expectSym "{"
      let mut inner : List CppDecl := []
      while !(← matchSym "}") do
        if (← peekTok).kind == .eof then
          failAt s!"unterminated namespace '{String.intercalate "::" path}'"
        inner := inner ++ (← parseTopDecl inExternC)
      pure [.namespaceDecl path inner]
    | .cppKw "using" => pure [.usingDecl (← parseUsingDecl)]
    | .kw "typedef" => let _ ← nextTok; parseTypedefDecl
    | .cppKw "class" =>
      let _ ← nextTok
      parseClassOrStructDecl true false
    | .kw "struct" =>
      let isDef := ((← peekTok 1).kind matches .ident _) &&
        ((← peekTok 2).kind == .sym "{" || (← peekTok 2).kind == .sym ";" ||
         (← peekTok 2).kind == .sym ":")
      if isDef then let _ ← nextTok; parseClassOrStructDecl false false
      else parseFnOrOutOfLine inExternC
    | .kw "union" =>
      let isDef := ((← peekTok 1).kind matches .ident _) &&
        ((← peekTok 2).kind == .sym "{" || (← peekTok 2).kind == .sym ";")
      if isDef then let _ ← nextTok; parseClassOrStructDecl false true
      else parseFnOrOutOfLine inExternC
    | .kw "enum" =>
      let isDef := (← peekTok 1).kind == .cppKw "class" ||
        (← peekTok 1).kind == .kw "struct" ||
        (← peekTok 1).kind == .sym "{" ||
        (((← peekTok 1).kind matches .ident _) &&
          ((← peekTok 2).kind == .sym "{" || (← peekTok 2).kind == .sym ":" ||
           (← peekTok 2).kind == .sym ";"))
      if isDef then
        let _ ← nextTok
        pure [.enumDecl (← parseEnumDecl)]
      else
        parseFnOrOutOfLine inExternC
    | .kw "extern" =>
      match (← peekTok 1).kind with
      | .strLit lang =>
        let _ ← nextTok; let _ ← nextTok
        if lang != "C" then
          failAt (s!"unsupported linkage specification 'extern \"{lang}\"'; " ++
            "only 'extern \"C\"' is supported")
        if ← matchSym "{" then
          let mut inner : List CppDecl := []
          while !(← matchSym "}") do
            if (← peekTok).kind == .eof then
              failAt "unterminated 'extern \"C\"' block"
            inner := inner ++ (← parseTopDecl true)
          pure [.externCDecl inner]
        else
          let ds ← parseTopDecl true
          pure [.externCDecl ds]
      | _ => parseFnOrOutOfLine inExternC
    | _ => parseFnOrOutOfLine inExternC
end

/-- Parse a C++0 source string (with optional header map) into a `CppUnit`. -/
def parseCpp0 (src : String) (headers : Std.HashMap String String := {}) :
    Except String CppUnit := do
  let toks ← lexCpp0 src headers
  let initSt : ParseState := { toks, knownTypes := defaultKnownTypes }
  let runAll : ParserM CppUnit := do
    let mut acc : List CppDecl := []
    while (← peekTok).kind != .eof do
      let ds ← parseTopDecl false
      acc := acc ++ ds
    pure { decls := acc }
  let (unit, _) ← runAll.run initSt
  pure unit

end LeanQbe.T.Frontend.C0.Cpp
