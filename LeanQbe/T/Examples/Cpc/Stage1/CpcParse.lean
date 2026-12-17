/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Script.Ast
public import LeanQbe.T.Examples.Cpc.Script.Parse
public import LeanQbe.T.Examples.Cpc.Stage1.HashCons
public import Std.Data.HashMap.Basic

/-!
# CPC Stage-1 Fail-Closed Command & Term Parser (`Cpc.Stage1.CpcParse`)

Single-pass command and term elaborator lowering cvc5 CPC proof scripts (and SMT-LIB 2.6
problem declarations/assertions) directly into `Stage1.DagArena`:
- Resolves `@t` `define` let-bindings and `(! t :named sym)` attributes by `TermId` sharing
  with zero AST unfolding.
- Supports `declare-sort` (arity 0), `declare-const` (including `(-> ...)` function sorts),
  `declare-fun`, `define`, `define-fun` (0-arity), `assert`, `assume`, `assume-push`,
  `step`, and `step-pop`.
- Rejects unknown commands (including `anchor`), unknown keywords, non-command atoms, and
  in-scope declarations fail-closed.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Stage1

/-! ## Canonical S-Expression Adapter over `Cpc.Script.Parse` -/

/-- Atomic S-expression leaf distinguishing bare symbols, `:keywords`, `|quoted|` symbols,
and `"..."` string literals. -/
public inductive Atom where
  | sym (s : String)
  | kw (name : String)
  | quoted (name : String)
  | str (chars : Array UInt32)
  deriving BEq, Repr, Inhabited

/-- Array-backed S-expression tree produced from `Cpc.Script.Parse.parseSExprsBytes`. -/
public inductive SExpr where
  | atom (a : Atom)
  | list (xs : Array SExpr)
  deriving BEq, Repr, Inhabited

namespace Atom

public def identName? : Atom → Option String
  | .sym s => some s
  | .quoted s => some s
  | .kw _ | .str _ => none

public def render : Atom → String
  | .sym s => s
  | .kw k => s!":{k}"
  | .quoted q => s!"|{q}|"
  | .str cs => s!"<string len={cs.size}>"

end Atom

namespace SExpr

public def asSym? : SExpr → Option String
  | .atom (.sym s) => some s
  | _ => none

public def asIdent? : SExpr → Option String
  | .atom a => a.identName?
  | _ => none

public def asKw? : SExpr → Option String
  | .atom (.kw k) => some k
  | _ => none

public def renderShort (fuel : Nat := 4) : SExpr → String
  | .atom a => a.render
  | .list xs =>
    match fuel with
    | 0 => "(...)"
    | fuel' + 1 => Id.run do
      let cap := min xs.size 8
      let mut parts : Array String := Array.emptyWithCapacity (cap + 1)
      for i in [0:cap] do
        parts := parts.push (renderShort fuel' xs[i]!)
      if xs.size > cap then
        parts := parts.push "..."
      return "(" ++ String.intercalate " " parts.toList ++ ")"

public instance : ToString SExpr := ⟨renderShort 4⟩

end SExpr

private def hexDigitVal? (b : UInt8) : Option Nat :=
  if 0x30 ≤ b && b ≤ 0x39 then some (b.toNat - 0x30)
  else if 0x41 ≤ b && b ≤ 0x46 then some (b.toNat - 0x41 + 10)
  else if 0x61 ≤ b && b ≤ 0x66 then some (b.toNat - 0x61 + 10)
  else none

/-- Decode SMT-LIB 2.6 string escape sequences (`\uXXXX` and `\u{...}`) into Unicode scalar
values `< 0x30000`. -/
private def decodeSmtStringCps (s : String) : Except String (Array UInt32) := do
  let bs := s.toUTF8
  let n := bs.size
  let mut i : Nat := 0
  let mut out : Array UInt32 := #[]
  while i < n do
    let b := bs[i]!
    if b == 0x5C && i + 1 < n && bs[i + 1]! == 0x75 then
      if i + 2 < n && bs[i + 2]! == 0x7B then
        let mut j := i + 3
        let mut v : Nat := 0
        let mut digits : Nat := 0
        while j < n && bs[j]! != 0x7D do
          let some d := hexDigitVal? bs[j]! | throw "invalid hex digit in \\u{...} escape"
          v := v * 16 + d
          digits := digits + 1
          j := j + 1
        if j < n && bs[j]! == 0x7D && 1 ≤ digits && digits ≤ 5 && v < 0x30000 then
          out := out.push v.toUInt32
          i := j + 1
        else
          throw "invalid \\u{...} escape in string literal"
      else if i + 5 < n then
        let some d0 := hexDigitVal? bs[i + 2]! | do out := out.push 0x5C; i := i + 1; continue
        let some d1 := hexDigitVal? bs[i + 3]! | do out := out.push 0x5C; i := i + 1; continue
        let some d2 := hexDigitVal? bs[i + 4]! | do out := out.push 0x5C; i := i + 1; continue
        let some d3 := hexDigitVal? bs[i + 5]! | do out := out.push 0x5C; i := i + 1; continue
        let v := d0 * 4096 + d1 * 256 + d2 * 16 + d3
        out := out.push v.toUInt32
        i := i + 6
      else
        out := out.push 0x5C
        i := i + 1
    else if b < 0x80 then
      out := out.push b.toUInt32
      i := i + 1
    else
      -- Decode multi-byte UTF-8 via String char boundary
      let rest := String.fromUTF8? (bs.extract i n)
      match rest with
      | some rs =>
        for ch in rs.toList do
          if ch.toNat ≥ 0x30000 then
            throw s!"string code point out of SMT-LIB range: {ch.toNat}"
          out := out.push ch.toNat.toUInt32
        i := n
      | none => throw "invalid UTF-8 in string literal"
  return out

/-- Convert a `Cpc.Script.SExpr` into a Stage-1 `SExpr` iteratively (`O(1)` C stack). -/
private partial def ofScriptSExpr (root : Script.SExpr) : Except String SExpr := do
  match root with
  | .atom v true => return .atom (.quoted v)
  | .atom v false =>
    if v == ":" then throw "empty keyword ':'"
    else if v.startsWith ":" then return .atom (.kw (v.drop 1).toString)
    else return .atom (.sym v)
  | .str s => return .atom (.str (← decodeSmtStringCps s))
  | .list xs =>
    let mut stack : Array (List Script.SExpr × Array SExpr) := #[(xs, #[])]
    while !stack.isEmpty do
      let idx := stack.size - 1
      let (rem, acc) := stack[idx]!
      match rem with
      | [] =>
        let completed := SExpr.list acc
        stack := stack.pop
        if stack.isEmpty then
          return completed
        else
          let pIdx := stack.size - 1
          let (pRem, pAcc) := stack[pIdx]!
          stack := stack.set! pIdx (pRem, pAcc.push completed)
      | head :: tail =>
        stack := stack.set! idx (tail, acc)
        match head with
        | .atom v true =>
          stack := stack.set! idx (tail, acc.push (.atom (.quoted v)))
        | .atom v false =>
          if v == ":" then throw "empty keyword ':'"
          else if v.startsWith ":" then
            stack := stack.set! idx (tail, acc.push (.atom (.kw (v.drop 1).toString)))
          else
            stack := stack.set! idx (tail, acc.push (.atom (.sym v)))
        | .str s =>
          stack := stack.set! idx (tail, acc.push (.atom (.str (← decodeSmtStringCps s))))
        | .list sub =>
          stack := stack.push (sub, #[])
    throw "internal S-expression conversion underflow"

/-- Value bound to a `@t` `define` name: either an interned `TermId` or an Eunoia `(@list ...)`
argument vector. -/
public inductive DefEntry where
  | term (tid : UInt32)
  | termList (tids : Array UInt32)
  deriving BEq, Repr, Inhabited

/-- Elaborated element of a step's `:args (...)` list. -/
public inductive ArgItem where
  | term (tid : UInt32)
  | termList (tids : Array UInt32)
  | emptyBv
  deriving BEq, Repr, Inhabited

/-- Parsed proof command sequence feeding `Stage1.Lower`. -/
public inductive ParsedCmd where
  | assume (hypName? : Option String) (formula : UInt32)
  | assumePush (hypName : String) (formula : UInt32)
  | step (isPop : Bool) (hypName : String) (concl? : Option UInt32)
      (ruleName : String) (premises : Array String) (args : Array ArgItem)
  deriving BEq, Repr, Inhabited

/-- Output of `Stage1.CpcParse`: populated `DagArena` plus ordered proof commands. -/
public structure ParsedScript where
  arena : DagArena := {}
  cmds : Array ParsedCmd := #[]
  nCommands : Nat := 0
  deriving Inhabited

/-- Mutable parser state threaded across top-level commands. -/
public structure ParseState where
  arena : DagArena := {}
  usortMap : Std.HashMap String UInt32 := {}
  nextUsortOrd : UInt32 := 0
  symMap : Std.HashMap String UInt32 := {}
  varSymMap : Std.HashMap (String × UInt32) UInt32 := {}
  defEnv : Std.HashMap String DefEntry := {}
  scopeDepth : Nat := 0
  cmds : Array ParsedCmd := #[]
  nCommands : Nat := 0
  deriving Inhabited

/-! ## Fast `O(|s|)` Byte-Level Literal Parsers (Zero `String.Slice` / `toList`) -/

private def parseDigitsSlice? (bs : ByteArray) (start stop : Nat) : Option Nat := Id.run do
  if start ≥ stop || stop > bs.size then
    return none
  let mut acc : Nat := 0
  for i in [start:stop] do
    let b := bs[i]!
    if 0x30 ≤ b && b ≤ 0x39 then
      acc := acc * 10 + (b.toNat - 0x30)
    else
      return none
  return some acc

/-- Parse a non-negative decimal integer string. -/
public def parseNatAtom? (s : String) : Option Nat :=
  let bs := s.toUTF8
  parseDigitsSlice? bs 0 bs.size

/-- Parse a signed decimal integer string (`123` or `-123`). -/
public def parseSignedIntAtom? (s : String) : Option Int :=
  let bs := s.toUTF8
  if bs.isEmpty then
    none
  else if bs[0]! == 0x2D then
    match parseDigitsSlice? bs 1 bs.size with
    | some n => some (-(Int.ofNat n))
    | none => none
  else
    (parseDigitsSlice? bs 0 bs.size).map Int.ofNat

/-- Parse a signed rational literal `p/q` or `-p/q` (`q > 0`), returning `(isNeg, |p|, q)`. -/
public def parseRationalAtom? (s : String) : Option (Bool × Nat × Nat) := Id.run do
  let bs := s.toUTF8
  let n := bs.size
  if n < 3 then
    return none
  let mut slashIdx? : Option Nat := none
  for i in [0:n] do
    if bs[i]! == 0x2F then
      if slashIdx?.isSome then
        return none
      slashIdx? := some i
  let some slash := slashIdx? | return none
  let (isNeg, numStart) :=
    if bs[0]! == 0x2D then (true, 1) else (false, 0)
  let some p := parseDigitsSlice? bs numStart slash | return none
  let some q := parseDigitsSlice? bs (slash + 1) n | return none
  if q == 0 then
    return none
  return some (isNeg, p, q)

/-- Parse a binary `#b[01]+` or hexadecimal `#x[0-9a-fA-F]+` BitVec literal into `(width, val)`. -/
public def parseBvLitAtom? (s : String) : Option (Nat × Nat) := Id.run do
  let bs := s.toUTF8
  let n := bs.size
  if n < 3 || bs[0]! != 0x23 then
    return none
  let tag := bs[1]!
  if tag == 0x62 then
    let mut val : Nat := 0
    for i in [2:n] do
      let b := bs[i]!
      if b == 0x30 then
        val := val <<< 1
      else if b == 0x31 then
        val := (val <<< 1) + 1
      else
        return none
    return some (n - 2, val)
  else if tag == 0x78 then
    let mut val : Nat := 0
    for i in [2:n] do
      let b := bs[i]!
      let dOpt : Option Nat :=
        if 0x30 ≤ b && b ≤ 0x39 then some (b.toNat - 0x30)
        else if 0x61 ≤ b && b ≤ 0x66 then some (b.toNat - 0x61 + 10)
        else if 0x41 ≤ b && b ≤ 0x46 then some (b.toNat - 0x41 + 10)
        else none
      let some d := dOpt | return none
      val := (val <<< 4) + d
    return some ((n - 2) * 4, val)
  else
    return none

/-! ## Sort Elaboration -/

/-- Elaborate a ground SMT-LIB / CPC sort expression into `(ParseState, SortId)`. -/
public partial def elabSort (st : ParseState) (e : SExpr) :
    Except String (ParseState × UInt32) := do
  match e with
  | .atom a =>
    let some name := a.identName?
      | throw s!"expected sort identifier, got {e}"
    if name == "Bool" then
      let (arena, sid) := st.arena.internSort .bool
      return ({ st with arena }, sid)
    else if name == "Int" then
      let (arena, sid) := st.arena.internSort .int
      return ({ st with arena }, sid)
    else if name == "Real" then
      let (arena, sid) := st.arena.internSort .real
      return ({ st with arena }, sid)
    else if name == "Char" then
      let (arena, sid) := st.arena.internSort .char
      return ({ st with arena }, sid)
    else if name == "String" then
      let (arena, charSid) := st.arena.internSort .char
      let (arena, sid) := arena.internSort (.seq charSid)
      return ({ st with arena }, sid)
    else if name == "RegLan" then
      let (arena, sid) := st.arena.internSort .reglan
      return ({ st with arena }, sid)
    else if let some sid := st.usortMap[name]? then
      return (st, sid)
    else
      throw s!"unsupported or undeclared sort '{name}'"
  | .list xs =>
    if xs.size == 3 && xs[0]!.asSym? == some "_" && xs[1]!.asSym? == some "BitVec" then
      let some wStr := xs[2]!.asSym? | throw s!"expected BitVec width numeral in {e}"
      let some w := parseNatAtom? wStr | throw s!"expected BitVec width numeral, got '{wStr}'"
      if w == 0 || w > maxBvWidth then
        throw s!"BitVec sort width out of range [1, {maxBvWidth}]: {w}"
      let (arena, sid) := st.arena.internSort (.bv w.toUInt32)
      return ({ st with arena }, sid)
    else if xs.size == 3 && xs[0]!.asSym? == some "Array" then
      let (st, idxSid) ← elabSort st xs[1]!
      let (st, elemSid) ← elabSort st xs[2]!
      let (arena, sid) := st.arena.internSort (.array idxSid elemSid)
      return ({ st with arena }, sid)
    else if xs.size == 2 && xs[0]!.asSym? == some "Seq" then
      let (st, elemSid) ← elabSort st xs[1]!
      let (arena, sid) := st.arena.internSort (.seq elemSid)
      return ({ st with arena }, sid)
    else
      throw s!"unsupported compound sort {e}"

/-- Elaborate a `declare-const` sort, which in CPC may be a first-order function sort
`(-> S_1 ... S_k R)`. Rejects higher-order argument sorts fail-closed. -/
private def elabConstOrArrowSort (st : ParseState) (e : SExpr) :
    Except String (ParseState × Array UInt32 × UInt32) := do
  match e with
  | .list xs =>
    if xs.size ≥ 3 && xs[0]!.asSym? == some "->" then
      let mut cur := st
      let mut argSids : Array UInt32 := Array.emptyWithCapacity (xs.size - 2)
      for i in [1:xs.size - 1] do
        let (cur', sid) ← elabSort cur xs[i]!
        cur := cur'
        argSids := argSids.push sid
      let (cur', resSid) ← elabSort cur xs[xs.size - 1]!
      return (cur', argSids, resSid)
    else
      let (st, resSid) ← elabSort st e
      return (st, #[], resSid)
  | _ =>
    let (st, resSid) ← elabSort st e
    return (st, #[], resSid)

/-! ## Term Elaboration -/

private def lookupLocal? (locals : List (String × UInt32)) (name : String) : Option UInt32 :=
  match locals.find? (fun p => p.1 == name) with
  | some (_, tid) => some tid
  | none => none

private def internVarSymNode (st : ParseState) (vname : String) (sortSid : UInt32) :
    Except String (ParseState × UInt32) := do
  let key := (vname, sortSid)
  let (st, symId) :=
    match st.varSymMap[key]? with
    | some sid => (st, sid)
    | none =>
      let (arena, sid) := st.arena.addSym
        { name := vname
          kind := Stage1Wire.symKindVar
          argSorts := #[]
          resSort := sortSid
          inProbDecl := false }
      ({ st with arena, varSymMap := st.varSymMap.insert key sid }, sid)
  let (arena, tid) ← st.arena.internSymRef symId
  return ({ st with arena }, tid)

private def foldLeftBinOp (st : ParseState) (op : NodeOp) (args : Array UInt32) :
    Except String (ParseState × UInt32) := do
  let mut arena := st.arena
  let mut acc := args[0]!
  for i in [1:args.size] do
    let (arena', next) ← arena.internOp op #[acc, args[i]!]
    arena := arena'
    acc := next
  return ({ st with arena }, acc)

private def foldRightBinOp (st : ParseState) (op : NodeOp) (args : Array UInt32) :
    Except String (ParseState × UInt32) := do
  let mut arena := st.arena
  let mut i := args.size - 1
  let mut acc := args[i]!
  while i > 0 do
    i := i - 1
    let (arena', next) ← arena.internOp op #[args[i]!, acc]
    arena := arena'
    acc := next
  return ({ st with arena }, acc)

private def parseBvDecSuffix? (s : String) : Option Nat :=
  let bs := s.toUTF8
  if bs.size > 2 && bs[0]! == 0x62 && bs[1]! == 0x76 then
    parseDigitsSlice? bs 2 bs.size
  else
    none

private def simpleOpMap : Std.HashMap String NodeOp :=
  Std.HashMap.ofList
    [ ("not", .not), ("xor", .xor), ("distinct", .distinct), ("ite", .ite)
    , ("abs", .abs), ("<", .lt), ("<=", .le), (">", .gt), (">=", .ge)
    , ("to_real", .toReal), ("to_int", .toInt), ("is_int", .isInt)
    , ("int.pow2", .intPow2), ("int.log2", .intLog2), ("int.ispow2", .intIsPow2)
    , ("@int_div_by_zero", .intDivByZero), ("@mod_by_zero", .intModByZero)
    , ("@bvsize", .bvSize), ("bvnot", .bvNot), ("bvneg", .bvNeg), ("bvnego", .bvNego)
    , ("bvnand", .bvNand), ("bvnor", .bvNor), ("bvxnor", .bvXnor), ("bvsub", .bvSub)
    , ("bvudiv", .bvUdiv), ("bvurem", .bvUrem), ("bvsdiv", .bvSdiv)
    , ("bvsrem", .bvSrem), ("bvsmod", .bvSmod)
    , ("bvshl", .bvShl), ("bvlshr", .bvLshr), ("bvashr", .bvAshr)
    , ("bvcomp", .bvComp), ("bvite", .bvIte)
    , ("bvult", .bvUlt), ("bvule", .bvUle), ("bvugt", .bvUgt), ("bvuge", .bvUge)
    , ("bvslt", .bvSlt), ("bvsle", .bvSle), ("bvsgt", .bvSgt), ("bvsge", .bvSge)
    , ("bvuaddo", .bvUaddo), ("bvsaddo", .bvSaddo)
    , ("bvusubo", .bvUsubo), ("bvssubo", .bvSsubo)
    , ("bvumulo", .bvUmulo), ("bvsmulo", .bvSmulo), ("bvsdivo", .bvSdivo)
    , ("ubv_to_int", .ubvToInt), ("bv2nat", .ubvToInt), ("sbv_to_int", .sbvToInt)
    , ("select", .select), ("store", .store), ("@array_deq_diff", .arrayDeqDiff)
    , ("seq.unit", .seqUnit), ("str.len", .seqLen), ("seq.len", .seqLen)
    , ("str.rev", .seqRev), ("seq.rev", .seqRev)
    , ("str.at", .seqAt), ("seq.at", .seqAt), ("seq.nth", .seqNth)
    , ("str.substr", .seqExtract), ("seq.extract", .seqExtract)
    , ("str.replace", .seqReplace), ("seq.replace", .seqReplace)
    , ("str.replace_all", .seqReplaceAll), ("seq.replace_all", .seqReplaceAll)
    , ("str.indexof", .seqIndexof), ("seq.indexof", .seqIndexof)
    , ("str.contains", .seqContains), ("seq.contains", .seqContains)
    , ("str.prefixof", .seqPrefixOf), ("seq.prefixof", .seqPrefixOf)
    , ("str.suffixof", .seqSuffixOf), ("seq.suffixof", .seqSuffixOf)
    , ("seq.update", .seqUpdate), ("str.<", .strLt), ("str.<=", .strLe)
    , ("str.to_code", .strToCode), ("str.from_code", .strFromCode)
    , ("str.to_int", .strToInt), ("str.from_int", .strFromInt)
    , ("str.is_digit", .strIsDigit)
    , ("str.to_lower", .strToLower), ("str.to_upper", .strToUpper)
    , ("@purify", .purify) ]

private def monoidBvSeqOp? : String → Option (NodeOp × Bool)
  | "bvand" => some (.bvAnd, true)
  | "bvor" => some (.bvOr, true)
  | "bvxor" => some (.bvXor, true)
  | "bvadd" => some (.bvAdd, true)
  | "bvmul" => some (.bvMul, true)
  | "concat" => some (.bvConcat, true)
  | "str.++" | "seq.++" => some (.seqConcat, false)
  | _ => none

private def indexedOpInfo? : String → Option (NodeOp × Nat)
  | "extract" => some (.bvExtract, 2)
  | "zero_extend" => some (.bvZeroExt, 1)
  | "sign_extend" => some (.bvSignExt, 1)
  | "repeat" => some (.bvRepeat, 1)
  | "rotate_left" => some (.bvRotateLeft, 1)
  | "rotate_right" => some (.bvRotateRight, 1)
  | "int_to_bv" | "int2bv" => some (.intToBv, 1)
  | "divisible" => some (.intDivisible, 1)
  | _ => none

private def internNatIndices (st : ParseState) (es : Array SExpr) (start count : Nat)
    (opName : String) : Except String (ParseState × Array UInt32) := do
  let mut cur := st
  let mut out : Array UInt32 := Array.emptyWithCapacity count
  for i in [0:count] do
    let e := es[start + i]!
    let some s := e.asSym? | throw s!"'{opName}' index must be a numeral literal, got {e}"
    let some n := parseNatAtom? s
      | throw s!"'{opName}' index must be a non-negative numeral, got '{s}'"
    let (arena, tid) := cur.arena.internIntLit (Int.ofNat n)
    cur := { cur with arena }
    out := out.push tid
  return (cur, out)

private def elabAtomTerm (st : ParseState) (locals : List (String × UInt32)) (a : Atom) :
    Except String (ParseState × UInt32) := do
  match a with
  | .str chars =>
    let (arena, tid) := st.arena.internStrLit chars
    return ({ st with arena }, tid)
  | .kw k =>
    throw s!"unexpected keyword ':{k}' in term position"
  | .quoted name =>
    if let some tid := lookupLocal? locals name then
      return (st, tid)
    else if let some entry := st.defEnv[name]? then
      match entry with
      | .term tid => return (st, tid)
      | .termList _ => throw s!"defined @list '{name}' cannot be used as an SMT-LIB term"
    else if let some symId := st.symMap[name]? then
      let (arena, tid) ← st.arena.internSymRef symId
      return ({ st with arena }, tid)
    else
      throw s!"unknown quoted symbol '|{name}|'"
  | .sym s =>
    if let some tid := lookupLocal? locals s then
      return (st, tid)
    else if let some entry := st.defEnv[s]? then
      match entry with
      | .term tid => return (st, tid)
      | .termList _ => throw s!"defined @list '{s}' cannot be used as an SMT-LIB term"
    else if s == "true" then
      let (arena, tid) := st.arena.internBoolLit true
      return ({ st with arena }, tid)
    else if s == "false" then
      let (arena, tid) := st.arena.internBoolLit false
      return ({ st with arena }, tid)
    else if s == "seq.empty" then
      let (arena, tid) ← st.arena.internOp .seqEmpty #[]
      return ({ st with arena }, tid)
    else if let some (w, val) := parseBvLitAtom? s then
      let (arena, tid) ← st.arena.internBvLit w val
      return ({ st with arena }, tid)
    else if let some z := parseSignedIntAtom? s then
      let (arena, tid) := st.arena.internIntLit z
      return ({ st with arena }, tid)
    else if let some (isNeg, p, q) := parseRationalAtom? s then
      let (arena, tid) ← st.arena.internRatLit isNeg p q
      return ({ st with arena }, tid)
    else if let some symId := st.symMap[s]? then
      let (arena, tid) ← st.arena.internSymRef symId
      return ({ st with arena }, tid)
    else
      throw s!"unknown symbol '{s}'"

/-- Elaborate an SMT-LIB / CPC term S-expression into `(ParseState, TermId)`. -/
public partial def elabTerm (st : ParseState) (locals : List (String × UInt32)) (e : SExpr) :
    Except String (ParseState × UInt32) := do
  match e with
  | .atom a => elabAtomTerm st locals a
  | .list xs =>
    if xs.isEmpty then
      throw "empty '()' is not a valid term"
    match xs[0]! with
    | .list headXs =>
      elabCompoundHeadApp st locals headXs xs
    | .atom ha =>
      let some head := ha.identName?
        | throw s!"malformed application head in {e}"
      elabNamedHeadApp st locals head xs
where
  elabArgsSlice (st : ParseState) (locals : List (String × UInt32))
      (xs : Array SExpr) (start : Nat) : Except String (ParseState × Array UInt32) := do
    let mut cur := st
    let mut out : Array UInt32 := Array.emptyWithCapacity (xs.size - start)
    for i in [start:xs.size] do
      let (cur', tid) ← elabTerm cur locals xs[i]!
      cur := cur'
      out := out.push tid
    return (cur, out)

  elabCompoundHeadApp (st : ParseState) (locals : List (String × UInt32))
      (headXs xs : Array SExpr) : Except String (ParseState × UInt32) := do
    -- `((_ op i1 ... ik) a1 ... am)` or `((as const (Array I E)) v)`
    if headXs.size ≥ 2 && headXs[0]!.asSym? == some "_" then
      let some opName := headXs[1]!.asSym?
        | throw s!"malformed indexed identifier {SExpr.list headXs}"
      let some (op, nIdx) := indexedOpInfo? opName
        | throw s!"unsupported indexed operator '(_ {opName} ...)'"
      if headXs.size != 2 + nIdx || xs.size != 2 then
        throw s!"arity mismatch for indexed operator '(_ {opName} ...)'"
      let (st, idxTids) ← internNatIndices st headXs 2 nIdx opName
      let (st, argTid) ← elabTerm st locals xs[1]!
      let (arena, tid) ← st.arena.internOp op (idxTids.push argTid)
      return ({ st with arena }, tid)
    else if headXs.size == 3 && headXs[0]!.asSym? == some "as" &&
        headXs[1]!.asSym? == some "const" && xs.size == 2 then
      let (st, arrSid) ← elabSort st headXs[2]!
      let (st, valTid) ← elabTerm st locals xs[1]!
      let (arena, tid) ← st.arena.internOp .arrayConst #[valTid] (some arrSid)
      return ({ st with arena }, tid)
    else
      throw s!"unsupported compound operator head {SExpr.list headXs}"

  elabBinderTerm (st : ParseState) (locals : List (String × UInt32))
      (op : NodeOp) (xs : Array SExpr) : Except String (ParseState × UInt32) := do
    if xs.size != 3 then
      throw s!"binder expects variable list and body, got {SExpr.list xs}"
    let bvarsExpr := xs[1]!
    let bodyExpr := xs[2]!
    -- Form 1 (CPC): `(forall (@list v1 ... vk) body)` or `(forall @tList body)`
    if let some defName := bvarsExpr.asIdent? then
      let some (.termList varTids) := st.defEnv[defName]?
        | throw s!"binder variable list '{defName}' is not a defined (@list ...)"
      if varTids.isEmpty then throw "binder variable list cannot be empty"
      let (st, bodyTid) ← elabTerm st locals bodyExpr
      let (arena, tid) ← st.arena.internOp op (varTids.push bodyTid)
      return ({ st with arena }, tid)
    match bvarsExpr with
    | .list items =>
      if items.isEmpty then
        throw "binder variable list cannot be empty"
      if items[0]!.asSym? == some "@list" then
        if items.size < 2 then throw "binder (@list ...) cannot be empty"
        let (st, varTids) ← elabArgsSlice st locals items 1
        let (st, bodyTid) ← elabTerm st locals bodyExpr
        let (arena, tid) ← st.arena.internOp op (varTids.push bodyTid)
        return ({ st with arena }, tid)
      else
        -- Form 2 (SMT-LIB 2.6): `(forall ((x1 S1) ... (xk Sk)) body)`
        let mut cur := st
        let mut varTids : Array UInt32 := Array.emptyWithCapacity items.size
        let mut newBindings : List (String × UInt32) := []
        for item in items do
          match item with
          | .list pair =>
            if pair.size != 2 then throw s!"malformed binder declaration {item}"
            let some vname := pair[0]!.asIdent?
              | throw s!"expected variable name in binder {item}"
            let (cur', sid) ← elabSort cur pair[1]!
            let (cur'', vtid) ← internVarSymNode cur' vname sid
            cur := cur''
            varTids := varTids.push vtid
            newBindings := (vname, vtid) :: newBindings
          | _ => throw s!"malformed binder declaration {item}"
        let (cur', bodyTid) ← elabTerm cur (newBindings ++ locals) bodyExpr
        let (arena, tid) ← cur'.arena.internOp op (varTids.push bodyTid)
        return ({ cur' with arena }, tid)
    | _ => throw s!"malformed binder variable list {bvarsExpr}"

  elabNamedHeadApp (st : ParseState) (locals : List (String × UInt32))
      (head : String) (xs : Array SExpr) : Except String (ParseState × UInt32) := do
    let nArgs := xs.size - 1
    if head == "_" then
      -- `(_ bvN w)` or `(_ char #xXXXX)`
      if xs.size == 3 then
        if let some bvSym := xs[1]!.asSym? then
          if bvSym == "char" then
            let some hexSym := xs[2]!.asSym? | throw "invalid (_ char ...) literal"
            let some (bits, cp) := parseBvLitAtom? hexSym | throw "invalid (_ char #x...) literal"
            if bits == 0 || bits > 20 then throw "(_ char #x...) width out of range"
            let (arena, tid) ← st.arena.internCharLit cp.toUInt32
            return ({ st with arena }, tid)
          else if let some val := parseBvDecSuffix? bvSym then
            let some wSym := xs[2]!.asSym? | throw "invalid (_ bvN w) width"
            let some w := parseNatAtom? wSym | throw "invalid (_ bvN w) width"
            if w == 0 || w > maxBvWidth then throw s!"(_ bv{val} {w}) width out of range"
            let masked := val % (1 <<< w)
            let (arena, tid) ← st.arena.internBvLit w masked
            return ({ st with arena }, tid)
      throw s!"unsupported indexed term {SExpr.list xs}"
    else if head == "as" then
      if xs.size == 3 && xs[1]!.asSym? == some "seq.empty" then
        let (st, seqSid) ← elabSort st xs[2]!
        let (arena, tid) ← st.arena.internOp .seqEmpty #[] (some seqSid)
        return ({ st with arena }, tid)
      throw s!"unsupported '(as ...)' term {SExpr.list xs}"
    else if head == "@var" then
      if xs.size != 3 then throw "'@var' expects (name, sort)"
      let vname ← match xs[1]! with
        | .atom (.str cps) =>
          let chars := cps.toList.map fun cp => Char.ofNat cp.toNat
          pure (String.ofList chars)
        | e =>
          match e.asIdent? with
          | some s => pure s
          | none => throw s!"'@var' expects string or symbol name, got {e}"
      let (st, sid) ← elabSort st xs[2]!
      internVarSymNode st vname sid
    else if head == "@bv" then
      if xs.size != 3 then throw "'@bv' expects (val, width)"
      let (st, valTid) ← elabTerm st locals xs[1]!
      let (st, idxTids) ← internNatIndices st xs 2 1 "@bv"
      let (arena, tid) ← st.arena.internOp .atBv #[valTid, idxTids[0]!]
      return ({ st with arena }, tid)
    else if head == "forall" then
      elabBinderTerm st locals .forallB xs
    else if head == "exists" then
      elabBinderTerm st locals .existsB xs
    else if head == "lambda" then
      elabBinderTerm st locals .lambdaB xs
    else if head == "let" then
      if xs.size != 3 then throw "'let' expects bindings and body"
      let .list binds := xs[1]! | throw "'let' bindings must be a list"
      if binds.isEmpty then throw "'let' bindings cannot be empty"
      let mut cur := st
      let mut newLocals : List (String × UInt32) := []
      for b in binds do
        let .list pair := b | throw s!"malformed 'let' binding {b}"
        if pair.size != 2 then throw s!"malformed 'let' binding {b}"
        let some vname := pair[0]!.asIdent? | throw s!"expected variable name in {b}"
        let (cur', vtid) ← elabTerm cur locals pair[1]!
        cur := cur'
        newLocals := (vname, vtid) :: newLocals
      elabTerm cur (newLocals ++ locals) xs[2]!
    else if head == "!" then
      if xs.size < 2 then throw "malformed '(! ...)' annotation"
      let (st, bodyTid) ← elabTerm st locals xs[1]!
      let mut cur := st
      let mut i := 2
      while i < xs.size do
        let some kw := xs[i]!.asKw?
          | throw s!"expected attribute keyword in '(! ...)', got {xs[i]!}"
        if i + 1 ≥ xs.size then
          throw s!"attribute ':{kw}' missing value in '(! ...)'"
        if kw == "named" then
          let some nm := xs[i + 1]!.asIdent?
            | throw "':named' expects an identifier"
          cur := { cur with defEnv := cur.defEnv.insert nm (.term bodyTid) }
        i := i + 2
      return (cur, bodyTid)
    else if head == "seq.empty" && nArgs == 0 then
      let (arena, tid) ← st.arena.internOp .seqEmpty #[]
      return ({ st with arena }, tid)
    else if head == "and" then
      if nArgs == 0 then
        let (arena, tid) := st.arena.internBoolLit true
        return ({ st with arena }, tid)
      let (st, args) ← elabArgsSlice st locals xs 1
      if args.size == 1 then
        let (arena, boolSid) := st.arena.internSort .bool
        if arena.nodeSort? args[0]! != some boolSid then throw "'and' expects Bool"
        return ({ st with arena }, args[0]!)
      let (arena, tid) ← st.arena.internOp .and args
      return ({ st with arena }, tid)
    else if head == "or" then
      if nArgs == 0 then
        let (arena, tid) := st.arena.internBoolLit false
        return ({ st with arena }, tid)
      let (st, args) ← elabArgsSlice st locals xs 1
      if args.size == 1 then
        let (arena, boolSid) := st.arena.internSort .bool
        if arena.nodeSort? args[0]! != some boolSid then throw "'or' expects Bool"
        return ({ st with arena }, args[0]!)
      let (arena, tid) ← st.arena.internOp .or args
      return ({ st with arena }, tid)
    else if head == "=>" then
      if nArgs < 2 then throw "'=>' expects at least 2 arguments"
      let (st, args) ← elabArgsSlice st locals xs 1
      foldRightBinOp st .implies args
    else if head == "=" then
      if nArgs < 2 then throw "'=' expects at least 2 arguments"
      let (st, args) ← elabArgsSlice st locals xs 1
      if args.size == 2 then
        let (arena, tid) ← st.arena.internOp .eq args
        return ({ st with arena }, tid)
      else
        let mut arena := st.arena
        let mut eqs : Array UInt32 := Array.emptyWithCapacity (args.size - 1)
        for i in [0:args.size - 1] do
          let (arena', eqTid) ← arena.internOp .eq #[args[i]!, args[i + 1]!]
          arena := arena'
          eqs := eqs.push eqTid
        let (arena', conjTid) ← arena.internOp .and eqs
        return ({ st with arena := arena' }, conjTid)
    else if head == "distinct" then
      if nArgs == 1 then
        -- Support `(distinct l)` when `l` is a defined `(@list ...)`
        if let some nm := xs[1]!.asIdent? then
          if let some (.termList tids) := st.defEnv[nm]? then
            let (arena, tid) ← st.arena.internOp .distinct tids
            return ({ st with arena }, tid)
      let (st, args) ← elabArgsSlice st locals xs 1
      let (arena, tid) ← st.arena.internOp .distinct args
      return ({ st with arena }, tid)
    else if head == "+" then
      if nArgs == 0 then
        let (arena, tid) := st.arena.internIntLit 0
        return ({ st with arena }, tid)
      let (st, args) ← elabArgsSlice st locals xs 1
      if args.size == 1 then
        let (arena, intSid) := st.arena.internSort .int
        let (arena, realSid) := arena.internSort .real
        let got := arena.nodeSort? args[0]!
        if got != some intSid && got != some realSid then throw "'+' expects Int or Real"
        return ({ st with arena }, args[0]!)
      let (arena, tid) ← st.arena.internOp .add args
      return ({ st with arena }, tid)
    else if head == "*" then
      if nArgs == 0 then
        let (arena, tid) := st.arena.internIntLit 1
        return ({ st with arena }, tid)
      let (st, args) ← elabArgsSlice st locals xs 1
      if args.size == 1 then
        let (arena, intSid) := st.arena.internSort .int
        let (arena, realSid) := arena.internSort .real
        let got := arena.nodeSort? args[0]!
        if got != some intSid && got != some realSid then throw "'*' expects Int or Real"
        return ({ st with arena }, args[0]!)
      let (arena, tid) ← st.arena.internOp .mul args
      return ({ st with arena }, tid)
    else if head == "-" then
      if nArgs == 0 then throw "'-' expects at least 1 argument"
      let (st, args) ← elabArgsSlice st locals xs 1
      if args.size == 1 then
        let (arena, tid) ← st.arena.internOp .neg args
        return ({ st with arena }, tid)
      else
        foldLeftBinOp st .sub args
    else if head == "div" || head == "mod" || head == "div_total" || head == "mod_total" ||
        head == "/" || head == "/_total" then
      if nArgs < 2 then throw s!"'{head}' expects at least 2 arguments"
      let op : NodeOp :=
        if head == "div" then .intDiv
        else if head == "mod" then .intMod
        else if head == "div_total" then .intDivTotal
        else if head == "mod_total" then .intModTotal
        else if head == "/" then .realDiv
        else .realDivTotal
      let (st, args) ← elabArgsSlice st locals xs 1
      foldLeftBinOp st op args
    else if let some (op, isBv) := monoidBvSeqOp? head then
      if nArgs == 0 then throw s!"'{head}' expects at least 1 argument"
      let (st, args) ← elabArgsSlice st locals xs 1
      if args.size == 1 then
        let some sid := st.arena.nodeSort? args[0]! | throw "invalid child TermId"
        match st.arena.sortDesc? sid with
        | some (.bv _) => if isBv then return (st, args[0]!) else throw s!"'{head}' expects Seq"
        | some (.seq _) => if !isBv then return (st, args[0]!) else throw s!"'{head}' expects BV"
        | _ => throw s!"'{head}' sort mismatch"
      else
        let (arena, tid) ← st.arena.internOp op args
        return ({ st with arena }, tid)
    else if let some (op, nIdx) := indexedOpInfo? head then
      -- Eunoia flat indexed operator form: `(extract hi lo x)`, `(zero_extend k x)`, ...
      if nArgs != nIdx + 1 then
        throw s!"'{head}' expects {nIdx} index literal(s) and 1 operand, got {nArgs}"
      let (st, idxTids) ← internNatIndices st xs 1 nIdx head
      let (st, argTid) ← elabTerm st locals xs[1 + nIdx]!
      let (arena, tid) ← st.arena.internOp op (idxTids.push argTid)
      return ({ st with arena }, tid)
    else if let some op := simpleOpMap[head]? then
      let (st, args) ← elabArgsSlice st locals xs 1
      let (arena, tid) ← st.arena.internOp op args
      return ({ st with arena }, tid)
    else if let some symId := st.symMap[head]? then
      let (st, args) ← elabArgsSlice st locals xs 1
      let (arena, tid) ← st.arena.internSymApp symId args
      return ({ st with arena }, tid)
    else if head == "@list" then
      throw "'(@list ...)' is an Eunoia meta-list and cannot appear inside an SMT-LIB formula"
    else
      throw s!"unknown operator or undeclared function '{head}'"

/-! ## Command & `:args` Elaboration -/

private def elabBoolFormula (st : ParseState) (e : SExpr) (ctxLabel : String) :
    Except String (ParseState × UInt32) := do
  let (st, tid) ← elabTerm st [] e
  let (arena, boolSid) := st.arena.internSort .bool
  if arena.nodeSort? tid != some boolSid then
    throw s!"{ctxLabel} must have Bool sort, got {e}"
  return ({ st with arena }, tid)

private def elabDefRhs (st : ParseState) (e : SExpr) :
    Except String (ParseState × DefEntry) := do
  match e with
  | .list xs =>
    if !xs.isEmpty && xs[0]!.asSym? == some "@list" then
      let mut cur := st
      let mut tids : Array UInt32 := Array.emptyWithCapacity (xs.size - 1)
      for i in [1:xs.size] do
        let (cur', tid) ← elabTerm cur [] xs[i]!
        cur := cur'
        tids := tids.push tid
      return (cur, .termList tids)
    else
      let (st, tid) ← elabTerm st [] e
      return (st, .term tid)
  | _ =>
    if let some nm := e.asIdent? then
      if let some entry := st.defEnv[nm]? then
        return (st, entry)
    let (st, tid) ← elabTerm st [] e
    return (st, .term tid)

private def elabArgItem (st : ParseState) (e : SExpr) :
    Except String (ParseState × ArgItem) := do
  if e.asSym? == some "@bv_empty" then
    return (st, .emptyBv)
  else if let some nm := e.asIdent? then
    if let some (.termList tids) := st.defEnv[nm]? then
      return (st, .termList tids)
  match e with
  | .list xs =>
    if !xs.isEmpty && xs[0]!.asSym? == some "@list" then
      let mut cur := st
      let mut tids : Array UInt32 := Array.emptyWithCapacity (xs.size - 1)
      for i in [1:xs.size] do
        let (cur', tid) ← elabTerm cur [] xs[i]!
        cur := cur'
        tids := tids.push tid
      return (cur, .termList tids)
    else
      let (st, tid) ← elabTerm st [] e
      return (st, .term tid)
  | _ =>
    let (st, tid) ← elabTerm st [] e
    return (st, .term tid)

private def ensureNameAvailable (st : ParseState) (name kindLabel : String) :
    Except String Unit := do
  if st.scopeDepth > 0 then
    throw s!"'{kindLabel}' is not permitted inside an open 'assume-push' scope ('{name}')"
  if st.symMap.contains name || st.defEnv.contains name then
    throw s!"duplicate declaration/definition of '{name}'"

private def parseRuleArg (e : SExpr) : Except String String :=
  match e with
  | .atom a =>
    match a.identName? with
    | some r => pure r
    | none => throw s!"malformed :rule value {e}"
  | .list xs =>
    if xs.size == 1 then
      match xs[0]!.asIdent? with
      | some r => pure r
      | none => throw s!"malformed :rule value {e}"
    else
      throw s!"malformed :rule value {e}"

private def parseStepCommand (st : ParseState) (isPop : Bool) (xs : Array SExpr) :
    Except String ParseState := do
  let cmdName := if isPop then "step-pop" else "step"
  if isPop && st.scopeDepth == 0 then
    throw "'step-pop' without an open 'assume-push' scope"
  if xs.size < 4 then
    throw s!"malformed '{cmdName}' command: {SExpr.list xs}"
  let some hypName := xs[1]!.asIdent?
    | throw s!"'{cmdName}' expects a step identifier, got {xs[1]!}"
  let mut cur := st
  let mut idx : Nat := 2
  let mut concl? : Option UInt32 := none
  if (xs[2]!.asKw?).isNone then
    let (cur', cTid) ← elabBoolFormula cur xs[2]! s!"'{cmdName}' conclusion"
    cur := cur'
    concl? := some cTid
    idx := 3
  let mut rule? : Option String := none
  let mut prems? : Option (Array String) := none
  let mut args? : Option (Array ArgItem) := none
  while idx < xs.size do
    let some kw := xs[idx]!.asKw?
      | throw s!"expected keyword in '{cmdName}', got {xs[idx]!}"
    if idx + 1 ≥ xs.size then
      throw s!"keyword ':{kw}' in '{cmdName}' missing value"
    let val := xs[idx + 1]!
    if kw == "rule" then
      if rule?.isSome then throw s!"duplicate ':rule' in '{cmdName}'"
      rule? := some (← parseRuleArg val)
    else if kw == "premises" then
      if prems?.isSome then throw s!"duplicate ':premises' in '{cmdName}'"
      let .list pExprs := val
        | throw s!"':premises' in '{cmdName}' expects a parenthesized list, got {val}"
      let mut ps : Array String := Array.emptyWithCapacity pExprs.size
      for pe in pExprs do
        let some pname := pe.asIdent?
          | throw s!"malformed premise identifier {pe} in '{cmdName}'"
        ps := ps.push pname
      prems? := some ps
    else if kw == "args" then
      if args?.isSome then throw s!"duplicate ':args' in '{cmdName}'"
      let .list aExprs := val
        | throw s!"':args' in '{cmdName}' expects a parenthesized list, got {val}"
      let mut items : Array ArgItem := Array.emptyWithCapacity aExprs.size
      for ae in aExprs do
        let (cur', item) ← elabArgItem cur ae
        cur := cur'
        items := items.push item
      args? := some items
    else
      throw s!"unsupported keyword ':{kw}' in '{cmdName}' (fail-closed)"
    idx := idx + 2
  let some ruleName := rule?
    | throw s!"'{cmdName}' '{hypName}' is missing required ':rule'"
  let newDepth := if isPop then cur.scopeDepth - 1 else cur.scopeDepth
  let cmd := ParsedCmd.step isPop hypName concl? ruleName (prems?.getD #[]) (args?.getD #[])
  return { cur with
    scopeDepth := newDepth
    cmds := cur.cmds.push cmd
    nCommands := cur.nCommands + 1 }

/-- Process a single top-level CPC / SMT-LIB command S-expression. Rejects all unknown or
malformed commands fail-closed with zero silent drops. -/
public def processCommand (st : ParseState) (cmdExpr : SExpr) :
    Except String ParseState := do
  let .list xs := cmdExpr
    | throw s!"top-level item is not a command list: {cmdExpr}"
  if xs.isEmpty then
    throw "empty command '()' is not valid"
  let some cmd := xs[0]!.asSym?
    | throw s!"command head must be a symbol, got {xs[0]!}"
  if cmd == "declare-sort" then
    if xs.size != 3 then throw s!"'declare-sort' expects (name, arity), got {cmdExpr}"
    let some sname := xs[1]!.asIdent? | throw s!"invalid sort name in {cmdExpr}"
    if st.scopeDepth > 0 then
      throw s!"'declare-sort' is not permitted inside an open scope ('{sname}')"
    if st.usortMap.contains sname || sname == "Bool" || sname == "Int" ||
        sname == "Real" || sname == "Char" || sname == "String" || sname == "RegLan" then
      throw s!"duplicate or reserved sort name '{sname}'"
    let some arStr := xs[2]!.asSym? | throw s!"invalid sort arity in {cmdExpr}"
    let some ar := parseNatAtom? arStr | throw s!"invalid sort arity '{arStr}'"
    if ar != 0 then
      throw s!"parameterized uninterpreted sort '{sname}' of arity {ar} is unsupported"
    let ord := st.nextUsortOrd
    let (arena, sid) := st.arena.internSort (.usort ord)
    let arena := arena.markProbSort sid
    return { st with
      arena
      usortMap := st.usortMap.insert sname sid
      nextUsortOrd := ord + 1
      nCommands := st.nCommands + 1 }
  else if cmd == "declare-const" then
    if xs.size != 3 then throw s!"'declare-const' expects (name, sort), got {cmdExpr}"
    let some name := xs[1]!.asIdent? | throw s!"invalid constant name in {cmdExpr}"
    ensureNameAvailable st name "declare-const"
    let (st, argSids, resSid) ← elabConstOrArrowSort st xs[2]!
    let (arena, symId) := st.arena.addSym
      { name
        kind := Stage1Wire.symKindFun
        argSorts := argSids
        resSort := resSid
        inProbDecl := true }
    return { st with arena, symMap := st.symMap.insert name symId, nCommands := st.nCommands + 1 }
  else if cmd == "declare-fun" then
    if xs.size != 4 then throw s!"'declare-fun' expects (name, (argSorts...), resSort)"
    let some name := xs[1]!.asIdent? | throw s!"invalid function name in {cmdExpr}"
    ensureNameAvailable st name "declare-fun"
    let .list argExprs := xs[2]!
      | throw s!"'declare-fun' parameter sorts must be a list, got {xs[2]!}"
    let mut cur := st
    let mut argSids : Array UInt32 := Array.emptyWithCapacity argExprs.size
    for ae in argExprs do
      let (cur', sid) ← elabSort cur ae
      cur := cur'
      argSids := argSids.push sid
    let (cur', resSid) ← elabSort cur xs[3]!
    let (arena, symId) := cur'.arena.addSym
      { name
        kind := Stage1Wire.symKindFun
        argSorts := argSids
        resSort := resSid
        inProbDecl := true }
    return { cur' with
      arena
      symMap := cur'.symMap.insert name symId
      nCommands := cur'.nCommands + 1 }
  else if cmd == "define" then
    if xs.size != 4 then throw s!"'define' expects (name, (), body), got {cmdExpr}"
    let some name := xs[1]!.asIdent? | throw s!"invalid 'define' name in {cmdExpr}"
    ensureNameAvailable st name "define"
    let .list params := xs[2]!
      | throw s!"'define' parameter list must be '()', got {xs[2]!}"
    if !params.isEmpty then
      throw s!"parameterized 'define' ('{name}') is unsupported"
    let (st, entry) ← elabDefRhs st xs[3]!
    return { st with defEnv := st.defEnv.insert name entry, nCommands := st.nCommands + 1 }
  else if cmd == "define-fun" then
    if xs.size != 5 then throw s!"'define-fun' expects (name, (), sort, body)"
    let some name := xs[1]!.asIdent? | throw s!"invalid 'define-fun' name in {cmdExpr}"
    ensureNameAvailable st name "define-fun"
    let .list params := xs[2]!
      | throw s!"'define-fun' parameter list must be '()', got {xs[2]!}"
    if !params.isEmpty then
      throw s!"parameterized 'define-fun' ('{name}') is unsupported in v0"
    let (st, wantSid) ← elabSort st xs[3]!
    let (st, tid) ← elabTerm st [] xs[4]!
    if st.arena.nodeSort? tid != some wantSid then
      throw s!"'define-fun' '{name}' body sort does not match declared sort"
    return { st with defEnv := st.defEnv.insert name (.term tid), nCommands := st.nCommands + 1 }
  else if cmd == "assert" then
    if xs.size != 2 then throw s!"'assert' expects 1 formula, got {cmdExpr}"
    if st.scopeDepth > 0 then
      throw "'assert' is not permitted inside an open 'assume-push' scope"
    let (st, fTid) ← elabBoolFormula st xs[1]! "'assert' formula"
    let c := ParsedCmd.assume none fTid
    return { st with cmds := st.cmds.push c, nCommands := st.nCommands + 1 }
  else if cmd == "assume" then
    if xs.size != 3 then throw s!"'assume' expects (id, formula), got {cmdExpr}"
    let some hypName := xs[1]!.asIdent? | throw s!"'assume' expects identifier, got {xs[1]!}"
    let (st, fTid) ← elabBoolFormula st xs[2]! "'assume' formula"
    let c := ParsedCmd.assume (some hypName) fTid
    return { st with cmds := st.cmds.push c, nCommands := st.nCommands + 1 }
  else if cmd == "assume-push" then
    if xs.size != 3 then throw s!"'assume-push' expects (id, formula), got {cmdExpr}"
    let some hypName := xs[1]!.asIdent?
      | throw s!"'assume-push' expects identifier, got {xs[1]!}"
    let (st, fTid) ← elabBoolFormula st xs[2]! "'assume-push' formula"
    let c := ParsedCmd.assumePush hypName fTid
    return { st with
      scopeDepth := st.scopeDepth + 1
      cmds := st.cmds.push c
      nCommands := st.nCommands + 1 }
  else if cmd == "step" then
    parseStepCommand st false xs
  else if cmd == "step-pop" then
    parseStepCommand st true xs
  else
    throw s!"unsupported or unknown command '{cmd}' (fail-closed)"

/-- Parse an entire CPC proof `ByteArray` via canonical `Cpc.Script.Parse.parseSExprsBytes`. Also
handles the parenthesized whole-proof list wrapper `((cmd1 ...) (cmd2 ...))` used by some
cvc5 proof dumps without dropping any atoms or unknown commands. -/
public partial def parseCpcBytes (bs : ByteArray) : Except String ParsedScript := do
  let rawExprs ←
    match Script.parseSExprsBytes bs with
    | .ok es => pure es
    | .error err => throw s!"parse error at {err}"
  let mut exprs : Array SExpr := Array.emptyWithCapacity rawExprs.length
  for re in rawExprs do
    exprs := exprs.push (← ofScriptSExpr re)
  if exprs.isEmpty then
    throw "empty CPC proof script"
  let mut st : ParseState := {}
  let isWrappedProof :=
    exprs.size == 1 &&
      match exprs[0]! with
      | .list inner =>
        !inner.isEmpty && (match inner[0]! with | .list _ => true | .atom _ => false)
      | .atom _ => false
  if isWrappedProof then
    let .list inner := exprs[0]! | throw "internal unwrap error"
    for item in inner do
      st ← processCommand st item
  else
    for cmdExpr in exprs do
      st ← processCommand st cmdExpr
  if st.scopeDepth != 0 then
    throw s!"unclosed 'assume-push' scope at end of script (open depth = {st.scopeDepth})"
  return { arena := st.arena, cmds := st.cmds, nCommands := st.nCommands }

/-- Convenience helper to parse a CPC script from a UTF-8 `String`. -/
public def parseCpcString (s : String) : Except String ParsedScript :=
  parseCpcBytes s.toUTF8

end LeanQbe.T.Examples.Cpc.Stage1
