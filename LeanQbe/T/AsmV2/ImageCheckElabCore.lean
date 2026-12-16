module

public meta import Lean
public meta import LeanQbe.T.Native.Image

/-!
# Shared ISA-Agnostic Image Elaborator Core (`ImageCheckElabCore`)

Zero `Amd64` / `Arm64` / `Kraken` imports (`0/15` strict ISA firewall): provides the shared
`MetaM` / `CommandElabM` infrastructure used by both `LeanQbe.T.Amd64.AsmV2.ImageCheckElab` and
`LeanQbe.T.Arm64.AsmV2.ImageCheckElab`:

- Kernel reduction, unexposed compiled metadata payloads, & literal unquoting (`kwhnf`, `natOf`,
  `strOf`, `exprListOf`, `strListOf`, `readProd2`, `readStrNatList`, `readStarts2`, `readStarts3`,
  `codesExprToString`, `emitSynMeta`, `readSynMeta?`).
- Expression & declaration emitters (`lit`, `mkPairTy`, `mkPair`, `mkListTy`, `mkListNil`,
  `mkListCons`, `mkListExpr`, `mkOptionTy`, `mkSomeExpr`, `mkEqProp`, `mkEqRefl`,
  `mkNatEqAndBase`, `mkNatList`, `mkStrNatList`, `addDef`, `addThm`, `addEqThm`, `addEqTrue`,
  `emitCodeImageDecls`).
- Shared command & shard combinators (`elabChecked`, `elabUncheckedTerm`, `elabTermArray`,
  `resolveNsPrefix`, `resolveExportEntries`, `checkShardRange`, `assembleShardedNat`,
  `introExistsTower`, `foldBackwardChain`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.AsmV2.ImageCheckElabCore

meta section

open Lean Meta Elab Command
open LeanQbe.T.Native

/-! ## 1. Kernel Reduction & Literal Extraction -/

/-- Reduce `e` to WHNF in the Lean kernel and strip metadata. -/
def kwhnf (cmd : String) (e : Lean.Expr) : MetaM Lean.Expr := do
  Core.checkSystem cmd
  match Lean.Kernel.whnf (← getEnv) (← getLCtx) e with
  | .ok w => return w.consumeMData
  | .error _ => throwError "{cmd}: kernel reduction failed on{indentExpr e}"

/-- Reduce `es` to WHNF in parallel using pure thread-safe `Kernel.whnf` across `BaseIO.asTask`
workers, preserving element order and failing closed on any reduction error. -/
def parKwhnfBatch (cmd : String) (es : Array Lean.Expr) (maxWorkers : Nat := 8) :
    MetaM (Array Lean.Expr) := do
  if es.size ≤ 16 then
    return ← es.mapM (kwhnf cmd)
  Core.checkSystem cmd
  let env ← getEnv
  let lctx ← getLCtx
  let nw := min maxWorkers ((es.size + 15) / 16)
  let sz := (es.size + nw - 1) / nw
  let tks ← (Array.range nw).mapM fun k => do
    let lo := k * sz
    let hi := min es.size (lo + sz)
    (BaseIO.asTask do
      let mut out : Array Lean.Expr := Array.mkEmpty (hi - lo)
      for j in [lo:hi] do
        match Lean.Kernel.whnf env lctx es[j]! with
        | .ok w => out := out.push w.consumeMData
        | .error _ => return Except.error es[j]!
      return Except.ok out : BaseIO _)
  let mut out : Array Lean.Expr := Array.mkEmpty es.size
  for tk in tks do
    match tk.get with
    | .ok chunk => out := out ++ chunk
    | .error badE => throwError "{cmd}: kernel reduction failed on{indentExpr badE}"
  return out

/-- Associated unexposed compiled `Syntax` payload declaration name. -/
def synMetaName (declNm : Name) : Name := declNm ++ `_synMeta

/-- Read an unexposed compiled `Syntax.atom` payload stored under `synMetaName declNm`. -/
def readSynMeta? (declNm : Name) : MetaM (Option String) := do
  let synNm := synMetaName declNm
  let env ← getEnv
  if let some (.defnInfo d) := env.find? synNm then
    let val := d.value.consumeMData
    if val.isAppOfArity ``Syntax.atom 2 then
      if let .lit (.strVal s) := (val.getArg! 1).consumeMData then
        return some s
  unless env.contains synNm do
    return none
  match Lean.Elab.evalSyntaxConstant env (← getOptions) synNm with
  | .ok (.atom _ s) => return some s
  | _ => return none

private def hexDigitByte (d : UInt64) : UInt8 :=
  let b := d.toUInt8
  if b < 10 then 48 + b else 87 + b

private partial def pushHexAux (x width : Nat) (out : ByteArray) : ByteArray :=
  if width ≤ 16 then
    let v : UInt64 := UInt64.ofNat x
    Id.run do
      let mut buf := out
      for i in [:width] do
        let shift : UInt64 := UInt64.ofNat (4 * (width - 1 - i))
        buf := buf.push (hexDigitByte ((v >>> shift) &&& 0xf))
      return buf
  else
    let loW := width / 2
    let hiW := width - loW
    let loBits := 4 * loW
    let hi := x >>> loBits
    let lo := x - (hi <<< loBits)
    pushHexAux lo loW (pushHexAux hi hiW out)

/-- Encode a `Nat` as a compact lowercase hexadecimal string in `O(N log N)`. -/
def natToHex (n : Nat) : String :=
  if n == 0 then "0"
  else
    let nHex := n.log2 / 4 + 1
    String.fromUTF8! (pushHexAux n nHex (ByteArray.emptyWithCapacity nHex))

private def hexByteVal? (b : UInt8) : Option UInt8 :=
  if 48 ≤ b && b ≤ 57 then some (b - 48)
  else if 97 ≤ b && b ≤ 102 then some (b - 87)
  else if 65 ≤ b && b ≤ 70 then some (b - 55)
  else none

private partial def parseHexNibs (nibs : ByteArray) (off len : Nat) : Nat :=
  if len ≤ 16 then
    Id.run do
      let mut acc : UInt64 := 0
      for i in [:len] do
        acc := (acc <<< 4) ||| (nibs.get! (off + i)).toUInt64
      return acc.toNat
  else
    let loLen := len / 2
    let hiLen := len - loLen
    let hi := parseHexNibs nibs off hiLen
    let lo := parseHexNibs nibs (off + hiLen) loLen
    (hi <<< (4 * loLen)) ||| lo

/-- Decode a lowercase/uppercase hexadecimal string into a `Nat` in `O(N log N)`. -/
def natFromHex (cmd what s : String) : MetaM Nat := do
  if s.isEmpty then
    throwError "{cmd}: empty hexadecimal {what}"
  let bs := s.toUTF8
  let mut nibs := ByteArray.emptyWithCapacity bs.size
  for i in [:bs.size] do
    match hexByteVal? (bs.get! i) with
    | some v => nibs := nibs.push v
    | none =>
      for c in s.toList do
        if !(('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')) then
          throwError "{cmd}: invalid hexadecimal digit '{c}' in {what}"
      throwError "{cmd}: invalid hexadecimal digit in {what}"
  return parseHexNibs nibs 0 nibs.size

/-- Escape `\`, `\n`, `\r`, `\t` for lossless line/tab metadata serialization. -/
def escapeSynField (s : String) : String := Id.run do
  let mut out : Array Char := #[]
  for c in s.toList do
    match c with
    | '\\' => out := out.push '\\' |>.push '\\'
    | '\n' => out := out.push '\\' |>.push 'n'
    | '\r' => out := out.push '\\' |>.push 'r'
    | '\t' => out := out.push '\\' |>.push 't'
    | _ => out := out.push c
  return String.ofList out.toList

/-- Inverse of `escapeSynField`. -/
def unescapeSynField (cmd s : String) : MetaM String := do
  let mut out : Array Char := #[]
  let mut esc := false
  for c in s.toList do
    if esc then
      esc := false
      match c with
      | '\\' => out := out.push '\\'
      | 'n' => out := out.push '\n'
      | 'r' => out := out.push '\r'
      | 't' => out := out.push '\t'
      | _ => throwError "{cmd}: invalid escape sequence '\\{c}' in metadata payload"
    else if c == '\\' then
      esc := true
    else
      out := out.push c
  if esc then
    throwError "{cmd}: trailing backslash in metadata payload"
  return String.ofList out.toList

/-- Split newline-separated lines, returning `#[]` for an empty payload. -/
def splitLinesExact (s : String) : Array String :=
  if s.isEmpty then #[] else (s.splitOn "\n").toArray

private def splitTabs (cmd what line : String) (want : Nat) : MetaM (Array String) := do
  let parts := (line.splitOn "\t").toArray
  unless parts.size == want do
    throwError "{cmd}: malformed {what} record (expected {want} fields, got {parts.size})"
  return parts

/-- Encode `(String × Nat)` pairs as lines of `escapedName \t hexNat`. -/
def encodeStrNatLines (ps : Array (String × Nat)) : List String :=
  ps.toList.map fun (s, n) => s!"{escapeSynField s}\t{natToHex n}"

/-- Decode lines of `escapedName \t hexNat`. -/
def decodeStrNatLines (cmd what : String) (lines : Array String) :
    MetaM (Array (String × Nat)) := do
  let mut out := Array.mkEmpty lines.size
  for line in lines do
    let parts ← splitTabs cmd what line 2
    out := out.push (← unescapeSynField cmd parts[0]!, ← natFromHex cmd what parts[1]!)
  return out

/-- Encode `(Nat × String)` pairs as lines of `hexNat \t escapedName`. -/
def encodeNatStrLines (ps : Array (Nat × String)) : List String :=
  ps.toList.map fun (n, s) => s!"{natToHex n}\t{escapeSynField s}"

/-- Decode lines of `hexNat \t escapedName`. -/
def decodeNatStrLines (cmd what : String) (lines : Array String) :
    MetaM (Array (Nat × String)) := do
  let mut out := Array.mkEmpty lines.size
  for line in lines do
    let parts ← splitTabs cmd what line 2
    out := out.push (← natFromHex cmd what parts[0]!, ← unescapeSynField cmd parts[1]!)
  return out

/-- Encode `(Nat × Nat)` start pairs as `\n`-separated hex lines. -/
def encodeNatPairs (ps : Array (Nat × Nat)) : String :=
  String.intercalate "\n" <| ps.toList.map fun (a, b) => s!"{natToHex a}\t{natToHex b}"

/-- Decode `\n`-separated hex `(Nat × Nat)` pairs. -/
def decodeNatPairs (cmd s : String) : MetaM (Array (Nat × Nat)) := do
  let lines := splitLinesExact s
  let mut out := Array.mkEmpty lines.size
  for line in lines do
    let parts ← splitTabs cmd "starts" line 2
    out := out.push (← natFromHex cmd "start a" parts[0]!, ← natFromHex cmd "start b" parts[1]!)
  return out

/-- Encode `(Nat × Nat × Nat)` start triples as `\n`-separated hex lines. -/
def encodeNatTriples (ts : Array (Nat × Nat × Nat)) : String :=
  String.intercalate "\n" <| ts.toList.map fun (a, b, c) =>
    s!"{natToHex a}\t{natToHex b}\t{natToHex c}"

/-- Decode `\n`-separated hex `(Nat × Nat × Nat)` triples. -/
def decodeNatTriples (cmd s : String) : MetaM (Array (Nat × Nat × Nat)) := do
  let lines := splitLinesExact s
  let mut out := Array.mkEmpty lines.size
  for line in lines do
    let parts ← splitTabs cmd "starts" line 3
    out := out.push
      (← natFromHex cmd "start pc" parts[0]!, ← natFromHex cmd "start br" parts[1]!,
       ← natFromHex cmd "start li" parts[2]!)
  return out

/-- Encode a list of `UInt64` words as comma-separated hex strings. -/
def encodeHexUInt64List (us : List UInt64) : String :=
  String.intercalate "," (us.map fun u => natToHex u.toNat)

/-- Decode comma-separated hex strings into `List UInt64`. -/
def decodeHexUInt64List (cmd what s : String) : MetaM (List UInt64) := do
  if s.isEmpty then return []
  let parts := s.splitOn ","
  parts.mapM fun p => return UInt64.ofNat (← natFromHex cmd what p)

/-- Extract a `Nat` literal from `e` via kernel WHNF (with `_synMeta` / `Meta.evalNat` fallback). -/
def natOf (cmd what : String) (e : Lean.Expr) : MetaM Nat := do
  let c := e.consumeMData
  if let .lit (.natVal n) := c then return n
  let w ← kwhnf cmd c
  match w with
  | .lit (.natVal n) => return n
  | _ =>
    if w.isConst then
      if let some s ← readSynMeta? w.constName! then
        return ← natFromHex cmd what s
    if let some n ← Meta.evalNat w then return n
    throwError "{cmd}: {what} did not reduce to a Nat literal:{indentExpr w}"

/-- Extract a `String` literal from `e` via kernel WHNF. -/
def strOfExpr (cmd what : String) (e : Lean.Expr) : MetaM String := do
  let c := e.consumeMData
  if let .lit (.strVal s) := c then return s
  match ← kwhnf cmd c with
  | .lit (.strVal s) => return s
  | w => throwError "{cmd}: {what} is not a string literal:{indentExpr w}"

/-- Extract element expressions of a kernel-reducible `List` literal. -/
def exprListOf (cmd what : String) (e : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let c0 := e.consumeMData
  let mut cur ← if c0.isAppOfArity ``List.cons 3 || c0.isAppOfArity ``List.nil 1 then pure c0
    else kwhnf cmd c0
  let mut acc : Array Lean.Expr := #[]
  while cur.isAppOfArity ``List.cons 3 do
    Core.checkSystem cmd
    acc := acc.push (cur.getArg! 1)
    let tl := (cur.getArg! 2).consumeMData
    cur ← if tl.isAppOfArity ``List.cons 3 || tl.isAppOfArity ``List.nil 1 then pure tl
      else kwhnf cmd tl
  unless cur.isAppOfArity ``List.nil 1 do
    throwError "{cmd}: {what} does not reduce to a list literal:{indentExpr cur}"
  return acc

/-- Extract a `List String` literal from `e`. -/
def strListOf (cmd : String) (e : Lean.Expr) : MetaM (List String) := do
  let es ← exprListOf cmd "exports" e
  es.toList.mapM (strOfExpr cmd "export name")

/-- Decode a literal `List Nat` of Unicode scalar values into a `String`. -/
def codesExprToString (cmd : String) (e : Lean.Expr) : MetaM String := do
  let mut cur := e.consumeMData
  let mut cs : Array Char := #[]
  while cur.isAppOfArity ``List.cons 3 do
    let c ← match (cur.getArg! 1).consumeMData with
      | .lit (.natVal n) => pure (Char.ofNat n)
      | x => Char.ofNat <$> natOf cmd "char code" x
    cs := cs.push c
    cur := (cur.getArg! 2).consumeMData
  return String.ofList cs.toList

/-! ## 2. Byte Packing & `Expr` / Declaration Builders -/

/-- Raw `Nat` literal expression. -/
def lit (n : Nat) : Lean.Expr := mkRawNatLit n

/-- Split a sentineled byte literal into `(length, little-endian value)`. -/
def unpackBytes (v : Nat) : Nat × Nat :=
  let len := v.log2 / 8
  (len, v - 2 ^ (8 * len))

/-- Unsentineled little-endian `Nat` encoding of `ba`. -/
def littleEndianByteArray (ba : ByteArray) : Nat :=
  encodeByteArray ba - (1 <<< (8 * ba.size))

/-- Build `Prod a b` type in `Type 0`. -/
def mkPairTy (a b : Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``Prod [.zero, .zero]) a b

/-- Build `Prod.mk a b` value in `Type 0`. -/
def mkPair (aTy bTy a b : Lean.Expr) : Lean.Expr :=
  mkApp4 (mkConst ``Prod.mk [.zero, .zero]) aTy bTy a b

/-- Build `List a` type in `Type 0`. -/
def mkListTy (a : Lean.Expr) : Lean.Expr :=
  mkApp (mkConst ``List [.zero]) a

/-- Build `List.nil` at universe `0`. -/
def mkListNil (elemTy : Lean.Expr) : Lean.Expr :=
  mkApp (mkConst ``List.nil [.zero]) elemTy

/-- Build `List.cons head tail` at universe `0`. -/
def mkListCons (elemTy head tail : Lean.Expr) : Lean.Expr :=
  mkApp3 (mkConst ``List.cons [.zero]) elemTy head tail

/-- Build a `List elemTy` literal expression from element expressions. -/
def mkListExpr (elemTy : Lean.Expr) (es : List Lean.Expr) : Lean.Expr :=
  es.foldr (mkListCons elemTy) (mkListNil elemTy)

/-- Build `Option a` type in `Type 0`. -/
def mkOptionTy (a : Lean.Expr) : Lean.Expr :=
  mkApp (mkConst ``Option [.zero]) a

/-- Build `Option.some v` at universe `0`. -/
def mkSomeExpr (a v : Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``Option.some [.zero]) a v

/-- Build `Eq lhs rhs` type at universe `1`. -/
def mkEqProp (ty lhs rhs : Lean.Expr) : Lean.Expr :=
  mkApp3 (mkConst ``Eq [.succ .zero]) ty lhs rhs

/-- Build `Eq.refl lhs` proof at universe `1`. -/
def mkEqRefl (ty lhs : Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty lhs

/-- Build a conjunction of `Eq.refl` proofs over `Nat` expressions. -/
def mkNatEqAndBase (es : List Lean.Expr) : MetaM Lean.Expr := do
  let natTy := mkConst ``Nat
  match es with
  | [] => throwError "mkNatEqAndBase: empty list"
  | [e] => return mkEqRefl natTy e
  | e :: rest =>
    let restPf ← mkNatEqAndBase rest
    mkAppM ``And.intro #[mkEqRefl natTy e, restPf]

/-- Build a `List Nat` literal expression. -/
def mkNatList (ns : List Nat) : Lean.Expr :=
  mkListExpr (mkConst ``Nat) (ns.map lit)

/-- Build a `List (String × Nat)` literal expression. -/
def mkStrNatList (ps : Array (String × Nat)) : Lean.Expr :=
  let strTy := mkConst ``String
  let natTy := mkConst ``Nat
  let pairTy := mkPairTy strTy natTy
  mkListExpr pairTy (ps.toList.map fun p => mkPair strTy natTy (mkStrLit p.1) (lit p.2))

/-- Add a definition (`expose = true` exports body in public `.olean`; `compileIt = true`
compiles it; `false` marks noncomputable). -/
def addDef (declNm : Name) (ty val : Lean.Expr) (compileIt : Bool)
    (expose : Bool := true) (noinline : Bool := false) : CoreM Unit := do
  let hints := if expose || !compileIt then ReducibilityHints.abbrev else .regular 0
  let d := Declaration.defnDecl {
    name := declNm, levelParams := [], type := ty, value := val,
    hints, safety := .safe }
  addDecl d (forceExpose := expose)
  if noinline then Meta.MetaM.run' <| Meta.setInlineAttribute declNm .noinline
  if compileIt then compileDecl d else modifyEnv (Lean.addNoncomputable · declNm)

/-- Emit an unexposed, compiled `meta` `Syntax.atom` payload under `synMetaName declNm`. -/
def emitSynMeta (declNm : Name) (payload : String) : CoreM Unit := do
  let nm := synMetaName declNm
  let val := mkApp2 (mkConst ``Syntax.atom) (mkConst ``SourceInfo.none) (mkStrLit payload)
  let d := Declaration.defnDecl {
    name := nm, levelParams := [], type := mkConst ``Syntax, value := val,
    hints := .regular 0, safety := .safe }
  addDecl d (forceExpose := false)
  modifyEnv (Lean.setDeclMeta · nm)
  compileDecl d

/-- Add a theorem declaration, inferring its type when `type?` is `none`. -/
def addThm (declNm : Name) (val : Lean.Expr) (type? : Option Lean.Expr := none) :
    MetaM Unit := do
  let type ← match type? with
    | some t => pure t
    | none => instantiateMVars (← inferType val)
  addDecl (.thmDecl { name := declNm, levelParams := [], type, value := val })

/-- Add an equality theorem `declNm : lhs = rhs` proved by `Eq.refl lhs`. -/
def addEqThm (declNm : Name) (ty lhs rhs : Lean.Expr) : CoreM Unit :=
  addDecl (.thmDecl {
    name := declNm, levelParams := [],
    type := mkEqProp ty lhs rhs,
    value := mkEqRefl ty lhs })

/-- Add a boolean equality theorem `declNm : lhs = true` proved by `Eq.refl lhs`. -/
def addEqTrue (declNm : Name) (lhs : Lean.Expr) : CoreM Unit :=
  addEqThm declNm (mkConst ``Bool) lhs (mkConst ``Bool.true)

/-- Emit `imgNm.{textNat, len, entries, valid}` and `imgNm : CodeImage`. -/
def emitCodeImageDecls (archE : Lean.Expr) (imgNm : Name) (textVal totalLen : Nat)
    (entriesE exportsE : Lean.Expr) : CoreM Unit := do
  let natTy := mkConst ``Nat
  let pairTy := mkPairTy (mkConst ``String) natTy
  let entriesTy := mkListTy pairTy
  let textNm := imgNm ++ `textNat
  let lenNm := imgNm ++ `len
  let entriesNm := imgNm ++ `entries
  addDef textNm natTy (lit textVal) true (noinline := true)
  addDef lenNm natTy (lit totalLen) true (noinline := true)
  addDef entriesNm entriesTy entriesE true (noinline := true)
  addDef imgNm (mkConst ``CodeImage)
    (mkApp3 (mkConst ``CodeImage.ofNat) archE (mkConst textNm) (mkConst entriesNm)) true
  addEqTrue (imgNm ++ `valid)
    (mkApp4 (mkConst ``CodeImage.checkValidNat) (mkConst textNm) (mkConst lenNm)
      (mkConst entriesNm) exportsE)

/-! ## 3. Term Elaboration, Name Resolution, and Metadata Unquoting -/

/-- Elaborate `stx` at expected type `ty`, optionally checking it is closed
(`hasExprMVar`/`hasFVar`). -/
def elabChecked (stx : Term) (ty : Lean.Expr) (closedErr? : Option String := none) :
    TermElabM Lean.Expr := do
  let e ← Term.elabTermEnsuringType stx ty
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if let some err := closedErr? then
    if e.hasExprMVar || e.hasFVar then
      throwError "{err}"
  return e

/-- Elaborate `stx` without an expected type and instantiate metavariables. -/
def elabUncheckedTerm (stx : Term) : TermElabM Lean.Expr := do
  let e ← Term.elabTerm stx none
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

/-- Elaborate an array of untyped term arguments and instantiate metavariables. -/
def elabTermArray (stxs : Array Term) : TermElabM (Array Lean.Expr) := do
  let mut out := Array.mkEmpty stxs.size
  for s in stxs do
    out := out.push (← Term.elabTerm s none)
  Term.synthesizeSyntheticMVarsNoPostponing
  out.mapM instantiateMVars

/-- Resolve `id.suffix` in the global environment and return its declaration prefix. -/
def resolveNsPrefix (id : Ident) (suffix : Name) : CommandElabM Name := do
  let nm ← liftCoreM <| Lean.resolveGlobalConstNoOverload (mkIdent (id.getId ++ suffix))
  return nm.getPrefix

/-- Resolve exported symbol names via `idxOf` and collect `(name, off)` pairs and indices. -/
def resolveExportEntries (cmd errFmtPrefix : String) (globals : Array String)
    (idxOf : Std.HashMap String Nat) (offOf : Nat → Nat)
    (errSuffix : String := "") : MetaM (Array (String × Nat) × Array Nat) := do
  let mut entries := Array.mkEmpty globals.size
  let mut entryHints := Array.mkEmpty globals.size
  for g in globals do
    let some h := idxOf[g]? | throwError "{cmd}: {errFmtPrefix} '{g}'{errSuffix}"
    entries := entries.push (g, offOf h)
    entryHints := entryHints.push h
  return (entries, entryHints)

/-- Unquote a `Prod.mk` pair expression via kernel WHNF. -/
def readProd2 (cmd what : String) (e : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let w ← kwhnf cmd e
  unless w.isAppOfArity ``Prod.mk 4 do
    throwError "{cmd}: expected {what} pair, got{indentExpr w}"
  return (w.getArg! 2, w.getArg! 3)

/-- Unquote a `List (String × Nat)` expression via kernel WHNF. -/
def readStrNatList (cmd what : String) (e : Lean.Expr) :
    MetaM (Array (String × Nat)) := do
  let es ← exprListOf cmd what e
  let mut out := Array.mkEmpty es.size
  for pe in es do
    let (sE, nE) ← readProd2 cmd what pe
    out := out.push (← strOfExpr cmd "label name" sE, ← natOf cmd "label offset" nE)
  return out

/-- Read `metaNm.starts : List (Nat × Nat)` (preferring unexposed `_synMeta`). -/
def readStarts2 (cmd : String) (metaNm : Name) : MetaM (Array (Nat × Nat)) := do
  if let some s ← readSynMeta? (metaNm ++ `starts) then
    return ← decodeNatPairs cmd s
  let es ← exprListOf cmd "meta starts" (mkConst (metaNm ++ `starts))
  let mut out := Array.mkEmpty es.size
  for e in es do
    let (aE, bE) ← readProd2 cmd "starts" e
    out := out.push (← natOf cmd "start pc" aE, ← natOf cmd "start m" bE)
  return out

/-- Read `metaNm.starts : List (Nat × Nat × Nat)` (preferring unexposed `_synMeta`). -/
def readStarts3 (cmd : String) (metaNm : Name) : MetaM (Array (Nat × Nat × Nat)) := do
  if let some s ← readSynMeta? (metaNm ++ `starts) then
    return ← decodeNatTriples cmd s
  let es ← exprListOf cmd "meta starts" (mkConst (metaNm ++ `starts))
  let mut out := Array.mkEmpty es.size
  for e in es do
    let (pcE, restE) ← readProd2 cmd "starts triple" e
    let (brE, liE) ← readProd2 cmd "starts pair" restE
    out := out.push
      (← natOf cmd "start pc" pcE, ← natOf cmd "start br" brE, ← natOf cmd "start li" liE)
  return out

/-! ## 4. Sharded Assembly & Existential Chain Builders -/

/-- Validate chunk index `idx` and return `(starts[idx]!, starts[idx + 1]!)`. -/
def checkShardRange {α : Type} (cmd : String) (starts : Array α) (idx : Nat) :
    MetaM (α × α) := do
  if h : idx + 1 < starts.size then
    return (starts[idx], starts[idx + 1])
  else
    throwError "{cmd}: chunk index {idx} out of range (starts={starts.size})"

/-- Assemble per-shard `Nat` byte slices shifted by `8 * offsets[i]` into one `Nat`. -/
def assembleShardedNat (cmd : String) (offsets : Array Nat) (shardsE : Lean.Expr)
    (initVal : Nat := 0) (useOr : Bool := true) : MetaM Nat := do
  let shardEs ← exprListOf cmd "encoded shards" shardsE
  unless shardEs.size + 1 == offsets.size do
    throwError "{cmd}: expected {offsets.size - 1} shards, got {shardEs.size}"
  let mut acc := initVal
  for i in [0:shardEs.size] do
    let s ← natOf cmd s!"shard {i}" shardEs[i]!
    let shifted := s <<< (8 * offsets[i]!)
    acc := if useOr then acc ||| shifted else acc + shifted
  return acc

/-- Wrap `proof : mkConj wits` in nested `Exists.intro`s for `vars = #[(nm, ty, wit), ...]`. -/
def introExistsTower (vars : Array (Name × Lean.Expr × Lean.Expr))
    (mkConj : Array Lean.Expr → MetaM Lean.Expr) (proof : Lean.Expr) :
    MetaM Lean.Expr := do
  let declInfos := vars.map fun (nm, ty, _) => (nm, fun _ => pure ty)
  Meta.withLocalDeclsD declInfos fun fvars => do
    let wits := vars.map (·.2.2)
    let mut exProp ← mkConj fvars
    let mut curPf := proof
    for revIdx in [0:vars.size] do
      let i := vars.size - 1 - revIdx
      let (nm, ty, wit) := vars[i]!
      let bodyFull := exProp.abstract #[fvars[i]!]
      let lamFull := Lean.Expr.lam nm ty bodyFull .default
      let mut bodyIntro := exProp
      for k in [0:i] do
        bodyIntro := (bodyIntro.abstract #[fvars[k]!]).instantiate1 wits[k]!
      let lamIntro := Lean.Expr.lam nm ty (bodyIntro.abstract #[fvars[i]!]) .default
      curPf := mkApp4 (mkConst ``Exists.intro [.succ .zero]) ty lamIntro wit curPf
      exProp := mkApp2 (mkConst ``Exists [.succ .zero]) ty lamFull
    return curPf

/-- Fold chunk proofs backwards from `basePf` into a nested existential `ChainOk` proof. -/
def foldBackwardChain (cmd : String) (dsEs chkEs : Array Lean.Expr) (nilList : Lean.Expr)
    (consList : Lean.Expr → Lean.Expr → Lean.Expr) (basePf : Lean.Expr)
    (stepFn : Nat → Lean.Expr → Lean.Expr → Lean.Expr → Lean.Expr →
      MetaM (Array (Name × Lean.Expr × Lean.Expr) × (Array Lean.Expr → MetaM Lean.Expr))) :
    MetaM Lean.Expr := do
  unless dsEs.size == chkEs.size do
    throwError "{cmd}: chunk/proof count mismatch"
  let mut tail := nilList
  let mut chainPf := basePf
  for revIdx in [0:dsEs.size] do
    let i := dsEs.size - 1 - revIdx
    let dsE := dsEs[i]!
    let chkE := chkEs[i]!
    let chkTy ← whnf (← inferType chkE)
    let (vars, mkConj) ← stepFn i dsE chkE chkTy tail
    let pAnd ← mkAppM ``And.intro #[chkE, chainPf]
    chainPf ← introExistsTower vars mkConj pAnd
    tail := consList dsE tail
  return chainPf

end

end LeanQbe.T.AsmV2.ImageCheckElabCore

end
