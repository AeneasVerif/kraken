/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Script.Parse

/-!
# Canonical Pretty-Printer & Round-Trip Helpers (`Cpc.Script.Print`)

Linear-time canonical S-expression printer for `Cpc.Script.Ast`:
- Preserves exact SMT-LIB 2.6 lexical quoting (`|...|` whenever `!isSimpleSymbol s`),
  SMT-LIB `""` string escaping, exact `#b`/`#x` bit-vector widths, exact decimal fractional
  digits, exact Eunoia rational `num/den` forms, and wrapped `(get-proof)` script layout.
- Provides `roundTripScript`, `roundTripSource`, `roundTripBytes`, and kernel-checked
  `parseScript (printScript s) = .ok s` round-trip theorems (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Script

@[expose] public section

/-! ## 1. Primitive Writers -/

/-- Append a symbol, quoting with `|...|` whenever it is not a bare SMT-LIB simple symbol. -/
def writeSym (out : String) (s : String) : String :=
  if isSimpleSymbol s then out ++ s
  else (out.push '|' ++ s).push '|'

/-- Tail-recursive UTF-8 byte loop escaping `'"'` (`34`) as `'""'` (`34, 34`). -/
def escapeStringBytesLoop (bs : ByteArray) (i : Nat) (acc : ByteArray) : Nat → ByteArray
  | 0 => acc.push 34
  | rem + 1 =>
    if h : i < bs.size then
      let b := bs[i]
      let acc' := if b == 34 then (acc.push 34).push 34 else acc.push b
      escapeStringBytesLoop bs (i + 1) acc' rem
    else acc.push 34

/-- Append an SMT-LIB 2.6 string literal, escaping `'"'` as `'""'`. -/
def writeStringLit (out : String) (s : String) : String :=
  let bs := s.toUTF8
  let escaped := escapeStringBytesLoop bs 0 (ByteArray.empty.push 34) bs.size
  match String.fromUTF8? escaped with
  | some q => out ++ q
  | none => (out.push '"').push '"'

/-- Append a `List Char` to `out`. -/
def pushChars (out : String) : List Char → String
  | [] => out
  | c :: rest => pushChars (out.push c) rest

/-- Structural decimal digit collector using `Nat.log2 v + 1` fuel (`O(log v)`). -/
def natDigitsLoop : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | fuel + 1, v, acc =>
    let c := Char.ofNat (48 + (v % 10))
    if v < 10 then c :: acc
    else natDigitsLoop fuel (v / 10) (c :: acc)

/-- Append the canonical decimal representation of `n : Nat` (kernel-reducible). -/
def writeNat (out : String) (n : Nat) : String :=
  pushChars out (natDigitsLoop (Nat.log2 n + 1) n [])

/-- Append the canonical decimal representation of `z : Int` (kernel-reducible). -/
def writeInt (out : String) : Int → String
  | .ofNat n => writeNat out n
  | .negSucc n => writeNat (out.push '-') (n + 1)

/-- Lowercase hex character for nibble `0..15`. -/
def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n)
  else Char.ofNat (87 + n)

/-- Append exactly `width` binary digits (`'0'`/`'1'`) for `val` in big-endian order. -/
def writeBinDigits (out : String) (width val : Nat) : String :=
  let rec collect (k v : Nat) (cs : List Char) : List Char :=
    match k with
    | 0 => cs
    | k' + 1 =>
      let c := if v % 2 == 1 then '1' else '0'
      collect k' (v / 2) (c :: cs)
  pushChars out (collect width val [])

/-- Append exactly `nibbles` lowercase hex digits for `val` in big-endian order. -/
def writeHexDigits (out : String) (nibbles val : Nat) : String :=
  let rec collect (k v : Nat) (cs : List Char) : List Char :=
    match k with
    | 0 => cs
    | k' + 1 =>
      collect k' (v / 16) (hexChar (v % 16) :: cs)
  pushChars out (collect nibbles val [])

/-- Append a space-separated sequence using `f`. -/
def writeSep {α : Type} (out : String) (f : String → α → String) (xs : List α) : String :=
  let rec go (first : Bool) (ys : List α) (acc : String) : String :=
    match ys with
    | [] => acc
    | y :: rest =>
      let acc' := if first then acc else acc.push ' '
      go false rest (f acc' y)
  go true xs out

/-- Append a parenthesized space-separated list `(x1 x2 ...)`. -/
def writeParenSep {α : Type} (out : String) (f : String → α → String) (xs : List α) : String :=
  (writeSep (out.push '(') f xs).push ')'

/-! ## 2. S-Expressions, Attributes, Identifiers, and Sorts -/

mutual

/-- Append a raw `SExpr`. -/
def writeSExpr (out : String) (e : SExpr) : String :=
  match e with
  | .atom v true => (out.push '|' ++ v).push '|'
  | .atom v false => out ++ v
  | .str s => writeStringLit out s
  | .list xs => (writeSExprList true xs (out.push '(')).push ')'

/-- Append a space-separated list of raw `SExpr`s. -/
def writeSExprList (first : Bool) (xs : List SExpr) (out : String) : String :=
  match xs with
  | [] => out
  | x :: rest =>
    let out' := if first then out else out.push ' '
    writeSExprList false rest (writeSExpr out' x)

end

/-- Append a keyword attribute `:kw [val]`. -/
def writeAttr (out : String) (a : Attr) : String :=
  let out1 := out.push ':' ++ a.keyword
  match a.value with
  | none => out1
  | some v => writeSExpr (out1.push ' ') v

/-- Append an indexed-identifier index. -/
def writeIndex (out : String) : Index → String
  | .num n => writeNat out n
  | .sym s => writeSym out s

/-- Append an SMT-LIB identifier (`foo` or `(_ op idx1 ...)`). -/
def writeIdent (out : String) : Ident → String
  | .simple name => writeSym out name
  | .indexed name idxs =>
    let out1 := writeSym (out ++ "(_ ") name
    let out2 := idxs.foldl (fun acc idx => writeIndex (acc.push ' ') idx) out1
    out2.push ')'

mutual

/-- Append an `SmtSort`. -/
def writeSmtSort (out : String) (s : SmtSort) : String :=
  match s with
  | .id name => writeIdent out name
  | .app name args =>
    let out1 := writeIdent (out.push '(') name
    let out2 := writeSmtSortArgs args out1
    out2.push ')'

/-- Append space-prefixed sort arguments. -/
def writeSmtSortArgs (args : List SmtSort) (out : String) : String :=
  match args with
  | [] => out
  | a :: rest => writeSmtSortArgs rest (writeSmtSort (out.push ' ') a)

end

/-- Append a sorted variable `(x S [:attr ...])`. -/
def writeSortedVar (out : String) (v : SortedVar) : String :=
  let out1 := writeSym (out.push '(') v.name
  let out2 := writeSmtSort (out1.push ' ') v.sort
  let out3 := v.attrs.foldl (fun acc a => writeAttr (acc.push ' ') a) out2
  out3.push ')'

/-- Append a qualified identifier (`id` or `(as id Sort)`). -/
def writeQualIdent (out : String) : QualIdent → String
  | .id name => writeIdent out name
  | .as name sort =>
    let out1 := writeIdent (out ++ "(as ") name
    (writeSmtSort (out1.push ' ') sort).push ')'

/-! ## 3. Literals, Patterns, and Terms -/

/-- Append a typed `Lit`. -/
def writeLit (out : String) : Lit → String
  | .int z => writeInt out z
  | .dec neg intPart frac =>
    let out1 := if neg then out.push '-' else out
    (writeNat out1 intPart).push '.' ++ frac
  | .rat num den =>
    writeNat ((writeInt out num).push '/') den
  | .bvBin w v => writeBinDigits (out ++ "#b") w v
  | .bvHex n v => writeHexDigits (out ++ "#x") n v
  | .str s => writeStringLit out s

/-- Append a `match` pattern. -/
def writePattern (out : String) : Pattern → String
  | .var name => writeSym out name
  | .ctor name args =>
    let out1 := writeSym (out.push '(') name
    let out2 := args.foldl (fun acc a => writeSym (acc.push ' ') a) out1
    out2.push ')'

/-- Keyword head string for a `BinderKind`. -/
def binderKindName : BinderKind → String
  | .forallK => "forall"
  | .existsK => "exists"
  | .lambdaK => "lambda"

mutual

/-- Append a `Term`. -/
def writeTerm (out : String) (t : Term) : String :=
  match t with
  | .lit l => writeLit out l
  | .qid q => writeQualIdent out q
  | .app fn args =>
    let out1 := writeQualIdent (out.push '(') fn
    (writeTermArgs args out1).push ')'
  | .hoApp fn args =>
    let out1 := writeTerm (out.push '(') fn
    (writeTermArgs args out1).push ')'
  | .letE binds body =>
    let out1 := (writeBindings true binds (out ++ "(let (")).push ')'
    (writeTerm (out1.push ' ') body).push ')'
  | .forallE vars body =>
    let out1 := writeParenSep (out ++ "(forall ") writeSortedVar vars
    (writeTerm (out1.push ' ') body).push ')'
  | .existsE vars body =>
    let out1 := writeParenSep (out ++ "(exists ") writeSortedVar vars
    (writeTerm (out1.push ' ') body).push ')'
  | .lambdaE vars body =>
    let out1 := writeParenSep (out ++ "(lambda ") writeSortedVar vars
    (writeTerm (out1.push ' ') body).push ')'
  | .binderTerm kind vars body =>
    let out1 := writeTerm (out.push '(' ++ binderKindName kind ++ " ") vars
    (writeTerm (out1.push ' ') body).push ')'
  | .annot body attrs =>
    let out1 := writeTerm (out ++ "(! ") body
    let out2 := attrs.foldl (fun acc a => writeAttr (acc.push ' ') a) out1
    out2.push ')'
  | .matchE scrut cases =>
    let out1 := writeTerm (out ++ "(match ") scrut
    let out2 := (writeMatchCases true cases (out1 ++ " (")).push ')'
    out2.push ')'

/-- Append space-prefixed argument terms. -/
def writeTermArgs (args : List Term) (out : String) : String :=
  match args with
  | [] => out
  | a :: rest => writeTermArgs rest (writeTerm (out.push ' ') a)

/-- Append `let` bindings `(x1 t1) (x2 t2) ...`. -/
def writeBindings (first : Bool) (binds : List (String × Term)) (out : String) : String :=
  match binds with
  | [] => out
  | (nm, val) :: rest =>
    let out1 := if first then out else out.push ' '
    let out2 := writeSym (out1.push '(') nm
    let out3 := (writeTerm (out2.push ' ') val).push ')'
    writeBindings false rest out3

/-- Append `match` cases `(p1 b1) (p2 b2) ...`. -/
def writeMatchCases (first : Bool) (cases : List (Pattern × Term)) (out : String) : String :=
  match cases with
  | [] => out
  | (pat, body) :: rest =>
    let out1 := if first then out else out.push ' '
    let out2 := writePattern (out1.push '(') pat
    let out3 := (writeTerm (out2.push ' ') body).push ')'
    writeMatchCases false rest out3

end

/-! ## 4. Commands and Scripts -/

/-- Append a CPC `step` or `step-pop` command. -/
def writeStepCmd (out : String) (kw : String) (d : StepData) : String :=
  let out1 := writeSym (out.push '(' ++ kw ++ " ") d.name
  let out2 := match d.conclusion with
    | none => out1
    | some c => writeTerm (out1.push ' ') c
  let out3 := writeSym (out2 ++ " :rule ") d.rule
  let out4 := match d.premises with
    | none => out3
    | some ps => writeParenSep (out3 ++ " :premises ") writeSym ps
  let out5 := match d.args with
    | none => out4
    | some as_ => writeParenSep (out4 ++ " :args ") writeTerm as_
  out5.push ')'

/-- Append a `declare-rule` clause. -/
def writeRuleClause (out : String) : RuleClause → String
  | .assumption t => writeTerm (out ++ ":assumption ") t
  | .premises ts => writeParenSep (out ++ ":premises ") writeTerm ts
  | .premiseList pat op =>
    let out1 := writeTerm (out ++ ":premise-list ") pat
    writeTerm (out1.push ' ') op
  | .args ts => writeParenSep (out ++ ":args ") writeTerm ts
  | .reqs pairs =>
    writeParenSep (out ++ ":reqs ")
      (fun acc p => (writeTerm ((writeTerm (acc.push '(') p.1).push ' ') p.2).push ')')
      pairs
  | .conclusion t => writeTerm (out ++ ":conclusion ") t
  | .conclusionExplicit t => writeTerm (out ++ ":conclusion-explicit ") t
  | .flag kw => out.push ':' ++ kw
  | .other kw val => writeSExpr (out.push ':' ++ kw ++ " ") val

/-- Append a datatype selector declaration. -/
def writeSelectorDecl (out : String) (s : SelectorDecl) : String :=
  let out1 := writeSym (out.push '(') s.name
  (writeSmtSort (out1.push ' ') s.sort).push ')'

/-- Append a datatype constructor declaration. -/
def writeCtorDecl (out : String) (c : CtorDecl) : String :=
  let out1 := writeSym (out.push '(') c.name
  let out2 := c.selectors.foldl (fun acc sel => writeSelectorDecl (acc.push ' ') sel) out1
  out2.push ')'

/-- Append a datatype declaration body. -/
def writeDatatypeDecl (out : String) (d : DatatypeDecl) : String :=
  if d.params.isEmpty then
    writeParenSep out writeCtorDecl d.ctors
  else
    let out1 := writeParenSep (out ++ "(par ") writeSym d.params
    (writeParenSep (out1.push ' ') writeCtorDecl d.ctors).push ')'

/-- Append a single top-level `Cmd`. -/
def writeCmd (out : String) : Cmd → String
  | .setLogic logic => (writeSym (out ++ "(set-logic ") logic).push ')'
  | .setInfo attr => (writeAttr (out ++ "(set-info ") attr).push ')'
  | .setOption attr => (writeAttr (out ++ "(set-option ") attr).push ')'
  | .declareSort nm ar =>
    (writeNat ((writeSym (out ++ "(declare-sort ") nm).push ' ') ar).push ')'
  | .defineSort nm ps body =>
    let out1 := writeSym (out ++ "(define-sort ") nm
    let out2 := writeParenSep (out1.push ' ') writeSym ps
    (writeSmtSort (out2.push ' ') body).push ')'
  | .declareConst nm s =>
    let out1 := writeSym (out ++ "(declare-const ") nm
    (writeSmtSort (out1.push ' ') s).push ')'
  | .declareFun nm argSorts retSort =>
    let out1 := writeSym (out ++ "(declare-fun ") nm
    let out2 := writeParenSep (out1.push ' ') writeSmtSort argSorts
    (writeSmtSort (out2.push ' ') retSort).push ')'
  | .defineConst nm s body =>
    let out1 := writeSym (out ++ "(define-const ") nm
    let out2 := writeSmtSort (out1.push ' ') s
    (writeTerm (out2.push ' ') body).push ')'
  | .defineFun nm ps retSort body =>
    let out1 := writeSym (out ++ "(define-fun ") nm
    let out2 := writeParenSep (out1.push ' ') writeSortedVar ps
    let out3 := writeSmtSort (out2.push ' ') retSort
    (writeTerm (out3.push ' ') body).push ')'
  | .defineFunRec nm ps retSort body =>
    let out1 := writeSym (out ++ "(define-fun-rec ") nm
    let out2 := writeParenSep (out1.push ' ') writeSortedVar ps
    let out3 := writeSmtSort (out2.push ' ') retSort
    (writeTerm (out3.push ' ') body).push ')'
  | .declareDatatype nm decl =>
    let out1 := writeSym (out ++ "(declare-datatype ") nm
    (writeDatatypeDecl (out1.push ' ') decl).push ')'
  | .declareDatatypes sorts decls =>
    let out1 := writeParenSep (out ++ "(declare-datatypes ")
      (fun acc p => (writeNat ((writeSym (acc.push '(') p.1).push ' ') p.2).push ')') sorts
    (writeParenSep (out1.push ' ') writeDatatypeDecl decls).push ')'
  | .assert t => (writeTerm (out ++ "(assert ") t).push ')'
  | .checkSat => out ++ "(check-sat)"
  | .checkSatAssuming ts =>
    (writeParenSep (out ++ "(check-sat-assuming ") writeTerm ts).push ')'
  | .getProof => out ++ "(get-proof)"
  | .getModel => out ++ "(get-model)"
  | .getUnsatCore => out ++ "(get-unsat-core)"
  | .getAssertions => out ++ "(get-assertions)"
  | .getValue ts => (writeParenSep (out ++ "(get-value ") writeTerm ts).push ')'
  | .eval t => (writeTerm (out ++ "(eval ") t).push ')'
  | .push none => out ++ "(push)"
  | .push (some n) => (writeNat (out ++ "(push ") n).push ')'
  | .pop none => out ++ "(pop)"
  | .pop (some n) => (writeNat (out ++ "(pop ") n).push ')'
  | .reset => out ++ "(reset)"
  | .resetAssertions => out ++ "(reset-assertions)"
  | .echo msg => (writeStringLit (out ++ "(echo ") msg).push ')'
  | .exit => out ++ "(exit)"
  | .includeFile path => (writeStringLit (out ++ "(include ") path).push ')'
  | .define nm ps body retSort? =>
    let out1 := writeSym (out ++ "(define ") nm
    let out2 := writeParenSep (out1.push ' ') writeSortedVar ps
    let out3 := writeTerm (out2.push ' ') body
    let out4 := match retSort? with
      | none => out3
      | some rs => writeSmtSort (out3 ++ " :type ") rs
    out4.push ')'
  | .assume nm f =>
    let out1 := writeSym (out ++ "(assume ") nm
    (writeTerm (out1.push ' ') f).push ')'
  | .assumePush nm f =>
    let out1 := writeSym (out ++ "(assume-push ") nm
    (writeTerm (out1.push ' ') f).push ')'
  | .step d => writeStepCmd out "step" d
  | .stepPop d => writeStepCmd out "step-pop" d
  | .declareRule nm ps cls =>
    let out1 := writeSym (out ++ "(declare-rule ") nm
    let out2 := writeParenSep (out1.push ' ') writeSortedVar ps
    let out3 := cls.foldl (fun acc c => writeRuleClause (acc.push ' ') c) out2
    out3.push ')'

/-- Append a full `Script`, one command per line. -/
def writeScript (out : String) (s : Script) : String :=
  let rec go (cmds : List Cmd) (acc : String) : String :=
    match cmds with
    | [] => acc
    | [c] => writeCmd acc c
    | c :: rest => go rest ((writeCmd acc c).push '\n')
  if s.wrapped then
    if s.cmds.isEmpty then out ++ "()"
    else (go s.cmds (out ++ "(\n")).push '\n' |>.push ')'
  else
    go s.cmds out

/-! ## 5. Top-Level Pretty-Printer & Round-Trip Entry Points -/

/-- Print a symbol with canonical SMT-LIB 2.6 quoting. -/
def printSym (s : String) : String := writeSym "" s

/-- Print a raw `SExpr`. -/
def printSExpr (e : SExpr) : String := writeSExpr "" e

/-- Print an `SmtSort`. -/
def printSmtSort (s : SmtSort) : String := writeSmtSort "" s

/-- Print a `Term`. -/
def printTerm (t : Term) : String := writeTerm "" t

/-- Print a single `Cmd`. -/
def printCmd (c : Cmd) : String := writeCmd "" c

/-- Print a full `Script`. -/
def printScript (s : Script) : String := writeScript "" s

/-- Check `parse ∘ print` AST round-trip fidelity on a `Script`. -/
def checkRoundTripScript (s : Script) : Bool :=
  match parseScript (printScript s) with
  | .ok s' => s' == s
  | .error _ => false

/-- Parse `bs`, print canonically, re-parse, and verify both AST equality (`s1 == s2`)
and canonical printer fixpoint (`p1 == p2`). -/
def checkRoundTripBytes (bs : ByteArray) : Except ParseError Bool := do
  let s1 ← parseScriptBytes bs
  let p1 := printScript s1
  let s2 ← parseScript p1
  let p2 := printScript s2
  .ok (s1 == s2 && p1 == p2)

/-- String convenience wrapper for `checkRoundTripBytes`. -/
def checkRoundTripSource (src : String) : Except ParseError Bool :=
  checkRoundTripBytes src.toUTF8

end

/-! ## 6. Verified Kernel Round-Trip Sanity Theorems (`<= std3`) -/

public section

/-- Canonical SMT-LIB 2.6 sort & constant declarations fixture. -/
def roundTripDeclsSmokeScript : Script :=
  { cmds :=
      [ .setLogic "ALL"
      , .declareSort "U" 1
      , .declareConst "x" (.id (.indexed "BitVec" [.num 8]))
      ]
  , wrapped := false
  }

/-- Canonical SMT-LIB 2.6 function declarations & definitions fixture. -/
def roundTripFunsSmokeScript : Script :=
  { cmds :=
      [ .declareFun "f" [.id (.simple "Int")] (.id (.simple "Bool"))
      , .defineFun "g" [⟨"n", .id (.simple "Int"), []⟩] (.id (.simple "Int"))
          (.call "+" [.sym "n", .lit (.int 1)])
      ]
  , wrapped := false
  }

/-- Canonical `#b`/`#x`, rational, decimal, and `@t` let-sharing fixture. -/
def roundTripLitsSmokeScript : Script :=
  { cmds :=
      [ .define "@t0" [] (.call "=" [.lit (.bvHex 2 0x0f), .lit (.bvBin 8 15)]) none
      , .assert (.call "=" [.lit (.rat (-5) 2), .lit (.dec true 2 "5")])
      ]
  , wrapped := false
  }

/-- Canonical CPC `assume-push`, quoted symbols, and `step-pop` fixture. -/
def roundTripScopeSmokeScript : Script :=
  { cmds :=
      [ .assumePush "@p0" (.call "=" [.sym "a b", .sym "let"])
      , .stepPop ⟨"@p2", none, "scope", some ["@p0"], none⟩
      ]
  , wrapped := false
  }

/-- Canonical CPC `step` with escaped string and indexed operator fixture. -/
def roundTripStepSmokeScript : Script :=
  { cmds :=
      [ .step ⟨"@p1", some (.lit (.str "a\"b")), "eval", some ["@a"],
          some [.app (.id (.indexed "extract" [.num 3, .num 0])) [.sym "x"]]⟩
      ]
  , wrapped := false
  }

/-- Canonical Eunoia `declare-rule` fixture. -/
def roundTripRuleSmokeScript : Script :=
  { cmds :=
      [ .declareRule "r1" [⟨"xs", .id (.simple "Bool"), [⟨"list", none⟩]⟩]
          [.premises [.sym "xs"], .conclusion (.sym "xs")]
      ]
  , wrapped := false
  }

/-- Kernel-checked `parse ∘ print` round-trip proof on `roundTripDeclsSmokeScript`. -/
theorem parseScript_printScript_decls_smoke :
    parseScript (printScript roundTripDeclsSmokeScript) = .ok roundTripDeclsSmokeScript := by
  rfl

/-- Kernel-checked `parse ∘ print` round-trip proof on `roundTripFunsSmokeScript`. -/
theorem parseScript_printScript_funs_smoke :
    parseScript (printScript roundTripFunsSmokeScript) = .ok roundTripFunsSmokeScript := by
  rfl

/-- Kernel-checked `parse ∘ print` round-trip proof on `roundTripLitsSmokeScript`. -/
theorem parseScript_printScript_lits_smoke :
    parseScript (printScript roundTripLitsSmokeScript) = .ok roundTripLitsSmokeScript := by
  rfl

/-- Kernel-checked `parse ∘ print` round-trip proof on `roundTripScopeSmokeScript`. -/
theorem parseScript_printScript_scope_smoke :
    parseScript (printScript roundTripScopeSmokeScript) = .ok roundTripScopeSmokeScript := by
  rfl

/-- Kernel-checked `parse ∘ print` round-trip proof on `roundTripStepSmokeScript`. -/
theorem parseScript_printScript_step_smoke :
    parseScript (printScript roundTripStepSmokeScript) = .ok roundTripStepSmokeScript := by
  rfl

/-- Kernel-checked `parse ∘ print` round-trip proof on `roundTripRuleSmokeScript`. -/
theorem parseScript_printScript_rule_smoke :
    parseScript (printScript roundTripRuleSmokeScript) = .ok roundTripRuleSmokeScript := by
  rfl

/-- Kernel-checked `parse ∘ print` round-trip proof on a wrapped `(get-proof)` script. -/
theorem parseScript_printScript_wrapped_smoke :
    let s : Script :=
      { cmds :=
          [ .declareConst "p" (.id (.simple "Bool"))
          , .assume "@p1" (.sym "p")
          , .step ⟨"@p2", none, "refl", none, some [.sym "p"]⟩
          ]
      , wrapped := true
      }
    parseScript (printScript s) = .ok s := by
  rfl

end

end LeanQbe.T.Examples.Cpc.Script
