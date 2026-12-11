/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Cpc.Script.Ast
import LeanQbe.T.Examples.Cpc.Script.Parse
import LeanQbe.T.Examples.Cpc.Script.Print
import LeanQbeTest.T.Common.StrUtil
meta import LeanQbe.T.Examples.Cpc.Script.Ast
meta import LeanQbe.T.Examples.Cpc.Script.Parse
meta import LeanQbe.T.Examples.Cpc.Script.Print
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbeTest.T.Common.StrUtil

/-!
# CPC Phase 0 PR 0.2 — `Cpc.Script` Lexer, Parser, Printer & Corpus Verification Suite

End-to-end verification of `LeanQbe.T.Examples.Cpc.Script.{Ast,Parse,Print}`:
1. Kernel-checked `<= std3` `parse ∘ print` round-trip theorems across SMT-LIB 2.6 + Eunoia/CPC
   commands, binders, datatypes, annotations, higher-order applications, and wrapped scripts.
2. Pure `#guard` unit & round-trip tests covering lexical predicates, line/col positions,
   comments, escaped strings, `|...|` quoted symbols, `#b`/`#x` bit-vectors, arbitrary-precision
   signed integers, decimals, rationals, indexed/qualified identifiers, `@t` let-sharing,
   Eunoia `(@list ...)` binders, `declare-rule`, and all command variants.
3. Fail-closed negative diagnostic tests (`errContains`) rejecting malformed tokens, leading-zero
   numerals, backslashes in quoted symbols, malformed S-expressions/commands, and unknown commands.
4. Full real cvc5 `smtlib-cpc-0.1.0` corpus parse + `parse ∘ print` round-trip + printer fixpoint
   check across 100% of checked-in `test/cpc/corpus` (`246/246` `.cpc` + `151/151` `.smt2`)
   or external `Cpc/corpus` (`352` `.cpc` + `174` `.smt2`, plus `9/9` examples & `1/1` `.smt2`).
5. Strict `<= std3` axiom audit and zero-compiler-import isolation check.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Cpc.ScriptParseTest

open LeanQbe.T.Examples.Cpc.Script

open LeanQbeTest.T.Common.StrUtil (strContains errContains)

private def okEq {α : Type} [BEq α] (res : Except ParseError α) (expected : α) : Bool :=
  match res with
  | .ok v => v == expected
  | .error _ => false

/-! ## 1. Kernel-Checked `parse ∘ print` Round-Trip Theorems (`<= std3`) -/

/-- `forall`, `lambda`, and higher-order application round-trip fixture. -/
def forallHoFixture : Script :=
  { cmds :=
      [ .assert (.forallE [⟨"x", .id (.simple "Int"), []⟩]
          (.hoApp (.lambdaE [⟨"y", .id (.simple "Int"), []⟩] (.sym "y")) [.sym "x"]))
      ]
  , wrapped := false
  }

theorem roundtrip_forall_ho :
    parseScript (printScript forallHoFixture) = .ok forallHoFixture := by
  rfl

/-- Eunoia `(@list ...)` binder round-trip fixture. -/
def binderTermFixture : Script :=
  { cmds :=
      [ .assert (.binderTerm .forallK (.call "@list" [.sym "@t1", .sym "@t2"]) (.sym "true"))
      ]
  , wrapped := false
  }

theorem roundtrip_binder_term :
    parseScript (printScript binderTermFixture) = .ok binderTermFixture := by
  rfl

/-- Parameterized datatype declaration round-trip fixture. -/
def datatypeFixture : Script :=
  { cmds :=
      [ .declareDatatype "Box" ⟨["A"], [⟨"mk", [⟨"v", .id (.simple "A")⟩]⟩]⟩
      ]
  , wrapped := false
  }

theorem roundtrip_datatype :
    parseScript (printScript datatypeFixture) = .ok datatypeFixture := by
  rfl

/-- `match` expression and `!` term annotation round-trip fixture. -/
def matchAnnotFixture : Script :=
  { cmds :=
      [ .assert (.annot
          (.matchE (.sym "p") [(.ctor "mk" ["v"], .sym "v"), (.var "w", .sym "w")])
          [⟨"named", some (.atom "a0" false)⟩])
      ]
  , wrapped := false
  }

theorem roundtrip_match_annot :
    parseScript (printScript matchAnnotFixture) = .ok matchAnnotFixture := by
  rfl

/-! ## 2. Pure `#guard` Unit Tests (Lexical, Literals, Terms, Commands, Round-Trip) -/

-- 2.1 Lexical predicates (`isSimpleSymbol`, `isReservedWord`)
#guard isSimpleSymbol "x"
#guard isSimpleSymbol "@t0"
#guard isSimpleSymbol "@list"
#guard isSimpleSymbol "=>"
#guard isSimpleSymbol "-"
#guard isSimpleSymbol "-1a"
#guard isSimpleSymbol "str.replace_all"
#guard !isSimpleSymbol ""
#guard !isSimpleSymbol "42"
#guard !isSimpleSymbol "-42"
#guard !isSimpleSymbol "-2.5"
#guard !isSimpleSymbol "-5/2"
#guard !isSimpleSymbol ":rule"
#guard !isSimpleSymbol "a b"
#guard !isSimpleSymbol "let"
#guard !isSimpleSymbol "_"
#guard !isSimpleSymbol "!"
#guard !isSimpleSymbol "as"
#guard !isSimpleSymbol "forall"
#guard !isSimpleSymbol "NUMERAL"

-- 2.2 Tokenizer positions, comments, quoted symbols, and escaped strings
#guard
  match tokenize "; header comment\n(assert |a b| \"x\"\"y\")" with
  | .ok toks =>
    toks.size == 5 &&
    toks[0]! == ⟨.lparen, ⟨17, 2, 1⟩⟩ &&
    toks[1]! == ⟨.atom "assert", ⟨18, 2, 2⟩⟩ &&
    toks[2]! == ⟨.qsym "a b", ⟨25, 2, 9⟩⟩ &&
    toks[3]! == ⟨.str "x\"y", ⟨31, 2, 15⟩⟩ &&
    toks[4]! == ⟨.rparen, ⟨37, 2, 21⟩⟩
  | .error _ => false

-- 2.3 Literals: signed integers (incl. >64-bit), decimals, rationals, `#b`, `#x`, strings
#guard okEq (parseTermStr "0") (.lit (.int 0))
#guard okEq (parseTermStr "-0") (.lit (.int 0))
#guard okEq (parseTermStr "42") (.lit (.int 42))
#guard okEq (parseTermStr "-42") (.lit (.int (-42)))
#guard okEq (parseTermStr "340282366920938463463374607431768211456")
  (.lit (.int 340282366920938463463374607431768211456))
#guard okEq (parseTermStr "-340282366920938463463374607431768211456")
  (.lit (.int (-340282366920938463463374607431768211456)))
#guard okEq (parseTermStr "2.6") (.lit (.dec false 2 "6"))
#guard okEq (parseTermStr "0.0050") (.lit (.dec false 0 "0050"))
#guard okEq (parseTermStr "-0.25") (.lit (.dec true 0 "25"))
#guard okEq (parseTermStr "5/2") (.lit (.rat 5 2))
#guard okEq (parseTermStr "-5/2") (.lit (.rat (-5) 2))
#guard okEq (parseTermStr "3/1") (.lit (.rat 3 1))
#guard okEq (parseTermStr "#b00101") (.lit (.bvBin 5 5))
#guard okEq (parseTermStr "#x0fA0") (.lit (.bvHex 4 0x0fa0))
#guard okEq (parseTermStr "\"hello \"\"world\"\"\"") (.lit (.str "hello \"world\""))

-- Bit-vector width/value helpers & hex canonicalization
#guard (Lit.bvBin 5 5).bvWidth? == some 5
#guard (Lit.bvHex 4 0x0fa0).bvWidth? == some 16
#guard (Lit.bvHex 4 0x0fa0).bvVal? == some 0x0fa0
#guard printTerm (.lit (.bvHex 4 0x0fa0)) == "#x0fa0"
#guard printTerm (.lit (.bvBin 5 5)) == "#b00101"
#guard printTerm (.lit (.dec false 0 "0050")) == "0.0050"
#guard printTerm (.lit (.dec true 0 "25")) == "-0.25"

-- 2.4 Indexed & sort-qualified identifiers and sorts
#guard okEq (parseSmtSortStr "(_ BitVec 64)") (.id (.indexed "BitVec" [.num 64]))
#guard okEq (parseSmtSortStr "(Array (_ BitVec 32) Real)")
  (.app (.simple "Array") [.id (.indexed "BitVec" [.num 32]), .id (.simple "Real")])
#guard okEq (parseTermStr "(_ bv15 8)") (.qid (.id (.indexed "bv15" [.num 8])))
#guard okEq (parseTermStr "(_ char sym_idx)") (.qid (.id (.indexed "char" [.sym "sym_idx"])))
#guard okEq (parseTermStr "(as nil (List Int))")
  (.qid (.as (.simple "nil") (.app (.simple "List") [.id (.simple "Int")])))
#guard okEq (parseTermStr "((as const (Array Int Bool)) false)")
  (.app (.as (.simple "const")
    (.app (.simple "Array") [.id (.simple "Int"), .id (.simple "Bool")]))
    [.sym "false"])
#guard (@Term.sym "@t42").isShareRef
#guard !(@Term.sym "x").isShareRef

-- 2.5 Full multi-command SMT-LIB 2.6 + Eunoia/CPC round-trip & fixpoint check
def fullCoverageSource : String :=
  String.intercalate "\n"
    [ "(set-logic ALL)"
    , "(set-info :smt-lib-version 2.6)"
    , "(set-info :flag-only)"
    , "(set-option :produce-proofs true)"
    , "(include \"theories/Ints.eo\")"
    , "(declare-sort U 1)"
    , "(define-sort Word () (_ BitVec 32))"
    , "(declare-const a Word)"
    , "(declare-fun f (Int (U Bool)) Real)"
    , "(define-const c0 Int -17)"
    , "(define-fun add1 ((n Int)) Int (+ n 1))"
    , "(define-fun-rec fact ((n Int)) Int (ite (<= n 1) 1 (* n (fact (- n 1)))))"
    , "(declare-datatype Opt (par (T) ((none) (some (val T)))))"
    , "(declare-datatypes ((Tree 1) (Forest 1))"
    , "  ((par (X) ((leaf (v X)) (node (kids (Forest X)))))"
    , "   (par (X) ((fnil) (fcons (hd (Tree X)) (tl (Forest X)))))))"
    , "(define @t0 () (= #x00ff #b0000000011111111))"
    , "(define @id ((x Int)) x :type Int)"
    , "(assert (let ((u 5/2) (v -2.5)) (= u v)))"
    , "(assert (forall ((x Int)) (exists ((y Int)) (>= (+ x y) 0))))"
    , "(assert (forall (@list @t0) (! (=> @t0 true) :named ax0 :keep)))"
    , "(assert (= ((lambda ((z Int)) (+ z 2)) 40) 42))"
    , "(assert (= (match o ((none 0) ((some k) k))) 0))"
    , "(assert (= |quoted sym| |let|))"
    , "(push)"
    , "(push 2)"
    , "(check-sat-assuming (@t0 true))"
    , "(check-sat)"
    , "(get-proof)"
    , "(get-model)"
    , "(get-unsat-core)"
    , "(get-assertions)"
    , "(get-value (a c0))"
    , "(eval (+ 1 2))"
    , "(pop 2)"
    , "(pop)"
    , "(assume @a0 @t0)"
    , "(assume-push @p0 (not @t0))"
    , "(step @s1 (= \"a\"\"b\" \"a\"\"b\") :rule refl :args (\"a\"\"b\"))"
    , "(step @s2 :rule contra :premises (@a0 @p0))"
    , "(step-pop @s3 (=> (not @t0) false) :rule scope :premises (@s2))"
    , "(declare-rule custom_and ((F Bool :list) (G Bool))"
    , "  :assumption G"
    , "  :premises (F)"
    , "  :premise-list F and"
    , "  :args (G)"
    , "  :reqs (((not G) false))"
    , "  :conclusion G"
    , "  :conclusion-explicit G"
    , "  :opaque"
    , "  :tag (meta 1))"
    , "(echo \"done\")"
    , "(reset-assertions)"
    , "(reset)"
    , "(exit)"
    ]

#guard okEq (checkRoundTripSource fullCoverageSource) true

#guard
  match parseScript fullCoverageSource with
  | .ok sc =>
    sc.cmds.length == 44 &&
    !sc.wrapped &&
    sc.cmds.any Cmd.isLetShare
  | .error _ => false

-- Wrapped `(get-proof)` script round-trip
#guard
  okEq (checkRoundTripSource
    "(\n(declare-const p Bool)\n(assume @a p)\n(step @s false :rule trust)\n)") true

/-! ## 3. Fail-Closed Negative Diagnostic Tests (`#guard errContains`) -/

#guard errContains (parseScript "(assert \"unterminated)") "unterminated string literal"
#guard errContains (parseScript "(assert |unterminated)") "unterminated quoted symbol"
#guard errContains (parseScript "(assert |bad\\slash|)") "backslash"
#guard errContains (parseScript "(assert (= 1 2)") "unclosed '('"
#guard errContains (parseScript "(assert (= 1 2)))") "unexpected ')'"
#guard errContains (parseScript "(assert (= 01 1))") "leading zero in numeral"
#guard errContains (parseScript "(assert (= -01 -1))") "leading zero in numeral"
#guard errContains (parseScript "(assert (= 01.5 1.5))") "leading zero in decimal"
#guard errContains (parseScript "(assert (= 01/2 1/2))") "leading zero in rational numerator"
#guard errContains (parseScript "(assert (= 1/02 1/2))") "leading zero in rational denominator"
#guard errContains (parseScript "(assert (= 5/0 0))") "zero denominator"
#guard errContains (parseScript "(assert (= #b012 #b010))") "invalid binary bit-vector"
#guard errContains (parseScript "(assert (= #x0g #x0f))") "invalid hex bit-vector"
#guard errContains (parseScript "(assert (= #oct77 0))") "unsupported '#' literal"
#guard errContains (parseScript "(assert ())") "empty list is not a valid term"
#guard errContains (parseScript "(assert (_ extract))") "requires at least one index"
#guard errContains (parseScript "(assert (as nil))") "malformed qualified identifier"
#guard errContains (parseScript "(assert (let (x 1) x))") "expected let binding"
#guard errContains (parseScript "(assert (! true))") "requires at least one attribute"
#guard errContains (parseScript "(assert (match x ()))") "requires at least one case"
#guard errContains (parseScript "(declare-const x ())") "empty list is not a valid sort"
#guard errContains (parseScript "(step @p1 false)") "missing required ':rule'"
#guard errContains (parseScript "(step @p1 :rule refl :rule symm)") "duplicate ':rule'"
#guard errContains (parseScript "(step @p1 :rule refl :premises (@a) :premises (@b))")
  "duplicate ':premises'"
#guard errContains (parseScript "(step @p1 :rule refl :args (1) :args (2))") "duplicate ':args'"
#guard errContains (parseScript "(step @p1 :rule refl :bogus (1))") "unknown step clause"
#guard errContains (parseScript "(declare-const x)") "malformed 'declare-const'"
#guard errContains (parseScript "(completely-unknown-cmd 1 2)") "unknown command"
#guard errContains (parseScript "bare_top_level_atom") "expected command S-expression"

/-! ## 4. Full Real cvc5 `smtlib-cpc-0.1.0` Corpus Parse & Round-Trip Verification -/

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

/-- Default read-only cvc5 `smtlib-cpc-0.1.0` study corpus location. -/
private meta def defaultScratchCorpusDir : System.FilePath :=
  "/usr/local/google/home/andreser/.gemini/jetski/brain/" ++
    "ad74adeb-c945-4c68-8e5a-2fcbac9e36e8/scratch/cpc_study/src/smtlib-cpc-0.1.0"

/-- Resolve corpus root from `$CPC_CORPUS_DIR`, repo `test/cpc/corpus`, or study scratch path. -/
private meta def resolveCorpusRoot? : IO (Option System.FilePath) := do
  if let some envDir ← IO.getEnv "CPC_CORPUS_DIR" then
    let p : System.FilePath := envDir
    if ← p.pathExists then
      return some p
    throw (IO.userError s!"CPC_CORPUS_DIR='{envDir}' does not exist")
  let repoCorpus : System.FilePath := "test/cpc/corpus"
  if ← repoCorpus.pathExists then
    return some repoCorpus
  if ← defaultScratchCorpusDir.pathExists then
    return some defaultScratchCorpusDir
  return none

/-- Collect all `.cpc` and `.smt2` files recursively under `dir`, sorted deterministically. -/
private meta def collectCorpusFiles (dir : System.FilePath) :
    Nat → IO (Array System.FilePath × Array System.FilePath)
  | 0 => pure (#[], #[])
  | depth + 1 => do
    let mut cpcs : Array System.FilePath := #[]
    let mut smt2s : Array System.FilePath := #[]
    let entries ← dir.readDir
    let sorted := entries.qsort fun a b => a.fileName < b.fileName
    for entry in sorted do
      let p := entry.path
      if ← p.isDir then
        let (subCpcs, subSmt2s) ← collectCorpusFiles p depth
        cpcs := cpcs ++ subCpcs
        smt2s := smt2s ++ subSmt2s
      else
        match p.extension with
        | some "cpc" => cpcs := cpcs.push p
        | some "smt2" => smt2s := smt2s.push p
        | _ => pure ()
    return (cpcs, smt2s)

/-- Verify a single `.cpc` or `.smt2` file parses cleanly and satisfies `parse ∘ print`
AST round-trip (`s1 == s2`) + canonical printer fixpoint (`p1 == p2`). Returns command count. -/
private meta def verifyOneCorpusFile (p : System.FilePath) : IO Nat := do
  let raw ← IO.FS.readBinFile p
  let s1 ←
    match parseScriptBytes raw with
    | .ok s => pure s
    | .error err =>
      throw (IO.userError s!"[PARSE FAIL] {p}: {err}")
  let p1 := printScript s1
  let s2 ←
    match parseScript p1 with
    | .ok s => pure s
    | .error err =>
      throw (IO.userError s!"[RE-PARSE FAIL] {p}: {err}")
  if s1 != s2 then
    throw (IO.userError s!"[AST ROUND-TRIP MISMATCH] {p}")
  let p2 := printScript s2
  if p1 != p2 then
    throw (IO.userError s!"[PRINTER FIXPOINT MISMATCH] {p}")
  return s1.cmds.length

/-- Run full corpus parse + round-trip verification across `test/cpc/corpus` (246 `.cpc` + 151
`.smt2`) or external `Cpc/corpus` (352 `.cpc` + 174 `.smt2`) and any `examples/` scripts. -/
private meta def runCorpusVerification : IO Unit := do
  let some root ← resolveCorpusRoot?
    | throw (IO.userError
        "CPC corpus directory not found (checked $CPC_CORPUS_DIR, test/cpc/corpus, and scratch)")
  let subCorpus := root / "Cpc" / "corpus"
  let hasSubCorpus ← subCorpus.pathExists
  let primaryDir := if hasSubCorpus then subCorpus else root
  let (corpusCpcs, corpusSmt2s) ← collectCorpusFiles primaryDir 16
  if corpusCpcs.size < 246 then
    throw (IO.userError
      s!"expected at least 246 .cpc files in {primaryDir}, found {corpusCpcs.size}")
  if corpusSmt2s.size < 151 then
    throw (IO.userError
      s!"expected at least 151 .smt2 files in {primaryDir}, found {corpusSmt2s.size}")
  let mut cpcCmds : Nat := 0
  for f in corpusCpcs do
    cpcCmds := cpcCmds + (← verifyOneCorpusFile f)
  let mut smt2Cmds : Nat := 0
  for f in corpusSmt2s do
    smt2Cmds := smt2Cmds + (← verifyOneCorpusFile f)
  -- Also verify `examples/*.{cpc,smt2}` when rooted at `smtlib-cpc-0.1.0`
  let examplesDir := root / "examples"
  let mut exCount : Nat := 0
  if hasSubCorpus && (← examplesDir.pathExists) then
    let (exCpcs, exSmt2s) ← collectCorpusFiles examplesDir 16
    for f in exCpcs ++ exSmt2s do
      let _ ← verifyOneCorpusFile f
      exCount := exCount + 1
  IO.println (s!"CPC PR 0.2 corpus OK: {corpusCpcs.size}/{corpusCpcs.size} .cpc " ++
    s!"({cpcCmds} cmds) + {corpusSmt2s.size}/{corpusSmt2s.size} .smt2 " ++
    s!"({smt2Cmds} cmds) + {exCount} examples parsed & round-tripped cleanly!")

#eval show IO Unit from runCorpusVerification

/-! ## 5. Strict `<= std3` Axiom Audit & Zero-Compiler-Import Isolation Check -/

private meta def isForbiddenCompilerOrSiblingCpcMod (m : Name) : Bool :=
  let s := m.toString
  if !s.startsWith "LeanQbe." then false
  else !s.startsWith "LeanQbe.T.Examples.Cpc.Script."

#eval show CoreM Unit from do
  checkDeclsStd3
    [ ``LeanQbe.T.Examples.Cpc.Script.parseScript_printScript_decls_smoke
    , ``LeanQbe.T.Examples.Cpc.Script.parseScript_printScript_funs_smoke
    , ``LeanQbe.T.Examples.Cpc.Script.parseScript_printScript_lits_smoke
    , ``LeanQbe.T.Examples.Cpc.Script.parseScript_printScript_scope_smoke
    , ``LeanQbe.T.Examples.Cpc.Script.parseScript_printScript_step_smoke
    , ``LeanQbe.T.Examples.Cpc.Script.parseScript_printScript_rule_smoke
    , ``LeanQbe.T.Examples.Cpc.Script.parseScript_printScript_wrapped_smoke
    , ``roundtrip_forall_ho
    , ``roundtrip_binder_term
    , ``roundtrip_datatype
    , ``roundtrip_match_annot
    ]
  -- Verify `Cpc.Script.{Ast,Parse,Print}` import ZERO `LeanQbe` compiler, C0, Wire, or SmtLib2 mods
  let env ← getEnv
  for modName in
      [ `LeanQbe.T.Examples.Cpc.Script.Ast
      , `LeanQbe.T.Examples.Cpc.Script.Parse
      , `LeanQbe.T.Examples.Cpc.Script.Print
      ] do
    let some idx := env.getModuleIdx? modName
      | throwError "missing module {modName} in environment"
    let imps := env.header.moduleData[idx.toNat]!.imports.map (·.module)
    checkNoForbiddenMods modName.toString imps isForbiddenCompilerOrSiblingCpcMod

end

end LeanQbeTest.T.Cpc.ScriptParseTest
