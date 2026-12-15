module

/-
Kraken Parser - Shared Assembly Syntax Infrastructure

Building blocks shared by the embedded assembly syntax categories and their elaborators
(`Kraken.X64.Parser`, `Kraken.AArch64.Parser`): the identifier token, elaboration helpers and assembly
preprocessing, together with the keyword-family commands of `Kraken.SyntaxAffixed`.
-/

public import Lean
public meta import Lean
public import Kraken.ForLean
public meta import Kraken.ForLean
public import Kraken.SyntaxAffixed
public meta import Kraken.SyntaxAffixed

open Lean

namespace Kraken.Parser

-- ============================================================================
-- Assembly Identifier Token
-- ============================================================================

public meta section

open Lean.Parser in
/-- Assembly identifier (`[a-zA-Z_.][a-zA-Z0-9_.]*`), defined via Lean's character combinators. -/
def asmIdentToken : Parser := {
  fn := rawFn (satisfyFn (fun c => c.isAlpha || c == '_' || c == '.') "identifier" >>
               takeWhileFn (fun c => c.isAlphanum || c == '_' || c == '.'))
              (trailingWs := true)
}

@[combinator_formatter asmIdentToken]
def asmIdentToken.formatter : PrettyPrinter.Formatter := PrettyPrinter.Formatter.visitAtom Name.anonymous

@[combinator_parenthesizer asmIdentToken]
def asmIdentToken.parenthesizer : PrettyPrinter.Parenthesizer := PrettyPrinter.Parenthesizer.visitToken

end

public section

/-- Extract the raw assembly identifier string from an `asmIdentToken` syntax node. -/
def getAsmIdent (stx : Syntax) : Elab.TermElabM String := withRef stx do
  match stx with
  | .node _ _ #[.atom _ s] => pure s
  | _ => throwError "expected assembly identifier"

/-- The value of a `num` literal as GNU as reads it (https://sourceware.org/binutils/docs/as/Integers.html).
    Careful: Unlike Lean, GNU as reads `033` as octal. -/
def getAsmNat (n : TSyntax `num) : Nat :=
  match (n.raw.isLit? numLitKind).map String.toList with
  | some ('0' :: digits@(_ :: _)) =>
    if digits.all (fun c => '0' ≤ c && c ≤ '7') then
      digits.foldl (fun acc c => 8 * acc + (c.toNat - '0'.toNat)) 0
    else n.getNat
  | _ => n.getNat

/-- Whether `s` is a valid assembly identifier token (`[a-zA-Z_.][a-zA-Z0-9_.]*`). -/
def isAsmIdent (s : String) : Bool :=
  match s.toList with
  | c :: cs => (c.isAlpha || c == '_' || c == '.') && cs.all (fun c => c.isAlphanum || c == '_' || c == '.')
  | [] => false

end

-- ============================================================================
-- Assembly Preprocessing
-- ============================================================================

/-- Replace line comments introduced by `marker` with Lean `--` comments, so that they are preserved
    as trivia in the parsed `Syntax`. -/
public def replaceLineComments (marker : String) (input : String) : String :=
  "\n".intercalate <| input.splitOn "\n" |>.map fun line =>
    match line.splitOn marker with
    | [] => ""
    | code :: rest => if rest.isEmpty then code else code ++ "--" ++ marker.intercalate rest

/-- Drop assembler directives (lines starting with `.`, other than labels such as `.LBB0_1:`), which
    Kraken does not model, so that compiler-generated `.S` files can be parsed as-is. -/
public def stripDirectives (content : String) : String :=
  "\n".intercalate <| content.splitOn "\n" |>.filter fun line =>
    let line := line.trimAsciiStart.toString
    !line.startsWith "." || line.any (· == ':')

/-- The statements of a line of x64 assembly: the line without its `#` comment, split at `;`,
    outside of string literals. -/
private def splitStatements (line : String) : List String := Id.run do
  let mut stmts := #[]
  let mut cur := ""
  let mut inString := false
  let mut escaped := false
  for c in line.toList do
    if inString then
      cur := cur.push c
      if escaped then escaped := false
      else if c == '\\' then escaped := true
      else if c == '"' then inString := false
    else if c == '#' then break
    else if c == ';' then
      stmts := stmts.push cur
      cur := ""
    else
      cur := cur.push c
      if c == '"' then inString := true
  return (stmts.push cur).toList.map (·.trimAscii.toString)

/-- The number of labels (`name:`, possibly with whitespace before the colon) at the start of
    `stmt`, and the rest of `stmt`. -/
private partial def splitLabels (stmt : String) : Nat × String :=
  let name := stmt.takeWhile (fun c => c.isAlphanum || c == '_' || c == '.') |>.toString
  let rest := (stmt.drop name.length).trimAsciiStart.toString
  if !name.isEmpty && rest.startsWith ":" then
    let (n, rest) := splitLabels (rest.drop 1).trimAsciiStart.toString
    (n + 1, rest)
  else (0, stmt)

/-- The words of a directive statement, separated by whitespace and commas. -/
private def directiveWords (directive : String) : List String :=
  directive.split (fun c => c.isWhitespace || c == ',') |>.toList |>.map (·.toString) |>.filter
    (· != "")

/-- Whether `directive` (an assembler directive statement) switches to `.note.GNU-stack`. -/
private def isNoteGnuStack (directive : String) : Bool :=
  (directiveWords directive).take 2 == [".section", ".note.GNU-stack"]

/-- Whether `directive` (an assembler directive statement, without comment) only carries symbol,
    debug or toolchain metadata, so that dropping it does not change the instructions and data that
    Kraken models nor their layout:
    * `.text` without a subsection, `.globl`, `.type`, `.size`, `.file`, `.ident`, `.addrsig` and
      `.addrsig_sym`;
    * `.loc` without a `view` (which can define a symbol);
    * the call frame information directives `.cfi_startproc`, `.cfi_endproc`, `.cfi_sections`,
      `.cfi_def_cfa`, `.cfi_def_cfa_offset`, `.cfi_def_cfa_register`, `.cfi_adjust_cfa_offset`,
      `.cfi_offset`, `.cfi_rel_offset`, `.cfi_register`, `.cfi_restore`, `.cfi_undefined`,
      `.cfi_same_value`, `.cfi_remember_state`, `.cfi_restore_state` and `.cfi_escape`;
    * `.section .note.GNU-stack`, which `stripDirectivesStrict` only accepts after the code.

    Alignment directives such as `.p2align` change the layout, so they are not semantics-free. -/
public def isSemanticsFreeDirective (directive : String) : Bool :=
  match directiveWords directive with
  | [".text"] => true
  | ".loc" :: args => !args.contains "view"
  | name :: _ =>
    [".globl", ".type", ".size", ".file", ".ident", ".addrsig", ".addrsig_sym",
      ".cfi_startproc", ".cfi_endproc", ".cfi_sections", ".cfi_def_cfa", ".cfi_def_cfa_offset",
      ".cfi_def_cfa_register", ".cfi_adjust_cfa_offset", ".cfi_offset", ".cfi_rel_offset",
      ".cfi_register", ".cfi_restore", ".cfi_undefined", ".cfi_same_value", ".cfi_remember_state",
      ".cfi_restore_state", ".cfi_escape"].contains name || isNoteGnuStack directive
  | [] => false

/-- Like `stripDirectives` for x64 assembly, but only drop the directives that `isDropped` accepts
    (by default, the semantics-free ones, see `isSemanticsFreeDirective`), and fail naming, with
    their line numbers, the other directives, the directives on a line with other statements
    (labels or `;`-separated statements), and any statement after `.section .note.GNU-stack`, so
    that nothing is silently ignored. Dropped lines are replaced with empty lines, which preserves
    line numbers. -/
public def stripDirectivesStrict (content : String) (isDropped := isSemanticsFreeDirective) :
    Except String String := do
  let mut kept := #[]
  let mut errors := #[]
  let mut afterNote := false
  for (line, i) in (content.splitOn "\n").zipIdx 1 do
    let stmts := splitStatements line |>.map splitLabels |>.filter (· != (0, ""))
    match stmts with
    | [(0, d)] =>
      if d.startsWith "." then
        if !isDropped d then
          errors := errors.push s!"line {i}: unsupported directive: {d}"
        afterNote := afterNote || isNoteGnuStack d
        kept := kept.push ""
        continue
    | _ => pure ()
    if stmts.any (·.2.startsWith ".") then
      errors := errors.push
        s!"line {i}: directive on a line with other statements: {line.trimAscii}"
    else if afterNote && !stmts.isEmpty then
      errors := errors.push s!"line {i}: statement after .section .note.GNU-stack: {line.trimAscii}"
    kept := kept.push line
  unless errors.isEmpty do
    throw ("\n".intercalate errors.toList)
  return "\n".intercalate kept.toList

end Kraken.Parser
