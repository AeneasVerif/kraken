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

/-- Replace tabs, which GNU as reads as whitespace but Lean's tokenizer rejects, with spaces, except in
    antiquotations `❰...❱` and in `--` comments. -/
public def replaceTabs (input : String) : String := Id.run do
  let mut out := ""
  let mut depth := 0
  let mut comment := false
  let mut prev := ' '
  for c in input.toList do
    if comment then
      if c == '\n' then comment := false
    else if c == '❰' then depth := depth + 1
    else if c == '❱' && depth > 0 then depth := depth - 1
    else if depth == 0 && prev == '-' && c == '-' then comment := true
    out := out.push (if c == '\t' && depth == 0 && !comment then ' ' else c)
    prev := c
  return out

/-- Drop assembler directives (lines starting with `.`, other than labels such as `.LBB0_1:`), which
    Kraken does not model, so that compiler-generated `.S` files can be parsed as-is. The directive
    `.tlsdesccall` is dropped even with a colon in its comment, but not the label
    `.tlsdesccall :`. -/
public def stripDirectives (content : String) : String :=
  "\n".intercalate <| content.splitOn "\n" |>.filter fun line =>
    let line := line.trimAsciiStart.toString
    let (word, rest) := line.toList.span (!·.isWhitespace)
    let tlsdesccall :=
      String.ofList word == ".tlsdesccall" && (rest.dropWhile Char.isWhitespace).head? != some ':'
    !line.startsWith "." || (line.any (· == ':') && !tlsdesccall)

end Kraken.Parser
