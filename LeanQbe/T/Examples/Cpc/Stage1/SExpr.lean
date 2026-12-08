/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Stage1.Lexer

/-!
# CPC Stage-1 Non-Recursive Streaming S-Expression Parser (`Cpc.Stage1.SExpr`)

Single-pass, explicit-stack `O(n)` S-expression reader built directly over
`Stage1.Lexer.nextToken`. Supports both streaming one top-level command at a time
(`nextSExpr`) and batch parsing (`parseAllSExprs`), with zero recursion on parenthesis
nesting depth.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Stage1

/-- Atomic S-expression leaf distinguishing bare symbols, `:keywords`, `|quoted|` symbols,
and `"..."` string literals. -/
public inductive Atom where
  | sym (s : String)
  | kw (name : String)
  | quoted (name : String)
  | str (chars : Array UInt32)
  deriving BEq, Repr, Inhabited

/-- Array-backed S-expression tree. -/
public inductive SExpr where
  | atom (a : Atom)
  | list (xs : Array SExpr)
  deriving BEq, Repr, Inhabited

namespace Atom

/-- Convert a non-string, non-keyword identifier (`sym` or `quoted`) to its symbol name. -/
public def identName? : Atom → Option String
  | .sym s => some s
  | .quoted s => some s
  | .kw _ | .str _ => none

/-- Render an `Atom` for diagnostic error messages. -/
public def render : Atom → String
  | .sym s => s
  | .kw k => s!":{k}"
  | .quoted q => s!"|{q}|"
  | .str cs => s!"<string len={cs.size}>"

end Atom

namespace SExpr

/-- Extract a bare `.sym` name if this `SExpr` is a plain symbol atom. -/
public def asSym? : SExpr → Option String
  | .atom (.sym s) => some s
  | _ => none

/-- Extract a symbol or `|quoted|` identifier name. -/
public def asIdent? : SExpr → Option String
  | .atom a => a.identName?
  | _ => none

/-- Extract a `:keyword` name (without leading `:`) if this `SExpr` is a keyword atom. -/
public def asKw? : SExpr → Option String
  | .atom (.kw k) => some k
  | _ => none

/-- Compact bounded diagnostic rendering of an `SExpr` (iterative / depth-bounded). -/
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

@[inline] private def atomOfNonParenTok? : Tok → Option Atom
  | .symbol s => some (.sym s)
  | .keyword k => some (.kw k)
  | .quotedSym q => some (.quoted q)
  | .strLit cs => some (.str cs)
  | .lparen | .rparen => none

/-- Read a single top-level `SExpr` from `bs` starting at `st`, using an explicit stack
of open list frames so arbitrary nesting depth uses `O(1)` C stack frames. Returns `none`
on clean EOF and fails closed on unmatched `)` or unclosed `(`. -/
public partial def nextSExpr (bs : ByteArray) (st : LexState := {}) :
    Except String (Option (SExpr × LexState)) := do
  match ← nextToken bs st with
  | none => return none
  | some (.rparen, _) =>
    throw s!"parse error at {st.line}:{st.col}: unexpected closing ')'"
  | some (tok, st1) =>
    match atomOfNonParenTok? tok with
    | some a => return some (.atom a, st1)
    | none =>
      -- `tok` is `.lparen`; drive explicit frame stack until matching outer `.rparen`.
      let openLine := st.line
      let openCol := st.col
      let mut stack : Array (Array SExpr) := #[#[]]
      let mut cur := st1
      while !stack.isEmpty do
        let prev := cur
        match ← nextToken bs cur with
        | none =>
          throw s!"parse error at {openLine}:{openCol}: unclosed '(' before end of input"
        | some (.lparen, cur') =>
          stack := stack.push #[]
          cur := cur'
        | some (.rparen, cur') =>
          let topIdx := stack.size - 1
          let completed := SExpr.list stack[topIdx]!
          stack := stack.pop
          cur := cur'
          if stack.isEmpty then
            return some (completed, cur)
          else
            let parentIdx := stack.size - 1
            let parent := stack[parentIdx]!.push completed
            stack := stack.set! parentIdx parent
        | some (t, cur') =>
          match atomOfNonParenTok? t with
          | some a =>
            let topIdx := stack.size - 1
            let top := stack[topIdx]!.push (.atom a)
            stack := stack.set! topIdx top
            cur := cur'
          | none =>
            throw s!"parse error at {prev.line}:{prev.col}: internal token dispatch error"
      throw "internal S-expression stack underflow"

/-- Parse all top-level S-expressions from a UTF-8 `ByteArray` in `O(n)` time. -/
public partial def parseAllSExprs (bs : ByteArray) : Except String (Array SExpr) := do
  let mut st : LexState := {}
  let mut out : Array SExpr := #[]
  while true do
    match ← nextSExpr bs st with
    | none => return out
    | some (e, st') =>
      out := out.push e
      st := st'
  return out

/-- Convenience helper to parse all top-level S-expressions from a `String`. -/
public def parseAllSExprsString (s : String) : Except String (Array SExpr) :=
  parseAllSExprs s.toUTF8

end LeanQbe.T.Examples.Cpc.Stage1
