/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Xed.Spec.Ast
public import LeanQbe.T.Examples.Xed.Spec.Lex
public import LeanQbe.T.Examples.Xed.Spec.InstParser

/-!
# Intel XED `NormSlice` Reflection Certificate Checker (`Db/NormSlice.lean`)

Single-pass linear reflection checker (`checkNormInstLines`, `checkNormInstBytes`)
connecting raw XED datafile slices (containing `#` comments, whitespace, and `\`
line continuations) to parsed `List InstItem` ASTs without running the full
recursive-descent parser inside Lean's kernel (§4.2 Theorem 4, §4.3).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Xed.Db.NormSlice

open LeanQbe.T.Examples.Xed.Spec
open LeanQbe.T.Examples.Xed.Spec.Lex
open LeanQbe.T.Examples.Xed.Spec.InstParser

/-- Single-pass linear certificate check verifying that normalizing `raw` produces
exactly the canonical pretty-printed lines of `items`. -/
@[expose] public def checkNormInstLines (raw : String) (items : List InstItem) : Bool :=
  preprocessString false raw == items.flatMap prettyInstItemLines

/-- Raw-`ByteArray` variant of `checkNormInstLines` via `ByteSlice` preprocessing. -/
@[expose] public def checkNormInstBytes (raw : ByteArray) (items : List InstItem) : Bool :=
  match preprocessBytes false raw with
  | .ok lines => lines == items.flatMap prettyInstItemLines
  | .error _ => false

/-- Theorem 4 (`NormSlice` Reflection Soundness, `<= std3`):
If `checkNormInstLines raw items = true` and `items` is well-formed, then
`parseInstItems raw = .ok items` — bypassing parser reduction inside Lean's kernel! -/
public theorem checkNormInstLines_sound {raw : String} {items : List InstItem}
    (hcert : checkNormInstLines raw items = true)
    (hwf : ∀ it ∈ items, InstItemWf it) :
    parseInstItems raw = .ok items := by
  unfold checkNormInstLines at hcert
  have heq : preprocessString false raw = items.flatMap prettyInstItemLines :=
    beq_iff_eq.mp hcert
  unfold parseInstItems
  rw [heq]
  exact parseInstLines_pretty items hwf ""

/-- ByteArray `NormSlice` reflection soundness (`<= std3`). -/
public theorem checkNormInstBytes_sound {raw : ByteArray} {items : List InstItem}
    (hcert : checkNormInstBytes raw items = true)
    (hwf : ∀ it ∈ items, InstItemWf it) :
    parseInstItemsBytes raw = .ok items := by
  unfold checkNormInstBytes at hcert
  unfold parseInstItemsBytes
  cases hp : preprocessBytes false raw with
  | error e => rw [hp] at hcert; cases hcert
  | ok lines =>
    rw [hp] at hcert
    have heq : lines = items.flatMap prettyInstItemLines := beq_iff_eq.mp hcert
    simp only [bind, Except.bind, heq]
    exact parseInstLines_pretty items hwf ""

end LeanQbe.T.Examples.Xed.Db.NormSlice
