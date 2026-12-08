/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public meta import Lean
public meta import LeanQbe.T.Examples.Quartz.Syntax
public meta import LeanQbe.T.Examples.Quartz.Transform

/-!
# Quartz Hardware Enum Elaborator (`quartz_enum!`)

Elaborates finite bit-encoded hardware enumerations:

```lean
quartz_enum! AluOp where
  | add
  | sub
  | bitAnd
  | bitOr
```
or with explicit bitwidth and/or tag codes:
```lean
quartz_enum! (width := 3) AluOp where
  | add := 0
  | sub := 1
  ...
```

Generates in the current namespace:
- `inductive E where | ... deriving DecidableEq, Repr, BEq`
- `E.width : Nat` and `E.qtype : QType` (`@[expose]` in public sections)
- `E.toQ : E → E.qtype.interp`, `E.ofQ : E.qtype.interp → E`
- `E.ofQ_toQ : ∀ x, E.ofQ (E.toQ x) = x` (zero-TCB kernel-checked theorem, never `@[expose]`)
- `E.toQ_ofQ : ∀ bv, E.toQ (E.ofQ bv) = bv` (when encoding is bijective and `width ≤ 6`)
- `E.qtype_wf : E.qtype.wf = true`
- Per-variant constants & predicates `E.val_<c>`, `E.expr_<c>`, `E.fnExpr_<c>`, `E.is_<c>`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Quartz.Elab

/-- Single variant entry inside `quartz_enum!`. -/
syntax qenumCtor := "| " ident (" := " num)?

/-- Optional explicit bitwidth header `(width := N)` for `quartz_enum!`. -/
syntax qenumWidthOpt := "(" &"width" " := " num ")"

/-- Declare a bit-encoded Quartz hardware enum with `qtype`, `toQ`/`ofQ`, round-trip theorems,
and expression helpers. -/
syntax (name := quartzEnumCmd) "quartz_enum! " (qenumWidthOpt)? ident " where " qenumCtor+ : command

end LeanQbe.T.Examples.Quartz.Elab

end

public meta section

namespace LeanQbe.T.Examples.Quartz.Elab

open Lean Meta Elab Command

private structure ParsedEnumCtor where
  name : Name
  rawName : String
  code : Nat
  deriving Inhabited

private def elabGeneratedEnumCmd (src : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command src "<quartz_enum!>" with
  | .ok stx => elabCommand stx
  | .error err =>
    throwError "quartz_enum!: generated Lean command failed to parse: {err}\n{src}"

private def computeMinEnumWidth (n : Nat) : Nat :=
  let w := QType.indexWidth n
  if w == 0 then 1 else w

@[command_elab quartzEnumCmd]
def elabQuartzEnum : CommandElab := fun stx => do
  match stx with
  | `(quartz_enum! $[$wOpt?]? $enumId:ident where $[$ctors:qenumCtor]*) =>
    if ctors.isEmpty then
      throwErrorAt stx "quartz_enum!: enum must have at least one variant"
    let enumName := enumId.getId.toString
    let mut parsed : Array ParsedEnumCtor := #[]
    let mut seenNames : Std.HashSet String := {}
    let mut seenCodes : Std.HashSet Nat := {}
    let mut nextCode : Nat := 0
    for c in ctors do
      match c with
      | `(qenumCtor| | $cid:ident := $kLit:num) =>
        let nm := cid.getId.toString
        if seenNames.contains nm then
          throwErrorAt cid "quartz_enum!: duplicate variant `{nm}`"
        let k := kLit.getNat
        if seenCodes.contains k then
          throwErrorAt kLit "quartz_enum!: duplicate encoding `{k}` for variant `{nm}`"
        seenNames := seenNames.insert nm
        seenCodes := seenCodes.insert k
        parsed := parsed.push { name := cid.getId, rawName := nm, code := k }
        nextCode := k + 1
      | `(qenumCtor| | $cid:ident) =>
        let nm := cid.getId.toString
        if seenNames.contains nm then
          throwErrorAt cid "quartz_enum!: duplicate variant `{nm}`"
        let k := nextCode
        if seenCodes.contains k then
          throwErrorAt cid "quartz_enum!: duplicate encoding `{k}` for variant `{nm}`"
        seenNames := seenNames.insert nm
        seenCodes := seenCodes.insert k
        parsed := parsed.push { name := cid.getId, rawName := nm, code := k }
        nextCode := k + 1
      | _ => throwErrorAt c "quartz_enum!: invalid variant syntax"
    let maxCode := parsed.foldl (fun acc c => max acc c.code) 0
    let autoWidth := computeMinEnumWidth (maxCode + 1)
    let width ← match wOpt? with
      | some wStx =>
        match wStx with
        | `(qenumWidthOpt| (width := $wLit:num)) =>
          let w := wLit.getNat
          if w == 0 then
            throwErrorAt wLit "quartz_enum!: width must be at least 1"
          for c in parsed do
            if c.code ≥ 2 ^ w then
              throwErrorAt wLit
                "quartz_enum!: variant `{c.rawName}` code {c.code} does not fit in width {w}"
          pure w
        | _ => throwErrorAt wStx "quartz_enum!: invalid width option"
      | none => pure autoWidth
    let qNs := "LeanQbe.T.Examples.Quartz"
    -- 1. Inductive declaration
    let ctorLines := parsed.toList.map (fun c => s!"  | {c.rawName}")
    let indSrc :=
      s!"inductive {enumName} where\n" ++
      "\n".intercalate ctorLines ++
      "\n  deriving DecidableEq, Repr, BEq"
    elabGeneratedEnumCmd indSrc
    let ns ← getCurrNamespace
    let env ← getEnv
    let pubName := ns ++ Name.mkSimple enumName
    let isPub := env.contains pubName
    let expPfx := if isPub then "@[expose] " else ""
    -- 2. Width, qtype, toQ, ofQ
    elabGeneratedEnumCmd s!"{expPfx}def {enumName}.width : Nat := {width}"
    elabGeneratedEnumCmd
      s!"{expPfx}def {enumName}.qtype : {qNs}.QType := {qNs}.QType.bits {width}"
    let toQArms := parsed.toList.map (fun c =>
      s!"  | .{c.rawName} => BitVec.ofNat {width} {c.code}")
    elabGeneratedEnumCmd <|
      s!"{expPfx}def {enumName}.toQ : {enumName} → ({enumName}.qtype).interp\n" ++
      "\n".intercalate toQArms
    let defaultCtor := parsed[0]!.rawName
    let ofQBody := parsed.toList.foldr
      (fun c acc =>
        s!"if bv == BitVec.ofNat {width} {c.code} then .{c.rawName} else {acc}")
      s!".{defaultCtor}"
    elabGeneratedEnumCmd <|
      s!"{expPfx}def {enumName}.ofQ (bv : BitVec {width}) : {enumName} :=\n  {ofQBody}"
    -- 3. Round-trip and wf theorems (never @[expose])
    elabGeneratedEnumCmd <|
      s!"theorem {enumName}.ofQ_toQ (x : {enumName}) :\n" ++
      s!"    {enumName}.ofQ ({enumName}.toQ x) = x := by\n" ++
      "  cases x <;> rfl"
    elabGeneratedEnumCmd <|
      s!"theorem {enumName}.qtype_wf : ({enumName}.qtype).wf = true := rfl"
    if parsed.size == 2 ^ width && width ≤ 6 then
      let mut allCovered := true
      for k in [:2 ^ width] do
        if !seenCodes.contains k then
          allCovered := false
      if allCovered then
        let mut proofLines : Array String := #[
          "  rcases bv with ⟨⟨n, hn⟩⟩"
        ]
        for _ in [:2 ^ width] do
          proofLines := proofLines.push "  cases n with"
          proofLines := proofLines.push "  | zero => rfl"
          proofLines := proofLines.push "  | succ n =>"
        proofLines := proofLines.push "  omega"
        elabGeneratedEnumCmd <|
          s!"theorem {enumName}.toQ_ofQ (bv : ({enumName}.qtype).interp) :\n" ++
          s!"    {enumName}.toQ ({enumName}.ofQ bv) = bv := by\n" ++
          "\n".intercalate proofLines.toList
    -- 4. Per-variant constants and expression helpers
    for c in parsed do
      elabGeneratedEnumCmd <|
        s!"{expPfx}def {enumName}.val_{c.rawName} : BitVec {width} := BitVec.ofNat {width} {c.code}"
      elabGeneratedEnumCmd <|
        s!"{expPfx}def {enumName}.expr_{c.rawName}\n" ++
        s!"    \{var : {qNs}.QType → Type} \{fn : {qNs}.QType → {qNs}.QType → Type} :\n" ++
        s!"    {qNs}.QExpr var fn {enumName}.qtype :=\n" ++
        s!"  .const (BitVec.ofNat {width} {c.code})"
      elabGeneratedEnumCmd <|
        s!"{expPfx}def {enumName}.fnExpr_{c.rawName} \{var : {qNs}.QType → Type} :\n" ++
        s!"    {qNs}.QFnExpr var {enumName}.qtype :=\n" ++
        s!"  .const (BitVec.ofNat {width} {c.code})"
      elabGeneratedEnumCmd <|
        s!"{expPfx}def {enumName}.is_{c.rawName} \{var : {qNs}.QType → Type}\n" ++
        s!"    (e : {qNs}.QFnExpr var {enumName}.qtype) : {qNs}.QFnExpr var .bool :=\n" ++
        s!"  .binop .eqBits e (.const (BitVec.ofNat {width} {c.code}))"
  | _ => throwUnsupportedSyntax

end LeanQbe.T.Examples.Quartz.Elab

end
