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
set_option compiler.extract_closed false
set_option genInjectivity false
set_option genSizeOf false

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

meta section

namespace LeanQbe.T.Examples.Quartz.Elab

open Lean Meta Elab Command

private def hasEnumKey (nm : String) (k : Nat) (byCode : Bool) : List (String × Nat) → Bool
  | [] => false
  | (n, c) :: rest => (if byCode then c == k else n == nm) || hasEnumKey nm k byCode rest

private def parseEnumCtors (nextCode maxCode : Nat) (acc : List (String × Nat)) :
    List Syntax → Except (Syntax × String) (Nat × List (String × Nat))
  | [] => .ok (maxCode, acc.reverse)
  | c :: rest =>
    let cid := c.getArg 1
    if !c.isOfKind ``qenumCtor || c.getNumArgs != 3 || !cid.isIdent then
      .error (c, "quartz_enum!: invalid variant syntax")
    else
      let nm := cid.getId.toString
      if hasEnumKey nm 0 false acc then .error (cid, s!"quartz_enum!: duplicate variant `{nm}`")
      else
        let opt := c.getArg 2
        let codeRef? : Option (Nat × Syntax) :=
          if opt.isNone then some (nextCode, cid)
          else if opt.getNumArgs == 2 then
            let kStx := opt.getArg 1
            kStx.isNatLit?.map fun k => (k, kStx)
          else none
        match codeRef? with
        | none => .error (c, "quartz_enum!: invalid variant syntax")
        | some (k, kRef) =>
          if hasEnumKey "" k true acc then
            .error (kRef, s!"quartz_enum!: duplicate encoding `{k}` for variant `{nm}`")
          else parseEnumCtors (k + 1) (if k > maxCode then k else maxCode) ((nm, k) :: acc) rest

private def checkCodesFit (w lim : Nat) (wLit : Syntax) :
    List (String × Nat) → Except (Syntax × String) Nat
  | [] => .ok w
  | (nm, k) :: rest =>
    if k ≥ lim then
      .error (wLit, s!"quartz_enum!: variant `{nm}` code {k} does not fit in width {w}")
    else checkCodesFit w lim wLit rest

private def parseEnumSpec (stx : Syntax) :
    Except (Syntax × String) (String × Nat × List (String × Nat)) :=
  match (stx.getArg 4).getArgs.toList with
  | [] => .error (stx, "quartz_enum!: enum must have at least one variant")
  | raw =>
    match parseEnumCtors 0 0 [] raw with
    | .error e => .error e
    | .ok (maxCode, ctors) =>
      let wOpt := stx.getArg 1
      let wRes : Except (Syntax × String) Nat :=
        if wOpt.isNone then
          let w := QType.indexWidth (maxCode + 1)
          .ok (if w == 0 then 1 else w)
        else
          let wStx := wOpt.getArg 0
          let wLit := wStx.getArg 3
          if !wStx.isOfKind ``qenumWidthOpt || wStx.getNumArgs != 5 then
            .error (wStx, "quartz_enum!: invalid width option")
          else match wLit.isNatLit? with
            | none => .error (wStx, "quartz_enum!: invalid width option")
            | some 0 => .error (wLit, "quartz_enum!: width must be at least 1")
            | some w => checkCodesFit w (2 ^ w) wLit ctors
      match wRes with
      | .error e => .error e
      | .ok w => .ok ((stx.getArg 2).getId.toString, w, ctors)

private def allCodesCovered (ctors : List (String × Nat)) : Nat → Bool
  | 0 => true
  | k + 1 => hasEnumKey "" k true ctors && allCodesCovered ctors k

private def mkCasesProof : Nat → String → String
  | 0, acc => acc ++ "\n  omega"
  | n + 1, acc => mkCasesProof n (acc ++ "\n  cases n with\n  | zero => rfl\n  | succ n =>")

private def mkEnumBody (w : Nat) (defCtor : String) :
    List (String × Nat) → String × String × String
  | [] => ("\n  deriving DecidableEq, Repr, BEq", "", s!".{defCtor}")
  | (nm, k) :: rest =>
    let (ind, toQ, ofQ) := mkEnumBody w defCtor rest
    (s!"\n  | {nm}" ++ ind, s!"\n  | .{nm} => BitVec.ofNat {w} {k}" ++ toQ,
     s!"if bv == BitVec.ofNat {w} {k} then .{nm} else {ofQ}")

private def appendVariantCmds (p name q : String) (w : Nat) :
    List (String × Nat) → List String
  | [] => []
  | (nm, k) :: rest =>
    let bv := s!"BitVec.ofNat {w} {k}"; let qt := s!"{name}.qtype"
    let vA := s!"\{var : {q}.QType → Type}"; let fA := s!"\{fn : {q}.QType → {q}.QType → Type}"
    s!"{p}def {name}.val_{nm} : BitVec {w} := {bv}" ::
    s!"{p}def {name}.expr_{nm} {vA} {fA} : {q}.QExpr var fn {qt} := .const ({bv})" ::
    s!"{p}def {name}.fnExpr_{nm} {vA} : {q}.QFnExpr var {qt} := .const ({bv})" ::
    (s!"{p}def {name}.is_{nm} {vA} (e : {q}.QFnExpr var {qt}) : " ++
     s!"{q}.QFnExpr var .bool := .binop .eqBits e (.const ({bv}))") ::
    appendVariantCmds p name q w rest

@[noinline] private def buildEnumRestCmds (name : String) (isPub : Bool) (w : Nat)
    (ctors : List (String × Nat)) (toQ ofQ : String) : List String :=
  let q := "LeanQbe.T.Examples.Quartz"; let p := if isPub then "@[expose] " else ""
  let pow := 2 ^ w
  let bijCmds :=
    if ctors.length == pow && w ≤ 6 && allCodesCovered ctors pow then
      let pf := mkCasesProof pow "  rcases bv with ⟨⟨n, hn⟩⟩"
      [s!"theorem {name}.toQ_ofQ (bv : ({name}.qtype).interp) :\n" ++
        s!"    {name}.toQ ({name}.ofQ bv) = bv := by\n{pf}"]
    else []
  [ s!"{p}def {name}.width : Nat := {w}",
    s!"{p}def {name}.qtype : {q}.QType := {q}.QType.bits {w}",
    s!"{p}def {name}.toQ : {name} → ({name}.qtype).interp" ++ toQ,
    s!"{p}def {name}.ofQ (bv : BitVec {w}) : {name} :=\n  {ofQ}",
    s!"theorem {name}.ofQ_toQ (x : {name}) : {name}.ofQ ({name}.toQ x) = x := by cases x <;> rfl",
    s!"theorem {name}.qtype_wf : ({name}.qtype).wf = true := rfl"
  ] ++ bijCmds ++ appendVariantCmds p name q w ctors

@[noinline] private def throwEnumErr (ref : Syntax) (msg : String) : CommandElabM Unit := do
  let r := Elab.getBetterRef ref (← read).macroStack
  throw (Exception.error r (MessageData.ofFormat (format msg)))

@[noinline] private def elabEnumCmd (src : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command src "<quartz_enum!>" with
  | .ok stx => elabCommand stx
  | .error err =>
    throwEnumErr (← getRef) s!"quartz_enum!: generated Lean command failed to parse: {err}\n{src}"

private def elabEnumCmds : List String → CommandElabM Unit
  | [] => pure ()
  | src :: rest => do elabEnumCmd src; elabEnumCmds rest

@[command_elab quartzEnumCmd]
public def elabQuartzEnum : CommandElab := fun stx => do
  if !stx.isOfKind ``quartzEnumCmd || stx.getNumArgs != 5 || !(stx.getArg 2).isIdent then
    throwUnsupportedSyntax
  match parseEnumSpec stx with
  | .error (ref, msg) => throwEnumErr ref msg
  | .ok (enumName, width, parsed) =>
    let defCtor := match parsed with | (nm, _) :: _ => nm | [] => ""
    let (ind, toQ, ofQ) := mkEnumBody width defCtor parsed
    elabEnumCmd (s!"inductive {enumName} where" ++ ind)
    let isPub := (← getEnv).contains ((← getCurrNamespace) ++ Name.mkSimple enumName)
    elabEnumCmds (buildEnumRestCmds enumName isPub width parsed toQ ofQ)

end LeanQbe.T.Examples.Quartz.Elab

end
