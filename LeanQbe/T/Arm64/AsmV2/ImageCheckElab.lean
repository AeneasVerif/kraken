module

public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public meta import Lean
public meta import LeanQbe.T.Arm64.AsmV2.ImageCheck

/-!
# `arm64_image_check` Command (`LeanQbe.T.Arm64.AsmV2.ImageCheckElab`)

`arm64_image_check name := dirs exports ["f", "g"]` turns a closed AArch64 directive list
`dirs : Program` into a checked code image:

- `name : ImageLit`: the literal (text and label tables as `Nat` literals, pool, entries).
- `name.checked : checkImage dirs name ["f", "g"] = true`, proved by `Eq.refl` (kernel
  evaluation).
- `name.core : checkImageCore dirs name ["f", "g"] = true`.
- `name.loaded : ∀ base, base.toUInt64.toNat + name.image.text.size < 2 ^ 64 →
    Arm64V2CodeLoaded ArmXmlKrakenDecodeRel name.image base (imageHostOf name.core base)`.
- `name.hosts`: the same with `dirs.IsInfixAt (imageHostOf name.core base).prog 0 ∧ …` as the
  conclusion, the form in which a realization takes its host family.

With `unique h`, where `h` proves that no label is defined twice in `dirs` (for instance from a
`LinkedCert`), the label-uniqueness scan is skipped: `name.core` is proved by `Eq.refl` and
`name.checked` is not emitted.

The command evaluates no user term in compiled code: directive kinds, label names, pool
constants and the instruction bytes come from `Kernel.whnf` of the helpers in `ImageCheck` §6,
and only the packing of the tables runs compiled. The literal it builds is untrusted; the kernel
validates it when `name.checked` (or `name.core`) is added.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.AsmV2.ImageCheck

meta section

open Lean Meta Elab Command

private def kwhnf (e : Lean.Expr) : MetaM Lean.Expr := do
  match Lean.Kernel.whnf (← getEnv) (← getLCtx) e with
  | .ok w => return w.consumeMData
  | .error _ => throwError "arm64_image_check: kernel reduction failed for{indentExpr e}"

private def natOf (e : Lean.Expr) : MetaM Nat := do
  let w ← kwhnf e
  match w with
  | .lit (.natVal n) => return n
  | _ =>
    if let some n ← Meta.evalNat w then return n
    throwError "arm64_image_check: expected a Nat literal, got{indentExpr w}"

private def strOf (e : Lean.Expr) : MetaM String := do
  let w ← kwhnf e
  match w with
  | .lit (.strVal s) => return s
  | _ => throwError "arm64_image_check: expected a String literal, got{indentExpr w}"

/-- Elements of a list expression, by kernel reduction of its spine. -/
private partial def listElems (e : Lean.Expr) (acc : Array Lean.Expr) :
    MetaM (Array Lean.Expr) := do
  let w ← kwhnf e
  if w.isAppOfArity ``List.cons 3 then listElems (w.getArg! 2) (acc.push (w.getArg! 1))
  else if w.isAppOfArity ``List.nil 1 then return acc
  else throwError "arm64_image_check: directive list does not reduce to a literal:{indentExpr w}"

private def quoteLit (d : ImageLit) : Lean.Expr :=
  mkAppN (mkConst ``ImageLit.mk) #[mkNatLit d.textNat, mkNatLit d.textLen, mkNatLit d.codeEnd,
    mkNatLit d.numLabels, mkNatLit d.keyBits, mkNatLit d.lblKeys, mkNatLit d.lblOffs,
    mkNatLit d.hints, toExpr d.pool, toExpr d.entries]

/-- Build the image literal of `dirsE` exporting `globals`. `checkDup` rejects duplicate labels
(required unless uniqueness is supplied separately). -/
private def buildLit (dirsE : Lean.Expr) (globals : Array String) (checkDup : Bool) :
    MetaM ImageLit := do
  let heads ← listElems dirsE #[]
  let mut pc := 0
  let mut labels : Array (String × Nat) := #[]
  let mut ordOf : Std.HashMap String Nat := {}
  let mut refs : Array (Nat × String) := #[]
  let mut pool : Array UInt64 := #[]
  for h in heads do
    let tag ← natOf (mkApp (mkConst ``dirTag) h)
    if tag == 0 then
      let l ← strOf (mkApp (mkConst ``dirName) h)
      if ordOf.contains l then
        if checkDup then throwError "arm64_image_check: duplicate label '{l}'"
      else
        ordOf := ordOf.insert l labels.size
      labels := labels.push (l, pc)
    else if tag == 1 || tag == 2 then
      if tag == 2 then
        refs := refs.push (pc, ← strOf (mkApp (mkConst ``dirName) h))
      let pv ← natOf (mkApp (mkConst ``dirPool) h)
      if pv != 0 then
        let u := UInt64.ofNat (pv - 1)
        unless pool.contains u do pool := pool.push u
      pc := pc + 4
    else
      throwError "arm64_image_check: unsupported data directive{indentExpr h}"
  let keys := labels.map fun p => labelKey p.1
  let keyBits := keys.foldl (fun a k => max a (k.log2 + 1)) 1
  let mut lblKeys := 0
  let mut lblOffs := 0
  for i in [0:labels.size] do
    lblKeys := lblKeys ||| (keys[i]! <<< (keyBits * i))
    lblOffs := lblOffs ||| (labels[i]!.2 <<< (64 * i))
  let mut hints := 0
  for (rpc, l) in refs do
    match ordOf.get? l with
    | some i => hints := hints ||| (i <<< (8 * rpc))
    | none => throwError "arm64_image_check: undefined label '{l}'"
  let mut entries : Array (String × Nat) := #[]
  for g in globals do
    match ordOf.get? g with
    | some i => entries := entries.push (g, labels[i]!.2)
    | none => throwError "arm64_image_check: exported entry '{g}' is not a label"
  let d0 : ImageLit :=
    { textNat := 0, textLen := 0, codeEnd := pc, numLabels := labels.size, keyBits, lblKeys,
      lblOffs, hints, pool := pool.toList, entries := entries.toList }
  let codeE ← kwhnf (mkApp4 (mkConst ``ImageLit.encodeCode) (quoteLit d0) dirsE (mkNatLit 0)
    (mkNatLit 0))
  unless codeE.isAppOfArity ``Option.some 2 do
    throwError "arm64_image_check: an instruction does not encode (unsupported operation or \
      out-of-range operand)"
  let mut text ← natOf (codeE.getArg! 1)
  let poolStart := d0.poolStart
  for i in [0:pool.size] do
    text := text ||| (pool[i]!.toNat <<< (8 * (poolStart + 8 * i)))
  let textLen := poolStart + 8 * pool.size
  return { d0 with textNat := text ||| (1 <<< (8 * textLen)), textLen }

private def addThm (name : Name) (value : Lean.Expr) (type? : Option Lean.Expr := none) :
    MetaM Unit := do
  let type ← match type? with
    | some t => pure t
    | none => instantiateMVars (← inferType value)
  addDecl (Declaration.thmDecl { name, levelParams := [], type, value })

/-- Core of `arm64_image_check`. -/
def elabImageCheck (name : Ident) (dirsStx : Term) (globals : Array String)
    (unique? : Option Term) : CommandElabM Unit := do
  let declNm := (← getCurrNamespace) ++ name.getId
  liftTermElabM do
    let progTy := mkApp (mkConst ``List [Level.zero]) (mkConst ``Directive)
    let dirsE ← Term.elabTermEnsuringType dirsStx progTy
    Term.synthesizeSyntheticMVarsNoPostponing
    let dirsE ← instantiateMVars dirsE
    if dirsE.hasExprMVar || dirsE.hasFVar then
      throwError "arm64_image_check: the directive list must be a closed term"
    let uniqueE? ← unique?.mapM fun u => do
      let ty ← Term.elabTerm (← `(∀ (i j : Nat) (l : String),
        ($dirsStx)[i]? = some (Kraken.Directive.label l) →
        ($dirsStx)[j]? = some (Kraken.Directive.label l) → i = j)) none
      let e ← Term.elabTermEnsuringType u ty
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let d ← buildLit dirsE globals uniqueE?.isNone
    let litTy := mkConst ``ImageLit
    let litDecl := Declaration.defnDecl {
      name := declNm
      levelParams := []
      type := litTy
      value := quoteLit d
      hints := ReducibilityHints.abbrev
      safety := DefinitionSafety.safe
    }
    addDecl litDecl (forceExpose := true)
    compileDecl litDecl
    let litC := mkConst declNm
    let boolTy := mkConst ``Bool
    let eqTrue (lhs : Lean.Expr) : Lean.Expr :=
      mkApp3 (mkConst ``Eq [Level.one]) boolTy lhs (mkConst ``Bool.true)
    let reflOf (lhs : Lean.Expr) : Lean.Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) boolTy lhs
    let globalsE := toExpr globals.toList
    let coreNm := declNm ++ `core
    match uniqueE? with
    | none =>
      let checkedNm := declNm ++ `checked
      let lhs := mkApp3 (mkConst ``checkImage) dirsE litC globalsE
      addThm checkedNm (reflOf lhs) (eqTrue lhs)
      addThm coreNm (← mkAppM ``checkImage_core #[mkConst checkedNm])
      addThm (declNm ++ `loaded) (← mkAppM ``checkImage_loaded #[mkConst checkedNm])
      addThm (declNm ++ `hosts) (← mkAppM ``checkImage_hosts #[mkConst checkedNm])
    | some uE =>
      let lhs := mkApp3 (mkConst ``checkImageCore) dirsE litC globalsE
      addThm coreNm (reflOf lhs) (eqTrue lhs)
      let hu ← mkAppM ``ImageLit.prog_labelsUnique #[litC, uE]
      addThm (declNm ++ `loaded) (← mkAppM ``checkImageCore_loaded #[mkConst coreNm, hu])
      addThm (declNm ++ `hosts) (← mkAppM ``checkImageCore_hosts #[mkConst coreNm, hu])

/-- `arm64_image_check name := dirs exports ["f", …] [unique h]` builds the `ImageLit` of the
closed directive list `dirs`, proves `checkImage dirs name ["f", …] = true` by kernel evaluation
and derives `name.loaded : ∀ base, … → Arm64V2CodeLoaded ArmXmlKrakenDecodeRel name.image base
(imageHostOf name.core base)`. With `unique h` (`h`: no label of `dirs` is defined twice) the
label-uniqueness scan is replaced by `h`. -/
scoped syntax (name := arm64ImageCheckCmd) "arm64_image_check " ident " := " term:max
  " exports " "[" str,* "]" (" unique " term:max)? : command

scoped elab_rules : command
  | `(arm64_image_check $name:ident := $dirs exports [$gs,*] $[unique $u]?) =>
    elabImageCheck name dirs (gs.getElems.map (·.getString)) u

end

end LeanQbe.T.Arm64.AsmV2.ImageCheck

end
