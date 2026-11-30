module

public import LeanQbe.T.Native.VerifiedImage
public meta import Lean
public meta import LeanQbe.T.Native.VerifiedImage

/-!
# Pure-Meta `verified_image` Command Elaborator (`LeanQbe.T.Native.VerifiedImageElab`)

M3-allowlisted `*Elab` module providing the `verified_image` command with **zero** `unsafe`,
**zero** custom axioms, and **zero** ISA imports:

- `verified_image name := expr` decodes a pure `CodeImage` or `Except String CodeImage`
  expression in `MetaM`, validates non-empty code bytes and in-bounds unique entry points via
  `CodeImage.checkValid`, and emits an `@[expose] public` compact `CodeImage.ofHex` constant.
- `verified_image_proven name := expr` additionally emits a kernel-checked provenance
  theorem `name.eq : expr = name` (or `expr = .ok name`) via `Eq.refl` (`<= std3`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Native

meta section

open Lean Meta Elab Command

private def qNativeArch : NativeArch → Lean.Expr
  | .x86_64 => mkConst ``NativeArch.x86_64
  | .aarch64 => mkConst ``NativeArch.aarch64

private def qEntry (e : String × Nat) : Lean.Expr :=
  mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero])
    (mkConst ``String) (mkConst ``Nat) (mkStrLit e.1) (mkNatLit e.2)

private def qEntries (es : List (String × Nat)) : Lean.Expr :=
  let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
    (mkConst ``String) (mkConst ``Nat)
  es.foldr
    (fun e acc => mkApp3 (mkConst ``List.cons [Level.zero]) pairTy (qEntry e) acc)
    (mkApp (mkConst ``List.nil [Level.zero]) pairTy)

private def qCodeImageHex (img : CodeImage) : Lean.Expr :=
  mkApp3 (mkConst ``CodeImage.ofHex)
    (qNativeArch img.arch) (mkStrLit (hexEncode img.text)) (qEntries img.entries)

private def kwhnf (e : Lean.Expr) : MetaM Lean.Expr := do
  let env ← getEnv
  let lctx ← getLCtx
  match Lean.Kernel.whnf env lctx e with
  | .ok w => return w.consumeMData
  | .error _ => return (← whnf e).consumeMData

private partial def decNatM (e : Lean.Expr) : MetaM Nat := do
  if let some n ← Meta.evalNat e then
    return n
  let w ← kwhnf e
  if let some n ← Meta.evalNat w then
    return n
  throwError "verified_image: expected Nat literal, got {w}"

private partial def decStrM (e : Lean.Expr) : MetaM String := do
  let e0 := e.consumeMData
  if let .lit (.strVal s) := e0 then
    return s
  let w ← kwhnf e0
  match w with
  | .lit (.strVal s) => return s
  | _ => throwError "verified_image: expected String literal, got {w}"

private partial def decArchM (e : Lean.Expr) : MetaM NativeArch := do
  let w ← kwhnf e
  if w.isConstOf ``NativeArch.x86_64 then return .x86_64
  if w.isConstOf ``NativeArch.aarch64 then return .aarch64
  throwError "verified_image: expected NativeArch, got {w}"

private partial def decListM {α : Type} (f : Lean.Expr → MetaM α) (e : Lean.Expr) :
    MetaM (List α) := do
  let mut cur ← kwhnf e
  let mut acc : Array α := #[]
  while cur.isAppOfArity ``List.cons 3 do
    acc := acc.push (← f (cur.getArg! 1))
    cur ← kwhnf (cur.getArg! 2)
  if cur.isAppOfArity ``List.nil 1 then
    return acc.toList
  throwError "verified_image: expected List literal, got {cur}"

private partial def decEntryM (e : Lean.Expr) : MetaM (String × Nat) := do
  let w ← kwhnf e
  if w.isAppOfArity ``Prod.mk 4 then
    return (← decStrM (w.getArg! 2), ← decNatM (w.getArg! 3))
  throwError "verified_image: expected (String × Nat), got {w}"

private partial def decUInt8M (e : Lean.Expr) : MetaM UInt8 := do
  let e0 := e.consumeMData
  if e0.isAppOfArity ``UInt8.ofNat 1 then
    return UInt8.ofNat (← decNatM (e0.getArg! 0))
  if e0.isAppOfArity ``OfNat.ofNat 3 then
    return UInt8.ofNat (← decNatM (e0.getArg! 1))
  let w ← kwhnf e0
  if w.isAppOfArity ``UInt8.ofBitVec 1 then
    let bw ← kwhnf (w.getArg! 0)
    if bw.isAppOfArity ``BitVec.ofFin 2 then
      let fw ← kwhnf (bw.getArg! 1)
      if fw.isAppOfArity ``Fin.mk 3 then
        return UInt8.ofNat (← decNatM (fw.getArg! 1))
    if bw.isAppOfArity ``BitVec.ofNat 2 then
      return UInt8.ofNat (← decNatM (bw.getArg! 1))
  if w.isAppOfArity ``UInt8.ofNat 1 then
    return UInt8.ofNat (← decNatM (w.getArg! 0))
  throwError "verified_image: expected UInt8 literal, got {w}"

private partial def decByteArrayM (e : Lean.Expr) : MetaM ByteArray := do
  let e0 := e.consumeMData
  if e0.isAppOfArity ``hexDecode 1 then
    let s ← decStrM (e0.getArg! 0)
    match hexDecode? s with
    | some bs => return bs
    | none => throwError "verified_image: invalid hexadecimal string literal"
  let w ← kwhnf e0
  if w.isAppOfArity ``ByteArray.mk 1 then
    let aw ← kwhnf (w.getArg! 0)
    if aw.isAppOfArity ``Array.mk 2 then
      let bs ← decListM decUInt8M (aw.getArg! 1)
      return ByteArray.mk bs.toArray
  throwError "verified_image: expected ByteArray literal, got {w}"

private partial def decCodeImageM (e : Lean.Expr) : MetaM CodeImage := do
  let e0 := e.consumeMData
  if e0.isAppOfArity ``CodeImage.ofHex 3 then
    let arch ← decArchM (e0.getArg! 0)
    let hex ← decStrM (e0.getArg! 1)
    let bs ← match hexDecode? hex with
      | some b => pure b
      | none => throwError "verified_image: invalid hexadecimal literal in CodeImage.ofHex"
    let entries ← decListM decEntryM (e0.getArg! 2)
    return { arch, text := bs, entries }
  let w ← kwhnf e0
  if w.isAppOfArity ``CodeImage.mk 3 then
    let arch ← decArchM (w.getArg! 0)
    let text ← decByteArrayM (w.getArg! 1)
    let entries ← decListM decEntryM (w.getArg! 2)
    return { arch, text, entries }
  throwError "verified_image: expected CodeImage constructor, got {w}"

private def decBuildResultM (e : Lean.Expr) : MetaM (CodeImage × Bool) := do
  let ty ← kwhnf (← inferType e)
  if ty.isConstOf ``CodeImage then
    return (← decCodeImageM e, false)
  if ty.isAppOfArity ``Except 2 then
    let w ← kwhnf e
    if w.isAppOfArity ``Except.ok 3 then
      return (← decCodeImageM (w.getArg! 2), true)
    if w.isAppOfArity ``Except.error 3 then
      let msg ← try decStrM (w.getArg! 2) catch _ => pure s!"{w.getArg! 2}"
      throwError "verified_image: build expression returned error: {msg}"
    throwError "verified_image: could not reduce Except String CodeImage expression: {w}"
  throwError "verified_image: expected CodeImage or Except String CodeImage, got type {ty}"

/-- Core elaborator backing `verified_image`. -/
def elabVerifiedImageCore (name : Ident) (rhsTerm : Term) (proveEq : Bool) :
    CommandElabM Unit := do
  let (rhsE, img, isExcept) ← liftTermElabM do
    let e ← Term.elabTerm rhsTerm none
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let (img, isExcept) ← decBuildResultM e
    return (e, img, isExcept)
  let img ← match img.checkValid [] with
    | .ok validImg => pure validImg
    | .error err => throwError "verified_image: {err}"
  let declNm := (← getCurrNamespace) ++ name.getId
  let valE := qCodeImageHex img
  liftCoreM do
    let decl := Declaration.defnDecl {
      name := declNm
      levelParams := []
      type := mkConst ``CodeImage
      value := valE
      hints := .abbrev
      safety := .safe
    }
    addDecl decl (forceExpose := true)
    compileDecl decl
    if proveEq then
      let constE := mkConst declNm
      let (eqTy, targetRhs) :=
        if isExcept then
          let exTy := mkApp2 (mkConst ``Except [Level.zero, Level.zero])
            (mkConst ``String) (mkConst ``CodeImage)
          let okVal := mkApp3 (mkConst ``Except.ok [Level.zero, Level.zero])
            (mkConst ``String) (mkConst ``CodeImage) constE
          (exTy, okVal)
        else
          (mkConst ``CodeImage, constE)
      let thmTy := mkApp3 (mkConst ``Eq [Level.one]) eqTy rhsE targetRhs
      let thmVal := mkApp2 (mkConst ``Eq.refl [Level.one]) eqTy rhsE
      addDecl (Declaration.thmDecl {
        name := declNm ++ `eq
        levelParams := []
        type := thmTy
        value := thmVal
      })

/-- `verified_image name := expr` decodes a pure `CodeImage` or `Except String CodeImage`
expression at elaboration time (with zero `unsafe` and zero custom axioms), validates non-empty
code bytes and in-bounds unique entries, and emits a compact `CodeImage.ofHex` literal constant
`name : CodeImage`. -/
scoped syntax "verified_image " ident " := " term : command

/-- `verified_image_proven name := expr` additionally emits a kernel-checked provenance theorem
`name.eq : expr = name` (or `expr = .ok name`) via `Eq.refl` (`<= std3`). -/
scoped syntax "verified_image_proven " ident " := " term : command

scoped elab_rules : command
  | `(verified_image $name:ident := $rhs:term) =>
      elabVerifiedImageCore name rhs false
  | `(verified_image_proven $name:ident := $rhs:term) =>
      elabVerifiedImageCore name rhs true

end

end LeanQbe.T.Native

end
