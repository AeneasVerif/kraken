module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.FlatLemmas
public meta import Lean
public meta import LeanQbe.T.MainCertSegElab
public meta import LeanQbe.T.MainHints
public meta import LeanQbe.T.Native.ExecConfig
public meta import LeanQbe.T.Native.Portable
public meta import LeanQbe.T.FlatLemmas

/-!
# Shared `qbe_realize` Command Elaboration Helpers (`LeanQbe.T.Native.RealizeCommonElab`)

Arch-free command elaborator infrastructure powering `LeanQbe.T.Amd64.Native.RealizeElab` and
`LeanQbe.T.Arm64.Native.RealizeElab`: derives certificate/image/theorem/realization names from
`unitId` (with optional `(name := pfx)` override), runs `linked_seg_cert! ... (hints := live)`,
runs the target image checker, proves ABI cleanliness & reloc/literal cleanliness, and registers
`@[native_realization]` `<base>Real`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Native.RealizeCommonElab

/-- Base case for sharded `List.flatten` membership proofs (`<= std3`). -/
theorem forall_mem_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x :=
  fun _ h => nomatch h

/-- Inductive step for sharded `List.flatten` membership proofs (`<= std3`). -/
theorem forall_mem_cons {α : Type} {P : α → Prop} {a : α} {as : List α}
    (ha : P a) (has : ∀ x ∈ as, P x) : ∀ x ∈ a :: as, P x :=
  fun _ h => match List.mem_cons.mp h with
    | .inl rfl => ha
    | .inr h' => has _ h'

/-- Transport a `Bool` predicate along a sharded `List.flatten` equality (`<= std3`). -/
theorem bool_pred_of_eq {α : Type} (p : α → Bool) {a b : α}
    (heq : a = b) (hb : p b = true) : p a = true :=
  heq ▸ hb

meta section

open Lean Elab Command Meta
open scoped LeanQbe.T

/-- Default base identifier prefix derived from `unitId` when `(name := ...)` is omitted. -/
def unitBaseName (unitId : Ident) : String :=
  match unitId.getId.eraseMacroScopes with
  | .str _ s => s
  | n => n.toString

/-- Parsed optional key-value clauses for `qbe_realize`. -/
structure RealizeOptions where
  name? : Option Ident := none
  chunk? : Option Term := none
  staged? : Option Term := none
  cert? : Option Term := none
  imageShards? : Option Nat := none
  deriving Inhabited

/-- Parse optional `(name := ...)`, `(chunkSize := ...)`, `(staged := ...)`, `(cert := ...)`,
and `(imageShards := ...)` clauses for `qbe_realize`. -/
def parseRealizeOptions (optKeys : TSyntaxArray `ident) (optVals : TSyntaxArray `term) :
    CommandElabM RealizeOptions := do
  let mut opts : RealizeOptions := {}
  for i in [:optKeys.size] do
    let k := optKeys[i]!.getId.eraseMacroScopes
    let v := optVals[i]!
    match k with
    | `name =>
      unless v.raw.isIdent do
        throwErrorAt v "qbe_realize: `(name := ...)` expects an identifier"
      opts := { opts with name? := some (mkIdentFrom v v.raw.getId) }
    | `chunkSize =>
      opts := { opts with chunk? := some v }
    | `staged =>
      opts := { opts with staged? := some v }
    | `cert =>
      opts := { opts with cert? := some v }
    | `imageShards =>
      let n ← liftTermElabM do
        let e ← Term.elabTerm v (some (mkConst ``Nat))
        Term.synthesizeSyntheticMVarsNoPostponing
        let e ← instantiateMVars e
        let some n ← (Meta.evalNat e).run
          | throwErrorAt v "qbe_realize: `(imageShards := ...)` expects a concrete Nat literal"
        return n
      opts := { opts with imageShards? := some n }
    | _ =>
      throwErrorAt optKeys[i]!
        "qbe_realize: unknown option '{k}'; expected name, chunkSize, staged, cert, imageShards"
  return opts

/-- Emit a public (inside `module`) or private-header theorem proved by `tac`. -/
def emitThm (isMod : Bool) (id : Ident) (ty : Term)
    (tac : TSyntax `Lean.Parser.Tactic.tacticSeq) : CommandElabM Unit := do
  let cmd ← if isMod then `(command| public theorem $id : $ty := by $tac)
    else `(command| theorem $id : $ty := by $tac)
  elabCommand cmd

/-- Emit `@[expose, native_realization] public noncomputable def <realId> : <realTy> := <realVal>`
(or non-`public` outside `module` files). -/
def emitRealDef (isMod : Bool) (realId : Ident) (realTy realVal : Term) :
    CommandElabM Unit := do
  let realCmd ← if isMod then
    `(command| @[expose, native_realization] public noncomputable def $realId : $realTy :=
      $realVal)
  else
    `(command| @[native_realization] noncomputable def $realId : $realTy := $realVal)
  elabCommand realCmd

/-- Target-specific configuration supplied by each architecture's `RealizeElab`. -/
structure RealizeBackend where
  targ : Ident
  layout : Ident
  legalTarget : Ident
  labelClean : Ident
  relSuffix : String
  emitImageAndReal : Bool → Ident → Term → Ident → Ident → Ident → Ident →
    TSyntaxArray `str → Option Nat → CommandElabM Unit

/-- Shared `qbe_realize` elaboration driver: compiles `unitId.mod` via
`linked_seg_cert! ... (hints := live)` (unless `(cert := existingCert)` is supplied),
invokes `B.emitImageAndReal`, and registers `<base>Real`. -/
def elabQbeRealize (B : RealizeBackend) (unitId : Ident) (gs : TSyntaxArray `str)
    (optKeys : TSyntaxArray `ident) (optVals : TSyntaxArray `term) : CommandElabM Unit := do
  let opts ← parseRealizeOptions optKeys optVals
  let base := match opts.name? with
    | some nid => nid.getId.eraseMacroScopes.toString
    | none => unitBaseName unitId
  let imgId := mkIdentFrom unitId (.mkSimple s!"{base}Img")
  let abiId := mkIdentFrom unitId (.mkSimple s!"{base}_abiClean")
  let relId := mkIdentFrom unitId (.mkSimple s!"{base}_{B.relSuffix}")
  let realId := mkIdentFrom unitId (.mkSimple s!"{base}Real")
  let isMod ← do
    let env ← getEnv
    if !env.header.isModule then pure false
    else
      let pubEnv := env.setExporting true
      let uOk ← try
        let nm ← liftCoreM (Lean.resolveGlobalConstNoOverload unitId)
        pure (pubEnv.contains nm)
      catch _ => pure true
      let cOk ← match opts.cert? with
        | some cT =>
          if cT.raw.isIdent then
            try
              let nm ← liftCoreM (Lean.resolveGlobalConstNoOverload (mkIdentFrom cT cT.raw.getId))
              pure (pubEnv.contains nm)
            catch _ => pure true
          else pure true
        | none => pure true
      pure (uOk && cOk)
  let certTerm : Term ← match opts.cert? with
    | some existingCertT => pure existingCertT
    | none =>
      let certId := mkIdentFrom unitId (.mkSimple s!"{base}Cert")
      let cs : Term := opts.chunk?.getD (Syntax.mkNumLit "1")
      let tId := B.targ
      let lId := B.layout
      let ltId := B.legalTarget
      let clId := B.labelClean
      let hintsKey := mkIdent `hints
      let liveId := mkIdent `live
      let csKey := mkIdent `chunkSize
      match opts.staged? with
      | some st =>
        let stagedKey := mkIdent `staged
        elabCommand <| ← `(command|
          open scoped LeanQbe.T in
          linked_seg_cert! $certId $tId $lId $ltId $clId
            (LeanQbe.T.Native.QbeUnit.mod $unitId) ($hintsKey := $liveId) ($csKey := $cs)
            ($stagedKey := $st))
      | none =>
        elabCommand <| ← `(command|
          open scoped LeanQbe.T in
          linked_seg_cert! $certId $tId $lId $ltId $clId
            (LeanQbe.T.Native.QbeUnit.mod $unitId) ($hintsKey := $liveId) ($csKey := $cs))
      pure (certId : Term)
  B.emitImageAndReal isMod unitId certTerm imgId abiId relId realId gs opts.imageShards?

end

end LeanQbe.T.Native.RealizeCommonElab
