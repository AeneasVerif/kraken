/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.FrameCalcExt.StateLensLemmas
public meta import LeanQbe.T.Logic.FrameCalcExt.StateLensLemmas
public meta import Lean.Elab.Command

/-!
# `c0_state_lens!` Command Elaborator (`StateLensCmdTactics`)

Internal `meta` implementation of the `c0_state_lens!` command elaborator, split out of
`StateLensTactics` to keep every module under the 2,500-LOC ceiling.
-/

set_option autoImplicit false

namespace LeanQbe.T.FC.Ext

meta section
open Lean Elab Meta Command

private structure ParsedLensField where
  name : Name
  valTySrc : String
  predSrc : String
  isConst : Bool := false

private def renderTerm (stx : TSyntax `term) : CommandElabM String :=
  return (← liftCoreM (Lean.PrettyPrinter.ppTerm stx)).pretty

private def parseLensBinder (stx : TSyntax `c0LensBinder) :
    CommandElabM (String × List String) := do
  let (ids, ty, l, r) ← match stx with
    | `(c0LensBinder| ($ids* : $ty)) => pure (ids, ty, "(", ")")
    | `(c0LensBinder| {$ids* : $ty}) => pure (ids, ty, "{", "}")
    | _ => throwErrorAt stx "c0_state_lens!: invalid binder"
  let nms := ids.toList.map (·.getId.toString)
  return (s!"{l}{" ".intercalate nms} : {← renderTerm ty}{r}", nms)

private def inferStructFieldSpec (stTyStx : TSyntax `term) (fieldName : Name) (addrSrc : String) :
    CommandElabM (String × String) := do
  liftTermElabM do
    let stExpr ← Term.elabTerm stTyStx none
    Term.synthesizeSyntheticMVarsNoPostponing
    let stExpr ← instantiateMVars stExpr
    let fTy ← withLocalDeclD `s stExpr fun s => do
      let proj ← Meta.mkProjection s fieldName
      instantiateMVars (← inferType proj)
    let T := "LeanQbe.T."
    let cands : Array (MetaM Lean.Expr × String × String) := #[
      (mkAppM ``List #[mkApp (mkConst ``BitVec) (mkNatLit 64)],
        "List (BitVec 64)", s!"{T}array64 ({addrSrc})"),
      (mkAppM ``List #[mkApp (mkConst ``BitVec) (mkNatLit 32)],
        "List (BitVec 32)", s!"{T}array (t := {T}i32) ({addrSrc})"),
      (mkAppM ``List #[mkApp (mkConst ``BitVec) (mkNatLit 16)],
        "List (BitVec 16)", s!"{T}array (t := {T}i16) ({addrSrc})"),
      (mkAppM ``List #[mkApp (mkConst ``BitVec) (mkNatLit 8)],
        "List (BitVec 8)", s!"{T}array (t := {T}i8) ({addrSrc})"),
      (mkAppM ``List #[mkConst ``UInt8],
        "List UInt8", s!"{T}bytes ({addrSrc})"),
      (pure (mkApp (mkConst ``BitVec) (mkNatLit 64)),
        "BitVec 64", s!"{T}cell64 ({addrSrc})"),
      (pure (mkApp (mkConst ``BitVec) (mkNatLit 32)),
        "BitVec 32", s!"{T}cell (t := {T}i32) ({addrSrc})"),
      (pure (mkApp (mkConst ``BitVec) (mkNatLit 16)),
        "BitVec 16", s!"{T}cell (t := {T}i16) ({addrSrc})"),
      (pure (mkApp (mkConst ``BitVec) (mkNatLit 8)),
        "BitVec 8", s!"{T}cell (t := {T}i8) ({addrSrc})")
    ]
    for (mkTy, vtStr, predStr) in cands do
      let candTy ← mkTy
      if ← withNewMCtxDepth (withReducible (isDefEq fTy candTy)) then
        return (vtStr, predStr)
    throwError "c0_state_lens!: cannot auto-infer slice predicate for field \
      `{fieldName} : {fTy}`; use explicit `slice (...) ...`"

private def parseLensField (stTyStx? : Option (TSyntax `term)) (stx : TSyntax `c0LensField) :
    CommandElabM ParsedLensField := do
  match stx with
  | `(c0LensField| $nm:ident at $a:term) =>
    let some stTyStx := stTyStx?
      | throwErrorAt stx "c0_state_lens!: shorthand `{nm} at ...` requires `on <StructType>`"
    let aS ← renderTerm a
    let (vt, p) ← inferStructFieldSpec stTyStx nm.getId aS
    return ⟨nm.getId, vt, p, false⟩
  | `(c0LensField| $nm:ident : $kindStx:c0LensKind) =>
    let n := nm.getId
    match kindStx with
    | `(c0LensKind| $k:ident at $a:term) =>
      let aS ← renderTerm a; let T := "LeanQbe.T."
      let tbl := #[("u64", "List (BitVec 64)", s!"{T}array64 ({aS})"),
        ("u32", "List (BitVec 32)", s!"{T}array (t := {T}i32) ({aS})"),
        ("u16", "List (BitVec 16)", s!"{T}array (t := {T}i16) ({aS})"),
        ("u8", "List (BitVec 8)", s!"{T}array (t := {T}i8) ({aS})"),
        ("bytes", "List UInt8", s!"{T}bytes ({aS})"), ("cell64", "BitVec 64", s!"{T}cell64 ({aS})"),
        ("cell32", "BitVec 32", s!"{T}cell (t := {T}i32) ({aS})"),
        ("cell8", "BitVec 8", s!"{T}cell (t := {T}i8) ({aS})")]
      let some (_, vt, p) := tbl.find? (·.1 == k.getId.toString)
        | throwErrorAt k "c0_state_lens!: unknown slice kind `{k}`"
      return ⟨n, vt, p, false⟩
    | `(c0LensKind| slice ($vt) $p) => return ⟨n, ← renderTerm vt, ← renderTerm p, false⟩
    | `(c0LensKind| const $p) =>
      let pS ← renderTerm p
      return ⟨n, "Unit", s!"fun (_ : Unit) => ({pS})", true⟩
    | _ => throwErrorAt kindStx "c0_state_lens!: unsupported slice kind"
  | _ => throwErrorAt stx "c0_state_lens!: invalid field"

private def emitCmdStr (s : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command s "<c0_state_lens!>" with
  | .ok cmdStx => elabCommand cmdStx
  | .error err => throwError "c0_state_lens!: generated code error: {err}\n{s}"

private def mkSepChainStr : List String → String
  | [] => "Std.ExtHashMap.emp"
  | [x] => x
  | x :: xs => s!"Std.ExtHashMap.sep ({x}) ({mkSepChainStr xs})"

private def elabC0StateLensCore (wsIdent : Ident) (stTyStx? : Option (TSyntax `term))
    (bStxs : Array (TSyntax `c0LensBinder))
    (fieldStxs : Array (TSyntax `c0LensField)) (visMode : Option Bool) : CommandElabM Unit := do
  let fl := (← fieldStxs.mapM (parseLensField stTyStx?)).toList
  let parsedBs ← bStxs.mapM parseLensBinder
  let joinS := fun (xs : List String) => if xs.isEmpty then "" else " " ++ " ".intercalate xs
  let bStr := joinS (parsedBs.toList.map (·.1))
  let bApp := joinS (parsedBs.toList.flatMap (·.2))
  let isPub := visMode.getD (← getScope).isPublic
  let (dMod, tMod) := if visMode == some false then ("private ", "private ")
    else (if isPub then "@[expose] public " else "", if isPub then "public " else "")
  let ws := wsIdent.getId.toString; let j := " | ".intercalate
  let tagHdr := #[
    s!"{dMod}inductive {ws}.Tag where | {j (fl.map (·.name.toString))} deriving DecidableEq, Repr",
    s!"{dMod}def {ws}.Tag.all : List {ws}.Tag := [" ++
      ", ".intercalate (fl.map ("." ++ ·.name.toString)) ++ "]",
    s!"{tMod}theorem {ws}.Tag.all_nodup : {ws}.Tag.all.Nodup := by decide",
    s!"{tMod}theorem {ws}.Tag.mem_all (t : {ws}.Tag) : t ∈ {ws}.Tag.all := by cases t <;> decide",
    s!"@[reducible] {dMod}def {ws}.Val : {ws}.Tag → Type | " ++
      j (fl.map fun f => s!".{f.name} => {f.valTySrc}")]
  match stTyStx? with
  | some stTyStx =>
    let stTy ← renderTerm stTyStx
    let isUnitSt ← liftTermElabM do
      let e ← Term.elabTerm stTyStx none
      withNewMCtxDepth (withReducible (isDefEq e (mkConst ``Unit)))
    let getCases := j (fl.map fun f =>
      if f.isConst then s!".{f.name} => ()" else s!".{f.name} => s.{f.name}")
    let setCases := j (fl.map fun f =>
      if f.isConst || isUnitSt then s!".{f.name}, _ => s"
      else s!".{f.name}, v => \{ s with {f.name} := v }")
    let sepRhs := mkSepChainStr (fl.map fun f =>
      if f.isConst then s!"({f.predSrc}) ()" else s!"({f.predSrc}) s.{f.name}")
    let body := tagHdr ++ #[
      s!"@[reducible] {dMod}def {ws}.get (s : {stTy}) : (t : {ws}.Tag) → {ws}.Val t | {getCases}",
      s!"@[reducible] {dMod}def {ws}.set (s : {stTy}) : (t : {ws}.Tag) → {ws}.Val t → {stTy} " ++
        s!"| {setCases}",
      s!"@[simp] {tMod}theorem {ws}.get_set_self (s : {stTy}) (t : {ws}.Tag) (v : {ws}.Val t) : " ++
        s!"{ws}.get ({ws}.set s t v) t = v := by cases t <;> first | rfl | (cases v; rfl)",
      s!"@[simp] {tMod}theorem {ws}.get_set_ne (s : {stTy}) \{t₁ t₂ : {ws}.Tag} " ++
        s!"(h : t₂ ≠ t₁) (v : {ws}.Val t₁) : " ++
        s!"{ws}.get ({ws}.set s t₁ v) t₂ = {ws}.get s t₂ := by " ++
        "cases t₁ <;> cases t₂ <;> first | exact absurd rfl h | rfl",
      s!"{dMod}def {ws}.pred{bStr} : (t : {ws}.Tag) → {ws}.Val t → Mem 64 → Prop | " ++
        j (fl.map fun f => s!".{f.name}, v => ({f.predSrc}) v"),
      s!"{dMod}def {ws}.lens{bStr} : LeanQbe.T.FC.Ext.SetLens {ws}.Tag {stTy} := " ++
        s!"\{ tags := {ws}.Tag.all, nodup := {ws}.Tag.all_nodup, Val := {ws}.Val, " ++
        s!"get := {ws}.get, set := {ws}.set, pred := {ws}.pred{bApp}, " ++
        s!"get_set_self := {ws}.get_set_self, " ++
        s!"get_set_ne := fun s _ _ v h => {ws}.get_set_ne s h v }",
      s!"@[reducible] {dMod}def {ws}.At{bStr} (s : {stTy}) : Mem 64 → Prop := " ++
        s!"LeanQbe.T.FC.Ext.Ws.At ({ws}.lens{bApp}).toStateLens s",
      s!"{tMod}theorem {ws}.At_eq{bStr} (s : {stTy}) : {ws}.At{bApp} s = ({sepRhs}) := by " ++
        s!"simp only [{ws}.At, LeanQbe.T.FC.Ext.Ws.At, {ws}.lens, " ++
        s!"LeanQbe.T.FC.Ext.SetLens.toStateLens, {ws}.Tag.all, List.map, " ++
        s!"LeanQbe.T.FC.Ext.Ws.sepL_cons, LeanQbe.T.FC.Ext.Ws.sepL_nil, " ++
        s!"Std.ExtHashMap.sep_emp, {ws}.pred, {ws}.get]"]
    let cmds := fl.foldl (init := body) fun acc f =>
      let acc1 := acc.push
        (s!"{tMod}theorem {ws}.pred_{f.name}{bStr} (v : {f.valTySrc}) : " ++
          s!"({ws}.lens{bApp}).pred .{f.name} v = ({f.predSrc}) v := rfl")
      if f.isConst || isUnitSt then acc1
      else acc1.push
        (s!"@[simp] {tMod}theorem {ws}.set_{f.name} (s : {stTy}) (v : {f.valTySrc}) : " ++
          s!"{ws}.set s .{f.name} v = \{ s with {f.name} := v } := rfl")
    cmds.forM emitCmdStr
  | none =>
    let mutFields := fl.filter (!·.isConst)
    let ofParams := " ".intercalate (mutFields.map fun f => s!"({f.name} : {f.valTySrc})")
    let ofBody := j (fl.map fun f =>
      if f.isConst then s!".{f.name} => ()" else s!".{f.name} => {f.name}")
    let ofApp := " ".intercalate (mutFields.map (·.name.toString))
    let sepRhsS := mkSepChainStr (fl.map fun f =>
      if f.isConst then s!"({f.predSrc}) ()" else s!"({f.predSrc}) (s.fn .{f.name})")
    let sepRhsOf := mkSepChainStr (fl.map fun f =>
      if f.isConst then s!"({f.predSrc}) ()" else s!"({f.predSrc}) {f.name}")
    let base := tagHdr ++ #[
      s!"{dMod}structure {ws} where fn : (t : {ws}.Tag) → {ws}.Val t",
      s!"@[reducible] {dMod}def {ws}.get (s : {ws}) (t : {ws}.Tag) : {ws}.Val t := s.fn t",
      s!"{dMod}def {ws}.set (s : {ws}) (t : {ws}.Tag) (v : {ws}.Val t) : {ws} :=" ++
        " ⟨fun j => if h : j = t then h ▸ v else s.fn j⟩",
      s!"{dMod}def {ws}.ofFn (f : (t : {ws}.Tag) → {ws}.Val t) : {ws} := ⟨f⟩",
      s!"{dMod}def {ws}.ofFields" ++ (if ofParams.isEmpty then "" else " " ++ ofParams) ++
        s!" : {ws} := ⟨fun | {ofBody}⟩",
      s!"{tMod}theorem {ws}.ext \{s₁ s₂ : {ws}} (h : ∀ t, s₁.get t = s₂.get t) : s₁ = s₂ := by " ++
        "cases s₁; cases s₂; congr; funext t; exact h t",
      s!"@[simp] {tMod}theorem {ws}.get_set_self (s : {ws}) (t : {ws}.Tag) (v : {ws}.Val t) : " ++
        s!"(s.set t v).get t = v := by simp [{ws}.get, {ws}.set]",
      s!"@[simp] {tMod}theorem {ws}.get_set_ne (s : {ws}) \{t₁ t₂ : {ws}.Tag} " ++
        s!"(h : t₂ ≠ t₁) (v : {ws}.Val t₁) : (s.set t₁ v).get t₂ = s.get t₂ := by " ++
        s!"simp [{ws}.get, {ws}.set, h]",
      s!"{dMod}def {ws}.pred{bStr} : (t : {ws}.Tag) → {ws}.Val t → Mem 64 → Prop | " ++
        j (fl.map fun f => s!".{f.name}, v => ({f.predSrc}) v"),
      s!"{dMod}def {ws}.lens{bStr} : LeanQbe.T.FC.Ext.SetLens {ws}.Tag {ws} := " ++
        s!"\{ tags := {ws}.Tag.all, nodup := {ws}.Tag.all_nodup, Val := {ws}.Val, " ++
        s!"get := {ws}.get, set := {ws}.set, pred := {ws}.pred{bApp}, " ++
        s!"get_set_self := {ws}.get_set_self, " ++
        s!"get_set_ne := fun s _ _ v h => {ws}.get_set_ne s h v }",
      s!"@[reducible] {dMod}def {ws}.At{bStr} (s : {ws}) : Mem 64 → Prop := " ++
        s!"LeanQbe.T.FC.Ext.Ws.At ({ws}.lens{bApp}).toStateLens s",
      s!"{tMod}theorem {ws}.At_eq{bStr} (s : {ws}) : {ws}.At{bApp} s = ({sepRhsS}) := by " ++
        s!"simp only [{ws}.At, LeanQbe.T.FC.Ext.Ws.At, {ws}.lens, " ++
        s!"LeanQbe.T.FC.Ext.SetLens.toStateLens, {ws}.Tag.all, List.map, " ++
        s!"LeanQbe.T.FC.Ext.Ws.sepL_cons, LeanQbe.T.FC.Ext.Ws.sepL_nil, " ++
        s!"Std.ExtHashMap.sep_emp, {ws}.pred, {ws}.get]",
      s!"{tMod}theorem {ws}.At_ofFields{bStr}" ++
        (if ofParams.isEmpty then "" else " " ++ ofParams) ++
        s!" : {ws}.At{bApp} ({ws}.ofFields" ++
        (if ofApp.isEmpty then "" else " " ++ ofApp) ++ s!") = ({sepRhsOf}) := by " ++
        s!"simp only [{ws}.At_eq, {ws}.ofFields]"]
    let cmds := fl.foldl (init := base) fun acc f =>
      let acc1 := acc.push
        s!"@[reducible] {dMod}def {ws}.{f.name} (s : {ws}) : {f.valTySrc} := s.fn .{f.name}"
        |>.push
        (s!"{tMod}theorem {ws}.pred_{f.name}{bStr} (v : {f.valTySrc}) : " ++
          s!"({ws}.lens{bApp}).pred .{f.name} v = ({f.predSrc}) v := rfl")
      if f.isConst then acc1
      else
        acc1.push
          (s!"@[simp] {tMod}theorem {ws}.ofFields_get_{f.name} {ofParams} : " ++
            s!"({ws}.ofFields {ofApp}).get .{f.name} = {f.name} := rfl")
    cmds.forM emitCmdStr

public def elabC0StateLensImpl (wsIdent : Ident) (stTyStx? : Option (TSyntax `term))
    (bStxs : Array (TSyntax `c0LensBinder))
    (fieldStxs : Array (TSyntax `c0LensField)) (visMode : Option Bool) : CommandElabM Unit :=
  elabC0StateLensCore wsIdent stTyStx? bStxs fieldStxs visMode

end
end LeanQbe.T.FC.Ext
