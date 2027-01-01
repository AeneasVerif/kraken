/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLitTc
public import LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacyBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Post-Inductive Let/Proj/Iota/Quot/Eta/ProofIrrel Zero-Hyp — Shard 1a:
  LPI Checker Definitions, Canonical Recursor/Iota Rules, & Iota/Proj Soundness
  (`SingleFile/UnivV2PostIndLpiTcBase`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev
.*Hyp`**):

Defines `V2PiLpiFlags`, `V2PiLpiSymTab`, `V2PiLpiLCtx`, canonical recursor types and iota
`VDefEq`s for `Nat`, `ByteArray`, and `Eq`, `v2PiLpiSymTabInv`, the decidable LPI step
combinator (`v2PiLpiWhnfIota`, `v2PiLpiStep`), `.letE`/`.proj` elaborator (`v2PiLpiElab`),
checker (`v2PiLpiCheckDeclAt`, `v2PiLpiCheckDecl`, `v2PiLpiDeclEntries`), and proves the
soundness lemmas for all 5 iota/`Quot.lift` rules and `ByteArray` `TrProj`.
-/

set_option autoImplicit false

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2PostIndLpiTcBase leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLpiTcBase

open Core.Spec
open Env.Decl Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open UnivKissatGEnvEnv (vNameByteArray vNameByteArrayMk)
open UnivV2All5ZeroHypDom (v2All5ZeroHypNameEq v2All5ZeroHypVNameEq)
open UnivV2PostIndTc (v2PiVal v2PiNamesNodup v2PiIsSafeDef v2PiVLevelEq v2PiVLevelWfB
  v2PiLkLevelToVLevel v2PiLkLevelsToVLevels)
open UnivV2PostIndLitTc

/-! ## 1. Flags, Canonical Recursor/Iota Specs, & Local Context -/

public section

/-- Feature availability flags `(hasNat, hasEq, hasByteArray, hasQuot)`. -/
abbrev V2PiLpiFlags := Bool × Bool × Bool × Bool

/-- Extended symbol table pairing feature flags with MR 223's `V2PiLitSymTab`. -/
abbrev V2PiLpiSymTab := V2PiLpiFlags × V2PiLitSymTab

/-- Local translation context: `(ty, none)` for `.vlam`, `(ty, some val)` for `.vlet`. -/
abbrev V2PiLpiLCtx := List (V2LitExpr × Option V2LitExpr)

/-- Embed a MR-223 `V2PiLitSymTab` with all LPI flags `false`. -/
@[expose] def v2PiLpiOfLitTab (tab : V2PiLitSymTab) : V2PiLpiSymTab :=
  ((false, false, false, false), tab)

/-- Canonical `Nat` `VInductType` and large-eliminating `VInductDecl`. -/
@[expose] def v2LpiNatIt : VInductType :=
  ⟨vNameNat, [],
    [ ⟨vNameNatZero, [], [], []⟩
    , ⟨vNameNatSucc, [.const vNameNat []], [.succ .zero], []⟩ ]⟩

@[expose] def v2LpiNatDecl : VInductDecl :=
  { uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false
  , types := [v2LpiNatIt] }

/-- Canonical `ByteArray` `VInductType` and large-eliminating `VInductDecl`. -/
@[expose] def v2LpiByteArrayIt : VInductType :=
  ⟨vNameByteArray, [], [⟨vNameByteArrayMk, [.const vNameNat []], [.succ .zero], []⟩]⟩

@[expose] def v2LpiByteArrayDecl : VInductDecl :=
  { uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false
  , types := [v2LpiByteArrayIt] }

/-- Canonical `Eq` `VInductType` (matching `canonEqDecl`). -/
@[expose] def v2LpiEqIt : VInductType :=
  ⟨vNameEq, [.bvar 1], [⟨vNameEqRefl, [], [], [.bvar 0]⟩]⟩

/-- Flat symbolic `V2LitExpr` type of `Nat.rec.{u}`. -/
@[expose] def v2LpiNatRecTypeLit : V2LitExpr :=
  let eNat := V2LitExpr.const vNameNat []
  let eZ := V2LitExpr.const vNameNatZero []
  let eS := V2LitExpr.const vNameNatSucc []
  .forallE (.forallE eNat (.sort (.param 0)))
    (.forallE (.app (.bvar 0) eZ)
      (.forallE
        (.forallE eNat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app eS (.bvar 1)))))
        (.forallE eNat (.app (.bvar 3) (.bvar 0)))))

/-- Flat symbolic `V2LitExpr` type of `ByteArray.rec.{u}`. -/
@[expose] def v2LpiByteArrayRecTypeLit : V2LitExpr :=
  let eNat := V2LitExpr.const vNameNat []
  let eBA := V2LitExpr.const vNameByteArray []
  let eMk := V2LitExpr.const vNameByteArrayMk []
  .forallE (.forallE eBA (.sort (.param 0)))
    (.forallE (.forallE eNat (.app (.bvar 1) (.app eMk (.bvar 0))))
      (.forallE eBA (.app (.bvar 2) (.bvar 0))))

/-- Flat symbolic `V2LitExpr` type of `Eq.rec.{u, v}`. -/
@[expose] def v2LpiEqRecTypeLit : V2LitExpr :=
  let eEq1 := V2LitExpr.const vNameEq [.param 1]
  let eRefl1 := V2LitExpr.const vNameEqRefl [.param 1]
  let eqApp (α a b : V2LitExpr) := V2LitExpr.app (.app (.app eEq1 α) a) b
  .forallE (.sort (.param 1))
    (.forallE (.bvar 0)
      (.forallE (.forallE (.bvar 1) (.forallE (eqApp (.bvar 2) (.bvar 1) (.bvar 0))
          (.sort (.param 0))))
        (.forallE (.app (.app (.bvar 0) (.bvar 1)) (.app (.app eRefl1 (.bvar 2)) (.bvar 1)))
          (.forallE (.bvar 3)
            (.forallE (eqApp (.bvar 4) (.bvar 3) (.bvar 0))
              (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)))))))

/-- Canonical flat `Nat.rec` zero iota `VDefEq`. -/
@[expose] def v2LpiNatIotaZeroDefEq : VDefEq :=
  let eNat := VExpr.const vNameNat []
  let eZ := VExpr.const vNameNatZero []
  let eS := VExpr.const vNameNatSucc []
  let T0 := VExpr.forallE eNat (.sort (.param 0))
  let T1 := VExpr.app (.bvar 0) eZ
  let T2 := VExpr.forallE eNat
    (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app eS (.bvar 1))))
  let lhs := VExpr.app (.app (.app (.app (.const vNameNat.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
    (.bvar 0)) eZ
  ⟨1, .lam T0 (.lam T1 (.lam T2 lhs)), .lam T0 (.lam T1 (.lam T2 (.bvar 1))),
    .forallE T0 (.forallE T1 (.forallE T2 (.app (.bvar 2) eZ)))⟩

/-- Canonical flat `Nat.rec` succ iota `VDefEq`. -/
@[expose] def v2LpiNatIotaSuccDefEq : VDefEq :=
  let eNat := VExpr.const vNameNat []
  let eZ := VExpr.const vNameNatZero []
  let eS := VExpr.const vNameNatSucc []
  let T0 := VExpr.forallE eNat (.sort (.param 0))
  let T1 := VExpr.app (.bvar 0) eZ
  let T2 := VExpr.forallE eNat
    (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app eS (.bvar 1))))
  let recN := VExpr.app (.app (.app (.app (.const vNameNat.mkRec [.param 0]) (.bvar 3)) (.bvar 2))
    (.bvar 1)) (.bvar 0)
  let lhs := VExpr.app (.app (.app (.app (.const vNameNat.mkRec [.param 0]) (.bvar 3)) (.bvar 2))
    (.bvar 1)) (.app eS (.bvar 0))
  let rhs := VExpr.app (.app (.bvar 1) (.bvar 0)) recN
  ⟨1, .lam T0 (.lam T1 (.lam T2 (.lam eNat lhs))),
    .lam T0 (.lam T1 (.lam T2 (.lam eNat rhs))),
    .forallE T0 (.forallE T1 (.forallE T2 (.forallE eNat (.app (.bvar 3) (.app eS (.bvar 0))))))⟩

/-- Canonical flat `ByteArray.rec` iota `VDefEq`. -/
@[expose] def v2LpiByteArrayIotaDefEq : VDefEq :=
  let eNat := VExpr.const vNameNat []
  let eBA := VExpr.const vNameByteArray []
  let eMk := VExpr.const vNameByteArrayMk []
  let T0 := VExpr.forallE eBA (.sort (.param 0))
  let T1 := VExpr.forallE eNat (.app (.bvar 1) (.app eMk (.bvar 0)))
  let lhs := VExpr.app (.app (.app (.const vNameByteArray.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
    (.app eMk (.bvar 0))
  ⟨1, .lam T0 (.lam T1 (.lam eNat lhs)), .lam T0 (.lam T1 (.lam eNat (.app (.bvar 1) (.bvar 0)))),
    .forallE T0 (.forallE T1 (.forallE eNat (.app (.bvar 2) (.app eMk (.bvar 0)))))⟩

/-- Canonical flat `Eq.rec` iota `VDefEq`. -/
@[expose] def v2LpiEqIotaDefEq : VDefEq :=
  let eEq := VExpr.const vNameEq [.param 1]
  let eRf := VExpr.const vNameEqRefl [.param 1]
  let T0 := VExpr.sort (.param 1)
  let T1 := VExpr.bvar 0
  let T2 := VExpr.forallE (.bvar 1)
    (.forallE (.app (.app (.app eEq (.bvar 2)) (.bvar 1)) (.bvar 0)) (.sort (.param 0)))
  let T3 := VExpr.app (.app (.bvar 0) (.bvar 1)) (.app (.app eRf (.bvar 2)) (.bvar 1))
  let lhs := VExpr.app (.app (.app (.app (.app (.app (.const vNameEq.mkRec [.param 0, .param 1])
    (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)) (.bvar 2)) (.app (.app eRf (.bvar 3)) (.bvar 2))
  let ty := VExpr.app (.app (.bvar 1) (.bvar 2)) (.app (.app eRf (.bvar 3)) (.bvar 2))
  ⟨2, .lam T0 (.lam T1 (.lam T2 (.lam T3 lhs))), .lam T0 (.lam T1 (.lam T2 (.lam T3 (.bvar 0)))),
    .forallE T0 (.forallE T1 (.forallE T2 (.forallE T3 ty)))⟩

@[expose] def v2LpiEqTypeLit : V2LitExpr := v2LitExprOfVExpr vEqType
@[expose] def v2LpiEqReflTypeLit : V2LitExpr := v2LitExprOfVExpr vEqReflType
@[expose] def v2LpiQuotTypeLit : V2LitExpr := v2LitExprOfVExpr vQuotType
@[expose] def v2LpiQuotMkTypeLit : V2LitExpr := v2LitExprOfVExpr vQuotMkType
@[expose] def v2LpiQuotLiftTypeLit : V2LitExpr := v2LitExprOfVExpr vQuotLiftType
@[expose] def v2LpiQuotIndTypeLit : V2LitExpr := v2LitExprOfVExpr vQuotIndType

/-- Soundness invariant connecting `st : V2PiLpiSymTab` to `(budSub, env, lkenvC)`. -/
@[expose] def v2PiLpiSymTabInv (st : V2PiLpiSymTab) (budSub : VBudget) (env : Spec.VEnv)
    (lkenvC : LkEnv) : Prop :=
  v2PiLitSymTabInv st.2 budSub env ∧
  (st.1.1 = true →
    env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ ∧
    env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ ∧
    env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ ∧
    env.constants vNameNat.mkRec = some ⟨1, v2LpiNatRecTypeLit.toVExpr⟩ ∧
    budSub.okConst vNameNat [] ∧
    budSub.okConst vNameNatZero [] ∧
    budSub.okConst vNameNatSucc [] ∧
    env.defeqs v2LpiNatIotaZeroDefEq ∧
    env.defeqs v2LpiNatIotaSuccDefEq ∧
    (∀ u, u ≤ 8 →
      budSub.okConst vNameNat.mkRec [u] ∧
      budSub.okDefEq v2LpiNatIotaZeroDefEq [u] ∧
      budSub.okDefEq v2LpiNatIotaSuccDefEq [u])) ∧
  (st.1.2.1 = true →
    env.constants vNameEq = some ⟨1, vEqType⟩ ∧
    env.constants vNameEqRefl = some ⟨1, vEqReflType⟩ ∧
    env.constants vNameEq.mkRec = some ⟨2, v2LpiEqRecTypeLit.toVExpr⟩ ∧
    budSub.okConst vNameEq [1] ∧ budSub.okConst vNameEq [0] ∧
    budSub.okConst vNameEqRefl [1] ∧ budSub.okConst vNameEqRefl [0] ∧
    env.defeqs v2LpiEqIotaDefEq ∧
    (∀ u, u ≤ 8 →
      budSub.okConst vNameEq.mkRec [u, 1] ∧ budSub.okConst vNameEq.mkRec [u, 0] ∧
      budSub.okDefEq v2LpiEqIotaDefEq [u, 1] ∧ budSub.okDefEq v2LpiEqIotaDefEq [u, 0])) ∧
  (st.1.2.2.1 = true →
    env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ ∧
    env.constants vNameByteArray = some ⟨0, .sort (.succ .zero)⟩ ∧
    env.constants vNameByteArrayMk =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameByteArray [])⟩ ∧
    env.constants vNameByteArray.mkRec = some ⟨1, v2LpiByteArrayRecTypeLit.toVExpr⟩ ∧
    budSub.okConst vNameNat [] ∧
    budSub.okConst vNameByteArray [] ∧
    budSub.okConst vNameByteArrayMk [] ∧
    env.defeqs v2LpiByteArrayIotaDefEq ∧
    (∀ u, u ≤ 8 →
      budSub.okConst vNameByteArray.mkRec [u] ∧
      budSub.okDefEq v2LpiByteArrayIotaDefEq [u]) ∧
    ∃ (iv : LkInductiveVal) (cv : LkConstructorVal),
      lkenvC.find? (lkStrName1 "ByteArray") = some (.inductInfo iv) ∧
      iv.ctors = [lkStrName2 "ByteArray" "mk"] ∧
      iv.numParams = 0 ∧ iv.numIndices = 0 ∧
      lkenvC.find? (lkStrName2 "ByteArray" "mk") = some (.ctorInfo cv) ∧
      cv.induct = lkStrName1 "ByteArray" ∧ cv.numParams = 0 ∧ cv.numFields = 1) ∧
  (st.1.2.2.2 = true →
    QuotInitialized env ∧
    (∀ u, u ≤ 8 →
      budSub.okConst vNameQuot [u] ∧ budSub.okConst vNameQuotMk [u] ∧
      budSub.okConst vNameQuotInd [u] ∧ budSub.okDefEq vQuotIndDefEq [u]) ∧
    (∀ u w, u ≤ 8 → w ≤ 8 →
      budSub.okConst vNameQuotLift [u, w] ∧ budSub.okDefEq vQuotLiftDefEq [u, w]))

@[expose] def v2LpiLCtxToVCtx : V2PiLpiLCtx → List V2LitExpr
  | [] => []
  | (ty, none) :: rest => ty :: v2LpiLCtxToVCtx rest
  | (_, some _) :: rest => v2LpiLCtxToVCtx rest

@[expose] def v2LpiLCtxToVLCtx : V2PiLpiLCtx → VLCtx
  | [] => .empty
  | (ty, none) :: rest => (v2LpiLCtxToVLCtx rest).pushLam none ty.toVExpr
  | (ty, some val) :: rest => (v2LpiLCtxToVLCtx rest).pushLet none ty.toVExpr val.toVExpr

@[expose] def v2LpiLCtxLookupBVar : V2PiLpiLCtx → Nat → Option V2LitExpr
  | [], _ => none
  | (_, none) :: _, 0 => some (.bvar 0)
  | (_, some val) :: _, 0 => some val
  | (_, none) :: rest, i + 1 => (v2LpiLCtxLookupBVar rest i).map (·.liftN 1 0)
  | (_, some _) :: rest, i + 1 => v2LpiLCtxLookupBVar rest i

@[expose] def v2LpiUnlift1? (c : Nat) : V2LitExpr → Option V2LitExpr
  | .bvar i =>
    if i < c then some (.bvar i) else if Nat.beq i c then none else some (.bvar (i - 1))
  | .sort u => some (.sort u)
  | .const nm ls => some (.const nm ls)
  | .app f a =>
    match v2LpiUnlift1? c f, v2LpiUnlift1? c a with
    | some f', some a' => some (.app f' a')
    | _, _ => none
  | .lam d b =>
    match v2LpiUnlift1? c d, v2LpiUnlift1? (c + 1) b with
    | some d', some b' => some (.lam d' b')
    | _, _ => none
  | .forallE d b =>
    match v2LpiUnlift1? c d, v2LpiUnlift1? (c + 1) b with
    | some d', some b' => some (.forallE d' b')
    | _, _ => none
  | .natLit n => some (.natLit n)
  | .strLit bs => some (.strLit bs)

@[expose] def v2LpiChkTy (val : Nat → Nat)
    (inf : List V2LitExpr → V2LitExpr → Option V2LitExpr)
    (defEq : List V2LitExpr → V2LitExpr → V2LitExpr → Option V2LitExpr)
    (Γ : List V2LitExpr) (e expected : V2LitExpr) : Bool :=
  match inf Γ e with
  | some te =>
    if v2LitExprEq te expected then true
    else match defEq Γ te expected with
      | some (.sort u0) => Nat.ble (u0.eval val) 8
      | _ => false
  | none => false

@[expose] def v2PiLpiSpecialConst (fl : V2PiLpiFlags) (U : Nat) (val : Nat → Nat)
    (c : VName) (ls : List VLevel) : Option V2LitExpr :=
  let (hasNat, hasEq, hasBA, hasQuot) := fl
  if hasNat && v2All5ZeroHypVNameEq c vNameNat.mkRec then
    match ls with
    | [u] => if v2PiVLevelWfB U u && Nat.ble (u.eval val) 8 then
        some (v2LpiNatRecTypeLit.instL [u]) else none
    | _ => none
  else if hasBA && v2All5ZeroHypVNameEq c vNameByteArray.mkRec then
    match ls with
    | [u] => if v2PiVLevelWfB U u && Nat.ble (u.eval val) 8 then
        some (v2LpiByteArrayRecTypeLit.instL [u]) else none
    | _ => none
  else if hasEq && v2All5ZeroHypVNameEq c vNameEq then
    match ls with
    | [v] => if v2PiVLevelWfB U v && (Nat.beq (v.eval val) 1 || Nat.beq (v.eval val) 0) then
        some (v2LpiEqTypeLit.instL [v]) else none
    | _ => none
  else if hasEq && v2All5ZeroHypVNameEq c vNameEqRefl then
    match ls with
    | [v] => if v2PiVLevelWfB U v && (Nat.beq (v.eval val) 1 || Nat.beq (v.eval val) 0) then
        some (v2LpiEqReflTypeLit.instL [v]) else none
    | _ => none
  else if hasEq && v2All5ZeroHypVNameEq c vNameEq.mkRec then
    match ls with
    | [u, v] => if v2PiVLevelWfB U u && v2PiVLevelWfB U v && Nat.ble (u.eval val) 8 &&
         (Nat.beq (v.eval val) 1 || Nat.beq (v.eval val) 0) then
        some (v2LpiEqRecTypeLit.instL [u, v]) else none
    | _ => none
  else if hasQuot && v2All5ZeroHypVNameEq c vNameQuot then
    match ls with
    | [u] => if v2PiVLevelWfB U u && Nat.ble (u.eval val) 8 then
        some (v2LpiQuotTypeLit.instL [u]) else none
    | _ => none
  else if hasQuot && v2All5ZeroHypVNameEq c vNameQuotMk then
    match ls with
    | [u] => if v2PiVLevelWfB U u && Nat.ble (u.eval val) 8 then
        some (v2LpiQuotMkTypeLit.instL [u]) else none
    | _ => none
  else if hasQuot && v2All5ZeroHypVNameEq c vNameQuotLift then
    match ls with
    | [u, v] => if v2PiVLevelWfB U u && v2PiVLevelWfB U v &&
         Nat.ble (u.eval val) 8 && Nat.ble (v.eval val) 8 then
        some (v2LpiQuotLiftTypeLit.instL [u, v]) else none
    | _ => none
  else if hasQuot && v2All5ZeroHypVNameEq c vNameQuotInd then
    match ls with
    | [u] => if v2PiVLevelWfB U u && Nat.ble (u.eval val) 8 then
        some (v2LpiQuotIndTypeLit.instL [u]) else none
    | _ => none
  else none

@[expose] def v2LpiIsRecHead (fl : V2PiLpiFlags) : V2LitExpr → Bool
  | .app (.app (.const c [_]) _) _ => fl.2.2.1 && v2All5ZeroHypVNameEq c vNameByteArray.mkRec
  | .app (.app (.app (.const c [_]) _) _) _ => fl.1 && v2All5ZeroHypVNameEq c vNameNat.mkRec
  | .app (.app (.app (.app (.app (.const c [_, _]) _) _) _) _) _ =>
    (fl.2.1 && v2All5ZeroHypVNameEq c vNameEq.mkRec) ||
    (fl.2.2.2 && v2All5ZeroHypVNameEq c vNameQuotLift)
  | _ => false

@[expose] def v2PiLpiWhnfIota (fl : V2PiLpiFlags) (U : Nat) (val : Nat → Nat)
    (inf : List V2LitExpr → V2LitExpr → Option V2LitExpr)
    (defEq : List V2LitExpr → V2LitExpr → V2LitExpr → Option V2LitExpr)
    (Γ : List V2LitExpr) : V2LitExpr → Option (V2LitExpr × V2LitExpr)
  | .app (.app (.app (.const c [u]) motive) minor) (.app (.const cmk []) a) =>
    if fl.2.2.1 && v2All5ZeroHypVNameEq c vNameByteArray.mkRec &&
       v2All5ZeroHypVNameEq cmk vNameByteArrayMk &&
       v2PiVLevelWfB U u && Nat.ble (u.eval val) 7 then
      let eNat := V2LitExpr.const vNameNat []
      let motiveTy := V2LitExpr.forallE (.const vNameByteArray []) (.sort u)
      let minorTy := V2LitExpr.forallE eNat
        (.app (motive.liftN 1 0) (.app (.const vNameByteArrayMk []) (.bvar 0)))
      if v2LpiChkTy val inf defEq Γ motive motiveTy &&
         v2LpiChkTy val inf defEq Γ minor minorTy &&
         v2LpiChkTy val inf defEq Γ a eNat then
        some (.app minor a, .app motive (.app (.const vNameByteArrayMk []) a))
      else none
    else none
  | .app (.app (.app (.app (.const c [u]) motive) z) s) major =>
    if fl.1 && v2All5ZeroHypVNameEq c vNameNat.mkRec &&
       v2PiVLevelWfB U u && Nat.ble (u.eval val) 7 then
      let eNat := V2LitExpr.const vNameNat []
      let eZ := V2LitExpr.const vNameNatZero []
      let eS := V2LitExpr.const vNameNatSucc []
      let motiveTy := V2LitExpr.forallE eNat (.sort u)
      let zTy := V2LitExpr.app motive eZ
      let sTy := V2LitExpr.forallE eNat
        (.forallE (.app (motive.liftN 1 0) (.bvar 0))
          (.app (motive.liftN 2 0) (.app eS (.bvar 1))))
      match major with
      | .const cz [] =>
        if v2All5ZeroHypVNameEq cz vNameNatZero &&
           v2LpiChkTy val inf defEq Γ motive motiveTy &&
           v2LpiChkTy val inf defEq Γ z zTy &&
           v2LpiChkTy val inf defEq Γ s sTy then
          some (z, .app motive eZ)
        else none
      | .natLit 0 =>
        if v2LpiChkTy val inf defEq Γ motive motiveTy &&
           v2LpiChkTy val inf defEq Γ z zTy &&
           v2LpiChkTy val inf defEq Γ s sTy then
          some (z, .app motive eZ)
        else none
      | .app (.const cs []) n =>
        if v2All5ZeroHypVNameEq cs vNameNatSucc &&
           v2LpiChkTy val inf defEq Γ motive motiveTy &&
           v2LpiChkTy val inf defEq Γ z zTy &&
           v2LpiChkTy val inf defEq Γ s sTy &&
           v2LpiChkTy val inf defEq Γ n eNat then
          let recN := V2LitExpr.app (.app (.app (.app (.const vNameNat.mkRec [u]) motive) z) s) n
          some (.app (.app s n) recN, .app motive (.app eS n))
        else none
      | .natLit (k + 1) =>
        let n := V2LitExpr.natLit k
        if v2LpiChkTy val inf defEq Γ motive motiveTy &&
           v2LpiChkTy val inf defEq Γ z zTy &&
           v2LpiChkTy val inf defEq Γ s sTy &&
           v2LpiChkTy val inf defEq Γ n eNat then
          let recN := V2LitExpr.app (.app (.app (.app (.const vNameNat.mkRec [u]) motive) z) s) n
          some (.app (.app s n) recN, .app motive (.app eS n))
        else none
      | _ => none
    else none
  | .app (.app (.app (.app (.app (.app (.const c [u, v]) α) a) motive) h) b)
      (.app (.app (.const cr [v']) α') a') =>
    if fl.2.1 && v2All5ZeroHypVNameEq c vNameEq.mkRec &&
       v2All5ZeroHypVNameEq cr vNameEqRefl &&
       v2PiVLevelWfB U u && v2PiVLevelWfB U v && Nat.ble (u.eval val) 7 &&
       (Nat.beq (v.eval val) 1 || Nat.beq (v.eval val) 0) &&
       v2PiVLevelEq v' v && v2LitExprEq α' α && v2LitExprEq a' a && v2LitExprEq b a then
      let eEq := V2LitExpr.const vNameEq [v]
      let eRf := V2LitExpr.const vNameEqRefl [v]
      let eqApp (x y z : V2LitExpr) := V2LitExpr.app (.app (.app eEq x) y) z
      let motiveTy := V2LitExpr.forallE α
        (.forallE (eqApp (α.liftN 1 0) (a.liftN 1 0) (.bvar 0)) (.sort u))
      let hTy := V2LitExpr.app (.app motive a) (.app (.app eRf α) a)
      if v2LpiChkTy val inf defEq Γ α (.sort v) && v2LpiChkTy val inf defEq Γ a α &&
         v2LpiChkTy val inf defEq Γ motive motiveTy && v2LpiChkTy val inf defEq Γ h hTy then
        some (h, hTy)
      else none
    else none
  | .app (.app (.app (.app (.app (.app (.const c [u, v]) α) r) β) f0) h)
      (.app (.app (.app (.const cmk [u']) α') r') a) =>
    if fl.2.1 && fl.2.2.2 && v2All5ZeroHypVNameEq c vNameQuotLift &&
       v2All5ZeroHypVNameEq cmk vNameQuotMk &&
       v2PiVLevelWfB U u && v2PiVLevelWfB U v &&
       Nat.ble (u.eval val) 7 && (Nat.beq (v.eval val) 1 || Nat.beq (v.eval val) 0) &&
       v2PiVLevelEq u' u && v2LitExprEq α' α && v2LitExprEq r' r then
      let rTy := V2LitExpr.forallE α (.forallE (α.liftN 1 0) (.sort .zero))
      let fTy := V2LitExpr.forallE α (β.liftN 1 0)
      let eEq := V2LitExpr.const vNameEq [v]
      let hTy := V2LitExpr.forallE α
        (.forallE (α.liftN 1 0)
          (.forallE (.app (.app (r.liftN 2 0) (.bvar 1)) (.bvar 0))
            (.app (.app (.app eEq (β.liftN 3 0))
              (.app (f0.liftN 3 0) (.bvar 2)))
              (.app (f0.liftN 3 0) (.bvar 1)))))
      if v2LpiChkTy val inf defEq Γ α (.sort u) && v2LpiChkTy val inf defEq Γ r rTy &&
         v2LpiChkTy val inf defEq Γ β (.sort v) && v2LpiChkTy val inf defEq Γ f0 fTy &&
         v2LpiChkTy val inf defEq Γ h hTy && v2LpiChkTy val inf defEq Γ a α then
        some (.app f0 a, β)
      else none
    else none
  | _ => none

@[expose] def v2PiLpiDefEqStruct (tab : V2PiLitSymTab) (U : Nat) (val : Nat → Nat)
    (defEq : List V2LitExpr → V2LitExpr → V2LitExpr → Option V2LitExpr)
    (Γ : List V2LitExpr) : V2LitExpr → V2LitExpr → Option V2LitExpr
  | .const c [], .natLit 0 =>
    if v2All5ZeroHypVNameEq c vNameNatZero && v2LitHasNatTab tab then some (.const vNameNat [])
    else none
  | .natLit 0, .const c [] =>
    if v2All5ZeroHypVNameEq c vNameNatZero && v2LitHasNatTab tab then some (.const vNameNat [])
    else none
  | .app (.const c []) n, .natLit (k + 1) =>
    if v2All5ZeroHypVNameEq c vNameNatSucc && v2LitHasNatTab tab then
      match defEq Γ n (.natLit k) with
      | some tn =>
        if v2LitExprEq tn (.const vNameNat []) then some (.const vNameNat [])
        else match defEq Γ tn (.const vNameNat []) with
          | some (.sort u) => if Nat.ble (u.eval val) 8 then some (.const vNameNat []) else none
          | _ => none
      | none => none
    else none
  | .natLit (k + 1), .app (.const c []) n =>
    if v2All5ZeroHypVNameEq c vNameNatSucc && v2LitHasNatTab tab then
      match defEq Γ (.natLit k) n with
      | some tn =>
        if v2LitExprEq tn (.const vNameNat []) then some (.const vNameNat [])
        else match defEq Γ tn (.const vNameNat []) with
          | some (.sort u) => if Nat.ble (u.eval val) 8 then some (.const vNameNat []) else none
          | _ => none
      | none => none
    else none
  | .sort u, .sort w =>
    if v2PiVLevelWfB U u && v2PiVLevelWfB U w &&
       v2LitVLevelEquivB u w && Nat.ble (u.eval val + 1) 8 then some (.sort (.succ u))
    else none
  | .app f1 a1, .app f2 a2 =>
    match defEq Γ f1 f2 with
    | some (.forallE A B) =>
      match defEq Γ a1 a2 with
      | some ta =>
        if v2LitExprEq ta A then some (B.inst a1 0)
        else match defEq Γ ta A with
          | some (.sort ua) => if Nat.ble (ua.eval val) 8 then some (B.inst a1 0) else none
          | _ => none
      | none => none
    | _ => none
  | .forallE A1 B1, .forallE A2 B2 =>
    match defEq Γ A1 A2 with
    | some (.sort u) =>
      if Nat.ble (u.eval val) 8 then
        match defEq (A1 :: Γ) B1 B2 with
        | some (.sort w) => if Nat.ble (w.eval val) 8 then some (.sort (.imax u w)) else none
        | _ => none
      else none
    | _ => none
  | .lam A1 b1, .lam A2 b2 =>
    match defEq Γ A1 A2 with
    | some (.sort u) =>
      if Nat.ble (u.eval val) 8 then
        match defEq (A1 :: Γ) b1 b2 with
        | some B => some (.forallE A1 B)
        | none => none
      else none
    | _ => none
  | _, _ => none

@[expose] def v2PiLpiDefEqEtaL (val : Nat → Nat)
    (inf : List V2LitExpr → V2LitExpr → Option V2LitExpr)
    (defEq : List V2LitExpr → V2LitExpr → V2LitExpr → Option V2LitExpr)
    (Γ : List V2LitExpr) (e1 e2 : V2LitExpr) : Option V2LitExpr :=
  match e1 with
  | .lam A (.app g (.bvar 0)) =>
    match v2LpiUnlift1? 0 g with
    | some g0 =>
      match inf Γ A with
      | some (.sort u) =>
        if Nat.ble (u.eval val) 8 then
          match defEq Γ g0 e2 with
          | some (.forallE A' B) => if v2LitExprEq A' A then some (.forallE A B) else none
          | _ => none
        else none
      | _ => none
    | none => none
  | _ => none

@[expose] def v2PiLpiStep (st : V2PiLpiSymTab) (U : Nat) (val : Nat → Nat) :
    Nat →
      (List V2LitExpr → V2LitExpr → Option V2LitExpr) ×
      (List V2LitExpr → V2LitExpr → Option (V2LitExpr × V2LitExpr)) ×
      (List V2LitExpr → V2LitExpr → V2LitExpr → Option V2LitExpr)
  | 0 => (fun _ _ => none, fun _ _ => none, fun _ _ _ => none)
  | f + 1 =>
    let (inf, whnf, defEq) := v2PiLpiStep st U val f
    let (fl, tab) := st
    let infNext (Γ : List V2LitExpr) : V2LitExpr → Option V2LitExpr
      | .bvar i => (Γ[i]?).map (·.liftN (i + 1) 0)
      | .sort l =>
        if v2PiVLevelWfB U l && Nat.ble (l.eval val + 1) 8 then some (.sort (.succ l)) else none
      | .const c ls =>
        match v2PiLpiSpecialConst fl U val c ls with
        | some ty => some ty
        | none =>
          match v2PiLitLookup tab c with
          | some (uvc, ok0, tyc, _) =>
            if v2PiLitLevelsOkAt true U uvc ok0 val ls then some (tyc.instL ls) else none
          | none => none
      | .natLit _ => if v2LitHasNatTab tab then some (.const vNameNat []) else none
      | .strLit _ => if v2LitHasStrTab tab then some (.const vNameString []) else none
      | .lam A b =>
        match inf Γ A with
        | some (.sort u) =>
          if Nat.ble (u.eval val) 8 then
            match inf (A :: Γ) b with | some B => some (.forallE A B) | none => none
          else none
        | _ => none
      | .forallE A B =>
        match inf Γ A with
        | some (.sort u) =>
          if Nat.ble (u.eval val) 8 then
            match inf (A :: Γ) B with
            | some (.sort w) => if Nat.ble (w.eval val) 8 then some (.sort (.imax u w)) else none
            | _ => none
          else none
        | _ => none
      | .app g a =>
        match inf Γ g with
        | some (.forallE A B) => if v2LpiChkTy val inf defEq Γ a A then some (B.inst a 0) else none
        | some tg =>
          match whnf Γ tg with
          | some (.forallE A B, .sort u) =>
            if Nat.ble (u.eval val) 8 && v2LpiChkTy val inf defEq Γ a A then some (B.inst a 0)
            else none
          | _ => none
        | none => none
    let whnfNext (Γ : List V2LitExpr) : V2LitExpr → Option (V2LitExpr × V2LitExpr)
      | .const c ls =>
        match v2PiLitLookup tab c with
        | some (uvc, ok0, tyc, some valc) =>
          if v2PiLitLevelsOkAt true U uvc ok0 val ls then some (valc.instL ls, tyc.instL ls)
          else none
        | _ => none
      | e@(.app g a) =>
        match g with
        | .lam A b =>
          match inf Γ A with
          | some (.sort u) =>
            if Nat.ble (u.eval val) 8 then
              match inf (A :: Γ) b with
              | some B =>
                if v2LpiChkTy val inf defEq Γ a A then some (b.inst a 0, B.inst a 0) else none
              | none => none
            else none
          | _ => none
        | _ =>
          match v2PiLpiWhnfIota fl U val inf defEq Γ e with
          | some res => some res
          | none =>
            match whnf Γ g with
            | some (g', .forallE A B) =>
              if v2LpiChkTy val inf defEq Γ a A then some (.app g' a, B.inst a 0) else none
            | _ =>
              if v2LpiIsRecHead fl g then
                match inf Γ g with
                | some (.forallE A B) =>
                  match whnf Γ a with
                  | some (a', ta) =>
                    if v2LitExprEq ta A then some (.app g a', B.inst a 0)
                    else match defEq Γ ta A with
                      | some (.sort ua) =>
                        if Nat.ble (ua.eval val) 8 then some (.app g a', B.inst a 0) else none
                      | _ => none
                  | none => none
                | _ => none
              else none
      | _ => none
    let defEqNext (Γ : List V2LitExpr) (e1 e2 : V2LitExpr) : Option V2LitExpr :=
      if v2LitExprEq e1 e2 then inf Γ e1
      else match v2PiLpiDefEqStruct tab U val defEq Γ e1 e2 with
        | some T => some T
        | none => match v2PiLpiDefEqEtaL val inf defEq Γ e1 e2 with
          | some T => some T
          | none => match v2PiLpiDefEqEtaL val inf defEq Γ e2 e1 with
            | some T => some T
            | none =>
              match whnf Γ e1 with
              | some (e1', T1) =>
                match defEq Γ e1' e2 with
                | some T2 =>
                  if v2LitExprEq T1 T2 then some T2
                  else match defEq Γ T1 T2 with
                    | some (.sort u) => if Nat.ble (u.eval val) 8 then some T2 else none
                    | _ => none
                | none =>
                  match whnf Γ e2 with
                  | some (e2', T2) =>
                    match defEq Γ e1 e2' with
                    | some T1 =>
                      if v2LitExprEq T2 T1 then some T1
                      else match defEq Γ T2 T1 with
                        | some (.sort u) => if Nat.ble (u.eval val) 8 then some T1 else none
                        | _ => none
                    | none => none
                  | none => none
              | none =>
                match whnf Γ e2 with
                | some (e2', T2) =>
                  match defEq Γ e1 e2' with
                  | some T1 =>
                    if v2LitExprEq T2 T1 then some T1
                    else match defEq Γ T2 T1 with
                      | some (.sort u) => if Nat.ble (u.eval val) 8 then some T1 else none
                      | _ => none
                  | none => none
                | none =>
                  match inf Γ e1 with
                  | some t1 =>
                    match inf Γ t1 with
                    | some (.sort u1) =>
                      if v2PiVLevelWfB U u1 && v2LitVLevelEquivB u1 .zero &&
                         v2LpiChkTy val inf defEq Γ e2 t1 then some t1
                      else none
                    | _ => none
                  | none => none
    (infNext, whnfNext, defEqNext)

@[expose] def v2PiLpiElab (st : V2PiLpiSymTab) (lps : List LkName) (val : Nat → Nat)
    (fuel : Nat) : V2PiLpiLCtx → LkExpr → Option V2LitExpr
  | Δ, .bvar i => v2LpiLCtxLookupBVar Δ i
  | _, .sort l => (v2PiLkLevelToVLevel lps l).map .sort
  | _, .const nm ls => (v2PiLkLevelsToVLevels lps ls).map (.const (lkNameToVName nm))
  | Δ, .app f a =>
    match v2PiLpiElab st lps val fuel Δ f, v2PiLpiElab st lps val fuel Δ a with
    | some f', some a' => some (.app f' a')
    | _, _ => none
  | Δ, .lam _ d b _ =>
    match v2PiLpiElab st lps val fuel Δ d with
    | some d' =>
      match v2PiLpiElab st lps val fuel ((d', none) :: Δ) b with
      | some b' => some (.lam d' b')
      | none => none
    | none => none
  | Δ, .forallE _ d b _ =>
    match v2PiLpiElab st lps val fuel Δ d with
    | some d' =>
      match v2PiLpiElab st lps val fuel ((d', none) :: Δ) b with
      | some b' => some (.forallE d' b')
      | none => none
    | none => none
  | _, .lit (.natVal n) => some (.natLit n)
  | _, .lit (.strVal bs) => some (.strLit bs)
  | Δ, .letE _ ty v body _ =>
    match v2PiLpiElab st lps val fuel Δ ty, v2PiLpiElab st lps val fuel Δ v with
    | some ty', some v' =>
      let Γ := v2LpiLCtxToVCtx Δ
      let step := v2PiLpiStep st lps.length val fuel
      match step.1 Γ ty' with
      | some (.sort u) =>
        if Nat.ble (u.eval val) 8 && v2LpiChkTy val step.1 step.2.2 Γ v' ty' then
          v2PiLpiElab st lps val fuel ((ty', some v') :: Δ) body
        else none
      | _ => none
    | _, _ => none
  | Δ, .proj sname idx e =>
    if st.1.2.2.1 && v2All5ZeroHypNameEq sname (lkStrName1 "ByteArray") && Nat.beq idx 0 then
      match v2PiLpiElab st lps val fuel Δ e with
      | some e' =>
        let Γ := v2LpiLCtxToVCtx Δ
        let step := v2PiLpiStep st lps.length val fuel
        let eBA := V2LitExpr.const vNameByteArray []
        if v2LpiChkTy val step.1 step.2.2 Γ e' eBA then
          let motive := V2LitExpr.lam eBA (.const vNameNat [])
          let minor := V2LitExpr.lam (.const vNameNat []) (.bvar 0)
          some (.app (.app (.app (.const vNameByteArray.mkRec [.succ .zero]) motive) minor) e')
        else none
      | none => none
    else none
  | _, .fvar _ | _, .mvar _ | _, .mdata _ _ => none

@[expose] def v2PiLpiDefaultFuel : Nat := 40

@[expose] def v2PiLpiCheckDeclAt (st : V2PiLpiSymTab) (val : Nat → Nat) (fuel : Nat) :
    LkDecl → Bool
  | .defnDecl dv =>
    let lps := dv.toConstantVal.levelParams
    v2PiIsSafeDef dv.safety && v2PiNamesNodup lps &&
    match v2PiLpiElab st lps val fuel [] dv.toConstantVal.type,
          v2PiLpiElab st lps val fuel [] dv.value with
    | some ty', some val' =>
      let step := v2PiLpiStep st lps.length val fuel
      match step.1 [] ty' with
      | some (.sort u) => Nat.ble (u.eval val) 8 && v2LpiChkTy val step.1 step.2.2 [] val' ty'
      | _ => false
    | _, _ => false
  | .thmDecl tv =>
    let lps := tv.toConstantVal.levelParams
    v2PiNamesNodup lps &&
    match v2PiLpiElab st lps val fuel [] tv.toConstantVal.type,
          v2PiLpiElab st lps val fuel [] tv.value with
    | some ty', some val' =>
      let step := v2PiLpiStep st lps.length val fuel
      match step.1 [] ty' with
      | some (.sort u) => Nat.ble (u.eval val) 8 && v2LpiChkTy val step.1 step.2.2 [] val' ty'
      | _ => false
    | _, _ => false
  | _ => false

@[expose] def v2PiLpiCheckDecl (st : V2PiLpiSymTab) (d : LkDecl) : Bool :=
  v2PiLitCheckDecl st.2 d ||
  match d with
  | .defnDecl dv =>
    v2PiLpiCheckDeclAt st (v2PiVal dv.toConstantVal.levelParams.length) v2PiLpiDefaultFuel d
  | .thmDecl tv =>
    v2PiLpiCheckDeclAt st (v2PiVal tv.toConstantVal.levelParams.length) v2PiLpiDefaultFuel d
  | _ => false

@[expose] def v2PiLpiDeclEntries (st : V2PiLpiSymTab) (d : LkDecl) : V2PiLitSymTab :=
  if v2PiLitCheckDecl st.2 d then v2PiLitDeclEntries st.2 d
  else match d with
  | .defnDecl dv =>
    let lps := dv.toConstantVal.levelParams
    let val1 := v2PiVal lps.length
    let ok0 := lps.isEmpty || v2PiLpiCheckDeclAt st v2PiVal0 v2PiLpiDefaultFuel d
    match v2PiLpiElab st lps val1 v2PiLpiDefaultFuel [] dv.toConstantVal.type,
          v2PiLpiElab st lps val1 v2PiLpiDefaultFuel [] dv.value with
    | some ty', some val' =>
      [(lkNameToVName dv.toConstantVal.name, lps.length, ok0, ty', some val')]
    | _, _ => []
  | .thmDecl tv =>
    let lps := tv.toConstantVal.levelParams
    let val1 := v2PiVal lps.length
    let ok0 := lps.isEmpty || v2PiLpiCheckDeclAt st v2PiVal0 v2PiLpiDefaultFuel d
    match v2PiLpiElab st lps val1 v2PiLpiDefaultFuel [] tv.toConstantVal.type with
    | some ty' => [(lkNameToVName tv.toConstantVal.name, lps.length, ok0, ty', none)]
    | none => []
  | _ => []

theorem v2PiLitCheckDecl_to_lpi {fl : V2PiLpiFlags} {tab : V2PiLitSymTab} {d : LkDecl}
    (h : v2PiLitCheckDecl tab d = true) : v2PiLpiCheckDecl (fl, tab) d = true :=
  Bool.or_eq_true_iff.mpr (Or.inl h)

theorem v2PiLpiDeclEntries_of_lit {fl : V2PiLpiFlags} {tab : V2PiLitSymTab} {d : LkDecl}
    (h : v2PiLitCheckDecl tab d = true) :
    v2PiLpiDeclEntries (fl, tab) d = v2PiLitDeclEntries tab d := by
  unfold v2PiLpiDeclEntries; rw [ite_eq_left h]

end

/-! ## 2. Exact Equality with `VInductDecl` Synthesized Types & Iota Rules -/

public section

theorem v2LpiNatRecType_eq_decl :
    v2LpiNatRecTypeLit.toVExpr = v2LpiNatDecl.recTypeExpr 0 v2LpiNatIt := by t_kernel_rfl

theorem v2LpiByteArrayRecType_eq_decl :
    v2LpiByteArrayRecTypeLit.toVExpr = v2LpiByteArrayDecl.recTypeExpr 0 v2LpiByteArrayIt := by
  t_kernel_rfl

theorem v2LpiEqRecType_eq_decl :
    v2LpiEqRecTypeLit.toVExpr = canonEqDecl.recTypeExpr 0 v2LpiEqIt := by t_kernel_rfl

theorem v2LpiNatIotaZeroDefEq_eq_decl :
    v2LpiNatIotaZeroDefEq =
      v2LpiNatDecl.mkIotaDefEq 0 0 v2LpiNatIt ⟨vNameNatZero, [], [], []⟩ := by t_kernel_rfl

theorem v2LpiNatIotaSuccDefEq_eq_decl :
    v2LpiNatIotaSuccDefEq =
      v2LpiNatDecl.mkIotaDefEq 0 1 v2LpiNatIt
        ⟨vNameNatSucc, [.const vNameNat []], [.succ .zero], []⟩ := by t_kernel_rfl

theorem v2LpiByteArrayIotaDefEq_eq_decl :
    v2LpiByteArrayIotaDefEq =
      v2LpiByteArrayDecl.mkIotaDefEq 0 0 v2LpiByteArrayIt
        ⟨vNameByteArrayMk, [.const vNameNat []], [.succ .zero], []⟩ := by t_kernel_rfl

theorem v2LpiEqIotaDefEq_eq_decl :
    v2LpiEqIotaDefEq =
      canonEqDecl.mkIotaDefEq 0 0 v2LpiEqIt ⟨vNameEqRefl, [], [], [.bvar 0]⟩ := by t_kernel_rfl

end

/-! ## 3. Soundness of All 5 Iota / `Quot.lift` Rules & `ByteArray` `TrProj` -/

private theorem lpi_peel_one {bud : VBudget} {env : Spec.VEnv} {U : Nat} {val : Nat → Nat}
    {Γ : List VExpr} {A lhs rhs B a : VExpr} {u : VLevel}
    (hBu : u.eval val ≤ 8)
    (hA : HasTypeB (fun k => k ≤ 8) bud env U val Γ A (.sort u))
    (hEq : IsDefEqB (fun k => k ≤ 8) bud env U val Γ (.lam A lhs) (.lam A rhs) (.forallE A B))
    (hL : HasTypeB (fun k => k ≤ 8) bud env U val (A :: Γ) lhs B)
    (hR : HasTypeB (fun k => k ≤ 8) bud env U val (A :: Γ) rhs B)
    (ha : HasTypeB (fun k => k ≤ 8) bud env U val Γ a A) :
    IsDefEqB (fun k => k ≤ 8) bud env U val Γ (lhs.inst a 0) (rhs.inst a 0) (B.inst a 0) :=
  .trans (.symm (.beta hBu hA hL ha)) (.trans (.appDF hEq ha) (.beta hBu hA hR ha))

private theorem lpi_constB {bud : VBudget} {env : Spec.VEnv} {U : Nat} {val : Nat → Nat}
    {Γ : List VExpr} {c : VName} {ci : VConstant} {ls : List VLevel}
    (hc : env.constants c = some ci) (hlen : ls.length = ci.uvars) (hwf : ∀ l ∈ ls, l.WF U)
    (hok : bud.okConst c (ls.map (VLevel.eval val))) :
    HasTypeB (fun k => k ≤ 8) bud env U val Γ (.const c ls) (ci.type.instL ls) :=
  .constDF hc hlen hlen hwf hwf (VLevel.listEquiv_refl ls) hok

private theorem lpi_wf1 {U : Nat} {u : VLevel} (hu : u.WF U) :
    ∀ l ∈ ([u] : List VLevel), l.WF U := by
  intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; exact hu

private theorem lpi_wf2 {U : Nat} {u v : VLevel} (hu : u.WF U) (hv : v.WF U) :
    ∀ l ∈ ([u, v] : List VLevel), l.WF U := by
  intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> assumption

private theorem lpi_eval0 (val : Nat → Nat) : VLevel.zero.eval val ≤ 8 := by simp [VLevel.eval]
private theorem lpi_eval1 (val : Nat → Nat) : (VLevel.succ .zero).eval val ≤ 8 := by
  simp [VLevel.eval]
private theorem lpi_evalS {u : VLevel} {val : Nat → Nat} (h : u.eval val ≤ 7) :
    (VLevel.succ u).eval val ≤ 8 := by simp only [VLevel.eval]; omega
private theorem lpi_evalImax {u w : VLevel} {val : Nat → Nat}
    (hu : u.eval val ≤ 8) (hw : w.eval val ≤ 8) : (VLevel.imax u w).eval val ≤ 8 := by
  simp only [VLevel.eval]; split
  · omega
  · simp only [Nat.max_def]; split <;> omega

private theorem lpi_il1 (e a : VExpr) : (e.liftN 1 0).inst a 0 = e := VExpr.inst_liftN e a 0
private theorem lpi_il21 (e a : VExpr) : (e.liftN 2 0).inst a 1 = e.liftN 1 0 :=
  VExpr.inst_liftN_ge e a 1 0 1 (by omega) (by omega)
private theorem lpi_il20 (e a : VExpr) : (e.liftN 2 0).inst a 0 = e.liftN 1 0 :=
  VExpr.inst_liftN_ge e a 1 0 0 (by omega) (by omega)
private theorem lpi_il32 (e a : VExpr) : (e.liftN 3 0).inst a 2 = e.liftN 2 0 :=
  VExpr.inst_liftN_ge e a 2 0 2 (by omega) (by omega)
private theorem lpi_il31 (e a : VExpr) : (e.liftN 3 0).inst a 1 = e.liftN 2 0 :=
  VExpr.inst_liftN_ge e a 2 0 1 (by omega) (by omega)
private theorem lpi_il30 (e a : VExpr) : (e.liftN 3 0).inst a 0 = e.liftN 2 0 :=
  VExpr.inst_liftN_ge e a 2 0 0 (by omega) (by omega)
private theorem lpi_il43 (e a : VExpr) : (e.liftN 4 0).inst a 3 = e.liftN 3 0 :=
  VExpr.inst_liftN_ge e a 3 0 3 (by omega) (by omega)
private theorem lpi_il42 (e a : VExpr) : (e.liftN 4 0).inst a 2 = e.liftN 3 0 :=
  VExpr.inst_liftN_ge e a 3 0 2 (by omega) (by omega)
private theorem lpi_il41 (e a : VExpr) : (e.liftN 4 0).inst a 1 = e.liftN 3 0 :=
  VExpr.inst_liftN_ge e a 3 0 1 (by omega) (by omega)
private theorem lpi_il54 (e a : VExpr) : (e.liftN 5 0).inst a 4 = e.liftN 4 0 :=
  VExpr.inst_liftN_ge e a 4 0 4 (by omega) (by omega)
private theorem lpi_il53 (e a : VExpr) : (e.liftN 5 0).inst a 3 = e.liftN 4 0 :=
  VExpr.inst_liftN_ge e a 4 0 3 (by omega) (by omega)

public section

theorem v2Lpi_ba_iota_sound {budSub : VBudget} {env : Spec.VEnv} {U : Nat}
    {val : Nat → Nat} {Γ : List VExpr} {u : VLevel} {motive minor a : VExpr}
    (hcl : env.Closed)
    (hNat : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hBA : env.constants vNameByteArray = some ⟨0, .sort (.succ .zero)⟩)
    (hMk : env.constants vNameByteArrayMk =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameByteArray [])⟩)
    (hRec : env.constants vNameByteArray.mkRec = some ⟨1, v2LpiByteArrayRecTypeLit.toVExpr⟩)
    (hokNat : budSub.okConst vNameNat []) (hokBA : budSub.okConst vNameByteArray [])
    (hokMk : budSub.okConst vNameByteArrayMk [])
    (hDf : env.defeqs v2LpiByteArrayIotaDefEq)
    (hokRec : budSub.okConst vNameByteArray.mkRec [u.eval val])
    (hokDf : budSub.okDefEq v2LpiByteArrayIotaDefEq [u.eval val])
    (huWf : u.WF U) (hu7 : u.eval val ≤ 7)
    (hMot : HasTypeB (fun k => k ≤ 8) budSub env U val Γ motive
      (.forallE (.const vNameByteArray []) (.sort u)))
    (hMin : HasTypeB (fun k => k ≤ 8) budSub env U val Γ minor
      (.forallE (.const vNameNat [])
        (.app (motive.liftN 1 0) (.app (.const vNameByteArrayMk []) (.bvar 0)))))
    (hA : HasTypeB (fun k => k ≤ 8) budSub env U val Γ a (.const vNameNat [])) :
    IsDefEqB (fun k => k ≤ 8) budSub env U val Γ
      (.app (.app (.app (.const vNameByteArray.mkRec [u]) motive) minor)
        (.app (.const vNameByteArrayMk []) a))
      (.app minor a) (.app motive (.app (.const vNameByteArrayMk []) a)) := by
  have hNilWf : ∀ l ∈ ([] : List VLevel), l.WF U := fun _ h => nomatch h
  have hEx0 : IsDefEqB (fun k => k ≤ 8) budSub env U val Γ
      (v2LpiByteArrayIotaDefEq.lhs.instL [u]) (v2LpiByteArrayIotaDefEq.rhs.instL [u])
      (v2LpiByteArrayIotaDefEq.type.instL [u]) := .extra hDf rfl (lpi_wf1 huWf) hokDf
  simp only [v2LpiByteArrayIotaDefEq, VExpr.instL, VLevel.inst, List.getD,
    List.getElem?_cons_zero, Option.getD_some, List.map_cons, List.map_nil] at hEx0
  let eNat := VExpr.const vNameNat []; let eBA := VExpr.const vNameByteArray []
  let eMk := VExpr.const vNameByteArrayMk []
  let T0 := VExpr.forallE eBA (.sort u)
  let T1 := VExpr.forallE eNat (.app (.bvar 1) (.app eMk (.bvar 0)))
  let Γ1 := T0 :: Γ; let Γ2 := T1 :: Γ1; let Γ3 := eNat :: Γ2
  have hNatT : ∀ Δ, HasTypeB (fun k => k ≤ 8) budSub env U val Δ eNat (.sort (.succ .zero)) :=
    fun Δ => lpi_constB hNat rfl hNilWf hokNat
  have hBAT : ∀ Δ, HasTypeB (fun k => k ≤ 8) budSub env U val Δ eBA (.sort (.succ .zero)) :=
    fun Δ => lpi_constB hBA rfl hNilWf hokBA
  have hMkT : ∀ Δ, HasTypeB (fun k => k ≤ 8) budSub env U val Δ eMk (.forallE eNat eBA) :=
    fun Δ => lpi_constB hMk rfl hNilWf hokMk
  have hRecT : ∀ Δ, HasTypeB (fun k => k ≤ 8) budSub env U val Δ (.const vNameByteArray.mkRec [u])
      (v2LpiByteArrayRecTypeLit.toVExpr.instL [u]) :=
    fun Δ => lpi_constB hRec rfl (lpi_wf1 huWf) hokRec
  have hT0 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ T0
      (.sort (.imax (.succ .zero) (.succ u))) :=
    .forallEDF (lpi_eval1 val) (lpi_evalS hu7) (hBAT Γ)
      (.sortDF huWf huWf (VLevel.equiv_refl u) (lpi_evalS hu7))
  have hT1 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ1 T1 (.sort (.imax (.succ .zero) u)) := by
    refine .forallEDF (lpi_eval1 val) (by omega) (hNatT Γ1) ?_
    have hm1 : HasTypeB (fun k => k ≤ 8) budSub env U val (eNat :: Γ1) (.bvar 1)
        (.forallE eBA (.sort u)) := .bvar (.succ .zero)
    have ha1 : HasTypeB (fun k => k ≤ 8) budSub env U val (eNat :: Γ1) (.app eMk (.bvar 0)) eBA :=
      by simpa [HasTypeB, eBA, VExpr.inst] using IsDefEqB.appDF (hMkT (eNat :: Γ1)) (.bvar .zero)
    simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hm1 ha1
  have hL3 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ3
      (.app (.app (.app (.const vNameByteArray.mkRec [u]) (.bvar 2)) (.bvar 1))
        (.app eMk (.bvar 0)))
      (.app (.bvar 2) (.app eMk (.bvar 0))) := by
    have hr0 := hRecT Γ3
    simp only [v2LpiByteArrayRecTypeLit, V2LitExpr.toVExpr, VExpr.instL, VLevel.inst,
      List.getD, List.getElem?_cons_zero, Option.getD_some] at hr0
    have hr1 := IsDefEqB.appDF hr0 (.bvar (.succ (.succ .zero)))
    simp [VExpr.inst, VExpr.liftN] at hr1
    have hr2 := IsDefEqB.appDF hr1 (.bvar (.succ .zero))
    simp [VExpr.inst] at hr2
    have hm0 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ3 (.app eMk (.bvar 0)) eBA := by
      simpa [HasTypeB, eBA, VExpr.inst] using IsDefEqB.appDF (hMkT Γ3) (.bvar .zero)
    simpa [HasTypeB, eBA, eMk, VExpr.inst, VExpr.liftN] using IsDefEqB.appDF hr2 hm0
  have hR3 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ3 (.app (.bvar 1) (.bvar 0))
      (.app (.bvar 2) (.app eMk (.bvar 0))) := by
    have hm1 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ3 (.bvar 1)
        (.forallE eNat (.app (.bvar 3) (.app eMk (.bvar 0)))) := .bvar (.succ .zero)
    simpa [HasTypeB, eMk, VExpr.inst, VExpr.liftN] using IsDefEqB.appDF hm1 (.bvar .zero)
  have hL2 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ2 (.lam eNat _) (.forallE eNat _) :=
    .lamDF (lpi_eval1 val) (hNatT Γ2) hL3
  have hR2 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ2 (.lam eNat _) (.forallE eNat _) :=
    .lamDF (lpi_eval1 val) (hNatT Γ2) hR3
  have hL1 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ1 (.lam T1 (.lam eNat _))
      (.forallE T1 (.forallE eNat _)) := .lamDF (lpi_evalImax (lpi_eval1 val) (by omega)) hT1 hL2
  have hR1 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ1 (.lam T1 (.lam eNat _))
      (.forallE T1 (.forallE eNat _)) := .lamDF (lpi_evalImax (lpi_eval1 val) (by omega)) hT1 hR2
  have hP1 := lpi_peel_one (lpi_evalImax (lpi_eval1 val) (lpi_evalS hu7)) hT0 hEx0 hL1 hR1 hMot
  have hT1s := IsDefEqB.subst0 hcl hMot hT1
  have hL2s := IsDefEqB.subst hcl (.succ (.zero hMot)) hL2
  have hR2s := IsDefEqB.subst hcl (.succ (.zero hMot)) hR2
  have hMin' : HasTypeB (fun k => k ≤ 8) budSub env U val Γ minor (T1.inst motive 0) := by
    simpa [T1, eNat, eMk, VExpr.inst] using hMin
  have hP2 := lpi_peel_one (lpi_evalImax (lpi_eval1 val) (by omega)) hT1s hP1 hL2s hR2s hMin'
  have hL3s := IsDefEqB.subst hcl (.succ (.zero hMin'))
    (IsDefEqB.subst hcl (.succ (.succ (.zero hMot))) hL3)
  have hR3s := IsDefEqB.subst hcl (.succ (.zero hMin'))
    (IsDefEqB.subst hcl (.succ (.succ (.zero hMot))) hR3)
  have hP3 := lpi_peel_one (lpi_eval1 val) (hNatT Γ) hP2 hL3s hR3s hA
  simpa [eMk, VExpr.inst, VExpr.liftN_zero, lpi_il1, lpi_il21] using hP3

theorem v2Lpi_nat_iota_zero_sound {budSub : VBudget} {env : Spec.VEnv} {U : Nat}
    {val : Nat → Nat} {Γ : List VExpr} {u : VLevel} {motive z s : VExpr}
    (hcl : env.Closed)
    (hNat : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hRec : env.constants vNameNat.mkRec = some ⟨1, v2LpiNatRecTypeLit.toVExpr⟩)
    (hokNat : budSub.okConst vNameNat []) (hokZ : budSub.okConst vNameNatZero [])
    (hokS : budSub.okConst vNameNatSucc [])
    (hDf : env.defeqs v2LpiNatIotaZeroDefEq)
    (hokRec : budSub.okConst vNameNat.mkRec [u.eval val])
    (hokDf : budSub.okDefEq v2LpiNatIotaZeroDefEq [u.eval val])
    (huWf : u.WF U) (hu7 : u.eval val ≤ 7)
    (hMot : HasTypeB (fun k => k ≤ 8) budSub env U val Γ motive
      (.forallE (.const vNameNat []) (.sort u)))
    (hZt : HasTypeB (fun k => k ≤ 8) budSub env U val Γ z (.app motive (.const vNameNatZero [])))
    (hSt : HasTypeB (fun k => k ≤ 8) budSub env U val Γ s
      (.forallE (.const vNameNat [])
        (.forallE (.app (motive.liftN 1 0) (.bvar 0))
          (.app (motive.liftN 2 0) (.app (.const vNameNatSucc []) (.bvar 1)))))) :
    IsDefEqB (fun k => k ≤ 8) budSub env U val Γ
      (.app (.app (.app (.app (.const vNameNat.mkRec [u]) motive) z) s) (.const vNameNatZero []))
      z (.app motive (.const vNameNatZero [])) := by
  have hNilWf : ∀ l ∈ ([] : List VLevel), l.WF U := fun _ h => nomatch h
  have hEx0 : IsDefEqB (fun k => k ≤ 8) budSub env U val Γ
      (v2LpiNatIotaZeroDefEq.lhs.instL [u]) (v2LpiNatIotaZeroDefEq.rhs.instL [u])
      (v2LpiNatIotaZeroDefEq.type.instL [u]) := .extra hDf rfl (lpi_wf1 huWf) hokDf
  simp only [v2LpiNatIotaZeroDefEq, VExpr.instL, VLevel.inst, List.getD,
    List.getElem?_cons_zero, Option.getD_some, List.map_cons, List.map_nil] at hEx0
  let eNat := VExpr.const vNameNat []; let eZ := VExpr.const vNameNatZero []
  let eS := VExpr.const vNameNatSucc []
  let T0 := VExpr.forallE eNat (.sort u); let T1 := VExpr.app (.bvar 0) eZ
  let T2 := VExpr.forallE eNat
    (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app eS (.bvar 1))))
  let Γ1 := T0 :: Γ; let Γ2 := T1 :: Γ1; let Γ3 := T2 :: Γ2
  have hNatT : ∀ Δ, HasTypeB (fun k => k ≤ 8) budSub env U val Δ eNat (.sort (.succ .zero)) :=
    fun Δ => lpi_constB hNat rfl hNilWf hokNat
  have hZT : ∀ Δ, HasTypeB (fun k => k ≤ 8) budSub env U val Δ eZ eNat :=
    fun Δ => lpi_constB hZ rfl hNilWf hokZ
  have hST : ∀ Δ, HasTypeB (fun k => k ≤ 8) budSub env U val Δ eS (.forallE eNat eNat) :=
    fun Δ => lpi_constB hS rfl hNilWf hokS
  have hRecT : ∀ Δ, HasTypeB (fun k => k ≤ 8) budSub env U val Δ (.const vNameNat.mkRec [u])
      (v2LpiNatRecTypeLit.toVExpr.instL [u]) :=
    fun Δ => lpi_constB hRec rfl (lpi_wf1 huWf) hokRec
  have hT0 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ T0
      (.sort (.imax (.succ .zero) (.succ u))) :=
    .forallEDF (lpi_eval1 val) (lpi_evalS hu7) (hNatT Γ)
      (.sortDF huWf huWf (VLevel.equiv_refl u) (lpi_evalS hu7))
  have hT1 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ1 T1 (.sort u) := by
    have hm0 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ1 (.bvar 0) (.forallE eNat (.sort u)) :=
      .bvar .zero
    simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hm0 (hZT Γ1)
  have hT2 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ2 T2
      (.sort (.imax (.succ .zero) (.imax u u))) := by
    refine .forallEDF (lpi_eval1 val) (lpi_evalImax (by omega) (by omega)) (hNatT Γ2)
      (.forallEDF (by omega) (by omega) ?_ ?_)
    · have hm2 : HasTypeB (fun k => k ≤ 8) budSub env U val (eNat :: Γ2) (.bvar 2)
          (.forallE eNat (.sort u)) := .bvar (.succ (.succ .zero))
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hm2 (.bvar .zero)
    · have hm3 : HasTypeB (fun k => k ≤ 8) budSub env U val
          (.app (.bvar 2) (.bvar 0) :: eNat :: Γ2) (.bvar 3) (.forallE eNat (.sort u)) :=
        .bvar (.succ (.succ (.succ .zero)))
      have hsn : HasTypeB (fun k => k ≤ 8) budSub env U val
          (.app (.bvar 2) (.bvar 0) :: eNat :: Γ2) (.app eS (.bvar 1)) eNat := by
        simpa [HasTypeB, eNat, VExpr.inst] using IsDefEqB.appDF (hST _) (.bvar (.succ .zero))
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hm3 hsn
  have hL3 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ3
      (.app (.app (.app (.app (.const vNameNat.mkRec [u]) (.bvar 2)) (.bvar 1)) (.bvar 0)) eZ)
      (.app (.bvar 2) eZ) := by
    have hr0 := hRecT Γ3
    simp only [v2LpiNatRecTypeLit, V2LitExpr.toVExpr, VExpr.instL, VLevel.inst,
      List.getD, List.getElem?_cons_zero, Option.getD_some] at hr0
    have hr1 := IsDefEqB.appDF hr0 (.bvar (.succ (.succ .zero)))
    simp [VExpr.inst, VExpr.liftN] at hr1
    have hr2 := IsDefEqB.appDF hr1 (.bvar (.succ .zero))
    simp [VExpr.inst] at hr2
    have hr3 := IsDefEqB.appDF hr2 (.bvar .zero)
    simp [VExpr.inst] at hr3
    simpa [HasTypeB, eZ, VExpr.inst, VExpr.liftN] using IsDefEqB.appDF hr3 (hZT Γ3)
  have hR3 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ3 (.bvar 1) (.app (.bvar 2) eZ) :=
    .bvar (.succ .zero)
  have hT2U : (VLevel.imax (.succ .zero) (.imax u u)).eval val ≤ 8 :=
    lpi_evalImax (lpi_eval1 val) (lpi_evalImax (by omega) (by omega))
  have hL2 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ2 (.lam T2 _) (.forallE T2 _) :=
    .lamDF hT2U hT2 hL3
  have hR2 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ2 (.lam T2 _) (.forallE T2 _) :=
    .lamDF hT2U hT2 hR3
  have hL1 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ1 (.lam T1 _) (.forallE T1 _) :=
    .lamDF (by omega) hT1 hL2
  have hR1 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ1 (.lam T1 _) (.forallE T1 _) :=
    .lamDF (by omega) hT1 hR2
  have hP1 := lpi_peel_one (lpi_evalImax (lpi_eval1 val) (lpi_evalS hu7)) hT0 hEx0 hL1 hR1 hMot
  have hT1s := IsDefEqB.subst0 hcl hMot hT1
  have hL2s := IsDefEqB.subst hcl (.succ (.zero hMot)) hL2
  have hR2s := IsDefEqB.subst hcl (.succ (.zero hMot)) hR2
  have hZt' : HasTypeB (fun k => k ≤ 8) budSub env U val Γ z (T1.inst motive 0) := by
    simpa [T1, eZ, VExpr.inst, VExpr.liftN_zero] using hZt
  have hP2 := lpi_peel_one (by omega) hT1s hP1 hL2s hR2s hZt'
  have hT2s := IsDefEqB.subst0 hcl hZt' (IsDefEqB.subst hcl (.succ (.zero hMot)) hT2)
  have hL3s := IsDefEqB.subst hcl (.succ (.zero hZt'))
    (IsDefEqB.subst hcl (.succ (.succ (.zero hMot))) hL3)
  have hR3s := IsDefEqB.subst hcl (.succ (.zero hZt'))
    (IsDefEqB.subst hcl (.succ (.succ (.zero hMot))) hR3)
  have hSt' : HasTypeB (fun k => k ≤ 8) budSub env U val Γ s ((T2.inst motive 1).inst z 0) := by
    simpa [T2, eNat, eS, VExpr.inst, VExpr.liftN_zero, lpi_il21, lpi_il32] using hSt
  have hP3 := lpi_peel_one hT2U hT2s hP2 hL3s hR3s hSt'
  simpa [eZ, VExpr.inst, VExpr.liftN_zero, lpi_il1, lpi_il21, lpi_il20] using hP3

theorem v2Lpi_nat_iota_succ_sound {budSub : VBudget} {env : Spec.VEnv} {U : Nat}
    {val : Nat → Nat} {Γ : List VExpr} {u : VLevel} {motive z s n : VExpr}
    (hcl : env.Closed)
    (hNat : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hRec : env.constants vNameNat.mkRec = some ⟨1, v2LpiNatRecTypeLit.toVExpr⟩)
    (hokNat : budSub.okConst vNameNat []) (hokZ : budSub.okConst vNameNatZero [])
    (hokS : budSub.okConst vNameNatSucc [])
    (hDf : env.defeqs v2LpiNatIotaSuccDefEq)
    (hokRec : budSub.okConst vNameNat.mkRec [u.eval val])
    (hokDf : budSub.okDefEq v2LpiNatIotaSuccDefEq [u.eval val])
    (huWf : u.WF U) (hu7 : u.eval val ≤ 7)
    (hMot : HasTypeB (fun k => k ≤ 8) budSub env U val Γ motive
      (.forallE (.const vNameNat []) (.sort u)))
    (hZt : HasTypeB (fun k => k ≤ 8) budSub env U val Γ z (.app motive (.const vNameNatZero [])))
    (hSt : HasTypeB (fun k => k ≤ 8) budSub env U val Γ s
      (.forallE (.const vNameNat [])
        (.forallE (.app (motive.liftN 1 0) (.bvar 0))
          (.app (motive.liftN 2 0) (.app (.const vNameNatSucc []) (.bvar 1))))))
    (hNt : HasTypeB (fun k => k ≤ 8) budSub env U val Γ n (.const vNameNat [])) :
    IsDefEqB (fun k => k ≤ 8) budSub env U val Γ
      (.app (.app (.app (.app (.const vNameNat.mkRec [u]) motive) z) s)
        (.app (.const vNameNatSucc []) n))
      (.app (.app s n) (.app (.app (.app (.app (.const vNameNat.mkRec [u]) motive) z) s) n))
      (.app motive (.app (.const vNameNatSucc []) n)) := by
  have hNilWf : ∀ l ∈ ([] : List VLevel), l.WF U := fun _ h => nomatch h
  have hEx0 : IsDefEqB (fun k => k ≤ 8) budSub env U val Γ
      (v2LpiNatIotaSuccDefEq.lhs.instL [u]) (v2LpiNatIotaSuccDefEq.rhs.instL [u])
      (v2LpiNatIotaSuccDefEq.type.instL [u]) := .extra hDf rfl (lpi_wf1 huWf) hokDf
  simp only [v2LpiNatIotaSuccDefEq, VExpr.instL, VLevel.inst, List.getD,
    List.getElem?_cons_zero, Option.getD_some, List.map_cons, List.map_nil] at hEx0
  let eNat := VExpr.const vNameNat []; let eZ := VExpr.const vNameNatZero []
  let eS := VExpr.const vNameNatSucc []
  let T0 := VExpr.forallE eNat (.sort u); let T1 := VExpr.app (.bvar 0) eZ
  let T2 := VExpr.forallE eNat
    (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app eS (.bvar 1))))
  let Γ1 := T0 :: Γ; let Γ2 := T1 :: Γ1; let Γ3 := T2 :: Γ2; let Γ4 := eNat :: Γ3
  have hNatT : ∀ Δ, HasTypeB (fun k => k ≤ 8) budSub env U val Δ eNat (.sort (.succ .zero)) :=
    fun Δ => lpi_constB hNat rfl hNilWf hokNat
  have hZT : ∀ Δ, HasTypeB (fun k => k ≤ 8) budSub env U val Δ eZ eNat :=
    fun Δ => lpi_constB hZ rfl hNilWf hokZ
  have hST : ∀ Δ, HasTypeB (fun k => k ≤ 8) budSub env U val Δ eS (.forallE eNat eNat) :=
    fun Δ => lpi_constB hS rfl hNilWf hokS
  have hRecT : ∀ Δ, HasTypeB (fun k => k ≤ 8) budSub env U val Δ (.const vNameNat.mkRec [u])
      (v2LpiNatRecTypeLit.toVExpr.instL [u]) :=
    fun Δ => lpi_constB hRec rfl (lpi_wf1 huWf) hokRec
  have hT0 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ T0
      (.sort (.imax (.succ .zero) (.succ u))) :=
    .forallEDF (lpi_eval1 val) (lpi_evalS hu7) (hNatT Γ)
      (.sortDF huWf huWf (VLevel.equiv_refl u) (lpi_evalS hu7))
  have hT1 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ1 T1 (.sort u) := by
    have hm0 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ1 (.bvar 0) (.forallE eNat (.sort u)) :=
      .bvar .zero
    simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hm0 (hZT Γ1)
  have hT2 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ2 T2
      (.sort (.imax (.succ .zero) (.imax u u))) := by
    refine .forallEDF (lpi_eval1 val) (lpi_evalImax (by omega) (by omega)) (hNatT Γ2)
      (.forallEDF (by omega) (by omega) ?_ ?_)
    · have hm2 : HasTypeB (fun k => k ≤ 8) budSub env U val (eNat :: Γ2) (.bvar 2)
          (.forallE eNat (.sort u)) := .bvar (.succ (.succ .zero))
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hm2 (.bvar .zero)
    · have hm3 : HasTypeB (fun k => k ≤ 8) budSub env U val
          (.app (.bvar 2) (.bvar 0) :: eNat :: Γ2) (.bvar 3) (.forallE eNat (.sort u)) :=
        .bvar (.succ (.succ (.succ .zero)))
      have hsn : HasTypeB (fun k => k ≤ 8) budSub env U val
          (.app (.bvar 2) (.bvar 0) :: eNat :: Γ2) (.app eS (.bvar 1)) eNat := by
        simpa [HasTypeB, eNat, VExpr.inst] using IsDefEqB.appDF (hST _) (.bvar (.succ .zero))
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hm3 hsn
  have hRec3 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ4
      (.app (.app (.app (.const vNameNat.mkRec [u]) (.bvar 3)) (.bvar 2)) (.bvar 1))
      (.forallE eNat (.app (.bvar 4) (.bvar 0))) := by
    have hr0 := hRecT Γ4
    simp only [v2LpiNatRecTypeLit, V2LitExpr.toVExpr, VExpr.instL, VLevel.inst,
      List.getD, List.getElem?_cons_zero, Option.getD_some] at hr0
    have hr1 := IsDefEqB.appDF hr0 (.bvar (.succ (.succ (.succ .zero))))
    simp [VExpr.inst, VExpr.liftN] at hr1
    have hr2 := IsDefEqB.appDF hr1 (.bvar (.succ (.succ .zero)))
    simp [VExpr.inst] at hr2
    simpa [HasTypeB, eNat, VExpr.inst, VExpr.liftN] using IsDefEqB.appDF hr2 (.bvar (.succ .zero))
  have hL4 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ4
      (.app (.app (.app (.app (.const vNameNat.mkRec [u]) (.bvar 3)) (.bvar 2)) (.bvar 1))
        (.app eS (.bvar 0))) (.app (.bvar 3) (.app eS (.bvar 0))) := by
    have hSn : HasTypeB (fun k => k ≤ 8) budSub env U val Γ4 (.app eS (.bvar 0)) eNat := by
      simpa [HasTypeB, eNat, VExpr.inst] using IsDefEqB.appDF (hST Γ4) (.bvar .zero)
    simpa [HasTypeB, eS, VExpr.inst, VExpr.liftN] using IsDefEqB.appDF hRec3 hSn
  have hR4 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ4
      (.app (.app (.bvar 1) (.bvar 0))
        (.app (.app (.app (.app (.const vNameNat.mkRec [u]) (.bvar 3)) (.bvar 2)) (.bvar 1))
          (.bvar 0))) (.app (.bvar 3) (.app eS (.bvar 0))) := by
    have hRecN : HasTypeB (fun k => k ≤ 8) budSub env U val Γ4
        (.app (.app (.app (.app (.const vNameNat.mkRec [u]) (.bvar 3)) (.bvar 2)) (.bvar 1))
          (.bvar 0)) (.app (.bvar 3) (.bvar 0)) := by
      simpa [HasTypeB, VExpr.inst, VExpr.liftN] using IsDefEqB.appDF hRec3 (.bvar .zero)
    have hs1 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ4 (.bvar 1)
        (.forallE eNat (.forallE (.app (.bvar 4) (.bvar 0))
          (.app (.bvar 5) (.app eS (.bvar 1))))) := .bvar (.succ .zero)
    have hSn1 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ4 (.app (.bvar 1) (.bvar 0))
        (.forallE (.app (.bvar 3) (.bvar 0)) (.app (.bvar 4) (.app eS (.bvar 1)))) := by
      simpa [HasTypeB, eS, VExpr.inst, VExpr.liftN] using IsDefEqB.appDF hs1 (.bvar .zero)
    simpa [HasTypeB, eS, VExpr.inst, VExpr.liftN] using IsDefEqB.appDF hSn1 hRecN
  have hT2U : (VLevel.imax (.succ .zero) (.imax u u)).eval val ≤ 8 :=
    lpi_evalImax (lpi_eval1 val) (lpi_evalImax (by omega) (by omega))
  have hL3 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ3 (.lam eNat _) (.forallE eNat _) :=
    .lamDF (lpi_eval1 val) (hNatT Γ3) hL4
  have hR3 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ3 (.lam eNat _) (.forallE eNat _) :=
    .lamDF (lpi_eval1 val) (hNatT Γ3) hR4
  have hL2 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ2 (.lam T2 _) (.forallE T2 _) :=
    .lamDF hT2U hT2 hL3
  have hR2 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ2 (.lam T2 _) (.forallE T2 _) :=
    .lamDF hT2U hT2 hR3
  have hL1 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ1 (.lam T1 _) (.forallE T1 _) :=
    .lamDF (by omega) hT1 hL2
  have hR1 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ1 (.lam T1 _) (.forallE T1 _) :=
    .lamDF (by omega) hT1 hR2
  have hP1 := lpi_peel_one (lpi_evalImax (lpi_eval1 val) (lpi_evalS hu7)) hT0 hEx0 hL1 hR1 hMot
  have hT1s := IsDefEqB.subst0 hcl hMot hT1
  have hL2s := IsDefEqB.subst hcl (.succ (.zero hMot)) hL2
  have hR2s := IsDefEqB.subst hcl (.succ (.zero hMot)) hR2
  have hZt' : HasTypeB (fun k => k ≤ 8) budSub env U val Γ z (T1.inst motive 0) := by
    simpa [T1, eZ, VExpr.inst, VExpr.liftN_zero] using hZt
  have hP2 := lpi_peel_one (by omega) hT1s hP1 hL2s hR2s hZt'
  have hT2s := IsDefEqB.subst0 hcl hZt' (IsDefEqB.subst hcl (.succ (.zero hMot)) hT2)
  have hL3s := IsDefEqB.subst hcl (.succ (.zero hZt'))
    (IsDefEqB.subst hcl (.succ (.succ (.zero hMot))) hL3)
  have hR3s := IsDefEqB.subst hcl (.succ (.zero hZt'))
    (IsDefEqB.subst hcl (.succ (.succ (.zero hMot))) hR3)
  have hSt' : HasTypeB (fun k => k ≤ 8) budSub env U val Γ s ((T2.inst motive 1).inst z 0) := by
    simpa [T2, eNat, eS, VExpr.inst, VExpr.liftN_zero, lpi_il21, lpi_il32] using hSt
  have hP3 := lpi_peel_one hT2U hT2s hP2 hL3s hR3s hSt'
  have hL4s := IsDefEqB.subst hcl (.succ (.zero hSt'))
    (IsDefEqB.subst hcl (.succ (.succ (.zero hZt')))
      (IsDefEqB.subst hcl (.succ (.succ (.succ (.zero hMot)))) hL4))
  have hR4s := IsDefEqB.subst hcl (.succ (.zero hSt'))
    (IsDefEqB.subst hcl (.succ (.succ (.zero hZt')))
      (IsDefEqB.subst hcl (.succ (.succ (.succ (.zero hMot)))) hR4))
  have hP4 := lpi_peel_one (lpi_eval1 val) (hNatT Γ) hP3 hL4s hR4s hNt
  simpa [eS, VExpr.inst, VExpr.liftN_zero, lpi_il1, lpi_il21, lpi_il20, lpi_il32] using hP4

theorem v2Lpi_eq_iota_sound {budSub : VBudget} {env : Spec.VEnv} {U : Nat}
    {val : Nat → Nat} {Γ : List VExpr} {u v : VLevel} {α a motive h : VExpr}
    (hcl : env.Closed)
    (hEqC : env.constants vNameEq = some ⟨1, vEqType⟩)
    (hRfC : env.constants vNameEqRefl = some ⟨1, vEqReflType⟩)
    (hRec : env.constants vNameEq.mkRec = some ⟨2, v2LpiEqRecTypeLit.toVExpr⟩)
    (hokEq : budSub.okConst vNameEq [v.eval val])
    (hokRf : budSub.okConst vNameEqRefl [v.eval val])
    (hDf : env.defeqs v2LpiEqIotaDefEq)
    (hokRec : budSub.okConst vNameEq.mkRec [u.eval val, v.eval val])
    (hokDf : budSub.okDefEq v2LpiEqIotaDefEq [u.eval val, v.eval val])
    (huWf : u.WF U) (hvWf : v.WF U) (hu7 : u.eval val ≤ 7) (hv7 : v.eval val ≤ 7)
    (hα : HasTypeB (fun k => k ≤ 8) budSub env U val Γ α (.sort v))
    (ha : HasTypeB (fun k => k ≤ 8) budSub env U val Γ a α)
    (hMot : HasTypeB (fun k => k ≤ 8) budSub env U val Γ motive
      (.forallE α (.forallE (.app (.app (.app (.const vNameEq [v]) (α.liftN 1 0)) (a.liftN 1 0))
        (.bvar 0)) (.sort u))))
    (hh : HasTypeB (fun k => k ≤ 8) budSub env U val Γ h
      (.app (.app motive a) (.app (.app (.const vNameEqRefl [v]) α) a))) :
    IsDefEqB (fun k => k ≤ 8) budSub env U val Γ
      (.app (.app (.app (.app (.app (.app (.const vNameEq.mkRec [u, v]) α) a) motive) h) a)
        (.app (.app (.const vNameEqRefl [v]) α) a))
      h (.app (.app motive a) (.app (.app (.const vNameEqRefl [v]) α) a)) := by
  have hEx0 : IsDefEqB (fun k => k ≤ 8) budSub env U val Γ
      (v2LpiEqIotaDefEq.lhs.instL [u, v]) (v2LpiEqIotaDefEq.rhs.instL [u, v])
      (v2LpiEqIotaDefEq.type.instL [u, v]) := .extra hDf rfl (lpi_wf2 huWf hvWf) hokDf
  simp only [v2LpiEqIotaDefEq, VExpr.instL, VLevel.inst, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, List.map_cons, List.map_nil] at hEx0
  let eEq := VExpr.const vNameEq [v]; let eRf := VExpr.const vNameEqRefl [v]
  let T0 := VExpr.sort v; let T1 := VExpr.bvar 0
  let T2 := VExpr.forallE (.bvar 1)
    (.forallE (.app (.app (.app eEq (.bvar 2)) (.bvar 1)) (.bvar 0)) (.sort u))
  let T3 := VExpr.app (.app (.bvar 0) (.bvar 1)) (.app (.app eRf (.bvar 2)) (.bvar 1))
  let Γ1 := T0 :: Γ; let Γ2 := T1 :: Γ1; let Γ3 := T2 :: Γ2; let Γ4 := T3 :: Γ3
  have hEqT : ∀ Δ, HasTypeB (fun k => k ≤ 8) budSub env U val Δ eEq (vEqType.instL [v]) :=
    fun Δ => lpi_constB hEqC rfl (lpi_wf1 hvWf) hokEq
  have hRfT : ∀ Δ, HasTypeB (fun k => k ≤ 8) budSub env U val Δ eRf (vEqReflType.instL [v]) :=
    fun Δ => lpi_constB hRfC rfl (lpi_wf1 hvWf) hokRf
  have hRecT : ∀ Δ, HasTypeB (fun k => k ≤ 8) budSub env U val Δ (.const vNameEq.mkRec [u, v])
      (v2LpiEqRecTypeLit.toVExpr.instL [u, v]) :=
    fun Δ => lpi_constB hRec rfl (lpi_wf2 huWf hvWf) hokRec
  have hT0 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ T0 (.sort (.succ v)) :=
    .sortDF hvWf hvWf (VLevel.equiv_refl v) (lpi_evalS hv7)
  have hT1 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ1 T1 (.sort v) := .bvar .zero
  have hT2U : (VLevel.imax v (.imax .zero (.succ u))).eval val ≤ 8 :=
    lpi_evalImax (by omega) (lpi_evalImax (lpi_eval0 val) (lpi_evalS hu7))
  have hT2 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ2 T2
      (.sort (.imax v (.imax .zero (.succ u)))) := by
    refine .forallEDF (by omega) (lpi_evalImax (lpi_eval0 val) (lpi_evalS hu7))
      (.bvar (.succ .zero)) (.forallEDF (lpi_eval0 val) (lpi_evalS hu7) ?_
        (.sortDF huWf huWf (VLevel.equiv_refl u) (lpi_evalS hu7)))
    have he0 := hEqT (.bvar 1 :: Γ2)
    simp only [vEqType, VExpr.instL, VLevel.inst, List.getD, List.getElem?_cons_zero,
      Option.getD_some] at he0
    have he1 := IsDefEqB.appDF he0 (.bvar (.succ (.succ .zero)))
    simp [VExpr.inst, VExpr.liftN] at he1
    have he2 := IsDefEqB.appDF he1 (.bvar (.succ .zero))
    simp [VExpr.inst] at he2
    simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF he2 (.bvar .zero)
  have hT3 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ3 T3 (.sort u) := by
    have hm0 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ3 (.bvar 0)
        (.forallE (.bvar 2) (.forallE (.app (.app (.app eEq (.bvar 3)) (.bvar 2)) (.bvar 0))
          (.sort u))) := .bvar .zero
    have hm1 := IsDefEqB.appDF hm0 (.bvar (.succ .zero))
    simp [VExpr.inst, VExpr.liftN] at hm1
    have hr0 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ3 eRf
        (.forallE (.sort v) (.forallE (.bvar 0)
          (.app (.app (.app eEq (.bvar 1)) (.bvar 0)) (.bvar 0)))) := hRfT Γ3
    have hr1 := IsDefEqB.appDF hr0 (.bvar (.succ (.succ .zero)))
    simp [VExpr.inst, VExpr.liftN] at hr1
    have hrf : HasTypeB (fun k => k ≤ 8) budSub env U val Γ3
        (.app (.app eRf (.bvar 2)) (.bvar 1))
        (.app (.app (.app eEq (.bvar 2)) (.bvar 1)) (.bvar 1)) := by
      simpa [HasTypeB, eEq, VExpr.inst, VExpr.liftN] using IsDefEqB.appDF hr1 (.bvar (.succ .zero))
    simpa [HasTypeB, eEq, VExpr.inst, VExpr.liftN] using IsDefEqB.appDF hm1 hrf
  have hL4 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ4
      (.app (.app (.app (.app (.app (.app (.const vNameEq.mkRec [u, v]) (.bvar 3)) (.bvar 2))
        (.bvar 1)) (.bvar 0)) (.bvar 2)) (.app (.app eRf (.bvar 3)) (.bvar 2)))
      (.app (.app (.bvar 1) (.bvar 2)) (.app (.app eRf (.bvar 3)) (.bvar 2))) := by
    have hr0 := hRecT Γ4
    simp only [v2LpiEqRecTypeLit, V2LitExpr.toVExpr, VExpr.instL, VLevel.inst, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.map_cons, List.map_nil] at hr0
    have hr1 := IsDefEqB.appDF hr0 (.bvar (.succ (.succ (.succ .zero))))
    simp [VExpr.inst, VExpr.liftN] at hr1
    have hr2 := IsDefEqB.appDF hr1 (.bvar (.succ (.succ .zero)))
    simp [VExpr.inst, VExpr.liftN] at hr2
    have hr3 := IsDefEqB.appDF hr2 (.bvar (.succ .zero))
    simp [VExpr.inst, VExpr.liftN] at hr3
    have hr4 := IsDefEqB.appDF hr3 (.bvar .zero)
    simp [VExpr.inst] at hr4
    have hr5 := IsDefEqB.appDF hr4 (.bvar (.succ (.succ .zero)))
    simp [VExpr.inst, VExpr.liftN] at hr5
    have hrf4 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ4
        (.app (.app eRf (.bvar 3)) (.bvar 2))
        (.app (.app (.app eEq (.bvar 3)) (.bvar 2)) (.bvar 2)) := by
      have hr0' : HasTypeB (fun k => k ≤ 8) budSub env U val Γ4 eRf
          (.forallE (.sort v) (.forallE (.bvar 0)
            (.app (.app (.app eEq (.bvar 1)) (.bvar 0)) (.bvar 0)))) := hRfT Γ4
      have hr1' := IsDefEqB.appDF hr0' (.bvar (.succ (.succ (.succ .zero))))
      simp [VExpr.inst, VExpr.liftN] at hr1'
      simpa [HasTypeB, eEq, VExpr.inst, VExpr.liftN] using
        IsDefEqB.appDF hr1' (.bvar (.succ (.succ .zero)))
    simpa [HasTypeB, eEq, eRf, VExpr.inst, VExpr.liftN] using IsDefEqB.appDF hr5 hrf4
  have hR4 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ4 (.bvar 0)
      (.app (.app (.bvar 1) (.bvar 2)) (.app (.app eRf (.bvar 3)) (.bvar 2))) := .bvar .zero
  have hL3 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ3 (.lam T3 _) (.forallE T3 _) :=
    .lamDF (by omega) hT3 hL4
  have hR3 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ3 (.lam T3 _) (.forallE T3 _) :=
    .lamDF (by omega) hT3 hR4
  have hL2 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ2 (.lam T2 _) (.forallE T2 _) :=
    .lamDF hT2U hT2 hL3
  have hR2 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ2 (.lam T2 _) (.forallE T2 _) :=
    .lamDF hT2U hT2 hR3
  have hL1 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ1 (.lam T1 _) (.forallE T1 _) :=
    .lamDF (by omega) hT1 hL2
  have hR1 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ1 (.lam T1 _) (.forallE T1 _) :=
    .lamDF (by omega) hT1 hR2
  have hP1 := lpi_peel_one (lpi_evalS hv7) hT0 hEx0 hL1 hR1 hα
  have hT1s := IsDefEqB.subst0 hcl hα hT1
  have hL2s := IsDefEqB.subst hcl (.succ (.zero hα)) hL2
  have hR2s := IsDefEqB.subst hcl (.succ (.zero hα)) hR2
  have ha' : HasTypeB (fun k => k ≤ 8) budSub env U val Γ a (T1.inst α 0) := by
    simpa [T1, VExpr.inst, VExpr.liftN_zero] using ha
  have hP2 := lpi_peel_one (by omega) hT1s hP1 hL2s hR2s ha'
  have hT2s := IsDefEqB.subst0 hcl ha' (IsDefEqB.subst hcl (.succ (.zero hα)) hT2)
  have hL3s := IsDefEqB.subst hcl (.succ (.zero ha'))
    (IsDefEqB.subst hcl (.succ (.succ (.zero hα))) hL3)
  have hR3s := IsDefEqB.subst hcl (.succ (.zero ha'))
    (IsDefEqB.subst hcl (.succ (.succ (.zero hα))) hR3)
  have hMot' : HasTypeB (fun k => k ≤ 8) budSub env U val Γ motive
      ((T2.inst α 1).inst a 0) := by
    simpa [T2, eEq, VExpr.inst, VExpr.liftN_zero, lpi_il1, lpi_il21] using hMot
  have hP3 := lpi_peel_one hT2U hT2s hP2 hL3s hR3s hMot'
  have hT3s := IsDefEqB.subst0 hcl hMot'
    (IsDefEqB.subst hcl (.succ (.zero ha')) (IsDefEqB.subst hcl (.succ (.succ (.zero hα))) hT3))
  have hL4s := IsDefEqB.subst hcl (.succ (.zero hMot'))
    (IsDefEqB.subst hcl (.succ (.succ (.zero ha')))
      (IsDefEqB.subst hcl (.succ (.succ (.succ (.zero hα)))) hL4))
  have hR4s := IsDefEqB.subst hcl (.succ (.zero hMot'))
    (IsDefEqB.subst hcl (.succ (.succ (.zero ha')))
      (IsDefEqB.subst hcl (.succ (.succ (.succ (.zero hα)))) hR4))
  have hh' : HasTypeB (fun k => k ≤ 8) budSub env U val Γ h
      (((T3.inst α 2).inst a 1).inst motive 0) := by
    simpa [T3, eRf, VExpr.inst, VExpr.liftN_zero, lpi_il1, lpi_il21] using hh
  have hP4 := lpi_peel_one (by omega) hT3s hP3 hL4s hR4s hh'
  simpa [eRf, VExpr.inst, VExpr.liftN_zero, lpi_il1, lpi_il21, lpi_il20, lpi_il32] using hP4

theorem v2Lpi_quot_lift_sound {budSub : VBudget} {env : Spec.VEnv} {U : Nat}
    {val : Nat → Nat} {Γ : List VExpr} {u v : VLevel} {α r β f0 h a : VExpr}
    (hcl : env.Closed)
    (hEqC : env.constants vNameEq = some ⟨1, vEqType⟩)
    (hQInit : QuotInitialized env)
    (hokEq : budSub.okConst vNameEq [v.eval val])
    (hokMk : budSub.okConst vNameQuotMk [u.eval val])
    (hokLift : budSub.okConst vNameQuotLift [u.eval val, v.eval val])
    (hokDf : budSub.okDefEq vQuotLiftDefEq [u.eval val, v.eval val])
    (huWf : u.WF U) (hvWf : v.WF U) (hu7 : u.eval val ≤ 7) (hv7 : v.eval val ≤ 7)
    (hα : HasTypeB (fun k => k ≤ 8) budSub env U val Γ α (.sort u))
    (hr : HasTypeB (fun k => k ≤ 8) budSub env U val Γ r
      (.forallE α (.forallE (α.liftN 1 0) (.sort .zero))))
    (hβ : HasTypeB (fun k => k ≤ 8) budSub env U val Γ β (.sort v))
    (hf : HasTypeB (fun k => k ≤ 8) budSub env U val Γ f0 (.forallE α (β.liftN 1 0)))
    (hh : HasTypeB (fun k => k ≤ 8) budSub env U val Γ h
      (.forallE α (.forallE (α.liftN 1 0)
        (.forallE (.app (.app (r.liftN 2 0) (.bvar 1)) (.bvar 0))
          (.app (.app (.app (.const vNameEq [v]) (β.liftN 3 0))
            (.app (f0.liftN 3 0) (.bvar 2)))
            (.app (f0.liftN 3 0) (.bvar 1)))))))
    (ha : HasTypeB (fun k => k ≤ 8) budSub env U val Γ a α) :
    IsDefEqB (fun k => k ≤ 8) budSub env U val Γ
      (.app (.app (.app (.app (.app (.app (.const vNameQuotLift [u, v]) α) r) β) f0) h)
        (.app (.app (.app (.const vNameQuotMk [u]) α) r) a))
      (.app f0 a) β := by
  let eEq := VExpr.const vNameEq [v]; let eMk := VExpr.const vNameQuotMk [u]
  let eLift := VExpr.const vNameQuotLift [u, v]
  let T0 := VExpr.sort u; let T1 := VExpr.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))
  let T2 := VExpr.sort v; let T3 := VExpr.forallE (.bvar 2) (.bvar 1)
  let T4 := VExpr.forallE (.bvar 3)
    (.forallE (.bvar 4)
      (.forallE (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
        (.app (.app (.app eEq (.bvar 4)) (.app (.bvar 3) (.bvar 2)))
          (.app (.bvar 3) (.bvar 1)))))
  let T5 := VExpr.bvar 4
  have hEx0 : IsDefEqB (fun k => k ≤ 8) budSub env U val Γ
      (.lam T0 (.lam T1 (.lam T2 (.lam T3 (.lam T4 (.lam T5
        (.app (.app (.app (.app (.app (.app eLift (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2))
          (.bvar 1)) (.app (.app (.app eMk (.bvar 5)) (.bvar 4)) (.bvar 0)))))))))
      (.lam T0 (.lam T1 (.lam T2 (.lam T3 (.lam T4 (.lam T5 (.app (.bvar 2) (.bvar 0))))))))
      (.forallE T0 (.forallE T1 (.forallE T2 (.forallE T3 (.forallE T4 (.forallE T5
        (.bvar 3))))))) :=
    .extra hQInit.2.2.2.2.1 rfl (lpi_wf2 huWf hvWf) hokDf
  let Γ1 := T0 :: Γ; let Γ2 := T1 :: Γ1; let Γ3 := T2 :: Γ2
  let Γ4 := T3 :: Γ3; let Γ5 := T4 :: Γ4; let Γ6 := T5 :: Γ5
  have hEqT : ∀ Δ, HasTypeB (fun k => k ≤ 8) budSub env U val Δ eEq (vEqType.instL [v]) :=
    fun Δ => lpi_constB hEqC rfl (lpi_wf1 hvWf) hokEq
  have hMkT : ∀ Δ, HasTypeB (fun k => k ≤ 8) budSub env U val Δ eMk (vQuotMkType.instL [u]) :=
    fun Δ => lpi_constB hQInit.2.1 rfl (lpi_wf1 huWf) hokMk
  have hLiftT : ∀ Δ, HasTypeB (fun k => k ≤ 8) budSub env U val Δ eLift
      (vQuotLiftType.instL [u, v]) :=
    fun Δ => lpi_constB hQInit.2.2.1 rfl (lpi_wf2 huWf hvWf) hokLift
  have hT0 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ T0 (.sort (.succ u)) :=
    .sortDF huWf huWf (VLevel.equiv_refl u) (lpi_evalS hu7)
  have hT1U : (VLevel.imax u (.imax u (.succ .zero))).eval val ≤ 8 :=
    lpi_evalImax (by omega) (lpi_evalImax (by omega) (lpi_eval1 val))
  have hT1 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ1 T1
      (.sort (.imax u (.imax u (.succ .zero)))) :=
    .forallEDF (by omega) (lpi_evalImax (by omega) (lpi_eval1 val)) (.bvar .zero)
      (.forallEDF (by omega) (lpi_eval1 val) (.bvar (.succ .zero))
        (.sortDF (l1 := .zero) (l2 := .zero) trivial trivial (VLevel.equiv_refl .zero)
          (lpi_eval1 val)))
  have hT2 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ2 T2 (.sort (.succ v)) :=
    .sortDF hvWf hvWf (VLevel.equiv_refl v) (lpi_evalS hv7)
  have hT3U : (VLevel.imax u v).eval val ≤ 8 := lpi_evalImax (by omega) (by omega)
  have hT3 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ3 T3 (.sort (.imax u v)) :=
    .forallEDF (by omega) (by omega) (.bvar (.succ (.succ .zero))) (.bvar (.succ .zero))
  have hT4U : (VLevel.imax u (.imax u (.imax .zero .zero))).eval val ≤ 8 :=
    lpi_evalImax (by omega) (lpi_evalImax (by omega) (lpi_evalImax (lpi_eval0 val) (lpi_eval0 val)))
  have hT4 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ4 T4
      (.sort (.imax u (.imax u (.imax .zero .zero)))) := by
    refine .forallEDF (by omega)
      (lpi_evalImax (by omega) (lpi_evalImax (lpi_eval0 val) (lpi_eval0 val)))
      (.bvar (.succ (.succ (.succ .zero))))
      (.forallEDF (by omega) (lpi_evalImax (lpi_eval0 val) (lpi_eval0 val))
        (.bvar (.succ (.succ (.succ (.succ .zero)))))
        (.forallEDF (lpi_eval0 val) (lpi_eval0 val) ?_ ?_))
    · have hr0 : HasTypeB (fun k => k ≤ 8) budSub env U val
          (.bvar 4 :: .bvar 3 :: Γ4) (.bvar 4)
          (.forallE (.bvar 5) (.forallE (.bvar 6) (.sort .zero))) :=
        .bvar (.succ (.succ (.succ (.succ .zero))))
      have hr1 := IsDefEqB.appDF hr0 (.bvar (.succ .zero))
      simp [VExpr.inst] at hr1
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hr1 (.bvar .zero)
    · let Γ4c := VExpr.app (.app (.bvar 4) (.bvar 1)) (.bvar 0) :: .bvar 4 :: .bvar 3 :: Γ4
      have he0 := hEqT Γ4c
      simp only [vEqType, VExpr.instL, VLevel.inst, List.getD, List.getElem?_cons_zero,
        Option.getD_some] at he0
      have he1 := IsDefEqB.appDF he0 (.bvar (.succ (.succ (.succ (.succ .zero)))))
      simp [VExpr.inst, VExpr.liftN] at he1
      have hf3 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ4c (.bvar 3)
          (.forallE (.bvar 6) (.bvar 5)) := .bvar (.succ (.succ (.succ .zero)))
      have hfa : HasTypeB (fun k => k ≤ 8) budSub env U val Γ4c (.app (.bvar 3) (.bvar 2))
          (.bvar 4) := by
        simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hf3 (.bvar (.succ (.succ .zero)))
      have hfb : HasTypeB (fun k => k ≤ 8) budSub env U val Γ4c (.app (.bvar 3) (.bvar 1))
          (.bvar 4) := by
        simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hf3 (.bvar (.succ .zero))
      have he2 := IsDefEqB.appDF he1 hfa
      simp [VExpr.inst] at he2
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF he2 hfb
  have hT5 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ5 T5 (.sort u) :=
    .bvar (.succ (.succ (.succ (.succ .zero))))
  have hL6 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ6
      (.app (.app (.app (.app (.app (.app eLift (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2))
        (.bvar 1)) (.app (.app (.app eMk (.bvar 5)) (.bvar 4)) (.bvar 0))) (.bvar 3) := by
    let eQ := VExpr.const vNameQuot [u]
    have hl0 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ6 eLift
        (.forallE T0 (.forallE T1 (.forallE T2 (.forallE T3 (.forallE T4
          (.forallE (.app (.app eQ (.bvar 4)) (.bvar 3)) (.bvar 3))))))) := hLiftT Γ6
    have hl1 := IsDefEqB.appDF hl0 (.bvar (.succ (.succ (.succ (.succ (.succ .zero))))))
    simp [T1, T2, T3, T4, eEq, eQ, VExpr.inst, VExpr.liftN] at hl1
    have hl2 := IsDefEqB.appDF hl1 (.bvar (.succ (.succ (.succ (.succ .zero)))))
    simp [VExpr.inst] at hl2
    have hl3 := IsDefEqB.appDF hl2 (.bvar (.succ (.succ (.succ .zero))))
    simp [VExpr.inst, VExpr.liftN] at hl3
    have hl4 := IsDefEqB.appDF hl3 (.bvar (.succ (.succ .zero)))
    simp [VExpr.inst] at hl4
    have hl5 := IsDefEqB.appDF hl4 (.bvar (.succ .zero))
    simp [VExpr.inst] at hl5
    have hmk0 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ6 eMk
        (.forallE T0 (.forallE T1 (.forallE (.bvar 1)
          (.app (.app eQ (.bvar 2)) (.bvar 1))))) := hMkT Γ6
    have hmk1 := IsDefEqB.appDF hmk0 (.bvar (.succ (.succ (.succ (.succ (.succ .zero))))))
    simp [T1, eQ, VExpr.inst, VExpr.liftN] at hmk1
    have hmk2 := IsDefEqB.appDF hmk1 (.bvar (.succ (.succ (.succ (.succ .zero)))))
    simp [VExpr.inst] at hmk2
    have hmk3 := IsDefEqB.appDF hmk2 (.bvar .zero)
    simp [VExpr.inst, VExpr.liftN] at hmk3
    simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hl5 hmk3
  have hR6 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ6
      (.app (.bvar 2) (.bvar 0)) (.bvar 3) := by
    have hf2 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ6 (.bvar 2)
        (.forallE (.bvar 5) (.bvar 4)) := .bvar (.succ (.succ .zero))
    simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hf2 (.bvar .zero)
  have hL5 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ5 (.lam T5 _) (.forallE T5 _) :=
    .lamDF (by omega) hT5 hL6
  have hR5 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ5 (.lam T5 _) (.forallE T5 _) :=
    .lamDF (by omega) hT5 hR6
  have hL4 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ4 (.lam T4 _) (.forallE T4 _) :=
    .lamDF hT4U hT4 hL5
  have hR4 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ4 (.lam T4 _) (.forallE T4 _) :=
    .lamDF hT4U hT4 hR5
  have hL3 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ3 (.lam T3 _) (.forallE T3 _) :=
    .lamDF hT3U hT3 hL4
  have hR3 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ3 (.lam T3 _) (.forallE T3 _) :=
    .lamDF hT3U hT3 hR4
  have hL2 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ2 (.lam T2 _) (.forallE T2 _) :=
    .lamDF (lpi_evalS hv7) hT2 hL3
  have hR2 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ2 (.lam T2 _) (.forallE T2 _) :=
    .lamDF (lpi_evalS hv7) hT2 hR3
  have hL1 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ1 (.lam T1 _) (.forallE T1 _) :=
    .lamDF hT1U hT1 hL2
  have hR1 : HasTypeB (fun k => k ≤ 8) budSub env U val Γ1 (.lam T1 _) (.forallE T1 _) :=
    .lamDF hT1U hT1 hR2
  have hP1 := lpi_peel_one (lpi_evalS hu7) hT0 hEx0 hL1 hR1 hα
  have hT1s := IsDefEqB.subst0 hcl hα hT1
  have hL2s := IsDefEqB.subst hcl (.succ (.zero hα)) hL2
  have hR2s := IsDefEqB.subst hcl (.succ (.zero hα)) hR2
  have hr' : HasTypeB (fun k => k ≤ 8) budSub env U val Γ r (T1.inst α 0) := by
    simpa [T1, VExpr.inst, VExpr.liftN_zero] using hr
  have hP2 := lpi_peel_one hT1U hT1s hP1 hL2s hR2s hr'
  have hT2s := IsDefEqB.subst0 hcl hr' (IsDefEqB.subst hcl (.succ (.zero hα)) hT2)
  have hL3s := IsDefEqB.subst hcl (.succ (.zero hr'))
    (IsDefEqB.subst hcl (.succ (.succ (.zero hα))) hL3)
  have hR3s := IsDefEqB.subst hcl (.succ (.zero hr'))
    (IsDefEqB.subst hcl (.succ (.succ (.zero hα))) hR3)
  have hβ' : HasTypeB (fun k => k ≤ 8) budSub env U val Γ β ((T2.inst α 1).inst r 0) := by
    simpa [T2, VExpr.inst] using hβ
  have hP3 := lpi_peel_one (lpi_evalS hv7) hT2s hP2 hL3s hR3s hβ'
  have hT3s := IsDefEqB.subst0 hcl hβ'
    (IsDefEqB.subst hcl (.succ (.zero hr')) (IsDefEqB.subst hcl (.succ (.succ (.zero hα))) hT3))
  have hL4s := IsDefEqB.subst hcl (.succ (.zero hβ'))
    (IsDefEqB.subst hcl (.succ (.succ (.zero hr')))
      (IsDefEqB.subst hcl (.succ (.succ (.succ (.zero hα)))) hL4))
  have hR4s := IsDefEqB.subst hcl (.succ (.zero hβ'))
    (IsDefEqB.subst hcl (.succ (.succ (.zero hr')))
      (IsDefEqB.subst hcl (.succ (.succ (.succ (.zero hα)))) hR4))
  have hf' : HasTypeB (fun k => k ≤ 8) budSub env U val Γ f0
      (((T3.inst α 2).inst r 1).inst β 0) := by
    simpa [T3, VExpr.inst, VExpr.liftN_zero, lpi_il1, lpi_il21] using hf
  have hP4 := lpi_peel_one hT3U hT3s hP3 hL4s hR4s hf'
  have hT4s := IsDefEqB.subst0 hcl hf'
    (IsDefEqB.subst hcl (.succ (.zero hβ'))
      (IsDefEqB.subst hcl (.succ (.succ (.zero hr')))
        (IsDefEqB.subst hcl (.succ (.succ (.succ (.zero hα)))) hT4)))
  have hL5s := IsDefEqB.subst hcl (.succ (.zero hf'))
    (IsDefEqB.subst hcl (.succ (.succ (.zero hβ')))
      (IsDefEqB.subst hcl (.succ (.succ (.succ (.zero hr'))))
        (IsDefEqB.subst hcl (.succ (.succ (.succ (.succ (.zero hα))))) hL5)))
  have hR5s := IsDefEqB.subst hcl (.succ (.zero hf'))
    (IsDefEqB.subst hcl (.succ (.succ (.zero hβ')))
      (IsDefEqB.subst hcl (.succ (.succ (.succ (.zero hr'))))
        (IsDefEqB.subst hcl (.succ (.succ (.succ (.succ (.zero hα))))) hR5)))
  have hh' : HasTypeB (fun k => k ≤ 8) budSub env U val Γ h
      ((((T4.inst α 3).inst r 2).inst β 1).inst f0 0) := by
    simpa [T4, eEq, VExpr.inst, VExpr.liftN_zero, lpi_il1, lpi_il21, lpi_il32, lpi_il31,
      lpi_il43, lpi_il42, lpi_il54, lpi_il53] using hh
  have hP5 := lpi_peel_one hT4U hT4s hP4 hL5s hR5s hh'
  have hT5s := IsDefEqB.subst0 hcl hh'
    (IsDefEqB.subst hcl (.succ (.zero hf'))
      (IsDefEqB.subst hcl (.succ (.succ (.zero hβ')))
        (IsDefEqB.subst hcl (.succ (.succ (.succ (.zero hr'))))
          (IsDefEqB.subst hcl (.succ (.succ (.succ (.succ (.zero hα))))) hT5))))
  have hL6s := IsDefEqB.subst hcl (.succ (.zero hh'))
    (IsDefEqB.subst hcl (.succ (.succ (.zero hf')))
      (IsDefEqB.subst hcl (.succ (.succ (.succ (.zero hβ'))))
        (IsDefEqB.subst hcl (.succ (.succ (.succ (.succ (.zero hr')))))
          (IsDefEqB.subst hcl (.succ (.succ (.succ (.succ (.succ (.zero hα)))))) hL6))))
  have hR6s := IsDefEqB.subst hcl (.succ (.zero hh'))
    (IsDefEqB.subst hcl (.succ (.succ (.zero hf')))
      (IsDefEqB.subst hcl (.succ (.succ (.succ (.zero hβ'))))
        (IsDefEqB.subst hcl (.succ (.succ (.succ (.succ (.zero hr')))))
          (IsDefEqB.subst hcl (.succ (.succ (.succ (.succ (.succ (.zero hα)))))) hR6))))
  have ha' : HasTypeB (fun k => k ≤ 8) budSub env U val Γ a
      (((((T5.inst α 4).inst r 3).inst β 2).inst f0 1).inst h 0) := by
    simpa [T5, VExpr.inst, VExpr.liftN_zero, lpi_il1, lpi_il21, lpi_il32, lpi_il43] using ha
  have hP6 := lpi_peel_one (by omega) hT5s hP5 hL6s hR6s ha'
  simpa [eLift, eMk, VExpr.inst, VExpr.liftN_zero, lpi_il1, lpi_il21, lpi_il20, lpi_il32,
    lpi_il31, lpi_il30, lpi_il43, lpi_il42, lpi_il41, lpi_il54, lpi_il53] using hP6

theorem v2Lpi_ba_trProj {env : Spec.VEnv} {lkenvC : LkEnv} {U : Nat} {Γ : List VExpr}
    {e' : VExpr}
    (hNat : env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hBA : env.constants vNameByteArray = some ⟨0, .sort (.succ .zero)⟩)
    (hMk : env.constants vNameByteArrayMk =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameByteArray [])⟩)
    (hRec : env.constants vNameByteArray.mkRec = some ⟨1, v2LpiByteArrayRecTypeLit.toVExpr⟩)
    (hLk : ∃ (iv : LkInductiveVal) (cv : LkConstructorVal),
      lkenvC.find? (lkStrName1 "ByteArray") = some (.inductInfo iv) ∧
      iv.ctors = [lkStrName2 "ByteArray" "mk"] ∧
      iv.numParams = 0 ∧ iv.numIndices = 0 ∧
      lkenvC.find? (lkStrName2 "ByteArray" "mk") = some (.ctorInfo cv) ∧
      cv.induct = lkStrName1 "ByteArray" ∧ cv.numParams = 0 ∧ cv.numFields = 1)
    (he : env.HasType U Γ e' (.const vNameByteArray [])) :
    let motive := VExpr.lam (.const vNameByteArray []) (.const vNameNat [])
    let minor := VExpr.lam (.const vNameNat []) (.bvar 0)
    let projE := VExpr.apps (.const vNameByteArray.mkRec [.succ .zero]) [motive, minor, e']
    TrProj env lkenvC U Γ (lkStrName1 "ByteArray") 0 e' (.const vNameByteArray [])
      projE (.const vNameNat []) := by
  intro motive minor projE
  obtain ⟨iv, cv, hIv, hCtors, hNp, hNi, hCv, hInd, hCnp, hCnf⟩ := hLk
  have hNilWf : ∀ l ∈ ([] : List VLevel), l.WF U := fun _ h => nomatch h
  have hNatT : ∀ Δ, env.HasType U Δ (.const vNameNat []) (.sort (.succ .zero)) := fun Δ =>
    .constDF hNat rfl rfl hNilWf hNilWf .nil
  have hBAT : ∀ Δ, env.HasType U Δ (.const vNameByteArray []) (.sort (.succ .zero)) := fun Δ =>
    .constDF hBA rfl rfl hNilWf hNilWf .nil
  have hMotT : env.HasType U Γ motive
      (.forallE (.const vNameByteArray []) (.sort (.succ .zero))) :=
    .lamDF (hBAT Γ) (hNatT _)
  have hMotBeta : env.IsDefEq U Γ (.app motive e') (.const vNameNat []) (.sort (.succ .zero)) := by
    simpa [VExpr.inst] using VEnv.IsDefEq.beta (hBAT Γ) (hNatT _) he
  have hMinT : env.HasType U Γ minor
      (.forallE (.const vNameNat [])
        (.app motive (.app (.const vNameByteArrayMk []) (.bvar 0)))) := by
    have hMkT : env.HasType U (.const vNameNat [] :: Γ) (.const vNameByteArrayMk [])
        (.forallE (.const vNameNat []) (.const vNameByteArray [])) :=
      .constDF hMk rfl rfl hNilWf hNilWf .nil
    have hMk0 : env.HasType U (.const vNameNat [] :: Γ)
        (.app (.const vNameByteArrayMk []) (.bvar 0)) (.const vNameByteArray []) := by
      simpa [VEnv.HasType, VExpr.inst] using VEnv.IsDefEq.appDF hMkT (.bvar .zero)
    have hBeta1 : env.IsDefEq U (.const vNameNat [] :: Γ)
        (.app motive (.app (.const vNameByteArrayMk []) (.bvar 0))) (.const vNameNat [])
        (.sort (.succ .zero)) := by
      simpa [VExpr.inst] using VEnv.IsDefEq.beta (hBAT _) (hNatT _) hMk0
    exact .lamDF (hNatT Γ) (.defeq (.symm hBeta1) (.bvar .zero))
  have hRec1 : env.HasType U Γ (.const vNameByteArray.mkRec [.succ .zero])
      (v2LpiByteArrayRecTypeLit.toVExpr.instL [.succ .zero]) :=
    .constDF hRec rfl rfl (lpi_wf1 (U := U) trivial) (lpi_wf1 (U := U) trivial)
      (VLevel.listEquiv_refl _)
  have hProjT : env.HasType U Γ projE (.const vNameNat []) := by
    simp only [v2LpiByteArrayRecTypeLit, V2LitExpr.toVExpr, VExpr.instL, VLevel.inst, List.getD,
      List.getElem?_cons_zero, Option.getD_some] at hRec1
    have hr1 := VEnv.IsDefEq.appDF hRec1 hMotT
    simp [VExpr.inst] at hr1
    have hr2 := VEnv.IsDefEq.appDF hr1 hMinT
    simp [VExpr.inst] at hr2
    have hr3 := VEnv.IsDefEq.appDF hr2 he
    simp [VExpr.inst, VExpr.liftN_zero, lpi_il1, lpi_il21] at hr3
    exact .defeq hMotBeta hr3
  have hRecApp : IsRecProjApp env U Γ vNameByteArray [] [] [] e' iv.isRec cv.numFields 0
      (.succ .zero) projE (.const vNameNat []) :=
    ⟨⟨1, v2LpiByteArrayRecTypeLit.toVExpr⟩, [.succ .zero], motive, minor,
      [.const vNameByteArray []], .const vNameNat [], [.const vNameNat []], [],
      hRec, Or.inl rfl, rfl, lpi_wf1 trivial, rfl, rfl, hMotBeta, by omega,
      by simp [hCnf], fun _ => rfl, by simp [hCnf, VExpr.lams, minor], rfl, hProjT⟩
  have hNotZero : ¬ (VLevel.succ .zero).IsZero := fun hz => by
    have h0 := hz (fun _ => 0); simp [VLevel.eval] at h0
  refine ⟨iv, lkStrName2 "ByteArray" "mk", cv,
    ⟨0, .forallE (.const vNameNat []) (.const vNameByteArray [])⟩,
    [], [], [], .succ .zero, .forallE (.const vNameNat []) (.const vNameByteArray []),
    hIv, hCtors, hCv, hInd, by rw [hCnp, hNp], by omega, hMk, rfl, hNilWf,
    by simp [hNp], by simp [hNi], hBAT Γ, .nil, ?_⟩
  exact .done (.forallEDF (hNatT Γ) (hBAT _)) (hNatT Γ) (fun hz => absurd hz hNotZero) hRecApp

end

#assert_std3 V2PiLpiFlags
#assert_std3 V2PiLpiSymTab
#assert_std3 V2PiLpiLCtx
#assert_std3 v2PiLpiOfLitTab
#assert_std3 v2LpiNatIt
#assert_std3 v2LpiNatDecl
#assert_std3 v2LpiByteArrayIt
#assert_std3 v2LpiByteArrayDecl
#assert_std3 v2LpiEqIt
#assert_std3 v2LpiNatRecTypeLit
#assert_std3 v2LpiByteArrayRecTypeLit
#assert_std3 v2LpiEqRecTypeLit
#assert_std3 v2LpiNatIotaZeroDefEq
#assert_std3 v2LpiNatIotaSuccDefEq
#assert_std3 v2LpiByteArrayIotaDefEq
#assert_std3 v2LpiEqIotaDefEq
#assert_std3 v2LpiEqTypeLit
#assert_std3 v2LpiEqReflTypeLit
#assert_std3 v2LpiQuotTypeLit
#assert_std3 v2LpiQuotMkTypeLit
#assert_std3 v2LpiQuotLiftTypeLit
#assert_std3 v2LpiQuotIndTypeLit
#assert_std3 v2PiLpiSymTabInv
#assert_std3 v2LpiLCtxToVCtx
#assert_std3 v2LpiLCtxToVLCtx
#assert_std3 v2LpiLCtxLookupBVar
#assert_std3 v2LpiUnlift1?
#assert_std3 v2LpiChkTy
#assert_std3 v2PiLpiSpecialConst
#assert_std3 v2LpiIsRecHead
#assert_std3 v2PiLpiWhnfIota
#assert_std3 v2PiLpiDefEqStruct
#assert_std3 v2PiLpiDefEqEtaL
#assert_std3 v2PiLpiStep
#assert_std3 v2PiLpiElab
#assert_std3 v2PiLpiDefaultFuel
#assert_std3 v2PiLpiCheckDeclAt
#assert_std3 v2PiLpiCheckDecl
#assert_std3 v2PiLpiDeclEntries
#assert_std3 v2PiLitCheckDecl_to_lpi
#assert_std3 v2PiLpiDeclEntries_of_lit
#assert_std3 v2LpiNatRecType_eq_decl
#assert_std3 v2LpiByteArrayRecType_eq_decl
#assert_std3 v2LpiEqRecType_eq_decl
#assert_std3 v2LpiNatIotaZeroDefEq_eq_decl
#assert_std3 v2LpiNatIotaSuccDefEq_eq_decl
#assert_std3 v2LpiByteArrayIotaDefEq_eq_decl
#assert_std3 v2LpiEqIotaDefEq_eq_decl
#assert_std3 v2Lpi_ba_iota_sound
#assert_std3 v2Lpi_nat_iota_zero_sound
#assert_std3 v2Lpi_nat_iota_succ_sound
#assert_std3 v2Lpi_eq_iota_sound
#assert_std3 v2Lpi_quot_lift_sound
#assert_std3 v2Lpi_ba_trProj

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLpiTcBase
