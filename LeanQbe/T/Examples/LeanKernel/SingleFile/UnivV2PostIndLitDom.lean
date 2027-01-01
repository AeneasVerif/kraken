/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndDom
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLitTc
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinDynSem
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Post-Inductive Literal (`natVal` & `strVal`) Zero-Hyp — Shard 2:
  Interleaved Decidable Domain & Concrete `.lksf` Streams (`SingleFile/UnivV2PostIndLitDom`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev
.*Hyp`**):

1. **Decidable Literal-Aware Interleaved Stream Domain (`v2PiLitIsNativeBinWpDecl`,
   `v2PiLitIndDecl`, `v2PiLitPhase2Stream`, `v2PiLitStreamAux`, `v2PiLitStream`,
   `lkSfV2SingleFileStd3NoMDataPostIndLitDom`):**
   strictly generalizes MR 222's `lkSfV2SingleFileStd3NoMDataPostIndDom`
   (`lkSfV2SingleFileStd3NoMDataPostIndDom_sub_postIndLit`) to cover:
   - 100% of malformed `.lksf` streams, empty `[]`, ALL bound-8 non-inductive streams, and ALL
     MR 222 interleaved streams,
   - **post-inductive `.defnDecl` and `.thmDecl` containing `.lit (.natVal n)` and
     `.lit (.strVal bs)` literals** (and universe-polymorphic `StdStringPreludeOk` defs
     `Char`, `Char.ofNat`, `List.{u}`, `List.nil.{u}`, `List.cons.{u}`, `String.ofList`,
     `evalNativeBinRc`, `bvSolveRc`, `kissat_unsat_ok`),
   - **4-index Prop inductive `NativeBinWp`** (with constructor `NativeBinWp.mk_bv_unsat` carrying
     `.lit (.strVal ...)` and `.lit (.natVal ...)` indices, including big `Nat` literals
     `kissatUnsatProgNat`, `kissatFuelNat`, and `8192`)!
2. **Concrete `.lksf` Byte Streams & Symbolic Decode/Domain Proofs (ZERO big-`Nat` reduction!):**
   - `v2LitNatStrLksfBytes`: `[False, Nat, String, UInt64 := Nat, Char, Char.ofNat, List.{u},
     List.nil.{u}, List.cons.{u}, String.ofList, Eq.{u}, litNatDef, litStrDef, litReflThm]`,
   - **`v2LitKissatFullPreludeLksfBytes`**: the COMPLETE 15-declaration `bs_kissat_strlit_prelude`
     (`[False, Nat, String, UInt64 := Nat, ByteArray, Eq.{u}, Char, Char.ofNat, List.{u},
     List.nil.{u}, List.cons.{u}, String.ofList, NativeBinWp, evalNativeBinRc, bvSolveRc]`,
     matching `UnivV2LiveKissatToCicWitEnv.lkenvKissatStrLit` & `kwPinSpecs kissatWorkCap8K 20`!),
   - **`v2LitKissatFullPreludeQuotLksfBytes`**: the COMPLETE 15-declaration prelude + accepted
     `.quotDecl` (`16` decls),
   - **`v2LitKissatFull16LksfBytes`**: the COMPLETE 15-declaration prelude + `kissat_unsat_ok`
     theorem (`16` decls)!
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2PostIndLitDom leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLitDom

open LeanQbe.T.Native
open Core.Spec
open Env.Decl Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open KernelV2 ConcreteWitnesses KissatWitness
open UnivDecodeSpec
open UnivDecodeHelpersWp (univDecU8 univDecU32 univDecU64)
open UnivV2PinDynSem (kissatWorkCap8K kwPinWpCtorType kwPinEvalNbType kwPinEvalNbVal)
open UnivV2LoopInvAlignState (lkSfV2SingleFileStd3NoMDataDom lkSfV2SingleFileStd3NoMDataDom_of_len)
open UnivV2TcTriadCloseWalk (tcBound8NonIndDecl)
open UnivV2All5ZeroHypDom (v2All5ZeroHypNameEq v2All5ZeroHypExprEq v2All5ZeroHypFalseDecl)
open UnivV2MultiIndQuotDom (v2MiqEqDecl v2MiqNatDecl v2MiqStringDecl v2MiqByteArrayDecl
  v2MiqDeclDeclaresEqRefl v2MiqIsCanonNatDecl v2MiqIndDecl)
open UnivV2PostIndTc
open UnivV2PostIndDom (v2PiUInt64Decl v2PiPhase2Stream v2PiStreamAux v2PiStream
  lkSfV2SingleFileStd3NoMDataPostIndDom)
open UnivV2PostIndLitTc

/-! ## 1. Decidable `NativeBinWp` Predicate & Interleaved Literal-Aware Domain -/

public section

/-- Decidable check for the 4-index Prop inductive `NativeBinWp` (`String → ByteArray → ByteArray
→ UInt64 → Prop`) with 1 constructor `NativeBinWp.mk_bv_unsat` applied to ANY `.lit (.strVal ...)`,
`ByteArray.mk (.lit (.natVal ...))`, `ByteArray.mk (.lit (.natVal ...))`, and `.lit (.natVal ...)`
(wire flags `false`, any binder names and binder infos). -/
@[expose] def v2PiLitIsNativeBinWpDecl : LkDecl → Bool
  | .inductDecl [] 0 [it] false =>
    let eStr := LkExpr.const (lkStrName1 "String") []
    let eBA := LkExpr.const (lkStrName1 "ByteArray") []
    let eU64 := LkExpr.const (lkStrName1 "UInt64") []
    v2All5ZeroHypNameEq it.name (lkStrName1 "NativeBinWp") &&
    !it.isImpredicative && !it.isK && !it.hasProjections && !it.hasEta && !it.hasLargeElim &&
    (match it.type with
     | .forallE _ d0 (.forallE _ d1 (.forallE _ d2 (.forallE _ d3 (.sort .zero) _) _) _) _ =>
       v2All5ZeroHypExprEq d0 eStr && v2All5ZeroHypExprEq d1 eBA &&
       v2All5ZeroHypExprEq d2 eBA && v2All5ZeroHypExprEq d3 eU64
     | _ => false) &&
    (match it.ctors with
     | [c] =>
       v2All5ZeroHypNameEq c.name (lkStrName2 "NativeBinWp" "mk_bv_unsat") &&
       (match c.type with
        | .app (.app (.app (.app (.const nmWp []) (.lit (.strVal _)))
            (.app (.const nmBa1 []) (.lit (.natVal _))))
            (.app (.const nmBa2 []) (.lit (.natVal _))))
            (.lit (.natVal _)) =>
          v2All5ZeroHypNameEq nmWp (lkStrName1 "NativeBinWp") &&
          v2All5ZeroHypNameEq nmBa1 (lkStrName2 "ByteArray" "mk") &&
          v2All5ZeroHypNameEq nmBa2 (lkStrName2 "ByteArray" "mk")
        | _ => false)
     | _ => false)
  | _ => false

/-- Decidable Phase-2 zero-hyp inductive predicate covering ALL of `v2MiqIndDecl` PLUS 4-index
`NativeBinWp` once its dependencies (`StdStringPreludeOk` + `ByteArray` + `UInt64 := Nat`) are
present in `tab`. -/
@[expose] def v2PiLitIndDecl (hasNat hasEqRefl : Bool) (tab : V2PiLitSymTab) (d : LkDecl) : Bool :=
  v2MiqIndDecl hasNat hasEqRefl d || (v2LitHasNativeBinWpDepsTab tab && v2PiLitIsNativeBinWpDecl d)

/-- Decidable Phase-2 interleaved stream predicate accepting ANY finite interleaved sequence of:
- verified inductives (`v2PiLitIndDecl hasNat hasEqRefl tab`),
- post-inductive literal-aware `.defnDecl` / `.thmDecl` verified by `v2PiLitCheckDecl tab`,
- `.quotDecl` (accepted after `Eq.{u}`, idempotent if repeated, safely rejected if absent),
- safely rejected `.opaqueDecl` and `.mutualDefnDecl`. -/
@[expose] def v2PiLitPhase2Stream (hasNat hasEqRefl : Bool) (tab : V2PiLitSymTab) :
    List LkDecl → Bool
  | [] => true
  | d :: rest =>
    match d with
    | .inductDecl _ _ _ _ =>
      v2PiLitIndDecl hasNat hasEqRefl tab d &&
      v2PiLitPhase2Stream (hasNat || v2MiqIsCanonNatDecl d)
        (hasEqRefl || v2MiqDeclDeclaresEqRefl d) (v2PiLitIndEntries d ++ tab) rest
    | .defnDecl _ | .thmDecl _ =>
      v2PiLitCheckDecl tab d &&
      v2PiLitPhase2Stream hasNat (hasEqRefl || v2MiqDeclDeclaresEqRefl d)
        (v2PiLitDeclEntries tab d ++ tab) rest
    | .quotDecl | .opaqueDecl _ | .mutualDefnDecl _ =>
      v2PiLitPhase2Stream hasNat hasEqRefl tab rest
    | _ => false

/-- Phase-1 → Phase-2 stream predicate tracking `hasEqRefl` on `nonIndPrefix` (`tcBound8NonIndDecl`)
and handing off at the first `.inductDecl` to `v2PiLitPhase2Stream`. -/
@[expose] def v2PiLitStreamAux (hasEqRefl : Bool) : List LkDecl → Bool
  | [] => true
  | d :: rest =>
    match d with
    | .inductDecl _ _ _ _ => v2PiLitPhase2Stream false hasEqRefl [] (d :: rest)
    | _ => tcBound8NonIndDecl d &&
        v2PiLitStreamAux (hasEqRefl || v2MiqDeclDeclaresEqRefl d) rest

/-- Decidable unified interleaved multi-inductive + quotient + post-inductive literal-aware
def/thm stream predicate. -/
@[expose] def v2PiLitStream (ds : List LkDecl) : Bool := v2PiLitStreamAux false ds

/-- Decidable 1-input `.mdata`-free zero-hypothesis interleaved literal-aware domain strictly
generalizing MR 222's `lkSfV2SingleFileStd3NoMDataPostIndDom` to support `.lit (.natVal n)`,
`.lit (.strVal bs)`, `StdStringPreludeOk`, `NativeBinWp`, `evalNativeBinRc`, `bvSolveRc`, and
`kissat_unsat_ok`! -/
@[expose] def lkSfV2SingleFileStd3NoMDataPostIndLitDom (slabLen maxArena : Nat) : NativeDom :=
  fun ins => lkSfV2SingleFileStd3NoMDataDom slabLen maxArena ins &&
    match ins[0]? with
    | none => true
    | some bs =>
      match sfDecodeFilePure bs with
      | none => true
      | some ds => v2PiLitStream ds

theorem lkSfV2SingleFileStd3NoMDataPostIndLitDom_props {slabLen maxArena : Nat}
    {ins : NativeInputs}
    (h : lkSfV2SingleFileStd3NoMDataPostIndLitDom slabLen maxArena ins = true) :
    lkSfV2SingleFileStd3NoMDataDom slabLen maxArena ins = true ∧
    ∀ bs ds, ins[0]? = some bs → sfDecodeFilePure bs = some ds → v2PiLitStream ds = true := by
  unfold lkSfV2SingleFileStd3NoMDataPostIndLitDom at h
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1, fun bs ds hbs hdec => ?_⟩
  have h2 := h.2; rw [hbs] at h2; dsimp only at h2; rw [hdec] at h2; exact h2

end

/-! ## 2. Strict Generalization of MR 222 (`PostIndDom` ⊆ `PostIndLitDom`) -/

private abbrev pldTabMatch (tab0 : V2PiSymTab) (tab : V2PiLitSymTab) : Prop :=
  ∀ nm,
    (v2PiLookup tab0 nm = none → v2PiLitLookup tab nm = none) ∧
    (∀ uv ty oval, v2PiLookup tab0 nm = some (uv, ty, oval) →
      ∃ ok0, v2PiLitLookup tab nm =
        some (uv, ok0, v2LitExprOfVExpr ty, oval.map v2LitExprOfVExpr))

private theorem pld_opt_dichot {α β : Type} {f : α → β} {aL : Option β} {aR : Option α}
    (h : aL = aR.map f) : (aL = none ∧ aR = none) ∨ (∃ x, aL = some (f x) ∧ aR = some x) := by
  cases aR with
  | none => exact Or.inl ⟨h, rfl⟩
  | some x => exact Or.inr ⟨x, h, rfl⟩

private theorem pld_v2PiStep_defEq_ne (tab0 : V2PiSymTab) (U f : Nat) (Γ : List VExpr)
    (e1 e2 : VExpr) (he : v2PiVExprEq e1 e2 = false) :
    (v2PiStep tab0 U (f + 1)).2.2 Γ e1 e2 =
    (match (match e1, e2 with
      | .app f1 a1, .app f2 a2 =>
        match (v2PiStep tab0 U f).2.2 Γ f1 f2 with
        | some (.forallE A B) =>
          match (v2PiStep tab0 U f).2.2 Γ a1 a2 with
          | some ta => if v2PiVExprEq ta A then some (B.inst a1 0)
            else match (v2PiStep tab0 U f).2.2 Γ ta A with
              | some (.sort ua) =>
                if Nat.ble (ua.eval (v2PiVal U)) 8 then some (B.inst a1 0) else none
              | _ => none
          | none => none
        | _ => none
      | .forallE A1 B1, .forallE A2 B2 =>
        match (v2PiStep tab0 U f).2.2 Γ A1 A2 with
        | some (.sort u) =>
          if Nat.ble (u.eval (v2PiVal U)) 8 then
            match (v2PiStep tab0 U f).2.2 (A1 :: Γ) B1 B2 with
            | some (.sort w) =>
              if Nat.ble (w.eval (v2PiVal U)) 8 then some (.sort (.imax u w)) else none
            | _ => none
          else none
        | _ => none
      | .lam A1 b1, .lam A2 b2 =>
        match (v2PiStep tab0 U f).2.2 Γ A1 A2 with
        | some (.sort u) =>
          if Nat.ble (u.eval (v2PiVal U)) 8 then
            match (v2PiStep tab0 U f).2.2 (A1 :: Γ) b1 b2 with
            | some B => some (.forallE A1 B)
            | none => none
          else none
        | _ => none
      | _, _ => none) with
     | some T => some T
     | none =>
       match (match (v2PiStep tab0 U f).2.1 Γ e1 with
         | some (e1', T1) =>
           match (v2PiStep tab0 U f).2.2 Γ e1' e2 with
           | some T2 => if v2PiVExprEq T1 T2 then some T2
             else match (v2PiStep tab0 U f).2.2 Γ T1 T2 with
               | some (.sort u) => if Nat.ble (u.eval (v2PiVal U)) 8 then some T2 else none
               | _ => none
           | none => none
         | none => none) with
       | some T => some T
       | none =>
         match (v2PiStep tab0 U f).2.1 Γ e2 with
         | some (e2', T2) =>
           match (v2PiStep tab0 U f).2.2 Γ e1 e2' with
           | some T1 => if v2PiVExprEq T2 T1 then some T1
             else match (v2PiStep tab0 U f).2.2 Γ T2 T1 with
               | some (.sort u) => if Nat.ble (u.eval (v2PiVal U)) 8 then some T1 else none
               | _ => none
           | none => none
         | none => none) := by
  conv => lhs; unfold v2PiStep
  dsimp only; simp only [he, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem pld_piStep_eq_litFalse {tab0 : V2PiSymTab} {tab : V2PiLitSymTab}
    (hRef : pldTabMatch tab0 tab) (U : Nat) :
    ∀ fuel : Nat,
      (∀ Γ e, (v2PiLitStep tab false U (v2PiVal U) fuel).1
          (Γ.map v2LitExprOfVExpr) (v2LitExprOfVExpr e) =
        ((v2PiStep tab0 U fuel).1 Γ e).map v2LitExprOfVExpr) ∧
      (∀ Γ e, (v2PiLitStep tab false U (v2PiVal U) fuel).2.1
          (Γ.map v2LitExprOfVExpr) (v2LitExprOfVExpr e) =
        ((v2PiStep tab0 U fuel).2.1 Γ e).map fun p =>
          (v2LitExprOfVExpr p.1, v2LitExprOfVExpr p.2)) ∧
      (∀ Γ e1 e2, (v2PiLitStep tab false U (v2PiVal U) fuel).2.2
          (Γ.map v2LitExprOfVExpr) (v2LitExprOfVExpr e1) (v2LitExprOfVExpr e2) =
        ((v2PiStep tab0 U fuel).2.2 Γ e1 e2).map v2LitExprOfVExpr)
  | 0 => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  | f + 1 => by
    obtain ⟨ihI, ihW, ihD⟩ := pld_piStep_eq_litFalse hRef U f
    have hArg : ∀ (Γ : List VExpr) (a A B : VExpr),
        (match (v2PiLitStep tab false U (v2PiVal U) f).1
            (Γ.map v2LitExprOfVExpr) (v2LitExprOfVExpr a) with
         | some ta => if v2LitExprEq ta (v2LitExprOfVExpr A) then
             some ((v2LitExprOfVExpr B).inst (v2LitExprOfVExpr a) 0)
           else match (v2PiLitStep tab false U (v2PiVal U) f).2.2
               (Γ.map v2LitExprOfVExpr) ta (v2LitExprOfVExpr A) with
             | some (.sort ua) => if Nat.ble (ua.eval (v2PiVal U)) 8 then
                 some ((v2LitExprOfVExpr B).inst (v2LitExprOfVExpr a) 0) else none
             | _ => none
         | none => none) =
        (match (v2PiStep tab0 U f).1 Γ a with
         | some ta => if v2PiVExprEq ta A then some (B.inst a 0)
           else match (v2PiStep tab0 U f).2.2 Γ ta A with
             | some (.sort ua) =>
               if Nat.ble (ua.eval (v2PiVal U)) 8 then some (B.inst a 0) else none
             | _ => none
         | none => none).map v2LitExprOfVExpr := by
      intro Γ a A B; rw [ihI]
      cases (v2PiStep tab0 U f).1 Γ a with
      | none => rfl
      | some ta =>
        dsimp only [Option.map_some]; rw [v2LitExprEq_ofVExpr]
        by_cases he : v2PiVExprEq ta A = true
        · simp [he, v2LitExpr_inst_ofVExpr]
        · simp only [he, Bool.false_eq_true, ↓reduceIte]; rw [ihD]
          cases (v2PiStep tab0 U f).2.2 Γ ta A with
          | none => rfl
          | some td =>
            dsimp only [Option.map_some]; cases td <;> try rfl
            dsimp only [v2LitExprOfVExpr]; split <;> simp [v2LitExpr_inst_ofVExpr]
    refine ⟨?_, ?_, ?_⟩
    · intro Γ e; unfold v2PiLitStep v2PiStep; dsimp only
      cases e with
      | bvar i =>
        dsimp only [v2LitExprOfVExpr]; rw [List.getElem?_map]
        cases Γ[i]? <;> simp [v2LitExpr_liftN_ofVExpr]
      | sort l => dsimp only [v2LitExprOfVExpr]; split <;> rfl
      | const c ls =>
        dsimp only [v2LitExprOfVExpr]
        cases hl : v2PiLookup tab0 c with
        | none => rw [(hRef c).1 hl]; rfl
        | some entry =>
          rcases entry with ⟨uvc, tyc, oval⟩
          obtain ⟨ok0, hl'⟩ := (hRef c).2 uvc tyc oval hl; rw [hl']; dsimp only
          have hokEq : v2PiLitLevelsOkAt false U uvc ok0 (v2PiVal U) ls =
              v2PiLevelsOk1 U uvc ls := by simp [v2PiLitLevelsOkAt, v2PiLevelsOk1]
          rw [hokEq]; split <;> simp [v2LitExpr_instL_ofVExpr]
      | lam A b =>
        dsimp only [v2LitExprOfVExpr]; rw [ihI]
        cases (v2PiStep tab0 U f).1 Γ A with | none => rfl | some sA =>
          dsimp only [Option.map_some]; cases sA <;> try rfl
          dsimp only [v2LitExprOfVExpr]; split
          · have hB := ihI (A :: Γ) b; simp only [List.map_cons] at hB; rw [hB]
            cases (v2PiStep tab0 U f).1 (A :: Γ) b <;> rfl
          · rfl
      | forallE A B =>
        dsimp only [v2LitExprOfVExpr]; rw [ihI]
        cases (v2PiStep tab0 U f).1 Γ A with | none => rfl | some sA =>
          dsimp only [Option.map_some]; cases sA <;> try rfl
          dsimp only [v2LitExprOfVExpr]; split
          · have hB := ihI (A :: Γ) B; simp only [List.map_cons] at hB; rw [hB]
            cases (v2PiStep tab0 U f).1 (A :: Γ) B with | none => rfl | some sB =>
              dsimp only [Option.map_some]; cases sB <;> try rfl
              dsimp only [v2LitExprOfVExpr]; split <;> rfl
          · rfl
      | app g a =>
        dsimp only [v2LitExprOfVExpr]; rw [ihI]
        cases (v2PiStep tab0 U f).1 Γ g with | none => rfl | some tg =>
          dsimp only [Option.map_some]; have hw := ihW Γ tg
          cases tg with
          | forallE A B => exact hArg Γ a A B
          | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
            dsimp only [v2LitExprOfVExpr] at hw ⊢; rw [hw]
            cases (v2PiStep tab0 U f).2.1 Γ _ with | none => rfl | some p =>
              rcases p with ⟨e', te'⟩; dsimp only [Option.map_some]
              cases e' <;> try rfl
              cases te' <;> try rfl
              dsimp only [v2LitExprOfVExpr]; split
              · exact hArg Γ a _ _
              · rfl
    · intro Γ e; unfold v2PiLitStep v2PiStep; dsimp only
      cases e with
      | const c ls =>
        dsimp only [v2LitExprOfVExpr]
        cases hl : v2PiLookup tab0 c with
        | none => rw [(hRef c).1 hl]; rfl
        | some entry =>
          rcases entry with ⟨uvc, tyc, oval⟩
          obtain ⟨ok0, hl'⟩ := (hRef c).2 uvc tyc oval hl; rw [hl']; cases oval with
          | none => rfl
          | some valc =>
            dsimp only [Option.map_some]
            have hokEq : v2PiLitLevelsOkAt false U uvc ok0 (v2PiVal U) ls =
                v2PiLevelsOk1 U uvc ls := by simp [v2PiLitLevelsOkAt, v2PiLevelsOk1]
            rw [hokEq]; split <;> simp [v2LitExpr_instL_ofVExpr]
      | app g a =>
        have hwg := ihW Γ g
        cases g with
        | lam A b =>
          dsimp only [v2LitExprOfVExpr]; rw [ihI]
          cases (v2PiStep tab0 U f).1 Γ A with
          | none => rfl
          | some sA =>
            dsimp only [Option.map_some]; cases sA <;> try rfl
            dsimp only [v2LitExprOfVExpr]; split
            · have hB := ihI (A :: Γ) b; simp only [List.map_cons] at hB
              rw [hB, ihI]
              cases (v2PiStep tab0 U f).1 (A :: Γ) b with
              | none => rfl
              | some B =>
                cases (v2PiStep tab0 U f).1 Γ a with
                | none => rfl
                | some ta =>
                  dsimp only [Option.map_some]; rw [v2LitExprEq_ofVExpr]
                  by_cases he : v2PiVExprEq ta A = true
                  · simp [he, v2LitExpr_inst_ofVExpr]
                  · simp only [he, Bool.false_eq_true, ↓reduceIte]; rw [ihD]
                    cases (v2PiStep tab0 U f).2.2 Γ ta A with
                    | none => rfl
                    | some td =>
                      dsimp only [Option.map_some]; cases td <;> try rfl
                      dsimp only [v2LitExprOfVExpr]; split <;> simp [v2LitExpr_inst_ofVExpr]
            · rfl
        | bvar _ | sort _ | const _ _ | app _ _ | forallE _ _ =>
          dsimp only [v2LitExprOfVExpr] at hwg ⊢; rw [hwg]
          cases (v2PiStep tab0 U f).2.1 Γ _ with
          | none => rfl
          | some p =>
            rcases p with ⟨g', tg⟩; dsimp only [Option.map_some]
            cases tg with
            | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ => rfl
            | forallE A B =>
              dsimp only [v2LitExprOfVExpr]; rw [ihI]
              cases (v2PiStep tab0 U f).1 Γ a with
              | none => rfl
              | some ta =>
                dsimp only [Option.map_some]; rw [v2LitExprEq_ofVExpr]
                by_cases he : v2PiVExprEq ta A = true
                · simp [he, v2LitExpr_inst_ofVExpr, v2LitExprOfVExpr]
                · simp only [he, Bool.false_eq_true, ↓reduceIte]; rw [ihD]
                  cases (v2PiStep tab0 U f).2.2 Γ ta A with
                  | none => rfl
                  | some td =>
                    dsimp only [Option.map_some]; cases td <;> try rfl
                    dsimp only [v2LitExprOfVExpr]; split <;>
                      simp [v2LitExpr_inst_ofVExpr, v2LitExprOfVExpr]
      | bvar _ | sort _ | lam _ _ | forallE _ _ => rfl
    · intro Γ e1 e2
      by_cases he : v2PiVExprEq e1 e2 = true
      · unfold v2PiLitStep v2PiStep; dsimp only
        rw [v2LitExprEq_ofVExpr, ite_eq_left he, ite_eq_left he]; exact ihI Γ e1
      · have heF : v2PiVExprEq e1 e2 = false := Bool.eq_false_iff.mpr he
        rw [pld_v2PiStep_defEq_ne tab0 U f Γ e1 e2 heF]
        conv => lhs; unfold v2PiLitStep
        dsimp only; rw [v2LitExprEq_ofVExpr, ite_eq_right he]
        have hStEq :
            (match v2LitExprOfVExpr e1, v2LitExprOfVExpr e2 with
             | .sort u, .sort w =>
               if false && v2PiVLevelWfB U u && v2PiVLevelWfB U w &&
                  v2LitVLevelEquivB u w && Nat.ble (u.eval (v2PiVal U) + 1) 8 then
                 some (.sort (.succ u)) else none
             | .app f1 a1, .app f2 a2 =>
               match (v2PiLitStep tab false U (v2PiVal U) f).2.2
                   (Γ.map v2LitExprOfVExpr) f1 f2 with
               | some (.forallE A B) =>
                 match (v2PiLitStep tab false U (v2PiVal U) f).2.2
                     (Γ.map v2LitExprOfVExpr) a1 a2 with
                 | some ta => if v2LitExprEq ta A then some (B.inst a1 0)
                   else match (v2PiLitStep tab false U (v2PiVal U) f).2.2
                       (Γ.map v2LitExprOfVExpr) ta A with
                     | some (.sort ua) =>
                       if Nat.ble (ua.eval (v2PiVal U)) 8 then some (B.inst a1 0) else none
                     | _ => none
                 | none => none
               | _ => none
             | .forallE A1 B1, .forallE A2 B2 =>
               match (v2PiLitStep tab false U (v2PiVal U) f).2.2
                   (Γ.map v2LitExprOfVExpr) A1 A2 with
               | some (.sort u) =>
                 if Nat.ble (u.eval (v2PiVal U)) 8 then
                   match (v2PiLitStep tab false U (v2PiVal U) f).2.2
                       (A1 :: Γ.map v2LitExprOfVExpr) B1 B2 with
                   | some (.sort w) =>
                     if Nat.ble (w.eval (v2PiVal U)) 8 then some (.sort (.imax u w)) else none
                   | _ => none
                 else none
               | _ => none
             | .lam A1 b1, .lam A2 b2 =>
               match (v2PiLitStep tab false U (v2PiVal U) f).2.2
                   (Γ.map v2LitExprOfVExpr) A1 A2 with
               | some (.sort u) =>
                 if Nat.ble (u.eval (v2PiVal U)) 8 then
                   match (v2PiLitStep tab false U (v2PiVal U) f).2.2
                       (A1 :: Γ.map v2LitExprOfVExpr) b1 b2 with
                   | some B => some (.forallE A1 B)
                   | none => none
                 else none
               | _ => none
             | _, _ => none) =
            (match e1, e2 with
             | .app f1 a1, .app f2 a2 =>
               match (v2PiStep tab0 U f).2.2 Γ f1 f2 with
               | some (.forallE A B) =>
                 match (v2PiStep tab0 U f).2.2 Γ a1 a2 with
                 | some ta => if v2PiVExprEq ta A then some (B.inst a1 0)
                   else match (v2PiStep tab0 U f).2.2 Γ ta A with
                     | some (.sort ua) =>
                       if Nat.ble (ua.eval (v2PiVal U)) 8 then some (B.inst a1 0) else none
                     | _ => none
                 | none => none
               | _ => none
             | .forallE A1 B1, .forallE A2 B2 =>
               match (v2PiStep tab0 U f).2.2 Γ A1 A2 with
               | some (.sort u) =>
                 if Nat.ble (u.eval (v2PiVal U)) 8 then
                   match (v2PiStep tab0 U f).2.2 (A1 :: Γ) B1 B2 with
                   | some (.sort w) =>
                     if Nat.ble (w.eval (v2PiVal U)) 8 then some (.sort (.imax u w)) else none
                   | _ => none
                 else none
               | _ => none
             | .lam A1 b1, .lam A2 b2 =>
               match (v2PiStep tab0 U f).2.2 Γ A1 A2 with
               | some (.sort u) =>
                 if Nat.ble (u.eval (v2PiVal U)) 8 then
                   match (v2PiStep tab0 U f).2.2 (A1 :: Γ) b1 b2 with
                   | some B => some (.forallE A1 B)
                   | none => none
                 else none
               | _ => none
             | _, _ => none).map v2LitExprOfVExpr := by
          cases e1 <;> cases e2 <;> try rfl
          · dsimp only [v2LitExprOfVExpr]; rw [ihD]
            cases (v2PiStep tab0 U f).2.2 Γ _ _ with
            | none => rfl
            | some tf =>
              dsimp only [Option.map_some]; cases tf <;> try rfl
              rename_i A B; dsimp only [v2LitExprOfVExpr]; rw [ihD]
              cases (v2PiStep tab0 U f).2.2 Γ _ _ with
              | none => rfl
              | some ta =>
                dsimp only [Option.map_some]; rw [v2LitExprEq_ofVExpr]
                by_cases heA : v2PiVExprEq ta A = true
                · simp [heA, v2LitExpr_inst_ofVExpr]
                · simp only [heA, Bool.false_eq_true, ↓reduceIte]; rw [ihD]
                  cases (v2PiStep tab0 U f).2.2 Γ ta A with
                  | none => rfl
                  | some td =>
                    dsimp only [Option.map_some]; cases td <;> try rfl
                    dsimp only [v2LitExprOfVExpr]; split <;> simp [v2LitExpr_inst_ofVExpr]
          · rename_i A1 b1 A2 b2; dsimp only [v2LitExprOfVExpr]; rw [ihD]
            cases (v2PiStep tab0 U f).2.2 Γ A1 A2 with
            | none => rfl
            | some sA =>
              dsimp only [Option.map_some]; cases sA <;> try rfl
              dsimp only [v2LitExprOfVExpr]; split
              · have hB := ihD (A1 :: Γ) b1 b2; simp only [List.map_cons] at hB; rw [hB]
                cases (v2PiStep tab0 U f).2.2 (A1 :: Γ) b1 b2 <;> rfl
              · rfl
          · rename_i A1 B1 A2 B2; dsimp only [v2LitExprOfVExpr]; rw [ihD]
            cases (v2PiStep tab0 U f).2.2 Γ A1 A2 with
            | none => rfl
            | some sA =>
              dsimp only [Option.map_some]; cases sA <;> try rfl
              dsimp only [v2LitExprOfVExpr]; split
              · have hB := ihD (A1 :: Γ) B1 B2; simp only [List.map_cons] at hB; rw [hB]
                cases (v2PiStep tab0 U f).2.2 (A1 :: Γ) B1 B2 with
                | none => rfl
                | some sB =>
                  dsimp only [Option.map_some]; cases sB <;> try rfl
                  dsimp only [v2LitExprOfVExpr]; split <;> rfl
              · rfl
        have hStepL :
            (match (v2PiLitStep tab false U (v2PiVal U) f).2.1
                (Γ.map v2LitExprOfVExpr) (v2LitExprOfVExpr e1) with
             | some (e1', T1) =>
               match (v2PiLitStep tab false U (v2PiVal U) f).2.2
                   (Γ.map v2LitExprOfVExpr) e1' (v2LitExprOfVExpr e2) with
               | some T2 => if v2LitExprEq T1 T2 then some T2
                 else match (v2PiLitStep tab false U (v2PiVal U) f).2.2
                     (Γ.map v2LitExprOfVExpr) T1 T2 with
                   | some (.sort u) => if Nat.ble (u.eval (v2PiVal U)) 8 then some T2 else none
                   | _ => none
               | none => none
             | none => none) =
            (match (v2PiStep tab0 U f).2.1 Γ e1 with
             | some (e1', T1) =>
               match (v2PiStep tab0 U f).2.2 Γ e1' e2 with
               | some T2 => if v2PiVExprEq T1 T2 then some T2
                 else match (v2PiStep tab0 U f).2.2 Γ T1 T2 with
                   | some (.sort u) => if Nat.ble (u.eval (v2PiVal U)) 8 then some T2 else none
                   | _ => none
               | none => none
             | none => none).map v2LitExprOfVExpr := by
          rw [ihW]
          cases (v2PiStep tab0 U f).2.1 Γ e1 with
          | none => rfl
          | some p =>
            rcases p with ⟨e1', T1⟩; dsimp only [Option.map_some]; rw [ihD]
            cases (v2PiStep tab0 U f).2.2 Γ e1' e2 with
            | none => rfl
            | some T2 =>
              dsimp only [Option.map_some]; rw [v2LitExprEq_ofVExpr]
              by_cases heT : v2PiVExprEq T1 T2 = true
              · simp [heT]
              · simp only [heT, Bool.false_eq_true, ↓reduceIte]; rw [ihD]
                cases (v2PiStep tab0 U f).2.2 Γ T1 T2 with
                | none => rfl
                | some td =>
                  dsimp only [Option.map_some]; cases td <;> try rfl
                  dsimp only [v2LitExprOfVExpr]; split <;> rfl
        have hStepR :
            (match (v2PiLitStep tab false U (v2PiVal U) f).2.1
                (Γ.map v2LitExprOfVExpr) (v2LitExprOfVExpr e2) with
             | some (e2', T2) =>
               match (v2PiLitStep tab false U (v2PiVal U) f).2.2
                   (Γ.map v2LitExprOfVExpr) (v2LitExprOfVExpr e1) e2' with
               | some T1 => if v2LitExprEq T2 T1 then some T1
                 else match (v2PiLitStep tab false U (v2PiVal U) f).2.2
                     (Γ.map v2LitExprOfVExpr) T2 T1 with
                   | some (.sort u) => if Nat.ble (u.eval (v2PiVal U)) 8 then some T1 else none
                   | _ => none
               | none => none
             | none => none) =
            (match (v2PiStep tab0 U f).2.1 Γ e2 with
             | some (e2', T2) =>
               match (v2PiStep tab0 U f).2.2 Γ e1 e2' with
               | some T1 => if v2PiVExprEq T2 T1 then some T1
                 else match (v2PiStep tab0 U f).2.2 Γ T2 T1 with
                   | some (.sort u) => if Nat.ble (u.eval (v2PiVal U)) 8 then some T1 else none
                   | _ => none
               | none => none
             | none => none).map v2LitExprOfVExpr := by
          rw [ihW]
          cases (v2PiStep tab0 U f).2.1 Γ e2 with
          | none => rfl
          | some p =>
            rcases p with ⟨e2', T2⟩; dsimp only [Option.map_some]; rw [ihD]
            cases (v2PiStep tab0 U f).2.2 Γ e1 e2' with
            | none => rfl
            | some T1 =>
              dsimp only [Option.map_some]; rw [v2LitExprEq_ofVExpr]
              by_cases heT : v2PiVExprEq T2 T1 = true
              · simp [heT]
              · simp only [heT, Bool.false_eq_true, ↓reduceIte]; rw [ihD]
                cases (v2PiStep tab0 U f).2.2 Γ T2 T1 with
                | none => rfl
                | some td =>
                  dsimp only [Option.map_some]; cases td <;> try rfl
                  dsimp only [v2LitExprOfVExpr]; split <;> rfl
        change
            (match
              (match v2LitExprOfVExpr e1, v2LitExprOfVExpr e2 with
               | .sort u, .sort w =>
                 if false && v2PiVLevelWfB U u && v2PiVLevelWfB U w &&
                    v2LitVLevelEquivB u w && Nat.ble (u.eval (v2PiVal U) + 1) 8 then
                   some (.sort (.succ u)) else none
               | .app f1 a1, .app f2 a2 =>
                 match (v2PiLitStep tab false U (v2PiVal U) f).2.2
                     (Γ.map v2LitExprOfVExpr) f1 f2 with
                 | some (.forallE A B) =>
                   match (v2PiLitStep tab false U (v2PiVal U) f).2.2
                       (Γ.map v2LitExprOfVExpr) a1 a2 with
                   | some ta => if v2LitExprEq ta A then some (B.inst a1 0)
                     else match (v2PiLitStep tab false U (v2PiVal U) f).2.2
                         (Γ.map v2LitExprOfVExpr) ta A with
                       | some (.sort ua) =>
                         if Nat.ble (ua.eval (v2PiVal U)) 8 then some (B.inst a1 0) else none
                       | _ => none
                   | none => none
                 | _ => none
               | .forallE A1 B1, .forallE A2 B2 =>
                 match (v2PiLitStep tab false U (v2PiVal U) f).2.2
                     (Γ.map v2LitExprOfVExpr) A1 A2 with
                 | some (.sort u) =>
                   if Nat.ble (u.eval (v2PiVal U)) 8 then
                     match (v2PiLitStep tab false U (v2PiVal U) f).2.2
                         (A1 :: Γ.map v2LitExprOfVExpr) B1 B2 with
                     | some (.sort w) =>
                       if Nat.ble (w.eval (v2PiVal U)) 8 then some (.sort (.imax u w)) else none
                     | _ => none
                   else none
                 | _ => none
               | .lam A1 b1, .lam A2 b2 =>
                 match (v2PiLitStep tab false U (v2PiVal U) f).2.2
                     (Γ.map v2LitExprOfVExpr) A1 A2 with
                 | some (.sort u) =>
                   if Nat.ble (u.eval (v2PiVal U)) 8 then
                     match (v2PiLitStep tab false U (v2PiVal U) f).2.2
                         (A1 :: Γ.map v2LitExprOfVExpr) b1 b2 with
                     | some B => some (.forallE A1 B)
                     | none => none
                   else none
                 | _ => none
               | _, _ => none) with
             | some T => some T
             | none =>
               match (match (v2PiLitStep tab false U (v2PiVal U) f).2.1
                   (Γ.map v2LitExprOfVExpr) (v2LitExprOfVExpr e1) with
                 | some (e1', T1) =>
                   match (v2PiLitStep tab false U (v2PiVal U) f).2.2
                       (Γ.map v2LitExprOfVExpr) e1' (v2LitExprOfVExpr e2) with
                   | some T2 => if v2LitExprEq T1 T2 then some T2
                     else match (v2PiLitStep tab false U (v2PiVal U) f).2.2
                         (Γ.map v2LitExprOfVExpr) T1 T2 with
                       | some (.sort u) => if Nat.ble (u.eval (v2PiVal U)) 8 then some T2 else none
                       | _ => none
                   | none => none
                 | none => none) with
               | some T => some T
               | none =>
                 match (v2PiLitStep tab false U (v2PiVal U) f).2.1
                     (Γ.map v2LitExprOfVExpr) (v2LitExprOfVExpr e2) with
                 | some (e2', T2) =>
                   match (v2PiLitStep tab false U (v2PiVal U) f).2.2
                       (Γ.map v2LitExprOfVExpr) (v2LitExprOfVExpr e1) e2' with
                   | some T1 => if v2LitExprEq T2 T1 then some T1
                     else match (v2PiLitStep tab false U (v2PiVal U) f).2.2
                         (Γ.map v2LitExprOfVExpr) T2 T1 with
                       | some (.sort u) => if Nat.ble (u.eval (v2PiVal U)) 8 then some T1 else none
                       | _ => none
                   | none => none
                 | none => none) = _
        rcases pld_opt_dichot hStEq with ⟨hL1, hR1⟩ | ⟨x, hL1, hR1⟩
        · rw [hL1, hR1]; dsimp only
          rcases pld_opt_dichot hStepL with ⟨hL2, hR2⟩ | ⟨y, hL2, hR2⟩
          · rw [hL2, hR2]; exact hStepR
          · rw [hL2, hR2]; rfl
        · rw [hL1, hR1]; rfl

private theorem pld_checkDecl_to_lit {tab0 : V2PiSymTab} {tab : V2PiLitSymTab} {d : LkDecl}
    (hRef : pldTabMatch tab0 tab) (h : v2PiCheckDecl tab0 d = true) :
    v2PiLitCheckDecl tab d = true := by
  have hAt : ∀ (lps : List LkName) (tyE valE : LkExpr),
      (match v2PiLkExprToVExpr lps tyE, v2PiLkExprToVExpr lps valE with
       | some ty', some val' =>
         match v2PiCheckInfer tab0 lps.length v2PiDefaultFuel [] ty',
               v2PiCheckInfer tab0 lps.length v2PiDefaultFuel [] val' with
         | some (.sort u), some tyV =>
           Nat.ble (u.eval (v2PiVal lps.length)) 8 &&
           if v2PiVExprEq tyV ty' then true
           else match v2PiCheckDefEq tab0 lps.length v2PiDefaultFuel [] tyV ty' with
             | some (.sort uw) => Nat.ble (uw.eval (v2PiVal lps.length)) 8
             | _ => false
         | _, _ => false
       | _, _ => false) = true →
      (match v2PiLitLkExprToV2LitExpr lps tyE, v2PiLitLkExprToV2LitExpr lps valE with
       | some ty', some val' =>
         let st := v2PiLitStep tab false lps.length (v2PiVal lps.length) v2PiDefaultFuel
         match st.1 [] ty', st.1 [] val' with
         | some (.sort u), some tyV =>
           Nat.ble (u.eval (v2PiVal lps.length)) 8 &&
           if v2LitExprEq tyV ty' then true
           else match st.2.2 [] tyV ty' with
             | some (.sort uw) => Nat.ble (uw.eval (v2PiVal lps.length)) 8
             | _ => false
         | _, _ => false
       | _, _ => false) = true := by
    intro lps tyE valE h0
    cases hTy : v2PiLkExprToVExpr lps tyE with
    | none => rw [hTy] at h0; cases h0
    | some ty' =>
      cases hVal : v2PiLkExprToVExpr lps valE with
      | none => rw [hTy, hVal] at h0; cases h0
      | some val' =>
        rw [hTy, hVal] at h0
        rw [v2PiLitLkExpr_of_pi lps hTy, v2PiLitLkExpr_of_pi lps hVal]; dsimp only at h0 ⊢
        obtain ⟨hI, _, hD⟩ := pld_piStep_eq_litFalse hRef lps.length v2PiDefaultFuel
        have hI1 := hI [] ty'; have hI2 := hI [] val'; simp only [List.map_nil] at hI1 hI2
        rw [hI1, hI2]; unfold v2PiCheckInfer v2PiCheckDefEq at h0
        cases hT1 : (v2PiStep tab0 lps.length v2PiDefaultFuel).1 [] ty' with
        | none => rw [hT1] at h0; cases h0
        | some sT =>
          cases sT with
          | sort u =>
            cases hV1 : (v2PiStep tab0 lps.length v2PiDefaultFuel).1 [] val' with
            | none => rw [hT1, hV1] at h0; cases h0
            | some tyV =>
              rw [hT1, hV1] at h0; dsimp only [Option.map_some, v2LitExprOfVExpr] at h0 ⊢
              rw [v2LitExprEq_ofVExpr]
              by_cases he : v2PiVExprEq tyV ty' = true
              · simpa [he] using h0
              · simp only [he, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
                have hD1 := hD [] tyV ty'; simp only [List.map_nil] at hD1; rw [hD1]
                cases hDe : (v2PiStep tab0 lps.length v2PiDefaultFuel).2.2 [] tyV ty' with
                | none => rw [hDe] at h0; simp at h0
                | some td =>
                  rw [hDe] at h0; dsimp only [Option.map_some]
                  cases td <;> (try simp at h0); simpa [v2LitExprOfVExpr] using h0
          | bvar _ | const _ _ | app _ _ | lam _ _ | forallE _ _ => rw [hT1] at h0; cases h0
  cases d with
  | defnDecl dv =>
    unfold v2PiCheckDecl at h; unfold v2PiLitCheckDecl v2PiLitCheckDeclAt; dsimp only at h ⊢
    simp only [Bool.and_eq_true] at h
    exact Bool.or_eq_true_iff.mpr (Or.inl (by
      simp only [Bool.and_eq_true]; exact ⟨h.1, hAt _ _ _ h.2⟩))
  | thmDecl tv =>
    unfold v2PiCheckDecl at h; unfold v2PiLitCheckDecl v2PiLitCheckDeclAt; dsimp only at h ⊢
    simp only [Bool.and_eq_true] at h
    exact Bool.or_eq_true_iff.mpr (Or.inl (by
      simp only [Bool.and_eq_true]; exact ⟨h.1, hAt _ _ _ h.2⟩))
  | axDecl _ | opaqueDecl _ | quotDecl | mutualDefnDecl _ | inductDecl _ _ _ _ => cases h

private theorem pld_tabMatch_append {xs0 : V2PiSymTab} {xs : V2PiLitSymTab}
    {tab0 : V2PiSymTab} {tab : V2PiLitSymTab}
    (hH : pldTabMatch xs0 xs) (hT : pldTabMatch tab0 tab) :
    pldTabMatch (xs0 ++ tab0) (xs ++ tab) := by
  intro nm
  have hL : ∀ (a b : V2PiSymTab), v2PiLookup (a ++ b) nm =
      match v2PiLookup a nm with | some v => some v | none => v2PiLookup b nm := by
    intro a b; unfold v2PiLookup; rw [List.find?_append]
    cases a.find? _ <;> rfl
  have hL' : ∀ (a b : V2PiLitSymTab), v2PiLitLookup (a ++ b) nm =
      match v2PiLitLookup a nm with | some v => some v | none => v2PiLitLookup b nm := by
    intro a b; unfold v2PiLitLookup; rw [List.find?_append]
    cases a.find? _ <;> rfl
  rw [hL, hL']
  cases h0 : v2PiLookup xs0 nm with
  | none => rw [(hH nm).1 h0]; exact hT nm
  | some v =>
    rcases v with ⟨uv, ty, oval⟩
    obtain ⟨ok0, h1⟩ := (hH nm).2 uv ty oval h0
    rw [h1]; exact ⟨(fun hc => by cases hc), (fun _ _ _ hEq => by
      injection hEq with hEq; injection hEq with h1a h1b; injection h1b with h2a h2b
      subst h1a h2a h2b; exact ⟨ok0, rfl⟩)⟩

private def pldNoLit : LkExpr → Bool
  | .lit _ => false
  | .app f a => pldNoLit f && pldNoLit a
  | .lam _ d b _ | .forallE _ d b _ => pldNoLit d && pldNoLit b
  | _ => true

private theorem pld_noLit_lkExpr_eq (lps : List LkName) :
    ∀ e : LkExpr, pldNoLit e = true →
      v2PiLitLkExprToV2LitExpr lps e = (v2PiLkExprToVExpr lps e).map v2LitExprOfVExpr
  | .bvar _, _ => rfl
  | .sort l, _ => by
    unfold v2PiLitLkExprToV2LitExpr v2PiLkExprToVExpr
    cases v2PiLkLevelToVLevel lps l <;> rfl
  | .const nm ls, _ => by
    unfold v2PiLitLkExprToV2LitExpr v2PiLkExprToVExpr
    cases v2PiLkLevelsToVLevels lps ls <;> rfl
  | .app f a, h => by
    simp only [pldNoLit, Bool.and_eq_true] at h
    unfold v2PiLitLkExprToV2LitExpr v2PiLkExprToVExpr
    rw [pld_noLit_lkExpr_eq lps f h.1, pld_noLit_lkExpr_eq lps a h.2]
    cases v2PiLkExprToVExpr lps f <;> cases v2PiLkExprToVExpr lps a <;> rfl
  | .lam _ d b _, h => by
    simp only [pldNoLit, Bool.and_eq_true] at h
    unfold v2PiLitLkExprToV2LitExpr v2PiLkExprToVExpr
    rw [pld_noLit_lkExpr_eq lps d h.1, pld_noLit_lkExpr_eq lps b h.2]
    cases v2PiLkExprToVExpr lps d <;> cases v2PiLkExprToVExpr lps b <;> rfl
  | .forallE _ d b _, h => by
    simp only [pldNoLit, Bool.and_eq_true] at h
    unfold v2PiLitLkExprToV2LitExpr v2PiLkExprToVExpr
    rw [pld_noLit_lkExpr_eq lps d h.1, pld_noLit_lkExpr_eq lps b h.2]
    cases v2PiLkExprToVExpr lps d <;> cases v2PiLkExprToVExpr lps b <;> rfl
  | .lit _, h => by cases h
  | .fvar _, _ | .mvar _, _ | .letE _ _ _ _ _, _ | .mdata _ _, _ | .proj _ _ _, _ => rfl

private theorem pld_indEntries_match {hasNat hasEqRefl : Bool} {d : LkDecl}
    (hInd : v2MiqIndDecl hasNat hasEqRefl d = true) :
    pldTabMatch (v2PiIndEntries d) (v2PiLitIndEntries d) := by
  cases hd : d with
  | axDecl _ | defnDecl _ | thmDecl _ | opaqueDecl _ | quotDecl | mutualDefnDecl _ =>
    intro nm; dsimp only [v2PiIndEntries, v2PiLitIndEntries, v2PiLookup, v2PiLitLookup]
    exact ⟨fun _ => rfl, (fun _ _ _ h => by cases h)⟩
  | inductDecl lps np tys isU =>
    rw [hd] at hInd
    cases tys with
    | nil =>
      intro nm; dsimp only [v2PiIndEntries, v2PiLitIndEntries, v2PiLookup, v2PiLitLookup]
      exact ⟨fun _ => rfl, (fun _ _ _ h => by cases h)⟩
    | cons it tl =>
      cases tl with
      | cons _ _ =>
        intro nm; dsimp only [v2PiIndEntries, v2PiLitIndEntries, v2PiLookup, v2PiLitLookup]
        exact ⟨fun _ => rfl, (fun _ _ _ h => by cases h)⟩
      | nil =>
        cases isU with
        | true =>
          intro nm; dsimp only [v2PiIndEntries, v2PiLitIndEntries, v2PiLookup, v2PiLitLookup]
          exact ⟨fun _ => rfl, (fun _ _ _ h => by cases h)⟩
        | false =>
          have hNlEq : ∀ e, pldNoLit e = true →
              v2PiLitLkExprToV2LitExpr lps e = (v2PiLkExprToVExpr lps e).map v2LitExprOfVExpr :=
            pld_noLit_lkExpr_eq lps
          have hNlAll : pldNoLit it.type = true ∧ ∀ c ∈ it.ctors, pldNoLit c.type = true := by
            unfold v2MiqIndDecl at hInd; simp only [Bool.or_eq_true] at hInd
            rcases hInd with hA5 | hEx
            · unfold UnivV2All5ZeroHypDom.v2All5ZeroHypIndDecl at hA5
              rcases Bool.or_eq_true_iff.mp hA5 with hZ | hP6
              · cases np with | succ _ => cases hZ | zero =>
                have hZ' := hZ
                simp only [UnivV2All5ZeroHypDom.v2All5ZeroHypZeroParamInd, Bool.and_eq_true] at hZ'
                refine ⟨?_, fun c hc => ?_⟩
                · have hTy := hZ'.1.1.1.1.1.1.2
                  cases hT : it.type <;> rw [hT] at hTy <;> try cases hTy
                  rfl
                · have hC := List.all_eq_true.mp hZ'.1.1.1.1.1.2 c hc
                  unfold UnivV2All5ZeroHypDom.v2All5ZeroHypCtorOk at hC
                  dsimp only at hC
                  cases hCT : c.type <;> rw [hCT] at hC <;> try cases hC
                  · rfl
                  · simp only [Bool.and_eq_true] at hC
                    rw [UnivV2All5ZeroHypIndSpec.v2All5ZeroHypExprEq_eq hC.1,
                        UnivV2All5ZeroHypIndSpec.v2All5ZeroHypExprEq_eq hC.2]; rfl
              · unfold UnivV2All5ZeroHypDom.v2All5ZeroHypParam6Ind at hP6
                simp only [Bool.or_eq_true] at hP6
                rcases hP6 with ((((h | h) | h) | h) | h) | h <;>
                  (have hE := UnivV2All5ZeroHypIndSpec.v2All5ZeroHypIndDeclEq_eq h
                   injection hE with _ _ hTs; injection hTs with hIt _; subst hIt
                   exact ⟨by decide, fun c hc =>
                     List.all_eq_true.mp
                       (by decide : List.all _ (fun x => pldNoLit x.type) = true) c hc⟩)
            · unfold UnivV2MultiIndQuotDom.v2MiqExtraIndDecl at hEx
              simp only [Bool.or_eq_true, Bool.and_eq_true] at hEx
              rcases hEx with (⟨_, hEq⟩ | hNat) | ⟨_, hStr | hBa⟩
              · cases lps with | nil => cases hEq | cons u tl =>
                cases tl with | cons _ _ => cases hEq | nil =>
                cases np with | zero => cases hEq | succ n1 =>
                cases n1 with | zero => cases hEq | succ n2 =>
                cases n2 with | succ _ => cases hEq | zero =>
                simp only [UnivV2MultiIndQuotDom.v2MiqIsCanonEqDecl, Bool.and_eq_true] at hEq
                refine ⟨?_, fun c hc => ?_⟩
                · rcases hT : it.type with _ | _ | _ | _ | _ | _ | _ | ⟨_, d0, b0, _⟩ | _ | _ |
                      _ | _ <;> try (rw [hT] at hEq; cases hEq.1.2)
                  rcases d0 with _ | _ | _ | ⟨l0⟩ | _ | _ | _ | _ | _ | _ | _ | _ <;>
                    try (rw [hT] at hEq; cases hEq.1.2)
                  rcases l0 with _ | _ | _ | _ | ⟨_⟩ | _ <;> try (rw [hT] at hEq; cases hEq.1.2)
                  rcases b0 with _ | _ | _ | _ | _ | _ | _ | ⟨_, d1, b1, _⟩ | _ | _ | _ | _ <;>
                    try (rw [hT] at hEq; cases hEq.1.2)
                  rcases d1 with ⟨i1⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
                    try (rw [hT] at hEq; cases hEq.1.2)
                  cases i1 with | succ _ => rw [hT] at hEq; cases hEq.1.2 | zero =>
                  rcases b1 with _ | _ | _ | _ | _ | _ | _ | ⟨_, d2, b2, _⟩ | _ | _ | _ | _ <;>
                    try (rw [hT] at hEq; cases hEq.1.2)
                  rcases d2 with ⟨i2⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
                    try (rw [hT] at hEq; cases hEq.1.2)
                  rcases i2 with _ | ⟨_ | _⟩ <;> try (rw [hT] at hEq; cases hEq.1.2)
                  rcases b2 with _ | _ | _ | ⟨l2⟩ | _ | _ | _ | _ | _ | _ | _ | _ <;>
                    try (rw [hT] at hEq; cases hEq.1.2)
                  cases l2 <;> try (rw [hT] at hEq; cases hEq.1.2)
                  rfl
                · rcases hCs : it.ctors with _ | ⟨c0, _ | _⟩ <;> rw [hCs] at hEq <;> try cases hEq.2
                  rw [hCs, List.mem_singleton] at hc; subst c
                  simp only [Bool.and_eq_true] at hEq
                  have hCT := hEq.2.2
                  split at hCT
                  · rename_i hCty; rw [hCty]; rfl
                  · cases hCT
              · cases lps with | cons _ _ => cases hNat | nil =>
                cases np with | succ _ => cases hNat | zero =>
                simp only [v2MiqIsCanonNatDecl, Bool.and_eq_true] at hNat
                refine ⟨by rw [UnivV2All5ZeroHypIndSpec.v2All5ZeroHypExprEq_eq
                  hNat.1.1.1.1.1.1.2]; rfl, fun c hc => ?_⟩
                rcases hCs : it.ctors with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩ <;>
                  rw [hCs] at hNat <;> try cases hNat.2
                rw [hCs, List.mem_cons, List.mem_singleton] at hc
                simp only [Bool.and_eq_true] at hNat
                rcases hc with hEqC | hEqC
                · subst hEqC; rw [UnivV2All5ZeroHypIndSpec.v2All5ZeroHypExprEq_eq hNat.2.1.1.2]; rfl
                · subst hEqC; cases hT : c.type <;> rw [hT] at hNat <;> try cases hNat.2.2
                  simp only [Bool.and_eq_true] at hNat
                  rw [UnivV2All5ZeroHypIndSpec.v2All5ZeroHypExprEq_eq hNat.2.2.1,
                      UnivV2All5ZeroHypIndSpec.v2All5ZeroHypExprEq_eq hNat.2.2.2]; rfl
              · cases lps with | cons _ _ => cases hStr | nil =>
                cases np with | succ _ => cases hStr | zero =>
                simp only [UnivV2MultiIndQuotDom.v2MiqIsCanonStringDecl, Bool.and_eq_true] at hStr
                refine ⟨by rw [UnivV2All5ZeroHypIndSpec.v2All5ZeroHypExprEq_eq
                  hStr.1.1.1.1.1.1.2]; rfl, fun c hc => ?_⟩
                rcases hCs : it.ctors with _ | ⟨c0, _ | _⟩ <;> rw [hCs] at hStr <;> try cases hStr.2
                rw [hCs, List.mem_singleton] at hc; subst c
                simp only [Bool.and_eq_true] at hStr
                cases hT : c0.type <;> rw [hT] at hStr <;> try cases hStr.2.2
                simp only [Bool.and_eq_true] at hStr
                rw [UnivV2All5ZeroHypIndSpec.v2All5ZeroHypExprEq_eq hStr.2.2.1,
                    UnivV2All5ZeroHypIndSpec.v2All5ZeroHypExprEq_eq hStr.2.2.2]; rfl
              · cases lps with | cons _ _ => cases hBa | nil =>
                cases np with | succ _ => cases hBa | zero =>
                simp only [UnivV2MultiIndQuotDom.v2MiqIsCanonByteArrayDecl, Bool.and_eq_true] at hBa
                refine ⟨by rw [UnivV2All5ZeroHypIndSpec.v2All5ZeroHypExprEq_eq
                  hBa.1.1.1.1.1.1.2]; rfl, fun c hc => ?_⟩
                rcases hCs : it.ctors with _ | ⟨c0, _ | _⟩ <;> rw [hCs] at hBa <;> try cases hBa.2
                rw [hCs, List.mem_singleton] at hc; subst c
                simp only [Bool.and_eq_true] at hBa
                cases hT : c0.type <;> rw [hT] at hBa <;> try cases hBa.2.2
                simp only [Bool.and_eq_true] at hBa
                rw [UnivV2All5ZeroHypIndSpec.v2All5ZeroHypExprEq_eq hBa.2.2.1,
                    UnivV2All5ZeroHypIndSpec.v2All5ZeroHypExprEq_eq hBa.2.2.2]; rfl
          have hMapList : ∀ (cs : List LkConstructor), (∀ c ∈ cs, pldNoLit c.type = true) →
              pldTabMatch
                (cs.filterMap fun c => (v2PiLkExprToVExpr lps c.type).map fun cty' =>
                  (lkNameToVName c.name, lps.length, cty', none))
                (cs.filterMap fun c => (v2PiLitLkExprToV2LitExpr lps c.type).map fun cty' =>
                  (lkNameToVName c.name, lps.length, lps.isEmpty, cty', none)) := by
            intro cs; induction cs with
            | nil => intro _ nm; exact ⟨fun _ => rfl, (fun _ _ _ h => by cases h)⟩
            | cons c rest ih =>
              intro hAll nm
              have hEqC := hNlEq c.type (hAll c List.mem_cons_self)
              have ih' := ih (fun x hx => hAll x (List.mem_cons_of_mem _ hx)) nm
              simp only [List.filterMap_cons, hEqC]
              cases v2PiLkExprToVExpr lps c.type with
              | none => exact ih'
              | some cty' =>
                simp only [Option.map_some, v2PiLookup, v2PiLitLookup, List.find?_cons]
                by_cases he : UnivV2All5ZeroHypDom.v2All5ZeroHypVNameEq (lkNameToVName c.name) nm
                    = true
                · simp only [he, Option.map_some]
                  exact ⟨(fun hc => by cases hc), (fun _ _ _ hEq => by
                    injection hEq with h1; injection h1 with h1a h1b; injection h1b with h2a h2b
                    subst h1a h2a h2b; exact ⟨lps.isEmpty, rfl⟩)⟩
                · simp only [Bool.eq_false_iff.mpr he]; exact ih'
          have hIndM : pldTabMatch
              (match v2PiLkExprToVExpr lps it.type with
               | some ty' => [(lkNameToVName it.name, lps.length, ty', none)]
               | none => [])
              (match v2PiLitLkExprToV2LitExpr lps it.type with
               | some ty' => [(lkNameToVName it.name, lps.length, lps.isEmpty, ty', none)]
               | none => []) := by
            rw [hNlEq it.type hNlAll.1]
            cases v2PiLkExprToVExpr lps it.type with
            | none => intro nm; exact ⟨fun _ => rfl, (fun _ _ _ h => by cases h)⟩
            | some ty' =>
              intro nm; simp only [Option.map_some, v2PiLookup, v2PiLitLookup, List.find?_cons]
              by_cases he : UnivV2All5ZeroHypDom.v2All5ZeroHypVNameEq (lkNameToVName it.name) nm
                  = true
              · simp only [he, Option.map_some]
                exact ⟨(fun hc => by cases hc), (fun _ _ _ hEq => by
                  injection hEq with h1; injection h1 with h1a h1b; injection h1b with h2a h2b
                  subst h1a h2a h2b; exact ⟨lps.isEmpty, rfl⟩)⟩
              · simp only [Bool.eq_false_iff.mpr he, List.find?_nil]
                exact ⟨fun _ => rfl, (fun _ _ _ h => by cases h)⟩
          exact pld_tabMatch_append hIndM (hMapList it.ctors hNlAll.2)

private theorem pld_declEntries_match {tab0 : V2PiSymTab} {tab : V2PiLitSymTab} {d : LkDecl}
    (hChk : v2PiCheckDecl tab0 d = true) :
    pldTabMatch (v2PiDeclEntries d) (v2PiLitDeclEntries tab d) := by
  cases d with
  | defnDecl dv =>
    unfold v2PiCheckDecl at hChk; simp only [Bool.and_eq_true] at hChk
    cases hTy : v2PiLkExprToVExpr dv.toConstantVal.levelParams dv.toConstantVal.type with
    | none => rw [hTy] at hChk; cases hChk.2
    | some ty' =>
      cases hVal : v2PiLkExprToVExpr dv.toConstantVal.levelParams dv.value with
      | none => rw [hTy, hVal] at hChk; cases hChk.2
      | some val' =>
        intro nm
        simp only [v2PiDeclEntries, v2PiLitDeclEntries, hTy, hVal,
          v2PiLitLkExpr_of_pi _ hTy, v2PiLitLkExpr_of_pi _ hVal, v2PiLookup, v2PiLitLookup,
          List.find?_cons]
        by_cases he : UnivV2All5ZeroHypDom.v2All5ZeroHypVNameEq
            (lkNameToVName dv.toConstantVal.name) nm = true
        · simp only [he, Option.map_some]
          exact ⟨(fun hc => by cases hc), (fun _ _ _ hEq => by
            injection hEq with h1; injection h1 with h1a h1b; injection h1b with h2a h2b
            subst h1a h2a h2b; exact ⟨_, rfl⟩)⟩
        · simp only [Bool.eq_false_iff.mpr he, List.find?_nil]
          exact ⟨fun _ => rfl, (fun _ _ _ h => by cases h)⟩
  | thmDecl tv =>
    unfold v2PiCheckDecl at hChk; simp only [Bool.and_eq_true] at hChk
    cases hTy : v2PiLkExprToVExpr tv.toConstantVal.levelParams tv.toConstantVal.type with
    | none => rw [hTy] at hChk; cases hChk.2
    | some ty' =>
      intro nm
      simp only [v2PiDeclEntries, v2PiLitDeclEntries, hTy, v2PiLitLkExpr_of_pi _ hTy,
        v2PiLookup, v2PiLitLookup, List.find?_cons]
      by_cases he : UnivV2All5ZeroHypDom.v2All5ZeroHypVNameEq
          (lkNameToVName tv.toConstantVal.name) nm = true
      · simp only [he, Option.map_some]
        exact ⟨(fun hc => by cases hc), (fun _ _ _ hEq => by
          injection hEq with h1; injection h1 with h1a h1b; injection h1b with h2a h2b
          subst h1a h2a h2b; exact ⟨_, rfl⟩)⟩
      · simp only [Bool.eq_false_iff.mpr he, List.find?_nil]
        exact ⟨fun _ => rfl, (fun _ _ _ h => by cases h)⟩
  | axDecl _ | opaqueDecl _ | quotDecl | mutualDefnDecl _ | inductDecl _ _ _ _ => cases hChk

public section

theorem v2PiPhase2Stream_to_lit {hasNat hasEqRefl : Bool} {tab0 : V2PiSymTab}
    {tab : V2PiLitSymTab} {ds : List LkDecl}
    (hRef : ∀ nm,
      (v2PiLookup tab0 nm = none → v2PiLitLookup tab nm = none) ∧
      (∀ uv ty oval, v2PiLookup tab0 nm = some (uv, ty, oval) →
        ∃ ok0, v2PiLitLookup tab nm =
          some (uv, ok0, v2LitExprOfVExpr ty, oval.map v2LitExprOfVExpr)))
    (h : v2PiPhase2Stream hasNat hasEqRefl tab0 ds = true) :
    v2PiLitPhase2Stream hasNat hasEqRefl tab ds = true := by
  induction ds generalizing hasNat hasEqRefl tab0 tab with
  | nil => rfl
  | cons d rest ih =>
    cases hd : d with
    | inductDecl lps np tys iu =>
      rw [hd] at h; simp only [v2PiPhase2Stream, Bool.and_eq_true] at h
      simp only [v2PiLitPhase2Stream, v2PiLitIndDecl, h.1, Bool.true_or, Bool.true_and]
      exact ih (pld_tabMatch_append (pld_indEntries_match h.1) hRef) h.2
    | defnDecl dv =>
      rw [hd] at h; simp only [v2PiPhase2Stream, Bool.and_eq_true] at h
      simp only [v2PiLitPhase2Stream, pld_checkDecl_to_lit hRef h.1, Bool.true_and]
      exact ih (pld_tabMatch_append (pld_declEntries_match h.1) hRef) h.2
    | thmDecl tv =>
      rw [hd] at h; simp only [v2PiPhase2Stream, Bool.and_eq_true] at h
      simp only [v2PiLitPhase2Stream, pld_checkDecl_to_lit hRef h.1, Bool.true_and]
      exact ih (pld_tabMatch_append (pld_declEntries_match h.1) hRef) h.2
    | quotDecl | opaqueDecl _ | mutualDefnDecl _ =>
      rw [hd] at h; simp only [v2PiPhase2Stream] at h
      simp only [v2PiLitPhase2Stream]; exact ih hRef h
    | axDecl _ => rw [hd] at h; cases h

theorem v2PiStreamAux_to_lit {hasEqRefl : Bool} {ds : List LkDecl}
    (h : v2PiStreamAux hasEqRefl ds = true) : v2PiLitStreamAux hasEqRefl ds = true := by
  induction ds generalizing hasEqRefl with
  | nil => rfl
  | cons d rest ih =>
    cases hd : d with
    | inductDecl lps np tys iu =>
      rw [hd] at h; simp only [v2PiStreamAux] at h
      exact v2PiPhase2Stream_to_lit (fun _ => ⟨fun _ => rfl, fun _ _ _ hc => by cases hc⟩) h
    | axDecl _ | defnDecl _ | thmDecl _ | quotDecl | opaqueDecl _ | mutualDefnDecl _ =>
      rw [hd] at h; simp only [v2PiStreamAux, Bool.and_eq_true] at h
      simp only [v2PiLitStreamAux, h.1, ih h.2, Bool.and_self]

theorem v2PiStream_to_lit {ds : List LkDecl} (h : v2PiStream ds = true) :
    v2PiLitStream ds = true := v2PiStreamAux_to_lit h

theorem lkSfV2SingleFileStd3NoMDataPostIndDom_sub_postIndLit {slabLen maxArena : Nat}
    {ins : NativeInputs}
    (h : lkSfV2SingleFileStd3NoMDataPostIndDom slabLen maxArena ins = true) :
    lkSfV2SingleFileStd3NoMDataPostIndLitDom slabLen maxArena ins = true := by
  unfold lkSfV2SingleFileStd3NoMDataPostIndDom at h
  unfold lkSfV2SingleFileStd3NoMDataPostIndLitDom
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  cases h0 : ins[0]? with
  | none => rfl
  | some bs =>
    rw [h0] at h; dsimp only at h ⊢
    cases hdec : sfDecodeFilePure bs with
    | none => rfl
    | some ds => rw [hdec] at h; exact v2PiStream_to_lit h.2

end

/-! ## 3. Concrete Literal Declarations & `.lksf` Byte Streams (`v2LitNatStr`, Complete 15-Decl
  `bs_kissat_strlit_prelude`, `+ .quotDecl`, & `+ kissat_unsat_ok`) -/

public section

/-- `def Char : Type := Nat` (wire-decoded `hints = 1`, `safety = .safeDef`). -/
@[expose] def v2LitCharDecl : LkDecl :=
  .defnDecl
    { toConstantVal :=
        { name := lkStrName1 "Char", levelParams := [], type := .sort (.succ .zero) }
    , value := .const (lkStrName1 "Nat") [], hints := .regularHint 1#32
    , safety := .safeDef, all := [] }

/-- `def Char.ofNat : Nat → Char := fun a => a`. -/
@[expose] def v2LitCharOfNatDecl : LkDecl :=
  let eNat := LkExpr.const (lkStrName1 "Nat") []
  .defnDecl
    { toConstantVal :=
        { name := lkStrName2 "Char" "ofNat", levelParams := []
        , type := .forallE (lkStrName1 "a") eNat (.const (lkStrName1 "Char") []) .default }
    , value := .lam (lkStrName1 "a") eNat (.bvar 0) .default
    , hints := .regularHint 1#32, safety := .safeDef, all := [] }

/-- `def List.{u} : Type u → Type u := fun α => α → α`. -/
@[expose] def v2LitListDecl : LkDecl :=
  let uP := LkLevel.param (lkStrName1 "u")
  .defnDecl
    { toConstantVal :=
        { name := lkStrName1 "List", levelParams := [lkStrName1 "u"]
        , type := .forallE (lkStrName1 "α") (.sort (.succ uP)) (.sort (.succ uP)) .default }
    , value := .lam (lkStrName1 "α") (.sort (.succ uP))
        (.forallE (lkStrName1 "a") (.bvar 0) (.bvar 1) .default) .default
    , hints := .regularHint 1#32, safety := .safeDef, all := [] }

/-- `def List.nil.{u} : ∀ (α : Type u), List.{u} α := fun α a => a`. -/
@[expose] def v2LitListNilDecl : LkDecl :=
  let uP := LkLevel.param (lkStrName1 "u")
  let eListU := LkExpr.const (lkStrName1 "List") [uP]
  .defnDecl
    { toConstantVal :=
        { name := lkStrName2 "List" "nil", levelParams := [lkStrName1 "u"]
        , type := .forallE (lkStrName1 "α") (.sort (.succ uP)) (.app eListU (.bvar 0)) .default }
    , value := .lam (lkStrName1 "α") (.sort (.succ uP))
        (.lam (lkStrName1 "a") (.bvar 0) (.bvar 0) .default) .default
    , hints := .regularHint 1#32, safety := .safeDef, all := [] }

/-- `def List.cons.{u} : ∀ (α : Type u), α → List.{u} α → List.{u} α := fun α a b => b`. -/
@[expose] def v2LitListConsDecl : LkDecl :=
  let uP := LkLevel.param (lkStrName1 "u")
  let eListU := LkExpr.const (lkStrName1 "List") [uP]
  .defnDecl
    { toConstantVal :=
        { name := lkStrName2 "List" "cons", levelParams := [lkStrName1 "u"]
        , type := .forallE (lkStrName1 "α") (.sort (.succ uP))
            (.forallE (lkStrName1 "a") (.bvar 0)
              (.forallE (lkStrName1 "b") (.app eListU (.bvar 1))
                (.app eListU (.bvar 2)) .default) .default) .default }
    , value := .lam (lkStrName1 "α") (.sort (.succ uP))
        (.lam (lkStrName1 "a") (.bvar 0)
          (.lam (lkStrName1 "b") (.app eListU (.bvar 1)) (.bvar 0) .default) .default) .default
    , hints := .regularHint 1#32, safety := .safeDef, all := [] }

/-- `def String.ofList : List.{0} Char → String := fun a => String.mk Nat.zero`. -/
@[expose] def v2LitStringOfListDecl : LkDecl :=
  let eList0Ch := LkExpr.app (.const (lkStrName1 "List") [.zero]) (.const (lkStrName1 "Char") [])
  .defnDecl
    { toConstantVal :=
        { name := lkStrName2 "String" "ofList", levelParams := []
        , type := .forallE (lkStrName1 "a") eList0Ch (.const (lkStrName1 "String") []) .default }
    , value := .lam (lkStrName1 "a") eList0Ch
        (.app (.const (lkStrName2 "String" "mk") []) (.const (lkStrName2 "Nat" "zero") [])) .default
    , hints := .regularHint 1#32, safety := .safeDef, all := [] }

/-- Exact 4-index Prop inductive `NativeBinWp` with constructor `NativeBinWp.mk_bv_unsat` at
`"bv_solve_bytes_buf"`, `kissatUnsatProgNat`, `kissatFuelNat`, and `kissatWorkCap8K = 8192`. -/
@[expose] def v2LitNativeBinWpDecl : LkDecl :=
  let eStr := LkExpr.const (lkStrName1 "String") []
  let eBA := LkExpr.const (lkStrName1 "ByteArray") []
  let eU64 := LkExpr.const (lkStrName1 "UInt64") []
  .inductDecl [] 0
    [{ name := lkStrName1 "NativeBinWp"
     , type := .forallE (lkStrName1 "sym") eStr (.forallE (lkStrName1 "b0") eBA
         (.forallE (lkStrName1 "b1") eBA (.forallE (lkStrName1 "w") eU64 (.sort .zero) .default)
           .default) .default) .default
     , ctors := [{ name := lkStrName2 "NativeBinWp" "mk_bv_unsat"
                 , type := kwPinWpCtorType kissatWorkCap8K }] }] false

/-- Exact `evalNativeBinRc` definition (`stubRet = 20`, `hints = 2`, matching `kwPinSpecs`). -/
@[expose] def v2LitEvalNativeBinRcDecl : LkDecl :=
  .defnDecl
    { toConstantVal := { name := lkStrName1 "evalNativeBinRc", levelParams := []
                       , type := kwPinEvalNbType }
    , value := kwPinEvalNbVal 20, hints := .regularHint 2#32, safety := .safeDef, all := [] }

/-- Exact `bvSolveRc` definition (`"bv_solve_bytes_buf"`, `hints = 3`, matching `kwPinSpecs`). -/
@[expose] def v2LitBvSolveRcDecl : LkDecl :=
  let eBA := LkExpr.const (lkStrName1 "ByteArray") []
  let eU64 := LkExpr.const (lkStrName1 "UInt64") []
  let eSym := LkExpr.lit (.strVal "bv_solve_bytes_buf".toUTF8.data.toList)
  let eWp3 := LkExpr.app (.app (.app (.app (.const (lkStrName1 "NativeBinWp") []) eSym)
    (.bvar 2)) (.bvar 1)) (.bvar 0)
  let eEvBody := LkExpr.app (.app (.app (.app (.app (.const (lkStrName1 "evalNativeBinRc") [])
    eSym) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)
  .defnDecl
    { toConstantVal :=
        { name := lkStrName1 "bvSolveRc", levelParams := []
        , type := .forallE (lkStrName1 "b0") eBA (.forallE (lkStrName1 "b1") eBA
            (.forallE (lkStrName1 "w") eU64 (.forallE (lkStrName1 "h") eWp3 eU64 .default)
              .default) .default) .default }
    , value := .lam (lkStrName1 "b0") eBA (.lam (lkStrName1 "b1") eBA
        (.lam (lkStrName1 "w") eU64 (.lam (lkStrName1 "h") eWp3 eEvBody .default)
          .default) .default) .default
    , hints := .regularHint 3#32, safety := .safeDef, all := [] }

/-- Concrete theorem `kissat_unsat_ok : Eq.{1} UInt64 (evalNativeBinRc "bv_solve_bytes_buf"
(ByteArray.mk kissatUnsatProgNat) (ByteArray.mk kissatFuelNat) 8192 NativeBinWp.mk_bv_unsat) 20 :=
Eq.refl.{1} UInt64 20`. -/
@[expose] def v2LitKissatUnsatOkDecl : LkDecl :=
  let eU64 := LkExpr.const (lkStrName1 "UInt64") []
  let eSym := LkExpr.lit (.strVal "bv_solve_bytes_buf".toUTF8.data.toList)
  let eB0 := LkExpr.app (.const (lkStrName2 "ByteArray" "mk") [])
    (.lit (.natVal kissatUnsatProgNat))
  let eB1 := LkExpr.app (.const (lkStrName2 "ByteArray" "mk") []) (.lit (.natVal kissatFuelNat))
  let eWc := LkExpr.lit (.natVal kissatWorkCap8K)
  let eWp := LkExpr.const (lkStrName2 "NativeBinWp" "mk_bv_unsat") []
  let eCall := LkExpr.app (.app (.app (.app (.app (.const (lkStrName1 "evalNativeBinRc") [])
    eSym) eB0) eB1) eWc) eWp
  let e20 := LkExpr.lit (.natVal 20)
  .thmDecl
    { toConstantVal :=
        { name := lkStrName1 "kissat_unsat_ok", levelParams := []
        , type := .app (.app (.app (.const (lkStrName1 "Eq") [.succ .zero]) eU64) eCall) e20 }
    , value := .app (.app (.const (lkStrName2 "Eq" "refl") [.succ .zero]) eU64) e20
    , all := [] }

/-- Post-inductive `.natVal` literal def `def litNatDef : UInt64 := 42`. -/
@[expose] def v2LitNatDefDecl : LkDecl :=
  .defnDecl
    { toConstantVal := { name := lkStrName1 "litNatDef", levelParams := []
                       , type := .const (lkStrName1 "UInt64") [] }
    , value := .lit (.natVal 42), hints := .regularHint 2#32, safety := .safeDef, all := [] }

/-- Post-inductive `.strVal` literal def `def litStrDef : String := "ok"`. -/
@[expose] def v2LitStrDefDecl : LkDecl :=
  .defnDecl
    { toConstantVal := { name := lkStrName1 "litStrDef", levelParams := []
                       , type := .const (lkStrName1 "String") [] }
    , value := .lit (.strVal "ok".toUTF8.data.toList)
    , hints := .regularHint 2#32, safety := .safeDef, all := [] }

/-- Post-inductive literal theorem `thm litReflThm : Eq.{1} UInt64 litNatDef 42 := Eq.refl.{1}
UInt64 42`. -/
@[expose] def v2LitReflThmDecl : LkDecl :=
  let eU64 := LkExpr.const (lkStrName1 "UInt64") []
  let e42 := LkExpr.lit (.natVal 42)
  .thmDecl
    { toConstantVal :=
        { name := lkStrName1 "litReflThm", levelParams := []
        , type := .app (.app (.app (.const (lkStrName1 "Eq") [.succ .zero]) eU64)
            (.const (lkStrName1 "litNatDef") [])) e42 }
    , value := .app (.app (.const (lkStrName2 "Eq" "refl") [.succ .zero]) eU64) e42
    , all := [] }

/-- Complete 15-declaration `bs_kissat_strlit_prelude` list matching
`UnivV2LiveKissatToCicWitEnv.lkenvKissatStrLit` & `kwPinSpecs kissatWorkCap8K 20`. -/
@[expose] def v2LitKissatFullPreludeDecls : List LkDecl :=
  [ v2All5ZeroHypFalseDecl, v2MiqNatDecl, v2MiqStringDecl, v2PiUInt64Decl,
    v2MiqByteArrayDecl, v2MiqEqDecl, v2LitCharDecl, v2LitCharOfNatDecl,
    v2LitListDecl, v2LitListNilDecl, v2LitListConsDecl, v2LitStringOfListDecl,
    v2LitNativeBinWpDecl, v2LitEvalNativeBinRcDecl, v2LitBvSolveRcDecl ]

/-- Extended 32-entry name table for `v2LitKissatFullPrelude*` streams (indices `0..25` identical
to `kwBaseNames "mk_bv_unsat" "kissat_unsat_ok"`). -/
@[expose] def v2LitKissatNames : List SfNameEnc :=
  kwBaseNames "mk_bv_unsat" "kissat_unsat_ok" ++
    [ .str 0 "Char", .str 26 "ofNat", .str 0 "List", .str 28 "nil", .str 28 "cons"
    , .str 5 "ofList" ]

/-- Extended 4-entry level table (`0`, `1`, `u`, `u + 1`). -/
@[expose] def v2LitKissatLevels : List SfLevelEnc :=
  kwBaseLevels ++ [.succ 2]

/-- Extended 111-entry expression table (indices `0..83` identical to `kwBaseExprs`). -/
@[expose] def v2LitKissatExprs : List KwExprEnc :=
  kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20 20 ++
    [ .base (.const 26 []), .base (.forallE 17 2 84), .base (.lam 17 2 10)
    , .base (.sort 3), .base (.forallE 25 87 87), .base (.forallE 17 10 11)
    , .base (.lam 25 87 89), .base (.const 28 [2]), .base (.app 91 10)
    , .base (.forallE 25 87 92), .base (.lam 17 10 10), .base (.lam 25 87 94)
    , .base (.app 91 11), .base (.app 91 12), .base (.forallE 18 96 97)
    , .base (.forallE 17 10 98), .base (.forallE 25 87 99), .base (.lam 18 96 10)
    , .base (.lam 17 10 101), .base (.lam 25 87 102), .base (.const 28 [0])
    , .base (.app 104 84), .base (.forallE 17 105 4), .base (.const 3 [])
    , .base (.const 6 []), .base (.app 108 107), .base (.lam 17 105 109) ]

/-- 15-declaration table encoding `v2LitKissatFullPreludeDecls`. -/
@[expose] def v2LitKissatFullPreludeDeclEncs : List SfDeclEnc :=
  [ .inductDecl [] 0 0 [(1, 0, [])]
  , .inductDecl [] 0 0 [(2, 1, [(3, 2), (4, 3)])]
  , .inductDecl [] 0 0 [(5, 1, [(6, 5)])]
  , .defnDecl 7 [] 1 2 2 1 1
  , .inductDecl [] 0 0 [(8, 1, [(9, 8)])]
  , .inductDecl [24] 2 0 [(10, 17, [(11, 23)])]
  , .defnDecl 26 [] 1 2 2 1 1
  , .defnDecl 27 [] 85 86 2 1 1
  , .defnDecl 28 [24] 88 90 2 1 1
  , .defnDecl 29 [24] 93 95 2 1 1
  , .defnDecl 30 [24] 100 103 2 1 1
  , .defnDecl 31 [] 106 110 2 1 1
  , .inductDecl [] 0 0 [(12, 27, [(13, 38)])]
  , .defnDecl 14 [] 47 53 2 2 1
  , .defnDecl 15 [] 60 70 2 3 1 ]

/-- Helper encoding a `KwExprEnc` `.lksf` stream supporting optional `.quotDecl` entries (`none`
encodes `.quotDecl` tag `4`). -/
@[expose] def v2LitEncStreamOpt (names : List SfNameEnc) (lvls : List SfLevelEnc)
    (exprs : List KwExprEnc) (decls : List (Option SfDeclEnc)) : List UInt8 :=
  sfPu32 lkSfMagic ++ sfPu32 names.length ++ sfPu32 lvls.length ++
    sfPu32 exprs.length ++ sfPu32 decls.length ++
    names.flatMap sfEncName ++ lvls.flatMap sfEncLevel ++ exprs.flatMap kwEncExpr ++
    decls.flatMap fun od => match od with | none => sfPu8 4 | some d => sfEncDecl d

/-- Concrete `.lksf` bytes: `[False, Nat, String, UInt64 := Nat, Char, Char.ofNat, List.{u},
List.nil.{u}, List.cons.{u}, String.ofList, Eq.{u}, litNatDef, litStrDef, litReflThm]` (exercises
`.lit (.natVal 42)` and `.lit (.strVal "ok")` in post-inductive defs/thms!). -/
@[expose] def v2LitNatStrLksfBytes : List UInt8 :=
  v2LitEncStreamOpt
    [.anon, .str 0 "False", .str 0 "Nat", .str 2 "zero", .str 2 "succ", .str 0 "a",
     .str 0 "String", .str 6 "mk", .str 0 "UInt64",
     .str 0 "Char", .str 9 "ofNat", .str 0 "List", .str 11 "nil", .str 11 "cons",
     .str 6 "ofList", .str 0 "Eq", .str 15 "refl", .str 0 "u", .str 0 "α", .str 0 "b",
     .str 0 "litNatDef", .str 0 "litStrDef", .str 0 "litReflThm"]
    [.zero, .succ 0, .param 17, .succ 2]
    [.base (.sort 0), .base (.sort 1), .base (.const 2 []), .base (.forallE 5 2 2),
     .base (.const 6 []), .base (.forallE 5 2 4), .base (.const 8 []),
     .base (.const 9 []), .base (.forallE 5 2 7), .base (.bvar 0), .base (.lam 5 2 9),
     .base (.sort 3), .base (.forallE 18 11 11), .base (.bvar 1), .base (.forallE 5 9 13),
     .base (.lam 18 11 14), .base (.const 11 [2]), .base (.app 16 9),
     .base (.forallE 18 11 17), .base (.lam 5 9 9), .base (.lam 18 11 19),
     .base (.bvar 2), .base (.app 16 13), .base (.app 16 21), .base (.forallE 19 22 23),
     .base (.forallE 5 9 24), .base (.forallE 18 11 25), .base (.lam 19 22 9),
     .base (.lam 5 9 27), .base (.lam 18 11 28), .base (.const 11 [0]), .base (.app 30 7),
     .base (.forallE 5 31 4), .base (.const 3 []), .base (.const 7 []), .base (.app 34 33),
     .base (.lam 5 31 35), .base (.sort 2), .base (.forallE 19 13 0), .base (.forallE 5 9 38),
     .base (.forallE 18 37 39), .base (.const 15 [2]), .base (.app 41 13), .base (.app 42 9),
     .base (.app 43 9), .base (.forallE 5 9 44), .base (.forallE 18 37 45),
     .base (.litNat 42), .litStr "ok", .base (.const 20 []),
     .base (.const 15 [1]), .base (.app 50 6), .base (.app 51 49), .base (.app 52 47),
     .base (.const 16 [1]), .base (.app 54 6), .base (.app 55 47)]
    [some (.inductDecl [] 0 0 [(1, 0, [])]),
     some (.inductDecl [] 0 0 [(2, 1, [(3, 2), (4, 3)])]),
     some (.inductDecl [] 0 0 [(6, 1, [(7, 5)])]),
     some (.defnDecl 8 [] 1 2 2 1 1),
     some (.defnDecl 9 [] 1 2 2 1 1),
     some (.defnDecl 10 [] 8 10 2 1 1),
     some (.defnDecl 11 [17] 12 15 2 1 1),
     some (.defnDecl 12 [17] 18 20 2 1 1),
     some (.defnDecl 13 [17] 26 29 2 1 1),
     some (.defnDecl 14 [] 32 36 2 1 1),
     some (.inductDecl [17] 2 0 [(15, 40, [(16, 46)])]),
     some (.defnDecl 20 [] 6 47 2 2 1),
     some (.defnDecl 21 [] 4 48 2 2 1),
     some (.thmDecl 22 [] 53 56)]

/-- **COMPLETE 15-declaration `bs_kissat_strlit_prelude` `.lksf` byte stream** (declaring `False`,
`Nat`, `String`, `UInt64 := Nat`, `ByteArray`, `Eq.{u}`, `Char`, `Char.ofNat`, `List.{u}`,
`List.nil.{u}`, `List.cons.{u}`, `String.ofList`, `NativeBinWp` [with `NativeBinWp.mk_bv_unsat`
at `"bv_solve_bytes_buf"`, `kissatUnsatProgNat`, `kissatFuelNat`, `8192`], `evalNativeBinRc`
[with `20`], and `bvSolveRc` [with `"bv_solve_bytes_buf"`]!). -/
@[expose] def v2LitKissatFullPreludeLksfBytes : List UInt8 :=
  kwEncLksfStream v2LitKissatNames v2LitKissatLevels v2LitKissatExprs
    v2LitKissatFullPreludeDeclEncs

/-- **COMPLETE 15-declaration `bs_kissat_strlit_prelude` + accepted `.quotDecl`** (`16` decls). -/
@[expose] def v2LitKissatFullPreludeQuotLksfBytes : List UInt8 :=
  v2LitEncStreamOpt v2LitKissatNames v2LitKissatLevels v2LitKissatExprs
    (v2LitKissatFullPreludeDeclEncs.map some ++ [none])

/-- **COMPLETE 15-declaration `bs_kissat_strlit_prelude` + `kissat_unsat_ok`** (`16` decls). -/
@[expose] def v2LitKissatFull16LksfBytes : List UInt8 :=
  kwEncLksfStream v2LitKissatNames v2LitKissatLevels v2LitKissatExprs
    (v2LitKissatFullPreludeDeclEncs ++ [SfDeclEnc.thmDecl 16 [] 80 83])

end

/-! ## 4. Symbolic Decode, No-Tag-13, & Domain Membership Proofs (ZERO big-`Nat` Reduction!) -/

private theorem pld_bind_opt {α β : Type} (o : Option α) (f : α → Option β) :
    o.bind f = match o with | none => none | some a => f a := by cases o <;> rfl

private theorem pld_u32_eq (bs : List UInt8) :
    UnivDecodeSpec.sfDecU32 bs = ConcreteWitnesses.sfDecU32 bs := by
  cases bs with | nil => rfl | cons b0 r0 =>
  cases r0 with | nil => rfl | cons b1 r1 =>
  cases r1 with | nil => rfl | cons b2 r2 =>
  cases r2 with | nil => rfl | cons b3 r3 => rfl

private theorem pld_u64_eq (bs : List UInt8) :
    UnivDecodeSpec.sfDecU64 bs = ConcreteWitnesses.sfDecU64 bs := by
  cases bs with | nil => rfl | cons b0 r0 =>
  cases r0 with | nil => rfl | cons b1 r1 =>
  cases r1 with | nil => rfl | cons b2 r2 =>
  cases r2 with | nil => rfl | cons b3 r3 =>
  cases r3 with | nil => rfl | cons b4 r4 =>
  cases r4 with | nil => rfl | cons b5 r5 =>
  cases r5 with | nil => rfl | cons b6 r6 =>
  cases r6 with | nil => rfl | cons b7 r7 => rfl

private theorem pld_bytes_eq (n : Nat) (bs : List UInt8) :
    UnivDecodeSpec.sfDecBytesExact n bs = ConcreteWitnesses.sfDecBytesExact n bs := by
  induction n generalizing bs with
  | zero => rfl
  | succ k ih =>
    cases bs with
    | nil => rfl
    | cons b r =>
      unfold UnivDecodeSpec.sfDecBytesExact ConcreteWitnesses.sfDecBytesExact
      rw [ih r]

private theorem pld_idxListAux_eq {α : Type} (tbl : Array α) :
    ∀ (k : Nat) (bs : List UInt8),
      UnivDecodeSpec.sfDecIdxListAux tbl k bs = ConcreteWitnesses.sfDecIdxListAux tbl k bs
  | 0, _ => rfl
  | k + 1, bs => by
    unfold UnivDecodeSpec.sfDecIdxListAux ConcreteWitnesses.sfDecIdxListAux
    simp only [Bind.bind, Option.bind, pld_u32_eq]
    cases ConcreteWitnesses.sfDecU32 bs with
    | none => rfl
    | some p1 =>
      dsimp only
      cases tbl[p1.1]? with
      | none => rfl
      | some _ =>
        dsimp only; rw [pld_idxListAux_eq tbl k p1.2]
        cases ConcreteWitnesses.sfDecIdxListAux tbl k p1.2 <;> rfl

private theorem pld_idxList_eq {α : Type} (tbl : Array α) (bs : List UInt8) :
    UnivDecodeSpec.sfDecIdxList tbl bs = ConcreteWitnesses.sfDecIdxList tbl bs := by
  unfold UnivDecodeSpec.sfDecIdxList ConcreteWitnesses.sfDecIdxList sfMaxListLen
  simp only [Bind.bind, Option.bind, pld_u32_eq]
  cases ConcreteWitnesses.sfDecU32 bs with
  | none => rfl
  | some p1 =>
    dsimp only; split
    · rfl
    · exact pld_idxListAux_eq tbl p1.1 p1.2

private theorem pld_limbs_eq : ∀ (k : Nat) (bs : List UInt8),
    UnivDecodeSpec.sfDecLimbsAux k bs = ConcreteWitnesses.sfDecLimbsAux k bs
  | 0, _ => rfl
  | k + 1, bs => by
    unfold UnivDecodeSpec.sfDecLimbsAux ConcreteWitnesses.sfDecLimbsAux
    simp only [Bind.bind, Option.bind, pld_u64_eq]
    cases ConcreteWitnesses.sfDecU64 bs with
    | none => rfl
    | some p1 =>
      dsimp only; rw [pld_limbs_eq k p1.2]
      cases ConcreteWitnesses.sfDecLimbsAux k p1.2 <;> rfl

private theorem pld_decBytes_append : ∀ (xs r : List UInt8),
    ConcreteWitnesses.sfDecBytesExact xs.length (xs ++ r) = some (xs, r)
  | [], _ => rfl
  | a :: xs, r => by
    rw [List.length_cons, List.cons_append]
    unfold ConcreteWitnesses.sfDecBytesExact
    rw [pld_decBytes_append xs r]; rfl

private theorem pld_encodeBytes_lt {bs : List UInt8} (hle : bs.length ≤ 510) :
    encodeBytes bs < (2 ^ 64) ^ 64 := by
  unfold encodeBytes
  have hlt := littleEndian_lt bs
  have h1 : littleEndian bs + 2 ^ (8 * bs.length) < 2 ^ (8 * bs.length + 1) := by
    rw [Nat.pow_succ]; omega
  have hmul : ∀ a b : Nat, 8 * bs.length + 1 < a * b →
      2 ^ (8 * bs.length + 1) < (2 ^ a) ^ b := fun a b hab => by
    rw [← Nat.pow_mul]; exact Nat.pow_lt_pow_right (by decide) hab
  exact Nat.lt_trans h1 (hmul 64 64 (by omega))

private theorem pld_kissatExprs_ok : v2LitKissatExprs.all kwExprEncOkB = true := by
  unfold v2LitKissatExprs; rw [List.all_append, Bool.and_eq_true]
  refine ⟨?_, by decide⟩
  have hU : kissatUnsatProgBytes.length ≤ 510 := by rw [kissatUnsatProgBytes_length]; decide
  have hB0 : kissatUnsatProgNat < (2 ^ 64) ^ 64 := pld_encodeBytes_lt hU
  have hB1 : kissatFuelNat < (2 ^ 64) ^ 64 := pld_encodeBytes_lt (by decide)
  generalize kissatUnsatProgNat = pN at hB0 ⊢
  generalize kissatFuelNat = fN at hB1 ⊢
  simp only [kwBaseExprs, List.all_cons, List.all_nil, kwExprEncOkB, sfExprEncOkB,
    Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, hB0, by decide, hB1,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

private theorem pld_kissatExprs_bv :
    ∀ e ∈ v2LitKissatExprs, match e with
      | .base (.bvar k) => k < lkExprMaxBvr
      | .base (.const _ uis) => uis.length ≤ 256
      | _ => True := by
  intro e he
  unfold v2LitKissatExprs at he
  rcases List.mem_append.mp he with h1 | h2
  · generalize kissatUnsatProgNat = pN at h1
    generalize kissatFuelNat = fN at h1
    simp only [kwBaseExprs, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try trivial) <;> decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try trivial) <;> decide

private theorem pld_kissatExprs_len : (v2LitKissatExprs.flatMap kwEncExpr).length ≤ 60000 := by
  have hLimbLen : ∀ xs : List Nat, (xs.flatMap sfPu64).length = 8 * xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons _ tl ih => simp [sfPu64, sfPu32, ih]; omega
  have hOne : ∀ e : KwExprEnc,
      (match e with
       | .base (.litNatBig _) => true
       | .litStr s => decide (s.toUTF8.data.toList.length ≤ 64)
       | _ => decide ((kwEncExpr e).length ≤ 64)) = true →
      (kwEncExpr e).length ≤ 520 := by
    intro e he; cases e with
    | litStr s =>
      have hlt : s.toUTF8.data.toList.length ≤ 64 := of_decide_eq_true he
      simp only [kwEncExpr, sfPu8, sfPstr, sfPu32, List.length_append, List.length_cons,
        List.length_nil]; omega
    | base b =>
      cases b with
      | litNatBig n =>
        have hL := sfNatLimbsAux_length_le 64 n
        simp only [kwEncExpr, sfEncExpr, sfPu8, sfPu32, List.length_append, List.length_cons,
          List.length_nil, hLimbLen]; omega
      | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | litNat _ =>
        have hlt : (kwEncExpr _).length ≤ 64 := of_decide_eq_true he; omega
  have hFlat : ∀ xs : List KwExprEnc,
      (xs.all fun e => match e with
        | .base (.litNatBig _) => true
        | .litStr s => decide (s.toUTF8.data.toList.length ≤ 64)
        | _ => decide ((kwEncExpr e).length ≤ 64)) = true →
      (xs.flatMap kwEncExpr).length ≤ 520 * xs.length := by
    intro xs; induction xs with
    | nil => intro _; exact Nat.le_refl 0
    | cons a as ih =>
      intro h; simp only [List.all_cons, Bool.and_eq_true] at h
      have h1 := hOne a h.1; have h2 := ih h.2
      simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
  have hAll : v2LitKissatExprs.all (fun e => match e with
        | .base (.litNatBig _) => true
        | .litStr s => decide (s.toUTF8.data.toList.length ≤ 64)
        | _ => decide ((kwEncExpr e).length ≤ 64)) = true := by
    unfold v2LitKissatExprs kwBaseExprs
    generalize kissatUnsatProgNat = pN
    generalize kissatFuelNat = fN
    t_kernel_rfl
  have hL111 : v2LitKissatExprs.length = 111 := by simp [v2LitKissatExprs, kwBaseExprs]
  have hF := hFlat _ hAll; rw [hL111] at hF; omega

private theorem pld_limbsToNat_eq :
    ∀ xs, UnivDecodeSpec.sfLimbsToNat xs = ConcreteWitnesses.sfLimbsToNat xs
  | [] => rfl
  | w :: ws => by simp [UnivDecodeSpec.sfLimbsToNat, ConcreteWitnesses.sfLimbsToNat,
      pld_limbsToNat_eq ws]

private theorem pld_exprs_of_kwEnc (ns : Array LkName) (ls : Array LkLevel) :
    ∀ (es : List KwExprEnc) (acc : Array LkExpr) (r : List UInt8),
      es.all kwExprEncOkB = true →
      (∀ e ∈ es, match e with
        | .base (.bvar k) => k < lkExprMaxBvr
        | .base (.const _ uis) => uis.length ≤ 256
        | _ => True) →
      sfDecodeExprsPure ns ls es.length acc (es.flatMap kwEncExpr ++ r) =
        (kwEvalExprsAux ns ls es acc).map (fun out => (out, r))
  | [], _, _, _, _ => rfl
  | e :: rest, acc, r, hOk, hBv => by
    simp only [List.all_cons, Bool.and_eq_true] at hOk
    have hBv1 := hBv e List.mem_cons_self
    have hBvR := fun x hx => hBv x (List.mem_cons_of_mem _ hx)
    have hIH := fun acc' => pld_exprs_of_kwEnc ns ls rest acc' r hOk.2 hBvR
    have hStep : ∀ (ex : LkExpr),
        sfDecodeExprPure ns ls acc (kwEncExpr e ++ (rest.flatMap kwEncExpr ++ r)) =
          some (ex, rest.flatMap kwEncExpr ++ r) →
        kwEvalExprsAux ns ls (e :: rest) acc = kwEvalExprsAux ns ls rest (acc.push ex) →
        sfDecodeExprsPure ns ls (e :: rest).length acc ((e :: rest).flatMap kwEncExpr ++ r) =
          (kwEvalExprsAux ns ls (e :: rest) acc).map (fun out => (out, r)) := by
      intro ex hDec1 hEval1
      rw [List.length_cons, List.flatMap_cons, List.append_assoc]
      unfold sfDecodeExprsPure; rw [pld_bind_opt, hDec1, hEval1]; exact hIH (acc.push ex)
    cases e with
    | litStr s =>
      have hlen : s.toUTF8.data.toList.length < 2 ^ 32 := by
        have h1 : s.toUTF8.data.toList.length ≤ 65536 := of_decide_eq_true hOk.1; omega
      have hMax : ¬ (s.toUTF8.data.toList.length > sfMaxStrLen) := by
        have h1 : s.toUTF8.data.toList.length ≤ 65536 := of_decide_eq_true hOk.1
        unfold sfMaxStrLen; omega
      refine hStep (.lit (.strVal s.toUTF8.data.toList)) ?_ rfl
      unfold sfDecodeExprPure kwEncExpr sfPu8 sfPstr UnivDecodeSpec.sfDecU8
        UnivDecodeSpec.sfDecString
      simp only [List.cons_append, List.nil_append, List.append_assoc, pld_bind_opt, pld_u32_eq,
        pld_bytes_eq, show (UInt8.ofNat 10).toNat = 10 from rfl, beq_iff_eq,
        show ¬ ((10 : Nat) = 0) by decide, show ¬ ((10 : Nat) = 3) by decide,
        show ¬ ((10 : Nat) = 4) by decide, show ¬ ((10 : Nat) = 5) by decide,
        show ¬ ((10 : Nat) = 6) by decide, show ¬ ((10 : Nat) = 8) by decide,
        show ¬ ((10 : Nat) = 9) by decide, ↓reduceIte, sfDecU32_pu32 _ hlen, hMax,
        pld_decBytes_append]
      rfl
    | base b =>
      have hbOk := hOk.1
      cases b with
      | bvar k =>
        have hk : k < 2 ^ 64 := by simp [kwExprEncOkB, sfExprEncOkB] at hbOk; exact hbOk
        have hkM : k < lkExprMaxBvr := hBv1
        refine hStep (.bvar k) ?_ (by simp [kwEvalExprsAux, sfEvalExprsAux])
        unfold sfDecodeExprPure kwEncExpr sfEncExpr sfPu8 UnivDecodeSpec.sfDecU8
        simp only [List.cons_append, List.nil_append, pld_bind_opt, pld_u64_eq,
          show (UInt8.ofNat 0).toNat = 0 from rfl, beq_self_eq_true, ↓reduceIte,
          sfDecU64_pu64 k hk, hkM]
      | sort u =>
        have hu : u < 2 ^ 32 := by simpa [kwExprEncOkB, sfExprEncOkB] using hbOk
        rw [List.length_cons, List.flatMap_cons, List.append_assoc]
        unfold sfDecodeExprsPure sfDecodeExprPure kwEncExpr sfEncExpr sfPu8 UnivDecodeSpec.sfDecU8
          kwEvalExprsAux sfEvalExprsAux
        simp only [List.cons_append, List.nil_append, pld_bind_opt, pld_u32_eq,
          show (UInt8.ofNat 3).toNat = 3 from rfl, beq_iff_eq, show ¬ ((3 : Nat) = 0) by decide,
          ↓reduceIte, sfDecU32_pu32 u hu]
        cases ls[u]? with
        | none => rfl
        | some lv => exact hIH (acc.push (.sort lv))
      | const ni uis =>
        have h1 : ni < 2 ^ 32 ∧ uis.length < 2 ^ 32 ∧ ∀ u ∈ uis, u < 2 ^ 32 := by
          simp only [kwExprEncOkB, sfExprEncOkB, Bool.and_eq_true, List.all_eq_true,
            decide_eq_true_eq] at hbOk
          exact ⟨hbOk.1.1, hbOk.1.2, hbOk.2⟩
        have hLe256 : uis.length ≤ 256 := hBv1
        rw [List.length_cons, List.flatMap_cons, List.append_assoc]
        unfold sfDecodeExprsPure sfDecodeExprPure kwEncExpr sfEncExpr sfPu8
          UnivDecodeSpec.sfDecU8 kwEvalExprsAux sfEvalExprsAux
        simp only [List.cons_append, List.nil_append, List.append_assoc, pld_bind_opt, pld_u32_eq,
          pld_idxList_eq, show (UInt8.ofNat 4).toNat = 4 from rfl,
          show (4 == 0) = false from rfl, show (4 == 3) = false from rfl,
          show (4 == 4) = true from rfl, Bool.false_eq_true, ↓reduceIte,
          sfDecU32_pu32 ni h1.1]
        cases ns[ni]? with
        | none => rfl
        | some nm =>
          dsimp only
          rw [sfDecIdxList_pidxList ls uis h1.2.1 h1.2.2]
          simp only [sfEvalIdxList, show ¬ (uis.length > 256) by omega, ↓reduceIte]
          cases uis.mapM (fun i => ls[i]?) with
          | none => rfl
          | some lvs => dsimp only [Option.map_some]; exact hIH (acc.push (.const nm lvs))
      | app fi ai =>
        have h1 : fi < 2 ^ 32 ∧ ai < 2 ^ 32 := by simpa [kwExprEncOkB, sfExprEncOkB] using hbOk
        rw [List.length_cons, List.flatMap_cons, List.append_assoc]
        unfold sfDecodeExprsPure sfDecodeExprPure kwEncExpr sfEncExpr sfPu8 UnivDecodeSpec.sfDecU8
          kwEvalExprsAux sfEvalExprsAux
        simp only [List.cons_append, List.nil_append, List.append_assoc, pld_bind_opt, pld_u32_eq,
          show (UInt8.ofNat 5).toNat = 5 from rfl, show (5 == 0) = false from rfl,
          show (5 == 3) = false from rfl, show (5 == 4) = false from rfl,
          show (5 == 5) = true from rfl, Bool.false_eq_true, ↓reduceIte,
          sfDecU32_pu32 fi h1.1, sfDecU32_pu32 ai h1.2]
        cases acc[fi]? with
        | none => rfl
        | some fe =>
          cases acc[ai]? with
          | none => rfl
          | some ae => exact hIH (acc.push (.app fe ae))
      | lam ni ti bi binfo =>
        have h1 : ni < 2 ^ 32 ∧ ti < 2 ^ 32 ∧ bi < 2 ^ 32 := by
          simp only [kwExprEncOkB, sfExprEncOkB, decide_eq_true_eq] at hbOk
          exact ⟨hbOk.1, hbOk.2.1, hbOk.2.2⟩
        rw [List.length_cons, List.flatMap_cons, List.append_assoc]
        unfold sfDecodeExprsPure sfDecodeExprPure kwEncExpr sfEncExpr sfPu8 UnivDecodeSpec.sfDecU8
          kwEvalExprsAux sfEvalExprsAux
        simp only [List.cons_append, List.nil_append, List.append_assoc, pld_bind_opt, pld_u32_eq,
          show (UInt8.ofNat 6).toNat = 6 from rfl, show (6 == 0) = false from rfl,
          show (6 == 3) = false from rfl, show (6 == 4) = false from rfl,
          show (6 == 5) = false from rfl, show (6 == 6) = true from rfl, Bool.false_eq_true,
          ↓reduceIte, sfDecU32_pu32 ni h1.1, sfDecU32_pu32 ti h1.2.1, sfDecU32_pu32 bi h1.2.2]
        have hBiEq : UnivDecodeSpec.sfDecBinderInfo ((UInt8.ofNat (binfo % 256)).toNat % 4) =
            ConcreteWitnesses.sfDecBinderInfo (binfo % 4) := by
          have hMod : (UInt8.ofNat (binfo % 256)).toNat % 4 = binfo % 4 := by
            change (binfo % 256) % 256 % 4 = binfo % 4; omega
          rw [hMod]
          cases h4 : binfo % 4 with
          | zero => rfl
          | succ n1 =>
            cases n1 with
            | zero => rfl
            | succ n2 =>
              cases n2 with
              | zero => rfl
              | succ n3 => cases n3 with | zero => rfl | succ _ => omega
        rw [hBiEq]
        cases ns[ni]? with
        | none => rfl
        | some nm =>
          cases acc[ti]? with
          | none => rfl
          | some ty =>
            cases acc[bi]? with
            | none => rfl
            | some bd => exact hIH (acc.push (.lam nm ty bd
                (ConcreteWitnesses.sfDecBinderInfo (binfo % 4))))
      | forallE ni ti bi binfo =>
        have h1 : ni < 2 ^ 32 ∧ ti < 2 ^ 32 ∧ bi < 2 ^ 32 := by
          simp only [kwExprEncOkB, sfExprEncOkB, decide_eq_true_eq] at hbOk
          exact ⟨hbOk.1, hbOk.2.1, hbOk.2.2⟩
        rw [List.length_cons, List.flatMap_cons, List.append_assoc]
        unfold sfDecodeExprsPure sfDecodeExprPure kwEncExpr sfEncExpr sfPu8 UnivDecodeSpec.sfDecU8
          kwEvalExprsAux sfEvalExprsAux
        simp only [List.cons_append, List.nil_append, List.append_assoc, pld_bind_opt, pld_u32_eq,
          show (UInt8.ofNat 7).toNat = 7 from rfl, show (7 == 0) = false from rfl,
          show (7 == 3) = false from rfl, show (7 == 4) = false from rfl,
          show (7 == 5) = false from rfl, show (7 == 6) = false from rfl, Bool.false_eq_true,
          ↓reduceIte, sfDecU32_pu32 ni h1.1, sfDecU32_pu32 ti h1.2.1, sfDecU32_pu32 bi h1.2.2]
        have hBiEq : UnivDecodeSpec.sfDecBinderInfo ((UInt8.ofNat (binfo % 256)).toNat % 4) =
            ConcreteWitnesses.sfDecBinderInfo (binfo % 4) := by
          have hMod : (UInt8.ofNat (binfo % 256)).toNat % 4 = binfo % 4 := by
            change (binfo % 256) % 256 % 4 = binfo % 4; omega
          rw [hMod]
          cases h4 : binfo % 4 with
          | zero => rfl
          | succ n1 =>
            cases n1 with
            | zero => rfl
            | succ n2 =>
              cases n2 with
              | zero => rfl
              | succ n3 => cases n3 with | zero => rfl | succ _ => omega
        rw [hBiEq]
        cases ns[ni]? with
        | none => rfl
        | some nm =>
          cases acc[ti]? with
          | none => rfl
          | some ty =>
            cases acc[bi]? with
            | none => rfl
            | some bd => exact hIH (acc.push (.forallE nm ty bd
                (ConcreteWitnesses.sfDecBinderInfo (binfo % 4))))
      | litNat v =>
        have hv : v < 2 ^ 64 := by simpa [kwExprEncOkB, sfExprEncOkB] using hbOk
        refine hStep (.lit (.natVal v)) ?_ (by simp [kwEvalExprsAux, sfEvalExprsAux])
        unfold sfDecodeExprPure kwEncExpr sfEncExpr sfPu8 UnivDecodeSpec.sfDecU8
        simp only [List.cons_append, List.nil_append, pld_bind_opt, pld_u64_eq,
          show (UInt8.ofNat 9).toNat = 9 from rfl, show (9 == 0) = false from rfl,
          show (9 == 3) = false from rfl, show (9 == 4) = false from rfl,
          show (9 == 5) = false from rfl, show (9 == 6 || 9 == 7) = false from rfl,
          show (9 == 8) = false from rfl, show (9 == 9) = true from rfl,
          Bool.false_eq_true, ↓reduceIte, sfDecU64_pu64 v hv]
        rfl
      | litNatBig n =>
        have hn : n < (2 ^ 64) ^ 64 := by simpa [kwExprEncOkB, sfExprEncOkB] using hbOk
        have hlt : (sfNatLimbsAux 64 n).length < 2 ^ 32 :=
          Nat.lt_of_le_of_lt (sfNatLimbsAux_length_le 64 n) (by decide)
        have hge : ¬ ((sfNatLimbsAux 64 n).length > sfMaxLimbs) := by
          have := sfNatLimbsAux_length_le 64 n; unfold sfMaxLimbs; omega
        refine hStep (.lit (.natVal n)) ?_ (by simp [kwEvalExprsAux, sfEvalExprsAux])
        unfold sfDecodeExprPure kwEncExpr sfEncExpr sfPu8 UnivDecodeSpec.sfDecU8
        simp only [List.cons_append, List.nil_append, List.append_assoc, pld_bind_opt, pld_u32_eq,
          pld_limbs_eq, show (UInt8.ofNat 12).toNat = 12 from rfl, show (12 == 0) = false from rfl,
          show (12 == 3) = false from rfl, show (12 == 4) = false from rfl,
          show (12 == 5) = false from rfl, show (12 == 6 || 12 == 7) = false from rfl,
          show (12 == 8) = false from rfl, show (12 == 9) = false from rfl,
          show (12 == 10) = false from rfl, show (12 == 11) = false from rfl,
          show (12 == 12) = true from rfl, Bool.false_eq_true, ↓reduceIte,
          sfDecU32_pu32 _ hlt, hge, sfDecLimbsAux_flatMap _ (sfNatLimbsAux_lt 64 n),
          pld_limbsToNat_eq, sfLimbsToNat_sfNatLimbsAux 64 n hn, Option.map_some]

private theorem pld_names_of_enc :
    ∀ (names : List SfNameEnc) (acc : Array LkName) (r : List UInt8),
      names.all (fun nm => sfNameEncOkB nm && match nm with
        | .str _ s => decide (s.toUTF8.data.toList.length ≤ sfMaxStrLen)
        | _ => true) = true →
      sfDecodeNamesPure names.length acc (names.flatMap sfEncName ++ r) =
        (sfEvalNamesAux names acc).map (fun out => (out, r))
  | [], _, _, _ => rfl
  | nm :: rest, acc, r, hOk => by
    simp only [List.all_cons, Bool.and_eq_true] at hOk
    have hIH := fun acc' => pld_names_of_enc rest acc' r hOk.2
    rw [List.length_cons, List.flatMap_cons, List.append_assoc]
    unfold sfDecodeNamesPure sfDecodeNamePure sfEvalNamesAux
    cases nm with
    | anon =>
      unfold sfEncName sfPu8 UnivDecodeSpec.sfDecU8
      simp only [List.cons_append, List.nil_append, pld_bind_opt,
        show (UInt8.ofNat 0).toNat = 0 from rfl, beq_self_eq_true, ↓reduceIte]
      exact hIH (acc.push .anonymous)
    | str pre s =>
      simp only [sfNameEncOkB, decide_eq_true_eq] at hOk
      have hlen : s.toUTF8.data.toList.length < 2 ^ 32 := by
        have := hOk.1.2; unfold sfMaxStrLen at this; omega
      have hMax : ¬ (s.toUTF8.data.toList.length > sfMaxStrLen) := by omega
      have h65 : ¬ (s.toUTF8.data.toList.length > 65536) := by
        have := hOk.1.2; unfold sfMaxStrLen at this; omega
      unfold sfEncName sfPu8 sfPstr UnivDecodeSpec.sfDecU8 UnivDecodeSpec.sfDecString
      simp only [List.cons_append, List.nil_append, List.append_assoc, pld_bind_opt, pld_u32_eq,
        pld_bytes_eq, show (UInt8.ofNat 1).toNat = 1 from rfl, show (1 == 0) = false from rfl,
        show (1 == 1) = true from rfl, Bool.false_eq_true, ↓reduceIte, sfDecU32_pu32 pre hOk.1.1.1,
        sfDecU32_pu32 _ hlen, hMax, pld_decBytes_append, Option.map_some]
      cases acc[pre]? with
      | none => rfl
      | some p =>
        simp only [h65, ↓reduceIte]
        exact hIH (acc.push (.str p s.toUTF8.data.toList))
    | num pre v =>
      simp only [sfNameEncOkB, decide_eq_true_eq] at hOk
      unfold sfEncName sfPu8 UnivDecodeSpec.sfDecU8
      simp only [List.cons_append, List.nil_append, List.append_assoc, pld_bind_opt, pld_u32_eq,
        pld_u64_eq, show (UInt8.ofNat 2).toNat = 2 from rfl, beq_iff_eq,
        show ¬ ((2 : Nat) = 0) by decide, show ¬ ((2 : Nat) = 1) by decide, ↓reduceIte,
        sfDecU32_pu32 pre hOk.1.1.1, sfDecU64_pu64 v hOk.1.1.2]
      cases acc[pre]? with
      | none => rfl
      | some p => exact hIH (acc.push (.num p v))

private theorem pld_kissat_decode_prefix (decls : List (Option SfDeclEnc))
    (hDcLen : decls.length ≤ 65536) :
    sfDecodeFilePure
      (v2LitEncStreamOpt v2LitKissatNames v2LitKissatLevels v2LitKissatExprs decls) =
      (sfEvalNamesAux v2LitKissatNames #[]).bind fun ns =>
      (sfEvalLevelsAux ns v2LitKissatLevels #[]).bind fun ls =>
      (kwEvalExprsAux ns ls v2LitKissatExprs #[]).bind fun es =>
      (sfDecodeDeclsPure ns es decls.length
        (decls.flatMap fun od => match od with | none => sfPu8 4 | some d => sfEncDecl d)).bind
        fun (ds, rem) => if rem.isEmpty then some ds else none := by
  have hge20 : ¬ (v2LitEncStreamOpt v2LitKissatNames v2LitKissatLevels v2LitKissatExprs
      decls).length < 20 := by
    simp only [v2LitEncStreamOpt, sfPu32, List.length_append, List.length_cons, List.length_nil]
    omega
  unfold sfDecodeFilePure sfHdrSize sfMagic sfMaxTableItems
  rw [ite_eq_right hge20]
  unfold v2LitEncStreamOpt lkSfMagic
  have hNmLen : v2LitKissatNames.length = 32 := rfl
  have hLvLen : v2LitKissatLevels.length = 4 := rfl
  have hExLen : v2LitKissatExprs.length = 111 := by simp [v2LitKissatExprs, kwBaseExprs]
  rw [hNmLen, hLvLen, hExLen]
  simp only [List.append_assoc, pld_bind_opt, pld_u32_eq,
    sfDecU32_pu32 0x46534B4C (by decide), sfDecU32_pu32 32 (by decide),
    sfDecU32_pu32 4 (by decide), sfDecU32_pu32 111 (by decide),
    sfDecU32_pu32 decls.length (by omega)]
  have hG : (0x46534B4C != 0x46534B4C || 32 > 65536 || 4 > 65536 || 111 > 65536 ||
      decls.length > 65536) = false := by
    simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_false_iff,
      decide_eq_false_iff_not]; omega
  rw [hG]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← hNmLen, pld_names_of_enc v2LitKissatNames #[] _ (by decide)]
  cases hns : sfEvalNamesAux v2LitKissatNames #[] with
  | none => rfl
  | some ns =>
    dsimp only [Option.map_some]
    have hLvOfEnc : ∀ (lvls : List SfLevelEnc) (acc : Array LkLevel) (tail : List UInt8),
        lvls.all sfLevelEncOkB = true →
        (∀ i (hi : i < acc.size), (acc[i]'hi).structDepth ≤ acc.size) →
        acc.size + lvls.length ≤ lkLevelMaxDepth →
        sfDecodeLevelsPure ns lvls.length acc (lvls.flatMap sfEncLevel ++ tail) =
          (sfEvalLevelsAux ns lvls acc).map (fun out => (out, tail)) := by
      intro lvls; induction lvls with
      | nil => intro _ _ _ _ _; rfl
      | cons lv rest ih =>
        intro acc tail hOk hDep hLim; simp only [List.all_cons, Bool.and_eq_true] at hOk
        rw [List.length_cons, List.flatMap_cons, List.append_assoc]
        unfold sfDecodeLevelsPure sfDecodeLevelPure sfEvalLevelsAux
        cases lv with
        | zero =>
          unfold sfEncLevel sfPu8 UnivDecodeSpec.sfDecU8
          simp only [List.cons_append, List.nil_append, pld_bind_opt,
            show (UInt8.ofNat 0).toNat = 0 from rfl, beq_self_eq_true, ↓reduceIte]
          exact ih (acc.push .zero) tail hOk.2 (fun i hi => by
            rw [Array.size_push] at hi ⊢; rw [Array.getElem_push]
            split; · exact Nat.le_trans (hDep i ‹_›) (Nat.le_succ _)
            · simp [LkLevel.structDepth]) (by rw [Array.size_push]; simp at hLim; omega)
        | succ u =>
          have hu : u < 2 ^ 32 := by simpa [sfLevelEncOkB] using hOk.1
          unfold sfEncLevel sfPu8 UnivDecodeSpec.sfDecU8
          simp only [List.cons_append, List.nil_append, pld_bind_opt, pld_u32_eq,
            show (UInt8.ofNat 1).toNat = 1 from rfl, show (1 == 0) = false from rfl,
            show (1 == 1) = true from rfl, Bool.false_eq_true, ↓reduceIte, sfDecU32_pu32 u hu]
          cases hlu : acc[u]? with
          | none => rfl
          | some l =>
            have hlt : u < acc.size := (Array.getElem?_eq_some_iff.mp hlu).1
            have hdl : l.structDepth ≤ acc.size := by
              rw [Array.getElem?_eq_getElem hlt] at hlu; injection hlu with hE
              rw [← hE]; exact hDep u hlt
            have hNotGt : ¬ (l.structDepth + 1 > lkLevelMaxDepth) := by simp at hLim; omega
            dsimp only; rw [ite_eq_right hNotGt]
            exact ih (acc.push (.succ l)) tail hOk.2 (fun i hi => by
              rw [Array.size_push] at hi ⊢; rw [Array.getElem_push]
              split; · exact Nat.le_trans (hDep i ‹_›) (Nat.le_succ _)
              · simp [LkLevel.structDepth]; omega) (by rw [Array.size_push]; simp at hLim; omega)
        | param ni =>
          have hni : ni < 2 ^ 32 := by simpa [sfLevelEncOkB] using hOk.1
          unfold sfEncLevel sfPu8 UnivDecodeSpec.sfDecU8
          simp only [List.cons_append, List.nil_append, pld_bind_opt, pld_u32_eq,
            show (UInt8.ofNat 4).toNat = 4 from rfl, show (4 == 0) = false from rfl,
            show (4 == 1) = false from rfl, show (4 == 2) = false from rfl,
            show (4 == 3) = false from rfl, show (4 == 4) = true from rfl,
            Bool.false_eq_true, ↓reduceIte, sfDecU32_pu32 ni hni]
          cases ns[ni]? with
          | none => rfl
          | some nm =>
            exact ih (acc.push (.param nm)) tail hOk.2 (fun i hi => by
              rw [Array.size_push] at hi ⊢; rw [Array.getElem_push]
              split; · exact Nat.le_trans (hDep i ‹_›) (Nat.le_succ _)
              · simp [LkLevel.structDepth]) (by rw [Array.size_push]; simp at hLim; omega)
    rw [← hLvLen, hLvOfEnc v2LitKissatLevels #[] _ (by decide) (fun _ hi => by cases hi)
      (by unfold lkLevelMaxDepth; decide)]
    cases hls : sfEvalLevelsAux ns v2LitKissatLevels #[] with
    | none => rfl
    | some ls =>
      dsimp only [Option.map_some]
      rw [← hExLen, pld_exprs_of_kwEnc ns ls v2LitKissatExprs #[] _ pld_kissatExprs_ok
        pld_kissatExprs_bv]
      cases kwEvalExprsAux ns ls v2LitKissatExprs #[] with
      | none => rfl
      | some es => rfl

private theorem pld_skipBytes_append : ∀ (xs r : List UInt8),
    UnivV2LoopInvAlignState.sfSkipBytes xs.length (xs ++ r) = some r
  | [], _ => rfl
  | _ :: xs, r => pld_skipBytes_append xs r

private theorem pld_skipBytes_some_append : ∀ (n : Nat) (xs r : List UInt8),
    xs.length = n → UnivV2LoopInvAlignState.sfSkipBytes n (xs ++ r) = some r := by
  intro n xs r h; subst h; exact pld_skipBytes_append xs r

private theorem pld_univDecU32_eq (bs : List UInt8) :
    univDecU32 bs = ConcreteWitnesses.sfDecU32 bs := by
  cases bs with | nil => rfl | cons b0 r0 =>
  cases r0 with | nil => rfl | cons b1 r1 =>
  cases r1 with | nil => rfl | cons b2 r2 =>
  cases r2 with | nil => rfl | cons b3 r3 => rfl

private theorem pld_univDecU64_eq (bs : List UInt8) :
    univDecU64 bs = ConcreteWitnesses.sfDecU64 bs := by
  cases bs with | nil => rfl | cons b0 r0 =>
  cases r0 with | nil => rfl | cons b1 r1 =>
  cases r1 with | nil => rfl | cons b2 r2 =>
  cases r2 with | nil => rfl | cons b3 r3 =>
  cases r3 with | nil => rfl | cons b4 r4 =>
  cases r4 with | nil => rfl | cons b5 r5 =>
  cases r5 with | nil => rfl | cons b6 r6 =>
  cases r6 with | nil => rfl | cons b7 r7 => rfl

private theorem pld_skipIdxList_append (lim : Nat) :
    ∀ (uis : List Nat) (r : List UInt8), uis.length < 2 ^ 32 →
      (∀ u ∈ uis, u < 2 ^ 32) →
      UnivV2LoopInvAlignState.sfSkipIdxList lim (sfPidxList uis ++ r) = none ∨
      UnivV2LoopInvAlignState.sfSkipIdxList lim (sfPidxList uis ++ r) = some r := by
  intro uis r hlen hu
  unfold UnivV2LoopInvAlignState.sfSkipIdxList sfPidxList
  rw [List.append_assoc, pld_univDecU32_eq, sfDecU32_pu32 uis.length hlen _]
  dsimp only
  split
  · exact Or.inl rfl
  · have go : ∀ (xs : List Nat), (∀ u ∈ xs, u < 2 ^ 32) →
        UnivV2LoopInvAlignState.sfSkipIdxListAux lim xs.length (xs.flatMap sfPu32 ++ r) = none ∨
        UnivV2LoopInvAlignState.sfSkipIdxListAux lim xs.length (xs.flatMap sfPu32 ++ r) =
          some r := by
      intro xs; induction xs with
      | nil => intro _; exact Or.inr rfl
      | cons a as ih =>
        intro hA; rw [List.length_cons, List.flatMap_cons, List.append_assoc]
        unfold UnivV2LoopInvAlignState.sfSkipIdxListAux
        rw [pld_univDecU32_eq, sfDecU32_pu32 a (hA a List.mem_cons_self) _]
        dsimp only
        by_cases hlt : a < lim
        · rw [ite_eq_left hlt]; exact ih fun u hu' => hA u (List.mem_cons_of_mem _ hu')
        · rw [ite_eq_right hlt]; exact Or.inl rfl
    exact go uis hu

private theorem pld_skipNames_of_enc :
    ∀ (names : List SfNameEnc) (cur : Nat) (r : List UInt8),
      names.all sfNameEncOkB = true →
      UnivV2LoopInvAlignState.sfSkipNames names.length cur (names.flatMap sfEncName ++ r) = none ∨
      UnivV2LoopInvAlignState.sfSkipNames names.length cur (names.flatMap sfEncName ++ r) =
        some r
  | [], _, _, _ => Or.inr rfl
  | nm :: rest, cur, r, hOk => by
    simp only [List.all_cons, Bool.and_eq_true] at hOk
    have hIH := pld_skipNames_of_enc rest (cur + 1) r hOk.2
    rw [List.length_cons, List.flatMap_cons, List.append_assoc]
    unfold UnivV2LoopInvAlignState.sfSkipNames
    cases nm with
    | anon =>
      unfold sfEncName sfPu8 univDecU8
      simp only [List.cons_append, List.nil_append, show (UInt8.ofNat 0).toNat = 0 from rfl,
        beq_self_eq_true, ↓reduceIte]
      exact hIH
    | str pre s =>
      simp only [sfNameEncOkB, decide_eq_true_eq] at hOk
      have hlen : s.toUTF8.data.toList.length < 2 ^ 32 := by omega
      unfold sfEncName sfPu8 sfPstr univDecU8 UnivV2LoopInvAlignState.sfSkipStr
      simp only [List.cons_append, List.nil_append, List.append_assoc,
        show (UInt8.ofNat 1).toNat = 1 from rfl, beq_iff_eq, show ¬ ((1 : Nat) = 0) by decide,
        ↓reduceIte, pld_univDecU32_eq, sfDecU32_pu32 pre hOk.1.1]
      split
      · rw [sfDecU32_pu32 _ hlen]; dsimp only
        by_cases hgt : s.toUTF8.data.toList.length > 65536
        · rw [ite_eq_left hgt]; exact Or.inl rfl
        · rw [ite_eq_right hgt, pld_skipBytes_append]; exact hIH
      · exact Or.inl rfl
    | num pre v =>
      simp only [sfNameEncOkB, decide_eq_true_eq] at hOk
      unfold sfEncName sfPu8 univDecU8
      simp only [List.cons_append, List.nil_append, List.append_assoc,
        show (UInt8.ofNat 2).toNat = 2 from rfl, beq_iff_eq, show ¬ ((2 : Nat) = 0) by decide,
        show ¬ ((2 : Nat) = 1) by decide, ↓reduceIte, pld_univDecU32_eq,
        sfDecU32_pu32 pre hOk.1.1]
      rw [pld_skipBytes_some_append 8 (sfPu64 v) _ rfl]; dsimp only
      split
      · exact hIH
      · exact Or.inl rfl

private theorem pld_exprsNoTag13_kwEnc (nn nl : Nat) :
    ∀ (es : List KwExprEnc) (cur : Nat) (r : List UInt8),
      es.all kwExprEncOkB = true →
      UnivV2LoopInvAlignState.sfExprsNoTag13Aux nn nl es.length cur
        (es.flatMap kwEncExpr ++ r) = true
  | [], _, _, _ => rfl
  | e :: rest, cur, r, hOk => by
    simp only [List.all_cons, Bool.and_eq_true] at hOk
    have hIH := pld_exprsNoTag13_kwEnc nn nl rest (cur + 1) r hOk.2
    have hTail : ∀ (bs' : List UInt8),
        UnivV2LoopInvAlignState.sfSkipExprOneNo13 nn nl cur (kwEncExpr e ++ bs') = none ∨
        UnivV2LoopInvAlignState.sfSkipExprOneNo13 nn nl cur (kwEncExpr e ++ bs') = some bs' := by
      intro bs'; have h1 := hOk.1
      cases e with
      | litStr s =>
        have hle : s.toUTF8.data.toList.length ≤ 65536 := of_decide_eq_true h1
        have hlt : s.toUTF8.data.toList.length < 2 ^ 32 := by omega
        unfold UnivV2LoopInvAlignState.sfSkipExprOneNo13 UnivV2LoopInvAlignState.sfSkipStr
          kwEncExpr sfPu8 sfPstr
        simp only [List.cons_append, List.nil_append, List.append_assoc, univDecU8,
          show (UInt8.ofNat 10).toNat = 10 from rfl, show (10 == 0) = false from rfl,
          show (10 == 3) = false from rfl, show (10 == 4) = false from rfl,
          show (10 == 5) = false from rfl, show (10 == 6 || 10 == 7) = false from rfl,
          show (10 == 8) = false from rfl, show (10 == 9) = false from rfl,
          show (10 == 10) = true from rfl, Bool.false_eq_true, ↓reduceIte]
        rw [pld_univDecU32_eq, sfDecU32_pu32 _ hlt _]; dsimp only
        rw [ite_eq_right (by omega : ¬ (s.toUTF8.data.toList.length > 65536))]
        exact Or.inr (pld_skipBytes_append s.toUTF8.data.toList bs')
      | base b =>
        cases b with
        | bvar k =>
          have hk : k < 2 ^ 64 := by simpa [kwExprEncOkB, sfExprEncOkB] using h1
          unfold UnivV2LoopInvAlignState.sfSkipExprOneNo13 kwEncExpr sfEncExpr sfPu8
          simp only [List.cons_append, List.nil_append, univDecU8,
            show (UInt8.ofNat 0).toNat = 0 from rfl, beq_self_eq_true, ↓reduceIte]
          rw [pld_univDecU64_eq, sfDecU64_pu64 k hk bs']
          dsimp only; split
          · exact Or.inr rfl
          · exact Or.inl rfl
        | sort u =>
          have hu : u < 2 ^ 32 := by simpa [kwExprEncOkB, sfExprEncOkB] using h1
          unfold UnivV2LoopInvAlignState.sfSkipExprOneNo13 kwEncExpr sfEncExpr sfPu8
          simp only [List.cons_append, List.nil_append, univDecU8,
            show (UInt8.ofNat 3).toNat = 3 from rfl, beq_iff_eq,
            show ¬ ((3 : Nat) = 0) by decide, ↓reduceIte]
          rw [pld_univDecU32_eq, sfDecU32_pu32 u hu bs']
          dsimp only; split
          · exact Or.inr rfl
          · exact Or.inl rfl
        | const ni uis =>
          simp only [kwExprEncOkB, sfExprEncOkB, Bool.and_eq_true, List.all_eq_true,
            decide_eq_true_eq] at h1
          unfold UnivV2LoopInvAlignState.sfSkipExprOneNo13 kwEncExpr sfEncExpr sfPu8
          simp only [List.cons_append, List.nil_append, List.append_assoc, univDecU8,
            show (UInt8.ofNat 4).toNat = 4 from rfl, beq_iff_eq,
            show ¬ ((4 : Nat) = 0) by decide, show ¬ ((4 : Nat) = 3) by decide, ↓reduceIte]
          rw [pld_univDecU32_eq, sfDecU32_pu32 ni h1.1.1 _]
          dsimp only; split
          · exact pld_skipIdxList_append nl uis bs' h1.1.2 h1.2
          · exact Or.inl rfl
        | app fi ai =>
          simp only [kwExprEncOkB, sfExprEncOkB, decide_eq_true_eq] at h1
          unfold UnivV2LoopInvAlignState.sfSkipExprOneNo13 kwEncExpr sfEncExpr sfPu8
          simp only [List.cons_append, List.nil_append, List.append_assoc, univDecU8,
            show (UInt8.ofNat 5).toNat = 5 from rfl, beq_iff_eq,
            show ¬ ((5 : Nat) = 0) by decide, show ¬ ((5 : Nat) = 3) by decide,
            show ¬ ((5 : Nat) = 4) by decide, ↓reduceIte]
          rw [pld_univDecU32_eq, sfDecU32_pu32 fi h1.1 _]
          dsimp only; rw [pld_univDecU32_eq, sfDecU32_pu32 ai h1.2 bs']
          dsimp only; split
          · exact Or.inr rfl
          · exact Or.inl rfl
        | lam ni ti bi binfo =>
          simp only [kwExprEncOkB, sfExprEncOkB, decide_eq_true_eq] at h1
          unfold UnivV2LoopInvAlignState.sfSkipExprOneNo13 kwEncExpr sfEncExpr sfPu8
          simp only [List.cons_append, List.nil_append, List.append_assoc, univDecU8,
            show (UInt8.ofNat 6).toNat = 6 from rfl, show (6 == 0) = false from rfl,
            show (6 == 3) = false from rfl, show (6 == 4) = false from rfl,
            show (6 == 5) = false from rfl, show (6 == 6 || 6 == 7) = true from rfl,
            Bool.false_eq_true, ↓reduceIte]
          rw [pld_univDecU32_eq, sfDecU32_pu32 ni h1.1 _]; dsimp only
          rw [pld_univDecU32_eq, sfDecU32_pu32 ti h1.2.1 _]; dsimp only
          rw [pld_univDecU32_eq, sfDecU32_pu32 bi h1.2.2 _]; dsimp only
          dsimp only [UnivV2LoopInvAlignState.sfSkipBytes]
          split
          · exact Or.inr rfl
          · exact Or.inl rfl
        | forallE ni ti bi binfo =>
          simp only [kwExprEncOkB, sfExprEncOkB, decide_eq_true_eq] at h1
          unfold UnivV2LoopInvAlignState.sfSkipExprOneNo13 kwEncExpr sfEncExpr sfPu8
          simp only [List.cons_append, List.nil_append, List.append_assoc, univDecU8,
            show (UInt8.ofNat 7).toNat = 7 from rfl, show (7 == 0) = false from rfl,
            show (7 == 3) = false from rfl, show (7 == 4) = false from rfl,
            show (7 == 5) = false from rfl, show (7 == 6 || 7 == 7) = true from rfl,
            Bool.false_eq_true, ↓reduceIte]
          rw [pld_univDecU32_eq, sfDecU32_pu32 ni h1.1 _]; dsimp only
          rw [pld_univDecU32_eq, sfDecU32_pu32 ti h1.2.1 _]; dsimp only
          rw [pld_univDecU32_eq, sfDecU32_pu32 bi h1.2.2 _]; dsimp only
          dsimp only [UnivV2LoopInvAlignState.sfSkipBytes]
          split
          · exact Or.inr rfl
          · exact Or.inl rfl
        | litNat v =>
          unfold UnivV2LoopInvAlignState.sfSkipExprOneNo13 kwEncExpr sfEncExpr sfPu8
          simp only [List.cons_append, List.nil_append, univDecU8,
            show (UInt8.ofNat 9).toNat = 9 from rfl, beq_iff_eq,
            show ¬ ((9 : Nat) = 0) by decide, show ¬ ((9 : Nat) = 3) by decide,
            show ¬ ((9 : Nat) = 4) by decide, show ¬ ((9 : Nat) = 5) by decide,
            show ¬ ((9 : Nat) = 8) by decide, ↓reduceIte]
          exact Or.inr (pld_skipBytes_some_append 8 (sfPu64 v) bs' rfl)
        | litNatBig n =>
          have hle : (sfNatLimbsAux 64 n).length ≤ 64 := sfNatLimbsAux_length_le 64 n
          have hLimbLen : ∀ xs : List Nat, (xs.flatMap sfPu64).length = xs.length * 8 := by
            intro xs; induction xs with
            | nil => rfl
            | cons _ tl ih => simp [sfPu64, sfPu32, ih]; omega
          unfold UnivV2LoopInvAlignState.sfSkipExprOneNo13 kwEncExpr sfEncExpr sfPu8
          simp only [List.cons_append, List.nil_append, List.append_assoc, univDecU8,
            show (UInt8.ofNat 12).toNat = 12 from rfl, beq_iff_eq,
            show ¬ ((12 : Nat) = 0) by decide, show ¬ ((12 : Nat) = 3) by decide,
            show ¬ ((12 : Nat) = 4) by decide, show ¬ ((12 : Nat) = 5) by decide,
            show ¬ ((12 : Nat) = 8) by decide, show ¬ ((12 : Nat) = 9) by decide,
            show ¬ ((12 : Nat) = 10) by decide, show ¬ ((12 : Nat) = 11) by decide,
            ↓reduceIte]
          rw [pld_univDecU32_eq, sfDecU32_pu32 _ (by omega) _]; dsimp only
          rw [ite_eq_right (by omega : ¬ ((sfNatLimbsAux 64 n).length > 4096))]
          exact Or.inr (pld_skipBytes_some_append _ _ bs' (hLimbLen _))
    have hTagNe13 : ∀ bs', ∃ t r', univDecU8 (kwEncExpr e ++ bs') = some (t, r') ∧ t ≠ 13 := by
      intro bs'; cases e with
      | litStr _ => exact ⟨10, _, rfl, by decide⟩
      | base b =>
        cases b with
        | bvar _ => exact ⟨0, _, rfl, by decide⟩
        | sort _ => exact ⟨3, _, rfl, by decide⟩
        | const _ _ => exact ⟨4, _, rfl, by decide⟩
        | app _ _ => exact ⟨5, _, rfl, by decide⟩
        | lam _ _ _ => exact ⟨6, _, rfl, by decide⟩
        | forallE _ _ _ => exact ⟨7, _, rfl, by decide⟩
        | litNat _ => exact ⟨9, _, rfl, by decide⟩
        | litNatBig _ => exact ⟨12, _, rfl, by decide⟩
    rw [List.length_cons, List.flatMap_cons, List.append_assoc]
    unfold UnivV2LoopInvAlignState.sfExprsNoTag13Aux
    obtain ⟨t, r', hU8, hNe⟩ := hTagNe13 (rest.flatMap kwEncExpr ++ r)
    rw [hU8]; dsimp only; rw [ite_eq_right (by simpa [beq_iff_eq] using hNe)]
    rcases hTail (rest.flatMap kwEncExpr ++ r) with hN | hS
    · rw [hN]
    · rw [hS]; exact hIH

private theorem pld_noTag13_kissatOpt (decls : List (Option SfDeclEnc))
    (hDcLen : decls.length ≤ 65536) :
    UnivV2LoopInvAlignState.sfLksfNoTag13
      (v2LitEncStreamOpt v2LitKissatNames v2LitKissatLevels v2LitKissatExprs decls) = true := by
  unfold UnivV2LoopInvAlignState.sfLksfNoTag13 v2LitEncStreamOpt
  have hge20 : ¬ (sfPu32 lkSfMagic ++ sfPu32 v2LitKissatNames.length ++
      sfPu32 v2LitKissatLevels.length ++ sfPu32 v2LitKissatExprs.length ++
      sfPu32 decls.length ++ v2LitKissatNames.flatMap sfEncName ++
      v2LitKissatLevels.flatMap sfEncLevel ++ v2LitKissatExprs.flatMap kwEncExpr ++
      (decls.flatMap fun od => match od with | none => sfPu8 4 | some d => sfEncDecl d)).length <
      20 := by
    simp only [sfPu32, List.length_append, List.length_cons, List.length_nil]; omega
  rw [ite_eq_right hge20]
  have hNmLen : v2LitKissatNames.length = 32 := rfl
  have hLvLen : v2LitKissatLevels.length = 4 := rfl
  have hExLen : v2LitKissatExprs.length = 111 := by simp [v2LitKissatExprs, kwBaseExprs]
  rw [hNmLen, hLvLen, hExLen]
  simp only [List.append_assoc]
  rw [pld_univDecU32_eq, sfDecU32_pu32 lkSfMagic (by decide) _]; dsimp only
  simp only [show (lkSfMagic != UnivDecodeHelpersWp.univMagicLksf) = false by decide,
    Bool.false_eq_true, ↓reduceIte]
  rw [pld_univDecU32_eq, sfDecU32_pu32 32 (by decide) _]; dsimp only
  rw [pld_univDecU32_eq, sfDecU32_pu32 4 (by decide) _]; dsimp only
  rw [pld_univDecU32_eq, sfDecU32_pu32 111 (by decide) _]; dsimp only
  rw [pld_univDecU32_eq, sfDecU32_pu32 decls.length (by omega) _]; dsimp only
  have hBnd : (32 > 65536 || 4 > 65536 || 111 > 65536 || decls.length > 65536) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  rw [hBnd]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hSkipLv : ∀ tail, UnivV2LoopInvAlignState.sfSkipLevels 32 4 #[]
      (v2LitKissatLevels.flatMap sfEncLevel ++ tail) = some tail := fun tail => by
    simp only [v2LitKissatLevels, kwBaseLevels, List.cons_append, List.nil_append,
      List.flatMap_cons, List.flatMap_nil, sfEncLevel, sfPu8, sfPu32,
      UnivV2LoopInvAlignState.sfSkipLevels, univDecU8, univDecU32]
    rfl
  rcases pld_skipNames_of_enc v2LitKissatNames 0 _ (by decide) with hN | hS
  · rw [hNmLen] at hN; rw [hN]
  · rw [hNmLen] at hS; rw [hS]; dsimp only; rw [hSkipLv]
    simpa only [hExLen] using pld_exprsNoTag13_kwEnc 32 4 v2LitKissatExprs 0 _ pld_kissatExprs_ok

public section

theorem v2Lit_natStr_decode :
    sfDecodeFilePure v2LitNatStrLksfBytes =
      some [v2All5ZeroHypFalseDecl, v2MiqNatDecl, v2MiqStringDecl, v2PiUInt64Decl,
        v2LitCharDecl, v2LitCharOfNatDecl, v2LitListDecl, v2LitListNilDecl, v2LitListConsDecl,
        v2LitStringOfListDecl, v2MiqEqDecl, v2LitNatDefDecl, v2LitStrDefDecl, v2LitReflThmDecl] :=
  by t_kernel_rfl

theorem v2Lit_kissatFullPrelude_decode :
    sfDecodeFilePure v2LitKissatFullPreludeLksfBytes = some v2LitKissatFullPreludeDecls := by
  rw [show v2LitKissatFullPreludeLksfBytes =
      v2LitEncStreamOpt v2LitKissatNames v2LitKissatLevels v2LitKissatExprs
        (v2LitKissatFullPreludeDeclEncs.map some) from by
        unfold v2LitKissatFullPreludeLksfBytes kwEncLksfStream v2LitEncStreamOpt
        simp [List.flatMap_map],
    pld_kissat_decode_prefix _ (by decide)]
  t_kernel_rfl

theorem v2Lit_kissatFullPreludeQuot_decode :
    sfDecodeFilePure v2LitKissatFullPreludeQuotLksfBytes =
      some (v2LitKissatFullPreludeDecls ++ [.quotDecl]) := by
  unfold v2LitKissatFullPreludeQuotLksfBytes
  rw [pld_kissat_decode_prefix _ (by decide)]
  t_kernel_rfl

theorem v2Lit_kissatFull16_decode :
    sfDecodeFilePure v2LitKissatFull16LksfBytes =
      some (v2LitKissatFullPreludeDecls ++ [v2LitKissatUnsatOkDecl]) := by
  rw [show v2LitKissatFull16LksfBytes =
      v2LitEncStreamOpt v2LitKissatNames v2LitKissatLevels v2LitKissatExprs
        ((v2LitKissatFullPreludeDeclEncs ++ [SfDeclEnc.thmDecl 16 [] 80 83]).map some) from by
        unfold v2LitKissatFull16LksfBytes kwEncLksfStream v2LitEncStreamOpt
        simp [List.flatMap_map],
    pld_kissat_decode_prefix _ (by decide)]
  t_kernel_rfl

theorem v2Lit_kissatFullPrelude_stream : v2PiLitStream v2LitKissatFullPreludeDecls = true := by
  unfold v2LitKissatFullPreludeDecls v2LitNativeBinWpDecl kwPinWpCtorType
  generalize kissatUnsatProgNat = pN
  generalize kissatFuelNat = fN
  t_kernel_rfl

theorem v2Lit_kissatFullPreludeQuot_stream :
    v2PiLitStream (v2LitKissatFullPreludeDecls ++ [.quotDecl]) = true := by
  unfold v2LitKissatFullPreludeDecls v2LitNativeBinWpDecl kwPinWpCtorType
  generalize kissatUnsatProgNat = pN
  generalize kissatFuelNat = fN
  t_kernel_rfl

theorem v2Lit_kissatFull16_stream :
    v2PiLitStream (v2LitKissatFullPreludeDecls ++ [v2LitKissatUnsatOkDecl]) = true := by
  unfold v2LitKissatFullPreludeDecls v2LitNativeBinWpDecl v2LitKissatUnsatOkDecl kwPinWpCtorType
  generalize kissatUnsatProgNat = pN
  generalize kissatFuelNat = fN
  t_kernel_rfl

theorem v2Lit_dom_of_decode_some {bs : List UInt8} {ds : List LkDecl}
    (hNoMd : lkSfV2SingleFileStd3NoMDataDom (1024 * 1024) maxNativeArenaBytes #[bs] = true)
    (hDec : sfDecodeFilePure bs = some ds) (hStr : v2PiLitStream ds = true) :
    lkSfV2SingleFileStd3NoMDataPostIndLitDom (1024 * 1024) maxNativeArenaBytes #[bs] = true := by
  unfold lkSfV2SingleFileStd3NoMDataPostIndLitDom
  rw [hNoMd, show (#[bs] : NativeInputs)[0]? = some bs from rfl]; dsimp only; rw [hDec]; exact hStr

theorem v2Lit_natStr_dom :
    lkSfV2SingleFileStd3NoMDataPostIndLitDom (1024 * 1024) maxNativeArenaBytes
      #[v2LitNatStrLksfBytes] = true :=
  v2Lit_dom_of_decode_some (by t_kernel_rfl) v2Lit_natStr_decode (by t_kernel_rfl)

theorem v2Lit_kissatFullPrelude_dom :
    lkSfV2SingleFileStd3NoMDataPostIndLitDom (1024 * 1024) maxNativeArenaBytes
      #[v2LitKissatFullPreludeLksfBytes] = true := by
  have hLen : v2LitKissatFullPreludeLksfBytes.length + (1024 * 1024 + 8) ≤ maxNativeArenaBytes := by
    have hE := pld_kissatExprs_len
    have hN : (v2LitKissatNames.flatMap sfEncName).length ≤ 1000 :=
      of_decide_eq_true (by t_kernel_rfl)
    have hL : (v2LitKissatLevels.flatMap sfEncLevel).length ≤ 100 := by decide
    have hD : (v2LitKissatFullPreludeDeclEncs.flatMap sfEncDecl).length ≤ 2000 :=
      of_decide_eq_true (by t_kernel_rfl)
    have h4 : ∀ x, (sfPu32 x).length = 4 := fun _ => rfl
    unfold v2LitKissatFullPreludeLksfBytes kwEncLksfStream maxNativeArenaBytes
    simp only [List.length_append, h4]
    generalize (v2LitKissatExprs.flatMap kwEncExpr).length = exLen at hE ⊢
    generalize (v2LitKissatNames.flatMap sfEncName).length = nmLen at hN ⊢
    generalize (v2LitKissatLevels.flatMap sfEncLevel).length = lvLen at hL ⊢
    generalize (v2LitKissatFullPreludeDeclEncs.flatMap sfEncDecl).length = dcLen at hD ⊢
    omega
  have hEq : v2LitKissatFullPreludeLksfBytes =
      v2LitEncStreamOpt v2LitKissatNames v2LitKissatLevels v2LitKissatExprs
        (v2LitKissatFullPreludeDeclEncs.map some) := by
    unfold v2LitKissatFullPreludeLksfBytes kwEncLksfStream v2LitEncStreamOpt
    simp [List.flatMap_map]
  have hNo13 : UnivV2LoopInvAlignState.sfLksfNoTag13 v2LitKissatFullPreludeLksfBytes = true := by
    rw [hEq]; exact pld_noTag13_kissatOpt _ (by decide)
  exact v2Lit_dom_of_decode_some (lkSfV2SingleFileStd3NoMDataDom_of_len (by decide) hLen hNo13)
    v2Lit_kissatFullPrelude_decode v2Lit_kissatFullPrelude_stream

theorem v2Lit_kissatFullPreludeQuot_dom :
    lkSfV2SingleFileStd3NoMDataPostIndLitDom (1024 * 1024) maxNativeArenaBytes
      #[v2LitKissatFullPreludeQuotLksfBytes] = true := by
  have hLen : v2LitKissatFullPreludeQuotLksfBytes.length + (1024 * 1024 + 8) ≤
      maxNativeArenaBytes := by
    have hE := pld_kissatExprs_len
    have hN : (v2LitKissatNames.flatMap sfEncName).length ≤ 1000 :=
      of_decide_eq_true (by t_kernel_rfl)
    have hL : (v2LitKissatLevels.flatMap sfEncLevel).length ≤ 100 := by decide
    have hD : (v2LitKissatFullPreludeDeclEncs.flatMap sfEncDecl).length ≤ 2000 :=
      of_decide_eq_true (by t_kernel_rfl)
    have h4 : ∀ x, (sfPu32 x).length = 4 := fun _ => rfl
    unfold v2LitKissatFullPreludeQuotLksfBytes v2LitEncStreamOpt maxNativeArenaBytes
    simp only [List.flatMap_append, List.flatMap_map, List.flatMap_cons, List.flatMap_nil,
      List.length_append, List.length_nil, sfPu8, List.length_cons, h4]
    generalize (v2LitKissatExprs.flatMap kwEncExpr).length = exLen at hE ⊢
    generalize (v2LitKissatNames.flatMap sfEncName).length = nmLen at hN ⊢
    generalize (v2LitKissatLevels.flatMap sfEncLevel).length = lvLen at hL ⊢
    generalize (v2LitKissatFullPreludeDeclEncs.flatMap sfEncDecl).length = dcLen at hD ⊢
    omega
  have hNo13 : UnivV2LoopInvAlignState.sfLksfNoTag13 v2LitKissatFullPreludeQuotLksfBytes = true :=
    pld_noTag13_kissatOpt _ (by decide)
  exact v2Lit_dom_of_decode_some (lkSfV2SingleFileStd3NoMDataDom_of_len (by decide) hLen hNo13)
    v2Lit_kissatFullPreludeQuot_decode v2Lit_kissatFullPreludeQuot_stream

theorem v2Lit_kissatFull16_dom :
    lkSfV2SingleFileStd3NoMDataPostIndLitDom (1024 * 1024) maxNativeArenaBytes
      #[v2LitKissatFull16LksfBytes] = true := by
  have hLen : v2LitKissatFull16LksfBytes.length + (1024 * 1024 + 8) ≤ maxNativeArenaBytes := by
    have hE := pld_kissatExprs_len
    have hN : (v2LitKissatNames.flatMap sfEncName).length ≤ 1000 :=
      of_decide_eq_true (by t_kernel_rfl)
    have hL : (v2LitKissatLevels.flatMap sfEncLevel).length ≤ 100 := by decide
    have hD : ((v2LitKissatFullPreludeDeclEncs ++ [SfDeclEnc.thmDecl 16 [] 80 83]).flatMap
          sfEncDecl).length ≤ 2000 := of_decide_eq_true (by t_kernel_rfl)
    have h4 : ∀ x, (sfPu32 x).length = 4 := fun _ => rfl
    unfold v2LitKissatFull16LksfBytes kwEncLksfStream maxNativeArenaBytes
    simp only [List.length_append, h4]
    generalize (v2LitKissatExprs.flatMap kwEncExpr).length = exLen at hE ⊢
    generalize (v2LitKissatNames.flatMap sfEncName).length = nmLen at hN ⊢
    generalize (v2LitKissatLevels.flatMap sfEncLevel).length = lvLen at hL ⊢
    generalize ((v2LitKissatFullPreludeDeclEncs ++ [SfDeclEnc.thmDecl 16 [] 80 83]).flatMap
      sfEncDecl).length = dcLen at hD ⊢
    omega
  have hEq : v2LitKissatFull16LksfBytes =
      v2LitEncStreamOpt v2LitKissatNames v2LitKissatLevels v2LitKissatExprs
        ((v2LitKissatFullPreludeDeclEncs ++ [SfDeclEnc.thmDecl 16 [] 80 83]).map some) := by
    unfold v2LitKissatFull16LksfBytes kwEncLksfStream v2LitEncStreamOpt
    simp [List.flatMap_map]
  have hNo13 : UnivV2LoopInvAlignState.sfLksfNoTag13 v2LitKissatFull16LksfBytes = true := by
    rw [hEq]; exact pld_noTag13_kissatOpt _ (by decide)
  exact v2Lit_dom_of_decode_some (lkSfV2SingleFileStd3NoMDataDom_of_len (by decide) hLen hNo13)
    v2Lit_kissatFull16_decode v2Lit_kissatFull16_stream
end

#assert_std3 v2PiLitIsNativeBinWpDecl
#assert_std3 v2PiLitIndDecl
#assert_std3 v2PiLitPhase2Stream
#assert_std3 v2PiLitStreamAux
#assert_std3 v2PiLitStream
#assert_std3 lkSfV2SingleFileStd3NoMDataPostIndLitDom
#assert_std3 lkSfV2SingleFileStd3NoMDataPostIndLitDom_props
#assert_std3 v2PiPhase2Stream_to_lit
#assert_std3 v2PiStreamAux_to_lit
#assert_std3 v2PiStream_to_lit
#assert_std3 lkSfV2SingleFileStd3NoMDataPostIndDom_sub_postIndLit
#assert_std3 v2LitCharDecl
#assert_std3 v2LitCharOfNatDecl
#assert_std3 v2LitListDecl
#assert_std3 v2LitListNilDecl
#assert_std3 v2LitListConsDecl
#assert_std3 v2LitStringOfListDecl
#assert_std3 v2LitNativeBinWpDecl
#assert_std3 v2LitEvalNativeBinRcDecl
#assert_std3 v2LitBvSolveRcDecl
#assert_std3 v2LitKissatUnsatOkDecl
#assert_std3 v2LitNatDefDecl
#assert_std3 v2LitStrDefDecl
#assert_std3 v2LitReflThmDecl
#assert_std3 v2LitKissatFullPreludeDecls
#assert_std3 v2LitKissatNames
#assert_std3 v2LitKissatLevels
#assert_std3 v2LitKissatExprs
#assert_std3 v2LitKissatFullPreludeDeclEncs
#assert_std3 v2LitEncStreamOpt
#assert_std3 v2LitNatStrLksfBytes
#assert_std3 v2LitKissatFullPreludeLksfBytes
#assert_std3 v2LitKissatFullPreludeQuotLksfBytes
#assert_std3 v2LitKissatFull16LksfBytes
#assert_std3 v2Lit_natStr_decode
#assert_std3 v2Lit_kissatFullPrelude_decode
#assert_std3 v2Lit_kissatFullPreludeQuot_decode
#assert_std3 v2Lit_kissatFull16_decode
#assert_std3 v2Lit_kissatFullPrelude_stream
#assert_std3 v2Lit_kissatFullPreludeQuot_stream
#assert_std3 v2Lit_kissatFull16_stream
#assert_std3 v2Lit_dom_of_decode_some
#assert_std3 v2Lit_natStr_dom
#assert_std3 v2Lit_kissatFullPrelude_dom
#assert_std3 v2Lit_kissatFullPreludeQuot_dom
#assert_std3 v2Lit_kissatFull16_dom

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLitDom
