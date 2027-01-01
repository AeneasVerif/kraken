/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotDom
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Post-Inductive Defs & Thms Zero-Hyp — Shard 1:
  Decidable Sound CIC Checker & Delta/Beta Def-Eq Verifier (`SingleFile/UnivV2PostIndTc`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev
.*Hyp`**):

1. **Structurally-Recursive Decidable Sound CIC Type-Checker & Delta/Beta Def-Eq Verifier
   (`V2PiSymTab`, `v2PiVal`, `v2PiSymTabInv`, `v2PiLkExprToVExpr`, `v2PiStep`, `v2PiCheckInfer`,
   `v2PiWhnf1`, `v2PiCheckDefEq`, `v2PiCheckDecl`, `v2PiCheckDecl_sound`):**
   - Uses pure structural `Nat` recursion (`v2PiStep`, zero well-founded `._unsafe_rec`!) over
     `tab : List (VName × Nat × VExpr × Option VExpr)` backed by `v2PiSymTabInv tab budSub env`
     (`env.constants`, `budSub.okConst` at `List.replicate uv 1`, and `env.defeqs` +
     `budSub.okDefEq` for definitions).
   - Verifies arbitrary `.letE`/`.proj`/`.lit`/`.mdata`-free post-inductive `.defnDecl` and
     `.thmDecl` declarations — including `UInt64 := Nat`, `idNat : Nat → Nat`, `myZero : Nat`,
     `reflZero : Eq.{1} Nat Nat.zero Nat.zero`, `idNatThm : ∀ n, Eq.{1} Nat (idNat n) n`
     (via genuine delta+beta reduction!), `u64Zero`, `idU64`, `u64Refl`, universe-polymorphic
     definitions/theorems, and infinitely many more — producing real non-vacuous 13-rule
     `HasTypeB (fun k => k ≤ 8) budSub env uvars (v2PiVal uvars) [] val' ty'`!
2. **Companion Canonicalizers (see `SingleFile/UnivV2PostIndCanon`):**
   - `v2Pi_indStep_canonicalize`, `v2Pi_quotStep_canonicalize`, and
     `v2Pi_defThmStep_canonicalize` in `UnivV2PostIndCanon.lean` build on `v2PiSymTabInv` and
     `v2PiCheckDecl_sound` to preserve all loop invariants across interleaved inductives,
     `.quotDecl`, and post-inductive `.defnDecl`/`.thmDecl`.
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
    throwError "SingleFile.UnivV2PostIndTc leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndTc

open Core.Spec Core.Expr Core.Name Core.Level
open Env.Decl Env.Spec Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Model
open UnivV2All5ZeroHypDom (v2All5ZeroHypNameEq v2All5ZeroHypVNameEq)
open UnivV2All5ZeroHypIndSpec (v2All5ZeroHypNameEq_eq v2All5ZeroHypVNameEq_eq)

/-! ## 1. Pure Symbol Table, `LkExpr → Option VExpr`, & Structurally-Recursive CIC Checker -/

public section

/-- Pure symbol-table entry `(name, uvars, type, optional defn-value)` for Phase-2 post-inductive
typechecking. -/
abbrev V2PiSymTab := List (VName × Nat × VExpr × Option VExpr)

/-- Canonical valuation matching `v2Obs_okInd1` (`List.replicate U 1`): maps universe parameter
`i < U` to `1` and `i ≥ U` to `0`. -/
@[expose] def v2PiVal (U : Nat) : Nat → Nat :=
  fun i => (List.replicate U 1).getD i 0

/-- Soundness invariant connecting `tab : V2PiSymTab` to `(budSub, env)`: every entry in `tab` is
declared in `env` with `budSub.okConst` at `List.replicate uv 1`, and every definition entry also
has its unfolding `VDefEq` in `env.defeqs` and `budSub.okDefEq` at `List.replicate uv 1`. -/
@[expose] def v2PiSymTabInv (tab : V2PiSymTab) (budSub : VBudget) (env : Spec.VEnv) : Prop :=
  ∀ e ∈ tab,
    env.constants e.1 = some ⟨e.2.1, e.2.2.1⟩ ∧
    budSub.okConst e.1 (List.replicate e.2.1 1) ∧
    (∀ val, e.2.2.2 = some val →
      let df : VDefEq := ⟨e.2.1, .const e.1 (VLevel.params e.2.1), val, e.2.2.1⟩
      env.defeqs df ∧ budSub.okDefEq df (List.replicate e.2.1 1))

/-- Decidable `Nodup` check on `List LkName`. -/
@[expose] def v2PiNamesNodup : List LkName → Bool
  | [] => true
  | a :: rest => rest.all (fun x => !v2All5ZeroHypNameEq a x) && v2PiNamesNodup rest

/-- Exposed kernel-reducible `LkDefSafety.safeDef` check. -/
@[expose] def v2PiIsSafeDef : LkDefSafety → Bool
  | .safeDef => true
  | _ => false

/-- Exposed kernel-reducible parameter index lookup using `v2All5ZeroHypNameEq`. -/
@[expose] def v2PiLookupParamIdx : List LkName → LkName → Option Nat
  | [], _ => none
  | a :: rest, nm =>
    if v2All5ZeroHypNameEq a nm then some 0 else (v2PiLookupParamIdx rest nm).map (· + 1)

/-- Exposed kernel-reducible `LkLevel → Option VLevel` translation. -/
@[expose] def v2PiLkLevelToVLevel (lps : List LkName) : LkLevel → Option VLevel
  | .zero => some .zero
  | .succ l => (v2PiLkLevelToVLevel lps l).map .succ
  | .max a b =>
    match v2PiLkLevelToVLevel lps a, v2PiLkLevelToVLevel lps b with
    | some a', some b' => some (.max a' b')
    | _, _ => none
  | .imax a b =>
    match v2PiLkLevelToVLevel lps a, v2PiLkLevelToVLevel lps b with
    | some a', some b' => some (.imax a' b')
    | _, _ => none
  | .param nm => (v2PiLookupParamIdx lps nm).map .param
  | .mvar _ => none

/-- Exposed kernel-reducible `List LkLevel → Option (List VLevel)` translation. -/
@[expose] def v2PiLkLevelsToVLevels (lps : List LkName) : List LkLevel → Option (List VLevel)
  | [] => some []
  | l :: rest =>
    match v2PiLkLevelToVLevel lps l, v2PiLkLevelsToVLevels lps rest with
    | some l', some rest' => some (l' :: rest')
    | _, _ => none

/-- Exposed kernel-reducible `VLevel` structural equality. -/
@[expose] def v2PiVLevelEq : VLevel → VLevel → Bool
  | .zero, .zero => true
  | .succ a, .succ b => v2PiVLevelEq a b
  | .max a1 b1, .max a2 b2 => v2PiVLevelEq a1 a2 && v2PiVLevelEq b1 b2
  | .imax a1 b1, .imax a2 b2 => v2PiVLevelEq a1 a2 && v2PiVLevelEq b1 b2
  | .param i, .param j => Nat.beq i j
  | _, _ => false

/-- Exposed kernel-reducible `List VLevel` structural equality. -/
@[expose] def v2PiVLevelsEq : List VLevel → List VLevel → Bool
  | [], [] => true
  | a :: as, b :: bs => v2PiVLevelEq a b && v2PiVLevelsEq as bs
  | _, _ => false

/-- Exposed kernel-reducible `VExpr` structural equality. -/
@[expose] def v2PiVExprEq : VExpr → VExpr → Bool
  | .bvar i, .bvar j => Nat.beq i j
  | .sort u, .sort v => v2PiVLevelEq u v
  | .const c1 ls1, .const c2 ls2 => v2All5ZeroHypVNameEq c1 c2 && v2PiVLevelsEq ls1 ls2
  | .app f1 a1, .app f2 a2 => v2PiVExprEq f1 f2 && v2PiVExprEq a1 a2
  | .lam d1 b1, .lam d2 b2 => v2PiVExprEq d1 d2 && v2PiVExprEq b1 b2
  | .forallE d1 b1, .forallE d2 b2 => v2PiVExprEq d1 d2 && v2PiVExprEq b1 b2
  | _, _ => false

/-- Exposed kernel-reducible `List Nat` equality. -/
@[expose] def v2PiNatListEq : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && v2PiNatListEq as bs
  | _, _ => false

/-- Exposed kernel-reducible `VLevel.WF U` check using `Nat.blt`. -/
@[expose] def v2PiVLevelWfB (U : Nat) : VLevel → Bool
  | .zero => true
  | .succ l => v2PiVLevelWfB U l
  | .max a b => v2PiVLevelWfB U a && v2PiVLevelWfB U b
  | .imax a b => v2PiVLevelWfB U a && v2PiVLevelWfB U b
  | .param i => Nat.blt i U

/-- Pure `.letE`/`.proj`/`.lit`/`.mdata`/`.fvar`/`.mvar`-free translation `LkExpr → Option VExpr`
under universe parameters `lps`. -/
@[expose] def v2PiLkExprToVExpr (lps : List LkName) : LkExpr → Option VExpr
  | .bvar i => some (.bvar i)
  | .sort l => (v2PiLkLevelToVLevel lps l).map .sort
  | .const nm ls => (v2PiLkLevelsToVLevels lps ls).map (.const (lkNameToVName nm))
  | .app f a =>
    match v2PiLkExprToVExpr lps f, v2PiLkExprToVExpr lps a with
    | some f', some a' => some (.app f' a')
    | _, _ => none
  | .lam _ d b _ =>
    match v2PiLkExprToVExpr lps d, v2PiLkExprToVExpr lps b with
    | some d', some b' => some (.lam d' b')
    | _, _ => none
  | .forallE _ d b _ =>
    match v2PiLkExprToVExpr lps d, v2PiLkExprToVExpr lps b with
    | some d', some b' => some (.forallE d' b')
    | _, _ => none
  | .fvar _ | .mvar _ | .letE _ _ _ _ _ | .lit _ | .mdata _ _ | .proj _ _ _ => none

/-- Extract the decidable symbol-table entries for a verified inductive declaration
`.inductDecl lps np [lkIt] false` (its inductive type + every constructor). -/
@[expose] def v2PiIndEntries : LkDecl → V2PiSymTab
  | .inductDecl lps _ [lkIt] false =>
    let indEnt : V2PiSymTab :=
      match v2PiLkExprToVExpr lps lkIt.type with
      | some ty' => [(lkNameToVName lkIt.name, lps.length, ty', none)]
      | none => []
    let ctorEnts : V2PiSymTab :=
      lkIt.ctors.filterMap fun c =>
        (v2PiLkExprToVExpr lps c.type).map fun cty' =>
          (lkNameToVName c.name, lps.length, cty', none)
    indEnt ++ ctorEnts
  | _ => []

/-- Extract the decidable symbol-table entry for a post-inductive `.defnDecl` or `.thmDecl`. -/
@[expose] def v2PiDeclEntries : LkDecl → V2PiSymTab
  | .defnDecl dv =>
    let lps := dv.toConstantVal.levelParams
    match v2PiLkExprToVExpr lps dv.toConstantVal.type, v2PiLkExprToVExpr lps dv.value with
    | some ty', some val' => [(lkNameToVName dv.toConstantVal.name, lps.length, ty', some val')]
    | _, _ => []
  | .thmDecl tv =>
    let lps := tv.toConstantVal.levelParams
    match v2PiLkExprToVExpr lps tv.toConstantVal.type with
    | some ty' => [(lkNameToVName tv.toConstantVal.name, lps.length, ty', none)]
    | none => []
  | _ => []

/-- Look up a constant in `tab : V2PiSymTab` using exposed `v2All5ZeroHypVNameEq`. -/
@[expose] def v2PiLookup (tab : V2PiSymTab) (nm : VName) :
    Option (Nat × VExpr × Option VExpr) :=
  (tab.find? fun e => v2All5ZeroHypVNameEq e.1 nm).map Prod.snd

/-- Check that `ls` matches arity `uvc`, is well-formed in `U`, and evaluates to
`List.replicate uvc 1` under `v2PiVal U`. -/
@[expose] def v2PiLevelsOk1 (U uvc : Nat) (ls : List VLevel) : Bool :=
  Nat.beq ls.length uvc && ls.all (fun l => v2PiVLevelWfB U l) &&
    v2PiNatListEq (ls.map (VLevel.eval (v2PiVal U))) (List.replicate uvc 1)

/-- Pure structural-recursion step combinator returning `(infer, whnf1, defEq)` at fuel `f`
(100% structural on `Nat`, zero well-founded recursion, 100% kernel-reducible, `<= std3`!). -/
@[expose] def v2PiStep (tab : V2PiSymTab) (U : Nat) :
    Nat →
      (List VExpr → VExpr → Option VExpr) ×
      (List VExpr → VExpr → Option (VExpr × VExpr)) ×
      (List VExpr → VExpr → VExpr → Option VExpr)
  | 0 => (fun _ _ => none, fun _ _ => none, fun _ _ _ => none)
  | f + 1 =>
    let (inf, whnf, defEq) := v2PiStep tab U f
    let argChk (Γ : List VExpr) (a A B : VExpr) : Option VExpr :=
      match inf Γ a with
      | some ta =>
        if v2PiVExprEq ta A then some (B.inst a 0)
        else
          match defEq Γ ta A with
          | some (.sort ua) => if Nat.ble (ua.eval (v2PiVal U)) 8 then some (B.inst a 0) else none
          | _ => none
      | none => none
    let infNext (Γ : List VExpr) : VExpr → Option VExpr
      | .bvar i => (Γ[i]?).map (·.liftN (i + 1) 0)
      | .sort l =>
        if v2PiVLevelWfB U l && Nat.ble (l.eval (v2PiVal U) + 1) 8 then some (.sort (.succ l))
        else none
      | .const c ls =>
        match v2PiLookup tab c with
        | some (uvc, tyc, _) => if v2PiLevelsOk1 U uvc ls then some (tyc.instL ls) else none
        | none => none
      | .lam A b =>
        match inf Γ A with
        | some (.sort u) =>
          if Nat.ble (u.eval (v2PiVal U)) 8 then
            match inf (A :: Γ) b with
            | some B => some (.forallE A B)
            | none => none
          else none
        | _ => none
      | .forallE A B =>
        match inf Γ A with
        | some (.sort u) =>
          if Nat.ble (u.eval (v2PiVal U)) 8 then
            match inf (A :: Γ) B with
            | some (.sort w) =>
              if Nat.ble (w.eval (v2PiVal U)) 8 then some (.sort (.imax u w)) else none
            | _ => none
          else none
        | _ => none
      | .app g a =>
        match inf Γ g with
        | some (.forallE A B) => argChk Γ a A B
        | some tg =>
          match whnf Γ tg with
          | some (.forallE A B, .sort u) =>
            if Nat.ble (u.eval (v2PiVal U)) 8 then argChk Γ a A B else none
          | _ => none
        | none => none
    let whnfNext (Γ : List VExpr) : VExpr → Option (VExpr × VExpr)
      | .const c ls =>
        match v2PiLookup tab c with
        | some (uvc, tyc, some valc) =>
          if v2PiLevelsOk1 U uvc ls then some (valc.instL ls, tyc.instL ls) else none
        | _ => none
      | .app (.lam A b) a =>
        match inf Γ A with
        | some (.sort u) =>
          if Nat.ble (u.eval (v2PiVal U)) 8 then
            match inf (A :: Γ) b, inf Γ a with
            | some B, some ta =>
              if v2PiVExprEq ta A then some (b.inst a 0, B.inst a 0)
              else
                match defEq Γ ta A with
                | some (.sort ua) =>
                  if Nat.ble (ua.eval (v2PiVal U)) 8 then some (b.inst a 0, B.inst a 0) else none
                | _ => none
            | _, _ => none
          else none
        | _ => none
      | .app g a =>
        match whnf Γ g with
        | some (g', .forallE A B) =>
          match inf Γ a with
          | some ta =>
            if v2PiVExprEq ta A then some (.app g' a, B.inst a 0)
            else
              match defEq Γ ta A with
              | some (.sort ua) =>
                if Nat.ble (ua.eval (v2PiVal U)) 8 then some (.app g' a, B.inst a 0) else none
              | _ => none
          | none => none
        | _ => none
      | _ => none
    let defEqStruct (Γ : List VExpr) : VExpr → VExpr → Option VExpr
      | .app f1 a1, .app f2 a2 =>
        match defEq Γ f1 f2 with
        | some (.forallE A B) =>
          match defEq Γ a1 a2 with
          | some ta =>
            if v2PiVExprEq ta A then some (B.inst a1 0)
            else
              match defEq Γ ta A with
              | some (.sort ua) =>
                if Nat.ble (ua.eval (v2PiVal U)) 8 then some (B.inst a1 0) else none
              | _ => none
          | none => none
        | _ => none
      | .forallE A1 B1, .forallE A2 B2 =>
        match defEq Γ A1 A2 with
        | some (.sort u) =>
          if Nat.ble (u.eval (v2PiVal U)) 8 then
            match defEq (A1 :: Γ) B1 B2 with
            | some (.sort w) =>
              if Nat.ble (w.eval (v2PiVal U)) 8 then some (.sort (.imax u w)) else none
            | _ => none
          else none
        | _ => none
      | .lam A1 b1, .lam A2 b2 =>
        match defEq Γ A1 A2 with
        | some (.sort u) =>
          if Nat.ble (u.eval (v2PiVal U)) 8 then
            match defEq (A1 :: Γ) b1 b2 with
            | some B => some (.forallE A1 B)
            | none => none
          else none
        | _ => none
      | _, _ => none
    let defEqStepL (Γ : List VExpr) (e1 e2 : VExpr) : Option VExpr :=
      match whnf Γ e1 with
      | some (e1', T1) =>
        match defEq Γ e1' e2 with
        | some T2 =>
          if v2PiVExprEq T1 T2 then some T2
          else
            match defEq Γ T1 T2 with
            | some (.sort u) => if Nat.ble (u.eval (v2PiVal U)) 8 then some T2 else none
            | _ => none
        | none => none
      | none => none
    let defEqNext (Γ : List VExpr) (e1 e2 : VExpr) : Option VExpr :=
      if v2PiVExprEq e1 e2 then inf Γ e1
      else
        match defEqStruct Γ e1 e2 with
        | some T => some T
        | none =>
          match defEqStepL Γ e1 e2 with
          | some T => some T
          | none =>
            match whnf Γ e2 with
            | some (e2', T2) =>
              match defEq Γ e1 e2' with
              | some T1 =>
                if v2PiVExprEq T2 T1 then some T1
                else
                  match defEq Γ T2 T1 with
                  | some (.sort u) => if Nat.ble (u.eval (v2PiVal U)) 8 then some T1 else none
                  | _ => none
              | none => none
            | none => none
    (infNext, whnfNext, defEqNext)

@[expose] def v2PiCheckInfer (tab : V2PiSymTab) (U fuel : Nat) (Γ : List VExpr) (e : VExpr) :
    Option VExpr := (v2PiStep tab U fuel).1 Γ e

@[expose] def v2PiWhnf1 (tab : V2PiSymTab) (U fuel : Nat) (Γ : List VExpr) (e : VExpr) :
    Option (VExpr × VExpr) := (v2PiStep tab U fuel).2.1 Γ e

@[expose] def v2PiCheckDefEq (tab : V2PiSymTab) (U fuel : Nat) (Γ : List VExpr)
    (e1 e2 : VExpr) : Option VExpr := (v2PiStep tab U fuel).2.2 Γ e1 e2

/-- Default fuel for `v2PiCheckDecl` (handles nested apps, lambdas, forallEs, and multi-step
delta+beta reductions). -/
@[expose] def v2PiDefaultFuel : Nat := 16

/-- Decidable post-inductive `.defnDecl` / `.thmDecl` soundness checker over `tab : V2PiSymTab`:
checks `levelParams.Nodup`, safe definition (`v2PiIsSafeDef dv.safety`), clean `.letE`/`.proj`-free
translation `(ty', val')`, `ty' : Sort u` (`u ≤ 8`), and `val' : ty'` (up to typed delta/beta
definitional equality `v2PiCheckDefEq`)! -/
@[expose] def v2PiCheckDecl (tab : V2PiSymTab) : LkDecl → Bool
  | .defnDecl dv =>
    let lps := dv.toConstantVal.levelParams
    v2PiIsSafeDef dv.safety && v2PiNamesNodup lps &&
    match v2PiLkExprToVExpr lps dv.toConstantVal.type, v2PiLkExprToVExpr lps dv.value with
    | some ty', some val' =>
      match v2PiCheckInfer tab lps.length v2PiDefaultFuel [] ty',
            v2PiCheckInfer tab lps.length v2PiDefaultFuel [] val' with
      | some (.sort u), some tyV =>
        Nat.ble (u.eval (v2PiVal lps.length)) 8 &&
        if v2PiVExprEq tyV ty' then true
        else
          match v2PiCheckDefEq tab lps.length v2PiDefaultFuel [] tyV ty' with
          | some (.sort uw) => Nat.ble (uw.eval (v2PiVal lps.length)) 8
          | _ => false
      | _, _ => false
    | _, _ => false
  | .thmDecl tv =>
    let lps := tv.toConstantVal.levelParams
    v2PiNamesNodup lps &&
    match v2PiLkExprToVExpr lps tv.toConstantVal.type, v2PiLkExprToVExpr lps tv.value with
    | some ty', some val' =>
      match v2PiCheckInfer tab lps.length v2PiDefaultFuel [] ty',
            v2PiCheckInfer tab lps.length v2PiDefaultFuel [] val' with
      | some (.sort u), some tyV =>
        Nat.ble (u.eval (v2PiVal lps.length)) 8 &&
        if v2PiVExprEq tyV ty' then true
        else
          match v2PiCheckDefEq tab lps.length v2PiDefaultFuel [] tyV ty' with
          | some (.sort uw) => Nat.ble (uw.eval (v2PiVal lps.length)) 8
          | _ => false
      | _, _ => false
    | _, _ => false
  | _ => false

end

/-! ## 2. Soundness of `v2PiStep` / `v2PiCheckDecl` -/

private theorem pit_v2PiNamesNodup_nodup : ∀ {lps : List LkName}, v2PiNamesNodup lps = true →
    lps.Nodup
  | [], _ => .nil
  | a :: rest, h => by
    simp only [v2PiNamesNodup, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, pit_v2PiNamesNodup_nodup h.2⟩
    have hEq := h.1 a hm
    have hRefl : ∀ n, v2All5ZeroHypNameEq n n = true := by
      intro n; induction n with
      | anonymous => rfl
      | str _ _ ih => simp [v2All5ZeroHypNameEq, ih]
      | num _ _ ih => simp [v2All5ZeroHypNameEq, ih]
    rw [hRefl] at hEq; cases hEq

private theorem pit_isSafeDef_eq : ∀ {s : LkDefSafety}, v2PiIsSafeDef s = true → s = .safeDef
  | .safeDef, _ => rfl
  | .unsafeDef, h => by cases h
  | .partialDef, h => by cases h

private theorem pit_lookupParamIdx_eq : ∀ (lps : List LkName) (nm : LkName),
    v2PiLookupParamIdx lps nm = lkLookupParamIdx lps nm
  | [], _ => rfl
  | a :: rest, nm => by
    unfold v2PiLookupParamIdx lkLookupParamIdx
    cases h : v2All5ZeroHypNameEq a nm with
    | true =>
      have hEq := v2All5ZeroHypNameEq_eq h; subst hEq; simp
    | false =>
      have hNe : a ≠ nm := fun hEq => by
        subst hEq
        have hRefl : ∀ n, v2All5ZeroHypNameEq n n = true := by
          intro n; induction n with
          | anonymous => rfl
          | str _ _ ih => simp [v2All5ZeroHypNameEq, ih]
          | num _ _ ih => simp [v2All5ZeroHypNameEq, ih]
        rw [hRefl] at h; cases h
      simp [beq_eq_false_iff_ne.mpr hNe, pit_lookupParamIdx_eq rest nm]

private theorem pit_lkLevelToVLevel_eq (lps : List LkName) :
    ∀ l : LkLevel, v2PiLkLevelToVLevel lps l = lkLevelToVLevel lps l
  | .zero => rfl
  | .succ l => by simp [v2PiLkLevelToVLevel, lkLevelToVLevel, pit_lkLevelToVLevel_eq lps l]
  | .max a b => by
    simp only [v2PiLkLevelToVLevel, lkLevelToVLevel, pit_lkLevelToVLevel_eq lps a,
      pit_lkLevelToVLevel_eq lps b]
    cases lkLevelToVLevel lps a <;> cases lkLevelToVLevel lps b <;> rfl
  | .imax a b => by
    simp only [v2PiLkLevelToVLevel, lkLevelToVLevel, pit_lkLevelToVLevel_eq lps a,
      pit_lkLevelToVLevel_eq lps b]
    cases lkLevelToVLevel lps a <;> cases lkLevelToVLevel lps b <;> rfl
  | .param nm => by simp [v2PiLkLevelToVLevel, lkLevelToVLevel, pit_lookupParamIdx_eq lps nm]
  | .mvar _ => rfl

private theorem pit_lkLevelsToVLevels_eq (lps : List LkName) :
    ∀ ls : List LkLevel, v2PiLkLevelsToVLevels lps ls = lkLevelsToVLevels lps ls
  | [] => rfl
  | l :: rest => by
    simp only [v2PiLkLevelsToVLevels, lkLevelsToVLevels, pit_lkLevelToVLevel_eq lps l,
      pit_lkLevelsToVLevels_eq lps rest]
    cases lkLevelToVLevel lps l <;> cases lkLevelsToVLevels lps rest <;> rfl

private theorem pit_vLevelEq_eq : ∀ {a b : VLevel}, v2PiVLevelEq a b = true → a = b
  | .zero, .zero, _ => rfl
  | .succ a, .succ b, h => congrArg VLevel.succ (pit_vLevelEq_eq h)
  | .max a1 b1, .max a2 b2, h => by
    simp only [v2PiVLevelEq, Bool.and_eq_true] at h
    rw [pit_vLevelEq_eq h.1, pit_vLevelEq_eq h.2]
  | .imax a1 b1, .imax a2 b2, h => by
    simp only [v2PiVLevelEq, Bool.and_eq_true] at h
    rw [pit_vLevelEq_eq h.1, pit_vLevelEq_eq h.2]
  | .param i, .param j, h => congrArg VLevel.param (Nat.eq_of_beq_eq_true h)

private theorem pit_vLevelsEq_eq : ∀ {as bs : List VLevel}, v2PiVLevelsEq as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [v2PiVLevelsEq, Bool.and_eq_true] at h
    rw [pit_vLevelEq_eq h.1, pit_vLevelsEq_eq h.2]

private theorem pit_vExprEq_eq : ∀ {a b : VExpr}, v2PiVExprEq a b = true → a = b
  | .bvar i, .bvar j, h => congrArg VExpr.bvar (Nat.eq_of_beq_eq_true h)
  | .sort u, .sort v, h => congrArg VExpr.sort (pit_vLevelEq_eq h)
  | .const c1 ls1, .const c2 ls2, h => by
    simp only [v2PiVExprEq, Bool.and_eq_true] at h
    rw [v2All5ZeroHypVNameEq_eq h.1, pit_vLevelsEq_eq h.2]
  | .app f1 a1, .app f2 a2, h => by
    simp only [v2PiVExprEq, Bool.and_eq_true] at h
    rw [pit_vExprEq_eq h.1, pit_vExprEq_eq h.2]
  | .lam d1 b1, .lam d2 b2, h => by
    simp only [v2PiVExprEq, Bool.and_eq_true] at h
    rw [pit_vExprEq_eq h.1, pit_vExprEq_eq h.2]
  | .forallE d1 b1, .forallE d2 b2, h => by
    simp only [v2PiVExprEq, Bool.and_eq_true] at h
    rw [pit_vExprEq_eq h.1, pit_vExprEq_eq h.2]

private theorem pit_natListEq_eq : ∀ {as bs : List Nat}, v2PiNatListEq as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [v2PiNatListEq, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, pit_natListEq_eq h.2]

private theorem pit_vLevelWfB_iff (U : Nat) : ∀ (l : VLevel), v2PiVLevelWfB U l = true → l.WF U
  | .zero, _ => trivial
  | .succ l, h => pit_vLevelWfB_iff U l h
  | .max a b, h | .imax a b, h => by
    simp only [v2PiVLevelWfB, Bool.and_eq_true] at h
    exact ⟨pit_vLevelWfB_iff U a h.1, pit_vLevelWfB_iff U b h.2⟩
  | .param i, h => Nat.le_of_ble_eq_true h

private theorem pit_vLookup_getElem? : ∀ {Γ : List VExpr} {i : Nat} {A : VExpr},
    Γ[i]? = some A → VLookup Γ i (A.liftN (i + 1) 0)
  | [], _, _, h => by simp at h
  | a :: _, 0, A, h => by simp at h; subst h; exact .zero
  | _ :: rest, i + 1, A, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := pit_vLookup_getElem? h
    have hLift : (A.liftN (i + 1) 0).liftN 1 0 = A.liftN (i + 1 + 1) 0 :=
      VExpr.liftN_liftN_same A (i + 1) 1 0
    exact hLift ▸ .succ ih

private theorem pit_vExpr_instL_params (n : Nat) (ls : List VLevel) (hl : ls.length = n)
    (c : VName) : (VExpr.const c (VLevel.params n)).instL ls = .const c ls := by
  have hL : (VLevel.params n).map (VLevel.inst ls) = ls := by
    apply List.ext_getElem (by simp [VLevel.params, hl])
    intro i _ hi2
    simp [VLevel.params, VLevel.inst, List.getD, List.getElem?_eq_getElem hi2]
  simp [VExpr.instL, hL]

private theorem pit_lookup_mem {tab : V2PiSymTab} {nm : VName} {uv : Nat} {ty : VExpr}
    {oval : Option VExpr} (h : v2PiLookup tab nm = some (uv, ty, oval)) :
    (nm, uv, ty, oval) ∈ tab := by
  unfold v2PiLookup at h
  cases hf : tab.find? (fun e => v2All5ZeroHypVNameEq e.1 nm) with
  | none => rw [hf] at h; cases h
  | some e =>
    rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hEqNm : e.1 = nm := v2All5ZeroHypVNameEq_eq (by simpa using List.find?_some hf)
    rcases e with ⟨enm, euv, ety, eov⟩
    dsimp only at hEqNm h; subst hEqNm
    injection h with h1 h2; injection h2 with h2a h2b; subst h1 h2a h2b; exact hmem

private theorem pit_levelsOk1_props {U uvc : Nat} {ls : List VLevel}
    (h : v2PiLevelsOk1 U uvc ls = true) :
    ls.length = uvc ∧ (∀ l ∈ ls, l.WF U) ∧
    ls.map (VLevel.eval (v2PiVal U)) = List.replicate uvc 1 := by
  simp only [v2PiLevelsOk1, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1.1, fun l hl => pit_vLevelWfB_iff U l (h.1.2 l hl),
    pit_natListEq_eq h.2⟩

private theorem pit_step_sound {tab : V2PiSymTab} {budSub : VBudget} {env : Spec.VEnv}
    (hTab : v2PiSymTabInv tab budSub env) (U : Nat) :
    ∀ fuel : Nat,
      (∀ Γ e T, (v2PiStep tab U fuel).1 Γ e = some T →
        HasTypeB (fun k => k ≤ 8) budSub env U (v2PiVal U) Γ e T ∧
        e.WF U Γ.length ∧ e.hasConst (fun n => (env.constants n).isNone) = false) ∧
      (∀ Γ e e' T, (v2PiStep tab U fuel).2.1 Γ e = some (e', T) →
        IsDefEqB (fun k => k ≤ 8) budSub env U (v2PiVal U) Γ e e' T) ∧
      (∀ Γ e1 e2 T, (v2PiStep tab U fuel).2.2 Γ e1 e2 = some T →
        IsDefEqB (fun k => k ≤ 8) budSub env U (v2PiVal U) Γ e1 e2 T)
  | 0 =>
    ⟨fun _ _ _ h => by simp [v2PiStep] at h,
     fun _ _ _ _ h => by simp [v2PiStep] at h,
     fun _ _ _ _ h => by simp [v2PiStep] at h⟩
  | f + 1 => by
    obtain ⟨ihInf, ihWhnf, ihDef⟩ := pit_step_sound hTab U f
    have hArgCheck : ∀ {Γ : List VExpr} {a A B T : VExpr},
        (match (v2PiStep tab U f).1 Γ a with
         | some ta =>
           if v2PiVExprEq ta A then some (B.inst a 0)
           else
             match (v2PiStep tab U f).2.2 Γ ta A with
             | some (.sort ua) =>
               if Nat.ble (ua.eval (v2PiVal U)) 8 then some (B.inst a 0) else none
             | _ => none
         | none => none) = some T →
        HasTypeB (fun k => k ≤ 8) budSub env U (v2PiVal U) Γ a A ∧
        a.WF U Γ.length ∧ a.hasConst (fun n => (env.constants n).isNone) = false ∧
        T = B.inst a 0 := by
      intro Γ a A B T h
      cases hta : (v2PiStep tab U f).1 Γ a with
      | none => rw [hta] at h; cases h
      | some ta =>
        rw [hta] at h; dsimp only at h; obtain ⟨htA0, hwfA, hhcA⟩ := ihInf Γ a ta hta
        by_cases hEq : v2PiVExprEq ta A = true
        · rw [ite_eq_left hEq] at h; injection h with hT
          exact ⟨(pit_vExprEq_eq hEq) ▸ htA0, hwfA, hhcA, hT.symm⟩
        · rw [ite_eq_right hEq] at h
          cases hd : (v2PiStep tab U f).2.2 Γ ta A with
          | none => rw [hd] at h; cases h
          | some td =>
            rw [hd] at h; cases td with
            | sort ua =>
              dsimp only at h; split at h
              · rename_i hBua; injection h with hT
                exact ⟨.defeq (Nat.le_of_ble_eq_true hBua) (ihDef _ _ _ _ hd) htA0,
                  hwfA, hhcA, hT.symm⟩
              · cases h
            | _ => cases h
    refine ⟨?_, ?_, ?_⟩
    -- 1. `infNext`
    · intro Γ e T h; unfold v2PiStep at h; dsimp only at h
      cases e with
      | bvar i =>
        dsimp only at h
        cases hg : Γ[i]? with
        | none => rw [hg] at h; cases h
        | some A =>
          rw [hg] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          exact ⟨.bvar (pit_vLookup_getElem? hg), ⟨trivial, (List.getElem?_eq_some_iff.mp hg).1⟩,
            rfl⟩
      | sort l =>
        dsimp only at h; split at h
        · rename_i hc; simp only [Bool.and_eq_true] at hc
          injection h with hT; subst hT
          have hwf := pit_vLevelWfB_iff U l hc.1
          exact ⟨.sortDF hwf hwf (VLevel.equiv_refl l) (Nat.le_of_ble_eq_true hc.2),
            ⟨hwf, trivial⟩, rfl⟩
        · cases h
      | const c ls =>
        dsimp only at h
        cases hl : v2PiLookup tab c with
        | none => rw [hl] at h; cases h
        | some entry =>
          rcases entry with ⟨uvc, tyc, oval⟩; rw [hl] at h; dsimp only at h
          split at h
          · rename_i hok; injection h with hT; subst hT
            obtain ⟨hLen, hWf, hMap⟩ := pit_levelsOk1_props hok
            obtain ⟨hC, hOkC, _⟩ := hTab _ (pit_lookup_mem hl)
            exact ⟨.constDF hC hLen hLen hWf hWf (VLevel.listEquiv_refl ls) (hMap ▸ hOkC),
              ⟨hWf, trivial⟩, by simp [VExpr.hasConst, hC]⟩
          · cases h
      | lam A b =>
        dsimp only at h
        cases hsA : (v2PiStep tab U f).1 Γ A with
        | none => rw [hsA] at h; cases h
        | some sA =>
          rw [hsA] at h; cases sA with
          | sort u =>
            dsimp only at h; split at h
            · rename_i hBu; have hBu' : u.eval (v2PiVal U) ≤ 8 := Nat.le_of_ble_eq_true hBu
              cases hB : (v2PiStep tab U f).1 (A :: Γ) b with
              | none => rw [hB] at h; cases h
              | some B =>
                rw [hB] at h; injection h with hT; subst hT
                obtain ⟨htA, hwfA, hhcA⟩ := ihInf Γ A (.sort u) hsA
                obtain ⟨htB, hwfB, hhcB⟩ := ihInf (A :: Γ) b B hB
                exact ⟨.lamDF hBu' htA htB, ⟨⟨hwfA.1, hwfB.1⟩, ⟨hwfA.2, hwfB.2⟩⟩,
                  by simp [VExpr.hasConst, hhcA, hhcB]⟩
            · cases h
          | _ => cases h
      | forallE A B =>
        dsimp only at h
        cases hsA : (v2PiStep tab U f).1 Γ A with
        | none => rw [hsA] at h; cases h
        | some sA =>
          rw [hsA] at h; cases sA with
          | sort u =>
            dsimp only at h; split at h
            · rename_i hBu; have hBu' : u.eval (v2PiVal U) ≤ 8 := Nat.le_of_ble_eq_true hBu
              cases hsB : (v2PiStep tab U f).1 (A :: Γ) B with
              | none => rw [hsB] at h; cases h
              | some sB =>
                rw [hsB] at h; cases sB with
                | sort w =>
                  dsimp only at h; split at h
                  · rename_i hBw; have hBw' : w.eval (v2PiVal U) ≤ 8 := Nat.le_of_ble_eq_true hBw
                    injection h with hT; subst hT
                    obtain ⟨htA, hwfA, hhcA⟩ := ihInf Γ A (.sort u) hsA
                    obtain ⟨htB, hwfB, hhcB⟩ := ihInf (A :: Γ) B (.sort w) hsB
                    exact ⟨.forallEDF hBu' hBw' htA htB, ⟨⟨hwfA.1, hwfB.1⟩, ⟨hwfA.2, hwfB.2⟩⟩,
                      by simp [VExpr.hasConst, hhcA, hhcB]⟩
                  · cases h
                | _ => cases h
            · cases h
          | _ => cases h
      | app g a =>
        dsimp only at h
        cases htg : (v2PiStep tab U f).1 Γ g with
        | none => rw [htg] at h; cases h
        | some tg =>
          rw [htg] at h; obtain ⟨htG0, hwfG, hhcG⟩ := ihInf Γ g tg htg
          cases tg with
          | forallE A B =>
            dsimp only at h
            obtain ⟨htA, hwfA, hhcA, hTeq⟩ := hArgCheck h
            exact ⟨hTeq ▸ .appDF htG0 htA, ⟨⟨hwfG.1, hwfA.1⟩, ⟨hwfG.2, hwfA.2⟩⟩,
              by simp [VExpr.hasConst, hhcG, hhcA]⟩
          | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
            dsimp only at h
            cases hw : (v2PiStep tab U f).2.1 Γ _ with
            | none => rw [hw] at h; cases h
            | some p =>
              rcases p with ⟨e', te'⟩; rw [hw] at h; cases e' with
              | forallE A B =>
                cases te' with
                | sort u =>
                  dsimp only at h; split at h
                  · rename_i hBu
                    obtain ⟨htA, hwfA, hhcA, hTeq⟩ := hArgCheck h
                    exact ⟨hTeq ▸ .appDF (.defeq (Nat.le_of_ble_eq_true hBu) (ihWhnf _ _ _ _ hw)
                      htG0) htA, ⟨⟨hwfG.1, hwfA.1⟩, ⟨hwfG.2, hwfA.2⟩⟩,
                      by simp [VExpr.hasConst, hhcG, hhcA]⟩
                  · cases h
                | _ => cases h
              | _ => cases h
    -- 2. `whnfNext`
    · intro Γ e e' T h; unfold v2PiStep at h; dsimp only at h
      cases e with
      | const c ls =>
        dsimp only at h
        cases hl : v2PiLookup tab c with
        | none => rw [hl] at h; cases h
        | some entry =>
          rcases entry with ⟨uvc, tyc, oval⟩; rw [hl] at h; cases oval with
          | none => cases h
          | some valc =>
            dsimp only at h; split at h
            · rename_i hok; simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              obtain ⟨hLen, hWf, hMap⟩ := pit_levelsOk1_props hok
              obtain ⟨_, _, hDef⟩ := hTab _ (pit_lookup_mem hl)
              obtain ⟨hDf, hOkD⟩ := hDef valc rfl
              have hEx := IsDefEqB.extra (InBound := fun k => k ≤ 8) (Γ := Γ) (ls := ls)
                hDf hLen hWf (hMap ▸ hOkD)
              rwa [pit_vExpr_instL_params uvc ls hLen c] at hEx
            · cases h
      | app g a =>
        cases g with
        | lam A b =>
          dsimp only at h
          cases hsA : (v2PiStep tab U f).1 Γ A with
          | none => rw [hsA] at h; cases h
          | some sA =>
            rw [hsA] at h; cases sA with
            | sort u =>
              dsimp only at h; split at h
              · rename_i hBu; have hBu' : u.eval (v2PiVal U) ≤ 8 := Nat.le_of_ble_eq_true hBu
                cases hB : (v2PiStep tab U f).1 (A :: Γ) b with
                | none => rw [hB] at h; cases h
                | some B =>
                  cases hta : (v2PiStep tab U f).1 Γ a with
                  | none => rw [hB, hta] at h; cases h
                  | some ta =>
                    rw [hB, hta] at h; dsimp only at h
                    have htA := (ihInf Γ A (.sort u) hsA).1
                    have htb := (ihInf (A :: Γ) b B hB).1
                    have hta0 := (ihInf Γ a ta hta).1
                    by_cases hEq : v2PiVExprEq ta A = true
                    · rw [ite_eq_left hEq] at h
                      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
                      exact .beta hBu' htA htb ((pit_vExprEq_eq hEq) ▸ hta0)
                    · rw [ite_eq_right hEq] at h
                      cases hd : (v2PiStep tab U f).2.2 Γ ta A with
                      | none => rw [hd] at h; cases h
                      | some td =>
                        rw [hd] at h; cases td with
                        | sort ua =>
                          dsimp only at h; split at h
                          · rename_i hBua; simp only [Option.some.injEq, Prod.mk.injEq] at h
                            rcases h with ⟨rfl, rfl⟩
                            exact .beta hBu' htA htb
                              (.defeq (Nat.le_of_ble_eq_true hBua) (ihDef _ _ _ _ hd) hta0)
                          · cases h
                        | _ => cases h
              · cases h
            | _ => cases h
        | bvar _ | sort _ | const _ _ | app _ _ | forallE _ _ =>
          dsimp only at h
          cases hg : (v2PiStep tab U f).2.1 Γ _ with
          | none => rw [hg] at h; cases h
          | some p =>
            rcases p with ⟨g', tg⟩; rw [hg] at h; cases tg with
            | forallE A B =>
              cases hta : (v2PiStep tab U f).1 Γ a with
              | none => rw [hta] at h; cases h
              | some ta =>
                rw [hta] at h; dsimp only at h
                have hW := ihWhnf _ _ _ _ hg
                have hta0 := (ihInf Γ a ta hta).1
                by_cases hEq : v2PiVExprEq ta A = true
                · rw [ite_eq_left hEq] at h
                  simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
                  exact .appDF hW ((pit_vExprEq_eq hEq) ▸ hta0)
                · rw [ite_eq_right hEq] at h
                  cases hd : (v2PiStep tab U f).2.2 Γ ta A with
                  | none => rw [hd] at h; cases h
                  | some td =>
                    rw [hd] at h; cases td with
                    | sort ua =>
                      dsimp only at h; split at h
                      · rename_i hBua; simp only [Option.some.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl⟩
                        exact .appDF hW (.defeq (Nat.le_of_ble_eq_true hBua) (ihDef _ _ _ _ hd)
                          hta0)
                      · cases h
                    | _ => cases h
            | _ => cases h
      | bvar _ | sort _ | lam _ _ | forallE _ _ => cases h
    -- 3. `defEqNext`
    · intro Γ e1 e2 T h; unfold v2PiStep at h; dsimp only at h
      by_cases hEq : v2PiVExprEq e1 e2 = true
      · rw [ite_eq_left hEq] at h; rw [pit_vExprEq_eq hEq] at h ⊢
        exact (ihInf Γ e2 T h).1
      · rw [ite_eq_right hEq] at h
        split at h
        · rename_i Ts hSt; injection h with hEqT; subst hEqT
          cases e1 <;> cases e2 <;> try (dsimp only at hSt; cases hSt)
          · rename_i f1 a1 f2 a2; dsimp only at hSt
            cases hf : (v2PiStep tab U f).2.2 Γ f1 f2 with
            | none => rw [hf] at hSt; cases hSt
            | some tf =>
              rw [hf] at hSt; cases tf with
              | forallE A B =>
                cases ha : (v2PiStep tab U f).2.2 Γ a1 a2 with
                | none => rw [ha] at hSt; cases hSt
                | some ta =>
                  rw [ha] at hSt; dsimp only at hSt
                  by_cases he : v2PiVExprEq ta A = true
                  · rw [ite_eq_left he] at hSt; injection hSt with hT; subst hT
                    exact .appDF (ihDef _ _ _ _ hf) ((pit_vExprEq_eq he) ▸ ihDef _ _ _ _ ha)
                  · rw [ite_eq_right he] at hSt
                    cases hda : (v2PiStep tab U f).2.2 Γ ta A with
                    | none => rw [hda] at hSt; cases hSt
                    | some td =>
                      rw [hda] at hSt; cases td with
                      | sort ua =>
                        dsimp only at hSt; split at hSt
                        · rename_i hBua; injection hSt with hT; subst hT
                          exact .appDF (ihDef _ _ _ _ hf)
                            (.defeq (Nat.le_of_ble_eq_true hBua) (ihDef _ _ _ _ hda)
                              (ihDef _ _ _ _ ha))
                        · cases hSt
                      | _ => cases hSt
              | _ => cases hSt
          · rename_i A1 b1 A2 b2; dsimp only at hSt
            cases hA : (v2PiStep tab U f).2.2 Γ A1 A2 with
            | none => rw [hA] at hSt; cases hSt
            | some sA =>
              rw [hA] at hSt; cases sA with
              | sort u =>
                dsimp only at hSt; split at hSt
                · rename_i hBu
                  cases hb : (v2PiStep tab U f).2.2 (A1 :: Γ) b1 b2 with
                  | none => rw [hb] at hSt; cases hSt
                  | some B =>
                    rw [hb] at hSt; injection hSt with hT; subst hT
                    exact .lamDF (Nat.le_of_ble_eq_true hBu) (ihDef _ _ _ _ hA) (ihDef _ _ _ _ hb)
                · cases hSt
              | _ => cases hSt
          · rename_i A1 B1 A2 B2; dsimp only at hSt
            cases hA : (v2PiStep tab U f).2.2 Γ A1 A2 with
            | none => rw [hA] at hSt; cases hSt
            | some sA =>
              rw [hA] at hSt; cases sA with
              | sort u =>
                dsimp only at hSt; split at hSt
                · rename_i hBu
                  cases hB : (v2PiStep tab U f).2.2 (A1 :: Γ) B1 B2 with
                  | none => rw [hB] at hSt; cases hSt
                  | some sB =>
                    rw [hB] at hSt; cases sB with
                    | sort w =>
                      dsimp only at hSt; split at hSt
                      · rename_i hBw; injection hSt with hT; subst hT
                        exact .forallEDF (Nat.le_of_ble_eq_true hBu) (Nat.le_of_ble_eq_true hBw)
                          (ihDef _ _ _ _ hA) (ihDef _ _ _ _ hB)
                      · cases hSt
                    | _ => cases hSt
                · cases hSt
              | _ => cases hSt
        · split at h
          · rename_i TL hSL; injection h with hEqT; subst hEqT
            cases hw : (v2PiStep tab U f).2.1 Γ e1 with
            | none => rw [hw] at hSL; cases hSL
            | some p =>
              rcases p with ⟨e1', T1⟩; rw [hw] at hSL; dsimp only at hSL
              cases hd : (v2PiStep tab U f).2.2 Γ e1' e2 with
              | none => rw [hd] at hSL; cases hSL
              | some T2 =>
                rw [hd] at hSL; dsimp only at hSL
                by_cases he : v2PiVExprEq T1 T2 = true
                · rw [ite_eq_left he] at hSL; injection hSL with hT; subst hT
                  exact .trans ((pit_vExprEq_eq he) ▸ ihWhnf _ _ _ _ hw) (ihDef _ _ _ _ hd)
                · rw [ite_eq_right he] at hSL
                  cases hdt : (v2PiStep tab U f).2.2 Γ T1 T2 with
                  | none => rw [hdt] at hSL; cases hSL
                  | some td =>
                    rw [hdt] at hSL; cases td with
                    | sort u =>
                      dsimp only at hSL; split at hSL
                      · rename_i hBu; injection hSL with hT; subst hT
                        exact .trans (.defeq (Nat.le_of_ble_eq_true hBu) (ihDef _ _ _ _ hdt)
                          (ihWhnf _ _ _ _ hw)) (ihDef _ _ _ _ hd)
                      · cases hSL
                    | _ => cases hSL
          · cases hw : (v2PiStep tab U f).2.1 Γ e2 with
            | none => rw [hw] at h; cases h
            | some p =>
              rcases p with ⟨e2', T2⟩; rw [hw] at h; dsimp only at h
              cases hd : (v2PiStep tab U f).2.2 Γ e1 e2' with
              | none => rw [hd] at h; cases h
              | some T1 =>
                rw [hd] at h; dsimp only at h
                by_cases he : v2PiVExprEq T2 T1 = true
                · rw [ite_eq_left he] at h; injection h with hT; subst hT
                  exact .trans (ihDef _ _ _ _ hd)
                    (.symm ((pit_vExprEq_eq he) ▸ ihWhnf _ _ _ _ hw))
                · rw [ite_eq_right he] at h
                  cases hdt : (v2PiStep tab U f).2.2 Γ T2 T1 with
                  | none => rw [hdt] at h; cases h
                  | some td =>
                    rw [hdt] at h; cases td with
                    | sort u =>
                      dsimp only at h; split at h
                      · rename_i hBu; injection h with hT; subst hT
                        exact .trans (ihDef _ _ _ _ hd)
                          (.symm (.defeq (Nat.le_of_ble_eq_true hBu) (ihDef _ _ _ _ hdt)
                            (ihWhnf _ _ _ _ hw)))
                      · cases h
                    | _ => cases h

private theorem pit_lookupBVar_pushLam {Δ : VLCtx} {A : VExpr}
    (hbv : ∀ i < Δ.entries.length, Δ.lookupBVar i = some (.bvar i)) :
    ∀ i < (Δ.pushLam none A).entries.length, (Δ.pushLam none A).lookupBVar i = some (.bvar i) := by
  intro i hi; cases i with
  | zero => rfl
  | succ j =>
    have hj : j < Δ.entries.length := Nat.lt_of_succ_lt_succ hi
    have h := hbv j hj
    simp only [VLCtx.lookupBVar, VLCtx.pushLam, vLCtxLookupBVar] at h ⊢
    rw [h]; simp [VExpr.liftN]

private theorem pit_lkExprToVExpr_tr {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} :
    ∀ {e : LkExpr} {e' : VExpr}, v2PiLkExprToVExpr lps e = some e' →
      ∀ {Δ : VLCtx}, (∀ i < Δ.entries.length, Δ.lookupBVar i = some (.bvar i)) →
        e'.ClosedN Δ.entries.length → TrExprS env lkenv lps Δ e e'
  | .bvar i, e', h, Δ, hbv, hcl => by
    simp only [v2PiLkExprToVExpr, Option.some.injEq] at h; subst h
    exact .bvar (hbv i hcl)
  | .sort l, e', h, _, _, _ => by
    dsimp only [v2PiLkExprToVExpr] at h
    rw [pit_lkLevelToVLevel_eq] at h
    cases hl : lkLevelToVLevel lps l with
    | none => rw [hl] at h; cases h
    | some l' => rw [hl] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
                 exact .sort hl
  | .const nm ls, e', h, _, _, _ => by
    dsimp only [v2PiLkExprToVExpr] at h
    rw [pit_lkLevelsToVLevels_eq] at h
    cases hl : lkLevelsToVLevels lps ls with
    | none => rw [hl] at h; cases h
    | some ls' => rw [hl] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
                  exact .const hl
  | .app f a, e', h, Δ, hbv, hcl => by
    dsimp only [v2PiLkExprToVExpr] at h
    cases hf : v2PiLkExprToVExpr lps f with
    | none => rw [hf] at h; cases h
    | some f' =>
      cases ha : v2PiLkExprToVExpr lps a with
      | none => rw [hf, ha] at h; cases h
      | some a' =>
        rw [hf, ha] at h; injection h with he; subst he
        exact .app (pit_lkExprToVExpr_tr hf hbv hcl.1) (pit_lkExprToVExpr_tr ha hbv hcl.2)
  | .lam _ d b _, e', h, Δ, hbv, hcl => by
    dsimp only [v2PiLkExprToVExpr] at h
    cases hd : v2PiLkExprToVExpr lps d with
    | none => rw [hd] at h; cases h
    | some d' =>
      cases hb : v2PiLkExprToVExpr lps b with
      | none => rw [hd, hb] at h; cases h
      | some b' =>
        rw [hd, hb] at h; injection h with he; subst he
        exact .lam (pit_lkExprToVExpr_tr hd hbv hcl.1)
          (pit_lkExprToVExpr_tr hb (pit_lookupBVar_pushLam hbv) hcl.2)
  | .forallE _ d b _, e', h, Δ, hbv, hcl => by
    dsimp only [v2PiLkExprToVExpr] at h
    cases hd : v2PiLkExprToVExpr lps d with
    | none => rw [hd] at h; cases h
    | some d' =>
      cases hb : v2PiLkExprToVExpr lps b with
      | none => rw [hd, hb] at h; cases h
      | some b' =>
        rw [hd, hb] at h; injection h with he; subst he
        exact .forallE (pit_lkExprToVExpr_tr hd hbv hcl.1)
          (pit_lkExprToVExpr_tr hb (pit_lookupBVar_pushLam hbv) hcl.2)
  | .fvar _, _, h, _, _, _ | .mvar _, _, h, _, _, _ | .letE _ _ _ _ _, _, h, _, _, _
  | .lit _, _, h, _, _, _ | .mdata _ _, _, h, _, _, _ | .proj _ _ _, _, h, _, _, _ => by cases h

public theorem v2PiLkExprToVExpr_eq_trExprS {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} :
    ∀ {e : LkExpr} {e1 e2 : VExpr} {Δ : VLCtx},
      v2PiLkExprToVExpr lps e = some e1 → TrExprS env lkenv lps Δ e e2 →
      (∀ i < Δ.entries.length, Δ.lookupBVar i = some (.bvar i)) →
      (∀ i, Δ.entries.length ≤ i → Δ.lookupBVar i = none) → e1 = e2
  | .bvar i, e1, e2, Δ, h1, h2, hbv, hNone => by
    simp only [v2PiLkExprToVExpr, Option.some.injEq] at h1; subst h1
    cases h2 with
    | bvar hl =>
      by_cases hi : i < Δ.entries.length
      · rw [hbv i hi] at hl; exact Option.some.inj hl
      · rw [hNone i (Nat.le_of_not_lt hi)] at hl; cases hl
  | .sort l, e1, e2, _, h1, h2, _, _ => by
    cases h2 with
    | sort hl =>
      simp only [v2PiLkExprToVExpr, pit_lkLevelToVLevel_eq, hl, Option.map_some,
        Option.some.injEq] at h1; exact h1.symm
  | .const nm ls, e1, e2, _, h1, h2, _, _ => by
    cases h2 with
    | const hl =>
      simp only [v2PiLkExprToVExpr, pit_lkLevelsToVLevels_eq, hl, Option.map_some,
        Option.some.injEq] at h1; exact h1.symm
  | .app f a, e1, e2, Δ, h1, h2, hbv, hNone => by
    dsimp only [v2PiLkExprToVExpr] at h1
    cases hf : v2PiLkExprToVExpr lps f with
    | none => rw [hf] at h1; cases h1
    | some f' =>
      cases ha : v2PiLkExprToVExpr lps a with
      | none => rw [hf, ha] at h1; cases h1
      | some a' =>
        rw [hf, ha] at h1; injection h1 with hEq; subst hEq
        cases h2 with
        | app hf2 ha2 =>
          rw [v2PiLkExprToVExpr_eq_trExprS hf hf2 hbv hNone,
              v2PiLkExprToVExpr_eq_trExprS ha ha2 hbv hNone]
  | .lam _ d b _, e1, e2, Δ, h1, h2, hbv, hNone => by
    dsimp only [v2PiLkExprToVExpr] at h1
    cases hd : v2PiLkExprToVExpr lps d with
    | none => rw [hd] at h1; cases h1
    | some d' =>
      cases hb : v2PiLkExprToVExpr lps b with
      | none => rw [hd, hb] at h1; cases h1
      | some b' =>
        rw [hd, hb] at h1; injection h1 with hEq; subst hEq
        cases h2 with
        | lam hd2 hb2 =>
          rename_i ty2 _
          have hNone' : ∀ i, (Δ.pushLam none ty2).entries.length ≤ i →
              (Δ.pushLam none ty2).lookupBVar i = none := by
            intro i hi; cases i with
            | zero => simp [VLCtx.pushLam] at hi
            | succ j =>
              simp only [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar, List.length_cons] at hi ⊢
              have hj := hNone j (Nat.le_of_succ_le_succ hi)
              unfold VLCtx.lookupBVar at hj; rw [hj]; rfl
          rw [v2PiLkExprToVExpr_eq_trExprS hd hd2 hbv hNone,
              v2PiLkExprToVExpr_eq_trExprS hb hb2 (pit_lookupBVar_pushLam hbv) hNone']
  | .forallE _ d b _, e1, e2, Δ, h1, h2, hbv, hNone => by
    dsimp only [v2PiLkExprToVExpr] at h1
    cases hd : v2PiLkExprToVExpr lps d with
    | none => rw [hd] at h1; cases h1
    | some d' =>
      cases hb : v2PiLkExprToVExpr lps b with
      | none => rw [hd, hb] at h1; cases h1
      | some b' =>
        rw [hd, hb] at h1; injection h1 with hEq; subst hEq
        cases h2 with
        | forallE hd2 hb2 =>
          rename_i ty2 _
          have hNone' : ∀ i, (Δ.pushLam none ty2).entries.length ≤ i →
              (Δ.pushLam none ty2).lookupBVar i = none := by
            intro i hi; cases i with
            | zero => simp [VLCtx.pushLam] at hi
            | succ j =>
              simp only [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar, List.length_cons] at hi ⊢
              have hj := hNone j (Nat.le_of_succ_le_succ hi)
              unfold VLCtx.lookupBVar at hj; rw [hj]; rfl
          rw [v2PiLkExprToVExpr_eq_trExprS hd hd2 hbv hNone,
              v2PiLkExprToVExpr_eq_trExprS hb hb2 (pit_lookupBVar_pushLam hbv) hNone']
  | .fvar _, _, _, _, h1, _, _, _ | .mvar _, _, _, _, h1, _, _, _
  | .letE _ _ _ _ _, _, _, _, h1, _, _, _ | .lit _, _, _, _, h1, _, _, _
  | .mdata _ _, _, _, _, h1, _, _, _ | .proj _ _ _, _, _, _, h1, _, _, _ => by cases h1

public section

/-- **Soundness of `v2PiCheckDecl` (`v2PiCheckDecl_sound`):**
whenever `v2PiCheckDecl tab d = true` under `v2PiSymTabInv tab budSub env`, `d` is either a safe
`.defnDecl dv` or a `.thmDecl tv` whose universe parameters are `Nodup` and whose `(type, value)`
translate cleanly to `(ty', val')` satisfying `TrExprS`, `WF`, `hasConst = false`, and REAL
non-vacuous 13-rule `HasTypeB (fun k => k ≤ 8) budSub env lps.length (v2PiVal lps.length) [] val'
ty'`! -/
theorem v2PiCheckDecl_sound {tab : V2PiSymTab} {budSub : VBudget} {env : Spec.VEnv}
    {lkenvC : LkEnv} {d : LkDecl}
    (hTab : v2PiSymTabInv tab budSub env) (hChk : v2PiCheckDecl tab d = true) :
    (∃ dv ty' val', d = .defnDecl dv ∧ dv.safety = .safeDef ∧
      dv.toConstantVal.levelParams.Nodup ∧
      v2PiLkExprToVExpr dv.toConstantVal.levelParams dv.toConstantVal.type = some ty' ∧
      v2PiLkExprToVExpr dv.toConstantVal.levelParams dv.value = some val' ∧
      TrExprS env lkenvC dv.toConstantVal.levelParams .empty dv.toConstantVal.type ty' ∧
      TrExprS env lkenvC dv.toConstantVal.levelParams .empty dv.value val' ∧
      ty'.WF dv.toConstantVal.levelParams.length 0 ∧
      val'.WF dv.toConstantVal.levelParams.length 0 ∧
      ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
      val'.hasConst (fun n => (env.constants n).isNone) = false ∧
      HasTypeB (fun k => k ≤ 8) budSub env dv.toConstantVal.levelParams.length
        (v2PiVal dv.toConstantVal.levelParams.length) [] val' ty') ∨
    (∃ tv ty' val', d = .thmDecl tv ∧
      tv.toConstantVal.levelParams.Nodup ∧
      v2PiLkExprToVExpr tv.toConstantVal.levelParams tv.toConstantVal.type = some ty' ∧
      v2PiLkExprToVExpr tv.toConstantVal.levelParams tv.value = some val' ∧
      TrExprS env lkenvC tv.toConstantVal.levelParams .empty tv.toConstantVal.type ty' ∧
      TrExprS env lkenvC tv.toConstantVal.levelParams .empty tv.value val' ∧
      ty'.WF tv.toConstantVal.levelParams.length 0 ∧
      val'.WF tv.toConstantVal.levelParams.length 0 ∧
      ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
      val'.hasConst (fun n => (env.constants n).isNone) = false ∧
      HasTypeB (fun k => k ≤ 8) budSub env tv.toConstantVal.levelParams.length
        (v2PiVal tv.toConstantVal.levelParams.length) [] val' ty') := by
  have hEmpBv : ∀ i < VLCtx.empty.entries.length, VLCtx.empty.lookupBVar i = some (.bvar i) :=
    fun _ hi => nomatch hi
  have hClose : ∀ (lps : List LkName) (tyE valE : LkExpr),
      (match v2PiLkExprToVExpr lps tyE, v2PiLkExprToVExpr lps valE with
       | some ty', some val' =>
         match v2PiCheckInfer tab lps.length v2PiDefaultFuel [] ty',
               v2PiCheckInfer tab lps.length v2PiDefaultFuel [] val' with
         | some (.sort u), some tyV =>
           Nat.ble (u.eval (v2PiVal lps.length)) 8 &&
           if v2PiVExprEq tyV ty' then true
           else
             match v2PiCheckDefEq tab lps.length v2PiDefaultFuel [] tyV ty' with
             | some (.sort uw) => Nat.ble (uw.eval (v2PiVal lps.length)) 8
             | _ => false
         | _, _ => false
       | _, _ => false) = true →
      ∃ ty' val',
        v2PiLkExprToVExpr lps tyE = some ty' ∧ v2PiLkExprToVExpr lps valE = some val' ∧
        TrExprS env lkenvC lps .empty tyE ty' ∧ TrExprS env lkenvC lps .empty valE val' ∧
        ty'.WF lps.length 0 ∧ val'.WF lps.length 0 ∧
        ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
        val'.hasConst (fun n => (env.constants n).isNone) = false ∧
        HasTypeB (fun k => k ≤ 8) budSub env lps.length (v2PiVal lps.length) [] val' ty' := by
    intro lps tyE valE h
    cases hTy : v2PiLkExprToVExpr lps tyE with
    | none => rw [hTy] at h; cases h
    | some ty' =>
      cases hVal : v2PiLkExprToVExpr lps valE with
      | none => rw [hTy, hVal] at h; cases h
      | some val' =>
        rw [hTy, hVal] at h; dsimp only at h
        cases hIT : v2PiCheckInfer tab lps.length v2PiDefaultFuel [] ty' with
        | none => rw [hIT] at h; cases h
        | some sT =>
          cases sT with
          | sort u =>
            cases hIV : v2PiCheckInfer tab lps.length v2PiDefaultFuel [] val' with
            | none => rw [hIT, hIV] at h; cases h
            | some tyV =>
              rw [hIT, hIV] at h; simp only [Bool.and_eq_true] at h
              obtain ⟨hInf, _, hDef⟩ := pit_step_sound hTab lps.length v2PiDefaultFuel
              obtain ⟨_, hwfT, hhcT⟩ := hInf [] ty' (.sort u) hIT
              obtain ⟨htV, hwfV, hhcV⟩ := hInf [] val' tyV hIV
              have hHT : HasTypeB (fun k => k ≤ 8) budSub env lps.length (v2PiVal lps.length)
                  [] val' ty' := by
                by_cases he : v2PiVExprEq tyV ty' = true
                · exact (pit_vExprEq_eq he) ▸ htV
                · rw [ite_eq_right he] at h
                  cases hD : v2PiCheckDefEq tab lps.length v2PiDefaultFuel [] tyV ty' with
                  | none => rw [hD] at h; cases h.2
                  | some sD =>
                    rw [hD] at h; cases sD with
                    | sort uw =>
                      exact .defeq (Nat.le_of_ble_eq_true h.2) (hDef [] tyV ty' (.sort uw) hD) htV
                    | _ => cases h.2
              exact ⟨ty', val', rfl, rfl, pit_lkExprToVExpr_tr hTy hEmpBv hwfT.2,
                pit_lkExprToVExpr_tr hVal hEmpBv hwfV.2, hwfT, hwfV, hhcT, hhcV, hHT⟩
          | _ => rw [hIT] at h; cases h
  cases d with
  | defnDecl dv =>
    unfold v2PiCheckDecl at hChk; dsimp only at hChk
    have ⟨hA, hBody⟩ := Bool.and_eq_true_iff.mp hChk
    have ⟨hSf, hNdB⟩ := Bool.and_eq_true_iff.mp hA
    obtain ⟨ty', val', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      hClose dv.toConstantVal.levelParams dv.toConstantVal.type dv.value hBody
    exact Or.inl ⟨dv, ty', val', rfl, pit_isSafeDef_eq hSf, pit_v2PiNamesNodup_nodup hNdB,
      h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  | thmDecl tv =>
    unfold v2PiCheckDecl at hChk; dsimp only at hChk
    have ⟨hNdB, hBody⟩ := Bool.and_eq_true_iff.mp hChk
    obtain ⟨ty', val', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      hClose tv.toConstantVal.levelParams tv.toConstantVal.type tv.value hBody
    exact Or.inr ⟨tv, ty', val', rfl, pit_v2PiNamesNodup_nodup hNdB,
      h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  | _ => cases hChk

end

#assert_std3 V2PiSymTab
#assert_std3 v2PiVal
#assert_std3 v2PiSymTabInv
#assert_std3 v2PiNamesNodup
#assert_std3 v2PiIsSafeDef
#assert_std3 v2PiLookupParamIdx
#assert_std3 v2PiLkLevelToVLevel
#assert_std3 v2PiLkLevelsToVLevels
#assert_std3 v2PiVLevelEq
#assert_std3 v2PiVLevelsEq
#assert_std3 v2PiVExprEq
#assert_std3 v2PiNatListEq
#assert_std3 v2PiVLevelWfB
#assert_std3 v2PiLkExprToVExpr
#assert_std3 v2PiIndEntries
#assert_std3 v2PiDeclEntries
#assert_std3 v2PiLookup
#assert_std3 v2PiLevelsOk1
#assert_std3 v2PiStep
#assert_std3 v2PiCheckInfer
#assert_std3 v2PiWhnf1
#assert_std3 v2PiCheckDefEq
#assert_std3 v2PiDefaultFuel
#assert_std3 v2PiCheckDecl
#assert_std3 v2PiLkExprToVExpr_eq_trExprS
#assert_std3 v2PiCheckDecl_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndTc
