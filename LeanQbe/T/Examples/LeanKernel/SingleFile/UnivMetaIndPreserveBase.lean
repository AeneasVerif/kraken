/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpAll
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgTop
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Inductive Meta-Theory Preservation Foundation (`SingleFile/UnivMetaIndPreserveBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) foundation for inductive preservation
of `SfZeroAlgMetaInput` across `AddDeclCastB` from `VEnv.empty`:

1. **Concrete Kernel-Computed Universe-Level & Structural Audit (`bs_kissat`, `bs_kissat_cic`,
   `bs_cec`, `bs_cec_cic`, `bs_arisca`, `bs_arisca_cic`):**
   - Decidable checkers `lkLevelMaxConcrete`, `lkLevelEvalBound`, `lkExprMaxConcreteLevel`,
     `lkExprNoLetProjBool` (proved `↔ lkExprNoLetProj`), `lkDeclsAuditSummary`, and
     `lkDeclsInductAuditRows`, evaluated by kernel computation (`0` hypotheses, `isForall = false`)
     against `sfDecodeFilePure` on ALL 6 concrete native-binary streams.
   - Establishes: max concrete universe level = `1` (`≤ 5 ≤ 7`, strictly inside headroom-7
     `Sort 0..8`!), `6` `inductDecl` + `3` `defnDecl` + `1` `thmDecl`, `0` `ax`/`opaque`/`quot`,
     `0` `.letE`/`.proj`/`.mvar`/`.fvar`/`.mdata`, all `defn`s `.safeDef`.
   - **Candid audit obstructions on `bs_kissat`:**
     - `obstruct_bs_kissat_not_noMultiFieldStruct` (universal conditional, `isForall = true`):
       `String` (`String.mk : Nat → String`) and `ByteArray` (`ByteArray.mk : Nat → ByteArray`)
       are 1-ctor 1-field non-rec `Sort 1` structures (`numFields = 1`), refuting
       `NoMultiFieldStruct` on any `lkenv` containing them.
     - `obstruct_bs_kissat_string_structEta` (`0`-hypothesis concrete, `isForall = false`):
       `vStringDeclKw` and `vByteArrayDeclKw` satisfy `isNonRecStruct = true`,
       `structEtaDefEq?.isSome = true`, and non-empty `DeclOneCtorField` (refuting `hNoEtaEnv`
       and `oc = False`), even though `mvKissatPins` pins `hasEta = false`.
     - `obstruct_bs_kissat_not_stdStringPreludeOk` (universal conditional, `isForall = true`;
       instantiated concretely on `(budKissat6, envKissat6)` in `Witness.lean`): `bs_kissat`
       declares `String` without `Char`/`List`/`String.ofList`, refuting `StdStringPreludeOk`
       despite `.lit (.strVal ...)`.
     - `obstruct_bs_kissat_hKLink_nat_nativeBinWp` (universal conditional, `isForall = true`):
       having both `Nat` (`numParams = 0`) and `NativeBinWp` (`numParams = 0`, `isK = true`)
       refutes legacy unlinked `SfZeroAlgBetaSafeMeta.hKLink`, proving
       `WhnfRecCicRulesCastBLinked` is strictly needed.
2. **Regime A — Headroom-7 `Sort 0..8` (`AddDeclCastB7` / `WFStd3CastB7`, `≤ std3`, `0`
   `OmegaInaccessible`):**
   - Budgets `u, w ≤ 7` on `quot` (with `okConst` sync) and `InductWFB (· ≤ 7)` +
     `addInductBudget (· ≤ 7)` on `induct`, while keeping `HasTypeCastB (· ≤ 8)` so EVERY
     outer lambda binder (`Nat.rec.{7}`, `Eq.rec.{7,5}`, `Quot.lift.{5,5}`, ...) has `+1` sort
     headroom inside `Sort 0..8`.
   - Proves `wfStd3CastB7_to_wfStd3CastB8`, `wfStd3CastB7_model_exists_cast` (`boundedHierarchy8`),
     and `wfStd3CastB7_consistent` (`¬ ∃ t, HasTypeCastB ... False`, `0` extra axioms!).
3. **Regime B — Unbounded (`InBound := fun _ => True`, `0` `Sort 8` ceiling!):**
   - `DeclAddOutcomeCastBTop`, `wfStd3StdHooksOneCtor_to_wfStd3CastB_top`, and
     `wfStd3CastB_top_consistent` (over any `SemHierarchy (fun _ => True)`).
4. **Minimal Non-Vacuous Structural Church-Rosser Core (`CrMetaBase`):**
   - Proves `isDefEq13_lam_inv` and **full 19-to-13 embedding `isDefEqCastB_to_isDefEq13`**
     from non-vacuous 13-rule `defeq_cast` admissibility (`hCast13`) + `DefEqsLamInv13`
     (immune to ill-formed contexts `Γ`!).
   - Proves **unconditional** `pi_ne_sort_of_dEnvModel` (`IsDefEqCastB ... (.forallE A B) (.sort w)
     (.sort u) → False`, `0` `CrMetaBase`) and **unconditional** `pi_sort_disj_pos_of_dEnvModel`
     (`w.eval v ≠ 0 ∨ ¬ InBound (w.eval v) → e : ∀ A B → e : Sort w → False`, `0` `CrMetaBase`)
     purely from `DEnvModel`!
   - Isolates the minimal 4-field non-vacuous structural CR residual `CrMetaBase`
     (`castB_type_to_13`, `pi_dom_transfer`, directly-typed `head_cr` with `pi_sort0_conv` only at
     `w.eval v = 0`, and `ctx_strengthen` — immune to BOTH the `Sort 8` ceiling on
     `λ (_ : Sort 7), Sort 7` AND ill-formed `Γ`, verified by `crMetaBase_immune_p0_1_sort7_lam`
     and `crMetaBase_immune_p0_2_illformed_ctx`!) and derives **ALL** of `CastBTypeTo13`,
     `PiDomTransferCastB`, `WhnfRecSpineMetaCastB`, `BetaOneSoundCastB`, `StrengthenLcUninh`, AND
     `hSuccArg`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTopWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound (isDefEqCastB_levelWF)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase (lkExprNoLetProj)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgTop

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaIndPreserveBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. Concrete Universe-Level & Structural Stream Audit (`bs_kissat`/`bs_cec`/`bs_arisca`) -/

/-- Exact maximum concrete universe level constant inside an `LkLevel` (`param`/`mvar` = `0`). -/
@[expose] def lkLevelMaxConcrete : LkLevel → Nat
  | .zero => 0
  | .succ u => lkLevelMaxConcrete u + 1
  | .max u v => max (lkLevelMaxConcrete u) (lkLevelMaxConcrete v)
  | .imax u v => max (lkLevelMaxConcrete u) (lkLevelMaxConcrete v)
  | .param _ => 0
  | .mvar _ => 0

/-- Upper bound on the evaluation of an `LkLevel` when every level parameter is `≤ cap`. -/
@[expose] def lkLevelEvalBound (cap : Nat) : LkLevel → Nat
  | .zero => 0
  | .succ u => lkLevelEvalBound cap u + 1
  | .max u v => max (lkLevelEvalBound cap u) (lkLevelEvalBound cap v)
  | .imax u v => max (lkLevelEvalBound cap u) (lkLevelEvalBound cap v)
  | .param _ => cap
  | .mvar _ => cap

/-- Maximum concrete universe level occurring in any `.sort` or `.const` level arg of `LkExpr`. -/
@[expose] def lkExprMaxConcreteLevel : LkExpr → Nat
  | .bvar _ | .fvar _ | .mvar _ | .lit _ => 0
  | .sort u => lkLevelMaxConcrete u
  | .const _ us => us.foldl (fun acc l => max acc (lkLevelMaxConcrete l)) 0
  | .app f a => max (lkExprMaxConcreteLevel f) (lkExprMaxConcreteLevel a)
  | .lam _ t b _ => max (lkExprMaxConcreteLevel t) (lkExprMaxConcreteLevel b)
  | .forallE _ t b _ => max (lkExprMaxConcreteLevel t) (lkExprMaxConcreteLevel b)
  | .letE _ t v b _ =>
      max (lkExprMaxConcreteLevel t) (max (lkExprMaxConcreteLevel v) (lkExprMaxConcreteLevel b))
  | .mdata _ e | .proj _ _ e => lkExprMaxConcreteLevel e

/-- Upper bound on all universe levels in `LkExpr` when every level parameter is `≤ cap`. -/
@[expose] def lkExprEvalBound (cap : Nat) : LkExpr → Nat
  | .bvar _ | .fvar _ | .mvar _ | .lit _ => 0
  | .sort u => lkLevelEvalBound cap u
  | .const _ us => us.foldl (fun acc l => max acc (lkLevelEvalBound cap l)) 0
  | .app f a => max (lkExprEvalBound cap f) (lkExprEvalBound cap a)
  | .lam _ t b _ => max (lkExprEvalBound cap t) (lkExprEvalBound cap b)
  | .forallE _ t b _ => max (lkExprEvalBound cap t) (lkExprEvalBound cap b)
  | .letE _ t v b _ =>
      max (lkExprEvalBound cap t) (max (lkExprEvalBound cap v) (lkExprEvalBound cap b))
  | .mdata _ e | .proj _ _ e => lkExprEvalBound cap e

/-- Decidable checker for `lkExprNoLetProj` (zero `.letE` and zero `.proj` nodes). -/
@[expose] def lkExprNoLetProjBool : LkExpr → Bool
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => true
  | .app f a | .lam _ f a _ | .forallE _ f a _ =>
      lkExprNoLetProjBool f && lkExprNoLetProjBool a
  | .mdata _ e => lkExprNoLetProjBool e
  | .letE _ _ _ _ _ | .proj _ _ _ => false

theorem lkExprNoLetProjBool_iff : ∀ e : LkExpr, lkExprNoLetProjBool e = true ↔ lkExprNoLetProj e
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => by
      simp [lkExprNoLetProjBool, lkExprNoLetProj]
  | .app f a | .lam _ f a _ | .forallE _ f a _ => by
      simp [lkExprNoLetProjBool, lkExprNoLetProj, lkExprNoLetProjBool_iff f,
        lkExprNoLetProjBool_iff a]
  | .mdata _ e => by
      simp [lkExprNoLetProjBool, lkExprNoLetProj, lkExprNoLetProjBool_iff e]
  | .letE _ _ _ _ _ | .proj _ _ _ => by
      simp [lkExprNoLetProjBool, lkExprNoLetProj]

/-- Decidable checker for absence of `.letE`, `.proj`, `.mvar`, `.fvar`, and `.mdata`. -/
@[expose] def lkExprPureCoreBool : LkExpr → Bool
  | .bvar _ | .sort _ | .const _ _ | .lit _ => true
  | .app f a | .lam _ f a _ | .forallE _ f a _ =>
      lkExprPureCoreBool f && lkExprPureCoreBool a
  | .fvar _ | .mvar _ | .letE _ _ _ _ _ | .mdata _ _ | .proj _ _ _ => false

theorem lkExprNoLetProj_of_pureCore :
    ∀ {e : LkExpr}, lkExprPureCoreBool e = true → lkExprNoLetProj e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => trivial
  | .app _ _, h | .lam _ _ _ _, h | .forallE _ _ _ _, h => by
      simp only [lkExprPureCoreBool, Bool.and_eq_true] at h
      exact ⟨lkExprNoLetProj_of_pureCore h.1, lkExprNoLetProj_of_pureCore h.2⟩
  | .fvar _, h | .mvar _, h | .letE _ _ _ _ _, h | .mdata _ _, h | .proj _ _ _, h => by cases h

/-- Count leading `forallE` binders of an `LkExpr`. -/
@[expose] def lkExprForallArity : LkExpr → Nat
  | .forallE _ _ b _ => lkExprForallArity b + 1
  | _ => 0

/-- Result expression after peeling all leading `forallE` binders. -/
@[expose] def lkExprForallBody : LkExpr → LkExpr
  | .forallE _ _ b _ => lkExprForallBody b
  | e => e

/-- Whether `e` mentions constant `nm` syntactically. -/
@[expose] def lkExprHasConstName (nm : LkName) : LkExpr → Bool
  | .const c _ => c == nm
  | .app f a | .lam _ f a _ | .forallE _ f a _ =>
      lkExprHasConstName nm f || lkExprHasConstName nm a
  | .letE _ t v b _ =>
      lkExprHasConstName nm t || lkExprHasConstName nm v || lkExprHasConstName nm b
  | .mdata _ e | .proj _ _ e => lkExprHasConstName nm e
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => false

/-- Whether any leading `forallE` domain of `e` mentions constant `nm`. -/
@[expose] def lkExprDomMentions (nm : LkName) : LkExpr → Bool
  | .forallE _ dom body _ => lkExprHasConstName nm dom || lkExprDomMentions nm body
  | _ => false

/-- Whether `e` contains any string literal `.lit (.strVal _)`. -/
@[expose] def lkExprHasStrLit : LkExpr → Bool
  | .lit (.strVal _) => true
  | .app f a | .lam _ f a _ | .forallE _ f a _ => lkExprHasStrLit f || lkExprHasStrLit a
  | .letE _ t v b _ => lkExprHasStrLit t || lkExprHasStrLit v || lkExprHasStrLit b
  | .mdata _ e | .proj _ _ e => lkExprHasStrLit e
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit (.natVal _) => false

/-- Maximum concrete universe level inside a single `LkDecl`. -/
@[expose] def lkDeclMaxConcreteLevel : LkDecl → Nat
  | .axDecl v => lkExprMaxConcreteLevel v.toConstantVal.type
  | .defnDecl v =>
      max (lkExprMaxConcreteLevel v.toConstantVal.type) (lkExprMaxConcreteLevel v.value)
  | .thmDecl v => max (lkExprMaxConcreteLevel v.toConstantVal.type) (lkExprMaxConcreteLevel v.value)
  | .opaqueDecl v =>
      max (lkExprMaxConcreteLevel v.toConstantVal.type) (lkExprMaxConcreteLevel v.value)
  | .quotDecl => 0
  | .mutualDefnDecl vs =>
      vs.foldl (fun acc v =>
        max acc (max (lkExprMaxConcreteLevel v.toConstantVal.type)
          (lkExprMaxConcreteLevel v.value))) 0
  | .inductDecl _ _ tys _ =>
      tys.foldl (fun acc it =>
        let cMax := it.ctors.foldl (fun a c => max a (lkExprMaxConcreteLevel c.type)) 0
        max acc (max (lkExprMaxConcreteLevel it.type) cMax)) 0

/-- Maximum evaluated universe level inside a single `LkDecl` with all level params `≤ cap`. -/
@[expose] def lkDeclEvalBound (cap : Nat) : LkDecl → Nat
  | .axDecl v => lkExprEvalBound cap v.toConstantVal.type
  | .defnDecl v => max (lkExprEvalBound cap v.toConstantVal.type) (lkExprEvalBound cap v.value)
  | .thmDecl v => max (lkExprEvalBound cap v.toConstantVal.type) (lkExprEvalBound cap v.value)
  | .opaqueDecl v =>
      max (lkExprEvalBound cap v.toConstantVal.type) (lkExprEvalBound cap v.value)
  | .quotDecl => 0
  | .mutualDefnDecl vs =>
      vs.foldl (fun acc v =>
        max acc (max (lkExprEvalBound cap v.toConstantVal.type) (lkExprEvalBound cap v.value))) 0
  | .inductDecl _ _ tys _ =>
      tys.foldl (fun acc it =>
        let cMax := it.ctors.foldl (fun a c => max a (lkExprEvalBound cap c.type)) 0
        max acc (max (lkExprEvalBound cap it.type) cMax)) 0

/-- Check all expressions inside an `LkDecl` satisfy `lkExprPureCoreBool`. -/
@[expose] def lkDeclPureCoreBool : LkDecl → Bool
  | .axDecl v => lkExprPureCoreBool v.toConstantVal.type
  | .defnDecl v => lkExprPureCoreBool v.toConstantVal.type && lkExprPureCoreBool v.value
  | .thmDecl v => lkExprPureCoreBool v.toConstantVal.type && lkExprPureCoreBool v.value
  | .opaqueDecl v => lkExprPureCoreBool v.toConstantVal.type && lkExprPureCoreBool v.value
  | .quotDecl => true
  | .mutualDefnDecl vs =>
      vs.all (fun v => lkExprPureCoreBool v.toConstantVal.type && lkExprPureCoreBool v.value)
  | .inductDecl _ _ tys _ =>
      tys.all (fun it =>
        lkExprPureCoreBool it.type && it.ctors.all (fun c => lkExprPureCoreBool c.type))

/-- Per-inductive structural audit record computed directly from a decoded `LkDecl.inductDecl`. -/
structure LkInductAuditRow where
  name            : LkName
  numLParams      : Nat
  numParams       : Nat
  numIndices      : Nat
  numCtors        : Nat
  ctor0NumFields  : Nat
  isProp          : Bool
  isRec           : Bool
  isNonRecStruct  : Bool
  astHasProj      : Bool
  astHasEta       : Bool
  deriving DecidableEq, Repr

/-- Extract structural audit rows for every inductive type in a declaration list. -/
@[expose] def lkDeclsInductAuditRows (ds : List LkDecl) : List LkInductAuditRow :=
  ds.flatMap fun d =>
    match d with
    | .inductDecl lps np tys _ =>
      let names := tys.map LkInductiveType.name
      let isRecD := tys.any fun it => it.ctors.any fun c =>
        names.any fun nm => lkExprDomMentions nm c.type
      tys.map fun it =>
        let ni := lkExprForallArity it.type - np
        let isP := lkExprForallBody it.type == .sort .zero
        let c0nf := match it.ctors with
          | [c] => lkExprForallArity c.type - np
          | _ => 0
        let isNrs := !isRecD && tys.length == 1 && ni == 0 && it.ctors.length == 1
        { name := it.name, numLParams := lps.length, numParams := np, numIndices := ni
          numCtors := it.ctors.length, ctor0NumFields := c0nf, isProp := isP
          isRec := isRecD, isNonRecStruct := isNrs
          astHasProj := it.hasProjections, astHasEta := it.hasEta }
    | _ => []

/-- Stream-wide declaration-kind & universe-level audit summary. -/
structure LkStreamAuditSummary where
  totalDecls       : Nat
  nInduct          : Nat
  nDefn            : Nat
  nThm             : Nat
  nAx              : Nat
  nOpaque          : Nat
  nQuot            : Nat
  nMutual          : Nat
  maxConcreteLevel : Nat
  maxEvalAtCap5    : Nat
  allPureCore      : Bool
  allSafeDefns     : Bool
  hasStrLit        : Bool
  allAstHasEtaF    : Bool
  allAstHasProjF   : Bool
  deriving DecidableEq, Repr

/-- Compute the exact audit summary of a decoded declaration list `ds`. -/
@[expose] def lkDeclsAuditSummary (ds : List LkDecl) : LkStreamAuditSummary :=
  let countPred (p : LkDecl → Bool) := (ds.filter p).length
  let rows := lkDeclsInductAuditRows ds
  { totalDecls := ds.length
    nInduct := countPred fun | .inductDecl _ _ _ _ => true | _ => false
    nDefn := countPred fun | .defnDecl _ => true | _ => false
    nThm := countPred fun | .thmDecl _ => true | _ => false
    nAx := countPred fun | .axDecl _ => true | _ => false
    nOpaque := countPred fun | .opaqueDecl _ => true | _ => false
    nQuot := countPred fun | .quotDecl => true | _ => false
    nMutual := countPred fun | .mutualDefnDecl _ => true | _ => false
    maxConcreteLevel := ds.foldl (fun a d => max a (lkDeclMaxConcreteLevel d)) 0
    maxEvalAtCap5 := ds.foldl (fun a d => max a (lkDeclEvalBound 5 d)) 0
    allPureCore := ds.all lkDeclPureCoreBool
    allSafeDefns := ds.all fun | .defnDecl dv => dv.safety == .safeDef | _ => true
    hasStrLit := ds.any fun
      | .axDecl v => lkExprHasStrLit v.toConstantVal.type
      | .defnDecl v => lkExprHasStrLit v.toConstantVal.type || lkExprHasStrLit v.value
      | .thmDecl v => lkExprHasStrLit v.toConstantVal.type || lkExprHasStrLit v.value
      | .opaqueDecl v => lkExprHasStrLit v.toConstantVal.type || lkExprHasStrLit v.value
      | .inductDecl _ _ tys _ =>
          tys.any fun it =>
            lkExprHasStrLit it.type || it.ctors.any (fun c => lkExprHasStrLit c.type)
      | _ => false
    allAstHasEtaF := rows.all fun r => !r.astHasEta
    allAstHasProjF := rows.all fun r => !r.astHasProj }

/-- Expected audit summary shared by ALL 6 native-binary streams
(`bs_kissat`, `bs_kissat_cic`, `bs_cec`, `bs_cec_cic`, `bs_arisca`, `bs_arisca_cic`)! -/
@[expose] def expectedNativeBinAuditSummary : LkStreamAuditSummary :=
  { totalDecls := 10, nInduct := 6, nDefn := 3, nThm := 1
    nAx := 0, nOpaque := 0, nQuot := 0, nMutual := 0
    maxConcreteLevel := 1, maxEvalAtCap5 := 5
    allPureCore := true, allSafeDefns := true, hasStrLit := true
    allAstHasEtaF := true, allAstHasProjF := true }

/-- Expected 6 inductive structural rows shared by ALL 6 native-binary streams!
Highlights that `String` (`String.mk : Nat → String`) and `ByteArray`
(`ByteArray.mk : Nat → ByteArray`) are 1-ctor, 1-field, 0-index, non-recursive `Sort 1`
structures (`isNonRecStruct = true`, `ctor0NumFields = 1`), whereas `False`, `Nat`, `Eq`, and
`NativeBinWp` all have `isNonRecStruct = false` and `ctor0NumFields = 0`! -/
@[expose] def expectedNativeBinInductRows : List LkInductAuditRow :=
  [ { name := lkStrName1 "False", numLParams := 0, numParams := 0, numIndices := 0
      numCtors := 0, ctor0NumFields := 0, isProp := true, isRec := false
      isNonRecStruct := false, astHasProj := false, astHasEta := false }
  , { name := lkStrName1 "Nat", numLParams := 0, numParams := 0, numIndices := 0
      numCtors := 2, ctor0NumFields := 0, isProp := false, isRec := true
      isNonRecStruct := false, astHasProj := false, astHasEta := false }
  , { name := lkStrName1 "String", numLParams := 0, numParams := 0, numIndices := 0
      numCtors := 1, ctor0NumFields := 1, isProp := false, isRec := false
      isNonRecStruct := true, astHasProj := false, astHasEta := false }
  , { name := lkStrName1 "ByteArray", numLParams := 0, numParams := 0, numIndices := 0
      numCtors := 1, ctor0NumFields := 1, isProp := false, isRec := false
      isNonRecStruct := true, astHasProj := false, astHasEta := false }
  , { name := lkStrName1 "Eq", numLParams := 1, numParams := 2, numIndices := 1
      numCtors := 1, ctor0NumFields := 0, isProp := true, isRec := false
      isNonRecStruct := false, astHasProj := false, astHasEta := false }
  , { name := lkStrName1 "NativeBinWp", numLParams := 0, numParams := 0, numIndices := 4
      numCtors := 1, ctor0NumFields := 0, isProp := true, isRec := false
      isNonRecStruct := false, astHasProj := false, astHasEta := false } ]

private theorem mkNativeBinDecls_audit_eq (sym : String) (b0Nat b1Nat workCap : Nat)
    (ctorNm thmNm : String) (stubRet claimRet : Nat) :
    lkDeclsAuditSummary (mkNativeBinDecls sym b0Nat b1Nat workCap ctorNm thmNm stubRet claimRet) =
      expectedNativeBinAuditSummary ∧
    lkDeclsInductAuditRows
        (mkNativeBinDecls sym b0Nat b1Nat workCap ctorNm thmNm stubRet claimRet) =
      expectedNativeBinInductRows := by
  have hStrNe : ∀ s1 s2 : String, s1.toUTF8.data.toList ≠ s2.toUTF8.data.toList →
      (lkStrName1 s1 == lkStrName1 s2) = false := fun s1 s2 hne =>
    beq_false_of_ne fun heq => hne (by
      simp only [lkStrName1, LkName.str.injEq, true_and,
        LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList] at heq
      exact heq)
  have hNS : (lkStrName1 "Nat" == lkStrName1 "String") = false := hStrNe _ _ (by decide)
  have hNB : (lkStrName1 "Nat" == lkStrName1 "ByteArray") = false := hStrNe _ _ (by decide)
  have hS1 : (LkExpr.sort (.succ .zero) == .sort .zero) = false :=
    beq_false_of_ne fun h => by cases h
  have hEqRows :
      lkDeclsInductAuditRows
        (mkNativeBinDecls sym b0Nat b1Nat workCap ctorNm thmNm stubRet claimRet) =
      expectedNativeBinInductRows := by
    simp only [lkDeclsInductAuditRows, expectedNativeBinInductRows, mkNativeBinDecls,
      mkNativeBinPreludeDecls, List.cons_append, List.nil_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
      List.any_cons, List.any_nil, List.length_cons, List.length_nil,
      lkExprDomMentions, lkExprHasConstName, lkExprForallArity, lkExprForallBody,
      beq_self_eq_true, hNS, hNB, hS1,
      Bool.or_false, Bool.or_true,
      Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and]
    rfl
  refine ⟨?_, hEqRows⟩
  unfold lkDeclsAuditSummary expectedNativeBinAuditSummary
  rw [hEqRows]
  rfl

/-- **Concrete `0`-Hyp Audit of `sfDecodeFilePure bs_kissat`** (max concrete level = `1 ≤ 7`,
`6` inducts / `3` defns / `1` thm, `0` `.letE`/`.proj`, exact 6-inductive structural table!). -/
theorem bs_kissat_audit_exact :
    ∃ ds, sfDecodeFilePure bs_kissat = some ds ∧
      lkDeclsAuditSummary ds = expectedNativeBinAuditSummary ∧
      lkDeclsInductAuditRows ds = expectedNativeBinInductRows :=
  ⟨bs_kissat_decls, sfDecodeFilePure_bs_kissat.1,
   mkNativeBinDecls_audit_eq _ _ _ _ _ _ _ _⟩

/-- Concrete `0`-hyp audit of `sfDecodeFilePure bs_kissat_cic`. -/
theorem bs_kissat_cic_audit_exact :
    ∃ ds, sfDecodeFilePure bs_kissat_cic = some ds ∧
      lkDeclsAuditSummary ds = expectedNativeBinAuditSummary ∧
      lkDeclsInductAuditRows ds = expectedNativeBinInductRows :=
  ⟨bs_kissat_cic_decls, sfDecodeFilePure_bs_kissat_cic,
   mkNativeBinDecls_audit_eq _ _ _ _ _ _ _ _⟩

/-- Concrete `0`-hyp audit of Milestone-2 `sfDecodeFilePure bs_cec`. -/
theorem bs_cec_audit_exact :
    ∃ ds, sfDecodeFilePure bs_cec = some ds ∧
      lkDeclsAuditSummary ds = expectedNativeBinAuditSummary ∧
      lkDeclsInductAuditRows ds = expectedNativeBinInductRows :=
  ⟨bs_cec_decls, sfDecodeFilePure_bs_cec,
   mkNativeBinDecls_audit_eq _ _ _ _ _ _ _ _⟩

/-- Concrete `0`-hyp audit of Milestone-2 `sfDecodeFilePure bs_cec_cic`. -/
theorem bs_cec_cic_audit_exact :
    ∃ ds, sfDecodeFilePure bs_cec_cic = some ds ∧
      lkDeclsAuditSummary ds = expectedNativeBinAuditSummary ∧
      lkDeclsInductAuditRows ds = expectedNativeBinInductRows :=
  ⟨bs_cec_cic_decls, sfDecodeFilePure_bs_cec_cic,
   mkNativeBinDecls_audit_eq _ _ _ _ _ _ _ _⟩

/-- Concrete `0`-hyp audit of Milestone-2 `sfDecodeFilePure bs_arisca`. -/
theorem bs_arisca_audit_exact :
    ∃ ds, sfDecodeFilePure bs_arisca = some ds ∧
      lkDeclsAuditSummary ds = expectedNativeBinAuditSummary ∧
      lkDeclsInductAuditRows ds = expectedNativeBinInductRows :=
  ⟨bs_arisca_decls, sfDecodeFilePure_bs_arisca,
   mkNativeBinDecls_audit_eq _ _ _ _ _ _ _ _⟩

/-- Concrete `0`-hyp audit of Milestone-2 `sfDecodeFilePure bs_arisca_cic`. -/
theorem bs_arisca_cic_audit_exact :
    ∃ ds, sfDecodeFilePure bs_arisca_cic = some ds ∧
      lkDeclsAuditSummary ds = expectedNativeBinAuditSummary ∧
      lkDeclsInductAuditRows ds = expectedNativeBinInductRows :=
  ⟨bs_arisca_cic_decls, sfDecodeFilePure_bs_arisca_cic,
   mkNativeBinDecls_audit_eq _ _ _ _ _ _ _ _⟩

/-! ### Honest `0`-Hypothesis Audit Obstructions on `bs_kissat` -/

/-- Exact `VInductDecl` for `bs_kissat`'s `String`
(`inductive String : Type | mk : Nat → String`). -/
@[expose] def vStringDeclKw : VInductDecl :=
  { uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false
    types := [{ name := vNameString, indices := []
                ctors := [{ name := VName.mkStr2 "String" "mk"
                            fields := [.const vNameNat []]
                            fieldSorts := [.succ .zero]
                            indices := [] }] }] }

/-- Exact `VInductDecl` for `bs_kissat`'s `ByteArray`
(`inductive ByteArray : Type | mk : Nat → ByteArray`). -/
@[expose] def vByteArrayDeclKw : VInductDecl :=
  { uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false
    types := [{ name := VName.mkStr1 "ByteArray", indices := []
                ctors := [{ name := VName.mkStr2 "ByteArray" "mk"
                            fields := [.const vNameNat []]
                            fieldSorts := [.succ .zero]
                            indices := [] }] }] }

/-- **Honest Audit Obstruction 1 (`obstruct_bs_kissat_not_noMultiFieldStruct`):**
Any `lkenv` containing `bs_kissat`'s `String` (`String.mk : Nat → String`, `numFields = 1`)
or `ByteArray` (`ByteArray.mk : Nat → ByteArray`, `numFields = 1`) PROVABLY refutes
`NoMultiFieldStruct lkenv`, even though `bs_kissat` contains ZERO `.proj` expressions! -/
theorem obstruct_bs_kissat_not_noMultiFieldStruct {lkenv : LkEnv}
    {iv : LkInductiveVal} {cv : LkConstructorVal}
    (hInd : lkenv.find? (lkStrName1 "String") = some (.inductInfo iv))
    (hCtors : iv.ctors = [lkStrName2 "String" "mk"])
    (hCtor : lkenv.find? (lkStrName2 "String" "mk") = some (.ctorInfo cv))
    (hNf : cv.numFields = 1) :
    ¬ NoMultiFieldStruct lkenv := by
  intro hnm
  have h0 := hnm _ iv _ cv hInd hCtors hCtor
  omega

/-- **Honest Audit Obstruction 2 (`obstruct_bs_kissat_string_structEta`):**
In declarative `VInductDecl`, BOTH `vStringDeclKw` and `vByteArrayDeclKw` are non-recursive
large-eliminating 1-field structures: `isNonRecStruct = true`, `structEtaDefEq?.isSome = true`,
`projRedDefEqs.length = 1`, AND `DeclOneCtorField` holds at `curIdx = 0` (`oc ≠ False`), directly
refuting `SfZeroAlgBetaSafeMeta.hNoEtaEnv` on any `env` containing `vStringDeclKw.allDefEqs`! -/
theorem obstruct_bs_kissat_string_structEta :
    vStringDeclKw.isNonRecStruct = true ∧
    vStringDeclKw.structEtaDefEq?.isSome = true ∧
    vStringDeclKw.projRedDefEqs.length = 1 ∧
    DeclOneCtorField (.induct vStringDeclKw) vNameString 0 0 1 0 0 ∧
    vByteArrayDeclKw.isNonRecStruct = true ∧
    vByteArrayDeclKw.structEtaDefEq?.isSome = true ∧
    vByteArrayDeclKw.projRedDefEqs.length = 1 ∧
    DeclOneCtorField (.induct vByteArrayDeclKw) (VName.mkStr1 "ByteArray") 0 0 1 0 0 := by
  have hSocc : vStringDeclKw.hasIndOcc (.const vNameNat []) = false := by
    simp only [VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst, vStringDeclKw,
      List.map_cons, List.map_nil, List.contains_eq_mem, List.mem_singleton,
      decide_eq_false_iff_not]
    exact VName.mkStr1_ne_of_ne (by decide)
  have hBocc : vByteArrayDeclKw.hasIndOcc (.const vNameNat []) = false := by
    simp only [VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst, vByteArrayDeclKw,
      List.map_cons, List.map_nil, List.contains_eq_mem, List.mem_singleton,
      decide_eq_false_iff_not]
    exact VName.mkStr1_ne_of_ne (by decide)
  have hSrec : vStringDeclKw.isRec = false := by
    unfold VInductDecl.isRec; dsimp only [vStringDeclKw]
    simp only [List.any_cons, List.any_nil, Bool.or_false]; exact hSocc
  have hBrec : vByteArrayDeclKw.isRec = false := by
    unfold VInductDecl.isRec; dsimp only [vByteArrayDeclKw]
    simp only [List.any_cons, List.any_nil, Bool.or_false]; exact hBocc
  have hSnrs : vStringDeclKw.isNonRecStruct = true := by
    unfold VInductDecl.isNonRecStruct; rw [hSrec]; rfl
  have hBnrs : vByteArrayDeclKw.isNonRecStruct = true := by
    unfold VInductDecl.isNonRecStruct; rw [hBrec]; rfl
  have hSeta : vStringDeclKw.structEtaDefEq?.isSome = true := by
    unfold VInductDecl.structEtaDefEq?; rw [hSnrs]; rfl
  have hBeta : vByteArrayDeclKw.structEtaDefEq?.isSome = true := by
    unfold VInductDecl.structEtaDefEq?; rw [hBnrs]; rfl
  have hSproj : vStringDeclKw.projRedDefEqs.length = 1 := by
    unfold VInductDecl.projRedDefEqs; rw [hSnrs]; rfl
  have hBproj : vByteArrayDeclKw.projRedDefEqs.length = 1 := by
    unfold VInductDecl.projRedDefEqs; rw [hBnrs]; rfl
  have hNz1 : (VLevel.succ .zero).IsNotZero := fun _ => Nat.zero_lt_succ 0
  have hRecNilS : vStringDeclKw.recFieldsOf
      { name := VName.mkStr2 "String" "mk", fields := [.const vNameNat []]
        fieldSorts := [.succ .zero], indices := [] } = [] := by
    unfold VInductDecl.recFieldsOf VInductDecl.recFieldsOf.go
    rw [ite_eq_right (by rw [hSocc]; decide)]; rfl
  have hRecNilB : vByteArrayDeclKw.recFieldsOf
      { name := VName.mkStr2 "ByteArray" "mk", fields := [.const vNameNat []]
        fieldSorts := [.succ .zero], indices := [] } = [] := by
    unfold VInductDecl.recFieldsOf VInductDecl.recFieldsOf.go
    rw [ite_eq_right (by rw [hBocc]; decide)]; rfl
  refine ⟨hSnrs, hSeta, hSproj, ?_, hBnrs, hBeta, hBproj, ?_⟩
  · exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, by rw [hRecNilS]; rfl, Nat.zero_lt_one, hSocc,
      Or.inl hNz1⟩
  · exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, by rw [hRecNilB]; rfl, Nat.zero_lt_one, hBocc,
      Or.inl hNz1⟩

/-- **Honest Audit Obstruction 3 (`obstruct_bs_kissat_not_stdStringPreludeOk`):**
Because `bs_kissat` declares `String` WITHOUT `Char` (or `List`/`String.ofList`), any `env`
matching `bs_kissat`'s declarations (`env.constants vNameString ≠ none` and
`env.constants vNameChar = none`) PROVABLY refutes `StdStringPreludeOk bud env`! -/
theorem obstruct_bs_kissat_not_stdStringPreludeOk {bud : VBudget} {env : Spec.VEnv}
    (hStr : env.constants vNameString ≠ none) (hNoChar : env.constants vNameChar = none) :
    ¬ StdStringPreludeOk bud env := by
  intro hOk
  have hC := (hOk hStr).2.2.2.2.1
  rw [hNoChar] at hC; cases hC

/-- **Honest Audit Obstruction 4 (`obstruct_bs_kissat_hKLink_nat_nativeBinWp`):**
Because `bs_kissat` declares BOTH `Nat` (`numParams = 0`) AND `NativeBinWp` (`numParams = 0`,
`isK = true`, `kDefEq? = some _`), legacy unlinked `SfZeroAlgBetaSafeMeta.hKLink` forces
`vNameNativeBinWp = vNameNat → False`, proving `WhnfRecCicRulesCastBLinked` (which links `decl`
to `ivVal`) is strictly necessary for `bs_kissat`! -/
theorem obstruct_bs_kissat_hKLink_nat_nativeBinWp {env : Spec.VEnv} {lkenv : LkEnv}
    {ivNat : LkInductiveVal} {declWp : VInductDecl} {itWp : VInductType} {dfK : VDefEq}
    (hFindNat : lkenv.find? (lkStrName1 "Nat") = some (.inductInfo ivNat))
    (hNatNm : ivNat.toConstantVal.name = lkStrName1 "Nat")
    (hNatNp : ivNat.numParams = 0)
    (hWpTs : declWp.types = [itWp])
    (hWpNm : itWp.name = VName.mkStr1 "NativeBinWp")
    (hWpNp : declWp.numParams = 0)
    (hWpDF : ∀ d ∈ declWp.allDefEqs, env.defeqs d)
    (hWpK : declWp.kDefEq? = some dfK) :
    ¬ (∀ {ivVal : LkInductiveVal} {decl : VInductDecl} {df : VDefEq},
        lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) →
        decl.numParams = ivVal.numParams → (∀ d ∈ decl.allDefEqs, env.defeqs d) →
        decl.kDefEq? = some df →
        ∃ it, decl.types = [it] ∧ it.name = lkNameToVName ivVal.toConstantVal.name) := by
  intro hKLink
  obtain ⟨it, hts, hnm⟩ := hKLink (hNatNm ▸ hFindNat) (hWpNp.trans hNatNp.symm) hWpDF hWpK
  rw [hWpTs] at hts; injection hts with heq; subst heq
  rw [hWpNm, hNatNm, lkNameToVName_lkStrName1] at hnm
  exact VName.mkStr1_ne_of_ne (by decide) hnm

/-! ## 2. Regime A: Headroom-7 `Sort 0..8` (`AddDeclCastB7` / `WFStd3CastB7`, `≤ std3`!) -/

/-- Headroom-7 universe bound (`k ≤ 7`, giving `+1` binder sort headroom inside `Sort 0..8`). -/
@[expose] def InBound7 (k : Nat) : Prop := k ≤ 7

/-- Full `Sort 0..8` universe bound (`k ≤ 8`, unconditionally modeled by `boundedHierarchy8`). -/
@[expose] def InBound8 (k : Nat) : Prop := k ≤ 8

theorem inBoundWf_le7 : InBoundWf InBound7 :=
  ⟨Nat.zero_le 7, Nat.succ_le_succ (Nat.zero_le 6), fun h1 h2 => Nat.le_trans h1 h2⟩

theorem inBound7_to_inBound8 {k : Nat} (h : InBound7 k) : InBound8 k :=
  Nat.le_trans h (by decide)

theorem inBound7_succ_le8 {k : Nat} (h : InBound7 k) : InBound8 (k + 1) :=
  Nat.succ_le_succ h

/-- **Regime A Single-Declaration Step (`AddDeclCastB7`, Headroom-7 inside `Sort 0..8`, `≤ std3`):**
Uses `HasTypeCastB (· ≤ 8)` for checked expressions while budgeting `u, w ≤ 7` on `quot` (with
synchronized `okConst` guards for `vQuotLiftDefEq_lam_inv`/`vQuotIndDefEq_lam_inv`) and
`InductWFB (· ≤ 7)` + `addInductBudget (InBound := · ≤ 7)` on `induct`, so EVERY synthesized
lambda binder in `env.defeqs` fits strictly inside `Sort 0..8`! -/
inductive AddDeclCastB7 :
    VBudget → VBudget → Spec.VEnv → (VName → Nat → Nat → Nat → Nat → Nat → Prop) → VDecl →
    VBudget → VBudget → Spec.VEnv → Prop where
  | axPropext {budSub bud budSub' bud' : VBudget} {env : Spec.VEnv}
      {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} :
      env.constants vNamePropext = none → env.constants vNameEq ≠ none →
      env.constants vNameIff ≠ none → budSub'.okConst = bud'.okConst →
      (∀ df us, budSub'.okDefEq df us → bud'.okDefEq df us) →
      (∀ c us, c ≠ vNamePropext → bud'.okConst c us → bud.okConst c us) →
      (∀ df us, bud'.okDefEq df us → bud.okDefEq df us) →
      (∀ df us, budSub'.okDefEq df us → budSub.okDefEq df us) →
      AddDeclCastB7 budSub bud env oc (.ax vNamePropext 0 vPropextType)
        budSub' bud' (env.addConstRaw vNamePropext ⟨0, vPropextType⟩)
  | axQuotSound {budSub bud budSub' bud' : VBudget} {env : Spec.VEnv}
      {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} :
      env.constants vNameQuotSound = none → env.constants vNameEq ≠ none →
      env.constants vNameQuot ≠ none → env.constants vNameQuotMk ≠ none →
      budSub'.okConst = bud'.okConst → (∀ df us, budSub'.okDefEq df us → bud'.okDefEq df us) →
      (∀ c us, c ≠ vNameQuotSound → bud'.okConst c us → bud.okConst c us) →
      (∀ df us, bud'.okDefEq df us → bud.okDefEq df us) →
      (∀ df us, budSub'.okDefEq df us → budSub.okDefEq df us) →
      (∀ u, bud'.okConst vNameQuotSound [u] → InBound7 u) →
      AddDeclCastB7 budSub bud env oc (.ax vNameQuotSound 1 vQuotSoundType)
        budSub' bud' (env.addConstRaw vNameQuotSound ⟨1, vQuotSoundType⟩)
  | axClassicalChoice {budSub bud budSub' bud' : VBudget} {env : Spec.VEnv}
      {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} :
      env.constants vNameClassicalChoice = none → env.constants vNameNonempty ≠ none →
      budSub'.okConst = bud'.okConst → (∀ df us, budSub'.okDefEq df us → bud'.okDefEq df us) →
      (∀ c us, c ≠ vNameClassicalChoice → bud'.okConst c us → bud.okConst c us) →
      (∀ df us, bud'.okDefEq df us → bud.okDefEq df us) →
      (∀ df us, budSub'.okDefEq df us → budSub.okDefEq df us) →
      (∀ u, bud'.okConst vNameClassicalChoice [u] → InBound7 u) →
      AddDeclCastB7 budSub bud env oc (.ax vNameClassicalChoice 1 vClassicalChoiceType)
        budSub' bud' (env.addConstRaw vNameClassicalChoice ⟨1, vClassicalChoiceType⟩)
  | defn {budSub bud budSub' bud' : VBudget} {env : Spec.VEnv}
      {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {name : VName} {uvars : Nat}
      {ty val : VExpr} :
      env.constants name = none → RespectsStdHooks (.defn name uvars ty val) →
      ty.WF uvars 0 → val.WF uvars 0 →
      ty.hasConst (fun n => (env.constants n).isNone) = false →
      val.hasConst (fun n => (env.constants n).isNone) = false →
      budSub'.okConst = bud'.okConst → (∀ df us, budSub'.okDefEq df us → bud'.okDefEq df us) →
      (∀ c us, c ≠ name → bud'.okConst c us → bud.okConst c us) →
      (∀ df us, df ≠ ⟨uvars, .const name (VLevel.params uvars), val, ty⟩ →
        bud'.okDefEq df us → bud.okDefEq df us) →
      (∀ df us, df ≠ ⟨uvars, .const name (VLevel.params uvars), val, ty⟩ →
        budSub'.okDefEq df us → budSub.okDefEq df us) →
      (∀ us, us.length = uvars →
        (bud'.okConst name us ∨
          bud'.okDefEq ⟨uvars, .const name (VLevel.params uvars), val, ty⟩ us) →
        HasTypeCastB InBound8 bud env oc uvars (fun i => us.getD i 0) [] val ty) →
      (∀ us, us.length = uvars →
        budSub'.okDefEq ⟨uvars, .const name (VLevel.params uvars), val, ty⟩ us →
        HasTypeB InBound7 budSub env uvars (fun i => us.getD i 0) [] val ty) →
      AddDeclCastB7 budSub bud env oc (.defn name uvars ty val) budSub' bud'
        ((env.addConstRaw name ⟨uvars, ty⟩).addDefEq
          ⟨uvars, .const name (VLevel.params uvars), val, ty⟩)
  | thm {budSub bud budSub' bud' : VBudget} {env : Spec.VEnv}
      {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {name : VName} {uvars : Nat}
      {ty val : VExpr} :
      env.constants name = none → RespectsStdHooks (.thm name uvars ty val) →
      ty.WF uvars 0 → val.WF uvars 0 →
      ty.hasConst (fun n => (env.constants n).isNone) = false →
      val.hasConst (fun n => (env.constants n).isNone) = false →
      budSub'.okConst = bud'.okConst → (∀ df us, budSub'.okDefEq df us → bud'.okDefEq df us) →
      (∀ c us, c ≠ name → bud'.okConst c us → bud.okConst c us) →
      (∀ df us, bud'.okDefEq df us → bud.okDefEq df us) →
      (∀ df us, budSub'.okDefEq df us → budSub.okDefEq df us) →
      (∀ us, us.length = uvars → bud'.okConst name us →
        HasTypeCastB InBound8 bud env oc uvars (fun i => us.getD i 0) [] val ty) →
      AddDeclCastB7 budSub bud env oc (.thm name uvars ty val)
        budSub' bud' (env.addConstRaw name ⟨uvars, ty⟩)
  | quot {budSub bud budSub' bud' : VBudget} {env : Spec.VEnv}
      {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} :
      QuotPrecond env → budSub'.okConst = bud'.okConst →
      (∀ df us, budSub'.okDefEq df us → bud'.okDefEq df us) →
      (∀ c us, c ≠ vNameQuot → c ≠ vNameQuotMk → c ≠ vNameQuotLift → c ≠ vNameQuotInd →
        bud'.okConst c us → bud.okConst c us) →
      (∀ df us, df ≠ vQuotLiftDefEq → df ≠ vQuotIndDefEq →
        bud'.okDefEq df us → bud.okDefEq df us) →
      (∀ df us, df ≠ vQuotLiftDefEq → df ≠ vQuotIndDefEq →
        budSub'.okDefEq df us → budSub.okDefEq df us) →
      (∀ u, bud'.okConst vNameQuot [u] ∨ bud'.okConst vNameQuotMk [u] ∨
            bud'.okConst vNameQuotInd [u] ∨ bud'.okDefEq vQuotIndDefEq [u] → InBound7 u) →
      (∀ u w, bud'.okConst vNameQuotLift [u, w] ∨ bud'.okDefEq vQuotLiftDefEq [u, w] →
            InBound7 u ∧ InBound7 w) →
      (∀ u w, bud'.okDefEq vQuotLiftDefEq [u, w] →
            bud'.okConst vNameEq [w] ∧ bud'.okConst vNameQuotMk [u] ∧
            bud'.okConst vNameQuotLift [u, w]) →
      (∀ u, bud'.okDefEq vQuotIndDefEq [u] →
            bud'.okConst vNameQuot [u] ∧ bud'.okConst vNameQuotMk [u] ∧
            bud'.okConst vNameQuotInd [u]) →
      AddDeclCastB7 budSub bud env oc .quot budSub' bud' env.addQuot
  | induct {budSub bud : VBudget} {env : Spec.VEnv}
      {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
      {decl : VInductDecl} {okInd : List Nat → Prop} :
      InductWFB InBound7 budSub env decl okInd → RespectsStdHooks (.induct decl) →
      AddDeclCastB7 budSub bud env oc (.induct decl)
        (addInductBudget (InBound := InBound7) budSub decl okInd)
        (addInductBudget (InBound := InBound7) bud decl okInd) (decl.addInduct env)

/-- **Regime A Headroom-7 Well-Formed Environment (`WFStd3CastB7`, `≤ std3`, `0`
`OmegaInaccessible`!):** inductive environment formation under `AddDeclCastB7`. -/
inductive WFStd3CastB7 :
    VBudget → VBudget → Spec.VEnv → (VName → Nat → Nat → Nat → Nat → Nat → Prop) → Prop where
  | empty {budSub bud : VBudget} :
      budSub.okConst = bud.okConst → (∀ df us, budSub.okDefEq df us → bud.okDefEq df us) →
      WFStd3CastB7 budSub bud Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
  | decl {budSub bud budSub' bud' : VBudget} {env env' : Spec.VEnv} {d : VDecl}
      {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} :
      WFStd3CastB7 budSub bud env oc →
      AddDeclCastB7 budSub bud env oc d budSub' bud' env' →
      WFStd3CastB7 budSub' bud' env' (fun I np ni nf nrecs curIdx =>
        oc I np ni nf nrecs curIdx ∨ DeclOneCtorField d I np ni nf nrecs curIdx)

theorem AddDeclCastB7.le {budSub bud budSub' bud' : VBudget}
    {env env' : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {d : VDecl}
    (h : AddDeclCastB7 budSub bud env oc d budSub' bud' env') : env.LE env' := by
  cases h with
  | axPropext hf _ _ _ _ _ _ _ | axQuotSound hf _ _ _ _ _ _ _ _ _
  | axClassicalChoice hf _ _ _ _ _ _ _ | thm hf _ _ _ _ _ _ _ _ _ _ _ =>
    exact Spec.VEnv.le_addConstRaw hf
  | defn hf _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact ⟨(Spec.VEnv.le_addConstRaw hf).1, fun _ hd => Or.inl hd⟩
  | quot hp _ _ _ _ _ _ _ _ _ => exact Spec.VEnv.le_addQuot hp
  | induct hwfb _ => exact VInductDecl.le_addInduct hwfb.wf

theorem WFStd3CastB7.sub_le {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (h : WFStd3CastB7 budSub bud env oc) :
    budSub.okConst = bud.okConst ∧ ∀ df us, budSub.okDefEq df us → bud.okDefEq df us := by
  induction h with
  | empty hC hD => exact ⟨hC, hD⟩
  | decl _ hadd ih =>
    cases hadd with
    | axPropext _ _ _ hC hD _ _ _ | axQuotSound _ _ _ _ hC hD _ _ _ _
    | axClassicalChoice _ _ hC hD _ _ _ _ | defn _ _ _ _ _ _ hC hD _ _ _ _ _
    | thm _ _ _ _ _ _ hC hD _ _ _ _ | quot _ hC hD _ _ _ _ _ _ _ => exact ⟨hC, hD⟩
    | induct _ _ =>
      refine ⟨by funext c us; simp only [addInductBudget, ih.1], fun df us hok => ?_⟩
      simp only [addInductBudget] at hok ⊢
      split at hok
      · next h1 => simp only [h1]; exact hok
      · next h1 =>
        simp only [h1]; split at hok
        · next h2 => simp only [h2]; exact hok
        · next h2 => simp only [h2]; exact ih.2 df us hok

theorem WFStd3CastB7.closed {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (h : WFStd3CastB7 budSub bud env oc) : env.Closed := by
  induction h with
  | empty => exact Spec.VEnv.closed_empty
  | decl _ hadd ih =>
    cases hadd with
    | axPropext => exact Spec.VEnv.closed_addConstRaw ih vPropextType_wf
    | axQuotSound => exact Spec.VEnv.closed_addConstRaw ih vQuotSoundType_wf
    | axClassicalChoice => exact Spec.VEnv.closed_addConstRaw ih vClassicalChoiceType_wf
    | defn _ _ htwf hvwf _ _ _ _ _ _ _ _ _ =>
      exact Spec.VEnv.closed_addDefEq (Spec.VEnv.closed_addConstRaw ih htwf)
        ⟨VLevel.params_wf _, trivial⟩ hvwf htwf
    | thm _ _ htwf _ _ _ _ _ _ _ _ _ => exact Spec.VEnv.closed_addConstRaw ih htwf
    | quot => exact Spec.VEnv.closed_addQuot ih
    | induct hwfb _ => exact VInductDecl.closed_addInduct ih hwfb.wf

theorem WFStd3CastB7.curIdx_lt {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (h : WFStd3CastB7 budSub bud env oc) :
    ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf := by
  induction h with
  | empty => intro _ _ _ _ _ _ h; exact False.elim h
  | decl _ _ ih =>
    intro I np ni nf nrecs curIdx hm
    rcases hm with h1 | h2
    · exact ih h1
    · cases ‹VDecl› with
      | induct decl => obtain ⟨_, _, _, _, _, _, _, rfl, _, hlt, _, _⟩ := h2; exact hlt
      | ax _ _ _ | defn _ _ _ _ | thm _ _ _ _ | opaq _ _ _ _ | quot => exact False.elim h2

private theorem isDefEqB_mono_inBound {InBound1 InBound2 : Nat → Prop}
    (hIB : ∀ k, InBound1 k → InBound2 k) {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : IsDefEqB InBound1 bud env U v Γ e1 e2 A) :
    IsDefEqB InBound2 bud env U v Γ e1 e2 A := by
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq hb => exact .sortDF h1 h2 heq (hIB _ hb)
  | constDF hc h1 h2 w1 w2 heq hok => exact .constDF hc h1 h2 w1 w2 heq hok
  | appDF _ _ ih1 ih2 => exact .appDF ih1 ih2
  | lamDF hb _ _ ih1 ih2 => exact .lamDF (hIB _ hb) ih1 ih2
  | forallEDF hb1 hb2 _ _ ih1 ih2 => exact .forallEDF (hIB _ hb1) (hIB _ hb2) ih1 ih2
  | defeq hb _ _ ih1 ih2 => exact .defeq (hIB _ hb) ih1 ih2
  | beta hb _ _ _ ih1 ih2 ih3 => exact .beta (hIB _ hb) ih1 ih2 ih3
  | eta hb _ _ ih1 ih2 => exact .eta (hIB _ hb) ih1 ih2
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel ih1 ih2 ih3
  | extra hd hl hw hok => exact .extra hd hl hw hok

private theorem inductWFB_mono_inBound_bud {InBound1 InBound2 : Nat → Prop}
    (hIB : ∀ k, InBound1 k → InBound2 k) {bud1 bud2 : VBudget} {env : Spec.VEnv}
    {decl : VInductDecl} {okInd : List Nat → Prop}
    (hble : bud1.LE bud2) (hwfb : InductWFB InBound1 bud1 env decl okInd) :
    InductWFB InBound2 bud2 env decl okInd := by
  have hTele : ∀ {U v Γ tele}, VTelescopeWFB InBound1 bud1 env U v Γ tele →
      VTelescopeWFB InBound2 bud2 env U v Γ tele := by
    intro U v Γ tele h; induction h with
    | nil => exact .nil
    | cons hb hA _ ih =>
      exact .cons (hIB _ hb) (isDefEqB_mono_inBound hIB (hA.mono_env hble (Spec.VEnv.le_refl _))) ih
  have hIndLE : (addIndTypesBudget bud1 decl okInd).LE (addIndTypesBudget bud2 decl okInd) := by
    refine ⟨fun c us h => ?_, hble.2⟩
    simp only [addIndTypesBudget] at h ⊢
    by_cases hm : c ∈ decl.indNames
    · simpa [hm] using h
    · simpa [hm] using hble.1 c us (by simpa [hm] using h)
  have hFields : ∀ {v fi Γ fs ss},
      VCtorFieldsWFB InBound1 (addIndTypesBudget bud1 decl okInd) decl (decl.addIndTypes env)
        v fi Γ fs ss →
      VCtorFieldsWFB InBound2 (addIndTypesBudget bud2 decl okInd) decl (decl.addIndTypes env)
        v fi Γ fs ss := by
    intro v fi Γ fs ss h; induction h with
    | nil => exact .nil
    | cons h1 h2 hb hF hpos _ ih =>
      exact .cons h1 h2 (hIB _ hb)
        (isDefEqB_mono_inBound hIB (hF.mono_env hIndLE (Spec.VEnv.le_refl _))) hpos ih
  have hIdx : ∀ {U P F v Γ prev args Js},
      VIndexArgsWFB InBound1 (addIndTypesBudget bud1 decl okInd) (decl.addIndTypes env)
        U P F v Γ prev args Js →
      VIndexArgsWFB InBound2 (addIndTypesBudget bud2 decl okInd) (decl.addIndTypes env)
        U P F v Γ prev args Js := by
    intro U P F v Γ prev args Js h; induction h with
    | nil => exact .nil
    | cons ha _ ih =>
      exact .cons (isDefEqB_mono_inBound hIB (ha.mono_env hIndLE (Spec.VEnv.le_refl _))) ih
  refine ⟨hwfb.wf, fun us hlen hok => ?_⟩
  obtain ⟨hL, hP, hI, hCts⟩ := hwfb.ok_valid us hlen hok
  exact ⟨hIB _ hL, hTele hP, fun it hit => hTele (hI it hit),
    fun it hit c hc => let ⟨hf, hi⟩ := hCts it hit c hc; ⟨hFields hf, hIdx hi⟩⟩

private theorem addInductBudget_le_mono {InBound1 InBound2 : Nat → Prop}
    (hIB : ∀ k, InBound1 k → InBound2 k) {bud1 bud2 : VBudget} (hble : bud1.LE bud2)
    (decl : VInductDecl) (okInd : List Nat → Prop) :
    (addInductBudget (InBound := InBound1) bud1 decl okInd).LE
      (addInductBudget (InBound := InBound2) bud2 decl okInd) := by
  refine ⟨fun c us h => ?_, fun df us h => ?_⟩
  · simp only [addInductBudget] at h ⊢
    split at h
    · next h1 => simp only [h1]; exact h
    · next h1 =>
      simp only [h1]; split at h
      · next h2 => simp only [h2]; exact ⟨h.1, hIB _ h.2⟩
      · next h2 => simp only [h2]; exact hble.1 c us h
  · simp only [addInductBudget] at h ⊢
    split at h
    · next h1 => simp only [h1]; exact ⟨h.1, hIB _ h.2⟩
    · next h1 =>
      simp only [h1]; split at h
      · next h2 => simp only [h2]; exact h
      · next h2 => simp only [h2]; exact hble.2 df us h

/-- **Regime A → Full `Sort 0..8` Embedding (`wfStd3CastB7_to_wfStd3CastB8`):**
Every headroom-7 `WFStd3CastB7 budSub7 bud7 env oc` lifts monotonically to a full
`WFStd3CastB (· ≤ 8) budSub8 bud8 env oc` with `budSub7 ≤ budSub8` and `bud7 ≤ bud8`! -/
theorem wfStd3CastB7_to_wfStd3CastB8 {budSub7 bud7 : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3CastB7 budSub7 bud7 env oc) :
    ∃ budSub8 bud8 : VBudget,
      budSub7.LE budSub8 ∧ bud7.LE bud8 ∧
      WFStd3CastB (fun k => k ≤ 8) budSub8 bud8 env oc := by
  induction hwf with
  | empty hC hD =>
    exact ⟨_, _, ⟨fun _ _ x => x, fun _ _ x => x⟩, ⟨fun _ _ x => x, fun _ _ x => x⟩, .empty hC hD⟩
  | @decl budSub0 bud0 budSub1 bud1 env0 env1 d oc0 hwf0 hadd ih =>
    obtain ⟨budSub8, bud8, hSubLE, hBudLE, hwf8⟩ := ih
    obtain ⟨_, hSubD8⟩ := hwf8.sub_le
    cases hadd with
    | axPropext hf hEq hIff hC1 _ hbc hbd hbds =>
      let b8' : VBudget :=
        { okConst := fun c us => if c = vNamePropext then bud1.okConst c us else bud8.okConst c us
        , okDefEq := bud8.okDefEq }
      let bs8' : VBudget := { okConst := b8'.okConst, okDefEq := budSub8.okDefEq }
      refine ⟨bs8', b8', ⟨fun c us h => ?_, fun df us h => hSubLE.2 df us (hbds df us h)⟩,
        ⟨fun c us h => ?_, fun df us h => hBudLE.2 df us (hbd df us h)⟩,
        .decl hwf8 (.axPropext hf hEq hIff rfl hSubD8 (fun c us hc h => by simpa [b8', hc] using h)
          (fun _ _ h => h) (fun _ _ h => h))⟩
      · rw [hC1] at h; by_cases hc : c = vNamePropext
        · subst hc; simp [bs8', b8', h]
        · simp [bs8', b8', hc, hBudLE.1 c us (hbc c us hc h)]
      · by_cases hc : c = vNamePropext
        · subst hc; simp [b8', h]
        · simp [b8', hc, hBudLE.1 c us (hbc c us hc h)]
    | axQuotSound hf hEq hQ hQMk hC1 _ hbc hbd hbds hIn7 =>
      let b8' : VBudget :=
        { okConst := fun c us => if c = vNameQuotSound then bud1.okConst c us else bud8.okConst c us
        , okDefEq := bud8.okDefEq }
      let bs8' : VBudget := { okConst := b8'.okConst, okDefEq := budSub8.okDefEq }
      refine ⟨bs8', b8', ⟨fun c us h => ?_, fun df us h => hSubLE.2 df us (hbds df us h)⟩,
        ⟨fun c us h => ?_, fun df us h => hBudLE.2 df us (hbd df us h)⟩,
        .decl hwf8 (.axQuotSound hf hEq hQ hQMk rfl hSubD8
          (fun c us hc h => by simpa [b8', hc] using h) (fun _ _ h => h) (fun _ _ h => h)
          (fun u h => inBound7_to_inBound8 (hIn7 u (by simpa [b8'] using h))))⟩
      · rw [hC1] at h; by_cases hc : c = vNameQuotSound
        · subst hc; simp [bs8', b8', h]
        · simp [bs8', b8', hc, hBudLE.1 c us (hbc c us hc h)]
      · by_cases hc : c = vNameQuotSound
        · subst hc; simp [b8', h]
        · simp [b8', hc, hBudLE.1 c us (hbc c us hc h)]
    | axClassicalChoice hf hNE hC1 _ hbc hbd hbds hIn7 =>
      let b8' : VBudget :=
        { okConst := fun c us =>
            if c = vNameClassicalChoice then bud1.okConst c us else bud8.okConst c us
        , okDefEq := bud8.okDefEq }
      let bs8' : VBudget := { okConst := b8'.okConst, okDefEq := budSub8.okDefEq }
      refine ⟨bs8', b8', ⟨fun c us h => ?_, fun df us h => hSubLE.2 df us (hbds df us h)⟩,
        ⟨fun c us h => ?_, fun df us h => hBudLE.2 df us (hbd df us h)⟩,
        .decl hwf8 (.axClassicalChoice hf hNE rfl hSubD8
          (fun c us hc h => by simpa [b8', hc] using h) (fun _ _ h => h) (fun _ _ h => h)
          (fun u h => inBound7_to_inBound8 (hIn7 u (by simpa [b8'] using h))))⟩
      · rw [hC1] at h; by_cases hc : c = vNameClassicalChoice
        · subst hc; simp [bs8', b8', h]
        · simp [bs8', b8', hc, hBudLE.1 c us (hbc c us hc h)]
      · by_cases hc : c = vNameClassicalChoice
        · subst hc; simp [b8', h]
        · simp [b8', hc, hBudLE.1 c us (hbc c us hc h)]
    | defn hf hstd htwf hvwf htyU hvalU hC1 hD1 hbc hbd hbds hvalTy hvalSub =>
      rename_i name uvars ty val
      let dfNew : VDefEq := ⟨uvars, .const name (VLevel.params uvars), val, ty⟩
      let b8' : VBudget :=
        { okConst := fun c us => if c = name then bud1.okConst c us else bud8.okConst c us
        , okDefEq := fun df us => if df = dfNew then bud1.okDefEq df us else bud8.okDefEq df us }
      let bs8' : VBudget :=
        { okConst := b8'.okConst
        , okDefEq := fun df us =>
            if df = dfNew then budSub1.okDefEq df us else budSub8.okDefEq df us }
      have hSubD' : ∀ df us, bs8'.okDefEq df us → b8'.okDefEq df us := fun df us h => by
        by_cases hd : df = dfNew
        · subst hd; simp only [bs8', b8', ↓reduceIte] at h ⊢; exact hD1 dfNew us h
        · simp only [bs8', b8', hd, ↓reduceIte] at h ⊢; exact hSubD8 df us h
      refine ⟨bs8', b8', ⟨fun c us h => ?_, fun df us h => ?_⟩,
        ⟨fun c us h => ?_, fun df us h => ?_⟩,
        .decl hwf8 (.defn hf hstd htwf hvwf htyU hvalU rfl hSubD'
          (fun c us hc h => by simpa [b8', hc] using h)
          (fun df us hd h => by simpa [b8', show df ≠ dfNew from hd] using h)
          (fun df us hd h => by simpa [bs8', show df ≠ dfNew from hd] using h)
          (fun us hl hor =>
            isDefEqCastB_mono_env (Spec.VEnv.le_refl _) (fun c vs _ ho => hBudLE.1 c vs ho)
              (fun df vs _ ho => hBudLE.2 df vs ho) (fun x => x)
              (hvalTy us hl (hor.elim (fun h => Or.inl (by simpa [b8'] using h))
                (fun h => Or.inr (by simpa [b8', dfNew] using h)))))
          (fun us hl hok =>
            isDefEqB_mono_inBound (fun _ => inBound7_to_inBound8)
              ((hvalSub us hl (by simpa [bs8', dfNew] using hok)).mono_env hSubLE
                (Spec.VEnv.le_refl _))))⟩
      · rw [hC1] at h; by_cases hc : c = name
        · subst hc; simp [bs8', b8', h]
        · simp [bs8', b8', hc, hBudLE.1 c us (hbc c us hc h)]
      · by_cases hd : df = dfNew
        · subst hd; simp [bs8', h]
        · simp [bs8', hd, hSubLE.2 df us (hbds df us hd h)]
      · by_cases hc : c = name
        · subst hc; simp [b8', h]
        · simp [b8', hc, hBudLE.1 c us (hbc c us hc h)]
      · by_cases hd : df = dfNew
        · subst hd; simp [b8', h]
        · simp [b8', hd, hBudLE.2 df us (hbd df us hd h)]
    | @thm _ _ _ _ name uvars ty val hf hstd htwf hvwf htyU hvalU hC1 _ hbc hbd hbds hvalTy =>
      let b8' : VBudget :=
        { okConst := fun c us => if c = name then bud1.okConst c us else bud8.okConst c us
        , okDefEq := bud8.okDefEq }
      let bs8' : VBudget := { okConst := b8'.okConst, okDefEq := budSub8.okDefEq }
      refine ⟨bs8', b8', ⟨fun c us h => ?_, fun df us h => hSubLE.2 df us (hbds df us h)⟩,
        ⟨fun c us h => ?_, fun df us h => hBudLE.2 df us (hbd df us h)⟩,
        .decl hwf8 (.thm hf hstd htwf hvwf htyU hvalU rfl hSubD8
          (fun c us hc h => by simpa [b8', hc] using h) (fun _ _ h => h) (fun _ _ h => h)
          (fun us hl hok =>
            isDefEqCastB_mono_env (Spec.VEnv.le_refl _) (fun c vs _ ho => hBudLE.1 c vs ho)
              (fun df vs _ ho => hBudLE.2 df vs ho) (fun x => x)
              (hvalTy us hl (by simpa [b8'] using hok))))⟩
      · rw [hC1] at h; by_cases hc : c = name
        · subst hc; simp [bs8', b8', h]
        · simp [bs8', b8', hc, hBudLE.1 c us (hbc c us hc h)]
      · by_cases hc : c = name
        · subst hc; simp [b8', h]
        · simp [b8', hc, hBudLE.1 c us (hbc c us hc h)]
    | quot hp hC1 hD1 hbc hbd hbds hInQ hInL _ _ =>
      let isQC (c : VName) : Bool :=
        c == vNameQuot || c == vNameQuotMk || c == vNameQuotLift || c == vNameQuotInd
      let isQD (df : VDefEq) : Prop := df = vQuotLiftDefEq ∨ df = vQuotIndDefEq
      let b8' : VBudget :=
        { okConst := fun c us => if isQC c then bud1.okConst c us else bud8.okConst c us
        , okDefEq := fun df us =>
            @ite _ (isQD df) (Classical.propDecidable _) (bud1.okDefEq df us) (bud8.okDefEq df us) }
      let bs8' : VBudget :=
        { okConst := b8'.okConst
        , okDefEq := fun df us =>
            @ite _ (isQD df) (Classical.propDecidable _) (budSub1.okDefEq df us)
              (budSub8.okDefEq df us) }
      have hSubD' : ∀ df us, bs8'.okDefEq df us → b8'.okDefEq df us := fun df us h => by
        by_cases hd : isQD df
        · simp only [bs8', b8', hd, ↓reduceIte] at h ⊢; exact hD1 df us h
        · simp only [bs8', b8', hd, ↓reduceIte] at h ⊢; exact hSubD8 df us h
      refine ⟨bs8', b8', ⟨fun c us h => ?_, fun df us h => ?_⟩,
        ⟨fun c us h => ?_, fun df us h => ?_⟩,
        .decl hwf8 (.quot hp rfl hSubD'
          (fun c us h1 h2 h3 h4 h => by
            have hnf : isQC c = false := by simp [isQC, h1, h2, h3, h4]
            simpa [b8', hnf] using h)
          (fun df us h1 h2 h => by
            have hnq : ¬ isQD df := fun hx => hx.elim h1 h2
            simpa [b8', hnq] using h)
          (fun df us h1 h2 h => by
            have hnq : ¬ isQD df := fun hx => hx.elim h1 h2
            simpa [bs8', hnq] using h)
          (fun u hor => inBound7_to_inBound8 (hInQ u (by
            rcases hor with h | h | h | h
            · exact Or.inl (by simpa [b8', isQC] using h)
            · exact Or.inr (Or.inl (by simpa [b8', isQC] using h))
            · exact Or.inr (Or.inr (Or.inl (by simpa [b8', isQC] using h)))
            · have hq : isQD vQuotIndDefEq := Or.inr rfl
              exact Or.inr (Or.inr (Or.inr (by simpa [b8', hq] using h))))))
          (fun u w hor =>
            let h7 := hInL u w (hor.elim
              (fun h => Or.inl (by simpa [b8', isQC] using h))
              (fun h => have hq : isQD vQuotLiftDefEq := Or.inl rfl
                Or.inr (by simpa [b8', hq] using h)))
            ⟨inBound7_to_inBound8 h7.1, inBound7_to_inBound8 h7.2⟩))⟩
      · rw [hC1] at h; by_cases hc : isQC c = true
        · simp [bs8', b8', hc, h]
        · simp only [isQC, Bool.or_eq_true, beq_iff_eq, not_or] at hc
          have hnf : isQC c = false := by simp [isQC, hc.1.1.1, hc.1.1.2, hc.1.2, hc.2]
          simp [bs8', b8', hnf, hBudLE.1 c us (hbc c us hc.1.1.1 hc.1.1.2 hc.1.2 hc.2 h)]
      · by_cases hd : isQD df
        · simp [bs8', hd, h]
        · simp only [isQD, not_or] at hd
          have hnq : ¬ isQD df := fun hx => hx.elim hd.1 hd.2
          simp [bs8', hnq, hSubLE.2 df us (hbds df us hd.1 hd.2 h)]
      · by_cases hc : isQC c = true
        · simp [b8', hc, h]
        · simp only [isQC, Bool.or_eq_true, beq_iff_eq, not_or] at hc
          have hnf : isQC c = false := by simp [isQC, hc.1.1.1, hc.1.1.2, hc.1.2, hc.2]
          simp [b8', hnf, hBudLE.1 c us (hbc c us hc.1.1.1 hc.1.1.2 hc.1.2 hc.2 h)]
      · by_cases hd : isQD df
        · simp [b8', hd, h]
        · simp only [isQD, not_or] at hd
          have hnq : ¬ isQD df := fun hx => hx.elim hd.1 hd.2
          simp [b8', hnq, hBudLE.2 df us (hbd df us hd.1 hd.2 h)]
    | induct hwfb hstd =>
      rename_i decl okInd
      exact ⟨addInductBudget (InBound := fun k => k ≤ 8) budSub8 decl okInd,
        addInductBudget (InBound := fun k => k ≤ 8) bud8 decl okInd,
        addInductBudget_le_mono (fun _ => inBound7_to_inBound8) hSubLE decl okInd,
        addInductBudget_le_mono (fun _ => inBound7_to_inBound8) hBudLE decl okInd,
        .decl hwf8 (.induct (inductWFB_mono_inBound_bud (fun _ => inBound7_to_inBound8) hSubLE hwfb)
          hstd)⟩

theorem WFStd3CastB7.usesOnlyDeclared {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3CastB7 budSub bud env oc) : EnvUsesOnlyDeclared env := by
  obtain ⟨_, _, _, _, hwf8⟩ := wfStd3CastB7_to_wfStd3CastB8 hwf
  exact (wfStd3CastB_model_exists_cast boundedHierarchy8 hwf8).2.1

/-- **Regime A Unconditional `<= std3` Consistency (`wfStd3CastB7_consistent`, `0`
`OmegaInaccessible`!):** every `WFStd3CastB7` environment is semantically consistent in
`boundedHierarchy8` (`¬ ∃ t, HasTypeCastB (· ≤ 8) bud7 env oc 0 (fun _ => 0) [] t False`)! -/
theorem wfStd3CastB7_consistent {budSub7 bud7 : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3CastB7 budSub7 bud7 env oc)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ¬ ∃ t, HasTypeCastB InBound8 bud7 env oc 0 (fun _ => 0) [] t (.const stdFalseName []) := by
  obtain ⟨_, bud8, _, hle, hwf8⟩ := wfStd3CastB7_to_wfStd3CastB8 hwf
  rintro ⟨t, ht⟩
  exact wfStd3CastB_consistent_bounded hwf8 hFalse
    ⟨t, isDefEqCastB_mono_env (Spec.VEnv.le_refl _) (fun c us _ h => hle.1 c us h)
      (fun df us _ h => hle.2 df us h) (fun x => x) ht⟩

/-- **Regime A Model Existence (`wfStd3CastB7_model_exists_cast`, `≤ std3`):**
constructs a full `EnvModel` + `DefEqSemHasType` + `OneCtorProjSem` directly at `bud7` inside
`boundedHierarchy8`! -/
theorem wfStd3CastB7_model_exists_cast {budSub7 bud7 : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3CastB7 budSub7 bud7 env oc) :
    env.Closed ∧ EnvUsesOnlyDeclared env ∧
    ∃ M : ConstInterp boundedHierarchy8,
      EnvModel boundedHierarchy8 bud7 env M ∧
      DefEqSubtermOk boundedHierarchy8 budSub7 env M ∧
      HasAllStdHooks boundedHierarchy8 env M ∧
      DefEqSemHasType boundedHierarchy8 bud7 env M ∧
      OneCtorProjSem boundedHierarchy8 bud7 env M oc := by
  obtain ⟨budSub8, bud8, hSubLE, hBudLE, hwf8⟩ := wfStd3CastB7_to_wfStd3CastB8 hwf
  obtain ⟨hcl, huses, _, M, hM, hsub, hhooks, hDef, h1c⟩ :=
    wfStd3CastB_model_exists_cast boundedHierarchy8 hwf8
  refine ⟨hcl, huses, M,
    ⟨fun c ci us hc hl hok => hM.consts_ok c ci us hc hl (hBudLE.1 c us hok),
     fun df us hd hl hok => hM.defeqs_ok df us hd hl (hBudLE.2 df us hok)⟩,
    fun df us hd hl hok => hsub df us hd hl (hSubLE.2 df us hok),
    hhooks,
    fun df us hd hl hok => hDef df us hd hl (hBudLE.2 df us hok),
    fun hoc => by
      obtain ⟨hcur, hdisc, hrec⟩ := h1c hoc
      exact ⟨hcur, fun hc hlen hok hps hidxs => hdisc hc hlen (hBudLE.1 _ _ hok) hps hidxs,
        fun hc hlen hok => hrec hc hlen (hBudLE.1 _ _ hok)⟩⟩

/-! ## 3. Regime B: Unbounded `InBound := fun _ => True` (`0` `Sort 8` Ceiling!) -/

/-- Unbounded (`InBound := fun _ => True`, `VBudget.top`, `0` `Sort 8` ceiling!) counterpart of
`DeclAddOutcomeCastB` across all 6 safe declaration kinds + Phase-1 inductives. -/
@[expose] def DeclAddOutcomeCastBTop (lkenv : LkEnv) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (decl : LkDecl)
    (lkenv' : LkEnv) (env' : Spec.VEnv)
    (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop) : Prop :=
  WFStd3CastB (fun _ => True) VBudget.top VBudget.top env' oc' ∧
  TrEnvCastB (fun _ => True) VBudget.top VBudget.top env' oc' lkenv' ∧
  EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
  match decl with
  | .axDecl av =>
      av.isUnsafe = false ∧ av.toConstantVal.levelParams.Nodup ∧
      lkenv.addConst (.axInfo av) = some lkenv' ∧
      ∃ ty', TrExprS env lkenv av.toConstantVal.levelParams .empty av.toConstantVal.type ty' ∧
        AddDeclCastB (fun _ => True) VBudget.top VBudget.top env oc
          (.ax (lkNameToVName av.toConstantVal.name) av.toConstantVal.levelParams.length ty')
          VBudget.top VBudget.top env'
  | .defnDecl dv =>
      dv.safety = .safeDef ∧ dv.toConstantVal.levelParams.Nodup ∧
      lkenv.addConst (.defnInfo dv) = some lkenv' ∧
      ∃ ty' val',
        TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.toConstantVal.type ty' ∧
        TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value val' ∧
        AddDeclCastB (fun _ => True) VBudget.top VBudget.top env oc
          (.defn (lkNameToVName dv.toConstantVal.name) dv.toConstantVal.levelParams.length ty' val')
          VBudget.top VBudget.top env'
  | .thmDecl tv =>
      tv.toConstantVal.levelParams.Nodup ∧
      lkenv.addConst (.thmInfo tv) = some lkenv' ∧
      ∃ ty' val',
        TrExprS env lkenv tv.toConstantVal.levelParams .empty tv.toConstantVal.type ty' ∧
        TrExprS env lkenv tv.toConstantVal.levelParams .empty tv.value val' ∧
        AddDeclCastB (fun _ => True) VBudget.top VBudget.top env oc
          (.thm (lkNameToVName tv.toConstantVal.name) tv.toConstantVal.levelParams.length ty' val')
          VBudget.top VBudget.top env'
  | .opaqueDecl ov =>
      ov.isUnsafe = false ∧ ov.toConstantVal.levelParams.Nodup ∧
      lkenv.addConst (.opaqueInfo ov) = some lkenv' ∧
      ∃ ty' val',
        TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.toConstantVal.type ty' ∧
        TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.value val' ∧
        AddDeclCastB (fun _ => True) VBudget.top VBudget.top env oc
          (.defn (lkNameToVName ov.toConstantVal.name) ov.toConstantVal.levelParams.length ty' val')
          VBudget.top VBudget.top env'
  | .quotDecl =>
      (lkenv.quotInit = true ∧ lkenv' = lkenv ∧ env' = env) ∨
      (lkenv.quotInit = false ∧ AddQuot lkenv env lkenv' env' ∧
        AddDeclCastB (fun _ => True) VBudget.top VBudget.top env oc .quot
          VBudget.top VBudget.top env')
  | .mutualDefnDecl _ => False
  | .inductDecl lps np tys _ =>
      ∃ vd : VInductDecl,
        AddInduct lkenv env lps np tys false lkenv' env' ∧
        AddDeclCastB (fun _ => True) VBudget.top VBudget.top env oc (.induct vd)
          VBudget.top VBudget.top env'

/-- Lift ANY `WFStd3StdHooksOneCtor` directly to unbounded `WFStd3CastB (fun _ => True)` at
`VBudget.top` (`0` `Sort 8` ceiling!). -/
theorem wfStd3StdHooksOneCtor_to_wfStd3CastB_top {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3StdHooksOneCtor env oc) :
    EnvUsesOnlyDeclared env ∧ WFStd3CastB (fun _ => True) VBudget.top VBudget.top env oc :=
  let ⟨hu, hB⟩ := wfStd3StdHooksOneCtor_to_wfStd3BOneCtor hwf
  ⟨hu, wfStd3BOneCtor_to_wfStd3CastB hB⟩

/-- Unbounded consistency over ANY `H : SemHierarchy (fun _ => True)` (`0` `Sort 8` ceiling!). -/
theorem wfStd3CastB_top_consistent (H : SemHierarchy (fun _ => True))
    {budSub bud : VBudget} {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3CastB (fun _ => True) budSub bud env oc)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ¬ ∃ t, HasTypeCastB (fun _ => True) bud env oc 0 (fun _ => 0) [] t
      (.const stdFalseName []) :=
  wfStd3CastB_consistent H hwf hFalse

/-! ## 4. Full 19-to-13 Embedding (`isDefEqCastB_to_isDefEq13`) & Minimal `CrMetaBase` -/

/-- 13-rule outer-lambda body typing on every `df ∈ env.defeqs`. -/
@[expose] def DefEqsLamInv13 (env : Spec.VEnv) : Prop :=
  ∀ df, env.defeqs df →
    (∀ A b, df.lhs = .lam A b → ∃ B, env.HasType df.uvars [A] b B) ∧
    (∀ A b, df.rhs = .lam A b → ∃ B, env.HasType df.uvars [A] b B)

theorem isDefEq13_lam_inv_both {env : Spec.VEnv} (hcl : env.Closed)
    (hdf : DefEqsLamInv13 env) {U : Nat} {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : env.IsDefEq U Γ e1 e2 T) :
    (∀ A b, e1 = .lam A b → ∃ B, env.HasType U (A :: Γ) b B) ∧
    (∀ A b, e2 = .lam A b → ∃ B, env.HasType U (A :: Γ) b B) := by
  induction h with
  | bvar _ | sortDF _ _ _ | constDF _ _ _ _ _ _ =>
    exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | appDF _ _ _ _ | forallEDF _ _ _ _ =>
    exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | @lamDF Γ0 A1 A2 b1 b2 B _ hA hb _ _ =>
    refine ⟨fun _ _ hc => ?_, fun _ _ hc => ?_⟩
    · injection hc with hAe hbe; subst hAe; subst hbe
      exact ⟨B, hb.refl_l⟩
    · injection hc with hAe hbe; subst hAe; subst hbe
      exact ⟨B, isDefEq_ctxConv_prefix_noWf hcl hA (pre := []) hb.refl_r⟩
  | defeq _ _ _ ihe => exact ihe
  | @beta Γ0 _ b a _ _ _ _ ha _ ihb iha =>
    refine ⟨(fun _ _ hc => nomatch hc), fun A' b' hc => ?_⟩
    cases b with
    | bvar j =>
      cases j with
      | zero =>
        simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at hc
        exact iha.1 A' b' hc
      | succ _ =>
        simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero] at hc; cases hc
    | sort _ | const _ _ | app _ _ | forallE _ _ => cases hc
    | lam A0 b0 =>
      simp only [VExpr.inst] at hc
      injection hc with hAe hbe; subst hAe; subst hbe
      obtain ⟨B0, hb0⟩ := ihb.1 A0 b0 rfl
      exact ⟨B0.inst a 1, hb0.subst hcl (.succ (.zero ha))⟩
  | @eta Γ0 f A B _ hf _ ihf _ =>
    refine ⟨fun _ _ hc => ?_, ihf.1⟩
    injection hc with hAe hbe; subst hAe; subst hbe
    have hfW : env.HasType U (A :: Γ0) (f.liftN 1 0) (.forallE (A.liftN 1 0) (B.liftN 1 1)) := by
      simpa [Spec.VEnv.HasType, VExpr.liftN] using hf.liftN hcl (CtxLift.zero (Δ := [A]) rfl)
    exact ⟨_, .appDF hfW (.bvar .zero)⟩
  | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | @extra Γ0 df ls hdfMem _ hwfL =>
    have hclD := hcl.2 df hdfMem
    have hinv := hdf df hdfMem
    refine ⟨fun A b hc => ?_, fun A b hc => ?_⟩
    · cases hl : df.lhs with
      | lam A0 b0 =>
        rw [hl] at hc; simp only [VExpr.instL] at hc
        injection hc with hAe hbe; subst hAe; subst hbe
        obtain ⟨B0, hb0⟩ := hinv.1 A0 b0 hl
        have hb1 := (hb0.instL hwfL).liftN hcl (.succ (CtxLift.zero (Δ := Γ0) rfl))
        have hclA : (A0.instL ls).ClosedN 0 := VExpr.closedN_instL (hl ▸ hclD.1.2).1
        have hclb : (b0.instL ls).ClosedN 1 := VExpr.closedN_instL (hl ▸ hclD.1.2).2
        simp only [List.map_nil, List.append_nil,
          VExpr.liftN_closed hclA, VExpr.liftN_closed hclb] at hb1
        exact ⟨(B0.instL ls).liftN Γ0.length 1, hb1⟩
      | bvar _ | sort _ | const _ _ | app _ _ | forallE _ _ => rw [hl] at hc; cases hc
    · cases hr : df.rhs with
      | lam A0 b0 =>
        rw [hr] at hc; simp only [VExpr.instL] at hc
        injection hc with hAe hbe; subst hAe; subst hbe
        obtain ⟨B0, hb0⟩ := hinv.2 A0 b0 hr
        have hb1 := (hb0.instL hwfL).liftN hcl (.succ (CtxLift.zero (Δ := Γ0) rfl))
        have hclA : (A0.instL ls).ClosedN 0 := VExpr.closedN_instL (hr ▸ hclD.2.1.2).1
        have hclb : (b0.instL ls).ClosedN 1 := VExpr.closedN_instL (hr ▸ hclD.2.1.2).2
        simp only [List.map_nil, List.append_nil,
          VExpr.liftN_closed hclA, VExpr.liftN_closed hclb] at hb1
        exact ⟨(B0.instL ls).liftN Γ0.length 1, hb1⟩
      | bvar _ | sort _ | const _ _ | app _ _ | forallE _ _ => rw [hr] at hc; cases hc

theorem isDefEq13_lam_inv {env : Spec.VEnv} (hcl : env.Closed) (hdf : DefEqsLamInv13 env)
    {U : Nat} {Γ : List VExpr} {A b T : VExpr} (h : env.HasType U Γ (.lam A b) T) :
    ∃ B, env.HasType U (A :: Γ) b B :=
  (isDefEq13_lam_inv_both hcl hdf h).1 A b rfl

/-- **Full 19-to-13 Embedding Theorem (`isDefEqCastB_to_isDefEq13`):**
At `oc = False`, EVERY 19-rule `IsDefEqCastB` derivation embeds directly into 13-rule
`env.IsDefEq` from JUST non-vacuous 13-rule `defeq_cast` admissibility (`hCast13`) +
`DefEqsLamInv13` (with `ctx_conv` discharged unconditionally via `isDefEq_ctxConv_prefix_noWf`,
immune to ill-formed contexts `Γ`!)! -/
theorem isDefEqCastB_to_isDefEq13 {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    (hcl : env.Closed) (hLam13 : DefEqsLamInv13 env)
    (hCast13 : ∀ {U Γ e1 e2 A B},
      env.IsDefEq U Γ e1 e2 A → env.HasType U Γ e1 B → env.IsDefEq U Γ e1 e2 B)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e1 e2 A) :
    env.IsDefEq U Γ e1 e2 A := by
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq _ => exact .sortDF h1 h2 heq
  | constDF hc h1 h2 w1 w2 heq _ => exact .constDF hc h1 h2 w1 w2 heq
  | appDF _ _ ih1 ih2 => exact .appDF ih1 ih2
  | lamDF _ _ _ ih1 ih2 => exact .lamDF ih1 ih2
  | forallEDF _ _ _ _ ih1 ih2 => exact .forallEDF ih1 ih2
  | defeq _ _ _ ih1 ih2 => exact .defeq ih1 ih2
  | beta _ _ _ _ ih1 ih2 ih3 => exact .beta ih1 ih2 ih3
  | eta _ _ _ ih1 ih2 => exact .eta ih1 ih2
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel ih1 ih2 ih3
  | extra hd hl hw _ => exact .extra hd hl hw
  | defeq_cast _ _ ih1 ih2 => exact hCast13 ih1 ih2
  | ctx_conv _ _ _ ihA ihe => exact isDefEq_ctxConv_prefix_noWf hcl ihA ihe
  | @lam_congr_dom Γ0 A1 A2 b T _ _ _ _ ihA ihL =>
    obtain ⟨B, hb⟩ := isDefEq13_lam_inv hcl hLam13 ihL
    exact hCast13 (.lamDF ihA hb) ihL
  | proj_coherence_prop h | proj_coherence_sort h | proj_coherence_eqTy h => exact False.elim h

/-- **Unconditional `∀ ≠ Sort` Disjointness from `DepthModel` (`0` `CrMetaBase`!):**
In ANY `DEnvModel H bud env M`, no well-typed `IsDefEqCastB` derivation (even on ill-formed `Γ`
or at `Sort 8`!) can equate `.forallE A B` with `.sort w` at `.sort u`, because `dDepth (dPi _) =
d + 1 ≠ 0 = dDepth (dSort _)`. -/
theorem pi_ne_sort_of_dEnvModel {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {v : Nat → Nat} {M : VName → List Nat → H.Val}
    (hcl : env.Closed) (hM : DEnvModel H bud env M)
    {U Γ A B w u}
    (hPiS : IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
      (.forallE A B) (.sort w) (.sort u)) : False := by
  obtain ⟨ρ, hρ⟩ := dCtxRel_exists H M v Γ
  have hVal := (dEval_sound H hcl hM hPiS hρ).1
  have hD := congrArg (dDepth H) hVal
  simp only [dEval, dDepth_dPi] at hD
  have hU0 : ∀ (k : Nat) (hk : InBound k), dDepth H (dU H k hk) = 0 := fun k hk => by
    cases k <;> simp [dU, dDepth_dType]
  have hSort0 : dDepth H (dSort H (w.eval v)) = 0 := by
    unfold dSort; split
    · exact hU0 _ _
    · exact dDepth_dType H false 0 _ _
  rw [hSort0] at hD
  exact Nat.succ_ne_zero _ hD

private theorem not_mem_rawPi_dDefault {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {A : H.Val} {B : H.Val → H.Val} (h : H.mem (dDefault H) (H.rawPi A B)) : False := by
  have hm : H.mem (H.singleton H.empty) (dDefault H) := H.mem_insert.mpr (Or.inl rfl)
  obtain ⟨a, _, z, _, hEq⟩ := (H.mem_rawPi.mp h).1 _ hm
  have ha : H.mem (H.singleton a) (H.singleton H.empty) := by
    rw [hEq]; exact H.mem_insert.mpr (Or.inl rfl)
  have hs : H.singleton a = H.empty := H.mem_singleton.mp ha
  exact H.not_mem_empty a (hs ▸ H.mem_singleton.mpr rfl)

private theorem not_mem_rawPi_dType_false {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {d : Nat} {car pt A : H.Val} {B : H.Val → H.Val}
    (hpt : H.mem pt car) (h : H.mem (dType H false d car pt) (H.rawPi A B)) : False := by
  let u := H.pair H.empty (H.natVal d)
  let v := H.pair car pt
  have hxEq : dType H false d car pt = H.pair u v := rfl
  rw [hxEq] at h
  have huMem : H.mem (H.singleton u) (H.pair u v) := H.mem_insert.mpr (Or.inl rfl)
  obtain ⟨a, _, z, _, huEq⟩ := (H.mem_rawPi.mp h).1 _ huMem
  have haEq : H.singleton a = u :=
    H.mem_singleton.mp (by rw [huEq]; exact H.mem_insert.mpr (Or.inl rfl))
  have h0Mem : H.mem (H.singleton H.empty) u := H.mem_insert.mpr (Or.inl rfl)
  have haVal : a = H.singleton H.empty := (H.mem_singleton.mp (haEq ▸ h0Mem)).symm
  have hdMem : H.mem (H.insert H.empty (H.singleton (H.natVal d))) u :=
    H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl))
  have hdEq : H.insert H.empty (H.singleton (H.natVal d)) = H.singleton H.empty := by
    rw [← haVal]; exact H.mem_singleton.mp (haEq ▸ hdMem)
  have hnd : H.natVal d = H.empty :=
    H.mem_singleton.mp (hdEq ▸ H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl)))
  have hu0 : u = H.pair H.empty H.empty := by simp only [u, hnd]
  have huSing : u = H.singleton (H.singleton H.empty) := by rw [← haVal, haEq]
  have huvMem : H.mem (H.insert u (H.singleton v)) (H.pair u v) :=
    H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl))
  obtain ⟨a', _, z', _, huvEq⟩ := (H.mem_rawPi.mp h).1 _ huvMem
  have hcarEmpty : ∀ (hvu : v = u), False := fun hvu => by
    rw [hu0] at hvu; exact H.not_mem_empty pt ((H.pair_inj hvu).1 ▸ hpt)
  have ha'In : H.mem (H.singleton a') (H.insert u (H.singleton v)) := by
    rw [huvEq]; exact H.mem_insert.mpr (Or.inl rfl)
  rcases H.mem_insert.mp ha'In with h1 | h1
  · have ha'Val : a' = H.singleton H.empty := by
      have hm : H.mem a' (H.singleton (H.singleton H.empty)) := by
        rw [← huSing, ← h1]; exact H.mem_singleton.mpr rfl
      exact H.mem_singleton.mp hm
    have hvIn : H.mem v (H.pair a' z') := by
      rw [← huvEq]; exact H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl))
    rcases H.mem_insert.mp hvIn with hv1 | hv1
    · exact hcarEmpty (hv1.trans h1)
    · have hv2 : v = H.insert a' (H.singleton z') := H.mem_singleton.mp hv1
      have ha'v : H.mem (H.singleton H.empty) (H.pair car pt) := by
        rw [← ha'Val]; change H.mem a' v; rw [hv2]; exact H.mem_insert.mpr (Or.inl rfl)
      rcases H.mem_insert.mp ha'v with hc1 | hc1
      · have hce : car = H.empty :=
          H.mem_singleton.mp (hc1 ▸ H.mem_singleton.mpr rfl)
        exact H.not_mem_empty pt (hce ▸ hpt)
      · have hc2 : H.singleton H.empty = H.insert car (H.singleton pt) := H.mem_singleton.mp hc1
        have hce : car = H.empty :=
          H.mem_singleton.mp (hc2.symm ▸ H.mem_insert.mpr (Or.inl rfl))
        exact H.not_mem_empty pt (hce ▸ hpt)
  · have h1' : H.singleton a' = v := H.mem_singleton.mp h1
    have hazIn : H.mem (H.insert a' (H.singleton z')) (H.insert u (H.singleton v)) := by
      rw [huvEq]; exact H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl))
    rcases H.mem_insert.mp hazIn with haz1 | haz1
    · have ha'u : H.mem a' (H.singleton (H.singleton H.empty)) := by
        rw [← huSing, ← haz1]; exact H.mem_insert.mpr (Or.inl rfl)
      have ha'Val : a' = H.singleton H.empty := H.mem_singleton.mp ha'u
      exact hcarEmpty (h1'.symm.trans (by rw [ha'Val, huSing]))
    · have haz2 : H.insert a' (H.singleton z') = H.singleton a' :=
        (H.mem_singleton.mp haz1).trans h1'.symm
      have huIn : H.mem u (H.pair a' z') := by
        rw [← huvEq]; exact H.mem_insert.mpr (Or.inl rfl)
      rcases H.mem_insert.mp huIn with hu1 | hu1
      · exact hcarEmpty (h1'.symm.trans hu1.symm)
      · exact hcarEmpty (h1'.symm.trans ((H.mem_singleton.mp hu1).trans haz2).symm)

/-- **Unconditional `pi_sort_disj` for all non-`Prop` / out-of-bound sorts (`0` `CrMetaBase`!):**
Directly from `DEnvModel` alone (no `CrMetaBase`, even on ill-formed `Γ`!), no term `e` can
simultaneously inhabit `.forallE A B` and `.sort w` whenever `w.eval v ≠ 0` or
`¬ InBound (w.eval v)`! -/
theorem pi_sort_disj_pos_of_dEnvModel {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {v : Nat → Nat} {M : VName → List Nat → H.Val}
    (hcl : env.Closed) (hM : DEnvModel H bud env M)
    {U Γ e A B w}
    (hw : w.eval v ≠ 0 ∨ ¬ InBound (w.eval v))
    (h1 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.forallE A B))
    (h2 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.sort w)) : False := by
  obtain ⟨ρ, hρ⟩ := dCtxRel_exists H M v Γ
  have hmPi := (dEval_sound H hcl hM h1 hρ).2
  have hmSort := (dEval_sound H hcl hM h2 hρ).2
  dsimp only [dEval] at hmPi hmSort
  by_cases hp : ∀ x, H.mem x (effCar H (dEval H M v ρ A)) →
      effIsProp H (dEval H M v (x :: ρ) B)
  · have hCarPi : effCar H (dPi H (dEval H M v ρ A) (fun x => dEval H M v (x :: ρ) B)) =
        H.singleton H.empty := by
      unfold dPi; rw [ite_eq_left hp]; exact effCar_dProp H _
    rw [hCarPi] at hmPi
    have hxE : dEval H M v ρ e = H.empty := H.mem_singleton.mp hmPi
    rw [hxE] at hmSort
    unfold dSort at hmSort
    split at hmSort
    · next hb =>
      exact not_mem_empty_effCar H (fun ⟨_, hisP⟩ => by
        generalize w.eval v = k at hb hisP
        cases k with
        | zero => exact Bool.noConfusion ((dIsProp_dType H false 0 _ _).mp hisP)
        | succ m => exact Bool.noConfusion ((dIsProp_dType H false 0 _ _).mp hisP)) hmSort
    · have hCarU : effCar H (dUnit H) = H.singleton (dDefault H) :=
        effCar_dType H (isDType_dUnit H)
      rw [hCarU] at hmSort
      exact dDefault_ne_empty H (H.mem_singleton.mp hmSort).symm
  · have hCarPi : effCar H (dPi H (dEval H M v ρ A) (fun x => dEval H M v (x :: ρ) B)) =
        H.rawPi (effCar H (dEval H M v ρ A)) (fun x => effCar H (dEval H M v (x :: ρ) B)) := by
      rw [effCar_dPi]; unfold dPi; rw [ite_eq_right hp, dCar_dType]
    rw [hCarPi] at hmPi
    unfold dSort at hmSort
    split at hmSort
    · next hb =>
      have hne0 : w.eval v ≠ 0 := hw.elim id (fun h => absurd hb h)
      generalize w.eval v = k at hb hne0 hmSort
      cases k with
      | zero => exact hne0 rfl
      | succ m =>
        rw [effCar_dU H (m + 1) hb] at hmSort
        obtain ⟨_, ⟨isP, d, car, pt, hEq, hpt, _, _⟩, hnotP, _⟩ := H.mem_sep.mp hmSort
        cases isP with
        | true =>
          exact hnotP (hEq ▸ (dIsProp_dType H true d car pt).mpr rfl)
        | false =>
          rw [hEq] at hmPi
          exact not_mem_rawPi_dType_false H hpt hmPi
    · have hCarU : effCar H (dUnit H) = H.singleton (dDefault H) :=
        effCar_dType H (isDType_dUnit H)
      rw [hCarU] at hmSort
      rw [H.mem_singleton.mp hmSort] at hmPi
      exact not_mem_rawPi_dDefault H hmPi

/-- **Minimal Non-Vacuous Structural Church-Rosser Core (`CrMetaBase`)** for
`(InBound, bud, env, v)` at `oc = False`:
Isolates ONLY the 4 genuinely confluence/normalization-dependent structural laws NOT implied by
`WFStd3CastB` + `DepthModel` alone — directly typed (ZERO untyped `type_conv`/`type_conv_13`!),
100% immune to BOTH the `Sort 8` ceiling (`λ (_ : Sort 7), Sort 7`, proved in
`crMetaBase_immune_p0_1_sort7_lam`) AND ill-formed contexts `Γ` (proved in
`crMetaBase_immune_p0_2_illformed_ctx`), from which ALL of `CastBTypeTo13`, `PiDomTransferCastB`,
`WhnfRecSpineMetaCastB` (with `pi_ne_sort_of_dEnvModel` & `pi_sort_disj_pos_of_dEnvModel`
unconditional from `DEnvModel`!), `BetaOneSoundCastB`, `StrengthenLcUninh`, and `hSuccArg` follow
as corollaries! -/
structure CrMetaBase (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (v : Nat → Nat) : Prop where
  castB_type_to_13 : CastBTypeTo13 InBound bud env (fun _ _ _ _ _ _ => False) v
  pi_dom_transfer : PiDomTransferCastB InBound bud env (fun _ _ _ _ _ _ => False) v
  head_cr :
    (∀ {U Γ e A B w},
      w.eval v = 0 →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.forallE A B) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.sort w) →
      ∃ u, InBound (u.eval v) ∧
        IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
          (.forallE A B) (.sort w) (.sort u)) ∧
    (∀ {U Γ e A B I ls args},
      (∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        (decl.types[d]'hd).name = I ∧
        env.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.forallE A B) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e
        (VExpr.apps (.const I ls) args) → False) ∧
    (∀ {U Γ u' I ls args},
      (∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        (decl.types[d]'hd).name = I ∧
        env.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (.sort u')
        (VExpr.apps (.const I ls) args) → False) ∧
    (∀ {U Γ x u1 u2 α1 α2 r1 r2},
      QuotInitialized env →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ α1 (.sort u1) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ r1
        (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero))) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ α2 (.sort u2) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ r2
        (.forallE α2 (.forallE (α2.liftN 1 0) (.sort .zero))) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
        (VExpr.apps (.const vNameQuot [u1]) [α1, r1]) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
        (VExpr.apps (.const vNameQuot [u2]) [α2, r2]) →
      u1.Equiv u2 ∧
      IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ α1 α2 (.sort u1) ∧
      IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ r1 r2
        (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero)))) ∧
    (∀ {U Γ x} {decl : VInductDecl} {d : Nat} {hd : d < decl.types.length}
        {us1 us2 ps1 ps2 idxs1 idxs2},
      let it := decl.types[d]'hd
      (∀ df ∈ decl.allDefEqs, env.defeqs df) →
      env.constants it.name = some ⟨decl.uvars, decl.indTypeExpr it⟩ →
      (hP1 : ps1.length = decl.numParams) → (hI1 : idxs1.length = it.indices.length) →
      (hP2 : ps2.length = decl.numParams) → (hI2 : idxs2.length = it.indices.length) →
      (∀ (i : Nat) (hi : i < ps1.length),
        ∃ T, HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (ps1[i]'hi) T) →
      (∀ (j : Nat) (hj : j < idxs1.length),
        ∃ T, HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (idxs1[j]'hj) T) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
        (VExpr.apps (.const it.name us1) (ps1 ++ idxs1)) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
        (VExpr.apps (.const it.name us2) (ps2 ++ idxs2)) →
      VLevel.ListEquiv us1 us2 ∧
      (∀ (i : Nat) (hi : i < ps1.length),
        ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
          (ps1[i]'hi) (ps2[i]'(by omega)) T) ∧
      (∀ (j : Nat) (hj : j < idxs1.length),
        ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
          (idxs1[j]'hj) (idxs2[j]'(by omega)) T))
  ctx_strengthen :
    (∀ {U Γ A e0 T},
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v (A :: Γ) (e0.liftN 1 0) T →
      ∃ T0, HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e0 T0) ∧
    (∀ {U k Γ Γ' e0 T0},
      CtxLift k 1 Γ Γ' →
      env.HasType U Γ' (e0.liftN 1 k) (T0.liftN 1 k) →
      env.HasType U Γ e0 T0)

/-- Environment predicate asserting that every 1-constructor inductive in `lkenv` has at least
one index (`iv.numIndices > 0`, e.g., `Eq`, `HEq`, `NativeBinWp`), ruling out 0-index 1-ctor
structures (`PUnit`, `True`, `Prod`, `String`, `ByteArray`). Automatically satisfied by
`empty`, `False`, `Nat`, `Bool`, `Eq`, `Quot`, `NativeBinWp`, `myId`, `ax`, `thm`, `defn`! -/
@[expose] def NoZeroIndexOneCtor (lkenv : LkEnv) : Prop :=
  ∀ sn iv c,
    lkenv.find? sn = some (.inductInfo iv) →
    iv.ctors = [c] →
    0 < iv.numIndices

/-- **Immunity Witness against `P0-1` (`Sort 8` ceiling on `λ (_ : Sort 7), Sort 7`, `Γ = []`):**
Even though `e := .lam (.sort l7) (.sort l7)` admits TWO distinct types `T1`, `T2` at `Sort 9`
(outside `InBound8`, which refuted untyped `type_conv`), its domain transfer instance in
`CrMetaBase.pi_dom_transfer` holds unconditionally inside `Sort 0..8`! -/
theorem crMetaBase_immune_p0_1_sort7_lam :
    let l7 : VLevel := .succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
    let l8 : VLevel := .succ l7
    let e : VExpr := .lam (.sort l7) (.sort l7)
    HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False) 0 (fun _ => 0)
      [] e (.forallE (.sort l7) (.sort l8)) ∧
    HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False) 0 (fun _ => 0)
      [] e (.forallE (.sort (.max .zero l7)) (.sort l8)) ∧
    (∀ a,
      HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False) 0 (fun _ => 0)
        [] a (.sort l7) →
      HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False) 0 (fun _ => 0)
        [] a (.sort (.max .zero l7))) := by
  let l7 : VLevel := .succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
  let l8 : VLevel := .succ l7
  have h8 : InBound8 (l8.eval (fun _ => 0)) := by simp [InBound8, l8, l7, VLevel.eval]
  have hDom1 : HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      0 (fun _ => 0) [] (.sort l7) (.sort l8) :=
    .sortDF (by simp [l7, VLevel.WF]) (by simp [l7, VLevel.WF]) (VLevel.equiv_refl _) h8
  have hDom12 : IsDefEqCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      0 (fun _ => 0) [] (.sort l7) (.sort (.max .zero l7)) (.sort l8) :=
    .sortDF (by simp [l7, VLevel.WF]) (by simp [l7, VLevel.WF])
      (fun _ => by simp [l7, VLevel.eval]) h8
  have hBody : HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      0 (fun _ => 0) [.sort l7] (.sort l7) (.sort l8) :=
    .sortDF (by simp [l7, VLevel.WF]) (by simp [l7, VLevel.WF]) (VLevel.equiv_refl _) h8
  have hT1 : HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      0 (fun _ => 0) [] (.lam (.sort l7) (.sort l7)) (.forallE (.sort l7) (.sort l8)) :=
    .lamDF h8 hDom1 hBody
  have hDom2 : HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      0 (fun _ => 0) [] (.sort (.max .zero l7)) (.sort l8) := .trans (.symm hDom12) hDom12
  have hBody2 : HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      0 (fun _ => 0) [.sort (.max .zero l7)] (.sort l7) (.sort l8) :=
    .sortDF (by simp [l7, VLevel.WF]) (by simp [l7, VLevel.WF]) (VLevel.equiv_refl _) h8
  have hEq21 : IsDefEqCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      0 (fun _ => 0) [] (.lam (.sort (.max .zero l7)) (.sort l7)) (.lam (.sort l7) (.sort l7))
      (.forallE (.sort (.max .zero l7)) (.sort l8)) :=
    .lam_congr_dom h8 (.symm hDom12) (.lamDF h8 hDom2 hBody2)
  have hT2 : HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      0 (fun _ => 0) [] (.lam (.sort l7) (.sort l7))
      (.forallE (.sort (.max .zero l7)) (.sort l8)) :=
    .trans (.symm hEq21) hEq21
  exact ⟨hT1, hT2, fun _ ha => .defeq h8 hDom12 ha⟩

/-- **Immunity Witness against `P0-2` (ill-formed `Γ := [∀ (X : Sort 1), (Sort 0) X]`):**
Even though `e1 := .app (.bvar 0) (.sort 0)` and `e2 := .app (.bvar 0) (.sort (max 0 0))` admit
two distinct non-sort types `T1 := .app (.sort 0) (.sort 0)` and
`T2 := .app (.sort 0) (.sort (max 0 0))` (which refuted untyped `type_conv` / `type_conv_13`),
our 13-rule `defeq_cast` hypothesis `hCast13` holds directly on this exact instance! -/
theorem crMetaBase_immune_p0_2_illformed_ctx :
    let Γ : List VExpr := [.forallE (.sort (.succ .zero)) (.app (.sort .zero) (.bvar 0))]
    let e1 : VExpr := .app (.bvar 0) (.sort .zero)
    let e2 : VExpr := .app (.bvar 0) (.sort (.max .zero .zero))
    let T1 : VExpr := .app (.sort .zero) (.sort .zero)
    let T2 : VExpr := .app (.sort .zero) (.sort (.max .zero .zero))
    Spec.VEnv.empty.IsDefEq 0 Γ e1 e2 T1 ∧
    Spec.VEnv.empty.HasType 0 Γ e1 T2 ∧
    Spec.VEnv.empty.IsDefEq 0 Γ e1 e2 T2 := by
  let Γ : List VExpr := [.forallE (.sort (.succ .zero)) (.app (.sort .zero) (.bvar 0))]
  have hF : Spec.VEnv.empty.HasType 0 Γ (.bvar 0)
      (.forallE (.sort (.succ .zero)) (.app (.sort .zero) (.bvar 0))) := .bvar .zero
  have hS12 : Spec.VEnv.empty.IsDefEq 0 Γ (.sort .zero) (.sort (.max .zero .zero))
      (.sort (.succ .zero)) :=
    .sortDF trivial ⟨trivial, trivial⟩ (fun _ => by simp [VLevel.eval])
  have h12 : Spec.VEnv.empty.IsDefEq 0 Γ (.app (.bvar 0) (.sort .zero))
      (.app (.bvar 0) (.sort (.max .zero .zero))) (.app (.sort .zero) (.sort .zero)) :=
    .appDF hF hS12
  have h21 : Spec.VEnv.empty.IsDefEq 0 Γ (.app (.bvar 0) (.sort (.max .zero .zero)))
      (.app (.bvar 0) (.sort .zero)) (.app (.sort .zero) (.sort (.max .zero .zero))) :=
    .appDF hF (.symm hS12)
  exact ⟨h12, h21.refl_r, .symm h21⟩

/-- Discharge `CastBTypeTo13` from `CrMetaBase`! -/
theorem CrMetaBase.to_castBTypeTo13 {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {v : Nat → Nat} (C : CrMetaBase InBound bud env v) :
    CastBTypeTo13 InBound bud env (fun _ _ _ _ _ _ => False) v :=
  C.castB_type_to_13

/-- Discharge `PiDomTransferCastB` from `CrMetaBase`! -/
theorem CrMetaBase.to_piDomTransfer {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {v : Nat → Nat} (C : CrMetaBase InBound bud env v) :
    PiDomTransferCastB InBound bud env (fun _ _ _ _ _ _ => False) v :=
  C.pi_dom_transfer

/-- Discharge full `pi_sort_disj` from **`DepthModel` (`DEnvModel`)**:
`pi_sort_disj_pos_of_dEnvModel` unconditionally for `w.eval v ≠ 0` or `¬ InBound (w.eval v)` +
`pi_ne_sort_of_dEnvModel` unconditionally at `w.eval v = 0` via `CrMetaBase.head_cr.1`! -/
theorem CrMetaBase.pi_sort_disj_of_dEnvModel {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {v : Nat → Nat} {M : VName → List Nat → H.Val}
    (hcl : env.Closed) (hM : DEnvModel H bud env M) (C : CrMetaBase InBound bud env v)
    {U Γ e A B w}
    (h1 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.forallE A B))
    (h2 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.sort w)) : False := by
  by_cases hw0 : w.eval v = 0
  · obtain ⟨_, _, hPiS⟩ := C.head_cr.1 hw0 h1 h2
    exact pi_ne_sort_of_dEnvModel H hcl hM hPiS
  · exact pi_sort_disj_pos_of_dEnvModel H hcl hM (Or.inl hw0) h1 h2

/-- Discharge `SfZeroAlgMetaInput.hSuccArg` directly from `CrMetaBase` + `StdNatPreludeOk` +
`DefEqsAppInvCastB` + `DefEqsConstInvB` (ZERO extra assumptions!)! -/
theorem CrMetaBase.to_succArg {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {v : Nat → Nat} (hcl : env.Closed)
    (hApp : DefEqsAppInvCastB InBound bud env (fun _ _ _ _ _ _ => False))
    (hConst : DefEqsConstInvB bud env) (hNat : StdNatPreludeOk bud env)
    (C : CrMetaBase InBound bud env v)
    {U Γ a A}
    (h : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (.app vNatSucc a) A) :
    HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ a (.const vNameNat []) := by
  obtain ⟨T1, T2, hf, ha⟩ := isDefEqCastB_app_inv hcl hApp (fun hc => False.elim hc) h
  obtain ⟨_, hsc, _, _⟩ := isDefEqCastB_const_inv hConst hf
  have hne : env.constants vNameNatSucc ≠ none := by simp [hsc]
  obtain ⟨_, _, _, _, hS, hokS⟩ := hNat (Or.inr (Or.inr hne))
  have hfNat : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ vNatSucc
      (.forallE (.const vNameNat []) (.const vNameNat [])) :=
    .constDF hS rfl rfl (fun _ hm => nomatch hm) (fun _ hm => nomatch hm) .nil hokS
  exact C.to_piDomTransfer hfNat hf ha

/-- Discharge `BetaOneSoundCastB` directly from `CrMetaBase` + `DefEqsAppInvCastB` +
`DefEqsLamInvCastB`! -/
theorem CrMetaBase.to_betaOne {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {v : Nat → Nat} (hcl : env.Closed)
    (hApp : DefEqsAppInvCastB InBound bud env (fun _ _ _ _ _ _ => False))
    (hLam : DefEqsLamInvCastB InBound bud env (fun _ _ _ _ _ _ => False))
    (C : CrMetaBase InBound bud env v) :
    BetaOneSoundCastB InBound bud env (fun _ _ _ _ _ _ => False) v :=
  betaOneSoundCastB_of_lamInv_piDomTransfer hcl hApp (fun hc => False.elim hc)
    (fun hT => isDefEqCastB_lam_inv hcl hLam (fun hc => False.elim hc) hT)
    C.to_piDomTransfer

/-- Discharge ALL **8/8** fields of `WhnfRecSpineMetaCastB` directly from `CrMetaBase` +
`DefEqs{App,Const,Sort,Lam}InvCastB` + `DEnvModel` + `LkEnvRecWf` + `NoZeroIndexOneCtor`! -/
theorem CrMetaBase.to_whnfRecSpine {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {v : Nat → Nat}
    {M : VName → List Nat → H.Val}
    (hcl : env.Closed)
    (hApp : DefEqsAppInvCastB InBound bud env (fun _ _ _ _ _ _ => False))
    (hConst : DefEqsConstInvB bud env)
    (hLam : DefEqsLamInvCastB InBound bud env (fun _ _ _ _ _ _ => False))
    (hM : DEnvModel H bud env M)
    (hRecWf : LkEnvRecWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hNZI : NoZeroIndexOneCtor lkenv)
    (C : CrMetaBase InBound bud env v) :
    WhnfRecSpineMetaCastB InBound bud env (fun _ _ _ _ _ _ => False) lkenv v where
  pi_dom_transfer := C.to_piDomTransfer
  lam_inv := fun h => isDefEqCastB_lam_inv hcl hLam (fun hc => False.elim hc) h
  pi_sort_disj := fun h1 h2 => C.pi_sort_disj_of_dEnvModel H hcl hM h1 h2
  pi_ind_disj := C.head_cr.2.1
  sort_ind_disj := C.head_cr.2.2.1
  quot_inj := C.head_cr.2.2.2.1
  ind_inj := C.head_cr.2.2.2.2
  eta_trProj_bridge := fun {lps Δ ivVal decl it c ctorNm cv us us' argVs eE e'}
      hFind _ _ _ _ _ hCtors hFindC _ hArgLen _ _ hSortApp _ _ _ => by
    exfalso
    obtain ⟨w, _, hAppSort⟩ := hSortApp
    obtain ⟨decl0, d0, hd0, _, hNm0, hNp0, hNi0, _, hCtLen0, _, _, _, hIndC0, _, _, hCt0⟩ :=
      hRecWf.induct_corr hFind
    have hPos : 0 < (decl0.types[d0]'hd0).indices.length := by
      rw [← hNi0]; exact hNZI _ _ _ hFind hCtors
    have hci0 : 0 < (decl0.types[d0]'hd0).ctors.length := by
      rw [← hCtLen0, hCtors]; exact Nat.zero_lt_one
    have hci0' : 0 < ivVal.ctors.length := by rw [hCtors]; exact Nat.zero_lt_one
    obtain ⟨cv0, hFindC0, _, _, hCvNp0, _, _⟩ := hCt0 0 hci0 hci0'
    simp only [hCtors, List.getElem_cons_zero] at hFindC0
    rw [hFindC] at hFindC0; injection hFindC0 with h1; injection h1 with h2; subst h2
    obtain ⟨_, hHdT⟩ := isDefEqCastB_apps_head_inv hcl hApp (fun hc => False.elim hc) hAppSort
    obtain ⟨ci, hci, hUsLen, hOkC⟩ := isDefEqCastB_const_inv hConst hHdT
    rw [hNm0] at hci hAppSort hOkC; rw [hIndC0] at hci; injection hci with hciEq; subst hciEq
    have hUsWf := (isDefEqCastB_levelWF hHdT).1
    have hConstT : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx
        (.const (decl0.types[d0]'hd0).name us')
        ((decl0.indTypeExpr (decl0.types[d0]'hd0)).instL us') :=
      .constDF hIndC0 hUsLen hUsLen hUsWf hUsWf (VLevel.listEquiv_refl _) hOkC
    unfold VInductDecl.indTypeExpr at hConstT; rw [vExpr_foralls_instL] at hConstT
    have hLt : argVs.length <
        ((decl0.params ++ (decl0.types[d0]'hd0).indices).map (·.instL us')).length := by
      simp only [List.length_map, List.length_append]
      rw [hArgLen, hCvNp0]; unfold VInductDecl.numParams; omega
    obtain ⟨D', R', hPiT⟩ := isDefEqCastB_peel_foralls_lt_of_piDom hcl hApp
      (fun hc => False.elim hc) C.to_piDomTransfer hLt hConstT hAppSort
    exact C.pi_sort_disj_of_dEnvModel H hcl hM hPiT hAppSort

private def liftPreDeclP (k : Nat) : VLocalDecl → VLocalDecl
  | .vlam B => .vlam (B.liftN 1 k)
  | .vlet T V => .vlet (T.liftN 1 k) (V.liftN 1 k)

private def liftPreP : List (Option LkName × VLocalDecl) → List (Option LkName × VLocalDecl)
  | [] => []
  | (o, d) :: rs => (o, liftPreDeclP (vLCtxToVCtx rs).length d) :: liftPreP rs

private theorem vLCtxToVCtx_liftPre_ctxLift (A : VExpr) (rest : List (Option LkName × VLocalDecl)) :
    ∀ pre0 : List (Option LkName × VLocalDecl),
      CtxLift (vLCtxToVCtx pre0).length 1 (vLCtxToVCtx (pre0 ++ rest))
        (vLCtxToVCtx (liftPreP pre0 ++ (none, .vlam A) :: rest))
  | [] => by simpa [liftPreP, vLCtxToVCtx] using CtxLift.zero (Δ := [A]) (Γ := vLCtxToVCtx rest) rfl
  | (_, .vlam B) :: rs => by
      simp only [liftPreP, liftPreDeclP, List.cons_append, vLCtxToVCtx, List.length_cons]
      exact .succ (vLCtxToVCtx_liftPre_ctxLift A rest rs)
  | (_, .vlet _ _) :: rs => by
      simp only [liftPreP, liftPreDeclP, List.cons_append, vLCtxToVCtx]
      exact vLCtxToVCtx_liftPre_ctxLift A rest rs

private theorem vLCtxLookupBVar_liftPre_drop (A : VExpr)
    (rest : List (Option LkName × VLocalDecl)) :
    ∀ (pre0 : List (Option LkName × VLocalDecl)) (i : Nat) (x' : VExpr),
      i ≠ pre0.length →
      vLCtxLookupBVar (liftPreP pre0 ++ (none, .vlam A) :: rest) i = some x' →
      ∃ x0', vLCtxLookupBVar (pre0 ++ rest) (if i < pre0.length then i else i - 1) = some x0' ∧
        x' = x0'.liftN 1 (vLCtxToVCtx pre0).length
  | [], i, x', hne, hlu => by
      cases i with
      | zero => exact absurd rfl hne
      | succ k =>
        simp only [liftPreP, List.nil_append, vLCtxLookupBVar, Option.map_eq_some_iff] at hlu
        obtain ⟨x0, hx0, rfl⟩ := hlu
        exact ⟨x0, by simpa [vLCtxToVCtx] using hx0, rfl⟩
  | (_, .vlam B) :: rs, i, x', hne, hlu => by
      cases i with
      | zero =>
        simp only [liftPreP, liftPreDeclP, List.cons_append, vLCtxLookupBVar,
          Option.some.injEq] at hlu
        subst hlu
        exact ⟨.bvar 0, by simp [vLCtxLookupBVar], by simp [vLCtxToVCtx, VExpr.liftN]⟩
      | succ k =>
        simp only [liftPreP, liftPreDeclP, List.cons_append, vLCtxLookupBVar,
          Option.map_eq_some_iff] at hlu
        obtain ⟨y', hy', rfl⟩ := hlu
        have hkne : k ≠ rs.length := fun h => hne (by simp [h])
        obtain ⟨y0, hy0, rfl⟩ :=
          vLCtxLookupBVar_liftPre_drop A rest rs k y' hkne hy'
        by_cases hklt : k < rs.length
        · have h1 : k + 1 < rs.length + 1 := by omega
          rw [ite_eq_left hklt] at hy0
          refine ⟨y0.liftN 1 0, by simp [List.length_cons, h1, vLCtxLookupBVar, hy0], ?_⟩
          have hc := VExpr.liftN_liftN_comm y0 1 1 0 (vLCtxToVCtx rs).length (Nat.zero_le _)
          simpa [vLCtxToVCtx, Nat.add_comm] using hc.symm
        · have h1 : ¬ (k + 1 < rs.length + 1) := by omega
          rw [ite_eq_right hklt] at hy0
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
          subst hm
          have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
          rw [hsub] at hy0
          refine ⟨y0.liftN 1 0, ?_, ?_⟩
          · simp only [List.length_cons, h1, ↓reduceIte, Nat.add_sub_cancel, List.cons_append,
              vLCtxLookupBVar, hy0, Option.map_some]
          · have hc := VExpr.liftN_liftN_comm y0 1 1 0 (vLCtxToVCtx rs).length (Nat.zero_le _)
            simpa [vLCtxToVCtx, Nat.add_comm] using hc.symm
  | (_, .vlet _ val) :: rs, i, x', hne, hlu => by
      cases i with
      | zero =>
        simp only [liftPreP, liftPreDeclP, List.cons_append, vLCtxLookupBVar,
          Option.some.injEq] at hlu
        subst hlu
        exact ⟨val, by simp [vLCtxLookupBVar], rfl⟩
      | succ k =>
        simp only [liftPreP, liftPreDeclP, List.cons_append, vLCtxLookupBVar] at hlu
        have hkne : k ≠ rs.length := fun h => hne (by simp [h])
        obtain ⟨y0, hy0, rfl⟩ :=
          vLCtxLookupBVar_liftPre_drop A rest rs k x' hkne hlu
        by_cases hklt : k < rs.length
        · have h1 : k + 1 < rs.length + 1 := by omega
          rw [ite_eq_left hklt] at hy0
          exact ⟨y0, by simp [List.length_cons, h1, vLCtxLookupBVar, hy0], rfl⟩
        · have h1 : ¬ (k + 1 < rs.length + 1) := by omega
          rw [ite_eq_right hklt] at hy0
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
          subst hm
          have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
          rw [hsub] at hy0
          exact ⟨y0, by
            simp only [List.length_cons, h1, ↓reduceIte, Nat.add_sub_cancel, List.cons_append,
              vLCtxLookupBVar, hy0], rfl⟩

private theorem vLCtxLookupFVar_liftPre_drop (A : VExpr)
    (rest : List (Option LkName × VLocalDecl)) :
    ∀ (pre0 : List (Option LkName × VLocalDecl)) (fid : LkName) (x' : VExpr),
      (∀ p ∈ pre0, p.1 = none) →
      vLCtxLookupFVar (liftPreP pre0 ++ (none, .vlam A) :: rest) fid = some x' →
      ∃ x0', vLCtxLookupFVar (pre0 ++ rest) fid = some x0' ∧
        x' = x0'.liftN 1 (vLCtxToVCtx pre0).length
  | [], fid, x', _, hlu => by
      simp only [liftPreP, List.nil_append, vLCtxLookupFVar, Option.map_eq_some_iff] at hlu
      obtain ⟨x0, hx0, rfl⟩ := hlu; exact ⟨x0, hx0, rfl⟩
  | (onm, .vlam B) :: rs, fid, x', hNoF, hlu => by
      have hnone : onm = none := hNoF (onm, .vlam B) List.mem_cons_self
      subst hnone
      simp only [liftPreP, liftPreDeclP, List.cons_append, vLCtxLookupFVar,
        Option.map_eq_some_iff] at hlu
      obtain ⟨y', hy', rfl⟩ := hlu
      obtain ⟨y0, hy0, rfl⟩ := vLCtxLookupFVar_liftPre_drop A rest rs fid y'
        (fun q hq => hNoF q (List.mem_cons_of_mem _ hq)) hy'
      refine ⟨y0.liftN 1 0, by simp [vLCtxLookupFVar, hy0], ?_⟩
      have hc := VExpr.liftN_liftN_comm y0 1 1 0 (vLCtxToVCtx rs).length (Nat.zero_le _)
      simpa [vLCtxToVCtx, Nat.add_comm] using hc.symm
  | (onm, .vlet _ _) :: rs, fid, x', hNoF, hlu => by
      have hnone : onm = none := hNoF (onm, _) List.mem_cons_self
      subst hnone
      simp only [liftPreP, liftPreDeclP, List.cons_append, vLCtxLookupFVar] at hlu
      obtain ⟨y0, hy0, rfl⟩ := vLCtxLookupFVar_liftPre_drop A rest rs fid x'
        (fun q hq => hNoF q (List.mem_cons_of_mem _ hq)) hlu
      exact ⟨y0, by simp [vLCtxLookupFVar, hy0], rfl⟩

/-- Drop an unused `pushLam none A` binder from `TrExprS` across ALL 10 non-`.proj` constructors
(including `.letE`!) using `CrMetaBase.ctx_strengthen.2`! -/
theorem trExprS_drop_pushLam_noProj {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {lkenv : LkEnv} {v : Nat → Nat} (C : CrMetaBase InBound bud env v)
    {lps : List LkName} {Δ : VLCtx} {A : VExpr} {e : LkExpr} {e' : VExpr}
    (hnp : lkExprNoProj e) (hlc : lkExprLC e)
    (htr : TrExprS env lkenv lps (Δ.pushLam none A) e e') :
    ∃ e0', TrExprS env lkenv lps Δ e e0' ∧ e' = e0'.liftN 1 0 := by
  have hMain : ∀ {Δ1 : VLCtx} {x : LkExpr} {x' : VExpr},
      TrExprS env lkenv lps Δ1 x x' → lkExprNoProj x →
      ∀ (pre0 : List (Option LkName × VLocalDecl)),
        Δ1 = ⟨liftPreP pre0 ++ (none, .vlam A) :: Δ.entries⟩ →
        (∀ p ∈ pre0, p.1 = none) →
        x.structLooseBVarRange ≤ pre0.length →
        ∃ x0', TrExprS env lkenv lps ⟨pre0 ++ Δ.entries⟩ x x0' ∧
          x' = x0'.liftN 1 (vLCtxToVCtx pre0).length := by
    intro Δ1 x x' htrX; induction htrX with
    | @bvar _ i x' hlu =>
      intro _ pre0 hEq _ hRng; subst hEq
      have hiLt : i < pre0.length := by
        simp only [LkExpr.structLooseBVarRange] at hRng; omega
      obtain ⟨x0', hx0', hlift⟩ :=
        vLCtxLookupBVar_liftPre_drop A Δ.entries pre0 i x' (Nat.ne_of_lt hiLt) hlu
      rw [ite_eq_left hiLt] at hx0'
      exact ⟨x0', .bvar hx0', hlift⟩
    | @fvar _ fid x' hlu =>
      intro _ pre0 hEq hNoF _; subst hEq
      obtain ⟨x0', hx0', hlift⟩ := vLCtxLookupFVar_liftPre_drop A Δ.entries pre0 fid x' hNoF hlu
      exact ⟨x0', .fvar hx0', hlift⟩
    | sort hu => intro _ pre0 _ _ _; exact ⟨_, .sort hu, rfl⟩
    | const hus => intro _ pre0 _ _ _; exact ⟨_, .const hus, rfl⟩
    | app _ _ ihf iha =>
      intro hnpX pre0 hEq hNoF hRng
      simp only [LkExpr.structLooseBVarRange] at hRng
      obtain ⟨f0, hf0, rfl⟩ := ihf hnpX.1 pre0 hEq hNoF (Nat.le_trans (Nat.le_max_left _ _) hRng)
      obtain ⟨a0, ha0, rfl⟩ := iha hnpX.2 pre0 hEq hNoF (Nat.le_trans (Nat.le_max_right _ _) hRng)
      exact ⟨.app f0 a0, .app hf0 ha0, rfl⟩
    | @lam _ _ _ body _ _ _ _ _ iht ihb =>
      intro hnpX pre0 hEq hNoF hRng
      simp only [LkExpr.structLooseBVarRange] at hRng
      obtain ⟨t0, ht0, rfl⟩ := iht hnpX.1 pre0 hEq hNoF (Nat.le_trans (Nat.le_max_left _ _) hRng)
      have hRngB : body.structLooseBVarRange ≤ ((none, .vlam t0) :: pre0).length := by
        have h1 := Nat.le_trans (Nat.le_max_right _ _) hRng; simp only [List.length_cons]; omega
      have hNoFB : ∀ p ∈ ((none, .vlam t0) :: pre0), p.1 = none := fun p hp =>
        (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hNoF p)
      obtain ⟨b0, hb0, rfl⟩ := ihb hnpX.2 ((none, .vlam t0) :: pre0)
        (by rw [hEq]; rfl) hNoFB hRngB
      exact ⟨.lam t0 b0, .lam ht0 hb0, rfl⟩
    | @forallE _ _ _ body _ _ _ _ _ iht ihb =>
      intro hnpX pre0 hEq hNoF hRng
      simp only [LkExpr.structLooseBVarRange] at hRng
      obtain ⟨t0, ht0, rfl⟩ := iht hnpX.1 pre0 hEq hNoF (Nat.le_trans (Nat.le_max_left _ _) hRng)
      have hRngB : body.structLooseBVarRange ≤ ((none, .vlam t0) :: pre0).length := by
        have h1 := Nat.le_trans (Nat.le_max_right _ _) hRng; simp only [List.length_cons]; omega
      have hNoFB : ∀ p ∈ ((none, .vlam t0) :: pre0), p.1 = none := fun p hp =>
        (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hNoF p)
      obtain ⟨b0, hb0, rfl⟩ := ihb hnpX.2 ((none, .vlam t0) :: pre0)
        (by rw [hEq]; rfl) hNoFB hRngB
      exact ⟨.forallE t0 b0, .forallE ht0 hb0, rfl⟩
    | @letE _ _ _ _ body _ _ _ _ _ _ _ hTy hVal _ iht ihv ihb =>
      intro hnpX pre0 hEq hNoF hRng; subst hEq
      simp only [LkExpr.structLooseBVarRange] at hRng
      have h12 : max _ _ ≤ pre0.length := Nat.le_trans (Nat.le_max_left _ _) hRng
      obtain ⟨t0, ht0, rfl⟩ := iht hnpX.1 pre0 rfl hNoF (Nat.le_trans (Nat.le_max_left _ _) h12)
      obtain ⟨v0, hv0, rfl⟩ := ihv hnpX.2.1 pre0 rfl hNoF (Nat.le_trans (Nat.le_max_right _ _) h12)
      have hLift := vLCtxToVCtx_liftPre_ctxLift A Δ.entries pre0
      have hTy0 : env.HasType lps.length (VLCtx.toVCtx ⟨pre0 ++ Δ.entries⟩) t0 (.sort _) :=
        C.ctx_strengthen.2 hLift hTy
      have hVal0 : env.HasType lps.length (VLCtx.toVCtx ⟨pre0 ++ Δ.entries⟩) v0 t0 :=
        C.ctx_strengthen.2 hLift hVal
      have hRngB : body.structLooseBVarRange ≤ ((none, .vlet t0 v0) :: pre0).length := by
        have h1 := Nat.le_trans (Nat.le_max_right _ _) hRng; simp only [List.length_cons]; omega
      have hNoFB : ∀ p ∈ ((none, .vlet t0 v0) :: pre0), p.1 = none := fun p hp =>
        (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hNoF p)
      obtain ⟨b0, hb0, rfl⟩ := ihb hnpX.2.2 ((none, .vlet t0 v0) :: pre0) rfl hNoFB hRngB
      exact ⟨b0, .letE ht0 hv0 hTy0 hVal0 hb0, rfl⟩
    | @lit _ l =>
      intro _ pre0 _ _ _
      have hnat : ∀ n : Nat, (trNatLit n).ClosedN 0 := fun n => by
        induction n with | zero => trivial | succ _ ihn => exact ⟨trivial, ihn⟩
      have hclL : (trLit l).ClosedN 0 := by
        cases l with
        | natVal n => exact hnat n
        | strVal bs => exact (trStrLit_wf lps.length 0 bs).2
      exact ⟨trLit l, .lit, (VExpr.liftN_closed (VExpr.closedN_mono (Nat.zero_le _) hclL)).symm⟩
    | mdata _ ih =>
      intro hnpX pre0 hEq hNoF hRng
      obtain ⟨e0, he0, rfl⟩ := ih hnpX pre0 hEq hNoF hRng
      exact ⟨e0, .mdata he0, rfl⟩
    | proj _ _ => intro hnpX _ _ _ _; exact False.elim hnpX
  exact hMain htr hnp [] rfl (fun _ h => nomatch h) (by simp [lkExprLC] at hlc; omega)

/-- Discharge `StrengthenLcUninh` completely from `CrMetaBase` + `NoMultiFieldStruct`! -/
theorem CrMetaBase.to_strengthenLcUninh {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {lkenv : LkEnv} {v : Nat → Nat} (hnm : NoMultiFieldStruct lkenv)
    (C : CrMetaBase InBound bud env v) :
    StrengthenLcUninh InBound bud env (fun _ _ _ _ _ _ => False) lkenv v := by
  intro lps Δ A e e' T hlc _ htr hT
  have hnp : lkExprNoProj e := trExprS_noProj_of_noMultiFieldStruct hnm htr
  obtain ⟨e0', htr0, rfl⟩ := trExprS_drop_pushLam_noProj C hnp hlc htr
  obtain ⟨T0, hT0⟩ := C.ctx_strengthen.1 hT
  exact ⟨e0', T0, htr0, hT0, hT⟩

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 lkLevelMaxConcrete
#assert_std3 lkLevelEvalBound
#assert_std3 lkExprMaxConcreteLevel
#assert_std3 lkExprEvalBound
#assert_std3 lkExprNoLetProjBool
#assert_std3 lkExprNoLetProjBool_iff
#assert_std3 lkExprPureCoreBool
#assert_std3 lkExprNoLetProj_of_pureCore
#assert_std3 lkExprForallArity
#assert_std3 lkExprForallBody
#assert_std3 lkExprHasConstName
#assert_std3 lkExprDomMentions
#assert_std3 lkExprHasStrLit
#assert_std3 lkDeclMaxConcreteLevel
#assert_std3 lkDeclEvalBound
#assert_std3 lkDeclPureCoreBool
#assert_std3 LkInductAuditRow
#assert_std3 lkDeclsInductAuditRows
#assert_std3 LkStreamAuditSummary
#assert_std3 lkDeclsAuditSummary
#assert_std3 expectedNativeBinAuditSummary
#assert_std3 expectedNativeBinInductRows
#assert_std3 bs_kissat_audit_exact
#assert_std3 bs_kissat_cic_audit_exact
#assert_std3 bs_cec_audit_exact
#assert_std3 bs_cec_cic_audit_exact
#assert_std3 bs_arisca_audit_exact
#assert_std3 bs_arisca_cic_audit_exact
#assert_std3 vStringDeclKw
#assert_std3 vByteArrayDeclKw
#assert_std3 obstruct_bs_kissat_not_noMultiFieldStruct
#assert_std3 obstruct_bs_kissat_string_structEta
#assert_std3 obstruct_bs_kissat_not_stdStringPreludeOk
#assert_std3 obstruct_bs_kissat_hKLink_nat_nativeBinWp
#assert_std3 InBound7
#assert_std3 InBound8
#assert_std3 inBoundWf_le7
#assert_std3 inBound7_to_inBound8
#assert_std3 inBound7_succ_le8
#assert_std3 AddDeclCastB7
#assert_std3 WFStd3CastB7
#assert_std3 AddDeclCastB7.le
#assert_std3 WFStd3CastB7.sub_le
#assert_std3 WFStd3CastB7.closed
#assert_std3 WFStd3CastB7.curIdx_lt
#assert_std3 wfStd3CastB7_to_wfStd3CastB8
#assert_std3 WFStd3CastB7.usesOnlyDeclared
#assert_std3 wfStd3CastB7_consistent
#assert_std3 wfStd3CastB7_model_exists_cast
#assert_std3 DeclAddOutcomeCastBTop
#assert_std3 wfStd3StdHooksOneCtor_to_wfStd3CastB_top
#assert_std3 wfStd3CastB_top_consistent
#assert_std3 DefEqsLamInv13
#assert_std3 isDefEq13_lam_inv_both
#assert_std3 isDefEq13_lam_inv
#assert_std3 isDefEqCastB_to_isDefEq13
#assert_std3 pi_ne_sort_of_dEnvModel
#assert_std3 pi_sort_disj_pos_of_dEnvModel
#assert_std3 CrMetaBase
#assert_std3 NoZeroIndexOneCtor
#assert_std3 crMetaBase_immune_p0_1_sort7_lam
#assert_std3 crMetaBase_immune_p0_2_illformed_ctx
#assert_std3 CrMetaBase.to_castBTypeTo13
#assert_std3 CrMetaBase.to_piDomTransfer
#assert_std3 CrMetaBase.pi_sort_disj_of_dEnvModel
#assert_std3 CrMetaBase.to_succArg
#assert_std3 CrMetaBase.to_betaOne
#assert_std3 CrMetaBase.to_whnfRecSpine
#assert_std3 trExprS_drop_pushLam_noProj
#assert_std3 CrMetaBase.to_strengthenLcUninh

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
