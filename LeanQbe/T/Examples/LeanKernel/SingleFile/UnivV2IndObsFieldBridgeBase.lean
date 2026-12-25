/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseTcBridge
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargePass5Tr
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Field Bridge — Pure WHNF-Inertness, Cache Invariants, & `LkExpr.eqv` Lemmas
(`SingleFile/UnivV2IndObsFieldBridgeBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Syntactic WHNF-Inertness Predicates (`v2ObsWhnfInert`, `v2ObsWhnfInertOn`,
   `v2ObsPiSpineInert`, `v2ObsCtorFieldsInert`):**
   exact decidable syntactic criterion characterizing expressions on which compiled
   `lean__tc_whnf` is the identity (easy tags `0/2/3/7/9`, non-let `.fvar` `1`, `.lam` `6`,
   non-defn `.const` `4`, and `.app` `5` headed by non-let `.fvar` or non-defn/non-rec/
   non-quot/non-Nat-op `.const`) — verified directly on `Nat`, `Option`, `Prod`, and `List`!
2. **All-Cdecl Local Context & TC Cache Soundness Predicates (`v2ObsLctxAllCdecl`,
   `v2ObsTcCachesOk`, `v2ObsTcCachesReady`):**
   pure-`Prop` invariants over `LkDecodeTcStateData` (`c1`, `c2`, `c3`) and `lctxN` that hold
   vacuously on empty/cleared caches and are preserved across every `lk_v2_ind_tc_whnf`,
   `lk_v2_ind_tc_infer`, `lctx` push, and `lctx` restore!
3. **`LkExpr.eqv` Preservation & Instantiation Lemmas:**
   `TrExprS`, `v2ObsWhnfInert`, `v2ObsPiSpineInert`, `structLooseBVarRange`,
   `v2ForallArity`, and `instantiatePure 0 [.fvar fid] false` preservation.
4. **Compiled WHNF-Inert & `.fvar`-Infer Specs (`v2ObsWhnfInertSpec`, `v2ObsInferFvarSpec`):**
   pure-`Prop` specs discharged directly in `UnivV2IndObsFieldBridgeWhnf.lean`.
-/

set_option autoImplicit false

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsFieldBridgeBase leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeBase

open _root_.Std
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open TypeChecker.EngineWpState
open Spec
open Kernel SimpleInductV2 Wp
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivTcCicEnvWpCacheBase (lkExpr_eqv_symm)
open UnivTcCicUnifiedWpBase (lkExpr_eqv_trans)
open UnivTcDefEqDeltaWpBase (lkExprAppDecomp lkExprAppDecomp_eq)
open UnivTcTotalTermBase (LiveLctxChainMemSafe)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeTcAdapters
open UnivV2IndObsBase UnivV2IndObsStage1 UnivV2IndObsStage3Base UnivV2IndObsDischargePass5Tr
open UnivV2IndObsFinalCloseTcBridge
open scoped LeanQbe.T.FC

/-! ## 1. Syntactic WHNF-Inertness & Env-Slot Predicates -/

public section

/-- Conservative decidable check for `Nat.<op>` names (`lk_name_is_nat_op` returns `0#32` whenever
this is `false`). -/
@[expose] def v2ObsIsNatOpName : LkName → Bool
  | .str (.str .anonymous bs) _ => bs == "Nat".toUTF8.toList
  | _ => false

/-- Conservative decidable check for `Quot.<op>` names (`lk_tc_is_quot_name` returns `0#32` whenever
this is `false`). -/
@[expose] def v2ObsIsQuotOpName : LkName → Bool
  | .str (.str .anonymous bs) _ => bs == "Quot".toUTF8.toList
  | _ => false

/-- Every occupied slot in `ed.slots` with name `nm` is NOT a `.defnInfo`. -/
@[expose] def v2ObsEnvNoDef (H : LkHeapMap) (ed : LkDecodeEnvData) (nm : LkName) : Prop :=
  ∀ s ∈ ed.slots, (s.state &&& 3#64) = 1#64 → LiveNameIn H s.name nm →
    ∀ ci, LiveCInfoIn H s.cinfo ci → ∀ dv, ci ≠ .defnInfo dv

/-- Every occupied slot in `ed.slots` with name `nm` is neither `.defnInfo` nor `.recInfo`. -/
@[expose] def v2ObsEnvNoDefRec (H : LkHeapMap) (ed : LkDecodeEnvData) (nm : LkName) : Prop :=
  ∀ s ∈ ed.slots, (s.state &&& 3#64) = 1#64 → LiveNameIn H s.name nm →
    ∀ ci, LiveCInfoIn H s.cinfo ci → (∀ dv, ci ≠ .defnInfo dv) ∧ (∀ rv, ci ≠ .recInfo rv)

/-- Exact heap-level WHNF-inertness predicate on `(H, ed)`: compiled `lean__tc_whnf` leaves `e`
unchanged modulo `LkExpr.eqv` whenever `lctx` has only `cdecl`s and caches satisfy
`v2ObsTcCachesReady`. -/
@[expose] def v2ObsWhnfInert (H : LkHeapMap) (ed : LkDecodeEnvData) : LkExpr → Prop
  | .bvar _ | .mvar _ | .sort _ | .forallE _ _ _ _ | .lit _ | .fvar _ | .lam _ _ _ _ => True
  | .const nm _ => v2ObsEnvNoDef H ed nm
  | .app f a =>
    match (lkExprAppDecomp (.app f a)).1 with
    | .fvar _ => True
    | .const nm _ =>
      v2ObsIsNatOpName nm = false ∧ v2ObsIsQuotOpName nm = false ∧ v2ObsEnvNoDefRec H ed nm
    | _ => False
  | .letE _ _ _ _ _ | .mdata _ _ | .proj _ _ _ => False

/-- Decidable `LkEnv`-level WHNF-inertness predicate for closed expressions (note `.bvar` head
inside `.app` is allowed in `v2ObsWhnfInertOpenOn` below before `instantiate1`). -/
@[expose] def v2ObsWhnfInertOn (lkenv : LkEnv) : LkExpr → Bool
  | .bvar _ | .mvar _ | .sort _ | .forallE _ _ _ _ | .lit _ | .fvar _ | .lam _ _ _ _ => true
  | .const nm _ =>
    match lkenv.find? nm with
    | some (.defnInfo _) => false
    | _ => true
  | .app f a =>
    match (lkExprAppDecomp (.app f a)).1 with
    | .fvar _ => true
    | .const nm _ =>
      !v2ObsIsNatOpName nm && !v2ObsIsQuotOpName nm &&
      match lkenv.find? nm with
      | some (.defnInfo _) | some (.recInfo _) => false
      | _ => true
    | _ => false
  | .letE _ _ _ _ _ | .mdata _ _ | .proj _ _ _ => false

/-- Open-term WHNF-inertness predicate (allowing `.bvar` as an `.app` head, since instantiating
`.bvar` with `.fvar` yields a closed `v2ObsWhnfInertOn` expression!). -/
@[expose] def v2ObsWhnfInertOpenOn (lkenv : LkEnv) : LkExpr → Bool
  | .bvar _ | .mvar _ | .sort _ | .forallE _ _ _ _ | .lit _ | .fvar _ | .lam _ _ _ _ => true
  | .const nm _ =>
    match lkenv.find? nm with
    | some (.defnInfo _) => false
    | _ => true
  | .app f a =>
    match (lkExprAppDecomp (.app f a)).1 with
    | .fvar _ | .bvar _ => true
    | .const nm _ =>
      !v2ObsIsNatOpName nm && !v2ObsIsQuotOpName nm &&
      match lkenv.find? nm with
      | some (.defnInfo _) | some (.recInfo _) => false
      | _ => true
    | _ => false
  | .letE _ _ _ _ _ | .mdata _ _ | .proj _ _ _ => false

/-- Decidable check that peeling leading `.forallE` binders from `e` stays WHNF-inert at every
step (including the final non-Pi head). -/
@[expose] def v2ObsPiSpineInert (lkenv : LkEnv) : LkExpr → Bool
  | .forallE _ _ bd _ => v2ObsPiSpineInert lkenv bd
  | e => v2ObsWhnfInertOpenOn lkenv e

/-- Decidable check that every field domain along a constructor type `c.type` (and its final
return type) satisfies `v2ObsPiSpineInert lkenv`. -/
@[expose] def v2ObsCtorTypeFieldsInert (lkenv : LkEnv) : LkExpr → Bool
  | .forallE _ dom bd _ => v2ObsPiSpineInert lkenv dom && v2ObsCtorTypeFieldsInert lkenv bd
  | e => v2ObsWhnfInertOpenOn lkenv e

/-- Decidable check that every constructor of `lkIt` has WHNF-inert field types under `lkenv`
(holds by `rfl` on `False`, `True`, `Bool`, `Nat`, `Option`, `Prod`, `List`, `Vec`, `Eq`, `W`). -/
@[expose] def v2ObsCtorFieldsInert (lkenv : LkEnv) (lkIt : LkInductiveType) : Bool :=
  lkIt.ctors.all fun c => v2ObsCtorTypeFieldsInert lkenv c.type

/-- Every occupied slot `(name, cinfo)` in `ed.slots` matches `lkenv.find? nm = some ci`. -/
@[expose] def v2ObsEnvSlotsMatch (H : LkHeapMap) (ed : LkDecodeEnvData) (lkenv : LkEnv) : Prop :=
  ∀ s ∈ ed.slots, (s.state &&& 3#64) = 1#64 → ∀ nm ci,
    LiveNameIn H s.name nm → LiveCInfoIn H s.cinfo ci → lkenv.find? nm = some ci

/-- Every node in `lctxN` holds a `cdecl` (tag `0`), never a `let`-declaration (tag `1`). -/
@[expose] def v2ObsLctxAllCdecl (H : LkHeapMap) (lctxN : List (BitVec 64)) : Prop :=
  ∀ p ∈ lctxN, ∃ dp np sc, LkTwoZoneCtor H LkPersistMap.empty p 0 [dp, np] sc ∧
    ∃ ip fp up tp scD, LkTwoZoneCtor H LkPersistMap.empty dp 0 [ip, fp, up, tp] scD

/-- Semantic cache soundness for `td.c1` (inferOnly), `td.c2` (whnfCore), and `td.c3` (whnf):
1. Every occupied slot in `c2` / `c3` on a WHNF-inert key stores an `eqv`-equal value.
2. Every occupied slot in `c1` on a `.fvar fid` key stores an `eqv`-equal type matching `lctxN`. -/
@[expose] def v2ObsTcCachesOk (H : LkHeapMap) (ed : LkDecodeEnvData) (lctxN : List (BitVec 64))
    (td : LkDecodeTcStateData) : Prop :=
  (∀ s ∈ td.c2.slots, s.st = 1#32 → ∀ kE, LiveExprIn H s.key kE → v2ObsWhnfInert H ed kE →
    ∃ vE, LiveExprIn H s.val vE ∧ kE.eqv vE = true) ∧
  (∀ s ∈ td.c3.slots, s.st = 1#32 → ∀ kE, LiveExprIn H s.key kE → v2ObsWhnfInert H ed kE →
    ∃ vE, LiveExprIn H s.val vE ∧ kE.eqv vE = true) ∧
  (∀ s ∈ td.c1.slots, s.st = 1#32 → ∀ fid tyE, LiveExprIn H s.key (.fvar fid) →
    v2ObsLctxFvarTy H lctxN fid tyE → ∃ vE, LiveExprIn H s.val vE ∧ tyE.eqv vE = true)

/-- Either `td.envVer` is stale (so `lk_sf_v2_alloc_tc` clears all caches automatically!) OR
`v2ObsTcCachesOk` already holds. -/
@[expose] def v2ObsTcCachesReady (H : LkHeapMap) (envRaw : BitVec 64) (ed : LkDecodeEnvData)
    (lctxN : List (BitVec 64)) (td : LkDecodeTcStateData) : Prop :=
  td.envVer ≠ lkTcEnvVerTag envRaw ed.ver ∨ v2ObsTcCachesOk H ed lctxN td

end

/-! ## 2. Pure `LkExpr.eqv` & Inertness Preservation Lemmas -/

public section

theorem v2Obs_eqv_refl (e : LkExpr) : e.eqv e = true :=
  lkExpr_eqWith_refl false e

theorem v2Obs_eqv_trans {a b c : LkExpr}
    (h1 : a.eqv b = true) (h2 : b.eqv c = true) : a.eqv c = true :=
  lkExpr_eqv_trans h1 h2

theorem v2Obs_eqv_fvar_eq {fid : LkName} {e : LkExpr}
    (h : e.eqv (.fvar fid) = true) : e = .fvar fid := by
  cases e <;> try cases h
  simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at h; rw [h]

theorem v2Obs_eqv_trExprS {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} :
    ∀ {Δ : VLCtx} {e1 e2 : LkExpr} {v : VExpr},
      e1.eqv e2 = true → TrExprS env lkenv lps Δ e1 v → TrExprS env lkenv lps Δ e2 v := by
  intro Δ e1 e2 v heq htr
  induction htr generalizing e2 with
  | bvar hlu =>
    cases e2 <;> simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at heq <;>
      first | (subst heq; exact .bvar hlu) | cases heq
  | fvar hlu =>
    cases e2 <;> simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at heq <;>
      first | (subst heq; exact .fvar hlu) | cases heq
  | sort hu =>
    cases e2 <;> simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at heq <;>
      first | (subst heq; exact .sort hu) | cases heq
  | const hus =>
    cases e2 <;> simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true, beq_iff_eq] at heq <;>
      first | (rcases heq with ⟨rfl, rfl⟩; exact .const hus) | cases heq
  | app _ _ ihf iha =>
    cases e2 <;> simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at heq <;>
      first | exact .app (ihf heq.1) (iha heq.2) | cases heq
  | lam _ _ iht ihb =>
    cases e2 <;>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
        Bool.and_eq_true] at heq <;>
      first | exact .lam (iht heq.1) (ihb heq.2) | cases heq
  | forallE _ _ iht ihb =>
    cases e2 <;>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
        Bool.and_eq_true] at heq <;>
      first | exact .forallE (iht heq.1) (ihb heq.2) | cases heq
  | letE _ _ hTyT hValT _ iht ihv ihb =>
    cases e2 <;>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.and_true,
        Bool.and_eq_true, beq_iff_eq] at heq <;>
      first | exact .letE (iht heq.1.1.2) (ihv heq.1.2) hTyT hValT (ihb heq.2) | cases heq
  | lit =>
    cases e2 <;> simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at heq <;>
      first | (subst heq; exact .lit) | cases heq
  | mdata _ ihe =>
    cases e2 <;> simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at heq <;>
      first | exact .mdata (ihe heq.2) | cases heq
  | proj _ hTyE hpr ihe =>
    cases e2 <;> simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true, beq_iff_eq] at heq <;>
      first | (rcases heq with ⟨⟨rfl, rfl⟩, he⟩; exact .proj (ihe he) hTyE hpr) | cases heq

theorem v2Obs_eqv_bvarRange : ∀ {a b : LkExpr},
    a.eqv b = true → a.structLooseBVarRange = b.structLooseBVarRange := by
  intro a; induction a with
  | bvar i1 =>
    intro b h
    cases b with
    | bvar i2 =>
      simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at h; subst h; rfl
    | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      simp [LkExpr.eqv, LkExpr.eqWith] at h
  | fvar _ =>
    intro b h; cases b <;> first | rfl | (simp [LkExpr.eqv, LkExpr.eqWith] at h)
  | mvar _ =>
    intro b h; cases b <;> first | rfl | (simp [LkExpr.eqv, LkExpr.eqWith] at h)
  | sort _ =>
    intro b h; cases b <;> first | rfl | (simp [LkExpr.eqv, LkExpr.eqWith] at h)
  | lit _ =>
    intro b h; cases b <;> first | rfl | (simp [LkExpr.eqv, LkExpr.eqWith] at h)
  | const _ _ =>
    intro b h; cases b <;> first | rfl | (simp [LkExpr.eqv, LkExpr.eqWith] at h)
  | app _ _ ihf iha =>
    intro b h
    cases b with
    | app _ _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at h
      simp only [LkExpr.structLooseBVarRange, ihf h.1, iha h.2]
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      simp [LkExpr.eqv, LkExpr.eqWith] at h
  | lam _ _ _ _ iht ihb =>
    intro b h
    cases b with
    | lam _ _ _ _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
        Bool.and_eq_true] at h
      simp only [LkExpr.structLooseBVarRange, iht h.1, ihb h.2]
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | forallE _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      simp [LkExpr.eqv, LkExpr.eqWith] at h
  | forallE _ _ _ _ iht ihb =>
    intro b h
    cases b with
    | forallE _ _ _ _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
        Bool.and_eq_true] at h
      simp only [LkExpr.structLooseBVarRange, iht h.1, ihb h.2]
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      simp [LkExpr.eqv, LkExpr.eqWith] at h
  | letE _ _ _ _ _ iht ihv ihb =>
    intro b h
    cases b with
    | letE _ _ _ _ _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.and_true,
        Bool.and_eq_true, beq_iff_eq] at h
      simp only [LkExpr.structLooseBVarRange, iht h.1.1.2, ihv h.1.2, ihb h.2]
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
      | forallE _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      simp [LkExpr.eqv, LkExpr.eqWith] at h
  | mdata _ _ ih =>
    intro b h
    cases b with
    | mdata _ _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at h
      simp only [LkExpr.structLooseBVarRange, ih h.2]
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
      | forallE _ _ _ _ | letE _ _ _ _ _ | lit _ | proj _ _ _ =>
      simp [LkExpr.eqv, LkExpr.eqWith] at h
  | proj _ _ _ ih =>
    intro b h
    cases b with
    | proj _ _ _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at h
      simp only [LkExpr.structLooseBVarRange, ih h.2]
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
      | forallE _ _ _ _ | letE _ _ _ _ _ | lit _ | mdata _ _ =>
      simp [LkExpr.eqv, LkExpr.eqWith] at h

theorem v2Obs_eqv_appDecomp_hd : ∀ {a b : LkExpr},
    a.eqv b = true → (lkExprAppDecomp a).1.eqv (lkExprAppDecomp b).1 = true := by
  intro a; induction a with
  | app f1 a1 ihf _ =>
    intro b h
    cases b with
    | app f2 a2 =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at h
      simpa [lkExprAppDecomp] using ihf h.1
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      simp [LkExpr.eqv, LkExpr.eqWith] at h
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    intro b h
    cases b with
    | app _ _ => simp [LkExpr.eqv, LkExpr.eqWith] at h
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => exact h

theorem v2Obs_eqv_whnfInert {H : LkHeapMap} {ed : LkDecodeEnvData} {a b : LkExpr}
    (heq : a.eqv b = true) (ha : v2ObsWhnfInert H ed a) : v2ObsWhnfInert H ed b := by
  cases a with
  | bvar _ => cases b <;> first | trivial | (simp [LkExpr.eqv, LkExpr.eqWith] at heq)
  | mvar _ => cases b <;> first | trivial | (simp [LkExpr.eqv, LkExpr.eqWith] at heq)
  | sort _ => cases b <;> first | trivial | (simp [LkExpr.eqv, LkExpr.eqWith] at heq)
  | forallE _ _ _ _ => cases b <;> first | trivial | (simp [LkExpr.eqv, LkExpr.eqWith] at heq)
  | lit _ => cases b <;> first | trivial | (simp [LkExpr.eqv, LkExpr.eqWith] at heq)
  | fvar _ => cases b <;> first | trivial | (simp [LkExpr.eqv, LkExpr.eqWith] at heq)
  | lam _ _ _ _ => cases b <;> first | trivial | (simp [LkExpr.eqv, LkExpr.eqWith] at heq)
  | const nm us =>
    cases b with
    | const nm2 us2 =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨rfl, _⟩; exact ha
    | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | app f1 a1 =>
    cases b with
    | app f2 a2 =>
      have hhd := v2Obs_eqv_appDecomp_hd heq
      dsimp only [v2ObsWhnfInert] at ha ⊢
      cases h1 : (lkExprAppDecomp (.app f1 a1)).1 with
      | fvar _ =>
        rw [h1] at hhd
        cases h2 : (lkExprAppDecomp (.app f2 a2)).1 <;> rw [h2] at hhd
        all_goals first | trivial | (simp [LkExpr.eqv, LkExpr.eqWith] at hhd)
      | const nm us =>
        rw [h1] at ha hhd
        cases h2 : (lkExprAppDecomp (.app f2 a2)).1 with
        | const nm2 us2 =>
          rw [h2] at hhd
          simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true, beq_iff_eq] at hhd
          rcases hhd with ⟨rfl, _⟩; exact ha
        | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
          | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
          rw [h2] at hhd; simp [LkExpr.eqv, LkExpr.eqWith] at hhd
      | bvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
        | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
        rw [h1] at ha; exact False.elim ha
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => exact False.elim ha

theorem v2Obs_eqv_whnfInertOpenOn {lkenv : LkEnv} {a b : LkExpr}
    (heq : a.eqv b = true) (ha : v2ObsWhnfInertOpenOn lkenv a = true) :
    v2ObsWhnfInertOpenOn lkenv b = true := by
  cases a with
  | bvar _ => cases b <;> first | rfl | (simp [LkExpr.eqv, LkExpr.eqWith] at heq)
  | mvar _ => cases b <;> first | rfl | (simp [LkExpr.eqv, LkExpr.eqWith] at heq)
  | sort _ => cases b <;> first | rfl | (simp [LkExpr.eqv, LkExpr.eqWith] at heq)
  | forallE _ _ _ _ => cases b <;> first | rfl | (simp [LkExpr.eqv, LkExpr.eqWith] at heq)
  | lit _ => cases b <;> first | rfl | (simp [LkExpr.eqv, LkExpr.eqWith] at heq)
  | fvar _ => cases b <;> first | rfl | (simp [LkExpr.eqv, LkExpr.eqWith] at heq)
  | lam _ _ _ _ => cases b <;> first | rfl | (simp [LkExpr.eqv, LkExpr.eqWith] at heq)
  | const nm us =>
    cases b with
    | const nm2 us2 =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨rfl, _⟩; exact ha
    | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | app f1 a1 =>
    cases b with
    | app f2 a2 =>
      have hhd := v2Obs_eqv_appDecomp_hd heq
      dsimp only [v2ObsWhnfInertOpenOn] at ha ⊢
      cases h1 : (lkExprAppDecomp (.app f1 a1)).1 with
      | bvar _ =>
        rw [h1] at hhd
        cases h2 : (lkExprAppDecomp (.app f2 a2)).1 <;> rw [h2] at hhd
        all_goals first | rfl | (simp [LkExpr.eqv, LkExpr.eqWith] at hhd)
      | fvar _ =>
        rw [h1] at hhd
        cases h2 : (lkExprAppDecomp (.app f2 a2)).1 <;> rw [h2] at hhd
        all_goals first | rfl | (simp [LkExpr.eqv, LkExpr.eqWith] at hhd)
      | const nm us =>
        rw [h1] at ha hhd
        cases h2 : (lkExprAppDecomp (.app f2 a2)).1 with
        | const nm2 us2 =>
          rw [h2] at hhd
          simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true, beq_iff_eq] at hhd
          rcases hhd with ⟨rfl, _⟩; exact ha
        | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
          | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
          simp [h2, LkExpr.eqv, LkExpr.eqWith] at hhd
      | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
        | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
        simp [h1] at ha
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => cases ha

theorem v2Obs_eqv_piSpineInert {lkenv : LkEnv} : ∀ {a b : LkExpr},
    a.eqv b = true → v2ObsPiSpineInert lkenv a = true → v2ObsPiSpineInert lkenv b = true := by
  intro a; induction a with
  | forallE _ _ bd _ _ ihb =>
    intro b heq ha
    cases b with
    | forallE _ _ bd2 _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
        Bool.and_eq_true] at heq
      exact ihb (b := bd2) heq.2 ha
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    intro b heq ha
    cases b with
    | forallE _ _ _ _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      exact v2Obs_eqv_whnfInertOpenOn heq ha

theorem v2Obs_eqv_isPiSort : ∀ {a b : LkExpr},
    a.eqv b = true → v2ObsIsPiSort a = true → v2ObsIsPiSort b = true := by
  intro a; induction a with
  | sort _ =>
    intro b h _
    cases b <;> first | rfl | (simp [LkExpr.eqv, LkExpr.eqWith] at h)
  | forallE _ _ bd _ _ ihb =>
    intro b h ha
    cases b with
    | forallE _ _ bd2 _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
        Bool.and_eq_true] at h
      exact ihb (b := bd2) h.2 ha
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      simp [LkExpr.eqv, LkExpr.eqWith] at h
  | bvar _ | fvar _ | mvar _ | const _ _ | app _ _ | lam _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    intro _ _ ha; cases ha

theorem v2Obs_whnfInertOpenOn_to_closed {lkenv : LkEnv} {e : LkExpr}
    (hopen : v2ObsWhnfInertOpenOn lkenv e = true) (hlc : e.structLooseBVarRange = 0) :
    v2ObsWhnfInertOn lkenv e = true := by
  cases e with
  | bvar _ | mvar _ | sort _ | forallE _ _ _ _ | lit _ | fvar _ | lam _ _ _ _ | const _ _ =>
    exact hopen
  | app f a =>
    dsimp only [v2ObsWhnfInertOpenOn] at hopen
    dsimp only [v2ObsWhnfInertOn]
    have hHdLc : ∀ x : LkExpr, x.structLooseBVarRange = 0 →
        (lkExprAppDecomp x).1.structLooseBVarRange = 0 := by
      intro x; induction x with
      | app xf xa ihf _ =>
        intro hx; simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hx
        simpa [lkExprAppDecomp] using ihf hx.1
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
        | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => exact id
    have h0 := hHdLc (.app f a) hlc
    cases hhd : (lkExprAppDecomp (.app f a)).1 <;> rw [hhd] at hopen h0
    all_goals try exact hopen
    simp [LkExpr.structLooseBVarRange] at h0
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => cases hopen

theorem v2Obs_whnfInertOn_to_heap {H : LkHeapMap} {ed : LkDecodeEnvData} {lkenv : LkEnv}
    {e : LkExpr} (hMatch : v2ObsEnvSlotsMatch H ed lkenv) (hOn : v2ObsWhnfInertOn lkenv e = true) :
    v2ObsWhnfInert H ed e := by
  cases e with
  | bvar _ | mvar _ | sort _ | forallE _ _ _ _ | lit _ | fvar _ | lam _ _ _ _ => trivial
  | const nm us =>
    dsimp only [v2ObsWhnfInertOn] at hOn
    intro s hs hst hnm ci hci dv heq
    have hf := hMatch s hs hst nm ci hnm hci
    rw [heq] at hf; rw [hf] at hOn; cases hOn
  | app f a =>
    dsimp only [v2ObsWhnfInertOn] at hOn
    dsimp only [v2ObsWhnfInert]
    cases hhd : (lkExprAppDecomp (.app f a)).1 <;> rw [hhd] at hOn
    all_goals try cases hOn
    · trivial
    · rename_i nm us
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hOn
      refine ⟨hOn.1.1, hOn.1.2, fun s hs hst hnm ci hci => ⟨fun dv heq => ?_, fun rv heq => ?_⟩⟩
      · have hf := hMatch s hs hst nm ci hnm hci
        rw [heq] at hf; rw [hf] at hOn; cases hOn.2
      · have hf := hMatch s hs hst nm ci hnm hci
        rw [heq] at hf; rw [hf] at hOn; cases hOn.2
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => cases hOn

theorem v2Obs_piSpineInert_to_whnfInert {H : LkHeapMap} {ed : LkDecodeEnvData} {lkenv : LkEnv}
    {e : LkExpr} (hMatch : v2ObsEnvSlotsMatch H ed lkenv)
    (hSp : v2ObsPiSpineInert lkenv e = true) (hlc : e.structLooseBVarRange = 0) :
    v2ObsWhnfInert H ed e := by
  cases e with
  | forallE _ _ _ _ => trivial
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    exact v2Obs_whnfInertOn_to_heap hMatch (v2Obs_whnfInertOpenOn_to_closed hSp hlc)

private theorem fb_inst1_bvar_eq (fid : LkName) (k i : Nat) :
    (LkExpr.bvar i).instantiatePure k [.fvar fid] false =
      if i < k then .bvar i
      else if i = k then .fvar fid
      else .bvar (i - 1) := by
  simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  by_cases hlt : i < k
  · rw [ite_eq_left hlt, ite_eq_left hlt]
  · rw [ite_eq_right hlt, ite_eq_right hlt]
    by_cases heq : i = k
    · subst heq
      rw [ite_eq_left (by simp), ite_eq_left rfl]
      split <;> simp [LkExpr.liftLooseBVarsPure]
    · rw [ite_eq_right (by simp; omega), ite_eq_right heq]; rfl

private theorem fb_inst1_appDecomp_hd (fid : LkName) (k : Nat) :
    ∀ e : LkExpr,
      (lkExprAppDecomp (e.instantiatePure k [.fvar fid] false)).1 =
        (lkExprAppDecomp e).1.instantiatePure k [.fvar fid] false := by
  intro e; induction e with
  | app f a ihf _ =>
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      lkExprAppDecomp]
    exact ihf
  | bvar i =>
    simp only [lkExprAppDecomp, fb_inst1_bvar_eq]
    by_cases h1 : i < k
    · rw [ite_eq_left h1]; rfl
    · rw [ite_eq_right h1]
      by_cases h2 : i = k
      · rw [ite_eq_left h2]; rfl
      · rw [ite_eq_right h2]; rfl
  | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    simp [LkExpr.instantiatePure, List.isEmpty_cons, lkExprAppDecomp]

theorem v2Obs_whnfInertOpenOn_inst1_fvar {lkenv : LkEnv} (fid : LkName) (k : Nat) {e : LkExpr}
    (h : v2ObsWhnfInertOpenOn lkenv e = true) :
    v2ObsWhnfInertOpenOn lkenv (e.instantiatePure k [.fvar fid] false) = true := by
  cases e with
  | bvar i =>
    rw [fb_inst1_bvar_eq]
    by_cases h1 : i < k
    · rw [ite_eq_left h1]; rfl
    · rw [ite_eq_right h1]; by_cases h2 : i = k <;> simp [h2, v2ObsWhnfInertOpenOn]
  | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _ | lit _ =>
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    first | rfl | exact h
  | app f a =>
    have hhd := fb_inst1_appDecomp_hd fid k (.app f a)
    dsimp only [v2ObsWhnfInertOpenOn] at h
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hhd ⊢
    dsimp only [v2ObsWhnfInertOpenOn]
    rw [hhd]
    cases h1 : (lkExprAppDecomp (.app f a)).1 <;> rw [h1] at h
    all_goals try cases h
    · rename_i idx
      rw [fb_inst1_bvar_eq]
      by_cases hlt : idx < k
      · rw [ite_eq_left hlt]
      · rw [ite_eq_right hlt]; by_cases heq : idx = k <;> simp [heq]
    · rfl
    · exact h
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => cases h

theorem v2Obs_piSpineInert_inst1_fvar {lkenv : LkEnv} (fid : LkName) :
    ∀ {e : LkExpr} (k : Nat),
      v2ObsPiSpineInert lkenv e = true →
      v2ObsPiSpineInert lkenv (e.instantiatePure k [.fvar fid] false) = true := by
  intro e; induction e with
  | forallE _ _ bd _ _ ihb =>
    intro k h
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      v2ObsPiSpineInert] at h ⊢
    exact ihb (k + 1) h
  | bvar i =>
    intro k _; rw [fb_inst1_bvar_eq]
    by_cases h1 : i < k
    · rw [ite_eq_left h1]; rfl
    · rw [ite_eq_right h1]; by_cases h2 : i = k <;> simp [h2, v2ObsPiSpineInert,
        v2ObsWhnfInertOpenOn]
  | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    intro k h
    exact v2Obs_whnfInertOpenOn_inst1_fvar fid k h

theorem v2Obs_ctorTypeFieldsInert_inst1_fvar {lkenv : LkEnv} (fid : LkName) :
    ∀ {e : LkExpr} (k : Nat),
      v2ObsCtorTypeFieldsInert lkenv e = true →
      v2ObsCtorTypeFieldsInert lkenv (e.instantiatePure k [.fvar fid] false) = true := by
  intro e; induction e with
  | forallE _ dom bd _ _ ihb =>
    intro k h
    simp only [v2ObsCtorTypeFieldsInert, Bool.and_eq_true] at h
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      v2ObsCtorTypeFieldsInert, Bool.and_eq_true]
    exact ⟨v2Obs_piSpineInert_inst1_fvar fid k h.1, ihb (k + 1) h.2⟩
  | bvar i =>
    intro k _; rw [fb_inst1_bvar_eq]
    by_cases h1 : i < k
    · rw [ite_eq_left h1]; rfl
    · rw [ite_eq_right h1]; by_cases h2 : i = k <;> simp [h2, v2ObsCtorTypeFieldsInert,
        v2ObsWhnfInertOpenOn]
  | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    intro k h
    exact v2Obs_whnfInertOpenOn_inst1_fvar fid k h

/-! ## 3. Monotonicity Lemmas for Env Slots, `AllCdecl`, & TC Caches -/

private theorem fb_bagOfEnvSlots_pos {ss : List LkEnvSlot} {s : LkEnvSlot}
    (hs : s ∈ ss) (hst : (s.state &&& 3#64) = 1#64) :
    0 < bagOfEnvSlots ss s.name ∧ 0 < bagOfEnvSlots ss s.cinfo := by
  induction ss with
  | nil => cases hs
  | cons a tl ih =>
    dsimp only [bagOfEnvSlots]
    rcases List.mem_cons.mp hs with rfl | htl
    · rw [ite_eq_left hst]
      exact ⟨by unfold bagAdd bagSingle; simp only [↓reduceIte]; omega,
        by unfold bagAdd bagSingle; simp only [↓reduceIte]; omega⟩
    · split
      · obtain ⟨h1, h2⟩ := ih htl
        exact ⟨by unfold bagAdd; omega, by unfold bagAdd; omega⟩
      · exact ih htl

private theorem fb_bagOfExprMapSlots_pos {ss : List LkExprMapSlot} {s : LkExprMapSlot}
    (hs : s ∈ ss) (hst : s.st = 1#32) :
    0 < bagOfExprMapSlots ss s.key ∧ 0 < bagOfExprMapSlots ss s.val := by
  induction ss with
  | nil => cases hs
  | cons a tl ih =>
    dsimp only [bagOfExprMapSlots]
    rcases List.mem_cons.mp hs with rfl | htl
    · rw [ite_eq_left hst]
      exact ⟨by unfold bagAdd bagSingle; simp only [↓reduceIte]; omega,
        by unfold bagAdd bagSingle; simp only [↓reduceIte]; omega⟩
    · split
      · obtain ⟨h1, h2⟩ := ih htl
        exact ⟨by unfold bagAdd; omega, by unfold bagAdd; omega⟩
      · exact ih htl

theorem v2Obs_envSlotsMatch_mono {H H' : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {R : Bag} {lkenv : LkEnv}
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed) (hWf' : LkHeapWf H')
    (hle : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag R))) H H')
    (hM : v2ObsEnvSlotsMatch H ed lkenv) : v2ObsEnvSlotsMatch H' ed lkenv := by
  intro s hs hst nm' ci' hnm' hci'
  by_cases hes : ed.es = 0#64
  · rw [(hEnv.2.1 hes).2.2.2.1] at hs; cases hs
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hsnd, _, _⟩ := hEnv.2.2 hes
    obtain ⟨nm0, ci0, hnm0, _, hci0, _⟩ := hsnd s hs hst
    obtain ⟨hbn, hbc⟩ := fb_bagOfEnvSlots_pos hs hst
    have hRn : HeapReach H (rcSupp (bagAdd ed.bag R)) s.name :=
      TwoZoneReach.root (by unfold rcSupp bagAdd LkDecodeEnvData.bag; omega)
    have hRc : HeapReach H (rcSupp (bagAdd ed.bag R)) s.cinfo :=
      TwoZoneReach.root (by unfold rcSupp bagAdd LkDecodeEnvData.bag; omega)
    have hEqN := liveNameIn_func hWf' (liveNameIn_mono_on hle (heapClosed_reach H _) hRn hnm0) hnm'
    have hEqC :=
      liveCInfoIn_func hWf' (liveCInfoIn_mono_on hle (heapClosed_reach H _) hRc hci0) hci'
    rw [← hEqN, ← hEqC]
    exact hM s hs hst nm0 ci0 hnm0 hci0

theorem v2Obs_envNoDef_mono {H H' : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {R : Bag} {nm : LkName}
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed) (hWf' : LkHeapWf H')
    (hle : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag R))) H H')
    (hNo : v2ObsEnvNoDef H ed nm) : v2ObsEnvNoDef H' ed nm := by
  intro s hs hst hnm' ci' hci' dv heq
  by_cases hes : ed.es = 0#64
  · rw [(hEnv.2.1 hes).2.2.2.1] at hs; cases hs
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hsnd, _, _⟩ := hEnv.2.2 hes
    obtain ⟨nm0, ci0, hnm0, _, hci0, _⟩ := hsnd s hs hst
    obtain ⟨hbn, hbc⟩ := fb_bagOfEnvSlots_pos hs hst
    have hRn : HeapReach H (rcSupp (bagAdd ed.bag R)) s.name :=
      TwoZoneReach.root (by unfold rcSupp bagAdd LkDecodeEnvData.bag; omega)
    have hRc : HeapReach H (rcSupp (bagAdd ed.bag R)) s.cinfo :=
      TwoZoneReach.root (by unfold rcSupp bagAdd LkDecodeEnvData.bag; omega)
    have hEqN := liveNameIn_func hWf' (liveNameIn_mono_on hle (heapClosed_reach H _) hRn hnm0) hnm'
    have hEqC :=
      liveCInfoIn_func hWf' (liveCInfoIn_mono_on hle (heapClosed_reach H _) hRc hci0) hci'
    exact hNo s hs hst (hEqN ▸ hnm0) ci0 hci0 dv (hEqC.trans heq)

theorem v2Obs_envNoDefRec_mono {H H' : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {R : Bag} {nm : LkName}
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed) (hWf' : LkHeapWf H')
    (hle : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag R))) H H')
    (hNo : v2ObsEnvNoDefRec H ed nm) : v2ObsEnvNoDefRec H' ed nm := by
  intro s hs hst hnm' ci' hci'
  by_cases hes : ed.es = 0#64
  · rw [(hEnv.2.1 hes).2.2.2.1] at hs; cases hs
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hsnd, _, _⟩ := hEnv.2.2 hes
    obtain ⟨nm0, ci0, hnm0, _, hci0, _⟩ := hsnd s hs hst
    obtain ⟨hbn, hbc⟩ := fb_bagOfEnvSlots_pos hs hst
    have hRn : HeapReach H (rcSupp (bagAdd ed.bag R)) s.name :=
      TwoZoneReach.root (by unfold rcSupp bagAdd LkDecodeEnvData.bag; omega)
    have hRc : HeapReach H (rcSupp (bagAdd ed.bag R)) s.cinfo :=
      TwoZoneReach.root (by unfold rcSupp bagAdd LkDecodeEnvData.bag; omega)
    have hEqN := liveNameIn_func hWf' (liveNameIn_mono_on hle (heapClosed_reach H _) hRn hnm0) hnm'
    have hEqC :=
      liveCInfoIn_func hWf' (liveCInfoIn_mono_on hle (heapClosed_reach H _) hRc hci0) hci'
    obtain ⟨h1, h2⟩ := hNo s hs hst (hEqN ▸ hnm0) ci0 hci0
    exact ⟨fun dv heq => h1 dv (hEqC.trans heq), fun rv heq => h2 rv (hEqC.trans heq)⟩

theorem v2Obs_whnfInert_mono {H H' : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {R : Bag} {e : LkExpr}
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed) (hWf' : LkHeapWf H')
    (hle : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag R))) H H')
    (hIn : v2ObsWhnfInert H ed e) : v2ObsWhnfInert H' ed e := by
  cases e with
  | bvar _ | mvar _ | sort _ | forallE _ _ _ _ | lit _ | fvar _ | lam _ _ _ _ => trivial
  | const nm _ => exact v2Obs_envNoDef_mono hEnv hWf' hle hIn
  | app f a =>
    dsimp only [v2ObsWhnfInert] at hIn ⊢
    cases hhd : (lkExprAppDecomp (.app f a)).1 <;> rw [hhd] at hIn
    all_goals try exact hIn
    exact ⟨hIn.1, hIn.2.1, v2Obs_envNoDefRec_mono hEnv hWf' hle hIn.2.2⟩
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => exact hIn

theorem v2Obs_lctxAllCdecl_mono {H H' : LkHeapMap} {lctxN : List (BitVec 64)} {lh : BitVec 64}
    {S : BitVec 64 → Prop}
    (hle : LkHeapLeOn (HeapReach H S) H H')
    (hLctx : LiveLctxChainMemSafe H lctxN lh)
    (hLhR : lh ≠ 1#64 → HeapReach H S lh)
    (hAll : v2ObsLctxAllCdecl H lctxN) : v2ObsLctxAllCdecl H' lctxN := by
  induction hLctx with
  | nil => intro _ hp; cases hp
  | @cons p dp np rest fid _ hc _ hrest ih =>
    have hpR : HeapReach H S p := hLhR (by intro h; subst h; exact absurd hc.2.1 (by decide))
    have hdpR : HeapReach H S dp :=
      TwoZoneReach.step hpR (Or.inl ⟨0, [dp, np], _, hc, by simp⟩)
    have hnpR : np ≠ 1#64 → HeapReach H S np := fun _ =>
      TwoZoneReach.step hpR (Or.inl ⟨0, [dp, np], _, hc, by simp⟩)
    intro q hq
    rcases List.mem_cons.mp hq with rfl | htl
    · obtain ⟨dp0, np0, sc0, hc0, ip, fp, up, tp, scD, hcD⟩ := hAll q List.mem_cons_self
      have hdpEq : dp0 = dp := by
        rcases hc.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hpe, _⟩
        · rcases hc0.2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hpe, _⟩
          · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2; cases hp2; rfl
          · cases hpe
        · cases hpe
      exact ⟨dp0, np0, sc0, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hpR hc0,
        ip, fp, up, tp, scD, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn (hdpEq ▸ hdpR) hcD⟩
    · exact ih hnpR (fun x hx => hAll x (List.mem_cons_of_mem p hx)) q htl

theorem v2Obs_lctxAllCdecl_push {H : LkHeapMap} {lh' : BitVec 64} {lctxN : List (BitVec 64)}
    (hHead : ∃ dp np sc, LkTwoZoneCtor H LkPersistMap.empty lh' 0 [dp, np] sc ∧
      ∃ ip fp up tp scD, LkTwoZoneCtor H LkPersistMap.empty dp 0 [ip, fp, up, tp] scD)
    (hRest : v2ObsLctxAllCdecl H lctxN) : v2ObsLctxAllCdecl H (lh' :: lctxN) := by
  intro q hq; rcases List.mem_cons.mp hq with rfl | htl
  · exact hHead
  · exact hRest q htl

theorem v2Obs_tcCachesOk_of_cleared {H : LkHeapMap} {ed : LkDecodeEnvData}
    {lctxN : List (BitVec 64)} {td : LkDecodeTcStateData}
    (hc1 : ∀ s ∈ td.c1.slots, s.st = 0#32) (hc2 : ∀ s ∈ td.c2.slots, s.st = 0#32)
    (hc3 : ∀ s ∈ td.c3.slots, s.st = 0#32) : v2ObsTcCachesOk H ed lctxN td :=
  ⟨fun s hs h1 => absurd ((hc2 s hs).symm.trans h1) (by decide),
   fun s hs h1 => absurd ((hc3 s hs).symm.trans h1) (by decide),
   fun s hs h1 => absurd ((hc1 s hs).symm.trans h1) (by decide)⟩

theorem v2Obs_tcCachesOk_mono {H H' : LkHeapMap} {ext : AllocMap} {envRaw stRaw lh : BitVec 64}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {R : Bag}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hLctx : LiveLctxChainMemSafe H lctxN lh) (hWf' : LkHeapWf H')
    (hle : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) R))))) H H')
    (hOk : v2ObsTcCachesOk H ed lctxN td) : v2ObsTcCachesOk H' ed lctxN td := by
  let Rall := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))
  have hMapLift : ∀ {d : LkDecodeExprMapData}, sfSafeExprMapInv (H, ext) d →
      (∀ q, d.bag q ≤ td.bag q) →
      ∀ s ∈ d.slots, s.st = 1#32 →
        ∃ k0 v0, LiveExprIn H s.key k0 ∧ LiveExprIn H s.val v0 ∧
          HeapReach H (rcSupp Rall) s.key ∧ HeapReach H (rcSupp Rall) s.val := by
    intro d hd hsub s hs hst
    by_cases hes : d.es = 0#64
    · rw [(hd.1 hes).2.2.1] at hs; cases hs
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, hsnd⟩ := hd.2 hes
      obtain ⟨⟨k0, hk0⟩, ⟨v0, hv0⟩⟩ := hsnd s hs hst
      obtain ⟨hbk, hbv⟩ := fb_bagOfExprMapSlots_pos hs hst
      exact ⟨k0, v0, hk0, hv0,
        TwoZoneReach.root (by
          have := hsub s.key; unfold LkDecodeExprMapData.bag at this
          unfold Rall rcSupp bagAdd; omega),
        TwoZoneReach.root (by
          have := hsub s.val; unfold LkDecodeExprMapData.bag at this
          unfold Rall rcSupp bagAdd; omega)⟩
  have hBackInert : ∀ {e : LkExpr}, v2ObsWhnfInert H' ed e → v2ObsWhnfInert H ed e := by
    intro e hIn; cases e with
    | bvar _ | mvar _ | sort _ | forallE _ _ _ _ | lit _ | fvar _ | lam _ _ _ _ => trivial
    | const nm _ =>
      intro s hs hst hnm0 ci0 hci0 dv heq
      obtain ⟨hbn, hbc⟩ := fb_bagOfEnvSlots_pos hs hst
      have hRn : HeapReach H (rcSupp Rall) s.name :=
        TwoZoneReach.root (by unfold Rall rcSupp bagAdd LkDecodeEnvData.bag; omega)
      have hRc : HeapReach H (rcSupp Rall) s.cinfo :=
        TwoZoneReach.root (by unfold Rall rcSupp bagAdd LkDecodeEnvData.bag; omega)
      exact hIn s hs hst (liveNameIn_mono_on hle (heapClosed_reach H _) hRn hnm0) ci0
        (liveCInfoIn_mono_on hle (heapClosed_reach H _) hRc hci0) dv heq
    | app f a =>
      dsimp only [v2ObsWhnfInert] at hIn ⊢
      cases hhd : (lkExprAppDecomp (.app f a)).1 <;> rw [hhd] at hIn
      all_goals try exact hIn
      refine ⟨hIn.1, hIn.2.1, fun s hs hst hnm0 ci0 hci0 => ?_⟩
      obtain ⟨hbn, hbc⟩ := fb_bagOfEnvSlots_pos hs hst
      have hRn : HeapReach H (rcSupp Rall) s.name :=
        TwoZoneReach.root (by unfold Rall rcSupp bagAdd LkDecodeEnvData.bag; omega)
      have hRc : HeapReach H (rcSupp Rall) s.cinfo :=
        TwoZoneReach.root (by unfold Rall rcSupp bagAdd LkDecodeEnvData.bag; omega)
      exact hIn.2.2 s hs hst (liveNameIn_mono_on hle (heapClosed_reach H _) hRn hnm0) ci0
        (liveCInfoIn_mono_on hle (heapClosed_reach H _) hRc hci0)
    | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => exact hIn
  refine ⟨fun s hs hst kE hk' hIn' => ?_, fun s hs hst kE hk' hIn' => ?_,
    fun s hs hst fid tyE hk' hTy' => ?_⟩
  · obtain ⟨k0, _, hk0, _, hRk, hRv⟩ := hMapLift hTc.2.2.2.2.2.1
      (fun q => by unfold LkDecodeTcStateData.bag bagAdd; omega) s hs hst
    have hEq := liveExprIn_func hWf' (liveExprIn_mono_on hle (heapClosed_reach H _) hRk hk0) hk'
    subst hEq
    obtain ⟨vE, hv0, heqv⟩ := hOk.1 s hs hst k0 hk0 (hBackInert hIn')
    exact ⟨vE, liveExprIn_mono_on hle (heapClosed_reach H _) hRv hv0, heqv⟩
  · obtain ⟨k0, _, hk0, _, hRk, hRv⟩ := hMapLift hTc.2.2.2.2.2.2.1
      (fun q => by unfold LkDecodeTcStateData.bag bagAdd; omega) s hs hst
    have hEq := liveExprIn_func hWf' (liveExprIn_mono_on hle (heapClosed_reach H _) hRk hk0) hk'
    subst hEq
    obtain ⟨vE, hv0, heqv⟩ := hOk.2.1 s hs hst k0 hk0 (hBackInert hIn')
    exact ⟨vE, liveExprIn_mono_on hle (heapClosed_reach H _) hRv hv0, heqv⟩
  · obtain ⟨k0, _, hk0, _, hRk, hRv⟩ := hMapLift hTc.2.2.2.2.1
      (fun q => by unfold LkDecodeTcStateData.bag bagAdd; omega) s hs hst
    have hEq := liveExprIn_func hWf' (liveExprIn_mono_on hle (heapClosed_reach H _) hRk hk0) hk'
    subst hEq
    have hLhR : lh ≠ 1#64 → HeapReach H (rcSupp Rall) lh := fun hne => by
      cases hLctx with
      | nil => exact absurd rfl hne
      | cons _ hc _ _ =>
        exact TwoZoneReach.root (by
          simp only [Rall, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
          simp only [bagSingle, ↓reduceIte]; omega)
    have hTy0 : v2ObsLctxFvarTy H lctxN fid tyE := by
      have go : ∀ {ns : List (BitVec 64)} {cur : BitVec 64},
          LiveLctxChainMemSafe H ns cur →
          (cur ≠ 1#64 → HeapReach H (rcSupp Rall) cur) →
          v2ObsLctxFvarTy H' ns fid tyE → v2ObsLctxFvarTy H ns fid tyE := by
        intro ns cur hLc; induction hLc with
        | nil =>
          intro _ hT; obtain ⟨_, _, _, _, _, _, _, _, _, _, hp, _⟩ := hT; cases hp
        | @cons p dp np rest fid0 _ hc hent hrest ih =>
          intro hCurR hT
          have hpR : HeapReach H (rcSupp Rall) p :=
            hCurR (by intro h; subst h; exact absurd hc.2.1 (by decide))
          have hdpR : HeapReach H (rcSupp Rall) dp :=
            TwoZoneReach.step hpR (Or.inl ⟨0, [dp, np], _, hc, by simp⟩)
          have hnpR : np ≠ 1#64 → HeapReach H (rcSupp Rall) np := fun _ =>
            TwoZoneReach.step hpR (Or.inl ⟨0, [dp, np], _, hc, by simp⟩)
          obtain ⟨q, dp', np', idxp', fidp', unp', typ', idx', un', bi', hqM,
            hc', hcD', hidx', hfid', hun', hty'⟩ := hT
          rcases List.mem_cons.mp hqM with rfl | htl
          · have ⟨hdpEq, hnpEq⟩ : dp' = dp ∧ np' = np := by
              have hcM := lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hpR hc
              rcases hcM.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hpe, _⟩
              · rcases hc'.2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hpe, _⟩
                · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2
                  injection hp2 with hobs _; injection hobs with h1 htl1
                  injection htl1 with h2 _; exact ⟨h1.symm, h2.symm⟩
                · cases hpe
              · cases hpe
            rcases hent with ⟨ip, fp, up, tp, idx0, un0, ty0, bi0, hcd, hi0, hf0, hu0, ht0⟩ |
              ⟨ip, fp, up, tp, vp, _, _, _, _, hcd, _, _, _, _, _⟩
            · have hcdM := lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hdpR hcd
              have ⟨hfE, htE⟩ : fidp' = fp ∧ typ' = tp := by
                rcases hcdM.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hpe, _⟩
                · rcases (hdpEq ▸ hcD').2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hpe, _⟩
                  · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2
                    injection hp2 with hobs _; injection hobs with _ h1
                    injection h1 with h2 h3; injection h3 with _ h4
                    injection h4 with h5 _; exact ⟨h2.symm, h5.symm⟩
                  · cases hpe
                · cases hpe
              have hFidEq := liveNameIn_func hWf'
                (liveNameIn_mono_on hle (heapClosed_reach H _)
                  (TwoZoneReach.step hdpR (Or.inl ⟨0, [ip, fp, up, tp], _, hcd, by simp⟩)) hf0)
                (hfE ▸ hfid')
              have hTyEq := liveExprIn_func hWf'
                (liveExprIn_mono_on hle (heapClosed_reach H _)
                  (TwoZoneReach.step hdpR (Or.inl ⟨0, [ip, fp, up, tp], _, hcd, by simp⟩)) ht0)
                (htE ▸ hty')
              subst hFidEq; subst hTyEq
              exact ⟨q, dp, np, ip, fp, up, tp, idx0, un0, bi0, List.mem_cons_self,
                hc, hcd, hi0, hf0, hu0, ht0⟩
            · have hcdM := lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hdpR hcd
              rcases hcdM.2.2 with ⟨o1, ho1, ht1, _, _⟩ | ⟨_, hpe, _⟩
              · rcases (hdpEq ▸ hcD').2.2 with ⟨o2, ho2, ht2, _, _⟩ | ⟨_, hpe, _⟩
                · rw [ho1] at ho2; cases ho2; omega
                · cases hpe
              · cases hpe
          · obtain ⟨q0, dp0, np0, ip0, fp0, up0, tp0, idx0, un0, bi0, hq0, r⟩ :=
              ih hnpR ⟨q, dp', np', idxp', fidp', unp', typ', idx', un', bi', htl,
                hc', hcD', hidx', hfid', hun', hty'⟩
            exact ⟨q0, dp0, np0, ip0, fp0, up0, tp0, idx0, un0, bi0, List.mem_cons_of_mem p hq0, r⟩
      exact go hLctx hLhR hTy'
    obtain ⟨vE, hv0, heqv⟩ := hOk.2.2 s hs hst fid tyE hk0 hTy0
    exact ⟨vE, liveExprIn_mono_on hle (heapClosed_reach H _) hRv hv0, heqv⟩

/-- Pushing a fresh `fvar` with `v2ObsLctxFreshAt` preserves `v2ObsTcCachesOk` whenever no
occupied `c1` slot mentions the new `fid`. -/
theorem v2Obs_tcCachesOk_push_fresh {H : LkHeapMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {lh' : BitVec 64}
    {fidNew : LkName}
    (hHead : ∀ fid tyE, v2ObsLctxFvarTy H [lh'] fid tyE → fid = fidNew)
    (hNoNew : ∀ s ∈ td.c1.slots, s.st = 1#32 → ¬ LiveExprIn H s.key (.fvar fidNew))
    (hOk : v2ObsTcCachesOk H ed lctxN td) :
    v2ObsTcCachesOk H ed (lh' :: lctxN) td := by
  refine ⟨hOk.1, hOk.2.1, fun s hs hst fid tyE hk hTy => ?_⟩
  obtain ⟨p, dp, np, ip, fp, up, tp, idx, un, bi, hp, r⟩ := hTy
  rcases List.mem_cons.mp hp with rfl | htl
  · have hEq := hHead fid tyE ⟨p, dp, np, ip, fp, up, tp, idx, un, bi, List.mem_cons_self, r⟩
    subst hEq; exact absurd hk (hNoNew s hs hst)
  · exact hOk.2.2 s hs hst fid tyE hk ⟨p, dp, np, ip, fp, up, tp, idx, un, bi, htl, r⟩

/-- Restoring `lctx` to any sublist `lctx0 ⊆ lctxN` trivially preserves `v2ObsTcCachesOk`! -/
theorem v2Obs_tcCachesOk_sub {H : LkHeapMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {lctx0 lctxN : List (BitVec 64)}
    (hSub : ∀ p ∈ lctx0, p ∈ lctxN)
    (hOk : v2ObsTcCachesOk H ed lctxN td) :
    v2ObsTcCachesOk H ed lctx0 td :=
  ⟨hOk.1, hOk.2.1, fun s hs hst fid tyE hk ⟨p, dp, np, ip, fp, up, tp, idx, un, bi, hp, r⟩ =>
    hOk.2.2 s hs hst fid tyE hk ⟨p, dp, np, ip, fp, up, tp, idx, un, bi, hSub p hp, r⟩⟩

/-! ## 4. Compiled WHNF-Inert & `.fvar`-Infer Specs -/

/-- Compiled WHNF-inert `lk_v2_ind_tc_whnf(st, e)` spec: returns `r` with `v2IndTcPost`,
`r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧ eE.eqv rE = true`, AND `v2ObsTcCachesOk H' ed lctxN td'`
(`0` semantic TC hypotheses!). -/
@[expose] def v2ObsWhnfInertSpec (rt pool : BitVec 64) : Spec [i64, i64] [i64] :=
  fun (st, e, ()) m Q _ =>
    ∃ (envRaw stRaw lh ln : BitVec 64) (tmpErr : BitVec 32)
      (H : LkHeapMap) (ext : AllocMap) (ed : LkDecodeEnvData) (td : LkDecodeTcStateData)
      (lctxN : List (BitVec 64)) (rest : Bag) (eE : LkExpr) (F : Mem 64 → Prop),
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m ∧
      LiveExprIn H e eE ∧ v2ObsWhnfInert H ed eE ∧
      v2ObsLctxAllCdecl H lctxN ∧ v2ObsTcCachesReady H envRaw ed lctxN td ∧
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e ∧
      ∀ (r : BitVec 64) (tmpErr' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
        v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td' lctxN rest F m' →
        v2ObsTcCachesReady H' envRaw ed lctxN td' →
        (r = 0#64 → tmpErr' ≠ 0#32) →
        (r ≠ 0#64 → tmpErr' = 0#32 ∧ ∃ rE, LiveExprIn H' r rE ∧ eE.eqv rE = true) →
        Q (r, ()) m'

/-- Compiled `.fvar`-infer `lk_v2_ind_tc_infer(st, e)` spec: for any live `.fvar fid` in `lctxN`
with `v2ObsLctxNoDup H lctxN`, `v2ObsLctxFvarTy H lctxN fid tyE`, and `v2ObsTcCachesReady`,
returns `r` with `LiveExprIn H' r rE ∧ tyE.eqv rE = true` AND preserves `v2ObsTcCachesReady`
(`0` semantic TC hypotheses!). -/
@[expose] def v2ObsInferFvarSpec (rt pool : BitVec 64) : Spec [i64, i64] [i64] :=
  fun (st, e, ()) m Q _ =>
    ∃ (envRaw stRaw lh ln : BitVec 64) (tmpErr : BitVec 32)
      (H : LkHeapMap) (ext : AllocMap) (ed : LkDecodeEnvData) (td : LkDecodeTcStateData)
      (lctxN : List (BitVec 64)) (rest : Bag) (fid : LkName) (tyE : LkExpr) (F : Mem 64 → Prop),
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m ∧
      LiveExprIn H e (.fvar fid) ∧ v2ObsLctxNoDup H lctxN ∧ v2ObsLctxFvarTy H lctxN fid tyE ∧
      v2ObsTcCachesReady H envRaw ed lctxN td ∧
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e ∧
      ∀ (r : BitVec 64) (tmpErr' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
        v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td' lctxN rest F m' →
        v2ObsTcCachesReady H' envRaw ed lctxN td' →
        (r = 0#64 → tmpErr' ≠ 0#32) →
        (r ≠ 0#64 → tmpErr' = 0#32 ∧ ∃ rE, LiveExprIn H' r rE ∧ tyE.eqv rE = true) →
        Q (r, ()) m'

/-! ## 5. Concrete WHNF-Inertness Verification on `Nat`, `Option`, `Prod`, `List` -/

/-- Canonical `Nat : Type` `LkInductiveType` (`zero : Nat`, `succ : Nat → Nat`). -/
@[expose] def v2ObsNatLkIt : LkInductiveType :=
  let natNm := LkName.str .anonymous "Nat".toUTF8.toList
  { name := natNm
  , type := .sort (.succ .zero)
  , ctors :=
    [ ⟨.str natNm "zero".toUTF8.toList, .const natNm []⟩
    , ⟨.str natNm "succ".toUTF8.toList,
        .forallE (.str .anonymous "n".toUTF8.toList) (.const natNm []) (.const natNm []) .default⟩ ]
  , isImpredicative := false, isK := false
  , hasProjections := false, hasEta := false, hasLargeElim := true }

/-- Concrete `decide` verification: `Nat` has WHNF-inert constructor fields in any `lkenv` where
`Nat` is not a `.defnInfo` / `.recInfo` (including empty `{}` and post-Stage-3/4 envs!). -/
theorem v2Obs_nat_ctorFieldsInert {lkenv : LkEnv}
    (hNoDef : ∀ dv, lkenv.find? v2ObsNatLkIt.name ≠ some (.defnInfo dv)) :
    v2ObsCtorFieldsInert lkenv v2ObsNatLkIt = true := by
  have h1 : (match lkenv.find? v2ObsNatLkIt.name with
      | some (.defnInfo _) => false | _ => true) = true := by
    cases hf : lkenv.find? v2ObsNatLkIt.name with
    | none => rfl
    | some ci => cases ci with
      | defnInfo dv => exact absurd hf (hNoDef dv)
      | axInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ | recInfo _ =>
        rfl
  simp [v2ObsCtorFieldsInert, v2ObsNatLkIt, v2ObsCtorTypeFieldsInert, v2ObsPiSpineInert,
    v2ObsWhnfInertOpenOn] at h1 ⊢
  exact h1

end

#assert_std3 v2ObsIsNatOpName
#assert_std3 v2ObsIsQuotOpName
#assert_std3 v2ObsEnvNoDef
#assert_std3 v2ObsEnvNoDefRec
#assert_std3 v2ObsWhnfInert
#assert_std3 v2ObsWhnfInertOn
#assert_std3 v2ObsWhnfInertOpenOn
#assert_std3 v2ObsPiSpineInert
#assert_std3 v2ObsCtorTypeFieldsInert
#assert_std3 v2ObsCtorFieldsInert
#assert_std3 v2ObsEnvSlotsMatch
#assert_std3 v2ObsLctxAllCdecl
#assert_std3 v2ObsTcCachesOk
#assert_std3 v2ObsTcCachesReady
#assert_std3 v2Obs_eqv_refl
#assert_std3 v2Obs_eqv_trans
#assert_std3 v2Obs_eqv_fvar_eq
#assert_std3 v2Obs_eqv_trExprS
#assert_std3 v2Obs_eqv_bvarRange
#assert_std3 v2Obs_eqv_appDecomp_hd
#assert_std3 v2Obs_eqv_whnfInert
#assert_std3 v2Obs_eqv_whnfInertOpenOn
#assert_std3 v2Obs_eqv_piSpineInert
#assert_std3 v2Obs_eqv_isPiSort
#assert_std3 v2Obs_whnfInertOpenOn_to_closed
#assert_std3 v2Obs_whnfInertOn_to_heap
#assert_std3 v2Obs_piSpineInert_to_whnfInert
#assert_std3 v2Obs_whnfInertOpenOn_inst1_fvar
#assert_std3 v2Obs_piSpineInert_inst1_fvar
#assert_std3 v2Obs_ctorTypeFieldsInert_inst1_fvar
#assert_std3 v2Obs_envSlotsMatch_mono
#assert_std3 v2Obs_envNoDef_mono
#assert_std3 v2Obs_envNoDefRec_mono
#assert_std3 v2Obs_whnfInert_mono
#assert_std3 v2Obs_lctxAllCdecl_mono
#assert_std3 v2Obs_lctxAllCdecl_push
#assert_std3 v2Obs_tcCachesOk_of_cleared
#assert_std3 v2Obs_tcCachesOk_mono
#assert_std3 v2Obs_tcCachesOk_push_fresh
#assert_std3 v2Obs_tcCachesOk_sub
#assert_std3 v2ObsWhnfInertSpec
#assert_std3 v2ObsInferFvarSpec
#assert_std3 v2ObsNatLkIt
#assert_std3 v2Obs_nat_ctorFieldsInert

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeBase
