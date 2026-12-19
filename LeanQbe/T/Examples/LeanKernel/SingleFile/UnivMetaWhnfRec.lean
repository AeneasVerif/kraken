/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecHelpers
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpAll
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Pure CIC WHNF/Recursor Meta-Theory Discharge & `betaSafe` Elimination
(`SingleFile/UnivMetaWhnfRec`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) pure CIC discharge of:

1. **All 16 Fields of `WhnfRecCicRulesCastBLinked` & Bridge to Verbatim `WhnfRecCicRulesCastB`**:
   - Fixes TWO genuine 0-hypothesis specification gaps found in verbatim `WhnfRecCicRulesCastB`
     (proved as 0-hyp obstructions in `UnivMetaWhnfRecObs`):
     (a) `k_target_rule` & `eta_struct_rule` omitted the name link between `decl` and `ivVal`,
     (b) `eta_struct_rule` omitted `∃ w, InBound (w.eval v) ∧ HasTypeCastB ... (I.{us'} argVs)
         (.sort w)` (making verbatim `eta_struct_rule` false on any `Prod`/`PUnit` environment
         under an ill-formed `Δ` with `IsDefEqCastB.bvar`).
   - Discharges ALL 16 fields from `WFStd3CastB` + `TrEnvCastB` + `LkEnvRecWf` +
     `NatOpsEnvSoundCastB` + `WhnfRecSpineMetaCastB` (`nat_succ` with 0 hyps, `rec_us_len_eq`
     unconditionally from `TrEnvCastB`, `quot_ind_red_sound` via `proofIrrel` working EVEN at
     `Sort 8` with 0 headroom, `quot_lift_red_sound` / `induct_iota_sound` / `proj_red_sound` /
     `eta_struct_rule` via direct `isDefEqCastB_beta_lams_of_lamInv_piDom`, 0 `BetaOneSoundCastB`!).
   - Bridges `WhnfRecCicRulesCastBLinked` to **verbatim** `WhnfRecCicRulesCastB` via
     `whnfRecCicRulesCastB_of_linked` whenever K-targets are uniquely identified and no eta-struct
     defeq exists (witnessed with 0 hyps on `Nat + Eq + Quot` in `UnivMetaWhnfRecWitness`!).
2. **`BetaOneSoundCastB` & `betaSafe` Elimination Package (`SF-D4b` / `TcLowerDeepInvH`)**:
   - `BetaSafeExpr`, `betaSafeExpr_of_nonLam` (0 hyps!), `betaOneSoundCastB_iff_all_betaSafeExpr`.
   - `betaOneSoundCastB_of_lamInv_piDomTransfer` (pure CIC proof from `lam_inv` + non-vacuous
     `PiDomTransferCastB`, **0** `PiDomEqCastB`!).
   - `TcLowerDeepBetaSafeInvH` (all 21/21 fields matching `TcLowerDeepInvH`, replacing Field 7 with
     `TcCalleeWhnfCoreBetaSafeH`), `tcLowerDeepBetaSafeInvH_of_infer_and_whnfCastB` (**0**
     `BetaOneSoundCastB`!), `tcLowerDeepInvH_of_betaSafe_and_betaOne`, and
     `tcLowerDeepInvH_of_betaSafe_of_wfStd3CastB_piDomTransfer`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRec

open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecHelpers

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaWhnfRec leaked arch imports: {arch.toList}"

private theorem trProjFields_extract_mr {env : SpecVEnv} {U : Nat} {Γ : List VExpr}
    {I : VName} {ls : List VLevel} {params idxs : List VExpr} {e' : VExpr}
    {isRec : Bool} {nfields : Nat} {isProp : Prop} :
    ∀ {r : VExpr} {cur rem : Nat} {projE projTy : VExpr},
      TrProjFields env U Γ I ls params idxs e' isRec nfields isProp r cur rem projE projTy →
      ∃ s, IsRecProjApp env U Γ I ls params idxs e' isRec nfields (cur + rem) s projE projTy
  | _, _, _, _, _, .done _ _ _ hrec => ⟨_, by simpa using hrec⟩
  | _, _, _, _, _, .stepNonDep _ _ hrest => by
    obtain ⟨s, hs⟩ := trProjFields_extract_mr hrest
    exact ⟨s, by simpa [Nat.add_assoc, Nat.add_comm 1] using hs⟩
  | _, _, _, _, _, .stepDep _ _ _ _ _ hrest => by
    obtain ⟨s, hs⟩ := trProjFields_extract_mr hrest
    exact ⟨s, by simpa [Nat.add_assoc, Nat.add_comm 1] using hs⟩

private theorem vExpr_bvars_instL_mr (us' : List VLevel) :
    ∀ m off, (VExpr.bvars m off).map (·.instL us') = VExpr.bvars m off
  | 0, _ => rfl
  | m + 1, off => by simp [VExpr.bvars, VExpr.instL, vExpr_bvars_instL_mr us' m off]

public section

/-! ## 1. `WhnfRecCicRulesCastBLinked` & Sync Predicates -/

/-- Structure-η budget synchronization: whenever a structure's `structEtaDefEq?` is in `env.defeqs`,
budgeting its inductive type `it.name` at `us` budgets its `structEtaDefEq?` at `us`. -/
@[expose] def BudEtaSynced (bud : VBudget) (env : SpecVEnv) : Prop :=
  ∀ (decl : VInductDecl) (it : VInductType) (df : VDefEq) (us : List Nat),
    decl.types = [it] → decl.structEtaDefEq? = some df → env.defeqs df →
    bud.okConst it.name us → bud.okDefEq df us

theorem budEtaSynced_top (env : SpecVEnv) : BudEtaSynced VBudget.top env :=
  fun _ _ _ _ _ _ _ _ => trivial

/-- Projection non-mutual & non-recursive guard matching Lean 4's `infer_proj`
(`has_projections()`): automatically satisfied whenever 1-constructor inductives in `lkenv` are
non-mutual and non-recursive (e.g., `Eq`, `Prod`, `PUnit`, `True`). -/
@[expose] def ProjArityOk (env : SpecVEnv) (lkenv : LkEnv) : Prop :=
  ∀ {U Γ snN idxN inner' innerTy proj' projTy iv} {decl : VInductDecl} {d : Nat}
      {hd : d < decl.types.length},
    TrProj env lkenv U Γ snN idxN inner' innerTy proj' projTy →
    lkenv.find? snN = some (.inductInfo iv) →
    (decl.types[d]'hd).name = lkNameToVName snN →
    env.constants (decl.types[d]'hd).name.mkRec =
      some ⟨decl.recUvars, decl.recTypeExpr d (decl.types[d]'hd)⟩ →
    decl.types = [decl.types[d]'hd] ∧
    ∀ {c : VInductCtor}, (decl.types[d]'hd).ctors = [c] → decl.isRec = false

theorem projArityOk_of_oneCtor_nonMut_nonRec {env : SpecVEnv} {lkenv : LkEnv}
    (h : ∀ {snN iv} {decl : VInductDecl} {d : Nat} {hd : d < decl.types.length},
      lkenv.find? snN = some (.inductInfo iv) → iv.ctors.length = 1 →
      (decl.types[d]'hd).name = lkNameToVName snN →
      env.constants (decl.types[d]'hd).name.mkRec =
        some ⟨decl.recUvars, decl.recTypeExpr d (decl.types[d]'hd)⟩ →
      decl.types = [decl.types[d]'hd] ∧ decl.isRec = false) :
    ProjArityOk env lkenv := by
  intro _ _ snN _ _ _ _ _ iv decl d hd hTrP hFind hNm hRec
  obtain ⟨iv', _, _, _, _, _, _, _, _, hFind', hctors, _⟩ := hTrP
  rw [hFind] at hFind'; injection hFind' with hiv; injection hiv with hiv'; subst hiv'
  have h1 := h hFind (by simp [hctors]) hNm hRec
  exact ⟨h1.1, fun _ => h1.2⟩

/-- **Linked & Well-Formed 16-Field `WhnfRecCicRulesCastBLinked`**:
fixes TWO genuine 0-hypothesis specification gaps in `UnivTcWhnfCastBWpBase.WhnfRecCicRulesCastB`
(proved in `UnivMetaWhnfRecObs`):
1. Links `decl` to `ivVal.toConstantVal.name` in `k_target_rule` and `eta_struct_rule`,
2. Adds `∃ w, InBound (w.eval v) ∧ HasTypeCastB ... (I.{us'} argVs) (.sort w)` to `eta_struct_rule`
   (matching `k_target_rule` and ruling out ill-formed `Δ` via `IsDefEqCastB.bvar`). -/
structure WhnfRecCicRulesCastBLinked (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) (v : Nat → Nat) : Prop where
  natOps : NatOpsDefEqSoundCastB InBound bud env oc v
  rec_idx_lt :
    ∀ {recNm : LkName} {rv : LkRecursorVal},
      lkenv.find? recNm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64 - 1
  rec_lparams_len_lt :
    ∀ {recNm : LkName} {rv : LkRecursorVal},
      lkenv.find? recNm = some (.recInfo rv) →
      rv.toConstantVal.levelParams.length < 2 ^ 64
  rec_us_len_eq :
    ∀ {lps : List LkName} {Δ : VLCtx} {recNm : LkName} {rv : LkRecursorVal}
      {recUs : List LkLevel} {recUs' : List VLevel} {T : VExpr},
      lkenv.find? recNm = some (.recInfo rv) →
      lkLevelsToVLevels lps recUs = some recUs' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
        (.const (lkNameToVName recNm) recUs') T →
      recUs.length = rv.toConstantVal.levelParams.length
  rec_rule_rhs_reduced :
    ∀ {recNm : LkName} {rv : LkRecursorVal} {rule : LkRecursorRule},
      lkenv.find? recNm = some (.recInfo rv) →
      rule ∈ rv.rules → lkExprLevelsReduced rule.rhs
  rec_rule_rhs_lc :
    ∀ {recNm : LkName} {rv : LkRecursorVal} {rule : LkRecursorRule},
      lkenv.find? recNm = some (.recInfo rv) →
      rule ∈ rv.rules → lkExprLC rule.rhs
  rec_rule_rhs_noProj :
    ∀ {recNm : LkName} {rv : LkRecursorVal} {rule : LkRecursorRule},
      lkenv.find? recNm = some (.recInfo rv) →
      rule ∈ rv.rules → lkExprNoProj rule.rhs
  rec_major_sort_bound :
    ∀ {lps : List LkName} {Δ : VLCtx} {recNm : LkName} {rv : LkRecursorVal}
      {recUs : List LkLevel} {recUs' : List VLevel} {recArgVs : List VExpr}
      {A maj' Tmaj : VExpr} {majE : LkExpr} {uE : LkLevel} {u' : VLevel},
      lkenv.find? recNm = some (.recInfo rv) →
      lkLevelsToVLevels lps recUs = some recUs' →
      (hmaj : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < recArgVs.length) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (.const (lkNameToVName recNm) recUs') recArgVs) A →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        (recArgVs[rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices]'hmaj) maj' Tmaj →
      TrExprS env lkenv lps Δ majE maj' →
      lkStripMData majE = .sort uE →
      lkLevelToVLevel lps uE = some u' →
      InBound (u'.eval v + 2)
  proj_red_sound :
    ∀ {lps : List LkName} {Δ : VLCtx} {snN : LkName} {idxN : Nat} {mkNm : LkName}
      {mkUs : List LkLevel} {mkUs' : List VLevel} {argVs : List VExpr}
      {inner' innerTy innerTyB cur' proj' projTy A : VExpr} {cv : LkConstructorVal},
      TrProj env lkenv lps.length Δ.toVCtx snN idxN inner' innerTy proj' projTy →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx inner' cur' innerTyB →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx proj' A →
      lkLevelsToVLevels lps mkUs = some mkUs' →
      cur' = VExpr.apps (.const (lkNameToVName mkNm) mkUs') argVs →
      lkenv.find? mkNm = some (.ctorInfo cv) →
      cv.induct = snN →
      (hidx : cv.numParams + idxN < argVs.length) →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        proj' (argVs[cv.numParams + idxN]'hidx) A
  quot_lift_red_sound :
    ∀ {lps : List LkName} {Δ : VLCtx} {us usMk : List VLevel}
      {α r β f h maj αM rM a Tmaj A : VExpr},
      lkenv.quotInit = true →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (.const vNameQuotLift us) [α, r, β, f, h, maj]) A →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx maj
        (VExpr.apps (.const vNameQuotMk usMk) [αM, rM, a]) Tmaj →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (.const vNameQuotLift us) [α, r, β, f, h, maj]) (.app f a) A
  quot_ind_red_sound :
    ∀ {lps : List LkName} {Δ : VLCtx} {us usMk : List VLevel}
      {α r β h maj αM rM a Tmaj A : VExpr},
      lkenv.quotInit = true →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (.const vNameQuotInd us) [α, r, β, h, maj]) A →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx maj
        (VExpr.apps (.const vNameQuotMk usMk) [αM, rM, a]) Tmaj →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (.const vNameQuotInd us) [α, r, β, h, maj]) (.app h a) A
  rec_k_target :
    ∀ {recNm : LkName} {rv : LkRecursorVal} {iv : LkInductiveVal},
      lkenv.find? recNm = some (.recInfo rv) →
      lkenv.find? (UnivTcWhnfDeepWpBase.lkRecMajorInductName rv) = some (.inductInfo iv) →
      rv.k = true →
      rv.numParams = iv.numParams ∧
      ∃ (decl : VInductDecl) (df : VDefEq),
        decl.numParams = iv.numParams ∧
        (∀ d ∈ decl.allDefEqs, env.defeqs d) ∧
        decl.kDefEq? = some df
  k_target_rule :
    ∀ {ivVal : LkInductiveVal} {decl : VInductDecl} {df : VDefEq},
      lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) →
      (∃ it, decl.types = [it] ∧ it.name = lkNameToVName ivVal.toConstantVal.name) →
      decl.numParams = ivVal.numParams →
      (∀ d ∈ decl.allDefEqs, env.defeqs d) →
      decl.kDefEq? = some df →
      ∃ ctorNm, ivVal.ctors = [ctorNm] ∧
        ∀ {lps : List LkName} {Δ : VLCtx} {us : List LkLevel} {us' : List VLevel}
          {argVs : List VExpr} {w : VLevel},
          lkLevelsToVLevels lps us = some us' →
          InBound (w.eval v) →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) (.sort w) →
          ivVal.numParams ≤ argVs.length ∧
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) (.sort .zero) ∧
          ∃ T, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (VExpr.apps (.const (lkNameToVName ctorNm) us') (argVs.take ivVal.numParams)) T
  ind_has_eta :
    ∀ {indNm : LkName} {iv : LkInductiveVal},
      lkenv.find? indNm = some (.inductInfo iv) →
      iv.hasEta = true →
      ∃ (decl : VInductDecl) (df : VDefEq),
        (∀ d ∈ decl.allDefEqs, env.defeqs d) ∧
        decl.structEtaDefEq? = some df
  eta_struct_rule :
    ∀ {ivVal : LkInductiveVal} {decl : VInductDecl} {df : VDefEq},
      lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) →
      (∃ it, decl.types = [it] ∧ it.name = lkNameToVName ivVal.toConstantVal.name) →
      (∀ d ∈ decl.allDefEqs, env.defeqs d) →
      decl.structEtaDefEq? = some df →
      ∃ (ctorNm : LkName) (cv : LkConstructorVal),
        ivVal.ctors = [ctorNm] ∧
        lkenv.find? ctorNm = some (.ctorInfo cv) ∧
        cv.induct = ivVal.toConstantVal.name ∧
        cv.numParams = ivVal.numParams ∧
        cv.numFields < 2 ^ 63 ∧
        ∀ {lps : List LkName} {Δ : VLCtx} {us : List LkLevel} {us' : List VLevel}
          {argVs : List VExpr} {eE : LkExpr} {e' : VExpr},
          lkLevelsToVLevels lps us = some us' →
          TrExprCohSub InBound bud env oc lkenv lps v Δ eE →
          TrExprS env lkenv lps Δ eE e' →
          (∃ w, InBound (w.eval v) ∧ HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) (.sort w)) →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e'
            (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) →
          cv.numParams ≤ argVs.length ∧
          ∃ (fieldVs : List VExpr) (hlenF : fieldVs.length = cv.numFields),
            (∀ (i : Nat) (hi : i < cv.numFields),
              TrExprS env lkenv lps Δ (.proj ivVal.toConstantVal.name i eE)
                (fieldVs[i]'(hlenF.symm ▸ hi)) ∧
              ∀ e1' e2' eTy1 eTy2 p1 p2 pTy1 pTy2,
                TrExprS env lkenv lps Δ eE e1' → TrExprS env lkenv lps Δ eE e2' →
                TrProj env lkenv lps.length Δ.toVCtx ivVal.toConstantVal.name i e1' eTy1 p1 pTy1 →
                TrProj env lkenv lps.length Δ.toVCtx ivVal.toConstantVal.name i e2' eTy2 p2 pTy2 →
                TrProjCohB InBound bud env oc lps.length v Δ.toVCtx Δ.toVCtx
                  ivVal.toConstantVal.name i e1' e2' eTy1 p1 p2 pTy1 pTy2) ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e'
              (VExpr.apps (.const (lkNameToVName ctorNm) us')
                (argVs.take cv.numParams ++ fieldVs))
              (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs)
  induct_iota_sound :
    ∀ {lps : List LkName} {Δ : VLCtx} {recNm : LkName} {rv : LkRecursorVal}
      {iv : LkInductiveVal} {rule : LkRecursorRule}
      {recUs : List LkLevel} {recUs' : List VLevel} {recArgVs : List VExpr}
      {majUs' : List VLevel} {majArgVs : List VExpr} {Tmaj A : VExpr},
      lkenv.find? recNm = some (.recInfo rv) →
      lkenv.find? (UnivTcWhnfDeepWpBase.lkRecMajorInductName rv) = some (.inductInfo iv) →
      rule ∈ rv.rules →
      recUs.length = rv.toConstantVal.levelParams.length →
      lkLevelsToVLevels lps recUs = some recUs' →
      (hmaj : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < recArgVs.length) →
      rule.nfields ≤ majArgVs.length →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (.const (lkNameToVName recNm) recUs') recArgVs) A →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        (recArgVs[rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices]'hmaj)
        (VExpr.apps (.const (lkNameToVName rule.ctor) majUs') majArgVs) Tmaj →
      ∃ rhs',
        TrExprS env lkenv lps Δ
          (rule.rhs.instantiateLParamsPure rv.toConstantVal.levelParams recUs) rhs' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
          (VExpr.apps (.const (lkNameToVName recNm) recUs') recArgVs)
          (VExpr.apps rhs'
            (recArgVs.take (rv.numParams + rv.numMotives + rv.numMinors) ++
             majArgVs.drop (majArgVs.length - rule.nfields) ++
             recArgVs.drop (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1))) A

/-! ## 2. Pure CIC Discharge of ALL 16 Individual Fields -/

/-- **Field 1 (`natOps`)**: `nat_succ` needs **0** hypotheses (`fun hT => hT`); undeclared
`Nat.*` ops discharge automatically via `isDefEqCastB_const_inv`! -/
theorem natOpsDefEqSoundCastB_of_envSound {InBound bud env oc v}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hConst : DefEqsConstInvB bud env)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hNatOps : NatOpsEnvSoundCastB InBound bud env oc) :
    NatOpsDefEqSoundCastB InBound bud env oc v where
  nat_succ := fun hT => hT
  nat_binop := fun {lps Δ _ fnm a b _} hmatch hT => by
    obtain ⟨_, _, hf1, _⟩ := isDefEqCastB_app_inv hcl happ hcur hT
    obtain ⟨_, _, hc, _⟩ := isDefEqCastB_app_inv hcl happ hcur hf1
    obtain ⟨ci, hce, _, hok⟩ := isDefEqCastB_const_inv hConst hc
    have h0 := hNatOps.nat_binop_closed0 a b hmatch (by simp [hce]) (by simpa using hok)
    have hC1 : (VExpr.app (.app (.const (lkNameToVName fnm) []) (trNatLit a))
        (trNatLit b)).ClosedN 0 := ⟨⟨trivial, vExpr_closedN_trNatLit a⟩, vExpr_closedN_trNatLit b⟩
    have hL1 : (VExpr.app (.app (.const (lkNameToVName fnm) []) (trNatLit a))
        (trNatLit b)).LevelWF 0 :=
      ⟨⟨(fun _ h => nomatch h), vExpr_levelWF_trNatLit a⟩, vExpr_levelWF_trNatLit b⟩
    have hL := UnivMetaWhnfRecHelpers.isDefEqCastB_lift_closed0
      (U := lps.length) (v := v) (Γ := Δ.toVCtx) (A := .const vNameNat [])
      hcl hcur hC1 (vExpr_closedN_trNatLit _) trivial
      hL1 (vExpr_levelWF_trNatLit _) (fun _ h => nomatch h) h0
    exact .defeq_cast hL hT
  nat_pred := fun {lps Δ _ fnm a b _} hmatch hT => by
    obtain ⟨_, _, hf1, _⟩ := isDefEqCastB_app_inv hcl happ hcur hT
    obtain ⟨_, _, hc, _⟩ := isDefEqCastB_app_inv hcl happ hcur hf1
    obtain ⟨ci, hce, _, hok⟩ := isDefEqCastB_const_inv hConst hc
    have h0 := hNatOps.nat_pred_closed0 a b hmatch (by simp [hce]) (by simpa using hok)
    have hC1 : (VExpr.app (.app (.const (lkNameToVName fnm) []) (trNatLit a))
        (trNatLit b)).ClosedN 0 := ⟨⟨trivial, vExpr_closedN_trNatLit a⟩, vExpr_closedN_trNatLit b⟩
    have hL1 : (VExpr.app (.app (.const (lkNameToVName fnm) []) (trNatLit a))
        (trNatLit b)).LevelWF 0 :=
      ⟨⟨(fun _ h => nomatch h), vExpr_levelWF_trNatLit a⟩, vExpr_levelWF_trNatLit b⟩
    have hL := UnivMetaWhnfRecHelpers.isDefEqCastB_lift_closed0
      (U := lps.length) (v := v) (Γ := Δ.toVCtx) (A := .const vNameBool [])
      hcl hcur hC1 (vExpr_closedN_vBoolCtor _) trivial
      hL1 (vExpr_levelWF_vBoolCtor _) (fun _ h => nomatch h) h0
    exact .defeq_cast hL hT

/-- **Field 4 (`rec_us_len_eq`)**: 100% unconditional from `TrEnvCastB` + `DefEqsConstInvB`
(**0** `LkEnvRecWf` needed!). -/
theorem rec_us_len_eq_of_trEnvCastB {InBound budSub bud env oc lkenv v}
    (htr : TrEnvCastB InBound budSub bud env oc lkenv) (hConst : DefEqsConstInvB bud env)
    {lps : List LkName} {Δ : VLCtx} {recNm : LkName} {rv : LkRecursorVal}
    {recUs : List LkLevel} {recUs' : List VLevel} {T : VExpr}
    (hFind : lkenv.find? recNm = some (.recInfo rv))
    (hus : lkLevelsToVLevels lps recUs = some recUs')
    (hT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
      (.const (lkNameToVName recNm) recUs') T) :
    recUs.length = rv.toConstantVal.levelParams.length := by
  obtain ⟨vc, hvc, _, huv, _⟩ := htr.consts_tr recNm (.recInfo rv) hFind
  obtain ⟨ci, hci, hlen, _⟩ := isDefEqCastB_const_inv hConst hT
  rw [hvc] at hci; injection hci with hEq; subst hEq
  have huv' : vc.uvars = rv.toConstantVal.levelParams.length := huv
  have hwf := (lkLevelsToVLevels_wf hus).1; omega

/-- **Field 6 (`rec_rule_rhs_lc`)**: derived automatically from `LkEnvRecWf.rec_corr` via
`TrExprS.bvar_and_flags`! -/
theorem rec_rule_rhs_lc_of_recWf {InBound bud env oc lkenv}
    (hRecWf : LkEnvRecWf InBound bud env oc lkenv)
    {recNm : LkName} {rv : LkRecursorVal} {rule : LkRecursorRule}
    (hFind : lkenv.find? recNm = some (.recInfo rv)) (hRule : rule ∈ rv.rules) :
    lkExprLC rule.rhs := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrules⟩ := hRecWf.rec_corr hFind
  obtain ⟨_, _, _, _, _, _, hTr, _⟩ := hrules rule hRule
  have hle : rule.rhs.structLooseBVarRange ≤ 0 := hTr.bvar_and_flags.1
  unfold lkExprLC; omega

/-- **Field 8 (`rec_major_sort_bound`) at `InBound := fun _ => True`**: 0 hypotheses! -/
theorem rec_major_sort_bound_unbounded {bud env oc lkenv v lps Δ recNm rv recUs recUs' recArgVs
    A maj' Tmaj majE uE u'} :
    lkenv.find? recNm = some (.recInfo rv) →
    lkLevelsToVLevels lps recUs = some recUs' →
    (hmaj : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < recArgVs.length) →
    HasTypeCastB (fun _ => True) bud env oc lps.length v Δ.toVCtx
      (VExpr.apps (.const (lkNameToVName recNm) recUs') recArgVs) A →
    IsDefEqCastB (fun _ => True) bud env oc lps.length v Δ.toVCtx
      (recArgVs[rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices]'hmaj) maj' Tmaj →
    TrExprS env lkenv lps Δ majE maj' →
    lkStripMData majE = .sort uE →
    lkLevelToVLevel lps uE = some u' →
    True := fun _ _ _ _ _ _ _ _ => trivial

/-- **Field 8 (`rec_major_sort_bound`) for arbitrary `InBound` (including `Sort 0..8`)**:
a well-typed recursor's major premise has inductive type `I.{indUs} ps idxs` and can NEVER be
defeq to `.sort u'` (`sort_ind_disj`)! -/
theorem rec_major_sort_bound_of_wf {InBound bud env oc lkenv v}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hConst : DefEqsConstInvB bud env)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hRecWf : LkEnvRecWf InBound bud env oc lkenv)
    (hSpine : WhnfRecSpineMetaCastB InBound bud env oc lkenv v)
    {lps : List LkName} {Δ : VLCtx} {recNm : LkName} {rv : LkRecursorVal}
    {recUs : List LkLevel} {recUs' : List VLevel} {recArgVs : List VExpr}
    {A maj' Tmaj : VExpr} {majE : LkExpr} {uE : LkLevel} {u' : VLevel}
    (hFind : lkenv.find? recNm = some (.recInfo rv))
    (hRecUs : lkLevelsToVLevels lps recUs = some recUs')
    (hmaj : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < recArgVs.length)
    (hRecT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
      (VExpr.apps (.const (lkNameToVName recNm) recUs') recArgVs) A)
    (hMajEq : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
      (recArgVs[rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices]'hmaj) maj' Tmaj)
    (hTr : TrExprS env lkenv lps Δ majE maj')
    (hStrip : lkStripMData majE = .sort uE)
    (hLvl : lkLevelToVLevel lps uE = some u') :
    InBound (u'.eval v + 2) := by
  exfalso
  have hSortEq : maj' = .sort u' := trExprS_stripMData_sort hTr hStrip hLvl
  subst hSortEq
  obtain ⟨decl, d, hd, hRecNm, _, hP, hM, hN, hI, _, _, _, hIndConst, hRecConst, _, _⟩ :=
    hRecWf.rec_corr hFind
  let it := decl.types[d]'hd
  have hI' : rv.numIndices = it.indices.length := hI
  rw [hRecNm] at hRecT
  let majIdx := rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices
  have hSp : recArgVs = recArgVs.take (majIdx + 1) ++ recArgVs.drop (majIdx + 1) :=
    (List.take_append_drop _ _).symm
  rw [hSp, VExpr.apps_append] at hRecT
  obtain ⟨A0, hCoreT⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hRecT
  obtain ⟨Tf0, hHeadT⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hCoreT
  obtain ⟨rci, hrci, hUsLen, hOkRec⟩ := isDefEqCastB_const_inv hConst hHeadT
  rw [hRecConst] at hrci; injection hrci with hEqC; subst hEqC
  have hUsWf : ∀ l ∈ recUs', l.WF lps.length := (lkLevelsToVLevels_wf hRecUs).2
  have hRecConstT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
      (.const it.name.mkRec recUs') ((decl.recTypeExpr d it).instL recUs') :=
    .constDF hRecConst hUsLen hUsLen hUsWf hUsWf (VLevel.listEquiv_refl _) hOkRec
  unfold VInductDecl.recTypeExpr at hRecConstT; rw [vExpr_foralls_instL] at hRecConstT
  let recTele := (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
    it.indices.mapIdx (fun j idx =>
      (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j) ++
    [VExpr.apps (.const it.name decl.indLvlsInRec)
      (VExpr.bvars decl.numParams (it.indices.length + decl.types.length + decl.allCtors.length) ++
       VExpr.bvars it.indices.length 0)]).map (·.instL recUs')
  have hPreLen : (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
      it.indices.mapIdx (fun j idx =>
        (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j)).length =
      majIdx := by
    simp only [List.length_append, List.length_map, List.length_mapIdx, VInductDecl.motiveTele,
      VInductDecl.minorTele, majIdx, hP, hM, hN, hI', VInductDecl.numParams]
  have hLenTele : (recArgVs.take (majIdx + 1)).length = recTele.length := by
    simp only [recTele, List.length_take, List.length_map, List.length_append, List.length_cons,
      List.length_nil, hPreLen]; omega
  obtain ⟨hTT, _⟩ := isDefEqCastB_peel_foralls_of_piDom hcl happ hcur hSpine.pi_dom_transfer
    hLenTele hRecConstT hCoreT
  obtain ⟨_, hGet⟩ := teleTyped_iff_getElem.mp hTT
  have hLastLt : majIdx < recTele.length := by
    have : (recArgVs.take (majIdx + 1)).length = majIdx + 1 := by simp; omega
    omega
  have hMajT := hGet majIdx hLastLt
  have hArgEq : (recArgVs.take (majIdx + 1))[majIdx]'(by rw [hLenTele]; exact hLastLt) =
      recArgVs[majIdx]'hmaj := by simp
  rw [hArgEq] at hMajT
  have hTeleLast : recTele[majIdx]'hLastLt =
      (VExpr.apps (.const it.name decl.indLvlsInRec)
        (VExpr.bvars decl.numParams
          (it.indices.length + decl.types.length + decl.allCtors.length) ++
         VExpr.bvars it.indices.length 0)).instL recUs' := by
    simp only [recTele, List.getElem_map]
    rw [List.getElem_append_right (by omega)]; simp only [hPreLen, Nat.sub_self,
      List.getElem_cons_zero]
  rw [hTeleLast, VExpr.instL_apps, VExpr.instL, vExpr_instList_apps, vExpr_instList_const] at hMajT
  have hMajSort : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (.sort u')
      (VExpr.apps (.const it.name (decl.indLvlsInRec.map (VLevel.inst recUs')))
        (((VExpr.bvars decl.numParams
            (it.indices.length + decl.types.length + decl.allCtors.length) ++
           VExpr.bvars it.indices.length 0).map (·.instL recUs')).map
          (·.instList ((recArgVs.take (majIdx + 1)).take majIdx)))) := by
    have hEq := IsDefEqCastB.defeq_cast hMajEq hMajT; exact .trans (.symm hEq) hEq
  exact hSpine.sort_ind_disj ⟨decl, d, hd, rfl, hIndConst⟩ hMajSort

/-- **Field 9 (`proj_red_sound`)**: pure CIC proof directly from `TrProj` (`IsRecProjApp`) +
`induct_iota_core` + `isDefEqCastB_beta_lams_of_lamInv_piDom` (**0** `BetaOneSoundCastB`!). -/
theorem proj_red_sound_of_wf {InBound bud env oc lkenv v}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hConst : DefEqsConstInvB bud env)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hRecWf : LkEnvRecWf InBound bud env oc lkenv)
    (hProjAr : ProjArityOk env lkenv)
    (hSpine : WhnfRecSpineMetaCastB InBound bud env oc lkenv v)
    {lps : List LkName} {Δ : VLCtx} {snN : LkName} {idxN : Nat} {mkNm : LkName}
    {mkUs : List LkLevel} {mkUs' : List VLevel} {argVs : List VExpr}
    {inner' innerTy innerTyB cur' proj' projTy A : VExpr} {cv : LkConstructorVal}
    (hTrP : TrProj env lkenv lps.length Δ.toVCtx snN idxN inner' innerTy proj' projTy)
    (hEqIn : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx inner' cur' innerTyB)
    (hProjT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx proj' A)
    (_hMkUs : lkLevelsToVLevels lps mkUs = some mkUs')
    (hCurEq : cur' = VExpr.apps (.const (lkNameToVName mkNm) mkUs') argVs)
    (hFindMk : lkenv.find? mkNm = some (.ctorInfo cv))
    (hIndEq : cv.induct = snN)
    (hidx : cv.numParams + idxN < argVs.length) :
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
      proj' (argVs[cv.numParams + idxN]'hidx) A := by
  have hTrP0 := hTrP
  obtain ⟨iv, ctorNm, cv0, _, ls, params, idxs, _, _, hFindInd, hCtors, hFindC0, _, hC0P,
    hIdxLt, _, _, _, hPLen, hILen, _, _, hFields⟩ := hTrP
  have hMkIn : mkNm ∈ iv.ctors := hRecWf.ctor_in_induct hFindMk (hIndEq ▸ hFindInd)
  rw [hCtors, List.mem_singleton] at hMkIn; subst hMkIn
  rw [hFindC0] at hFindMk; injection hFindMk with hCvEq; injection hCvEq with hCvEq'; subst hCvEq'
  obtain ⟨s, rci, recLs, motive, minor, _, _, fieldTys, ihTys, _, _, _, _, _, _, _, hIdxLtF,
    hFTLen, hNoRec, hMinorEq, hProjEq, _⟩ := trProjFields_extract_mr hFields
  obtain ⟨decl, d, hd, _, hSnNm, hIvP, hIvI, hIvRec, hCtLen, _, hDeclWf, hAllDF, hIndConst,
    hRecConst, hIndBud, hCtorInfo⟩ := hRecWf.induct_corr hFindInd
  obtain ⟨hDeclTypes, hDeclNonRec⟩ := hProjAr hTrP0 hFindInd hSnNm.symm hRecConst
  have hd0 : d = 0 := by
    have hlt := hd; rw [hDeclTypes] at hlt; simp at hlt; omega
  subst hd0
  let it := decl.types[0]'hd
  have hItCtLen : it.ctors.length = 1 := by simp [hCtors] at hCtLen; exact hCtLen.symm
  cases hItCs : it.ctors with
  | nil => rw [hItCs] at hItCtLen; cases hItCtLen
  | cons c rc =>
    cases rc with
    | cons _ _ => rw [hItCs] at hItCtLen; cases hItCtLen
    | nil =>
      have hItCs' : (decl.types[0]'hd).ctors = [c] := hItCs
      have hNonRec : decl.isRec = false := hDeclNonRec hItCs'
      have hIhNil : ihTys = [] := hNoRec (hIvRec.trans hNonRec)
      have hRecFieldsNil : decl.recFieldsOf c = [] := by
        have h1 := nonRec_fields_noOcc hNonRec
          (by rw [hDeclTypes]; exact List.mem_cons_self)
          (by rw [hItCs']; exact List.mem_cons_self)
        exact h1.2
      obtain ⟨cv1, hFindC1, hCtorNmEq, _, _, hCtorFLen, hCtorConst⟩ :=
        hCtorInfo 0 (by simp [hItCs']) (by simp [hCtors])
      simp only [hCtors, List.getElem_cons_zero] at hFindC1 hCtorNmEq
      simp only [hItCs', List.getElem_cons_zero] at hCtorNmEq hCtorFLen hCtorConst
      rw [hFindC0] at hFindC1; injection hFindC1 with hCv1Eq
      injection hCv1Eq with hCv1Eq'; subst hCv1Eq'
      have hM1 : ([motive] : List VExpr).length = decl.types.length := by rw [hDeclTypes]; rfl
      have hN1 : ([minor] : List VExpr).length = decl.allCtors.length := by
        unfold VInductDecl.allCtors; rw [hDeclTypes]; simp [VInductDecl.allCtors.go]
        exact hItCtLen.symm
      have hProjApps : proj' = VExpr.apps (.const (decl.types[0]'hd).name.mkRec recLs)
          (params ++ [motive] ++ [minor] ++ idxs ++ [inner']) := by
        rw [hProjEq, hSnNm]; simp [List.append_assoc]
      have hci0 : 0 < (decl.types[0]'hd).ctors.length := by simp [hItCs']
      have hCurApps : cur' =
          VExpr.apps (.const ((decl.types[0]'hd).ctors[0]'hci0).name mkUs') argVs := by
        simp only [hItCs', List.getElem_cons_zero]; rw [hCurEq, hCtorNmEq]
      have hIota := induct_iota_core (d := 0) (ci := 0) (hd := hd) (hci := hci0)
        hcl happ hConst hcur hSpine hDeclWf hAllDF hIndConst hRecConst
        (by simpa [hItCs'] using hCtorConst) hIndBud
        (hPLen.trans hIvP) hM1 hN1 (hILen.trans hIvI)
        (hProjApps ▸ hProjT) (hCurApps ▸ hEqIn)
      have hArgLen : argVs.length = decl.numParams + c.fields.length := by
        simpa [hItCs'] using hIota.1
      have hRed1 : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx proj'
          (VExpr.apps ((decl.mkRecRule 0 c).rhs.instL recLs)
            (params ++ [motive] ++ [minor] ++ argVs.drop decl.numParams)) A := by
        have hmi0 : decl.minorIdxOf 0 0 = 0 := rfl
        have h2 := hIota.2
        simp only [hItCs', List.getElem_cons_zero, hmi0] at h2
        rwa [← hProjApps] at h2
      have hRed1R := IsDefEqCastB.trans (.symm hRed1) hRed1
      -- β-reduce `(decl.mkRecRule 0 c).rhs.instL recLs` on `params ++ [motive] ++ [minor] ++ fs`
      have hRhsRule : (decl.mkRecRule 0 c).rhs.instL recLs =
          VExpr.lams ((decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
            c.fields.mapIdx fun i fi =>
              (decl.shiftRec fi).liftN (decl.types.length + decl.allCtors.length) i).map
            (·.instL recLs))
            ((VExpr.apps (.bvar (c.fields.length + (decl.allCtors.length - 1 - 0)))
              (VExpr.bvars c.fields.length 0)).instL recLs) := by
        unfold VInductDecl.mkRecRule
        simp only [hRecFieldsNil, List.map_nil, List.append_nil]
        exact vExpr_lams_instL recLs _ _
      rw [hRhsRule] at hRed1R
      have hLen1 : (params ++ [motive] ++ [minor] ++ argVs.drop decl.numParams).length =
          ((decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
            c.fields.mapIdx fun i fi =>
              (decl.shiftRec fi).liftN (decl.types.length + decl.allCtors.length) i).map
            (·.instL recLs)).length := by
        simp only [List.length_append, List.length_map, List.length_mapIdx, List.length_drop,
          List.length_cons, List.length_nil, VInductDecl.motiveTele, VInductDecl.minorTele]
        have hAllC1 : decl.allCtors.length = 1 := by simpa using hN1.symm
        have hT1 : decl.types.length = 1 := by rw [hDeclTypes]; rfl
        unfold VInductDecl.numParams at hIvP hArgLen ⊢; omega
      have hBeta1 := isDefEqCastB_beta_lams_of_lamInv_piDom hcl happ hcur hSpine.lam_inv
        hSpine.pi_dom_transfer hLen1 hRed1R
      have hAllC1 : decl.allCtors.length = 1 := by simpa using hN1.symm
      have hFsLen : (argVs.drop decl.numParams).length = c.fields.length := by
        simp only [List.length_drop]; omega
      have hSimp1 : ((VExpr.apps (.bvar (c.fields.length + (decl.allCtors.length - 1 - 0)))
          (VExpr.bvars c.fields.length 0)).instL recLs).instList
          (params ++ [motive] ++ [minor] ++ argVs.drop decl.numParams) =
          VExpr.apps minor (argVs.drop decl.numParams) := by
        rw [VExpr.instL_apps, VExpr.instL, vExpr_instList_apps, vExpr_bvars_instL_mr]
        have hMinPos : (VExpr.bvar (c.fields.length + (decl.allCtors.length - 1 - 0))).instList
            (params ++ [motive] ++ [minor] ++ argVs.drop decl.numParams) = minor := by
          rw [vExpr_instList_bvar_lt _ _ (by simp only [List.length_append, List.length_cons,
            List.length_nil, hFsLen, hAllC1]; omega)]
          have hpos : (params ++ [motive] ++ [minor] ++ argVs.drop decl.numParams).length - 1 -
              (c.fields.length + (decl.allCtors.length - 1 - 0)) = params.length + 1 := by
            simp only [List.length_append, List.length_cons, List.length_nil, hFsLen, hAllC1]
            omega
          have hEqIdx : (params ++ [motive] ++ [minor] ++ argVs.drop decl.numParams)[
              (params ++ [motive] ++ [minor] ++ argVs.drop decl.numParams).length - 1 -
              (c.fields.length + (decl.allCtors.length - 1 - 0))]'(by
              simp only [List.length_append, List.length_cons, List.length_nil, hFsLen, hAllC1]
              omega) =
              (params ++ [motive] ++ [minor] ++ argVs.drop decl.numParams)[params.length + 1]'(by
              simp only [List.length_append, List.length_cons, List.length_nil]; omega) := by
            congr 1
          rw [hEqIdx]
          simp only [List.append_assoc]
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp)]
          simp
        have hFsSimp : (VExpr.bvars c.fields.length 0).map
            (·.instList (params ++ [motive] ++ [minor] ++ argVs.drop decl.numParams)) =
            argVs.drop decl.numParams := by
          rw [vExpr_bvars_map_instList _ _ _ (by simp only [List.length_append, hFsLen]; omega)]
          rw [show (params ++ [motive] ++ [minor] ++ argVs.drop decl.numParams).length - 0 -
              c.fields.length = (params ++ [motive] ++ [minor]).length by
              simp only [List.length_append, hFsLen]; omega,
            List.drop_append_of_le_length (Nat.le_refl _),
            List.drop_of_length_le (Nat.le_refl _), List.nil_append,
            List.take_of_length_le (by omega)]
        rw [hMinPos, hFsSimp]
      rw [hSimp1] at hBeta1
      have hRed2 := IsDefEqCastB.trans hRed1 (hRhsRule ▸ hBeta1)
      have hMinAppsT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
          (VExpr.apps minor (argVs.drop decl.numParams)) A := .trans (.symm hRed2) hRed2
      have hMinEq2 : minor = VExpr.lams fieldTys (.bvar (c.fields.length - 1 - idxN)) := by
        rw [hMinorEq, hIhNil, List.append_nil, List.length_nil, Nat.zero_add, Nat.zero_add,
          hCtorFLen]
      rw [hMinEq2] at hMinAppsT
      have hBeta2 := isDefEqCastB_beta_lams_of_lamInv_piDom hcl happ hcur hSpine.lam_inv
        hSpine.pi_dom_transfer (by omega) hMinAppsT
      have hSimp2 : (VExpr.bvar (c.fields.length - 1 - idxN)).instList
          (argVs.drop decl.numParams) = argVs[cv0.numParams + idxN]'hidx := by
        rw [vExpr_instList_bvar_lt _ _ (by omega)]
        have hsub : (argVs.drop decl.numParams).length - 1 - (c.fields.length - 1 - idxN) = idxN :=
          by omega
        simp only [hsub, List.getElem_drop]
        congr 1; omega
      rw [hSimp2] at hBeta2
      exact .trans hRed2 (hMinEq2 ▸ hBeta2)

/-- **Field 10 (`quot_lift_red_sound`)**: pure CIC proof directly from `WFStd3CastB` + `TrEnvCastB`
+ `BudQuotSynced` + `WhnfRecSpineMetaCastB` via `IsDefEqCastB.extra vQuotLiftDefEq` +
`isDefEqCastB_beta_lams_of_lamInv_piDom` (**0** `BetaOneSoundCastB`!). -/
theorem quot_lift_red_sound_of_wf {InBound budSub bud env oc lkenv v}
    (htr : TrEnvCastB InBound budSub bud env oc lkenv)
    (happ : DefEqsAppInvCastB InBound bud env oc) (hConst : DefEqsConstInvB bud env)
    (hQSync : BudQuotSynced bud env)
    (hSpine : WhnfRecSpineMetaCastB InBound bud env oc lkenv v)
    {lps : List LkName} {Δ : VLCtx} {us usMk : List VLevel}
    {α r β f h maj αM rM a Tmaj A : VExpr}
    (hqiLk : lkenv.quotInit = true)
    (hT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
      (VExpr.apps (.const vNameQuotLift us) [α, r, β, f, h, maj]) A)
    (hMaj : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx maj
      (VExpr.apps (.const vNameQuotMk usMk) [αM, rM, a]) Tmaj) :
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
      (VExpr.apps (.const vNameQuotLift us) [α, r, β, f, h, maj]) (.app f a) A := by
  have hcl := htr.wf_cast.closed
  have hcur := @htr.wf_cast.curIdx_lt
  have hqi : QuotInitialized env := htr.quot_tr hqiLk
  obtain ⟨_, hQLHdT⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hT
  have hUsWf : ∀ l ∈ us, l.WF lps.length := (isDefEqCastB_levelWF hQLHdT).1
  obtain ⟨qci, hqci, hUsLen, hOkQL⟩ := isDefEqCastB_const_inv hConst hQLHdT
  rw [hqi.2.2.1] at hqci; injection hqci with hqciEq; subst hqciEq
  cases us with
  | nil => cases hUsLen
  | cons u us1 =>
    cases us1 with
    | nil => cases hUsLen
    | cons w us2 =>
      cases us2 with
      | cons _ _ => cases hUsLen
      | nil =>
        have hBu : InBound (u.eval v) :=
          ((wfStd3CastB_quot_inBound htr.wf_cast hqi).2 (by simpa using hOkQL)).1
        have hQLConst : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (.const vNameQuotLift [u, w]) (vQuotLiftType.instL [u, w]) :=
          .constDF hqi.2.2.1 rfl rfl hUsWf hUsWf (VLevel.listEquiv_refl _) hOkQL
        have hQLForalls : vQuotLiftType.instL [u, w] = VExpr.foralls
            ([.sort (.param 0), vQuotRelTy, .sort (.param 1),
              .forallE (.bvar 2) (.bvar 1), vQuotLiftSanity,
              VExpr.apps (.const vNameQuot [.param 0]) [.bvar 4, .bvar 3]].map (·.instL [u, w]))
            ((VExpr.bvar 3).instL [u, w]) := rfl
        rw [hQLForalls] at hQLConst
        have hLen6 : ([α, r, β, f, h, maj] : List VExpr).length =
            ([.sort (.param 0), vQuotRelTy, .sort (.param 1),
              .forallE (.bvar 2) (.bvar 1), vQuotLiftSanity,
              VExpr.apps (.const vNameQuot [.param 0]) [.bvar 4, .bvar 3]].map
              (·.instL [u, w])).length := rfl
        obtain ⟨hTTQL, _⟩ := isDefEqCastB_peel_foralls_of_piDom hcl happ hcur
          hSpine.pi_dom_transfer hLen6 hQLConst hT
        obtain ⟨_, hGetQL⟩ := teleTyped_iff_getElem.mp hTTQL
        have hSkip : ∀ (e a : VExpr) (n : Nat), (e.liftN (n + 1) 0).inst a n = e.liftN n 0 :=
          fun e a n => by simpa using vExpr_inst_liftN_succ e a n 0
        have hαT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx α (.sort u) := by
          simpa [VExpr.instL, VExpr.instList, VLevel.inst, List.getD] using hGetQL 0 (by simp)
        have hrT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx r
            (.forallE α (.forallE (α.liftN 1 0) (.sort .zero))) := by
          simpa [vQuotRelTy, VExpr.instL, VExpr.instList, VExpr.inst, VLevel.inst, List.getD,
            VExpr.liftN_zero] using hGetQL 1 (by simp)
        have hMajTy : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx maj
            (VExpr.apps (.const vNameQuot [u]) [α, r]) := by
          have h5 := hGetQL 5 (by simp)
          simpa [VExpr.instL, VExpr.instL_apps, vExpr_instList_apps, vExpr_instList_const,
            VExpr.instList, VExpr.inst, VLevel.inst, List.getD, hSkip, VExpr.liftN_zero] using h5
        have hMajEqQ : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx maj
            (VExpr.apps (.const vNameQuotMk usMk) [αM, rM, a])
            (VExpr.apps (.const vNameQuot [u]) [α, r]) := .defeq_cast hMaj hMajTy
        have hMkT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (VExpr.apps (.const vNameQuotMk usMk) [αM, rM, a])
            (VExpr.apps (.const vNameQuot [u]) [α, r]) := .trans (.symm hMajEqQ) hMajEqQ
        obtain ⟨_, hMkHdT⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hMkT
        have hMkUsWf : ∀ l ∈ usMk, l.WF lps.length := (isDefEqCastB_levelWF hMkHdT).1
        obtain ⟨mci, hmci, hMkLen, hOkMk⟩ := isDefEqCastB_const_inv hConst hMkHdT
        rw [hqi.2.1] at hmci; injection hmci with hmciEq; subst hmciEq
        cases usMk with
        | nil => cases hMkLen
        | cons uMk usMk1 =>
          cases usMk1 with
          | cons _ _ => cases hMkLen
          | nil =>
            have hMkConst : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
                (.const vNameQuotMk [uMk]) (vQuotMkType.instL [uMk]) :=
              .constDF hqi.2.1 rfl rfl hMkUsWf hMkUsWf (VLevel.listEquiv_refl _) hOkMk
            have hMkForalls : vQuotMkType.instL [uMk] = VExpr.foralls
                ([.sort (.param 0), vQuotRelTy, .bvar 1].map (·.instL [uMk]))
                ((VExpr.apps (.const vNameQuot [.param 0]) [.bvar 2, .bvar 1]).instL [uMk]) := rfl
            rw [hMkForalls] at hMkConst
            have hLen3 : ([αM, rM, a] : List VExpr).length =
                ([.sort (.param 0), vQuotRelTy, .bvar 1].map (·.instL [uMk])).length := rfl
            obtain ⟨hTTMk, hMkRet⟩ := isDefEqCastB_peel_foralls_of_piDom hcl happ hcur
              hSpine.pi_dom_transfer hLen3 hMkConst hMkT
            obtain ⟨_, hGetMk⟩ := teleTyped_iff_getElem.mp hTTMk
            have hαMT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx αM (.sort uMk) := by
              simpa [VExpr.instL, VExpr.instList, VLevel.inst, List.getD] using
                hGetMk 0 (by simp)
            have hrMT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx rM
                (.forallE αM (.forallE (αM.liftN 1 0) (.sort .zero))) := by
              simpa [vQuotRelTy, VExpr.instL, VExpr.instList, VExpr.inst, VLevel.inst,
                List.getD, VExpr.liftN_zero] using hGetMk 1 (by simp)
            have haM : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a αM := by
              have h2 := hGetMk 2 (by simp)
              simpa [VExpr.instL, VExpr.instList, VExpr.inst, hSkip, VExpr.liftN_zero] using h2
            have hMkRetClean : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
                (VExpr.apps (.const vNameQuotMk [uMk]) [αM, rM, a])
                (VExpr.apps (.const vNameQuot [uMk]) [αM, rM]) := by
              simpa [VExpr.instL, VExpr.instL_apps, VExpr.apps, VExpr.instList, VExpr.inst,
                VLevel.inst, List.getD, hSkip, VExpr.liftN_zero] using hMkRet
            obtain ⟨huEq, hαEq, hrEq⟩ :=
              hSpine.quot_inj hqi hαT hrT hαMT hrMT hMkT hMkRetClean
            have ha : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a α :=
              .defeq hBu (.symm hαEq) haM
            have hMkCongr1 : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
                (VExpr.apps (.const vNameQuotMk [uMk]) [αM, rM, a])
                (VExpr.apps (.const vNameQuotMk [u]) [αM, rM, a])
                (VExpr.apps (.const vNameQuot [u]) [α, r]) :=
              isDefEqCastB_apps_congr_fn hcl happ hcur
                (.constDF hqi.2.1 rfl rfl hMkUsWf
                  (fun l hl => by
                    simp only [List.mem_singleton] at hl; subst hl
                    exact hUsWf l List.mem_cons_self)
                  (.cons (VLevel.equiv_symm huEq) .nil) hOkMk) hMkT
            have hMkCongr2 : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
                (VExpr.apps (.const vNameQuotMk [u]) [αM, rM, a])
                (VExpr.apps (.const vNameQuotMk [u]) [α, rM, a])
                (VExpr.apps (.const vNameQuot [u]) [α, r]) :=
              isDefEqCastB_apps_congr_arg hcl happ hcur (pre := []) (suf := [rM, a])
                (.symm hαEq) (.trans (.symm hMkCongr1) hMkCongr1)
            have hMkCongr3 : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
                (VExpr.apps (.const vNameQuotMk [u]) [α, rM, a])
                (VExpr.apps (.const vNameQuotMk [u]) [α, r, a])
                (VExpr.apps (.const vNameQuot [u]) [α, r]) :=
              isDefEqCastB_apps_congr_arg hcl happ hcur (pre := [α]) (suf := [a])
                (.symm hrEq) (.trans (.symm hMkCongr2) hMkCongr2)
            have hMajToMk : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx maj
                (VExpr.apps (.const vNameQuotMk [u]) [α, r, a])
                (VExpr.apps (.const vNameQuot [u]) [α, r]) :=
              .trans hMajEqQ (.trans hMkCongr1 (.trans hMkCongr2 hMkCongr3))
            have hStep1 : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
                (VExpr.apps (.const vNameQuotLift [u, w]) [α, r, β, f, h, maj])
                (VExpr.apps (.const vNameQuotLift [u, w])
                  [α, r, β, f, h, VExpr.apps (.const vNameQuotMk [u]) [α, r, a]]) A :=
              isDefEqCastB_apps_congr_arg hcl happ hcur (pre := [α, r, β, f, h]) (suf := [])
                hMajToMk hT
            have hOkQLDF : bud.okDefEq vQuotLiftDefEq ([u, w].map (VLevel.eval v)) :=
              (hQSync hqi).1 (u.eval v) (w.eval v) (by simpa using hOkQL)
            have hExtra : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
                (vQuotLiftDefEq.lhs.instL [u, w]) (vQuotLiftDefEq.rhs.instL [u, w])
                (vQuotLiftDefEq.type.instL [u, w]) :=
              .extra hqi.2.2.2.2.1 rfl hUsWf hOkQLDF
            let qTele := ([.sort (.param 0), vQuotRelTy, .sort (.param 1),
              .forallE (.bvar 2) (.bvar 1), vQuotLiftSanity, .bvar 4]).map (·.instL [u, w])
            have hTTQ : TeleTypedCastB InBound bud env oc lps.length v Δ.toVCtx
                qTele [α, r, β, f, h, a] := by
              refine teleTyped_iff_getElem.mpr ⟨rfl, fun i hi => ?_⟩
              match i, hi with
              | 0, _ => exact hGetQL 0 (by simp)
              | 1, _ => exact hGetQL 1 (by simp)
              | 2, _ => exact hGetQL 2 (by simp)
              | 3, _ => exact hGetQL 3 (by simp)
              | 4, _ => exact hGetQL 4 (by simp)
              | 5, _ =>
                simpa [qTele, VExpr.instL, VExpr.instList, VExpr.inst, hSkip,
                  VExpr.liftN_zero] using ha
            have hExtraF : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
                (vQuotLiftDefEq.lhs.instL [u, w]) (vQuotLiftDefEq.rhs.instL [u, w])
                (VExpr.foralls qTele ((VExpr.bvar 3).instL [u, w])) := by
              unfold vQuotLiftDefEq at hExtra; dsimp only at hExtra
              rw [vExpr_foralls_instL] at hExtra; exact hExtra
            have hExtraApp := isDefEqCastB_apps_of_teleTyped hTTQ hExtraF
            have hLhsEq : vQuotLiftDefEq.lhs.instL [u, w] = VExpr.lams qTele
                ((VExpr.apps (.const vNameQuotLift [.param 0, .param 1])
                  [.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 1,
                    VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 5, .bvar 4, .bvar 0]]).instL
                  [u, w]) := vExpr_lams_instL [u, w] _ _
            have hRhsEq : vQuotLiftDefEq.rhs.instL [u, w] = VExpr.lams qTele
                ((VExpr.app (.bvar 2) (.bvar 0)).instL [u, w]) := vExpr_lams_instL [u, w] _ _
            have hLhsT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
                (VExpr.apps (VExpr.lams qTele
                  ((VExpr.apps (.const vNameQuotLift [.param 0, .param 1])
                    [.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 1,
                      VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 5, .bvar 4, .bvar 0]]).instL
                    [u, w])) [α, r, β, f, h, a])
                (((VExpr.bvar 3).instL [u, w]).instList [α, r, β, f, h, a]) := by
              rw [← hLhsEq]; exact .trans hExtraApp (.symm hExtraApp)
            have hRhsT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
                (VExpr.apps (VExpr.lams qTele
                  ((VExpr.app (.bvar 2) (.bvar 0)).instL [u, w])) [α, r, β, f, h, a])
                (((VExpr.bvar 3).instL [u, w]).instList [α, r, β, f, h, a]) := by
              rw [← hRhsEq]; exact .trans (.symm hExtraApp) hExtraApp
            have hLenQ : ([α, r, β, f, h, a] : List VExpr).length = qTele.length := rfl
            have hBetaL := isDefEqCastB_beta_lams_of_lamInv_piDom hcl happ hcur hSpine.lam_inv
              hSpine.pi_dom_transfer hLenQ hLhsT
            have hBetaR := isDefEqCastB_beta_lams_of_lamInv_piDom hcl happ hcur hSpine.lam_inv
              hSpine.pi_dom_transfer hLenQ hRhsT
            have hSimpL : ((VExpr.apps (.const vNameQuotLift [.param 0, .param 1])
                [.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 1,
                  VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 5, .bvar 4, .bvar 0]]).instL
                [u, w]).instList [α, r, β, f, h, a] =
                VExpr.apps (.const vNameQuotLift [u, w])
                  [α, r, β, f, h, VExpr.apps (.const vNameQuotMk [u]) [α, r, a]] := by
              simp [VExpr.instL, VExpr.apps,
                VExpr.instList, VExpr.inst, VLevel.inst, List.getD, hSkip, VExpr.liftN_zero]
            have hSimpR : ((VExpr.app (.bvar 2) (.bvar 0)).instL [u, w]).instList
                [α, r, β, f, h, a] = .app f a := by
              simp [VExpr.instL, VExpr.instList, VExpr.inst, hSkip, VExpr.liftN_zero]
            rw [hSimpL, ← hLhsEq] at hBetaL
            rw [hSimpR, ← hRhsEq] at hBetaR
            have hRed := IsDefEqCastB.trans (.symm hBetaL) (.trans hExtraApp hBetaR)
            exact .trans hStep1 (.defeq_cast hRed (.trans (.symm hStep1) hStep1))

/-- **Field 11 (`quot_ind_red_sound`)**: pure CIC proof via `IsDefEqCastB.proofIrrel` —
works EVEN AT `Sort 8` with **0** `vQuotIndDefEq` headroom and **0** `BetaOneSoundCastB`! -/
theorem quot_ind_red_sound_of_wf {InBound budSub bud env oc lkenv v}
    (hIB : InBoundWf InBound) (htr : TrEnvCastB InBound budSub bud env oc lkenv)
    (happ : DefEqsAppInvCastB InBound bud env oc) (hConst : DefEqsConstInvB bud env)
    (hSpine : WhnfRecSpineMetaCastB InBound bud env oc lkenv v)
    {lps : List LkName} {Δ : VLCtx} {us usMk : List VLevel}
    {α r β h maj αM rM a Tmaj A : VExpr}
    (hqiLk : lkenv.quotInit = true)
    (hT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
      (VExpr.apps (.const vNameQuotInd us) [α, r, β, h, maj]) A)
    (hMaj : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx maj
      (VExpr.apps (.const vNameQuotMk usMk) [αM, rM, a]) Tmaj) :
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
      (VExpr.apps (.const vNameQuotInd us) [α, r, β, h, maj]) (.app h a) A := by
  have hcl := htr.wf_cast.closed
  have hcur := @htr.wf_cast.curIdx_lt
  have hqi : QuotInitialized env := htr.quot_tr hqiLk
  obtain ⟨_, hQIHdT⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hT
  have hUsWf : ∀ l ∈ us, l.WF lps.length := (isDefEqCastB_levelWF hQIHdT).1
  obtain ⟨qci, hqci, hUsLen, hOkQI⟩ := isDefEqCastB_const_inv hConst hQIHdT
  rw [hqi.2.2.2.1] at hqci; injection hqci with hqciEq; subst hqciEq
  cases us with
  | nil => cases hUsLen
  | cons u us1 =>
    cases us1 with
    | cons _ _ => cases hUsLen
    | nil =>
      have hBu : InBound (u.eval v) :=
        (wfStd3CastB_quot_inBound htr.wf_cast hqi).1 (by simpa using hOkQI)
      have hQIConst : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
          (.const vNameQuotInd [u]) (vQuotIndType.instL [u]) :=
        .constDF hqi.2.2.2.1 rfl rfl hUsWf hUsWf (VLevel.listEquiv_refl _) hOkQI
      have hQIForalls : vQuotIndType.instL [u] = VExpr.foralls
          ([.sort (.param 0), vQuotRelTy,
            .forallE (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 1, .bvar 0]) (.sort .zero),
            .forallE (.bvar 2) (.app (.bvar 1)
              (VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 3, .bvar 2, .bvar 0])),
            VExpr.apps (.const vNameQuot [.param 0]) [.bvar 3, .bvar 2]].map (·.instL [u]))
          ((VExpr.app (.bvar 2) (.bvar 0)).instL [u]) := rfl
      rw [hQIForalls] at hQIConst
      have hLen5 : ([α, r, β, h, maj] : List VExpr).length =
          ([.sort (.param 0), vQuotRelTy,
            .forallE (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 1, .bvar 0]) (.sort .zero),
            .forallE (.bvar 2) (.app (.bvar 1)
              (VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 3, .bvar 2, .bvar 0])),
            VExpr.apps (.const vNameQuot [.param 0]) [.bvar 3, .bvar 2]].map
            (·.instL [u])).length := rfl
      obtain ⟨hTTQI, hQIRet⟩ := isDefEqCastB_peel_foralls_of_piDom hcl happ hcur
        hSpine.pi_dom_transfer hLen5 hQIConst hT
      obtain ⟨_, hGetQI⟩ := teleTyped_iff_getElem.mp hTTQI
      have hSkip : ∀ (e a : VExpr) (n : Nat), (e.liftN (n + 1) 0).inst a n = e.liftN n 0 :=
        fun e a n => by simpa using vExpr_inst_liftN_succ e a n 0
      have hαT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx α (.sort u) := by
        simpa [VExpr.instL, VExpr.instList, VLevel.inst, List.getD] using hGetQI 0 (by simp)
      have hrT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx r
          (.forallE α (.forallE (α.liftN 1 0) (.sort .zero))) := by
        simpa [vQuotRelTy, VExpr.instL, VExpr.instList, VExpr.inst, VLevel.inst, List.getD,
          VExpr.liftN_zero] using hGetQI 1 (by simp)
      have hβT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx β
          (.forallE (VExpr.apps (.const vNameQuot [u]) [α, r]) (.sort .zero)) := by
        have h2 := hGetQI 2 (by simp)
        simpa [VExpr.instL, VExpr.instL_apps, VExpr.apps, VExpr.instList, VExpr.inst, VLevel.inst,
          List.getD, hSkip, VExpr.liftN_zero] using h2
      have hhT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx h
          (.forallE α (.app (β.liftN 1 0)
            (VExpr.apps (.const vNameQuotMk [u]) [α.liftN 1 0, r.liftN 1 0, .bvar 0]))) := by
        have h3 := hGetQI 3 (by simp)
        simpa [VExpr.instL, VExpr.instL_apps, VExpr.apps, VExpr.instList, VExpr.inst,
          VLevel.inst, List.getD, hSkip, VExpr.liftN_zero] using h3
      have hMajTy : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx maj
          (VExpr.apps (.const vNameQuot [u]) [α, r]) := by
        have h4 := hGetQI 4 (by simp)
        simpa [VExpr.instL, VExpr.instL_apps, vExpr_instList_apps, vExpr_instList_const,
          VExpr.instList, VExpr.inst, VLevel.inst, List.getD, hSkip, VExpr.liftN_zero] using h4
      have hIndTy : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
          (VExpr.apps (.const vNameQuotInd [u]) [α, r, β, h, maj]) (.app β maj) := by
        simpa [VExpr.instL, VExpr.instList, VExpr.inst, hSkip, VExpr.liftN_zero] using hQIRet
      have hMajEqQ : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx maj
          (VExpr.apps (.const vNameQuotMk usMk) [αM, rM, a])
          (VExpr.apps (.const vNameQuot [u]) [α, r]) := .defeq_cast hMaj hMajTy
      have hMkT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
          (VExpr.apps (.const vNameQuotMk usMk) [αM, rM, a])
          (VExpr.apps (.const vNameQuot [u]) [α, r]) := .trans (.symm hMajEqQ) hMajEqQ
      obtain ⟨_, hMkHdT⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hMkT
      have hMkUsWf : ∀ l ∈ usMk, l.WF lps.length := (isDefEqCastB_levelWF hMkHdT).1
      obtain ⟨mci, hmci, hMkLen, hOkMk⟩ := isDefEqCastB_const_inv hConst hMkHdT
      rw [hqi.2.1] at hmci; injection hmci with hmciEq; subst hmciEq
      cases usMk with
      | nil => cases hMkLen
      | cons uMk usMk1 =>
        cases usMk1 with
        | cons _ _ => cases hMkLen
        | nil =>
          have hMkConst : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
              (.const vNameQuotMk [uMk]) (vQuotMkType.instL [uMk]) :=
            .constDF hqi.2.1 rfl rfl hMkUsWf hMkUsWf (VLevel.listEquiv_refl _) hOkMk
          have hMkForalls : vQuotMkType.instL [uMk] = VExpr.foralls
              ([.sort (.param 0), vQuotRelTy, .bvar 1].map (·.instL [uMk]))
              ((VExpr.apps (.const vNameQuot [.param 0]) [.bvar 2, .bvar 1]).instL [uMk]) := rfl
          rw [hMkForalls] at hMkConst
          have hLen3 : ([αM, rM, a] : List VExpr).length =
              ([.sort (.param 0), vQuotRelTy, .bvar 1].map (·.instL [uMk])).length := rfl
          obtain ⟨hTTMk, hMkRet⟩ := isDefEqCastB_peel_foralls_of_piDom hcl happ hcur
            hSpine.pi_dom_transfer hLen3 hMkConst hMkT
          obtain ⟨_, hGetMk⟩ := teleTyped_iff_getElem.mp hTTMk
          have hαMT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx αM (.sort uMk) := by
            simpa [VExpr.instL, VExpr.instList, VLevel.inst, List.getD] using hGetMk 0 (by simp)
          have hrMT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx rM
              (.forallE αM (.forallE (αM.liftN 1 0) (.sort .zero))) := by
            simpa [vQuotRelTy, VExpr.instL, VExpr.instList, VExpr.inst, VLevel.inst,
              List.getD, VExpr.liftN_zero] using hGetMk 1 (by simp)
          have haM : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a αM := by
            have h2 := hGetMk 2 (by simp)
            simpa [VExpr.instL, VExpr.instList, VExpr.inst, hSkip, VExpr.liftN_zero] using h2
          have hMkRetClean : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
              (VExpr.apps (.const vNameQuotMk [uMk]) [αM, rM, a])
              (VExpr.apps (.const vNameQuot [uMk]) [αM, rM]) := by
            simpa [VExpr.instL, VExpr.instL_apps, VExpr.apps, VExpr.instList, VExpr.inst,
              VLevel.inst, List.getD, hSkip, VExpr.liftN_zero] using hMkRet
          obtain ⟨huEq, hαEq, hrEq⟩ :=
            hSpine.quot_inj hqi hαT hrT hαMT hrMT hMkT hMkRetClean
          have ha : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a α :=
            .defeq hBu (.symm hαEq) haM
          have hMkCongr1 : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
              (VExpr.apps (.const vNameQuotMk [uMk]) [αM, rM, a])
              (VExpr.apps (.const vNameQuotMk [u]) [αM, rM, a])
              (VExpr.apps (.const vNameQuot [u]) [α, r]) :=
            isDefEqCastB_apps_congr_fn hcl happ hcur
              (.constDF hqi.2.1 rfl rfl hMkUsWf hUsWf
                (.cons (VLevel.equiv_symm huEq) .nil) hOkMk) hMkT
          have hMkCongr2 : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
              (VExpr.apps (.const vNameQuotMk [u]) [αM, rM, a])
              (VExpr.apps (.const vNameQuotMk [u]) [α, rM, a])
              (VExpr.apps (.const vNameQuot [u]) [α, r]) :=
            isDefEqCastB_apps_congr_arg hcl happ hcur (pre := []) (suf := [rM, a])
              (.symm hαEq) (.trans (.symm hMkCongr1) hMkCongr1)
          have hMkCongr3 : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
              (VExpr.apps (.const vNameQuotMk [u]) [α, rM, a])
              (VExpr.apps (.const vNameQuotMk [u]) [α, r, a])
              (VExpr.apps (.const vNameQuot [u]) [α, r]) :=
            isDefEqCastB_apps_congr_arg hcl happ hcur (pre := [α]) (suf := [a])
              (.symm hrEq) (.trans (.symm hMkCongr2) hMkCongr2)
          have hMajToMk : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx maj
              (VExpr.apps (.const vNameQuotMk [u]) [α, r, a])
              (VExpr.apps (.const vNameQuot [u]) [α, r]) :=
            .trans hMajEqQ (.trans hMkCongr1 (.trans hMkCongr2 hMkCongr3))
          have hHaT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (.app h a)
              (.app β (VExpr.apps (.const vNameQuotMk [u]) [α, r, a])) := by
            have h1 := IsDefEqCastB.appDF hhT ha
            have hL0 : ∀ e : VExpr, (e.liftN 1 0).inst a 0 = e := fun e => by
              simpa [VExpr.liftN_zero] using vExpr_inst_liftN_succ e a 0 0
            simpa [HasTypeCastB, VExpr.inst, VExpr.inst_apps, VExpr.liftN_zero, hL0] using h1
          have hBetaEq : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
              (.app β maj) (.app β (VExpr.apps (.const vNameQuotMk [u]) [α, r, a])) (.sort .zero) :=
            .appDF hβT hMajToMk
          have hHaAtMaj : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (.app h a)
              (.app β maj) := .defeq (by simpa [VLevel.eval] using hIB.1) (.symm hBetaEq) hHaT
          have hProp : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (.app β maj)
              (.sort .zero) := .appDF hβT hMajTy
          exact .defeq_cast (.proofIrrel hProp hIndTy hHaAtMaj) hT

/-- **Field 12 (`rec_k_target`)**: discharges `rec_k_target` from `WFStd3CastB` + `LkEnvRecWf`! -/
theorem rec_k_target_of_recWf {InBound budSub bud env oc lkenv}
    (_hwf : WFStd3CastB InBound budSub bud env oc)
    (hRecWf : LkEnvRecWf InBound bud env oc lkenv)
    {recNm : LkName} {rv : LkRecursorVal} {iv : LkInductiveVal}
    (hFindR : lkenv.find? recNm = some (.recInfo rv))
    (hFindI : lkenv.find? (UnivTcWhnfDeepWpBase.lkRecMajorInductName rv) = some (.inductInfo iv))
    (hk : rv.k = true) :
    rv.numParams = iv.numParams ∧
    ∃ (decl : VInductDecl) (df : VDefEq),
      decl.numParams = iv.numParams ∧
      (∀ d ∈ decl.allDefEqs, env.defeqs d) ∧
      decl.kDefEq? = some df := by
  obtain ⟨decl, d, hd, _, hMajNm, hRvP, _, _, _, hRvK, ⟨env0, _, hdwf⟩, hAllDF, hIndC, hRecC, _,
    _⟩ := hRecWf.rec_corr hFindR
  obtain ⟨decl0, d0, hd0, _, hIvNm, hIvP, _, _, _, _, _, _, hIndC0, hRecC0, _, _⟩ :=
    hRecWf.induct_corr hFindI
  have hIsK : decl.isK = true := hRvK.symm.trans hk
  have hKT := hdwf.isK_iff.mp hIsK
  unfold VInductDecl.IsKTarget at hKT
  cases hts : decl.types with
  | nil => rw [hts] at hKT; exact False.elim hKT.2
  | cons it rest =>
    cases rest with
    | cons _ _ => rw [hts] at hKT; exact False.elim hKT.2
    | nil =>
      rw [hts] at hKT; dsimp only at hKT
      cases hcs : it.ctors with
      | nil => rw [hcs] at hKT; exact False.elim hKT.2
      | cons c restC =>
        cases restC with
        | cons _ _ => rw [hcs] at hKT; exact False.elim hKT.2
        | nil =>
          have hKSome : ∃ df, decl.kDefEq? = some df := by
            unfold VInductDecl.kDefEq?; simp [hIsK, hts, hcs]
          obtain ⟨df, hKdf⟩ := hKSome
          have hd0z : d = 0 := by rw [hts] at hd; simp at hd; omega
          subst hd0z
          have hItNm : it.name = (decl0.types[d0]'hd0).name := by
            have h1 : it.name = (decl.types[0]'hd).name := by simp [hts]
            rw [h1, ← hMajNm, hIvNm]
          have hPeq : decl.numParams = decl0.numParams := by
            have hIndEq : some (VConstant.mk decl.uvars (decl.indTypeExpr it)) =
                some (VConstant.mk decl0.uvars (decl0.indTypeExpr (decl0.types[d0]'hd0))) := by
              have h1 := hIndC; simp only [hts, List.getElem_cons_zero] at h1
              exact h1.symm.trans (by rw [hItNm]; exact hIndC0)
            have hRecEq : some (VConstant.mk decl.recUvars (decl.recTypeExpr 0 it)) =
                some (VConstant.mk decl0.recUvars
                  (decl0.recTypeExpr d0 (decl0.types[d0]'hd0))) := by
              have h1 := hRecC; simp only [hts, List.getElem_cons_zero] at h1
              exact h1.symm.trans (by rw [hItNm]; exact hRecC0)
            injection hIndEq with hIC; injection hIC with _ hITy
            injection hRecEq with hRC; injection hRC with _ hRTy
            -- `indTypeExpr` gives `P + I = P0 + I0`; `recTypeExpr` ret args give `I + 1 = I0 + 1`!
            have hPI := congrArg List.length
              (by
                unfold VInductDecl.indTypeExpr at hITy
                have go : ∀ (ds1 ds2 : List VExpr) (b1 b2 : VExpr),
                    (∀ A B, b1 ≠ .forallE A B) → (∀ A B, b2 ≠ .forallE A B) →
                    VExpr.foralls ds1 b1 = VExpr.foralls ds2 b2 → ds1 = ds2 := by
                  intro ds1; induction ds1 with
                  | nil =>
                    intro ds2 _ _ h1 _ h; cases ds2 with
                    | nil => rfl | cons d2 rs2 => exact False.elim (h1 d2 _ h)
                  | cons d1 rs1 ih =>
                    intro ds2 _ _ h1 h2 h; cases ds2 with
                    | nil => exact False.elim (h2 d1 _ h.symm)
                    | cons d2 rs2 =>
                      simp only [VExpr.foralls, List.foldr_cons] at h; injection h with hd' htl
                      rw [hd', ih rs2 _ _ h1 h2 htl]
                exact go _ _ _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h) hITy)
            have hIeq : it.indices.length = (decl0.types[d0]'hd0).indices.length := by
              unfold VInductDecl.recTypeExpr at hRTy
              have goRet : ∀ (ds1 ds2 : List VExpr) (b1 b2 : VExpr),
                  (∀ A B, b1 ≠ .forallE A B) → (∀ A B, b2 ≠ .forallE A B) →
                  VExpr.foralls ds1 b1 = VExpr.foralls ds2 b2 → b1 = b2 := by
                intro ds1; induction ds1 with
                | nil =>
                  intro ds2 _ _ h1 _ h; cases ds2 with
                  | nil => exact h | cons d2 rs2 => exact False.elim (h1 d2 _ h)
                | cons d1 rs1 ih =>
                  intro ds2 _ _ h1 h2 h; cases ds2 with
                  | nil => exact False.elim (h2 d1 _ h.symm)
                  | cons d2 rs2 =>
                    simp only [VExpr.foralls, List.foldr_cons] at h; injection h with _ htl
                    exact ih rs2 _ _ h1 h2 htl
              have hne : ∀ (f : VExpr) (as : List VExpr), (∀ A B, f ≠ .forallE A B) →
                  ∀ A B, VExpr.apps f as ≠ .forallE A B := by
                intro f as; induction as generalizing f with
                | nil => intro hf; exact hf
                | cons a rs iha => intro _; exact iha (.app f a) (fun _ _ h => by cases h)
              have hRet := goRet _ _ _ _ (hne _ _ (fun _ _ h => by cases h))
                (hne _ _ (fun _ _ h => by cases h)) hRTy
              have hAppLen : ∀ (f : VExpr) (as : List VExpr), (∀ x y, f ≠ .app x y) →
                  (VExpr.apps f as).getAppArgs = as := by
                intro f as hf
                have goA : ∀ (g : VExpr) (xs acc : List VExpr),
                    (VExpr.apps g xs).getAppArgsAcc acc = g.getAppArgsAcc (xs ++ acc) := by
                  intro g xs; induction xs generalizing g with
                  | nil => intro _; rfl | cons a rs iha => intro acc; exact iha (.app g a) acc
                have h1 := goA f as []; simp only [List.append_nil] at h1
                cases f with
                | app x y => exact False.elim (hf x y rfl)
                | bvar _ | sort _ | const _ _ | lam _ _ | forallE _ _ =>
                  simpa [VExpr.getAppArgs, VExpr.getAppArgsAcc] using h1
              have hArgs := (hAppLen _ _ (fun _ _ h => by cases h)).symm.trans
                ((congrArg VExpr.getAppArgs hRet).trans (hAppLen _ _ (fun _ _ h => by cases h)))
              have hlen := congrArg List.length hArgs
              simp only [List.length_append, VExpr.bvars_length, List.length_cons,
                List.length_nil] at hlen; omega
            simp only [List.length_append] at hPI
            unfold VInductDecl.numParams; omega
          exact ⟨by omega, decl, df, by omega, hAllDF, hKdf⟩

/-- **Field 13 (`k_target_rule` linked)**: pure CIC proof from `WFStd3CastB` + `LkEnvRecWf` +
`kDefEq_forces_decl0_k` + `isDefEqCastB_peel_foralls_of_piDom` + `pi_sort_disj`! -/
theorem k_target_rule_linked_of_wf {InBound budSub bud env oc lkenv v}
    (hIB : InBoundWf InBound) (hwf : WFStd3CastB InBound budSub bud env oc)
    (happ : DefEqsAppInvCastB InBound bud env oc) (hConst : DefEqsConstInvB bud env)
    (hRecWf : LkEnvRecWf InBound bud env oc lkenv)
    (hSpine : WhnfRecSpineMetaCastB InBound bud env oc lkenv v)
    {ivVal : LkInductiveVal} {decl : VInductDecl} {df : VDefEq}
    (hFind : lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal))
    (hLink : ∃ it, decl.types = [it] ∧ it.name = lkNameToVName ivVal.toConstantVal.name)
    (hNP : decl.numParams = ivVal.numParams)
    (hAllDF : ∀ d ∈ decl.allDefEqs, env.defeqs d)
    (hK : decl.kDefEq? = some df) :
    ∃ ctorNm, ivVal.ctors = [ctorNm] ∧
      ∀ {lps : List LkName} {Δ : VLCtx} {us : List LkLevel} {us' : List VLevel}
        {argVs : List VExpr} {w : VLevel},
        lkLevelsToVLevels lps us = some us' →
        InBound (w.eval v) →
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
          (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) (.sort w) →
        ivVal.numParams ≤ argVs.length ∧
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
          (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) (.sort .zero) ∧
        ∃ T, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
          (VExpr.apps (.const (lkNameToVName ctorNm) us') (argVs.take ivVal.numParams)) T := by
  have hcl := hwf.closed
  have hcur := @hwf.curIdx_lt
  obtain ⟨it, hts, hItNm⟩ := hLink
  obtain ⟨decl0, d0, hd0, _, hIvNm, hIvP, _, _, hCtLen, _, _, _, hIndC0, hRecC0, hIndBud0,
    hCtorInfo0⟩ := hRecWf.induct_corr hFind
  have hdf : env.defeqs df := hAllDF df (by simp [VInductDecl.allDefEqs, hK])
  obtain ⟨hLvlZero, _, c0, hcs0, hF0⟩ :=
    kDefEq_forces_decl0_k hwf hts (hItNm.trans hIvNm) (hNP.trans hIvP) hK hdf hIndC0 hRecC0
  have hIvCtLen : ivVal.ctors.length = 1 := by rw [hCtLen, hcs0]; rfl
  cases hIvCs : ivVal.ctors with
  | nil => rw [hIvCs] at hIvCtLen; cases hIvCtLen
  | cons ctorNm rest =>
    cases rest with
    | cons _ _ => rw [hIvCs] at hIvCtLen; cases hIvCtLen
    | nil =>
      obtain ⟨cv0, _, hCtorNmEq, _, _, _, hCtorConst⟩ :=
        hCtorInfo0 0 (by simp [hcs0]) (by simp [hIvCs])
      simp only [hIvCs, List.getElem_cons_zero] at hCtorNmEq
      simp only [hcs0, List.getElem_cons_zero] at hCtorNmEq hCtorConst
      refine ⟨ctorNm, rfl, fun {lps Δ us us' argVs w} hus _ hT => ?_⟩
      let it0 := decl0.types[d0]'hd0
      rw [hIvNm] at hT
      obtain ⟨_, hHdT⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hT
      obtain ⟨ici, hici, hUsLen0, hOkInd⟩ := isDefEqCastB_const_inv hConst hHdT
      rw [hIndC0] at hici; injection hici with hiciEq; subst hiciEq
      have hUsLen : us'.length = decl0.uvars := hUsLen0
      have hUsWf : ∀ l ∈ us', l.WF lps.length := (lkLevelsToVLevels_wf hus).2
      have hIndConstT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
          (.const it0.name us') ((decl0.indTypeExpr it0).instL us') :=
        .constDF hIndC0 hUsLen hUsLen hUsWf hUsWf (VLevel.listEquiv_refl _) hOkInd
      unfold VInductDecl.indTypeExpr at hIndConstT; rw [vExpr_foralls_instL] at hIndConstT
      have hArgLen : argVs.length = decl0.numParams + it0.indices.length := by
        by_cases heq : argVs.length = decl0.numParams + it0.indices.length
        · exact heq
        · exfalso
          rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
          · have hlt' :
                argVs.length < ((decl0.params ++ it0.indices).map (·.instL us')).length := by
              simp only [List.length_map, List.length_append]
              unfold VInductDecl.numParams at hlt; omega
            obtain ⟨D', R', hPiT⟩ := isDefEqCastB_peel_foralls_lt_of_piDom hcl happ hcur
              hSpine.pi_dom_transfer hlt' hIndConstT hT
            exact hSpine.pi_sort_disj hPiT hT
          · have hsp : argVs = argVs.take (decl0.numParams + it0.indices.length) ++
                argVs.drop (decl0.numParams + it0.indices.length) :=
              (List.take_append_drop _ _).symm
            cases hdrop : argVs.drop (decl0.numParams + it0.indices.length) with
            | nil => have := congrArg List.length hdrop; simp at this; omega
            | cons a0 rest0 =>
              rw [hsp, hdrop, VExpr.apps_append] at hT
              obtain ⟨_, hApp0⟩ := isDefEqCastB_apps_head_inv hcl happ hcur
                (f := .app (VExpr.apps (.const it0.name us')
                  (argVs.take (decl0.numParams + it0.indices.length))) a0) (args := rest0) hT
              obtain ⟨D', R', hPiT, _⟩ := isDefEqCastB_app_inv hcl happ hcur hApp0
              have hltTk : (argVs.take (decl0.numParams + it0.indices.length)).length =
                  ((decl0.params ++ it0.indices).map (·.instL us')).length := by
                simp only [List.length_take, List.length_map, List.length_append]
                unfold VInductDecl.numParams at hgt ⊢; omega
              obtain ⟨_, hSortRet⟩ := isDefEqCastB_peel_foralls_of_piDom hcl happ hcur
                hSpine.pi_dom_transfer hltTk hIndConstT hPiT
              rw [VExpr.instL, vExpr_instList_sort] at hSortRet
              exact hSpine.pi_sort_disj hPiT hSortRet
      have hLenTele : argVs.length = ((decl0.params ++ it0.indices).map (·.instL us')).length := by
        simp only [List.length_map, List.length_append]
        unfold VInductDecl.numParams at hArgLen; omega
      obtain ⟨hTT, hRet⟩ := isDefEqCastB_peel_foralls_of_piDom hcl happ hcur hSpine.pi_dom_transfer
        hLenTele hIndConstT hT
      rw [VExpr.instL, vExpr_instList_sort] at hRet
      have hLvlZ : (decl0.level.inst us').IsZero := VLevel.isZero_inst hLvlZero us'
      have hLvlWf : (decl0.level.inst us').WF lps.length := VLevel.inst_wf decl0.level hUsWf
      have hSortEq : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
          (.sort (decl0.level.inst us')) (.sort .zero) (.sort (.succ (decl0.level.inst us'))) :=
        .sortDF hLvlWf trivial hLvlZ (by
          have : (decl0.level.inst us').eval v = 0 := hLvlZ v
          simp [this, hIB.2.1])
      have hAtZero : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
          (VExpr.apps (.const it0.name us') argVs) (.sort .zero) :=
        .defeq (by
          have : (decl0.level.inst us').eval v = 0 := hLvlZ v
          simp [VLevel.eval, this, hIB.2.1]) hSortEq hRet
      have hOkCtor : bud.okConst c0.name (us'.map (VLevel.eval v)) :=
        hIndBud0.1 it0 (List.getElem_mem hd0) c0 (by rw [hcs0]; exact List.mem_cons_self) _ hOkInd
      have hCtorConstT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
          (.const c0.name us') ((decl0.ctorTypeExpr it0 c0).instL us') :=
        .constDF hCtorConst hUsLen hUsLen hUsWf hUsWf (VLevel.listEquiv_refl _) hOkCtor
      unfold VInductDecl.ctorTypeExpr at hCtorConstT
      rw [hF0, List.append_nil, vExpr_foralls_instL] at hCtorConstT
      have hTTPs : TeleTypedCastB InBound bud env oc lps.length v Δ.toVCtx
          (decl0.params.map (·.instL us')) (argVs.take decl0.numParams) := by
        obtain ⟨_, hGet⟩ := teleTyped_iff_getElem.mp hTT
        refine teleTyped_iff_getElem.mpr ⟨by
          simp only [List.length_take, List.length_map]
          unfold VInductDecl.numParams at hArgLen ⊢; omega, fun i hi => ?_⟩
        have hi2 : i < ((decl0.params ++ it0.indices).map (·.instL us')).length := by
          simp only [List.length_map, List.length_append] at hi ⊢; omega
        have h0 := hGet i hi2
        have hArgE : (argVs.take decl0.numParams)[i]'(by
            simp only [List.length_take]; simp only [List.length_map] at hi
            unfold VInductDecl.numParams at hArgLen ⊢; omega) =
            argVs[i]'(by rw [hLenTele]; exact hi2) := by simp
        have hTkE : (argVs.take decl0.numParams).take i = argVs.take i := by
          rw [List.take_take]; simp only [List.length_map] at hi
          congr 1; unfold VInductDecl.numParams; omega
        have hElE : (decl0.params.map (·.instL us'))[i]'hi =
            ((decl0.params ++ it0.indices).map (·.instL us'))[i]'hi2 := by
          simp only [List.getElem_map]
          have hltP : i < decl0.params.length := by simpa using hi
          rw [List.getElem_append_left hltP]
        rw [hArgE, hTkE, hElE]; exact h0
      exact ⟨by omega, hIvNm.symm ▸ hAtZero, _,
        by rw [hIvP, hCtorNmEq]; exact isDefEqCastB_apps_of_teleTyped hTTPs hCtorConstT⟩

/-- **Field 14 (`ind_has_eta`)**: discharges `ind_has_eta` from `LkEnvRecWf`! -/
theorem ind_has_eta_of_recWf {InBound bud env oc lkenv}
    (hRecWf : LkEnvRecWf InBound bud env oc lkenv)
    {indNm : LkName} {iv : LkInductiveVal}
    (hFind : lkenv.find? indNm = some (.inductInfo iv)) (hEta : iv.hasEta = true) :
    ∃ (decl : VInductDecl) (df : VDefEq),
      (∀ d ∈ decl.allDefEqs, env.defeqs d) ∧ decl.structEtaDefEq? = some df := by
  obtain ⟨decl, _, _, _, _, _, _, _, _, hEtaCorr, _, hAllDF, _, _, _, _⟩ :=
    hRecWf.induct_corr hFind
  obtain ⟨hNRS, hLE⟩ := hEtaCorr hEta
  have hNRS' := hNRS
  unfold VInductDecl.isNonRecStruct at hNRS'
  rw [Bool.and_eq_true] at hNRS'
  cases hts : decl.types with
  | nil => rw [hts] at hNRS'; cases hNRS'.2
  | cons it rest =>
    cases rest with
    | cons _ _ => rw [hts] at hNRS'; cases hNRS'.2
    | nil =>
      rw [hts, Bool.and_eq_true, beq_iff_eq] at hNRS'
      cases hcs : it.ctors with
      | nil => rw [hcs] at hNRS'; cases hNRS'.2.2
      | cons c restC =>
        cases restC with
        | cons _ _ => rw [hcs] at hNRS'; cases hNRS'.2.2
        | nil =>
          have hSome : ∃ df, decl.structEtaDefEq? = some df := by
            unfold VInductDecl.structEtaDefEq?; simp [hNRS, hLE, hts, hcs]
          obtain ⟨df, hdf⟩ := hSome
          exact ⟨decl, df, hAllDF, hdf⟩

/-- **Field 15 (`eta_struct_rule` linked & well-formed)**: pure CIC proof from `WFStd3CastB` +
`LkEnvRecWf` + `BudEtaSynced` + `structEtaDefEq_forces_decl0_eta` + `IsDefEqCastB.extra` +
`isDefEqCastB_beta_lams_of_lamInv_piDom` + `mkStructProjs_{instL,instList}`! -/
theorem eta_struct_rule_linked_of_wf {InBound budSub bud env oc lkenv v}
    (hwf : WFStd3CastB InBound budSub bud env oc)
    (happ : DefEqsAppInvCastB InBound bud env oc) (hConst : DefEqsConstInvB bud env)
    (hRecWf : LkEnvRecWf InBound bud env oc lkenv) (hEtaBud : BudEtaSynced bud env)
    (hSpine : WhnfRecSpineMetaCastB InBound bud env oc lkenv v)
    {ivVal : LkInductiveVal} {decl : VInductDecl} {df : VDefEq}
    (hFind : lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal))
    (hLink : ∃ it, decl.types = [it] ∧ it.name = lkNameToVName ivVal.toConstantVal.name)
    (hAllDF : ∀ d ∈ decl.allDefEqs, env.defeqs d)
    (hEta : decl.structEtaDefEq? = some df) :
    ∃ (ctorNm : LkName) (cv : LkConstructorVal),
      ivVal.ctors = [ctorNm] ∧
      lkenv.find? ctorNm = some (.ctorInfo cv) ∧
      cv.induct = ivVal.toConstantVal.name ∧
      cv.numParams = ivVal.numParams ∧
      cv.numFields < 2 ^ 63 ∧
      ∀ {lps : List LkName} {Δ : VLCtx} {us : List LkLevel} {us' : List VLevel}
        {argVs : List VExpr} {eE : LkExpr} {e' : VExpr},
        lkLevelsToVLevels lps us = some us' →
        TrExprCohSub InBound bud env oc lkenv lps v Δ eE →
        TrExprS env lkenv lps Δ eE e' →
        (∃ w, InBound (w.eval v) ∧ HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
          (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) (.sort w)) →
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e'
          (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) →
        cv.numParams ≤ argVs.length ∧
        ∃ (fieldVs : List VExpr) (hlenF : fieldVs.length = cv.numFields),
          (∀ (i : Nat) (hi : i < cv.numFields),
            TrExprS env lkenv lps Δ (.proj ivVal.toConstantVal.name i eE)
              (fieldVs[i]'(hlenF.symm ▸ hi)) ∧
            ∀ e1' e2' eTy1 eTy2 p1 p2 pTy1 pTy2,
              TrExprS env lkenv lps Δ eE e1' → TrExprS env lkenv lps Δ eE e2' →
              TrProj env lkenv lps.length Δ.toVCtx ivVal.toConstantVal.name i e1' eTy1 p1 pTy1 →
              TrProj env lkenv lps.length Δ.toVCtx ivVal.toConstantVal.name i e2' eTy2 p2 pTy2 →
              TrProjCohB InBound bud env oc lps.length v Δ.toVCtx Δ.toVCtx
                ivVal.toConstantVal.name i e1' e2' eTy1 p1 p2 pTy1 pTy2) ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e'
            (VExpr.apps (.const (lkNameToVName ctorNm) us')
              (argVs.take cv.numParams ++ fieldVs))
            (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) := by
  have hcl := hwf.closed
  have hcur := @hwf.curIdx_lt
  obtain ⟨it, hts, hItNm⟩ := hLink
  obtain ⟨decl0, d0, hd0, _, hIvNm, hIvP, _, _, hCtLen, _, _, _, hIndC0, hRecC0, _,
    hCtorInfo0⟩ := hRecWf.induct_corr hFind
  have hdf : env.defeqs df := hAllDF df (by simp [VInductDecl.allDefEqs, hEta])
  have hCtor0All : ∀ c ∈ (decl0.types[d0]'hd0).ctors,
      env.constants c.name = some ⟨decl0.uvars, decl0.ctorTypeExpr (decl0.types[d0]'hd0) c⟩ := by
    intro c hc
    obtain ⟨ci, hci, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨_, _, _, _, _, _, hcc⟩ := hCtorInfo0 ci hci (by omega)
    exact hcc
  obtain ⟨decl', it', c', c0, hts', hcs', hNRS', hLE', hEta', hall', ⟨_, _, hdwf'⟩, hItNm',
    _, hP'eq, hIdxNil', _, hcs0, hCNmEq, hFLenEq, hIndC', _⟩ :=
    structEtaDefEq_forces_decl0_eta hwf hts (hItNm.trans hIvNm) hEta hdf hIndC0 hRecC0 hCtor0All
  have hIvCtLen : ivVal.ctors.length = 1 := by rw [hCtLen, hcs0]; rfl
  cases hIvCs : ivVal.ctors with
  | nil => rw [hIvCs] at hIvCtLen; cases hIvCtLen
  | cons ctorNm rest =>
    cases rest with
    | cons _ _ => rw [hIvCs] at hIvCtLen; cases hIvCtLen
    | nil =>
      obtain ⟨cv, hFindCv, hCvNmEq, hCvInd, hCvP, hCvF, _⟩ :=
        hCtorInfo0 0 (by simp [hcs0]) (by simp [hIvCs])
      simp only [hIvCs, List.getElem_cons_zero] at hFindCv hCvNmEq
      simp only [hcs0, List.getElem_cons_zero] at hCvNmEq hCvF
      have hCvFLt : cv.numFields < 2 ^ 63 := hRecWf.ctor_nfields_lt hFindCv
      refine ⟨ctorNm, cv, rfl, hFindCv, hCvInd, hCvP.trans hIvP.symm, hCvFLt, ?_⟩
      intro lps Δ us us' argVs eE e' hus hCoh hTr hTyEx hET
      obtain ⟨w, hBw, hTyWf⟩ := hTyEx
      have hItEqIv : it'.name = lkNameToVName ivVal.toConstantVal.name := hItNm'.trans hIvNm.symm
      rw [← hItEqIv] at hTyWf hET
      obtain ⟨_, hHdT⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hTyWf
      obtain ⟨ici, hici, hUsLen0, hOkInd⟩ := isDefEqCastB_const_inv hConst hHdT
      rw [hIndC'] at hici; injection hici with hiciEq; subst hiciEq
      have hUsLen : us'.length = decl'.uvars := hUsLen0
      have hUsWf : ∀ l ∈ us', l.WF lps.length := (lkLevelsToVLevels_wf hus).2
      have hIndConstT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
          (.const it'.name us') ((decl'.indTypeExpr it').instL us') :=
        .constDF hIndC' hUsLen hUsLen hUsWf hUsWf (VLevel.listEquiv_refl _) hOkInd
      unfold VInductDecl.indTypeExpr at hIndConstT
      rw [hIdxNil', List.append_nil, vExpr_foralls_instL] at hIndConstT
      have hArgLen : argVs.length = decl'.numParams := by
        by_cases heq : argVs.length = decl'.numParams
        · exact heq
        · exfalso
          rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
          · obtain ⟨D', R', hPiT⟩ := isDefEqCastB_peel_foralls_lt_of_piDom hcl happ hcur
              hSpine.pi_dom_transfer (by simp [VInductDecl.numParams] at hlt ⊢; exact hlt)
              hIndConstT hTyWf
            exact hSpine.pi_sort_disj hPiT hTyWf
          · have hsp : argVs = argVs.take decl'.numParams ++ argVs.drop decl'.numParams :=
              (List.take_append_drop _ _).symm
            cases hdrop : argVs.drop decl'.numParams with
            | nil => have := congrArg List.length hdrop; simp at this; omega
            | cons a0 rest0 =>
              rw [hsp, hdrop, VExpr.apps_append] at hTyWf
              obtain ⟨_, hApp0⟩ := isDefEqCastB_apps_head_inv hcl happ hcur
                (f := .app (VExpr.apps (.const it'.name us') (argVs.take decl'.numParams)) a0)
                (args := rest0) hTyWf
              obtain ⟨D', R', hPiT, _⟩ := isDefEqCastB_app_inv hcl happ hcur hApp0
              obtain ⟨_, hSortRet⟩ := isDefEqCastB_peel_foralls_of_piDom hcl happ hcur
                hSpine.pi_dom_transfer (by
                  simp only [List.length_take, List.length_map]
                  unfold VInductDecl.numParams at hgt ⊢; omega) hIndConstT hPiT
              rw [VExpr.instL, vExpr_instList_sort] at hSortRet
              exact hSpine.pi_sort_disj hPiT hSortRet
      obtain ⟨hTTPs, _⟩ := isDefEqCastB_peel_foralls_of_piDom hcl happ hcur hSpine.pi_dom_transfer
        (by simp [VInductDecl.numParams, hArgLen]) hIndConstT hTyWf
      have hArgLen' : argVs.length = decl'.params.length := hArgLen
      have hCvPeq : cv.numParams = decl'.numParams := by omega
      have hCvFeq : cv.numFields = c'.fields.length := by omega
      have hOkEta : bud.okDefEq df (us'.map (VLevel.eval v)) :=
        hEtaBud decl' it' df _ hts' hEta' hdf hOkInd
      have hExtra : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
          (df.lhs.instL us') (df.rhs.instL us') (df.type.instL us') := by
        have huv : df.uvars = decl'.uvars := by
          unfold VInductDecl.structEtaDefEq? at hEta'
          simp [hNRS', hLE', hts', hcs'] at hEta'; rw [← hEta']
        exact .extra hdf (hUsLen.trans huv.symm) hUsWf hOkEta
      let indApp0 := VExpr.apps (.const it'.name decl'.indLvls) (VExpr.bvars decl'.numParams 0)
      let etaTele := (decl'.params ++ [indApp0]).map (·.instL us')
      have hLvSelf : decl'.indLvls.map (VLevel.inst us') = us' := by
        unfold VInductDecl.indLvls; rw [← hUsLen]; exact params_map_inst_eq_self
      have hTTEta : TeleTypedCastB InBound bud env oc lps.length v Δ.toVCtx
          etaTele (argVs ++ [e']) := by
        obtain ⟨_, hGetPs⟩ := teleTyped_iff_getElem.mp hTTPs
        refine teleTyped_iff_getElem.mpr ⟨by
          simp only [etaTele, List.length_append, List.length_map, List.length_cons,
            List.length_nil]; omega, fun i hi => ?_⟩
        by_cases hlt : i < decl'.numParams
        · have hlt' : i < decl'.params.length := hlt
          have h0 := hGetPs i (by simp only [List.length_map]; omega)
          have hArgE : (argVs ++ [e'])[i]'(by simp only [List.length_append]; omega) =
              argVs[i]'(by omega) := List.getElem_append_left (by omega)
          have hTkE : (argVs ++ [e']).take i = argVs.take i :=
            List.take_append_of_le_length (by omega)
          have hElE : etaTele[i]'hi = (decl'.params.map (·.instL us'))[i]'(by
              simp only [List.length_map]; omega) := by
            simp only [etaTele, List.getElem_map]
            rw [List.getElem_append_left hlt']
          rw [hArgE, hTkE, hElE]; exact h0
        · have hiEq : i = decl'.numParams := by
            simp only [etaTele, List.length_map, List.length_append, List.length_cons,
              List.length_nil] at hi
            unfold VInductDecl.numParams at hlt ⊢; omega
          subst hiEq
          have hArgE : (argVs ++ [e'])[decl'.numParams]'(by simp [hArgLen]) = e' := by
            rw [List.getElem_append_right (by omega)]; simp [hArgLen]
          have hTkE : (argVs ++ [e']).take decl'.numParams = argVs := by
            rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
          have hElE : etaTele[decl'.numParams]'hi = indApp0.instL us' := by
            simp only [etaTele, List.getElem_map]
            rw [List.getElem_append_right (by unfold VInductDecl.numParams; omega)]
            simp [VInductDecl.numParams]
          rw [hArgE, hTkE, hElE]
          have hIndInst : (indApp0.instL us').instList argVs =
              VExpr.apps (.const it'.name us') argVs := by
            simp only [indApp0, VExpr.instL_apps, VExpr.instL, vExpr_instList_apps,
              vExpr_instList_const, vExpr_bvars_instL_mr, hLvSelf]
            rw [vExpr_bvars_map_instList _ _ _ (by omega)]
            rw [show argVs.length - 0 - decl'.numParams = 0 by omega, List.drop_zero,
              List.take_of_length_le (by omega)]
          rw [hIndInst]; exact hET
      have hDfEq : df = ⟨decl'.uvars, VExpr.lams (decl'.params ++ [indApp0]) (.bvar 0),
          VExpr.lams (decl'.params ++ [indApp0])
            (VExpr.apps (.const c'.name decl'.indLvls)
              (VExpr.bvars decl'.numParams 1 ++
                mkStructProjs it'.name c'.fields c'.fieldSorts (VExpr.bvars decl'.numParams 1)
                  decl'.indLvls (.bvar 0) c'.fields.length)),
          VExpr.foralls (decl'.params ++ [indApp0])
            (VExpr.apps (.const it'.name decl'.indLvls) (VExpr.bvars decl'.numParams 1))⟩ := by
        unfold VInductDecl.structEtaDefEq? at hEta'
        simp only [hNRS', hLE', Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hts', hcs'] at hEta'
        injection hEta' with h; exact h.symm
      have hExtraF : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
          (df.lhs.instL us') (df.rhs.instL us')
          (VExpr.foralls etaTele
            ((VExpr.apps (.const it'.name decl'.indLvls)
              (VExpr.bvars decl'.numParams 1)).instL us')) := by
        have hTy : df.type.instL us' = VExpr.foralls etaTele
            ((VExpr.apps (.const it'.name decl'.indLvls)
              (VExpr.bvars decl'.numParams 1)).instL us') := by
          rw [hDfEq]; exact vExpr_foralls_instL us' _ _
        rwa [hTy] at hExtra
      have hExtraApp := isDefEqCastB_apps_of_teleTyped hTTEta hExtraF
      have hLhsEq : df.lhs.instL us' = VExpr.lams etaTele (.bvar 0) := by
        rw [hDfEq]; exact vExpr_lams_instL us' _ _
      have hRhsEq : df.rhs.instL us' = VExpr.lams etaTele
          ((VExpr.apps (.const c'.name decl'.indLvls)
            (VExpr.bvars decl'.numParams 1 ++
              mkStructProjs it'.name c'.fields c'.fieldSorts (VExpr.bvars decl'.numParams 1)
                decl'.indLvls (.bvar 0) c'.fields.length)).instL us') := by
        rw [hDfEq]; exact vExpr_lams_instL us' _ _
      have hLenEta : (argVs ++ [e']).length = etaTele.length := hTTEta.length_eq
      have hBetaL := isDefEqCastB_beta_lams_of_lamInv_piDom hcl happ hcur hSpine.lam_inv
        hSpine.pi_dom_transfer hLenEta (hLhsEq ▸ IsDefEqCastB.trans hExtraApp (.symm hExtraApp))
      have hBetaR := isDefEqCastB_beta_lams_of_lamInv_piDom hcl happ hcur hSpine.lam_inv
        hSpine.pi_dom_transfer hLenEta (hRhsEq ▸ IsDefEqCastB.trans (.symm hExtraApp) hExtraApp)
      have hSimpL : (VExpr.bvar 0).instList (argVs ++ [e']) = e' := by
        rw [vExpr_instList_bvar_lt _ _ (by simp)]
        simp [List.getElem_append_right (Nat.le_refl _)]
      let fieldVs := mkStructProjs it'.name c'.fields c'.fieldSorts argVs us' e' c'.fields.length
      have hSimpR : ((VExpr.apps (.const c'.name decl'.indLvls)
          (VExpr.bvars decl'.numParams 1 ++
            mkStructProjs it'.name c'.fields c'.fieldSorts (VExpr.bvars decl'.numParams 1)
              decl'.indLvls (.bvar 0) c'.fields.length)).instL us').instList (argVs ++ [e']) =
          VExpr.apps (.const c'.name us') (argVs ++ fieldVs) := by
        rw [VExpr.instL_apps, VExpr.instL, List.map_append, vExpr_bvars_instL_mr,
          mkStructProjs_instL, vExpr_bvars_instL_mr, hLvSelf]
        simp only [VExpr.instL]
        rw [vExpr_instList_apps, vExpr_instList_const, List.map_append]
        have hbP : (VExpr.bvars decl'.numParams 1).map (·.instList (argVs ++ [e'])) = argVs := by
          rw [vExpr_bvars_map_instList _ _ _ (by simp [hArgLen]; omega)]
          rw [show (argVs ++ [e']).length - 1 - decl'.numParams = 0 by simp [hArgLen],
            List.drop_zero, List.take_append_of_le_length (by omega),
            List.take_of_length_le (by omega)]
        have hclF := ctorFields_closedN hdwf' (by rw [hts']; exact List.mem_cons_self)
          (by rw [hcs']; exact List.mem_cons_self)
        rw [mkStructProjs_instList _ _ _ _ hclF (Nat.le_refl _) _ _ _
          (VExpr.bvars_length decl'.numParams 1), hbP, hSimpL]
      rw [hSimpL, ← hLhsEq] at hBetaL
      rw [hSimpR, ← hRhsEq] at hBetaR
      have hRed := IsDefEqCastB.trans (.symm hBetaL) (.trans hExtraApp hBetaR)
      have hRedCast : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
          e' (VExpr.apps (.const (lkNameToVName ctorNm) us')
            (argVs.take cv.numParams ++ fieldVs))
          (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) := by
        have hTkAll : argVs.take cv.numParams = argVs := List.take_of_length_le (by omega)
        have hCtorNm' : lkNameToVName ctorNm = c'.name := hCvNmEq.trans hCNmEq.symm
        rw [hTkAll, hCtorNm', ← hItEqIv]
        exact .defeq_cast hRed hET
      have hBridge := hSpine.eta_trProj_bridge hFind hts' hItEqIv hcs' hNRS' hLE' hIvCs hFindCv
        hus (by omega) hCoh hTr ⟨w, hBw, hItEqIv ▸ hTyWf⟩ (hItEqIv ▸ hET)
      have hlenF : fieldVs.length = cv.numFields := by
        rw [mkStructProjs_length]; omega
      exact ⟨by omega, fieldVs, hlenF,
        fun i hi => hBridge i (by omega), hRedCast⟩

/-- **Field 16 (`induct_iota_sound`)**: pure CIC proof directly from `TrEnvCastB` + `LkEnvRecWf` +
`trExprS_noProjNoLet_instantiateLParamsPure` + `induct_iota_core` + `isDefEqCastB_apps_congr_fn`
(**0** `BetaOneSoundCastB`!). -/
theorem induct_iota_sound_of_wf {InBound budSub bud env oc lkenv v}
    (htr : TrEnvCastB InBound budSub bud env oc lkenv)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (happ : DefEqsAppInvCastB InBound bud env oc) (hConst : DefEqsConstInvB bud env)
    (hRecWf : LkEnvRecWf InBound bud env oc lkenv)
    (hSpine : WhnfRecSpineMetaCastB InBound bud env oc lkenv v)
    {lps : List LkName} {Δ : VLCtx} {recNm : LkName} {rv : LkRecursorVal}
    {iv : LkInductiveVal} {rule : LkRecursorRule}
    {recUs : List LkLevel} {recUs' : List VLevel} {recArgVs : List VExpr}
    {majUs' : List VLevel} {majArgVs : List VExpr} {Tmaj A : VExpr}
    (hFindRec : lkenv.find? recNm = some (.recInfo rv))
    (_hFindInd : lkenv.find? (UnivTcWhnfDeepWpBase.lkRecMajorInductName rv) = some (.inductInfo iv))
    (hRule : rule ∈ rv.rules)
    (hUsLen : recUs.length = rv.toConstantVal.levelParams.length)
    (hRecUs : lkLevelsToVLevels lps recUs = some recUs')
    (hmaj : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < recArgVs.length)
    (_hnf : rule.nfields ≤ majArgVs.length)
    (hRecT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
      (VExpr.apps (.const (lkNameToVName recNm) recUs') recArgVs) A)
    (hMajEq : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
      (recArgVs[rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices]'hmaj)
      (VExpr.apps (.const (lkNameToVName rule.ctor) majUs') majArgVs) Tmaj) :
    ∃ rhs',
      TrExprS env lkenv lps Δ
        (rule.rhs.instantiateLParamsPure rv.toConstantVal.levelParams recUs) rhs' ∧
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (.const (lkNameToVName recNm) recUs') recArgVs)
        (VExpr.apps rhs'
          (recArgVs.take (rv.numParams + rv.numMotives + rv.numMinors) ++
           majArgVs.drop (majArgVs.length - rule.nfields) ++
           recArgVs.drop (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1))) A := by
  have hcl := htr.wf_cast.closed
  have hcur := @htr.wf_cast.curIdx_lt
  obtain ⟨decl, d, hd, hRecNm, _, hP, hM, hN, hI, _, hDeclWf, hAllDF, hIndConst, hRecConst,
    hIndBud, hRules⟩ := hRecWf.rec_corr hFindRec
  obtain ⟨ci, hci, rhs0, hCtorNm, hNF, hCtorConst, hTr0, hRhsDefEq⟩ := hRules rule hRule
  let P := rv.numParams; let M := rv.numMotives; let N := rv.numMinors; let J := rv.numIndices
  let ps := recArgVs.take P
  let ms := (recArgVs.drop P).take M
  let mns := (recArgVs.drop (P + M)).take N
  let idxs := (recArgVs.drop (P + M + N)).take J
  let maj := recArgVs[P + M + N + J]'hmaj
  let extra := recArgVs.drop (P + M + N + J + 1)
  have hSplitCore : recArgVs.take (P + M + N + J + 1) = ps ++ ms ++ mns ++ idxs ++ [maj] := by
    apply List.ext_getElem (by simp [ps, ms, mns, idxs, P, M, N, J]; omega)
    intro k hk1 hk2
    simp only [List.length_take] at hk1
    rw [List.getElem_take]
    by_cases h1 : k < P
    · simp only [List.append_assoc]
      rw [List.getElem_append_left (by simp [ps]; omega)]; simp [ps]
    · by_cases h2 : k < P + M
      · simp only [List.append_assoc]
        rw [List.getElem_append_right (by simp [ps]; omega),
          List.getElem_append_left (by simp [ps, ms]; omega)]
        simp [ps, ms]; congr 1; omega
      · by_cases h3 : k < P + M + N
        · simp only [List.append_assoc]
          rw [List.getElem_append_right (by simp [ps]; omega),
            List.getElem_append_right (by simp [ps, ms]; omega),
            List.getElem_append_left (by simp [ps, ms, mns]; omega)]
          simp [ps, ms, mns]; congr 1; omega
        · by_cases h4 : k < P + M + N + J
          · simp only [List.append_assoc]
            rw [List.getElem_append_right (by simp [ps]; omega),
              List.getElem_append_right (by simp [ps, ms]; omega),
              List.getElem_append_right (by simp [ps, ms, mns]; omega),
              List.getElem_append_left (by simp [ps, ms, mns, idxs]; omega)]
            simp [ps, ms, mns, idxs]; congr 1; omega
          · have hkEq : k = P + M + N + J := by omega
            subst hkEq; simp only [List.append_assoc]
            rw [List.getElem_append_right (by simp [ps]; omega),
              List.getElem_append_right (by simp [ps, ms]; omega),
              List.getElem_append_right (by simp [ps, ms, mns]; omega),
              List.getElem_append_right (by simp [ps, ms, mns, idxs]; omega)]
            have hsub : P + M + N + J - ps.length - ms.length - mns.length - idxs.length = 0 := by
              simp [ps, ms, mns, idxs]; omega
            simp [hsub, maj]
  have hTake3 : recArgVs.take (P + M + N) = ps ++ ms ++ mns := by
    apply List.ext_getElem (by simp [ps, ms, mns, P, M, N]; omega)
    intro k hk1 _
    simp only [List.length_take] at hk1; rw [List.getElem_take]
    by_cases h1 : k < P
    · simp only [List.append_assoc]
      rw [List.getElem_append_left (by simp [ps]; omega)]; simp [ps]
    · by_cases h2 : k < P + M
      · simp only [List.append_assoc]
        rw [List.getElem_append_right (by simp [ps]; omega),
          List.getElem_append_left (by simp [ps, ms]; omega)]
        simp [ps, ms]; congr 1; omega
      · simp only [List.append_assoc]
        rw [List.getElem_append_right (by simp [ps]; omega),
          List.getElem_append_right (by simp [ps, ms]; omega)]
        simp [ps, ms, mns]; congr 1; omega
  have hFullSplit : recArgVs = (ps ++ ms ++ mns ++ idxs ++ [maj]) ++ extra := by
    rw [← hSplitCore]; exact (List.take_append_drop _ _).symm
  rw [hRecNm] at hRecT
  have hRecTSplit : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
      (VExpr.apps (VExpr.apps (.const (decl.types[d]'hd).name.mkRec recUs')
        (ps ++ ms ++ mns ++ idxs ++ [maj])) extra) A := by
    rw [← VExpr.apps_append, ← hFullSplit]; exact hRecT
  obtain ⟨A0, hCoreT⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hRecTSplit
  obtain ⟨hMajLen, hIotaRed⟩ := induct_iota_core hcl happ hConst hcur hSpine hDeclWf hAllDF
    hIndConst hRecConst hCtorConst hIndBud
    (by simp [ps, P]; omega) (by simp [ms, P, M]; omega)
    (by simp [mns, P, M, N]; omega) (by simp [idxs, P, M, N, J]; omega)
    hCoreT (hCtorNm ▸ hMajEq)
  have hRuleT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
      (VExpr.apps ((decl.mkRecRule (decl.minorIdxOf d ci)
        ((decl.types[d]'hd).ctors[ci]'hci)).rhs.instL recUs')
        (ps ++ ms ++ mns ++ majArgVs.drop decl.numParams)) A0 :=
    .trans (.symm hIotaRed) hIotaRed
  obtain ⟨Trhs, hRhsHdT⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hRuleT
  obtain ⟨_, hRecHdT⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hCoreT
  obtain ⟨rci, hrci, hRecUsLen0, _⟩ := isDefEqCastB_const_inv hConst hRecHdT
  rw [hRecConst] at hrci; injection hrci with hrciEq; subst hrciEq
  have hRecUsLen : recUs'.length = decl.recUvars := hRecUsLen0
  have hRhsEq := hRhsDefEq lps v Δ.toVCtx recUs' Trhs hRecUsLen
    (lkLevelsToVLevels_wf hRecUs).2 hRhsHdT
  have hRhs0T : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (rhs0.instL recUs') Trhs :=
    .trans (.symm hRhsEq) hRhsEq
  obtain ⟨rhs', hTrInst, hRhs0ToPure⟩ := trExprS_noProjNoLet_instantiateLParamsPure hmE hConst
    hSpine.lam_inv hUsLen hRecUs (hRecWf.rec_rule_rhs_noProjNoLet hFindRec hRule) hTr0 hRhs0T
  have hCoreToRhs : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
      (VExpr.apps (.const (decl.types[d]'hd).name.mkRec recUs') (ps ++ ms ++ mns ++ idxs ++ [maj]))
      (VExpr.apps rhs' (ps ++ ms ++ mns ++ majArgVs.drop decl.numParams)) A0 :=
    .trans hIotaRed (isDefEqCastB_apps_congr_fn hcl happ hcur (.trans hRhsEq hRhs0ToPure) hRuleT)
  have hFullRed := isDefEqCastB_apps_congr_fn hcl happ hcur hCoreToRhs hRecTSplit
  have hDropEq : majArgVs.drop (majArgVs.length - rule.nfields) = majArgVs.drop decl.numParams := by
    congr 1; omega
  have hTake3' : recArgVs.take (rv.numParams + rv.numMotives + rv.numMinors) = ps ++ ms ++ mns :=
    hTake3
  refine ⟨rhs', hTrInst, ?_⟩
  rw [hRecNm, hTake3', hDropEq, hFullSplit, VExpr.apps_append]
  have hDrop4 : ((ps ++ ms ++ mns ++ idxs ++ [maj]) ++ extra).drop
      (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1) = extra := by
    rw [List.drop_append_of_le_length (by simp [ps, ms, mns, idxs, P, M, N, J]; omega)]
    rw [List.drop_of_length_le (by simp [ps, ms, mns, idxs, P, M, N, J]; omega), List.nil_append]
  rw [hDrop4]
  simpa [VExpr.apps_append, List.append_assoc] using hFullRed

/-! ## 3. Master Constructors & Bridge to Verbatim `WhnfRecCicRulesCastB` -/

/-- **Master Pure CIC Discharge of ALL 16 Fields of `WhnfRecCicRulesCastBLinked`** directly from
`WFStd3CastB` + `TrEnvCastB` + `LkEnvRecWf` + `NatOpsEnvSoundCastB` + `WhnfRecSpineMetaCastB`! -/
theorem whnfRecCicRulesCastBLinked_of_wfStd3CastB {InBound budSub bud env oc lkenv v}
    (hIB : InBoundWf InBound) (htr : TrEnvCastB InBound budSub bud env oc lkenv)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (happ : DefEqsAppInvCastB InBound bud env oc) (hConst : DefEqsConstInvB bud env)
    (hQSync : BudQuotSynced bud env) (hEtaBud : BudEtaSynced bud env)
    (hNatOps : NatOpsEnvSoundCastB InBound bud env oc)
    (hRecWf : LkEnvRecWf InBound bud env oc lkenv)
    (hProjAr : ProjArityOk env lkenv)
    (hSpine : WhnfRecSpineMetaCastB InBound bud env oc lkenv v) :
    WhnfRecCicRulesCastBLinked InBound bud env oc lkenv v where
  natOps := natOpsDefEqSoundCastB_of_envSound htr.wf_cast.closed happ hConst
    (@htr.wf_cast.curIdx_lt) hNatOps
  rec_idx_lt := hRecWf.rec_idx_lt
  rec_lparams_len_lt := hRecWf.rec_lparams_len_lt
  rec_us_len_eq := rec_us_len_eq_of_trEnvCastB htr hConst
  rec_rule_rhs_reduced := hRecWf.rec_rule_rhs_reduced
  rec_rule_rhs_lc := rec_rule_rhs_lc_of_recWf hRecWf
  rec_rule_rhs_noProj := fun hFind hRule =>
    lkExprNoProj_of_noProjNoLet (hRecWf.rec_rule_rhs_noProjNoLet hFind hRule)
  rec_major_sort_bound := rec_major_sort_bound_of_wf htr.wf_cast.closed happ hConst
    (@htr.wf_cast.curIdx_lt) hRecWf hSpine
  proj_red_sound := proj_red_sound_of_wf htr.wf_cast.closed happ hConst
    (@htr.wf_cast.curIdx_lt) hRecWf hProjAr hSpine
  quot_lift_red_sound := quot_lift_red_sound_of_wf htr happ hConst hQSync hSpine
  quot_ind_red_sound := quot_ind_red_sound_of_wf hIB htr happ hConst hSpine
  rec_k_target := rec_k_target_of_recWf htr.wf_cast hRecWf
  k_target_rule := k_target_rule_linked_of_wf hIB htr.wf_cast happ hConst hRecWf hSpine
  ind_has_eta := ind_has_eta_of_recWf hRecWf
  eta_struct_rule :=
    eta_struct_rule_linked_of_wf htr.wf_cast happ hConst hRecWf hEtaBud hSpine
  induct_iota_sound := induct_iota_sound_of_wf htr hmE happ hConst hRecWf hSpine

/-- **Synchronized Cumulative-Budget Master Lift**:
takes ANY `TrEnvCastB InBound budSub bud env oc lkenv` and automatically synthesizes cumulative
super-budgets `(budSubC, budC)` satisfying `DefEqs{Pi,App,Const,Sort}InvCastB` AND
`BudQuotSynced budC env`, then discharges all 16 fields of `WhnfRecCicRulesCastBLinked`! -/
theorem whnfRecCicRulesCastBLinked_of_wfStd3CastB_cum {InBound budSub bud env oc lkenv v}
    (hIB : InBoundWf InBound) (htr : TrEnvCastB InBound budSub bud env oc lkenv) :
    ∃ budSubC budC : VBudget,
      (∀ c us, bud.okConst c us → budC.okConst c us) ∧
      (∀ df us, bud.okDefEq df us → budC.okDefEq df us) ∧
      (∀ df us, budSub.okDefEq df us → budSubC.okDefEq df us) ∧
      WFStd3CastB InBound budSubC budC env oc ∧
      DefEqsAppInvCastB InBound budC env oc ∧
      DefEqsConstInvB budC env ∧
      BudQuotSynced budC env ∧
      (TcCastMeta InBound budC env oc lkenv →
       BudEtaSynced budC env →
       NatOpsEnvSoundCastB InBound budC env oc →
       LkEnvRecWf InBound budC env oc lkenv →
       ProjArityOk env lkenv →
       WhnfRecSpineMetaCastB InBound budC env oc lkenv v →
       WhnfRecCicRulesCastBLinked InBound budC env oc lkenv v) := by
  obtain ⟨budSubC, budC, hC, hD, hDs, hwfC, _, _, hApp, hConst, _, hQSync⟩ :=
    wfStd3CastB_to_cum_sync htr.wf_cast
  have htrC : TrEnvCastB InBound budSubC budC env oc lkenv :=
    ⟨hwfC, htr.consts_tr, htr.quot_tr, htr.defns_tr⟩
  exact ⟨budSubC, budC, hC, hD, hDs, hwfC, hApp, hConst, hQSync,
    fun hmE hEtaBud hNatOps hRecWf hProjAr hSpine =>
      whnfRecCicRulesCastBLinked_of_wfStd3CastB hIB htrC hmE hApp hConst hQSync hEtaBud
        hNatOps hRecWf hProjAr hSpine⟩

/-- **Verbatim `WhnfRecCicRulesCastB` Bridge (`whnfRecCicRulesCastB_of_linked`)**:
yields **verbatim** `UnivTcWhnfCastBWpBase.WhnfRecCicRulesCastB` from `WhnfRecCicRulesCastBLinked`
whenever K-target declarations match their inductive name by parameter count (`hKLink`) and no
`structEtaDefEq?` exists in `env` (`hNoEta`) — satisfied unconditionally on `Nat + Eq + Quot`
(see 0-hypothesis witness `nv_natEqQuot_unbounded_whnfRec_bridge_zero_hyp` in
`UnivMetaWhnfRecWitness`)! -/
theorem whnfRecCicRulesCastB_of_linked {InBound bud env oc lkenv v}
    (hL : WhnfRecCicRulesCastBLinked InBound bud env oc lkenv v)
    (hKLink : ∀ {ivVal : LkInductiveVal} {decl : VInductDecl} {df : VDefEq},
      lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) →
      decl.numParams = ivVal.numParams → (∀ d ∈ decl.allDefEqs, env.defeqs d) →
      decl.kDefEq? = some df →
      ∃ it, decl.types = [it] ∧ it.name = lkNameToVName ivVal.toConstantVal.name)
    (hNoEta : ∀ {decl : VInductDecl} {df : VDefEq},
      (∀ d ∈ decl.allDefEqs, env.defeqs d) → decl.structEtaDefEq? = some df → False) :
    WhnfRecCicRulesCastB InBound bud env oc lkenv v where
  natOps := hL.natOps
  rec_idx_lt := hL.rec_idx_lt
  rec_lparams_len_lt := hL.rec_lparams_len_lt
  rec_us_len_eq := hL.rec_us_len_eq
  rec_rule_rhs_reduced := hL.rec_rule_rhs_reduced
  rec_rule_rhs_lc := hL.rec_rule_rhs_lc
  rec_rule_rhs_noProj := hL.rec_rule_rhs_noProj
  rec_major_sort_bound := hL.rec_major_sort_bound
  proj_red_sound := hL.proj_red_sound
  quot_lift_red_sound := hL.quot_lift_red_sound
  quot_ind_red_sound := hL.quot_ind_red_sound
  rec_k_target := hL.rec_k_target
  k_target_rule := fun hFind hNP hAllDF hK =>
    hL.k_target_rule hFind (hKLink hFind hNP hAllDF hK) hNP hAllDF hK
  ind_has_eta := hL.ind_has_eta
  eta_struct_rule := fun _ hAllDF hEta => False.elim (hNoEta hAllDF hEta)
  induct_iota_sound := hL.induct_iota_sound

/-! ## 4. `BetaOneSoundCastB` & `betaSafe` Elimination Package (`SF-D4b` / `TcLowerDeepInvH`) -/

/-- Exact beta-safety postcondition on a WHNF result expression `r'` (verbatim matching
`UnivTcWhnfCastBWpBase.TcCalleeWhnfCoreBetaSafeH`). -/
@[expose] def BetaSafeExpr (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lps : List LkName) (v : Nat → Nat)
    (Δ : VLCtx) (r' : VExpr) : Prop :=
  ∀ doms body' argVs A, r' = VExpr.lams doms body' → doms.length ≤ argVs.length →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (VExpr.apps r' argVs) A →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
      (VExpr.apps r' argVs)
      (VExpr.apps (body'.instList (argVs.take doms.length)) (argVs.drop doms.length)) A

/-- **Zero-hypothesis beta-safety for EVERY non-lambda WHNF result (`betaSafeExpr_of_nonLam`)**! -/
theorem betaSafeExpr_of_nonLam {InBound bud env oc lps v Δ r'}
    (hNonLam : ∀ A b, r' ≠ .lam A b) :
    BetaSafeExpr InBound bud env oc lps v Δ r' := by
  intro doms body' argVs A heq _ hT
  cases doms with
  | nil =>
    have hEq' : r' = body' := heq
    subst hEq'
    simpa [HasTypeCastB, VExpr.lams, VExpr.instList, List.take_zero, List.drop_zero] using hT
  | cons d rs => exact False.elim (hNonLam d (VExpr.lams rs body') heq)

/-- Single-step `BetaOneSoundCastB` implies `BetaSafeExpr` for every expression `r'`. -/
theorem betaSafeExpr_of_betaOne {InBound bud env oc v}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hbeta : BetaOneSoundCastB InBound bud env oc v) {lps Δ r'} :
    BetaSafeExpr InBound bud env oc lps v Δ r' := by
  have go : ∀ (n : Nat) (doms : List VExpr) (r' body' : VExpr) (argVs : List VExpr) (A : VExpr),
      doms.length = n → r' = VExpr.lams doms body' → doms.length ≤ argVs.length →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (VExpr.apps r' argVs) A →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps r' argVs)
        (VExpr.apps (body'.instList (argVs.take doms.length)) (argVs.drop doms.length)) A := by
    intro n; induction n with
    | zero =>
      intro doms r' body' argVs A hlen heq _ hT
      cases doms with
      | cons _ _ => cases hlen
      | nil =>
        have hEq' : r' = body' := heq
        subst hEq'
        simpa [HasTypeCastB, VExpr.lams, VExpr.instList, List.take_zero, List.drop_zero] using hT
    | succ m ih =>
      intro doms r' body' argVs A hlen heq hle hT
      cases doms with
      | nil => cases hlen
      | cons d rs =>
        cases argVs with
        | nil => simp at hle
        | cons a rest =>
          subst heq
          have hStep1 : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
              (VExpr.apps (VExpr.lams (d :: rs) body') (a :: rest))
              (VExpr.apps ((VExpr.lams rs body').inst a 0) rest) A := by
            simp only [VExpr.apps, List.foldl_cons, VExpr.lams, List.foldr_cons] at hT ⊢
            obtain ⟨T1, hApp1⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hT
            exact isDefEqCastB_apps_congr_fn hcl happ hcur (hbeta hApp1) hT
          have hT2 : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
              (VExpr.apps ((VExpr.lams rs body').inst a 0) rest) A := .trans (.symm hStep1) hStep1
          have hInst : (VExpr.lams rs body').inst a 0 =
              VExpr.lams (rs.mapIdx fun i x => x.inst a i) (body'.inst a rs.length) := by
            simpa using vExpr_lams_inst a rs body' 0
          have hStep2 := ih (rs.mapIdx fun i x => x.inst a i) ((VExpr.lams rs body').inst a 0)
            (body'.inst a rs.length) rest A (by simp at hlen ⊢; omega) hInst
            (by simp at hle ⊢; omega) hT2
          have hLenTk : (rest.take rs.length).length = rs.length := by simp at hle ⊢; omega
          simpa [VExpr.instList, List.length_mapIdx, hLenTk] using IsDefEqCastB.trans hStep1 hStep2
  intro doms body' argVs A heq hle hT
  exact go doms.length doms r' body' argVs A rfl heq hle hT

/-- **Exact Equivalence Theorem (`betaOneSoundCastB_iff_all_betaSafeExpr`)**:
universal `BetaSafeExpr` across all `r'` is mathematically EQUIVALENT to `BetaOneSoundCastB`,
proving that any generic black-box adapter `TcCalleeWhnfCoreH → TcCalleeWhnfCoreBetaSafeH`
requires `BetaOneSoundCastB` — whereas working directly in `TcLowerDeepBetaSafeInvH` needs
**ZERO** `BetaOneSoundCastB`! -/
theorem betaOneSoundCastB_iff_all_betaSafeExpr {InBound bud env oc v}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf) :
    BetaOneSoundCastB InBound bud env oc v ↔
      ∀ {lps Δ r'}, BetaSafeExpr InBound bud env oc lps v Δ r' := by
  refine ⟨fun hbeta _ _ _ => betaSafeExpr_of_betaOne hcl happ hcur hbeta, fun hall => ?_⟩
  intro lps Δ A b a T hT
  have h1 := hall (lps := lps) (Δ := Δ) (r' := .lam A b) [A] b [a] T rfl (Nat.le_refl 1) hT
  simpa [VExpr.apps, VExpr.instList] using h1

/-- **Pure CIC `BetaOneSoundCastB` from `lam_inv` + non-vacuous `PiDomTransferCastB`**:
direct 5-line proof without `PiDomEqCastB` (**0** `PiDomEqCastB`!)! -/
theorem betaOneSoundCastB_of_lamInv_piDomTransfer {InBound bud env oc v}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hLamInv : ∀ {U Γ A b T},
      HasTypeCastB InBound bud env oc U v Γ (.lam A b) T →
      ∃ uA B, InBound (uA.eval v) ∧
        HasTypeCastB InBound bud env oc U v Γ A (.sort uA) ∧
        HasTypeCastB InBound bud env oc U v (A :: Γ) b B)
    (hPiTr : PiDomTransferCastB InBound bud env oc v) :
    BetaOneSoundCastB InBound bud env oc v := by
  intro lps Δ A b a T hT
  have h1 := isDefEqCastB_beta_lams_of_lamInv_piDom hcl happ hcur hLamInv hPiTr
    (ds := [A]) (args := [a]) (body := b) rfl hT
  simpa [VExpr.apps, VExpr.lams, VExpr.instList] using h1

/-- **Complete 21-Field Beta-Safe `TcLowerDeepBetaSafeInvH`** (exact counterpart of
`UnivTcFullCicCic2.TcLowerDeepInvH` replacing ONLY Field 7's `whnf_core_app_realizes` with
`SF-D4b`'s `TcCalleeWhnfCoreBetaSafeH`, eliminating `BetaOneSoundCastB` completely!). -/
structure TcLowerDeepBetaSafeInvH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) (okV : List LkName → Prop) (rt pool st tc : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γext : Env) : Prop where
  inferPart :
    TcLowerDeepInferCastBPartH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext
  whnfPart :
    TcLowerDeepWhnfCastBPartH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext

/-- **Zero-`BetaOneSoundCastB` Assembly of All 21/21 Fields (`TcLowerDeepBetaSafeInvH`)**
directly from `TcLowerDeepInferCastBPartH` + `TcCastMeta` + `WhnfRecCicRulesCastB` +
`WhnfCastBLowerExtH`! -/
theorem tcLowerDeepBetaSafeInvH_of_infer_and_whnfCastB
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext}
    (hInfP : TcLowerDeepInferCastBPartH Frame InBound bud env oc lkenv v okV
      rt pool st tc invH Γext)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext) :
    TcLowerDeepBetaSafeInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext :=
  ⟨hInfP, tcLowerDeepWhnfCastBPartH_of_lower hmE hr hl⟩

/-- **Exact Bridge from `TcLowerDeepBetaSafeInvH` + `BetaOneSoundCastB` to Verbatim
`UnivTcFullCicCic2.TcLowerDeepInvH`**! -/
theorem tcLowerDeepInvH_of_betaSafe_and_betaOne
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hBS : TcLowerDeepBetaSafeInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hbeta : BetaOneSoundCastB InBound bud env oc v) :
    TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext where
  infer_const_realizes := hBS.inferPart.infer_const_realizes
  infer_lambda_realizes := hBS.inferPart.infer_lambda_realizes
  infer_pi_realizes := hBS.inferPart.infer_pi_realizes
  infer_app_io_realizes := hBS.inferPart.infer_app_io_realizes
  infer_let_realizes := hBS.inferPart.infer_let_realizes
  infer_proj_realizes := hBS.inferPart.infer_proj_realizes
  inst1_app_sound := hBS.inferPart.inst1_app_sound
  inst1_let_sound := hBS.inferPart.inst1_let_sound
  reduce_proj_core_realizes := hBS.whnfPart.reduce_proj_core_realizes
  reduce_bin_nat_op_realizes := hBS.whnfPart.reduce_bin_nat_op_realizes
  reduce_pow_realizes := hBS.whnfPart.reduce_pow_realizes
  reduce_shiftLeft_realizes := hBS.whnfPart.reduce_shiftLeft_realizes
  reduce_bin_nat_pred_realizes := hBS.whnfPart.reduce_bin_nat_pred_realizes
  reduce_nat_realizes := hBS.whnfPart.reduce_nat_realizes
  whnf_core_app_realizes := fun {_} hext {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _}
      hok hinv hfp he hle hlc hcoh htr hT hWC hWCC hRR hQ =>
    hBS.whnfPart.whnf_core_app_betaSafe_realizes hext hok hinv hfp he hle hlc hcoh htr hT
      (fun {_ _ _ _ _ _ _ _ _ _} h0 hfp0 hx hd0 hT0 hQ0 =>
        hWC h0 hfp0 hx hd0 hT0 fun ok r err H1 m'' hst h1 hres =>
          hQ0 ok r err H1 m'' hst h1 fun hok1 =>
            let ⟨hfr, r', hdr', hde⟩ := hres hok1
            ⟨hfr, r', hdr', hde, betaSafeExpr_of_betaOne hcl happ hcur hbeta⟩)
      hWCC hRR hQ
  quot_rec_realizes := hBS.whnfPart.quot_rec_realizes
  mk_nullary_cnstr_realizes := hBS.whnfPart.mk_nullary_cnstr_realizes
  expand_eta_struct_realizes := hBS.whnfPart.expand_eta_struct_realizes
  to_cnstr_when_K_realizes := hBS.whnfPart.to_cnstr_when_K_sortSafe_realizes
  to_cnstr_when_structure_realizes := hBS.whnfPart.to_cnstr_when_structure_sortSafe_realizes
  induct_rec_realizes := hBS.whnfPart.induct_rec_realizes

/-- **Wave-E3 End-to-End `TcLowerDeepBetaSafeInvH → TcLowerDeepInvH` Discharge** directly from
`WFStd3CastB` + `DefEqsLamInvCastB` + non-vacuous `PiDomTransferCastB` (**0** `PiDomEqCastB`!).
Note: at finite `Sort 0..8` with large-eliminating inductives (`Nat`, `Eq`, etc.), standard
`addInductBudget (InBound := (· ≤ 8))` budgets `elimUnivOfRec = 8`, refuting unrestricted
`DefEqsLamInvCastB` (`obstruct_lamInv_natRec_sort8`); at `Sort 0..8` callers should work directly
in `TcLowerDeepBetaSafeInvH` (**0** `BetaOneSoundCastB`!) or use a headroom-guarded sub-budget
(`uElim ≤ 7`, e.g. `budNat7`) or unbounded `InBound := fun _ => True` (both witnessed with 0
hypotheses in `UnivMetaWhnfRecWitness`)! -/
theorem tcLowerDeepInvH_of_betaSafe_of_wfStd3CastB_piDomTransfer
    {Frame InBound budSub bud env oc lkenv v okV rt pool st tc invH Γext}
    (hwf : WFStd3CastB InBound budSub bud env oc) :
    ∃ budSubC budC : VBudget,
      (∀ c us, bud.okConst c us → budC.okConst c us) ∧
      (∀ df us, bud.okDefEq df us → budC.okDefEq df us) ∧
      (∀ df us, budSub.okDefEq df us → budSubC.okDefEq df us) ∧
      WFStd3CastB InBound budSubC budC env oc ∧
      (DefEqsLamInvCastB InBound budC env oc →
       PiDomTransferCastB InBound budC env oc v →
       TcLowerDeepBetaSafeInvH Frame InBound budC env oc lkenv v okV rt pool st tc invH Γext →
       TcLowerDeepInvH Frame InBound budC env oc lkenv v okV rt pool st tc invH Γext) := by
  obtain ⟨budSubC, budC, hC, hD, hDs, hwfC, _, _, hApp, _, _⟩ := wfStd3CastB_to_cum hwf
  exact ⟨budSubC, budC, hC, hD, hDs, hwfC, fun hLam hPiTr hBS =>
    tcLowerDeepInvH_of_betaSafe_and_betaOne hwfC.closed hApp (@hwfC.curIdx_lt) hBS
      (betaOneSoundCastB_of_lamInv_piDomTransfer hwfC.closed hApp (@hwfC.curIdx_lt)
        (fun hT => isDefEqCastB_lam_inv hwfC.closed hLam (@hwfC.curIdx_lt) hT) hPiTr)⟩

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 BudEtaSynced
#assert_std3 budEtaSynced_top
#assert_std3 ProjArityOk
#assert_std3 projArityOk_of_oneCtor_nonMut_nonRec
#assert_std3 WhnfRecCicRulesCastBLinked
#assert_std3 natOpsDefEqSoundCastB_of_envSound
#assert_std3 rec_us_len_eq_of_trEnvCastB
#assert_std3 rec_rule_rhs_lc_of_recWf
#assert_std3 rec_major_sort_bound_unbounded
#assert_std3 rec_major_sort_bound_of_wf
#assert_std3 proj_red_sound_of_wf
#assert_std3 quot_lift_red_sound_of_wf
#assert_std3 quot_ind_red_sound_of_wf
#assert_std3 rec_k_target_of_recWf
#assert_std3 k_target_rule_linked_of_wf
#assert_std3 ind_has_eta_of_recWf
#assert_std3 eta_struct_rule_linked_of_wf
#assert_std3 induct_iota_sound_of_wf
#assert_std3 whnfRecCicRulesCastBLinked_of_wfStd3CastB
#assert_std3 whnfRecCicRulesCastBLinked_of_wfStd3CastB_cum
#assert_std3 whnfRecCicRulesCastB_of_linked
#assert_std3 BetaSafeExpr
#assert_std3 betaSafeExpr_of_nonLam
#assert_std3 betaSafeExpr_of_betaOne
#assert_std3 betaOneSoundCastB_iff_all_betaSafeExpr
#assert_std3 betaOneSoundCastB_of_lamInv_piDomTransfer
#assert_std3 TcLowerDeepBetaSafeInvH
#assert_std3 tcLowerDeepBetaSafeInvH_of_infer_and_whnfCastB
#assert_std3 tcLowerDeepInvH_of_betaSafe_and_betaOne
#assert_std3 tcLowerDeepInvH_of_betaSafe_of_wfStd3CastB_piDomTransfer

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRec
