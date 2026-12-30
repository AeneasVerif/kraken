/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lctx1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2CacheIns
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyRel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpMeta
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 10: `.letE`-Complete Delta Metatheory & `apply_rev_args`
(`SingleFile/UnivV2Tc4Part2DeltaMeta`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **Full `.letE`-Supporting Delta Metatheory (`V2NonIndGEnvState` + `DefEqsConstInvB`):**
   - `v2Tc4_trExprCastB_det`: `TrExprCastB` determinism under `v2TcLkEnvNonIndBound8` (`0`
   `.proj`!).
   - `v2Tc4_tcInferCastBMeta`: unconditional `TcInferCastBMeta` from `TcCastMeta` +
     `V2NonIndGEnvState` + `DefEqsConstInvB` + `v2TcLkEnvNonIndBound8`.
   - `v2Tc4_trExprCastB_to_trExprS`: converts `TrExprCastB` → `TrExprS` across ALL constructors
     including `.letE` via `v2ni_castB_to_env_isDefEq`!
   - `v2Tc4_delta_const_isDefEqCastB`: full `.letE`-supporting delta unfolding for ANY `defnInfo`
     at ANY well-typed universe instantiation `0..8` via `isDefEqCastB_const_inv` +
     `SfBudAll3DefEqOk.2.1` + `trExprCastB_instantiateLParamsRaw` + `trExprCastB_of_levelEquiv`!
   - `v2Tc4_unfoldAppSpine_isDefEqCastB`: lifts head unfolding across an arbitrary reversed argument
     spine `lkMkAppSpine fn revArgs.reverse` in `IsDefEqCastB`!
   - `v2Tc4_vExprLevelEquiv_isDefEqCastB`: lifts `vExprLevelEquiv e1 e2` directly into
     `IsDefEqCastB` on any well-typed `e1 : T`!
2. **Exact-RC + Exact-Spine `lk_apply_rev_args` (`v2Sem_applyRevArgs_ok`):**
   executes real compiled `lk_apply_rev_args` on `v2TcSemInvB` returning exact
   `lkMkAppSpine fnE ((argEs.take cnt).reverse)`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DeltaMeta

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency
open Spec.TcEnvMetaCastCore Spec.TcEnvMetaCastInv
open UnivHeapDen hiding LkHeapDen
open UnivTcFullCicBase
open UnivTcFullCicSound (isDefEqCastB_levelWF)
open UnivTcCicEnvWpCtors (lkExprMkAppExtSpec)
open UnivTcCicEnvWpMaps (lkApplyRevArgsLiveLoop)
open UnivTcInferCoreWpBase (lkExprInstantiateLParamsRaw)
open UnivV2Tc4Part2PolyRel
open UnivTcInferCastBWpBase (TrExprCastB TrProjCastBInstLSafe trExprCastB_levelsValid
  trExprCastB_instantiateLParamsRaw)
open UnivTcInferCastBWpMeta (TcInferCastBMeta trExprCastB_of_levelEquiv)
open UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp bufA bufF heapReach_mono_root u64VecMem
  array64_frame_rd64)
open UnivTcDefEqDeltaWpBase (liveExprIn_liveObjAtH LkLiveObjAtH liveFootprint_reach)
open UnivTcTotalTermBase (liveExprIn_ne_zero RcReachMs MsStep msStep_refl msStep_trans
  liveExprIn_msStep rcReachMs_step)
open UnivAlgExprWpBase (lkPinBase_empty lkHeapPin_empty)
open UnivMpzBoundLeCoreOps (lkAlgLe_inc)
open UnivMpzBoundLeCtors (lkAlgLe_expr_mk_app)
open UnivMpzBoundLeNats (liveExprIn_to_natsBound liveExprIn_natsBound_mpzOnReach
  lkHeapMpzBoundWfOnReach_rcAdd1)
open UnivMpzBoundLeBase
open UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_totalTerm)
open UnivTcMemSafeLowerBase (sfMs_has_applyRevArgs)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivV2TcTriadCloseInv
open UnivV2Tc4DischargeMeta
open UnivV2Tc4DischargeMetaCr
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lower1
open UnivV2Tc4Part2Lower3
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2DeltaMeta leaked arch imports: {arch.toList}"

private theorem dm_lkExprLC_instLParams (ps : List LkName) (us : List LkLevel) :
    ∀ {e : LkExpr}, lkExprLC e → lkExprLC (e.instantiateLParamsPure ps us) := by
  intro e h
  have haux : ∀ (k : Nat) {x : LkExpr}, x.structLooseBVarRange ≤ k →
      (x.instantiateLParamsPure ps us).structLooseBVarRange ≤ k := by
    intro k x; induction x generalizing k with
    | bvar i => intro hlt; unfold LkExpr.instantiateLParamsPure; split <;> exact hlt
    | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
      intro _; unfold LkExpr.instantiateLParamsPure; split <;> exact Nat.zero_le _
    | app f a ihf iha =>
      intro hlt; unfold LkExpr.instantiateLParamsPure; split
      · exact hlt
      · simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hlt ⊢
        exact ⟨ihf k hlt.1, iha k hlt.2⟩
    | lam _ d b _ ihd ihb | forallE _ d b _ ihd ihb =>
      intro hlt; unfold LkExpr.instantiateLParamsPure; split
      · exact hlt
      · simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hlt ⊢
        exact ⟨ihd k hlt.1, Nat.sub_le_of_le_add (ihb (k + 1) (Nat.le_add_of_sub_le hlt.2))⟩
    | letE _ t val b _ iht ihv ihb =>
      intro hlt; unfold LkExpr.instantiateLParamsPure; split
      · exact hlt
      · simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hlt ⊢
        exact ⟨⟨iht k hlt.1.1, ihv k hlt.1.2⟩,
          Nat.sub_le_of_le_add (ihb (k + 1) (Nat.le_add_of_sub_le hlt.2))⟩
    | mdata _ ch ih | proj _ _ ch ih =>
      intro hlt; unfold LkExpr.instantiateLParamsPure; split
      · exact hlt
      · exact ih k hlt
  exact Nat.le_zero.mp (haux 0 (Nat.le_of_eq h))

private theorem dm_listEquiv_len : ∀ {xs ys : List VLevel},
    VLevel.ListEquiv xs ys → xs.length = ys.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ hr => congrArg Nat.succ (dm_listEquiv_len hr)

public section

/-! ## 1. `.letE`-Complete Delta Metatheory -/

/-- Under `v2TcLkEnvNonIndBound8 lkenv`, `TrExprCastB` is 100% deterministic (`0` `.proj`!). -/
theorem v2Tc4_trExprCastB_det {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} (hLkNi : v2TcLkEnvNonIndBound8 lkenv) :
    ∀ {Δ : VLCtx} {e : LkExpr} {e1 e2 : VExpr},
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ e e1 →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ e e2 →
      e1 = e2 := by
  intro Δ e e1 e2 h1
  induction h1 generalizing e2 with
  | bvar hl1 => intro h2; cases h2 with | bvar hl2 => rw [hl1] at hl2; exact Option.some.inj hl2
  | fvar hl1 => intro h2; cases h2 with | fvar hl2 => rw [hl1] at hl2; exact Option.some.inj hl2
  | sort hl1 =>
    intro h2; cases h2 with | sort hl2 =>
      rw [hl1] at hl2; exact congrArg VExpr.sort (Option.some.inj hl2)
  | const hl1 =>
    intro h2; cases h2 with | const hl2 =>
      rw [hl1] at hl2; exact congrArg (VExpr.const _) (Option.some.inj hl2)
  | app _ _ ihf iha =>
    intro h2; cases h2 with | app hf2 ha2 => rw [ihf hf2, iha ha2]
  | lam _ _ iht ihb =>
    intro h2; cases h2 with | lam ht2 hb2 =>
      have ht := iht ht2; subst ht; rw [ihb hb2]
  | forallE _ _ iht ihb =>
    intro h2; cases h2 with | forallE ht2 hb2 =>
      have ht := iht ht2; subst ht; rw [ihb hb2]
  | letE _ _ _ _ _ _ iht ihv ihb =>
    intro h2; cases h2 with | letE ht2 hv2 _ _ _ hb2 =>
      have ht := iht ht2; have hv := ihv hv2; subst ht; subst hv; exact ihb hb2
  | lit => intro h2; cases h2; rfl
  | mdata _ ih => intro h2; cases h2 with | mdata h2' => exact ih h2'
  | proj _ _ hPr =>
    intro _; obtain ⟨_, _, _, _, _, _, _, _, _, hInd, _⟩ := hPr
    exact False.elim (hLkNi _ _ hInd)

/-- Unconditional `TcInferCastBMeta` from `TcCastMeta` + `V2NonIndGEnvState` + `DefEqsConstInvB` +
`v2TcLkEnvNonIndBound8`! -/
theorem v2Tc4_tcInferCastBMeta {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hSt : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hConst : DefEqsConstInvB bud env)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv) :
    TcInferCastBMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv
      (fun _ _ => False) :=
  { toTcCastMeta := hmE
    const_inv := fun h => isDefEqCastB_const_inv hConst h
    tr_defeq_castB := fun h1 h2 hT =>
      v2Tc4_trExprCastB_det hLkNi h1 h2 ▸ hT
    lam_inv := fun h => isDefEqCastB_lam_inv hSt.1 hSt.2.2.2.1 (fun h0 => False.elim h0) h
    pi_dom_eq := fun hf => False.elim hf }

/-- Convert ANY well-typed `TrExprCastB` (including `.letE`!) into `TrExprS` via
`v2ni_castB_to_env_isDefEq`! -/
theorem v2Tc4_trExprCastB_to_trExprS {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hSt : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) :
    ∀ {Δ : VLCtx} {e : LkExpr} {e' T : VExpr},
      CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ e e' →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e' T →
      TrExprS env lkenv lps Δ e e' := by
  intro Δ e e' T hwf htr hT
  induction htr generalizing T with
  | bvar h => exact .bvar h
  | fvar h => exact .fvar h
  | sort h => exact .sort h
  | const h => exact .const h
  | app _ _ ihf iha =>
    obtain ⟨A, B, hfT, haT⟩ := hmE.metaCast.app_inv hT
    exact .app (ihf hwf hfT) (iha hwf haT)
  | lam _ _ iht ihb =>
    obtain ⟨uA, B, hBuA, hAT, hBT⟩ :=
      isDefEqCastB_lam_inv hSt.1 hSt.2.2.2.1 (fun h0 => False.elim h0) hT
    exact .lam (iht hwf hAT) (ihb (.cons hwf hBuA hAT) hBT)
  | forallE _ _ iht ihb =>
    obtain ⟨uA, hBuA, hAT⟩ := hmE.metaCast.pi_inv hT
    obtain ⟨uB, _, hBT⟩ := hmE.metaCast.pi_inv_cod hT
    exact .forallE (iht hwf hAT) (ihb (.cons hwf hBuA hAT) hBT)
  | letE _ _ _ hTy hVal _ iht ihv ihb =>
    exact .letE (iht hwf hTy) (ihv hwf hVal)
      (v2ni_castB_to_env_isDefEq boundedHierarchy8 hSt hvPos hwf hTy)
      (v2ni_castB_to_env_isDefEq boundedHierarchy8 hSt hvPos hwf hVal)
      (ihb hwf hT)
  | lit => exact .lit
  | mdata _ ih => exact .mdata (ih hwf hT)
  | proj _ _ hPr =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hInd, _⟩ := hPr
    exact False.elim (hLkNi _ _ hInd)

/-- **Full `.letE`-Supporting Delta Unfolding Soundness (`v2Tc4_delta_const_isDefEqCastB`):**
for ANY `defnInfo dv` in `lkenv` whose `dv.value` translates under `TrExprCastB`, unfolds
`(.const nm us)` to `dv.value.instantiateLParamsPure dv.toConstantVal.levelParams us` in
`IsDefEqCastB` at ANY well-typed universe instantiation `0..8` (ZERO `noLetProj` restriction,
ZERO `∀ l ∈ us', l.eval v ≤ 3` restriction)! -/
theorem v2Tc4_delta_const_isDefEqCastB {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {nm : LkName} {us : List LkLevel}
    {us' : List VLevel} {dv : LkDefinitionVal} {vc : VConstant} {val' T : VExpr}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hSt : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hConst : DefEqsConstInvB bud env)
    (hBudDe : SfBudAll3DefEqOk bud env)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hvPos : ∀ i < lps.length, 1 ≤ v i)
    (hwf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx)
    (hfind : lkenv.find? nm = some (.defnInfo dv))
    (hc : env.constants (lkNameToVName nm) = some vc)
    (huv : vc.uvars = dv.toConstantVal.levelParams.length)
    (hdefeq : env.defeqs ⟨vc.uvars, .const (lkNameToVName nm) (VLevel.params vc.uvars),
      val', vc.type⟩)
    (htrVal : ∀ ws, ws.length = vc.uvars →
      bud.okDefEq ⟨vc.uvars, .const (lkNameToVName nm) (VLevel.params vc.uvars), val', vc.type⟩ ws →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv
        dv.toConstantVal.levelParams (fun i => ws.getD i 0) .empty dv.value val')
    (hus : lkLevelsToVLevels lps us = some us')
    (hT : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx (.const (lkNameToVName nm) us') T)
    {rE : LkExpr} (hRel : v2ExprInstRel dv.toConstantVal.levelParams us dv.value rE) :
    ∃ r', lkExprLC rE ∧ tcNoLitProjMData rE = true ∧
      TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ rE ∧
      TrExprS env lkenv lps Δ rE r' ∧
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ rE r' ∧
      IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        Δ.toVCtx (.const (lkNameToVName nm) us') r' T := by
  obtain ⟨ci, hci, hlenV, hokC⟩ := isDefEqCastB_const_inv hConst hT
  have hvcEq : ci = vc := Option.some.inj (hci.symm.trans hc)
  subst hvcEq
  have hokD := hBudDe.2.1 _ _ _ _ _ hdefeq hokC
  have hwfUs : ∀ l ∈ us', l.WF lps.length := (lkLevelsToVLevels_wf hus).2
  have hEx : IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx ((VExpr.const (lkNameToVName nm) (VLevel.params ci.uvars)).instL us')
      (val'.instL us') (ci.type.instL us') :=
    .extra hdefeq hlenV hwfUs hokD
  have hLhsEq : (VExpr.const (lkNameToVName nm) (VLevel.params ci.uvars)).instL us' =
      .const (lkNameToVName nm) us' := by
    simp only [VExpr.instL, VExpr.const.injEq, true_and]
    apply List.ext_getElem (by simp [VLevel.params, hlenV])
    intro i _ hi2
    simp [VLevel.params, VLevel.inst, List.getD, List.getElem?_eq_getElem hi2]
  rw [hLhsEq] at hEx
  have hRawDef : IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx (.const (lkNameToVName nm) us') (val'.instL us') T :=
    .defeq_cast hEx hT
  have hlenUs : us.length = dv.toConstantVal.levelParams.length := by
    have hl := (lkLevelsToVLevels_wf hus).1; omega
  have hTrVal0 := htrVal (us'.map (VLevel.eval v)) (by simp [hlenV]) hokD
  have hProjSafe : TrProjCastBInstLSafe (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      lkenv dv.toConstantVal.levelParams.length lps.length v us' := fun hPr => by
    obtain ⟨_, _, _, _, _, _, _, _, _, hInd, _⟩ := hPr
    exact False.elim (hLkNi _ _ hInd)
  have hTrRaw : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ
      (lkExprInstantiateLParamsRaw dv.value dv.toConstantVal.levelParams us) (val'.instL us') :=
    trExprCastB_instantiateLParamsRaw hlenUs hus hProjSafe hTrVal0
  have hEqv := v2ExprInstRel_levelEquiv_raw hlenUs hus (trExprCastB_levelsValid hTrVal0) hRel
  have hmI := v2Tc4_tcInferCastBMeta hmE hSt hConst hLkNi
  obtain ⟨r', hTrPureC, hDefRawPure⟩ :=
    trExprCastB_of_levelEquiv hmI hEqv hTrRaw (IsDefEqCastB.refl_r hRawDef)
  have hDefFinal : IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx (.const (lkNameToVName nm) us') r' T :=
    .trans hRawDef hDefRawPure
  have hTrPureS :=
    v2Tc4_trExprCastB_to_trExprS hmE hSt hLkNi hvPos hwf hTrPureC (IsDefEqCastB.refl_r hDefFinal)
  have hdvB8 := hLkNi nm (.defnInfo dv) hfind
  have hNoLit : tcNoLitProjMData rE = true :=
    v2ExprInstRel_noLitProjMData (tc_bound8Expr_noLitProjMData hdvB8.2.2.2.1) hRel
  have hLC : lkExprLC rE := (v2ExprInstRel_lkExprLC hRel).trans hdvB8.2.2.2.2
  have hCoh : TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ rE :=
    trExprCohSub_of_noProj (tc_noLitProjMData_noProj hNoLit)
  exact ⟨r', hLC, hNoLit, hCoh, hTrPureS, hTrPureC, hDefFinal⟩

/-- Lift head unfolding across an arbitrary reversed argument spine
`lkMkAppSpine fn revArgs.reverse` directly in `IsDefEqCastB`! -/
theorem v2Tc4_unfoldAppSpine_isDefEqCastB {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {fn0 fn1 : LkExpr}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hHead : ∀ fn0' B, TrExprS env lkenv lps Δ fn0 fn0' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ fn0 fn0' →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        Δ.toVCtx fn0' B →
      ∃ fn1', lkExprLC fn1 ∧ tcNoLitProjMData fn1 = true ∧
        TrExprS env lkenv lps Δ fn1 fn1' ∧
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ fn1 fn1' ∧
        IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx fn0' fn1' B) :
    ∀ (revArgs : List LkExpr) {e' A : VExpr},
      (∀ a ∈ revArgs, lkExprLC a ∧ tcNoLitProjMData a = true) →
      TrExprS env lkenv lps Δ (lkMkAppSpine fn0 revArgs.reverse) e' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ
        (lkMkAppSpine fn0 revArgs.reverse) e' →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        Δ.toVCtx e' A →
      ∃ r', lkExprLC (lkMkAppSpine fn1 revArgs.reverse) ∧
        tcNoLitProjMData (lkMkAppSpine fn1 revArgs.reverse) = true ∧
        TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ
          (lkMkAppSpine fn1 revArgs.reverse) ∧
        TrExprS env lkenv lps Δ (lkMkAppSpine fn1 revArgs.reverse) r' ∧
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ
          (lkMkAppSpine fn1 revArgs.reverse) r' ∧
        IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx e' r' A := by
  intro revArgs; induction revArgs with
  | nil =>
    intro e' A _ htr hcb heT
    obtain ⟨fn1', hlc, hnl, htr1, hcb1, hdeq⟩ := hHead e' A htr hcb heT
    exact ⟨fn1', hlc, hnl, trExprCohSub_of_noProj (tc_noLitProjMData_noProj hnl), htr1, hcb1, hdeq⟩
  | cons a rest ih =>
    intro e' A hargs htr hcb heT
    have hsp : ∀ g, lkMkAppSpine g (a :: rest).reverse = .app (lkMkAppSpine g rest.reverse) a :=
      fun g => by simp [lkMkAppSpine, List.reverse_cons, List.foldl_append]
    rw [hsp fn0] at htr hcb; rw [hsp fn1]
    cases htr with
    | app hf ha =>
      cases hcb with
      | app hcbF hcbA =>
        obtain ⟨Dom, Cod, hfT, haT⟩ := hmE.metaCast.app_inv heT
        obtain ⟨f1', hlcF, hnlF, _, hf1Tr, hf1Cb, hfeq⟩ :=
          ih (fun x hx => hargs x (List.mem_cons_of_mem _ hx)) hf hcbF hfT
        obtain ⟨hlcA, hnlA⟩ := hargs a List.mem_cons_self
        have hnlApp : tcNoLitProjMData (.app (lkMkAppSpine fn1 rest.reverse) a) = true := by
          simp [tcNoLitProjMData, hnlF, hnlA]
        exact ⟨.app f1' _, (lkExprLC_app_iff _ _).mpr ⟨hlcF, hlcA⟩, hnlApp,
          trExprCohSub_of_noProj (tc_noLitProjMData_noProj hnlApp), .app hf1Tr ha,
          .app hf1Cb hcbA, hmE.metaCast.defeq_cast (.appDF hfeq haT) heT⟩

/-- Structural `vExprLevelEquiv` directly implies `IsDefEqCastB` on any well-typed `e1 : T`
(powering `c1` `infer_only` cache Clause A!). -/
theorem v2Tc4_vExprLevelEquiv_isDefEqCastB {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hSt : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hConst : DefEqsConstInvB bud env) :
    ∀ {Δ : VLCtx} {e1 e2 T : VExpr},
      vExprLevelEquiv e1 e2 → e2.LevelWF lps.length →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        Δ.toVCtx e1 T →
      IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        Δ.toVCtx e1 e2 T := by
  intro Δ e1; induction e1 generalizing Δ with
  | bvar i =>
    intro e2 T heq _ hT; cases e2 with
    | bvar j => cases heq; exact hT
    | _ => exact False.elim heq
  | sort u1 =>
    intro e2 T heq hwf2 hT; cases e2 with
    | sort u2 =>
      have hwf1 := (isDefEqCastB_levelWF hT).1
      exact hmE.metaCast.defeq_cast (.sortDF hwf1 hwf2 heq (hmE.sort_inv hT)) hT
    | _ => exact False.elim heq
  | const c1 ls1 =>
    intro e2 T heq hwf2 hT; cases e2 with
    | const c2 ls2 =>
      rcases heq with ⟨rfl, hleq⟩
      obtain ⟨ci, hci, hlen1, hok⟩ := isDefEqCastB_const_inv hConst hT
      have hwf1 := (isDefEqCastB_levelWF hT).1
      exact hmE.metaCast.defeq_cast
        (.constDF hci hlen1 ((dm_listEquiv_len hleq).symm.trans hlen1) hwf1 hwf2 hleq hok) hT
    | _ => exact False.elim heq
  | app f1 a1 ihf iha =>
    intro e2 T heq hwf2 hT; cases e2 with
    | app f2 a2 =>
      obtain ⟨A, B, hfT, haT⟩ := hmE.metaCast.app_inv hT
      exact hmE.metaCast.defeq_cast
        (.appDF (ihf heq.1 hwf2.1 hfT) (iha heq.2 hwf2.2 haT)) hT
    | _ => exact False.elim heq
  | lam A1 b1 ihA ihb =>
    intro e2 T heq hwf2 hT; cases e2 with
    | lam A2 b2 =>
      obtain ⟨uA, B, hBuA, hAT, hBT⟩ :=
        isDefEqCastB_lam_inv hSt.1 hSt.2.2.2.1 (fun h => False.elim h) hT
      exact hmE.metaCast.defeq_cast
        (.lamDF hBuA (ihA heq.1 hwf2.1 hAT) (ihb (Δ := Δ.pushLam none A1) heq.2 hwf2.2 hBT)) hT
    | _ => exact False.elim heq
  | forallE A1 B1 ihA ihB =>
    intro e2 T heq hwf2 hT; cases e2 with
    | forallE A2 B2 =>
      obtain ⟨uA, hBuA, hAT⟩ := hmE.metaCast.pi_inv hT
      obtain ⟨uB, hBuB, hBT⟩ := hmE.metaCast.pi_inv_cod hT
      exact hmE.metaCast.defeq_cast
        (.forallEDF hBuA hBuB (ihA heq.1 hwf2.1 hAT)
          (ihB (Δ := Δ.pushLam none A1) heq.2 hwf2.2 hBT)) hT
    | _ => exact False.elim heq

/-! ## 2. Exact-RC + Exact-Spine `lk_apply_rev_args` on `v2TcSemInvB` -/

private theorem dm_buf_array64 {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R A F data capB ptrs Δ k m}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R (bufA A data capB) (bufF data capB ptrs F) Δ k m)
    (hdNe : data ≠ 0#64) :
    ∃ Rarr, (array64 data ptrs ⋆ Rarr) m := by
  rcases hm with ⟨_, mF, _, _, _, _, _, _, _, _, _, _, _, _, _, hmF, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem, _⟩
  rw [bufF, ite_eq_right hdNe] at hmF
  have h1 := sep_mono (P := Eq mF) (fun _ hx => hx ▸ hmF) (by fperm hmem)
  unfold u64VecMem at h1; exact ⟨_, by fperm h1⟩

private theorem dm_take_succ {α : Type} :
    ∀ (xs : List α) (n : Nat) (h : n < xs.length),
      xs.take (n + 1) = xs.take n ++ [xs[n]'h]
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | x :: xs, n + 1, h => by
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
    exact congrArg (x :: ·) (dm_take_succ xs n (Nat.lt_of_succ_lt_succ h))

private theorem dm_applyRevArgs_loop {ro : RoState} {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt
    dyn H R A F data capB ptrs Δ k fn fnE m} {argEs : List LkExpr} {Q : Post [i64]}
    (hm : v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (rcAdd1 R fn) (bufA A data capB) (bufF data capB ptrs F) Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hd0 : data = 0#64 → ptrs = []) (hplen : ptrs.length ≤ 0x01000000)
    (hfn : LiveExprIn H fn fnE) (hEsLen : argEs.length = ptrs.length)
    (hptrs : ∀ (i : Nat) (hi : i < ptrs.length),
      LiveExprIn H (ptrs[i]'hi) (argEs[i]'(by omega)) ∧ RcReachMs cfg.R_env R H (ptrs[i]'hi)) :
    ∀ (cnt : Nat), cnt ≤ ptrs.length →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
          H' (if r = 0#64 then R else rcAdd1 R r)
          (bufA A data capB) (bufF data capB ptrs F) Δ k m' →
        (r ≠ 0#64 → LiveExprIn H' r (lkMkAppSpine fnE ((argEs.take cnt).reverse))) →
        Q (r, ()) m') →
      lkApplyRevArgsLiveLoop lkExprMkAppExtSpec cfg.rt data cnt fn Q m := by
  intro cnt; induction cnt generalizing H fn fnE m with
  | zero =>
    intro _ hQ
    unfold lkApplyRevArgsLiveLoop
    have hfnNe : fn ≠ 0#64 := liveExprIn_ne_zero hfn
    exact hQ fn H m (msStep_refl cfg.R_env R H)
      (by rw [ite_eq_right hfnNe]; exact hm) fun _ => by simpa [lkMkAppSpine] using hfn
  | succ rem ih =>
    intro hle hQ
    have hdNe : data ≠ 0#64 := fun h => by have hp := hd0 h; subst hp; simp at hle
    obtain ⟨Rarr, hmArr⟩ := dm_buf_array64 hm hdNe
    have hremLt : rem < ptrs.length := by omega
    obtain ⟨Rcell, hcell⟩ := array64_frame_rd64 hmArr rem hremLt
    unfold lkApplyRevArgsLiveLoop
    refine ⟨ptrs[rem]'hremLt, Rcell, hcell, ?_⟩
    obtain ⟨haLive, _⟩ := hptrs rem hremLt
    have hnd0 := v2Sem_to_noDangling hm
    refine v2Sem_algLe_consume (R_out := R) (fun q => by unfold rcAdd1; omega) hm
      (fun hle h => extMono hle h) (fun h => extFramed h)
      fun H_sub H_real ext R_loc F_rest hH hSub hFr hSt hmTZ hRep => ?_
    let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
    have hfnR := liveExprIn_mono (lkHeapStrictSub_le hSub) (liveExprIn_mask_iff.mp (hH ▸ hfn))
    have haR := liveExprIn_mono (lkHeapStrictSub_le hSub) (liveExprIn_mask_iff.mp (hH ▸ haLive))
    have hLive0 : ∀ q, rcSupp R_tot0 q → LkLiveObjAtH H_real q := fun q hq =>
      hSt.2.2.2.2.2.2.2 q (by
        unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
        unfold rcFull at hq ⊢; simp only [rcAdd1]; omega)
    have hIncEq : rcAdd1 (fun p => R_loc p + rcFull cfg.R_env (rcAdd1 R fn) p)
        (ptrs[rem]'hremLt) =
        rcAdd1 (rcAdd1 R_tot0 fn) (ptrs[rem]'hremLt) := by
      funext p; simp only [R_tot0, rcAdd1, rcFull]; omega
    have hfnNb := liveExprIn_to_natsBound hSub.2.1 (liveExprIn_mask_iff.mp (hH ▸ hfn))
    have haNb := liveExprIn_to_natsBound hSub.2.1 (liveExprIn_mask_iff.mp (hH ▸ haLive))
    have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot0) := by
      have hBi := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
      exact ⟨hBi.1, fun p o a s d ls c hr hp hpay => hBi.2 p o a s d ls c
        (heapReach_mono_root (fun q hq => by
          unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
          unfold rcFull at hq ⊢; simp only [rcAdd1]; omega) p hr) hp hpay⟩
    refine lkAlgLe_inc hSt (liveExprIn_liveObjAtH haR) hmTZ fun m1 hle1 hSt1 hm1 => ?_
    refine lkAlgLe_expr_mk_app (X := fun _ _ _ _ => False) hFr lkPinBase_empty
      (lkHeapPin_empty (H_real.incAtN (ptrs[rem]'hremLt) 1)) (fun _ => Nat.zero_le _)
      (hIncEq ▸ hSt1) (liveExprIn_mono hle1 hfnR) (liveExprIn_mono hle1 haR) hm1
      fun nxt H2 m2 _ hle2 _ hSt2 hm2 hres => ?_
    have hle12 : LkHeapLeOn (HeapReach H_real (rcSupp R_tot0)) H_real H2 := by
      have hfp := liveFootprint_reach hSt.2.1 hLive0
      have hsub := heapReach_mono_leOn_sub hfp.1 hle1.to_on
        (fun _ hq => TwoZoneReach.root hq)
      exact hle1.to_on.trans (hle2.anti hsub)
    have hBbase : LkHeapMpzBoundWfOnReach H2 (rcSupp R_tot0) :=
      lkHeapMpzBoundWfOnReach_of_leOn hSt2.1 hSt.2.1 hLive0 hB0 (fun _ h => h) hle12 hSt2.2.2.2.2.1
    dsimp only
    by_cases h0 : nxt = 0#64
    · rw [ite_eq_left h0]
      obtain ⟨H2_sub, hst, _, hm'⟩ := hRep 0#64 H2 m2 hle12
        (by rw [ite_eq_left rfl]; rw [ite_eq_left h0] at hSt2; exact hSt2)
        (by rw [ite_eq_left rfl]; exact hBbase) hm2
      exact hQ 0#64 (lkHeapMaskTwoZone H2_sub) m2 hst (hm' (by ext k; simp)) fun h => absurd rfl h
    · rw [ite_eq_right h0]
      obtain ⟨_, hnxtR⟩ := hres h0
      have hB2 : LkHeapMpzBoundWfOnReach H2 (rcSupp (if nxt =
        0#64 then R_tot0 else rcAdd1 R_tot0 nxt)) := by
        rw [ite_eq_right h0]
        exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
          (liveExprIn_natsBound_mpzOnReach hSt2.1 hSt2.2.2.2.2.1 hnxtR
            (hSt2.2.2.1 _ _ hnxtR).2 ⟨hfnNb, haNb⟩)
      obtain ⟨H2_sub, hst, hSub2, hm'⟩ := hRep nxt H2 m2 hle12 hSt2 hB2 hm2
      rw [ite_eq_right h0] at hm' hSub2
      have hLiveR0 : ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H q := fun q hq => by
        have hqR := hLive0 q (by unfold rcSupp at hq ⊢; dsimp only [R_tot0]; omega)
        rw [hH]; apply lkLiveObjAtH_mask_iff.mpr
        rcases hqR with rfl | hsc | ⟨o, ho⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsc)
        · exact Or.inr (Or.inr ⟨o, hSub.2.2.2 q o (TwoZoneReach.root (by
            unfold rcSupp at hq ⊢; unfold rcFull at hq ⊢; unfold rcAdd1; dsimp only at hq ⊢
            split <;> omega)) ho⟩)
      have hnxtSub : LiveExprIn (lkHeapMaskTwoZone H2_sub) nxt
          (.app fnE (argEs[rem]'(by omega))) := by
        have hLeTo2 : LkHeapLeOn (HeapReach H2 (rcSupp (rcAdd1 R_tot0 nxt))) H2 H2_sub :=
          fun p o hr hp => ⟨o, hSub2.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩
        exact liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLeTo2 (heapClosed_reach _ _)
          (TwoZoneReach.root (by unfold rcSupp rcAdd1; simp)) hnxtR)
      have hptrs2 : ∀ (i : Nat) (hi : i < ptrs.length),
          LiveExprIn (lkHeapMaskTwoZone H2_sub) (ptrs[i]'hi) (argEs[i]'(by omega)) ∧
          RcReachMs cfg.R_env R (lkHeapMaskTwoZone H2_sub) (ptrs[i]'hi) := fun i hi =>
        let ⟨hli, hri⟩ := hptrs i hi
        ⟨liveExprIn_msStep hst hri hli, rcReachMs_step hnd0 hLiveR0 hst hri⟩
      have hSpineStep :
          lkMkAppSpine (.app fnE (argEs[rem]'(by omega))) ((argEs.take rem).reverse) =
          lkMkAppSpine fnE ((argEs.take (rem + 1)).reverse) := by
        rw [dm_take_succ argEs rem (by omega), List.reverse_append, List.reverse_singleton,
          List.singleton_append]
        rfl
      refine ih (hm' (by ext k; simp)) hnxtSub hptrs2 (by omega)
        fun r H3 m3 hst3 hm3 hr3 =>
          hQ r H3 m3 (msStep_trans hnd0 hLiveR0 hst hst3) hm3 fun hr0 => hSpineStep ▸ hr3 hr0

/-- Exact-RC + exact-spine `lk_apply_rev_args` on `v2TcSemInvB` (`sfMpzBoundLeCompiledEnv Ψ`)! -/
theorem v2Sem_applyRevArgs_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F data capB ptrs Δ k fn fnE cnt m} {argEs : List LkExpr} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (rcAdd1 R fn) (bufA A data capB) (bufF data capB ptrs F) Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hd0 : data = 0#64 → ptrs = []) (hplen : ptrs.length ≤ 0x01000000)
    (hfn : LiveExprIn H fn fnE) (hEsLen : argEs.length = ptrs.length)
    (hptrs : ∀ (i : Nat) (hi : i < ptrs.length),
      LiveExprIn H (ptrs[i]'hi) (argEs[i]'(by omega)) ∧ RcReachMs cfg.R_env R H (ptrs[i]'hi))
    (hcnt : cnt.toNat ≤ ptrs.length)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
          H' (if r = 0#64 then R else rcAdd1 R r)
          (bufA A data capB) (bufF data capB ptrs F) Δ k m') →
      (r ≠ 0#64 → LiveExprIn H' r (lkMkAppSpine fnE ((argEs.take cnt.toNat).reverse))) →
      Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_apply_rev_args" [i64, i64, i64, i64] [i64]
      (cfg.rt, fn, data, cnt, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_totalTerm (sfMs_has_applyRevArgs Ψ)
  exact ⟨by omega, dm_applyRevArgs_loop (ro := ro) (v2Sem_drop_ro hm)
    (fun hle h => extMono hle h) (fun h => extFramed h) hd0 hplen hfn hEsLen hptrs cnt.toNat
    hcnt fun r H' m' hst hm' hr =>
      hQ r H' m' hst (fun hD' => v2Sem_add_ro hm' hD') hr⟩

end

#assert_std3 v2Tc4_trExprCastB_det
#assert_std3 v2Tc4_tcInferCastBMeta
#assert_std3 v2Tc4_trExprCastB_to_trExprS
#assert_std3 v2Tc4_delta_const_isDefEqCastB
#assert_std3 v2Tc4_unfoldAppSpine_isDefEqCastB
#assert_std3 v2Tc4_vExprLevelEquiv_isDefEqCastB
#assert_std3 v2Sem_applyRevArgs_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DeltaMeta
