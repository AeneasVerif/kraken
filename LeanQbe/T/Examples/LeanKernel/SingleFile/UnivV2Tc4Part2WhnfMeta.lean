/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Core
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 17c: Pure WHNF Meta Helpers & Store-Backed `whnf_fvar`
(`SingleFile/UnivV2Tc4Part2WhnfMeta`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **Structural Closure Helpers**: `v2Tc4_noFVar_of_trExprS_empty`,
   `v2Tc4_noLitProjMData_mkAppSpine_iff`, `v2Tc4_noFVar_mkAppSpine_iff`,
   `v2Tc4_noLitProjMData_instPure`, `v2Tc4_noFVar_instPure`.
2. **Multi-Lambda β-Reduction & Spine Rebuild on `v2SemWhnfRel`**:
   - `v2Tc4_trExprS_instList_false`: exact `LkExpr.instantiatePure 0 argEs.reverse false` ↔
     `VExpr.instList argVs` translation across `tcNoLitProjMData` (including `.letE`!).
   - `v2Tc4_whnfApp_rebuild_rel`: `v2SemWhnfRel` congruence along `lkMkAppSpine`.
   - `v2Tc4_whnfApp_beta_rel`: multi-lambda β-reduction soundness on `v2SemWhnfRel` directly from
     unconditional `v2ni_betaOneSound`!
3. **Store-Backed `lk_lctx_whnf_fvar` (`v2Sem_lctxWhnfFvar_store_ok`)**: exact-RC
`lk_lctx_whnf_fvar`
   returning `v2SemWhnfRel ... (.fvar id) valE` directly via `v2LiveVLCtxMatchesStore` +
   `v2TcFVarStoreWf`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2WhnfMeta

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open Runtime.LeanObj Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Name Core.Expr Core.ProofsTwoZone
open Env.Spec
open TypeChecker.Spec TypeChecker.LocalCtxProofs TypeChecker.EngineProofs
open TypeChecker.EngineWpState TypeChecker.EngineWpState2
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open UnivHeapDen hiding LkHeapDen
open UnivTcFullCicBase (lkExprLC TcCastMeta)
open UnivTcInferCastBWpBase (TrExprCastB)
open UnivTcCicEnvWpBase (liveCtor_sep liveCtor_field_cell64 liveNameIn_to_lkNameMemAt
  lkNameMemAt_det_of_wf lkNatPairCompat_of_liveHeapInv lkLctxWhnfFvarSpec lkLctxGetLetValueSpec)
open UnivTcCicEnvWpState (liveExpr_ptr_props)
open UnivTcCicUnifiedWpBase (LiveVLCtxChainWfCastB)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivMpzBoundLeBase (msTcFixedMem lkHeapStrictSub_wf lkHeapStrictSub_le lkHeapUnionReach
  lkHeapUnionReach_strictSub lkHeapUnionReach_ext LkHeapMpzBoundWfOnReach)
open UnivMpzBoundLeReach (lkHeapMaskTwoZone liveExprIn_mask_iff liveNameIn_mask_iff
  lkTwoZoneCtor_mask_iff lkHeapExt_mask)
open UnivTcTotalTermEnv (msLocRc)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivMpzBoundLeCoreOps (lkAlgLe_inc)
open UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp trExprS_mkAppSpine_inv trExprS_mkAppSpine
  trExprS_mkAppSpine_drop)
open UnivTcWhnfCastBWpBase (lkExprLC_mkAppSpine hasTypeCastB_apps_head isDefEqCastB_apps_head)
open UnivTcDefEqDeltaWpBase (LkHeapExt liveExprIn_liveObjAtH LkLiveObjAtH)
open UnivTcTotalTermBase (liveExprIn_ne_zero)
open UnivTcInferCoreWpBase2 (lkExpr_instantiatePure_nil lkExpr_instantiatePure_bvr_le)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivV2TcTriadCloseInv (lkExprNoFVar lkExprNoMData v2TcLkEnvNonIndBound8
  v2TcEnvNoKernelHookShadow)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData)
open UnivV2Tc4DischargeMetaCr (V2NonIndGEnvState v2ni_betaOneSound v2ni_get_model
  v2ni_ctxWfCastB_to_ctxWfB v2ni_castB_to_topB v2ni_isDefEqB_gTypeEq_inv v2ni_piDomTransfer
  v2ni_castB_to_env_isDefEq)
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lower1
open UnivV2Tc4Part2Lctx1
open UnivV2Tc4Part2Core
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2WhnfMeta leaked arch imports: {arch.toList}"

/-! ## 1. Structural Closure Helpers -/

private theorem noFVar_of_trExprS_anon {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} :
    ∀ {Δ : VLCtx} {eE : LkExpr} {e' : VExpr},
      TrExprS env lkenv lps Δ eE e' →
      (∀ p ∈ Δ.entries, p.1 = none) →
      lkExprNoFVar eE = true := by
  intro Δ eE e' htr
  induction htr with
  | bvar _ | sort _ | const _ | lit => intro _; rfl
  | fvar hlu =>
    intro hall
    have hNone : ∀ es, (∀ p ∈ es, p.1 = none) → ∀ id, vLCtxLookupFVar es id = none := by
      intro es; induction es with
      | nil => intro _ _; rfl
      | cons hd tl ih =>
        intro h id
        have h1 : hd.1 = none := h hd List.mem_cons_self
        rcases hd with ⟨nm, d⟩; dsimp only at h1; subst h1
        cases d <;> simp [vLCtxLookupFVar, ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) id]
    simp only [VLCtx.lookupFVar, hNone _ hall] at hlu; cases hlu
  | app _ _ ih1 ih2 =>
    intro hall; simp only [lkExprNoFVar, ih1 hall, ih2 hall, Bool.and_self]
  | @lam Δ0 _ _ _ _ ty' _ _ _ ih1 ih2 | @forallE Δ0 _ _ _ _ ty' _ _ _ ih1 ih2 =>
    intro hall
    have hall' : ∀ p ∈ ((none, VLocalDecl.vlam ty') :: Δ0.entries), p.1 = none := fun p hp =>
      (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hall p)
    simp only [lkExprNoFVar, ih1 hall, ih2 hall', Bool.and_self]
  | @letE Δ0 _ _ _ _ _ ty' val' _ _ _ _ _ _ _ ih1 ih2 ih3 =>
    intro hall
    have hall' : ∀ p ∈ ((none, VLocalDecl.vlet ty' val') :: Δ0.entries), p.1 = none := fun p hp =>
      (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hall p)
    simp only [lkExprNoFVar, ih1 hall, ih2 hall, ih3 hall', Bool.and_self]
  | mdata _ ih | proj _ _ _ ih => intro hall; exact ih hall

private theorem noLitProjMData_liftB :
    ∀ (e : LkExpr) (c d : Nat), tcNoLitProjMData e = true →
      tcNoLitProjMData (e.liftLooseBVarsPure c d) = true
  | .bvar _, _, d, _ => by
    by_cases hd0 : d = 0
    · simp [LkExpr.liftLooseBVarsPure, hd0, tcNoLitProjMData]
    · simp only [LkExpr.liftLooseBVarsPure, hd0, ↓reduceIte]; split <;> rfl
  | .fvar _, _, _, h | .mvar _, _, _, h | .sort _, _, _, h | .const _ _, _, _, h
  | .lit _, _, _, h => by unfold LkExpr.liftLooseBVarsPure; split <;> exact h
  | .app f a, c, d, h => by
    simp only [tcNoLitProjMData, Bool.and_eq_true] at h
    unfold LkExpr.liftLooseBVarsPure; split
    · simp [tcNoLitProjMData, h]
    · simp [tcNoLitProjMData, noLitProjMData_liftB f c d h.1, noLitProjMData_liftB a c d h.2]
  | .lam _ ty b _, c, d, h | .forallE _ ty b _, c, d, h => by
    simp only [tcNoLitProjMData, Bool.and_eq_true] at h
    unfold LkExpr.liftLooseBVarsPure; split
    · simp [tcNoLitProjMData, h]
    · simp [tcNoLitProjMData, noLitProjMData_liftB ty c d h.1,
        noLitProjMData_liftB b (c + 1) d h.2]
  | .letE _ ty v b _, c, d, h => by
    simp only [tcNoLitProjMData, Bool.and_eq_true] at h
    unfold LkExpr.liftLooseBVarsPure; split
    · simp [tcNoLitProjMData, h]
    · simp [tcNoLitProjMData, noLitProjMData_liftB ty c d h.1.1,
        noLitProjMData_liftB v c d h.1.2, noLitProjMData_liftB b (c + 1) d h.2]
  | .mdata _ _, _, _, h | .proj _ _ _, _, _, h => by simp [tcNoLitProjMData] at h

private theorem noFVar_liftB :
    ∀ (e : LkExpr) (c d : Nat), lkExprNoFVar e = true →
      lkExprNoFVar (e.liftLooseBVarsPure c d) = true
  | .bvar _, _, d, _ => by
    by_cases hd0 : d = 0
    · simp [LkExpr.liftLooseBVarsPure, hd0, lkExprNoFVar]
    · simp only [LkExpr.liftLooseBVarsPure, hd0, ↓reduceIte]; split <;> rfl
  | .fvar _, _, _, h | .mvar _, _, _, h | .sort _, _, _, h | .const _ _, _, _, h
  | .lit _, _, _, h => by unfold LkExpr.liftLooseBVarsPure; split <;> exact h
  | .app f a, c, d, h => by
    simp only [lkExprNoFVar, Bool.and_eq_true] at h
    unfold LkExpr.liftLooseBVarsPure; split
    · simp [lkExprNoFVar, h]
    · simp [lkExprNoFVar, noFVar_liftB f c d h.1, noFVar_liftB a c d h.2]
  | .lam _ ty b _, c, d, h | .forallE _ ty b _, c, d, h => by
    simp only [lkExprNoFVar, Bool.and_eq_true] at h
    unfold LkExpr.liftLooseBVarsPure; split
    · simp [lkExprNoFVar, h]
    · simp [lkExprNoFVar, noFVar_liftB ty c d h.1, noFVar_liftB b (c + 1) d h.2]
  | .letE _ ty v b _, c, d, h => by
    simp only [lkExprNoFVar, Bool.and_eq_true] at h
    unfold LkExpr.liftLooseBVarsPure; split
    · simp [lkExprNoFVar, h]
    · simp [lkExprNoFVar, noFVar_liftB ty c d h.1.1, noFVar_liftB v c d h.1.2,
        noFVar_liftB b (c + 1) d h.2]
  | .mdata _ ch, c, d, h | .proj _ _ ch, c, d, h => by
    simp only [lkExprNoFVar] at h
    unfold LkExpr.liftLooseBVarsPure; split
    · exact h
    · exact noFVar_liftB ch c d h

public section

/-- Any `LkExpr` translating in `.empty` is automatically fvar-free (`lkExprNoFVar eE = true`). -/
theorem v2Tc4_noFVar_of_trExprS_empty {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {eE : LkExpr} {e' : VExpr} (htr : TrExprS env lkenv lps .empty eE e') :
    lkExprNoFVar eE = true :=
  noFVar_of_trExprS_anon htr fun _ h => nomatch h

theorem v2Tc4_noLitProjMData_mkAppSpine_iff :
    ∀ (f : LkExpr) (args : List LkExpr),
      tcNoLitProjMData (lkMkAppSpine f args) = true ↔
        tcNoLitProjMData f = true ∧ ∀ a ∈ args, tcNoLitProjMData a = true
  | f, [] => by simp [lkMkAppSpine]
  | f, a :: rest => by
    rw [show lkMkAppSpine f (a :: rest) = lkMkAppSpine (.app f a) rest from rfl,
      v2Tc4_noLitProjMData_mkAppSpine_iff (.app f a) rest]
    simp only [tcNoLitProjMData, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

theorem v2Tc4_noFVar_mkAppSpine_iff :
    ∀ (f : LkExpr) (args : List LkExpr),
      lkExprNoFVar (lkMkAppSpine f args) = true ↔
        lkExprNoFVar f = true ∧ ∀ a ∈ args, lkExprNoFVar a = true
  | f, [] => by simp [lkMkAppSpine]
  | f, a :: rest => by
    rw [show lkMkAppSpine f (a :: rest) = lkMkAppSpine (.app f a) rest from rfl,
      v2Tc4_noFVar_mkAppSpine_iff (.app f a) rest]
    simp only [lkExprNoFVar, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

theorem v2Tc4_noLitProjMData_instPure (subst : List LkExpr) (rev : Bool)
    (hs : ∀ a ∈ subst, tcNoLitProjMData a = true) :
    ∀ (e : LkExpr) (off : Nat), tcNoLitProjMData e = true →
      tcNoLitProjMData (e.instantiatePure off subst rev) = true := by
  intro e; induction e with
  | bvar i =>
    intro off _
    unfold LkExpr.instantiatePure
    by_cases hem : subst.isEmpty = true
    · rw [ite_eq_left hem]; rfl
    · rw [ite_eq_right hem]
      by_cases h1 : i < off
      · simp [h1, tcNoLitProjMData]
      · simp only [h1, ↓reduceIte]
        by_cases hrel : i - off < subst.length
        · simp only [hrel, ↓reduceIte]
          have hidxLt : (if rev then subst.length - 1 - (i - off) else i - off) < subst.length := by
            cases rev <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
          have hget : subst.getD (if rev then subst.length - 1 - (i - off) else i - off) (.bvar 0) =
              subst[if rev then subst.length - 1 - (i - off) else i - off]'hidxLt := by
            simp [List.getD, List.getElem?_eq_getElem hidxLt]
          have hmem := hs _ (List.getElem_mem hidxLt)
          rw [hget]
          by_cases ho0 : off = 0
          · subst ho0; simpa using hmem
          · simp [ho0, noLitProjMData_liftB _ 0 off hmem]
        · simp [hrel, tcNoLitProjMData]
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro off h; unfold LkExpr.instantiatePure; split <;> exact h
  | app f a ihf iha =>
    intro off h
    simp only [tcNoLitProjMData, Bool.and_eq_true] at h
    unfold LkExpr.instantiatePure; split
    · simp [tcNoLitProjMData, h]
    · simp [tcNoLitProjMData, ihf off h.1, iha off h.2]
  | lam _ ty b _ iht ihb | forallE _ ty b _ iht ihb =>
    intro off h
    simp only [tcNoLitProjMData, Bool.and_eq_true] at h
    unfold LkExpr.instantiatePure; split
    · simp [tcNoLitProjMData, h]
    · simp [tcNoLitProjMData, iht off h.1, ihb (off + 1) h.2]
  | letE _ ty v b _ iht ihv ihb =>
    intro off h
    simp only [tcNoLitProjMData, Bool.and_eq_true] at h
    unfold LkExpr.instantiatePure; split
    · simp [tcNoLitProjMData, h]
    · simp [tcNoLitProjMData, iht off h.1.1, ihv off h.1.2, ihb (off + 1) h.2]
  | mdata _ _ _ | proj _ _ _ _ => intro _ h; simp [tcNoLitProjMData] at h

theorem v2Tc4_noFVar_instPure (subst : List LkExpr) (rev : Bool)
    (hs : ∀ a ∈ subst, lkExprNoFVar a = true) :
    ∀ (e : LkExpr) (off : Nat), lkExprNoFVar e = true →
      lkExprNoFVar (e.instantiatePure off subst rev) = true := by
  intro e; induction e with
  | bvar i =>
    intro off _
    unfold LkExpr.instantiatePure
    by_cases hem : subst.isEmpty = true
    · rw [ite_eq_left hem]; rfl
    · rw [ite_eq_right hem]
      by_cases h1 : i < off
      · simp [h1, lkExprNoFVar]
      · simp only [h1, ↓reduceIte]
        by_cases hrel : i - off < subst.length
        · simp only [hrel, ↓reduceIte]
          have hidxLt : (if rev then subst.length - 1 - (i - off) else i - off) < subst.length := by
            cases rev <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
          have hget : subst.getD (if rev then subst.length - 1 - (i - off) else i - off) (.bvar 0) =
              subst[if rev then subst.length - 1 - (i - off) else i - off]'hidxLt := by
            simp [List.getD, List.getElem?_eq_getElem hidxLt]
          have hmem := hs _ (List.getElem_mem hidxLt)
          rw [hget]
          by_cases ho0 : off = 0
          · subst ho0; simpa using hmem
          · simp [ho0, noFVar_liftB _ 0 off hmem]
        · simp [hrel, lkExprNoFVar]
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro off h; unfold LkExpr.instantiatePure; split <;> exact h
  | app f a ihf iha =>
    intro off h
    simp only [lkExprNoFVar, Bool.and_eq_true] at h
    unfold LkExpr.instantiatePure; split
    · simp [lkExprNoFVar, h]
    · simp [lkExprNoFVar, ihf off h.1, iha off h.2]
  | lam _ ty b _ iht ihb | forallE _ ty b _ iht ihb =>
    intro off h
    simp only [lkExprNoFVar, Bool.and_eq_true] at h
    unfold LkExpr.instantiatePure; split
    · simp [lkExprNoFVar, h]
    · simp [lkExprNoFVar, iht off h.1, ihb (off + 1) h.2]
  | letE _ ty v b _ iht ihv ihb =>
    intro off h
    simp only [lkExprNoFVar, Bool.and_eq_true] at h
    unfold LkExpr.instantiatePure; split
    · simp [lkExprNoFVar, h]
    · simp [lkExprNoFVar, iht off h.1.1, ihv off h.1.2, ihb (off + 1) h.2]
  | mdata _ ch ih | proj _ _ ch ih =>
    intro off h; simp only [lkExprNoFVar] at h
    unfold LkExpr.instantiatePure; split
    · exact h
    · exact ih off h

end

/-! ## 2. Multi-Lambda β-Reduction & Spine Rebuild on `v2SemWhnfRel` -/

private theorem liftB_of_bvr_le :
    ∀ (e : LkExpr) (c d : Nat), e.structLooseBVarRange ≤ c → e.liftLooseBVarsPure c d = e
  | .bvar i, c, d, h => by
    simp only [LkExpr.structLooseBVarRange] at h
    unfold LkExpr.liftLooseBVarsPure; split
    · rfl
    · simp [show ¬ (c ≤ i) by omega]
  | .fvar _, _, _, _ | .mvar _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _
  | .lit _, _, _, _ => by unfold LkExpr.liftLooseBVarsPure; split <;> rfl
  | .app f a, c, d, h => by
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at h
    unfold LkExpr.liftLooseBVarsPure; split
    · rfl
    · simp [liftB_of_bvr_le f c d h.1, liftB_of_bvr_le a c d h.2]
  | .lam _ ty b _, c, d, h | .forallE _ ty b _, c, d, h => by
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at h
    unfold LkExpr.liftLooseBVarsPure; split
    · rfl
    · simp [liftB_of_bvr_le ty c d h.1, liftB_of_bvr_le b (c + 1) d (by omega)]
  | .letE _ ty v b _, c, d, h => by
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at h
    unfold LkExpr.liftLooseBVarsPure; split
    · rfl
    · simp [liftB_of_bvr_le ty c d h.1.1, liftB_of_bvr_le v c d h.1.2,
        liftB_of_bvr_le b (c + 1) d (by omega)]
  | .mdata _ ch, c, d, h | .proj _ _ ch, c, d, h => by
    simp only [LkExpr.structLooseBVarRange] at h
    unfold LkExpr.liftLooseBVarsPure; split
    · rfl
    · simp [liftB_of_bvr_le ch c d h]

private theorem instP_of_bvr_le (s : List LkExpr) (rev : Bool) :
    ∀ (e : LkExpr) (off : Nat), e.structLooseBVarRange ≤ off → e.instantiatePure off s rev = e
  | .bvar i, off, h => by
    simp only [LkExpr.structLooseBVarRange] at h
    unfold LkExpr.instantiatePure; split
    · rfl
    · simp [show i < off by omega]
  | .fvar _, _, _ | .mvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => by
    unfold LkExpr.instantiatePure; split <;> rfl
  | .app f a, off, h => by
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at h
    unfold LkExpr.instantiatePure; split
    · rfl
    · simp [instP_of_bvr_le s rev f off h.1, instP_of_bvr_le s rev a off h.2]
  | .lam _ ty b _, off, h | .forallE _ ty b _, off, h => by
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at h
    unfold LkExpr.instantiatePure; split
    · rfl
    · simp [instP_of_bvr_le s rev ty off h.1, instP_of_bvr_le s rev b (off + 1) (by omega)]
  | .letE _ ty v b _, off, h => by
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at h
    unfold LkExpr.instantiatePure; split
    · rfl
    · simp [instP_of_bvr_le s rev ty off h.1.1, instP_of_bvr_le s rev v off h.1.2,
        instP_of_bvr_le s rev b (off + 1) (by omega)]
  | .mdata _ ch, off, h | .proj _ _ ch, off, h => by
    simp only [LkExpr.structLooseBVarRange] at h
    unfold LkExpr.instantiatePure; split
    · rfl
    · simp [instP_of_bvr_le s rev ch off h]

private theorem instP_false_snoc (s : List LkExpr) (a : LkExpr) (haLC : lkExprLC a) :
    ∀ (e : LkExpr) (off : Nat),
      (e.instantiatePure (off + s.length) [a] false).instantiatePure off s false =
        e.instantiatePure off (s ++ [a]) false := by
  intro e; induction e with
  | bvar i =>
    intro off
    by_cases hs : s.isEmpty = true
    · have hsNil : s = [] := List.isEmpty_iff.mp hs
      subst hsNil; simp [lkExpr_instantiatePure_nil]
    · have hne : (s ++ [a]).isEmpty = false := by simp
      simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        hne, List.length_singleton, List.length_append]
      by_cases h1 : i < off
      · simp [h1, show i < off + s.length by omega, LkExpr.instantiatePure, hs]
      · by_cases h2 : i < off + s.length
        · have hrel : i - off < s.length := by omega
          have hrel2 : i - off < s.length + 1 := by omega
          simp [h1, h2, hrel, hrel2, LkExpr.instantiatePure, hs, List.getD]
        · by_cases h3 : i = off + s.length
          · subst h3
            have hidx : off + s.length - off = s.length := by omega
            have hL1 : a.liftLooseBVarsPure 0 (off + s.length) = a :=
              liftB_of_bvr_le a 0 (off + s.length) (by rw [haLC]; omega)
            have hL2 : a.liftLooseBVarsPure 0 off = a :=
              liftB_of_bvr_le a 0 off (by rw [haLC]; omega)
            have hInstA : a.instantiatePure off s false = a :=
              instP_of_bvr_le s false a off (by rw [haLC]; omega)
            simp [h1, h2, hidx, List.getD, hL1, hL2, hInstA]
          · have hgt : off + s.length < i := by omega
            have hnsub : ¬ (i - (off + s.length) < 1) := by omega
            have hnsub2 : ¬ (i - off < s.length + 1) := by omega
            have hn1 : ¬ (i - 1 < off) := by omega
            have hn2 : ¬ (i - 1 - off < s.length) := by omega
            have heq : i - 1 - s.length = i - (s.length + 1) := by omega
            simp [h1, h2, hnsub, hnsub2, hn1, hn2, heq, LkExpr.instantiatePure, hs]
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro off
    by_cases hs : s.isEmpty = true
    · have hsNil : s = [] := List.isEmpty_iff.mp hs
      subst hsNil; simp [lkExpr_instantiatePure_nil]
    · simp [LkExpr.instantiatePure, hs]
  | app f x ihf ihx =>
    intro off
    by_cases hs : s.isEmpty = true
    · have hsNil : s = [] := List.isEmpty_iff.mp hs
      subst hsNil; simp [lkExpr_instantiatePure_nil]
    · have hne : (s ++ [a]).isEmpty = false := by cases s <;> rfl
      simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        hs, hne]
      rw [ihf off, ihx off]
  | lam _ ty b _ iht ihb | forallE _ ty b _ iht ihb =>
    intro off
    by_cases hs : s.isEmpty = true
    · have hsNil : s = [] := List.isEmpty_iff.mp hs
      subst hsNil; simp [lkExpr_instantiatePure_nil]
    · have hne : (s ++ [a]).isEmpty = false := by cases s <;> rfl
      simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        hs, hne]
      rw [iht off, show off + s.length + 1 = (off + 1) + s.length by omega, ihb (off + 1)]
  | letE _ ty v b _ iht ihv ihb =>
    intro off
    by_cases hs : s.isEmpty = true
    · have hsNil : s = [] := List.isEmpty_iff.mp hs
      subst hsNil; simp [lkExpr_instantiatePure_nil]
    · have hne : (s ++ [a]).isEmpty = false := by cases s <;> rfl
      simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        hs, hne]
      rw [iht off, ihv off, show off + s.length + 1 = (off + 1) + s.length by omega, ihb (off + 1)]
  | mdata _ ch ih | proj _ _ ch ih =>
    intro off
    by_cases hs : s.isEmpty = true
    · have hsNil : s = [] := List.isEmpty_iff.mp hs
      subst hsNil; simp [lkExpr_instantiatePure_nil]
    · have hne : (s ++ [a]).isEmpty = false := by cases s <;> rfl
      simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        hs, hne]
      rw [ih off]

private def wmVLCtxInstEntries (a' : VExpr) :
    List (Option LkName × VLocalDecl) → List (Option LkName × VLocalDecl)
  | [] => []
  | (fv?, .vlam ty) :: rest =>
    (fv?, .vlam (ty.inst a' (UnivTcInferCoreWpBase.vlamCount rest))) :: wmVLCtxInstEntries a' rest
  | (fv?, .vlet ty val) :: rest =>
    (fv?, .vlet (ty.inst a' (UnivTcInferCoreWpBase.vlamCount rest))
      (val.inst a' (UnivTcInferCoreWpBase.vlamCount rest))) :: wmVLCtxInstEntries a' rest

private theorem wmVLCtxInstEntries_len (a' : VExpr) (es : List (Option LkName × VLocalDecl)) :
    (wmVLCtxInstEntries a' es).length = es.length := by
  induction es with
  | nil => rfl
  | cons entry _ ih => rcases entry with ⟨_, d⟩; cases d <;> simp [wmVLCtxInstEntries, ih]

private theorem wmVLCtxInstEntries_vlam (a' : VExpr) (es : List (Option LkName × VLocalDecl)) :
    UnivTcInferCoreWpBase.vlamCount (wmVLCtxInstEntries a' es) =
      UnivTcInferCoreWpBase.vlamCount es := by
  induction es with
  | nil => rfl
  | cons entry _ ih =>
    rcases entry with ⟨_, d⟩
    cases d <;> simp only [wmVLCtxInstEntries, UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx] at ih ⊢
    · simp [ih]
    · exact ih

private theorem wmVLCtxInstEntries_none (a' : VExpr) {es : List (Option LkName × VLocalDecl)}
    (hn : ∀ y ∈ es, y.1 = none) : ∀ y ∈ wmVLCtxInstEntries a' es, y.1 = none := by
  induction es with
  | nil => intro _ hm; cases hm
  | cons entry _ ih =>
    have h0 := hn entry List.mem_cons_self
    have hr := ih fun x hx => hn x (List.mem_cons_of_mem _ hx)
    rcases entry with ⟨fv?, d⟩; dsimp only at h0; subst h0
    cases d <;> exact fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hr y)

private theorem wmFVarsDisj_of_none {es : List (Option LkName × VLocalDecl)}
    (hn : ∀ y ∈ es, y.1 = none) : ∀ e : LkExpr, UnivTcInferCoreWpBase.LkExprFVarsDisj es e := by
  intro e; induction e with
  | fvar id => intro x hx; rw [hn x hx]; simp
  | bvar _ | sort _ | const _ _ | mvar _ | lit _ => trivial
  | app _ _ ih1 ih2 | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | letE _ _ _ _ _ ih1 ih2 ih3 => exact ⟨ih1, ih2, ih3⟩
  | mdata _ _ ih | proj _ _ _ ih => exact ih

private theorem wmCtxSubst_instEntries {env : Spec.VEnv} {U : Nat} {a' A' : VExpr}
    (esPre esTail : List (Option LkName × VLocalDecl))
    (ha : env.HasType U (vLCtxToVCtx esTail) a' A') :
    CtxSubst env U a' A' (UnivTcInferCoreWpBase.vlamCount esPre)
      (vLCtxToVCtx (esPre ++ (none, .vlam A') :: esTail))
      (vLCtxToVCtx (wmVLCtxInstEntries a' esPre ++ esTail)) := by
  induction esPre with
  | nil =>
    simp only [UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx, List.length_nil, List.nil_append,
      wmVLCtxInstEntries]
    exact CtxSubst.zero ha
  | cons entry _ ih =>
    rcases entry with ⟨_, d⟩; cases d with
    | vlam _ =>
      simp only [UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx, List.length_cons, List.cons_append,
        wmVLCtxInstEntries]
      exact CtxSubst.succ ih
    | vlet _ _ =>
      simp only [UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx, List.cons_append, wmVLCtxInstEntries]
      exact ih

private theorem wmCtxSubstCastB_instEntries {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {a' A' : VExpr}
    (esPre esTail : List (Option LkName × VLocalDecl))
    (ha : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v
      (vLCtxToVCtx esTail) a' A') :
    CtxSubstCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v a' A'
      (UnivTcInferCoreWpBase.vlamCount esPre)
      (vLCtxToVCtx (esPre ++ (none, .vlam A') :: esTail))
      (vLCtxToVCtx (wmVLCtxInstEntries a' esPre ++ esTail)) := by
  induction esPre with
  | nil =>
    simp only [UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx, List.length_nil, List.nil_append,
      wmVLCtxInstEntries]
    exact CtxSubstCastB.zero ha
  | cons entry _ ih =>
    rcases entry with ⟨_, d⟩; cases d with
    | vlam _ =>
      simp only [UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx, List.length_cons, List.cons_append,
        wmVLCtxInstEntries]
      exact CtxSubstCastB.succ ih
    | vlet _ _ =>
      simp only [UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx, List.cons_append, wmVLCtxInstEntries]
      exact ih

private def wmVLCtxLiftEntries (n : Nat) :
    List (Option LkName × VLocalDecl) → List (Option LkName × VLocalDecl)
  | [] => []
  | (fv?, .vlam ty) :: rest =>
    (fv?, .vlam (ty.liftN n (UnivTcInferCoreWpBase.vlamCount rest))) :: wmVLCtxLiftEntries n rest
  | (fv?, .vlet ty val) :: rest =>
    (fv?, .vlet (ty.liftN n (UnivTcInferCoreWpBase.vlamCount rest))
      (val.liftN n (UnivTcInferCoreWpBase.vlamCount rest))) :: wmVLCtxLiftEntries n rest

private theorem wmCtxLift_liftEntries (esMid : List (Option LkName × VLocalDecl)) :
    ∀ (esPre esTail : List (Option LkName × VLocalDecl)),
      CtxLift (UnivTcInferCoreWpBase.vlamCount esPre) (UnivTcInferCoreWpBase.vlamCount esMid)
        (vLCtxToVCtx (esPre ++ esTail))
        (vLCtxToVCtx (wmVLCtxLiftEntries (UnivTcInferCoreWpBase.vlamCount esMid) esPre ++
          esMid ++ esTail)) := by
  intro esPre esTail; induction esPre with
  | nil =>
    simp only [UnivTcInferCoreWpBase.vlamCount, wmVLCtxLiftEntries, List.nil_append, vLCtxToVCtx]
    rw [UnivTcInferCoreWpBase.vLCtxToVCtx_append]
    exact CtxLift.zero (Δ := vLCtxToVCtx esMid) rfl
  | cons entry _ ih =>
    rcases entry with ⟨_, d⟩; cases d with
    | vlam _ =>
      simp only [UnivTcInferCoreWpBase.vlamCount, wmVLCtxLiftEntries, List.cons_append,
        vLCtxToVCtx, List.length_cons]
      exact CtxLift.succ ih
    | vlet _ _ =>
      simp only [UnivTcInferCoreWpBase.vlamCount, wmVLCtxLiftEntries, List.cons_append, vLCtxToVCtx]
      exact ih

private theorem wmLookupBVar_lift_mid (esMid : List (Option LkName × VLocalDecl))
    (esPre esTail : List (Option LkName × VLocalDecl)) {i : Nat} {e' : VExpr}
    (h : vLCtxLookupBVar (esPre ++ esTail) i = some e') :
    vLCtxLookupBVar (wmVLCtxLiftEntries (UnivTcInferCoreWpBase.vlamCount esMid) esPre ++
      esMid ++ esTail) (if i < esPre.length then i else i + esMid.length) =
      some (e'.liftN (UnivTcInferCoreWpBase.vlamCount esMid)
        (UnivTcInferCoreWpBase.vlamCount esPre)) := by
  induction esPre generalizing i e' with
  | nil =>
    simp only [List.nil_append] at h
    simp only [List.nil_append, List.length_nil, Nat.not_lt_zero, ↓reduceIte, wmVLCtxLiftEntries,
      UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx]
    have h0 := UnivTcInferCoreWpBase.vLCtxLookupBVar_skip_prefix esMid esTail i
    rw [Nat.add_comm] at h0; rw [h0, h]; rfl
  | cons entry rest ih =>
    rcases entry with ⟨_, d⟩; cases d with
    | vlam _ =>
      cases i with
      | zero =>
        simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at h; subst h
        simp [wmVLCtxLiftEntries, vLCtxLookupBVar, VExpr.liftN, UnivTcInferCoreWpBase.vlamCount,
          vLCtxToVCtx]
      | succ j =>
        simp only [List.cons_append, vLCtxLookupBVar] at h
        cases hm : vLCtxLookupBVar (rest ++ esTail) j with
        | none => rw [hm] at h; cases h
        | some r =>
          rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          have hrec := ih hm
          by_cases hj : j < rest.length
          · have hj1 : j + 1 < rest.length + 1 := Nat.succ_lt_succ hj
            rw [ite_eq_left hj] at hrec; rw [List.length_cons, ite_eq_left hj1]
            simp only [wmVLCtxLiftEntries, List.cons_append, vLCtxLookupBVar,
              UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx, List.length_cons] at hrec ⊢
            rw [hrec, Option.map_some, Option.some.injEq]
            exact (VExpr.liftN_liftN_comm r 1 (vLCtxToVCtx esMid).length 0
              (vLCtxToVCtx rest).length (Nat.zero_le _)).symm
          · have hj1 : ¬ j + 1 < rest.length + 1 := fun h0 => hj (Nat.lt_of_succ_lt_succ h0)
            rw [ite_eq_right hj] at hrec; rw [List.length_cons, ite_eq_right hj1]
            have hadd : j + 1 + esMid.length = (j + esMid.length) + 1 := by omega
            rw [hadd]
            simp only [wmVLCtxLiftEntries, List.cons_append, vLCtxLookupBVar,
              UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx, List.length_cons] at hrec ⊢
            rw [hrec, Option.map_some, Option.some.injEq]
            exact (VExpr.liftN_liftN_comm r 1 (vLCtxToVCtx esMid).length 0
              (vLCtxToVCtx rest).length (Nat.zero_le _)).symm
    | vlet _ _ =>
      cases i with
      | zero =>
        simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at h; subst h
        simp [wmVLCtxLiftEntries, vLCtxLookupBVar, UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx]
      | succ j =>
        simp only [List.cons_append, vLCtxLookupBVar] at h
        have hrec := ih h
        by_cases hj : j < rest.length
        · have hj1 : j + 1 < rest.length + 1 := Nat.succ_lt_succ hj
          rw [ite_eq_left hj] at hrec; rw [List.length_cons, ite_eq_left hj1]
          simpa [wmVLCtxLiftEntries, List.cons_append, vLCtxLookupBVar,
            UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx] using hrec
        · have hj1 : ¬ j + 1 < rest.length + 1 := fun h0 => hj (Nat.lt_of_succ_lt_succ h0)
          rw [ite_eq_right hj] at hrec; rw [List.length_cons, ite_eq_right hj1]
          have hadd : j + 1 + esMid.length = (j + esMid.length) + 1 := by omega
          rw [hadd]
          simpa [wmVLCtxLiftEntries, List.cons_append, vLCtxLookupBVar,
            UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx] using hrec

private theorem wmVLCtxLiftEntries_none (n : Nat) :
    ∀ {es : List (Option LkName × VLocalDecl)}, (∀ y ∈ es, y.1 = none) →
      ∀ y ∈ wmVLCtxLiftEntries n es, y.1 = none
  | [], _, _, hm => nomatch hm
  | (fv?, d) :: rest, hn, y, hy => by
    have h0 : fv? = none := hn (fv?, d) List.mem_cons_self; subst h0
    have hr := wmVLCtxLiftEntries_none n (es := rest) fun x hx => hn x (List.mem_cons_of_mem _ hx)
    cases d <;> exact (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hr y)

private theorem wmVLCtxLiftEntries_vlam (n : Nat) :
    ∀ (es : List (Option LkName × VLocalDecl)),
      UnivTcInferCoreWpBase.vlamCount (wmVLCtxLiftEntries n es) =
        UnivTcInferCoreWpBase.vlamCount es
  | [] => rfl
  | (_, .vlam _) :: rest => by
    simp only [wmVLCtxLiftEntries, UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx, List.length_cons]
    exact congrArg Nat.succ (wmVLCtxLiftEntries_vlam n rest)
  | (_, .vlet _ _) :: rest => wmVLCtxLiftEntries_vlam n rest

private theorem wmLookupFVar_lift_mid (esMid : List (Option LkName × VLocalDecl))
    (esPre esTail : List (Option LkName × VLocalDecl)) (id : LkName) {e' : VExpr}
    (hnonePre : ∀ y ∈ esPre, y.1 = none) (hnoneMid : ∀ y ∈ esMid, y.1 = none)
    (h : vLCtxLookupFVar (esPre ++ esTail) id = some e') :
    vLCtxLookupFVar (wmVLCtxLiftEntries (UnivTcInferCoreWpBase.vlamCount esMid) esPre ++
      esMid ++ esTail) id =
      some (e'.liftN (UnivTcInferCoreWpBase.vlamCount esMid)
        (UnivTcInferCoreWpBase.vlamCount esPre)) := by
  have hnoneL := wmVLCtxLiftEntries_none (UnivTcInferCoreWpBase.vlamCount esMid) hnonePre
  have hvcL := wmVLCtxLiftEntries_vlam (UnivTcInferCoreWpBase.vlamCount esMid) esPre
  rw [UnivTcInferCoreWpBase.vLCtxLookupFVar_skip_none_prefix esPre _ hnonePre] at h
  cases hm : vLCtxLookupFVar esTail id with
  | none => rw [hm] at h; cases h
  | some r =>
    rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
    rw [List.append_assoc, UnivTcInferCoreWpBase.vLCtxLookupFVar_skip_none_prefix _ _ hnoneL,
      UnivTcInferCoreWpBase.vLCtxLookupFVar_skip_none_prefix _ _ hnoneMid, hm,
      Option.map_some, Option.map_some, Option.some.injEq, hvcL,
      VExpr.liftN_liftN_same,
      VExpr.liftN_liftN_add r _ _ 0 (UnivTcInferCoreWpBase.vlamCount esPre)
        (Nat.zero_le _) (Nat.le_add_left _ _),
      Nat.add_comm]

private theorem wmTrExprCastB_lift_prefix {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} (hcl : env.Closed)
    (esMid : List (Option LkName × VLocalDecl)) (hnoneMid : ∀ y ∈ esMid, y.1 = none)
    {esTail : List (Option LkName × VLocalDecl)} {aE : LkExpr} {a' : VExpr}
    (hNoA : tcNoLitProjMData aE = true)
    (hcbA : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
      ⟨esTail⟩ aE a') :
    TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
      ⟨esMid ++ esTail⟩ (aE.liftLooseBVarsPure 0 esMid.length)
      (a'.liftN (UnivTcInferCoreWpBase.vlamCount esMid) 0) := by
  by_cases hMid0 : esMid.length = 0
  · have hnil : esMid = [] := List.eq_nil_of_length_eq_zero hMid0
    subst hnil
    have hLb0 : aE.liftLooseBVarsPure 0 0 = aE := by cases aE <;> rfl
    simpa [hLb0, UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx, VExpr.liftN_zero] using hcbA
  · have hAux : ∀ {esPre : List (Option LkName × VLocalDecl)} {x : LkExpr} {x' : VExpr},
        (∀ y ∈ esPre, y.1 = none) → tcNoLitProjMData x = true →
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
          ⟨esPre ++ esTail⟩ x x' →
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
          ⟨wmVLCtxLiftEntries (UnivTcInferCoreWpBase.vlamCount esMid) esPre ++ esMid ++ esTail⟩
          (x.liftLooseBVarsPure esPre.length esMid.length)
          (x'.liftN (UnivTcInferCoreWpBase.vlamCount esMid)
            (UnivTcInferCoreWpBase.vlamCount esPre)) := by
      intro esPre x x' hn hNx hcb
      generalize hΔeq : (⟨esPre ++ esTail⟩ : VLCtx) = Δ0 at hcb
      induction hcb generalizing esPre with
      | @bvar _ i _ hlu =>
        subst hΔeq
        have hB := wmLookupBVar_lift_mid esMid esPre esTail hlu
        simp only [LkExpr.liftLooseBVarsPure, hMid0, ↓reduceIte]
        by_cases hlt : i < esPre.length
        · rw [ite_eq_right (by omega)]; rw [ite_eq_left hlt] at hB; exact .bvar hB
        · rw [ite_eq_left (by omega)]; rw [ite_eq_right hlt] at hB; exact .bvar hB
      | @fvar _ fid _ hlu =>
        subst hΔeq
        have hF := wmLookupFVar_lift_mid esMid esPre esTail fid hn hnoneMid hlu
        simp only [LkExpr.liftLooseBVarsPure, hMid0, ↓reduceIte]; exact .fvar hF
      | sort hu => simp only [LkExpr.liftLooseBVarsPure, hMid0, ↓reduceIte]; exact .sort hu
      | const hus => simp only [LkExpr.liftLooseBVarsPure, hMid0, ↓reduceIte]; exact .const hus
      | app _ _ ihf iha =>
        simp only [tcNoLitProjMData, Bool.and_eq_true] at hNx
        simp only [LkExpr.liftLooseBVarsPure, hMid0, ↓reduceIte]
        exact .app (ihf hn hNx.1 hΔeq) (iha hn hNx.2 hΔeq)
      | lam _ _ iht ihb =>
        simp only [tcNoLitProjMData, Bool.and_eq_true] at hNx
        simp only [LkExpr.liftLooseBVarsPure, hMid0, ↓reduceIte]
        exact .lam (iht hn hNx.1 hΔeq)
          (ihb (esPre := (none, .vlam _) :: esPre)
            (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hn y))
            hNx.2 (by rw [← hΔeq]; rfl))
      | forallE _ _ iht ihb =>
        simp only [tcNoLitProjMData, Bool.and_eq_true] at hNx
        simp only [LkExpr.liftLooseBVarsPure, hMid0, ↓reduceIte]
        exact .forallE (iht hn hNx.1 hΔeq)
          (ihb (esPre := (none, .vlam _) :: esPre)
            (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hn y))
            hNx.2 (by rw [← hΔeq]; rfl))
      | letE _ _ hu htyT hvalT _ iht ihv ihb =>
        subst hΔeq; simp only [tcNoLitProjMData, Bool.and_eq_true] at hNx
        have hl := wmCtxLift_liftEntries esMid esPre esTail
        simp only [LkExpr.liftLooseBVarsPure, hMid0, ↓reduceIte]
        exact .letE (iht hn hNx.1.1 rfl) (ihv hn hNx.1.2 rfl) hu
          (htyT.liftN hcl (fun h => False.elim h) hl)
          (hvalT.liftN hcl (fun h => False.elim h) hl)
          (ihb (esPre := (none, .vlet _ _) :: esPre)
            (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hn y)) hNx.2 rfl)
      | lit | mdata _ _ | proj _ _ _ _ => simp [tcNoLitProjMData] at hNx
    simpa [wmVLCtxLiftEntries, UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx] using
      hAux (esPre := []) (fun _ h => nomatch h) hNoA hcbA

private theorem wmLookupBVar_inst_pre (a' : VExpr)
    (esPre es1 es2 : List (Option LkName × VLocalDecl)) {i : Nat} (hlt : i < esPre.length)
    {e' : VExpr} (h : vLCtxLookupBVar (esPre ++ es1) i = some e') :
    vLCtxLookupBVar (wmVLCtxInstEntries a' esPre ++ es2) i =
      some (e'.inst a' (UnivTcInferCoreWpBase.vlamCount esPre)) := by
  induction esPre generalizing i e' with
  | nil => exact absurd hlt (Nat.not_lt_zero _)
  | cons entry rest ih =>
    rcases entry with ⟨_, d⟩; cases d with
    | vlam _ =>
      cases i with
      | zero =>
        simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at h; subst h
        simp [wmVLCtxInstEntries, vLCtxLookupBVar, VExpr.inst, UnivTcInferCoreWpBase.vlamCount,
          vLCtxToVCtx]
      | succ j =>
        simp only [List.cons_append, vLCtxLookupBVar] at h
        cases hm : vLCtxLookupBVar (rest ++ es1) j with
        | none => rw [hm] at h; cases h
        | some r =>
          rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          have hrec := ih (Nat.lt_of_succ_lt_succ hlt) hm
          simp only [wmVLCtxInstEntries, List.cons_append, vLCtxLookupBVar, hrec, Option.map_some,
            UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx, List.length_cons, Option.some.injEq]
          exact VExpr.liftN_inst_ge r a' 1 0 (UnivTcInferCoreWpBase.vlamCount rest) (Nat.zero_le _)
    | vlet _ _ =>
      cases i with
      | zero =>
        simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at h; subst h
        simp [wmVLCtxInstEntries, vLCtxLookupBVar, UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx]
      | succ j =>
        simp only [List.cons_append, vLCtxLookupBVar] at h
        simpa [wmVLCtxInstEntries, List.cons_append, vLCtxLookupBVar,
          UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx] using ih (Nat.lt_of_succ_lt_succ hlt) h

private theorem wmLookupBVar_inst_lam {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    (hcl : env.Closed) (esPre esTail : List (Option LkName × VLocalDecl))
    {A' a' : VExpr} {aE : LkExpr} (htrA : TrExprS env lkenv lps ⟨esTail⟩ aE a')
    (hdisj : UnivTcInferCoreWpBase.LkExprFVarsDisj (wmVLCtxInstEntries a' esPre) aE)
    {i : Nat} {e' : VExpr}
    (hlu : vLCtxLookupBVar (esPre ++ (none, .vlam A') :: esTail) i = some e') :
    TrExprS env lkenv lps ⟨wmVLCtxInstEntries a' esPre ++ esTail⟩
      ((LkExpr.bvar i).instantiatePure esPre.length [aE] false)
      (e'.inst a' (UnivTcInferCoreWpBase.vlamCount esPre)) := by
  by_cases hlt : i < esPre.length
  · simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hlt]
    exact .bvar (wmLookupBVar_inst_pre a' esPre ((none, .vlam A') :: esTail) esTail hlt hlu)
  · by_cases heq : i = esPre.length
    · subst heq
      have h0 := UnivTcInferCoreWpBase.vLCtxLookupBVar_skip_prefix esPre
        ((none, .vlam A') :: esTail) 0
      simp only [Nat.add_zero, vLCtxLookupBVar, Option.map_some, VExpr.liftN, Nat.zero_le,
        ↓reduceIte] at h0
      rw [h0] at hlu; simp only [Option.some.injEq] at hlu; subst hlu
      have hlift := UnivTcInferCoreWpBase.trExprS_liftLooseBVars_prefix
        (esMid := wmVLCtxInstEntries a' esPre) hcl htrA hdisj
      rw [wmVLCtxInstEntries_len, wmVLCtxInstEntries_vlam] at hlift
      simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_add, Nat.lt_irrefl, Nat.sub_self, List.length_singleton, Nat.zero_lt_one,
        List.getD, List.getElem?_cons_zero, Option.getD_some, VExpr.inst]
      by_cases h0p : esPre.length = 0
      · rw [ite_eq_left h0p]; rw [h0p] at hlift
        have hLb0 : aE.liftLooseBVarsPure 0 0 = aE := by cases aE <;> rfl
        rwa [hLb0] at hlift
      · rw [ite_eq_right h0p]; exact hlift
    · have hrel : ¬ (i - esPre.length < 1) := by omega
      simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hlt,
        List.length_singleton, hrel]
      have hi1 : i = esPre.length + ((i - 1 - esPre.length) + 1) := by omega
      have hi2 : i - 1 = (wmVLCtxInstEntries a' esPre).length + (i - 1 - esPre.length) := by
        rw [wmVLCtxInstEntries_len]; omega
      rw [hi1, UnivTcInferCoreWpBase.vLCtxLookupBVar_skip_prefix] at hlu
      simp only [vLCtxLookupBVar] at hlu
      cases hm : vLCtxLookupBVar esTail (i - 1 - esPre.length) with
      | none => rw [hm] at hlu; cases hlu
      | some r =>
        rw [hm] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
        apply TrExprS.bvar
        rw [VLCtx.lookupBVar, hi2, UnivTcInferCoreWpBase.vLCtxLookupBVar_skip_prefix, hm,
          Option.map_some, Option.some.injEq, wmVLCtxInstEntries_vlam, VExpr.liftN_liftN_same,
          Nat.add_comm 1, VExpr.inst_liftN_ge r a' (UnivTcInferCoreWpBase.vlamCount esPre) 0
            (UnivTcInferCoreWpBase.vlamCount esPre) (Nat.zero_le _) (by omega)]

private theorem wmLookupFVar_inst_lam (esPre esTail : List (Option LkName × VLocalDecl))
    (A' a' : VExpr) (id : LkName) {e' : VExpr} (hnone : ∀ y ∈ esPre, y.1 = none)
    (h : vLCtxLookupFVar (esPre ++ (none, .vlam A') :: esTail) id = some e') :
    vLCtxLookupFVar (wmVLCtxInstEntries a' esPre ++ esTail) id =
      some (e'.inst a' (UnivTcInferCoreWpBase.vlamCount esPre)) := by
  rw [UnivTcInferCoreWpBase.vLCtxLookupFVar_skip_none_prefix esPre _ hnone] at h
  simp only [vLCtxLookupFVar] at h
  cases hm : vLCtxLookupFVar esTail id with
  | none => rw [hm] at h; cases h
  | some r =>
    rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
    rw [UnivTcInferCoreWpBase.vLCtxLookupFVar_skip_none_prefix _ _
      (wmVLCtxInstEntries_none a' hnone), hm, Option.map_some, Option.some.injEq,
      wmVLCtxInstEntries_vlam, VExpr.liftN_liftN_same, Nat.add_comm 1,
      VExpr.inst_liftN_ge r a' (UnivTcInferCoreWpBase.vlamCount esPre) 0
        (UnivTcInferCoreWpBase.vlamCount esPre) (Nat.zero_le _) (by omega)]

private theorem foldl_pushLam_entries (Δ : VLCtx) :
    ∀ (ds : List VExpr),
      (ds.foldl (fun acc d => acc.pushLam none d) Δ).entries =
        ds.reverse.map (fun d => (none, VLocalDecl.vlam d)) ++ Δ.entries
  | [] => rfl
  | d :: ds => by
    simp only [List.foldl_cons, foldl_pushLam_entries (Δ.pushLam none d) ds,
      List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc]
    rfl

private theorem trExprS_inst1_at_lam {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    (hcl : env.Closed) {Δ : VLCtx} {aE : LkExpr} {A' a' : VExpr}
    (_haLC : lkExprLC aE) (htrA : TrExprS env lkenv lps Δ aE a')
    (haT : env.HasType lps.length Δ.toVCtx a' A') :
    ∀ {ds : List VExpr} {e : LkExpr} {e' : VExpr},
      tcNoLitProjMData e = true →
      TrExprS env lkenv lps (ds.foldl (fun acc d => acc.pushLam none d) (Δ.pushLam none A')) e e' →
      TrExprS env lkenv lps
        ((ds.mapIdx fun i d => d.inst a' i).foldl (fun acc d => acc.pushLam none d) Δ)
        (e.instantiatePure ds.length [aE] false) (e'.inst a' ds.length) := by
  have hAux : ∀ {esPre : List (Option LkName × VLocalDecl)} {e : LkExpr} {e' : VExpr},
      (∀ y ∈ esPre, y.1 = none) →
      tcNoLitProjMData e = true →
      TrExprS env lkenv lps ⟨esPre ++ (none, .vlam A') :: Δ.entries⟩ e e' →
      TrExprS env lkenv lps ⟨wmVLCtxInstEntries a' esPre ++ Δ.entries⟩
        (e.instantiatePure esPre.length [aE] false)
        (e'.inst a' (UnivTcInferCoreWpBase.vlamCount esPre)) := by
    intro esPre e e' hn hNo htr
    generalize hΔeq : (⟨esPre ++ (none, .vlam A') :: Δ.entries⟩ : VLCtx) = Δ0 at htr
    induction htr generalizing esPre with
    | bvar hlu =>
      subst hΔeq
      exact wmLookupBVar_inst_lam hcl esPre Δ.entries htrA
        (wmFVarsDisj_of_none (wmVLCtxInstEntries_none a' hn) aE) hlu
    | fvar hlu =>
      subst hΔeq
      exact .fvar (wmLookupFVar_inst_lam esPre Δ.entries A' a' _ hn hlu)
    | sort hu => exact .sort hu
    | const hus => exact .const hus
    | app _ _ ihf iha =>
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
      simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      exact .app (ihf hn hNo.1 hΔeq) (iha hn hNo.2 hΔeq)
    | lam _ _ iht ihb =>
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
      simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      exact .lam (iht hn hNo.1 hΔeq)
        (ihb (esPre := (none, .vlam _) :: esPre)
          (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hn y))
          hNo.2 (by rw [← hΔeq]; rfl))
    | forallE _ _ iht ihb =>
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
      simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      exact .forallE (iht hn hNo.1 hΔeq)
        (ihb (esPre := (none, .vlam _) :: esPre)
          (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hn y))
          hNo.2 (by rw [← hΔeq]; rfl))
    | letE _ _ htyT hvalT _ iht ihv ihb =>
      subst hΔeq
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
      simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have hs := wmCtxSubst_instEntries esPre Δ.entries haT
      exact .letE (iht hn hNo.1.1 rfl) (ihv hn hNo.1.2 rfl)
        (htyT.subst hcl hs) (hvalT.subst hcl hs)
        (ihb (esPre := (none, .vlet _ _) :: esPre)
          (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hn y))
          hNo.2 rfl)
    | lit | mdata _ _ | proj _ _ _ _ => simp [tcNoLitProjMData] at hNo
  intro ds e e' hNo htr
  let esPre : List (Option LkName × VLocalDecl) := ds.reverse.map (fun d => (none,
    VLocalDecl.vlam d))
  have hLen : esPre.length = ds.length := by simp [esPre]
  have hVc : UnivTcInferCoreWpBase.vlamCount esPre = ds.length := by
    have h1 : ∀ l : List VExpr,
        UnivTcInferCoreWpBase.vlamCount (l.map fun d => (none, VLocalDecl.vlam d)) = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons _ t ih =>
        simp only [List.map_cons, UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx, List.length_cons]
          at ih ⊢
        omega
    simpa [esPre] using h1 ds.reverse
  have hInstEq : wmVLCtxInstEntries a' esPre =
      (ds.mapIdx fun i d => d.inst a' i).reverse.map (fun d => (none, VLocalDecl.vlam d)) := by
    have hVlamRev : ∀ xs : List VExpr,
        UnivTcInferCoreWpBase.vlamCount (xs.map fun d => (none,
          VLocalDecl.vlam d)) = xs.length := by
      intro xs; induction xs with
      | nil => rfl
      | cons _ t ih =>
        simp only [List.map_cons, UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx, List.length_cons]
          at ih ⊢
        omega
    have hInstRev : ∀ (l : List VExpr),
        wmVLCtxInstEntries a' (l.map fun d => (none, VLocalDecl.vlam d)) =
          (l.reverse.mapIdx fun i d => d.inst a' i).reverse.map (fun d => (none,
            VLocalDecl.vlam d)) := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, wmVLCtxInstEntries, hVlamRev, ih, List.reverse_cons]
        rw [List.mapIdx_append, List.reverse_append, List.map_append]
        simp [List.mapIdx, List.mapIdx.go, List.length_reverse]
    simpa [esPre] using hInstRev ds.reverse
  have hΔ1 : ds.foldl (fun acc d => acc.pushLam none d) (Δ.pushLam none A') =
      ⟨esPre ++ (none, .vlam A') :: Δ.entries⟩ := by
    cases hEq : ds.foldl (fun acc d => acc.pushLam none d) (Δ.pushLam none A')
    congr 1
    have hE := foldl_pushLam_entries (Δ.pushLam none A') ds
    rw [hEq] at hE; exact hE
  have hΔ2 : (ds.mapIdx fun i d => d.inst a' i).foldl (fun acc d => acc.pushLam none d) Δ =
      ⟨wmVLCtxInstEntries a' esPre ++ Δ.entries⟩ := by
    cases hEq : (ds.mapIdx fun i d => d.inst a' i).foldl (fun acc d => acc.pushLam none d) Δ
    congr 1
    have hE := foldl_pushLam_entries Δ (ds.mapIdx fun i d => d.inst a' i)
    rw [hEq] at hE; rw [hInstEq]; exact hE
  rw [hΔ1] at htr
  have hRes := hAux (fun y hy => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy; rfl) hNo htr
  rw [hLen, hVc, ← hΔ2] at hRes
  exact hRes

private theorem trExprCastB_inst1_at_lam {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} (hcl : env.Closed) {Δ : VLCtx} {aE : LkExpr}
    {A' a' : VExpr} (hNoA : tcNoLitProjMData aE = true)
    (hcbA : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ aE a')
    (haT : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx a' A') :
    ∀ {ds : List VExpr} {e : LkExpr} {e' : VExpr},
      tcNoLitProjMData e = true →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        (ds.foldl (fun acc d => acc.pushLam none d) (Δ.pushLam none A')) e e' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        ((ds.mapIdx fun i d => d.inst a' i).foldl (fun acc d => acc.pushLam none d) Δ)
        (e.instantiatePure ds.length [aE] false) (e'.inst a' ds.length) := by
  have hAux : ∀ {esPre : List (Option LkName × VLocalDecl)} {e : LkExpr} {e' : VExpr},
      (∀ y ∈ esPre, y.1 = none) → tcNoLitProjMData e = true →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        ⟨esPre ++ (none, .vlam A') :: Δ.entries⟩ e e' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        ⟨wmVLCtxInstEntries a' esPre ++ Δ.entries⟩
        (e.instantiatePure esPre.length [aE] false)
        (e'.inst a' (UnivTcInferCoreWpBase.vlamCount esPre)) := by
    intro esPre e e' hn hNo hcb
    generalize hΔeq : (⟨esPre ++ (none, .vlam A') :: Δ.entries⟩ : VLCtx) = Δ0 at hcb
    induction hcb generalizing esPre with
    | @bvar _ i _ hlu =>
      subst hΔeq
      by_cases hlt : i < esPre.length
      · simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hlt]
        exact .bvar (wmLookupBVar_inst_pre a' esPre ((none,
          .vlam A') :: Δ.entries) Δ.entries hlt hlu)
      · by_cases heq : i = esPre.length
        · subst heq
          have h0 := UnivTcInferCoreWpBase.vLCtxLookupBVar_skip_prefix esPre
            ((none, .vlam A') :: Δ.entries) 0
          simp only [Nat.add_zero, vLCtxLookupBVar, Option.map_some, VExpr.liftN, Nat.zero_le,
            ↓reduceIte] at h0
          rw [VLCtx.lookupBVar, h0] at hlu; simp only [Option.some.injEq] at hlu; subst hlu
          have hcbA' : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
              ⟨Δ.entries⟩ aE a' := by cases Δ; exact hcbA
          have hlift := wmTrExprCastB_lift_prefix hcl (wmVLCtxInstEntries a' esPre)
            (wmVLCtxInstEntries_none a' hn) hNoA hcbA'
          rw [wmVLCtxInstEntries_len, wmVLCtxInstEntries_vlam] at hlift
          simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            Nat.zero_add, Nat.lt_irrefl, Nat.sub_self, List.length_singleton, Nat.zero_lt_one,
            List.getD, List.getElem?_cons_zero, Option.getD_some, VExpr.inst]
          by_cases h0p : esPre.length = 0
          · rw [ite_eq_left h0p]; rw [h0p] at hlift
            have hLb0 : aE.liftLooseBVarsPure 0 0 = aE := by cases aE <;> rfl
            rwa [hLb0] at hlift
          · rw [ite_eq_right h0p]; exact hlift
        · have hrel : ¬ (i - esPre.length < 1) := by omega
          simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hlt,
            List.length_singleton, hrel]
          have hi1 : i = esPre.length + ((i - 1 - esPre.length) + 1) := by omega
          have hi2 : i - 1 = (wmVLCtxInstEntries a' esPre).length + (i - 1 - esPre.length) := by
            rw [wmVLCtxInstEntries_len]; omega
          rw [VLCtx.lookupBVar, hi1, UnivTcInferCoreWpBase.vLCtxLookupBVar_skip_prefix] at hlu
          simp only [vLCtxLookupBVar] at hlu
          cases hm : vLCtxLookupBVar Δ.entries (i - 1 - esPre.length) with
          | none => rw [hm] at hlu; cases hlu
          | some r =>
            rw [hm] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
            apply TrExprCastB.bvar
            rw [VLCtx.lookupBVar, hi2, UnivTcInferCoreWpBase.vLCtxLookupBVar_skip_prefix, hm,
              Option.map_some, Option.some.injEq, wmVLCtxInstEntries_vlam, VExpr.liftN_liftN_same,
              Nat.add_comm 1, VExpr.inst_liftN_ge r a' (UnivTcInferCoreWpBase.vlamCount esPre) 0
                (UnivTcInferCoreWpBase.vlamCount esPre) (Nat.zero_le _) (by omega)]
    | fvar hlu =>
      subst hΔeq
      exact .fvar (wmLookupFVar_inst_lam esPre Δ.entries A' a' _ hn hlu)
    | sort hu => exact .sort hu
    | const hus => exact .const hus
    | app _ _ ihf iha =>
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
      simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      exact .app (ihf hn hNo.1 hΔeq) (iha hn hNo.2 hΔeq)
    | lam _ _ iht ihb =>
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
      simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      exact .lam (iht hn hNo.1 hΔeq)
        (ihb (esPre := (none, .vlam _) :: esPre)
          (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hn y))
          hNo.2 (by rw [← hΔeq]; rfl))
    | forallE _ _ iht ihb =>
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
      simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      exact .forallE (iht hn hNo.1 hΔeq)
        (ihb (esPre := (none, .vlam _) :: esPre)
          (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hn y))
          hNo.2 (by rw [← hΔeq]; rfl))
    | letE _ _ hu htyT hvalT _ iht ihv ihb =>
      subst hΔeq
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
      simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have hs := wmCtxSubstCastB_instEntries esPre Δ.entries haT
      exact .letE (iht hn hNo.1.1 rfl) (ihv hn hNo.1.2 rfl) hu
        (htyT.subst hcl (fun h => False.elim h) hs)
        (hvalT.subst hcl (fun h => False.elim h) hs)
        (ihb (esPre := (none, .vlet _ _) :: esPre)
          (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hn y))
          hNo.2 rfl)
    | lit | mdata _ _ | proj _ _ _ _ => simp [tcNoLitProjMData] at hNo
  intro ds e e' hNo hcb
  let esPre : List (Option LkName × VLocalDecl) := ds.reverse.map (fun d => (none,
    VLocalDecl.vlam d))
  have hLen : esPre.length = ds.length := by simp [esPre]
  have hVc : UnivTcInferCoreWpBase.vlamCount esPre = ds.length := by
    have h1 : ∀ l : List VExpr,
        UnivTcInferCoreWpBase.vlamCount (l.map fun d => (none, VLocalDecl.vlam d)) = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons _ t ih =>
        simp only [List.map_cons, UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx, List.length_cons]
          at ih ⊢
        omega
    simpa [esPre] using h1 ds.reverse
  have hInstEq : wmVLCtxInstEntries a' esPre =
      (ds.mapIdx fun i d => d.inst a' i).reverse.map (fun d => (none, VLocalDecl.vlam d)) := by
    have hVlamRev : ∀ xs : List VExpr,
        UnivTcInferCoreWpBase.vlamCount (xs.map fun d => (none,
          VLocalDecl.vlam d)) = xs.length := by
      intro xs; induction xs with
      | nil => rfl
      | cons _ t ih =>
        simp only [List.map_cons, UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx, List.length_cons]
          at ih ⊢
        omega
    have hInstRev : ∀ (l : List VExpr),
        wmVLCtxInstEntries a' (l.map fun d => (none, VLocalDecl.vlam d)) =
          (l.reverse.mapIdx fun i d => d.inst a' i).reverse.map (fun d => (none,
            VLocalDecl.vlam d)) := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, wmVLCtxInstEntries, hVlamRev, ih, List.reverse_cons]
        rw [List.mapIdx_append, List.reverse_append, List.map_append]
        simp [List.mapIdx, List.mapIdx.go, List.length_reverse]
    simpa [esPre] using hInstRev ds.reverse
  have hΔ1 : ds.foldl (fun acc d => acc.pushLam none d) (Δ.pushLam none A') =
      ⟨esPre ++ (none, .vlam A') :: Δ.entries⟩ := by
    cases hEq : ds.foldl (fun acc d => acc.pushLam none d) (Δ.pushLam none A')
    congr 1; have hE := foldl_pushLam_entries (Δ.pushLam none A') ds; rw [hEq] at hE; exact hE
  have hΔ2 : (ds.mapIdx fun i d => d.inst a' i).foldl (fun acc d => acc.pushLam none d) Δ =
      ⟨wmVLCtxInstEntries a' esPre ++ Δ.entries⟩ := by
    cases hEq : (ds.mapIdx fun i d => d.inst a' i).foldl (fun acc d => acc.pushLam none d) Δ
    congr 1; have hE := foldl_pushLam_entries Δ (ds.mapIdx fun i d => d.inst a' i)
    rw [hEq] at hE; rw [hInstEq]; exact hE
  rw [hΔ1] at hcb
  have hRes := hAux (fun y hy => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy; rfl) hNo hcb
  rw [hLen, hVc, ← hΔ2] at hRes
  exact hRes

private theorem vExpr_inst_lams_local (a : VExpr) :
    ∀ (ds : List VExpr) (b : VExpr) (k : Nat),
      (VExpr.lams ds b).inst a k =
        VExpr.lams (ds.mapIdx fun i d => d.inst a (k + i)) (b.inst a (k + ds.length))
  | [], b, k => by simp [VExpr.lams]
  | d :: ds, b, k => by
    change VExpr.lam (d.inst a k) ((VExpr.lams ds b).inst a (k + 1)) = _
    rw [vExpr_inst_lams_local a ds b (k + 1)]
    simp only [VExpr.lams, List.mapIdx_cons, Nat.add_zero, List.length_cons]
    congr 1
    have h1 : (ds.mapIdx fun i di => di.inst a (k + 1 + i)) =
        (ds.mapIdx fun i di => di.inst a (k + (i + 1))) := by
      rw [List.mapIdx_eq_mapIdx_iff]; intro i _; congr 1; omega
    have h2 : k + 1 + ds.length = k + (ds.length + 1) := by omega
    rw [h1, h2]

private theorem beta_many_v2 {Hsem : SemHierarchy (fun k => k ≤ 8)} {bud env}
    (G : V2NonIndGEnvState Hsem bud env) {lkenv : LkEnv}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    {lps : List LkName} {v : Nat → Nat} (hvPos : ∀ i < lps.length, 1 ≤ v i)
    {Δ : VLCtx} (hwf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      lps.length v Δ.toVCtx) :
    ∀ {doms : List VExpr} {body : VExpr} {args : List VExpr} {A : VExpr},
      doms.length = args.length →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx
        (VExpr.apps (VExpr.lams doms body) args) A →
      IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx
        (VExpr.apps (VExpr.lams doms body) args) (body.instList args) A
  | [], _, [], _, _, hT => hT
  | [], _, _ :: _, _, hlen, _ => by cases hlen
  | _ :: _, _, [], _, hlen, _ => by cases hlen
  | d :: ds, body, a :: rest, A, hlen, hT => by
    have hlen' : ds.length = rest.length := Nat.succ.inj hlen
    obtain ⟨_, hT1⟩ := hasTypeCastB_apps_head hmE
      (f := .app (.lam d (VExpr.lams ds body)) a) (args := rest) hT
    have hstep1 := v2ni_betaOneSound Hsem G hvPos hwf hT1
    have hhead := isDefEqCastB_apps_head hmE
      (f1 := .app (.lam d (VExpr.lams ds body)) a) (args := rest) hT hstep1
    rw [vExpr_inst_lams_local a ds body 0, Nat.zero_add, hlen'] at hhead
    have hlenMap : (ds.mapIdx fun i di => di.inst a (0 + i)).length = rest.length := by
      simp [hlen']
    exact .trans hhead (beta_many_v2 G hmE hvPos hwf hlenMap (.trans (.symm hhead) hhead))

public section

/-- Exact multi-argument `LkExpr.instantiatePure 0 argEs.reverse false` ↔ `VExpr.instList argVs`
translation for `tcNoLitProjMData` bodies (including `.letE`!). -/
theorem v2Tc4_trExprS_instList_false {Hsem : SemHierarchy (fun k => k ≤ 8)} {bud env}
    (G : V2NonIndGEnvState Hsem bud env) {lkenv : LkEnv}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hcl : env.Closed) {lps : List LkName} {v : Nat → Nat} (hvPos : ∀ i < lps.length, 1 ≤ v i)
    {Δ : VLCtx} (hwf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      lps.length v Δ.toVCtx) :
    ∀ {doms : List VExpr} {bodyE : LkExpr} {body' : VExpr}
      {argEs : List LkExpr} {argVs : List VExpr} {A : VExpr},
      tcNoLitProjMData bodyE = true →
      doms.length = argEs.length → (hlenV : argVs.length = argEs.length) →
      (∀ (i : Nat) (hi : i < argEs.length),
        tcNoLitProjMData argEs[i] = true ∧ lkExprLC argEs[i] ∧
        TrExprS env lkenv lps Δ argEs[i] (argVs[i]'(hlenV ▸ hi))) →
      TrExprS env lkenv lps (doms.foldl (fun acc d => acc.pushLam none d) Δ) bodyE body' →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx
        (VExpr.apps (VExpr.lams doms body') argVs) A →
      TrExprS env lkenv lps Δ (bodyE.instantiatePure 0 argEs.reverse false)
        (body'.instList argVs)
  | [], bodyE, body', [], [], _, _, _, _, _, htrB, _ => by
    simpa [lkExpr_instantiatePure_nil, VExpr.instList] using htrB
  | [], _, _, _ :: _, _, _, _, hlen, _, _, _, _ => by cases hlen
  | _ :: _, _, _, [], _, _, _, hlen, _, _, _, _ => by cases hlen
  | _ :: _, _, _, _ :: _, [], _, _, _, hlen, _, _, _ => by cases hlen
  | d :: ds, bodyE, body', aE :: restE, a' :: restV, A,
      hNoB, hlenD, hlenV, hargs, htrB, hT => by
    have hlenD' : ds.length = restE.length := Nat.succ.inj hlenD
    have hlenV' : restV.length = restE.length := Nat.succ.inj hlenV
    obtain ⟨hNoA, hlcA, htrA⟩ := hargs 0 (by simp)
    obtain ⟨_, hT1⟩ := hasTypeCastB_apps_head hmE
      (f := .app (.lam d (VExpr.lams ds body')) a') (args := restV) hT
    obtain ⟨M, hM⟩ := v2ni_get_model Hsem G lps.length v hvPos
    have hwfB := v2ni_ctxWfCastB_to_ctxWfB Hsem G hvPos hM hwf
    obtain ⟨ρ0, hS0⟩ := UnivMetaCrNormSound.gSubRel_id_of_ctxWfB Hsem bud env
      lps.length v G.1 hvPos hM hwfB
    obtain ⟨_, h1, _⟩ := (v2ni_castB_to_topB Hsem G hvPos hM hwf hT1).hasTypeB_l
    obtain ⟨_, _, hf', ha', _⟩ :=
      (v2ni_isDefEqB_gTypeEq_inv Hsem G hvPos hM h1 hS0.to_envRel).1
        (.lam d (VExpr.lams ds body')) a' rfl
    obtain ⟨_, _, _, hBuD, hD, hbody, _⟩ :=
      (v2ni_isDefEqB_gTypeEq_inv Hsem G hvPos hM hf' hS0.to_envRel).2.2.1
        d (VExpr.lams ds body') rfl
    have hf'C := UnivMetaCrNormTop.isDefEqB_to_isDefEqCastB (oc := fun _ _ _ _ _ _ => False) hf'
    have ha'C := UnivMetaCrNormTop.isDefEqB_to_isDefEqCastB (oc := fun _ _ _ _ _ _ => False) ha'
    have hDC := UnivMetaCrNormTop.isDefEqB_to_isDefEqCastB (oc := fun _ _ _ _ _ _ => False) hD
    have hbodyC := UnivMetaCrNormTop.isDefEqB_to_isDefEqCastB (oc := fun _ _ _ _ _ _ => False) hbody
    have haD : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
        lps.length v Δ.toVCtx a' d :=
      v2ni_piDomTransfer Hsem G hvPos hwf hf'C (.lamDF hBuD hDC hbodyC) ha'C
    have htr1 := trExprS_inst1_at_lam hcl hlcA htrA
      (v2ni_castB_to_env_isDefEq Hsem G hvPos hwf haD) hNoB htrB
    have hStep1 := v2ni_betaOneSound Hsem G hvPos hwf hT1
    have hHead := isDefEqCastB_apps_head hmE
      (f1 := .app (.lam d (VExpr.lams ds body')) a') (args := restV) hT hStep1
    have hT2 := IsDefEqCastB.trans (.symm hHead) hHead
    rw [vExpr_inst_lams_local a' ds body' 0] at hT2
    have hMapEq : (ds.mapIdx fun i di => di.inst a' (0 + i)) =
        (ds.mapIdx fun i di => di.inst a' i) := by
      rw [List.mapIdx_eq_mapIdx_iff]; intro i _; simp
    rw [hMapEq, Nat.zero_add] at hT2
    have hNoB1 : tcNoLitProjMData (bodyE.instantiatePure ds.length [aE] false) = true :=
      v2Tc4_noLitProjMData_instPure [aE] false (fun x hx => by
        rcases List.mem_singleton.mp hx with rfl; exact hNoA) bodyE ds.length hNoB
    have hRec := v2Tc4_trExprS_instList_false G hmE hcl hvPos hwf hNoB1
      (by simp [hlenD']) hlenV'
      (fun i hi => by simpa only [List.getElem_cons_succ] using hargs (i + 1) (Nat.succ_lt_succ hi))
      htr1 hT2
    have hSnoc := instP_false_snoc restE.reverse aE hlcA bodyE 0
    simp only [Nat.zero_add, List.length_reverse] at hSnoc
    rw [List.reverse_cons, ← hSnoc, ← hlenD']
    simpa [VExpr.instList, hlenV', hlenD'] using hRec

/-- Exact multi-argument `LkExpr.instantiatePure 0 argEs.reverse false` ↔ `VExpr.instList argVs`
translation for 19-rule `TrExprCastB (≤ 8)`! -/
theorem v2Tc4_trExprCastB_instList_false {Hsem : SemHierarchy (fun k => k ≤ 8)} {bud env}
    (G : V2NonIndGEnvState Hsem bud env) {lkenv : LkEnv}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hcl : env.Closed) {lps : List LkName} {v : Nat → Nat} (hvPos : ∀ i < lps.length, 1 ≤ v i)
    {Δ : VLCtx} (hwf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      lps.length v Δ.toVCtx) :
    ∀ {doms : List VExpr} {bodyE : LkExpr} {body' : VExpr}
      {argEs : List LkExpr} {argVs : List VExpr} {A : VExpr},
      tcNoLitProjMData bodyE = true →
      doms.length = argEs.length → (hlenV : argVs.length = argEs.length) →
      (∀ (i : Nat) (hi : i < argEs.length),
        tcNoLitProjMData argEs[i] = true ∧ lkExprLC argEs[i] ∧
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ
          argEs[i] (argVs[i]'(hlenV ▸ hi))) →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        (doms.foldl (fun acc d => acc.pushLam none d) Δ) bodyE body' →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx
        (VExpr.apps (VExpr.lams doms body') argVs) A →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ
        (bodyE.instantiatePure 0 argEs.reverse false) (body'.instList argVs)
  | [], bodyE, body', [], [], _, _, _, _, _, hcbB, _ => by
    simpa [lkExpr_instantiatePure_nil, VExpr.instList] using hcbB
  | [], _, _, _ :: _, _, _, _, hlen, _, _, _, _ => by cases hlen
  | _ :: _, _, _, [], _, _, _, hlen, _, _, _, _ => by cases hlen
  | _ :: _, _, _, _ :: _, [], _, _, _, hlen, _, _, _ => by cases hlen
  | d :: ds, bodyE, body', aE :: restE, a' :: restV, A,
      hNoB, hlenD, hlenV, hargs, hcbB, hT => by
    have hlenD' : ds.length = restE.length := Nat.succ.inj hlenD
    have hlenV' : restV.length = restE.length := Nat.succ.inj hlenV
    obtain ⟨hNoA, hlcA, hcbA⟩ := hargs 0 (by simp)
    obtain ⟨_, hT1⟩ := hasTypeCastB_apps_head hmE
      (f := .app (.lam d (VExpr.lams ds body')) a') (args := restV) hT
    obtain ⟨M, hM⟩ := v2ni_get_model Hsem G lps.length v hvPos
    have hwfB := v2ni_ctxWfCastB_to_ctxWfB Hsem G hvPos hM hwf
    obtain ⟨ρ0, hS0⟩ := UnivMetaCrNormSound.gSubRel_id_of_ctxWfB Hsem bud env
      lps.length v G.1 hvPos hM hwfB
    obtain ⟨_, h1, _⟩ := (v2ni_castB_to_topB Hsem G hvPos hM hwf hT1).hasTypeB_l
    obtain ⟨_, _, hf', ha', _⟩ :=
      (v2ni_isDefEqB_gTypeEq_inv Hsem G hvPos hM h1 hS0.to_envRel).1
        (.lam d (VExpr.lams ds body')) a' rfl
    obtain ⟨_, _, _, hBuD, hD, hbody, _⟩ :=
      (v2ni_isDefEqB_gTypeEq_inv Hsem G hvPos hM hf' hS0.to_envRel).2.2.1
        d (VExpr.lams ds body') rfl
    have hf'C := UnivMetaCrNormTop.isDefEqB_to_isDefEqCastB (oc := fun _ _ _ _ _ _ => False) hf'
    have ha'C := UnivMetaCrNormTop.isDefEqB_to_isDefEqCastB (oc := fun _ _ _ _ _ _ => False) ha'
    have hDC := UnivMetaCrNormTop.isDefEqB_to_isDefEqCastB (oc := fun _ _ _ _ _ _ => False) hD
    have hbodyC := UnivMetaCrNormTop.isDefEqB_to_isDefEqCastB (oc := fun _ _ _ _ _ _ => False) hbody
    have haD : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
        lps.length v Δ.toVCtx a' d :=
      v2ni_piDomTransfer Hsem G hvPos hwf hf'C (.lamDF hBuD hDC hbodyC) ha'C
    have hcb1 := trExprCastB_inst1_at_lam hcl hNoA hcbA haD hNoB hcbB
    have hStep1 := v2ni_betaOneSound Hsem G hvPos hwf hT1
    have hHead := isDefEqCastB_apps_head hmE
      (f1 := .app (.lam d (VExpr.lams ds body')) a') (args := restV) hT hStep1
    have hT2 := IsDefEqCastB.trans (.symm hHead) hHead
    rw [vExpr_inst_lams_local a' ds body' 0] at hT2
    have hMapEq : (ds.mapIdx fun i di => di.inst a' (0 + i)) =
        (ds.mapIdx fun i di => di.inst a' i) := by
      rw [List.mapIdx_eq_mapIdx_iff]; intro i _; simp
    rw [hMapEq, Nat.zero_add] at hT2
    have hNoB1 : tcNoLitProjMData (bodyE.instantiatePure ds.length [aE] false) = true :=
      v2Tc4_noLitProjMData_instPure [aE] false (fun x hx => by
        rcases List.mem_singleton.mp hx with rfl; exact hNoA) bodyE ds.length hNoB
    have hRec := v2Tc4_trExprCastB_instList_false G hmE hcl hvPos hwf hNoB1
      (by simp [hlenD']) hlenV'
      (fun i hi => by simpa only [List.getElem_cons_succ] using hargs (i + 1) (Nat.succ_lt_succ hi))
      hcb1 hT2
    have hSnoc := instP_false_snoc restE.reverse aE hlcA bodyE 0
    simp only [Nat.zero_add, List.length_reverse] at hSnoc
    rw [List.reverse_cons, ← hSnoc, ← hlenD']
    simpa [VExpr.instList, hlenV', hlenD'] using hRec

theorem v2Tc4_trExprCastB_mkAppSpine_inv {bud env lkenv lps v Δ} :
    ∀ {f : LkExpr} {args : List LkExpr} {e' : VExpr},
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ
        (lkMkAppSpine f args) e' →
      ∃ (f' : VExpr) (argVs : List VExpr) (hlen : argVs.length = args.length),
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ f f' ∧
        (∀ (i : Nat) (hi : i < args.length),
          TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ
            (args[i]'hi) (argVs[i]'(hlen ▸ hi))) ∧
        e' = VExpr.apps f' argVs := by
  intro f args; induction args generalizing f with
  | nil => intro e' h; exact ⟨e', [], rfl, h, (fun _ hi => by cases hi), rfl⟩
  | cons a rest ih =>
    intro e' h
    obtain ⟨fa', restVs, hlen, hfa, hrest, rfl⟩ := ih h
    cases hfa with
    | app hf ha =>
      refine ⟨_, _ :: restVs, by simp [hlen], hf, fun i hi => ?_, rfl⟩
      cases i with
      | zero => exact ha
      | succ j => exact hrest j (Nat.lt_of_succ_lt_succ hi)

theorem v2Tc4_apps_inj_len {xs ys : List VExpr} {x y : VExpr}
    (hlen : xs.length = ys.length) (heq : VExpr.apps x xs = VExpr.apps y ys) :
    x = y ∧ xs = ys := by
  induction xs generalizing x y ys with
  | nil =>
    have hnil : ys = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hnil; exact ⟨heq, rfl⟩
  | cons a xr ih =>
    cases ys with
    | nil => cases hlen
    | cons b yr =>
      obtain ⟨hApp, hrr⟩ := ih (Nat.succ.inj hlen) heq
      injection hApp with hxy hab
      exact ⟨hxy, by rw [hab, hrr]⟩

private theorem wm_trExprCastB_mkAppSpine {bud env lkenv lps v Δ} :
    ∀ {f : LkExpr} {args : List LkExpr} {f' : VExpr} {argVs : List VExpr}
      (hlen : argVs.length = args.length),
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ f f' →
      (∀ (i : Nat) (hi : i < args.length),
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ
          (args[i]'hi) (argVs[i]'(hlen ▸ hi))) →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ
        (lkMkAppSpine f args) (VExpr.apps f' argVs)
  | _, [], _, [], _, hf, _ => hf
  | _, [], _, _ :: _, hlen, _, _ => by cases hlen
  | _, _ :: _, _, [], hlen, _, _ => by cases hlen
  | f, a :: rest, f', a' :: restVs, hlen, hf, hargs =>
    wm_trExprCastB_mkAppSpine (args := rest) (argVs := restVs) (Nat.succ.inj hlen)
      (.app hf (hargs 0 (by simp))) fun i hi => hargs (i + 1) (Nat.succ_lt_succ hi)

private theorem wm_trExprCastB_mkAppSpine_drop {bud env lkenv lps v Δ}
    {f : LkExpr} {args : List LkExpr} {f' : VExpr} {argVs : List VExpr}
    (hlen : argVs.length = args.length) (m : Nat)
    (hf : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ f f')
    (hargs : ∀ (i : Nat) (hi : i < args.length),
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ
        (args[i]'hi) (argVs[i]'(hlen ▸ hi))) :
    TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ
      (lkMkAppSpine f (args.drop m)) (VExpr.apps f' (argVs.drop m)) :=
  wm_trExprCastB_mkAppSpine (by simp [hlen]) hf fun i hi => by
    simp only [List.getElem_drop]
    exact hargs (m + i) (by simp at hi; omega)

private theorem wm_mkAppSpine_ne_sort :
    ∀ (f a : LkExpr) (rest : List LkExpr) (u : LkLevel),
      lkMkAppSpine (.app f a) rest ≠ .sort u
  | _, _, [], _, h => by cases h
  | f, a, b :: rest, u, h => wm_mkAppSpine_ne_sort (.app f a) b rest u h

/-- Spine-head congruence for `v2SemWhnfRel`
(`eE = lkMkAppSpine f0E args` → `lkMkAppSpine fE args`). -/
theorem v2Tc4_whnfApp_rebuild_rel {bud env lkenv lps v fvSt f0E fE} {args : List LkExpr}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hNoArgs : ∀ a ∈ args, tcNoLitProjMData a = true)
    (hlcArgs : ∀ a ∈ args, lkExprLC a)
    (hNfF0 : lkExprNoFVar (lkMkAppSpine f0E args) = true → lkExprNoFVar f0E = true)
    (hRel : v2SemWhnfRel bud env lkenv lps v fvSt f0E fE) :
    v2SemWhnfRel bud env lkenv lps v fvSt (lkMkAppSpine f0E args) (lkMkAppSpine fE args) := by
  refine ⟨(v2Tc4_noLitProjMData_mkAppSpine_iff fE args).mpr ⟨hRel.1, hNoArgs⟩,
    lkExprLC_mkAppSpine hRel.2.1 (fun i hi => hlcArgs _ (List.getElem_mem hi)),
    fun S hcl hIn id hid => by
      rcases (v2LkExprHasFVar_mkAppSpine_iff fE args).mp hid with hf | ⟨a, ha, hai⟩
      · exact hRel.2.2.1 S hcl
          (fun j hj => hIn j ((v2LkExprHasFVar_mkAppSpine_iff f0E args).mpr (Or.inl hj))) id hf
      · exact hIn id ((v2LkExprHasFVar_mkAppSpine_iff f0E args).mpr (Or.inr ⟨a, ha, hai⟩)),
    fun u hu => by
      cases args with
      | nil => exact hRel.2.2.2.1 u hu
      | cons a rest => exact absurd hu (wm_mkAppSpine_ne_sort f0E a rest u),
    fun hfv h7 => by
      obtain ⟨hf7, ha6⟩ := (v2Sort7Type_mkAppSpine_iff f0E args).mp h7
      have hfvF0 : lkExprNoFVar f0E = false → v2FvStSort7 lps v fvSt := fun hnfF => hfv (by
        cases hE : lkExprNoFVar (lkMkAppSpine f0E args) with
        | false => rfl | true => rw [hNfF0 hE] at hnfF; cases hnfF)
      exact (v2Sort7Type_mkAppSpine_iff fE args).mpr ⟨hRel.2.2.2.2.1 hfvF0 hf7, ha6⟩,
    fun hfv h6 => by
      obtain ⟨hf6, ha6⟩ := (v2Sort6Bound_mkAppSpine_iff f0E args).mp h6
      have hfvF0 : lkExprNoFVar f0E = false → v2FvStSort7 lps v fvSt := fun hnfF => hfv (by
        cases hE : lkExprNoFVar (lkMkAppSpine f0E args) with
        | false => rfl | true => rw [hNfF0 hE] at hnfF; cases hnfF)
      exact (v2Sort6Bound_mkAppSpine_iff fE args).mpr ⟨hRel.2.2.2.2.2.1 hfvF0 hf6, ha6⟩,
    fun Δ e' T hwf hcp htr hcb hT => ?_⟩
  obtain ⟨f0', argVs, hlenV, htrF0, htrArgs, rfl⟩ := trExprS_mkAppSpine_inv htr
  obtain ⟨f0c, argVc, hlenVc, hcbF0, hcbArgs, hEqApps⟩ := v2Tc4_trExprCastB_mkAppSpine_inv hcb
  obtain ⟨rfl, rfl⟩ := v2Tc4_apps_inj_len (hlenV.trans hlenVc.symm) hEqApps
  obtain ⟨_, hf0T⟩ := hasTypeCastB_apps_head hmE hT
  have hcpF0 : lkExprNoFVar f0E = false → v2CtxCompatCastB bud env lkenv lps v fvSt Δ :=
    fun hnfF => hcp (by
      cases hE : lkExprNoFVar (lkMkAppSpine f0E args) with
      | false => rfl
      | true => rw [hNfF0 hE] at hnfF; cases hnfF)
  obtain ⟨f', htrF, hcbF, hdeqF⟩ := hRel.2.2.2.2.2.2 Δ f0' _ hwf hcpF0 htrF0 hcbF0 hf0T
  exact ⟨VExpr.apps f' argVs, trExprS_mkAppSpine hlenV htrF htrArgs,
    wm_trExprCastB_mkAppSpine hlenVc hcbF hcbArgs, isDefEqCastB_apps_head hmE hT hdeqF⟩

/-- Multi-lambda β-reduction soundness on `v2SemWhnfRel`! -/
theorem v2Tc4_whnfApp_beta_rel {Hsem : SemHierarchy (fun k => k ≤ 8)} {bud env lkenv lps v fvSt}
    (G : V2NonIndGEnvState Hsem bud env)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hcl : env.Closed) (hvPos : ∀ i < lps.length, 1 ≤ v i)
    {f0E fE bodyE : LkExpr} {revEs : List LkExpr} {mCnt : Nat}
    (hmPos : 1 ≤ mCnt) (hmLe : mCnt ≤ revEs.length)
    (hNoArgs : ∀ a ∈ revEs, tcNoLitProjMData a = true)
    (hlcArgs : ∀ a ∈ revEs, lkExprLC a)
    (hRel : v2SemWhnfRel bud env lkenv lps v fvSt f0E fE)
    (hPeel : ∀ (Δ : VLCtx) (f' : VExpr),
      TrExprS env lkenv lps Δ fE f' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ fE f' →
      ∃ (doms : List VExpr) (body' : VExpr),
        doms.length = mCnt ∧ f' = VExpr.lams doms body' ∧
        TrExprS env lkenv lps (doms.foldl (fun acc d => acc.pushLam none d) Δ) bodyE body' ∧
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
          (doms.foldl (fun acc d => acc.pushLam none d) Δ) bodyE body')
    (hNoBody : tcNoLitProjMData bodyE = true)
    (hBvrBody : bodyE.structLooseBVarRange ≤ mCnt)
    (hFvBody : ∀ id, v2LkExprHasFVar id bodyE → v2LkExprHasFVar id fE)
    (hS6Body : v2Sort7Type lps v fE → v2Sort6Bound lps v bodyE) :
    let subst := (revEs.drop (revEs.length - mCnt)).take mCnt
    let remRev := revEs.take (revEs.length - mCnt)
    v2SemWhnfRel bud env lkenv lps v fvSt
      (lkMkAppSpine f0E revEs.reverse)
      (lkMkAppSpine (bodyE.instantiatePure 0 subst false) remRev.reverse) := by
  intro subst remRev
  have hSubMem : ∀ a ∈ subst, a ∈ revEs := fun a ha =>
    List.mem_of_mem_drop (List.mem_of_mem_take ha)
  have hRemMem : ∀ a ∈ remRev.reverse, a ∈ revEs := fun a ha =>
    List.mem_of_mem_take (List.mem_reverse.mp ha)
  have hSubLen : subst.length = mCnt := by simp [subst]; omega
  have hNoInst : tcNoLitProjMData (bodyE.instantiatePure 0 subst false) = true :=
    v2Tc4_noLitProjMData_instPure subst false (fun a ha => hNoArgs a (hSubMem a ha)) bodyE 0 hNoBody
  have hlcInst : lkExprLC (bodyE.instantiatePure 0 subst false) := by
    have h0 := lkExpr_instantiatePure_bvr_le (subst := subst) (rev := false)
      (fun a ha => hlcArgs a (hSubMem a ha)) (e := bodyE) (off := 0) (by omega)
    unfold lkExprLC; omega
  have hArgEq : revEs.reverse = subst.reverse ++ remRev.reverse := by
    have hSplit : revEs = remRev ++ subst := by
      have hT : subst = revEs.drop (revEs.length - mCnt) := by
        dsimp only [subst]; exact List.take_of_length_le (by simp; omega)
      rw [hT]; exact (List.take_append_drop _ _).symm
    calc revEs.reverse = (remRev ++ subst).reverse := congrArg List.reverse hSplit
      _ = subst.reverse ++ remRev.reverse := List.reverse_append
  refine ⟨(v2Tc4_noLitProjMData_mkAppSpine_iff _ _).mpr
      ⟨hNoInst, fun a ha => hNoArgs a (hRemMem a ha)⟩,
    lkExprLC_mkAppSpine hlcInst (fun i hi => hlcArgs _ (hRemMem _ (List.getElem_mem hi))),
    fun S hcl hIn id hid => ?_,
    fun u hu => ?_, fun hfv h7 => ?_, fun hfv h6 => ?_, fun Δ e' T hwf hcp htr hcb hT => ?_⟩
  · rcases (v2LkExprHasFVar_mkAppSpine_iff _ _).mp hid with hinst | ⟨a, ha, hai⟩
    · rcases v2LkExprHasFVar_instPure subst false bodyE 0 hinst with hb | ⟨a, ha, hai⟩
      · exact hRel.2.2.1 S hcl
          (fun j hj => hIn j ((v2LkExprHasFVar_mkAppSpine_iff f0E revEs.reverse).mpr (Or.inl hj)))
          id (hFvBody id hb)
      · exact hIn id ((v2LkExprHasFVar_mkAppSpine_iff f0E revEs.reverse).mpr
          (Or.inr ⟨a, List.mem_reverse.mpr (hSubMem a ha), hai⟩))
    · exact hIn id ((v2LkExprHasFVar_mkAppSpine_iff f0E revEs.reverse).mpr
        (Or.inr ⟨a, List.mem_reverse.mpr (hRemMem a ha), hai⟩))
  · cases hrev : revEs.reverse with
    | nil =>
      have := congrArg List.length hrev
      simp only [List.length_reverse, List.length_nil] at this; omega
    | cons a rest =>
      rw [hrev] at hu; exact absurd hu (wm_mkAppSpine_ne_sort f0E a rest u)
  · have ⟨hf07, ha6⟩ := (v2Sort7Type_mkAppSpine_iff f0E revEs.reverse).mp h7
    have ha6Rev : ∀ a ∈ revEs, v2Sort6Bound lps v a := fun a ha =>
      ha6 a (List.mem_reverse.mpr ha)
    have hfvF0 : lkExprNoFVar f0E = false → v2FvStSort7 lps v fvSt := fun hnfF => hfv (by
      cases hE : lkExprNoFVar (lkMkAppSpine f0E revEs.reverse) with
      | false => rfl
      | true =>
        have h1 := (v2Tc4_noFVar_mkAppSpine_iff f0E revEs.reverse).mp hE
        rw [h1.1] at hnfF; cases hnfF)
    have hBody6 := hS6Body (hRel.2.2.2.2.1 hfvF0 hf07)
    exact (v2Sort7Type_mkAppSpine_iff _ _).mpr
      ⟨v2Sort6Bound_to_sort7Type
          (v2Sort6Bound_instPure subst false (fun a ha => ha6Rev a (hSubMem a ha)) 0 hBody6),
       fun a ha => ha6Rev a (hRemMem a ha)⟩
  · have ⟨hf06, ha6⟩ := (v2Sort6Bound_mkAppSpine_iff f0E revEs.reverse).mp h6
    have ha6Rev : ∀ a ∈ revEs, v2Sort6Bound lps v a := fun a ha =>
      ha6 a (List.mem_reverse.mpr ha)
    have hfvF0 : lkExprNoFVar f0E = false → v2FvStSort7 lps v fvSt := fun hnfF => hfv (by
      cases hE : lkExprNoFVar (lkMkAppSpine f0E revEs.reverse) with
      | false => rfl
      | true =>
        have h1 := (v2Tc4_noFVar_mkAppSpine_iff f0E revEs.reverse).mp hE
        rw [h1.1] at hnfF; cases hnfF)
    have hBody6 := hS6Body (hRel.2.2.2.2.1 hfvF0 (v2Sort6Bound_to_sort7Type hf06))
    exact (v2Sort6Bound_mkAppSpine_iff _ _).mpr
      ⟨v2Sort6Bound_instPure subst false (fun a ha => ha6Rev a (hSubMem a ha)) 0 hBody6,
       fun a ha => ha6Rev a (hRemMem a ha)⟩
  · obtain ⟨f0', argVs, hlenV, htrF0, htrArgs, rfl⟩ := trExprS_mkAppSpine_inv htr
    obtain ⟨f0c, argVc, hlenVc, hcbF0, hcbArgs, hEqApps⟩ := v2Tc4_trExprCastB_mkAppSpine_inv hcb
    obtain ⟨rfl, rfl⟩ := v2Tc4_apps_inj_len (hlenV.trans hlenVc.symm) hEqApps
    obtain ⟨_, hf0T⟩ := hasTypeCastB_apps_head hmE hT
    have hcpF0 : lkExprNoFVar f0E = false → v2CtxCompatCastB bud env lkenv lps v fvSt Δ :=
      fun hnfF => hcp (by
        cases hE : lkExprNoFVar (lkMkAppSpine f0E revEs.reverse) with
        | false => rfl
        | true =>
          have h1 := (v2Tc4_noFVar_mkAppSpine_iff f0E revEs.reverse).mp hE
          rw [h1.1] at hnfF; cases hnfF)
    obtain ⟨f', htrF, hcbF, hdeqF⟩ := hRel.2.2.2.2.2.2 Δ f0' _ hwf hcpF0 htrF0 hcbF0 hf0T
    have hAppEq := isDefEqCastB_apps_head hmE hT hdeqF
    have hAppT := IsDefEqCastB.trans (.symm hAppEq) hAppEq
    obtain ⟨doms, body', hdomLen, rfl, htrBody, hcbBody⟩ := hPeel Δ f' htrF hcbF
    have hTakeDrop : argVs = argVs.take mCnt ++ argVs.drop mCnt := (List.take_append_drop _ _).symm
    rw [hTakeDrop, VExpr.apps_append] at hAppT
    obtain ⟨_, hT1⟩ := hasTypeCastB_apps_head hmE hAppT
    have hTakeLen : (argVs.take mCnt).length = mCnt := by simp [hlenV]; omega
    have hBeta1 := beta_many_v2 G hmE hvPos hwf (hdomLen.trans hTakeLen.symm) hT1
    have hBetaAll := isDefEqCastB_apps_head hmE hAppT hBeta1
    rw [← VExpr.apps_append, ← hTakeDrop] at hBetaAll
    have hRevSub : subst.reverse.reverse = subst := List.reverse_reverse subst
    have hTrInst : TrExprS env lkenv lps Δ (bodyE.instantiatePure 0 subst false)
        (body'.instList (argVs.take mCnt)) := by
      rw [← hRevSub]
      refine v2Tc4_trExprS_instList_false G hmE hcl hvPos hwf hNoBody
        (by simp [hdomLen, hSubLen]) (by simp [hTakeLen, hSubLen]) ?_ htrBody hT1
      intro i hi
      have hiM : i < mCnt := by simp [hSubLen] at hi; exact hi
      have hIdxEq : (subst.reverse)[i] = revEs.reverse[i]'(by simp; omega) := by
        have h1 : (subst.reverse ++ remRev.reverse)[i]'(by simp [hSubLen]; omega) =
            subst.reverse[i] := List.getElem_append_left (by simp [hSubLen]; omega)
        rw [← h1]; congr 1; exact hArgEq.symm
      refine ⟨hNoArgs _ (hSubMem _ (List.mem_reverse.mp (List.getElem_mem hi))),
        hlcArgs _ (hSubMem _ (List.mem_reverse.mp (List.getElem_mem hi))), ?_⟩
      rw [hIdxEq, List.getElem_take]; exact htrArgs i (by simp; omega)
    have hCbInst : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ
        (bodyE.instantiatePure 0 subst false) (body'.instList (argVs.take mCnt)) := by
      rw [← hRevSub]
      refine v2Tc4_trExprCastB_instList_false G hmE hcl hvPos hwf hNoBody
        (by simp [hdomLen, hSubLen]) (by simp [hTakeLen, hSubLen]) ?_ hcbBody hT1
      intro i hi
      have hiM : i < mCnt := by simp [hSubLen] at hi; exact hi
      have hIdxEq : (subst.reverse)[i] = revEs.reverse[i]'(by simp; omega) := by
        have h1 : (subst.reverse ++ remRev.reverse)[i]'(by simp [hSubLen]; omega) =
            subst.reverse[i] := List.getElem_append_left (by simp [hSubLen]; omega)
        rw [← h1]; congr 1; exact hArgEq.symm
      refine ⟨hNoArgs _ (hSubMem _ (List.mem_reverse.mp (List.getElem_mem hi))),
        hlcArgs _ (hSubMem _ (List.mem_reverse.mp (List.getElem_mem hi))), ?_⟩
      rw [hIdxEq, List.getElem_take]; exact hcbArgs i (by simp; omega)
    have hDropEq : remRev.reverse = revEs.reverse.drop mCnt := by
      rw [hArgEq, List.drop_append_of_le_length (by simp [hSubLen])]
      simp [hSubLen]
    have hTrRem : TrExprS env lkenv lps Δ
        (lkMkAppSpine (bodyE.instantiatePure 0 subst false) remRev.reverse)
        (VExpr.apps (body'.instList (argVs.take mCnt)) (argVs.drop mCnt)) := by
      rw [hDropEq]; exact trExprS_mkAppSpine_drop hlenV mCnt hTrInst htrArgs
    have hCbRem : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ
        (lkMkAppSpine (bodyE.instantiatePure 0 subst false) remRev.reverse)
        (VExpr.apps (body'.instList (argVs.take mCnt)) (argVs.drop mCnt)) := by
      rw [hDropEq]; exact wm_trExprCastB_mkAppSpine_drop hlenVc mCnt hCbInst hcbArgs
    exact ⟨_, hTrRem, hCbRem, .trans hAppEq hBetaAll⟩

end

/-! ## 3. Store-Backed `lk_lctx_whnf_fvar` -/

private theorem wm_chain_mask_rev {bud env lkenv lps v H_sub} :
    ∀ {es head},
      LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        (lkHeapMaskTwoZone H_sub) head es →
      LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        H_sub head es
  | [], _, h => h
  | (_, .vlam _) :: _, _,
    ⟨dp, np, ip, fp, up, tp, ix, fid, un, tyE, bi, u,
     hc1, hc2, hi, hf, hu, ht, hfv, hlc, hcoh, htr, hbu, hts, hrest⟩ =>
    ⟨dp, np, ip, fp, up, tp, ix, fid, un, tyE, bi, u,
     lkTwoZoneCtor_mask_iff.mp hc1, lkTwoZoneCtor_mask_iff.mp hc2,
     UnivMpzBoundLeReach.liveNatIn_mask_iff.mp hi, liveNameIn_mask_iff.mp hf,
     liveNameIn_mask_iff.mp hu, liveExprIn_mask_iff.mp ht,
     hfv, hlc, hcoh, htr, hbu, hts, wm_chain_mask_rev hrest⟩
  | (_, .vlet _ _) :: _, _,
    ⟨dp, np, ip, fp, up, tp, vp, ix, fid, un, tyE, valE, u,
     hc1, hc2, hi, hf, hu, ht, hv, hfv, hlcT, hlcV, hcohT, hcohV, htrT, htrV, hbu, hts, hvt,
     hrest⟩ =>
    ⟨dp, np, ip, fp, up, tp, vp, ix, fid, un, tyE, valE, u,
     lkTwoZoneCtor_mask_iff.mp hc1, lkTwoZoneCtor_mask_iff.mp hc2,
     UnivMpzBoundLeReach.liveNatIn_mask_iff.mp hi, liveNameIn_mask_iff.mp hf,
     liveNameIn_mask_iff.mp hu, liveExprIn_mask_iff.mp ht, liveExprIn_mask_iff.mp hv,
     hfv, hlcT, hlcV, hcohT, hcohV, htrT, htrV, hbu, hts, hvt, wm_chain_mask_rev hrest⟩

private theorem wm_chain_store_entry {rt : BitVec 64} {m : Mem 64}
    {bud env lkenv lps v fvSt H_sub}
    (hwf : LkHeapWf H_sub) (hinv : LkLiveHeapInv rt H_sub m) :
    ∀ {es head} (fid : LkName),
      LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        H_sub head es →
      v2LiveVLCtxMatchesStore fvSt (lkHeapMaskTwoZone H_sub) head es.length →
      ∀ vd, (some fid, vd) ∈ es →
        ∃ (nds : List LkLctxNode),
          lkLctxChainAt (LiveNatIn H_sub) m nds head ∧
          let decl := lkLctxChainLookup fid.hash fid nds
          decl ≠ 0#64 ∧
          ∃ (idxp fidp unp typ : BitVec 64) (tyE : LkExpr),
            ((∃ bi : LkBinderInfo,
                fvSt fid = some (.cdecl tyE) ∧
                LkTwoZoneCtor H_sub LkPersistMap.empty decl 0 [idxp, fidp, unp, typ]
                  [bi.toU8.toNat.toUInt8]) ∨
             (∃ (valp : BitVec 64) (valE : LkExpr),
                fvSt fid = some (.ldecl tyE valE) ∧ lkExprLC valE ∧
                LkTwoZoneCtor H_sub LkPersistMap.empty decl 1 [idxp, fidp, unp, typ, valp] [] ∧
                LiveExprIn H_sub valp valE)) := by
  have hDetCtor : ∀ {p t1 os1 sc1 t2 os2 sc2},
      LkTwoZoneCtor H_sub LkPersistMap.empty p t1 os1 sc1 →
      LkTwoZoneCtor H_sub LkPersistMap.empty p t2 os2 sc2 →
      t1 = t2 ∧ os1 = os2 ∧ sc1 = sc2 := by
    intro p t1 os1 sc1 t2 os2 sc2 c1 c2
    rcases c1.2.2 with ⟨o1, ho1, ht1, _, hp1⟩ | ⟨_, hp, _⟩
    · rcases c2.2.2 with ⟨o2, ho2, ht2, _, hp2⟩ | ⟨_, hp, _⟩
      · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2; injection hp2 with h1 h2
        exact ⟨ht1.symm.trans ht2, h1, h2⟩
      · cases hp
    · cases hp
  intro es; induction es with
  | nil => intro _ _ _ _ _ h; cases h
  | cons hd tl ih =>
    intro head fid hch hst vd hmem
    rcases hd with ⟨fv?, decl0⟩
    rcases hst with ⟨dpM, npM, fidpM, fidM, typM, tyEM, hcM, hfidM, htyM, hdecM, hstTl⟩
    have hcM' := lkTwoZoneCtor_mask_iff.mp hcM
    have hfidM' := liveNameIn_mask_iff.mp hfidM
    have htyM' := liveExprIn_mask_iff.mp htyM
    have hStep : ∀ {dp np ip fp up tp : BitVec 64} {fid0 : LkName} {tyE : LkExpr}
        {hNode : LkTwoZoneCtor H_sub LkPersistMap.empty head 0 [dp, np]
          (scalarToBytes i64 fid0.hash)}
        {hFid : LiveNameIn H_sub fp fid0} {hFv : fv? = some fid0}
        {hChTl : LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
          lkenv lps v H_sub np tl}
        (hBody :
          (∃ (bi : LkBinderInfo),
            LkTwoZoneCtor H_sub LkPersistMap.empty dp 0 [ip, fp, up, tp] [bi.toU8.toNat.toUInt8] ∧
            fvSt fid0 = some (.cdecl tyE)) ∨
          (∃ (vp : BitVec 64) (valE : LkExpr),
            LkTwoZoneCtor H_sub LkPersistMap.empty dp 1 [ip, fp, up, tp, vp] [] ∧
            LiveExprIn H_sub vp valE ∧ lkExprLC valE ∧ fvSt fid0 = some (.ldecl tyE valE))),
        ∃ (nds : List LkLctxNode),
          lkLctxChainAt (LiveNatIn H_sub) m nds head ∧
          let decl := lkLctxChainLookup fid.hash fid nds
          decl ≠ 0#64 ∧
          ∃ (idxp fidp unp typ : BitVec 64) (tyE : LkExpr),
            ((∃ bi : LkBinderInfo, fvSt fid = some (.cdecl tyE) ∧
                LkTwoZoneCtor H_sub LkPersistMap.empty decl 0 [idxp, fidp, unp, typ]
                  [bi.toU8.toNat.toUInt8]) ∨
             (∃ (valp : BitVec 64) (valE : LkExpr), fvSt fid = some (.ldecl tyE valE) ∧
                lkExprLC valE ∧
                LkTwoZoneCtor H_sub LkPersistMap.empty decl 1 [idxp, fidp, unp, typ, valp] [] ∧
                LiveExprIn H_sub valp valE)) := by
      intro dp np ip fp up tp fid0 tyE hNode hFid hFv hChTl hBody
      obtain ⟨_, hosEq, _⟩ := hDetCtor hNode hcM'
      injection hosEq with hdpEq hnpRest; injection hnpRest with hnpEq _
      subst hdpEq; subst hnpEq
      have hNodeStep : ∀ {hd1 dp1 np1 fp1 : BitVec 64} {fid1 : LkName}
          {t1 : Nat} {os1 : List (BitVec 64)} {sc1 : List UInt8}
          (hN : LkTwoZoneCtor H_sub LkPersistMap.empty hd1 0 [dp1,
            np1] (scalarToBytes i64 fid1.hash))
          (hD : LkTwoZoneCtor H_sub LkPersistMap.empty dp1 t1 os1 sc1)
          (hOs1 : os1[1]? = some fp1) (hF : LiveNameIn H_sub fp1 fid1)
          (ndsTail : List LkLctxNode), lkLctxChainAt (LiveNatIn H_sub) m ndsTail np1 →
          lkLctxChainAt (LiveNatIn H_sub) m
            ({ hashVal := fid1.hash, declPtr := dp1, fvarIdPtr := fp1, fvarName :=
              fid1 } :: ndsTail)
            hd1 := by
        intro hd1 dp1 np1 fp1 fid1 t1 os1 sc1 hN hD hOs1 hF ndsTail hTail
        obtain ⟨_, _, _, _, _, hmN⟩ := liveCtor_sep hinv hN
        obtain ⟨F1, hC0⟩ := liveCtor_field_cell64 hinv hN (i := 0) (by simp)
        obtain ⟨F2, hC1⟩ := liveCtor_field_cell64 hinv hN (i := 1) (by simp)
        have hSc : ∃ R0, (cell64 (hd1 + 24#64) fid1.hash ⋆ R0) m := by
          simp only [List.length_cons, List.length_nil] at hmN
          rw [show hd1 + BitVec.ofNat 64 (8 + (0 + 1 + 1) * 8) = hd1 + 24#64 from rfl] at hmN
          exact ⟨_, by change (bytes (hd1 + 24#64) (scalarToBytes i64 fid1.hash) ⋆ _) m; fperm hmN⟩
        have hFpC : ∃ R0, (cell64 (dp1 + 16#64) fp1 ⋆ R0) m := by
          have h1lt : 1 < os1.length := by
            cases hlen1 : os1.length with
            | zero => rw [List.getElem?_eq_none (by omega)] at hOs1; cases hOs1
            | succ n =>
              cases n with
              | zero => rw [List.getElem?_eq_none (by omega)] at hOs1; cases hOs1
              | succ _ => omega
          obtain ⟨F3, hF3⟩ := liveCtor_field_cell64 hinv hD (i := 1) h1lt
          have hEqFp : os1[1]'h1lt = fp1 := by
            rw [List.getElem?_eq_getElem h1lt] at hOs1; exact Option.some.inj hOs1
          rw [hEqFp] at hF3
          exact ⟨F3, by simpa only [show dp1 + BitVec.ofNat 64 (8 + 8 * 1) = dp1 + 16#64 from rfl]
            using hF3⟩
        exact ⟨hN.1, hN.2.1, hSc,
          ⟨F1, by simpa only [show hd1 + BitVec.ofNat 64 (8 + 0 * 8) = hd1 + 8#64 from rfl,
            List.getElem_cons_zero] using hC0⟩,
          hFpC, liveNameIn_to_lkNameMemAt hinv hF,
          np1, F2, by simpa only [show hd1 + BitVec.ofNat 64 (8 + 1 * 8) = hd1 + 16#64 from rfl,
            List.getElem_cons_succ, List.getElem_cons_zero] using hC1,
          hTail⟩
      have hNodeStepCur : ∀ (ndsTail : List LkLctxNode),
        lkLctxChainAt (LiveNatIn H_sub) m ndsTail np →
          lkLctxChainAt (LiveNatIn H_sub) m
            ({ hashVal := fid0.hash, declPtr := dp, fvarIdPtr := fp, fvarName := fid0 } :: ndsTail)
            head := fun ndsTail hTail => by
        rcases hBody with ⟨_, hdc, _⟩ | ⟨_, _, hdc, _, _, _⟩
        · exact hNodeStep hNode hdc rfl hFid ndsTail hTail
        · exact hNodeStep hNode hdc rfl hFid ndsTail hTail
      by_cases hEqFid : fid0 = fid
      · subst hEqFid
        obtain ⟨ndsTl, hTlAt⟩ : ∃ ndsTl, lkLctxChainAt (LiveNatIn H_sub) m ndsTl np := by
          have hchA : ∀ (es1 : List (Option LkName × VLocalDecl)) (h1 : BitVec 64),
              LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                lkenv lps v H_sub h1 es1 →
              ∃ nds1, lkLctxChainAt (LiveNatIn H_sub) m nds1 h1 := by
            intro es1; induction es1 with
            | nil =>
              intro h1 hnil
              exact ⟨[], by
                simp [lkLctxChainAt]; exact Or.inr (by rw [hnil]; decide)⟩
            | cons e1 rest1 ihr =>
              intro h1 h1c
              rcases e1 with ⟨_, d1⟩
              cases d1 with
              | vlam _ =>
                rcases h1c with ⟨dp1, np1, _, fp1, _, _, _, f1, _, _, _, _, hN1, hD1, _, hF1, _, _,
                  _, _, _, _, _, _, hR1⟩
                obtain ⟨ndsR, hndsR⟩ := ihr np1 hR1
                exact ⟨_, hNodeStep hN1 hD1 rfl hF1 ndsR hndsR⟩
              | vlet _ _ =>
                rcases h1c with ⟨dp1, np1, _, fp1, _, _, _, _, f1, _, _, _, _, hN1, hD1, _, hF1, _,
                  _, _, _, _, _, _, _, _, _, _, _, _, hR1⟩
                obtain ⟨ndsR, hndsR⟩ := ihr np1 hR1
                exact ⟨_, hNodeStep hN1 hD1 rfl hF1 ndsR hndsR⟩
          exact hchA tl np hChTl
        refine ⟨{ hashVal := fid0.hash, declPtr := dp, fvarIdPtr := fp, fvarName := fid0 } :: ndsTl,
          hNodeStepCur ndsTl hTlAt, ?_⟩
        simp only [lkLctxChainLookup, beq_self_eq_true, ↓reduceIte]
        rcases hBody with ⟨bi, hdc, hfvS⟩ | ⟨vp, valE, hdc, hvalL, hlcV, hfvS⟩
        · exact ⟨hdc.1, ip, fp, up, tp, tyE, Or.inl ⟨bi, hfvS, hdc⟩⟩
        · exact ⟨hdc.1, ip, fp, up, tp, tyE, Or.inr ⟨vp, valE, hfvS, hlcV, hdc, hvalL⟩⟩
      · have hmemTl : (some fid, vd) ∈ tl := by
          rcases List.mem_cons.mp hmem with hEq | hTl
          · injection hEq with hfEq _; rw [hFv] at hfEq; injection hfEq with hff
            exact absurd hff.symm hEqFid
          · exact hTl
        obtain ⟨ndsTl, hTlAt, hD0, hRest⟩ := ih (head := np) fid hChTl hstTl vd hmemTl
        refine ⟨{ hashVal := fid0.hash, declPtr := dp, fvarIdPtr := fp, fvarName := fid0 } :: ndsTl,
          hNodeStepCur ndsTl hTlAt, ?_⟩
        have hbf : (fid0 == fid) = false := beq_eq_false_iff_ne.mpr hEqFid
        simp only [lkLctxChainLookup, hbf, Bool.false_eq_true, ↓reduceIte, ite_self]
        exact ⟨hD0, hRest⟩
    cases decl0 with
    | vlam ty' =>
      rcases hch with ⟨dp, np, ip, fp, up, tp, _, fid0, _, tyE, bi, _,
        hNode, hdc, _, hFid, _, hTy, hFv, _, _, _, _, _, hChTl⟩
      obtain ⟨_, hosEq, _⟩ := hDetCtor hNode hcM'
      injection hosEq with hdpEq _; subst hdpEq
      have hfvS : fvSt fid0 = some (.cdecl tyE) := by
        rcases hdecM with ⟨_, _, _, hdcM, hfvM⟩ | ⟨_, _, _, _, hdcM, _, _⟩
        · obtain ⟨_, hosD, _⟩ := hDetCtor hdc (lkTwoZoneCtor_mask_iff.mp hdcM)
          injection hosD with _ h1; injection h1 with hfpEq h2; injection h2 with _ h3
          injection h3 with htpEq _; subst hfpEq; subst htpEq
          rw [liveNameIn_func hwf hFid hfidM', liveExprIn_func hwf hTy htyM']; exact hfvM
        · obtain ⟨htEq, _, _⟩ := hDetCtor hdc (lkTwoZoneCtor_mask_iff.mp hdcM); cases htEq
      exact hStep (hNode := hNode) (hFid := hFid) (hFv := hFv) (hChTl := hChTl)
        (Or.inl ⟨bi, hdc, hfvS⟩)
    | vlet ty' val' =>
      rcases hch with ⟨dp, np, ip, fp, up, tp, vp, _, fid0, _, tyE, valE, _,
        hNode, hdc, _, hFid, _, hTy, hVal, hFv, _, hlcV, _, _, _, _, _, _, _, hChTl⟩
      obtain ⟨_, hosEq, _⟩ := hDetCtor hNode hcM'
      injection hosEq with hdpEq _; subst hdpEq
      have hfvS : fvSt fid0 = some (.ldecl tyE valE) := by
        rcases hdecM with ⟨_, _, _, hdcM, _⟩ | ⟨_, _, vpM, valEM, hdcM, hvalM, hfvM⟩
        · obtain ⟨htEq, _, _⟩ := hDetCtor hdc (lkTwoZoneCtor_mask_iff.mp hdcM); cases htEq
        · obtain ⟨_, hosD, _⟩ := hDetCtor hdc (lkTwoZoneCtor_mask_iff.mp hdcM)
          injection hosD with _ h1; injection h1 with hfpEq h2; injection h2 with _ h3
          injection h3 with htpEq h4; injection h4 with hvpEq _
          subst hfpEq; subst htpEq; subst hvpEq
          rw [liveNameIn_func hwf hFid hfidM', liveExprIn_func hwf hTy htyM',
            liveExprIn_func hwf hVal (liveExprIn_mask_iff.mp hvalM)]
          exact hfvM
      exact hStep (hNode := hNode) (hFid := hFid) (hFv := hFv) (hChTl := hChTl)
        (Or.inr ⟨vp, valE, hdc, hVal, hlcV, hfvS⟩)

private theorem wm_noMData_of_all_depth0 {H : LkHeapMap}
    (hAll : ∀ p e, LiveExprIn H p e → TypeChecker.EngineWpFullCic.lkMDataDepth e = 0) :
    ∀ {e : LkExpr} {p : BitVec 64}, LiveExprIn H p e → lkExprNoMData e = true
  | .bvar _, _, _ | .fvar _, _, _ | .mvar _, _, _ | .sort _, _, _ | .const _ _, _, _
  | .lit _, _, _ => rfl
  | .mdata _ _, p, he => by
    have h0 := hAll p _ he; simp [TypeChecker.EngineWpFullCic.lkMDataDepth] at h0
  | .app _ _, _, ⟨_, _, _, hf, ha⟩ => by
    simp [lkExprNoMData, wm_noMData_of_all_depth0 hAll hf, wm_noMData_of_all_depth0 hAll ha]
  | .lam _ _ _ _, _, ⟨_, _, _, _, _, hd, hb⟩ | .forallE _ _ _ _, _, ⟨_, _, _, _, _, hd, hb⟩ => by
    simp [lkExprNoMData, wm_noMData_of_all_depth0 hAll hd, wm_noMData_of_all_depth0 hAll hb]
  | .letE _ _ _ _ _, _, ⟨_, _, _, _, _, _, ht, hv, hb⟩ => by
    simp [lkExprNoMData, wm_noMData_of_all_depth0 hAll ht, wm_noMData_of_all_depth0 hAll hv,
      wm_noMData_of_all_depth0 hAll hb]
  | .proj _ _ _, _, ⟨_, _, _, _, _, _, hc⟩ => by
    simp only [lkExprNoMData]; exact wm_noMData_of_all_depth0 hAll hc

public section

/-- Store-backed `lk_lctx_whnf_fvar` on `v2TcSemInvB`: whenever `r ≠ 0#64`, returns BOTH
`LiveExprIn H' r valE` AND `v2SemWhnfRel bud env cfg.lkenv lps v fvSt (.fvar id) valE`! -/
theorem v2Sem_lctxWhnfFvar_store_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k e id e' A_ty m} {Q : Post [i64]}
    (hM0 : cfg.M = 0) (hUses : EnvUsesOnlyDeclared env)
    (hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env) (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (he : LiveExprIn H e (.fvar id))
    (hlu : vLCtxLookupFVar Δ.entries id = some e')
    (hT : HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx e' A_ty)
    (hQ : ∀ r H' m', LkHeapExt H H' →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
          H' (if r = 0#64 then R else rcAdd1 R r) A F Δ k m') →
      (r ≠ 0#64 → ∃ valE val',
        LiveExprIn H' r valE ∧ TrExprS env cfg.lkenv lps Δ valE val' ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx val' A_ty ∧
        v2SemWhnfRel bud env cfg.lkenv lps v fvSt (.fvar id) valE) →
      Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_lctx_whnf_fvar" [i64, i64] [i64]
      (cfg.tc + 8#64, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmemΔ : ∃ vd, (some id, vd) ∈ Δ.entries := by
    have go : ∀ (es : List (Option LkName × VLocalDecl)) {e0 : VExpr},
        vLCtxLookupFVar es id = some e0 → ∃ vd, (some id, vd) ∈ es := by
      intro es; induction es with
      | nil => intro _ h; cases h
      | cons hd tl ih =>
        rcases hd with ⟨nm, d⟩
        cases nm with
        | none =>
          cases d with
          | vlam _ =>
            intro _ h; dsimp only [vLCtxLookupFVar] at h
            cases htl : vLCtxLookupFVar tl id with
            | none => rw [htl] at h; cases h
            | some e1 => obtain ⟨vd, hvd⟩ := ih htl; exact ⟨vd, List.mem_cons_of_mem _ hvd⟩
          | vlet _ _ =>
            intro _ h; obtain ⟨vd, hvd⟩ := ih h; exact ⟨vd, List.mem_cons_of_mem _ hvd⟩
        | some nm0 =>
          cases d with
          | vlam _ =>
            intro _ h; dsimp only [vLCtxLookupFVar] at h
            by_cases heq : (nm0 == id) = true
            · have : nm0 = id := beq_iff_eq.mp heq; subst this; exact ⟨_, List.mem_cons_self⟩
            · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
              cases htl : vLCtxLookupFVar tl id with
              | none => rw [htl] at h; cases h
              | some e1 => obtain ⟨vd, hvd⟩ := ih htl; exact ⟨vd, List.mem_cons_of_mem _ hvd⟩
          | vlet _ _ =>
            intro _ h; dsimp only [vLCtxLookupFVar] at h
            by_cases heq : (nm0 == id) = true
            · have : nm0 = id := beq_iff_eq.mp heq; subst this; exact ⟨_, List.mem_cons_self⟩
            · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨vd, hvd⟩ := ih h; exact ⟨vd, List.mem_cons_of_mem _ hvd⟩
    exact go Δ.entries hlu
  obtain ⟨vd, hvd⟩ := hmemΔ
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hWhnfFvar
  dsimp only [lkLctxWhnfFvarSpec, lkLctxGetLetValueSpec, lkLctxFindDeclFvarSpec, lkCps]
  have hhm := hm
  rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, nodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub,
    hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf,
    hfl, herr0, _, _, _, hlen, hch, hlp, hng, hngIdx, hmem,
    hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  have hinvSub := UnivMpzBoundLeCache.lkLiveHeapInv_of_sub
    (lkTwoZoneExt_to_liveHeapInv hmem hcsSz) hSub.1
  have hwfSub : LkHeapWf H_sub := lkHeapStrictSub_wf hSub hwf
  have heSub : LiveExprIn H_sub e (.fvar id) := liveExprIn_mask_iff.mp (hH ▸ he)
  have heP := liveExpr_ptr_props heSub
  have hnotBad : ¬ (cfg.tc + 8#64 = 0#64 ∨ e = 0#64 ∨ isTaggedScalar e = true) := fun h =>
    h.elim cfg.tc8Ne (fun h1 => h1.elim heP.1 (fun h2 => by rw [heP.2.1] at h2; cases h2))
  rw [ite_eq_right hnotBad]
  rcases heSub with ⟨fidp, hcF, hfidSub⟩
  obtain ⟨hdrF, RF0, hTagF, _, _, hmF0⟩ := liveCtor_sep hinvSub hcF
  have hTagF1 : hdrF.tag = 1#8 := BitVec.eq_of_toNat_eq (by simpa using hTagF)
  refine ⟨hdrF, _, by fperm hmF0, ?_⟩
  rw [ite_eq_right (by rw [hTagF1]; decide)]
  obtain ⟨RF1, hFidCell⟩ := liveCtor_field_cell64 hinvSub hcF (i := 0) (by simp)
  refine ⟨fidp, RF1, hFidCell, ?_⟩
  have hfidNe : fidp ≠ 0#64 := by
    cases id with
    | anonymous => rw [hfidSub]; decide
    | str _ _ => rcases hfidSub with ⟨_, _, hnc, _, _⟩; exact hnc.1
    | num _ _ => rcases hfidSub with ⟨_, _, hnc, _, _⟩; exact hnc.1
  dsimp only [lkLctxFindDeclSpec]
  rw [ite_eq_right (fun h => h.elim cfg.tc8Ne hfidNe)]
  obtain ⟨nds, hchainAt, hd0, idxp, fidp0, unp, typ, tyE, hCase⟩ :=
    wm_chain_store_entry hwfSub hinvSub id (wm_chain_mask_rev hsem5) hsem9 vd hvd
  have hlcMem : ∃ Rctx,
      (lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆ Rctx) m := by
    unfold msTcFixedMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨Rctx, hRctx⟩ := hlcMem
  refine ⟨LiveNatIn H_sub, id, dyn.head, dyn.numIdx, cfg.pool, nds, Rctx,
    lkNatPairCompat_of_liveHeapInv hinvSub hSub.2.1, lkNameMemAt_det_of_wf hwfSub,
    liveNameIn_to_lkNameMemAt hinvSub hfidSub, hRctx, hchainAt, ?_⟩
  rw [ite_eq_right hd0]
  rcases hCase with ⟨bi, _, hdc⟩ | ⟨valp, valE, hfvS, hlcV, hdc, hvalSub⟩
  · obtain ⟨hdrD, _, hTagD, _, _, hmD⟩ := liveCtor_sep hinvSub hdc
    have hTagD0 : hdrD.tag = 0#8 := BitVec.eq_of_toNat_eq (by simpa using hTagD)
    dsimp only [lkCps, lkObjTagSpec]; rw [ite_eq_right (by rw [hdc.2.1]; decide)]
    refine ⟨hdrD, _, by fperm hmD, ?_⟩
    rw [ite_eq_left (by rw [hTagD0]; decide)]
    exact hQ 0#64 H m (LkHeapExt.refl H) (fun _ => by rw [ite_eq_left rfl]; exact hhm)
      fun h => absurd rfl h
  · obtain ⟨hdrD, _, hTagD, _, _, hmD⟩ := liveCtor_sep hinvSub hdc
    have hTagD1 : hdrD.tag = 1#8 := BitVec.eq_of_toNat_eq (by simpa using hTagD)
    dsimp only [lkCps, lkObjTagSpec]; rw [ite_eq_right (by rw [hdc.2.1]; decide)]
    refine ⟨hdrD, _, by fperm hmD, ?_⟩
    rw [ite_eq_right (by rw [hTagD1]; decide)]
    obtain ⟨Rv, hmV⟩ := liveCtor_field_cell64 hinvSub hdc (i := 4) (by simp)
    dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hmV
    have hoff : lkLctxChainLookup id.hash id nds + 8#64 + ((4#32 : BitVec 32).setWidth 64 <<< 3) =
        lkLctxChainLookup id.hash id nds + BitVec.ofNat 64 (8 + 4 * 8) := by
      rw [BitVec.add_assoc]; rfl
    refine ⟨valp, Rv, by rw [hoff]; exact hmV, ?_⟩
    dsimp only
    have hv0 : valp ≠ 0#64 := liveExprIn_ne_zero hvalSub
    rw [ite_eq_right hv0]
    let R_loc := fun p => msLocRc dyn cs R_pin ngPfx p + R_ext p
    have hSt0 : LkAlgHeapInvLe cfg.M H_real (fun p => R_loc p + rcFull cfg.R_env R p) :=
      v2AlgLe_of_parts hwf hnd hmd hmpz hmpzLe hcsSz hrc hLive
    have hpayWf0 := v2Sem_twoZoneExt_payWf hmem
    have hvalR : LkLiveObjAtH H_real valp :=
      liveExprIn_liveObjAtH (liveExprIn_mono (lkHeapStrictSub_le hSub) hvalSub)
    refine lkAlgLe_inc hSt0 hvalR hmem fun m' hle hRc' hm' => ?_
    have hEq : (fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R valp) q) =
        rcAdd1 (fun q => R_loc q + rcFull cfg.R_env R q) valp := by
      funext q; unfold rcFull rcAdd1; dsimp only; split <;> omega
    have hB' : LkHeapMpzBoundWfOnReach (H_real.incAtN valp 1)
        (rcSupp (rcAdd1 (fun q => R_loc q + rcFull cfg.R_env R q) valp)) :=
      v2Sem_mpzOnReach_incAtN hSub hwf hpayWf0 hmpzLe (liveExprIn_liveObjAtH hvalSub)
    let H_sub' := lkHeapUnionReach H_sub (H_real.incAtN valp 1)
      (rcSupp (rcAdd1 (fun q => R_loc q + rcFull cfg.R_env R q) valp))
    have hSub' := lkHeapUnionReach_strictSub hSub hnd hRc'.1 hle hB'
    have hextH : LkHeapExt H (lkHeapMaskTwoZone H_sub') := by
      rw [hH]; exact lkHeapExt_mask (lkHeapUnionReach_ext hSub
        (UnivTcDefEqDeltaWpRc.lkHeapExt_of_incAtN H_real valp))
    have hAllD0 : ∀ p e0, LiveExprIn H_real p e0 →
        TypeChecker.EngineWpFullCic.lkMDataDepth e0 = 0 := fun p e0 he0 =>
      Nat.le_zero.mp (hM0 ▸ (hmd p e0 he0).1)
    have hNoMdV : lkExprNoMData valE = true :=
      wm_noMData_of_all_depth0 hAllD0 (liveExprIn_mono (lkHeapStrictSub_le hSub) hvalSub)
    obtain ⟨_, _, _, _, _, val', _, _, htrVal, _, _, _, hEqEV⟩ :=
      hsem6 id (.ldecl tyE valE) e' hfvS hlu
    have hEqA := IsDefEqCastB.defeq_cast hEqEV hT
    have hValT : HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        Δ.toVCtx val' A_ty := .trans (.symm hEqA) hEqA
    have hNoV : tcNoLitProjMData valE = true :=
      v2Tc4_noLitProjMData_of_hasType hUses hNoSh hLkNi hsem4 hNoMdV htrVal hValT
    have hRel : v2SemWhnfRel bud env cfg.lkenv lps v fvSt (.fvar id) valE := by
      refine ⟨hNoV, hlcV,
        fun S hcl hIn j hj =>
          (hcl.2 id tyE valE hfvS (hIn id rfl)).2 j hj,
        (fun _ h => by cases h),
        fun hfv _ => (hfv rfl |>.2 id tyE valE hfvS).2 |> v2Sort6Bound_to_sort7Type,
        fun hfv _ => (hfv rfl |>.2 id tyE valE hfvS).2,
        fun Δ0 e0' T0 _ hcp0 htr0 _ hT0 => ?_⟩
      cases htr0 with
      | fvar hlu0 =>
        obtain ⟨_, _, _, _, _, v0', _, _, htrV0, _, _, _, hEq0⟩ :=
          (hcp0 (by rfl)).1 id (.ldecl tyE valE) e0' hfvS hlu0
        have hcbV0 := ((hcp0 (by rfl)).2 id (.ldecl tyE valE) e0' hfvS hlu0).2 v0' htrV0
        exact ⟨v0', htrV0, hcbV0, .defeq_cast hEq0 hT0⟩
    exact hQ valp (lkHeapMaskTwoZone H_sub') m' hextH (fun hD' => by
      rw [ite_eq_right hv0]
      exact v2Sem_repack_sameMeta extMono hmF hAF hFr hmExt hmEnv hRaw hSub hdisjRE hdisjRC
        hdisjEC hdisjBA hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx hsem1 hsem2 hsem3
        hsem4 hsem5 hsem6 hsem7 hsem8 hsem9 hle.to_on (hEq.symm ▸ hRc') (hEq.symm ▸ hSub') hm'
        hD')
      fun _ => ⟨valE, val', liveExprIn_mono hextH.1 (hH ▸ liveExprIn_mask_iff.mpr hvalSub),
        htrVal, hValT, hRel⟩

end

#assert_std3 v2Tc4_noFVar_of_trExprS_empty
#assert_std3 v2Tc4_noLitProjMData_mkAppSpine_iff
#assert_std3 v2Tc4_noFVar_mkAppSpine_iff
#assert_std3 v2Tc4_noLitProjMData_instPure
#assert_std3 v2Tc4_noFVar_instPure
#assert_std3 v2Tc4_trExprS_instList_false
#assert_std3 v2Tc4_trExprCastB_instList_false
#assert_std3 v2Tc4_trExprCastB_mkAppSpine_inv
#assert_std3 v2Tc4_apps_inj_len
#assert_std3 v2Tc4_whnfApp_rebuild_rel
#assert_std3 v2Tc4_whnfApp_beta_rel
#assert_std3 v2Sem_lctxWhnfFvar_store_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2WhnfMeta
