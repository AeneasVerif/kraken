/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4DischargeBridge
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 1: Non-Inductive CIC Metatheory & Cache Algebra
(`SingleFile/UnivV2Tc4Part2Meta`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Positive-Valuation `tcOkValPos3` & `v2Tc4PosEntrySoundLe`:**
   bridges `hvPos : ∀ i < lps.length, 1 ≤ v i` (required by `V2NonIndGEnvState boundedHierarchy8`)
   to full `tcOkVal3` (`∀ x ∈ us, x ≤ 3`, including `0`s!) via `v2LiftPosVal` +
   `isDefEqCastB_down_val` + `SfBudDownClosed`!
2. **Non-Inductive Glued-Model CIC Combinators:**
   - `v2Tc4_lam_inv`, `v2Tc4_type_uniq_castB`, `v2Tc4_type_uniq_sort`, `v2Tc4_pi_inj_castB`,
   - `v2Tc4_ctx_usesOnlyDeclared`, `v2Tc4_noLitProjMData_of_hasType`,
   - `v2Tc4_not_kernelHook_const`, `v2Tc4_nonInd_not_ind_ctor_rec`,
   - `v2Tc4_exprEqv_sound`, `v2Tc4_const_delta_raw_defeq`,
   - `v2Tc4_not_genFresh0_of_trExprS`, `v2Tc4_trExprS_of_noFVar_empty`.
3. **7-Cache Semantic Monotonicity Algebra (`v2TcSemCachesValid`):**
   - `v2TcFVarStoreWf_ng_mono`, `v2TcFVarStoreWf_extend`,
   - `v2TcSemWhnfMapValid_mono`, `v2TcSemCachesValid_mono`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Meta

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsTwoZoneExt Core.Spec Core.Expr Core.ProofsTwoZone
open Core.ProofsCoreAlgExprMap (LkExprMapEntryVal)
open Env.Spec Env.DeclCicBridge
open TypeChecker.EngineWpFullCic (lkMDataDepth)
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open UnivHeapDen hiding LkHeapDen
open UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open UnivTcCicEnvWpBase (SfFVarDecl SfFVarStore trExprS_of_eqv trExprS_weaken_empty)
open UnivTcCicEnvWpCacheBase (lkExpr_eqv_symm)
open UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open UnivTcCicUnifiedWpBase (SfCtxCompatCastB sfCtxCompatCastB_of_storeLe LiveVLCtxChainWfCastB)
open UnivTcWhnfDeepWpBase (rcSupp rcFull LkHeapMpzWf LkRcInv)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcDefEqDeltaWpBase (LiveFootprint LkHeapNoDanglingH LkLiveObjAtH)
open UnivTcTotalTermBase (SfTcMemSafeCfg SfMemSafeCachesWf LiveLctxChainMemSafe)
open UnivTcTotalTermEnv (AllocFramedIn msLocRc)
open UnivAlgNatRecWpBase (LkHeapMpzBoundLe LkAlgHeapInvLe)
open UnivMpzBoundLeBase (LkHeapStrictSub RawBaseFramedIn SfEnvCovPinned msTcFixedMem)
open UnivMpzBoundLeReach (SfTcMemSafeInvAtMemReachCleanEx lkHeapMaskTwoZone
  lkTwoZoneCtor_mask_iff liveNameIn_mask_iff liveExprIn_mask_iff)
open UnivTcFullCicBase
open UnivTcInferCastBWpBase (TrExprCastB)
open UnivTcFullCicCastEnv (TrEnvCastB)
open UnivMetaCrNormTop (isDefEqB_to_isDefEqCastB)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivV2DriverWpDeclStep (lkSfV2AdOpsRoMatch)
open UnivV2TcTriadCloseInv
open UnivV2TcTriadCloseWalk
open UnivV2Tc4DischargeMeta
open UnivV2Tc4DischargeMetaCr
open UnivV2Tc4DischargeInv
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2Meta leaked arch imports: {arch.toList}"

public section

/-! ## 1. Positive-Valuation `tcOkValPos3` & `v2Tc4PosEntrySoundLe` -/

/-- Strictly positive bounded-3 universe parameter valuation list (`1 ≤ x ≤ 3`), bridging
glued-model `hvPos` and full `tcOkVal3` via `isDefEqCastB_down_val`! -/
@[expose] def tcOkValPos3 (us : List Nat) : Prop :=
  ∀ x ∈ us, 1 ≤ x ∧ x ≤ 3

theorem tcOkValPos3_to_tcOkVal3 {us : List Nat} (h : tcOkValPos3 us) : tcOkVal3 us :=
  fun x hx => (h x hx).2

theorem tcOkValPos3_nonEmpty (lps : List LkName) :
    ∃ us, us.length = lps.length ∧ tcOkValPos3 us :=
  ⟨List.replicate lps.length 1, List.length_replicate, fun _ hx => by
    rw [List.mem_replicate] at hx; rw [hx.2]; exact ⟨Nat.le_refl 1, by decide⟩⟩

theorem tcOkValPos3_hvPos {us : List Nat} (h : tcOkValPos3 us) :
    ∀ i < us.length, 1 ≤ (fun j => us.getD j 0) i := by
  intro i hi
  simp only [List.getD, List.getElem?_eq_getElem hi]
  exact (h (us[i]'hi) (List.getElem_mem hi)).1

/-- Upgrade ANY `tcOkValPos3`-quantified `IsDefEqCastB` judgment to FULL `tcOkVal3` (including `0`s)
using `SfBudDownClosed` + `isDefEqCastB_down_val`! -/
theorem tcOkValPos3_down_castB {bud : VBudget} {env : Spec.VEnv} {U : Nat}
    {Γ : List VExpr} {e1 e2 T : VExpr}
    (hDown : SfBudDownClosed bud)
    (hPos : ∀ us, us.length = U → tcOkValPos3 us →
      IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U
        (fun i => us.getD i 0) Γ e1 e2 T) :
    ∀ us, us.length = U → tcOkVal3 us →
      IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U
        (fun i => us.getD i 0) Γ e1 e2 T := by
  intro us hlen h3
  let us2 := us.map (Nat.max 1)
  have hlen2 : us2.length = U := by simp [us2, hlen]
  have hpos2 : tcOkValPos3 us2 := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact ⟨Nat.le_max_left 1 x, Nat.max_le.mpr ⟨by decide, h3 x hx⟩⟩
  have hle : ∀ i, us.getD i 0 ≤ us2.getD i 0 := fun i => by
    simp only [List.getD, us2, List.getElem?_map]
    cases us[i]? with
    | none => exact Nat.le_refl 0
    | some x => exact Nat.le_max_right 1 x
  exact isDefEqCastB_down_val hDown hle (hPos us2 hlen2 hpos2)

/-- Positive-valuation 4-entry compiled TC contract (`v2Tc4PosEntrySoundLe`): identical to
`v2ModeVTc4EntrySoundLe`, adding `(∀ i < lps.length, 1 ≤ v i)` on each of the 4 entries so
`V2NonIndGEnvState boundedHierarchy8` applies unconditionally; upgrades to FULL `tcOkVal3`
(including `0`s!) via `tcOkValPos3_down_castB`! -/
@[expose] def v2Tc4PosEntrySoundLe (ro : RoState) (Γ2 : Env) : Prop :=
  ∀ (rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc : BitVec 64)
    (budSub bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv) (v : Nat → Nat)
    (R_keep : BitVec 64 → Nat) (F_out0 : Mem 64 → Prop),
    let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
    rt ≠ 0#64 → ctxRaw ≠ 0#64 → opsRaw ≠ 0#64 → opsRaw + 48#64 ≠ 0#64 → tc ≠ 0#64 →
    tc + 8#64 ≠ 0#64 →
    lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
    WFStd3CastB (fun k => k ≤ 8) budSub bud env oc →
    TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv →
    TcCastMeta (fun k => k ≤ 8) bud env oc lkenv →
    V2NonIndGEnvState boundedHierarchy8 bud env →
    SfBudDownClosed bud →
    SfBudAll3ArityOk bud env →
    SfBudAll3DefEqOk bud env →
    EnvFreshAligned lkenv env →
    EnvUsesOnlyDeclared env →
    v2TcEnvNoKernelHookShadow lkenv env →
    v2TcLkEnvNonIndBound8 lkenv →
    lkenv.quotInit = false →
    (∀ i, v i ≤ 3) →
    -- 1. `lk_tc_check`:
    (∀ {H1 : LkHeapMap} {lps : List LkName} {ePtr lpPtr : BitVec 64} {eE : LkExpr} {m1 : Mem 64},
      (∀ i < lps.length, 1 ≤ v i) →
      v2ModeVTcInvHLe ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env oc lkenv
        lps v true R_keep F_out0 H1 0#64 m1 →
      LiveFootprint H1 (HeapReach H1 (rcSupp R_keep)) →
      HeapReach H1 (rcSupp R_keep) ePtr → LiveExprIn H1 ePtr eE →
      HeapReach H1 (rcSupp R_keep) lpPtr → LiveLpsIn H1 lpPtr lps → lps.Nodup →
      tcBound8Expr eE = true → lkExprLC eE →
      LkExprLevelsBound (fun k => k ≤ 8) bud env lps v eE →
      Γ2 "lk_tc_check" [i64, i64, i64] [i64] (tc, ePtr, lpPtr, ()) m1
        (fun (r, ()) m2 => ∃ H',
          LkHeapLeOn (HeapReach H1 (rcSupp R_keep)) H1 H' ∧
          v2ModeVTcInvHLe ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env oc
            lkenv lps v false R_keep F_out0 H' r m2 ∧
          (r ≠ 0#64 → v2ModeVTcInferPost bud env oc lkenv lps v H' eE r))
        (fun _ _ _ _ => False)) ∧
    -- 2. `lk_tc_ensure_sort`:
    (∀ {H1 : LkHeapMap} {lps : List LkName} {sortEPtr tyPtr : BitVec 64} {sE : LkExpr}
        {x' sortE' : VExpr} {w : VLevel} {m1 : Mem 64},
      (∀ i < lps.length, 1 ≤ v i) →
      v2ModeVTcInvHLe ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env oc lkenv
        lps v true R_keep F_out0 H1 0#64 m1 →
      LiveFootprint H1 (HeapReach H1 (rcSupp R_keep)) →
      HeapReach H1 (rcSupp R_keep) sortEPtr →
      (tyPtr = 0#64 ∨ (∃ tyE : LkExpr, LiveExprIn H1 tyPtr tyE) ∧
        HeapReach H1 (rcSupp R_keep) tyPtr) →
      LiveExprIn H1 sortEPtr sE → lkExprNoMData sE = true → lkExprLC sE → lps.Nodup →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty sE →
      TrExprS env lkenv lps .empty sE sortE' →
      w.eval v ≤ 8 →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] x' sortE' →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] sortE' (.sort w) →
      Γ2 "lk_tc_ensure_sort" [i64, i64, i64] [i64] (tc, sortEPtr, tyPtr, ()) m1
        (fun (r, ()) m2 => ∃ H',
          LkHeapLeOn (HeapReach H1 (rcSupp R_keep)) H1 H' ∧
          v2ModeVTcInvHLe ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env oc
            lkenv lps v false R_keep F_out0 H' r m2 ∧
          (r ≠ 0#64 → ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
            lkLevelToVLevel lps uE = some u' ∧ u'.eval v ≤ 8 ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] x' (.sort u')))
        (fun _ _ _ _ => False)) ∧
    -- 3. `lk_tc_is_prop`:
    (∀ {H1 : LkHeapMap} {lps : List LkName} {tyPtr : BitVec 64} {tyE : LkExpr}
        {ty' : VExpr} {u : VLevel} {m1 : Mem 64},
      (∀ i < lps.length, 1 ≤ v i) →
      v2ModeVTcInvHLe ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env oc lkenv
        lps v true R_keep F_out0 H1 0#64 m1 →
      LiveFootprint H1 (HeapReach H1 (rcSupp R_keep)) →
      HeapReach H1 (rcSupp R_keep) tyPtr → LiveExprIn H1 tyPtr tyE →
      tcBound8Expr tyE = true → lkExprNoMData tyE = true → lkExprLC tyE → lps.Nodup →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty tyE →
      TrExprS env lkenv lps .empty tyE ty' →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] ty' (.sort u) →
      Γ2 "lk_tc_is_prop" [i64, i64] [i32] (tc, tyPtr, ()) m1
        (fun (res, ()) m2 => ∃ H',
          LkHeapLeOn (HeapReach H1 (rcSupp R_keep)) H1 H' ∧
          v2ModeVTcInvHLe ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env oc
            lkenv lps v false R_keep F_out0 H' 0#64 m2 ∧
          (res = 1#32 → HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] ty' (.sort .zero)))
        (fun _ _ _ _ => False)) ∧
    -- 4. `lk_tc_is_def_eq`:
    (∀ {H1 : LkHeapMap} {lps : List LkName} {tPtr sPtr : BitVec 64} {tE sE : LkExpr}
        {t' s' : VExpr} {w u : VLevel} {m1 : Mem 64},
      (∀ i < lps.length, 1 ≤ v i) →
      v2ModeVTcInvHLe ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env oc lkenv
        lps v true R_keep F_out0 H1 0#64 m1 →
      LiveFootprint H1 (HeapReach H1 (rcSupp R_keep)) →
      HeapReach H1 (rcSupp R_keep) tPtr → HeapReach H1 (rcSupp R_keep) sPtr →
      LiveExprIn H1 tPtr tE → LiveExprIn H1 sPtr sE →
      lkExprNoMData tE = true → lkExprNoMData sE = true → lkExprLC tE → lkExprLC sE → lps.Nodup →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty tE →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty sE →
      TrExprS env lkenv lps .empty tE t' → TrExprS env lkenv lps .empty sE s' →
      w.eval v ≤ 8 →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] t' (.sort w) →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] s' (.sort u) →
      Γ2 "lk_tc_is_def_eq" [i64, i64, i64] [i32] (tc, tPtr, sPtr, ()) m1
        (fun (res, ()) m2 => ∃ H',
          LkHeapLeOn (HeapReach H1 (rcSupp R_keep)) H1 H' ∧
          v2ModeVTcInvHLe ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env oc
            lkenv lps v false R_keep F_out0 H' 0#64 m2 ∧
          (res = 1#32 → IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v [] t' s' (.sort w)))
        (fun _ _ _ _ => False))

/-! ## 2. Non-Inductive Glued-Model CIC Combinators -/

/-- Lambda inversion in `IsDefEqCastB` from `V2NonIndGEnvState boundedHierarchy8`. -/
theorem v2Tc4_lam_inv {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {D body T : VExpr}
    (hSt : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hvPos : ∀ i < U, 1 ≤ v i)
    (hwf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (h : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ (.lam D body) T) :
    ∃ u B, u.WF U ∧ u.eval v ≤ 8 ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ D (.sort u) ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v (D :: Γ) body B ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ
        (.lam D body) (.forallE D B) := by
  obtain ⟨M, hM⟩ := v2ni_get_model boundedHierarchy8 hSt U v hvPos
  have hwfB := v2ni_ctxWfCastB_to_ctxWfB boundedHierarchy8 hSt hvPos hM hwf
  obtain ⟨ρ0, hS0⟩ := UnivMetaCrNormSound.gSubRel_id_of_ctxWfB boundedHierarchy8 bud env U v
    hSt.1 hvPos hM hwfB
  obtain ⟨_, h1, _⟩ := (v2ni_castB_to_topB boundedHierarchy8 hSt hvPos hM hwf h).hasTypeB_l
  obtain ⟨u, B, hwu, hBu, hD, hbody, _⟩ :=
    (v2ni_isDefEqB_gTypeEq_inv boundedHierarchy8 hSt hvPos hM h1 hS0.to_envRel).2.2.1 D body rfl
  have hDC := isDefEqB_to_isDefEqCastB (oc := fun _ _ _ _ _ _ => False) hD
  have hbC := isDefEqB_to_isDefEqCastB (oc := fun _ _ _ _ _ _ => False) hbody
  exact ⟨u, B, hwu, hBu, hDC, hbC, .lamDF hBu hDC hbC⟩

/-- Type uniqueness in `IsDefEqCastB` on a well-sorted target `T1 : Sort u1`: if `e : T1` and
`e : T2` and `T1 : Sort u1` with `u1.eval v ≤ 8`, then `T1 ≡ T2 : Sort u1`! -/
theorem v2Tc4_type_uniq_castB {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {e T1 T2 : VExpr} {u1 : VLevel}
    (hSt : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hvPos : ∀ i < U, 1 ≤ v i)
    (hwf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (h1 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ e T1)
    (h2 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ e T2)
    (hBu1 : u1.eval v ≤ 8)
    (hT1 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ T1 (.sort u1)) :
    IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ T1 T2 (.sort u1) := by
  obtain ⟨M, hM⟩ := v2ni_get_model boundedHierarchy8 hSt U v hvPos
  have hwfB := v2ni_ctxWfCastB_to_ctxWfB boundedHierarchy8 hSt hvPos hM hwf
  obtain ⟨_, h1B, hS1⟩ := (v2ni_castB_to_topB boundedHierarchy8 hSt hvPos hM hwf h1).hasTypeB_l
  obtain ⟨_, h2B, hS2⟩ := (v2ni_castB_to_topB boundedHierarchy8 hSt hvPos hM hwf h2).hasTypeB_l
  have hS12 := v2ni_isDefEqB_type_uniq_wf boundedHierarchy8 hSt hvPos hM hwfB h1B h2B
  have hST := v2ni_spineTyEq_trans_wf boundedHierarchy8 hSt hvPos hM hwfB
    (hS1.symm (fun k => k ≤ 8) bud env U v hSt.1)
    (v2ni_spineTyEq_trans_wf boundedHierarchy8 hSt hvPos hM hwfB hS12 hS2)
  have htT1 := (v2ni_castB_to_topB boundedHierarchy8 hSt hvPos hM hwf hT1).to_tyEqGen_sort hSt.1
  obtain ⟨u1', _, heq1', hT1B⟩ := htT1.hasType_l
  have hTyEq := v2ni_spineTyEq_to_tyEqGen boundedHierarchy8 hSt hvPos hM hwfB
    (heq1' v ▸ hBu1) hT1B hST
  exact v2ni_tyEqGen_to_castB_of_hasType hT1 (hTyEq.congr_lvl (VLevel.equiv_symm heq1'))

/-- Sort uniqueness in `IsDefEqCastB`: if `e : Sort u` and `e : Sort w`, then `u.Equiv w`! -/
theorem v2Tc4_type_uniq_sort {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {e : VExpr} {u w : VLevel}
    (hSt : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hvPos : ∀ i < U, 1 ≤ v i)
    (hwf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (h1 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ e (.sort u))
    (h2 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ e (.sort w)) :
    u.Equiv w := by
  obtain ⟨M, hM⟩ := v2ni_get_model boundedHierarchy8 hSt U v hvPos
  have hwfB := v2ni_ctxWfCastB_to_ctxWfB boundedHierarchy8 hSt hvPos hM hwf
  obtain ⟨ρ0, hS0⟩ := UnivMetaCrNormSound.gSubRel_id_of_ctxWfB boundedHierarchy8 bud env U v
    hSt.1 hvPos hM hwfB
  obtain ⟨_, h1B, hS1⟩ := (v2ni_castB_to_topB boundedHierarchy8 hSt hvPos hM hwf h1).hasTypeB_l
  obtain ⟨_, h2B, hS2⟩ := (v2ni_castB_to_topB boundedHierarchy8 hSt hvPos hM hwf h2).hasTypeB_l
  have hS12 := v2ni_isDefEqB_type_uniq_wf boundedHierarchy8 hSt hvPos hM hwfB h1B h2B
  have hST := v2ni_spineTyEq_trans_wf boundedHierarchy8 hSt hvPos hM hwfB
    (hS1.symm (fun k => k ≤ 8) bud env U v hSt.1)
    (v2ni_spineTyEq_trans_wf boundedHierarchy8 hSt hvPos hM hwfB hS12 hS2)
  exact UnivMetaCrNormGlue.gSort_inj_lvl boundedHierarchy8 bud env U v
    (hST.gEval_eq boundedHierarchy8 bud env U v hSt.1 hvPos hM hS0.to_envRel)

/-- Pi injectivity directly into `IsDefEqCastB`! -/
theorem v2Tc4_pi_inj_castB {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {A1 B1 A2 B2 : VExpr} {w : VLevel}
    (hSt : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hvPos : ∀ i < U, 1 ≤ v i)
    (hwf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (h : IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ
      (.forallE A1 B1) (.forallE A2 B2) (.sort w)) :
    ∃ u1 w1, u1.WF U ∧ w1.WF U ∧ u1.eval v ≤ 8 ∧ w1.eval v ≤ 8 ∧
      IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ A1 A2 (.sort u1) ∧
      IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v (A1 :: Γ) B1 B2
        (.sort w1) := by
  obtain ⟨u1, w1, hwu1, hww1, hBu1, hBw1, htA, htB⟩ :=
    v2ni_pi_inj boundedHierarchy8 hSt hvPos hwf h
  obtain ⟨u1', hwu1', heq1', hA1B⟩ := htA.hasType_l
  obtain ⟨w1', hww1', heq2', hB1B⟩ := htB.hasType_l
  have hA1C := isDefEqB_to_isDefEqCastB (oc := fun _ _ _ _ _ _ => False) hA1B
  have hB1C := isDefEqB_to_isDefEqCastB (oc := fun _ _ _ _ _ _ => False) hB1B
  exact ⟨u1', w1', hwu1', hww1', heq1' v ▸ hBu1, heq2' v ▸ hBw1,
    v2ni_tyEqGen_to_castB_of_hasType hA1C (htA.congr_lvl heq1'),
    v2ni_tyEqGen_to_castB_of_hasType hB1C (htB.congr_lvl heq2')⟩

/-- Every context entry in a `CtxWfCastB` context uses only declared constants. -/
theorem v2Tc4_ctx_usesOnlyDeclared {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    (hUses : EnvUsesOnlyDeclared env) :
    ∀ {Γ : List VExpr},
      CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ →
      ∀ A ∈ Γ, A.hasConst (fun n => (env.constants n).isNone) = false
  | [], .nil, _, h => nomatch h
  | _ :: _, .cons hwf _ hA, X, hX => by
    have ih := v2Tc4_ctx_usesOnlyDeclared hUses hwf
    rcases List.mem_cons.mp hX with rfl | htl
    · exact hasTypeCastB_usesOnlyDeclared hUses ih hA
    · exact ih X htl

/-- Any mdata-free `eE` translating to a well-typed `e'` in a `CtxWfCastB` context is
automatically `.lit`/`.mdata`/`.proj`/`.mvar`-free (`tcNoLitProjMData eE = true`)! -/
theorem v2Tc4_noLitProjMData_of_hasType {bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {eE : LkExpr} {e' T : VExpr}
    (hUses : EnvUsesOnlyDeclared env)
    (hNoSh : v2TcEnvNoKernelHookShadow lkenv env)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hwf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx)
    (hnm : lkExprNoMData eE = true)
    (htr : TrExprS env lkenv lps Δ eE e')
    (hT : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx e' T) :
    tcNoLitProjMData eE = true :=
  have hCtx := v2Tc4_ctx_usesOnlyDeclared hUses hwf
  tc_noLitProjMData_of_trExprS_declared hUses hNoSh hLkNi hCtx hnm htr
    (hasTypeCastB_usesOnlyDeclared hUses hCtx hT)

/-- No declared constant in `lkenv` (under `v2TcLkEnvNonIndBound8`) is an inductive, constructor,
recursor, or opaque definition; and when `lkenv.quotInit = false`, no `quotInfo` exists either! -/
theorem v2Tc4_nonInd_not_ind_ctor_rec {lkenv : LkEnv}
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv) (hQi : lkenv.quotInit = false)
    {nm : LkName} {ci : LkConstInfo} (hf : lkenv.find? nm = some ci) :
    (∀ iv, ci ≠ .inductInfo iv) ∧ (∀ cv, ci ≠ .ctorInfo cv) ∧
    (∀ rv, ci ≠ .recInfo rv) ∧ (∀ ov, ci ≠ .opaqueInfo ov) ∧
    (∀ qv, ci ≠ .quotInfo qv) := by
  have h := hLkNi nm ci hf
  cases ci with
  | axInfo _ | defnInfo _ | thmInfo _ =>
    exact ⟨(fun _ heq => nomatch heq), (fun _ heq => nomatch heq),
           (fun _ heq => nomatch heq), (fun _ heq => nomatch heq), (fun _ heq => nomatch heq)⟩
  | quotInfo _ => rw [hQi] at h; cases h.1
  | opaqueInfo _ | inductInfo _ | ctorInfo _ | recInfo _ => exact False.elim h

/-- Any `.const nm us` translating to a well-typed `VExpr` has root NOT in `v2TcKernelHookRoots`
(`Nat`, `Bool`, `String`, `Char`, `List`, `eagerReduce`, `dontcare`)! -/
theorem v2Tc4_not_kernelHook_const {bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {nm : LkName} {us : List LkLevel}
    {e' T : VExpr}
    (hUses : EnvUsesOnlyDeclared env)
    (hNoSh : v2TcEnvNoKernelHookShadow lkenv env)
    (hwf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx)
    (htr : TrExprS env lkenv lps Δ (.const nm us) e')
    (hT : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx e' T) :
    match vNameRootStr (lkNameToVName nm) with
    | none => True
    | some r => r ∉ v2TcKernelHookRoots := by
  cases htr
  exact vExpr_noKernelHook_of_declared hNoSh
    (hasTypeCastB_usesOnlyDeclared hUses (v2Tc4_ctx_usesOnlyDeclared hUses hwf) hT) _ _ rfl

/-- `lk_expr_eqv` soundness on `.proj`-free expressions: if `aE.eqv bE = true`, `lkExprNoProj aE`,
`TrExprS ... Δ aE a'`, `TrExprS ... Δ bE b'`, and `a' : A` (or `b' : A`), then
`IsDefEqCastB ... a' b' A`! -/
theorem v2Tc4_exprEqv_sound {bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {aE bE : LkExpr} {a' b' A : VExpr}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (heqv : aE.eqv bE = true) (hnp : lkExprNoProj aE)
    (htra : TrExprS env lkenv lps Δ aE a') (htrb : TrExprS env lkenv lps Δ bE b')
    (hT : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx a' A ∨
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx b' A) :
    IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx a' b' A := by
  have htrbA : TrExprS env lkenv lps Δ aE b' :=
    trExprS_of_eqv (lkExpr_eqv_symm _ _ heqv) htrb
  rcases hT with haA | hbA
  · exact hmE.metaCast.tr_defeq_noProj (p := 0#64) trivial hnp htra htrbA haA
  · exact .symm (hmE.metaCast.tr_defeq_noProj (p := 0#64) trivial hnp htrbA htra hbA)

/-- Safe delta-unfolding soundness in `IsDefEqCastB` (raw `val'.instL us'`) for any `defnInfo` in
`lkenv`! -/
theorem v2Tc4_const_delta_raw_defeq {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {nm : LkName} {us : List LkLevel}
    {us' : List VLevel} {dv : LkDefinitionVal} {T : VExpr}
    (htrEnv : TrEnvCastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hBudDe : SfBudAll3DefEqOk bud env)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hfind : lkenv.find? nm = some (.defnInfo dv))
    (hus : lkLevelsToVLevels lps us = some us')
    (hus3 : ∀ l ∈ us', l.eval v ≤ 3)
    (hlen : us'.length = dv.toConstantVal.levelParams.length)
    (hT : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx (.const (lkNameToVName nm) us') T) :
    ∃ rhs',
      TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value rhs' ∧
      IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        Δ.toVCtx (.const (lkNameToVName nm) us') (rhs'.instL us') T := by
  have hdvSafe : dv.safety = .safeDef := (hLkNi nm (.defnInfo dv) hfind).1
  have hfd : lkenv.findDefn? nm = some dv := by simp [LkEnv.findDefn?, hfind]
  obtain ⟨vc, val', hc, htrVal, hdefeq⟩ := htrEnv.defns_tr nm dv hfd hdvSafe
  obtain ⟨vc0, hc0, _, huv, _⟩ := htrEnv.consts_tr nm (.defnInfo dv) hfind
  have hvcEq : vc = vc0 := Option.some.inj (hc.symm.trans hc0)
  subst hvcEq
  have hwfUs : ∀ l ∈ us', l.WF lps.length :=
    (lkLevelsToVLevels_wf hus).2
  have hok : bud.okDefEq ⟨vc.uvars, .const (lkNameToVName nm) (VLevel.params vc.uvars),
      val', vc.type⟩ (us'.map (VLevel.eval v)) :=
    hBudDe.1 _ hdefeq (us'.map (VLevel.eval v)) (by simp [huv, hlen]; rfl) (fun x hx => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx; exact hus3 l hl)
  have hEx : IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx ((VExpr.const (lkNameToVName nm) (VLevel.params vc.uvars)).instL us')
      (val'.instL us') (vc.type.instL us') :=
    .extra hdefeq (by rw [huv]; exact hlen) hwfUs hok
  have hLhsEq : (VExpr.const (lkNameToVName nm) (VLevel.params vc.uvars)).instL us' =
      .const (lkNameToVName nm) us' := by
    simp only [VExpr.instL, VExpr.const.injEq, true_and]
    apply List.ext_getElem (by simp [VLevel.params, huv, hlen]; rfl)
    intro i _ hi2
    simp [VLevel.params, VLevel.inst, List.getD, List.getElem?_eq_getElem hi2]
  rw [hLhsEq] at hEx
  exact ⟨val', htrVal, .defeq_cast hEx hT⟩

/-- Every `.fvar` occurring in an expression translating via `TrExprS ... Δ` MUST appear in
`Δ.lookupFVar` — eliminating stale prior-call open cache entries (`lkExprFVarsGenFresh pfx0 idx0`)
whenever every `fvar` in `Δ` is freshly emitted (`¬ lkNameGenFresh pfx0 idx0`)! -/
theorem v2Tc4_not_genFresh0_of_trExprS {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {pfx0 : LkName} {idx0 : Nat} :
    ∀ {Δ : VLCtx} {eE : LkExpr} {e' : VExpr},
      (∀ id e0, Δ.lookupFVar id = some e0 → ¬ lkNameGenFresh pfx0 idx0 id) →
      TrExprS env lkenv lps Δ eE e' →
      lkExprNoFVar eE = false →
      ¬ lkExprFVarsGenFresh pfx0 idx0 eE := by
  intro Δ eE e' hDelta htr
  induction htr with
  | bvar _ | sort _ | const _ | lit => intro hnf; simp [lkExprNoFVar] at hnf
  | @fvar Δ0 id e0 hlu =>
    intro _ hf; exact hDelta id e0 hlu hf
  | app _ _ ihf iha =>
    intro hnf ⟨hf1, hf2⟩
    simp only [lkExprNoFVar, Bool.and_eq_false_iff] at hnf
    exact hnf.elim (fun h => ihf hDelta h hf1) (fun h => iha hDelta h hf2)
  | @lam Δ0 _ _ _ _ ty'0 _ _ _ ihd ihb | @forallE Δ0 _ _ _ _ ty'0 _ _ _ ihd ihb =>
    intro hnf ⟨hf1, hf2⟩
    simp only [lkExprNoFVar, Bool.and_eq_false_iff] at hnf
    have hD' : ∀ id e0, (Δ0.pushLam none ty'0).lookupFVar id = some e0 →
        ¬ lkNameGenFresh pfx0 idx0 id := fun id e0 hlu => by
      simp only [VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar, Option.map_eq_some_iff] at hlu
      obtain ⟨v0, hv0, _⟩ := hlu; exact hDelta id v0 hv0
    exact hnf.elim (fun h => ihd hDelta h hf1) (fun h => ihb hD' h hf2)
  | @letE Δ0 _ _ _ _ _ ty'0 val'0 _ _ _ _ _ _ _ iht ihv ihb =>
    intro hnf ⟨hf1, hf2, hf3⟩
    simp only [lkExprNoFVar, Bool.and_eq_false_iff] at hnf
    have hD' : ∀ id e0, (Δ0.pushLet none ty'0 val'0).lookupFVar id = some e0 →
        ¬ lkNameGenFresh pfx0 idx0 id := fun id e0 hlu => by
      simp only [VLCtx.pushLet, VLCtx.lookupFVar, vLCtxLookupFVar] at hlu
      exact hDelta id e0 hlu
    rcases hnf with (h | h) | h
    · exact iht hDelta h hf1
    · exact ihv hDelta h hf2
    · exact ihb hD' h hf3
  | mdata _ ih | proj _ _ _ ih => exact ih hDelta

/-- Every expression translating in `.empty` translates identically to ANY `Δ`! -/
theorem v2Tc4_trExprS_of_noFVar_empty {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {eE : LkExpr} {e' : VExpr}
    (hcl : env.Closed) (htr : TrExprS env lkenv lps .empty eE e') :
    TrExprS env lkenv lps Δ eE e' :=
  trExprS_weaken_empty hcl htr Δ

/-! ## 3. `v2TcSemCachesValid` & `v2TcFVarStoreWf` Monotonicity Algebra -/

/-- `v2TcFVarStoreWf` is monotone under any `lkNameGenFresh` weakening
`(pfx1, idx1) → (pfx2, idx2)`. -/
theorem v2TcFVarStoreWf_ng_mono {pfx0 pfx1 pfx2 : LkName} {idx0 idx1 idx2 : Nat}
    {fvSt : SfFVarStore}
    (himp : ∀ nm, lkNameGenFresh pfx1 idx1 nm → lkNameGenFresh pfx2 idx2 nm)
    (h : v2TcFVarStoreWf pfx0 pfx1 idx0 idx1 fvSt) :
    v2TcFVarStoreWf pfx0 pfx2 idx0 idx2 fvSt :=
  fun id d hd => ⟨(h id d hd).1, himp id (h id d hd).2⟩

/-- Extending `fvSt` with a newly emitted NameGen name `id` (satisfying
`¬ lkNameGenFresh pfx1 idx1 id` and `lkNameGenFresh pfx2 idx2 id`) preserves `v2TcFVarStoreWf`! -/
theorem v2TcFVarStoreWf_extend {pfx0 pfx1 pfx2 : LkName} {idx0 idx1 idx2 : Nat}
    {fvSt : SfFVarStore} {id : LkName} {d : SfFVarDecl}
    (h01 : ∀ nm, lkNameGenFresh pfx0 idx0 nm → lkNameGenFresh pfx1 idx1 nm)
    (h12 : ∀ nm, lkNameGenFresh pfx1 idx1 nm → lkNameGenFresh pfx2 idx2 nm)
    (hNotFresh : ¬ lkNameGenFresh pfx1 idx1 id)
    (hFresh2 : lkNameGenFresh pfx2 idx2 id)
    (h : v2TcFVarStoreWf pfx0 pfx1 idx0 idx1 fvSt) :
    v2TcFVarStoreWf pfx0 pfx2 idx0 idx2 (fun x => if x = id then some d else fvSt x) := by
  intro x dx hx
  by_cases hxi : x = id
  · subst hxi; exact ⟨fun h0 => hNotFresh (h01 x h0), hFresh2⟩
  · dsimp only at hx; rw [ite_eq_right hxi] at hx
    exact ⟨(h x dx hx).1, h12 x (h x dx hx).2⟩

/-- `v2TcSemWhnfMapValid` is monotone under NameGen advance AND `SfFVarStore.Le`! -/
theorem v2TcSemWhnfMapValid_mono {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {pfx0 pfx1 pfx2 : LkName} {idx0 idx1 idx2 : Nat}
    {fvSt1 fvSt2 : SfFVarStore} {H : LkHeapMap} {es : List LkExprMapEntryVal}
    (hng : ∀ nm, lkNameGenFresh pfx1 idx1 nm → lkNameGenFresh pfx2 idx2 nm)
    (hfv : SfFVarStore.Le fvSt1 fvSt2)
    (h : v2TcSemWhnfMapValid bud env lkenv lps v pfx0 pfx1 idx0 idx1 fvSt1 H es) :
    v2TcSemWhnfMapValid bud env lkenv lps v pfx0 pfx2 idx0 idx2 fvSt2 H es := by
  intro e he hst kE vE hk hv
  obtain ⟨hf1, hf2, hm1, hm2, hcl, hop⟩ := h e he hst kE vE hk hv
  refine ⟨lkExprFVarsGenFresh_mono hng hf1, lkExprFVarsGenFresh_mono hng hf2, hm1, hm2, hcl,
    fun hnf => (hop hnf).imp id fun ⟨hnop, hlc, hopen⟩ =>
      ⟨hnop, hlc, fun Δ k' T hwf hcompat htr hkT =>
        hopen Δ k' T hwf (sfCtxCompatCastB_of_storeLe hfv hcompat) htr hkT⟩⟩

/-- `v2TcSemCachesValid` is monotone under NameGen advance AND `SfFVarStore.Le`! -/
theorem v2TcSemCachesValid_mono {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {pfx0 pfx1 pfx2 : LkName} {idx0 idx1 idx2 : Nat}
    {fvSt1 fvSt2 : SfFVarStore} {H : LkHeapMap} {cs : SfTcCaches}
    (hng : ∀ nm, lkNameGenFresh pfx1 idx1 nm → lkNameGenFresh pfx2 idx2 nm)
    (hfv : SfFVarStore.Le fvSt1 fvSt2)
    (h : v2TcSemCachesValid bud env lkenv lps v pfx0 pfx1 idx0 idx1 fvSt1 H cs) :
    v2TcSemCachesValid bud env lkenv lps v pfx0 pfx2 idx0 idx2 fvSt2 H cs := by
  refine ⟨?_, ?_,
    v2TcSemWhnfMapValid_mono hng hfv h.2.2.1,
    v2TcSemWhnfMapValid_mono hng hfv h.2.2.2.1,
    v2TcSemWhnfMapValid_mono hng hfv h.2.2.2.2.1, ?_, ?_⟩
  · intro e he hst kE vE hk hv
    obtain ⟨hf1, hf2, hm1, hm2, hcl, hop⟩ := h.1 e he hst kE vE hk hv
    exact ⟨lkExprFVarsGenFresh_mono hng hf1, lkExprFVarsGenFresh_mono hng hf2, hm1, hm2, hcl,
      fun hnf => (hop hnf).imp id fun ⟨hnop, hlc, hopen⟩ =>
        ⟨hnop, hlc, fun Δ e' hwf hcompat htr =>
          hopen Δ e' hwf (sfCtxCompatCastB_of_storeLe hfv hcompat) htr⟩⟩
  · intro e he hst kE vE hk hv
    obtain ⟨hf1, hf2, hm1, hm2, hso, hcl, hop⟩ := h.2.1 e he hst kE vE hk hv
    exact ⟨lkExprFVarsGenFresh_mono hng hf1, lkExprFVarsGenFresh_mono hng hf2, hm1, hm2, hso, hcl,
      fun hnf => (hop hnf).imp id fun ⟨hnop, hlc, hopen⟩ =>
        ⟨hnop, hlc, fun Δ k' T hwf hcompat htr hkT =>
          hopen Δ k' T hwf (sfCtxCompatCastB_of_storeLe hfv hcompat) htr hkT⟩⟩
  · intro e he hst aE bE ha hb
    obtain ⟨hf1, hf2, hm1, hm2, hcl, hop⟩ := h.2.2.2.2.2.1 e he hst aE bE ha hb
    exact ⟨lkExprFVarsGenFresh_mono hng hf1, lkExprFVarsGenFresh_mono hng hf2, hm1, hm2, hcl,
      fun hnf => (hop hnf).imp id fun hopen Δ a' b' hwf hcompat htra htrb =>
        hopen Δ a' b' hwf (sfCtxCompatCastB_of_storeLe hfv hcompat) htra htrb⟩
  · intro e he hst aE bE ha hb
    obtain ⟨hf1, hf2, hm1, hm2⟩ := h.2.2.2.2.2.2 e he hst aE bE ha hb
    exact ⟨lkExprFVarsGenFresh_mono hng hf1, lkExprFVarsGenFresh_mono hng hf2, hm1, hm2⟩

/-! ## 4. Pure 19-Rule `<= std3` Cache & Store-Synced Inductive TC Invariant (`v2TcSemInvB`) -/

/-- Every local-context node reachable from `head` (length `n`) agrees with the monotone
`fvar` store `fvSt` (returning the exact `.cdecl tyE` / `.ldecl tyE valE` stored at `fvSt fid`). -/
@[expose] def v2LiveVLCtxMatchesStore (fvSt : SfFVarStore) (H : LkHeapMap) :
    BitVec 64 → Nat → Prop
  | head, 0 => head = 1#64
  | head, n + 1 =>
    ∃ dp np fidp fid typ tyE,
      LkTwoZoneCtor H LkPersistMap.empty head 0 [dp, np] (scalarToBytes i64 fid.hash) ∧
      LiveNameIn H fidp fid ∧ LiveExprIn H typ tyE ∧
      ((∃ (idxp unp : BitVec 64) (bi : LkBinderInfo),
          LkTwoZoneCtor H LkPersistMap.empty dp 0 [idxp, fidp, unp, typ] [bi.toU8.toNat.toUInt8] ∧
          fvSt fid = some (.cdecl tyE)) ∨
       (∃ idxp unp valp valE,
          LkTwoZoneCtor H LkPersistMap.empty dp 1 [idxp, fidp, unp, typ, valp] [] ∧
          LiveExprIn H valp valE ∧ fvSt fid = some (.ldecl tyE valE))) ∧
      v2LiveVLCtxMatchesStore fvSt H np n

theorem v2LiveVLCtxMatchesStore_mono_store {fvSt1 fvSt2 : SfFVarStore} {H : LkHeapMap}
    (hfv : SfFVarStore.Le fvSt1 fvSt2) :
    ∀ {head n}, v2LiveVLCtxMatchesStore fvSt1 H head n →
      v2LiveVLCtxMatchesStore fvSt2 H head n
  | _, 0, h => h
  | _, _ + 1, ⟨dp, np, fidp, fid, typ, tyE, hc, hfid, hty, hdecl, hrest⟩ =>
    ⟨dp, np, fidp, fid, typ, tyE, hc, hfid, hty,
     hdecl.imp
       (fun ⟨idxp, unp, bi, hdc, hf⟩ => ⟨idxp, unp, bi, hdc, hfv fid _ hf⟩)
       (fun ⟨idxp, unp, valp, valE, hdc, hv, hf⟩ => ⟨idxp, unp, valp, valE, hdc, hv, hfv fid _ hf⟩),
     v2LiveVLCtxMatchesStore_mono_store hfv hrest⟩

theorem v2LiveVLCtxMatchesStore_mono_on {fvSt : SfFVarStore} {H H' : LkHeapMap}
    {S : BitVec 64 → Prop} (hcl : HeapClosed H S) (hle : LkHeapLeOn S H H') :
    ∀ {head n}, S head → v2LiveVLCtxMatchesStore fvSt H head n →
      v2LiveVLCtxMatchesStore fvSt H' head n
  | _, 0, _, h => h
  | head, _ + 1, hS, ⟨dp, np, fidp, fid, typ, tyE, hc, hfid, hty, hdecl, hrest⟩ => by
    have hSdp : S dp := hcl head dp hS (Or.inl ⟨0, [dp, np], _, hc, by simp⟩)
    have hSnp : S np := hcl head np hS (Or.inl ⟨0, [dp, np], _, hc, by simp⟩)
    have hSf : S fidp := by
      rcases hdecl with ⟨idxp, unp, _, hdc, _⟩ | ⟨idxp, unp, valp, _, hdc, _, _⟩
      · exact hcl dp fidp hSdp (Or.inl ⟨0, [idxp, fidp, unp, typ], _, hdc, by simp⟩)
      · exact hcl dp fidp hSdp (Or.inl ⟨1, [idxp, fidp, unp, typ, valp], _, hdc, by simp⟩)
    have hSt : S typ := by
      rcases hdecl with ⟨idxp, unp, _, hdc, _⟩ | ⟨idxp, unp, valp, _, hdc, _, _⟩
      · exact hcl dp typ hSdp (Or.inl ⟨0, [idxp, fidp, unp, typ], _, hdc, by simp⟩)
      · exact hcl dp typ hSdp (Or.inl ⟨1, [idxp, fidp, unp, typ, valp], _, hdc, by simp⟩)
    refine ⟨dp, np, fidp, fid, typ, tyE,
      lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hS hc,
      liveNameIn_mono_on hle hcl hSf hfid,
      liveExprIn_mono_on hle hcl hSt hty, ?_,
      v2LiveVLCtxMatchesStore_mono_on hcl hle hSnp hrest⟩
    rcases hdecl with ⟨idxp, unp, bi, hdc, hf⟩ | ⟨idxp, unp, valp, valE, hdc, hv, hf⟩
    · exact Or.inl ⟨idxp, unp, bi, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hSdp hdc, hf⟩
    · have hSv : S valp :=
        hcl dp valp hSdp (Or.inl ⟨1, [idxp, fidp, unp, typ, valp], _, hdc, by simp⟩)
      exact Or.inr ⟨idxp, unp, valp, valE, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hSdp hdc,
        liveExprIn_mono_on hle hcl hSv hv, hf⟩

theorem v2LiveVLCtxMatchesStore_mask_iff {fvSt : SfFVarStore} {H : LkHeapMap} :
    ∀ {head n}, v2LiveVLCtxMatchesStore fvSt (lkHeapMaskTwoZone H) head n ↔
      v2LiveVLCtxMatchesStore fvSt H head n
  | _, 0 => Iff.rfl
  | _, _ + 1 => by
    constructor
    · rintro ⟨dp, np, fidp, fid, typ, tyE, hc, hfid, hty, hdecl, hrest⟩
      refine ⟨dp, np, fidp, fid, typ, tyE, lkTwoZoneCtor_mask_iff.mp hc,
        liveNameIn_mask_iff.mp hfid, liveExprIn_mask_iff.mp hty, ?_,
        v2LiveVLCtxMatchesStore_mask_iff.mp hrest⟩
      exact hdecl.imp
        (fun ⟨idxp, unp, bi, hdc, hf⟩ => ⟨idxp, unp, bi, lkTwoZoneCtor_mask_iff.mp hdc, hf⟩)
        (fun ⟨idxp, unp, valp, valE, hdc, hv, hf⟩ =>
          ⟨idxp, unp, valp, valE, lkTwoZoneCtor_mask_iff.mp hdc, liveExprIn_mask_iff.mp hv, hf⟩)
    · rintro ⟨dp, np, fidp, fid, typ, tyE, hc, hfid, hty, hdecl, hrest⟩
      refine ⟨dp, np, fidp, fid, typ, tyE, lkTwoZoneCtor_mask_iff.mpr hc,
        liveNameIn_mask_iff.mpr hfid, liveExprIn_mask_iff.mpr hty, ?_,
        v2LiveVLCtxMatchesStore_mask_iff.mpr hrest⟩
      exact hdecl.imp
        (fun ⟨idxp, unp, bi, hdc, hf⟩ => ⟨idxp, unp, bi, lkTwoZoneCtor_mask_iff.mpr hdc, hf⟩)
        (fun ⟨idxp, unp, valp, valE, hdc, hv, hf⟩ =>
          ⟨idxp, unp, valp, valE, lkTwoZoneCtor_mask_iff.mpr hdc, liveExprIn_mask_iff.mpr hv, hf⟩)

/-- Syntactic occurrence of free variable `id` in an `LkExpr`. -/
@[expose] def v2LkExprHasFVar (id : LkName) : LkExpr → Prop
  | .fvar x => x = id
  | .app f a => v2LkExprHasFVar id f ∨ v2LkExprHasFVar id a
  | .lam _ d b _ | .forallE _ d b _ => v2LkExprHasFVar id d ∨ v2LkExprHasFVar id b
  | .letE _ t val b _ => v2LkExprHasFVar id t ∨ v2LkExprHasFVar id val ∨ v2LkExprHasFVar id b
  | .mdata _ c | .proj _ _ c => v2LkExprHasFVar id c
  | .bvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => False

theorem v2LkExprHasFVar_noFVar_false {id : LkName} :
    ∀ {e : LkExpr}, lkExprNoFVar e = true → ¬ v2LkExprHasFVar id e := by
  intro e; induction e with
  | fvar _ => intro h; simp [lkExprNoFVar] at h
  | bvar _ | mvar _ | sort _ | const _ _ | lit _ => intro _ h; exact h
  | app _ _ ih1 ih2 =>
    intro h; simp only [lkExprNoFVar, Bool.and_eq_true] at h
    rintro (h1 | h2); exact ih1 h.1 h1; exact ih2 h.2 h2
  | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 =>
    intro h; simp only [lkExprNoFVar, Bool.and_eq_true] at h
    rintro (h1 | h2); exact ih1 h.1 h1; exact ih2 h.2 h2
  | letE _ _ _ _ _ ih1 ih2 ih3 =>
    intro h; simp only [lkExprNoFVar, Bool.and_eq_true] at h
    rintro (h1 | h2 | h3); exact ih1 h.1.1 h1; exact ih2 h.1.2 h2; exact ih3 h.2 h3
  | mdata _ _ ih | proj _ _ _ ih => exact ih

theorem v2LkExprHasFVar_eqv_iff {id : LkName} :
    ∀ {e1 e2 : LkExpr}, lkExprNoMData e1 = true → lkExprNoMData e2 = true → e1.eqv e2 = true →
      (v2LkExprHasFVar id e1 ↔ v2LkExprHasFVar id e2) := by
  intro e1; induction e1 with
  | bvar _ =>
    intro e2 _ _ he; cases e2 with
    | bvar _ => exact Iff.rfl
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | fvar _ =>
    intro e2 _ _ he; cases e2 with
    | fvar _ => simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at he; subst he; exact Iff.rfl
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | mvar _ =>
    intro e2 _ _ he; cases e2 with
    | mvar _ => exact Iff.rfl
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | sort _ =>
    intro e2 _ _ he; cases e2 with
    | sort _ => exact Iff.rfl
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | const _ _ =>
    intro e2 _ _ he; cases e2 with
    | const _ _ => exact Iff.rfl
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | lit _ =>
    intro e2 _ _ he; cases e2 with
    | lit _ => exact Iff.rfl
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | app _ _ ihf iha =>
    intro e2 h1 h2 he; cases e2 with
    | app _ _ =>
      simp only [lkExprNoMData, Bool.and_eq_true] at h1 h2
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at he
      exact or_congr (ihf h1.1 h2.1 he.1) (iha h1.2 h2.2 he.2)
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | lam _ _ _ _ ihd ihb =>
    intro e2 h1 h2 he; cases e2 with
    | lam _ _ _ _ =>
      simp only [lkExprNoMData, Bool.and_eq_true] at h1 h2
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
        Bool.and_eq_true] at he
      exact or_congr (ihd h1.1 h2.1 he.1) (ihb h1.2 h2.2 he.2)
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | forallE _ _ _ _ ihd ihb =>
    intro e2 h1 h2 he; cases e2 with
    | forallE _ _ _ _ =>
      simp only [lkExprNoMData, Bool.and_eq_true] at h1 h2
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
        Bool.and_eq_true] at he
      exact or_congr (ihd h1.1 h2.1 he.1) (ihb h1.2 h2.2 he.2)
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | letE _ _ _ _ _ iht ihv ihb =>
    intro e2 h1 h2 he; cases e2 with
    | letE _ _ _ _ _ =>
      simp only [lkExprNoMData, Bool.and_eq_true] at h1 h2
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.and_true,
        Bool.and_eq_true] at he
      exact or_congr (iht h1.1.1 h2.1.1 he.1.1.2)
        (or_congr (ihv h1.1.2 h2.1.2 he.1.2) (ihb h1.2 h2.2 he.2))
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | mdata _ _ => intro _ h1 _ _; simp [lkExprNoMData] at h1
  | proj _ _ _ ihc =>
    intro e2 h1 h2 he; cases e2 with
    | proj _ _ c2 =>
      simp only [lkExprNoMData] at h1 h2
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at he
      exact ihc (e2 := c2) h1 h2 he.2
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he

private theorem m_vLookup_levelWF {U : Nat} {Γ : List VExpr} {i : Nat} {A : VExpr}
    (hΓ : ∀ B ∈ Γ, B.LevelWF U) (h : VLookup Γ i A) : A.LevelWF U := by
  induction h with
  | zero => exact VExpr.levelWF_liftN (hΓ _ List.mem_cons_self)
  | succ _ ih => exact VExpr.levelWF_liftN (ih fun x hx => hΓ x (List.mem_cons_of_mem _ hx))

private theorem m_ctxWfCastB_levelWF {bud env U v Γ}
    (hwf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ) :
    ∀ B ∈ Γ, B.LevelWF U := by
  induction hwf with
  | nil => intro _ h; cases h
  | cons _ _ hA ih =>
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hTl
    · exact (UnivTcFullCicSound.isDefEqCastB_levelWF hA).1
    · exact ih B hTl

/-- Every type `T` in a 19-rule `IsDefEqCastB` judgment (with `oc = False`) over a `CtxWfCastB`
context is `LevelWF U`! -/
theorem v2Tc4_isDefEqCastB_levelWF_type {bud env U v}
    {Γ : List VExpr} {e1 e2 T : VExpr}
    (hwf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (h : IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ e1 e2 T) :
    T.LevelWF U := by
  suffices ∀ {Γ0 : List VExpr} {a b A : VExpr}, (∀ B ∈ Γ0, B.LevelWF U) →
      IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ0 a b A →
      A.LevelWF U from this (m_ctxWfCastB_levelWF hwf) h
  intro Γ0 a b A hΓ hd
  induction hd with
  | bvar hl => exact m_vLookup_levelWF hΓ hl
  | symm _ ih | trans _ _ ih _ | eta _ _ _ ih _ | lam_congr_dom _ _ _ _ ih => exact ih hΓ
  | defeq_cast _ _ _ ih2 => exact ih2 hΓ
  | sortDF hw1 _ _ _ => exact hw1
  | constDF _ _ _ hwf1 _ _ _ => exact VExpr.levelWF_instL _ hwf1
  | appDF _ ha ihf _ =>
    exact VExpr.levelWF_inst (ihf hΓ).2 (UnivTcFullCicSound.isDefEqCastB_levelWF ha).1
  | lamDF _ hA _ _ ihb =>
    have hA1 := (UnivTcFullCicSound.isDefEqCastB_levelWF hA).1
    exact ⟨hA1, ihb fun B hB => (List.mem_cons.mp hB).elim (· ▸ hA1) (hΓ B)⟩
  | forallEDF _ _ hA _ ihA ihB =>
    have hA1 := (UnivTcFullCicSound.isDefEqCastB_levelWF hA).1
    exact ⟨ihA hΓ, ihB fun B hB => (List.mem_cons.mp hB).elim (· ▸ hA1) (hΓ B)⟩
  | defeq _ hAB _ _ _ => exact (UnivTcFullCicSound.isDefEqCastB_levelWF hAB).2
  | beta _ hA _ ha _ ihb _ =>
    have hA1 := (UnivTcFullCicSound.isDefEqCastB_levelWF hA).1
    exact VExpr.levelWF_inst (ihb fun B hB => (List.mem_cons.mp hB).elim (· ▸ hA1) (hΓ B))
      (UnivTcFullCicSound.isDefEqCastB_levelWF ha).1
  | proofIrrel hp _ _ _ _ _ => exact (UnivTcFullCicSound.isDefEqCastB_levelWF hp).1
  | extra _ _ hwfE _ => exact VExpr.levelWF_instL _ hwfE
  | ctx_conv _ hA _ _ ihe =>
    have hA1 := (UnivTcFullCicSound.isDefEqCastB_levelWF hA).1
    refine ihe fun B hB => ?_
    rcases List.mem_append.mp hB with hPre | hCons
    · exact hΓ B (List.mem_append.mpr (Or.inl hPre))
    · rcases List.mem_cons.mp hCons with rfl | hTl
      · exact hA1
      · exact hΓ B (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hTl)))
  | proj_coherence_prop hOc => exact False.elim hOc
  | proj_coherence_sort hOc => exact False.elim hOc
  | proj_coherence_eqTy hOc => exact False.elim hOc

/-- Every `.sort u` subexpression has `u.eval v ≤ 6` and every `.const` level has `≤ 3`. -/
@[expose] def v2Sort6Bound (lps : List LkName) (v : Nat → Nat) : LkExpr → Prop
  | .sort u => ∀ u', lkLevelToVLevel lps u = some u' → u'.eval v ≤ 6
  | .const _ ls => ∀ l ∈ ls, ∀ l', lkLevelToVLevel lps l = some l' → l'.eval v ≤ 3
  | .app f a => v2Sort6Bound lps v f ∧ v2Sort6Bound lps v a
  | .lam _ d b _ | .forallE _ d b _ => v2Sort6Bound lps v d ∧ v2Sort6Bound lps v b
  | .letE _ t val b _ => v2Sort6Bound lps v t ∧ v2Sort6Bound lps v val ∧ v2Sort6Bound lps v b
  | .mdata _ c | .proj _ _ c => v2Sort6Bound lps v c
  | .bvar _ | .fvar _ | .mvar _ | .lit _ => True

/-- Type-position universe guard: `Sort 7` allowed in type positions (`.sort`, `.forallE`,
`.letE` type/body, `.app` fn), while every `.lam`, `.app` arg, and `.letE` value satisfies
`v2Sort6Bound` (`≤ 6`). Closed under `whnf`, `beta`, `zeta`, `delta`, `infer`, `mk_pi`, `eta`! -/
@[expose] def v2Sort7Type (lps : List LkName) (v : Nat → Nat) : LkExpr → Prop
  | .const _ ls => ∀ l ∈ ls, ∀ l', lkLevelToVLevel lps l = some l' → l'.eval v ≤ 3
  | .lam _ d b _ => v2Sort6Bound lps v d ∧ v2Sort6Bound lps v b
  | .app f a => v2Sort7Type lps v f ∧ v2Sort6Bound lps v a
  | .forallE _ d b _ => v2Sort7Type lps v d ∧ v2Sort7Type lps v b
  | .letE _ t val b _ => v2Sort7Type lps v t ∧ v2Sort6Bound lps v val ∧ v2Sort7Type lps v b
  | .mdata _ c | .proj _ _ c => v2Sort7Type lps v c
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => True

theorem v2Sort6Bound_to_sort7Type {lps : List LkName} {v : Nat → Nat} :
    ∀ {e : LkExpr}, v2Sort6Bound lps v e → v2Sort7Type lps v e := by
  intro e; induction e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ => intro _; trivial
  | const _ _ => exact id
  | app _ _ ihf iha => rintro ⟨hf, ha⟩; exact ⟨ihf hf, ha⟩
  | lam _ _ _ _ _ _ => exact id
  | forallE _ _ _ _ ihd ihb => rintro ⟨hd, hb⟩; exact ⟨ihd hd, ihb hb⟩
  | letE _ _ _ _ _ iht _ ihb => rintro ⟨ht, hv, hb⟩; exact ⟨iht ht, hv, ihb hb⟩
  | mdata _ _ ih | proj _ _ _ ih => exact ih

theorem v2Sort6Bound_eqv_iff {lps : List LkName} {v : Nat → Nat} :
    ∀ {e1 e2 : LkExpr}, lkExprNoMData e1 = true → lkExprNoMData e2 = true → e1.eqv e2 = true →
      (v2Sort6Bound lps v e1 ↔ v2Sort6Bound lps v e2) := by
  intro e1; induction e1 with
  | bvar _ =>
    intro e2 _ _ he; cases e2 with
    | bvar _ => exact Iff.rfl | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | fvar _ =>
    intro e2 _ _ he; cases e2 with
    | fvar _ => exact Iff.rfl | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | mvar _ =>
    intro e2 _ _ he; cases e2 with
    | mvar _ => exact Iff.rfl | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | lit _ =>
    intro e2 _ _ he; cases e2 with
    | lit _ => exact Iff.rfl | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | sort _ =>
    intro e2 _ _ he; cases e2 with
    | sort _ => simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at he; subst he; exact Iff.rfl
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | const _ _ =>
    intro e2 _ _ he; cases e2 with
    | const _ _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true, beq_iff_eq] at he
      rcases he with ⟨_, hls⟩; subst hls; exact Iff.rfl
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | app _ _ ihf iha =>
    intro e2 h1 h2 he; cases e2 with
    | app _ _ =>
      simp only [lkExprNoMData, Bool.and_eq_true] at h1 h2
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at he
      exact and_congr (ihf h1.1 h2.1 he.1) (iha h1.2 h2.2 he.2)
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | lam _ _ _ _ ihd ihb =>
    intro e2 h1 h2 he; cases e2 with
    | lam _ _ _ _ =>
      simp only [lkExprNoMData, Bool.and_eq_true] at h1 h2
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
        Bool.and_eq_true] at he
      exact and_congr (ihd h1.1 h2.1 he.1) (ihb h1.2 h2.2 he.2)
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | forallE _ _ _ _ ihd ihb =>
    intro e2 h1 h2 he; cases e2 with
    | forallE _ _ _ _ =>
      simp only [lkExprNoMData, Bool.and_eq_true] at h1 h2
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
        Bool.and_eq_true] at he
      exact and_congr (ihd h1.1 h2.1 he.1) (ihb h1.2 h2.2 he.2)
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | letE _ _ _ _ _ iht ihv ihb =>
    intro e2 h1 h2 he; cases e2 with
    | letE _ _ _ _ _ =>
      simp only [lkExprNoMData, Bool.and_eq_true] at h1 h2
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.and_true,
        Bool.and_eq_true] at he
      exact and_congr (iht h1.1.1 h2.1.1 he.1.1.2)
        (and_congr (ihv h1.1.2 h2.1.2 he.1.2) (ihb h1.2 h2.2 he.2))
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | mdata _ _ => intro _ h1 _ _; simp [lkExprNoMData] at h1
  | proj _ _ _ ihc =>
    intro e2 h1 h2 he; cases e2 with
    | proj _ _ c2 =>
      simp only [lkExprNoMData] at h1 h2
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at he
      exact ihc (e2 := c2) h1 h2 he.2
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he

theorem v2Sort7Type_eqv_iff {lps : List LkName} {v : Nat → Nat} :
    ∀ {e1 e2 : LkExpr}, lkExprNoMData e1 = true → lkExprNoMData e2 = true → e1.eqv e2 = true →
      (v2Sort7Type lps v e1 ↔ v2Sort7Type lps v e2) := by
  intro e1; induction e1 with
  | bvar _ =>
    intro e2 _ _ he; cases e2 with
    | bvar _ => exact Iff.rfl | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | fvar _ =>
    intro e2 _ _ he; cases e2 with
    | fvar _ => exact Iff.rfl | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | mvar _ =>
    intro e2 _ _ he; cases e2 with
    | mvar _ => exact Iff.rfl | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | sort _ =>
    intro e2 _ _ he; cases e2 with
    | sort _ => exact Iff.rfl | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | lit _ =>
    intro e2 _ _ he; cases e2 with
    | lit _ => exact Iff.rfl | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | const _ _ =>
    intro e2 _ _ he; cases e2 with
    | const _ _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true, beq_iff_eq] at he
      rcases he with ⟨_, hls⟩; subst hls; exact Iff.rfl
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | app _ _ ihf _ =>
    intro e2 h1 h2 he; cases e2 with
    | app _ _ =>
      simp only [lkExprNoMData, Bool.and_eq_true] at h1 h2
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at he
      exact and_congr (ihf h1.1 h2.1 he.1) (v2Sort6Bound_eqv_iff h1.2 h2.2 he.2)
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | lam _ _ _ _ _ _ =>
    intro e2 h1 h2 he; cases e2 with
    | lam _ _ _ _ =>
      simp only [lkExprNoMData, Bool.and_eq_true] at h1 h2
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
        Bool.and_eq_true] at he
      exact and_congr (v2Sort6Bound_eqv_iff h1.1 h2.1 he.1) (v2Sort6Bound_eqv_iff h1.2 h2.2 he.2)
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | forallE _ _ _ _ ihd ihb =>
    intro e2 h1 h2 he; cases e2 with
    | forallE _ _ _ _ =>
      simp only [lkExprNoMData, Bool.and_eq_true] at h1 h2
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
        Bool.and_eq_true] at he
      exact and_congr (ihd h1.1 h2.1 he.1) (ihb h1.2 h2.2 he.2)
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | letE _ _ _ _ _ iht _ ihb =>
    intro e2 h1 h2 he; cases e2 with
    | letE _ _ _ _ _ =>
      simp only [lkExprNoMData, Bool.and_eq_true] at h1 h2
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.and_true,
        Bool.and_eq_true] at he
      exact and_congr (iht h1.1.1 h2.1.1 he.1.1.2)
        (and_congr (v2Sort6Bound_eqv_iff h1.1.2 h2.1.2 he.1.2) (ihb h1.2 h2.2 he.2))
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he
  | mdata _ _ => intro _ h1 _ _; simp [lkExprNoMData] at h1
  | proj _ _ _ ihc =>
    intro e2 h1 h2 he; cases e2 with
    | proj _ _ c2 =>
      simp only [lkExprNoMData] at h1 h2
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at he
      exact ihc (e2 := c2) h1 h2 he.2
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at he

theorem v2Sort6Bound_lift {lps : List LkName} {v : Nat → Nat} (d : Nat) :
    ∀ {e : LkExpr} (s : Nat), v2Sort6Bound lps v e →
      v2Sort6Bound lps v (e.liftLooseBVarsPure s d) := by
  intro e; induction e with
  | bvar i =>
    intro s _
    unfold LkExpr.liftLooseBVarsPure
    by_cases hd0 : d = 0
    · rw [ite_eq_left hd0]; trivial
    · rw [ite_eq_right hd0]; dsimp only; split <;> trivial
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro s h; unfold LkExpr.liftLooseBVarsPure
    by_cases hd0 : d = 0 <;> simp [hd0, h]
  | app _ _ ihf iha =>
    intro s h; unfold LkExpr.liftLooseBVarsPure
    by_cases hd0 : d = 0
    · rw [ite_eq_left hd0]; exact h
    · rw [ite_eq_right hd0]; exact ⟨ihf s h.1, iha s h.2⟩
  | lam _ _ _ _ ihd ihb | forallE _ _ _ _ ihd ihb =>
    intro s h; unfold LkExpr.liftLooseBVarsPure
    by_cases hd0 : d = 0
    · rw [ite_eq_left hd0]; exact h
    · rw [ite_eq_right hd0]; exact ⟨ihd s h.1, ihb (s + 1) h.2⟩
  | letE _ _ _ _ _ iht ihv ihb =>
    intro s h; unfold LkExpr.liftLooseBVarsPure
    by_cases hd0 : d = 0
    · rw [ite_eq_left hd0]; exact h
    · rw [ite_eq_right hd0]; exact ⟨iht s h.1, ihv s h.2.1, ihb (s + 1) h.2.2⟩
  | mdata _ _ ih | proj _ _ _ ih =>
    intro s h; unfold LkExpr.liftLooseBVarsPure
    by_cases hd0 : d = 0
    · rw [ite_eq_left hd0]; exact h
    · rw [ite_eq_right hd0]; exact ih s h

theorem v2Sort6Bound_instPure {lps : List LkName} {v : Nat → Nat} (ss : List LkExpr) (rev : Bool)
    (hss : ∀ x ∈ ss, v2Sort6Bound lps v x) :
    ∀ {e : LkExpr} (off : Nat), v2Sort6Bound lps v e →
      v2Sort6Bound lps v (e.instantiatePure off ss rev) := by
  intro e; induction e with
  | bvar i =>
    intro off h; unfold LkExpr.instantiatePure
    by_cases hemp : ss.isEmpty = true
    · rw [ite_eq_left hemp]; exact h
    · rw [ite_eq_right hemp]; dsimp only
      by_cases hlt : i < off
      · rw [ite_eq_left hlt]; trivial
      · rw [ite_eq_right hlt]
        by_cases hrel : i - off < ss.length
        · rw [ite_eq_left hrel]
          let idx := if rev then ss.length - 1 - (i - off) else i - off
          have hIdxLt : idx < ss.length := by dsimp only [idx]; cases rev <;> simp <;> omega
          have hGet : v2Sort6Bound lps v (ss.getD idx (.bvar 0)) := by
            rw [List.getD, List.getElem?_eq_getElem hIdxLt]
            exact hss _ (List.getElem_mem hIdxLt)
          by_cases ho : off = 0
          · rw [ite_eq_left ho]; exact hGet
          · rw [ite_eq_right ho]; exact v2Sort6Bound_lift off 0 hGet
        · rw [ite_eq_right hrel]; trivial
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro off h; unfold LkExpr.instantiatePure
    by_cases hemp : ss.isEmpty = true <;> simp [hemp, h]
  | app _ _ ihf iha =>
    intro off h; unfold LkExpr.instantiatePure
    by_cases hemp : ss.isEmpty = true
    · rw [ite_eq_left hemp]; exact h
    · rw [ite_eq_right hemp]; exact ⟨ihf off h.1, iha off h.2⟩
  | lam _ _ _ _ ihd ihb | forallE _ _ _ _ ihd ihb =>
    intro off h; unfold LkExpr.instantiatePure
    by_cases hemp : ss.isEmpty = true
    · rw [ite_eq_left hemp]; exact h
    · rw [ite_eq_right hemp]; exact ⟨ihd off h.1, ihb (off + 1) h.2⟩
  | letE _ _ _ _ _ iht ihv ihb =>
    intro off h; unfold LkExpr.instantiatePure
    by_cases hemp : ss.isEmpty = true
    · rw [ite_eq_left hemp]; exact h
    · rw [ite_eq_right hemp]; exact ⟨iht off h.1, ihv off h.2.1, ihb (off + 1) h.2.2⟩
  | mdata _ _ ih | proj _ _ _ ih =>
    intro off h; unfold LkExpr.instantiatePure
    by_cases hemp : ss.isEmpty = true
    · rw [ite_eq_left hemp]; exact h
    · rw [ite_eq_right hemp]; exact ih off h

theorem v2Sort7Type_instPure {lps : List LkName} {v : Nat → Nat} (ss : List LkExpr) (rev : Bool)
    (hss : ∀ x ∈ ss, v2Sort6Bound lps v x) :
    ∀ {e : LkExpr} (off : Nat), v2Sort7Type lps v e →
      v2Sort7Type lps v (e.instantiatePure off ss rev) := by
  intro e; induction e with
  | bvar i =>
    intro off h; unfold LkExpr.instantiatePure
    by_cases hemp : ss.isEmpty = true
    · rw [ite_eq_left hemp]; exact h
    · rw [ite_eq_right hemp]; dsimp only
      by_cases hlt : i < off
      · rw [ite_eq_left hlt]; trivial
      · rw [ite_eq_right hlt]
        by_cases hrel : i - off < ss.length
        · rw [ite_eq_left hrel]
          let idx := if rev then ss.length - 1 - (i - off) else i - off
          have hIdxLt : idx < ss.length := by dsimp only [idx]; cases rev <;> simp <;> omega
          have hGet : v2Sort6Bound lps v (ss.getD idx (.bvar 0)) := by
            rw [List.getD, List.getElem?_eq_getElem hIdxLt]
            exact hss _ (List.getElem_mem hIdxLt)
          by_cases ho : off = 0
          · rw [ite_eq_left ho]; exact v2Sort6Bound_to_sort7Type hGet
          · rw [ite_eq_right ho]; exact v2Sort6Bound_to_sort7Type (v2Sort6Bound_lift off 0 hGet)
        · rw [ite_eq_right hrel]; trivial
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro off h; unfold LkExpr.instantiatePure
    by_cases hemp : ss.isEmpty = true <;> simp [hemp, h]
  | app _ _ ihf _ =>
    intro off h; unfold LkExpr.instantiatePure
    by_cases hemp : ss.isEmpty = true
    · rw [ite_eq_left hemp]; exact h
    · rw [ite_eq_right hemp]; exact ⟨ihf off h.1, v2Sort6Bound_instPure ss rev hss off h.2⟩
  | lam _ _ _ _ _ _ =>
    intro off h; unfold LkExpr.instantiatePure
    by_cases hemp : ss.isEmpty = true
    · rw [ite_eq_left hemp]; exact h
    · rw [ite_eq_right hemp]
      exact ⟨v2Sort6Bound_instPure ss rev hss off h.1,
        v2Sort6Bound_instPure ss rev hss (off + 1) h.2⟩
  | forallE _ _ _ _ ihd ihb =>
    intro off h; unfold LkExpr.instantiatePure
    by_cases hemp : ss.isEmpty = true
    · rw [ite_eq_left hemp]; exact h
    · rw [ite_eq_right hemp]; exact ⟨ihd off h.1, ihb (off + 1) h.2⟩
  | letE _ _ _ _ _ iht _ ihb =>
    intro off h; unfold LkExpr.instantiatePure
    by_cases hemp : ss.isEmpty = true
    · rw [ite_eq_left hemp]; exact h
    · rw [ite_eq_right hemp]
      exact ⟨iht off h.1, v2Sort6Bound_instPure ss rev hss off h.2.1, ihb (off + 1) h.2.2⟩
  | mdata _ _ ih | proj _ _ _ ih =>
    intro off h; unfold LkExpr.instantiatePure
    by_cases hemp : ss.isEmpty = true
    · rw [ite_eq_left hemp]; exact h
    · rw [ite_eq_right hemp]; exact ih off h

private theorem v2Level_eval_le_tcEval3 {lps : List LkName} {v : Nat → Nat}
    (hv3 : ∀ i, v i ≤ 3) : ∀ {u : LkLevel} {u' : VLevel},
      lkLevelToVLevel lps u = some u' → u'.eval v ≤ tcEvalLevel3 u
  | .zero, _, h => by simp [lkLevelToVLevel] at h; subst h; simp [VLevel.eval, tcEvalLevel3]
  | .succ u, _, h => by
    simp only [lkLevelToVLevel] at h
    cases hu : lkLevelToVLevel lps u with
    | none => rw [hu] at h; cases h
    | some u' =>
      rw [hu] at h; injection h with hEq; subst hEq
      have ih := v2Level_eval_le_tcEval3 hv3 hu
      simp only [VLevel.eval, tcEvalLevel3]; omega
  | .max a b, _, h => by
    simp only [lkLevelToVLevel] at h
    cases ha : lkLevelToVLevel lps a with
    | none => rw [ha] at h; cases h
    | some a' =>
      cases hb : lkLevelToVLevel lps b with
      | none => rw [ha, hb] at h; cases h
      | some b' =>
        rw [ha, hb] at h; injection h with hEq; subst hEq
        have iha := v2Level_eval_le_tcEval3 hv3 ha; have ihb := v2Level_eval_le_tcEval3 hv3 hb
        simp only [VLevel.eval, tcEvalLevel3, Nat.max_def]; split <;> split <;> omega
  | .imax a b, _, h => by
    simp only [lkLevelToVLevel] at h
    cases ha : lkLevelToVLevel lps a with
    | none => rw [ha] at h; cases h
    | some a' =>
      cases hb : lkLevelToVLevel lps b with
      | none => rw [ha, hb] at h; cases h
      | some b' =>
        rw [ha, hb] at h; injection h with hEq; subst hEq
        have iha := v2Level_eval_le_tcEval3 hv3 ha; have ihb := v2Level_eval_le_tcEval3 hv3 hb
        simp only [VLevel.eval, tcEvalLevel3, Nat.max_def]
        split <;> (try split) <;> (try split) <;> omega
  | .param nm, _, h => by
    simp only [lkLevelToVLevel] at h
    cases hidx : lkLookupParamIdx lps nm with
    | none => rw [hidx] at h; cases h
    | some idx =>
      rw [hidx] at h; injection h with hEq; subst hEq
      simp only [VLevel.eval, tcEvalLevel3]; exact hv3 idx
  | .mvar _, _, h => by simp [lkLevelToVLevel] at h

private theorem v2Level_eval_eq_lkEval {lps : List LkName} (v : Nat → Nat) :
    ∀ {u : LkLevel} {u' : VLevel}, lkLevelToVLevel lps u = some u' →
      u'.eval v =
        u.eval (fun nm => match lkLookupParamIdx lps nm with | some i => v i | none => 0)
  | .zero, _, h => by simp [lkLevelToVLevel] at h; subst h; rfl
  | .succ a, _, h => by
    simp only [lkLevelToVLevel] at h
    cases ha : lkLevelToVLevel lps a with
    | none => rw [ha] at h; cases h
    | some a' =>
      rw [ha] at h; injection h with he; subst he
      simp [VLevel.eval, LkLevel.eval, v2Level_eval_eq_lkEval v ha]
  | .max a b, _, h => by
    simp only [lkLevelToVLevel] at h
    cases ha : lkLevelToVLevel lps a with
    | none => rw [ha] at h; cases h
    | some a' =>
      cases hb : lkLevelToVLevel lps b with
      | none => rw [ha, hb] at h; cases h
      | some b' =>
        rw [ha, hb] at h; injection h with he; subst he
        simp [VLevel.eval, LkLevel.eval, v2Level_eval_eq_lkEval v ha, v2Level_eval_eq_lkEval v hb]
  | .imax a b, _, h => by
    simp only [lkLevelToVLevel] at h
    cases ha : lkLevelToVLevel lps a with
    | none => rw [ha] at h; cases h
    | some a' =>
      cases hb : lkLevelToVLevel lps b with
      | none => rw [ha, hb] at h; cases h
      | some b' =>
        rw [ha, hb] at h; injection h with he; subst he
        simp [VLevel.eval, LkLevel.eval, lkNatIMax,
          v2Level_eval_eq_lkEval v ha, v2Level_eval_eq_lkEval v hb]
  | .param nm, _, h => by
    simp only [lkLevelToVLevel] at h
    cases hi : lkLookupParamIdx lps nm with
    | none => rw [hi] at h; cases h
    | some i => rw [hi] at h; injection h with he; subst he; simp [VLevel.eval, LkLevel.eval, hi]
  | .mvar _, _, h => by simp [lkLevelToVLevel] at h

private theorem v2LkLookupParam_mem :
    ∀ {ps : List LkName} {vs : List LkLevel} {nm : LkName} {w : LkLevel},
      lkLookupParam ps vs nm = some w → w ∈ vs
  | [], _, _, _, h => by simp [lkLookupParam] at h
  | _ :: _, [], _, _, h => by simp [lkLookupParam] at h
  | p :: ps, v0 :: vs, nm, w, h => by
    simp only [lkLookupParam] at h
    by_cases hpn : (p == nm) = true
    · simp only [hpn, ↓reduceIte, Option.some.injEq] at h; subst h; exact List.mem_cons_self
    · simp only [hpn, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (v2LkLookupParam_mem h)

theorem v2Sort6Bound_of_tcBound8 {lps : List LkName} {v : Nat → Nat} (hv3 : ∀ i, v i ≤ 3) :
    ∀ {e : LkExpr}, tcBound8Expr e = true → v2Sort6Bound lps v e := by
  intro e; induction e with
  | bvar _ => intro _; trivial
  | sort u =>
    intro h u' hu'
    simp only [tcBound8Expr, decide_eq_true_eq] at h
    exact Nat.le_trans (v2Level_eval_le_tcEval3 hv3 hu') h
  | const nm ls =>
    intro h l hl l' hl'
    simp only [tcBound8Expr, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact Nat.le_trans (v2Level_eval_le_tcEval3 hv3 hl') (h.2 l hl)
  | app _ _ ihf iha =>
    intro h; simp only [tcBound8Expr, Bool.and_eq_true] at h; exact ⟨ihf h.1, iha h.2⟩
  | lam _ _ _ _ ihd ihb | forallE _ _ _ _ ihd ihb =>
    intro h; simp only [tcBound8Expr, Bool.and_eq_true] at h; exact ⟨ihd h.1, ihb h.2⟩
  | letE _ _ _ _ _ iht ihv ihb =>
    intro h; simp only [tcBound8Expr, Bool.and_eq_true] at h
    exact ⟨iht h.1.1, ihv h.1.2, ihb h.2⟩
  | fvar _ | mvar _ | lit _ | mdata _ _ | proj _ _ _ => intro h; simp [tcBound8Expr] at h

theorem v2Sort6Bound_instLParams_of_tcBound8 {lps : List LkName} {v : Nat → Nat}
    (hv3 : ∀ i, v i ≤ 3) {ps : List LkName} {vs : List LkLevel}
    (hvs : ∀ l ∈ vs, ∃ l', lkLevelToVLevel lps l = some l' ∧ l'.eval v ≤ 3) :
    ∀ {e : LkExpr}, tcBound8Expr e = true → v2Sort6Bound lps v (e.instantiateLParamsPure ps vs)
      := by
  let ρ : LkName → Nat := fun nm => match lkLookupParamIdx lps nm with | some i => v i | none => 0
  have hSub3 : ∀ {u : LkLevel} {u' : VLevel},
      lkLevelToVLevel lps (u.substParams ps vs) = some u' → u'.eval v ≤ tcEvalLevel3 u := by
    have hRaw : ∀ u : LkLevel, (UnivTcInferCoreWpBase.lkLevelSubstParamsRaw u ps vs).eval ρ ≤
        tcEvalLevel3 u := by
      intro u; induction u with
      | zero => simp [UnivTcInferCoreWpBase.lkLevelSubstParamsRaw, LkLevel.eval, tcEvalLevel3]
      | succ a ih =>
        simp only [UnivTcInferCoreWpBase.lkLevelSubstParamsRaw, LkLevel.eval, tcEvalLevel3]; omega
      | max a b iha ihb =>
        simp only [UnivTcInferCoreWpBase.lkLevelSubstParamsRaw, LkLevel.eval, tcEvalLevel3,
          Nat.max_def]
        split <;> split <;> omega
      | imax a b iha ihb =>
        simp only [UnivTcInferCoreWpBase.lkLevelSubstParamsRaw, LkLevel.eval, lkNatIMax,
          tcEvalLevel3, Nat.max_def]
        split <;> (try split) <;> (try split) <;> omega
      | param nm =>
        simp only [UnivTcInferCoreWpBase.lkLevelSubstParamsRaw, tcEvalLevel3]
        cases hlu : lkLookupParam ps vs nm with
        | none =>
          simp only [Option.getD_none, LkLevel.eval, ρ]
          cases lkLookupParamIdx lps nm with
          | none => dsimp only; omega
          | some i => exact hv3 i
        | some w =>
          simp only [Option.getD_some]
          obtain ⟨w', hw', hle⟩ := hvs w (v2LkLookupParam_mem hlu)
          rw [← v2Level_eval_eq_lkEval v hw']; exact hle
      | mvar nm =>
        simp only [UnivTcInferCoreWpBase.lkLevelSubstParamsRaw, LkLevel.eval, tcEvalLevel3, ρ]
        cases lkLookupParamIdx lps nm with
        | none => dsimp only; omega
        | some i => dsimp only; have := hv3 i; omega
    intro u u' hu'
    rw [v2Level_eval_eq_lkEval v hu', UnivTcInferCoreWpBase.lkLevel_substParams_eval_eq_raw]
    exact hRaw u
  intro e; induction e with
  | bvar _ => intro _; unfold LkExpr.instantiateLParamsPure; split <;> trivial
  | sort u =>
    intro h; unfold LkExpr.instantiateLParamsPure
    by_cases hemp : ps.isEmpty ∨ vs.isEmpty
    · rw [ite_eq_left hemp]; exact v2Sort6Bound_of_tcBound8 hv3 h
    · rw [ite_eq_right hemp]; intro u' hu'
      simp only [tcBound8Expr, decide_eq_true_eq] at h
      exact Nat.le_trans (hSub3 hu') h
  | const nm ls =>
    intro h; unfold LkExpr.instantiateLParamsPure
    by_cases hemp : ps.isEmpty ∨ vs.isEmpty
    · rw [ite_eq_left hemp]; exact v2Sort6Bound_of_tcBound8 hv3 h
    · rw [ite_eq_right hemp]; intro l hl l' hl'
      simp only [tcBound8Expr, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
      obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hl
      exact Nat.le_trans (hSub3 hl') (h.2 u0 hu0)
  | app _ _ ihf iha =>
    intro h; unfold LkExpr.instantiateLParamsPure
    by_cases hemp : ps.isEmpty ∨ vs.isEmpty
    · rw [ite_eq_left hemp]; exact v2Sort6Bound_of_tcBound8 hv3 h
    · rw [ite_eq_right hemp]; simp only [tcBound8Expr, Bool.and_eq_true] at h
      exact ⟨ihf h.1, iha h.2⟩
  | lam _ _ _ _ ihd ihb | forallE _ _ _ _ ihd ihb =>
    intro h; unfold LkExpr.instantiateLParamsPure
    by_cases hemp : ps.isEmpty ∨ vs.isEmpty
    · rw [ite_eq_left hemp]; exact v2Sort6Bound_of_tcBound8 hv3 h
    · rw [ite_eq_right hemp]; simp only [tcBound8Expr, Bool.and_eq_true] at h
      exact ⟨ihd h.1, ihb h.2⟩
  | letE _ _ _ _ _ iht ihv ihb =>
    intro h; unfold LkExpr.instantiateLParamsPure
    by_cases hemp : ps.isEmpty ∨ vs.isEmpty
    · rw [ite_eq_left hemp]; exact v2Sort6Bound_of_tcBound8 hv3 h
    · rw [ite_eq_right hemp]; simp only [tcBound8Expr, Bool.and_eq_true] at h
      exact ⟨iht h.1.1, ihv h.1.2, ihb h.2⟩
  | fvar _ | mvar _ | lit _ | mdata _ _ | proj _ _ _ => intro h; simp [tcBound8Expr] at h

theorem v2Sort6Bound_mkAppSpine_iff {lps : List LkName} {v : Nat → Nat} :
    ∀ (f : LkExpr) (args : List LkExpr),
      v2Sort6Bound lps v (lkMkAppSpine f args) ↔
        v2Sort6Bound lps v f ∧ ∀ a ∈ args, v2Sort6Bound lps v a
  | f, [] => by simp [lkMkAppSpine]
  | f, a :: rest => by
    change v2Sort6Bound lps v (lkMkAppSpine (.app f a) rest) ↔ _
    rw [v2Sort6Bound_mkAppSpine_iff]
    simp only [v2Sort6Bound, List.mem_cons]
    exact ⟨fun ⟨⟨hf, ha⟩, hr⟩ => ⟨hf, fun x hx => hx.elim (· ▸ ha) (hr x)⟩,
      fun ⟨hf, hall⟩ => ⟨⟨hf, hall a (Or.inl rfl)⟩, fun x hx => hall x (Or.inr hx)⟩⟩

theorem v2Sort7Type_mkAppSpine_iff {lps : List LkName} {v : Nat → Nat} :
    ∀ (f : LkExpr) (args : List LkExpr),
      v2Sort7Type lps v (lkMkAppSpine f args) ↔
        v2Sort7Type lps v f ∧ ∀ a ∈ args, v2Sort6Bound lps v a
  | f, [] => by simp [lkMkAppSpine]
  | f, a :: rest => by
    change v2Sort7Type lps v (lkMkAppSpine (.app f a) rest) ↔ _
    rw [v2Sort7Type_mkAppSpine_iff]
    simp only [v2Sort7Type, List.mem_cons]
    exact ⟨fun ⟨⟨hf, ha⟩, hr⟩ => ⟨hf, fun x hx => hx.elim (· ▸ ha) (hr x)⟩,
      fun ⟨hf, hall⟩ => ⟨⟨hf, hall a (Or.inl rfl)⟩, fun x hx => hall x (Or.inr hx)⟩⟩

/-- Extended universe bound: either a bounded-7 type (`v2Sort7Type`) or a bare `.sort u`
(e.g., `Sort 8` or `Sort 9` arising inside `is_prop` / `is_def_eq_proof_irrel`). -/
@[expose] def v2Sort7OrBareSort (lps : List LkName) (v : Nat → Nat) (e : LkExpr) : Prop :=
  v2Sort7Type lps v e ∨ ∃ u, e = .sort u

theorem v2Sort7OrBareSort_of_sort7 {lps v e} (h : v2Sort7Type lps v e) :
    v2Sort7OrBareSort lps v e := Or.inl h

theorem v2Sort7OrBareSort_of_sort6 {lps v e} (h : v2Sort6Bound lps v e) :
    v2Sort7OrBareSort lps v e := Or.inl (v2Sort6Bound_to_sort7Type h)

theorem v2Sort7OrBareSort_eqv_iff {lps : List LkName} {v : Nat → Nat} {e1 e2 : LkExpr}
    (hnm1 : lkExprNoMData e1 = true) (hnm2 : lkExprNoMData e2 = true) (heqv : e1.eqv e2 = true) :
    v2Sort7OrBareSort lps v e1 ↔ v2Sort7OrBareSort lps v e2 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h7 | ⟨u, rfl⟩
    · exact Or.inl ((v2Sort7Type_eqv_iff hnm1 hnm2 heqv).mp h7)
    · cases e2 <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv; exact Or.inr ⟨_, rfl⟩
  · rcases h with h7 | ⟨u, rfl⟩
    · exact Or.inl ((v2Sort7Type_eqv_iff hnm1 hnm2 heqv).mpr h7)
    · cases e1 <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv; exact Or.inr ⟨_, rfl⟩

theorem v2Sort6Bound_abstractPure {lps : List LkName} {v : Nat → Nat} (subst : List LkExpr) :
    ∀ (e : LkExpr) (off : Nat),
      v2Sort6Bound lps v e → v2Sort6Bound lps v (e.abstractPure off subst) := by
  intro e; induction e with
  | bvar _ | sort _ | const _ _ | lit _ =>
    intro off h; unfold LkExpr.abstractPure
    by_cases hemp : subst.isEmpty = true
    · rw [ite_eq_left hemp]; exact h
    · rw [ite_eq_right hemp]; exact h
  | fvar _ | mvar _ =>
    intro off h; unfold LkExpr.abstractPure
    by_cases hemp : subst.isEmpty = true
    · rw [ite_eq_left hemp]; exact h
    · rw [ite_eq_right hemp]; dsimp only; cases lkAbstractScan _ _ _ _ _ <;> trivial
  | app _ _ ihf iha | lam _ _ _ _ ihf iha | forallE _ _ _ _ ihf iha =>
    intro off h; unfold LkExpr.abstractPure
    by_cases hemp : subst.isEmpty = true
    · rw [ite_eq_left hemp]; exact h
    · rw [ite_eq_right hemp]; exact ⟨ihf off h.1, iha _ h.2⟩
  | letE _ _ _ _ _ iht ihv ihb =>
    intro off h; unfold LkExpr.abstractPure
    by_cases hemp : subst.isEmpty = true
    · rw [ite_eq_left hemp]; exact h
    · rw [ite_eq_right hemp]; exact ⟨iht off h.1, ihv off h.2.1, ihb _ h.2.2⟩
  | mdata _ _ ih | proj _ _ _ ih =>
    intro off h; unfold LkExpr.abstractPure
    by_cases hemp : subst.isEmpty = true
    · rw [ite_eq_left hemp]; exact h
    · rw [ite_eq_right hemp]; exact ih off h

theorem v2Sort7Type_abstractPure {lps : List LkName} {v : Nat → Nat} (subst : List LkExpr) :
    ∀ (e : LkExpr) (off : Nat),
      v2Sort7Type lps v e → v2Sort7Type lps v (e.abstractPure off subst) := by
  intro e; induction e with
  | bvar _ | sort _ | const _ _ | lit _ =>
    intro off h; unfold LkExpr.abstractPure
    by_cases hemp : subst.isEmpty = true
    · rw [ite_eq_left hemp]; exact h
    · rw [ite_eq_right hemp]; exact h
  | fvar _ | mvar _ =>
    intro off h; unfold LkExpr.abstractPure
    by_cases hemp : subst.isEmpty = true
    · rw [ite_eq_left hemp]; exact h
    · rw [ite_eq_right hemp]; dsimp only; cases lkAbstractScan _ _ _ _ _ <;> trivial
  | app f a ihf _ =>
    intro off h; unfold LkExpr.abstractPure
    by_cases hemp : subst.isEmpty = true
    · rw [ite_eq_left hemp]; exact h
    · rw [ite_eq_right hemp]
      exact ⟨ihf off h.1, v2Sort6Bound_abstractPure subst a off h.2⟩
  | lam _ d b _ _ _ =>
    intro off h; unfold LkExpr.abstractPure
    by_cases hemp : subst.isEmpty = true
    · rw [ite_eq_left hemp]; exact h
    · rw [ite_eq_right hemp]
      exact ⟨v2Sort6Bound_abstractPure subst d off h.1,
        v2Sort6Bound_abstractPure subst b (off + 1) h.2⟩
  | forallE _ _ _ _ ihd ihb =>
    intro off h; unfold LkExpr.abstractPure
    by_cases hemp : subst.isEmpty = true
    · rw [ite_eq_left hemp]; exact h
    · rw [ite_eq_right hemp]; exact ⟨ihd off h.1, ihb (off + 1) h.2⟩
  | letE _ _ val _ _ iht _ ihb =>
    intro off h; unfold LkExpr.abstractPure
    by_cases hemp : subst.isEmpty = true
    · rw [ite_eq_left hemp]; exact h
    · rw [ite_eq_right hemp]
      exact ⟨iht off h.1, v2Sort6Bound_abstractPure subst val off h.2.1, ihb (off + 1) h.2.2⟩
  | mdata _ _ ih | proj _ _ _ ih =>
    intro off h; unfold LkExpr.abstractPure
    by_cases hemp : subst.isEmpty = true
    · rw [ite_eq_left hemp]; exact h
    · rw [ite_eq_right hemp]; exact ih off h

theorem v2Sort6Bound_lowerLooseBVarsPure {lps : List LkName} {v : Nat → Nat} :
    ∀ (e : LkExpr) (s d : Nat),
      v2Sort6Bound lps v e → v2Sort6Bound lps v (e.lowerLooseBVarsPure s d) := by
  intro e; induction e with
  | bvar _ =>
    intro s d _; unfold LkExpr.lowerLooseBVarsPure
    by_cases hc : d = 0 ∨ s < d
    · rw [ite_eq_left hc]; trivial
    · rw [ite_eq_right hc]; dsimp only; split <;> trivial
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro s d h; unfold LkExpr.lowerLooseBVarsPure
    by_cases hc : d = 0 ∨ s < d
    · rw [ite_eq_left hc]; exact h
    · rw [ite_eq_right hc]; exact h
  | app _ _ ihf iha | lam _ _ _ _ ihf iha | forallE _ _ _ _ ihf iha =>
    intro s d h; unfold LkExpr.lowerLooseBVarsPure
    by_cases hc : d = 0 ∨ s < d
    · rw [ite_eq_left hc]; exact h
    · rw [ite_eq_right hc]; exact ⟨ihf s d h.1, iha _ d h.2⟩
  | letE _ _ _ _ _ iht ihv ihb =>
    intro s d h; unfold LkExpr.lowerLooseBVarsPure
    by_cases hc : d = 0 ∨ s < d
    · rw [ite_eq_left hc]; exact h
    · rw [ite_eq_right hc]; exact ⟨iht s d h.1, ihv s d h.2.1, ihb (s + 1) d h.2.2⟩
  | mdata _ _ ih | proj _ _ _ ih =>
    intro s d h; unfold LkExpr.lowerLooseBVarsPure
    by_cases hc : d = 0 ∨ s < d
    · rw [ite_eq_left hc]; exact h
    · rw [ite_eq_right hc]; exact ih s d h

theorem v2Sort7Type_lowerLooseBVarsPure {lps : List LkName} {v : Nat → Nat} :
    ∀ (e : LkExpr) (s d : Nat),
      v2Sort7Type lps v e → v2Sort7Type lps v (e.lowerLooseBVarsPure s d) := by
  intro e; induction e with
  | bvar _ =>
    intro s d _; unfold LkExpr.lowerLooseBVarsPure
    by_cases hc : d = 0 ∨ s < d
    · rw [ite_eq_left hc]; trivial
    · rw [ite_eq_right hc]; dsimp only; split <;> trivial
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro s d h; unfold LkExpr.lowerLooseBVarsPure
    by_cases hc : d = 0 ∨ s < d
    · rw [ite_eq_left hc]; exact h
    · rw [ite_eq_right hc]; exact h
  | app f a ihf _ =>
    intro s d h; unfold LkExpr.lowerLooseBVarsPure
    by_cases hc : d = 0 ∨ s < d
    · rw [ite_eq_left hc]; exact h
    · rw [ite_eq_right hc]; exact ⟨ihf s d h.1, v2Sort6Bound_lowerLooseBVarsPure a s d h.2⟩
  | lam _ dom b _ _ _ =>
    intro s d h; unfold LkExpr.lowerLooseBVarsPure
    by_cases hc : d = 0 ∨ s < d
    · rw [ite_eq_left hc]; exact h
    · rw [ite_eq_right hc]
      exact ⟨v2Sort6Bound_lowerLooseBVarsPure dom s d h.1,
        v2Sort6Bound_lowerLooseBVarsPure b (s + 1) d h.2⟩
  | forallE _ _ _ _ ihd ihb =>
    intro s d h; unfold LkExpr.lowerLooseBVarsPure
    by_cases hc : d = 0 ∨ s < d
    · rw [ite_eq_left hc]; exact h
    · rw [ite_eq_right hc]; exact ⟨ihd s d h.1, ihb (s + 1) d h.2⟩
  | letE _ _ val _ _ iht _ ihb =>
    intro s d h; unfold LkExpr.lowerLooseBVarsPure
    by_cases hc : d = 0 ∨ s < d
    · rw [ite_eq_left hc]; exact h
    · rw [ite_eq_right hc]
      exact ⟨iht s d h.1, v2Sort6Bound_lowerLooseBVarsPure val s d h.2.1, ihb (s + 1) d h.2.2⟩
  | mdata _ _ ih | proj _ _ _ ih =>
    intro s d h; unfold LkExpr.lowerLooseBVarsPure
    by_cases hc : d = 0 ∨ s < d
    · rw [ite_eq_left hc]; exact h
    · rw [ite_eq_right hc]; exact ih s d h

theorem v2NoFVar_of_not_hasFVar : ∀ {e : LkExpr},
    (∀ id, ¬ v2LkExprHasFVar id e) → lkExprNoFVar e = true := by
  intro e; induction e with
  | bvar _ | sort _ | const _ _ | mvar _ | lit _ => intro _; rfl
  | fvar id => intro h; exact False.elim (h id rfl)
  | app _ _ ihf iha | lam _ _ _ _ ihf iha | forallE _ _ _ _ ihf iha =>
    intro h; simp only [lkExprNoFVar, Bool.and_eq_true]
    exact ⟨ihf fun id h1 => h id (Or.inl h1), iha fun id h2 => h id (Or.inr h2)⟩
  | letE _ _ _ _ _ iht ihv ihb =>
    intro h; simp only [lkExprNoFVar, Bool.and_eq_true]
    exact ⟨⟨iht fun id h1 => h id (Or.inl h1), ihv fun id h2 => h id (Or.inr (Or.inl h2))⟩,
      ihb fun id h3 => h id (Or.inr (Or.inr h3))⟩
  | mdata _ _ ih | proj _ _ _ ih => intro h; exact ih h

theorem v2LkExprHasFVar_lift {id : LkName} : ∀ (e : LkExpr) (s d : Nat),
    v2LkExprHasFVar id (e.liftLooseBVarsPure s d) ↔ v2LkExprHasFVar id e := by
  intro e; induction e with
  | bvar _ =>
    intro s d; unfold LkExpr.liftLooseBVarsPure
    by_cases hd : d = 0
    · rw [ite_eq_left hd]
    · rw [ite_eq_right hd]; dsimp only; split <;> rfl
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro s d; unfold LkExpr.liftLooseBVarsPure
    by_cases hd : d = 0
    · rw [ite_eq_left hd]
    · rw [ite_eq_right hd]
  | app _ _ ihf iha | lam _ _ _ _ ihf iha | forallE _ _ _ _ ihf iha =>
    intro s d; unfold LkExpr.liftLooseBVarsPure
    by_cases hd : d = 0
    · rw [ite_eq_left hd]
    · rw [ite_eq_right hd]; simp only [v2LkExprHasFVar, ihf, iha]
  | letE _ _ _ _ _ iht ihv ihb =>
    intro s d; unfold LkExpr.liftLooseBVarsPure
    by_cases hd : d = 0
    · rw [ite_eq_left hd]
    · rw [ite_eq_right hd]; simp only [v2LkExprHasFVar, iht, ihv, ihb]
  | mdata _ _ ih | proj _ _ _ ih =>
    intro s d; unfold LkExpr.liftLooseBVarsPure
    by_cases hd : d = 0
    · rw [ite_eq_left hd]
    · rw [ite_eq_right hd]; exact ih s d

theorem v2LkExprHasFVar_instPure {id : LkName} (ss : List LkExpr) (rev : Bool) :
    ∀ (e : LkExpr) (off : Nat),
      v2LkExprHasFVar id (e.instantiatePure off ss rev) →
      v2LkExprHasFVar id e ∨ ∃ a ∈ ss, v2LkExprHasFVar id a := by
  intro e; induction e with
  | bvar i =>
    intro off h; unfold LkExpr.instantiatePure at h
    by_cases hemp : ss.isEmpty = true
    · rw [ite_eq_left hemp] at h; exact Or.inl h
    · rw [ite_eq_right hemp] at h; dsimp only at h
      by_cases hlt : i < off
      · rw [ite_eq_left hlt] at h; exact Or.inl h
      · rw [ite_eq_right hlt] at h
        by_cases hlt2 : i - off < ss.length
        · rw [ite_eq_left hlt2] at h
          cases hg : ss[if rev then ss.length - 1 - (i - off) else i - off]? with
          | none =>
            have hltI : (if rev then ss.length - 1 - (i - off) else i - off) < ss.length := by
              cases rev <;> simp <;> omega
            rw [List.getElem?_eq_getElem hltI] at hg; cases hg
          | some a =>
            simp only [List.getD, hg, Option.getD_some] at h
            by_cases hoff0 : off = 0
            · rw [ite_eq_left hoff0] at h; exact Or.inr ⟨a, List.mem_of_getElem? hg, h⟩
            · rw [ite_eq_right hoff0] at h
              exact Or.inr ⟨a, List.mem_of_getElem? hg, (v2LkExprHasFVar_lift a _ _).mp h⟩
        · rw [ite_eq_right hlt2] at h; cases h
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro off h; unfold LkExpr.instantiatePure at h
    by_cases hemp : ss.isEmpty = true
    · rw [ite_eq_left hemp] at h; exact Or.inl h
    · rw [ite_eq_right hemp] at h; exact Or.inl h
  | app _ _ ihf iha | lam _ _ _ _ ihf iha | forallE _ _ _ _ ihf iha =>
    intro off h; unfold LkExpr.instantiatePure at h
    by_cases hemp : ss.isEmpty = true
    · rw [ite_eq_left hemp] at h; exact Or.inl h
    · rw [ite_eq_right hemp] at h; dsimp only [v2LkExprHasFVar] at h ⊢
      rcases h with h1 | h2
      · exact (ihf off h1).imp Or.inl (fun x => x)
      · exact (iha _ h2).imp Or.inr (fun x => x)
  | letE _ _ _ _ _ iht ihv ihb =>
    intro off h; unfold LkExpr.instantiatePure at h
    by_cases hemp : ss.isEmpty = true
    · rw [ite_eq_left hemp] at h; exact Or.inl h
    · rw [ite_eq_right hemp] at h; dsimp only [v2LkExprHasFVar] at h ⊢
      rcases h with h1 | h2 | h3
      · exact (iht off h1).imp Or.inl (fun x => x)
      · exact (ihv off h2).imp (fun x => Or.inr (Or.inl x)) (fun x => x)
      · exact (ihb _ h3).imp (fun x => Or.inr (Or.inr x)) (fun x => x)
  | mdata _ _ ih | proj _ _ _ ih =>
    intro off h; unfold LkExpr.instantiatePure at h
    by_cases hemp : ss.isEmpty = true
    · rw [ite_eq_left hemp] at h; exact Or.inl h
    · rw [ite_eq_right hemp] at h; exact ih off h

private theorem v2LkAbstractScan_fvar_mem (off n : Nat) (id : LkName) :
    ∀ (fids : List LkName) (i : Nat),
      id ∈ fids → ∃ idx, lkAbstractScan off n (.fvar id) (fids.map LkExpr.fvar) i = some idx
  | [], _, h => nomatch h
  | fid :: rest, i, h => by
    simp only [List.map_cons, lkAbstractScan]
    cases hrec : lkAbstractScan off n (.fvar id) (rest.map LkExpr.fvar) (i + 1) with
    | some idx => exact ⟨idx, rfl⟩
    | none =>
      by_cases heq : fid = id
      · subst heq; exact ⟨off + n - i - 1, by simp⟩
      · obtain ⟨idx, hidx⟩ := v2LkAbstractScan_fvar_mem off n id rest (i + 1)
          (by rcases List.mem_cons.mp h with rfl | hr; exact absurd rfl heq; exact hr)
        rw [hrec] at hidx; cases hidx

theorem v2LkExprHasFVar_abstractPure {id : LkName} (fids : List LkName) :
    ∀ (e : LkExpr) (off : Nat),
      v2LkExprHasFVar id (e.abstractPure off (fids.map LkExpr.fvar)) →
      v2LkExprHasFVar id e ∧ id ∉ fids := by
  intro e; induction e with
  | bvar _ | sort _ | const _ _ | lit _ =>
    intro off h; unfold LkExpr.abstractPure at h
    by_cases hemp : (fids.map LkExpr.fvar).isEmpty = true
    · rw [ite_eq_left hemp] at h; cases h
    · rw [ite_eq_right hemp] at h; cases h
  | mvar _ =>
    intro off h; unfold LkExpr.abstractPure at h
    by_cases hemp : (fids.map LkExpr.fvar).isEmpty = true
    · rw [ite_eq_left hemp] at h; cases h
    · rw [ite_eq_right hemp] at h; dsimp only at h
      cases hsc : lkAbstractScan _ _ _ _ _ with
      | some _ => rw [hsc] at h; cases h
      | none => rw [hsc] at h; cases h
  | fvar fid =>
    intro off h; unfold LkExpr.abstractPure at h
    by_cases hemp : (fids.map LkExpr.fvar).isEmpty = true
    · rw [ite_eq_left hemp] at h
      have hnil : fids = [] := by simpa using List.isEmpty_iff.mp hemp
      subst hnil; exact ⟨h, by simp⟩
    · rw [ite_eq_right hemp] at h; dsimp only at h
      cases hsc : lkAbstractScan off (fids.map LkExpr.fvar).length (.fvar fid)
          (fids.map LkExpr.fvar) 0 with
      | some idx => rw [hsc] at h; cases h
      | none =>
        rw [hsc] at h; dsimp only [v2LkExprHasFVar] at h; subst h
        refine ⟨rfl, fun hmem => ?_⟩
        obtain ⟨idx, hidx⟩ :=
          v2LkAbstractScan_fvar_mem off (fids.map LkExpr.fvar).length fid fids 0 hmem
        rw [hsc] at hidx; cases hidx
  | app _ _ ihf iha | lam _ _ _ _ ihf iha | forallE _ _ _ _ ihf iha =>
    intro off h; unfold LkExpr.abstractPure at h
    by_cases hemp : (fids.map LkExpr.fvar).isEmpty = true
    · rw [ite_eq_left hemp] at h
      have hnil : fids = [] := by simpa using List.isEmpty_iff.mp hemp
      subst hnil; exact ⟨h, by simp⟩
    · rw [ite_eq_right hemp] at h
      rcases h with h1 | h2
      · obtain ⟨ha, hb⟩ := ihf off h1; exact ⟨Or.inl ha, hb⟩
      · obtain ⟨ha, hb⟩ := iha _ h2; exact ⟨Or.inr ha, hb⟩
  | letE _ _ _ _ _ iht ihv ihb =>
    intro off h; unfold LkExpr.abstractPure at h
    by_cases hemp : (fids.map LkExpr.fvar).isEmpty = true
    · rw [ite_eq_left hemp] at h
      have hnil : fids = [] := by simpa using List.isEmpty_iff.mp hemp
      subst hnil; exact ⟨h, by simp⟩
    · rw [ite_eq_right hemp] at h
      rcases h with h1 | h2 | h3
      · obtain ⟨ha, hb⟩ := iht off h1; exact ⟨Or.inl ha, hb⟩
      · obtain ⟨ha, hb⟩ := ihv off h2; exact ⟨Or.inr (Or.inl ha), hb⟩
      · obtain ⟨ha, hb⟩ := ihb _ h3; exact ⟨Or.inr (Or.inr ha), hb⟩
  | mdata _ _ ih | proj _ _ _ ih =>
    intro off h; unfold LkExpr.abstractPure at h
    by_cases hemp : (fids.map LkExpr.fvar).isEmpty = true
    · rw [ite_eq_left hemp] at h
      have hnil : fids = [] := by simpa using List.isEmpty_iff.mp hemp
      subst hnil; exact ⟨h, by simp⟩
    · rw [ite_eq_right hemp] at h; exact ih off h

theorem v2LkExprHasFVar_lowerLooseBVarsPure {id : LkName} :
    ∀ (e : LkExpr) (s d : Nat),
      v2LkExprHasFVar id (e.lowerLooseBVarsPure s d) ↔ v2LkExprHasFVar id e := by
  intro e; induction e with
  | bvar _ =>
    intro s d; unfold LkExpr.lowerLooseBVarsPure
    by_cases hc : d = 0 ∨ s < d
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]; dsimp only; split <;> rfl
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro s d; unfold LkExpr.lowerLooseBVarsPure
    by_cases hc : d = 0 ∨ s < d
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]
  | app _ _ ihf iha | lam _ _ _ _ ihf iha | forallE _ _ _ _ ihf iha =>
    intro s d; unfold LkExpr.lowerLooseBVarsPure
    by_cases hc : d = 0 ∨ s < d
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]; simp only [v2LkExprHasFVar, ihf, iha]
  | letE _ _ _ _ _ iht ihv ihb =>
    intro s d; unfold LkExpr.lowerLooseBVarsPure
    by_cases hc : d = 0 ∨ s < d
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]; simp only [v2LkExprHasFVar, iht, ihv, ihb]
  | mdata _ _ ih | proj _ _ _ ih =>
    intro s d; unfold LkExpr.lowerLooseBVarsPure
    by_cases hc : d = 0 ∨ s < d
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]; exact ih s d

theorem v2LkExprHasFVar_mkAppSpine_iff {id : LkName} :
    ∀ (f : LkExpr) (args : List LkExpr),
      v2LkExprHasFVar id (lkMkAppSpine f args) ↔
        v2LkExprHasFVar id f ∨ ∃ a ∈ args, v2LkExprHasFVar id a
  | f, [] => by simp [lkMkAppSpine]
  | f, a :: rest => by
    change v2LkExprHasFVar id (lkMkAppSpine (.app f a) rest) ↔ _
    rw [v2LkExprHasFVar_mkAppSpine_iff]
    simp only [v2LkExprHasFVar, List.mem_cons]
    exact ⟨fun h => by
        rcases h with (hf | ha) | ⟨x, hx, hfx⟩
        · exact Or.inl hf
        · exact Or.inr ⟨a, Or.inl rfl, ha⟩
        · exact Or.inr ⟨x, Or.inr hx, hfx⟩,
      fun h => by
        rcases h with hf | ⟨x, rfl | hx, hfx⟩
        · exact Or.inl (Or.inl hf)
        · exact Or.inl (Or.inr hfx)
        · exact Or.inr ⟨x, hx, hfx⟩⟩

/-- Closure of a free-variable predicate `S` under the types and values in `fvSt`. -/
@[expose] def v2FVarSuppClosed (fvSt : SfFVarStore) (S : LkName → Prop) : Prop :=
  (∀ id tyE, fvSt id = some (.cdecl tyE) → S id → ∀ j, v2LkExprHasFVar j tyE → S j) ∧
  (∀ id tyE valE, fvSt id = some (.ldecl tyE valE) → S id →
    (∀ j, v2LkExprHasFVar j tyE → S j) ∧ (∀ j, v2LkExprHasFVar j valE → S j))

theorem v2FVarSuppClosed_anti {fvSt1 fvSt2 : SfFVarStore} {S : LkName → Prop}
    (hle : SfFVarStore.Le fvSt1 fvSt2) (h : v2FVarSuppClosed fvSt2 S) :
    v2FVarSuppClosed fvSt1 S :=
  ⟨fun id tyE h1 => h.1 id tyE (hle id _ h1),
   fun id tyE valE h1 => h.2 id tyE valE (hle id _ h1)⟩

/-- Compositional free-variable support relation: every `fvSt`-closed support containing `eE` also
contains `rE` (generalizes `lkExprNoFVar eE = true → lkExprNoFVar rE = true` to open telescopes!).
-/
@[expose] def v2FVarSuppRel (fvSt : SfFVarStore) (eE rE : LkExpr) : Prop :=
  ∀ S : LkName → Prop, v2FVarSuppClosed fvSt S →
    (∀ id, v2LkExprHasFVar id eE → S id) → ∀ id, v2LkExprHasFVar id rE → S id

theorem v2FVarSuppRel_refl {fvSt eE} : v2FVarSuppRel fvSt eE eE := fun _ _ h _ hi => h _ hi

theorem v2FVarSuppRel_trans {fvSt e1 e2 e3}
    (h12 : v2FVarSuppRel fvSt e1 e2) (h23 : v2FVarSuppRel fvSt e2 e3) :
    v2FVarSuppRel fvSt e1 e3 := fun S hcl h1 => h23 S hcl (h12 S hcl h1)

theorem v2FVarSuppRel_mono_fvSt {fvSt1 fvSt2 eE rE}
    (hle : SfFVarStore.Le fvSt1 fvSt2) (h : v2FVarSuppRel fvSt1 eE rE) :
    v2FVarSuppRel fvSt2 eE rE := fun S hcl => h S (v2FVarSuppClosed_anti hle hcl)

theorem v2FVarSuppRel_noFVar {fvSt eE rE} (h : v2FVarSuppRel fvSt eE rE)
    (hnf : lkExprNoFVar eE = true) : lkExprNoFVar rE = true :=
  v2NoFVar_of_not_hasFVar fun id hfv =>
    h (fun _ => False) ⟨fun _ _ _ f => f.elim, fun _ _ _ _ f => f.elim⟩
      (fun _ hj => v2LkExprHasFVar_noFVar_false hnf hj) id hfv

theorem v2FVarSuppRel_of_noFVar_r {fvSt eE rE} (hnf : lkExprNoFVar rE = true) :
    v2FVarSuppRel fvSt eE rE := fun _ _ _ _ hid =>
  False.elim (v2LkExprHasFVar_noFVar_false hnf hid)

theorem v2FVarSuppRel_of_sub {fvSt eE rE}
    (hsub : ∀ id, v2LkExprHasFVar id rE → v2LkExprHasFVar id eE) :
    v2FVarSuppRel fvSt eE rE := fun _ _ h id hid => h id (hsub id hid)

theorem v2FVarSuppRel_eqv_l {fvSt e1 e2 rE}
    (hnm1 : lkExprNoMData e1 = true) (hnm2 : lkExprNoMData e2 = true) (heqv : e1.eqv e2 = true)
    (h : v2FVarSuppRel fvSt e1 rE) : v2FVarSuppRel fvSt e2 rE :=
  fun S hcl h2 => h S hcl fun id hid => h2 id ((v2LkExprHasFVar_eqv_iff hnm1 hnm2 heqv).mp hid)

theorem v2FVarSuppRel_eqv_r {fvSt eE r1 r2}
    (hnm1 : lkExprNoMData r1 = true) (hnm2 : lkExprNoMData r2 = true) (heqv : r1.eqv r2 = true)
    (h : v2FVarSuppRel fvSt eE r1) : v2FVarSuppRel fvSt eE r2 :=
  fun S hcl h1 id hid => h S hcl h1 id ((v2LkExprHasFVar_eqv_iff hnm1 hnm2 heqv).mpr hid)

/-- `TrExprCastB` respects syntactic `LkExpr.eqv` (ignoring binder names, binder infos, nonDep,
and mdata wrappers). -/
theorem v2TrCastB_of_eqv {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {e1 e2 : LkExpr} {e' : VExpr}
    (heq : e1.eqv e2 = true) (h : TrExprCastB InBound bud env oc lkenv lps v Δ e1 e') :
    TrExprCastB InBound bud env oc lkenv lps v Δ e2 e' := by
  induction h generalizing e2 with
  | bvar hlu =>
    cases e2 with
    | bvar j =>
      simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at heq; subst heq; exact .bvar hlu
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | fvar hlu =>
    cases e2 with
    | fvar j =>
      simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at heq; subst heq; exact .fvar hlu
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | sort hu =>
    cases e2 with
    | sort u2 =>
      simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at heq; subst heq; exact .sort hu
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | const hus =>
    cases e2 with
    | const nm2 us2 =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true, beq_iff_eq] at heq
      obtain ⟨rfl, rfl⟩ := heq; exact .const hus
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | app _ _ ihf iha =>
    cases e2 with
    | app f2 a2 =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at heq
      exact .app (ihf heq.1) (iha heq.2)
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | lam _ _ ihd ihb =>
    cases e2 with
    | lam _ d2 b2 _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
        Bool.and_eq_true] at heq
      exact .lam (ihd heq.1) (ihb heq.2)
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | forallE _ _ ihd ihb =>
    cases e2 with
    | forallE _ d2 b2 _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
        Bool.and_eq_true] at heq
      exact .forallE (ihd heq.1) (ihb heq.2)
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | letE _ _ hu hty hval _ iht ihv ihb =>
    cases e2 with
    | letE _ t2 v2 b2 _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.and_true,
        Bool.and_eq_true] at heq
      exact .letE (iht heq.1.1.2) (ihv heq.1.2) hu hty hval (ihb heq.2)
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | lit =>
    cases e2 with
    | lit l2 =>
      simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at heq; subst heq; exact .lit
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | mdata _ ih =>
    cases e2 with
    | mdata _ c2 =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at heq; exact .mdata (ih heq.2)
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | proj _ hty htp ih =>
    cases e2 with
    | proj s2 i2 c2 =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true, beq_iff_eq] at heq
      obtain ⟨⟨rfl, rfl⟩, hc⟩ := heq; exact .proj (ih hc) hty htp
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq

/-- `SfCtxCompatCastB` strengthened with 19-rule `TrExprCastB (≤ 8)` on every `fvSt` entry
present in `Δ`! Anti-monotone in `fvSt` (`v2CtxCompatCastB_of_storeLe`). -/
@[expose] def v2CtxCompatCastB (bud : VBudget) (env : Spec.VEnv) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) (fvSt : SfFVarStore) (Δ : VLCtx) : Prop :=
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  SfCtxCompatCastB (fun k => k ≤ 8) bud env oc lkenv lps v fvSt Δ ∧
  ∀ id d e', fvSt id = some d → Δ.lookupFVar id = some e' →
    match d with
    | .cdecl tyE => ∀ ty', TrExprS env lkenv lps Δ tyE ty' →
        TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ tyE ty'
    | .ldecl tyE valE =>
      (∀ ty', TrExprS env lkenv lps Δ tyE ty' →
        TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ tyE ty') ∧
      (∀ val', TrExprS env lkenv lps Δ valE val' →
        TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ valE val')

theorem v2CtxCompatCastB_of_storeLe {bud env lkenv lps v fvSt1 fvSt2 Δ}
    (hle : SfFVarStore.Le fvSt1 fvSt2)
    (h : v2CtxCompatCastB bud env lkenv lps v fvSt2 Δ) :
    v2CtxCompatCastB bud env lkenv lps v fvSt1 Δ :=
  ⟨sfCtxCompatCastB_of_storeLe hle h.1, fun id d e' h1 hlu => h.2 id d e' (hle id d h1) hlu⟩

theorem v2CtxCompatCastB_empty {bud env lkenv lps v fvSt} :
    v2CtxCompatCastB bud env lkenv lps v fvSt .empty :=
  ⟨(fun _ _ _ _ hlu => by cases hlu), (fun _ _ _ _ hlu => by cases hlu)⟩

/-- Strengthened 19-rule environment translation invariant: `TrEnvCastB` plus `TrExprCastB (≤ 8)`
on every constant type and safe definition RHS at every `v` with `∀ i, v i ≤ 3`! -/
@[expose] def v2TrEnvCastB (budSub bud : VBudget) (env : Spec.VEnv) (lkenv : LkEnv) : Prop :=
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv ∧
  (∀ nm ci vc, lkenv.find? nm = some ci → env.constants (lkNameToVName nm) = some vc →
    ∀ v : Nat → Nat, (∀ i, v i ≤ 3) →
      TrExprCastB (fun k => k ≤ 8) bud env oc lkenv ci.toConstantVal.levelParams v .empty
        ci.toConstantVal.type vc.type) ∧
  (∀ nm dv vc val', lkenv.findDefn? nm = some dv → dv.safety = .safeDef →
    env.constants (lkNameToVName nm) = some vc →
    TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value val' →
    ∀ v : Nat → Nat, (∀ i, v i ≤ 3) →
      TrExprCastB (fun k => k ≤ 8) bud env oc lkenv dv.toConstantVal.levelParams v .empty
        dv.value val')

/-- Free-variable store universe guard: every `cdecl` type satisfies `v2Sort7Type` and every `ldecl`
value satisfies `v2Sort6Bound`! -/
@[expose] def v2FvStSort7 (lps : List LkName) (v : Nat → Nat) (fvSt : SfFVarStore) : Prop :=
  (∀ id tyE, fvSt id = some (.cdecl tyE) → v2Sort7Type lps v tyE) ∧
  (∀ id tyE valE, fvSt id = some (.ldecl tyE valE) →
    v2Sort7Type lps v tyE ∧ v2Sort6Bound lps v valE)

theorem v2FvStSort7_anti {lps : List LkName} {v : Nat → Nat} {fvSt1 fvSt2 : SfFVarStore}
    (hle : SfFVarStore.Le fvSt1 fvSt2) (h : v2FvStSort7 lps v fvSt2) :
    v2FvStSort7 lps v fvSt1 :=
  ⟨fun id tyE h1 => h.1 id tyE (hle id _ h1),
   fun id tyE valE h1 => h.2 id tyE valE (hle id _ h1)⟩

/-- Valid bounded-8 type (either itself typed at `Sort u` with `u ≤ 8`, or top-boundary `Sort w`
with `w ≤ 8`) — preserved across all `is_def_eq_core` recursive calls! -/
@[expose] def v2GoodType (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)
    (Γ : List VExpr) (T : VExpr) : Prop :=
  (∃ u : VLevel, u.eval v ≤ 8 ∧
    HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ T (.sort u)) ∨
  (∃ w : VLevel, w.eval v ≤ 8 ∧ T = .sort w)

/-- Universal-`Δ` 19-rule `<= std3` WHNF/unfold cache validity (`c2`, `c3`, `c4`):
fvar-free entries hold universally over ALL well-formed contexts `Δ` (independent of `fvSt`!),
while fvar-bearing entries hold over `fvSt`-compatible `Δ` (or are dead via `pfxNm0`/`ngIdx0`)! -/
@[expose] def v2TcSemWhnfMapValidB (bud : VBudget) (env : Spec.VEnv) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) (pfxNm0 pfxNm : LkName) (ngIdx0 ngIdx : Nat)
    (fvSt : SfFVarStore) (H : LkHeapMap) (es : List LkExprMapEntryVal) : Prop :=
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  ∀ e ∈ es, e.state ≠ 0#32 →
    ∀ kE vE, LiveExprIn H e.key kE → LiveExprIn H e.val vE →
      lkExprFVarsGenFresh pfxNm ngIdx kE ∧ lkExprFVarsGenFresh pfxNm ngIdx vE ∧
      lkExprNoMData kE = true ∧ lkExprNoMData vE = true ∧
      (∀ u, kE = .sort u → vE = .sort u) ∧
      (lkExprNoFVar kE = true →
        tcNoLitProjMData vE = true ∧ lkExprNoFVar vE = true ∧ lkExprLC vE ∧
        (v2Sort7Type lps v kE → v2Sort7Type lps v vE) ∧
        (v2Sort6Bound lps v kE → v2Sort6Bound lps v vE) ∧
        ∀ (Δ : VLCtx) (k' T : VExpr),
          CtxWfCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx →
          TrExprS env lkenv lps Δ kE k' →
          TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ kE k' →
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx k' T →
          ∃ v', TrExprS env lkenv lps Δ vE v' ∧
            TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ vE v' ∧
            IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx k' v' T) ∧
      (lkExprNoFVar kE = false →
        lkExprFVarsGenFresh pfxNm0 ngIdx0 kE ∨
        (tcNoLitProjMData vE = true ∧ lkExprLC vE ∧ v2FVarSuppRel fvSt kE vE ∧
          (v2FvStSort7 lps v fvSt → v2Sort7Type lps v kE → v2Sort7Type lps v vE) ∧
          (v2FvStSort7 lps v fvSt → v2Sort6Bound lps v kE → v2Sort6Bound lps v vE) ∧
          ∀ (Δ : VLCtx) (k' T : VExpr),
            CtxWfCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx →
            v2CtxCompatCastB bud env lkenv lps v fvSt Δ →
            TrExprS env lkenv lps Δ kE k' →
            TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ kE k' →
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx k' T →
            ∃ v', TrExprS env lkenv lps Δ vE v' ∧
              TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ vE v' ∧
              IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx k' v' T))

/-- Universal-`Δ` 19-rule `<= std3` 7-cache validity (`c0`, `c1`, `c2..c4`, `s0`, `s1`) synced to
`(fvSt, pfxNm0, ngIdx0, pfxNm, ngIdx)`! -/
@[expose] def v2TcSemCachesValidB (bud : VBudget) (env : Spec.VEnv) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) (pfxNm0 pfxNm : LkName) (ngIdx0 ngIdx : Nat)
    (fvSt : SfFVarStore) (H : LkHeapMap) (cs : SfTcCaches) : Prop :=
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  -- `c0` (`mInfer`):
  (∀ e ∈ cs.mInfer.es, e.state ≠ 0#32 →
    ∀ kE vE, LiveExprIn H e.key kE → LiveExprIn H e.val vE →
      lkExprFVarsGenFresh pfxNm ngIdx kE ∧ lkExprFVarsGenFresh pfxNm ngIdx vE ∧
      lkExprNoMData kE = true ∧ lkExprNoMData vE = true ∧
      (lkExprNoFVar kE = true →
        tcNoLitProjMData vE = true ∧ lkExprNoFVar vE = true ∧ lkExprLC vE ∧
        v2Sort7Type lps v vE ∧
        (∃ e', TrExprS env lkenv lps .empty kE e' ∧
          TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v .empty kE e') ∧
        ∀ (Δ : VLCtx) (e' : VExpr),
          CtxWfCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx →
          TrExprS env lkenv lps Δ kE e' →
          TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ kE e' ∧
          ∃ r' u, TrExprS env lkenv lps Δ vE r' ∧
            TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ vE r' ∧
            u.WF lps.length ∧ u.eval v ≤ 8 ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx r' (.sort u)) ∧
      (lkExprNoFVar kE = false →
        lkExprFVarsGenFresh pfxNm0 ngIdx0 kE ∨
        (tcNoLitProjMData vE = true ∧ lkExprLC vE ∧ v2Sort7Type lps v vE ∧
          v2FVarSuppRel fvSt kE vE ∧
          (∀ (Δ : VLCtx),
            CtxWfCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx →
            v2CtxCompatCastB bud env lkenv lps v fvSt Δ →
            (∀ id, v2LkExprHasFVar id kE → Δ.lookupFVar id ≠ none) →
            ∃ e', TrExprS env lkenv lps Δ kE e' ∧
              TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ kE e') ∧
          ∀ (Δ : VLCtx) (e' : VExpr),
            CtxWfCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx →
            v2CtxCompatCastB bud env lkenv lps v fvSt Δ →
            TrExprS env lkenv lps Δ kE e' →
            TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ kE e' ∧
            ∃ r' u, TrExprS env lkenv lps Δ vE r' ∧
              TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ vE r' ∧
              u.WF lps.length ∧ u.eval v ≤ 8 ∧
              HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' ∧
              HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx r' (.sort u)))) ∧
  -- `c1` (`mInferOnly`):
  (∀ e ∈ cs.mInferOnly.es, e.state ≠ 0#32 →
    ∀ kE vE, LiveExprIn H e.key kE → LiveExprIn H e.val vE →
      lkExprFVarsGenFresh pfxNm ngIdx kE ∧ lkExprFVarsGenFresh pfxNm ngIdx vE ∧
      lkExprNoMData kE = true ∧ lkExprNoMData vE = true ∧
      (∀ uE, kE = .sort uE → vE = .sort (.succ uE)) ∧
      (lkExprNoFVar kE = true →
        tcNoLitProjMData vE = true ∧ lkExprNoFVar vE = true ∧ lkExprLC vE ∧
        v2Sort7OrBareSort lps v vE ∧ (v2Sort6Bound lps v kE → v2Sort7Type lps v vE) ∧
        ∀ (Δ : VLCtx) (k' T : VExpr),
          CtxWfCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx →
          TrExprS env lkenv lps Δ kE k' →
          TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ kE k' →
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx k' T →
          ∃ r' r2, TrExprS env lkenv lps Δ vE r' ∧
            TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ vE r' ∧
            vExprLevelEquiv r' r2 ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx k' r2 ∧
            ((∀ uE, vE ≠ .sort uE) →
              ∃ u : VLevel, u.eval v ≤ 8 ∧
                HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx r2 (.sort u))) ∧
      (lkExprNoFVar kE = false →
        lkExprFVarsGenFresh pfxNm0 ngIdx0 kE ∨
        (tcNoLitProjMData vE = true ∧ lkExprLC vE ∧
          v2Sort7OrBareSort lps v vE ∧ (v2Sort6Bound lps v kE → v2Sort7Type lps v vE) ∧
          v2FVarSuppRel fvSt kE vE ∧
          ∀ (Δ : VLCtx) (k' T : VExpr),
            CtxWfCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx →
            v2CtxCompatCastB bud env lkenv lps v fvSt Δ →
            TrExprS env lkenv lps Δ kE k' →
            TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ kE k' →
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx k' T →
            ∃ r' r2, TrExprS env lkenv lps Δ vE r' ∧
              TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ vE r' ∧
              vExprLevelEquiv r' r2 ∧
              HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx k' r2 ∧
              ((∀ uE, vE ≠ .sort uE) →
                ∃ u : VLevel, u.eval v ≤ 8 ∧
                  HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx r2 (.sort u))))) ∧
  -- `c2` (`mWhnf`), `c3` (`mWhnfCore`), `c4` (`mUnfold`):
  v2TcSemWhnfMapValidB bud env lkenv lps v pfxNm0 pfxNm ngIdx0 ngIdx fvSt H cs.mWhnf.es ∧
  v2TcSemWhnfMapValidB bud env lkenv lps v pfxNm0 pfxNm ngIdx0 ngIdx fvSt H cs.mWhnfCore.es ∧
  v2TcSemWhnfMapValidB bud env lkenv lps v pfxNm0 pfxNm ngIdx0 ngIdx fvSt H cs.mUnfold.es ∧
  -- `s0` (`pDefEq`):
  (∀ e ∈ cs.pDefEq.es, e.state ≠ 0#64 →
    ∀ aE bE, LiveExprIn H e.a aE → LiveExprIn H e.b bE →
      lkExprFVarsGenFresh pfxNm ngIdx aE ∧ lkExprFVarsGenFresh pfxNm ngIdx bE ∧
      lkExprNoMData aE = true ∧ lkExprNoMData bE = true ∧
      (∀ u1 u2 v1 v2, aE = .sort u1 → bE = .sort u2 →
        lkLevelToVLevel lps u1 = some v1 → lkLevelToVLevel lps u2 = some v2 → v1.Equiv v2) ∧
      (lkExprNoFVar aE = true → lkExprNoFVar bE = true →
        ∀ (Δ : VLCtx) (a' b' : VExpr),
          CtxWfCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx →
          TrExprS env lkenv lps Δ aE a' → TrExprS env lkenv lps Δ bE b' →
          TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ aE a' →
          TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ bE b' →
          ∀ (Aa Ab : VExpr),
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx a' Aa →
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx b' Ab →
            IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx a' b' Aa ∧
            IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx a' b' Ab) ∧
      ((lkExprNoFVar aE = false ∨ lkExprNoFVar bE = false) →
        (lkExprFVarsGenFresh pfxNm0 ngIdx0 aE ∧ lkExprFVarsGenFresh pfxNm0 ngIdx0 bE) ∨
        (∀ (Δ : VLCtx) (a' b' : VExpr),
          CtxWfCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx →
          v2CtxCompatCastB bud env lkenv lps v fvSt Δ →
          TrExprS env lkenv lps Δ aE a' → TrExprS env lkenv lps Δ bE b' →
          TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ aE a' →
          TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v Δ bE b' →
          ∀ (Aa Ab : VExpr),
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx a' Aa →
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx b' Ab →
            IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx a' b' Aa ∧
            IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx a' b' Ab))) ∧
  -- `s1` (`pFail`):
  (∀ e ∈ cs.pFail.es, e.state ≠ 0#64 →
    ∀ aE bE, LiveExprIn H e.a aE → LiveExprIn H e.b bE →
      lkExprFVarsGenFresh pfxNm ngIdx aE ∧ lkExprFVarsGenFresh pfxNm ngIdx bE ∧
      lkExprNoMData aE = true ∧ lkExprNoMData bE = true)

theorem v2TcSemCachesValidB_of_empty {bud env lkenv lps v pfx0 pfx idx0 idx fvSt H cs}
    (h0 : ∀ e ∈ cs.mInfer.es, e.state = 0#32) (h1 : ∀ e ∈ cs.mInferOnly.es, e.state = 0#32)
    (h2 : ∀ e ∈ cs.mWhnf.es, e.state = 0#32) (h3 : ∀ e ∈ cs.mWhnfCore.es, e.state = 0#32)
    (h4 : ∀ e ∈ cs.mUnfold.es, e.state = 0#32)
    (hs0 : ∀ e ∈ cs.pDefEq.es, e.state = 0#64) (hs1 : ∀ e ∈ cs.pFail.es, e.state = 0#64) :
    v2TcSemCachesValidB bud env lkenv lps v pfx0 pfx idx0 idx fvSt H cs :=
  ⟨fun e he hne => absurd (h0 e he) hne, fun e he hne => absurd (h1 e he) hne,
   fun e he hne => absurd (h2 e he) hne, fun e he hne => absurd (h3 e he) hne,
   fun e he hne => absurd (h4 e he) hne, fun e he hne => absurd (hs0 e he) hne,
   fun e he hne => absurd (hs1 e he) hne⟩

/-- Reset `fvSt` to `SfFVarStore.empty` across top-level calls
(updating `(pfx0, idx0) ↦ (pfx, idx)`):
all fvar-free entries are `fvSt`-independent and all old fvar-bearing entries become dead! -/
theorem v2TcSemCachesValidB_reset_fvars {bud env lkenv lps v pfx0 pfx idx0 idx fvSt H cs}
    (h : v2TcSemCachesValidB bud env lkenv lps v pfx0 pfx idx0 idx fvSt H cs) :
    v2TcSemCachesValidB bud env lkenv lps v pfx pfx idx idx SfFVarStore.empty H cs := by
  have hWhnf : ∀ {es},
      v2TcSemWhnfMapValidB bud env lkenv lps v pfx0 pfx idx0 idx fvSt H es →
      v2TcSemWhnfMapValidB bud env lkenv lps v pfx pfx idx idx SfFVarStore.empty H es :=
    fun hw e he hst kE vE hk hv =>
      let ⟨hf1, hf2, hm1, hm2, hso, hcl, _⟩ := hw e he hst kE vE hk hv
      ⟨hf1, hf2, hm1, hm2, hso, hcl, fun _ => Or.inl hf1⟩
  refine ⟨fun e he hst kE vE hk hv => ?_, fun e he hst kE vE hk hv => ?_,
    hWhnf h.2.2.1, hWhnf h.2.2.2.1, hWhnf h.2.2.2.2.1,
    fun e he hst aE bE ha hb => ?_, h.2.2.2.2.2.2⟩
  · obtain ⟨hf1, hf2, hm1, hm2, hcl, _⟩ := h.1 e he hst kE vE hk hv
    exact ⟨hf1, hf2, hm1, hm2, hcl, fun _ => Or.inl hf1⟩
  · obtain ⟨hf1, hf2, hm1, hm2, hso, hcl, _⟩ := h.2.1 e he hst kE vE hk hv
    exact ⟨hf1, hf2, hm1, hm2, hso, hcl, fun _ => Or.inl hf1⟩
  · obtain ⟨hf1, hf2, hm1, hm2, hso, hcl, _⟩ := h.2.2.2.2.2.1 e he hst aE bE ha hb
    exact ⟨hf1, hf2, hm1, hm2, hso, hcl, fun _ => Or.inl ⟨hf1, hf2⟩⟩

theorem v2TcSemWhnfMapValidB_mono {bud env lkenv lps v pfx0 pfx1 pfx2 idx0 idx1 idx2
    fvSt1 fvSt2 H es}
    (hng : ∀ nm, lkNameGenFresh pfx1 idx1 nm → lkNameGenFresh pfx2 idx2 nm)
    (hfv : SfFVarStore.Le fvSt1 fvSt2)
    (h : v2TcSemWhnfMapValidB bud env lkenv lps v pfx0 pfx1 idx0 idx1 fvSt1 H es) :
    v2TcSemWhnfMapValidB bud env lkenv lps v pfx0 pfx2 idx0 idx2 fvSt2 H es := by
  intro e he hst kE vE hk hv
  obtain ⟨hf1, hf2, hm1, hm2, hso, hcl, hop⟩ := h e he hst kE vE hk hv
  refine ⟨lkExprFVarsGenFresh_mono hng hf1, lkExprFVarsGenFresh_mono hng hf2, hm1, hm2, hso, hcl,
    fun hnf => (hop hnf).imp id fun ⟨hnop, hlc, hsupp, hs7, hs6, hopen⟩ =>
      ⟨hnop, hlc, v2FVarSuppRel_mono_fvSt hfv hsupp,
        fun hfv2 => hs7 (v2FvStSort7_anti hfv hfv2),
        fun hfv2 => hs6 (v2FvStSort7_anti hfv hfv2),
        fun Δ k' T hwf hcompat htr hcb hkT =>
          hopen Δ k' T hwf (v2CtxCompatCastB_of_storeLe hfv hcompat) htr hcb hkT⟩⟩

theorem v2TcSemCachesValidB_mono {bud env lkenv lps v pfx0 pfx1 pfx2 idx0 idx1 idx2
    fvSt1 fvSt2 H cs}
    (hng : ∀ nm, lkNameGenFresh pfx1 idx1 nm → lkNameGenFresh pfx2 idx2 nm)
    (hfv : SfFVarStore.Le fvSt1 fvSt2)
    (h : v2TcSemCachesValidB bud env lkenv lps v pfx0 pfx1 idx0 idx1 fvSt1 H cs) :
    v2TcSemCachesValidB bud env lkenv lps v pfx0 pfx2 idx0 idx2 fvSt2 H cs := by
  refine ⟨?_, ?_,
    v2TcSemWhnfMapValidB_mono hng hfv h.2.2.1,
    v2TcSemWhnfMapValidB_mono hng hfv h.2.2.2.1,
    v2TcSemWhnfMapValidB_mono hng hfv h.2.2.2.2.1, ?_, ?_⟩
  · intro e he hst kE vE hk hv
    obtain ⟨hf1, hf2, hm1, hm2, hcl, hop⟩ := h.1 e he hst kE vE hk hv
    exact ⟨lkExprFVarsGenFresh_mono hng hf1, lkExprFVarsGenFresh_mono hng hf2, hm1, hm2, hcl,
      fun hnf => (hop hnf).imp id fun ⟨hnop, hlc, hs7, hsupp, htrEx, hopen⟩ =>
        ⟨hnop, hlc, hs7, v2FVarSuppRel_mono_fvSt hfv hsupp,
          fun Δ hwf hcompat hfvIn =>
            htrEx Δ hwf (v2CtxCompatCastB_of_storeLe hfv hcompat) hfvIn,
          fun Δ e' hwf hcompat htr =>
            hopen Δ e' hwf (v2CtxCompatCastB_of_storeLe hfv hcompat) htr⟩⟩
  · intro e he hst kE vE hk hv
    obtain ⟨hf1, hf2, hm1, hm2, hso, hcl, hop⟩ := h.2.1 e he hst kE vE hk hv
    exact ⟨lkExprFVarsGenFresh_mono hng hf1, lkExprFVarsGenFresh_mono hng hf2, hm1, hm2, hso, hcl,
      fun hnf => (hop hnf).imp id fun ⟨hnop, hlc, hs7, hs6, hsupp, hopen⟩ =>
        ⟨hnop, hlc, hs7, hs6, v2FVarSuppRel_mono_fvSt hfv hsupp,
          fun Δ k' T hwf hcompat htr hcb hkT =>
            hopen Δ k' T hwf (v2CtxCompatCastB_of_storeLe hfv hcompat) htr hcb hkT⟩⟩
  · intro e he hst aE bE ha hb
    obtain ⟨hf1, hf2, hm1, hm2, hso, hcl, hop⟩ := h.2.2.2.2.2.1 e he hst aE bE ha hb
    exact ⟨lkExprFVarsGenFresh_mono hng hf1, lkExprFVarsGenFresh_mono hng hf2, hm1, hm2, hso, hcl,
      fun hnf => (hop hnf).imp id fun hopen Δ a' b' hwf hcompat htra htrb hcba hcbb =>
        hopen Δ a' b' hwf (v2CtxCompatCastB_of_storeLe hfv hcompat) htra htrb hcba hcbb⟩
  · intro e he hst aE bE ha hb
    obtain ⟨hf1, hf2, hm1, hm2⟩ := h.2.2.2.2.2.2 e he hst aE bE ha hb
    exact ⟨lkExprFVarsGenFresh_mono hng hf1, lkExprFVarsGenFresh_mono hng hf2, hm1, hm2⟩

theorem v2TcSemCachesValidB_transfer {bud env lkenv lps v pfx0 pfx idx0 idx fvSt H1 H2 cs}
    (hMap : ∀ e ∈ cs.mInfer.es ++ cs.mInferOnly.es ++ cs.mWhnf.es ++ cs.mWhnfCore.es ++
        cs.mUnfold.es, e.state ≠ 0#32 →
      (∀ kE, LiveExprIn H2 e.key kE → LiveExprIn H1 e.key kE) ∧
      (∀ vE, LiveExprIn H2 e.val vE → LiveExprIn H1 e.val vE) ∧
      (∀ vE, LiveExprIn H1 e.val vE → LiveExprIn H2 e.val vE))
    (hPset : ∀ e ∈ cs.pDefEq.es ++ cs.pFail.es, e.state ≠ 0#64 →
      (∀ aE, LiveExprIn H2 e.a aE → LiveExprIn H1 e.a aE) ∧
      (∀ bE, LiveExprIn H2 e.b bE → LiveExprIn H1 e.b bE))
    (hV : v2TcSemCachesValidB bud env lkenv lps v pfx0 pfx idx0 idx fvSt H1 cs) :
    v2TcSemCachesValidB bud env lkenv lps v pfx0 pfx idx0 idx fvSt H2 cs := by
  have hMem0 : ∀ e, e ∈ cs.mInfer.es →
      e ∈ cs.mInfer.es ++ cs.mInferOnly.es ++ cs.mWhnf.es ++ cs.mWhnfCore.es ++ cs.mUnfold.es :=
    fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ h)))
  have hMem1 : ∀ e, e ∈ cs.mInferOnly.es →
      e ∈ cs.mInfer.es ++ cs.mInferOnly.es ++ cs.mWhnf.es ++ cs.mWhnfCore.es ++ cs.mUnfold.es :=
    fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ h)))
  have hMem2 : ∀ e, e ∈ cs.mWhnf.es →
      e ∈ cs.mInfer.es ++ cs.mInferOnly.es ++ cs.mWhnf.es ++ cs.mWhnfCore.es ++ cs.mUnfold.es :=
    fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  have hMem3 : ∀ e, e ∈ cs.mWhnfCore.es →
      e ∈ cs.mInfer.es ++ cs.mInferOnly.es ++ cs.mWhnf.es ++ cs.mWhnfCore.es ++ cs.mUnfold.es :=
    fun _ h => List.mem_append_left _ (List.mem_append_right _ h)
  have hMem4 : ∀ e, e ∈ cs.mUnfold.es →
      e ∈ cs.mInfer.es ++ cs.mInferOnly.es ++ cs.mWhnf.es ++ cs.mWhnfCore.es ++ cs.mUnfold.es :=
    fun _ h => List.mem_append_right _ h
  refine ⟨fun e he hst kE vE hk hv => ?_, fun e he hst kE vE hk hv => ?_,
    fun e he hst kE vE hk hv => ?_, fun e he hst kE vE hk hv => ?_,
    fun e he hst kE vE hk hv => ?_, fun e he hst aE bE ha hb => ?_,
    fun e he hst aE bE ha hb => ?_⟩
  · have ⟨hk', hv', _⟩ := hMap e (hMem0 e he) hst
    exact hV.1 e he hst kE vE (hk' kE hk) (hv' vE hv)
  · have ⟨hk', hv', _⟩ := hMap e (hMem1 e he) hst
    exact hV.2.1 e he hst kE vE (hk' kE hk) (hv' vE hv)
  · have ⟨hk', hv', _⟩ := hMap e (hMem2 e he) hst
    exact hV.2.2.1 e he hst kE vE (hk' kE hk) (hv' vE hv)
  · have ⟨hk', hv', _⟩ := hMap e (hMem3 e he) hst
    exact hV.2.2.2.1 e he hst kE vE (hk' kE hk) (hv' vE hv)
  · have ⟨hk', hv', _⟩ := hMap e (hMem4 e he) hst
    exact hV.2.2.2.2.1 e he hst kE vE (hk' kE hk) (hv' vE hv)
  · have ⟨ha', hb'⟩ := hPset e (List.mem_append_left _ he) hst
    exact hV.2.2.2.2.2.1 e he hst aE bE (ha' aE ha) (hb' bE hb)
  · have ⟨ha', hb'⟩ := hPset e (List.mem_append_right _ he) hst
    exact hV.2.2.2.2.2.2 e he hst aE bE (ha' aE ha) (hb' bE hb)

/-- Single-witness pure 19-rule `<= std3` inductive TC body (`v2TcSemBodyB`), identical to
`v2TcSemBody` except using `v2TcSemCachesValidB` + `v2LiveVLCtxMatchesStore`! -/
@[expose] def v2TcSemBodyB (ro : RoState) (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop)
    (bud : VBudget) (env : Spec.VEnv) (lps : List LkName) (v : Nat → Nat)
    (pfxNm0 : LkName) (ngIdx0 : Nat) (fvSt : SfFVarStore)
    (H_sub : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap) (F : Mem 64 → Prop)
    (Δ : VLCtx) (k : Nat) (m : Mem 64)
    (mF mExt mEnv : Mem 64) (H_real : LkHeapMap) (dyn : SfTcDyn) (cs : SfTcCaches)
    (R_pin R_ext : BitVec 64 → Nat) (A_ext : AllocMap)
    (ngPfx ngIdx : BitVec 64) (pfxNm : LkName) (lctxNodes : List (BitVec 64)) : Prop :=
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  let R_loc : BitVec 64 → Nat := fun p => msLocRc dyn cs R_pin ngPfx p + R_ext p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  let A_base : AllocMap := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  let H := lkHeapMaskTwoZone H_sub
  m.inter ro.mem = ∅ ∧
  F mF ∧ AllocFramedIn A mF ∧ LkExtFramed A (Eq mF) ∧
  extInv H_real R_ext A_ext mExt ∧
  SfEnvCovPinned cfg H_real mEnv ∧
  RawBaseFramedIn cfg rawBase mEnv ∧
  LkHeapStrictSub H_sub H_real (rcSupp R_tot) ∧
  (∀ p, rawBase p = none ∨ A_ext p = none) ∧
  (∀ p, rawBase p = none ∨ cs.bufLive p = none) ∧
  (∀ p, A_ext p = none ∨ cs.bufLive p = none) ∧
  (∀ p, A_base p = none ∨ A p = none) ∧
  LkHeapWf H_real ∧ LkHeapNoDanglingH H_real ∧
  (∀ p e, LiveExprIn H_real p e → lkMDataDepth e ≤ cfg.M ∧ LkExprEmptyMData e) ∧
  LkHeapMpzWf H_real ∧ LkHeapMpzBoundLe H_real ∧
  (∀ p o, H_real p = some o → LkObjCsSzWf o) ∧
  LkRcInv H_real R_tot ∧
  (∀ p, rcSupp R_tot p → LkLiveObjAtH H_real p) ∧
  SfMemSafeCachesWf H_real R_pin cs ∧
  dyn.fl.toNat ≤ k ∧
  (dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64) ∧
  LkLiveObjAtH H_real dyn.d1 ∧ LkLiveObjAtH H_real dyn.d2 ∧ LkLiveObjAtH H_real dyn.dn ∧
  lctxNodes.length = Δ.entries.length ∧ LiveLctxChainMemSafe H_real lctxNodes dyn.head ∧
  (dyn.lpP = 0#64 ∨ (∃ lps', LiveLpsIn H_real dyn.lpP lps' ∧
    (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfg.R_env) dyn.lpP))) ∧
  LiveNameIn H_real ngPfx pfxNm ∧ ngIdx.toNat ≤ 0xFFFFFFFF ∧
  (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
   (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m ∧
  -- Semantic invariants synced to the EXACT SAME `(H, dyn, cs, ngPfx, ngIdx, pfxNm)`:
  (∀ id, lkNameGenFresh pfxNm0 ngIdx0 id → lkNameGenFresh pfxNm ngIdx.toNat id) ∧
  v2TcFVarStoreWf pfxNm0 pfxNm ngIdx0 ngIdx.toNat fvSt ∧
  UnivTcCicEnvWpBase.VLCtx.FVarsNodup Δ.entries ∧
  CtxWfCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx ∧
  LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env oc cfg.lkenv lps v H dyn.head Δ.entries ∧
  SfCtxCompatCastB (fun k => k ≤ 8) bud env oc cfg.lkenv lps v fvSt Δ ∧
  (dyn.lpP = 0#64 ∨ LiveLpsIn H dyn.lpP lps) ∧
  v2TcSemCachesValidB bud env cfg.lkenv lps v pfxNm0 pfxNm ngIdx0 ngIdx.toNat fvSt H cs ∧
  v2LiveVLCtxMatchesStore fvSt H dyn.head Δ.entries.length

/-- Pure 19-rule `<= std3` inductive TypeChecker invariant (`v2TcSemInvB`). -/
@[expose] def v2TcSemInvB (ro : RoState) (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop)
    (bud : VBudget) (env : Spec.VEnv) (lps : List LkName) (v : Nat → Nat)
    (pfxNm0 : LkName) (ngIdx0 : Nat) (fvSt : SfFVarStore) (dyn : SfTcDyn)
    (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap) (F : Mem 64 → Prop)
    (Δ : VLCtx) (k : Nat) (m : Mem 64) : Prop :=
  ∃ (H_sub : LkHeapMap) (mF mExt mEnv : Mem 64) (H_real : LkHeapMap)
    (cs : SfTcCaches) (R_pin R_ext : BitVec 64 → Nat) (A_ext : AllocMap)
    (ngPfx ngIdx : BitVec 64) (pfxNm : LkName) (lctxNodes : List (BitVec 64)),
    H = lkHeapMaskTwoZone H_sub ∧
    v2TcSemBodyB ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt H_sub R A F Δ k m
      mF mExt mEnv H_real dyn cs R_pin R_ext A_ext ngPfx ngIdx pfxNm lctxNodes

theorem v2AlgLe_of_parts {M : Nat} {H : LkHeapMap} {R : BitVec 64 → Nat}
    (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H)
    (hmd : ∀ p e, LiveExprIn H p e → lkMDataDepth e ≤ M ∧ LkExprEmptyMData e)
    (hmpz : LkHeapMpzWf H) (hmpzLe : LkHeapMpzBoundLe H)
    (hcsSz : ∀ p o, H p = some o → LkObjCsSzWf o)
    (hrc : LkRcInv H R) (hLive : ∀ p, rcSupp R p → LkLiveObjAtH H p) :
    LkAlgHeapInvLe M H R :=
  ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩

theorem v2TcSemInvB.to_memSafe {ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt dyn
    H R A F Δ k m}
    (h : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt dyn H R A F Δ k m) :
    SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F Δ.entries.length k m := by
  rcases h with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, lctxNodes, hH, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30,
    hm, _⟩
  exact ⟨H_sub, ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, lctxNodes, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30,
    hm⟩, hH⟩

theorem v2TcSemInvB_mono {ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt dyn H R A F Δ
    k1 k2 m}
    (hle : k1 ≤ k2)
    (h : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt dyn H R A F Δ k1 m) :
    v2TcSemInvB ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt dyn H R A F Δ k2 m := by
  rcases h with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, lctxNodes, hH, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30,
    hm, hsem⟩
  exact ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, lctxNodes, hH, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19, h20, Nat.le_trans h21 hle, h22, h23, h24, h25, h26, h27,
    h28, h29, h30, hm, hsem⟩

end

#assert_std3 tcOkValPos3
#assert_std3 tcOkValPos3_to_tcOkVal3
#assert_std3 tcOkValPos3_nonEmpty
#assert_std3 tcOkValPos3_hvPos
#assert_std3 tcOkValPos3_down_castB
#assert_std3 v2Tc4PosEntrySoundLe
#assert_std3 v2Tc4_lam_inv
#assert_std3 v2Tc4_type_uniq_castB
#assert_std3 v2Tc4_type_uniq_sort
#assert_std3 v2Tc4_pi_inj_castB
#assert_std3 v2Tc4_ctx_usesOnlyDeclared
#assert_std3 v2Tc4_noLitProjMData_of_hasType
#assert_std3 v2Tc4_nonInd_not_ind_ctor_rec
#assert_std3 v2Tc4_not_kernelHook_const
#assert_std3 v2Tc4_exprEqv_sound
#assert_std3 v2Tc4_const_delta_raw_defeq
#assert_std3 v2Tc4_not_genFresh0_of_trExprS
#assert_std3 v2Tc4_trExprS_of_noFVar_empty
#assert_std3 v2TcFVarStoreWf_ng_mono
#assert_std3 v2TcFVarStoreWf_extend
#assert_std3 v2TcSemWhnfMapValid_mono
#assert_std3 v2TcSemCachesValid_mono
#assert_std3 v2LiveVLCtxMatchesStore
#assert_std3 v2LiveVLCtxMatchesStore_mono_store
#assert_std3 v2LiveVLCtxMatchesStore_mono_on
#assert_std3 v2LiveVLCtxMatchesStore_mask_iff
#assert_std3 v2LkExprHasFVar
#assert_std3 v2LkExprHasFVar_noFVar_false
#assert_std3 v2LkExprHasFVar_eqv_iff
#assert_std3 v2Tc4_isDefEqCastB_levelWF_type
#assert_std3 v2Sort6Bound
#assert_std3 v2Sort7Type
#assert_std3 v2Sort6Bound_to_sort7Type
#assert_std3 v2Sort6Bound_eqv_iff
#assert_std3 v2Sort7Type_eqv_iff
#assert_std3 v2Sort6Bound_lift
#assert_std3 v2Sort6Bound_instPure
#assert_std3 v2Sort7Type_instPure
#assert_std3 v2Sort6Bound_of_tcBound8
#assert_std3 v2Sort6Bound_instLParams_of_tcBound8
#assert_std3 v2Sort6Bound_mkAppSpine_iff
#assert_std3 v2Sort7Type_mkAppSpine_iff
#assert_std3 v2Sort7OrBareSort
#assert_std3 v2Sort7OrBareSort_of_sort7
#assert_std3 v2Sort7OrBareSort_of_sort6
#assert_std3 v2Sort7OrBareSort_eqv_iff
#assert_std3 v2Sort6Bound_abstractPure
#assert_std3 v2Sort7Type_abstractPure
#assert_std3 v2Sort6Bound_lowerLooseBVarsPure
#assert_std3 v2Sort7Type_lowerLooseBVarsPure
#assert_std3 v2NoFVar_of_not_hasFVar
#assert_std3 v2LkExprHasFVar_lift
#assert_std3 v2LkExprHasFVar_instPure
#assert_std3 v2LkExprHasFVar_abstractPure
#assert_std3 v2LkExprHasFVar_lowerLooseBVarsPure
#assert_std3 v2LkExprHasFVar_mkAppSpine_iff
#assert_std3 v2FVarSuppClosed
#assert_std3 v2FVarSuppClosed_anti
#assert_std3 v2FVarSuppRel
#assert_std3 v2FVarSuppRel_refl
#assert_std3 v2FVarSuppRel_trans
#assert_std3 v2FVarSuppRel_mono_fvSt
#assert_std3 v2FVarSuppRel_noFVar
#assert_std3 v2FVarSuppRel_of_noFVar_r
#assert_std3 v2FVarSuppRel_of_sub
#assert_std3 v2FVarSuppRel_eqv_l
#assert_std3 v2FVarSuppRel_eqv_r
#assert_std3 v2TrCastB_of_eqv
#assert_std3 v2CtxCompatCastB
#assert_std3 v2CtxCompatCastB_of_storeLe
#assert_std3 v2CtxCompatCastB_empty
#assert_std3 v2TrEnvCastB
#assert_std3 v2FvStSort7
#assert_std3 v2FvStSort7_anti
#assert_std3 v2GoodType
#assert_std3 v2TcSemWhnfMapValidB
#assert_std3 v2TcSemCachesValidB
#assert_std3 v2TcSemCachesValidB_of_empty
#assert_std3 v2TcSemCachesValidB_reset_fvars
#assert_std3 v2TcSemWhnfMapValidB_mono
#assert_std3 v2TcSemCachesValidB_mono
#assert_std3 v2TcSemCachesValidB_transfer
#assert_std3 v2TcSemBodyB
#assert_std3 v2TcSemInvB
#assert_std3 v2AlgLe_of_parts
#assert_std3 v2TcSemInvB.to_memSafe
#assert_std3 v2TcSemInvB_mono

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Meta
