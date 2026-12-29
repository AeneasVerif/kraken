/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4DischargeTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2TcTriadCloseWalk
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDriverWit
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpCleanCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZone
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpExprBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepGates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeHelpers
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundPlainAddDecl
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseAddDeclBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
import LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 All-5 + 0-Obstruction TC4 Fusion — Shard 1: Fused Domain, Meta-Invariant, `v2Tc4Le` Check
  Walkers, & Mixed `[idProp, idPropThm, Nat]` Constructive Witness (`UnivV2All5Tc4FuseWalk`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **Decidable Unified All-5 Stream Domain (`v2All5Tc4FusePhase2Decl`, `v2All5Tc4FuseStream`,
   `lkSfV2SingleFileStd3NoMDataAll5FusedDom`):**
   covers 100% of malformed `.lksf` streams, empty `[]`, ALL bound-8 non-inductive streams
   (`lkSfV2SingleFileStd3NoMDataNoIndBound8Dom`), ALL inductive-only streams
   (`lkSfV2SingleFileStd3NoMDataIndOnlyDom`), `[Eq, quotDecl]`, AND mixed all-5 streams
   `nonIndPrefix ++ indQuotSuffix` (e.g. `[idProp, idPropThm, Nat]`!).
2. **Downward 13-Rule Valuation Transport (`isDefEqB_down_val`,
   `v2ni_hasTypeCastB_to_hasTypeB_any3`) & Direct `bud`-Level Meta-Invariant
   (`v2All5Tc4FuseMetaInv`):**
   keeps `oc = False`, `V2NonIndGEnvState boundedHierarchy8 bud env`, `SfBudDownClosed bud`, and
   `TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv` 100% synchronized at
   `bud` (ZERO `wfStd3CastB_to_cum_full` budget shift!), stepping across `empty`, `defnDecl`, and
   `thmDecl`!
3. **0-Obstruction `v2Tc4Le` Check Walkers (`v2All5Tc4Fuse_checkConstantVal_sound`,
   `v2All5Tc4Fuse_checkValHasType_sound`, `v2All5Tc4Fuse_addConst_fullCic_step`):**
   directly calls MR 206's obstruction-free `v2Tc4Le_ad{Check,EnsureSort,IsDefEq}_cic_sound` over
   `v2ModeVTc4EntrySoundLe ro Γ2` (ZERO `sfTcCompiledExtEnv` obstruction, ZERO `deps`, ZERO
   `hL2Sub`!).
4. **Concrete Mixed Stream Witness `[idProp, idPropThm, Nat]` (`v2All5BothNatLksfBytes`):**
   proves exact decoding, domain membership in `lkSfV2SingleFileStd3NoMDataAll5FusedDom`, and
   constructive `SfBytesSoundDeclContainsCastB8 v2All5BothNatLksfBytes` with 0 hypotheses!
-/

set_option autoImplicit false
set_option framecalc.check true

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2All5Tc4FuseWalk leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5Tc4FuseWalk

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.AddDecl Env.AddDeclProofs Env.InductiveCicBridge
open Env.DeclCicBridge
open TypeChecker.Spec
open TypeChecker.EngineWpState (lkTcEnvVerTag)
open Spec Spec.Cert Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open Spec.TcEnvMetaCastInv Spec.TcEnvMetaSound
open Kernel KernelV2 Wp ConcreteWitnesses FullWpCanon FullWpL2Api NativeBinMulti KissatWitness
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp
open UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeDec (heapReach_mono_roots)
open UnivAddDeclOwned UnivAddDeclCoreWpBase UnivAddDeclCoreWpEnv
open UnivArenaSnapWpBase (sfCheckNameLocalSpec)
open UnivArenaSnapWpCleanCore (sfRealC0AddDeclCoreExtEnvGen sfRealC0AddDeclCoreExtEnvGen_compat)
open UnivArenaSnapWpZoneOps (sfLeanCheckConstantValRealSpec sfLeanCheckValHasTypeRealSpec)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcFullCicBase UnivTcFullCicCastEnv
open UnivMetaCrNormTop (isDefEqB_to_isDefEqCastB)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2SimpleIndSafeState (v2HeapInv_weaken)
open UnivV2LoopInvAlignState (lkSfV2SingleFileStd3NoMDataDom)
open UnivV2LoopAlignDriverLoopStepBase (v2MvBlkMem)
open UnivV2LoopAlignPostLeavesNonInd (v2AdAlignRunMem)
open UnivV2DriverWpDeclStep (lkSfV2AdOpsRoMatch)
open UnivV2IndObsBase (v2ObsCodeSpecAll)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv LkDeclStd3GateOk)
open UnivV2CapstoneSoundStepGates (lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook)
open UnivV2SoundStepLeafCloseAddDeclBase (ad_checkName_to_local ad_addDeclCastB_defn8)
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl
  SfBytesSoundDeclContainsCastB8 lkDeclDeclaredNames lkEnvContainsDecl_defn_of_addConst
  lkEnvContainsDecl_thm_of_addConst lkEnvContainsDecl_to_vEnv
  vEnvContainsDecl_induct_of_addInduct vEnvContainsDecl_to_lkEnv)
open UnivV2QuotAndNonIndSoundPlainAddDecl (sfV2Plain_lkCheckNameSpec_of_align)
open UnivV2NonIndTcBridgeHelpers (v2NonInd_liveCtor_fieldGet v2NonInd_checkNoMf
  v2NonInd_checkNoLb_lc v2NonInd_checkDupUnivParams_nodup)
open UnivV2GfNonIndCloseWalk
open UnivV2TcTriadCloseInv
open UnivV2TcTriadCloseWalk
open UnivV2Tc4DischargeMeta
open UnivV2Tc4DischargeMetaCr
open UnivV2Tc4DischargeInv
open UnivV2Tc4DischargeTop
open UnivV2IndObsDriverWit
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2AdTcEnv
  UnivArenaSnapWpBase.sfL1WpEnv

/-! ## 1. Decidable Unified All-5 Stream Domain (`lkSfV2SingleFileStd3NoMDataAll5FusedDom`) -/

public section

/-- Phase-2 declaration predicate (from the first `.inductDecl` onward): accepts `.inductDecl`
(discharged via `v2IndObsAdAddIndLeaf`), `.quotDecl` (0-hyp `lk_env_add_quot`, supporting real
`[Eq, .quotDecl]`!), plus std3-rejected `.opaqueDecl` and `.mutualDefnDecl`. -/
@[expose] def v2All5Tc4FusePhase2Decl : LkDecl → Bool
  | .inductDecl _ _ _ _ | .quotDecl | .opaqueDecl _ | .mutualDefnDecl _ => true
  | _ => false

/-- Decidable unified all-5 stream predicate accepting ANY stream `ds = nonIndPrefix ++
indQuotSuffix`, where every decl in `nonIndPrefix` satisfies `tcBound8NonIndDecl` (axioms,
bound-8 non-shadowing definitions/theorems, quotients, rejected opaques/mutuals) and every decl
from the first `.inductDecl` onward satisfies `v2All5Tc4FusePhase2Decl` (inductives, quotients,
rejected opaques/mutuals)! -/
@[expose] def v2All5Tc4FuseStream : List LkDecl → Bool
  | [] => true
  | d :: rest =>
    match d with
    | .inductDecl _ _ _ _ => rest.all v2All5Tc4FusePhase2Decl
    | _ => tcBound8NonIndDecl d && v2All5Tc4FuseStream rest

/-- Decidable 1-input `.mdata`-free unified All-5 domain covering 100% of malformed streams,
empty `LKSF` `[]`, ALL bound-8 non-inductive streams, ALL inductive-only streams, `[Eq, quotDecl]`,
and ALL mixed all-5 streams `nonIndPrefix ++ indQuotSuffix` (e.g. `[idProp, idPropThm, Nat]`)! -/
@[expose] def lkSfV2SingleFileStd3NoMDataAll5FusedDom (slabLen maxArena : Nat) : NativeDom :=
  fun ins => lkSfV2SingleFileStd3NoMDataDom slabLen maxArena ins &&
    match ins[0]? with
    | none => true
    | some bs =>
      match sfDecodeFilePure bs with
      | none => true
      | some ds => v2All5Tc4FuseStream ds

theorem lkSfV2SingleFileStd3NoMDataAll5FusedDom_props {slabLen maxArena : Nat}
    {ins : NativeInputs}
    (h : lkSfV2SingleFileStd3NoMDataAll5FusedDom slabLen maxArena ins = true) :
    lkSfV2SingleFileStd3NoMDataDom slabLen maxArena ins = true ∧
    ∀ bs ds, ins[0]? = some bs → sfDecodeFilePure bs = some ds →
      v2All5Tc4FuseStream ds = true := by
  unfold lkSfV2SingleFileStd3NoMDataAll5FusedDom at h
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1, fun bs ds hbs hdec => ?_⟩
  have h2 := h.2; rw [hbs] at h2; dsimp only at h2; rw [hdec] at h2; exact h2

theorem v2All5Tc4FuseStream_of_all_nonInd :
    ∀ {ds : List LkDecl}, ds.all tcBound8NonIndDecl = true → v2All5Tc4FuseStream ds = true
  | [], _ => rfl
  | d :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases hd : d with
    | inductDecl _ _ _ _ => rw [hd] at h; cases h.1
    | axDecl _ | defnDecl _ | thmDecl _ | quotDecl | opaqueDecl _ | mutualDefnDecl _ =>
      simp only [v2All5Tc4FuseStream, hd ▸ h.1, v2All5Tc4FuseStream_of_all_nonInd h.2,
        Bool.and_self]

theorem v2All5Tc4FuseStream_of_all_indOnly :
    ∀ {ds : List LkDecl}, ds.all v2IndObsIndOnlyDecl = true → v2All5Tc4FuseStream ds = true
  | [], _ => rfl
  | d :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases hd : d with
    | inductDecl _ _ _ _ =>
      simp only [v2All5Tc4FuseStream, List.all_eq_true]
      intro x hx
      have hx' := List.all_eq_true.mp h.2 x hx
      cases x <;> simp [v2IndObsIndOnlyDecl, v2All5Tc4FusePhase2Decl] at hx' ⊢
    | opaqueDecl _ | mutualDefnDecl _ =>
      simp only [v2All5Tc4FuseStream, tcBound8NonIndDecl, Bool.true_and]
      exact v2All5Tc4FuseStream_of_all_indOnly h.2
    | axDecl _ | defnDecl _ | thmDecl _ | quotDecl => rw [hd] at h; cases h.1

theorem lkSfV2SingleFileStd3NoMDataNoIndBound8Dom_sub_all5Fused {slabLen maxArena : Nat}
    {ins : NativeInputs}
    (h : lkSfV2SingleFileStd3NoMDataNoIndBound8Dom slabLen maxArena ins = true) :
    lkSfV2SingleFileStd3NoMDataAll5FusedDom slabLen maxArena ins = true := by
  unfold lkSfV2SingleFileStd3NoMDataNoIndBound8Dom at h
  unfold lkSfV2SingleFileStd3NoMDataAll5FusedDom
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  cases h0 : ins[0]? with
  | none => rfl
  | some bs =>
    rw [h0] at h; dsimp only at h ⊢
    cases hdec : sfDecodeFilePure bs with
    | none => rfl
    | some ds => rw [hdec] at h; exact v2All5Tc4FuseStream_of_all_nonInd h.2

theorem lkSfV2SingleFileStd3NoMDataIndOnlyDom_sub_all5Fused {slabLen maxArena : Nat}
    {ins : NativeInputs}
    (h : lkSfV2SingleFileStd3NoMDataIndOnlyDom slabLen maxArena ins = true) :
    lkSfV2SingleFileStd3NoMDataAll5FusedDom slabLen maxArena ins = true := by
  unfold lkSfV2SingleFileStd3NoMDataIndOnlyDom at h
  unfold lkSfV2SingleFileStd3NoMDataAll5FusedDom
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  cases h0 : ins[0]? with
  | none => rfl
  | some bs =>
    rw [h0] at h; dsimp only at h ⊢
    cases hdec : sfDecodeFilePure bs with
    | none => rfl
    | some ds => rw [hdec] at h; exact v2All5Tc4FuseStream_of_all_indOnly h.2

/-! ## 2. Downward 13-Rule Valuation Transport & Direct `bud`-Level Meta-Invariant -/

/-- Downward valuation transport for 13-rule `IsDefEqB (fun k => k ≤ 8) bud env`:
any derivation at `v2` immediately yields the exact same derivation at any `v1 ≤ v2` whenever
`SfBudDownClosed bud`! -/
theorem isDefEqB_down_val {bud : VBudget} {env : Spec.VEnv} {U : Nat}
    {v1 v2 : Nat → Nat} (hBud : SfBudDownClosed bud) (hle : ∀ i, v1 i ≤ v2 i)
    {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqB (fun k => k ≤ 8) bud env U v2 Γ e1 e2 T) :
    IsDefEqB (fun k => k ≤ 8) bud env U v1 Γ e1 e2 T := by
  have hMapLe : ∀ (ls : List VLevel) (i : Nat),
      (ls.map (VLevel.eval v1)).getD i 0 ≤ (ls.map (VLevel.eval v2)).getD i 0 := by
    intro ls i; simp only [List.getD, List.getElem?_map]
    cases ls[i]? with
    | none => exact Nat.le_refl 0
    | some l => exact vLevel_eval_mono hle l
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | @sortDF _ l1 l2 hw1 hw2 heq hB =>
    exact .sortDF hw1 hw2 heq (Nat.le_trans (Nat.succ_le_succ (vLevel_eval_mono hle l1)) hB)
  | @constDF _ c ci ls1 ls2 hc hl1 hl2 hw1 hw2 heq hok =>
    exact .constDF hc hl1 hl2 hw1 hw2 heq (hBud.1 c _ _ (by simp) (hMapLe ls1) hok)
  | appDF _ _ ih1 ih2 => exact .appDF ih1 ih2
  | @lamDF _ _ _ _ _ _ u hBu _ _ ih1 ih2 =>
    exact .lamDF (Nat.le_trans (vLevel_eval_mono hle u) hBu) ih1 ih2
  | @forallEDF _ _ _ _ _ u w hBu hBw _ _ ih1 ih2 =>
    exact .forallEDF (Nat.le_trans (vLevel_eval_mono hle u) hBu)
      (Nat.le_trans (vLevel_eval_mono hle w) hBw) ih1 ih2
  | @defeq _ _ _ _ _ u hBu _ _ ih1 ih2 =>
    exact .defeq (Nat.le_trans (vLevel_eval_mono hle u) hBu) ih1 ih2
  | @beta _ _ _ _ _ u hBu _ _ _ ih1 ih2 ih3 =>
    exact .beta (Nat.le_trans (vLevel_eval_mono hle u) hBu) ih1 ih2 ih3
  | @eta _ _ _ _ u hBu _ _ ih1 ih2 =>
    exact .eta (Nat.le_trans (vLevel_eval_mono hle u) hBu) ih1 ih2
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel ih1 ih2 ih3
  | @extra _ df ls hdf hl hw hok =>
    exact .extra hdf hl hw (hBud.2 df _ _ (by simp) (hMapLe ls) hok)

/-- Lift ANY `tcOkVal3` sort-typing `HasTypeCastB ... e (.sort u)` to `HasTypeB ... e (.sort u')`
at every `tcOkVal3` valuation (lifting `0 ↦ 1`, applying `v2ni_castB_to_topB` + `to_tyEqGen_sort`,
and transporting downward via `isDefEqB_down_val` — ZERO universe-level bump!). -/
theorem v2ni_hasTypeCastB_sort_to_hasTypeB_any3 {bud : VBudget} {env : Spec.VEnv} {U : Nat}
    {e : VExpr} {u : VLevel}
    (hNi : V2NonIndGEnvState boundedHierarchy8 bud env) (hDown : SfBudDownClosed bud)
    (hAll : ∀ us, us.length = U → tcOkVal3 us →
      u.eval (fun i => us.getD i 0) ≤ 8 ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U
        (fun i => us.getD i 0) [] e (.sort u)) :
    ∀ us, us.length = U → tcOkVal3 us →
      ∃ u', u'.WF U ∧ u'.eval (fun i => us.getD i 0) ≤ 8 ∧
        HasTypeB (fun k => k ≤ 8) bud env U (fun i => us.getD i 0) [] e (.sort u') := by
  intro us hlen hok
  let v1 := fun i => us.getD i 0
  let v2 := v2LiftPosVal v1
  have ⟨hvPos, hv3, hvLe⟩ := v2LiftPosVal_props (tc_okVal3_getD hok)
  let us2 : List Nat := List.ofFn (fun i : Fin U => v2 i.val)
  have hlen2 : us2.length = U := by simp [us2]
  have hok2 : tcOkVal3 us2 := by
    intro x hx; simp only [us2, List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx; exact hv3 i.val
  have hCast2 := (hAll us2 hlen2 hok2).2
  have hEqV2 : ∀ i < U, (fun j => us2.getD j 0) i = v2 i := by
    intro i hi; simp [us2, List.getD, List.getElem?_eq_getElem (by simp [hi] : i < us2.length)]
  have hPos2 : ∀ i < U, 1 ≤ (fun j => us2.getD j 0) i := fun i hi => by
    rw [hEqV2 i hi]; exact hvPos i
  obtain ⟨M, hM⟩ := v2ni_get_model boundedHierarchy8 hNi U (fun j => us2.getD j 0) hPos2
  have htT := (v2ni_castB_to_topB boundedHierarchy8 hNi hPos2 hM .nil hCast2).to_tyEqGen_sort hNi.1
  obtain ⟨u', hwu', heq', hB2⟩ := htT.hasType_l
  have hLe12 : ∀ i, v1 i ≤ (fun j => us2.getD j 0) i := by
    intro i; by_cases hi : i < U
    · rw [hEqV2 i hi]; exact hvLe i
    · have h0 : v1 i = 0 := by
        dsimp only [v1, List.getD]; rw [List.getElem?_eq_none (by omega)]; rfl
      rw [h0]; exact Nat.zero_le _
  exact ⟨u', hwu', by rw [← heq' (fun i => us.getD i 0)]; exact (hAll us hlen hok).1,
    isDefEqB_down_val hDown hLe12 hB2⟩

/-- Lift ANY `tcOkVal3` typing `HasTypeCastB ... e T` (with `T : Sort u`) to `HasTypeB ... e T`
at EVERY `tcOkVal3` valuation (lifting `0 ↦ 1`, applying `v2ni_hasTypeCastB_to_hasTypeB`, and
transporting downward via `isDefEqB_down_val`!). -/
theorem v2ni_hasTypeCastB_to_hasTypeB_any3 {bud : VBudget} {env : Spec.VEnv} {U : Nat}
    {e T : VExpr} {u : VLevel}
    (hNi : V2NonIndGEnvState boundedHierarchy8 bud env) (hDown : SfBudDownClosed bud)
    (hTSort : ∀ us, us.length = U → tcOkVal3 us →
      u.eval (fun i => us.getD i 0) ≤ 8 ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U
        (fun i => us.getD i 0) [] T (.sort u))
    (hAll : ∀ us, us.length = U → tcOkVal3 us →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U
        (fun i => us.getD i 0) [] e T) :
    ∀ us, us.length = U → tcOkVal3 us →
      HasTypeB (fun k => k ≤ 8) bud env U (fun i => us.getD i 0) [] e T := by
  intro us hlen hok
  let v1 := fun i => us.getD i 0
  let v2 := v2LiftPosVal v1
  have ⟨hvPos, hv3, hvLe⟩ := v2LiftPosVal_props (tc_okVal3_getD hok)
  let us2 : List Nat := List.ofFn (fun i : Fin U => v2 i.val)
  have hlen2 : us2.length = U := by simp [us2]
  have hok2 : tcOkVal3 us2 := by
    intro x hx; simp only [us2, List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx; exact hv3 i.val
  have ⟨hBu2, hT2⟩ := hTSort us2 hlen2 hok2
  have hCast2 := hAll us2 hlen2 hok2
  have hEqV2 : ∀ i < U, (fun j => us2.getD j 0) i = v2 i := by
    intro i hi; simp [us2, List.getD, List.getElem?_eq_getElem (by simp [hi] : i < us2.length)]
  have hPos2 : ∀ i < U, 1 ≤ (fun j => us2.getD j 0) i := fun i hi => by
    rw [hEqV2 i hi]; exact hvPos i
  have hB2 := v2ni_hasTypeCastB_to_hasTypeB boundedHierarchy8 hNi hPos2 .nil hBu2 hT2 hCast2
  have hLe12 : ∀ i, v1 i ≤ (fun j => us2.getD j 0) i := by
    intro i; by_cases hi : i < U
    · rw [hEqV2 i hi]; exact hvLe i
    · have h0 : v1 i = 0 := by
        dsimp only [v1, List.getD]; rw [List.getElem?_eq_none (by omega)]; rfl
      rw [h0]; exact Nat.zero_le _
  exact isDefEqB_down_val hDown hLe12 hB2

/-- Direct `bud`-level meta-invariant kept synchronized with `WFStd3CastB ... (fun _ => False)`
across Phase 1 (eliminating `wfStd3CastB_to_cum_full` completely so `bud` never drifts!). -/
@[expose] def v2All5Tc4FuseMetaInv (bud : VBudget) (env : Spec.VEnv) : Prop :=
  V2NonIndGEnvState boundedHierarchy8 bud env ∧
  SfBudDownClosed bud ∧
  DefEqsAppInvCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) ∧
  DefEqsConstInvB bud env ∧
  DefEqsSortInvCastB (fun k => k ≤ 8) bud env

theorem v2All5Tc4FuseMetaInv_empty : v2All5Tc4FuseMetaInv VBudget.empty Spec.VEnv.empty :=
  ⟨v2ni_empty boundedHierarchy8 VBudget.empty, sfBudDownClosed_empty,
   fun _ _ h => False.elim h, fun _ _ h => False.elim h, fun _ _ h => False.elim h⟩

theorem v2All5Tc4FuseMetaInv_to_tcCastMeta {budSub bud : VBudget} {env : Spec.VEnv}
    {lkenv : LkEnv}
    (hwf : WFStd3CastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False))
    (hMeta : v2All5Tc4FuseMetaInv bud env) :
    TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv := by
  have hPi : DefEqsPiInvCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) :=
    fun df us hdf hlen hok =>
      let ⟨h1, h2⟩ := hMeta.1.2.2.1 df us hdf hlen hok
      ⟨fun A B h => let ⟨uA, uB, bA, bB, hA, hB⟩ := h1 A B h
         ⟨uA, uB, bA, bB, isDefEqB_to_isDefEqCastB hA, isDefEqB_to_isDefEqCastB hB⟩,
       fun A B h => let ⟨uA, uB, bA, bB, hA, hB⟩ := h2 A B h
         ⟨uA, uB, bA, bB, isDefEqB_to_isDefEqCastB hA, isDefEqB_to_isDefEqCastB hB⟩⟩
  exact ⟨inBoundWf_le8,
    tcEnvMetaCastB_of_wfStd3CastB_exact hwf hPi hMeta.2.2.1 hMeta.2.2.2.1,
    fun h => h.elim, fun h => isDefEqCastB_sort_inv hMeta.2.2.2.2 h⟩

end

private theorem fuse_params_map_eval_getD {U : Nat} {us : List Nat} (hlen : us.length = U) :
    (VLevel.params U).map (VLevel.eval (fun i => us.getD i 0)) = us := by
  apply List.ext_getElem (by simp [VLevel.params, hlen])
  intro i _ hi2
  simp only [VLevel.params, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply,
    VLevel.eval, List.getD, List.getElem?_eq_getElem hi2, Option.getD_some]

public section

theorem v2All5Tc4FuseMetaInv_addThm {bud : VBudget} {env : Spec.VEnv}
    {nm : VName} {uv : Nat} {ty' : VExpr} {u : VLevel}
    (hMeta : v2All5Tc4FuseMetaInv bud env) (hFresh : env.constants nm = none)
    (hTyWf : ty'.WF uv 0) (hTyUses : ty'.hasConst (fun n => (env.constants n).isNone) = false)
    (hTySort : ∀ us, us.length = uv → tcOkVal3 us →
      u.eval (fun i => us.getD i 0) ≤ 8 ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) uv
        (fun i => us.getD i 0) [] ty' (.sort u)) :
    v2All5Tc4FuseMetaInv (budThm8 bud nm tcOkVal3) (env.addConstRaw nm ⟨uv, ty'⟩) := by
  let bud' := budThm8 bud nm tcOkVal3
  let env' := env.addConstRaw nm ⟨uv, ty'⟩
  have hle : env.LE env' := Spec.VEnv.le_addConstRaw hFresh
  have hOldC : ∀ c ci us, env.constants c = some ci → (bud'.okConst c us ↔ bud.okConst c us) := by
    intro c ci us hc; have hne : c ≠ nm := fun h => by subst h; rw [hFresh] at hc; cases hc
    dsimp only [bud', budThm8]; rw [ite_eq_right hne]
  have hOldC' : ∀ c us, env.constants c ≠ none → bud.okConst c us → bud'.okConst c us := by
    intro c us hne hok; cases hc : env.constants c with
    | none => exact absurd hc hne
    | some ci => exact (hOldC c ci us hc).mpr hok
  have hTyB := v2ni_hasTypeCastB_sort_to_hasTypeB_any3 hMeta.1 hMeta.2.1 hTySort
  have hNi' : V2NonIndGEnvState boundedHierarchy8 bud' env' :=
    v2ni_addThm boundedHierarchy8 hMeta.1 hFresh hTyWf hTyUses hOldC (fun _ _ _ => Iff.rfl)
      fun us hlen hok => by
        dsimp only [bud', budThm8] at hok; rw [ite_eq_left rfl] at hok
        exact hTyB us hlen hok
  refine ⟨hNi', sfBudDownClosed_budThm8 hMeta.2.1 nm, ?_, ?_, hMeta.2.2.2.2⟩
  · intro df us hdf hlen hok
    obtain ⟨h1, h2⟩ := hMeta.2.2.1 df us hdf hlen hok
    exact ⟨fun f a h => let ⟨A, B, hf, ha⟩ := h1 f a h
        ⟨A, B, isDefEqCastB_mono_env hle hOldC' (fun _ _ _ hx => hx) (fun hx => hx) hf,
          isDefEqCastB_mono_env hle hOldC' (fun _ _ _ hx => hx) (fun hx => hx) ha⟩,
      fun f a h => let ⟨A, B, hf, ha⟩ := h2 f a h
        ⟨A, B, isDefEqCastB_mono_env hle hOldC' (fun _ _ _ hx => hx) (fun hx => hx) hf,
          isDefEqCastB_mono_env hle hOldC' (fun _ _ _ hx => hx) (fun hx => hx) ha⟩⟩
  · intro df us hdf hlen hok
    obtain ⟨h1, h2⟩ := hMeta.2.2.2.1 df us hdf hlen hok
    exact ⟨fun c ls h => let ⟨ci, hc, hl, ho⟩ := h1 c ls h
        ⟨ci, hle.1 _ _ hc, hl, hOldC' _ _ (by simp [hc]) ho⟩,
      fun c ls h => let ⟨ci, hc, hl, ho⟩ := h2 c ls h
        ⟨ci, hle.1 _ _ hc, hl, hOldC' _ _ (by simp [hc]) ho⟩⟩

theorem v2All5Tc4FuseMetaInv_addDefn {bud : VBudget} {env : Spec.VEnv}
    {nm : VName} {uv : Nat} {ty' val' : VExpr} {u : VLevel}
    (hMeta : v2All5Tc4FuseMetaInv bud env) (hFresh : env.constants nm = none)
    (hTyWf : ty'.WF uv 0) (hValWf : val'.WF uv 0)
    (hTyUses : ty'.hasConst (fun n => (env.constants n).isNone) = false)
    (hValUses : val'.hasConst (fun n => (env.constants n).isNone) = false)
    (hTySort : ∀ us, us.length = uv → tcOkVal3 us →
      u.eval (fun i => us.getD i 0) ≤ 8 ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) uv
        (fun i => us.getD i 0) [] ty' (.sort u))
    (hValTy : ∀ us, us.length = uv → tcOkVal3 us →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) uv
        (fun i => us.getD i 0) [] val' ty') :
    v2All5Tc4FuseMetaInv (budDefn8 bud nm uv ty' val' tcOkVal3)
      ((env.addConstRaw nm ⟨uv, ty'⟩).addDefEq
        ⟨uv, .const nm (VLevel.params uv), val', ty'⟩) := by
  let dfNew : VDefEq := ⟨uv, .const nm (VLevel.params uv), val', ty'⟩
  let bud' := budDefn8 bud nm uv ty' val' tcOkVal3
  let env' := (env.addConstRaw nm ⟨uv, ty'⟩).addDefEq dfNew
  have hle : env.LE env' := ⟨(Spec.VEnv.le_addConstRaw hFresh).1, fun _ hd => Or.inl hd⟩
  have hOldC : ∀ c ci us, env.constants c = some ci → (bud'.okConst c us ↔ bud.okConst c us) := by
    intro c ci us hc; have hne : c ≠ nm := fun h => by subst h; rw [hFresh] at hc; cases hc
    dsimp only [bud', budDefn8]; rw [ite_eq_right hne]
  have hOldC' : ∀ c us, env.constants c ≠ none → bud.okConst c us → bud'.okConst c us := by
    intro c us hne hok; cases hc : env.constants c with
    | none => exact absurd hc hne
    | some ci => exact (hOldC c ci us hc).mpr hok
  have hOldD : ∀ df us, env.defeqs df → (bud'.okDefEq df us ↔ bud.okDefEq df us) := by
    intro df us hdf
    have hne : df ≠ dfNew := fun h => by
      subst h; have hl := (hMeta.1.2.1.2 dfNew hdf).1; simp [dfNew, VExpr.hasConst, hFresh] at hl
    dsimp only [bud', budDefn8]; rw [ite_eq_right hne]
  have hOldD' : ∀ df us, env.defeqs df → bud.okDefEq df us → bud'.okDefEq df us :=
    fun df us hdf hok => (hOldD df us hdf).mpr hok
  have hTyB := v2ni_hasTypeCastB_sort_to_hasTypeB_any3 hMeta.1 hMeta.2.1 hTySort
  have hValB := v2ni_hasTypeCastB_to_hasTypeB_any3 hMeta.1 hMeta.2.1 hTySort hValTy
  have hOk3Of : ∀ us, (bud'.okConst nm us ∨ bud'.okDefEq dfNew us) → tcOkVal3 us := fun us h => by
    dsimp only [bud', budDefn8] at h; rw [ite_eq_left rfl, ite_eq_left rfl] at h
    exact h.elim id id
  have hNi' : V2NonIndGEnvState boundedHierarchy8 bud' env' :=
    v2ni_addDefn boundedHierarchy8 hMeta.1 hFresh hTyWf hValWf hTyUses hValUses hOldC hOldD
      (fun us _ hok => by
        dsimp only [bud', budDefn8] at hok ⊢; rw [ite_eq_left rfl] at hok ⊢; exact hok)
      (fun us hlen hok => hValB us hlen (hOk3Of us hok))
      (fun us hlen hok => hTyB us hlen (hOk3Of us hok))
  refine ⟨hNi', sfBudDownClosed_budDefn8 hMeta.2.1 nm uv ty' val', ?_, ?_, ?_⟩
  · intro df us hdf hlen hok
    rcases hdf with hOld | rfl
    · obtain ⟨h1, h2⟩ := hMeta.2.2.1 df us hOld hlen ((hOldD df us hOld).mp hok)
      exact ⟨fun f a h => let ⟨A, B, hf, ha⟩ := h1 f a h
          ⟨A, B, isDefEqCastB_mono_env hle hOldC' hOldD' (fun hx => hx) hf,
            isDefEqCastB_mono_env hle hOldC' hOldD' (fun hx => hx) ha⟩,
        fun f a h => let ⟨A, B, hf, ha⟩ := h2 f a h
          ⟨A, B, isDefEqCastB_mono_env hle hOldC' hOldD' (fun hx => hx) hf,
            isDefEqCastB_mono_env hle hOldC' hOldD' (fun hx => hx) ha⟩⟩
    · refine ⟨fun _ _ h => (by dsimp only [dfNew] at h; cases h), fun f a hEq => ?_⟩
      have hok3 := hOk3Of us (Or.inr hok)
      have hV : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) uv
          (fun i => us.getD i 0) [] (.app f a) ty' := hEq ▸ hValTy us hlen hok3
      obtain ⟨A, B, hf, ha⟩ := isDefEqCastB_app_inv hMeta.1.1 hMeta.2.2.1 (fun h => h.elim) hV
      exact ⟨A, B, isDefEqCastB_mono_env hle hOldC' hOldD' (fun hx => hx) hf,
        isDefEqCastB_mono_env hle hOldC' hOldD' (fun hx => hx) ha⟩
  · intro df us hdf hlen hok
    rcases hdf with hOld | rfl
    · obtain ⟨h1, h2⟩ := hMeta.2.2.2.1 df us hOld hlen ((hOldD df us hOld).mp hok)
      exact ⟨fun c ls h => let ⟨ci, hc, hl, ho⟩ := h1 c ls h
          ⟨ci, hle.1 _ _ hc, hl, hOldC' _ _ (by simp [hc]) ho⟩,
        fun c ls h => let ⟨ci, hc, hl, ho⟩ := h2 c ls h
          ⟨ci, hle.1 _ _ hc, hl, hOldC' _ _ (by simp [hc]) ho⟩⟩
    · have hok3 := hOk3Of us (Or.inr hok)
      refine ⟨fun c ls hEq => ?_, fun c ls hEq => ?_⟩
      · dsimp only [dfNew] at hEq; injection hEq with hc hls; subst hc; subst hls
        refine ⟨⟨uv, ty'⟩, by simp [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw],
          by simp [VLevel.params], ?_⟩
        rw [fuse_params_map_eval_getD hlen]; dsimp only [bud', budDefn8]; rw [ite_eq_left rfl]
        exact hok3
      · have hV : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) uv
            (fun i => us.getD i 0) [] (.const c ls) ty' := hEq ▸ hValTy us hlen hok3
        obtain ⟨ci, hc, hl, ho⟩ := isDefEqCastB_const_inv hMeta.2.2.2.1 hV
        exact ⟨ci, hle.1 _ _ hc, hl, hOldC' _ _ (by simp [hc]) ho⟩
  · intro df us hdf hlen hok
    rcases hdf with hOld | rfl
    · exact hMeta.2.2.2.2 df us hOld hlen ((hOldD df us hOld).mp hok)
    · refine ⟨fun _ h => (by dsimp only [dfNew] at h; cases h), fun u0 hEq => ?_⟩
      have hok3 := hOk3Of us (Or.inr hok)
      have hV : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) uv
          (fun i => us.getD i 0) [] (.sort u0) ty' := hEq ▸ hValTy us hlen hok3
      exact isDefEqCastB_sort_inv hMeta.2.2.2.2 hV

end

/-! ## 3. Private Non-Inductive Env Preservation Helpers -/

private theorem fuse_budAll3Arity_addDefn {bud : VBudget} {env : Spec.VEnv} {nm : VName} {uv : Nat}
    {ty' val' : VExpr} (h : SfBudAll3ArityOk bud env) :
    SfBudAll3ArityOk (budDefn8 bud nm uv ty' val' tcOkVal3)
      ((env.addConstRaw nm ⟨uv, ty'⟩).addDefEq ⟨uv, .const nm (VLevel.params uv), val', ty'⟩) := by
  intro c hne us h3 h1 h2; dsimp only [budDefn8]
  by_cases hc : c = nm
  · rw [ite_eq_left hc]; exact h3
  · rw [ite_eq_right hc]
    exact h c (fun h0 => hne (by simp [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hc, h0])) us
      h3 h1 h2

private theorem fuse_budAll3Arity_addThm {bud : VBudget} {env : Spec.VEnv} {nm : VName}
    {vc : VConstant} (h : SfBudAll3ArityOk bud env) :
    SfBudAll3ArityOk (budThm8 bud nm tcOkVal3) (env.addConstRaw nm vc) := by
  intro c hne us h3 h1 h2; dsimp only [budThm8]
  by_cases hc : c = nm
  · rw [ite_eq_left hc]; exact h3
  · rw [ite_eq_right hc]
    exact h c (fun h0 => hne (by simp [Spec.VEnv.addConstRaw, hc, h0])) us h3 h1 h2

private theorem fuse_quotUvarsOk_addConstRaw {env : Spec.VEnv} {nm : VName} {vc : VConstant}
    (h : SfQuotUvarsOk env) (h1 : nm ≠ vNameQuot) (h2 : nm ≠ vNameQuotMk)
    (h3 : nm ≠ vNameQuotLift) (h4 : nm ≠ vNameQuotInd) :
    SfQuotUvarsOk (env.addConstRaw nm vc) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Spec.VEnv.addConstRaw, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, h.1, h.2.1,
      h.2.2.1, h.2.2.2]

private theorem fuse_budAll3DefEq_addDefn {bud : VBudget} {env : Spec.VEnv} {nm : VName} {uv : Nat}
    {ty' val' : VExpr} (hUses : EnvUsesOnlyDeclared env) (hFr : env.constants nm = none)
    (h : SfBudAll3DefEqOk bud env) :
    SfBudAll3DefEqOk (budDefn8 bud nm uv ty' val' tcOkVal3)
      ((env.addConstRaw nm ⟨uv, ty'⟩).addDefEq ⟨uv, .const nm (VLevel.params uv), val', ty'⟩) := by
  let dfNew : VDefEq := ⟨uv, .const nm (VLevel.params uv), val', ty'⟩
  refine ⟨fun df hdf us hlen h3 => ?_, fun c uv0 val0 ty0 us hdf hok => ?_,
    fun hq u w hu hw => ?_, fun hq u hu => ?_⟩
  · dsimp only [budDefn8]
    by_cases hEq : df = dfNew
    · rw [ite_eq_left hEq]; exact h3
    · rw [ite_eq_right hEq]
      exact h.1 df (hdf.elim id fun he => absurd he hEq) us hlen h3
  · dsimp only [budDefn8] at hok ⊢
    rcases hdf with hOld | hEq
    · have hne : c ≠ nm := fun hx => by
        have hl := (hUses.2 _ hOld).1; simp [VExpr.hasConst, hx, hFr] at hl
      have hDfNe : (⟨uv0, .const c (VLevel.params uv0), val0, ty0⟩ : VDefEq) ≠ dfNew := fun hx => by
        injection hx with _ hL; injection hL with hc _; exact hne hc
      rw [ite_eq_right hne] at hok; rw [ite_eq_right hDfNe]
      exact h.2.1 c uv0 val0 ty0 us hOld hok
    · have hEq' : (⟨uv0, .const c (VLevel.params uv0), val0, ty0⟩ : VDefEq) = dfNew := hEq
      have hc : c = nm := (VExpr.const.inj (VDefEq.mk.inj hEq').2.1).1
      rw [ite_eq_left hc] at hok; rw [ite_eq_left hEq']; exact hok
  · have hNe : vQuotLiftDefEq ≠ dfNew := fun hx => by injection hx with _ hL; cases hL
    dsimp only [budDefn8]; rw [ite_eq_right hNe]
    exact h.2.2.1 (hq.elim id fun he => absurd he hNe) u w hu hw
  · have hNe : vQuotIndDefEq ≠ dfNew := fun hx => by injection hx with _ hL; cases hL
    dsimp only [budDefn8]; rw [ite_eq_right hNe]
    exact h.2.2.2 (hq.elim id fun he => absurd he hNe) u hu

private theorem fuse_budAll3DefEq_addThm {bud : VBudget} {env : Spec.VEnv} {nm : VName}
    {vc : VConstant} (hUses : EnvUsesOnlyDeclared env) (hFr : env.constants nm = none)
    (h : SfBudAll3DefEqOk bud env) :
    SfBudAll3DefEqOk (budThm8 bud nm tcOkVal3) (env.addConstRaw nm vc) := by
  refine ⟨fun df hdf us hlen h3 => h.1 df hdf us hlen h3, fun c uv val ty us hdf hok => ?_,
    h.2.2.1, h.2.2.2⟩
  have hne : c ≠ nm := fun hx => by
    have hl := (hUses.2 _ hdf).1; simp [VExpr.hasConst, hx, hFr] at hl
  dsimp only [budThm8] at hok; rw [ite_eq_right hne] at hok
  exact h.2.1 c uv val ty us hdf hok

private theorem fuse_root_not_in_hooks_of_bool {nm : LkName}
    (h : tcNameNoKernelHookShadow nm = true) :
    match vNameRootStr (lkNameToVName nm) with
    | none => True
    | some r => r ∉ v2TcKernelHookRoots := by
  rw [vNameRootStr_lkNameToVName]; unfold tcNameNoKernelHookShadow at h
  cases hr : lkNameRootStr nm with
  | none => trivial
  | some r =>
    rw [hr] at h; simp only [Bool.not_eq_true'] at h
    intro hm; have hc := List.contains_iff_mem.mpr hm; rw [h] at hc; cases hc

private theorem fuse_noKernelHookShadow_addConstRaw {lkenv lkenv' : LkEnv} {env : Spec.VEnv}
    {nm : VName} {vc : VConstant} (hQiEq : lkenv'.quotInit = lkenv.quotInit)
    (h : v2TcEnvNoKernelHookShadow lkenv env)
    (hRoot : match vNameRootStr nm with | none => True | some r => r ∉ v2TcKernelHookRoots)
    (h1 : nm ≠ vNameQuot) (h2 : nm ≠ vNameQuotMk)
    (h3 : nm ≠ vNameQuotLift) (h4 : nm ≠ vNameQuotInd) :
    v2TcEnvNoKernelHookShadow lkenv' (env.addConstRaw nm vc) := by
  refine ⟨fun c hne => ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hcn : c = nm
    · subst hcn; exact hRoot
    · exact h.1 c (fun h0 => hne (by simp [Spec.VEnv.addConstRaw, hcn, h0]))
  · rw [hQiEq]; simp [Spec.VEnv.addConstRaw, Ne.symm h1, h.2.1]
  · rw [hQiEq]; simp [Spec.VEnv.addConstRaw, Ne.symm h2, h.2.2.1]
  · rw [hQiEq]; simp [Spec.VEnv.addConstRaw, Ne.symm h3, h.2.2.2.1]
  · rw [hQiEq]; simp [Spec.VEnv.addConstRaw, Ne.symm h4, h.2.2.2.2]

private theorem fuse_lkEnvNonIndBound8_addConst {lkenv lkenv' : LkEnv} {ci : LkConstInfo}
    (h : v2TcLkEnvNonIndBound8 lkenv) (hAdd : lkenv.addConst ci = some lkenv')
    (hci : match ci with
      | .axInfo av => tcBound8Expr av.toConstantVal.type = true ∧ lkExprLC av.toConstantVal.type
      | .defnInfo dv => dv.safety = .safeDef ∧
          tcBound8Expr dv.toConstantVal.type = true ∧ lkExprLC dv.toConstantVal.type ∧
          tcBound8Expr dv.value = true ∧ lkExprLC dv.value
      | .thmInfo tv =>
          tcBound8Expr tv.toConstantVal.type = true ∧ lkExprLC tv.toConstantVal.type ∧
          tcBound8Expr tv.value = true ∧ lkExprLC tv.value
      | .quotInfo qv => lkenv.quotInit = true ∧
          tcBound8Expr qv.toConstantVal.type = true ∧ lkExprLC qv.toConstantVal.type
      | .opaqueInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ => False) :
    v2TcLkEnvNonIndBound8 lkenv' := by
  unfold LkEnv.addConst at hAdd
  by_cases hc : lkenv.contains ci.name
  · rw [ite_eq_left hc] at hAdd; cases hAdd
  rw [ite_eq_right hc] at hAdd; injection hAdd with hEq; subst hEq
  intro nm c0 hf; dsimp only [LkEnv.find?] at hf; rw [List.find?_cons] at hf
  cases hb : (ci.name == nm)
  · rw [hb] at hf; exact h nm c0 hf
  · rw [hb] at hf; dsimp only [Option.map_some] at hf; injection hf with heq; subst heq
    cases ci <;> exact hci

private theorem fuse_lkNameToVName_inj {a b : LkName}
    (h : lkNameToVName a = lkNameToVName b) : a = b := by
  have := congrArg vNameToLkName h
  rwa [vNameToLkName_lkNameToVName, vNameToLkName_lkNameToVName] at this

private theorem fuse_persistEmp : LkPersistMem LkPersistMap.empty = emp := by
  funext mx; apply propext
  exact ⟨fun ⟨a, _, hdA, _, hE⟩ => by
      have ha : a = [] := by
        cases a with
        | nil => rfl
        | cons p _ =>
          obtain ⟨o, ho⟩ := (hdA p).mpr List.mem_cons_self; simp [LkPersistMap.empty] at ho
      subst ha; exact hE,
    fun hm0 => ⟨[], List.nodup_nil, fun _ => by simp [LkPersistMap.empty],
      fun _ _ h => by simp [LkPersistMap.empty] at h, hm0⟩⟩

private theorem fuse_checkName_local_sound
    {rt hooks envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI cvalPtr nmPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv} {cv : LkConstantVal}
    {H2 : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {Roots : BitVec 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hOpsAl : opsRaw.toNat % 8 = 0)
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hRootsSub : ∀ q, Roots q → 0 < rest q)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H2 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H2 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H2 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H2 ent.cinfo ci)
    (hcv : cv.Realizes H2 LkPersistMap.empty cvalPtr) (hRcv : HeapReach H2 Roots cvalPtr)
    (hnm : LiveNameIn H2 nmPtr cv.name) (hRnm : HeapReach H2 (fun q => 0 < rest q) nmPtr)
    (hRun : v2AdAlignRunMem rt hooks envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest
      F_out H2 ext ex hBag ed td 0#32 0#32 m)
    (hQ : ∀ rc : BitVec 32, (rc = 0#32 → lkenv.find? cv.name = none) → Q (rc, ()) m) :
    sfCheckNameLocalSpec (0#64, envPtr, nmPtr, ()) m Q (fun _ _ _ _ => False) := by
  have hKmF : KeepMetaOnFrame rt emp (fun _ => True) := keepMetaOnFrame_true rt emp
  have hWf := gfNi_run_to_wf (Roots := Roots) hAddrs hRootsSub (LkHeapLeOn.refl _ H2) rfl
    hQi hTl hSnd0 hCmp0 hRun
  have hfh := sfOpsDen_cvalHeapFaithful (Γext := sfRealC0AddDeclCoreExtEnvGen)
    (Ψ := fun _ => fun _ _ _ _ _ _ _ => False) (ro := RoState.empty) (pool := 0#64)
    (envPtr := envPtr) (addrs := addrs) (env := env) (lkenv := lkenv)
    sfRealC0AddDeclCoreExtEnvGen_compat hKmF hOpsAl hcv hRcv
  rcases hRun with ⟨_, _, _, _, hEnv, _, hV2, mH, _, _, hm⟩
  have hDenNm : (sfOpsLkHeapDenFramedWf rt addrs opsRaw H2 Roots emp (fun _ => True) env lkenv
      cv.levelParams false).denName m nmPtr cv.name := by
    refine ⟨H2, ?_, hnm⟩
    obtain ⟨mZ, mRest, huZ, hdZ, ⟨_, hZ0⟩, hRest⟩ := sep_iff.mp
      (by fperm hm : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ _) m)
    rw [fuse_persistEmp, sep_emp] at hZ0
    rcases hZ0 with ⟨regs, live, rm, addrsH, dsRest, dsCapBytes, hndH, _, _, hdomH, _, _, _, _, _,
      _, _, _, hobjWf, _, hmZ⟩
    have hCore : (LkLiveHeapInvCore rt H2 ⋆ (cell (t := i32) (opsRaw + 48#64) 0#32 ⋆
        (lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
         td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆ ed.mem (H2, ext) envPtr ⋆ Eq mH ⋆
         lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 0#32 0#32 ⋆
         cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
         cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
         cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out))) m := by
      have t := sep_iff.mpr ⟨mZ, mRest, huZ, hdZ, hmZ, hRest⟩
      unfold lkAddDeclTcOpsMem at t
      refine sep_mono (P := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H2 addrsH)
        (P' := LkLiveHeapInvCore rt H2)
        (fun _ hx => ⟨regs, live, rm, addrsH, hndH, hdomH, fun p o hp => by
          have hw := hobjWf p o (Or.inl hp)
          exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
            hV2.1.2.2.2.2.2.1 p o hp, hw.2.2.2.2.2.2⟩, hx⟩) (by fperm t)
    dsimp only [lkConcreteHeapDen]; exact ⟨0#32, _, by fperm hCore⟩
  have hRaw : lkCheckNameSpec (0#64, envPtr, nmPtr, ()) m (fun _ m' => m' = m)
      (fun _ _ _ _ => False) :=
    sfV2Plain_lkCheckNameSpec_of_align hEnv.1 hnm
      (heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd]; omega) hRnm)
      (v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hV2)
      (by fperm hm) fun _ => rfl
  have hUp0 : envPtr ≠ 0#64 → ∃ R0, (cell64 (envPtr + 48#64) 0#64 ⋆ R0) m := fun _ =>
    ed.upEnv_zero (st := (H2, ext))
      (R := LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
        td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆ Eq mH ⋆
        lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 0#32 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_out)
      (by fperm hm)
  have hFaith := hfh.check_name_faithful hWf hDenNm hRaw
  refine ad_checkName_to_local hUp0
    (lkCheckNameSpec_mono_cic _ _ _ _ _ _ hFaith fun ⟨rc, ⟨⟩⟩ m' ⟨hmEq, hOk⟩ => ?_)
  subst hmEq; exact hQ rc fun h0 => (hOk h0).1

/-! ## 4. 0-Obstruction `v2Tc4Le` Check Walkers & `addConst` Step -/

public section

/-- **0-Obstruction `addConst` Full-CIC Step (`v2All5Tc4Fuse_addConst_fullCic_step`):**
steps `defnDecl` and `thmDecl` while preserving `oc = fun _ _ _ _ _ _ => False`,
`v2All5Tc4FuseMetaInv bud' env'`, `SfBudAll3ArityOk`, `SfBudAll3DefEqOk`, `SfQuotUvarsOk`,
`v2TcEnvNoKernelHookShadow`, `v2TcLkEnvNonIndBound8`, AND
`lkenv'.find? "Eq" = none ∧ lkenv'.find? "Nonempty" = none ∧ lkenv'.quotInit = false`! -/
theorem v2All5Tc4Fuse_addConst_fullCic_step
    {rt envPtr opsRaw : BitVec 64} {addrs : LkTcCallbackAddrs}
    {budSub bud : VBudget} {lkenv lkenv' : LkEnv} {env : Spec.VEnv}
    {H2 : LkHeapMap} {ed : LkDecodeEnvData} {decl : LkDecl} {ci : LkConstInfo}
    {Roots : BitVec 64 → Prop} {m4 : Mem 64}
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hMeta : v2All5Tc4FuseMetaInv bud env)
    (hBud : SfBudAll3ArityOk bud env) (hBudDe : SfBudAll3DefEqOk bud env) (hQUv : SfQuotUvarsOk env)
    (hNoSh : v2TcEnvNoKernelHookShadow lkenv env) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hNoEqNe : lkenv.find? (lkStrName1 "Eq") = none ∧ lkenv.find? (lkStrName1 "Nonempty") = none ∧
      lkenv.quotInit = false)
    (hal : EnvFreshAligned lkenv env) (hGate : LkDeclStd3GateOk H2 ed decl)
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv) (hFresh : lkenv.find? ci.name = none)
    (hAdd : lkenv.addConst ci = some lkenv')
    (hDen' :
      sfOpsDenEnvFramedWf rt addrs opsRaw H2 Roots emp (fun _ => True) false m4 envPtr lkenv')
    (hKind :
      (∃ dv ty' val' u, decl = .defnDecl dv ∧ ci = .defnInfo dv ∧
        tcNameNoKernelHookShadow dv.toConstantVal.name = true ∧
        tcBound8Expr dv.toConstantVal.type = true ∧ lkExprLC dv.toConstantVal.type ∧
        tcBound8Expr dv.value = true ∧ lkExprLC dv.value ∧
        dv.toConstantVal.levelParams.Nodup ∧
        TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.toConstantVal.type ty' ∧
        TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value val' ∧
        ty'.WF dv.toConstantVal.levelParams.length 0 ∧
        val'.WF dv.toConstantVal.levelParams.length 0 ∧
        ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
        val'.hasConst (fun n => (env.constants n).isNone) = false ∧
        (∀ us, us.length = dv.toConstantVal.levelParams.length → tcOkVal3 us →
          u.eval (fun i => us.getD i 0) ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
            dv.toConstantVal.levelParams.length (fun i => us.getD i 0) [] ty' (.sort u)) ∧
        (∀ us, us.length = dv.toConstantVal.levelParams.length → tcOkVal3 us →
          HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
            dv.toConstantVal.levelParams.length (fun i => us.getD i 0) [] val' ty')) ∨
      (∃ tv ty' val' u, decl = .thmDecl tv ∧ ci = .thmInfo tv ∧
        tcNameNoKernelHookShadow tv.toConstantVal.name = true ∧
        tcBound8Expr tv.toConstantVal.type = true ∧ lkExprLC tv.toConstantVal.type ∧
        tcBound8Expr tv.value = true ∧ lkExprLC tv.value ∧
        tv.toConstantVal.levelParams.Nodup ∧
        TrExprS env lkenv tv.toConstantVal.levelParams .empty tv.toConstantVal.type ty' ∧
        TrExprS env lkenv tv.toConstantVal.levelParams .empty tv.value val' ∧
        ty'.WF tv.toConstantVal.levelParams.length 0 ∧
        val'.WF tv.toConstantVal.levelParams.length 0 ∧
        ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
        val'.hasConst (fun n => (env.constants n).isNone) = false ∧
        (∀ us, us.length = tv.toConstantVal.levelParams.length → tcOkVal3 us →
          u.eval (fun i => us.getD i 0) ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
            tv.toConstantVal.levelParams.length (fun i => us.getD i 0) [] ty' (.sort u)) ∧
        (∀ us, us.length = tv.toConstantVal.levelParams.length → tcOkVal3 us →
          HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
            tv.toConstantVal.levelParams.length (fun i => us.getD i 0) [] val' ty'))) :
    ∃ (budSub' bud' : VBudget) (lkenv'' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap)
      (F4 : Mem 64 → Prop),
      WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False) ∧
      v2All5Tc4FuseMetaInv bud' env' ∧
      SfBudAll3ArityOk bud' env' ∧ SfBudAll3DefEqOk bud' env' ∧ SfQuotUvarsOk env' ∧
      v2TcEnvNoKernelHookShadow lkenv'' env' ∧ v2TcLkEnvNonIndBound8 lkenv'' ∧
      (lkenv''.find? (lkStrName1 "Eq") = none ∧ lkenv''.find? (lkStrName1 "Nonempty") = none ∧
        lkenv''.quotInit = false) ∧
      TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False) lkenv'' ∧
      EnvFreshAligned lkenv'' env' ∧ env.LE env' ∧
      LkEnvContainsDecl lkenv'' decl ∧ VEnvContainsDecl env' decl ∧
      (SfEnvLiveCore rt H4 envPtr lkenv'' ⋆ F4) m4 := by
  have hSubLE := htr.wf_cast.sub_le
  have hUses := hMeta.1.2.1
  have hPresNoEqNe : ∀ (hne1 : ci.name ≠ lkStrName1 "Eq")
      (hne2 : ci.name ≠ lkStrName1 "Nonempty"),
      lkenv'.find? (lkStrName1 "Eq") = none ∧ lkenv'.find? (lkStrName1 "Nonempty") = none ∧
      lkenv'.quotInit = false := by
    intro hne1 hne2
    unfold LkEnv.addConst at hAdd
    by_cases hc : lkenv.contains ci.name
    · rw [ite_eq_left hc] at hAdd; cases hAdd
    rw [ite_eq_right hc] at hAdd; injection hAdd with hEq; subst hEq
    refine ⟨?_, ?_, hNoEqNe.2.2⟩
    · dsimp only [LkEnv.find?]; rw [List.find?_cons, beq_eq_false_iff_ne.mpr hne1]; exact hNoEqNe.1
    · dsimp only [LkEnv.find?]; rw [List.find?_cons, beq_eq_false_iff_ne.mpr hne2]
      exact hNoEqNe.2.1
  have hQiEq : lkenv'.quotInit = lkenv.quotInit := by
    unfold LkEnv.addConst at hAdd
    by_cases hc : lkenv.contains ci.name
    · rw [ite_eq_left hc] at hAdd; cases hAdd
    rw [ite_eq_right hc] at hAdd; injection hAdd with hEq; subst hEq; rfl
  rcases hDen' with ⟨H4, _, _, F4, es4, cap4, len4, tomb4, ver4, up4, qi4, tl4, sl4, _, _, hC4, _⟩
  have hCoreS : (SfEnvLiveCore rt H4 envPtr lkenv' ⋆
      (lkAddDeclTcOpsMem opsRaw addrs.checkFn addrs.ensureSortFn addrs.isPropFn addrs.isDefEqFn
        addrs.addIndFn addrs.tcCtx _ _ ⋆ emp ⋆ F4)) m4 :=
    sep_mono (P := SfEnvLiveCoreAt rt H4 envPtr lkenv' es4 cap4 len4 tomb4 ver4 up4 qi4 tl4 sl4)
      (fun _ hx => ⟨es4, cap4, len4, tomb4, ver4, up4, qi4, tl4, sl4, hx⟩) (by fperm hC4)
  rcases hKind with ⟨dv, ty', val', u, rfl, rfl, hNmSh, hTyB8, hLcTy, hValB8, hLcVal, hnd, htrTy,
      htrVal, hTyWf, hValWf, hTyUses, hValUses, hTySort, hHasVal⟩ |
    ⟨tv, ty', val', u, rfl, rfl, hNmSh, hTyB8, hLcTy, hValB8, hLcVal, hnd, htrTy, htrVal, hTyWf,
      hValWf, hTyUses, hValUses, hTySort, hHasVal⟩
  · have hpol : Std3DeclPolicy env lkenv (.defnDecl dv) :=
      lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook hGate hRef (fun _ _ h => by cases h)
    have hFreshV : env.constants (lkNameToVName dv.toConstantVal.name) = none := hal _ hFresh
    let nm := lkNameToVName dv.toConstantVal.name
    let uv := dv.toConstantVal.levelParams.length
    have hNotQ : nm ≠ vNameQuot ∧ nm ≠ vNameQuotMk ∧ nm ≠ vNameQuotLift ∧ nm ≠ vNameQuotInd :=
      ⟨fun h => hGate.2.1.1 (fuse_lkNameToVName_inj (by rwa [lkNameToVName_lkStrName1])),
       fun h => hGate.2.1.2.1 (fuse_lkNameToVName_inj (by rwa [lkNameToVName_lkStrName2])),
       fun h => hGate.2.1.2.2.1 (fuse_lkNameToVName_inj (by rwa [lkNameToVName_lkStrName2])),
       fun h => hGate.2.1.2.2.2 (fuse_lkNameToVName_inj (by rwa [lkNameToVName_lkStrName2]))⟩
    have hstepCast := ad_addDeclCastB_defn8 (budSub := budSub) (bud := bud) (env := env)
      (oc := fun _ _ _ _ _ _ => False) (nm := nm) (uv := uv) (ty' := ty') (val' := val')
      (okVal := tcOkVal3) hSubLE hFreshV (hpol.2 ty' val') hTyWf hValWf hTyUses hValUses hHasVal
    have hocEq : (fun I np ni nf nrecs curIdx =>
        (fun _ _ _ _ _ _ => False) I np ni nf nrecs curIdx ∨
        DeclOneCtorField (.defn nm uv ty' val') I np ni nf nrecs curIdx) =
        (fun _ _ _ _ _ _ => False) := by
      funext _ _ _ _ _ _; simp [DeclOneCtorField]
    have hwf' : WFStd3CastB (fun k => k ≤ 8) (budDefn8Sub budSub nm uv ty' val' tcOkVal3)
        (budDefn8 bud nm uv ty' val' tcOkVal3)
        ((env.addConstRaw nm ⟨uv, ty'⟩).addDefEq ⟨uv, .const nm (VLevel.params uv), val', ty'⟩)
        (fun _ _ _ _ _ _ => False) := hocEq ▸ WFStd3CastB.decl htr.wf_cast hstepCast
    have hle := hstepCast.le
    have htr' := trEnvCastB_addConst_cic htr hwf' hle hAdd hnd htrTy
      (by simp [nm, uv, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, LkConstInfo.name,
        LkConstInfo.toConstantVal])
      (fun dv0 hci _ => by injection hci with hEq; subst hEq; exact ⟨val', htrVal, Or.inr rfl⟩)
    have hContLk := lkEnvContainsDecl_defn_of_addConst hAdd
    exact ⟨_, _, lkenv', _, H4, _, hwf',
      v2All5Tc4FuseMetaInv_addDefn hMeta hFreshV hTyWf hValWf hTyUses hValUses hTySort hHasVal,
      fuse_budAll3Arity_addDefn hBud, fuse_budAll3DefEq_addDefn hUses hFreshV hBudDe,
      fuse_quotUvarsOk_addConstRaw hQUv hNotQ.1 hNotQ.2.1 hNotQ.2.2.1 hNotQ.2.2.2,
      fuse_noKernelHookShadow_addConstRaw hQiEq hNoSh (fuse_root_not_in_hooks_of_bool hNmSh)
        hNotQ.1 hNotQ.2.1 hNotQ.2.2.1 hNotQ.2.2.2,
      fuse_lkEnvNonIndBound8_addConst hLkNi hAdd ⟨hGate.1, hTyB8, hLcTy, hValB8, hLcVal⟩,
      hPresNoEqNe hGate.2.2.1 hGate.2.2.2.2.1, htr', envFreshAligned_addDefn hal hAdd, hle,
      hContLk, lkEnvContainsDecl_to_vEnv htr' hContLk, hCoreS⟩
  · have hpol : Std3DeclPolicy env lkenv (.thmDecl tv) :=
      lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook hGate hRef (fun _ _ h => by cases h)
    have hFreshV : env.constants (lkNameToVName tv.toConstantVal.name) = none := hal _ hFresh
    let nm := lkNameToVName tv.toConstantVal.name
    let uv := tv.toConstantVal.levelParams.length
    have hNotQ : nm ≠ vNameQuot ∧ nm ≠ vNameQuotMk ∧ nm ≠ vNameQuotLift ∧ nm ≠ vNameQuotInd :=
      ⟨fun h => hGate.1.1 (fuse_lkNameToVName_inj (by rwa [lkNameToVName_lkStrName1])),
       fun h => hGate.1.2.1 (fuse_lkNameToVName_inj (by rwa [lkNameToVName_lkStrName2])),
       fun h => hGate.1.2.2.1 (fuse_lkNameToVName_inj (by rwa [lkNameToVName_lkStrName2])),
       fun h => hGate.1.2.2.2 (fuse_lkNameToVName_inj (by rwa [lkNameToVName_lkStrName2]))⟩
    have hstepCast : AddDeclCastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False)
        (.thm nm uv ty' val') (budThm8 budSub nm tcOkVal3) (budThm8 bud nm tcOkVal3)
        (env.addConstRaw nm ⟨uv, ty'⟩) :=
      .thm hFreshV (hpol ty' val') hTyWf hValWf hTyUses hValUses
        (by funext c us; simp only [budThm8, hSubLE.1]) hSubLE.2
        (fun c us hne hok => by dsimp only [budThm8] at hok; rwa [ite_eq_right hne] at hok)
        (fun _ _ h => h) (fun _ _ h => h)
        (fun us hlen hok => by
          dsimp only [budThm8] at hok; rw [ite_eq_left rfl] at hok; exact hHasVal us hlen hok)
    have hocEq : (fun I np ni nf nrecs curIdx =>
        (fun _ _ _ _ _ _ => False) I np ni nf nrecs curIdx ∨
        DeclOneCtorField (.thm nm uv ty' val') I np ni nf nrecs curIdx) =
        (fun _ _ _ _ _ _ => False) := by
      funext _ _ _ _ _ _; simp [DeclOneCtorField]
    have hwf' : WFStd3CastB (fun k => k ≤ 8) (budThm8 budSub nm tcOkVal3) (budThm8 bud nm tcOkVal3)
        (env.addConstRaw nm ⟨uv, ty'⟩) (fun _ _ _ _ _ _ => False) :=
      hocEq ▸ WFStd3CastB.decl htr.wf_cast hstepCast
    have hle := hstepCast.le
    have htr' := trEnvCastB_addConst_cic htr hwf' hle hAdd hnd htrTy
      (by simp [nm, uv, Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
      (fun _ hc => by cases hc)
    have hContLk := lkEnvContainsDecl_thm_of_addConst hAdd
    exact ⟨_, _, lkenv', _, H4, _, hwf',
      v2All5Tc4FuseMetaInv_addThm hMeta hFreshV hTyWf hTyUses hTySort,
      fuse_budAll3Arity_addThm hBud, fuse_budAll3DefEq_addThm hUses hFreshV hBudDe,
      fuse_quotUvarsOk_addConstRaw hQUv hNotQ.1 hNotQ.2.1 hNotQ.2.2.1 hNotQ.2.2.2,
      fuse_noKernelHookShadow_addConstRaw hQiEq hNoSh (fuse_root_not_in_hooks_of_bool hNmSh)
        hNotQ.1 hNotQ.2.1 hNotQ.2.2.1 hNotQ.2.2.2,
      fuse_lkEnvNonIndBound8_addConst hLkNi hAdd ⟨hTyB8, hLcTy, hValB8, hLcVal⟩,
      hPresNoEqNe hGate.2.1 hGate.2.2.2.1, htr', envFreshAligned_addConstRaw hal hAdd, hle,
      hContLk, lkEnvContainsDecl_to_vEnv htr' hContLk, hCoreS⟩

/-- **0-Obstruction `v2Tc4Le` `lean__check_constant_val` Soundness Walker
(`v2All5Tc4Fuse_checkConstantVal_sound`):**
discharges `sfLeanCheckConstantValRealSpec` using MR 206's obstruction-free
`v2Tc4Le_adCheck_cic_sound` + `v2Tc4Le_adEnsureSort_cic_sound` directly over
`v2ModeVTc4EntrySoundLe ro Γ2` (also exposing `u.WF cv.levelParams.length`!). -/
theorem v2All5Tc4Fuse_checkConstantVal_sound
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI cvalPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {addrs : LkTcCallbackAddrs} {budSub bud : VBudget}
    {lkenv : LkEnv} {env : Spec.VEnv} {cv : LkConstantVal}
    {H2 : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {Roots : BitVec 64 → Prop}
    {m : Mem 64} {Q : Post [.bool, i32]}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hRoMatch : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        univDecodeModeVBlobPure mv_kissat = some mvM ∧
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
    (hHkM : ∀ {HA HB extA hB mH},
      LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH)
    (hSafeChk : ∀ {restA : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA e eV → HeapReach HA (fun q => 0 < restA q) e →
      LiveLpsIn HA lp lpsV → HeapReach HA (fun q => 0 < restA q) lp →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeES : ∀ {restA : Bag} {se oe : BitVec 64} {seV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA se seV → HeapReach HA (fun q => 0 < restA q) se →
      (oe = 0#64 ∨ (∃ oeV, LiveExprIn HA oe oeV) ∧ HeapReach HA (fun q => 0 < restA q) oe) →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hopsNe : opsRaw ≠ 0#64) (hOpsAl : opsRaw.toNat % 8 = 0)
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hRootsSub : ∀ q, Roots q → 0 < rest q)
    (hwfC : WFStd3CastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False))
    (htrC : TrEnvCastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hMeta : v2All5Tc4FuseMetaInv bud env)
    (hBud : SfBudAll3ArityOk bud env) (hBudDe : SfBudAll3DefEqOk bud env)
    (hAl : EnvFreshAligned lkenv env)
    (hNoSh : v2TcEnvNoKernelHookShadow lkenv env) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hQi0 : lkenv.quotInit = false)
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H2 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H2 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H2 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H2 ent.cinfo ci)
    (hTdCache : ∀ us, us.length = cv.levelParams.length → tcOkVal3 us →
      v2ModeVTcCacheSound bud env (fun _ _ _ _ _ _ => False) lkenv cv.levelParams
        (fun i => us.getD i 0) envRaw ed H2 td)
    (hMvCache : ∀ us, us.length = cv.levelParams.length → tcOkVal3 us →
      v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv cv.levelParams
        (fun i => us.getD i 0) envRaw blk rt ed H2 ext m)
    (hTc4 : v2ModeVTc4EntrySoundLe ro
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)))
    (hTyB8 : tcBound8Expr cv.type = true)
    (hcv : cv.Realizes H2 LkPersistMap.empty cvalPtr)
    (hRcvR : HeapReach H2 Roots cvalPtr)
    (hRcv : HeapReach H2 (fun q => 0 < rest q) cvalPtr)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H2 ext ex hBag ed td 0#32 0#32 m)
    (hErr : ∀ e m', e ≠ 0#32 → Q (false, e, ()) m')
    (hOk : ∀ (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag) (ed' : LkDecodeEnvData)
        (td' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64)
        (ty' : VExpr) (u : VLevel),
      (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
       ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) →
      LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag rest))) H2 H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex' hBag' ed' td' 0#32 errOut m' →
      td'.envVer = lkTcEnvVerTag envRaw ed'.ver →
      (∀ us, us.length = cv.levelParams.length → tcOkVal3 us →
        v2ModeVTcCacheSound bud env (fun _ _ _ _ _ _ => False) lkenv cv.levelParams
          (fun i => us.getD i 0) envRaw ed' H' td') →
      (∀ us, us.length = cv.levelParams.length → tcOkVal3 us →
        v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv cv.levelParams
          (fun i => us.getD i 0) envRaw blk rt ed' H' ext' m') →
      lkenv.find? cv.name = none → cv.levelParams.Nodup → lkExprLC cv.type →
      TrExprS env lkenv cv.levelParams .empty cv.type ty' →
      ty'.WF cv.levelParams.length 0 →
      ty'.hasConst (fun n => (env.constants n).isNone) = false →
      u.WF cv.levelParams.length →
      (∀ us, us.length = cv.levelParams.length → tcOkVal3 us →
        u.eval (fun i => us.getD i 0) ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) cv.levelParams.length
          (fun i => us.getD i 0) [] ty' (.sort u)) →
      Q (true, 0#32, ()) m') :
    sfLeanCheckConstantValRealSpec
      (fun p a b xs mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b xs mx Qx Xx)
      sfCheckNameLocalSpec (rt, 0#64, envRaw, cvalPtr, 1#32, opsRaw, ()) m Q
      (fun _ _ _ _ => False) := by
  have h2step : minFloor + 2 * stepCost ≤ maxB := by
    have : 2 ≤ tcMemSafeDagConst 0 * 129 := by unfold tcMemSafeDagConst; decide
    have := Nat.mul_le_mul_right stepCost this; omega
  have hmE := v2All5Tc4FuseMetaInv_to_tcCastMeta (lkenv := lkenv) hwfC hMeta
  have hUses := hMeta.1.2.1
  rcases cv with ⟨nm, lps, ty⟩
  rcases hcv with ⟨np0, lp, tp, hcvC, hnm, hlps, hty⟩
  have hRnp : HeapReach H2 (fun q => 0 < rest q) np0 :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp, tp], [], hcvC, List.mem_cons_self⟩)
  have hRlp : HeapReach H2 (fun q => 0 < rest q) lp :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hRtp : HeapReach H2 (fun q => 0 < rest q) tp :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  have hinv0 := gfNi_run_liveHeapInv hRun
  dsimp only [sfLeanCheckConstantValRealSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1,
    not_or.mpr ⟨hcvC.1, by rw [hcvC.2.1]; decide⟩⟩⟩), ite_eq_right hopsNe]
  obtain ⟨Rops0, hmOps0, _⟩ := gfNi_run_ops_cells hRun
  refine ⟨pChk, pES, _, by unfold lkAddDeclTcOpsMem at hmOps0; fperm hmOps0, ?_⟩
  by_cases hfn0 : pChk = 0#64 ∨ pES = 0#64
  · rw [ite_eq_left hfn0]; exact hErr 13#32 m (by decide)
  rw [ite_eq_right hfn0]
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hcvC 0 (by simp) ?_)
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hcvC 1 (by simp) ?_)
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hcvC 2 (by simp) ?_)
  refine tc_spec_to_lkCps (fuse_checkName_local_sound (cv := ⟨nm, lps, ty⟩) (env := env) hOpsAl
    hAddrs hRootsSub hQi hTl hSnd0 hCmp0 ⟨np0, lp, tp, hcvC, hnm, hlps, hty⟩ hRcvR hnm hRnp
    hRun fun e1 hFreshFn => ?_)
  refine tc_expectOk_enter (fun he1 => hErr e1 m he1) fun h10 => ?_
  have hFresh := hFreshFn h10
  refine tc_spec_to_lkCps (v2NonInd_checkDupUnivParams_nodup hRun.2.2.2.2.2.2.1 hinv0
    (heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd]; omega) hRlp) hlps
    fun e2 hNdFn => ?_)
  refine tc_expectOk_enter (fun he2 => hErr e2 m he2) fun h20 => ?_
  have hNd := hNdFn h20
  refine tc_spec_to_lkCps (tc_run_checkStruct hHkMv hMvCache hty hRun fun e0s m1 hRun1 hMvC1 => ?_)
  have hinv1 := gfNi_run_liveHeapInv hRun1
  refine tc_expectOk_enter (fun he0s => hErr e0s m1 he0s) fun _ => ?_
  refine tc_spec_to_lkCps (v2NonInd_checkNoMf hinv1 hty fun e0 => ?_)
  refine tc_expectOk_enter (fun he0 => hErr e0 m1 he0) fun _ => ?_
  refine tc_spec_to_lkCps (v2NonInd_checkNoLb_lc hinv1 hty fun e1b hLcFn => ?_)
  refine tc_expectOk_enter (fun he1b => hErr e1b m1 he1b) fun h1b0 => ?_
  have hLcTy := hLcFn h1b0
  obtain ⟨Rops1, hmOps1, hSet1⟩ := tc_run_ops_cells_pres hHkMv hMvC1 hRun1
  refine tc_expVal_enter ?_
  refine ⟨pChk, ctxRaw, 0#32, _,
    by unfold lkAddDeclTcOpsMem at hmOps1; rw [BitVec.add_zero]; fperm hmOps1, fun mw1 hmw1 => ?_⟩
  obtain ⟨hRun1w, hMvC1w⟩ := hSet1 mw1 0#32
    (by unfold lkAddDeclTcOpsMem; rw [BitVec.add_zero] at hmw1; fperm hmw1)
  intro hDisj1
  refine v2Tc4Le_adCheck_cic_sound api Ψ_tc Ψ1b ro Ψ_ad hΨm hΨA hPresL2 hMonoL2 h2step hRoMatch
    (fun h => hΨAd (Or.inl ⟨rfl, rfl⟩) h) hHkMv
    (fun hCont => hSafeChk hty hRtp hlps hRlp hRun1w hCont) hwfC htrC hMeta.1 hMeta.2.1 hBud hBudDe
    hAl hUses hNoSh hLkNi hQi0 hmE (fun _ h => h) tc_okVal3_nonempty hRef hQi hTl hSnd0 hCmp0
    hTdCache hMvC1w hTc4 hDisj1 hty hRtp hlps hRlp hNd hTyB8 hLcTy
    (fun us _ hok => ⟨trExprCohSub_of_noProj (tc_bound8Expr_noProj hTyB8),
      tc_bound8Expr_levelsBound hBud (tc_okVal3_getD hok) hTyB8⟩)
    hRun1w fun tyOfTy H1 ext1 ex1 hBag1 ed1 td1 err1 m2 hEd1 hle1 hRun2 hChkPost => ?_
  obtain ⟨Rops2, hmOps2, _⟩ := gfNi_run_ops_cells hRun2
  refine ⟨err1, _, by unfold lkAddDeclTcOpsMem at hmOps2; fperm hmOps2, ?_⟩
  by_cases hb1 : err1 ≠ 0#32 ∨ tyOfTy = 0#64
  · rw [ite_eq_left hb1]
    have hecNe : (if err1 ≠ 0#32 then err1 else 13#32) ≠ 0#32 := by
      by_cases he : err1 ≠ 0#32
      · rwa [ite_eq_left he]
      · rw [ite_eq_right he]; decide
    by_cases ht1 : tyOfTy ≠ 0#64
    · rw [ite_eq_left ht1]; rw [ite_eq_right ht1] at hRun2
      obtain ⟨_, hTdC2, hMvC2, _⟩ := hChkPost ht1
      exact tc_run_dec_step hnd hHkMv hHkM hTdC2 hMvC2 hRun2 fun _ _ m3 _ _ _ _ => by
        simp only [↓reduceIte]; exact hErr _ m3 hecNe
    · rw [ite_eq_right ht1]; simp only [↓reduceIte]; exact hErr _ m2 hecNe
  rw [ite_eq_right hb1]; simp only [Bool.true_eq_false, ↓reduceIte]
  have htNe : tyOfTy ≠ 0#64 := fun h => hb1 (Or.inr h)
  rw [ite_eq_right htNe] at hRun2
  obtain ⟨_, hTdC2, hMvC2, rE, ty', sTy', hrE, hNoMdR, hlcR, htrTy, htrR, hwfTy, huseTy,
    hChkAll⟩ := hChkPost htNe
  have hRtyOf : HeapReach H1 (fun q => 0 < bagAdd (bagSingle tyOfTy) rest q) tyOfTy :=
    TwoZoneReach.root (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega)
  have hleR1 : LkHeapLeOn (HeapReach H2 (fun q => 0 < rest q)) H2 H1 :=
    hle1.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hRtp1 : HeapReach H1 (fun q => 0 < bagAdd (bagSingle tyOfTy) rest q) tp :=
    heapReach_mono_roots (fun q hq => by dsimp only [bagAdd]; omega)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR1
        (fun _ hq => TwoZoneReach.root hq) tp hRtp)
  have hty1 : LiveExprIn H1 tp ty := liveExprIn_mono_on hleR1 (heapClosed_reach _ _) hRtp hty
  obtain ⟨Rops2b, hmOps2b, hSet2b⟩ := tc_run_ops_cells_pres hHkMv hMvC2 hRun2
  refine tc_expVal_enter ?_
  refine ⟨pES, ctxRaw, err1, _, by unfold lkAddDeclTcOpsMem at hmOps2b; fperm hmOps2b,
    fun mw2 hmw2 => ?_⟩
  obtain ⟨hRun2w, hMvC2w⟩ := hSet2b mw2 0#32 (by unfold lkAddDeclTcOpsMem; fperm hmw2)
  have ⟨hRef1, hQi1, hTl1, hSnd1, hCmp1⟩ :=
    gfNi_ed_reflect_mono hRun2w.2.2.2.2.2.2.1.1.1 hEd1 hle1 hRef hQi hTl hSnd0 hCmp0
  intro hDisj2
  refine v2Tc4Le_adEnsureSort_cic_sound api Ψ_tc Ψ1b ro Ψ_ad hΨm hΨA hPresL2 hMonoL2 h2step
    hRoMatch (fun h => hΨAd (Or.inr ⟨rfl, rfl⟩) h) hHkMv
    (fun hCont => hSafeES hrE hRtyOf (Or.inr ⟨⟨ty, hty1⟩, hRtp1⟩) hRun2w
      (fun r H' ext' ex' hB' ed' td' errOut m' h1 h2 h3 h4 =>
        hCont r H' ext' ex' hB' ed' td' errOut m' h1 h2
          (fun hr => let ⟨uE, hu⟩ := h3 hr; ⟨.sort uE, hu⟩) h4))
    hwfC htrC hMeta.1 hMeta.2.1 hBud hBudDe hAl hUses hNoSh hLkNi hQi0 hmE (fun _ h => h)
    tc_okVal3_nonempty hRef1 hQi1 hTl1 hSnd1 hCmp1 hTdC2 hMvC2w hTc4 hDisj2
    hRtyOf (Or.inr ⟨⟨ty, hty1⟩, hRtp1⟩) hrE hNoMdR hlcR hNd htrR
    (fun us hus hok =>
      let ⟨w, hcohR, hT, hBw, hTyS⟩ := hChkAll us hus hok; ⟨w, hcohR, hBw, hT, hTyS⟩)
    hRun2w fun sortRes H3 ext3 ex3 hBag3 ed3 td3 err3 m3 hEd3 hle3 hRun3 hEsPost => ?_
  have hEd13 : ed3.bag = ed.bag ∧ ed3.es = ed.es ∧ ed3.slots = ed.slots ∧ ed3.tl = ed.tl ∧
      ed3.ver = ed.ver ∧ (ed3.qi &&& 1#32) = (ed.qi &&& 1#32) :=
    ⟨hEd3.1.trans hEd1.1, hEd3.2.1.trans hEd1.2.1, hEd3.2.2.1.trans hEd1.2.2.1,
     hEd3.2.2.2.1.trans hEd1.2.2.2.1, hEd3.2.2.2.2.1.trans hEd1.2.2.2.2.1,
     hEd3.2.2.2.2.2.trans hEd1.2.2.2.2.2⟩
  have hle03 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag rest))) H2 H3 :=
    tc_le_trans_add1 hle1 (hEd1.1 ▸ hle3)
  obtain ⟨Rops3, hmOps3, _⟩ := gfNi_run_ops_cells hRun3
  refine ⟨err3, _, by unfold lkAddDeclTcOpsMem at hmOps3; fperm hmOps3, ?_⟩
  by_cases hb2 : err3 ≠ 0#32 ∨ sortRes = 0#64
  · rw [ite_eq_left hb2]
    have hecNe : (if err3 ≠ 0#32 then err3 else 7#32) ≠ 0#32 := by
      by_cases he : err3 ≠ 0#32
      · rwa [ite_eq_left he]
      · rw [ite_eq_right he]; decide
    by_cases hs1 : sortRes ≠ 0#64
    · rw [ite_eq_left hs1]; rw [ite_eq_right hs1] at hRun3
      obtain ⟨_, hTdC3, hMvC3, _⟩ := hEsPost hs1
      refine tc_run_dec_step hnd hHkMv hHkM hTdC3 hMvC3 hRun3 fun _ _ m4 _ hRun4 hTdC4 hMvC4 => ?_
      simp only [↓reduceIte]
      exact tc_run_dec_step hnd hHkMv hHkM hTdC4 hMvC4 hRun4 fun _ _ m5 _ _ _ _ => hErr _ m5 hecNe
    · rw [ite_eq_right hs1]; simp only [↓reduceIte]
      have hs0 : sortRes = 0#64 := Classical.not_not.mp hs1
      rw [ite_eq_left hs0] at hRun3
      exact tc_run_dec_step_err hnd hHkM hRun3 fun _ _ m4 _ _ => hErr _ m4 hecNe
  rw [ite_eq_right hb2]; simp only [Bool.true_eq_false, ↓reduceIte]
  have hsNe : sortRes ≠ 0#64 := fun h => hb2 (Or.inr h)
  rw [ite_eq_right hsNe] at hRun3
  obtain ⟨hVer3, hTdC3, hMvC3, _, u', huWf, _, _, hHasTy⟩ := hEsPost hsNe
  refine tc_run_dec_step hnd hHkMv hHkM hTdC3 hMvC3 hRun3 fun _ H4 m4 hle34 hRun4 hTdC4 hMvC4 => ?_
  refine tc_run_dec_step hnd hHkMv hHkM hTdC4 hMvC4 hRun4 fun _ H5 m5 hle45 hRun5 hTdC5 hMvC5 => ?_
  have hle05 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag rest))) H2 H5 :=
    gfNi_le_trans (tc_le_trans_add1 hle03 (hEd13.1 ▸ hle34)) (hEd13.1 ▸ hle45)
  exact hOk H5 ext3 ex3 hBag3 ed3 td3 err3 m5 ty' u' hEd13 hle05 hRun5 hVer3 hTdC5 hMvC5
    hFresh hNd hLcTy htrTy hwfTy huseTy huWf hHasTy

/-- **0-Obstruction `v2Tc4Le` `lean__check_val_has_type` Soundness Walker
(`v2All5Tc4Fuse_checkValHasType_sound`):**
discharges `sfLeanCheckValHasTypeRealSpec` using MR 206's obstruction-free
`v2Tc4Le_adCheck_cic_sound` + `v2Tc4Le_adIsDefEq_cic_sound` directly over
`v2ModeVTc4EntrySoundLe ro Γ2`! -/
theorem v2All5Tc4Fuse_checkValHasType_sound
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI cvalPtr valPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv} {cv : LkConstantVal}
    {valE : LkExpr} {ty' : VExpr} {u : VLevel}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {errSlot : BitVec 32}
    {m : Mem 64} {Q : Post [.bool, i32]}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hRoMatch : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        univDecodeModeVBlobPure mv_kissat = some mvM ∧
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
    (hHkM : ∀ {HA HB extA hB mH},
      LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH)
    (hSafeChk : ∀ {restA : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA e eV → HeapReach HA (fun q => 0 < restA q) e →
      LiveLpsIn HA lp lpsV → HeapReach HA (fun q => 0 < restA q) lp →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeDE : ∀ {restA : Bag} {t s : BitVec 64} {tV sV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i32]},
      LiveExprIn HA t tV → HeapReach HA (fun q => 0 < restA q) t →
      LiveExprIn HA s sV → HeapReach HA (fun q => 0 < restA q) s →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ res H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv restA F_out H' ext' ex' hB' ed' td' le errOut m' →
        QA (res, ()) m') →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hopsNe : opsRaw ≠ 0#64)
    (hwfC : WFStd3CastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False))
    (htrC : TrEnvCastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hMeta : v2All5Tc4FuseMetaInv bud env)
    (hBud : SfBudAll3ArityOk bud env) (hBudDe : SfBudAll3DefEqOk bud env)
    (hAl : EnvFreshAligned lkenv env)
    (hNoSh : v2TcEnvNoKernelHookShadow lkenv env) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hQi0 : lkenv.quotInit = false)
    (hRef : LkEnvDataReflectsLkEnv H ed lkenv)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci)
    (hTdCache : ∀ us, us.length = cv.levelParams.length → tcOkVal3 us →
      v2ModeVTcCacheSound bud env (fun _ _ _ _ _ _ => False) lkenv cv.levelParams
        (fun i => us.getD i 0) envRaw ed H td)
    (hMvCache : ∀ us, us.length = cv.levelParams.length → tcOkVal3 us →
      v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv cv.levelParams
        (fun i => us.getD i 0) envRaw blk rt ed H ext m)
    (hNd : cv.levelParams.Nodup)
    (hTyB8 : tcBound8Expr cv.type = true) (hValB8 : tcBound8Expr valE = true)
    (hlcTy : lkExprLC cv.type) (htrTy : TrExprS env lkenv cv.levelParams .empty cv.type ty')
    (hTySort : ∀ us, us.length = cv.levelParams.length → tcOkVal3 us →
      u.eval (fun i => us.getD i 0) ≤ 8 ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) cv.levelParams.length
        (fun i => us.getD i 0) [] ty' (.sort u))
    (hTc4 : v2ModeVTc4EntrySoundLe ro
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)))
    (hcv : cv.Realizes H LkPersistMap.empty cvalPtr)
    (hRcv : HeapReach H (fun q => 0 < rest q) cvalPtr)
    (hval : LiveExprIn H valPtr valE) (hRval : HeapReach H (fun q => 0 < rest q) valPtr)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td 0#32 errSlot m)
    (hErr : ∀ e m', e ≠ 0#32 → Q (false, e, ()) m')
    (hOk : ∀ (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag) (ed' : LkDecodeEnvData)
        (td' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64) (val' : VExpr),
      (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
       ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex' hBag' ed' td' 0#32 errOut m' →
      td'.envVer = lkTcEnvVerTag envRaw ed'.ver →
      (∀ us, us.length = cv.levelParams.length → tcOkVal3 us →
        v2ModeVTcCacheSound bud env (fun _ _ _ _ _ _ => False) lkenv cv.levelParams
          (fun i => us.getD i 0) envRaw ed' H' td') →
      (∀ us, us.length = cv.levelParams.length → tcOkVal3 us →
        v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv cv.levelParams
          (fun i => us.getD i 0) envRaw blk rt ed' H' ext' m') →
      lkExprLC valE →
      TrExprS env lkenv cv.levelParams .empty valE val' →
      val'.WF cv.levelParams.length 0 →
      val'.hasConst (fun n => (env.constants n).isNone) = false →
      (∀ us, us.length = cv.levelParams.length → tcOkVal3 us →
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) cv.levelParams.length
          (fun i => us.getD i 0) [] val' ty') →
      Q (true, 0#32, ()) m') :
    sfLeanCheckValHasTypeRealSpec
      (fun p a b xs mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b xs mx Qx Xx)
      (rt, envRaw, cvalPtr, valPtr, 1#32, opsRaw, ()) m Q (fun _ _ _ _ => False) := by
  have h2step : minFloor + 2 * stepCost ≤ maxB := by
    have : 2 ≤ tcMemSafeDagConst 0 * 129 := by unfold tcMemSafeDagConst; decide
    have := Nat.mul_le_mul_right stepCost this; omega
  have hmE := v2All5Tc4FuseMetaInv_to_tcCastMeta (lkenv := lkenv) hwfC hMeta
  have hUses := hMeta.1.2.1
  rcases cv with ⟨nm, lps, ty⟩
  rcases hcv with ⟨np0, lp, tp, hcvC, _, hlps, hty⟩
  have hRlp : HeapReach H (fun q => 0 < rest q) lp :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hRtp : HeapReach H (fun q => 0 < rest q) tp :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  have hinv0 := gfNi_run_liveHeapInv hRun
  dsimp only [sfLeanCheckValHasTypeRealSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1,
    not_or.mpr ⟨hcvC.1, by rw [hcvC.2.1]; decide⟩⟩⟩), ite_eq_right hopsNe]
  obtain ⟨Rops0, hmOps0, _⟩ := gfNi_run_ops_cells hRun
  refine ⟨pChk, pDE, _, by unfold lkAddDeclTcOpsMem at hmOps0; fperm hmOps0, ?_⟩
  by_cases hfn0 : pChk = 0#64 ∨ pDE = 0#64
  · rw [ite_eq_left hfn0]; exact hErr 13#32 m (by decide)
  rw [ite_eq_right hfn0]
  refine tc_spec_to_lkCps (tc_run_checkStruct hHkMv hMvCache hval hRun fun e0s m1 hRun1 hMvC1 => ?_)
  have hinv1 := gfNi_run_liveHeapInv hRun1
  refine tc_expectOk_enter (fun he0s => hErr e0s m1 he0s) fun _ => ?_
  refine tc_spec_to_lkCps (v2NonInd_checkNoMf hinv1 hval fun e0 => ?_)
  refine tc_expectOk_enter (fun he0 => hErr e0 m1 he0) fun _ => ?_
  refine tc_spec_to_lkCps (v2NonInd_checkNoLb_lc hinv1 hval fun e1b hLcFn => ?_)
  refine tc_expectOk_enter (fun he1b => hErr e1b m1 he1b) fun h1b0 => ?_
  have hLcVal := hLcFn h1b0
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv1 hcvC 1 (by simp) ?_)
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv1 hcvC 2 (by simp) ?_)
  obtain ⟨Rops1, hmOps1, hSet1⟩ := tc_run_ops_cells_pres hHkMv hMvC1 hRun1
  refine tc_expVal_enter ?_
  refine ⟨pChk, ctxRaw, errSlot, _,
    by unfold lkAddDeclTcOpsMem at hmOps1; rw [BitVec.add_zero]; fperm hmOps1, fun mw1 hmw1 => ?_⟩
  obtain ⟨hRun1w, hMvC1w⟩ := hSet1 mw1 0#32
    (by unfold lkAddDeclTcOpsMem; rw [BitVec.add_zero] at hmw1; fperm hmw1)
  intro hDisj1
  refine v2Tc4Le_adCheck_cic_sound api Ψ_tc Ψ1b ro Ψ_ad hΨm hΨA hPresL2 hMonoL2 h2step hRoMatch
    (fun h => hΨAd (Or.inl ⟨rfl, rfl⟩) h) hHkMv
    (fun hCont => hSafeChk hval hRval hlps hRlp hRun1w hCont) hwfC htrC hMeta.1 hMeta.2.1
    hBud hBudDe
    hAl hUses hNoSh hLkNi hQi0 hmE (fun _ h => h) tc_okVal3_nonempty hRef hQi hTl hSnd0 hCmp0
    hTdCache hMvC1w hTc4 hDisj1 hval hRval hlps hRlp hNd hValB8 hLcVal
    (fun us _ hok => ⟨trExprCohSub_of_noProj (tc_bound8Expr_noProj hValB8),
      tc_bound8Expr_levelsBound hBud (tc_okVal3_getD hok) hValB8⟩)
    hRun1w fun valTy H1 ext1 ex1 hBag1 ed1 td1 err1 m2 hEd1 hle1 hRun2 hChkPost => ?_
  obtain ⟨Rops2, hmOps2, _⟩ := gfNi_run_ops_cells hRun2
  refine ⟨err1, _, by unfold lkAddDeclTcOpsMem at hmOps2; fperm hmOps2, ?_⟩
  by_cases hb1 : err1 ≠ 0#32 ∨ valTy = 0#64
  · rw [ite_eq_left hb1]
    have hecNe : (if err1 ≠ 0#32 then err1 else 13#32) ≠ 0#32 := by
      by_cases he : err1 ≠ 0#32
      · rwa [ite_eq_left he]
      · rw [ite_eq_right he]; decide
    by_cases hv1 : valTy ≠ 0#64
    · rw [ite_eq_left hv1]; rw [ite_eq_right hv1] at hRun2
      exact tc_run_dec_step_err hnd hHkM hRun2 fun _ _ m3 _ _ => by
        simp only [↓reduceIte]; exact hErr _ m3 hecNe
    · rw [ite_eq_right hv1]; simp only [↓reduceIte]; exact hErr _ m2 hecNe
  rw [ite_eq_right hb1]; simp only [Bool.true_eq_false, ↓reduceIte]
  have hvNe : valTy ≠ 0#64 := fun h => hb1 (Or.inr h)
  rw [ite_eq_right hvNe] at hRun2
  obtain ⟨_, hTdC2, hMvC2, vTyE, val', valTy', hvTyE, hNoMdVT, hlcVT, htrVal, htrVT, hwfVal,
    huseVal, hValAll⟩ := hChkPost hvNe
  have hRvt : HeapReach H1 (fun q => 0 < bagAdd (bagSingle valTy) rest q) valTy :=
    TwoZoneReach.root (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega)
  have hleR1 : LkHeapLeOn (HeapReach H (fun q => 0 < rest q)) H H1 :=
    hle1.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hRtp1 : HeapReach H1 (fun q => 0 < bagAdd (bagSingle valTy) rest q) tp :=
    heapReach_mono_roots (fun q hq => by dsimp only [bagAdd]; omega)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR1
        (fun _ hq => TwoZoneReach.root hq) tp hRtp)
  have hty1 : LiveExprIn H1 tp ty := liveExprIn_mono_on hleR1 (heapClosed_reach _ _) hRtp hty
  obtain ⟨Rops2b, hmOps2b, hSet2b⟩ := tc_run_ops_cells_pres hHkMv hMvC2 hRun2
  refine tc_expBool_enter ?_
  refine ⟨pDE, ctxRaw, err1, _, by unfold lkAddDeclTcOpsMem at hmOps2b; fperm hmOps2b,
    fun mw2 hmw2 => ?_⟩
  obtain ⟨hRun2w, hMvC2w⟩ := hSet2b mw2 0#32 (by unfold lkAddDeclTcOpsMem; fperm hmw2)
  have ⟨hRef1, hQi1, hTl1, hSnd1, hCmp1⟩ :=
    gfNi_ed_reflect_mono hRun2w.2.2.2.2.2.2.1.1.1 hEd1 hle1 hRef hQi hTl hSnd0 hCmp0
  intro hDisj2
  refine v2Tc4Le_adIsDefEq_cic_sound api Ψ_tc Ψ1b ro Ψ_ad hΨm hΨA hPresL2 hMonoL2 h2step hRoMatch
    (fun h => hΨAd (Or.inr ⟨rfl, rfl⟩) h) hHkMv
    (fun hCont => hSafeDE hvTyE hRvt hty1 hRtp1 hRun2w hCont) hwfC htrC hMeta.1 hMeta.2.1 hBud
    hBudDe hAl hUses hNoSh hLkNi hQi0 hmE (fun _ h => h) tc_okVal3_nonempty hRef1 hQi1 hTl1 hSnd1
    hCmp1 hTdC2 hMvC2w hTc4 hDisj2 hvTyE hRvt hty1 hRtp1 hNoMdVT (tc_bound8Expr_noMData hTyB8)
    hlcVT hlcTy hNd htrVT htrTy
    (fun us hus hok =>
      let ⟨w, hcohVT, _, hBw, hVT_w⟩ := hValAll us hus hok
      ⟨w, u, hcohVT, trExprCohSub_of_noProj (tc_bound8Expr_noProj hTyB8), hBw, hVT_w,
        (hTySort us hus hok).2⟩)
    hRun2w fun deqRes H3 ext3 ex3 hBag3 ed3 td3 err3 m3 hEd3 hle3 hRun3 hDeqPost => ?_
  have hEd13 : ed3.bag = ed.bag ∧ ed3.es = ed.es ∧ ed3.slots = ed.slots ∧ ed3.tl = ed.tl ∧
      ed3.ver = ed.ver ∧ (ed3.qi &&& 1#32) = (ed.qi &&& 1#32) :=
    ⟨hEd3.1.trans hEd1.1, hEd3.2.1.trans hEd1.2.1, hEd3.2.2.1.trans hEd1.2.2.1,
     hEd3.2.2.2.1.trans hEd1.2.2.2.1, hEd3.2.2.2.2.1.trans hEd1.2.2.2.2.1,
     hEd3.2.2.2.2.2.trans hEd1.2.2.2.2.2⟩
  have hle03 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H3 :=
    tc_le_trans_add1 hle1 (hEd1.1 ▸ hle3)
  obtain ⟨Rops3, hmOps3, _⟩ := gfNi_run_ops_cells hRun3
  refine ⟨err3, _, by unfold lkAddDeclTcOpsMem at hmOps3; fperm hmOps3, ?_⟩
  by_cases herr3 : err3 ≠ 0#32
  · rw [ite_eq_left herr3]; simp only [↓reduceIte]
    exact tc_run_dec_step_err hnd hHkM hRun3 fun _ _ m4 _ _ => hErr err3 m4 herr3
  rw [ite_eq_right herr3]; simp only [Bool.true_eq_false, ↓reduceIte]
  by_cases hne0 : deqRes ≠ 0#32
  · obtain ⟨hVer3, hTdC3, hMvC3, hDeqAll⟩ := hDeqPost hne0
    refine tc_run_dec_step hnd hHkMv hHkM hTdC3 hMvC3 hRun3
      fun _ H4 m4 hle34 hRun4 hTdC4 hMvC4 => ?_
    have hle04 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H4 :=
      gfNi_le_trans hle03 (hEd13.1 ▸ hle34)
    rw [decide_eq_true hne0]; simp only [Bool.true_eq_false, ↓reduceIte]
    refine hOk H4 ext3 ex3 hBag3 ed3 td3 err3 m4 val' hEd13 hle04 hRun4 hVer3 hTdC4 hMvC4
      hLcVal htrVal hwfVal huseVal fun us hus hok => ?_
    obtain ⟨u', hBu', hDeq⟩ := hDeqAll us hus hok
    exact .defeq hBu' hDeq (hValAll us hus hok).choose_spec.2.1
  · refine tc_run_dec_step_err hnd hHkM hRun3 fun _ _ m4 _ _ => ?_
    rw [decide_eq_false hne0]; simp only [↓reduceIte]; exact hErr 3#32 m4 (by decide)

/-! ## 5. Concrete Mixed All-5 Stream Witness `[idProp, idPropThm, Nat]` (`0` Hyps!) -/

/-- Multi-decl mixed LKSF v2 byte stream encoding `[idProp, idPropThm, Nat]` (non-inductive
definition + dependent `.fvar`-bearing theorem followed by inductive type `Nat`!). -/
@[expose] def v2All5BothNatLksfBytes : List UInt8 :=
  encLksfStream
    [.anon, .str 0 "Nat", .str 1 "zero", .str 1 "succ", .str 0 "n",
     .str 0 "idProp", .str 0 "idPropThm", .str 0 "P", .str 0 "h"]
    [.zero, .succ 0]
    [.sort 0, .sort 1, .const 1 [], .forallE 4 2 2 0,
     .bvar 0, .bvar 1, .forallE 7 0 0 0, .lam 7 0 4 0,
     .forallE 8 4 5 0, .forallE 7 0 8 0, .lam 8 4 4 0, .lam 7 0 10 0]
    [.defnDecl 5 [] 6 7 0 0 1,
     .thmDecl 6 [] 9 11,
     .inductDecl [] 0 0 [(1, 1, [(2, 2), (3, 3)])]]

theorem v2All5BothNat_decode :
    sfDecodeFilePure v2All5BothNatLksfBytes =
      some [v2IndObsIdPropDecl, v2IndObsIdPropThmDecl, v2IndObsNatDecl] := by
  t_kernel_rfl

theorem v2All5BothNat_dom :
    lkSfV2SingleFileStd3NoMDataAll5FusedDom (1024 * 1024) maxNativeArenaBytes
      #[v2All5BothNatLksfBytes] = true := by
  unfold lkSfV2SingleFileStd3NoMDataAll5FusedDom
  rw [show (#[v2All5BothNatLksfBytes] : NativeInputs)[0]? = some v2All5BothNatLksfBytes from rfl]
  dsimp only; rw [v2All5BothNat_decode]; t_kernel_rfl

end

private theorem fuse_ne_str1 (a b : String) (h : a.toUTF8.data.toList ≠ b.toUTF8.data.toList) :
    LkName.str .anonymous a.toUTF8.toList ≠ LkName.str .anonymous b.toUTF8.toList := by
  intro heq; injection heq with _ h2
  rw [byteArray_toList_eq_data_toList, byteArray_toList_eq_data_toList] at h2; exact h h2

private theorem fuse_ne_str1_str2 (a b c : String) :
    LkName.str .anonymous a.toUTF8.toList ≠
      LkName.str (LkName.str .anonymous b.toUTF8.toList) c.toUTF8.toList := by
  intro heq; injection heq with h1 _; cases h1

private theorem fuse_ne_str2_str1 (a b c : String) :
    LkName.str (LkName.str .anonymous a.toUTF8.toList) b.toUTF8.toList ≠
      LkName.str .anonymous c.toUTF8.toList := by
  intro heq; injection heq with h1 _; cases h1

private theorem fuse_nat_wf_empty : vNatDecl.WF Spec.VEnv.empty := by
  let natZeroCtor : VInductCtor :=
    { name := vNameNatZero, fields := [], fieldSorts := [], indices := [] }
  let natSuccCtor : VInductCtor :=
    { name := vNameNatSucc, fields := [.const vNameNat []],
      fieldSorts := [.succ .zero], indices := [] }
  have hRecTrue : vNatDecl.isRec = true := by
    simp [VInductDecl.isRec, VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst, vNatDecl]
  have hRf0 : vNatDecl.recFieldsOf natZeroCtor = [] := rfl
  have hRf1 : vNatDecl.recFieldsOf natSuccCtor = [(0, [], 0, [])] := by
    simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc,
      VInductDecl.indNames, VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
      VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
      VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.hasConst,
      VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, vNatDecl, natSuccCtor]
  have hNatSynth : vNatDecl.synthClosedBool = true := by
    have hNonRec : vNatDecl.isNonRecStruct = false := by
      simp [VInductDecl.isNonRecStruct, hRecTrue]
    have hUnit : vNatDecl.isUnitStruct = false := by
      simp [VInductDecl.isUnitStruct, hRecTrue]
    have hMinor : vNatDecl.minorTele =
        [vNatDecl.minorBase 0 natZeroCtor, (vNatDecl.minorBase 0 natSuccCtor).liftN 1 0] := rfl
    have hMinorBase0 : vNatDecl.minorBase 0 natZeroCtor =
        .app (.bvar 0) (.const vNameNatZero []) := rfl
    have hMinorBase1 : vNatDecl.minorBase 0 natSuccCtor =
        .forallE (.const vNameNat [])
          (.forallE (.app (.bvar 1) (.bvar 0))
            (.app (.bvar 2) (.app (.const vNameNatSucc []) (.bvar 1)))) := by
      unfold VInductDecl.minorBase; rw [hRf1]; rfl
    have hIota : vNatDecl.iotaDefEqs =
        [vNatDecl.mkIotaDefEq 0 0
          { name := vNameNat, indices := [], ctors := [natZeroCtor, natSuccCtor] } natZeroCtor,
         vNatDecl.mkIotaDefEq 0 1
          { name := vNameNat, indices := [], ctors := [natZeroCtor, natSuccCtor] } natSuccCtor] :=
      rfl
    unfold VInductDecl.synthClosedBool
    rw [VInductDecl.allDefEqs, hIota]
    simp only [VInductDecl.kDefEq?, VInductDecl.structEtaDefEq?, VInductDecl.projRedDefEqs,
      VInductDecl.unitEqDefEq?, hNonRec, hUnit, VInductDecl.recTypeExpr, VInductDecl.mkIotaDefEq,
      hMinor, hMinorBase0, hMinorBase1, hRf0, hRf1]
    decide
  refine
    { nonempty := by decide
    , level_wf := trivial
    , names_nodup := ?_
    , names_fresh := fun _ _ => rfl
    , params_wf := .nil
    , indices_wf := ?_
    , ctors_wf := ?_
    , largeElim_iff := ⟨fun _ => Or.inl (VLevel.isNotZero_succ _), fun _ => rfl⟩
    , isK_iff := ⟨(fun h => by cases h), (fun h => by have := h.1 (fun _ => 0); cases this)⟩
    , synth_closed := VInductDecl.synthClosed_of_bool hNatSynth }
  · simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    refine ⟨⟨VName.mkStr1_ne_mkStr2 "Nat" "Nat" "zero",
      VName.mkStr1_ne_mkStr2 "Nat" "Nat" "succ",
      VName.mkStr1_ne_mkStr2 "Nat" "Nat" "rec"⟩,
      ⟨VName.mkStr2_ne_of_snd_ne (by decide), VName.mkStr2_ne_of_snd_ne (by decide)⟩,
      VName.mkStr2_ne_of_snd_ne (by decide)⟩
  · intro it hit; simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit; exact .nil
  · intro it hit c hc; simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨.nil, (fun _ h => nomatch h), .nil⟩
    · have hNatTy : (vNatDecl.addIndTypes Spec.VEnv.empty).HasType 0 []
          (.const vNameNat []) (.sort (.succ .zero)) := by
        simpa [VEnv.HasType, VExpr.instL, VLevel.inst] using
          Spec.VEnv.IsDefEq.constDF (env := vNatDecl.addIndTypes Spec.VEnv.empty) (U := 0) (Γ := [])
            (ls1 := []) (ls2 := [])
            (by simp [VInductDecl.addIndTypes, vNatDecl, VEnv.addConstRaw,
              VInductDecl.indTypeExpr, VExpr.foralls] :
              (vNatDecl.addIndTypes Spec.VEnv.empty).constants vNameNat =
                some ⟨0, .sort (.succ .zero)⟩)
            rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      have hpos : vNatDecl.IsPosField 0 (.const vNameNat []) := by
        right
        simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
          VInductDecl.parseValidIndApp, VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc,
          VInductDecl.indLvls, VLevel.params, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
          VInductDecl.numParams, VExpr.bvars, vNatDecl]
      exact ⟨.cons trivial (Or.inl (fun _ => Nat.le_refl _)) hNatTy hpos .nil,
        (fun _ h => nomatch h), .nil⟩

private theorem fuse_nat_respectsStdHooks : RespectsStdHooks (.induct vNatDecl) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro hm; simp only [declDeclaredNames, VInductDecl.allDeclaredNames, vNatDecl,
      List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm;
     rcases hm with h | h | h | h)
  · exact absurd h.symm (VName.mkStr1_ne_of_ne (by decide))
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "zero" "Eq")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "succ" "Eq")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "rec" "Eq")
  · exact absurd h.symm (VName.mkStr1_ne_of_ne (by decide))
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "zero" "Iff")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "succ" "Iff")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "rec" "Iff")
  · exact absurd h.symm (VName.mkStr1_ne_of_ne (by decide))
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "zero" "Nonempty")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "succ" "Nonempty")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "rec" "Nonempty")
  · exact absurd h.symm (VName.mkStr1_ne_of_ne (by decide))
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "zero" "Quot")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "succ" "Quot")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "rec" "Quot")
  · exact absurd h.symm (VName.mkStr1_ne_mkStr2 "Nat" "Quot" "mk")
  · exact absurd h.symm (VName.mkStr2_ne_of_fst_ne (by decide))
  · exact absurd h.symm (VName.mkStr2_ne_of_fst_ne (by decide))
  · exact absurd h.symm (VName.mkStr2_ne_of_fst_ne (by decide))
  · exact absurd h.symm (VName.mkStr1_ne_of_ne (by decide))
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "zero" "False")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "succ" "False")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Nat" "rec" "False")

public section

/-- Constructive `0`-hyp **`SfBytesSoundDeclContainsCastB8 v2All5BothNatLksfBytes`** witness on
`[idProp, idPropThm, Nat]` (proving `WFStd3CastB`, `TrEnvCastB`, `EnvFreshAligned`, consistency
`¬ ∃ t, HasTypeCastB ... False`, and `LkEnvContainsDecl ∧ VEnvContainsDecl` on ALL THREE
declarations, WITH real `tcOkVal3` budgets!). -/
theorem v2All5BothNat_sound_constructive :
    SfBytesSoundDeclContainsCastB8 v2All5BothNatLksfBytes := by
  refine ⟨[v2IndObsIdPropDecl, v2IndObsIdPropThmDecl, v2IndObsNatDecl], v2All5BothNat_decode, ?_⟩
  have hTr0 : TrEnvCastB (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} := trEnvCastB_empty rfl (fun _ _ h => h)
  have hAl0 : EnvFreshAligned ({} : LkEnv) Spec.VEnv.empty := envFreshAligned_empty
  have hRef0 : LkEnvDataReflectsLkEnv LkHeapMap.empty LkDecodeEnvData.empty {} :=
    fun _ _ ⟨_, hs, _⟩ => nomatch hs
  have hGate1 : LkDeclStd3GateOk LkHeapMap.empty LkDecodeEnvData.empty v2IndObsIdPropDecl :=
    ⟨rfl, ⟨fuse_ne_str1 "idProp" "Quot" (by decide), fuse_ne_str1_str2 "idProp" "Quot" "mk",
      fuse_ne_str1_str2 "idProp" "Quot" "lift", fuse_ne_str1_str2 "idProp" "Quot" "ind"⟩,
     ⟨fuse_ne_str1 "idProp" "Eq" (by decide), fuse_ne_str1 "idProp" "Iff" (by decide),
      fuse_ne_str1 "idProp" "Nonempty" (by decide), fuse_ne_str1 "idProp" "False" (by decide)⟩⟩
  have hPol1 : Std3DeclPolicy Spec.VEnv.empty {} v2IndObsIdPropDecl :=
    lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook hGate1 hRef0 (fun _ _ h => by cases h)
  let ty1' : VExpr := .forallE (.sort .zero) (.sort .zero)
  let val1' : VExpr := .lam (.sort .zero) (.bvar 0)
  let nm1 := lkNameToVName v2IndObsIdPropVal.toConstantVal.name
  let env1 := (Spec.VEnv.empty.addConstRaw nm1 ⟨0, ty1'⟩).addDefEq
    ⟨0, .const nm1 (VLevel.params 0), val1', ty1'⟩
  have hStep1 := ad_addDeclCastB_defn8 (budSub := VBudget.empty) (bud := VBudget.empty)
    (env := Spec.VEnv.empty) (oc := fun _ _ _ _ _ _ => False) (nm := nm1) (uv := 0) (ty' := ty1')
    (val' := val1') (okVal := tcOkVal3) hTr0.wf_cast.sub_le rfl (hPol1.2 ty1' val1')
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ ⟨⟨trivial, trivial⟩, ⟨trivial, Nat.zero_lt_one⟩⟩
    rfl rfl (fun _ _ _ => .lamDF (u := .succ .zero) (by simp [VLevel.eval])
      (.sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval])) (.bvar .zero))
  have hoc1Eq : (fun I np ni nf nrecs curIdx =>
      (fun _ _ _ _ _ _ => False) I np ni nf nrecs curIdx ∨
      DeclOneCtorField (.defn nm1 0 ty1' val1') I np ni nf nrecs curIdx) =
      (fun _ _ _ _ _ _ => False) := by funext _ _ _ _ _ _; simp [DeclOneCtorField]
  have hwf1 : WFStd3CastB (fun k => k ≤ 8) (budDefn8Sub VBudget.empty nm1 0 ty1' val1' tcOkVal3)
      (budDefn8 VBudget.empty nm1 0 ty1' val1' tcOkVal3) env1 (fun _ _ _ _ _ _ => False) := by
    exact hoc1Eq ▸ WFStd3CastB.decl hTr0.wf_cast hStep1
  have hle1 := hStep1.le
  let lke1 : LkEnv :=
    { ({} : LkEnv) with constants := [(v2IndObsIdPropVal.toConstantVal.name,
        .defnInfo v2IndObsIdPropVal)] }
  have hAdd1 : ({} : LkEnv).addConst (.defnInfo v2IndObsIdPropVal) = some lke1 := rfl
  have hTr1 := trEnvCastB_addConst_cic hTr0 hwf1 hle1 hAdd1 List.nodup_nil
    (.forallE (.sort rfl) (.sort rfl))
    (by simp only [env1, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, LkConstInfo.name,
      LkConstInfo.toConstantVal]; rw [ite_eq_left rfl]; rfl)
    (fun dv0 hci _ => by
      injection hci with hEq; subst hEq; exact ⟨val1', .lam (.sort rfl) (.bvar rfl), Or.inr rfl⟩)
  have hAl1 : EnvFreshAligned lke1 env1 := envFreshAligned_addDefn hAl0 hAdd1
  have hNe12 : v2IndObsIdPropVal.toConstantVal.name ≠ v2IndObsIdPropThmVal.toConstantVal.name :=
    fuse_ne_str1 "idProp" "idPropThm" (by decide)
  have hFresh2Lk : lke1.find? v2IndObsIdPropThmVal.toConstantVal.name = none := by
    simp [lke1, LkEnv.find?, beq_iff_eq, hNe12]
  have hFresh2V := hAl1 _ hFresh2Lk
  have hRef1 : LkEnvDataReflectsLkEnv LkHeapMap.empty LkDecodeEnvData.empty lke1 :=
    fun _ _ ⟨_, hs, _⟩ => nomatch hs
  have hGate2 : LkDeclStd3GateOk LkHeapMap.empty LkDecodeEnvData.empty v2IndObsIdPropThmDecl :=
    ⟨⟨fuse_ne_str1 "idPropThm" "Quot" (by decide), fuse_ne_str1_str2 "idPropThm" "Quot" "mk",
      fuse_ne_str1_str2 "idPropThm" "Quot" "lift", fuse_ne_str1_str2 "idPropThm" "Quot" "ind"⟩,
     ⟨fuse_ne_str1 "idPropThm" "Eq" (by decide), fuse_ne_str1 "idPropThm" "Iff" (by decide),
      fuse_ne_str1 "idPropThm" "Nonempty" (by decide), fuse_ne_str1 "idPropThm" "False"
        (by decide)⟩⟩
  have hPol2 : Std3DeclPolicy env1 lke1 v2IndObsIdPropThmDecl :=
    lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook hGate2 hRef1 (fun _ _ h => by cases h)
  let ty2' : VExpr := .forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))
  let val2' : VExpr := .lam (.sort .zero) (.lam (.bvar 0) (.bvar 0))
  let nm2 := lkNameToVName v2IndObsIdPropThmVal.toConstantVal.name
  let bS1 := budDefn8Sub VBudget.empty nm1 0 ty1' val1' tcOkVal3
  let b1 := budDefn8 VBudget.empty nm1 0 ty1' val1' tcOkVal3
  let env2 := env1.addConstRaw nm2 ⟨0, ty2'⟩
  have hStep2 : AddDeclCastB (fun k => k ≤ 8) bS1 b1 env1 (fun _ _ _ _ _ _ => False)
      (.thm nm2 0 ty2' val2') (budThm8 bS1 nm2 tcOkVal3) (budThm8 b1 nm2 tcOkVal3) env2 :=
    .thm hFresh2V (hPol2 ty2' val2')
      ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ⟨trivial, ⟨Nat.zero_lt_one, Nat.one_lt_two⟩⟩⟩
      ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ⟨trivial, ⟨Nat.zero_lt_one, Nat.zero_lt_two⟩⟩⟩ rfl rfl
      (by funext c us; simp only [budThm8]; split
          · rfl
          · exact congrFun (congrFun hwf1.sub_le.1 c) us) hwf1.sub_le.2
      (fun c us hne hok => by dsimp only [budThm8] at hok; rwa [ite_eq_right hne] at hok)
      (fun _ _ h => h) (fun _ _ h => h)
      (fun _ _ _ =>
        .lamDF (u := .succ .zero) (by simp [VLevel.eval])
          (.sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval]))
          (.lamDF (u := .zero) (by simp [VLevel.eval]) (.bvar .zero) (.bvar .zero)))
  have hoc2Eq : (fun I np ni nf nrecs curIdx =>
      (fun _ _ _ _ _ _ => False) I np ni nf nrecs curIdx ∨
      DeclOneCtorField (.thm nm2 0 ty2' val2') I np ni nf nrecs curIdx) =
      (fun _ _ _ _ _ _ => False) := by funext _ _ _ _ _ _; simp [DeclOneCtorField]
  have hwf2 : WFStd3CastB (fun k => k ≤ 8) (budThm8 bS1 nm2 tcOkVal3) (budThm8 b1 nm2 tcOkVal3)
      env2 (fun _ _ _ _ _ _ => False) := hoc2Eq ▸ WFStd3CastB.decl hwf1 hStep2
  have hle2 := hStep2.le
  let lke2 : LkEnv :=
    { lke1 with constants := (v2IndObsIdPropThmVal.toConstantVal.name,
        .thmInfo v2IndObsIdPropThmVal) :: lke1.constants }
  have hAdd2 : lke1.addConst (.thmInfo v2IndObsIdPropThmVal) = some lke2 := by
    simp [LkEnv.addConst, LkEnv.contains, LkConstInfo.name, LkConstInfo.toConstantVal, hFresh2Lk,
      lke2]
  have hTr2 := trEnvCastB_addConst_cic hTr1 hwf2 hle2 hAdd2 List.nodup_nil
    (.forallE (.sort rfl) (.forallE (.bvar rfl) (.bvar rfl)))
    (by simp only [env2, Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal]
        rw [ite_eq_left rfl]; rfl)
    (fun _ hc => by cases hc)
  have hAl2 : EnvFreshAligned lke2 env2 := envFreshAligned_addConstRaw hAl1 hAdd2
  -- Now add `Nat : Type` (`vNatDecl`) on top of `(lke2, env2)`!
  have hNatWf0 : vNatDecl.WF Spec.VEnv.empty := fuse_nat_wf_empty
  have hNatFresh2 : ∀ n ∈ vNatDecl.allDeclaredNames, env2.constants n = none := by
    intro n hn
    have hNe1 : n ≠ nm1 := fun h => by
      subst h; simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with h | h | h | h
      · exact absurd h (VName.mkStr1_ne_of_ne (by decide))
      · exact absurd h (VName.mkStr1_ne_mkStr2 "idProp" "Nat" "zero")
      · exact absurd h (VName.mkStr1_ne_mkStr2 "idProp" "Nat" "succ")
      · exact absurd h (VName.mkStr1_ne_mkStr2 "idProp" "Nat" "rec")
    have hNe2 : n ≠ nm2 := fun h => by
      subst h; simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with h | h | h | h
      · exact absurd h (VName.mkStr1_ne_of_ne (by decide))
      · exact absurd h (VName.mkStr1_ne_mkStr2 "idPropThm" "Nat" "zero")
      · exact absurd h (VName.mkStr1_ne_mkStr2 "idPropThm" "Nat" "succ")
      · exact absurd h (VName.mkStr1_ne_mkStr2 "idPropThm" "Nat" "rec")
    simp [env2, env1, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty, hNe1, hNe2]
  have hLe02 : Spec.VEnv.empty.LE env2 := Spec.VEnv.le_trans hle1 hle2
  have hLeInd02 : (vNatDecl.addIndTypes Spec.VEnv.empty).LE (vNatDecl.addIndTypes env2) := by
    refine ⟨fun c ci hc => ?_, fun df hd => hLe02.2 df hd⟩
    simp only [VInductDecl.addIndTypes, vNatDecl, List.foldl, VEnv.addConstRaw] at hc ⊢
    by_cases hcn : c = vNameNat
    · rw [ite_eq_left hcn] at hc ⊢; exact hc
    · rw [ite_eq_right hcn] at hc ⊢; cases hc
  have hNatWf2 : vNatDecl.WF env2 :=
    { nonempty := hNatWf0.nonempty
    , level_wf := hNatWf0.level_wf
    , names_nodup := hNatWf0.names_nodup
    , names_fresh := hNatFresh2
    , params_wf := .nil
    , indices_wf := fun it hit => by
        simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
        subst hit; exact .nil
    , ctors_wf := fun it hit c hc => by
        obtain ⟨hf, h1, h2⟩ := hNatWf0.ctors_wf it hit c hc
        have hLiftF : ∀ {fi Γ fs ss},
            VCtorFieldsWF vNatDecl (vNatDecl.addIndTypes Spec.VEnv.empty) fi Γ fs ss →
            VCtorFieldsWF vNatDecl (vNatDecl.addIndTypes env2) fi Γ fs ss := by
          intro fi Γ fs ss h; induction h with
          | nil => exact .nil
          | cons ha hb ht hp _ ih => exact .cons ha hb (ht.mono_env hLeInd02) hp ih
        have hLiftI : ∀ {P F Γ prev args Js},
            VIndexArgsWF (vNatDecl.addIndTypes Spec.VEnv.empty) 0 P F Γ prev args Js →
            VIndexArgsWF (vNatDecl.addIndTypes env2) 0 P F Γ prev args Js := by
          intro P F Γ prev args Js h; induction h with
          | nil => exact .nil
          | cons ht _ ih => exact .cons (ht.mono_env hLeInd02) ih
        exact ⟨hLiftF hf, h1, hLiftI h2⟩
    , largeElim_iff := hNatWf0.largeElim_iff
    , isK_iff := hNatWf0.isK_iff
    , synth_closed := hNatWf0.synth_closed }
  let bS2 := budThm8 bS1 nm2 tcOkVal3
  let b2 := budThm8 b1 nm2 tcOkVal3
  have hNatWfb2 : InductWFB (fun k => k ≤ 8) bS2 env2 vNatDecl (fun _ => True) := by
    refine ⟨hNatWf2, fun us _ _ => ⟨by dsimp [vNatDecl, VLevel.eval]; decide, .nil, ?_, ?_⟩⟩
    · intro it hit; simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
      subst hit; exact .nil
    · intro it hit c hc; simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
      subst hit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨.nil, .nil⟩
      · have hNatTyB : HasTypeB (fun k => k ≤ 8)
            (addIndTypesBudget bS2 vNatDecl (fun _ => True))
            (vNatDecl.addIndTypes env2) 0 (fun i => us.getD i 0) []
            (.const vNameNat []) (.sort (.succ .zero)) := by
          simpa [HasTypeB, VExpr.instL, VLevel.inst] using
            IsDefEqB.constDF (InBound := fun k => k ≤ 8)
              (bud := addIndTypesBudget bS2 vNatDecl (fun _ => True))
              (env := vNatDecl.addIndTypes env2) (U := 0) (v := fun i => us.getD i 0)
              (Γ := []) (ls1 := []) (ls2 := [])
              (by simp [VInductDecl.addIndTypes, vNatDecl, VEnv.addConstRaw,
                VInductDecl.indTypeExpr, VExpr.foralls] :
                (vNatDecl.addIndTypes env2).constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
              rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
              (by simp [addIndTypesBudget, VInductDecl.indNames, vNatDecl])
        have hpos : vNatDecl.IsPosField 0 (.const vNameNat []) := by
          right
          simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
            VInductDecl.parseValidIndApp, VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc,
            VInductDecl.indLvls, VLevel.params, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
            VInductDecl.numParams, VExpr.bvars, vNatDecl]
        exact ⟨.cons trivial (Or.inl fun _ => Nat.le_refl _) (by dsimp [VLevel.eval]; decide)
          hNatTyB hpos .nil, .nil⟩
  have hStep3 : AddDeclCastB (fun k => k ≤ 8) bS2 b2 env2 (fun _ _ _ _ _ _ => False)
      (.induct vNatDecl) (addInductBudget (InBound := fun k => k ≤ 8) bS2 vNatDecl (fun _ => True))
      (addInductBudget (InBound := fun k => k ≤ 8) b2 vNatDecl (fun _ => True))
      (vNatDecl.addInduct env2) := .induct hNatWfb2 fuse_nat_respectsStdHooks
  have hwf3 := WFStd3CastB.decl hwf2 hStep3; have hle3 := hStep3.le
  let natNm := v2IndObsNatIt.name
  let zeroNm := LkName.str natNm "zero".toUTF8.toList
  let succNm := LkName.str natNm "succ".toUTF8.toList
  let recNm := LkName.str natNm "rec".toUTF8.toList
  let natC : LkExpr := .const natNm []
  let succTy : LkExpr := .forallE (lkStrName1 "n") natC natC .default
  let iv : LkInductiveVal :=
    ⟨⟨natNm, [], .sort (.succ .zero)⟩, 0, 0, [natNm], [zeroNm, succNm], 0, true, false, false,
      false, false, false, true, false⟩
  let cvZ : LkConstructorVal := ⟨⟨zeroNm, [], natC⟩, natNm, 0, 0, 0, false⟩
  let cvS : LkConstructorVal := ⟨⟨succNm, [], succTy⟩, natNm, 1, 0, 1, false⟩
  let mNm := lkStrName1 "motive"; let zNm := lkStrName1 "zero"; let sNm := lkStrName1 "succ"
  let tNm := lkStrName1 "t"; let nNm := lkStrName1 "n"; let uNm := lkStrName1 "u"
  let recTy : LkExpr :=
    .forallE mNm (.forallE tNm natC (.sort (.param uNm)) .default)
      (.forallE zNm (.app (.bvar 0) (.const zeroNm []))
        (.forallE sNm (.forallE nNm natC
            (.forallE (lkStrName1 "ih") (.app (.bvar 2) (.bvar 0))
              (.app (.bvar 3) (.app (.const succNm []) (.bvar 1))) .default) .default)
          (.forallE tNm natC (.app (.bvar 3) (.bvar 0)) .default) .default) .default) .default
  let rv : LkRecursorVal := ⟨⟨recNm, [uNm], recTy⟩, [natNm], 0, 0, 1, 2, [], false, false⟩
  let lke3 : LkEnv :=
    { lke2 with constants := (recNm, .recInfo rv) :: (succNm, .ctorInfo cvS) ::
        (zeroNm, .ctorInfo cvZ) :: (natNm, .inductInfo iv) :: lke2.constants }
  have hVNeRN : vNameNat.mkRec ≠ vNameNat := VName.mkStr2_ne_mkStr1 "Nat" "rec" "Nat"
  have hVNeRZ : vNameNat.mkRec ≠ vNameNatZero := VName.mkStr2_ne_of_snd_ne (by decide)
  have hVNeRS : vNameNat.mkRec ≠ vNameNatSucc := VName.mkStr2_ne_of_snd_ne (by decide)
  have hVNeSN : vNameNatSucc ≠ vNameNat := VName.mkStr2_ne_mkStr1 "Nat" "succ" "Nat"
  have hVNeSZ : vNameNatSucc ≠ vNameNatZero := VName.mkStr2_ne_of_snd_ne (by decide)
  have hVNeZN : vNameNatZero ≠ vNameNat := VName.mkStr2_ne_mkStr1 "Nat" "zero" "Nat"
  have hConstN : (vNatDecl.addInduct env2).constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := by
    simp [VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs, VInductDecl.addRecs.go,
      VInductDecl.addCtors, VInductDecl.addIndTypes, vNatDecl, VEnv.addConstRaw,
      VInductDecl.indTypeExpr, VExpr.foralls, hVNeRN.symm, hVNeSN.symm, hVNeZN.symm]
  have hConstZ : (vNatDecl.addInduct env2).constants vNameNatZero = some ⟨0, .const vNameNat []⟩ :=
    by
    simp only [VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vNatDecl,
      VEnv.addConstRaw, List.foldl, hVNeRZ.symm, hVNeSZ.symm, ↓reduceIte]; rfl
  have hConstS : (vNatDecl.addInduct env2).constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ := by
    simp only [VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vNatDecl,
      VEnv.addConstRaw, List.foldl, hVNeRS.symm, ↓reduceIte]; rfl
  have hConstR : (vNatDecl.addInduct env2).constants vNameNat.mkRec =
      some ⟨1, .forallE (.forallE (.const vNameNat []) (.sort (.param 0)))
        (.forallE (.app (.bvar 0) (.const vNameNatZero []))
          (.forallE (.forallE (.const vNameNat [])
              (.forallE (.app (.bvar 2) (.bvar 0))
                (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
            (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0)))))⟩ := by
    simp only [VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vNatDecl,
      VEnv.addConstRaw, List.foldl, ↓reduceIte]
    have hRf1 : vNatDecl.recFieldsOf
        { name := vNameNatSucc, fields := [.const vNameNat []],
          fieldSorts := [.succ .zero], indices := [] } = [(0, [], 0, [])] := by
      simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc,
        VInductDecl.indNames, VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
        VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
        VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.hasConst,
        VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, vNatDecl]
    have hMinorBase1 : vNatDecl.minorBase 0
        { name := vNameNatSucc, fields := [.const vNameNat []],
          fieldSorts := [.succ .zero], indices := [] } =
        .forallE (.const vNameNat [])
          (.forallE (.app (.bvar 1) (.bvar 0))
            (.app (.bvar 2) (.app (.const vNameNatSucc []) (.bvar 1)))) := by
      unfold VInductDecl.minorBase; rw [hRf1]; rfl
    have hRecEq : vNatDecl.recTypeExpr 0
        { name := vNameNat, indices := [],
          ctors := [{ name := vNameNatZero, fields := [], fieldSorts := [], indices := [] },
            { name := vNameNatSucc, fields := [.const vNameNat []],
              fieldSorts := [.succ .zero], indices := [] }] } =
        .forallE (.forallE (.const vNameNat []) (.sort (.param 0)))
          (.forallE (.app (.bvar 0) (.const vNameNatZero []))
            (.forallE (.forallE (.const vNameNat [])
                (.forallE (.app (.bvar 2) (.bvar 0))
                  (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
              (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0))))) := by
      have hM : vNatDecl.minorTele =
          [.app (.bvar 0) (.const vNameNatZero []),
           (vNatDecl.minorBase 0
             { name := vNameNatSucc, fields := [.const vNameNat []],
               fieldSorts := [.succ .zero], indices := [] }).liftN 1 0] := rfl
      unfold VInductDecl.recTypeExpr; rw [hM, hMinorBase1]; rfl
    dsimp only [vNatDecl] at hRecEq; rw [hRecEq]; rfl
  have hTr3 : TrEnvCastB (fun k => k ≤ 8)
      (addInductBudget (InBound := fun k => k ≤ 8) bS2 vNatDecl (fun _ => True))
      (addInductBudget (InBound := fun k => k ≤ 8) b2 vNatDecl (fun _ => True))
      (vNatDecl.addInduct env2)
      (fun I np ni nf nrecs curIdx =>
        (fun _ _ _ _ _ _ => False) I np ni nf nrecs curIdx ∨
        DeclOneCtorField (.induct vNatDecl) I np ni nf nrecs curIdx) lke3 := by
    refine ⟨hwf3, ?_, (fun h => by cases h), ?_⟩
    · intro nm ci hfind
      simp only [lke3, LkEnv.find?, List.find?_cons] at hfind
      split at hfind
      · rename_i hEq; rw [beq_iff_eq] at hEq; subst hEq; cases hfind
        refine ⟨_, hConstR, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, rfl, ?_⟩
        exact .forallE (.forallE (.const rfl) (.sort (by
            simp [lkLevelToVLevel, lkLookupParamIdx, LkConstInfo.toConstantVal, rv])))
          (.forallE (.app (.bvar rfl) (.const rfl))
            (.forallE (.forallE (.const rfl)
                (.forallE (.app (.bvar rfl) (.bvar rfl))
                  (.app (.bvar rfl) (.app (.const rfl) (.bvar rfl)))))
              (.forallE (.const rfl) (.app (.bvar rfl) (.bvar rfl)))))
      split at hfind
      · rename_i _ hEq; rw [beq_iff_eq] at hEq; subst hEq; cases hfind
        exact ⟨_, hConstS, List.nodup_nil, rfl, .forallE (.const rfl) (.const rfl)⟩
      split at hfind
      · rename_i _ _ hEq; rw [beq_iff_eq] at hEq; subst hEq; cases hfind
        exact ⟨_, hConstZ, List.nodup_nil, rfl, .const rfl⟩
      split at hfind
      · rename_i _ _ _ hEq; rw [beq_iff_eq] at hEq; subst hEq; cases hfind
        exact ⟨_, hConstN, List.nodup_nil, rfl, .sort rfl⟩
      · simp only [lke2, lke1, List.find?_cons] at hfind
        split at hfind
        · rename_i hEq; rw [beq_iff_eq] at hEq; subst hEq; cases hfind
          have hc2 : env2.constants nm2 = some ⟨0, ty2'⟩ := by simp [env2, Spec.VEnv.addConstRaw]
          exact ⟨_, hle3.1 _ _ hc2, List.nodup_nil, rfl,
            .forallE (.sort rfl) (.forallE (.bvar rfl) (.bvar rfl))⟩
        split at hfind
        · rename_i _ hEq; rw [beq_iff_eq] at hEq; subst hEq; cases hfind
          have hc1 : env1.constants nm1 = some ⟨0, ty1'⟩ := by
            simp [env1, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw]
          exact ⟨_, hle3.1 _ _ (hle2.1 _ _ hc1), List.nodup_nil, rfl,
            .forallE (.sort rfl) (.sort rfl)⟩
        · simp at hfind
    · intro nm dv hfind
      dsimp only [LkEnv.findDefn?] at hfind
      split at hfind
      · rename_i dv' hEq; cases hfind
        simp only [lke3, lke2, lke1, LkEnv.find?, List.find?_cons] at hEq
        split at hEq; · cases hEq
        split at hEq; · cases hEq
        split at hEq; · cases hEq
        split at hEq; · cases hEq
        split at hEq; · cases hEq
        split at hEq
        · rename_i hnm; rw [beq_iff_eq] at hnm; subst hnm; cases hEq
          intro _
          have hc1 : env1.constants nm1 = some ⟨0, ty1'⟩ := by
            simp [env1, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw]
          exact ⟨⟨0, ty1'⟩, val1', hle3.1 _ _ (hle2.1 _ _ hc1), .lam (.sort rfl) (.bvar rfl),
            hle3.2 _ (hle2.2 _ (Or.inr rfl))⟩
        · simp at hEq
      · cases hfind
  have hAl3 : EnvFreshAligned lke3 (vNatDecl.addInduct env2) := by
    intro nm hnone
    simp only [lke3, LkEnv.find?, List.find?_cons] at hnone
    have h1 : nm ≠ recNm := fun h => by
      have hb : (recNm == nm) = true := beq_iff_eq.mpr h.symm; rw [hb] at hnone; cases hnone
    rw [beq_eq_false_iff_ne.mpr h1.symm] at hnone
    have h2 : nm ≠ succNm := fun h => by
      have hb : (succNm == nm) = true := beq_iff_eq.mpr h.symm; rw [hb] at hnone; cases hnone
    rw [beq_eq_false_iff_ne.mpr h2.symm] at hnone
    have h3 : nm ≠ zeroNm := fun h => by
      have hb : (zeroNm == nm) = true := beq_iff_eq.mpr h.symm; rw [hb] at hnone; cases hnone
    rw [beq_eq_false_iff_ne.mpr h3.symm] at hnone
    have h4 : nm ≠ natNm := fun h => by
      have hb : (natNm == nm) = true := beq_iff_eq.mpr h.symm; rw [hb] at hnone; cases hnone
    rw [beq_eq_false_iff_ne.mpr h4.symm] at hnone
    have hv1 : lkNameToVName nm ≠ vNameNat.mkRec := fun h => h1 (fuse_lkNameToVName_inj h)
    have hv2 : lkNameToVName nm ≠ vNameNatSucc := fun h => h2 (fuse_lkNameToVName_inj h)
    have hv3 : lkNameToVName nm ≠ vNameNatZero := fun h => h3 (fuse_lkNameToVName_inj h)
    have hv4 : lkNameToVName nm ≠ vNameNat := fun h => h4 (fuse_lkNameToVName_inj h)
    simp [VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs, VInductDecl.addRecs.go,
      VInductDecl.addCtors, VInductDecl.addIndTypes, vNatDecl, VEnv.addConstRaw,
      hv1, hv2, hv3, hv4, hAl2 nm hnone]
  have hCVNat3 : VEnvContainsDecl (vNatDecl.addInduct env2) v2IndObsNatDecl := by
    change VEnvContainsDecl (vNatDecl.addInduct env2) (.inductDecl [] 0 [v2IndObsNatIt] false)
    refine vEnvContainsDecl_induct_of_addInduct fun it hit => ?_
    rcases List.mem_singleton.mp hit with rfl
    refine ⟨⟨vNameNat, [], [⟨vNameNatZero, [], [], []⟩,
        ⟨vNameNatSucc, [.const vNameNat []], [.succ .zero], []⟩]⟩,
      List.mem_singleton_self _, rfl, fun c hc => ?_⟩
    simp only [v2IndObsNatIt, UnivV2IndObsFieldBridgeBase.v2ObsNatLkIt, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  have hC1 : LkEnvContainsDecl lke3 v2IndObsIdPropDecl := by
    intro nm hnm; simp only [v2IndObsIdPropDecl, lkDeclDeclaredNames, List.mem_singleton] at hnm
    subst hnm; refine ⟨.defnInfo v2IndObsIdPropVal, ?_⟩
    have e1 : (recNm == v2IndObsIdPropVal.toConstantVal.name) = false :=
      beq_eq_false_iff_ne.mpr (fuse_ne_str2_str1 "Nat" "rec" "idProp")
    have e2 : (succNm == v2IndObsIdPropVal.toConstantVal.name) = false :=
      beq_eq_false_iff_ne.mpr (fuse_ne_str2_str1 "Nat" "succ" "idProp")
    have e3 : (zeroNm == v2IndObsIdPropVal.toConstantVal.name) = false :=
      beq_eq_false_iff_ne.mpr (fuse_ne_str2_str1 "Nat" "zero" "idProp")
    have e4 : (natNm == v2IndObsIdPropVal.toConstantVal.name) = false :=
      beq_eq_false_iff_ne.mpr (fuse_ne_str1 "Nat" "idProp" (by decide))
    have e5 : (v2IndObsIdPropThmVal.toConstantVal.name ==
        v2IndObsIdPropVal.toConstantVal.name) = false := beq_eq_false_iff_ne.mpr hNe12.symm
    simp only [lke3, lke2, lke1, LkEnv.find?, List.find?_cons, e1, e2, e3, e4, e5,
      beq_self_eq_true]; rfl
  have hC2 : LkEnvContainsDecl lke3 v2IndObsIdPropThmDecl := by
    intro nm hnm; simp only [v2IndObsIdPropThmDecl, lkDeclDeclaredNames, List.mem_singleton] at hnm
    subst hnm; refine ⟨.thmInfo v2IndObsIdPropThmVal, ?_⟩
    have e1 : (recNm == v2IndObsIdPropThmVal.toConstantVal.name) = false :=
      beq_eq_false_iff_ne.mpr (fuse_ne_str2_str1 "Nat" "rec" "idPropThm")
    have e2 : (succNm == v2IndObsIdPropThmVal.toConstantVal.name) = false :=
      beq_eq_false_iff_ne.mpr (fuse_ne_str2_str1 "Nat" "succ" "idPropThm")
    have e3 : (zeroNm == v2IndObsIdPropThmVal.toConstantVal.name) = false :=
      beq_eq_false_iff_ne.mpr (fuse_ne_str2_str1 "Nat" "zero" "idPropThm")
    have e4 : (natNm == v2IndObsIdPropThmVal.toConstantVal.name) = false :=
      beq_eq_false_iff_ne.mpr (fuse_ne_str1 "Nat" "idPropThm" (by decide))
    simp only [lke3, lke2, LkEnv.find?, List.find?_cons, e1, e2, e3, e4, beq_self_eq_true]; rfl
  refine ⟨_, _, _, lke3, vNatDecl.addInduct env2, hwf3, hTr3, hAl3, Spec.VEnv.le_trans hLe02 hle3,
    fun hF => wfStd3CastB_consistent_bounded hwf3 hF, fun d hd => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact ⟨hC1, lkEnvContainsDecl_to_vEnv hTr3 hC1⟩
  · exact ⟨hC2, lkEnvContainsDecl_to_vEnv hTr3 hC2⟩
  · exact ⟨vEnvContainsDecl_to_lkEnv hAl3 hCVNat3, hCVNat3⟩

end

#assert_std3 v2All5Tc4FusePhase2Decl
#assert_std3 v2All5Tc4FuseStream
#assert_std3 lkSfV2SingleFileStd3NoMDataAll5FusedDom
#assert_std3 lkSfV2SingleFileStd3NoMDataAll5FusedDom_props
#assert_std3 v2All5Tc4FuseStream_of_all_nonInd
#assert_std3 v2All5Tc4FuseStream_of_all_indOnly
#assert_std3 lkSfV2SingleFileStd3NoMDataNoIndBound8Dom_sub_all5Fused
#assert_std3 lkSfV2SingleFileStd3NoMDataIndOnlyDom_sub_all5Fused
#assert_std3 isDefEqB_down_val
#assert_std3 v2ni_hasTypeCastB_sort_to_hasTypeB_any3
#assert_std3 v2ni_hasTypeCastB_to_hasTypeB_any3
#assert_std3 v2All5Tc4FuseMetaInv
#assert_std3 v2All5Tc4FuseMetaInv_empty
#assert_std3 v2All5Tc4FuseMetaInv_to_tcCastMeta
#assert_std3 v2All5Tc4FuseMetaInv_addThm
#assert_std3 v2All5Tc4FuseMetaInv_addDefn
#assert_std3 v2All5Tc4Fuse_addConst_fullCic_step
#assert_std3 v2All5Tc4Fuse_checkConstantVal_sound
#assert_std3 v2All5Tc4Fuse_checkValHasType_sound
#assert_std3 v2All5BothNatLksfBytes
#assert_std3 v2All5BothNat_decode
#assert_std3 v2All5BothNat_dom
#assert_std3 v2All5BothNat_sound_constructive

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5Tc4FuseWalk
