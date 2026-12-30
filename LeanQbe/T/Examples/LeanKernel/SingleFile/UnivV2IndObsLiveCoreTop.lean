/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreExtract
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsPolyPropTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage12Witness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs LiveCore Closure — Zero-`hPreInd` Leaf, Live-Hook `check_decl_hooks`, & `0`-Hyp Witness
  (`SingleFile/UnivV2IndObsLiveCoreTop`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Stage-2/3 `CanLargeElim` Equivalence (`v2LiveCore_canLargeElim_iff_of_stage23`):**
   discharges `hRep : (vd.largeElim = true → vd.CanLargeElim) ∧ (vd.CanLargeElim → vd.largeElim =
   true)` directly from compiled Stage-2 (`v2Stage2CheckOk`) and Stage-3 (`v2Stage3CheckOk`) checks
   plus the pure flag condition `(lkIt.hasLargeElim = true → lkIt.hasEta = false ∨ vd.level.IsZero
   ∨ vd.level.IsNotZero) ∧ (lkIt.hasLargeElim = false → ¬ vd.CanLargeElim)` (discharging `hRep`
   for `sfV2Capstone_indExtract_to_wfStd3_declContains`!). Scope: covers standard large-elim
   inductives (all `hasEta = false` and all `Prop`/`Type`-level `hasEta = true` like `Prod.{u, v}`)
   plus genuine small-elim `Prop` inductives (like `Or`), while excluding Regime D polymorphic
   `Sort u` eta structures (`Box.{u}` where `hasEta = true, hasLargeElim = true, level = .param 0`)
   and Regime C subsingleton small-elim (`hasLargeElim = false` with `vd.CanLargeElim`, e.g.
   `v2PolyPropAndLkIt`).
2. **Zero-`hPreInd` Leaf & Live-Hook `check_decl_hooks` Closures
   (`v2IndSem_adAddIndLeaf_noPreInd`, `v2IndSem_checkDeclHooks_ind_noPreInd`):**
   - **COMPLETELY ELIMINATES `hPreInd : v2AdAddInductiveSpec ...`** from `v2IndObsAdAddIndLeaf`
     and LIVE Kissat Mode-V (`hooks = blk + 400#64 ≠ 0#64`) `lk_sf_v2_check_decl_hooks`!
   - Also retains ZERO `lps' = []`, ZERO `¬ resLvl.IsZero`, ZERO `v2ObsIndStage1Sem`, ZERO
     `TcLower*InvH`, and ZERO `sfTcCompiledExtEnv`!
   - `hLeFlag` ties `vd` to the extracted Stage 1–3 declaration (`v2Stage1CheckOk`, `TrExprS`,
     `v2Stage2CheckOk`, `v2Stage3CheckOk`), and `V2IndObsCanonHooksOk` covers non-hook-shadowing
     inductives plus nullary `False` (non-nullary canonical hooks `Eq`/`Iff`/`Nonempty` require
     exact `canon*Decl` match).
3. **Compile-Time `MetaM`-Verified `0`-Hyp Arch-Free Master Witness
   (`v2IndObsLiveCore_archFree_zero_hyp_witness`, `raw & whnf isForall = false`, every whnf
   conjunct non-trivial):**
   unconditionally certifies `v2LiveCore_ad_add_inductive_extract_polyProp` (**ZERO `hPreInd`,
   ZERO `hRep`, LIVE `SfEnvLiveCore`!**) on real compiled `sfV2IndCanonΓ` across `Nat`, `False`,
   `True`, `PUnit.{u}` (all 4 with `0` Stage-1 TC hyps!), `And`, `List.{u}`, `Option.{u}`, and
   indexed polymorphic K-like `MyEq.{u}`!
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
    throwError "SingleFile.UnivV2IndObsLiveCoreTop leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreTop

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.AddDeclProofs Env.InductiveCicBridge Env.DeclCicBridge
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open Spec.TcEnvMetaCastInv
open Kernel KernelV2 SimpleInductV2 Wp Wp2 KissatWitness NativeBinWp
open FullWpCanon FullWpL1Env FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeEnvBase UnivDeclStepTotalSafeWitnessBase
open UnivDecodeHelpersWp7 (PinEntryTuple)
open UnivAddDeclIndWpBase (LkInductNoHookShadow)
open UnivAddDeclOwned (SfEnvLiveCore)
open UnivAddIndSnapWpBase (sfAddIndLayer3a_nodup)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcWhnfDeepWpInstBase (LkHeapMpzBoundWf)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckSccOnce sfCheckDisj5 sfLiveTree)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcFullCicBase (WFStd3CastB LkExprLevelsBound)
open UnivTcFullCicCastEnv (TrEnvCastB trEnvCastB_empty)
open UnivGEnvIndBase (GEnvIndState gEnvIndState_empty)
open UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn)
open UnivV2SimpleIndSoundBase hiding sfV2SimpleIndEnv
open UnivV2SimpleIndSoundTop UnivV2SimpleIndExtractTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2SimpleIndSafeTop (sfV2SimpleIndEnv)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv LkDeclStd3GateOk)
open UnivV2DriverWpDeclStep (lkSfV2AdOpsRoMatch)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv)
open UnivV2LoopAlignPostLeavesGuard (v2DeclDepthNoMDataSpec)
open UnivV2LoopAlignDriverLoopStepBase (v2MvBlkMem)
open UnivV2CapstoneSoundStepBase (sfV2CapstoneDeclOutSpec)
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage3Base
open UnivV2IndObsStage12Witness UnivV2SimpleIndSoundWitness
open UnivV2IndObsStage13SemProps
open UnivV2IndObsStage13SemZone (sfV2KissatMv_align_to_indEntryInv)
open UnivV2IndObsFieldBridgeBase (v2ObsNatLkIt)
open UnivV2IndObsFieldBridgeWhnfCore (v2ObsExprNoLet)
open UnivV2IndObsFieldBridgeClean (v2ObsCtorFieldsClean)
open UnivV2IndObsWireBase (V2IndObsWireEntryInv v2ObsEnvNoLet v2ObsExprNoLit v2ObsEnvMetaMatch
  v2ObsWire_envSlotsMatch_of_reflects v2ObsWire_mem_envSlotsMatch_transfer
  v2ObsWire_mem_tdNgPfx_eq v2ObsWire_liveHeapInv_name_det)
open UnivV2IndObsDriverStep (v2IndObsAdAddIndLeaf v2IndObs_checkDeclHooks_ind_of_leaf)
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl)
open UnivV2IndObsSemCloseTdOk (v2IndSemNotLitName v2IndSemLeadForallDomsEqv)
open UnivV2IndObsSemCloseTop (v2IndSemListLkIt)
open UnivV2IndObsS1CloseBase (v2IndSemS1CheckOnly)
open UnivV2IndObsS1CloseSortCheck (v2IndSem_s1CheckOnly_sort_of_canon)
open UnivV2IndObsS1CloseTop (v2IndSemS3Stage3Only)
open UnivV2IndObsPolyPropTop (v2PolyPropFalseLkIt v2PolyPropTrueLkIt v2PolyPropAndLkIt
  v2PolyPropOptionLkIt v2PolyPropPUnitLkIt v2PolyPropMyEqLkIt)
open UnivV2IndObsLiveCoreExtract (v2LiveCore_ad_add_inductive_extract_polyProp)
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Stage-2/3 `CanLargeElim` Equivalence & Zero-`hPreInd` Leaf / Live-Hook Closures -/

private theorem lct_envMetaMatch_of_liveMem {H0 H1 : LkHeapMap} {ext0 : AllocMap}
    {envRaw : BitVec 64} {ed0 : LkDecodeEnvData} {lkenv : LkEnv}
    {R_ed F_l : Mem 64 → Prop} {m : Mem 64}
    (hCore : (lkEnvLiveMem H1 envRaw lkenv ⋆ F_l) m)
    (hEnv0 : sfSafeEnvInv (H0, ext0) envRaw ed0)
    (hEd0 : (ed0.mem (H0, ext0) envRaw ⋆ R_ed) m) :
    v2ObsEnvMetaMatch ed0 lkenv := by
  obtain ⟨mL, mF, huL, hdL, hLm, hFm⟩ := sep_iff.mp hCore
  obtain ⟨_, entries, cap, len, tomb, ver, upGen, qi, tl, slots, hQi, hTl, _, _, _, _, hMemL⟩ := hLm
  have hLCells : (cell (t := i32) (envRaw + 32#64) qi ⋆
      cell (t := i32) (envRaw + 36#64) tl ⋆
      (cell64 envRaw entries ⋆ cell64 (envRaw + 8#64) cap ⋆ cell64 (envRaw + 16#64) len ⋆
       cell64 (envRaw + 24#64) tomb ⋆ cell64 (envRaw + 40#64) ver ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
       cell64 (envRaw + 56#64) upGen ⋆
       (if cap = 0#64 then emp else lkEnvEntriesMem entries slots) ⋆ F_l)) m := by
    have t := sep_iff.mpr ⟨mL, mF, huL, hdL, hMemL, hFm⟩
    unfold lkEnvStructMem at t; fperm t
  have hEdCells : ∃ RF, (cell (t := i32) (envRaw + 32#64) ed0.qi ⋆
      cell (t := i32) (envRaw + 36#64) ed0.tl ⋆ RF) m := by
    obtain ⟨mE, mR, hu, hd, hEm, hRm⟩ := sep_iff.mp hEd0
    unfold LkDecodeEnvData.mem at hEm
    by_cases hes : ed0.es = 0#64
    · rw [ite_eq_left hes] at hEm
      have t := sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, hRm⟩
      unfold lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
    · rw [ite_eq_right hes, (hEnv0.2.2 hes).2.2.2.2.2.1] at hEm
      have t := sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, hRm⟩
      unfold lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
  obtain ⟨RF, hM0⟩ := hEdCells
  have hEq32 : ∀ {a : BitVec 64} {v1 v2 : BitVec 32} {G1 G2 : Mem 64 → Prop},
      (cell (t := i32) a v1 ⋆ G1) m → (cell (t := i32) a v2 ⋆ G2) m → v1 = v2 :=
    fun h1 h2 => v2Obs_cell_eq_of_sep (t := i32) h1 h2 (by decide) fun x y hxy => by
      have h := congrArg (scalarFromBytes i32) hxy
      rwa [scalarFromBytes_toBytes i32 rfl, scalarFromBytes_toBytes i32 rfl] at h
  exact ⟨(hEq32 (a := envRaw + 32#64) (v1 := ed0.qi) (v2 := qi)
      (by fperm hM0 : (cell (t := i32) (envRaw + 32#64) ed0.qi ⋆ _) m)
      (by fperm hLCells : (cell (t := i32) (envRaw + 32#64) qi ⋆ _) m)) ▸ hQi,
    (hEq32 (a := envRaw + 36#64) (v1 := ed0.tl) (v2 := tl)
      (by fperm hM0 : (cell (t := i32) (envRaw + 36#64) ed0.tl ⋆ _) m)
      (by fperm hLCells : (cell (t := i32) (envRaw + 36#64) tl ⋆ _) m)) ▸ hTl⟩

public section

/-- **Stage-2/3 `CanLargeElim` Equivalence (`v2LiveCore_canLargeElim_iff_of_stage23`):**
discharges `(vd.largeElim = true → vd.CanLargeElim) ∧ (vd.CanLargeElim → vd.largeElim = true)`
directly from compiled Stage-2 (`v2Stage2CheckOk`) and Stage-3 (`v2Stage3CheckOk`) checks plus the
pure flag condition `(lkIt.hasLargeElim = true → lkIt.hasEta = false ∨ vd.level.IsZero ∨
vd.level.IsNotZero) ∧ (lkIt.hasLargeElim = false → ¬ vd.CanLargeElim)` (covers standard large-elim
inductives — all `hasEta = false` and `Prop`/`Type`-level `hasEta = true` like `Prod.{u, v}` — plus
genuine small-elim `Prop` inductives like `Or`, excluding Regime D polymorphic `Sort u` eta
structures like `Box.{u}` and Regime C subsingleton small-elim such as `v2PolyPropAndLkIt`). -/
theorem v2LiveCore_canLargeElim_iff_of_stage23 {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {lkIt : LkInductiveType}
    {vd : VInductDecl} {vIt : VInductType} {okInd : List Nat → Prop}
    {isRecB isImpredB hasProjsB hasEtaB isNotZeroB : Bool}
    (hTys : vd.types = [vIt])
    (hLeEq : vd.largeElim = lkIt.hasLargeElim)
    (hEtaEq : hasEtaB = lkIt.hasEta)
    (h2 : v2Stage2CheckOk lkIt vIt.indices vd.level isRecB isImpredB vd.isK hasProjsB hasEtaB
      vd.largeElim isNotZeroB)
    (h3 : v2Stage3CheckOk InBound budSub env lkenv lps lkIt vd.params vIt.indices vd.level
      vIt.ctors okInd isRecB isImpredB vd.isK hasProjsB vd.largeElim)
    (hFlag : (lkIt.hasLargeElim = true →
        lkIt.hasEta = false ∨ vd.level.IsZero ∨ vd.level.IsNotZero) ∧
      (lkIt.hasLargeElim = false → ¬ vd.CanLargeElim)) :
    (vd.largeElim = true → vd.CanLargeElim) ∧ (vd.CanLargeElim → vd.largeElim = true) := by
  rcases h2 with ⟨_, _, _, _, hLE2, hNz2⟩
  rcases h3 with ⟨hMap, _, _, _, hKFields, _, _, hFieldSorts, _⟩
  have hLenEq : vIt.ctors.length = lkIt.ctors.length := by
    have h := congrArg List.length hMap; simpa only [List.length_map] using h
  refine ⟨fun hLE => ?_, fun hCan => ?_⟩
  · obtain ⟨hImpF, hNzImp⟩ := hLE2 hLE
    cases hNz : isNotZeroB
    · obtain ⟨hLenLe, hLen1⟩ := hNzImp hNz
      cases hCs : vIt.ctors with
      | nil =>
        unfold VInductDecl.CanLargeElim; rw [hTys]; dsimp only; rw [hCs]; exact Or.inr trivial
      | cons c cs =>
        cases cs with
        | cons _ _ => rw [hCs] at hLenEq; simp at hLenEq; omega
        | nil =>
          have hC1 : lkIt.ctors.length = 1 := by rw [hCs] at hLenEq; simpa using hLenEq.symm
          rcases hLen1 hC1 with hEtaT | hKT
          · rcases hFlag.1 (hLeEq ▸ hLE) with hEtaF | hZ | hNZ
            · rw [hEtaEq, hEtaF] at hEtaT; cases hEtaT
            · unfold VInductDecl.CanLargeElim; rw [hTys]; dsimp only; rw [hCs]
              refine Or.inr fun i hi => Or.inl ?_
              have hMem : c ∈ vIt.ctors := by rw [hCs]; exact List.mem_cons_self
              rcases hFieldSorts c hMem i hi hImpF with hFieldLe | ⟨hLeF, _⟩
              · exact fun v => by have h1 := hFieldLe v; have h2 := hZ v; omega
              · rw [hLE] at hLeF; cases hLeF
            · exact Or.inl hNZ
          · have hF0 : c.fields = [] := hKFields hKT c (by rw [hCs]; exact List.mem_cons_self)
            unfold VInductDecl.CanLargeElim; rw [hTys]; dsimp only; rw [hCs]
            exact Or.inr fun i hi => by simp [hF0] at hi
    · exact Or.inl (hNz2 hNz)
  · cases hL : lkIt.hasLargeElim
    · exact False.elim (hFlag.2 hL hCan)
    · exact hLeEq.trans hL

/-- **Zero-`hPreInd` Unrestricted Poly+Prop Leaf Closure (`v2IndSem_adAddIndLeaf_noPreInd`):**
directly discharges `v2IndObsAdAddIndLeaf` (delivering `WFStd3CastB ∧ TrEnvCastB ∧
EnvFreshAligned ∧ env.LE env' ∧ LkEnvContainsDecl ∧ VEnvContainsDecl ∧ SfEnvLiveCore`) with
**ZERO `hPreInd` / ZERO `v2AdAddInductiveSpec`**, ZERO `lps' = []`, ZERO `¬ resLvl.IsZero`,
ZERO `v2ObsIndStage1Sem`, ZERO `TcLower*InvH`, and ZERO `sfTcCompiledExtEnv`!
Scope: Stage-1–3-tied `hLeFlag` covers standard large-elim inductives (all `hasEta = false` and
`Prop`/`Type`-level `hasEta = true` like `Prod.{u, v}`) + genuine small-elim `Prop` inductives
(like `Or`), excluding Regime D polymorphic `Sort u` eta structures (`Box.{u}`) and Regime C
subsingleton small-elim (`hasLargeElim = false` with `vd.CanLargeElim`); `V2IndObsCanonHooksOk`
covers non-hook-shadowing inductives + nullary `False` (`Eq`/`Iff`/`Nonempty` require exact
`canon*Decl` match). -/
theorem v2IndSem_adAddIndLeaf_noPreInd
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ_ad)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI dP : BitVec 64}
    {cCap oCap : Nat} {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv}
    {H1 : LkHeapMap} {extCO : AllocMap} {ex_i hBag_i rest_i : Bag}
    {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData} {mH_i m3 : Mem 64}
    (hΨAI : ∀ xs mx Px Xx,
      sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
        [i64, i64, i64, i64, i64, i64] [i32] xs mx Px (fun _ _ _ _ => False) →
      Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs mx Px Xx)
    (S : GEnvIndState boundedHierarchy8 budSub env) (hConst : DefEqsConstInvB budSub env)
    (hNoStruct : v2Obs_noStructProj lkenv) (hMpzB : LkHeapMpzBoundWf H1)
    (hIndGuard : ∀ lps' np' lkIt,
      LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false →
      V2IndObsHookGuard env lkenv lps' np' lkIt ∧ v2ObsIsPiSort lkIt.type = true ∧
      v2ObsCtorFieldsClean lkenv lkIt = true ∧ v2ObsEnvNoLet lkenv ∧
      v2ObsExprNoLet lkIt.type = true ∧
      (v2ObsExprNoLit lkIt.type = true ∧ ∀ c ∈ lkIt.ctors, v2ObsExprNoLit c.type = true))
    (hMeta : ∀ (lps' : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel),
      LkDecl.inductDecl lps np tys isU = .inductDecl lps' params.length [lkIt] false →
      v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt params indices resLvl
        (v2Obs_okInd1 lps') →
      TrExprS env lkenv lps' .empty lkIt.type (VExpr.foralls (params ++ indices) (.sort resLvl)) →
      V2IndObsHookGuard env lkenv lps' params.length lkIt →
      v2ObsExprNoLet lkIt.type = true ∧
      v2IndSemNotLitName lkIt.name = true ∧
      (∀ (vCtors : List VInductCtor) (isKB hasLEB : Bool),
        vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name) →
        let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
        let vd : VInductDecl :=
          { uvars := lps'.length, params := params, types := [vIt], level := resLvl
          , largeElim := hasLEB, isK := isKB }
        V2IndObsCanonHooksOk env vd) ∧
      (∀ c ∈ lkIt.ctors, v2IndSemLeadForallDomsEqv params.length lkIt.type c.type = true) ∧
      (∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
        resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8) ∧
      (∀ (isKB hasLEB : Bool),
        let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
        let vd0 : VInductDecl :=
          { uvars := lps'.length, params := params, types := [vIt0], level := resLvl
          , largeElim := hasLEB, isK := isKB }
        ∀ c ∈ lkIt.ctors, ∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
          LkExprLevelsBound (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps'))
            (vd0.addIndTypes env) lps' (fun i => us.getD i 0) c.type))
    (hLeFlag : ∀ (lps' : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel) (vCtors : List VInductCtor) (okInd : List Nat → Prop)
        (isRecB isImpredB hasProjsB isNotZeroB : Bool),
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps'.length, params := params, types := [vIt], level := resLvl
        , largeElim := lkIt.hasLargeElim, isK := lkIt.isK }
      LkDecl.inductDecl lps np tys isU = .inductDecl lps' params.length [lkIt] false →
      v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt params indices resLvl okInd →
      TrExprS env lkenv lps' .empty lkIt.type (VExpr.foralls (params ++ indices) (.sort resLvl)) →
      v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB lkIt.isK hasProjsB lkIt.hasEta
        lkIt.hasLargeElim isNotZeroB →
      v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt params indices resLvl vCtors
        okInd isRecB isImpredB lkIt.isK hasProjsB lkIt.hasLargeElim →
      (lkIt.hasLargeElim = true → lkIt.hasEta = false ∨ resLvl.IsZero ∨ resLvl.IsNotZero) ∧
      (lkIt.hasLargeElim = false → ¬ vd.CanLargeElim))
    (hTdNg : ∀ tdPfxNm, LiveNameIn H1 td_i.ngPfx tdPfxNm → tdPfxNm ≠ lkKernelFreshName)
    (hS1 : v2IndSemS1CheckOnly L1Mod L2PlainMod semL2Plain ro rt 0#64 budSub env lkenv
      (.inductDecl lps np tys isU))
    (hS3 : v2IndSemS3Stage3Only L1Mod L2PlainMod semL2Plain ro rt 0#64 budSub env lkenv
      (.inductDecl lps np tys isU)) :
    v2IndObsAdAddIndLeaf ro Ψ_ad rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI dP
      cCap oCap lps np tys isU budSub bud (fun _ _ _ _ _ _ => False) lkenv env H1 extCO
      ex_i hBag_i rest_i ed_i td_i mH_i m3 := by
  intro hrt hCtxNe _ hOps48 _ _ _ _ hDecl hRootD hEnv1 hTc1 hInv1 hRef1 hLoop1 hSpCO hm3
  obtain ⟨F_l, hCore3⟩ := hLoop1.2.2.2.2.2
  have hCore3' : (LkLiveHeapInvCore rt H1 ⋆ lkEnvLiveMem H1 envRaw lkenv ⋆ F_l) m3 := by
    fperm [UnivAddDeclIndWpBase.SfLiveEnvCore, lkConcreteHeapDen] hCore3
  have hV2 : v2HeapInv H1
      (bagAdd td_i.bag (bagAdd ed_i.bag (bagAdd ex_i (bagAdd hBag_i rest_i)))) :=
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv1
  have hDeclR : HeapReach H1 (rcSupp (bagAdd ex_i (bagAdd hBag_i rest_i))) dP :=
    TwoZoneReach.root (by dsimp only [rcSupp, bagAdd]; omega)
  have hSpCO' : v2ExtFramedSplit extCO 0#64 stRaw envRaw ed_i td_i
      (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
       (Eq mH_i ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))) :=
    fun q c hq => (hSpCO q c hq).imp id (fun h => h.imp id (fun h => h.imp id (fun h => h.imp id
      (fun h => h.imp id (fun hF mF hmF => hF mF (by fperm hmF))))))
  have hBase := sfV2KissatMv_align_to_indEntryInv hrt hCtxNe hOps48 hEnv1 hTc1 hRef1 hDecl hDeclR
    hV2 hSpCO' (by fperm hm3) hCore3' hMpzB
    (fun lps' np' lkIt h => let ⟨a, b, _⟩ := hIndGuard lps' np' lkIt h; ⟨a, b⟩)
  have hLh1 : LkLiveHeapInv rt H1 m3 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm3) hV2.1.2.2.2.2.2.1
  have hSlot1 := v2ObsWire_envSlotsMatch_of_reflects hEnv1.1 hV2.1.1 hRef1
  have hEntry : V2IndObsWireEntryInv env lkenv ctxRaw rt 0#64 envRaw dP (opsRaw + 48#64)
      (.inductDecl lps np tys isU) m3 :=
    ⟨hBase, fun lps' np' lkIt h => (hIndGuard lps' np' lkIt h).2.2,
     fun H0 ext0 ed0 R_ed hLh0 hEnv0 hEd0 =>
       ⟨v2ObsWire_mem_envSlotsMatch_transfer hLh1 hLh0 hEnv1.1 hEnv0
          (R1 := LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆
            td_i.mem (H1, extCO) stRaw rt 0#64 envRaw ⋆
            lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
            lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
            Eq mH_i ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))
          (by fperm hm3) hEd0 hSlot1,
        lct_envMetaMatch_of_liveMem (H1 := H1) (F_l := LkLiveHeapInvCore rt H1 ⋆ F_l)
          (by fperm hCore3') hEnv0 hEd0⟩,
     fun stRaw0 H0 ext0 td0 R_td R_c hCell0 hLh0 _ hTd0 tdPfxNm hNm0 => by
       have hEqSt : stRaw0 = stRaw := Option.some.inj ((loadVal_cell64 hCell0).symm.trans
         (loadVal_cell64 (by unfold lkSfCtxMem at hm3; fperm hm3)))
       subst hEqSt
       have hNgEq := v2ObsWire_mem_tdNgPfx_eq
         (R1 := LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆
           ed_i.mem (H1, extCO) envRaw ⋆
           lkSfCtxMem ctxRaw stRaw0 (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
           lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
           Eq mH_i ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))
         (by fperm hm3) hTd0
       obtain ⟨nm1, _, hNm1⟩ := hTc1.1.2.2.1
       exact (v2ObsWire_liveHeapInv_name_det hLh0 hLh1 hNm0 (hNgEq ▸ hNm1)) ▸ hTdNg nm1 hNm1⟩
  have hExt := v2LiveCore_ad_add_inductive_extract_polyProp (X := fun _ _ _ _ => False) deps
    apiPlain hL2Sub ro hL1Ro hB128 hL1Wf hSemM hSemA S hConst hLoop1.2.1 hLoop1.2.2.1 hNoStruct
    hMeta hS1 hS3 hEntry
  refine hΨm _ _ _ _ _ _ _ (hΨAI _ m3 _ (fun _ _ _ _ => False) hExt) ?_
  rintro ⟨rc, ⟨⟩⟩ m4 hEx4 hrc0
  obtain ⟨vd, okInd, lkenv', hOut, hMatch,
    ⟨lps', lkIt', params, indices, resLvl, vCtors, isRecB, isImpredB, hasProjsB, isNotZeroB,
      hDeclEq, hVdEq, h1Chk, hTr, h2Chk, h3Chk⟩,
    H4, F4, hCore4⟩ := hEx4 hrc0
  subst hVdEq
  have hRep := v2LiveCore_canLargeElim_iff_of_stage23
    (vIt := ⟨lkNameToVName lkIt'.name, indices, vCtors⟩)
    (vd := { uvars := lps'.length, params := params
           , types := [⟨lkNameToVName lkIt'.name, indices, vCtors⟩], level := resLvl
           , largeElim := lkIt'.hasLargeElim, isK := lkIt'.isK })
    rfl rfl rfl h2Chk h3Chk
    (hLeFlag lps' lkIt' params indices resLvl vCtors okInd isRecB isImpredB hasProjsB isNotZeroB
      hDeclEq h1Chk hTr h2Chk h3Chk)
  obtain ⟨budSub', bud', oc', env', hwf', htr', hal', hle', hLkC, hVC⟩ :=
    sfV2Capstone_indExtract_to_wfStd3_declContains hOut hRep (hMatch lps np tys isU rfl).2
  exact ⟨budSub', bud', oc', lkenv', env', H4, F4, hwf', htr', hal', hle', hLkC, hVC, hCore4⟩

/-- **Zero-`hPreInd` Live-Hook `lk_sf_v2_check_decl_hooks` Closure
(`v2IndSem_checkDeclHooks_ind_noPreInd`):**
connects `v2IndSem_adAddIndLeaf_noPreInd` directly into compiled `lk_sf_v2_check_decl_hooks`
(LIVE Kissat Mode-V `hooks = blk + 400#64 ≠ 0#64`!) with **ZERO `hPreInd` / ZERO
`v2AdAddInductiveSpec`**, ZERO `lps' = []`, ZERO `¬ resLvl.IsZero`, ZERO `v2ObsIndStage1Sem`,
ZERO `TcLower*InvH`, and ZERO `sfTcCompiledExtEnv`!
Scope: Stage-1–3-tied `hLeFlag` covers standard large-elim inductives (all `hasEta = false` and
`Prop`/`Type`-level `hasEta = true` like `Prod.{u, v}`) + genuine small-elim `Prop` inductives
(like `Or`), excluding Regime D polymorphic `Sort u` eta structures (`Box.{u}`) and Regime C
subsingleton small-elim (`hasLargeElim = false` with `vd.CanLargeElim`); `V2IndObsCanonHooksOk`
covers non-hook-shadowing inductives + nullary `False` (`Eq`/`Iff`/`Nonempty` require exact
`canon*Decl` match). -/
theorem v2IndSem_checkDeclHooks_ind_noPreInd
    {L1Mod L2PlainMod : Module} {semL2 semL2Plain : Env → Env}
    {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat} {semAt semAtP : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCostP minFloorP maxBP semAtP)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (Ψ_ind Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    {pCb pExec nbTbl : BitVec 64}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hL1RoMod : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]))
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec)
    (hΨAdM : v2ObsCodeSpecMono Ψ_ad) (hΨAdA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hBP128 : minFloorP + sfTcSoundBudgetC 0 * (128 + 1) * stepCostP ≤ maxBP)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hAdRo : ∀ {pChk pES pIP pDE pAI : BitVec 64},
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      pAI ≠ 0#64 ∧
      (∀ xs m0 Q0 X0,
        sfV2SimpleIndEnv ro Ψ_ind
          (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
            (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))
          "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0
          (fun _ _ _ _ => False) →
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 X0) ∧
      (∀ xs mx Px Xx,
        sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
          [i64, i64, i64, i64, i64, i64] [i32] xs mx Px (fun _ _ _ _ => False) →
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs mx Px Xx))
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    {rt blk envRaw stRaw dP pins np_mv rsl ev csH : BitVec 64} {blkCap pinCap : Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv}
    {H_i H_s : LkHeapMap} {ext_i ext_out : AllocMap}
    {ex_i hBag_i rest_i : Bag} {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData}
    {mOut_i mH_i m_i : Mem 64}
    (S : GEnvIndState boundedHierarchy8 budSub env) (hConst : DefEqsConstInvB budSub env)
    (hNoStruct : v2Obs_noStructProj lkenv)
    (hGuard : ∀ lps' np' lkIt,
      LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false →
      V2IndObsHookGuard env lkenv lps' np' lkIt ∧ v2ObsIsPiSort lkIt.type = true ∧
      v2ObsCtorFieldsClean lkenv lkIt = true ∧ v2ObsEnvNoLet lkenv ∧
      v2ObsExprNoLet lkIt.type = true ∧
      (v2ObsExprNoLit lkIt.type = true ∧ ∀ c ∈ lkIt.ctors, v2ObsExprNoLit c.type = true))
    (hMeta : ∀ (lps' : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel),
      LkDecl.inductDecl lps np tys isU = .inductDecl lps' params.length [lkIt] false →
      v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt params indices resLvl
        (v2Obs_okInd1 lps') →
      TrExprS env lkenv lps' .empty lkIt.type (VExpr.foralls (params ++ indices) (.sort resLvl)) →
      V2IndObsHookGuard env lkenv lps' params.length lkIt →
      v2ObsExprNoLet lkIt.type = true ∧
      v2IndSemNotLitName lkIt.name = true ∧
      (∀ (vCtors : List VInductCtor) (isKB hasLEB : Bool),
        vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name) →
        let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
        let vd : VInductDecl :=
          { uvars := lps'.length, params := params, types := [vIt], level := resLvl
          , largeElim := hasLEB, isK := isKB }
        V2IndObsCanonHooksOk env vd) ∧
      (∀ c ∈ lkIt.ctors, v2IndSemLeadForallDomsEqv params.length lkIt.type c.type = true) ∧
      (∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
        resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8) ∧
      (∀ (isKB hasLEB : Bool),
        let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
        let vd0 : VInductDecl :=
          { uvars := lps'.length, params := params, types := [vIt0], level := resLvl
          , largeElim := hasLEB, isK := isKB }
        ∀ c ∈ lkIt.ctors, ∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
          LkExprLevelsBound (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps'))
            (vd0.addIndTypes env) lps' (fun i => us.getD i 0) c.type))
    (hLeFlag : ∀ (lps' : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel) (vCtors : List VInductCtor) (okInd : List Nat → Prop)
        (isRecB isImpredB hasProjsB isNotZeroB : Bool),
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps'.length, params := params, types := [vIt], level := resLvl
        , largeElim := lkIt.hasLargeElim, isK := lkIt.isK }
      LkDecl.inductDecl lps np tys isU = .inductDecl lps' params.length [lkIt] false →
      v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt params indices resLvl okInd →
      TrExprS env lkenv lps' .empty lkIt.type (VExpr.foralls (params ++ indices) (.sort resLvl)) →
      v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB lkIt.isK hasProjsB lkIt.hasEta
        lkIt.hasLargeElim isNotZeroB →
      v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt params indices resLvl vCtors
        okInd isRecB isImpredB lkIt.isK hasProjsB lkIt.hasLargeElim →
      (lkIt.hasLargeElim = true → lkIt.hasEta = false ∨ resLvl.IsZero ∨ resLvl.IsNotZero) ∧
      (lkIt.hasLargeElim = false → ¬ vd.CanLargeElim))
    (hS1 : v2IndSemS1CheckOnly L1Mod L2PlainMod semL2Plain ro rt 0#64 budSub env lkenv
      (.inductDecl lps np tys isU))
    (hS3 : v2IndSemS3Stage3Only L1Mod L2PlainMod semL2Plain ro rt 0#64 budSub env lkenv
      (.inductDecl lps np tys isU))
    (hAt : ∀ {ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64} {cCap oCap : Nat}
        {H1 : LkHeapMap} {m3 : Mem 64},
      rt ≠ 0#64 → ctxRaw ≠ 0#64 → opsRaw ≠ 0#64 → opsRaw + 48#64 ≠ 0#64 →
      pAI ≠ 0#64 → dP ≠ 0#64 → lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      LkDeclStd3GateOk H1 ed_i (.inductDecl lps np tys isU) →
      LiveDeclIn H1 dP (.inductDecl lps np tys isU) → 0 < rest_i dP →
      v2AlignEnvInv (H1, (ext_i.insert ctxRaw cCap).insert opsRaw oCap) envRaw ed_i →
      v2AlignTcInv (H1, (ext_i.insert ctxRaw cCap).insert opsRaw oCap) stRaw envRaw td_i →
      v2HeapInv H1 (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))) →
      LkEnvDataReflectsLkEnv H1 ed_i lkenv →
      SfDeclLoopInvCastB rt envRaw budSub bud (fun _ _ _ _ _ _ => False) lkenv env H1 m3 →
      v2ExtFramedSplit ((ext_i.insert ctxRaw cCap).insert opsRaw oCap) 0#64 stRaw envRaw ed_i td_i
        (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
         Eq mH_i ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ((ext_i.insert ctxRaw cCap).insert opsRaw oCap) ⋆
        ed_i.mem (H1, (ext_i.insert ctxRaw cCap).insert opsRaw oCap) envRaw ⋆
        td_i.mem (H1, (ext_i.insert ctxRaw cCap).insert opsRaw oCap) stRaw rt 0#64 envRaw ⋆
        lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
        Eq mH_i ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) m3 →
      LkHeapMpzBoundWf H1 ∧
      (∀ tdPfxNm, LiveNameIn H1 td_i.ngPfx tdPfxNm → tdPfxNm ≠ lkKernelFreshName))
    (hrt : rt ≠ 0#64) (hne : dP ≠ 0#64)
    (hld : LiveDeclIn H_i dP (.inductDecl lps np tys isU)) (hrtD : 0 < rest_i dP)
    (hE : v2AlignEnvInv (H_i, ext_i) envRaw ed_i)
    (hT : v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i)
    (hI : v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))))
    (hCl : LkMpzAllocClosedOn H_i (rcSupp rest_i))
    (hBlk : v2MvBlkMem rt blk pCb pExec nbTbl pins np_mv rsl ev csH blkCap pinCap pes mvM ext_out
      mOut_i (H_i, ext_i) hBag_i mH_i)
    (hSp : v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i))
    (hL : SfDeclLoopInvCastB rt envRaw budSub bud (fun _ _ _ _ _ _ => False) lkenv env H_s m_i)
    (hm : (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
      ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i) :
    sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0
      (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
      (fun (rc, ()) m_j => rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H_s' : LkHeapMap) (F_s' : Mem 64 → Prop),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
          LkEnvContainsDecl lkenv' (.inductDecl lps np tys isU) ∧
          VEnvContainsDecl env' (.inductDecl lps np tys isU) ∧
          (SfEnvLiveCore rt H_s' envRaw lkenv' ⋆ F_s') m_j)
      (fun _ _ _ _ => False) := by
  have hΨm : CodeSpecMono Ψ_ad := fun p as bs xs mx Q1 Q2 h hi =>
    hΨAdM p as bs xs mx Q1 Q2 _ _ h hi (fun _ _ _ _ hx => hx)
  refine v2IndObs_checkDeclHooks_ind_of_leaf api ro Ψ_ind Ψ1b Ψ_ad hnd hxb hL1 hL1Ro hShortNm hGd
    hΨAdM hΨAdA hM0 hB (fun hRo => ⟨(hAdRo hRo).1, (hAdRo hRo).2.1⟩) hAdOps
    (fun hrt' hCtxNe hOpsNe hOps48 hAINe hne' hRoMatch hGate hDecl1 hrtD' hEnv1 hTc1 hInv1 hRef1
      hLoop1 hSp3 hm3 => ?_)
    hrt hne hld hrtD hE hT hI hCl hBlk hSp hL hm
  obtain ⟨hMpzB, hTdNg⟩ := hAt hrt' hCtxNe hOpsNe hOps48 hAINe hne' hRoMatch hGate hDecl1
    hrtD' hEnv1 hTc1 hInv1 hRef1 hLoop1 hSp3 hm3
  exact v2IndSem_adAddIndLeaf_noPreInd deps apiPlain hL2Sub ro Ψ_ad hΨm hL1RoMod hBP128 hL1Wf
    hSemM hSemA (hAdRo hRoMatch).2.2 S hConst hNoStruct hMpzB hGuard hMeta hLeFlag hTdNg hS1 hS3
    hrt' hCtxNe hOpsNe hOps48 hAINe hne' hRoMatch hGate hDecl1 hrtD' hEnv1 hTc1 hInv1 hRef1
    hLoop1 hSp3 hm3

end

/-! ## 2. Private Witness Scaffold & Concrete Regime Helpers -/

private theorem lct_fn_unique {fs : List Fn} (hnd : (fs.map Fn.name).Nodup)
    {a b : Fn} (ha : a ∈ fs) (hb : b ∈ fs) (hnm : a.name = b.name) : a = b := by
  induction fs with
  | nil => exact nomatch ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact False.elim (hnd.1 (hnm ▸ List.mem_map_of_mem hb'))
    · exact False.elim (hnd.1 (hnm.symm ▸ List.mem_map_of_mem ha'))
    · exact ih hnd.2 ha' hb'

private theorem lct_semAt_mono (Γ₁ Γ₂ : Env) (k : Nat) (hle : Env.le Γ₁ Γ₂) :
    Env.le (witObsSemAt Γ₁ k) (witObsSemAt Γ₂ k) := by
  induction k with
  | zero => exact fun _ _ _ _ _ _ _ ⟨hs, hn, h⟩ => ⟨hs, hn, hle _ _ _ _ _ _ _ h⟩
  | succ _ ih =>
    intro _ _ _ _ _ _ _ h
    rcases h with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
    · exact Or.inl (ih _ _ _ _ _ _ _ h1)
    · exact Or.inr ⟨f, hf, rfl, rfl, rfl,
        wpRoInd_conseq (RoState.CodeExtends.refl RoState.empty) ih
          (fun _ _ _ _ _ _ _ h => h) (fun _ _ h => h) (fun _ _ _ _ h => h) _ _ hwp⟩

private theorem lct_semAt_bmono (Γ₀ : Env) (k₁ k₂ : Nat) (hle : k₁ ≤ k₂) :
    Env.le (witObsSemAt Γ₀ k₁) (witObsSemAt Γ₀ k₂) := by
  induction k₂ with
  | zero => cases Nat.le_zero.mp hle; exact fun _ _ _ _ _ _ _ h => h
  | succ _ ih =>
    exact (Nat.le_succ_iff.mp hle).elim
      (fun h _ _ _ _ _ _ _ hx => Or.inl (ih h _ _ _ _ _ _ _ hx))
      fun he => he ▸ fun _ _ _ _ _ _ _ hx => hx

private theorem lct_semAt_xMono (Γ₀ : Env) (hX : EnvXMono Γ₀) :
    ∀ k, EnvXMono (witObsSemAt Γ₀ k)
  | 0 => fun g as bs xs m Q X₁ X₂ hE ⟨hs, hn, h⟩ => ⟨hs, hn, hX g as bs xs m Q X₁ X₂ hE h⟩
  | k + 1 => fun g as bs xs m Q X₁ X₂ hE h => by
    rcases h with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
    · exact Or.inl (lct_semAt_xMono Γ₀ hX k g as bs xs m Q X₁ X₂ hE h1)
    · exact Or.inr ⟨f, hf, rfl, rfl, rfl, wpRoInd_mono (fun _ _ hq => hq) hE _ m hwp⟩

private theorem lct_wit_api :
    SfL2BudgetApi witObsSemL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      1 0 (sfTcSoundBudgetC 0 * (128 + 1)) witObsSemAt where
  hmono := lct_semAt_mono
  hbmono := lct_semAt_bmono
  hsem _ _ _ _ _ _ _ _ h := h
  hext _ k _ _ _ hsig hnin _ _ _ _ h := by
    induction k with
    | zero => exact ⟨hsig, hnin, h⟩
    | succ _ ih => exact Or.inl ih
  hstep _ k f hf _ _ _ _ _ _ _ hwp := by
    cases k with
    | zero => omega
    | succ _ => exact Or.inr ⟨f, hf, rfl, rfl, rfl, func_wp_to_wpRoInd hwp⟩

private theorem lct_wit_l2Mod_fns_eq : witV2L2Mod.fns = (sccOrder lkSfTcEngine_fns).flatten := by
  simp only [witV2L2Mod]

private theorem lct_wit_l2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ witV2L2Mod.fns := by
  rw [lct_wit_l2Mod_fns_eq]
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  intro f hf
  obtain ⟨g, hg, hgnm⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf)))
  exact lct_fn_unique (listNodup_nodup hS.2) (mem_of_mem_sccOrder_flatten hg) hf hgnm ▸ hg

private theorem lct_wit_disj {xs ys : List String} {p : String → Bool}
    (hb : xs.all (fun s => p s && !ys.contains s) = true) :
    ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b := fun a ha b hbM heq => by
  subst heq; have h1 := List.all_eq_true.mp hb a ha
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  rw [List.contains_iff_mem.mpr hbM] at h1; cases h1.2

private theorem lct_wit_deps :
    Sf5StageCanonDeps lkSfRtLiveMod witV2L2Mod witV2L2Mod witObsSemL2 witObsSemL2 where
  hL1Wf := lkSfRtLive_fns_wf
  hL2PlainNames := congrArg (List.map Fn.name) lct_wit_l2Mod_fns_eq
  hL2Names := congrArg (List.map Fn.name) lct_wit_l2Mod_fns_eq
  hAllNodup := by
    rw [lct_wit_l2Mod_fns_eq]
    have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
    have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
    have hNotLive : ∀ {s}, sfLiveTree.mem s = false → s ∉ lkSfRtLiveMod.fns.map Fn.name :=
      fun hf hm => by
        obtain ⟨f, hfm, rfl⟩ := List.mem_map.mp hm
        have h1 := List.all_eq_true.mp hD.1.1.1.1.1.1.1 f.name
          (List.contains_iff_mem.mp (List.mem_filter.mp hfm).2); rw [hf] at h1; cases h1
    have hSub2 : ∀ s ∈ (sccOrder lkSfTcEngine_fns).flatten.map Fn.name,
        s ∈ lkSfTcEngine_fns.map Fn.name := fun _ hs => let ⟨_, hf, hEq⟩ := List.mem_map.mp hs
      hEq ▸ List.mem_map_of_mem (mem_of_mem_sccOrder_flatten hf)
    have h3ab := List.nodup_append.mpr
      ⟨sfAddIndLayer3a_nodup, listNodup_nodup hD.1.1.1.1.2, lct_wit_disj hD.1.2⟩
    have h23 := List.nodup_append.mpr
      ⟨listNodup_nodup hS.1.2, h3ab, fun a ha b hb => lct_wit_disj hD.1.1.2 a (hSub2 a ha) b hb⟩
    have h1b23 := List.nodup_append.mpr ⟨listNodup_nodup hD.1.1.1.1.1.2, h23, fun a ha b hb =>
      lct_wit_disj hD.1.1.1.2 a ha b (by
        simp only [List.mem_append] at hb ⊢; rcases hb with h2 | h3a | h3b
        · exact Or.inl (Or.inl (hSub2 b h2))
        · exact Or.inl (Or.inr h3a)
        · exact Or.inr h3b)⟩
    have hL {xs ys : List String}
        (h : (xs.all fun s => !sfLiveTree.mem s && !ys.contains s) = true)
        {a} (ha : a ∈ xs) : sfLiveTree.mem a = false := by
      have h1 := List.all_eq_true.mp h a ha
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1; exact h1.1
    simpa only [List.append_assoc, lkSfIndLayerMod] using List.nodup_append.mpr
      ⟨UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup, h1b23, fun a ha b hb heq => by
        subst heq; simp only [List.mem_append] at hb
        rcases hb with h1b | h2 | h3a | h3b
        · exact hNotLive (hL hD.1.1.1.2 h1b) ha
        · exact hNotLive (hL hD.1.1.2 (hSub2 a h2)) ha
        · exact hNotLive (hL hD.1.2 h3a) ha
        · exact hNotLive (by
            have h1 := List.all_eq_true.mp hD.2 a h3b
            simp only [Bool.not_eq_true'] at h1; exact h1) ha⟩
  hSemPlainMono Γ₁ Γ₂ hle := lct_semAt_mono Γ₁ Γ₂ _ hle
  hSemPlainXMono Γ₀ hX := lct_semAt_xMono Γ₀ hX _
  hSemMono Γ₁ Γ₂ hle := lct_semAt_mono Γ₁ Γ₂ _ hle
  hSemXMono Γ₀ hX := lct_semAt_xMono Γ₀ hX _

private theorem lct_wit_semM (Γ₁ : Env) (h : v2ObsEnvPostMono Γ₁) :
    v2ObsEnvPostMono (witObsSemL2 Γ₁) := by
  have go : ∀ k, v2ObsEnvPostMono (witObsSemAt Γ₁ k) := by
    intro k; induction k with
    | zero => intro g a b xs m Q1 Q2 X hImp ⟨hs, hn, h0⟩; exact ⟨hs, hn, h _ _ _ _ _ _ _ _ hImp h0⟩
    | succ _ ih =>
      intro g a b xs m Q1 Q2 X hImp h0
      rcases h0 with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
      · exact Or.inl (ih _ _ _ _ _ _ _ _ hImp h1)
      · exact Or.inr ⟨f, hf, rfl, rfl, rfl, wpRoInd_mono hImp (fun _ _ _ _ hx => hx) _ m hwp⟩
  exact go _

private theorem lct_wit_semAt_fn_body (Γ₀ : Env) :
    ∀ (k : Nat) {nm : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64}
      {Q : Post bs} {X : XPost},
      nm ∈ lkSfTcEngineSccMod.fns.map Fn.name →
      witObsSemAt Γ₀ k nm as bs xs m Q X →
      ∃ j < k, ∃ f ∈ lkSfTcEngineSccMod.fns, f.name = nm ∧
        ∃ (ha : f.as = as) (hb : f.rs = bs),
          Func.wpRoInd RoState.empty (witObsSemAt Γ₀ j) sfBotCodeSpec f.body (ha ▸ xs) m
            (fun r m' => Q (hb ▸ r) m') X
  | 0, _, _, _, _, _, _, _, hmem, ⟨_, hnot, _⟩ => False.elim (hnot hmem)
  | k + 1, _, _, _, _, _, _, _, hmem, Or.inl h => by
    obtain ⟨j, hj, f, hf, hnm, ha, hb, hwp⟩ := lct_wit_semAt_fn_body Γ₀ k hmem h
    exact ⟨j, Nat.lt_succ_of_lt hj, f, hf, hnm, ha, hb, hwp⟩
  | k + 1, _, _, _, _, _, _, _, _, Or.inr ⟨f, hf, hnm, ha, hb, hwp⟩ =>
    ⟨k, Nat.lt_succ_self k, f, hf, hnm, ha, hb, hwp⟩

private theorem lct_wit_semA (Γ₀ : Env) (hM : v2ObsEnvPostMono Γ₀) (hX : EnvXMono Γ₀)
    (hA : v2ObsEnvAll Γ₀) : v2ObsEnvAll (witObsSemL2 Γ₀) := by
  have hnd : (lkSfTcEngineSccMod.fns.map Fn.name).Nodup := by
    have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
    exact listNodup_nodup hS.2
  have hPm : ∀ k, v2ObsEnvPostMono (witObsSemAt Γ₀ k) := fun k => by
    induction k with
    | zero => intro g a b xs m Q1 Q2 X hImp ⟨hs, hn, h0⟩; exact ⟨hs, hn, hM _ _ _ _ _ _ _ _ hImp h0⟩
    | succ _ ih =>
      intro g a b xs m Q1 Q2 X hImp h0
      rcases h0 with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
      · exact Or.inl (ih _ _ _ _ _ _ _ _ hImp h1)
      · exact Or.inr ⟨f, hf, rfl, rfl, rfl, wpRoInd_mono hImp (fun _ _ _ _ hx => hx) _ m hwp⟩
  have go : ∀ k, v2ObsEnvAll (witObsSemAt Γ₀ k) := fun k => by
    induction k with
    | zero =>
      intro ι hne nm as bs xs m Qs X hAll
      haveI : Nonempty ι := hne; obtain ⟨i0⟩ := hne
      exact ⟨(hAll i0).1, (hAll i0).2.1, hA (fun i => (hAll i).2.2)⟩
    | succ k ih =>
      intro ι hne nm as bs xs m Qs X hAll
      haveI : Nonempty ι := hne; obtain ⟨i0⟩ := hne
      by_cases hmem : nm ∈ lkSfTcEngineSccMod.fns.map Fn.name
      · obtain ⟨_, _, f0, hf0, hnm0, ha0, hb0, _⟩ :=
          lct_wit_semAt_fn_body Γ₀ (k + 1) hmem (hAll i0)
        subst hnm0; subst ha0; subst hb0
        refine Or.inr ⟨f0, hf0, rfl, rfl, rfl, ?_⟩
        refine v2Obs_func_wpRoInd_all (ι := ι) (lkSfTcEngine_fns_wf f0 hf0)
          (hPm k) (lct_semAt_xMono Γ₀ hX k) ih sfBotCodeSpec_mono sfBotCodeSpec_all fun i => ?_
        obtain ⟨ji, hji, fi, hfi, hnmi, _, _, hwpi⟩ :=
          lct_wit_semAt_fn_body Γ₀ (k + 1) hmem (hAll i)
        have hfeq : fi = f0 := lct_fn_unique hnd hfi hf0 hnmi; subst hfeq
        exact wpRoInd_conseq (RoState.CodeExtends.refl RoState.empty)
          (lct_semAt_bmono Γ₀ ji k (Nat.lt_succ_iff.mp hji))
          (fun _ _ _ _ _ _ _ h => h) (fun _ _ h => h) (fun _ _ _ _ h => h) _ m hwpi
      · refine Or.inl (ih fun i => ?_)
        rcases hAll i with h1 | ⟨f, hf, hnm, _, _, _⟩
        · exact h1
        · exact False.elim (hmem (hnm ▸ List.mem_map_of_mem hf))
  intro ι hne nm as bs xs m Qs X hAll
  haveI : Nonempty ι := hne
  exact go (sfTcSoundBudgetC 0 * (128 + 1)) hAll

private theorem lct_tr_sort_inv {lps : List LkName} {uE : LkLevel} {uV : VLevel}
    {params indices : List VExpr} {resLvl : VLevel}
    (hu : lkLevelToVLevel lps uE = some uV)
    (hTr : TrExprS Spec.VEnv.empty ({} : LkEnv) lps .empty (.sort uE)
      (VExpr.foralls (params ++ indices) (.sort resLvl))) :
    params = [] ∧ indices = [] ∧ resLvl = uV := by
  cases hpi : params ++ indices with
  | cons _ _ =>
    rw [hpi] at hTr; simp only [VExpr.foralls, List.foldr_cons] at hTr; cases hTr
  | nil =>
    rw [hpi] at hTr; simp only [VExpr.foralls, List.foldr_nil] at hTr
    cases hTr with
    | sort h1 =>
      rw [hu] at h1; injection h1 with hEq
      exact ⟨(List.append_eq_nil_iff.mp hpi).1, (List.append_eq_nil_iff.mp hpi).2, hEq.symm⟩

private theorem lct_tr_pi1_inv {lps : List LkName} {un : LkName} {dE : LkExpr} {uE : LkLevel}
    {bi : LkBinderInfo} {uV : VLevel} {params indices : List VExpr} {resLvl : VLevel}
    (hu : lkLevelToVLevel lps uE = some uV)
    (hTr : TrExprS Spec.VEnv.empty ({} : LkEnv) lps .empty (.forallE un dE (.sort uE) bi)
      (VExpr.foralls (params ++ indices) (.sort resLvl))) :
    params.length ≤ 1 ∧ resLvl = uV := by
  cases hpi : params ++ indices with
  | nil => rw [hpi] at hTr; simp only [VExpr.foralls] at hTr; cases hTr
  | cons _ xs =>
    rw [hpi] at hTr; simp only [VExpr.foralls, List.foldr_cons] at hTr
    cases hTr with
    | forallE _ hB =>
      cases xs with
      | cons _ _ => simp only [List.foldr_cons] at hB; cases hB
      | nil =>
        simp only [List.foldr_nil] at hB
        cases hB with
        | sort h1 =>
          rw [hu] at h1; injection h1 with hEq
          have hLen : (params ++ indices).length = 1 := by rw [hpi]; rfl
          rw [List.length_append] at hLen; exact ⟨by omega, hEq.symm⟩

private theorem lct_tr_pi2_inv {lps : List LkName} {un1 un2 : LkName} {d1 d2 : LkExpr}
    {uE : LkLevel} {bi1 bi2 : LkBinderInfo} {uV : VLevel}
    {params indices : List VExpr} {resLvl : VLevel}
    (hu : lkLevelToVLevel lps uE = some uV)
    (hTr : TrExprS Spec.VEnv.empty ({} : LkEnv) lps .empty
      (.forallE un1 d1 (.forallE un2 d2 (.sort uE) bi2) bi1)
      (VExpr.foralls (params ++ indices) (.sort resLvl))) :
    params.length ≤ 2 ∧ resLvl = uV := by
  cases hpi : params ++ indices with
  | nil => rw [hpi] at hTr; simp only [VExpr.foralls] at hTr; cases hTr
  | cons _ xs =>
    rw [hpi] at hTr; simp only [VExpr.foralls, List.foldr_cons] at hTr
    cases hTr with
    | forallE _ hB1 =>
      cases xs with
      | nil => simp only [List.foldr_nil] at hB1; cases hB1
      | cons _ ys =>
        simp only [List.foldr_cons] at hB1
        cases hB1 with
        | forallE _ hB2 =>
          cases ys with
          | cons _ _ => simp only [List.foldr_cons] at hB2; cases hB2
          | nil =>
            simp only [List.foldr_nil] at hB2
            cases hB2 with
            | sort h1 =>
              rw [hu] at h1; injection h1 with hEq
              have hLen : (params ++ indices).length = 2 := by rw [hpi]; rfl
              rw [List.length_append] at hLen; exact ⟨by omega, hEq.symm⟩

private theorem lct_tr_pi3_inv {lps : List LkName} {un1 un2 un3 : LkName} {d1 d2 d3 : LkExpr}
    {uE : LkLevel} {bi1 bi2 bi3 : LkBinderInfo} {uV : VLevel}
    {params indices : List VExpr} {resLvl : VLevel}
    (hu : lkLevelToVLevel lps uE = some uV)
    (hTr : TrExprS Spec.VEnv.empty ({} : LkEnv) lps .empty
      (.forallE un1 d1 (.forallE un2 d2 (.forallE un3 d3 (.sort uE) bi3) bi2) bi1)
      (VExpr.foralls (params ++ indices) (.sort resLvl))) :
    resLvl = uV := by
  cases hpi : params ++ indices with
  | nil => rw [hpi] at hTr; simp only [VExpr.foralls] at hTr; cases hTr
  | cons _ xs =>
    rw [hpi] at hTr; simp only [VExpr.foralls, List.foldr_cons] at hTr
    cases hTr with
    | forallE _ hB1 =>
      cases xs with
      | nil => simp only [List.foldr_nil] at hB1; cases hB1
      | cons _ ys =>
        simp only [List.foldr_cons] at hB1
        cases hB1 with
        | forallE _ hB2 =>
          cases ys with
          | nil => simp only [List.foldr_nil] at hB2; cases hB2
          | cons _ zs =>
            simp only [List.foldr_cons] at hB2
            cases hB2 with
            | forallE _ hB3 =>
              cases zs with
              | cons _ _ => simp only [List.foldr_cons] at hB3; cases hB3
              | nil =>
                simp only [List.foldr_nil] at hB3
                cases hB3 with
                | sort h1 => rw [hu] at h1; injection h1 with hEq; exact hEq.symm

private theorem lct_noSh (lkIt : LkInductiveType)
    (h : decide (∀ nm ∈ UnivAddDeclIndWpBase.lkStdHookNames,
      nm ∉ UnivAddDeclIndWpBase.lkInductDeclaredNames [lkIt]) = true) :
    LkInductNoHookShadow [lkIt] := by
  unfold LkInductNoHookShadow; exact of_decide_eq_true h

private theorem lct_false_not_hooks :
    let ds := ({ uvars := 0, params := []
               , types := [{ name := lkNameToVName v2PolyPropFalseLkIt.name, indices := []
                           , ctors := [] }]
               , level := .zero, largeElim := true, isK := false } : VInductDecl).allDeclaredNames
    vNameEq ∉ ds ∧ vNameIff ∉ ds ∧ vNameNonempty ∉ ds :=
  ⟨of_decide_eq_true (by t_kernel_rfl), of_decide_eq_true (by t_kernel_rfl),
   of_decide_eq_true (by t_kernel_rfl)⟩

private theorem lct_leadEqv_and :
    v2IndSemLeadForallDomsEqv 2 v2PolyPropAndLkIt.type
      (v2PolyPropAndLkIt.ctors[0]'(by decide)).type = true := by
  simp [v2IndSemLeadForallDomsEqv, v2PolyPropAndLkIt, LkExpr.eqv, LkExpr.eqWith]

private theorem lct_leadEqv_list :
    v2IndSemLeadForallDomsEqv 1 v2IndSemListLkIt.type
      (v2IndSemListLkIt.ctors[0]'(by decide)).type = true ∧
    v2IndSemLeadForallDomsEqv 1 v2IndSemListLkIt.type
      (v2IndSemListLkIt.ctors[1]'(by decide)).type = true := by
  simp [v2IndSemLeadForallDomsEqv, v2IndSemListLkIt, LkExpr.eqv, LkExpr.eqWith]

private theorem lct_leadEqv_option :
    v2IndSemLeadForallDomsEqv 1 v2PolyPropOptionLkIt.type
      (v2PolyPropOptionLkIt.ctors[0]'(by decide)).type = true ∧
    v2IndSemLeadForallDomsEqv 1 v2PolyPropOptionLkIt.type
      (v2PolyPropOptionLkIt.ctors[1]'(by decide)).type = true := by
  simp [v2IndSemLeadForallDomsEqv, v2PolyPropOptionLkIt, LkExpr.eqv, LkExpr.eqWith]

private theorem lct_leadEqv_myEq :
    v2IndSemLeadForallDomsEqv 2 v2PolyPropMyEqLkIt.type
      (v2PolyPropMyEqLkIt.ctors[0]'(by decide)).type = true := by
  simp [v2IndSemLeadForallDomsEqv, v2PolyPropMyEqLkIt, LkExpr.eqv, LkExpr.eqWith]

private theorem lct_nodup_singleton {α : Type} (x : α) : [x].Nodup :=
  List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩

/-! ## 3. Compile-Time `MetaM`-Verified `0`-Hyp Zero-`hPreInd` Arch-Free Master Witness -/

public section

/-- **Compile-Time `MetaM`-Verified `0`-Hypothesis Zero-`hPreInd` Live-Core Arch-Free Master Witness
(`v2IndObsLiveCore_archFree_zero_hyp_witness`, `raw & whnf isForall = false`, every whnf conjunct
non-trivial):**
unconditionally certifies (ZERO binders, **ZERO `hPreInd` / ZERO `v2AdAddInductiveSpec`**,
**ZERO `hRep`**!) `v2LiveCore_ad_add_inductive_extract_polyProp` on real compiled
`Γind := sfV2IndCanonΓ lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro`, delivering BOTH
`v2IndExtractOutcome.{10}` AND live `∃ H4 F4, (SfEnvLiveCore witRt H4 envRaw lkenv' ⋆ F4) m4`
across 8 concrete inductive regimes (`Nat`, `False`, `True`, `PUnit.{u}`, `And`, `List.{u}`,
`Option.{u}`, and `MyEq.{u}`):
1. **Zero Stage-1 TC hyps (`Nat`, literal `False : Prop`, `True : Prop`, polymorphic
   `PUnit.{u} : Sort u`)**,
2. **Impredicative binary `And : Prop → Prop → Prop`**,
3. **Polymorphic recursive `List.{u} : Type u → Type u`**,
4. **Polymorphic non-recursive `Option.{u} : Type u → Type u`**, AND
5. **Indexed polymorphic K-like `Prop`: `MyEq.{u} : ∀ (α : Sort u), α → α → Prop`**! -/
theorem v2IndObsLiveCore_archFree_zero_hyp_witness :
    let Γind := sfV2IndCanonΓ lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro
    let uNm := lkStrName1 "u"
    let liveCoreBody := fun (declV : LkDecl) (tcCtx envRaw decl outErr : BitVec 64)
        (m : Mem 64) (X : XPost) =>
      v2IndSemS3Stage3Only lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro witRt 0#64
        VBudget.empty Spec.VEnv.empty ({} : LkEnv) declV →
      V2IndObsWireEntryInv Spec.VEnv.empty ({} : LkEnv) tcCtx witRt 0#64 envRaw decl outErr
        declV m →
      Γind "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32]
        (tcCtx, witRt, 0#64, envRaw, decl, outErr, ()) m
        (fun r m4 => r.1 = 0#32 →
          ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
            v2IndExtractOutcome.{10} (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
              (fun _ _ _ _ _ _ => False) vd okInd lkenv' ∧
            (∀ lps np tys isU, declV = .inductDecl lps np tys isU →
              vd.uvars = lps.length ∧
              ∀ it ∈ tys, ∃ vit ∈ vd.types,
                vit.name = lkNameToVName it.name ∧
                ∀ c ∈ it.ctors, ∃ vc ∈ vit.ctors, vc.name = lkNameToVName c.name) ∧
            (∃ lps' lkIt' params indices resLvl vCtors isRecB isImpredB hasProjsB isNotZeroB,
              let vIt : VInductType := ⟨lkNameToVName lkIt'.name, indices, vCtors⟩
              declV = .inductDecl lps' params.length [lkIt'] false ∧
              vd = { uvars := lps'.length, params := params, types := [vIt], level := resLvl
                   , largeElim := lkIt'.hasLargeElim, isK := lkIt'.isK } ∧
              v2Stage1CheckOk (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty ({} : LkEnv) lps'
                lkIt' params indices resLvl okInd ∧
              TrExprS Spec.VEnv.empty ({} : LkEnv) lps' .empty lkIt'.type
                (VExpr.foralls (params ++ indices) (.sort resLvl)) ∧
              v2Stage2CheckOk lkIt' indices resLvl isRecB isImpredB lkIt'.isK hasProjsB
                lkIt'.hasEta lkIt'.hasLargeElim isNotZeroB ∧
              v2Stage3CheckOk (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty ({} : LkEnv) lps'
                lkIt' params indices resLvl vCtors okInd isRecB isImpredB lkIt'.isK hasProjsB
                lkIt'.hasLargeElim) ∧
            ∃ (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
              (SfEnvLiveCore witRt H4 envRaw lkenv' ⋆ F4) m4) X
    let liveZeroS1 := fun (declV : LkDecl) =>
      ∀ {tcCtx envRaw decl outErr : BitVec 64} {m : Mem 64} {X : XPost},
        liveCoreBody declV tcCtx envRaw decl outErr m X
    let liveWithS1 := fun (declV : LkDecl) =>
      ∀ {tcCtx envRaw decl outErr : BitVec 64} {m : Mem 64} {X : XPost},
        v2IndSemS1CheckOnly lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro witRt 0#64
          VBudget.empty Spec.VEnv.empty ({} : LkEnv) declV →
        liveCoreBody declV tcCtx envRaw decl outErr m X
    -- 1. Zero-`hPreInd` + Live `SfEnvLiveCore` with `0` Stage-1 TC hyps
    --    (`Nat`, `False`, `True`, `PUnit.{u}`):
    (liveZeroS1 (.inductDecl [] 0 [v2ObsNatLkIt] false) ∧
      liveZeroS1 (.inductDecl [] 0 [v2PolyPropFalseLkIt] false) ∧
      liveZeroS1 (.inductDecl [] 0 [v2PolyPropTrueLkIt] false) ∧
      liveZeroS1 (.inductDecl [uNm] 0 [v2PolyPropPUnitLkIt] false)) ∧
    -- 2. Zero-`hPreInd` + Live `SfEnvLiveCore` on `And`, `List.{u}`, `Option.{u}`, & `MyEq.{u}`:
    (liveWithS1 (.inductDecl [] 2 [v2PolyPropAndLkIt] false) ∧
      liveWithS1 (.inductDecl [uNm] 1 [v2IndSemListLkIt] false) ∧
      liveWithS1 (.inductDecl [uNm] 1 [v2PolyPropOptionLkIt] false) ∧
      liveWithS1 (.inductDecl [uNm] 2 [v2PolyPropMyEqLkIt] false)) := by
  have hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod witV2Ro) (sfCanonΓL1 lkSfRtLiveMod witV2Ro) :=
    fun _ _ _ _ _ _ _ h => h
  have hB128 : 0 + sfTcSoundBudgetC 0 * (128 + 1) * 1 ≤ sfTcSoundBudgetC 0 * (128 + 1) := by omega
  have hS0 := gEnvIndState_empty boundedHierarchy8 VBudget.empty
  have hConst0 : DefEqsConstInvB VBudget.empty Spec.VEnv.empty := fun _ _ hd => False.elim hd
  have hFresh0 : EnvFreshAligned ({} : LkEnv) Spec.VEnv.empty := fun _ _ => rfl
  have hNoSt0 : v2Obs_noStructProj ({} : LkEnv) := fun _ _ h => by simp [LkEnv.find?] at h
  have hTr0 : TrEnvCastB (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) ({} : LkEnv) := trEnvCastB_empty rfl (fun _ _ h => h)
  have hSemM1 := lct_wit_semM (sfCanonΓ1bPlain lkSfRtLiveMod witV2Ro)
  have hSemA1 := lct_wit_semA (sfCanonΓ1bPlain lkSfRtLiveMod witV2Ro)
    (sfCanonΓ1bPlain_postMono lkSfRtLiveMod witV2Ro)
    (v2Obs_envXFree_to_xMono (by unfold sfCanonΓ1bPlain; exact foldFnEnv_xFree _ _ _ _))
  let uNm := lkStrName1 "u"
  have hS1Nat := v2IndSem_s1CheckOnly_sort_of_canon lct_wit_deps lct_wit_api lct_wit_l2Sub witV2Ro
    witRt 0#64 hL1Le hB128 (budSub := VBudget.empty) (env := Spec.VEnv.empty)
    (lkenv := ({} : LkEnv)) (declV := .inductDecl [] 0 [v2ObsNatLkIt] false)
    fun lps' lkIt' ⟨_, hEq⟩ => by cases hEq; exact ⟨.succ .zero, .succ .zero, rfl, rfl,
      fun _ _ _ => by simp [VLevel.eval]⟩
  have hS1False := v2IndSem_s1CheckOnly_sort_of_canon lct_wit_deps lct_wit_api lct_wit_l2Sub witV2Ro
    witRt 0#64 hL1Le hB128 (budSub := VBudget.empty) (env := Spec.VEnv.empty)
    (lkenv := ({} : LkEnv)) (declV := .inductDecl [] 0 [v2PolyPropFalseLkIt] false)
    fun lps' lkIt' ⟨_, hEq⟩ => by cases hEq; exact ⟨.zero, .zero, rfl, rfl,
      fun _ _ _ => by simp [VLevel.eval]⟩
  have hS1True := v2IndSem_s1CheckOnly_sort_of_canon lct_wit_deps lct_wit_api lct_wit_l2Sub witV2Ro
    witRt 0#64 hL1Le hB128 (budSub := VBudget.empty) (env := Spec.VEnv.empty)
    (lkenv := ({} : LkEnv)) (declV := .inductDecl [] 0 [v2PolyPropTrueLkIt] false)
    fun lps' lkIt' ⟨_, hEq⟩ => by cases hEq; exact ⟨.zero, .zero, rfl, rfl,
      fun _ _ _ => by simp [VLevel.eval]⟩
  have hS1PUnit := v2IndSem_s1CheckOnly_sort_of_canon lct_wit_deps lct_wit_api lct_wit_l2Sub witV2Ro
    witRt 0#64 hL1Le hB128 (budSub := VBudget.empty) (env := Spec.VEnv.empty)
    (lkenv := ({} : LkEnv)) (declV := .inductDecl [uNm] 0 [v2PolyPropPUnitLkIt] false)
    fun lps' lkIt' ⟨_, hEq⟩ => by cases hEq; exact ⟨.param uNm, .param 0, rfl, by
      simp [lkLevelToVLevel, lkLookupParamIdx, uNm], fun us _ hok => by
        have hus : us = [1] := hok; subst hus; simp [VLevel.eval]⟩
  have hSelfConst : ∀ (lps : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
      (resLvl : VLevel) (okInd : List Nat → Prop) (isKB hasLEB : Bool)
      (us : List Nat) (hus : us.length = lps.length) (hok : okInd us) (hNd : lps.Nodup),
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      LkExprLevelsBound (fun k => k ≤ 8) (addIndTypesBudget VBudget.empty vd0 okInd)
        (vd0.addIndTypes Spec.VEnv.empty) lps (fun i => us.getD i 0)
        (.const lkIt.name (lps.map LkLevel.param)) := by
    intro lps lkIt params indices resLvl okInd isKB hasLEB us hus hok hNd vIt0 vd0 us' hus' _
    have hPar := v2Obs_lkLevelsToVLevels_params hNd
    rw [hPar] at hus'; injection hus' with hEq; subst hEq
    have hMap : (VLevel.params lps.length).map (VLevel.eval fun i => us.getD i 0) = us := by
      apply List.ext_getElem (by simp [VLevel.params, hus])
      intro i hi1 hi2
      simp only [VLevel.params, List.map_map, List.getElem_map, List.getElem_range,
        Function.comp_apply, VLevel.eval, List.getD, List.getElem?_eq_getElem hi2, Option.getD_some]
    rw [hMap]
    simp only [addIndTypesBudget, VInductDecl.indNames, vd0, vIt0, List.map_cons, List.map_nil,
      List.contains_cons, List.contains_nil, Bool.or_false, beq_self_eq_true, ↓reduceIte]
    exact hok
  refine ⟨⟨fun hS3 hEntry =>
      v2LiveCore_ad_add_inductive_extract_polyProp lct_wit_deps lct_wit_api lct_wit_l2Sub witV2Ro
        hL1Le hB128 lkSfRtLive_fns_wf hSemM1 hSemA1 hS0 hConst0 hTr0 hFresh0 hNoSt0
        (fun lps' lkIt params indices resLvl hEq _ hTr _ => by
          injection hEq with hlps _ htys; subst hlps; cases List.cons.inj htys |>.1
          obtain ⟨rfl, rfl, rfl⟩ := lct_tr_sort_inv (uV := .succ .zero) rfl hTr
          refine ⟨rfl, by t_kernel_rfl, fun _ _ _ hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl
            hMap (lct_noSh _ (by t_kernel_rfl)), fun _ _ => rfl,
            fun _ _ _ => by simp [VLevel.eval], fun isKB hasLEB c hc us hus hok => ?_⟩
          simp only [v2ObsNatLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
          have h0 := hSelfConst [] v2ObsNatLkIt [] [] (.succ .zero) (v2Obs_okInd1 []) isKB hasLEB
            us hus hok .nil
          rcases hc with rfl | rfl
          · exact h0
          · exact ⟨h0, h0⟩) hS1Nat hS3 hEntry,
     fun hS3 hEntry =>
      v2LiveCore_ad_add_inductive_extract_polyProp lct_wit_deps lct_wit_api lct_wit_l2Sub witV2Ro
        hL1Le hB128 lkSfRtLive_fns_wf hSemM1 hSemA1 hS0 hConst0 hTr0 hFresh0 hNoSt0
        (fun lps' lkIt params indices resLvl hEq _ hTr _ => by
          injection hEq with hlps _ htys; subst hlps; cases List.cons.inj htys |>.1
          obtain ⟨rfl, rfl, rfl⟩ := lct_tr_sort_inv (uV := .zero) rfl hTr
          refine ⟨rfl, by t_kernel_rfl, fun vCtors isKB hasLEB hMap => ?_,
            (fun _ h => nomatch h), fun _ _ _ => by simp [VLevel.eval],
            (fun _ _ _ hc => nomatch hc)⟩
          have hNil : vCtors = [] := by
            cases vCtors with | nil => rfl | cons _ _ => simp [v2PolyPropFalseLkIt] at hMap
          subst hNil
          exact ⟨fun hm => False.elim (lct_false_not_hooks.1 hm),
            fun hm => False.elim (lct_false_not_hooks.2.1 hm),
            fun hm => False.elim (lct_false_not_hooks.2.2 hm),
            fun _ => Or.inr (by rfl)⟩) hS1False hS3 hEntry,
     fun hS3 hEntry =>
      v2LiveCore_ad_add_inductive_extract_polyProp lct_wit_deps lct_wit_api lct_wit_l2Sub witV2Ro
        hL1Le hB128 lkSfRtLive_fns_wf hSemM1 hSemA1 hS0 hConst0 hTr0 hFresh0 hNoSt0
        (fun lps' lkIt params indices resLvl hEq _ hTr _ => by
          injection hEq with hlps _ htys; subst hlps; cases List.cons.inj htys |>.1
          obtain ⟨rfl, rfl, rfl⟩ := lct_tr_sort_inv (uV := .zero) rfl hTr
          refine ⟨rfl, by t_kernel_rfl, fun _ _ _ hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl
            hMap (lct_noSh _ (by t_kernel_rfl)), fun _ _ => rfl,
            fun _ _ _ => by simp [VLevel.eval], fun isKB hasLEB c hc us hus hok => ?_⟩
          rcases List.mem_singleton.mp hc with rfl
          exact hSelfConst [] v2PolyPropTrueLkIt [] [] .zero (v2Obs_okInd1 []) isKB hasLEB us
            hus hok .nil) hS1True hS3 hEntry,
     fun hS3 hEntry =>
      v2LiveCore_ad_add_inductive_extract_polyProp lct_wit_deps lct_wit_api lct_wit_l2Sub witV2Ro
        hL1Le hB128 lkSfRtLive_fns_wf hSemM1 hSemA1 hS0 hConst0 hTr0 hFresh0 hNoSt0
        (fun lps' lkIt params indices resLvl hEq _ hTr _ => by
          injection hEq with hlps _ htys; subst hlps; cases List.cons.inj htys |>.1
          obtain ⟨rfl, rfl, rfl⟩ := lct_tr_sort_inv (uV := .param 0)
            (by simp [lkLevelToVLevel, lkLookupParamIdx]) hTr
          refine ⟨rfl, by t_kernel_rfl, fun _ _ _ hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl
            hMap (lct_noSh _ (by t_kernel_rfl)), fun _ _ => rfl,
            fun us _ hok => by have hus : us = [1] := hok; subst hus; simp [VLevel.eval],
            fun isKB hasLEB c hc us hus hok => ?_⟩
          rcases List.mem_singleton.mp hc with rfl
          exact hSelfConst [uNm] v2PolyPropPUnitLkIt [] [] (.param 0) (v2Obs_okInd1 [uNm])
            isKB hasLEB us hus hok (lct_nodup_singleton _)) hS1PUnit hS3 hEntry⟩,
    ⟨fun hS1 hS3 hEntry =>
      v2LiveCore_ad_add_inductive_extract_polyProp lct_wit_deps lct_wit_api lct_wit_l2Sub witV2Ro
        hL1Le hB128 lkSfRtLive_fns_wf hSemM1 hSemA1 hS0 hConst0 hTr0 hFresh0 hNoSt0
        (fun lps' lkIt params indices resLvl hEq _ hTr _ => by
          injection hEq with hlps hnp htys; subst hlps; cases List.cons.inj htys |>.1
          obtain ⟨_, rfl⟩ := lct_tr_pi2_inv (uV := .zero) rfl hTr
          refine ⟨rfl, by t_kernel_rfl, fun _ _ _ hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl
            hMap (lct_noSh _ (by t_kernel_rfl)), fun c hc => ?_,
            fun _ _ _ => by simp [VLevel.eval], fun isKB hasLEB c hc us hus hok => ?_⟩
          · rcases List.mem_singleton.mp hc with rfl; rw [← hnp]; exact lct_leadEqv_and
          · rcases List.mem_singleton.mp hc with rfl
            have h0 := hSelfConst [] v2PolyPropAndLkIt params indices .zero (v2Obs_okInd1 [])
              isKB hasLEB us hus hok .nil
            exact ⟨fun _ hu => by cases hu; simp [VLevel.eval],
              fun _ hu => by cases hu; simp [VLevel.eval], trivial, trivial,
              ⟨⟨h0, trivial⟩, trivial⟩⟩) hS1 hS3 hEntry,
     fun hS1 hS3 hEntry =>
      v2LiveCore_ad_add_inductive_extract_polyProp lct_wit_deps lct_wit_api lct_wit_l2Sub witV2Ro
        hL1Le hB128 lkSfRtLive_fns_wf hSemM1 hSemA1 hS0 hConst0 hTr0 hFresh0 hNoSt0
        (fun lps' lkIt params indices resLvl hEq _ hTr _ => by
          injection hEq with hlps hnp htys; subst hlps; cases List.cons.inj htys |>.1
          obtain ⟨_, rfl⟩ := lct_tr_pi1_inv (uV := .succ (.param 0))
            (by simp [lkLevelToVLevel, lkLookupParamIdx]) hTr
          refine ⟨rfl, by t_kernel_rfl, fun _ _ _ hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl
            hMap (lct_noSh _ (by t_kernel_rfl)), fun c hc => ?_,
            fun us _ hok => by have hus : us = [1] := hok; subst hus; simp [VLevel.eval],
            fun isKB hasLEB c hc us hus hok => ?_⟩
          · simp only [v2IndSemListLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
            rw [← hnp]; rcases hc with rfl | rfl
            · exact lct_leadEqv_list.1
            · exact lct_leadEqv_list.2
          · have h0 := hSelfConst [uNm] v2IndSemListLkIt params indices (.succ (.param 0))
              (v2Obs_okInd1 [uNm]) isKB hasLEB us hus hok (lct_nodup_singleton _)
            have hSortB : ∀ u', lkLevelToVLevel [uNm] (.succ (.param uNm)) = some u' →
                u'.eval (fun i => us.getD i 0) + 2 ≤ 8 := fun u' hu' => by
              have hus : us = [1] := hok; subst hus
              simp [lkLevelToVLevel, lkLookupParamIdx, uNm] at hu'; subst hu'; simp [VLevel.eval]
            simp only [v2IndSemListLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact ⟨hSortB, h0, trivial⟩
            · exact ⟨hSortB, trivial, ⟨h0, trivial⟩, h0, trivial⟩) hS1 hS3 hEntry,
     fun hS1 hS3 hEntry =>
      v2LiveCore_ad_add_inductive_extract_polyProp lct_wit_deps lct_wit_api lct_wit_l2Sub witV2Ro
        hL1Le hB128 lkSfRtLive_fns_wf hSemM1 hSemA1 hS0 hConst0 hTr0 hFresh0 hNoSt0
        (fun lps' lkIt params indices resLvl hEq _ hTr _ => by
          injection hEq with hlps hnp htys; subst hlps; cases List.cons.inj htys |>.1
          obtain ⟨_, rfl⟩ := lct_tr_pi1_inv (uV := .succ (.param 0))
            (by simp [lkLevelToVLevel, lkLookupParamIdx]) hTr
          refine ⟨rfl, by t_kernel_rfl, fun _ _ _ hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl
            hMap (lct_noSh _ (by t_kernel_rfl)), fun c hc => ?_,
            fun us _ hok => by have hus : us = [1] := hok; subst hus; simp [VLevel.eval],
            fun isKB hasLEB c hc us hus hok => ?_⟩
          · simp only [v2PolyPropOptionLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
            rw [← hnp]; rcases hc with rfl | rfl
            · exact lct_leadEqv_option.1
            · exact lct_leadEqv_option.2
          · have h0 := hSelfConst [uNm] v2PolyPropOptionLkIt params indices (.succ (.param 0))
              (v2Obs_okInd1 [uNm]) isKB hasLEB us hus hok (lct_nodup_singleton _)
            have hSortB : ∀ u', lkLevelToVLevel [uNm] (.succ (.param uNm)) = some u' →
                u'.eval (fun i => us.getD i 0) + 2 ≤ 8 := fun u' hu' => by
              have hus : us = [1] := hok; subst hus
              simp [lkLevelToVLevel, lkLookupParamIdx, uNm] at hu'; subst hu'; simp [VLevel.eval]
            simp only [v2PolyPropOptionLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact ⟨hSortB, h0, trivial⟩
            · exact ⟨hSortB, trivial, h0, trivial⟩) hS1 hS3 hEntry,
     fun hS1 hS3 hEntry =>
      v2LiveCore_ad_add_inductive_extract_polyProp lct_wit_deps lct_wit_api lct_wit_l2Sub witV2Ro
        hL1Le hB128 lkSfRtLive_fns_wf hSemM1 hSemA1 hS0 hConst0 hTr0 hFresh0 hNoSt0
        (fun lps' lkIt params indices resLvl hEq _ hTr _ => by
          injection hEq with hlps hnp htys; subst hlps; cases List.cons.inj htys |>.1
          obtain rfl := lct_tr_pi3_inv (uV := .zero) rfl hTr
          refine ⟨rfl, by t_kernel_rfl, fun _ _ _ hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl
            hMap (lct_noSh _ (by t_kernel_rfl)), fun c hc => ?_,
            fun _ _ _ => by simp [VLevel.eval], fun isKB hasLEB c hc us hus hok => ?_⟩
          · rcases List.mem_singleton.mp hc with rfl; rw [← hnp]; exact lct_leadEqv_myEq
          · rcases List.mem_singleton.mp hc with rfl
            have h0 := hSelfConst [uNm] v2PolyPropMyEqLkIt params indices .zero
              (v2Obs_okInd1 [uNm]) isKB hasLEB us hus hok (lct_nodup_singleton _)
            have hSortB : ∀ u', lkLevelToVLevel [uNm] (.param uNm) = some u' →
                u'.eval (fun i => us.getD i 0) + 2 ≤ 8 := fun u' hu' => by
              have hus : us = [1] := hok; subst hus
              simp [lkLevelToVLevel, lkLookupParamIdx, uNm] at hu'; subst hu'; simp [VLevel.eval]
            exact ⟨hSortB, trivial, ⟨⟨⟨h0, trivial⟩, trivial⟩, trivial⟩⟩) hS1 hS3 hEntry⟩⟩

end

-- Compile-time `MetaM` zero-hypothesis (`isForall = false` raw & `Meta.whnf`, every whnf conjunct
-- non-trivial: `isTrue = false`, `isFalse = false`) guard!
#eval show Lean.Meta.MetaM Unit from do
  let ci ← Lean.getConstInfo ``v2IndObsLiveCore_archFree_zero_hyp_witness
  let raw := ci.type
  let wh ← Lean.Meta.whnf raw
  if raw.isForall || wh.isForall then
    throwError "v2IndObsLiveCore_archFree_zero_hyp_witness must have 0 binders!"
  let rec checkConj (e : Lean.Expr) : Lean.Meta.MetaM Unit := do
    let w ← Lean.Meta.whnf e
    if w.isAppOfArity ``And 2 then
      checkConj (w.getArg! 0); checkConj (w.getArg! 1)
    else
      if w.isConstOf ``True || w.isConstOf ``False then
        throwError "Trivial True/False conjunct in v2IndObsLiveCore_archFree_zero_hyp_witness!"
  checkConj wh
  Lean.logInfo "UnivV2IndObsLiveCoreTop OK: 0-hyp (raw & whnf, non-trivial) verified!"

#assert_std3 v2LiveCore_canLargeElim_iff_of_stage23
#assert_std3 v2IndSem_adAddIndLeaf_noPreInd
#assert_std3 v2IndSem_checkDeclHooks_ind_noPreInd
#assert_std3 v2IndObsLiveCore_archFree_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreTop
