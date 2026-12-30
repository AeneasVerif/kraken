/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Infer1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyRel
public import LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart4
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlChk2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 18c: Leaf Infer Ranks (`infer_fvar` & `infer_constant`)
(`SingleFile/UnivV2Tc4Part2InferLeaf`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **`v2Rank_inferFvar`** (`kBudget 0 k 1 0`): exact-RC + universal-`Δ` `lean__tc_infer_fvar` via
   `v2Sem_lctxFindDeclFvar_ok` + `v2LiveVLCtxMatchesStore` + `SfCtxCompatCastB`!
2. **`v2Rank_inferConstant`** (`kBudget 0 k 1 0`): exact-RC + universal-`Δ`
   `lean__tc_infer_constant` via `sfMpzBoundLe_envOps_compiled_rawExt`, `v2Sem_checkLevel_ok`,
   `hInstLp` (`v2Sem_instLParams_semAt_ok`), and `hConstInv`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferLeaf

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open Runtime.LeanObj Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Name Core.Expr Core.Level Core.ProofsTwoZone
open UnivV2Tc4Part2PolyRel
open Env.Spec
open TypeChecker.Spec TypeChecker.Infer TypeChecker.LocalCtxProofs TypeChecker.EngineProofs
open TypeChecker.EngineWpState TypeChecker.EngineWpState2 TypeChecker.EngineWpCore
open TypeChecker.EngineWpCore2 (lkTcCoreRecFns lkTcCoreStepEnv)
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open UnivHeapDen hiding LkHeapDen
open UnivTcFullCicBase (lkExprLC LkExprLevelsBound)
open UnivTcInferCastBWpBase (TrExprCastB)
open UnivTcCicEnvWpBase (liveCtor_sep liveCtor_field_cell64 liveNameIn_to_lkNameMemAt
  lkNameMemAt_det_of_wf lkNatPairCompat_of_liveHeapInv lkLevelToVLevel_of_paramsIn)
open UnivTcCicEnvWpState (liveExpr_ptr_props)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcCicEnvWpInv (SfTcDyn)
open UnivMpzBoundLeBase (msTcFixedMem LkHeapStrictSub lkHeapStrictSub_wf lkHeapStrictSub_le
  msReachEx_extFramed lkHeapUnionReach lkHeapUnionReach_strictSub lkHeapUnionReach_ext
  LkHeapMpzBoundWfOnReach heapReach_mono_le_sub sfEnvCovPinned_mono_on)
open UnivMpzBoundLeReach (lkHeapMaskTwoZone liveExprIn_mask_iff liveNameIn_mask_iff
  lkTwoZoneCtor_mask_iff lkLiveObjAtH_mask_iff liveLpsIn_mask_iff liveLevelIn_mask_iff
  lkHeapExt_mask lkHeapLeOn_mask)
open UnivMpzBoundLeNats (LkNameNatsBound LkLevelNatsBound liveLevelIn_to_natsBound
  liveNameIn_to_natsBound)
open UnivMpzBoundLeLvlChk2 (lkLevelCheckStructuralLeSpec)
open UnivTcDefEqDeltaWpRc (lkHeapExt_of_incAtN)
open UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp heapReach_mono_root LiveLvlsIn)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcTotalTermEnv (msLocRc)
open UnivTcCicUnifiedWpBase (LiveVLCtxChainWfCastB liveVLCtxChainWfCastB_mono_on rcUnit
  sfTcCachesMapRc sfMapSlotRc_pos_of_mem)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivMpzBoundLeCoreOps (lkAlgLe_inc)
open UnivTcDefEqDeltaWpBase (LkHeapExt LkLiveObjAtH liveExprIn_liveObjAtH lkLiveObjAtH_mono_on
  liveFootprint_reach)
open UnivTcTotalTermBase (MsStep msStep_trans msStep_of_heapExt RcReachMs diagRc rcUnitOpt
  SfMemSafeCachesWf sfMemSafeCachesWf_mono_on liveLctxChainMemSafe_mono_on)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm)
open UnivMpzBoundLePart4 (sfMpzBoundLe_envOps_compiled_rawExt)
open UnivV2TcTriadCloseInv (lkExprNoFVar lkExprNoMData v2TcLkEnvNonIndBound8
  v2TcEnvNoKernelHookShadow)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData vExprLevelEquiv_refl)
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lower1 hiding v2Sem_inv_lctx_save
open UnivV2Tc4Part2Lower2
open UnivV2Tc4Part2Lower3
open UnivV2Tc4Part2Lctx1
open UnivV2Tc4Part2Core
open UnivV2Tc4Part2Comb
open UnivV2Tc4Part2WhnfMeta
open UnivV2Tc4Part2InferMeta
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2InferLeaf leaked arch imports: {arch.toList}"

local macro "mext" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

local macro "mfn" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem il_inv_defSafety {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R A F Δ k m}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    ∃ R1, (cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆ R1) m := by
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem, _⟩
  unfold msTcFixedMem lkTypeCheckerMem at hmem
  exact ⟨_, by fperm hmem⟩

private theorem il_live_full {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H q := by
  rcases hm with ⟨H_sub, _, _, _, H_real, cs, R_pin, R_ext, _, ngPfx, _, _, _, hH, _,
    _, _, _, _, _, _, hSub, _, _, _, _, _, _, _, _, _, _, _, hLive, _⟩
  intro q hq
  have hqTot : rcSupp (fun p => (UnivTcTotalTermEnv.msLocRc dyn cs R_pin ngPfx p + R_ext p) +
      rcFull cfg.R_env R p) q := by unfold rcSupp at hq ⊢; dsimp only; omega
  rw [hH]; apply lkLiveObjAtH_mask_iff.mpr
  rcases hLive q hqTot with h0 | hsc | ⟨o, ho⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl hsc)
  · exact Or.inr (Or.inr ⟨o, hSub.2.2.2 q o (TwoZoneReach.root hqTot) ho⟩)

private theorem il_noMData_of_all_depth0 {H : LkHeapMap}
    (hAll : ∀ p e, LiveExprIn H p e → TypeChecker.EngineWpFullCic.lkMDataDepth e = 0) :
    ∀ {e : LkExpr} {p : BitVec 64}, LiveExprIn H p e → lkExprNoMData e = true
  | .bvar _, _, _ | .fvar _, _, _ | .mvar _, _, _ | .sort _, _, _ | .const _ _, _, _
  | .lit _, _, _ => rfl
  | .mdata _ _, p, he => by
    have h0 := hAll p _ he; simp [TypeChecker.EngineWpFullCic.lkMDataDepth] at h0
  | .app _ _, _, ⟨_, _, _, hf, ha⟩ => by
    simp [lkExprNoMData, il_noMData_of_all_depth0 hAll hf, il_noMData_of_all_depth0 hAll ha]
  | .lam _ _ _ _, _, ⟨_, _, _, _, _, hd, hb⟩ | .forallE _ _ _ _, _, ⟨_, _, _, _, _, hd, hb⟩ => by
    simp [lkExprNoMData, il_noMData_of_all_depth0 hAll hd, il_noMData_of_all_depth0 hAll hb]
  | .letE _ _ _ _ _, _, ⟨_, _, _, _, _, _, ht, hv, hb⟩ => by
    simp [lkExprNoMData, il_noMData_of_all_depth0 hAll ht, il_noMData_of_all_depth0 hAll hv,
      il_noMData_of_all_depth0 hAll hb]
  | .proj _ _ _, _, ⟨_, _, _, _, _, _, hc⟩ => by
    simp only [lkExprNoMData]; exact il_noMData_of_all_depth0 hAll hc

private theorem il_lctxFindDecl_store_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k e id m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e (.fvar id))
    (hQ : ∀ d,
      (d ≠ 0#64 → ∃ (typ : BitVec 64) (tyE : LkExpr),
        (∃ R0, (cell64 (d + 32#64) typ ⋆ R0) m) ∧ LiveExprIn H typ tyE ∧
        (∃ e', Δ.lookupFVar id = some e') ∧
        (fvSt id = some (.cdecl tyE) ∨ ∃ valE, fvSt id = some (.ldecl tyE valE))) →
      Q (d, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_lctx_find_decl_fvar" [i64, i64] [i64]
      (cfg.tc + 8#64, e, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hFindFvar
  rcases hm with ⟨H_sub, _, _, _, H_real, _, _, _, _, _, _, _, _, hH, _, _, _, _, _, _, _,
    hSub, _, _, _, _, hwf, _, _, _, _, hcsSz, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem,
    _, _, hndV, _, hchSem, _, _, _, hstSem⟩
  have hinvSub := UnivMpzBoundLeCache.lkLiveHeapInv_of_sub
    (lkTwoZoneExt_to_liveHeapInv hmem hcsSz) hSub.1
  have hwfSub : LkHeapWf H_sub := lkHeapStrictSub_wf hSub hwf
  have heSub : LiveExprIn H_sub e (.fvar id) := liveExprIn_mask_iff.mp (hH ▸ he)
  have heP := liveExpr_ptr_props heSub
  dsimp only [lkLctxFindDeclFvarSpec]
  have hnotBad : ¬ (cfg.tc + 8#64 = 0#64 ∨ e = 0#64 ∨ isTaggedScalar e = true) := fun h =>
    h.elim cfg.tc8Ne (fun h1 => h1.elim heP.1 (fun h2 => by rw [heP.2.1] at h2; cases h2))
  rw [ite_eq_right hnotBad]
  rcases heSub with ⟨fidp, hcF, hfidSub⟩
  obtain ⟨hdrF, _, hTagF, _, _, hmF0⟩ := liveCtor_sep hinvSub hcF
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
  -- Build `nds` + `lkLctxChainAt` pairing EVERY node with `fvSt`!
  have hChainAll : ∀ (es : List (Option LkName × VLocalDecl)) (head : BitVec 64),
      LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
        (lkHeapMaskTwoZone H_sub) head es →
      v2LiveVLCtxMatchesStore fvSt (lkHeapMaskTwoZone H_sub) head es.length →
      ∃ nds : List LkLctxNode, lkLctxChainAt (LiveNatIn H_sub) m nds head ∧
        ∀ (d : BitVec 64), d = lkLctxChainLookup id.hash id nds → d ≠ 0#64 →
          ∃ (typ : BitVec 64) (tyE : LkExpr),
            (∃ R0, (cell64 (d + 32#64) typ ⋆ R0) m) ∧ LiveExprIn H_sub typ tyE ∧
            (∃ e', vLCtxLookupFVar es id = some e') ∧
            (fvSt id = some (.cdecl tyE) ∨ ∃ valE, fvSt id = some (.ldecl tyE valE)) := by
    intro es; induction es with
    | nil =>
      intro head hch0 _
      refine ⟨[], by simp [lkLctxChainAt]; exact Or.inr (by rw [hch0]; decide),
        fun d hd hne => by simp [lkLctxChainLookup] at hd; exact absurd hd hne⟩
    | cons hd tl ih =>
      intro head hch0 hst0
      rcases hd with ⟨fv?, decl0⟩
      rcases hst0 with ⟨dpM, npM, fidpM, fidM, typM, tyEM, hcM, hfidM, htyM, hdecM, hstTl⟩
      have hcM' := lkTwoZoneCtor_mask_iff.mp hcM
      have hfidM' := liveNameIn_mask_iff.mp hfidM
      have htyM' := liveExprIn_mask_iff.mp htyM
      have hDet : ∀ {p t1 os1 sc1 t2 os2 sc2},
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
      have hStep : ∀ {np : BitVec 64},
          LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
            (lkHeapMaskTwoZone H_sub) np tl → np = npM → fv? = some fidM →
          ∃ nds : List LkLctxNode, lkLctxChainAt (LiveNatIn H_sub) m nds head ∧
            ∀ (d : BitVec 64), d = lkLctxChainLookup id.hash id nds → d ≠ 0#64 →
              ∃ (typ : BitVec 64) (tyE : LkExpr),
                (∃ R0, (cell64 (d + 32#64) typ ⋆ R0) m) ∧ LiveExprIn H_sub typ tyE ∧
                (∃ e', vLCtxLookupFVar ((fv?, decl0) :: tl) id = some e') ∧
                (fvSt id = some (.cdecl tyE) ∨ ∃ valE, fvSt id = some (.ldecl tyE valE)) := by
        intro np hChTl hnpEq hfvEq; subst hnpEq; subst hfvEq
        obtain ⟨ndsTl, hTlAt, hTlProp⟩ := ih np hChTl hstTl
        obtain ⟨_, _, _, _, _, hmN⟩ := liveCtor_sep hinvSub hcM'
        obtain ⟨F1, hC0⟩ := liveCtor_field_cell64 hinvSub hcM' (i := 0) (by simp)
        obtain ⟨F2, hC1⟩ := liveCtor_field_cell64 hinvSub hcM' (i := 1) (by simp)
        have hSc : ∃ R0, (cell64 (head + 24#64) fidM.hash ⋆ R0) m := by
          simp only [List.length_cons, List.length_nil] at hmN
          rw [show head + BitVec.ofNat 64 (8 + (0 + 1 + 1) * 8) = head + 24#64 from rfl] at hmN
          exact ⟨_, by change (bytes (head + 24#64) (scalarToBytes i64 fidM.hash) ⋆ _) m; fperm hmN⟩
        have ⟨hFpC, hTypC, hFvCase⟩ :
            (∃ R0, (cell64 (dpM + 16#64) fidpM ⋆ R0) m) ∧
            (∃ R0, (cell64 (dpM + 32#64) typM ⋆ R0) m) ∧
            (fvSt fidM = some (.cdecl tyEM) ∨ ∃ valE, fvSt fidM = some (.ldecl tyEM valE)) := by
          rcases hdecM with ⟨_, _, _, hdcM, hfvM⟩ | ⟨_, _, _, valEM, hdcM, _, hfvM⟩
          · have hdc' := lkTwoZoneCtor_mask_iff.mp hdcM
            obtain ⟨F3, hF3⟩ := liveCtor_field_cell64 hinvSub hdc' (i := 1) (by simp)
            obtain ⟨F4, hF4⟩ := liveCtor_field_cell64 hinvSub hdc' (i := 3) (by simp)
            dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hF3 hF4
            have h16 : dpM + BitVec.ofNat 64 (8 + 1 * 8) = dpM + 16#64 := rfl
            have h32 : dpM + BitVec.ofNat 64 (8 + 3 * 8) = dpM + 32#64 := rfl
            exact ⟨⟨F3, by simpa only [h16] using hF3⟩, ⟨F4, by simpa only [h32] using hF4⟩,
              Or.inl hfvM⟩
          · have hdc' := lkTwoZoneCtor_mask_iff.mp hdcM
            obtain ⟨F3, hF3⟩ := liveCtor_field_cell64 hinvSub hdc' (i := 1) (by simp)
            obtain ⟨F4, hF4⟩ := liveCtor_field_cell64 hinvSub hdc' (i := 3) (by simp)
            dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hF3 hF4
            have h16 : dpM + BitVec.ofNat 64 (8 + 1 * 8) = dpM + 16#64 := rfl
            have h32 : dpM + BitVec.ofNat 64 (8 + 3 * 8) = dpM + 32#64 := rfl
            exact ⟨⟨F3, by simpa only [h16] using hF3⟩, ⟨F4, by simpa only [h32] using hF4⟩,
              Or.inr ⟨valEM, hfvM⟩⟩
        refine ⟨{ hashVal := fidM.hash, declPtr := dpM, fvarIdPtr := fidpM, fvarName := fidM } ::
            ndsTl,
          ⟨hcM'.1, hcM'.2.1, hSc,
           ⟨F1, by simpa only [show head + BitVec.ofNat 64 (8 + 0 * 8) = head + 8#64 from rfl,
             List.getElem_cons_zero] using hC0⟩,
           hFpC, liveNameIn_to_lkNameMemAt hinvSub hfidM',
           np, F2, by simpa only [show head + BitVec.ofNat 64 (8 + 1 * 8) = head + 16#64 from rfl,
             List.getElem_cons_succ, List.getElem_cons_zero] using hC1,
           hTlAt⟩, fun d hd hne => ?_⟩
        dsimp only [lkLctxChainLookup] at hd
        by_cases hEqFid : fidM = id
        · subst hEqFid; simp only [beq_self_eq_true, ↓reduceIte] at hd; subst hd
          refine ⟨typM, tyEM, hTypC, htyM', ?_, hFvCase⟩
          cases decl0 <;> simp [vLCtxLookupFVar]
        · have hbf : (fidM == id) = false := beq_eq_false_iff_ne.mpr hEqFid
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, ite_self] at hd
          obtain ⟨typ, tyE, hC, hL, ⟨eTl, heTl⟩, hF⟩ := hTlProp d hd hne
          refine ⟨typ, tyE, hC, hL, ?_, hF⟩
          cases decl0 <;> simp [vLCtxLookupFVar, hbf, heTl]
      have hDetFid : ∀ {dp0 fp0 : BitVec 64} {fid0 : LkName} {t0 : Nat} {os0 : List (BitVec 64)}
          {sc0 : List UInt8},
          dp0 = dpM → LkTwoZoneCtor H_sub LkPersistMap.empty dp0 t0 os0 sc0 →
          os0[1]? = some fp0 → LiveNameIn H_sub fp0 fid0 → fid0 = fidM := by
        intro dp0 fp0 fid0 t0 os0 sc0 hdp hc0 h1 hfn0; subst hdp
        rcases hdecM with ⟨_, _, _, hdcM, _⟩ | ⟨_, _, _, _, hdcM, _, _⟩
        · obtain ⟨_, hosD, _⟩ := hDet hc0 (lkTwoZoneCtor_mask_iff.mp hdcM)
          subst hosD; injection h1 with hfp; subst hfp; exact liveNameIn_func hwfSub hfn0 hfidM'
        · obtain ⟨_, hosD, _⟩ := hDet hc0 (lkTwoZoneCtor_mask_iff.mp hdcM)
          subst hosD; injection h1 with hfp; subst hfp; exact liveNameIn_func hwfSub hfn0 hfidM'
      cases decl0 with
      | vlam _ =>
        rcases hch0 with ⟨dp, np, _, fp, _, _, _, fid0, _, _, _, _, hNode, hdc, _, hFid, _, _,
          hfvEq, _, _, _, _, _, hChTl⟩
        obtain ⟨_, hosEq, _⟩ := hDet (lkTwoZoneCtor_mask_iff.mp hNode) hcM'
        injection hosEq with hdpEq hnpRest; injection hnpRest with hnpEq _
        have hfe := hDetFid hdpEq (lkTwoZoneCtor_mask_iff.mp hdc) rfl (liveNameIn_mask_iff.mp hFid)
        exact hStep hChTl hnpEq (hfvEq.trans (congrArg some hfe))
      | vlet _ _ =>
        rcases hch0 with ⟨dp, np, _, fp, _, _, _, _, fid0, _, _, _, _, hNode, hdc, _, hFid, _, _,
          _, hfvEq, _, _, _, _, _, _, _, _, _, hChTl⟩
        obtain ⟨_, hosEq, _⟩ := hDet (lkTwoZoneCtor_mask_iff.mp hNode) hcM'
        injection hosEq with hdpEq hnpRest; injection hnpRest with hnpEq _
        have hfe := hDetFid hdpEq (lkTwoZoneCtor_mask_iff.mp hdc) rfl (liveNameIn_mask_iff.mp hFid)
        exact hStep hChTl hnpEq (hfvEq.trans (congrArg some hfe))
  obtain ⟨nds, hchainAt, hProp⟩ := hChainAll Δ.entries dyn.head hchSem hstSem
  have hlcMem : ∃ Rctx,
      (lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆ Rctx) m := by
    unfold msTcFixedMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨Rctx, hRctx⟩ := hlcMem
  refine ⟨LiveNatIn H_sub, id, dyn.head, dyn.numIdx, cfg.pool, nds, Rctx,
    lkNatPairCompat_of_liveHeapInv hinvSub hSub.2.1, lkNameMemAt_det_of_wf hwfSub,
    liveNameIn_to_lkNameMemAt hinvSub hfidSub, hRctx, hchainAt, ?_⟩
  exact hQ (lkLctxChainLookup id.hash id nds) fun hne =>
    let ⟨typ, tyE, hCell, htySub, hInΔ, hFv⟩ := hProp _ rfl hne
    ⟨typ, tyE, hCell, hH ▸ liveExprIn_mask_iff.mpr htySub, hInΔ, hFv⟩

private theorem il_cachesValid_inc_transfer {bud env lkenv lps v pfx0 pfx idx0 idx fvSt
    H_sub H_sub' H_real H_real' roots R_pin cs}
    (hSub : LkHeapStrictSub H_sub H_real roots)
    (hSub' : ∀ p o, H_sub' p = some o → H_real' p = some o)
    (hextSub : H_sub ⊆_heap H_sub') (hwf' : LkHeapWf H_real') (hle : H_real ⊆_heap H_real')
    (hcsWf : SfMemSafeCachesWf H_real R_pin cs)
    (hRoots : ∀ q, 0 < sfTcCachesMapRc cs q + R_pin q → roots q)
    (hV : v2TcSemCachesValidB bud env lkenv lps v pfx0 pfx idx0 idx fvSt
      (lkHeapMaskTwoZone H_sub) cs) :
    v2TcSemCachesValidB bud env lkenv lps v pfx0 pfx idx0 idx fvSt
      (lkHeapMaskTwoZone H_sub') cs := by
  have hLeToSub : LkHeapLeOn (HeapReach H_real roots) H_real H_sub := fun p o hr hp =>
    ⟨o, hSub.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩
  have hBack : ∀ p e, HeapReach H_real roots p → (∃ e0, LiveExprIn H_real p e0) →
      LiveExprIn (lkHeapMaskTwoZone H_sub') p e → LiveExprIn (lkHeapMaskTwoZone H_sub) p e := by
    intro p e hr ⟨e0, he0⟩ he2
    have he0' := liveExprIn_mono hle he0
    have he2' := liveExprIn_mono
      (fun q o _ hq => ⟨o, hSub' q o hq, rfl, rfl, rfl, rfl⟩) (liveExprIn_mask_iff.mp he2)
    have hEq := liveExprIn_func hwf' he2' he0'; subst hEq
    exact liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLeToSub (heapClosed_reach _ _) hr he0)
  have hFwd : ∀ p e, LiveExprIn (lkHeapMaskTwoZone H_sub) p e →
      LiveExprIn (lkHeapMaskTwoZone H_sub') p e := fun p e he1 =>
    liveExprIn_mask_iff.mpr (liveExprIn_mono hextSub (liveExprIn_mask_iff.mp he1))
  rcases hcsWf with ⟨_, _, hs0, _, _, hs1, _, _, hs2, _, _, hs3, _, _, hs4,
    _, _, hp0, hpr0, _, _, hp1, hpr1, _⟩
  refine v2TcSemCachesValidB_transfer ?_ ?_ hV
  · intro e he hst
    have hPos : 0 < sfTcCachesMapRc cs e.key ∧ 0 < sfTcCachesMapRc cs e.val ∧
        (∃ k0, LiveExprIn H_real e.key k0) ∧ (∃ v0, LiveExprIn H_real e.val v0) := by
      simp only [List.mem_append] at he
      rcases he with (((h0 | h1) | h2) | h3) | h4
      · obtain ⟨k0, v0, hk0, hv0⟩ := hs0 e h0 hst; obtain ⟨p1, p2⟩ := sfMapSlotRc_pos_of_mem h0 hst
        exact ⟨by unfold sfTcCachesMapRc; omega, by unfold sfTcCachesMapRc; omega,
          ⟨k0, hk0⟩, ⟨v0, hv0⟩⟩
      · obtain ⟨k0, v0, hk0, hv0⟩ := hs1 e h1 hst; obtain ⟨p1, p2⟩ := sfMapSlotRc_pos_of_mem h1 hst
        exact ⟨by unfold sfTcCachesMapRc; omega, by unfold sfTcCachesMapRc; omega,
          ⟨k0, hk0⟩, ⟨v0, hv0⟩⟩
      · obtain ⟨k0, v0, hk0, hv0⟩ := hs2 e h2 hst; obtain ⟨p1, p2⟩ := sfMapSlotRc_pos_of_mem h2 hst
        exact ⟨by unfold sfTcCachesMapRc; omega, by unfold sfTcCachesMapRc; omega,
          ⟨k0, hk0⟩, ⟨v0, hv0⟩⟩
      · obtain ⟨k0, v0, hk0, hv0⟩ := hs3 e h3 hst; obtain ⟨p1, p2⟩ := sfMapSlotRc_pos_of_mem h3 hst
        exact ⟨by unfold sfTcCachesMapRc; omega, by unfold sfTcCachesMapRc; omega,
          ⟨k0, hk0⟩, ⟨v0, hv0⟩⟩
      · obtain ⟨k0, v0, hk0, hv0⟩ := hs4 e h4 hst; obtain ⟨p1, p2⟩ := sfMapSlotRc_pos_of_mem h4 hst
        exact ⟨by unfold sfTcCachesMapRc; omega, by unfold sfTcCachesMapRc; omega,
          ⟨k0, hk0⟩, ⟨v0, hv0⟩⟩
    have hrk : HeapReach H_real roots e.key := TwoZoneReach.root (hRoots e.key (by omega))
    have hrv : HeapReach H_real roots e.val := TwoZoneReach.root (hRoots e.val (by omega))
    exact ⟨fun kE hk2 => hBack _ _ hrk hPos.2.2.1 hk2,
      fun vE hv2 => hBack _ _ hrv hPos.2.2.2 hv2, fun rE hrE => hFwd _ _ hrE⟩
  · intro e he hst
    have hPin : HeapReach H_real (rcSupp R_pin) e.a ∧ HeapReach H_real (rcSupp R_pin) e.b ∧
        (∃ a0, LiveExprIn H_real e.a a0) ∧ (∃ b0, LiveExprIn H_real e.b b0) := by
      rcases List.mem_append.mp he with h0 | h1
      · obtain ⟨a0, b0, ha0, hb0⟩ := hp0 e h0 hst
        exact ⟨(hpr0 e h0 hst).1, (hpr0 e h0 hst).2, ⟨a0, ha0⟩, ⟨b0, hb0⟩⟩
      · obtain ⟨a0, b0, ha0, hb0⟩ := hp1 e h1 hst
        exact ⟨(hpr1 e h1 hst).1, (hpr1 e h1 hst).2, ⟨a0, ha0⟩, ⟨b0, hb0⟩⟩
    have hra := heapReach_mono_root (fun q hq => hRoots q (by unfold rcSupp at hq; omega)) _ hPin.1
    have hrb :=
      heapReach_mono_root (fun q hq => hRoots q (by unfold rcSupp at hq; omega)) _ hPin.2.1
    exact ⟨fun aE ha2 => hBack _ _ hra hPin.2.2.1 ha2,
      fun bE hb2 => hBack _ _ hrb hPin.2.2.2 hb2⟩

private theorem il_setErr_dn_spec {ro : RoState} {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt
    dyn H R A F Δ k code dn m} {Q : Post []}
    (hm : v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hcode : code ≠ 0#32) (hdn : LkLiveObjAtH H dn)
    (hQ : ∀ dyn' H' m', LkHeapExt H H' →
      dyn'.head = dyn.head → dyn'.numIdx = dyn.numIdx → dyn'.fl = dyn.fl →
      dyn'.recD = dyn.recD → dyn'.maxRecD = dyn.maxRecD → dyn'.er = dyn.er →
      dyn'.lpP = dyn.lpP →
      v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn'
        H' R A F Δ k m' → Q () m') :
    lkTcSetErrSpec (cfg.tc, code, 0#64, 0#64, dn, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd10, hd20, hd30, hlen,
    hch, hlp, hng, hngIdx, hmem,
    hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  have hmOrig : v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R A F Δ k m :=
    ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
      hH, by ext k; simp, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC,
      hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd10, hd20,
      hd30, hlen, hch, hlp, hng, hngIdx, hmem,
      hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  dsimp only [lkTcSetErrSpec]
  have h76 : cfg.tc + 72#64 + 4#64 = cfg.tc + 76#64 := by rw [BitVec.add_assoc]; rfl
  have h80 : cfg.tc + 72#64 + 8#64 = cfg.tc + 80#64 := by rw [BitVec.add_assoc]; rfl
  have h88 : cfg.tc + 72#64 + 16#64 = cfg.tc + 88#64 := by rw [BitVec.add_assoc]; rfl
  have h96 : cfg.tc + 72#64 + 24#64 = cfg.tc + 96#64 := by rw [BitVec.add_assoc]; rfl
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  have hTcUnf : (lkKernelDiagMem (cfg.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
      (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
       cell64 cfg.tc cfg.st ⋆ lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
       cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆ cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
       cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
       cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆ cell64 (cfg.tc + 64#64) dyn.fl ⋆
       cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
       cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
       cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
       cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
       Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m := by
    unfold msTcFixedMem lkTypeCheckerMem at hmem; fperm hmem
  refine ⟨dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _, hTcUnf, ?_⟩
  by_cases herrNe : dyn.err ≠ 0#32
  · rw [ite_eq_left herrNe]; exact hQ dyn H m (LkHeapExt.refl H) rfl rfl rfl rfl rfl rfl rfl hmOrig
  · rw [ite_eq_right herrNe]
    have herrZ : dyn.err = 0#32 := Classical.not_not.mp herrNe
    obtain ⟨hd1z, hd2z, hd3z⟩ := herr0 herrZ
    intro m1 hm1
    rw [hd1z, hd2z, hd3z] at hm1
    rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64),
        ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
    by_cases hdn0 : dn = 0#64
    · rw [ite_eq_right (by rw [hdn0]; decide)]
      let dyn' : SfTcDyn := { dyn with err := code, d1 := 0#64, d2 := 0#64, dn := 0#64 }
      have hLocEq : (fun p => (msLocRc dyn' cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p) =
          fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p := by
        funext p; dsimp only [msLocRc, diagRc, dyn']; rw [hd1z, hd2z, hd3z]
      exact hQ dyn' H m1 (LkHeapExt.refl H) rfl rfl rfl rfl rfl rfl rfl
        ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
         hH, by ext k; simp, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hLocEq.symm ▸ hSub,
         hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz,
         hLocEq.symm ▸ hrc, hLocEq.symm ▸ hLive, hcsWf, hfl, fun hc => absurd hc hcode,
         Or.inl rfl, Or.inl rfl, Or.inl rfl, hlen, hch, hlp, hng, hngIdx,
         by unfold msTcFixedMem lkTypeCheckerMem; dsimp only [dyn']; fperm hm1,
         hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
    · rw [ite_eq_left hdn0]
      let dyn0 : SfTcDyn := { dyn with err := code, d1 := 0#64, d2 := 0#64, dn := 0#64 }
      let dyn' : SfTcDyn := { dyn with err := code, d1 := 0#64, d2 := 0#64, dn := dn }
      have hLoc0 : (fun p => (msLocRc dyn0 cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p) =
          fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p := by
        funext p; dsimp only [msLocRc, diagRc, dyn0]; rw [hd1z, hd2z, hd3z]
      have hSt0 : LkAlgHeapInvLe cfg.M H_real
          (fun p => (msLocRc dyn0 cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p) := by
        rw [hLoc0]; exact v2AlgLe_of_parts hwf hnd hmd hmpz hmpzLe hcsSz hrc hLive
      have hdnRaw : LkLiveObjAtH H_sub dn := lkLiveObjAtH_mask_iff.mp (hH ▸ hdn)
      have hdnR : LkLiveObjAtH H_real dn :=
        lkLiveObjAtH_mono_on (S := fun _ => True) (lkHeapStrictSub_le hSub).to_on trivial hdnRaw
      have hm1' : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
          (msTcFixedMem cfg dyn0 ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m1 := by
        unfold msTcFixedMem lkTypeCheckerMem; dsimp only [dyn0]; fperm hm1
      have hpayWf0 := v2Sem_twoZoneExt_payWf hm1'
      refine lkAlgLe_inc hSt0 hdnR hm1' fun m2 hle1 hSt1 hm2 => ?_
      have hEq1 : rcAdd1 (fun p => (msLocRc dyn0 cs R_pin ngPfx p + R_ext p) +
            rcFull cfg.R_env R p) dn =
          fun p => (msLocRc dyn' cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p := by
        funext p; by_cases hp : p = dn <;>
          simp only [msLocRc, diagRc, rcUnitOpt, rcAdd1, rcUnit, dyn0, dyn', ite_eq_right hdn0,
            hp, ↓reduceIte] <;> omega
      have hSt1' : LkAlgHeapInvLe cfg.M (H_real.incAtN dn 1)
          (fun p => (msLocRc dyn' cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p) :=
        hEq1 ▸ hSt1
      have hB1' : LkHeapMpzBoundWfOnReach (H_real.incAtN dn 1)
          (rcSupp (fun p => (msLocRc dyn' cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p)) :=
        hEq1 ▸ v2Sem_mpzOnReach_incAtN (hLoc0.symm ▸ hSub) hwf hpayWf0 hmpzLe hdnRaw
      let H_sub' := lkHeapUnionReach H_sub (H_real.incAtN dn 1)
        (rcSupp (fun p => (msLocRc dyn' cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p))
      have hSub' := lkHeapUnionReach_strictSub (hLoc0.symm ▸ hSub) hnd hSt1'.1 hle1 hB1'
      have hextSub : LkHeapExt H_sub H_sub' :=
        lkHeapUnionReach_ext (hLoc0.symm ▸ hSub) (lkHeapExt_of_incAtN H_real dn)
      have hextM : LkHeapExt H (lkHeapMaskTwoZone H_sub') := by
        rw [hH]; exact lkHeapExt_mask hextSub
      have hLiveEnv0 : ∀ q, rcSupp cfg.R_env q → LkLiveObjAtH H_real q := fun q hq =>
        hLive q (by unfold rcSupp at hq ⊢; unfold rcFull; dsimp only; omega)
      have hm2Cell : (cell64 (cfg.tc + 96#64) 0#64 ⋆
          (LkTwoZoneExtInv cfg.rt (H_real.incAtN dn 1) LkPersistMap.empty (allocMapUnion A_base A) ⋆
           cell64 cfg.tc cfg.st ⋆ lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
           cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆
           cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
           cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
           cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆ cell64 (cfg.tc + 64#64) dyn.fl ⋆
           cell (t := i32) (cfg.tc + 72#64) code ⋆ cell (t := i32) (cfg.tc + 76#64) dyn.pad ⋆
           cell64 (cfg.tc + 80#64) 0#64 ⋆ cell64 (cfg.tc + 88#64) 0#64 ⋆
           cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
           cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
           cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
           cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
           Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m2 := by
        unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm2
        rw [h76, h80, h88, h96] at hm2; fperm hm2
      refine ⟨0#64, _, hm2Cell, fun m3 hm3 => ?_⟩
      have hm3' : (LkTwoZoneExtInv cfg.rt (H_real.incAtN dn 1) LkPersistMap.empty
          (allocMapUnion A_base A) ⋆
          (msTcFixedMem cfg dyn' ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m3 := by
        unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem; dsimp only [dyn']
        rw [h76, h80, h88, h96]; fperm hm3
      have hsem8' := il_cachesValid_inc_transfer hSub hSub'.1 hextSub.1 hSt1'.1 hle1 hcsWf
        (fun q hq => by unfold rcSupp msLocRc; dsimp only; omega) hsem8
      exact hQ dyn' (lkHeapMaskTwoZone H_sub') m3 hextM rfl rfl rfl rfl rfl rfl rfl
        ⟨H_sub', mF, mExt, mEnv, H_real.incAtN dn 1, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
         nodes, rfl, by ext k; simp, hmF, hAF, hFr, extMono hle1.to_on hmExt,
         sfEnvCovPinned_mono_on hnd hLiveEnv0 hle1.to_on hmEnv, hRaw, hSub',
         hdisjRE, hdisjRC, hdisjEC, hdisjBA,
         hSt1'.1, hSt1'.2.1, hSt1'.2.2.1, hSt1'.2.2.2.1, hSt1'.2.2.2.2.1, hSt1'.2.2.2.2.2.1,
         hSt1'.2.2.2.2.2.2.1, hSt1'.2.2.2.2.2.2.2,
         sfMemSafeCachesWf_mono_on hnd (fun q hq => hLive q (by
           unfold rcSupp at hq ⊢; unfold msLocRc; dsimp only at hq ⊢; omega)) hle1.to_on hcsWf,
         hfl, fun hc => absurd hc hcode,
         Or.inl rfl, Or.inl rfl,
         lkLiveObjAtH_mono_on (S := fun _ => True) hle1.to_on trivial hdnR,
         hlen, liveLctxChainMemSafe_mono_on hle1.to_on (fun _ _ _ _ => trivial) trivial hch,
         hlp.imp id (fun ⟨lps', hlps', h1r⟩ => ⟨lps', liveLpsIn_mono hle1 hlps',
           h1r.imp id (fun hR => heapReach_mono_le_sub hle1 _ hR)⟩),
         liveNameIn_mono hle1 hng, hngIdx, hm3',
         hsem1, hsem2, hsem3, hsem4,
         liveVLCtxChainWfCastB_mono_on (S := fun _ => True)
           (lkHeapLeOn_mask hextSub.1.to_on) (fun _ _ _ _ => trivial) trivial hsem5,
         hsem6,
         hsem7.imp id (fun hL => liveLpsIn_mono (lkHeapLeOn_mask hextSub.1.to_on) hL),
         hsem8',
         v2LiveVLCtxMatchesStore_mono_on (S := fun _ => True) (fun _ _ _ _ => trivial)
           (lkHeapLeOn_mask hextSub.1.to_on) trivial hsem9⟩

public section

/-- Exact-RC `lk_tc_check_level` returning
`r ≠ 0#32 → dyn.lpP ≠ 0#64 → ∃ u', lkLevelToVLevel lps uE = some u'`! -/
theorem v2Sem_checkLevel_ne0_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k u uE m} {Q : Post [i32]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hu : LiveLevelIn H u uE)
    (hQ : ∀ r dyn' H' m', LkHeapExt H H' →
      dyn'.head = dyn.head → dyn'.numIdx = dyn.numIdx → dyn'.fl = dyn.fl →
      dyn'.recD = dyn.recD → dyn'.maxRecD = dyn.maxRecD → dyn'.er = dyn.er →
      dyn'.lpP = dyn.lpP →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn' H' R A F Δ k m') →
      (r ≠ 0#32 → dyn.lpP ≠ 0#64 → ∃ u', lkLevelToVLevel lps uE = some u') →
      Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_check_level" [i64, i64] [i32]
      (cfg.tc, u, ()) m Q (fun _ _ _ _ => False) := by
  have hCheckMem :
      ⟨"lk_tc_check_level", [i64, i64], [i32],
        TypeChecker.EngineWpState2.lkTcCheckLevelSpec lkLevelCheckStructuralLeSpec, false⟩ ∈
      UnivMpzBoundLeEnv.sfMpzBoundLeExtraSpecs := by
    unfold UnivMpzBoundLeEnv.sfMpzBoundLeExtraSpecs
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  apply UnivMpzBoundLeEnv.sfMpzBoundLe_lift_extra hCheckMem
  dsimp only [TypeChecker.EngineWpState2.lkTcCheckLevelSpec, lkCps]
  have hmNR := v2Sem_drop_ro hm
  rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem,
    hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  refine ⟨dyn.lpP, _, by unfold msTcFixedMem lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
  by_cases hlp0 : dyn.lpP = 0#64
  · rw [ite_eq_left hlp0]
    exact hQ 1#32 dyn H m (LkHeapExt.refl H) rfl rfl rfl rfl rfl rfl rfl
      (fun hD' => v2Sem_add_ro hmNR hD') (fun _ hne => absurd hlp0 hne)
  · rw [ite_eq_right hlp0]
    have hlpsSub : LiveLpsIn H_sub dyn.lpP lps := liveLpsIn_mask_iff.mp (hsem7.resolve_left hlp0)
    have hlpsR : LiveLpsIn H_real dyn.lpP lps := liveLpsIn_mono (lkHeapStrictSub_le hSub) hlpsSub
    refine ⟨cfg.st, cfg.rt, cfg.pool, _,
      by unfold msTcFixedMem lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
    dsimp only [lkLevelCheckStructuralLeSpec]
    have hExtFr := msReachEx_extFramed (cfg := cfg) (H_real := H_real) (dyn := dyn)
      (ngPfx := ngPfx) (ngIdx := ngIdx) hRaw (extFramed hmExt) hcsWf hFr
    have huSub : LiveLevelIn H_sub u uE := liveLevelIn_mask_iff.mp (hH ▸ hu)
    have huNb : LkLevelNatsBound uE := liveLevelIn_to_natsBound hSub.2.1 huSub
    have huR : LiveLevelIn H_real u uE := liveLevelIn_mono (lkHeapStrictSub_le hSub) huSub
    have hlpsNb : ∀ nm ∈ lps, LkNameNatsBound nm := by
      suffices ∀ (xs : List LkName) (p : BitVec 64), LiveLpsIn H_sub p xs →
          ∀ nm ∈ xs, LkNameNatsBound nm from this lps dyn.lpP hlpsSub
      intro xs; induction xs with
      | nil => intro _ _ _ h; cases h
      | cons nm rest ih =>
        intro p hlpP x hx
        rcases hlpP with ⟨np, tp, _, hnm, htr⟩
        rcases List.mem_cons.mp hx with rfl | htl
        · exact liveNameIn_to_natsBound hSub.2.1 hnm
        · exact ih tp htr x htl
    refine ⟨cfg.rtNe, H_real, uE, lps, allocMapUnion A_base A,
      msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF,
      hmpzLe,
      hcsSz, huR, hlpsR, huNb, hlpsNb, hExtFr, hmem,
      fun undef m1 hPar hUndef hm1 => ?_⟩
    have hm1NR : v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt
        dyn H R A F Δ k m1 :=
      ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
       hH, by ext k; simp, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC,
       hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3,
       hlen, hch, hlp, hng, hngIdx, hm1,
       hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
    by_cases hu0 : undef = 0#64
    · rw [ite_eq_left hu0]
      exact hQ 1#32 dyn H m1 (LkHeapExt.refl H) rfl rfl rfl rfl rfl rfl rfl
        (fun hD' => v2Sem_add_ro hm1NR hD') fun _ _ => lkLevelToVLevel_of_paramsIn (hPar hu0)
    · rw [ite_eq_right hu0]
      have hFail0 : ∀ {dn' : BitVec 64} {H1 : LkHeapMap}
          (he1 : LkHeapExt H H1)
          (hm1' : v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt
            dyn H1 R A F Δ k m1)
          (hdn' : LkLiveObjAtH H1 dn') (code : BitVec 32), code ≠ 0#32 →
          lkTcSetErrSpec (cfg.tc, code, 0#64, 0#64, dn', ()) m1
            (fun () m2 => Q (0#32, ()) m2) (fun _ _ _ _ => False) :=
        fun {dn' H1} he1 hm1' hdn' code hc =>
          il_setErr_dn_spec (extInv := extInv) hm1' extMono hc hdn'
            fun dyn2 H2 m2 he2 h1 h2 h3 h4 h5 h6 h7 hm2 =>
              hQ 0#32 dyn2 H2 m2 (LkHeapExt.trans he1 he2) h1 h2 h3 h4 h5 h6 h7
                (fun hD2 => v2Sem_add_ro hm2 hD2) (fun h => absurd rfl h)
      by_cases hu2 : undef = 2#64
      · rw [ite_eq_left hu2]
        exact hFail0 (LkHeapExt.refl H) hm1NR (Or.inl rfl) _ (by decide)
      · rw [ite_eq_right hu2]
        by_cases hu4 : undef = 4#64
        · rw [ite_eq_left hu4]
          exact hFail0 (LkHeapExt.refl H) hm1NR (Or.inl rfl) _ (by decide)
        · rw [ite_eq_right hu4]
          by_cases hu6 : undef = 6#64
          · rw [ite_eq_left hu6]
            exact hFail0 (LkHeapExt.refl H) hm1NR (Or.inl rfl) _ (by decide)
          · rw [ite_eq_right hu6]
            rcases hUndef hu0 with h | h | h | hsc | ⟨hL, nm, hnmR, hnmNb⟩
            · exact absurd h hu2
            · exact absurd h hu4
            · exact absurd h hu6
            · exact hFail0 (LkHeapExt.refl H) hm1NR (Or.inr (Or.inl hsc)) _ (by decide)
            · let R_tot0 := fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) +
                rcFull cfg.R_env R q
              let roots' : BitVec 64 → Prop := fun q => rcSupp R_tot0 q ∨ undef = q
              have hBaug : LkHeapMpzBoundWfOnReach H_real roots' :=
                UnivMpzBoundLeNats.lkHeapMpzBoundWfOnReach_or
                  (UnivMpzBoundLeBase.lkHeapStrictSub_to_mpzOnReach hSub hmpzLe)
                  (UnivMpzBoundLeNats.liveNameIn_natsBound_mpzOnReach hwf hmpzLe hnmR hnmNb)
              let H_aug := lkHeapUnionReach H_sub H_real roots'
              have hSubAugAll := lkHeapUnionReach_strictSub hSub hnd hwf (LkHeapLe.refl H_real)
                hBaug
              have hSubAug : LkHeapStrictSub H_aug H_real (rcSupp R_tot0) :=
                ⟨hSubAugAll.1, hSubAugAll.2.1, hSubAugAll.2.2.1,
                  fun p o hr hp => hSubAugAll.2.2.2 p o
                    (heapReach_mono_root (fun _ hq => Or.inl hq) p hr) hp⟩
              have hextAugSub : LkHeapExt H_sub H_aug :=
                lkHeapUnionReach_ext hSub (LkHeapExt.refl H_real)
              have hextAugM : LkHeapExt H (lkHeapMaskTwoZone H_aug) := by
                rw [hH]; exact lkHeapExt_mask hextAugSub
              have hsem8Aug := il_cachesValid_inc_transfer hSub hSubAug.1 hextAugSub.1 hwf
                (LkHeapLe.refl H_real) hcsWf
                (fun q hq => by unfold rcSupp msLocRc; dsimp only; omega) hsem8
              have hm1Aug : v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v
                  pfx0 ng0 fvSt dyn (lkHeapMaskTwoZone H_aug) R A F Δ k m1 :=
                ⟨H_aug, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
                 nodes, rfl, by ext k; simp, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSubAug, hdisjRE,
                 hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf,
                 hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, hm1,
                 hsem1, hsem2, hsem3, hsem4,
                 liveVLCtxChainWfCastB_mono_on (S := fun _ => True)
                   (lkHeapLeOn_mask hextAugSub.1.to_on) (fun _ _ _ _ => trivial) trivial hsem5,
                 hsem6,
                 hsem7.imp id (fun hL0 =>
                   liveLpsIn_mono (lkHeapLeOn_mask hextAugSub.1.to_on) hL0),
                 hsem8Aug,
                 v2LiveVLCtxMatchesStore_mono_on (S := fun _ => True) (fun _ _ _ _ => trivial)
                   (lkHeapLeOn_mask hextAugSub.1.to_on) trivial hsem9⟩
              have huLive : LkLiveObjAtH (lkHeapMaskTwoZone H_aug) undef := by
                apply lkLiveObjAtH_mask_iff.mpr
                rcases hL with h0 | hsc | ⟨ou, hou⟩
                · exact Or.inl h0
                · exact Or.inr (Or.inl hsc)
                · exact Or.inr (Or.inr ⟨ou, hSubAugAll.2.2.2 undef ou
                    (TwoZoneReach.root (Or.inr rfl)) hou⟩)
              exact hFail0 hextAugM hm1Aug huLive _ (by decide)

private theorem il_vLookup_levelWF {U : Nat} {Γ : List VExpr} {i : Nat} {A : VExpr}
    (hΓ : ∀ B ∈ Γ, B.LevelWF U) (h : VLookup Γ i A) : A.LevelWF U := by
  induction h with
  | zero => exact VExpr.levelWF_liftN (hΓ _ List.mem_cons_self)
  | succ _ ih => exact VExpr.levelWF_liftN (ih fun x hx => hΓ x (List.mem_cons_of_mem _ hx))

private theorem il_ctxWfCastB_levelWF {bud env U v Γ}
    (hwf : UnivMetaIndPreserveCrWf.CtxWfCastB (fun k => k ≤ 8) bud env
      (fun _ _ _ _ _ _ => False) U v Γ) : ∀ B ∈ Γ, B.LevelWF U := by
  induction hwf with
  | nil => intro _ h; cases h
  | cons _ _ hA ih =>
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hTl
    · exact (UnivTcFullCicSound.isDefEqCastB_levelWF hA).1
    · exact ih B hTl

private theorem il_isDefEqCastB_levelWF_type {bud env U v} :
    ∀ {Γ : List VExpr} {e1 e2 T : VExpr},
      (∀ B ∈ Γ, B.LevelWF U) →
      IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ e1 e2 T →
      T.LevelWF U := by
  intro Γ e1 e2 T hΓ h
  induction h with
  | bvar hl => exact il_vLookup_levelWF hΓ hl
  | symm _ ih | trans _ _ ih _ | eta _ _ _ ih _ | lam_congr_dom _ _ _ _ ih =>
    exact ih hΓ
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
  | extra _ _ hwf _ => exact VExpr.levelWF_instL _ hwf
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

private theorem il_liveNameIn_liveObjAtH {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous => exact Or.inr (Or.inl (by rw [h]; decide))
  | str _ _ =>
    rcases h with ⟨_, _, hc, _, _⟩
    rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | num _ _ =>
    rcases h with ⟨_, _, hc, _, _⟩
    rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

private theorem il_listLen_lt_2p64 {α : Type} {H : LkHeapMap} {Rel : α → BitVec 64 → Prop}
    (hRelDet : ∀ p a b, Rel a p → Rel b p → a = b) :
    ∀ {xs : List α} {p : BitVec 64}, LkListRealizes H LkPersistMap.empty Rel xs p →
      xs.length < 2 ^ 64 := by
  have hDet : ∀ {xs ys : List α} {q : BitVec 64},
      LkListRealizes H LkPersistMap.empty Rel xs q →
      LkListRealizes H LkPersistMap.empty Rel ys q → xs = ys := by
    intro xs; induction xs with
    | nil =>
      intro ys q h1 h2; cases ys with
      | nil => rfl
      | cons _ _ => rcases h2 with ⟨_, _, hc, _⟩; rw [h1] at hc; exact absurd hc.2.1 (by decide)
    | cons a rest ih =>
      intro ys q ⟨hd1, tl1, hc1, ha1, ht1⟩ h2
      cases ys with
      | nil => rw [h2] at hc1; exact absurd hc1.2.1 (by decide)
      | cons b rest2 =>
        rcases h2 with ⟨hd2, tl2, hc2, ha2, ht2⟩
        have hEq : [hd1, tl1] = [hd2, tl2] := by
          rcases hc1 with ⟨_, _, ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hp, _⟩⟩
          · rcases hc2 with ⟨_, _, ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hp, _⟩⟩
            · rw [ho1] at ho2; injection ho2 with hO; subst hO
              rw [hp1] at hp2; exact (LkObjPayload.ctor.inj hp2).1
            · cases hp
          · cases hp
        simp only [List.cons.injEq, and_true] at hEq
        rw [hRelDet hd1 a b ha1 (hEq.1 ▸ ha2), ih ht1 (hEq.2 ▸ ht2)]
  have hNodes : ∀ {xs : List α} {q : BitVec 64},
      LkListRealizes H LkPersistMap.empty Rel xs q →
      ∃ ps : List (BitVec 64), ps.length = xs.length ∧ ps.Nodup ∧ (∀ x ∈ ps, x ≠ 0#64) ∧
        ∀ x ∈ ps, ∃ sub : List α, LkListRealizes H LkPersistMap.empty Rel sub x ∧
          sub.length ≤ xs.length := by
    intro xs; induction xs with
    | nil => intro _ _; exact ⟨[], rfl, .nil, (fun _ h => by cases h), fun _ h => by cases h⟩
    | cons a rest ih =>
      intro q ⟨hd, tl, hc, ha, ht⟩
      obtain ⟨ps, hlen, hnd, hne, hsub⟩ := ih ht
      have hqNot : q ∉ ps := by
        intro hmem; obtain ⟨sub, hsubR, hsubL⟩ := hsub q hmem
        have hEq := hDet (xs := a :: rest) ⟨hd, tl, hc, ha, ht⟩ hsubR
        rw [← hEq] at hsubL; simp at hsubL; omega
      refine ⟨q :: ps, by simp [hlen], List.nodup_cons.mpr ⟨hqNot, hnd⟩,
        fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hc.1) (hne x),
        fun x hx => (List.mem_cons.mp hx).elim
          (fun h => h ▸ ⟨a :: rest, ⟨hd, tl, hc, ha, ht⟩, Nat.le_refl _⟩)
          (fun hm => let ⟨sub, hr, hl⟩ := hsub x hm; ⟨sub, hr, by simp; omega⟩)⟩
  intro xs p hr
  obtain ⟨ps, hlen, hnd, hne, _⟩ := hNodes hr
  exact hlen ▸ UnivTcWhnfDeepWpInstBase.nodup_bv64_nonzero_len_lt hnd hne

private theorem il_listLength_lps_exact {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k p xs m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hxs : LiveLpsIn H p xs)
    (hQ : ∀ r : BitVec 64, r.toNat = xs.length → Q (r, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_list_length" [i64] [i64] (p, ()) m Q (fun _ _ _ _ => False) := by
  have hwf0 := v2Sem_to_heapWf hm
  rcases hm with ⟨H_sub, _, _, _, _, _, _, _, _, _, _, _, _, hH, _, _, _, _, _, _, _,
    hSub, _, _, _, _, _, _, _, _, _, hcsSz, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem, _⟩
  have hinvSub := UnivMpzBoundLeCache.lkLiveHeapInv_of_sub
    (lkTwoZoneExt_to_liveHeapInv hmem hcsSz) hSub.1
  have hlt : xs.length < 2 ^ 64 := il_listLen_lt_2p64
    (Rel := LkName.Realizes H LkPersistMap.empty)
    (fun _ _ _ h1 h2 => liveNameIn_func hwf0 h1 h2) hxs
  exact sfMpzBoundLe_lift_asm
    (UnivTcFullAssemblyWpBase.sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_listLength _ _ _ _
    ⟨xs.length,
     UnivTcDefEqDeltaWpBase.liveList_lkListChainAt hinvSub (liveLpsIn_mask_iff.mp (hH ▸ hxs)),
     hQ (BitVec.ofNat 64 xs.length) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt])⟩

private theorem il_listLength_lvls_exact {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k p xs m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hxs : LiveLvlsIn H p xs)
    (hQ : ∀ r : BitVec 64, r.toNat = xs.length → Q (r, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_list_length" [i64] [i64] (p, ()) m Q (fun _ _ _ _ => False) := by
  have hwf0 := v2Sem_to_heapWf hm
  rcases hm with ⟨H_sub, _, _, _, _, _, _, _, _, _, _, _, _, hH, _, _, _, _, _, _, _,
    hSub, _, _, _, _, _, _, _, _, _, hcsSz, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem, _⟩
  have hinvSub := UnivMpzBoundLeCache.lkLiveHeapInv_of_sub
    (lkTwoZoneExt_to_liveHeapInv hmem hcsSz) hSub.1
  have hlt : xs.length < 2 ^ 64 := il_listLen_lt_2p64
    (Rel := LkLevel.Realizes H LkPersistMap.empty)
    (fun _ _ _ h1 h2 => liveLevelIn_func hwf0 h1 h2) hxs
  exact sfMpzBoundLe_lift_asm
    (UnivTcFullAssemblyWpBase.sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_listLength _ _ _ _
    ⟨xs.length,
     UnivTcDefEqDeltaWpBase.liveList_lkListChainAt hinvSub
       (UnivMpzBoundLeReach.liveLvlsIn_mask_iff.mp (hH ▸ hxs)),
     hQ (BitVec.ofNat 64 xs.length) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt])⟩

/-- Rank 1 (`kBudget 0 k 1 0`): `lean__tc_infer_fvar` directly on `v2TcSemInvB`! -/
theorem v2Rank_inferFvar {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext}
    (hM0 : cfg.M = 0) (hUses : EnvUsesOnlyDeclared env)
    (hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env) (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv)
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    {fvSt dyn H R A F Δ k io e id m Q}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hFv7 : v2FvStSort7 lps v fvSt)
    (he : LiveExprIn H e (.fvar id))
    (hQ : ∀ ok r err dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt dyn dyn' R H H' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn'
        H' (if ok = true then rcAdd1 R r else R) A F Δ k m' →
      (ok = true → ∃ tyE, LiveExprIn H' r tyE ∧
        v2SemInferRel bud env cfg.lkenv lps v fvSt io (.fvar id) tyE) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 1 0) "lean__tc_infer_fvar" t3 tExpE
      (cfg.rt, cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lean__tc_infer_fvar ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hEq : kBudget 0 k 1 0 = (kBudget 0 k 1 0 - 1) + 1 := by simp [kBudget]
  rw [hEq]; refine lkTcFullRecEnv_core_intro hFn ?_
  dsimp only [lkTcCoreStepEnv, leanTcInferFvarSpec, cCall1, cGet, cInc]
  refine v2_cCall_clean (ex := Extern.mk "lk_lctx_find_decl_fvar" t2 [i64])
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
    (il_lctxFindDecl_store_ok hm he fun d hd _ => ?_)
  dsimp only
  by_cases hd0 : d = 0#64
  · rw [ite_eq_left hd0]
    exact v2_mTcFail (extInv := extInv) hClean extMono hm (by decide) (liveExprIn_liveObjAtH he)
      (Or.inl rfl) (Or.inl rfl) fun ec H1 m1 dyn1 hext1 hdy1 hm1 =>
      hQ false 0#64 ec dyn1 H1 m1
        ⟨fun _ _ h => h, fun _ _ h _ => h, msStep_of_heapExt hext1,
         hdy1.1, hdy1.2.1, hdy1.2.2.2.1, hdy1.2.2.2.2.1, hdy1.2.2.2.2.2.1⟩ hm1 fun h => by cases h
  · rw [ite_eq_right hd0]
    obtain ⟨typ, tyE, ⟨R0, hCell⟩, htyL, hInΔ, hFv⟩ := hd hd0
    refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
      (sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.ctorGet_has _ _ _ _
        ⟨typ, R0, by
          have h32 : d + 8#64 + ((3#32 : BitVec 32).setWidth 64 <<< 3) = d + 32#64 := by
            rw [BitVec.add_assoc]; rfl
          rw [h32]; exact hCell, fun _ => ?_⟩)
    dsimp only
    refine v2_cCall_clean (ex := Extern.mk "lk_inc" t1 [])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
      (v2Sem_inc_ok hm extMono (liveExprIn_liveObjAtH htyL) fun H1 m1 hext1 hm1 hD1 => ?_)
    have hNoMdTy : lkExprNoMData tyE = true := by
      rcases hm with ⟨H_sub, _, _, _, H_real, _, _, _, _, _, _, _, _, hH, _, _, _, _, _, _, _,
        hSub, _, _, _, _, _, _, hmd, _⟩
      exact il_noMData_of_all_depth0 (fun p e0 he0 => Nat.le_zero.mp (hM0 ▸ (hmd p e0 he0).1))
        (liveExprIn_mono (lkHeapStrictSub_le hSub) (liveExprIn_mask_iff.mp (hH ▸ htyL)))
    have ⟨hNoTy, hlcTy⟩ : tcNoLitProjMData tyE = true ∧ lkExprLC tyE := by
      rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwfC, _, hcpC, _⟩
      obtain ⟨e', hlu⟩ := hInΔ
      rcases hFv with hC | ⟨valE, hL⟩
      · obtain ⟨hlc, _, ty', u, htrTy, _, _, hTyS⟩ := hcpC id (.cdecl tyE) e' hC hlu
        exact ⟨v2Tc4_noLitProjMData_of_hasType hUses hNoSh hLkNi hwfC hNoMdTy htrTy hTyS, hlc⟩
      · obtain ⟨hlc, _, _, _, ty', _, u, htrTy, _, _, _, hTyS, _⟩ :=
          hcpC id (.ldecl tyE valE) e' hL hlu
        exact ⟨v2Tc4_noLitProjMData_of_hasType hUses hNoSh hLkNi hwfC hNoMdTy htrTy hTyS, hlc⟩
    have hS7Ty : v2Sort7Type lps v tyE := by
      rcases hFv with hC | ⟨valE, hL⟩
      · exact hFv7.1 id tyE hC
      · exact (hFv7.2 id tyE valE hL).1
    have hRel : v2SemInferRel bud env cfg.lkenv lps v fvSt io (.fvar id) tyE := by
      refine ⟨hNoTy, hlcTy,
        ⟨v2Sort7OrBareSort_of_sort7 hS7Ty, fun _ => hS7Ty⟩,
        fun S hcl hIn j hj => by
          rcases hFv with hC | ⟨valE, hL⟩
          · exact hcl.1 id tyE hC (hIn id rfl) j hj
          · exact (hcl.2 id tyE valE hL (hIn id rfl)).1 j hj,
        fun _ _ h => (by cases h),
        fun _ => ⟨hS7Ty, fun h => (by simp [lkExprNoFVar] at h),
          fun Δ0 _ _ hfvIn => by
            have hne := hfvIn id rfl
            cases hlu : Δ0.lookupFVar id with
            | none => exact absurd hlu hne
            | some e0 => exact ⟨e0, .fvar hlu, .fvar hlu⟩,
          fun Δ0 e0' hwf0 hcp0 htr0 => ?_⟩,
        fun _ Δ0 e0' _ _ hcp0 htr0 _ _ => ?_⟩
      · cases htr0 with
        | fvar hlu0 =>
          rcases hFv with hC | ⟨valE, hL⟩
          · obtain ⟨_, _, ty', u, htrTy, heTy, huLe, hTyS⟩ :=
            (hcp0 rfl).1 id (.cdecl tyE) e0' hC hlu0
            have hcbTy := (hcp0 rfl).2 id (.cdecl tyE) e0' hC hlu0 ty' htrTy
            exact ⟨.fvar hlu0, ty', u, htrTy, hcbTy,
              il_isDefEqCastB_levelWF_type (il_ctxWfCastB_levelWF hwf0) hTyS, huLe, heTy, hTyS⟩
          · obtain ⟨_, _, _, _, ty', _, u, htrTy, _, heTy, huLe, hTyS, _⟩ :=
              (hcp0 rfl).1 id (.ldecl tyE valE) e0' hL hlu0
            have hcbTy := ((hcp0 rfl).2 id (.ldecl tyE valE) e0' hL hlu0).1 ty' htrTy
            exact ⟨.fvar hlu0, ty', u, htrTy, hcbTy,
              il_isDefEqCastB_levelWF_type (il_ctxWfCastB_levelWF hwf0) hTyS, huLe, heTy, hTyS⟩
      · cases htr0 with
        | fvar hlu0 =>
          rcases hFv with hC | ⟨valE, hL⟩
          · obtain ⟨_, _, ty', u, htrTy, heTy, huLe, hTyS⟩ :=
            (hcp0 rfl).1 id (.cdecl tyE) e0' hC hlu0
            have hcbTy := (hcp0 rfl).2 id (.cdecl tyE) e0' hC hlu0 ty' htrTy
            exact ⟨ty', ty', htrTy, hcbTy, vExprLevelEquiv_refl _, heTy, fun _ => ⟨u, huLe, hTyS⟩⟩
          · obtain ⟨_, _, _, _, ty', _, u, htrTy, _, heTy, huLe, hTyS, _⟩ :=
              (hcp0 rfl).1 id (.ldecl tyE valE) e0' hL hlu0
            have hcbTy := ((hcp0 rfl).2 id (.ldecl tyE valE) e0' hL hlu0).1 ty' htrTy
            exact ⟨ty', ty', htrTy, hcbTy, vExprLevelEquiv_refl _, heTy, fun _ => ⟨u, huLe, hTyS⟩⟩
    exact hQ true typ 0#32 dyn H1 m1
      ⟨fun _ _ h => h, fun _ _ h _ => h, msStep_of_heapExt hext1, rfl, rfl, rfl, rfl, rfl⟩
      (hm1 hD1) fun _ => ⟨tyE, liveExprIn_mono hext1.1 htyL, hRel⟩

/-- Rank 1 (`kBudget 0 k 1 0`): `lean__tc_infer_constant` directly on `v2TcSemInvB` via
`sfMpzBoundLe_envOps_compiled_rawExt`, `v2Sem_checkLevel_ok`, `hInstLp`, and `TrEnvCastB`! -/
theorem v2Rank_inferConstant {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext}
    (hM0 : cfg.M = 0) (hcl : env.Closed) (hv3 : ∀ i, v i ≤ 3)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hUses : EnvUsesOnlyDeclared env) (hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env)
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv)
    (hConstInv : ∀ nm ci, cfg.lkenv.find? nm = some ci →
      ∃ vc : VConstant, env.constants (lkNameToVName nm) = some vc ∧
        vc.uvars = ci.levelParams.length ∧
        ∀ (us : List LkLevel) (us' : List VLevel),
          lkLevelsToVLevels lps us = some us' → us.length = vc.uvars →
          (∀ l ∈ us', l.WF lps.length) →
          bud.okConst (lkNameToVName nm) (us'.map (VLevel.eval v)) →
          ∀ (rE : LkExpr), v2ExprInstRel ci.levelParams us ci.type rE →
            ∃ (ty' : VExpr) (u : VLevel), u.WF lps.length ∧ u.eval v ≤ 8 ∧
              TrExprS env cfg.lkenv lps .empty rE ty' ∧
              TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
                .empty rE ty' ∧
              HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v []
                ty' (.sort u) ∧
              IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v []
                (vc.type.instL us') ty' (.sort u))
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hInstLp : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE ps psL vs vsL m0} {Q0 : Post [i64]},
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE →
      LiveLpsIn H0 ps psL → LiveLvlsIn H0 vs vsL → (∀ l ∈ vsL, l.DepthBounded) →
      (∀ r H' m', MsStep cfg.R_env R0 H0 H' →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0
          H' (if r = 0#64 then R0 else rcAdd1 R0 r) A0 F0 Δ0 k0 m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧ v2ExprInstRel psL vsL xE rE) → Q0 (r, ()) m') →
      Γext "lk_expr_instantiate_lparams" [i64, i64, i64, i64, i64] [i64]
        (cfg.rt, cfg.pool, x, ps, vs, ()) m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    {fvSt dyn H R A F Δ k e io nm ls m Q}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hS7 : v2Sort7Type lps v (.const nm ls))
    (he : LiveExprIn H e (.const nm ls)) (hRe : RcReachMs cfg.R_env R H e)
    (hIo0 : io = false → dyn.lpP ≠ 0#64 ∧
      LkExprLevelsBound (fun u => u ≤ 8) bud env lps v (.const nm ls))
    (hIo1 : io = true → ∃ e' T, TrExprS env cfg.lkenv lps Δ (.const nm ls) e' ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e' T)
    (hQ : ∀ ok r err dyn' H' m',
      v2SemCallStep cfg Δ fvSt fvSt dyn dyn' R H H' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn'
        H' (if ok = true then rcAdd1 R r else R) A F Δ k m' →
      (ok = true → ∃ tyE, LiveExprIn H' r tyE ∧
        v2SemInferRel bud env cfg.lkenv lps v fvSt io (.const nm ls) tyE) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget 0 k 1 0) "lean__tc_infer_constant" t3b tExpE
      (cfg.rt, cfg.tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lean__tc_infer_constant ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hEq : kBudget 0 k 1 0 = (kBudget 0 k 1 0 - 1) + 1 := by simp [kBudget]
  rw [hEq]; refine lkTcFullRecEnv_core_intro hFn ?_
  dsimp only [lkTcCoreStepEnv, leanTcInferConstantSpec, mTcStPool, cGet, mRd64, cCall1]
  have hOps := sfMpzBoundLe_envOps_compiled_rawExt cfg rawBase extInv Ψ
  obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩, ⟨R3, h3⟩, ⟨R4, h4⟩⟩ := v2Sem_inv_ptrs hm
  refine ⟨cfg.st, R1, h1, cfg.pool, R3, h3, ?_⟩
  refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm he hRe
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, nm, ls, rfl⟩)))))
      fun nmP _ _ _ _ _ hC0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
  dsimp only; intro _
  have hnmL := hC0 nm ls rfl rfl
  refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm he hRe
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, nm, ls, rfl⟩))))))
      fun lsP hRls0 _ _ _ _ _ hC1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
  dsimp only; intro _
  have hlsL := hC1 nm ls rfl rfl
  have hRls := hRls0 R hRe
  refine ⟨cfg.st, R1, h1, cfg.envP, R4, h4, ?_⟩
  dsimp only; rw [ite_eq_left cfg.envPNe]
  refine ⟨cfg.rt, R2, h2, cfg.pool, R3, h3, ?_⟩
  refine v2_cCall_clean (ex := Extern.mk "lk_env_find_rt" t4 [i64])
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_envFind_ok hm ⟨R4, h4⟩ hnmL fun ci hci _ => ?_)
  dsimp only [leanTcInferConstAfterCi]
  have hFail1 : ∀ code (m0 : Mem 64) {dyn0 H0},
      LkHeapExt H H0 →
      dyn0.head = dyn.head ∧ dyn0.numIdx = dyn.numIdx ∧ dyn0.er = dyn.er ∧
      dyn0.lpP = dyn.lpP ∧ dyn0.recD = dyn.recD ∧ dyn0.maxRecD = dyn.maxRecD ∧
      dyn0.fl = dyn.fl →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn0 H0 R A F Δ k m0 →
      code ≠ 0#32 →
      mTcFail (lkTcFullStepPrev Γext (kBudget 0 k 1 0 - 1)) cfg.tc code e 0#64 nmP
        (fun ec m' => Q (false, 0#64, ec, ()) m') m0 := fun code m0 {dyn0 H0} hext0 hdy0 hm0 hc =>
    v2_mTcFail (extInv := extInv) hClean extMono hm0 hc
      (liveExprIn_liveObjAtH (liveExprIn_mono hext0.1 he)) (Or.inl rfl)
      (il_liveNameIn_liveObjAtH (liveNameIn_mono hext0.1 hnmL))
      fun ec H1 m1 dyn1 hext1 hdy1 hm1 =>
        hQ false 0#64 ec dyn1 H1 m1
          ⟨fun _ _ h => h, fun _ _ h _ => h, msStep_of_heapExt (LkHeapExt.trans hext0 hext1),
           hdy1.1.trans hdy0.1, hdy1.2.1.trans hdy0.2.1, hdy1.2.2.2.1.trans hdy0.2.2.2.1,
           hdy1.2.2.2.2.1.trans hdy0.2.2.2.2.1, hdy1.2.2.2.2.2.1.trans hdy0.2.2.2.2.2.1⟩ hm1
          fun h => by cases h
  by_cases hci0 : ci = 0#64
  · rw [ite_eq_left hci0]
    exact hFail1 1#32 m (LkHeapExt.refl H) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hm (by decide)
  · rw [ite_eq_right hci0]
    obtain ⟨cinfo, hciL, hRci, hFind⟩ := hci hci0
    dsimp only [cCall1]
    refine v2_cCall_clean (ex := Extern.mk "lk_cinfo_lparams" t1 [i64])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
      (hOps.cinfoLparams_ok hm.to_memSafe hciL hRci fun psP hpsL hRps _ => ?_)
    dsimp only
    refine v2_cCall_clean (ex := Extern.mk "lk_list_length" t1 [i64])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
      (il_listLength_lps_exact hm hpsL fun np hnpLen _ => ?_)
    dsimp only
    refine v2_cCall_clean (ex := Extern.mk "lk_list_length" t1 [i64])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
      (il_listLength_lvls_exact hm hlsL fun nl hnlLen _ => ?_)
    dsimp only
    by_cases hneLen : np ≠ nl
    · rw [ite_eq_left hneLen]
      exact hFail1 13#32 m (LkHeapExt.refl H) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hm (by decide)
    · rw [ite_eq_right hneLen]
      have hLenEq : cinfo.levelParams.length = ls.length := by
        have hEq := Decidable.of_not_not hneLen
        have h1 := congrArg BitVec.toNat hEq
        exact hnpLen.symm.trans (h1.trans hnlLen)
      obtain ⟨vc, hvc, hUvars, hInstTy⟩ := hConstInv nm cinfo hFind
      have hInstCont : ∀ {dyn0 H0 m0},
          LkHeapExt H H0 →
          dyn0.head = dyn.head ∧ dyn0.numIdx = dyn.numIdx ∧ dyn0.er = dyn.er ∧
          dyn0.lpP = dyn.lpP ∧ dyn0.recD = dyn.recD ∧ dyn0.maxRecD = dyn.maxRecD ∧
          dyn0.fl = dyn.fl →
          v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn0 H0 R A F Δ k m0 →
          (∃ us', lkLevelsToVLevels lps ls = some us') →
          cCall1 (lkTcFullStepPrev Γext (kBudget 0 k 1 0 - 1)) "lk_cinfo_type" t1 i64 (ci, ())
            (fun cty =>
              cCall1 (lkTcFullStepPrev Γext (kBudget 0 k 1 0 - 1)) "lk_expr_instantiate_lparams"
                t5 i64 (cfg.rt, cfg.pool, cty, psP, lsP, ()) (fun res =>
                  mAdoptExpr (lkTcFullStepPrev Γext (kBudget 0 k 1 0 - 1)) cfg.tc res
                    (fun ec m' => Q (false, 0#64, ec, ()) m')
                    (fun v0 m' => Q (true, v0, 0#32, ()) m'))) m0 := by
        intro dyn0 H0 m0 hext0 hdy0 hm0 ⟨us', hus'⟩
        have hciL0 := liveCInfoIn_mono hext0.1 hciL
        have hfp := liveFootprint_reach (v2Sem_to_noDangling hm) (il_live_full hm)
        have hRci0 : RcReachMs cfg.R_env R H0 ci :=
          UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp.2, hfp.1⟩
            (msStep_of_heapExt hext0) (fun _ h => TwoZoneReach.root h) _ hRci
        dsimp only [cCall1]
        refine v2_cCall_clean (ex := Extern.mk "lk_cinfo_type" t1 [i64])
          hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm0)
          (hOps.cinfoType_ok hm0.to_memSafe hciL0 hRci0 fun cty hctyL _ _ => ?_)
        dsimp only
        have hDb : ∀ l ∈ ls, l.DepthBounded := by rcases he with ⟨_, _, _, _, _, hdb⟩; exact hdb
        refine cCall_fullRec_ext (ex := Extern.mk "lk_expr_instantiate_lparams" t5 [i64]) (by mext)
          (hInstLp hm0 hctyL (liveLpsIn_mono hext0.1 hpsL)
            (UnivTcWhnfDeepWpBase.liveLvlsIn_mono hext0.1 hlsL)
            hDb fun res H1 m1 hst1 hm1 hResL => ?_)
        dsimp only
        have hst01 : MsStep cfg.R_env R H H1 :=
          msStep_trans (v2Sem_to_noDangling hm) (il_live_full hm) (msStep_of_heapExt hext0) hst1
        refine v2_mAdoptExpr (extInv := extInv) hClean extMono hm1
          (fun ec H2 m2 dyn2 _ hext2 hdy2 hm2 =>
            hQ false 0#64 ec dyn2 H2 m2
              ⟨fun _ _ h => h, fun _ _ h _ => h,
               msStep_trans (v2Sem_to_noDangling hm) (il_live_full hm)
                 hst01 (msStep_of_heapExt hext2),
               hdy2.1.trans hdy0.1, hdy2.2.1.trans hdy0.2.1, hdy2.2.2.2.1.trans hdy0.2.2.2.1,
               hdy2.2.2.2.2.1.trans hdy0.2.2.2.2.1, hdy2.2.2.2.2.2.1.trans hdy0.2.2.2.2.2.1⟩
              hm2 fun h => by cases h)
          (fun hrNe hm1Ok => ?_)
        obtain ⟨rE, hResL1, hRel⟩ := hResL hrNe
        have hUsWf : ∀ l ∈ us', l.WF lps.length := (Spec.lkLevelsToVLevels_wf hus').2
        have hUsLen : us'.length = vc.uvars := by
          have := (Spec.lkLevelsToVLevels_wf hus').1; omega
        have hOkConst : bud.okConst (lkNameToVName nm) (us'.map (VLevel.eval v)) := by
          cases io
          · exact (hIo0 rfl).2 us' hus' (by rw [hvc]; simp)
          · obtain ⟨e', T, htrE, hT⟩ := hIo1 rfl
            cases htrE with
            | const hus2 =>
              have hEqU : us' = _ := Option.some.inj (hus'.symm.trans hus2)
              subst hEqU
              obtain ⟨_, _, _, hok⟩ := Spec.TcEnvMetaCastInv.isDefEqCastB_const_inv hConst hT
              exact hok
        obtain ⟨ty', u, huWf, huLe, htrTy0, hcbTy0, hTySort0, hDefTy⟩ :=
          hInstTy ls us' hus' (by omega) hUsWf hOkConst rE hRel
        have hlcTy : lkExprLC rE :=
          UnivTcInferCoreWpBase2.trExprS_empty_bvr_zero htrTy0
        have hnfTy : lkExprNoFVar rE = true :=
          v2Tc4_noFVar_of_trExprS_empty htrTy0
        have hNoTy : tcNoLitProjMData rE = true := by
          have hnmTy : lkExprNoMData rE = true := by
            rcases hm1Ok with ⟨H_sub1, _, _, _, H_real1, _, _, _, _, _, _, _, _, hH1, _, _, _, _, _,
              _, _, hSub1, _, _, _, _, _, _, hmd1, _⟩
            exact il_noMData_of_all_depth0
              (fun p e0 he0 => Nat.le_zero.mp (hM0 ▸ (hmd1 p e0 he0).1))
              (liveExprIn_mono (lkHeapStrictSub_le hSub1) (liveExprIn_mask_iff.mp (hH1 ▸ hResL1)))
          exact v2Tc4_noLitProjMData_of_hasType hUses hNoSh hLkNi .nil hnmTy htrTy0 hTySort0
        have hS7Ty : v2Sort7Type lps v rE := by
          have hB8Ci : UnivV2TcTriadCloseInv.tcBound8Expr cinfo.type = true := by
            have hni := hLkNi nm cinfo hFind
            cases cinfo with
            | axInfo av => exact hni.1
            | defnInfo dv => exact hni.2.1
            | thmInfo tv => exact hni.1
            | quotInfo qv => exact hni.2.1
            | opaqueInfo _ | inductInfo _ | ctorInfo _ | recInfo _ => exact False.elim hni
          have hMemSome : ∀ {xs : List LkLevel} {xs' : List VLevel},
              lkLevelsToVLevels lps xs = some xs' →
              ∀ l ∈ xs, ∃ l', lkLevelToVLevel lps l = some l' := by
            intro xs; induction xs with
            | nil => intro _ _ _ h; cases h
            | cons a rest ih =>
              intro xs' h l hl; simp only [lkLevelsToVLevels] at h
              cases ha : lkLevelToVLevel lps a with
              | none => rw [ha] at h; cases h
              | some a' =>
                cases hr : lkLevelsToVLevels lps rest with
                | none => rw [ha, hr] at h; cases h
                | some rest' =>
                  rcases List.mem_cons.mp hl with rfl | hm
                  · exact ⟨a', ha⟩
                  · exact ih hr l hm
          exact v2Sort6Bound_to_sort7Type
            (v2Sort6Bound_of_v2ExprInstRel hv3 (fun l hl =>
              let ⟨l', hl'⟩ := hMemSome hus' l hl
              ⟨l', hl', hS7 l hl l' hl'⟩) hB8Ci hRel)
        have hRelSem : v2SemInferRel bud env cfg.lkenv lps v fvSt io (.const nm ls) rE := by
          have hTrE0 : TrExprS env cfg.lkenv lps .empty (.const nm ls)
              (.const (lkNameToVName nm) us') := .const hus'
          have hConstT0 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
              lps.length v [] (.const (lkNameToVName nm) us') ty' :=
            .defeq huLe hDefTy
              (.constDF hvc hUsLen hUsLen hUsWf hUsWf (VLevel.listEquiv_refl _) hOkConst)
          have hClTy : ty'.ClosedN 0 := (IsDefEqCastB.closedN hcl hDefTy).2
          refine ⟨hNoTy, hlcTy,
            ⟨v2Sort7OrBareSort_of_sort7 hS7Ty, fun _ => hS7Ty⟩,
            v2FVarSuppRel_of_noFVar_r hnfTy, fun _ _ h => (by cases h),
            fun _ => ⟨hS7Ty, fun _ => ⟨_, hTrE0, .const hus'⟩,
              fun Δ0 _ _ _ => ⟨_, .const hus', .const hus'⟩,
              fun Δ0 e0' _ _ htr0 => ?_⟩,
            fun _ Δ0 e0' _ _ _ htr0 _ _ => ?_⟩
          · cases htr0 with
            | const hus2 =>
              have hEqU : us' = _ := Option.some.inj (hus'.symm.trans hus2); subst hEqU
              have hL1 := hConstT0.liftN hcl (fun h => h.elim) (CtxLift.zero (Δ := Δ0.toVCtx) rfl)
              have hL2 := hTySort0.liftN hcl (fun h => h.elim) (CtxLift.zero (Δ := Δ0.toVCtx) rfl)
              simp only [VExpr.liftN, VExpr.liftN_closed hClTy, List.append_nil] at hL1 hL2
              exact ⟨.const hus2, ty', u, v2Tc4_trExprS_of_noFVar_empty hcl htrTy0,
                v2TrCastB_of_noFVar_empty hcl hNoTy hcbTy0, huWf, huLe, hL1, hL2⟩
          · cases htr0 with
            | const hus2 =>
              have hEqU : us' = _ := Option.some.inj (hus'.symm.trans hus2); subst hEqU
              have hL1 := hConstT0.liftN hcl (fun h => h.elim) (CtxLift.zero (Δ := Δ0.toVCtx) rfl)
              have hL2 := hTySort0.liftN hcl (fun h => h.elim) (CtxLift.zero (Δ := Δ0.toVCtx) rfl)
              simp only [VExpr.liftN, VExpr.liftN_closed hClTy, List.append_nil] at hL1 hL2
              exact ⟨ty', ty',
                v2Tc4_trExprS_of_noFVar_empty hcl htrTy0,
                v2TrCastB_of_noFVar_empty hcl hNoTy hcbTy0, vExprLevelEquiv_refl _, hL1,
                fun _ => ⟨u, huLe, hL2⟩⟩
        exact hQ true res 0#32 dyn0 H1 m1
          ⟨fun _ _ h => h, fun _ _ h _ => h, hst01,
           hdy0.1, hdy0.2.1, hdy0.2.2.2.1, hdy0.2.2.2.2.1, hdy0.2.2.2.2.2.1⟩ hm1Ok
          fun _ => ⟨rE, hResL1, hRelSem⟩
      cases io
      · simp only [↓reduceIte]
        have ⟨hLpNe, _⟩ := hIo0 rfl
        have hRunLvls : ∀ {dyn0 H0 m0},
            LkHeapExt H H0 →
            dyn0.head = dyn.head ∧ dyn0.numIdx = dyn.numIdx ∧ dyn0.er = dyn.er ∧
            dyn0.lpP = dyn.lpP ∧ dyn0.recD = dyn.recD ∧ dyn0.maxRecD = dyn.maxRecD ∧
            dyn0.fl = dyn.fl →
            v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn0 H0 R A F Δ k m0 →
            ∃ n : Nat, leanTcCheckLevelsLoop (lkTcFullStepPrev Γext (kBudget 0 k 1 0 - 1)) cfg.tc
              (cCall1 (lkTcFullStepPrev Γext (kBudget 0 k 1 0 - 1)) "lk_cinfo_type" t1 i64 (ci, ())
                (fun cty =>
                  cCall1 (lkTcFullStepPrev Γext (kBudget 0 k 1 0 - 1)) "lk_expr_instantiate_lparams"
                    t5 i64 (cfg.rt, cfg.pool, cty, psP, lsP, ()) (fun res =>
                      mAdoptExpr (lkTcFullStepPrev Γext (kBudget 0 k 1 0 - 1)) cfg.tc res
                        (fun ec m' => Q (false, 0#64, ec, ()) m')
                        (fun v0 m' => Q (true, v0, 0#32, ()) m')))) Q n lsP m0 := by
          intro dyn0 H0 m0 hext0 hdy0 hm0
          have hLoop : ∀ (xs : List LkLevel) (cur : BitVec 64) {dynL HL mL},
              LiveLvlsIn HL cur xs → RcReachMs cfg.R_env R HL cur →
              LkHeapExt H HL →
              dynL.head = dyn.head ∧ dynL.numIdx = dyn.numIdx ∧ dynL.er = dyn.er ∧
              dynL.lpP = dyn.lpP ∧ dynL.recD = dyn.recD ∧ dynL.maxRecD = dyn.maxRecD ∧
              dynL.fl = dyn.fl →
              v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dynL HL R A F Δ k mL →
              ((∃ xs', lkLevelsToVLevels lps xs = some xs') →
                ∃ us', lkLevelsToVLevels lps ls = some us') →
              leanTcCheckLevelsLoop (lkTcFullStepPrev Γext (kBudget 0 k 1 0 - 1)) cfg.tc
                (cCall1 (lkTcFullStepPrev Γext (kBudget 0 k 1 0 - 1)) "lk_cinfo_type"
                  t1 i64 (ci, ()) (fun cty =>
                    cCall1 (lkTcFullStepPrev Γext (kBudget 0 k 1 0 - 1))
                      "lk_expr_instantiate_lparams" t5 i64 (cfg.rt, cfg.pool, cty, psP, lsP, ())
                      (fun res =>
                        mAdoptExpr (lkTcFullStepPrev Γext (kBudget 0 k 1 0 - 1)) cfg.tc res
                          (fun ec m' => Q (false, 0#64, ec, ()) m')
                          (fun v0 m' => Q (true, v0, 0#32, ()) m'))))
                Q (xs.length + 1) cur mL := by
            intro xs; induction xs with
            | nil =>
              intro cur dynL HL mL hcur _ hextL hdyL hmL hDone
              dsimp only [leanTcCheckLevelsLoop]
              rw [hcur, ite_eq_right (by decide)]
              exact hInstCont hextL hdyL hmL (hDone ⟨[], rfl⟩)
            | cons l0 rest ihL =>
              intro cur dynL HL mL hcur hRcur hextL hdyL hmL hDone
              dsimp only [leanTcCheckLevelsLoop, cCall1]
              have hne : cur ≠ 0#64 ∧ (cur &&& 1#64) = 0#64 := by
                rcases hcur with ⟨_, _, hc, _, _⟩
                have hns := hc.2.1; unfold isTaggedScalar at hns
                exact ⟨hc.1, by simpa using hns⟩
              rw [ite_eq_left hne]
              refine v2_cCall_clean (ex := Extern.mk "lk_list_head" t1 [i64])
                hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hmL)
                (hOps.listHead_lvls_ok hmL.to_memSafe hcur hRcur fun hd hhdL _ _ => ?_)
              dsimp only
              refine v2_cCall_clean (ex := Extern.mk "lk_tc_check_level" t2 [i32])
                hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hmL)
                (v2Sem_checkLevel_ne0_ok hmL extMono extFramed hhdL
                  fun ok dyn1 H1 m1 hext1 h1 h2 h3 h4 h5 h6 h7 hm1 hok hD1 => ?_)
              dsimp only; have hm1' := hm1 hD1
              have hdy1 : dyn1.head = dyn.head ∧ dyn1.numIdx = dyn.numIdx ∧ dyn1.er = dyn.er ∧
                  dyn1.lpP = dyn.lpP ∧ dyn1.recD = dyn.recD ∧ dyn1.maxRecD = dyn.maxRecD ∧
                  dyn1.fl = dyn.fl :=
                ⟨h1.trans hdyL.1, h2.trans hdyL.2.1, h6.trans hdyL.2.2.1, h7.trans hdyL.2.2.2.1,
                 h4.trans hdyL.2.2.2.2.1, h5.trans hdyL.2.2.2.2.2.1, h3.trans hdyL.2.2.2.2.2.2⟩
              by_cases hok0 : ok = 0#32
              · rw [ite_eq_left hok0]
                exact v2_mTcErrCode (extInv := extInv) hClean extMono hm1' (by decide)
                  fun ec H2 m2 dyn2 hext2 hdy2 hm2 =>
                    hQ false 0#64 ec dyn2 H2 m2
                      ⟨fun _ _ h => h, fun _ _ h _ => h,
                       msStep_of_heapExt (LkHeapExt.trans (LkHeapExt.trans hextL hext1) hext2),
                       hdy2.1.trans hdy1.1, hdy2.2.1.trans hdy1.2.1,
                       hdy2.2.2.2.1.trans hdy1.2.2.2.1, hdy2.2.2.2.2.1.trans hdy1.2.2.2.2.1,
                       hdy2.2.2.2.2.2.1.trans hdy1.2.2.2.2.2.1⟩ hm2 fun h => by cases h
              · rw [ite_eq_right hok0]
                have ⟨l0', hl0'⟩ : ∃ l0', lkLevelToVLevel lps l0 = some l0' :=
                  hok hok0 (hdyL.2.2.2.1 ▸ hLpNe)
                have hcur1 : LiveLvlsIn H1 cur (l0 :: rest) :=
                  UnivTcWhnfDeepWpBase.liveLvlsIn_mono hext1.1 hcur
                have hfpL := liveFootprint_reach (v2Sem_to_noDangling hmL) (il_live_full hmL)
                have hRcur1 : RcReachMs cfg.R_env R H1 cur :=
                  UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfpL.2, hfpL.1⟩
                    (msStep_of_heapExt hext1) (fun _ h => TwoZoneReach.root h) _ hRcur
                refine v2_cCall_clean (ex := Extern.mk "lk_list_tail" t1 [i64])
                  hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm1')
                  (hOps.listTail_lvls_ok hm1'.to_memSafe hcur1 hRcur1 fun tl htlL hRtl _ => ?_)
                dsimp only
                exact ihL tl htlL hRtl (LkHeapExt.trans hextL hext1) hdy1 hm1' fun ⟨rs', hrs'⟩ =>
                  hDone ⟨l0' :: rs', by simp [lkLevelsToVLevels, hl0', hrs']⟩
          have hfp := liveFootprint_reach (v2Sem_to_noDangling hm) (il_live_full hm)
          exact ⟨ls.length + 1, hLoop ls lsP
            (UnivTcWhnfDeepWpBase.liveLvlsIn_mono hext0.1 hlsL)
            (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp.2, hfp.1⟩
              (msStep_of_heapExt hext0) (fun _ h => TwoZoneReach.root h) _ hRls)
            hext0 hdy0 hm0 id⟩
        let instK : Mem 64 → Prop :=
          cCall1 (lkTcFullStepPrev Γext (kBudget 0 k 1 0 - 1)) "lk_cinfo_type" t1 i64 (ci, ())
            (fun cty =>
              cCall1 (lkTcFullStepPrev Γext (kBudget 0 k 1 0 - 1)) "lk_expr_instantiate_lparams"
                t5 i64 (cfg.rt, cfg.pool, cty, psP, lsP, ()) (fun res =>
                  mAdoptExpr (lkTcFullStepPrev Γext (kBudget 0 k 1 0 - 1)) cfg.tc res
                    (fun ec m' => Q (false, 0#64, ec, ()) m')
                    (fun v0 m' => Q (true, v0, 0#32, ()) m')))
        let lvlsK : Mem 64 → Prop := fun m0 =>
          ∃ n : Nat, leanTcCheckLevelsLoop (lkTcFullStepPrev Γext (kBudget 0 k 1 0 - 1)) cfg.tc
            instK Q n lsP m0
        have hChkPart :
            cCall1 (lkTcFullStepPrev Γext (kBudget 0 k 1 0 - 1)) "lk_cinfo_is_defn" t1 i32 (ci, ())
              (fun isd m4 =>
                if isd ≠ 0#32 then
                  cCall1 (lkTcFullStepPrev Γext (kBudget 0 k 1 0 - 1)) "lk_cinfo_val" t1 i64
                    (ci, ()) (fun dv =>
                    cCall1 (lkTcFullStepPrev Γext (kBudget 0 k 1 0 - 1)) "lk_defn_val_safety" t1 i32
                      (dv, ()) (fun dsf m5 =>
                        if dsf = 2#32 then
                          mRd32 (cfg.tc + 32#64) (fun ds m6 =>
                            if ds = 1#32 then
                              mTcFail (lkTcFullStepPrev Γext (kBudget 0 k 1 0 - 1)) cfg.tc 13#32 e
                                0#64 nmP (fun ec m' => Q (false, 0#64, ec, ()) m') m6
                            else lvlsK m6) m5
                        else lvlsK m5)) m4
                else lvlsK m4) m := by
          refine v2_cCall_clean (ex := Extern.mk "lk_cinfo_is_defn" t1 [i32])
            hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
            (hOps.cinfoIsDefn_ok hm.to_memSafe hciL fun isd hisd _ => ?_)
          dsimp only
          by_cases hDef : isd ≠ 0#32
          · rw [ite_eq_left hDef]
            obtain ⟨dv, rfl⟩ := hisd hDef
            refine v2_cCall_clean (ex := Extern.mk "lk_cinfo_val" t1 [i64])
              hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
              (hOps.cinfoVal_ok hm.to_memSafe hciL hRci fun dvP _ hDv _ _ _ _ => ?_)
            dsimp only
            refine v2_cCall_clean (ex := Extern.mk "lk_defn_val_safety" t1 [i32])
              hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
              (hOps.defnValSafety_ok hm.to_memSafe (hDv dv rfl) fun dsf _ => ?_)
            dsimp only
            by_cases h2 : dsf = 2#32
            · rw [ite_eq_left h2]
              obtain ⟨Rd, hmD⟩ := il_inv_defSafety hm
              refine ⟨cfg.defSafety, Rd, hmD, ?_⟩
              dsimp only
              by_cases hds1 : cfg.defSafety = 1#32
              · rw [ite_eq_left hds1]
                exact hFail1 13#32 m (LkHeapExt.refl H) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hm
                  (by decide)
              · rw [ite_eq_right hds1]
                exact hRunLvls (LkHeapExt.refl H) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hm
            · rw [ite_eq_right h2]
              exact hRunLvls (LkHeapExt.refl H) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hm
          · rw [ite_eq_right hDef]
            exact hRunLvls (LkHeapExt.refl H) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hm
        refine v2_cCall_clean (ex := Extern.mk "lk_cinfo_is_unsafe" t1 [i32])
          hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
          (hOps.cinfoIsUnsafe_ok hm.to_memSafe hciL fun isu _ => ?_)
        dsimp only
        by_cases hisu : isu ≠ 0#32
        · rw [ite_eq_left hisu]
          obtain ⟨Rd, hmD⟩ := il_inv_defSafety hm
          refine ⟨cfg.defSafety, Rd, hmD, ?_⟩
          dsimp only
          by_cases hds0 : cfg.defSafety ≠ 0#32
          · rw [ite_eq_left hds0]
            exact hFail1 13#32 m (LkHeapExt.refl H) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hm
              (by decide)
          · rw [ite_eq_right hds0]; exact hChkPart
        · rw [ite_eq_right hisu]; exact hChkPart
      · simp only [Bool.true_eq_false, ↓reduceIte]
        obtain ⟨e', _, htrE, _⟩ := hIo1 rfl
        have ⟨us', hus'⟩ : ∃ us', lkLevelsToVLevels lps ls = some us' := by
          cases htrE with | const h => exact ⟨_, h⟩
        exact hInstCont (LkHeapExt.refl H) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hm ⟨us', hus'⟩

end

#assert_std3 v2Sem_checkLevel_ne0_ok
#assert_std3 v2Rank_inferFvar
#assert_std3 v2Rank_inferConstant

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferLeaf
