/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundPlainZone
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundPlainAddDecl
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Concrete Plain-Mode Non-Inductive `hAdSound` Closure
(`SingleFile/UnivV2QuotAndNonIndSoundPlain`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **Unconditional Plain-Mode `.quotDecl` Compiled `lk_env_add_quot` Preservation
   (`sfV2Plain_align_to_envAddQuot_v2_uncond`):**
   discharges real compiled `sfCanonΓL1 lkSfRtLiveMod ro "lk_env_add_quot"` directly on
   `v2AdPlainAlignRunMem` for BOTH `quotInit = true` and `quotInit = false`.
2. **Unified Non-Inductive `sfEnvAddDecl0Spec` (`sfV2Plain_align_to_envAddDecl0Spec_nonInd`):**
   combines `sfV2Plain_align_to_envAddDecl0Spec_axDefnThm` (`axDecl`, `defnDecl`, `thmDecl`) and
   `sfV2Plain_align_to_envAddQuot0Spec_alreadyInit` (idempotent `quotDecl`) across all `4`
   non-inductive supported declaration kinds.
3. **End-to-End Plain-Mode (`hooks = 0#64`) Non-Inductive `hAdSound` Closures
   (`sfV2Plain_hAdSound_nonInd_discharged` & `sfV2Plain_hAdSound_nonInd_discharged_std3`):**
   constructively discharges `sfV2Leaf_addDecl_nonInd_sound_declContains` (with decl containment,
   `sfV2Plain_hAdSound_nonInd_discharged`) and `sfV2Leaf_addDecl_nonInd_sound` (dropping decl
   containment, `sfV2Plain_hAdSound_nonInd_discharged_std3`) directly from the concrete aligned
   two-zone loop state (`v2AdPlainAlignRunMem` + `LkMpzAllocClosedOn` + `SfDeclLoopInvCastB` +
   `SfScratchOwned`) using `sfV2Plain_align_to_opsDenEnvFramedZone`,
   `sfV2Plain_tcSoundOpsBCast_M0_fl128` (`sfStrict_accel_plain_sound`), and
   `sfV2Plain_align_to_envAddDecl0Spec_nonInd`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundPlain

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsTwoZoneExt Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.DeclCicBridge Env.InductiveCicBridge Env.AddDeclProofs
open Env.QuotProofs (SpecMono lkCps)
open TypeChecker.Spec TypeChecker.EngineProofs TypeChecker.EngineWpFullRec
open TypeChecker.EngineWpFullCic
open TypeChecker.EngineWpCore (t1 t2 t3)
open TypeChecker.EngineWpState (lkExprMapMem lkExprPsetMem)
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Kernel KernelV2 Wp Wp2
open FullWpCanon FullWpDecode FullWpL1Env FullWpL1Check FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaDriverWpBase UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeAddDeclBase
open UnivAddDeclLeafTotalSafeBase UnivAddDeclLeafTotalSafeStructBase
open UnivLeafUpdQuotSafeUpd UnivLeafQuotSafeCore
open UnivAddDeclCoreWp (lkDeclLevelParams)
open UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivArenaSnapWpBase UnivArenaSnapWpZone UnivArenaSnapWpZoneOps
open UnivTcEnvBridgeBase
open UnivTcFullCicBase UnivTcFullCicCic UnivTcFullCicCic2 UnivTcFullCicCic3 UnivTcFullCicCastEnv
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcCicUnifiedWpBase (SfUnifiedTcCfg)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcDefEqDeltaWpBase (LiveFootprint BorrowStepH)
open UnivTcStrictBridgeBase UnivTcStrictBridgeCic
open UnivTcZeroAlgBase (sfFullCompiledTcEnv)
open UnivSingleFileDeclLoop
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2AccelSoundBase UnivV2AccelSoundTop
open UnivV2AccelSoundL2Lift (sfV2CanonΨ1b)
open UnivV2DriverBodyCloseChain UnivV2DriverBodyCloseSound
open UnivV2Std3GateWpBase (lkSfV2DeclDepthNoMDataSpec)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv LkDeclStd3GateOk lkV2IndMkShortNameEqSpec)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken)
open UnivV2SimpleIndSafeSpecs (v2EnvExtSplit)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv)
open UnivV2LoopAlignPostLeavesQuot (v2EnvAddQuotSpec sfCanonΓL1_has_v2_env_add_quot)
open UnivV2LoopAlignPostLeavesUnsync (v2AdPlainAlignRunMem)
open UnivV2IndObsBase UnivV2CapstoneSoundStepBase UnivV2CapstoneSoundStepTop
open UnivV2SoundStepLeafCloseAddDecl
open UnivV2QuotAndNonIndSoundDeclContains
open UnivV2QuotAndNonIndSoundPlainZone
open UnivV2QuotAndNonIndSoundPlainAddDecl
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfL1WpEnv sfV2AdTcEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2QuotAndNonIndSoundPlain leaked arch imports: {arch.toList}"

private theorem pl_spec_to_lkCps {as bs : List Ty} {S : Spec as bs} {xs : Tup Val as}
    {k : Post bs} {m : Mem 64} (h : S xs m k (fun _ _ _ _ => False)) : lkCps S xs k m := h

private theorem pl_has_apply {Γ1 Γ2 : Env} {as bs : List Ty} {nm : Sym} {S : Spec as bs}
    (hLe : Env.le Γ1 Γ2) (hHas : Γ1.Has nm S)
    {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost} (hs : S xs m Q X) :
    Γ2 nm as bs xs m Q X :=
  hLe nm as bs xs m Q X (hHas xs m Q X hs)

private theorem sep_mem_of_left {P Q : Mem 64 → Prop} {m : Mem 64} {q : BitVec 64}
    (hm : (P ⋆ Q) m) (hP : ∀ m1, P m1 → q ∈ m1) : q ∈ m := by
  obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp hm
  rw [← hu, union_eq, mem_union_iff]; exact Or.inl (hP m1 h1)

private theorem pl_tcCacheBufs_framed {H : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td) :
    LkExtFramed (UnivV2SimpleIndSafeSpecs.v2TcCacheBufs td)
      (td.mem (H, ext) stRaw rt pool envRaw) := by
  intro q c hq mT hmT
  obtain ⟨hCsWf, hBufEq, _, hmCs⟩ := UnivSafeSnapTcTotalBase.sfSafeTcInv_to_sfTcCaches hTc hmT
  have hq' : (UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches td).bufLive q = some c := by
    rw [hBufEq]; exact hq
  exact sep_mem_of_left (by fperm hmCs :
    ((UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches td).mem stRaw ⋆ _) mT)
    fun _ hC => UnivTcTotalTermBase.sfMemSafeCachesWf_extFramed (st := stRaw) hCsWf q c hq' _ hC

private theorem pl_run_envExtSplit {rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI :
    BitVec 64} {rest : Bag} {F_out : Mem 64 → Prop} {H : LkHeapMap} {ext : AllocMap} {ex : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
      H ext ex ed td le errSlot m) :
    v2EnvExtSplit ext envRaw ed (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
      lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out) := by
  intro q c hqc
  rcases hRun.2.2.2.2.2.2.1 q c hqc with ⟨h0, _⟩ | rfl | rfl | hEs | hBuf | hInF
  · exact absurd rfl h0
  · exact Or.inr (Or.inr fun _ hmF => sep_mem_of_left (by fperm hmF :
      (td.mem (H, ext) q rt 0#64 envRaw ⋆
        (lkSfCtxMem ctxRaw q 0#64 64#64 128#64 le 0#32 ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out)) _)
      fun _ hT => td.mem_base hT)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hEs)
  · exact Or.inr (Or.inr fun _ hmF => sep_mem_of_left (by fperm hmF :
      (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
        (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out)) _)
      fun _ hT => pl_tcCacheBufs_framed hRun.2.2.2.2.1.1 q c hBuf _ hT)
  · exact Or.inr (Or.inr fun _ hmF =>
      sep_mem_of_left (by fperm hmF :
        ((lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
          lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out) ⋆
         td.mem (H, ext) stRaw rt 0#64 envRaw) _) hInF)

public section

/-! ## 1. Unconditional Plain-Mode `.quotDecl` Compiled `lk_env_add_quot` Preservation -/

/-- **Unconditional Aligned Plain-Mode `lk_env_add_quot` Preservation
(`sfV2Plain_align_to_envAddQuot_v2_uncond`):**
discharges real compiled `sfCanonΓL1 lkSfRtLiveMod ro "lk_env_add_quot"` directly from
`v2AdPlainAlignRunMem` across BOTH `quotInit = true` AND `quotInit = false` (preserving
`LkHeapLeOn`, `v2AlignEnvInv`, `v2HeapInv`, and `v2EnvExtSplit` with ZERO extra hypotheses!). -/
theorem sfV2Plain_align_to_envAddQuot_v2_uncond (ro : RoState) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    {rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {rest : Bag} {F_out : Mem 64 → Prop} {H2 : LkHeapMap} {ext : AllocMap} {ex : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m3 : Mem 64}
    {Q : Post [i32]}
    (hRun : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
      H2 ext ex ed td le errSlot m3)
    (hQ : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ed' : LkDecodeEnvData)
        (m' : Mem 64),
      let F_ctx := td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
        lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out
      LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ex (bagAdd td.bag rest)))) H2 H' →
      (∀ q c, (∀ mF, F_ctx mF → q ∈ mF) → ext q = some c → ext' q = some c) →
      (∀ q c, ext' q = some c → (ed'.es ≠ 0#64 ∧ q = ed'.es) ∨
        ((ed.es ≠ 0#64 → q ≠ ed.es) ∧ ext q = some c)) →
      v2EnvExtSplit ext' envPtr ed' F_ctx →
      v2AlignEnvInv (H', ext') envPtr ed' →
      v2HeapInv H' (bagAdd ed'.bag (bagAdd ex (bagAdd td.bag rest))) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ ed'.mem (H', ext') envPtr ⋆ F_ctx) m' →
      Q (rc, ()) m') :
    Γ0 "lk_env_add_quot" [i64, i64, i64] [i32]
      (rt, 0#64, envPtr, ()) m3 Q (fun _ _ _ _ => False) := by
  have hSpec : v2EnvAddQuotSpec (rt, 0#64, envPtr, ()) m3 Q (fun _ _ _ _ => False) := by
    dsimp only [v2EnvAddQuotSpec]
    rw [ite_eq_right (not_or.mpr ⟨hRun.1, hRun.2.2.2.1.1.1⟩)]
    let Rfull := bagAdd ex (bagAdd td.bag rest)
    let F_ctx := td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
      lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out
    have hInvE : v2HeapInv H2 (bagAdd ed.bag Rfull) :=
      v2HeapInv_weaken (fun q => by dsimp only [Rfull, bagAdd]; omega) hRun.2.2.2.2.2.1
    have hm3' :
        (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ ed.mem (H2, ext) envPtr ⋆ F_ctx) m3 := by
      have hm := hRun.2.2.2.2.2.2.2; dsimp only [F_ctx]; fperm hm
    exact ⟨H2, ext, Rfull, ed, F_ctx, hRun.2.2.2.1, hInvE, pl_run_envExtSplit hRun, hm3',
      fun rc H' ext' ed' m' a b c d e f g =>
        hQ rc H' ext' ed' m' a (fun q cq hq => b q cq (Or.inr hq)) c d e f g⟩
  exact pl_has_apply hL1 (sfCanonΓL1_has_v2_env_add_quot ro hnd) hSpec

/-! ## 2. Unified Non-Inductive `sfEnvAddDecl0Spec` on Aligned Plain-Mode State -/

/-- **Unified Aligned Plain-Mode `sfEnvAddDecl0Spec` (`axDecl`, `defnDecl`, `thmDecl`, `quotDecl`)
(`sfV2Plain_align_to_envAddDecl0Spec_nonInd`):**
constructively discharges `sfEnvAddDecl0Spec` across ALL `4` non-inductive supported declaration
kinds (`axDecl`, `defnDecl`, `thmDecl`, and idempotent `quotDecl` unconditionally from
`v2AdPlainAlignRunMem`, delegating only the initial `quotInit = false` case to `hQuotInitFalse`). -/
theorem sfV2Plain_align_to_envAddDecl0Spec_nonInd
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB)
    {rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr : BitVec 64}
    {decl : LkDecl} {rest : Bag} {F_out : Mem 64 → Prop} {H2 : LkHeapMap}
    {ext : AllocMap} {ex : Bag} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {m3 : Mem 64}
    (hΨAd :
      let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
      let ΓAd := sfV2AdTcEnv ro Ψ_tc semL2 Γ1b
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx →
        Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
        xs mx Px Xx → Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32] xs mx Px Xx →
        Ψ_ad pIP [i64, i64, i32, i64, i64] [i32] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        xs mx Px Xx → Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32] xs mx Px Xx))
    (hopsNe : opsRaw ≠ 0#64)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    (hSup : SfSupportedDecl decl)
    (hGate : LkDeclStd3GateOk H2 ed decl)
    (hDecl : LiveDeclIn H2 declPtr decl)
    (hDeclR : HeapReach H2 (fun q => 0 < rest q) declPtr)
    (hRun : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
      H2 ext ex ed td 0#32 0#32 m3)
    (hQuotInitFalse : decl = .quotDecl → (ed.qi &&& 1#32) = 0#32 →
      sfEnvAddQuot0Spec (rt, 0#64, envPtr, ()) m3 (fun _ _ => True) (fun _ _ _ _ => False)) :
    sfEnvAddDecl0Spec Ψ_ad (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun _ _ => True) (fun _ _ _ _ => False) := by
  cases decl with
  | axDecl av =>
    exact sfV2Plain_align_to_envAddDecl0Spec_axDefnThm api ro Ψ_tc Ψ1b Ψ_ad hnd hB hΨAd hopsNe
      (Or.inl ⟨av, rfl⟩) hGate hDecl hDeclR hRun
  | defnDecl dv =>
    exact sfV2Plain_align_to_envAddDecl0Spec_axDefnThm api ro Ψ_tc Ψ1b Ψ_ad hnd hB hΨAd hopsNe
      (Or.inr (Or.inl ⟨dv, rfl⟩)) hGate hDecl hDeclR hRun
  | thmDecl tv =>
    exact sfV2Plain_align_to_envAddDecl0Spec_axDefnThm api ro Ψ_tc Ψ1b Ψ_ad hnd hB hΨAd hopsNe
      (Or.inr (Or.inr ⟨tv, rfl⟩)) hGate hDecl hDeclR hRun
  | opaqueDecl _ => exact False.elim hSup
  | mutualDefnDecl _ => exact False.elim hSup
  | inductDecl lps np tys isU => exact absurd rfl (hNotInd lps np tys isU)
  | quotDecl =>
    have hqPtr : declPtr = 9#64 := hDecl; subst hqPtr
    have hup0 : envPtr ≠ 0#64 → ∃ R0, (cell64 (envPtr + 48#64) 0#64 ⋆ R0) m3 := fun _ =>
      ed.upEnv_zero (by have hm := hRun.2.2.2.2.2.2.2; fperm hm :
        (ed.mem (H2, ext) envPtr ⋆
          (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
           lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
           lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_out)) m3)
    refine ⟨hup0, pl_spec_to_lkCps ?_⟩
    dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec]
    rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.1.1.1, by decide⟩⟩)]
    refine pl_spec_to_lkCps ?_
    dsimp only [lkObjTagSpec]
    simp only [show isTaggedScalar 9#64 = true by decide, ↓reduceIte,
      show (lkUnbox 9#64).setWidth 32 = 4#32 by decide, ne_eq, not_true_eq_false]
    have hQ0 : sfEnvAddQuot0Spec (rt, 0#64, envPtr, ()) m3 (fun _ _ => True)
        (fun _ _ _ _ => False) := by
      by_cases hqi : (ed.qi &&& 1#32) ≠ 0#32
      · exact sfV2Plain_align_to_envAddQuot0Spec_alreadyInit hRun.1 hRun.2.2.2.1.1.1 hqi
          (by have hm := hRun.2.2.2.2.2.2.2; fperm hm)
      · exact hQuotInitFalse rfl (Classical.not_not.mp hqi)
    have hEqQ : (fun (x : Tup Val [i32]) (m' : Mem 64) =>
        lkCps lkExpectOkRcSpec (rt, x.fst, ()) (fun _ _ => True) m') = (fun _ _ => True) := by
      funext ⟨rc, ⟨⟩⟩ m'
      exact propext ⟨fun _ => trivial, fun _ => by
        dsimp only [lkCps, lkExpectOkRcSpec]; split <;> trivial⟩
    refine pl_spec_to_lkCps ?_; rwa [hEqQ]

/-! ## 3. End-to-End Plain-Mode (`hooks = 0#64`) Non-Inductive `hAdSound` Closures -/

/-- **Concrete Plain-Mode (`hooks = 0#64`) Non-Inductive `hAdSound` Closure
(`sfV2Plain_hAdSound_nonInd_discharged`):**
constructively discharges the ENTIRE non-inductive half (`axDecl`, `defnDecl`, `thmDecl`,
`quotDecl`) of `sfV2Leaf_hAdSound_discharged` directly from the concrete aligned two-zone state
(`v2AdPlainAlignRunMem` + `LkMpzAllocClosedOn` + `SfDeclLoopInvCastB` + `SfScratchOwned`),
combining `sfV2Plain_align_to_opsDenEnvFramedZone`, `sfV2Plain_tcSoundOpsBCast_M0_fl128` (Plain
`sfStrict_accel_plain_sound`), and `sfV2Plain_align_to_envAddDecl0Spec_nonInd`! -/
theorem sfV2Plain_hAdSound_nonInd_discharged
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hΨTcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨTcLe : CodeSpecLe Ψ_tc (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain sfBotCodeSpec ro))
    (hB_cic : minFloor + 26 * 129 * stepCost ≤ maxB)
    (hB_safe : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB)
    {Frame : Type} {rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr tc : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {okVal : List Nat → Prop}
    {H2 : LkHeapMap} {ext : AllocMap} {rest ex : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {decl : LkDecl}
    {Roots : BitVec 64 → Prop} {RoFrame F_extra : Mem 64 → Prop}
    {m3 : Mem 64} {Q3 : Post [i32]}
    (addrs : LkTcCallbackAddrs)
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hAdRo : SfV2AdOpsRoMatch ro pChk pES pIP pDE)
    (hΨAd :
      let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
      let ΓAd := sfV2AdTcEnv ro Ψ_tc semL2 Γ1b
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx →
        Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
        xs mx Px Xx → Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32] xs mx Px Xx →
        Ψ_ad pIP [i64, i64, i32, i64, i64] [i32] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        xs mx Px Xx → Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32] xs mx Px Xx))
    (hopsNe : opsRaw ≠ 0#64)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    (hGate : LkDeclStd3GateOk H2 ed decl)
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hSup : SfSupportedDecl decl)
    (hDecl2 : LiveDeclIn H2 declPtr decl) (hRootDecl : Roots declPtr)
    (hDeclR : HeapReach H2 (fun q => 0 < rest q) declPtr)
    (hRun : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest
      (sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
      H2 ext ex ed td 0#32 0#32 m3)
    (hMpzCl : LkMpzAllocClosedOn H2 (fun p => ∃ o, H2 p = some o))
    (hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3)
    (hOwn3 : SfScratchOwned (sfScratchOwn rt)
      [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hNonEmpty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us)
    (hAxOk : ∀ av, decl = .axDecl av → okVal (List.replicate av.toConstantVal.levelParams.length 0))
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal decl)
    {invH : (Nat → Nat) → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hDet : ∀ {v1 v2 H1 H2' Fr1 Fr2 lps k1 k2 m p e1 e2},
      invH v1 H1 Fr1 .empty lps k1 m → invH v2 H2' Fr2 .empty lps k2 m →
      LiveExprIn H1 p e1 → LiveExprIn H2' p e2 → e1 = e2)
    (hCfgOf : ∀ (v : Nat → Nat),
      ∃ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0),
        cfg.base.tc = tc ∧ cfg.base.hooks = 0#64 ∧
        TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
        TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) (sfTcCompiledExtEnv Ψ_tc) ∧
        TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) (sfTcCompiledExtEnv Ψ_tc))
    (hCheckCb :
      let den := sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
        (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64 ctxRaw opsRaw
          RoFrame) [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams decl)
      ∀ {lps : List LkName} {eE : LkExpr} {ePtr lpsPtr errPtr : BitVec 64} {m : Mem 64}
        {os : List (BitVec 64)} {Q : Post [i64]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denLps m lpsPtr lps → den.denExpr m ePtr eE →
      Ψ_ad addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S ePtr ∧ LiveExprIn H ePtr eE ∧ LiveLpsIn H lpsPtr lps ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty eE) ∧
        ∀ (P : (Nat → Nat) → Post [i64]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
              "lk_tc_check" t3 t1 (tc, ePtr, lpsPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
            (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m
            (fun (raw, ()) m1 =>
              Q (raw, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (raw, ()) m1) ∧
                (∀ H' rE r', BorrowStepH S H H' → LiveExprIn H' raw rE →
                  TrExprS env lkenv lps .empty rE r' → den.denVExpr m1 raw r') ∧
                den.denEnv m1 envPtr lkenv ∧ den.denOwn m1 envPtr lkenv (raw :: os) ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
            (fun _ _ _ _ => False))
    (hEnsureSortCb :
      let den := sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
        (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64 ctxRaw opsRaw
          RoFrame) [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams decl)
      ∀ {lps : List LkName} {eE : LkExpr} {sortE' : VExpr}
        {sortEPtr tyPtr errPtr : BitVec 64} {m : Mem 64}
        {os : List (BitVec 64)} {Q : Post [i64]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denVExpr m sortEPtr sortE' → den.denExpr m tyPtr eE →
      Ψ_ad addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k sE,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S sortEPtr ∧ (tyPtr = 0#64 ∨ S tyPtr) ∧
        LiveExprIn H sortEPtr sE ∧ lkExprLC sE ∧ TrExprS env lkenv lps .empty sE sortE' ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty sE) ∧
        ∀ (P : (Nat → Nat) → Post [i64]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
              "lk_tc_ensure_sort" t3 t1 (tc, sortEPtr, tyPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
            (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m
            (fun (raw, ()) m1 =>
              Q (raw, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (raw, ()) m1) ∧
                (∀ H' uE u', BorrowStepH S H H' → LiveExprIn H' raw (.sort uE) →
                  lkLevelToVLevel lps uE = some u' → den.denVExpr m1 raw (.sort u')) ∧
                den.denEnv m1 envPtr lkenv ∧ den.denOwn m1 envPtr lkenv (raw :: os) ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
            (fun _ _ _ _ => False))
    (hIsPropCb :
      let den := sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
        (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64 ctxRaw opsRaw
          RoFrame) [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams decl)
      ∀ {lps : List LkName} {tyE : LkExpr} {tyPtr errPtr : BitVec 64} {m : Mem 64} {Q : Post [i32]},
      den.denEnv m envPtr lkenv → den.denExpr m tyPtr tyE →
      Ψ_ad addrs.isPropFn [i64, i64, i32, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S tyPtr ∧ LiveExprIn H tyPtr tyE ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty tyE) ∧
        ∀ (P : (Nat → Nat) → Post [i32]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
              "lk_tc_is_prop" t2 [i32] (tc, tyPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.isPropFn [i64, i64, i32, i64, i64] [i32]
            (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m
            (fun (r, ()) m1 =>
              Q (r, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (1#32, ()) m1) ∧
                den.denEnv m1 envPtr lkenv ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e)))
            (fun _ _ _ _ => False))
    (hIsDefEqCb :
      let den := sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
        (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64 ctxRaw opsRaw
          RoFrame) [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams decl)
      ∀ {lps : List LkName} {t' s' : VExpr} {tPtr sPtr errPtr : BitVec 64}
        {m : Mem 64} {os : List (BitVec 64)} {Q : Post [i32]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denVExpr m tPtr t' → den.denVExpr m sPtr s' →
      Ψ_ad addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k tE sE,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S tPtr ∧ S sPtr ∧
        LiveExprIn H tPtr tE ∧ LiveExprIn H sPtr sE ∧ lkExprLC tE ∧ lkExprLC sE ∧
        TrExprS env lkenv lps .empty tE t' ∧ TrExprS env lkenv lps .empty sE s' ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty tE ∧
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty sE) ∧
        ∀ (P : (Nat → Nat) → Post [i32]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
              "lk_tc_is_def_eq" t3 [i32] (tc, tPtr, sPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
            (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m
            (fun (r, ()) m1 =>
              Q (r, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (1#32, ()) m1) ∧
                den.denEnv m1 envPtr lkenv ∧ den.denOwn m1 envPtr lkenv os ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
            (fun _ _ _ _ => False))
    (hQuotInitFalse : decl = .quotDecl → (ed.qi &&& 1#32) = 0#32 →
      sfEnvAddQuot0Spec (rt, 0#64, envPtr, ()) m3 (fun _ _ => True) (fun _ _ _ _ => False))
    (hPre3 : lkCps (lkEnvAddDeclExtSpec Ψ_ad lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
      (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) Q3 m3) :
    let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64
      ctxRaw opsRaw RoFrame
    foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 =>
        Q3 (rc, ()) m4 ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧
            env.LE env' ∧
            LkEnvContainsDecl lkenv' decl ∧
            VEnvContainsDecl env' decl ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
      (fun _ _ _ _ => False) := by
  have ⟨hOpsAl, hZone3⟩ := sfV2Plain_align_to_opsDenEnvFramedZone (Roots := Roots) addrs hAddrs
    hRun hMpzCl hRef hInv3 hOwn3
  have hTcOps := (sfV2Plain_tcSoundOpsBCast_M0_fl128 deps api hL2Sub ro hL1Ro hΨTcM hΨTcLe hB_cic
    hInv3.2.1 hΨm hmE hNonEmpty hDet hCfgOf hAdRo hCheckCb hEnsureSortCb hIsPropCb hIsDefEqCb).1
  have hPre0 := sfV2Plain_align_to_envAddDecl0Spec_nonInd api ro Ψ_tc Ψ1b Ψ_ad hnd hB_safe hΨAd
    hopsNe hNotInd hSup hGate hDecl2 hDeclR hRun hQuotInitFalse
  exact sfV2Leaf_addDecl_nonInd_sound_declContains ro Ψ_ad hxb hΨm hL1 hShortNm hGd hΨM hΨA
    hM0 hA0 hNotInd hGate hRef hSup hDecl2 hRootDecl hInv3 hOpsAl addrs hZone3
    ⟨okVal, hAxOk, hLvlB, hTcOps⟩ hPre0 hPre3

/-- **Projection to `sfV2Leaf_addDecl_nonInd_sound`'s exact non-inductive postcondition
(`sfV2Plain_hAdSound_nonInd_discharged_std3`):**
drops the declaration-containment conjuncts when only `sfV2Leaf_addDecl_nonInd_sound`'s base
postcondition (including its 2-element `SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw),
(216#64, stRaw)] m4`, matching `sfV2Leaf_addDecl_nonInd_sound` rather than
`sfV2Leaf_hAdSound_discharged`'s 3-element list) is needed! -/
theorem sfV2Plain_hAdSound_nonInd_discharged_std3
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hΨTcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨTcLe : CodeSpecLe Ψ_tc (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain sfBotCodeSpec ro))
    (hB_cic : minFloor + 26 * 129 * stepCost ≤ maxB)
    (hB_safe : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB)
    {Frame : Type} {rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr tc : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {okVal : List Nat → Prop}
    {H2 : LkHeapMap} {ext : AllocMap} {rest ex : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {decl : LkDecl}
    {Roots : BitVec 64 → Prop} {RoFrame F_extra : Mem 64 → Prop}
    {m3 : Mem 64} {Q3 : Post [i32]}
    (addrs : LkTcCallbackAddrs)
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hAdRo : SfV2AdOpsRoMatch ro pChk pES pIP pDE)
    (hΨAd :
      let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
      let ΓAd := sfV2AdTcEnv ro Ψ_tc semL2 Γ1b
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx →
        Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
        xs mx Px Xx → Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32] xs mx Px Xx →
        Ψ_ad pIP [i64, i64, i32, i64, i64] [i32] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        xs mx Px Xx → Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32] xs mx Px Xx))
    (hopsNe : opsRaw ≠ 0#64)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    (hGate : LkDeclStd3GateOk H2 ed decl)
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hSup : SfSupportedDecl decl)
    (hDecl2 : LiveDeclIn H2 declPtr decl) (hRootDecl : Roots declPtr)
    (hDeclR : HeapReach H2 (fun q => 0 < rest q) declPtr)
    (hRun : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest
      (sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
      H2 ext ex ed td 0#32 0#32 m3)
    (hMpzCl : LkMpzAllocClosedOn H2 (fun p => ∃ o, H2 p = some o))
    (hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3)
    (hOwn3 : SfScratchOwned (sfScratchOwn rt)
      [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hNonEmpty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us)
    (hAxOk : ∀ av, decl = .axDecl av → okVal (List.replicate av.toConstantVal.levelParams.length 0))
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal decl)
    {invH : (Nat → Nat) → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hDet : ∀ {v1 v2 H1 H2' Fr1 Fr2 lps k1 k2 m p e1 e2},
      invH v1 H1 Fr1 .empty lps k1 m → invH v2 H2' Fr2 .empty lps k2 m →
      LiveExprIn H1 p e1 → LiveExprIn H2' p e2 → e1 = e2)
    (hCfgOf : ∀ (v : Nat → Nat),
      ∃ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0),
        cfg.base.tc = tc ∧ cfg.base.hooks = 0#64 ∧
        TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
        TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) (sfTcCompiledExtEnv Ψ_tc) ∧
        TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) (sfTcCompiledExtEnv Ψ_tc))
    (hCheckCb :
      let den := sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
        (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64 ctxRaw opsRaw
          RoFrame) [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams decl)
      ∀ {lps : List LkName} {eE : LkExpr} {ePtr lpsPtr errPtr : BitVec 64} {m : Mem 64}
        {os : List (BitVec 64)} {Q : Post [i64]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denLps m lpsPtr lps → den.denExpr m ePtr eE →
      Ψ_ad addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S ePtr ∧ LiveExprIn H ePtr eE ∧ LiveLpsIn H lpsPtr lps ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty eE) ∧
        ∀ (P : (Nat → Nat) → Post [i64]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
              "lk_tc_check" t3 t1 (tc, ePtr, lpsPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
            (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m
            (fun (raw, ()) m1 =>
              Q (raw, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (raw, ()) m1) ∧
                (∀ H' rE r', BorrowStepH S H H' → LiveExprIn H' raw rE →
                  TrExprS env lkenv lps .empty rE r' → den.denVExpr m1 raw r') ∧
                den.denEnv m1 envPtr lkenv ∧ den.denOwn m1 envPtr lkenv (raw :: os) ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
            (fun _ _ _ _ => False))
    (hEnsureSortCb :
      let den := sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
        (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64 ctxRaw opsRaw
          RoFrame) [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams decl)
      ∀ {lps : List LkName} {eE : LkExpr} {sortE' : VExpr}
        {sortEPtr tyPtr errPtr : BitVec 64} {m : Mem 64}
        {os : List (BitVec 64)} {Q : Post [i64]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denVExpr m sortEPtr sortE' → den.denExpr m tyPtr eE →
      Ψ_ad addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k sE,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S sortEPtr ∧ (tyPtr = 0#64 ∨ S tyPtr) ∧
        LiveExprIn H sortEPtr sE ∧ lkExprLC sE ∧ TrExprS env lkenv lps .empty sE sortE' ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty sE) ∧
        ∀ (P : (Nat → Nat) → Post [i64]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
              "lk_tc_ensure_sort" t3 t1 (tc, sortEPtr, tyPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
            (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m
            (fun (raw, ()) m1 =>
              Q (raw, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (raw, ()) m1) ∧
                (∀ H' uE u', BorrowStepH S H H' → LiveExprIn H' raw (.sort uE) →
                  lkLevelToVLevel lps uE = some u' → den.denVExpr m1 raw (.sort u')) ∧
                den.denEnv m1 envPtr lkenv ∧ den.denOwn m1 envPtr lkenv (raw :: os) ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
            (fun _ _ _ _ => False))
    (hIsPropCb :
      let den := sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
        (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64 ctxRaw opsRaw
          RoFrame) [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams decl)
      ∀ {lps : List LkName} {tyE : LkExpr} {tyPtr errPtr : BitVec 64} {m : Mem 64} {Q : Post [i32]},
      den.denEnv m envPtr lkenv → den.denExpr m tyPtr tyE →
      Ψ_ad addrs.isPropFn [i64, i64, i32, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S tyPtr ∧ LiveExprIn H tyPtr tyE ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty tyE) ∧
        ∀ (P : (Nat → Nat) → Post [i32]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
              "lk_tc_is_prop" t2 [i32] (tc, tyPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.isPropFn [i64, i64, i32, i64, i64] [i32]
            (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m
            (fun (r, ()) m1 =>
              Q (r, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (1#32, ()) m1) ∧
                den.denEnv m1 envPtr lkenv ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e)))
            (fun _ _ _ _ => False))
    (hIsDefEqCb :
      let den := sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
        (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64 ctxRaw opsRaw
          RoFrame) [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams decl)
      ∀ {lps : List LkName} {t' s' : VExpr} {tPtr sPtr errPtr : BitVec 64}
        {m : Mem 64} {os : List (BitVec 64)} {Q : Post [i32]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denVExpr m tPtr t' → den.denVExpr m sPtr s' →
      Ψ_ad addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k tE sE,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S tPtr ∧ S sPtr ∧
        LiveExprIn H tPtr tE ∧ LiveExprIn H sPtr sE ∧ lkExprLC tE ∧ lkExprLC sE ∧
        TrExprS env lkenv lps .empty tE t' ∧ TrExprS env lkenv lps .empty sE s' ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty tE ∧
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty sE) ∧
        ∀ (P : (Nat → Nat) → Post [i32]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
              "lk_tc_is_def_eq" t3 [i32] (tc, tPtr, sPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
            (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m
            (fun (r, ()) m1 =>
              Q (r, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (1#32, ()) m1) ∧
                den.denEnv m1 envPtr lkenv ∧ den.denOwn m1 envPtr lkenv os ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
            (fun _ _ _ _ => False))
    (hQuotInitFalse : decl = .quotDecl → (ed.qi &&& 1#32) = 0#32 →
      sfEnvAddQuot0Spec (rt, 0#64, envPtr, ()) m3 (fun _ _ => True) (fun _ _ _ _ => False))
    (hPre3 : lkCps (lkEnvAddDeclExtSpec Ψ_ad lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
      (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) Q3 m3) :
    let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64
      ctxRaw opsRaw RoFrame
    foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 =>
        Q3 (rc, ()) m4 ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧
            env.LE env' ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
      (fun _ _ _ _ => False) := by
  have ⟨hOpsAl, hZone3⟩ := sfV2Plain_align_to_opsDenEnvFramedZone (Roots := Roots) addrs hAddrs
    hRun hMpzCl hRef hInv3 hOwn3
  have hTcOps := (sfV2Plain_tcSoundOpsBCast_M0_fl128 deps api hL2Sub ro hL1Ro hΨTcM hΨTcLe hB_cic
    hInv3.2.1 hΨm hmE hNonEmpty hDet hCfgOf hAdRo hCheckCb hEnsureSortCb hIsPropCb hIsDefEqCb).1
  have hPre0 := sfV2Plain_align_to_envAddDecl0Spec_nonInd api ro Ψ_tc Ψ1b Ψ_ad hnd hB_safe hΨAd
    hopsNe hNotInd hSup hGate hDecl2 hDeclR hRun hQuotInitFalse
  exact sfV2Leaf_addDecl_nonInd_sound ro Ψ_ad hxb hΨm hL1 hShortNm hGd hΨM hΨA
    hM0 hA0 hNotInd hGate hRef hSup hDecl2 hRootDecl hInv3 hOpsAl addrs hZone3
    ⟨okVal, hAxOk, hLvlB, hTcOps⟩ hPre0 hPre3

end

#assert_std3 sfV2Plain_align_to_envAddQuot_v2_uncond
#assert_std3 sfV2Plain_align_to_envAddDecl0Spec_nonInd
#assert_std3 sfV2Plain_hAdSound_nonInd_discharged
#assert_std3 sfV2Plain_hAdSound_nonInd_discharged_std3

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundPlain
