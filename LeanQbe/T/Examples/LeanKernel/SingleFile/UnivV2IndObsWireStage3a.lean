/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWirePos
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireTcVer
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage3Main
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage13SemProps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseStages
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseSafe
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseInd
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeClean
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseTcBridge
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundL1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlue
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs End-to-End Wire — Stage-3 Positivity Environment & Version Tracker
  (`SingleFile/UnivV2IndObsWireStage3a`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`ws3PosGuard`, `ws3MkLocGuard`, `ws3TcPreGuard`, `ws3TcPostGuard`, `ws3_posEnv`:**
   intercepts `"lk_v2_ind_check_positivity"`, `"lk_v2_ind_mk_local_for"`, and
   `"lk_v2_ind_tc_{check,infer,ensure_sort}"` with the pure-data + cache-soundness invariants
   (`v2ObsPiSpineInert`, `v2ObsEnvSlotsMatch`, `v2ObsEnvMetaMatch`, `v2ObsLctxAllCdeclNoLet`,
   `v2ObsLctxFreshAt`, `v2ObsLctxNoDup`, `v2ObsWireS3CacheReady` covering `c2`/`c3` WHNF +
   all-5-cache `c0`..`c4` `.letE`-freedom + `tdCicOk`) so `v2ObsWire_checkPositivity_of_canon` +
   constructive `v2ObsWireLctxOk` discharge Stage 3's `V2IndObsStage3Callees` with **ZERO
   `hNonEasy`, ZERO `hMkLoc`, ZERO `hLctxPar`!**
2. **`v2ObsWire_posEnv_stage3Callees`:**
   constructs full `V2IndObsStage3Callees ... (ws3_posEnv Γc ...)` directly from compiled
   `sfV2IndCanonPreEnv` + `v2ObsWire_checkPositivity_of_canon` + constructive `v2ObsWireLctxOk`
   (**ZERO `hNonEasy`, ZERO `hSync`, ZERO `hMkLoc`, ZERO `hLctxPar`**).
3. **`v2ObsWire_checkPositivity_ver_of_canon`:**
   proves that compiled `lk_v2_ind_check_positivity` on `sfV2IndCanonPreEnv` preserves BOTH
   `prc = 0#32 → td'.envVer = lkTcEnvVerTag envRaw ed.ver` AND `v2ObsWireS3CacheReady` (`c2`/`c3`
   WHNF + all-5-cache `c0`..`c4` `.letE`-freedom + `tdCicOk`) via `v2ObsWire_tcWhnf_ver_of_canon` +
   `v2Obs_whnfInert_whnfNoLetReady_P_of_canon`.
4. **`v2ObsWire_isPosField_of_wfCastB` & `v2ObsWire_ctorFieldsClean_setConst_ax`:**
   pure helpers extracting `IsPosField` from `V2IndObsCtorFieldsWFCastB` and lifting
   `v2ObsCtorFieldsClean` across the temporary Stage-3 `axInfo` entry.
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsWireStage3a leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireStage3a

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone Core.Cert Core.FullCert
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open TypeChecker.LocalCtxProofs TypeChecker.EngineWpState
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcDefEqDeltaWpBase (liveExprIn_liveObjAtH)
open UnivTcDefEqStructWpBase (lc_of_open_fvar)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivMpzBoundLeBase (lkHeapReachPart heapReach_mono_leOn_sub)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcFullCicBase (TcCastMeta TcInferPreCastB TrExprCohSub lkExprLC LkExprLevelsBound)
open UnivV2SoundStepLeafCloseDet (LkCoreObjsRo lkLiveHeapInvCore_iff_at
  lkLiveHeapInvCoreAt_split_mObj sameMem_ctor_eq sameMem_name_det)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSoundCtors UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2SimpleIndSafeL1 (lkLctxGetTypeSpec)
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeTcAdapters
open UnivV2SimpleIndSafeChecks1 UnivV2SimpleIndSafeCheckCtorsBase
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage1Loop
open UnivV2IndObsStage1Walk UnivV2IndObsStage12 UnivV2IndObsStage3Base UnivV2IndObsStage3Pos
open UnivV2IndObsStage3Walk UnivV2IndObsStage3TeleBase UnivV2IndObsStage3Main
open UnivV2IndObsStage4 (v2Obs_lkenv_setConst_self_s4 v2Obs_lkenv_setConst_ne_s4)
open UnivV2IndObsDischargePass5Base (v2Obs_p5_inst1_step)
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe UnivV2IndObsCalleesCloseStages
open UnivV2IndObsFullyClosedTcEasy
open UnivV2SoundStepLeafCloseInd
open UnivV2IndObsFinalCloseTcBridge (v2Obs_liveHeapInv_expr_det)
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnfCore
open UnivV2IndObsFieldBridgeWhnf2 UnivV2IndObsFieldBridgeC1 UnivV2IndObsFieldBridgeClean
open UnivV2IndObsFieldBridgeRecArg (v2Obs_canon_has_exprEqv)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLeExtraSpecs sfMpzBoundLe_lift_asm
  sfMpzBoundLe_lift_extra)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv)
open UnivTcCicRuntimeWp (lkUnivRtCoreSpecsTable lkUnivRtCoreExtraSpecs)
open UnivTcBudgetStepSoundL1 (sfTcReachL1Fns)
open UnivV2Layer1bGlue (sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1)
open UnivV2IndObsWireBase UnivV2IndObsWireEnv UnivV2IndObsWireTcVer UnivV2IndObsWirePos
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Pure Helpers: Same-Memory `lctx` Transfer, `IsPosField`, & Clean-Ctor Preservation -/

private theorem ws3a_liveHeapInv_split_ro {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (h : LkLiveHeapInv rt H m) :
    ∃ mObj R, LkCoreObjsRo H mObj ∧ (Eq mObj ⋆ R) m := by
  obtain ⟨F, hm⟩ := h
  obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp hm
  obtain ⟨_, hA'⟩ := lkLiveHeapInvCore_iff_at.mp hA
  obtain ⟨_, _, mObj, hRo, hmSp, _⟩ := lkLiveHeapInvCoreAt_split_mObj
    (sep_iff.mpr ⟨mA, mB, hu, hd, hA', hB⟩)
  exact ⟨mObj, _, hRo, by fperm hmSp⟩

private theorem ws3a_mem_lctxFresh_noDup_transfer {rt lh : BitVec 64} {H1 H2 : LkHeapMap}
    {lctxN1 lctxN2 : List (BitVec 64)} {pfxNm : LkName} {ng : BitVec 64} {m : Mem 64}
    (hLh1 : LkLiveHeapInv rt H1 m) (hLh2 : LkLiveHeapInv rt H2 m)
    (hLc1 : LiveLctxChainMemSafe H1 lctxN1 lh) (hLc2 : LiveLctxChainMemSafe H2 lctxN2 lh)
    (hCd1 : v2ObsLctxAllCdecl H1 lctxN1)
    (hFr1 : v2ObsLctxFreshAt pfxNm ng H1 lctxN1) (hNd1 : v2ObsLctxNoDup H1 lctxN1) :
    v2ObsLctxFreshAt pfxNm ng H2 lctxN2 ∧ v2ObsLctxNoDup H2 lctxN2 := by
  obtain ⟨hEqL, _⟩ := v2ObsWire_mem_lctxAllCdecl_transfer hLh1 hLh2 hLc1 hLc2 hCd1
  subst hEqL
  obtain ⟨mObj1, _, hRo1, hm1⟩ := ws3a_liveHeapInv_split_ro hLh1
  obtain ⟨mObj2, _, hRo2, hm2⟩ := ws3a_liveHeapInv_split_ro hLh2
  have hNodeBack : ∀ q ∈ lctxN1, ∀ dp2 np2 sc2 fid2,
      LkTwoZoneCtor H2 LkPersistMap.empty q 0 [dp2, np2] sc2 →
      UnivTcTotalTermBase.LiveLctxEntryMemSafe H2 dp2 fid2 →
      ∃ dp1 np1 sc1, LkTwoZoneCtor H1 LkPersistMap.empty q 0 [dp1, np1] sc1 ∧
        UnivTcTotalTermBase.LiveLctxEntryMemSafe H1 dp1 fid2 := by
    have go : ∀ {p : BitVec 64} {ns : List (BitVec 64)},
        LiveLctxChainMemSafe H1 ns p →
        ∀ q ∈ ns, ∀ dp2 np2 sc2 fid2,
          LkTwoZoneCtor H2 LkPersistMap.empty q 0 [dp2, np2] sc2 →
          UnivTcTotalTermBase.LiveLctxEntryMemSafe H2 dp2 fid2 →
          ∃ dp1 np1 sc1, LkTwoZoneCtor H1 LkPersistMap.empty q 0 [dp1, np1] sc1 ∧
            UnivTcTotalTermBase.LiveLctxEntryMemSafe H1 dp1 fid2 := by
      intro p ns h1; induction h1 with
      | nil => intro _ h; cases h
      | @cons p dp1 np1 rest fid1 _ hc1 hent1 _ ih =>
        intro q hq dp2 np2 sc2 fid2 hc2 hent2
        rcases List.mem_cons.mp hq with rfl | htl
        · obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
          injection hOs with hdp _; subst hdp
          have hFidEq : fid1 = fid2 := by
            rcases hent1 with ⟨_, fp1, _, _, _, _, _, _, hcD1, _, hf1, _, _⟩ |
              ⟨_, fp1, _, _, _, _, _, _, _, hcD1, _, hf1, _, _, _⟩ <;>
            rcases hent2 with ⟨_, fp2, _, _, _, _, _, _, hcD2, _, hf2, _, _⟩ |
              ⟨_, fp2, _, _, _, _, _, _, _, hcD2, _, hf2, _, _, _⟩
            · obtain ⟨_, hOsD, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcD1 hcD2
              injection hOsD with _ h1; injection h1 with hfp _; subst hfp
              exact sameMem_name_det hRo1 hRo2 hm1 hm2 hf1 hf2
            · exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcD1 hcD2).1 (by decide)
            · exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcD1 hcD2).1 (by decide)
            · obtain ⟨_, hOsD, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcD1 hcD2
              injection hOsD with _ h1; injection h1 with hfp _; subst hfp
              exact sameMem_name_det hRo1 hRo2 hm1 hm2 hf1 hf2
          subst hFidEq
          exact ⟨dp1, np1, _, hc1, hent1⟩
        · exact ih q htl dp2 np2 sc2 fid2 hc2 hent2
    exact go hLc1
  refine ⟨fun q hq dp2 np2 sc2 fid2 hc2 hent2 k hfid => ?_,
    fun q1 hq1 q2 hq2 dp1 np1 sc1 dp2 np2 sc2 fid hc1 hent1 hc2 hent2 => ?_⟩
  · obtain ⟨dp1, np1, sc1, hc1, hent1⟩ := hNodeBack q hq dp2 np2 sc2 fid2 hc2 hent2
    exact hFr1 q hq dp1 np1 sc1 fid2 hc1 hent1 k hfid
  · obtain ⟨dp1', np1', sc1', hc1', hent1'⟩ := hNodeBack q1 hq1 dp1 np1 sc1 fid hc1 hent1
    obtain ⟨dp2', np2', sc2', hc2', hent2'⟩ := hNodeBack q2 hq2 dp2 np2 sc2 fid hc2 hent2
    exact hNd1 q1 hq1 q2 hq2 dp1' np1' sc1' dp2' np2' sc2' fid hc1' hent1' hc2' hent2'

private theorem ws3a_lookupFVar_mem_entries : ∀ {es : List (Option LkName × VLocalDecl)}
    {fid : LkName} {v : VExpr},
    vLCtxLookupFVar es fid = some v → ∃ entry ∈ es, entry.1 = some fid
  | [], _, _, h => by simp [vLCtxLookupFVar] at h
  | (some fv, .vlam A) :: rest, id, v, h => by
    unfold vLCtxLookupFVar at h
    by_cases he : fv == id
    · exact ⟨(some fv, .vlam A), List.mem_cons_self, congrArg some (eq_of_beq he)⟩
    · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨w, hw, _⟩ := h
      obtain ⟨e, hm, h1⟩ := ws3a_lookupFVar_mem_entries hw
      exact ⟨e, List.mem_cons_of_mem _ hm, h1⟩
  | (none, .vlam _) :: rest, id, v, h => by
    unfold vLCtxLookupFVar at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨w, hw, _⟩ := h
    obtain ⟨e, hm, h1⟩ := ws3a_lookupFVar_mem_entries hw
    exact ⟨e, List.mem_cons_of_mem _ hm, h1⟩
  | (some fv, .vlet A val) :: rest, id, v, h => by
    unfold vLCtxLookupFVar at h
    by_cases he : fv == id
    · exact ⟨(some fv, .vlet A val), List.mem_cons_self, congrArg some (eq_of_beq he)⟩
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨e, hm, h1⟩ := ws3a_lookupFVar_mem_entries h
      exact ⟨e, List.mem_cons_of_mem _ hm, h1⟩
  | (none, .vlet _ _) :: rest, id, v, h => by
    unfold vLCtxLookupFVar at h
    obtain ⟨e, hm, h1⟩ := ws3a_lookupFVar_mem_entries h
    exact ⟨e, List.mem_cons_of_mem _ hm, h1⟩

private theorem ws3a_lctx_lh_reach {H : LkHeapMap} {lh : BitVec 64} {lctxN : List (BitVec 64)}
    (hLctx : LiveLctxChainMemSafe H lctxN lh) (hne : lh ≠ 1#64) :
    HeapReach H (rcSupp (v2BagOfOptPtr lh)) lh := by
  cases hLctx with
  | nil => exact absurd rfl hne
  | cons _ hc _ _ =>
    exact TwoZoneReach.root (by
      simp only [rcSupp, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
      simp only [bagSingle, ↓reduceIte]; omega)

public section

/-- Extract `vd.IsPosField (fi + k) fs[k]` for every field directly from
`V2IndObsCtorFieldsWFCastB`. -/
theorem v2ObsWire_isPosField_of_wfCastB {InBound : Nat → Prop} {bud : VBudget}
    {vd : VInductDecl} {envInd : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat} :
    ∀ {fi : Nat} {Γ fs : List VExpr} {us : List VLevel},
      V2IndObsCtorFieldsWFCastB InBound bud vd envInd oc v fi Γ fs us →
      ∀ k (hk : k < fs.length), vd.IsPosField (fi + k) (fs[k]'hk)
  | _, _, [], [], _, _, hk => nomatch hk
  | _, _, [], _ :: _, h, _, _ => False.elim h
  | _, _, _ :: _, [], h, _, _ => False.elim h
  | fi, Γ, f :: fs, _ :: us, ⟨_, _, _, _, hpos, _⟩, 0, _ => by simpa using hpos
  | fi, Γ, f :: fs, _ :: us, ⟨_, _, _, _, _, hrest⟩, k + 1, hk => by
    have hk' : k < fs.length := Nat.lt_of_succ_lt_succ hk
    have h := v2ObsWire_isPosField_of_wfCastB hrest k hk'
    have hEq : fi + 1 + k = fi + (k + 1) := by omega
    rw [hEq] at h; simpa using h

/-- Adding the temporary Stage-3 `axInfo` entry preserves `v2ObsCtorFieldsClean`. -/
theorem v2ObsWire_ctorFieldsClean_setConst_ax {lkenv : LkEnv} {lkIt : LkInductiveType}
    {av : LkAxiomVal} (hClean : v2ObsCtorFieldsClean lkenv lkIt = true) :
    v2ObsCtorFieldsClean (lkenv.setConst (.axInfo av)) lkIt = true := by
  let lkenv' := lkenv.setConst (.axInfo av)
  have hDefM : ∀ nm,
      (match lkenv.find? nm with | some (.defnInfo _) => false | _ => true) = true →
      (match lkenv'.find? nm with | some (.defnInfo _) => false | _ => true) = true := by
    intro nm hm
    by_cases hEq : nm = (LkConstInfo.axInfo av).name
    · rw [hEq, v2Obs_lkenv_setConst_self_s4]
    · rw [v2Obs_lkenv_setConst_ne_s4 hEq]; exact hm
  have hDefRecM : ∀ nm,
      (match lkenv.find? nm with
        | some (.defnInfo _) | some (.recInfo _) => false | _ => true) = true →
      (match lkenv'.find? nm with
        | some (.defnInfo _) | some (.recInfo _) => false | _ => true) = true := by
    intro nm hm
    by_cases hEq : nm = (LkConstInfo.axInfo av).name
    · rw [hEq, v2Obs_lkenv_setConst_self_s4]
    · rw [v2Obs_lkenv_setConst_ne_s4 hEq]; exact hm
  have hWhnf : ∀ e, v2ObsWhnfInertOpenOn lkenv e = true → v2ObsWhnfInertOpenOn lkenv' e = true := by
    intro e; cases e with
    | bvar _ | mvar _ | sort _ | forallE _ _ _ _ | lit _ | fvar _ | lam _ _ _ _ => exact id
    | const nm _ => exact hDefM nm
    | app f a =>
      intro h; dsimp only [v2ObsWhnfInertOpenOn] at h ⊢
      cases hhd : (UnivTcDefEqDeltaWpBase.lkExprAppDecomp (.app f a)).1 with
      | const nm _ =>
        rw [hhd] at h; simp only [Bool.and_eq_true] at h ⊢
        exact ⟨h.1, hDefRecM nm h.2⟩
      | bvar _ | fvar _ => rfl
      | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
        | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
        rw [hhd] at h; cases h
    | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => intro h; cases h
  have hPi : ∀ e, v2ObsPiSpineInert lkenv e = true → v2ObsPiSpineInert lkenv' e = true := by
    intro e; induction e with
    | forallE _ _ bd _ _ ihb => exact ihb
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => exact hWhnf _
  have hCt : ∀ e, v2ObsCtorTypeClean lkenv e = true → v2ObsCtorTypeClean lkenv' e = true := by
    intro e; induction e with
    | forallE _ dom bd _ _ ihb =>
      intro hc; simp only [v2ObsCtorTypeClean, Bool.and_eq_true] at hc ⊢
      exact ⟨⟨⟨hPi dom hc.1.1.1, hc.1.1.2⟩, hc.1.2⟩, ihb hc.2⟩
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      intro hc; simp only [v2ObsCtorTypeClean, Bool.and_eq_true] at hc ⊢
      exact ⟨hWhnf _ hc.1, hc.2⟩
  exact List.all_eq_true.mpr fun c hc => hCt c.type (List.all_eq_true.mp hClean c hc)

/-- Lifting `v2ObsEnvNoLet` across the temporary Stage-3 `axInfo` entry. -/
theorem v2ObsWire_envNoLet_setConst_ax {lkenv : LkEnv} {av : LkAxiomVal}
    (hEnvNl : v2ObsEnvNoLet lkenv) (hTyNl : v2ObsExprNoLet av.toConstantVal.type = true) :
    v2ObsEnvNoLet (lkenv.setConst (.axInfo av)) := by
  intro nm ci hfind
  by_cases hEq : nm = (LkConstInfo.axInfo av).name
  · rw [hEq, v2Obs_lkenv_setConst_self_s4] at hfind; cases hfind; exact hTyNl
  · rw [v2Obs_lkenv_setConst_ne_s4 hEq] at hfind; exact hEnvNl nm ci hfind

/-- Exact `lk_lctx_get_type` stepper on a `v2ObsLctxAllCdeclNoLet` + `v2ObsLctxNoDup` local context:
returns `v2ObsExprNoLet ptyE = true` for the live type of any `cdecl` fvar in `lctxN`! -/
theorem ws3a_lctx_get_type_noLet_step {Γ : Env}
    {st rt pool envRaw stRaw lh ln fvP pnmP : BitVec 64} {te : BitVec 32} {fid : LkName}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hGetTy : Γ.Has "lk_lctx_get_type" lkLctxGetTypeSpec)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m)
    (hCd : v2ObsLctxAllCdeclNoLet H lctxN) (hNd : v2ObsLctxNoDup H lctxN)
    (hcFv : LkTwoZoneCtor H LkPersistMap.empty fvP 1 [pnmP]
      (scalarToBytes i64 (LkExpr.fvar fid).data))
    (hFid : LiveNameIn H pnmP fid)
    (hFvR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))))
      fvP)
    (hMem : v2FvarInLctx H lctxN fid) :
    v2Call1 Γ "lk_lctx_get_type" [i64, i64] i64 (st + 168#64, pnmP, ())
      (fun pty m' => m' = m ∧ ∃ ptyE, LiveExprIn H pty ptyE ∧ v2ObsExprNoLet ptyE = true) m := by
  obtain ⟨ptyE0, hFvarTy, hNl0⟩ : ∃ tyE, v2ObsLctxFvarTy H lctxN fid tyE ∧
      v2ObsExprNoLet tyE = true := by
    obtain ⟨p, dp, np, hp, hcP, hEnt⟩ := hMem
    obtain ⟨dp0, np0, _, hcP0, ip0, fp0, up0, tp0, _, ty0, hcD0, hTy0, hNl0⟩ := hCd p hp
    have hEqP : dp0 = dp := by
      rcases hcP.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, h, _⟩
      · rcases hcP0.2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, h, _⟩
        · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2; cases hp2; rfl
        · cases h
      · cases h
    subst hEqP
    rcases hEnt with ⟨ip, fp, up, tp, idx, un, tyE, bi, hcD, hIdx, hFp, hUp, hTy⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hcD, _, _, _, _, _⟩
    · have hEqT : tp = tp0 := by
        rcases hcD.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, h, _⟩
        · rcases hcD0.2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, h, _⟩
          · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2; cases hp2; rfl
          · cases h
        · cases h
      have hTyEq := liveExprIn_func hPre.2.2.2.2.2.2.2.2.1.1.1 hTy (hEqT ▸ hTy0)
      exact ⟨tyE, ⟨p, dp0, np, ip, fp, up, tp, idx, un, bi, hp, hcP, hcD, hIdx, hFp, hUp, hTy⟩,
        hTyEq ▸ hNl0⟩
    · exfalso; rcases hcD0.2.2 with ⟨o1, ho1, ht1, _, _⟩ | ⟨_, h, _⟩
      · rcases hcD.2.2 with ⟨o2, ho2, ht2, _, _⟩ | ⟨_, h, _⟩
        · rw [ho1] at ho2; cases ho2; exact absurd (ht1.symm.trans ht2) (by decide)
        · cases h
      · cases h
  let Rfull := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
  have hLh : LkLiveHeapInv rt H m :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  have hSub := v2HeapInv_strictSub hPre.2.2.2.2.2.2.2.2.1
  let Hsub := lkHeapReachPart H (rcSupp Rfull)
  have hLeP : LkHeapLeOn (HeapReach H (rcSupp Rfull)) H Hsub := fun p o hp hH =>
    ⟨o, by unfold Hsub lkHeapReachPart; rw [ite_eq_left hp]; exact hH, rfl, rfl, rfl, rfl⟩
  have hLeBack : LkHeapLeOn (fun _ => True) Hsub H := fun p o _ hS =>
    ⟨o, hSub.1 p o hS, rfl, rfl, rfl, rfl⟩
  have hWfSub : LkHeapWf Hsub := fun p o ho => by
    unfold Hsub lkHeapReachPart at ho; split at ho
    · exact hPre.2.2.2.2.2.2.2.2.1.1.1 p o ho
    · cases ho
  have hLhSub := UnivMpzBoundLeCache.lkLiveHeapInv_of_sub hLh hSub.1
  have hLhR : lh ≠ 1#64 → HeapReach H (rcSupp Rfull) lh := fun hne =>
    heapReach_mono_roots (fun q hq => by simp only [Rfull, rcSupp, bagAdd] at hq ⊢; omega)
      (ws3a_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 hne)
  have hLctxSub : LiveLctxChainMemSafe Hsub lctxN lh := by
    cases hPre.2.2.2.2.2.2.2.1 with
    | nil => exact .nil
    | cons h1 hc he' hr' =>
      exact liveLctxChainMemSafe_mono_on hLeP (heapClosed_reach H _)
        (hLhR (fun hEq => by subst hEq; exact absurd hc.2.1 (by decide))) (.cons h1 hc he' hr')
  have hFdFvar := v2Obs_lctxFindDeclFvar_ty (rt := rt) (lctx := st + 168#64) (lh := lh) (ln := ln)
    (lp := pool) (e := fvP) (X := fun _ _ _ _ => False) hPre.2.2.1 hLhSub hWfSub hSub.2.1
    hLctxSub (v2ObsLctxNoDup_mono hLeP hWfSub hPre.2.2.2.2.2.2.2.1 hLhR hNd)
    (v2ObsLctxFvarTy_mono hLeP hPre.2.2.2.2.2.2.2.1 hLhR hFvarTy)
    ⟨_, by unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm; unfold lkLocalCtxMem
           fperm hm⟩
    (liveExprIn_mono_on hLeP (heapClosed_reach H _) hFvR ⟨pnmP, hcFv, hFid⟩)
    (Q := fun (d, _) m1 => if d = 0#64 then False
      else lkCtorGetSpec (d, 3#32, ()) m1 (fun r m' => m' = m ∧ ∃ ptyE, LiveExprIn H r.1 ptyE ∧
        v2ObsExprNoLet ptyE = true) (fun _ _ _ _ => False))
    fun dp ip fp up tp scD hdpNe hcD hTy => by
      dsimp only; rw [ite_eq_right hdpNe]
      have ⟨_, _, _, hGet⟩ := v2_ctor_obj_cell64 (rt := rt) hcD (k := 3) (by simp) (by simp)
      exact hGet (by decide) m hLhSub _ _
        ⟨rfl, ptyE0, liveExprIn_mono_on hLeBack (fun _ _ _ _ => trivial) trivial hTy, hNl0⟩
  dsimp only [lkLctxFindDeclFvarSpec] at hFdFvar
  have hGuardNe : ¬ (st + 168#64 = 0#64 ∨ fvP = 0#64 ∨ isTaggedScalar fvP = true) := by
    intro h; rcases h with h | h | h
    · exact hPre.2.2.1 h
    · exact hcFv.1 h
    · rw [hcFv.2.1] at h; cases h
  rw [ite_eq_right hGuardNe] at hFdFvar
  rcases hFdFvar with ⟨hdr, _, hmH, hbr⟩
  obtain ⟨hdr0, _, htg0, _, _, hmH0⟩ := UnivTcCicEnvWpBase.liveCtor_sep hLh hcFv
  have hhdrEq : hdr = hdr0 := by
    have h1 := sep_mono (fun _ h => LeanObjHdr.bytesRep_atPtr_eq_cell64 fvP hdr ▸ h) hmH
    have h2 := sep_mono (fun _ h => LeanObjHdr.bytesRep_atPtr_eq_cell64 fvP hdr0 ▸ h)
      (by fperm hmH0 : (LeanObjHdr.bytesRep.atPtr fvP hdr0 ⋆ _) m)
    have hw := Option.some.inj ((loadVal_cell64 (by fperm h1)).symm.trans
      (loadVal_cell64 (by fperm h2)))
    rw [← LeanObjHdr.fromWord_toWord hdr, hw, LeanObjHdr.fromWord_toWord hdr0]
  rw [hhdrEq, ite_eq_right (by have : hdr0.tag = 1#8 := BitVec.eq_of_toNat_eq (by simpa using htg0)
                               rw [this]; decide)] at hbr
  rcases hbr with ⟨pnm', _, hmPnm', hFind⟩
  have ⟨_, _, _, hGet0⟩ := v2_ctor_obj_cell64 (rt := rt) hcFv (k := 0) (by simp) (by simp)
  have hPnm0 := hGet0 (by decide) m hLh (fun r _ => r = (pnmP, ())) (fun _ _ _ _ => False) rfl
  rcases hPnm0 with ⟨v0, _, hm0, hEq0⟩
  have hv0 : v0 = pnmP := (Prod.mk.inj hEq0).1; rw [hv0] at hm0
  have hpnmEq : pnm' = pnmP :=
    Option.some.inj ((loadVal_cell64 (by simpa using hmPnm')).symm.trans
      (loadVal_cell64 (by simpa using hm0)))
  rw [hpnmEq] at hFind
  refine ⟨_, hGetTy (st + 168#64, pnmP, ()) m _ _ ?_, fun _ _ h => h⟩
  have hMono : ∀ {P1 P2 : Post [i64]},
      lkLctxFindDeclSpec (st + 168#64, pnmP, ()) m P1 (fun _ _ _ _ => False) →
      (∀ r m1, P1 r m1 → P2 r m1) →
      lkLctxFindDeclSpec (st + 168#64, pnmP, ()) m P2 (fun _ _ _ _ => False) := by
    intro P1 P2 h1 imp; dsimp only [lkLctxFindDeclSpec] at h1 ⊢
    by_cases h0 : st + 168#64 = 0#64 ∨ pnmP = 0#64
    · rw [ite_eq_left h0] at h1 ⊢; exact imp _ _ h1
    · rw [ite_eq_right h0] at h1 ⊢
      rcases h1 with ⟨NA, tg, hd, ni, pl, ns, Rctx, h1, h2, h3, h4, h5, h6⟩
      exact ⟨NA, tg, hd, ni, pl, ns, Rctx, h1, h2, h3, h4, h5, imp _ _ h6⟩
  dsimp only [lkLctxGetTypeSpec]
  exact hMono hFind fun ⟨d, ⟨⟩⟩ m1 h1 => by
    by_cases hd0 : d = 0#64
    · rw [ite_eq_left hd0] at h1; exact False.elim h1
    · rw [ite_eq_right hd0] at h1 ⊢; exact h1

/-! ## 2. Guarded Positivity/MkLocal Environment (`ws3_posEnv`) & `0`-`hNonEasy` Stage-3 Callees -/

/-- Pure-data guard supplied at every `"lk_v2_ind_check_positivity"` call site inside Stage 3. -/
@[expose] def ws3PosGuard (lkenvTmp : LkEnv) (rt pool st st' dom : BitVec 64)
    (m : Mem 64) : Prop :=
  st' = st ∧
  ∃ (envRaw stRaw lh ngPfx ngIdx : BitVec 64) (H : LkHeapMap) (ext : AllocMap)
    (ed : LkDecodeEnvData) (td : LkDecodeTcStateData) (lctxN : List (BitVec 64))
    (pfxNm : LkName) (domE : LkExpr) (R1 R2 R3 : Mem 64 → Prop),
    (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 168#64) lh ⋆
     cell64 (st + 192#64) ngPfx ⋆ cell64 (st + 200#64) ngIdx ⋆
     cell64 (st + 4912#64) stRaw ⋆ R1) m ∧
    LkLiveHeapInv rt H m ∧ sfSafeEnvInv (H, ext) envRaw ed ∧
    sfSafeTcInv (H, ext) stRaw envRaw td ∧
    LiveLctxChainMemSafe H lctxN lh ∧ LiveNameIn H ngPfx pfxNm ∧
    LiveExprIn H dom domE ∧
    (ed.mem (H, ext) envRaw ⋆ R2) m ∧
    (td.mem (H, ext) stRaw rt pool envRaw ⋆ R3) m ∧
    v2ObsPiSpineInert lkenvTmp domE = true ∧
    v2ObsEnvSlotsMatch H ed lkenvTmp ∧
    v2ObsLctxAllCdecl H lctxN ∧
    v2ObsLctxFreshAt pfxNm ngIdx H lctxN ∧
    v2ObsLctxNoDup H lctxN ∧
    v2ObsTcWhnfReady H envRaw ed td

/-- Pure-data freshness guard supplied at every `"lk_v2_ind_mk_local_for"` call site inside
Stage 3 (`ngIdx.toNat < 0xFFFFFFFF ∧ v2ObsLctxFreshAt ∧ v2ObsLctxNoDup`). -/
@[expose] def ws3MkLocGuard (rt st st' : BitVec 64) (m : Mem 64) : Prop :=
  st' = st ∧
  ∃ (lh ngPfx ngIdx : BitVec 64) (H : LkHeapMap) (lctxN : List (BitVec 64))
    (pfxNm : LkName) (R1 : Mem 64 → Prop),
    (cell64 (st + 168#64) lh ⋆ cell64 (st + 192#64) ngPfx ⋆
     cell64 (st + 200#64) ngIdx ⋆ R1) m ∧
    LkLiveHeapInv rt H m ∧
    LiveLctxChainMemSafe H lctxN lh ∧ LiveNameIn H ngPfx pfxNm ∧
    ngIdx.toNat < 0xFFFFFFFF ∧
    v2ObsLctxAllCdecl H lctxN ∧
    v2ObsLctxFreshAt pfxNm ngIdx H lctxN ∧
    v2ObsLctxNoDup H lctxN

/-- Domain-equality transfer for `array64 arr` when two equal-length lists replace each other. -/
theorem v2ObsWire_array64_dom_eq :
    ∀ {arr : BitVec 64} {xs ys : List (BitVec 64)} {F : Mem 64 → Prop} {q : BitVec 64},
      xs.length = ys.length →
      ∀ mx, (array64 arr ys ⋆ F) mx → (∀ m0, (array64 arr xs ⋆ F) m0 → q ∈ m0) → q ∈ mx
  | _, [], [], _, _, _, mx, hmx, h0 => h0 mx hmx
  | arr, x :: xs, y :: ys, F, q, hlen, mx, hmx, h0 =>
    v2Obs_cell64_dom_eq arr x y (F := array64 (arr + 8#64) ys ⋆ F) mx
      (by simp only [array64] at hmx; fperm hmx) fun m1 hm1 =>
      v2ObsWire_array64_dom_eq (arr := arr + 8#64) (xs := xs) (ys := ys) (F := cell64 arr x ⋆ F)
        (Nat.succ.inj hlen) m1 (by fperm hm1) fun m2 hm2 =>
        h0 m2 (by simp only [array64]; fperm hm2)

/-- Stage-3 environment wrapper guarding `"lk_v2_ind_check_positivity"`, `"lk_v2_ind_mk_local_for"`,
and `"lk_v2_ind_tc_{check,infer,ensure_sort}"` with their pure-data + cache-soundness guards! -/
@[expose] def ws3_posEnv (Γc : Env)
    (tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop)
    (lkenvTmp : LkEnv) (rt pool st : BitVec 64) : Env :=
  fun f as bs xs m Q X =>
    if f = "lk_v2_ind_check_ctors" ∨ f = "lk_v2_ind_check_type" then True
    else if h : f = "lk_v2_ind_check_positivity" ∧ as = [i64, i64] ∧ bs = [i32] then
      let args := h.2.1 ▸ xs
      ws3PosGuard lkenvTmp rt pool st args.1 args.2.1 m → Γc f as bs xs m Q X
    else if h : f = "lk_v2_ind_mk_local_for" ∧ as = [i64, i64] ∧ bs = [i64] then
      let args := h.2.1 ▸ xs
      ws3MkLocGuard rt st args.1 m → Γc f as bs xs m Q X
    else if h : f = "lk_v2_ind_tc_check" ∧ as = [i64, i64, i64] ∧ bs = [i64] then
      ∀ pfx ng, ws3TcPreGuard tdCicOk lkenvTmp rt pool st (h.2.1 ▸ xs).1 (h.2.1 ▸ xs).2.1 pfx ng
          true m →
        Γc f as bs xs m
          (fun r m' => Q r m' ∧ ws3TcPostGuard tdCicOk rt pool st pfx ng (h.2.2 ▸ r) m') X
    else if h : f = "lk_v2_ind_tc_infer" ∧ as = [i64, i64] ∧ bs = [i64] then
      ∀ pfx ng, ws3TcPreGuard tdCicOk lkenvTmp rt pool st (h.2.1 ▸ xs).1 (h.2.1 ▸ xs).2.1 pfx ng
          false m →
        Γc f as bs xs m (fun r m' => Q r m' ∧
          ws3TcPostGuard tdCicOk rt pool st pfx ng (h.2.2 ▸ r) m' ∧
          ws3TcPostNoLet rt (h.2.2 ▸ r) m') X
    else if h : f = "lk_v2_ind_tc_ensure_sort" ∧ as = [i64, i64] ∧ bs = [i64] then
      ∀ pfx ng, ws3TcPreGuard tdCicOk lkenvTmp rt pool st (h.2.1 ▸ xs).1 (h.2.1 ▸ xs).2.1 pfx ng
          false m →
        Γc f as bs xs m
          (fun r m' => Q r m' ∧ ws3TcPostGuard tdCicOk rt pool st pfx ng (h.2.2 ▸ r) m') X
    else Γc f as bs xs m Q X

end

private theorem ws3a_posEnv_eq_ne (Γc : Env)
    (tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop)
    (lkenvTmp : LkEnv) (rt pool st : BitVec 64)
    {f : Sym} (h1 : f ≠ "lk_v2_ind_check_ctors") (h2 : f ≠ "lk_v2_ind_check_type")
    (h3 : f ≠ "lk_v2_ind_check_positivity") (h4 : f ≠ "lk_v2_ind_mk_local_for")
    (h5 : f ≠ "lk_v2_ind_tc_check" := by decide) (h6 : f ≠ "lk_v2_ind_tc_infer" := by decide)
    (h7 : f ≠ "lk_v2_ind_tc_ensure_sort" := by decide) :
    ws3_posEnv Γc tdCicOk lkenvTmp rt pool st f = Γc f := by
  funext as bs xs m Q X; unfold ws3_posEnv
  rw [ite_eq_right (fun hc => hc.elim h1 h2), dite_eq_right (fun hc => h3 hc.1),
    dite_eq_right (fun hc => h4 hc.1), dite_eq_right (fun hc => h5 hc.1),
    dite_eq_right (fun hc => h6 hc.1), dite_eq_right (fun hc => h7 hc.1)]

private theorem ws3a_posEnv_postMono {Γc : Env}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {lkenvTmp : LkEnv} {rt pool st : BitVec 64}
    (hM : v2ObsEnvPostMono Γc) : v2ObsEnvPostMono (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) := by
  intro f as bs xs m Q1 Q2 X himp h
  unfold ws3_posEnv at h ⊢
  by_cases h1 : f = "lk_v2_ind_check_ctors" ∨ f = "lk_v2_ind_check_type"
  · rw [ite_eq_left h1]; trivial
  · rw [ite_eq_right h1] at h ⊢
    by_cases h2 : f = "lk_v2_ind_check_positivity" ∧ as = [i64, i64] ∧ bs = [i32]
    · rw [dite_eq_left h2] at h ⊢; exact fun hg => hM f as bs xs m Q1 Q2 X himp (h hg)
    · rw [dite_eq_right h2] at h ⊢
      by_cases h3 : f = "lk_v2_ind_mk_local_for" ∧ as = [i64, i64] ∧ bs = [i64]
      · rw [dite_eq_left h3] at h ⊢; exact fun hg => hM f as bs xs m Q1 Q2 X himp (h hg)
      · rw [dite_eq_right h3] at h ⊢
        by_cases h4 : f = "lk_v2_ind_tc_check" ∧ as = [i64, i64, i64] ∧ bs = [i64]
        · rw [dite_eq_left h4] at h ⊢
          exact fun pfx ng hg => hM f as bs xs m _ _ X (fun r m' ⟨a, b⟩ => ⟨himp r m' a, b⟩)
            (h pfx ng hg)
        · rw [dite_eq_right h4] at h ⊢
          by_cases h5 : f = "lk_v2_ind_tc_infer" ∧ as = [i64, i64] ∧ bs = [i64]
          · rw [dite_eq_left h5] at h ⊢
            exact fun pfx ng hg => hM f as bs xs m _ _ X (fun r m' ⟨a, b⟩ => ⟨himp r m' a, b⟩)
              (h pfx ng hg)
          · rw [dite_eq_right h5] at h ⊢
            by_cases h6 : f = "lk_v2_ind_tc_ensure_sort" ∧ as = [i64, i64] ∧ bs = [i64]
            · rw [dite_eq_left h6] at h ⊢
              exact fun pfx ng hg => hM f as bs xs m _ _ X (fun r m' ⟨a, b⟩ => ⟨himp r m' a, b⟩)
                (h pfx ng hg)
            · rw [dite_eq_right h6] at h ⊢; exact hM f as bs xs m Q1 Q2 X himp h

private theorem ws3a_posEnv_all {Γc : Env}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {lkenvTmp : LkEnv} {rt pool st : BitVec 64}
    (hM : v2ObsEnvPostMono Γc) (hA : v2ObsEnvAll Γc) :
    v2ObsEnvAll (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st) := by
  intro ι hne f as bs xs m Qs X hAll
  unfold ws3_posEnv at hAll ⊢
  by_cases h1 : f = "lk_v2_ind_check_ctors" ∨ f = "lk_v2_ind_check_type"
  · rw [ite_eq_left h1]; trivial
  · rw [ite_eq_right h1]
    by_cases h2 : f = "lk_v2_ind_check_positivity" ∧ as = [i64, i64] ∧ bs = [i32]
    · rw [dite_eq_left h2]
      exact fun hg => hA fun i => by
        have hi := hAll i; rw [ite_eq_right h1, dite_eq_left h2] at hi; exact hi hg
    · rw [dite_eq_right h2]
      by_cases h3 : f = "lk_v2_ind_mk_local_for" ∧ as = [i64, i64] ∧ bs = [i64]
      · rw [dite_eq_left h3]
        exact fun hg => hA fun i => by
          have hi := hAll i; rw [ite_eq_right h1, dite_eq_right h2, dite_eq_left h3] at hi
          exact hi hg
      · rw [dite_eq_right h3]
        by_cases h4 : f = "lk_v2_ind_tc_check" ∧ as = [i64, i64, i64] ∧ bs = [i64]
        · rw [dite_eq_left h4]
          exact fun pfx ng hg => hM f as bs xs m
            (fun r m' => ∀ i, Qs i r m' ∧
              ws3TcPostGuard tdCicOk rt pool st pfx ng (h4.2.2 ▸ r) m')
            _ X (fun r m' hall => ⟨fun i => (hall i).1, (hall (Classical.choice hne)).2⟩)
            (hA fun i => by
              have hi := hAll i
              rw [ite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_left h4] at hi
              exact hi pfx ng hg)
        · rw [dite_eq_right h4]
          by_cases h5 : f = "lk_v2_ind_tc_infer" ∧ as = [i64, i64] ∧ bs = [i64]
          · rw [dite_eq_left h5]
            exact fun pfx ng hg => hM f as bs xs m
              (fun r m' => ∀ i, Qs i r m' ∧
                ws3TcPostGuard tdCicOk rt pool st pfx ng (h5.2.2 ▸ r) m' ∧
                ws3TcPostNoLet rt (h5.2.2 ▸ r) m')
              _ X (fun r m' hall => ⟨fun i => (hall i).1, (hall (Classical.choice hne)).2⟩)
              (hA fun i => by
                have hi := hAll i
                rw [ite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4,
                  dite_eq_left h5] at hi
                exact hi pfx ng hg)
          · rw [dite_eq_right h5]
            by_cases h6 : f = "lk_v2_ind_tc_ensure_sort" ∧ as = [i64, i64] ∧ bs = [i64]
            · rw [dite_eq_left h6]
              exact fun pfx ng hg => hM f as bs xs m
                (fun r m' => ∀ i, Qs i r m' ∧
                  ws3TcPostGuard tdCicOk rt pool st pfx ng (h6.2.2 ▸ r) m')
                _ X (fun r m' hall => ⟨fun i => (hall i).1, (hall (Classical.choice hne)).2⟩)
                (hA fun i => by
                  have hi := hAll i
                  rw [ite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4,
                    dite_eq_right h5, dite_eq_left h6] at hi
                  exact hi pfx ng hg)
            · rw [dite_eq_right h6]
              exact hA fun i => by
                have hi := hAll i
                rw [ite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4,
                  dite_eq_right h5, dite_eq_right h6] at hi
                exact hi

private theorem ws3a_tcExprWrap_eq (Γc : Env)
    (tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop)
    (lkenvTmp : LkEnv) (rt pool st0 : BitVec 64)
    {as : List Ty} {fn : Sym} (h1 : fn ≠ "lk_v2_ind_check_ctors")
    (h2 : fn ≠ "lk_v2_ind_check_type") (h3 : fn ≠ "lk_v2_ind_check_positivity")
    (h4 : fn ≠ "lk_v2_ind_mk_local_for") (h5 : fn ≠ "lk_v2_ind_tc_check" := by decide)
    (h6 : fn ≠ "lk_v2_ind_tc_infer" := by decide)
    (h7 : fn ≠ "lk_v2_ind_tc_ensure_sort" := by decide)
    (mkArgs : BitVec 64 → Tup Val as) (errF : BitVec 32) (st : BitVec 64)
    (Q : Post [i64]) (m : Mem 64) :
    v2IndTcExprWrapSpec (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st0) fn mkArgs errF st Q m =
    v2IndTcExprWrapSpec Γc fn mkArgs errF st Q m := by
  have e1 := ws3a_posEnv_eq_ne Γc tdCicOk lkenvTmp rt pool st0 (f := "lk_sf_v2_alloc_tc")
    (by decide) (by decide) (by decide) (by decide)
  have e2 := ws3a_posEnv_eq_ne Γc tdCicOk lkenvTmp rt pool st0 (f := fn) h1 h2 h3 h4 h5 h6 h7
  have e3 := ws3a_posEnv_eq_ne Γc tdCicOk lkenvTmp rt pool st0 (f := "lk_sf_v2_free_tc") (by decide)
    (by decide) (by decide) (by decide)
  have e4 := ws3a_posEnv_eq_ne Γc tdCicOk lkenvTmp rt pool st0 (f := "lk_sf_v2_tc_err_to_ad_err")
    (by decide) (by decide) (by decide) (by decide)
  have e5 := ws3a_posEnv_eq_ne Γc tdCicOk lkenvTmp rt pool st0 (f := "lk_dec") (by decide)
    (by decide) (by decide) (by decide)
  unfold v2IndTcExprWrapSpec v2IndTcExprTail v2Call1 v2Call0 v2Call
  simp only [e1, e2, e3, e4, e5]

private theorem ws3a_hasOccSpec_eq (Γc : Env)
    (tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop)
    (lkenvTmp : LkEnv) (rt pool st0 : BitVec 64) :
    v2IndHasOccSpec (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st0) = v2IndHasOccSpec Γc := by
  have eSc := ws3a_posEnv_eq_ne Γc tdCicOk lkenvTmp rt pool st0 (f := "lk_is_scalar") (by decide)
    (by decide) (by decide) (by decide)
  have eTg := ws3a_posEnv_eq_ne Γc tdCicOk lkenvTmp rt pool st0 (f := "lk_obj_tag") (by decide)
    (by decide) (by decide) (by decide)
  have eGt := ws3a_posEnv_eq_ne Γc tdCicOk lkenvTmp rt pool st0 (f := "lk_ctor_get") (by decide)
    (by decide) (by decide) (by decide)
  have eNe := ws3a_posEnv_eq_ne Γc tdCicOk lkenvTmp rt pool st0 (f := "lk_name_eq") (by decide)
    (by decide) (by decide) (by decide)
  have eMa := ws3a_posEnv_eq_ne Γc tdCicOk lkenvTmp rt pool st0 (f := "c0_mheap_malloc") (by decide)
    (by decide) (by decide) (by decide)
  have eFr := ws3a_posEnv_eq_ne Γc tdCicOk lkenvTmp rt pool st0 (f := "c0_mheap_free") (by decide)
    (by decide) (by decide) (by decide)
  have hLoop : ∀ pool' ind' raw' onD k,
      v2IndHasOccLoop (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st0) pool' ind' raw' onD k =
      v2IndHasOccLoop Γc pool' ind' raw' onD k := by
    intro pool' ind' raw' onD k; induction k with
    | zero => rfl
    | succ k ih =>
      funext sp m; unfold v2IndHasOccLoop v2Call1 v2Call
      simp only [ih, eSc, eTg, eGt, eNe]
  funext ⟨rt', pool', ind', e', ⟨⟩⟩ m Q X
  unfold v2IndHasOccSpec v2Call1 v2Call0 v2Call
  simp only [hLoop, eSc, eMa, eFr]

private theorem ws3a_isValidAppSpec_eq (Γc : Env)
    (tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop)
    (lkenvTmp : LkEnv) (rt pool st0 : BitVec 64) :
    v2IndIsValidAppSpec (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st0) = v2IndIsValidAppSpec Γc := by
  have eSc := ws3a_posEnv_eq_ne Γc tdCicOk lkenvTmp rt pool st0 (f := "lk_is_scalar") (by decide)
    (by decide) (by decide) (by decide)
  have eTg := ws3a_posEnv_eq_ne Γc tdCicOk lkenvTmp rt pool st0 (f := "lk_obj_tag") (by decide)
    (by decide) (by decide) (by decide)
  have eGt := ws3a_posEnv_eq_ne Γc tdCicOk lkenvTmp rt pool st0 (f := "lk_ctor_get") (by decide)
    (by decide) (by decide) (by decide)
  have eEq := ws3a_posEnv_eq_ne Γc tdCicOk lkenvTmp rt pool st0 (f := "lk_expr_eqv") (by decide)
    (by decide) (by decide) (by decide)
  have eHo := ws3a_posEnv_eq_ne Γc tdCicOk lkenvTmp rt pool st0 (f := "lk_v2_ind_has_occ")
    (by decide) (by decide) (by decide) (by decide)
  have hUnw : ∀ st' onD onF k,
      v2IndValidAppUnwind (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st0) st' onD onF k =
      v2IndValidAppUnwind Γc st' onD onF k := by
    intro st' onD onF k; induction k with
    | zero => funext cur cnt m; unfold v2IndValidAppUnwind v2Call1 v2Call; simp only [eSc, eTg]
    | succ k ih =>
      funext cur cnt m; unfold v2IndValidAppUnwind v2Call1 v2Call; simp only [ih, eSc, eTg, eGt]
  have hPar : ∀ st' onD onR k,
      v2IndValidAppParams (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st0) st' onD onR k =
      v2IndValidAppParams Γc st' onD onR k := by
    intro st' onD onR k; induction k with
    | zero => rfl
    | succ k ih => funext j m; unfold v2IndValidAppParams v2Call1 v2Call; simp only [ih, eEq]
  have hIdx : ∀ st' cnt out' Q k,
      v2IndValidAppIdxs (ws3_posEnv Γc tdCicOk lkenvTmp rt pool st0) st' cnt out' Q k =
      v2IndValidAppIdxs Γc st' cnt out' Q k := by
    intro st' cnt out' Q k; induction k with
    | zero => rfl
    | succ k ih => funext j m; unfold v2IndValidAppIdxs v2Call1 v2Call; simp only [ih, eHo]
  funext ⟨st', t', out', ⟨⟩⟩ m Q X
  unfold v2IndIsValidAppSpec v2Call1 v2Call
  simp only [hUnw, hPar, hIdx, eEq]

private theorem ws3a_sfCanonΓL1_has_reachL1_sig (ro : RoState) {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (hSig : (sfTcReachL1Fns.map Fn.sig).contains (nm, as, bs) = true)
    (hHas : (sfMpzBoundLeCompiledEnv sfBotCodeSpec).Has nm S) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S := by
  intro xs m Q X hs
  obtain ⟨f, hf, hEq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hSig)
  cases f with
  | mk fn fa fr fb =>
    dsimp only [Fn.sig] at hEq
    rcases Prod.mk.inj hEq with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    exact sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1 ro
      (fun _ _ _ _ _ _ _ _ _ h => h.elim) hf (hHas xs m Q X hs)

private theorem ws3a_l1_to_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hHas : (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has nm S := by
  intro xs m Q X hs
  have h1 : sfCanonΓL1 lkSfRtLiveMod ro nm as bs xs m Q (fun _ _ _ _ => False) := by
    have hX : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
      unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
    exact hX nm as bs xs m Q X (fun _ _ _ _ => False) (hHas xs m Q X hs)
  have hDom : EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
    unfold sfCanonΓL1
    simpa only [List.append_nil] using
      envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfRtLiveMod.fns) envDomSub_bot
  exact sfV2IndPreEnv_l1l2_le_canon deps api hL2Sub ro hL1Le hB128 nm as bs xs m Q X
    (sfV2IndL1L2Base_le_preEnv ro sfBotCodeSpec nm as bs xs m Q X
      (Or.inl ⟨hDom nm as bs xs m Q _ h1, h1⟩))

public section

/-- Compiled `lk_level_normalizes_to_zero` on `sfV2IndCanonPreEnv`. -/
theorem v2ObsWire_canon_has_level_norm_zero
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_level_normalizes_to_zero"
      Core.ProofsCoreAlgLevel2.lkLevelNormalizesToZeroSpec :=
  ws3a_l1_to_canon deps api hL2Sub ro hL1Le hB128
    (ws3a_sfCanonΓL1_has_reachL1_sig ro (by t_kernel_rfl)
      (sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec).hRtCore.normZero_has))

/-- Compiled `lk_level_is_geq` (`lkLevelIsGeqLeSpec`) on `sfV2IndCanonPreEnv`. -/
theorem v2ObsWire_canon_has_level_is_geq_le
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_level_is_geq"
      UnivMpzBoundLeLvlGeq.lkLevelIsGeqLeSpec := by
  refine ws3a_l1_to_canon deps api hL2Sub ro hL1Le hB128
    (ws3a_sfCanonΓL1_has_reachL1_sig ro (by t_kernel_rfl)
      (sfMpzBoundLe_lift_extra (nm := "lk_level_is_geq") (as := [i64, i64, i64, i64])
        (bs := [i32]) (S := UnivMpzBoundLeLvlGeq.lkLevelIsGeqLeSpec) ?_))
  dsimp only [sfMpzBoundLeExtraSpecs]
  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)

private theorem ws3a_canon_has_level_is_never_zero
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_level_is_never_zero"
      Core.ProofsCoreAlgLevel.lkLevelIsNeverZeroSpec := by
  have hndU : (lkUnivRtCoreSpecsTable.map SpecEntry.name).Nodup := by
    have h1 := lkCoreFullCertSpecs_nodup
    have h2 : (lkUnivRtCoreExtraSpecs.map SpecEntry.name).Nodup := by
      change (["lk_nat_size_in_bytes", "lk_nat_to_u64_sat"] : List Sym).Nodup; decide
    rw [lkUnivRtCoreSpecsTable, List.map_append]
    exact List.nodup_append.mpr ⟨h1, h2, fun a ha b hb hab => by
      subst hab
      have hb' : a = "lk_nat_size_in_bytes" ∨ a = "lk_nat_to_u64_sat" := by
        simpa [lkUnivRtCoreExtraSpecs] using hb
      rcases hb' with rfl | rfl <;> exact absurd ha (by decide)⟩
  have hSatSp : ∀ {Γ : Env} {t1 t2 : List SpecEntry},
      Γ.Sat (t1 ++ t2) → Γ.Sat t1 ∧ Γ.Sat t2 := fun h =>
    ⟨fun e he => h e (List.mem_append_left _ he), fun e he => h e (List.mem_append_right _ he)⟩
  have hsatStr := (hSatSp (hSatSp (hSatSp (hSatSp (hSatSp (hSatSp
    (Env.Sat.ofTable_self hndU)).1).1).1).1).1).2
  have hIn : (⟨"lk_level_is_never_zero", [i64, i64], [i32],
      Core.ProofsCoreAlgLevel.lkLevelIsNeverZeroSpec, false⟩ : SpecEntry) ∈
      lkCoreStrUpdatersSpecs := by
    dsimp only [lkCoreStrUpdatersSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have hCoreHas := Env.Sat.has_of_noExit_false hsatStr hIn rfl
  exact ws3a_l1_to_canon deps api hL2Sub ro hL1Le hB128
    (ws3a_sfCanonΓL1_has_reachL1_sig ro (by t_kernel_rfl) (sfMpzBoundLe_lift_asm
      fun xs m Q X hs => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hCoreHas xs m Q X hs)))))))

private theorem ws3a_tcPreGuard_transfer {rt pool st0 st envRaw stRaw lh ln e : BitVec 64}
    {te : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {rest : Bag} {lkenvTmp : LkEnv}
    {eE : LkExpr} {pfxNm : LkName} {ngIdx : BitVec 64} {chkClosed : Bool}
    {F : Mem 64 → Prop} {m : Mem 64}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    (hProps : v2ObsWireS3TdOkProps rt pool tdCicOk)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m)
    (hLive : LiveExprIn H e eE)
    (hG : ws3TcPreGuard tdCicOk lkenvTmp rt pool st0 st e pfxNm ngIdx chkClosed m) :
    st = st0 ∧ v2ObsEnvSlotsMatch H ed lkenvTmp ∧ v2ObsEnvMetaMatch ed lkenvTmp ∧
    v2ObsLctxAllCdeclNoLet H lctxN ∧ v2ObsLctxFreshAt pfxNm ngIdx H lctxN ∧
    v2ObsLctxNoDup H lctxN ∧ v2ObsExprNoLet eE = true ∧
    (chkClosed = true → lkExprLC eE ∧ eE.structHasFVar = false ∧
      eE.structHasExprMVar = false ∧ eE.structHasLevelMVar = false) ∧
    v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H envRaw ed lctxN td := by
  obtain ⟨hstEq, envRaw1, stRaw1, lh1, H1, ext1, ed1, td1, lctxN1, eE1,
    R1, R2, R3, hCells1, hLh1, hEnv1, hTc1, hLc1, hE1, hEd1, hTd1, hSlot1, hMeta1, hCd1,
    hFr1, hNd1, hNl1, hCl1, hRdy1⟩ := hG
  subst hstEq
  have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
  have hLh : LkLiveHeapInv rt H m :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  have hCellsEx : ∃ Rc, (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 168#64) lh ⋆
      cell64 (st + 4912#64) stRaw ⋆ Rc) m :=
    ⟨_, by unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem sfCtxMem at hm; fperm hm⟩
  obtain ⟨_, hCells⟩ := hCellsEx
  have hEqEnv : envRaw1 = envRaw :=
    Option.some.inj ((loadVal_cell64 (by fperm hCells1)).symm.trans
      (loadVal_cell64 (by fperm hCells)))
  have hEqLh : lh1 = lh :=
    Option.some.inj ((loadVal_cell64 (by fperm hCells1)).symm.trans
      (loadVal_cell64 (by fperm hCells)))
  have hEqSt : stRaw1 = stRaw :=
    Option.some.inj ((loadVal_cell64 (by fperm hCells1)).symm.trans
      (loadVal_cell64 (by fperm hCells)))
  subst envRaw1; subst lh1; subst stRaw1
  have hEqE : eE1 = eE := v2Obs_liveHeapInv_expr_det hLh1 hLh hE1 hLive; subst eE1
  have hEdEx : ∃ Re, (ed.mem (H, ext) envRaw ⋆ Re) m :=
    ⟨_, by unfold v2IndTcSliceMem at hm; fperm hm⟩
  obtain ⟨_, hEdM⟩ := hEdEx
  have hTdEx : ∃ Rt, (td.mem (H, ext) stRaw rt pool envRaw ⋆ Rt) m :=
    ⟨_, by unfold v2IndTcSliceMem at hm; fperm hm⟩
  obtain ⟨_, hTdM⟩ := hTdEx
  have ⟨hQi, hTl⟩ := v2ObsWire_mem_envMeta_eq hEnv1 hPre.2.2.2.1 hEd1 hEdM
  have ⟨_, hCd⟩ := v2ObsWire_mem_lctxAllCdeclNoLet_transfer hLh1 hLh hLc1 hPre.2.2.2.2.2.2.2.1 hCd1
  have ⟨hFr, hNd⟩ := ws3a_mem_lctxFresh_noDup_transfer hLh1 hLh hLc1 hPre.2.2.2.2.2.2.2.1
    (v2Obs_lctxAllCdeclNoLet_to_allCdecl hCd1) hFr1 hNd1
  have hRdy := v2ObsWire_mem_s3CacheReady_transfer hProps hLh1 hLh hEnv1 hPre.2.2.2.1 hTc1
    hPre.2.2.2.2.1 hLc1 hPre.2.2.2.2.2.2.2.1 hEd1 hEdM hTd1 hTdM hRdy1
  exact ⟨rfl, v2ObsWire_mem_envSlotsMatch_transfer hLh1 hLh hEnv1 hPre.2.2.2.1 hEd1 hEdM hSlot1,
    by unfold v2ObsEnvMetaMatch; rw [← hQi, ← hTl]; exact hMeta1, hCd, hFr, hNd, hNl1, hCl1, hRdy⟩

private theorem ws3a_tcPostGuard_of_post {rt pool st envRaw stRaw lh ln r : BitVec 64}
    {te' : BitVec 32} {H H' : LkHeapMap} {ext ext' : AllocMap} {ed : LkDecodeEnvData}
    {td' : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop}
    {pfxNm : LkName} {ngIdx : BitVec 64} {m' : Mem 64}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    (hProps : v2ObsWireS3TdOkProps rt pool tdCicOk)
    (hPost : v2IndTcPost st rt pool envRaw stRaw lh ln r te' H H' ext ext' ed td' lctxN rest F m')
    (hRdy' : r ≠ 0#64 → v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H' envRaw ed lctxN td') :
    ws3TcPostGuard tdCicOk rt pool st pfxNm ngIdx (r, ()) m' := by
  intro hrNe envRaw2 stRaw2 lh2 H2 ext2 ed2 td2 lctxN2 R1 R2 R3 hCells2 hLh2 hEnv2 hTc2 hLc2 hEd2
    hTd2
  have hm' := hPost.2.2.2.2.2.2.2.2.2
  have hLh' : LkLiveHeapInv rt H' m' :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm') hPost.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  have hCellsEx' : ∃ Rc, (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 168#64) lh ⋆
      cell64 (st + 4912#64) stRaw ⋆ Rc) m' :=
    ⟨_, by unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem sfCtxMem at hm'; fperm hm'⟩
  obtain ⟨_, hCells'⟩ := hCellsEx'
  have hEqEnv : envRaw2 = envRaw :=
    Option.some.inj ((loadVal_cell64 (by fperm hCells2)).symm.trans
      (loadVal_cell64 (by fperm hCells')))
  have hEqLh : lh2 = lh :=
    Option.some.inj ((loadVal_cell64 (by fperm hCells2)).symm.trans
      (loadVal_cell64 (by fperm hCells')))
  have hEqSt : stRaw2 = stRaw :=
    Option.some.inj ((loadVal_cell64 (by fperm hCells2)).symm.trans
      (loadVal_cell64 (by fperm hCells')))
  subst envRaw2; subst lh2; subst stRaw2
  exact v2ObsWire_mem_s3CacheReady_transfer hProps hLh' hLh2 hPost.2.1 hEnv2 hPost.2.2.1 hTc2
    hPost.2.2.2.2.2.1 hLc2 (by unfold v2IndTcSliceMem at hm'; fperm hm') hEd2
    (by unfold v2IndTcSliceMem at hm'; fperm hm') hTd2 (hRdy' hrNe)

/-- **`0`-`hNonEasy`, `0`-`hMkLoc`, `0`-`hLctxPar` Stage-3 Callees in `ws3_posEnv`
(`v2ObsWire_posEnv_stage3Callees`):**
constructs full `V2IndObsStage3Callees` over `ws3_posEnv (sfV2IndCanonPreEnv ...)` using
`v2ObsWire_checkPositivity_of_canon` + constructive `v2ObsWireLctxOk` + `v2ObsWireS3TcSound`! -/
theorem v2ObsWire_posEnv_stage3Callees
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool st0 : BitVec 64}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {resLvl : VLevel} {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {isKB hasLEB : Bool}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    (hIndAbs : lkenv.find? lkIt.name = none)
    (hEnvNl : v2ObsEnvNoLet (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hNE : ∃ us0, us0.length = lps.length ∧ okInd us0) (hOkV : okV lps)
    (hMeta3 :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TcCastMeta InBound (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env)
        (fun _ _ _ _ _ _ => False) (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hS3Tc :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2ObsWireS3TcSound L1Mod L2PlainMod semL2Plain ro rt pool InBound
        (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps okInd tdCicOk)
    (hCoh :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ us, us.length = lps.length → okInd us →
        ∀ Δ e, TrExprCohSub InBound (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env)
          (fun _ _ _ _ _ _ => False)
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps
          (fun i => us.getD i 0) Δ e)
    (hNonLit :
      lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
      lkNameToVName lkIt.name ≠ vNameChar ∧ lkNameToVName lkIt.name ≠ vNameListNil ∧
      lkNameToVName lkIt.name ≠ vNameListCons ∧ lkNameToVName lkIt.name ≠ vNameCharOfNat ∧
      lkNameToVName lkIt.name ≠ vNameStringOfList)
    (hProjNoOcc :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ {Δ' sname idx e e' eTy projE projTy},
        TrExprS (vd0.addIndTypes env)
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps Δ' e e' →
        vd0.hasIndOcc e' = false →
        TrProj (vd0.addIndTypes env)
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps.length Δ'.toVCtx
          sname idx e' eTy projE projTy →
        vd0.hasIndOcc projE = false)
    (hCtorLvls :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      let envInd := vd0.addIndTypes env
      let budInd := addIndTypesBudget budSub vd0 okInd
      let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
      ∀ c ∈ lkIt.ctors,
        (∀ us, us.length = lps.length → okInd us →
          LkExprLevelsBound InBound budInd envInd lps (fun i => us.getD i 0) c.type) ∧
        (∀ Δ e, lkExprLC e →
          (∀ us, us.length = lps.length → okInd us →
            ∃ e' T, TrExprS envInd lkenvTmp lps Δ e e' ∧
              HasTypeCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lps.length
                (fun i => us.getD i 0) Δ.toVCtx e' T) →
          ∀ us, us.length = lps.length → okInd us →
            TcInferPreCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp lps
              (fun i => us.getD i 0) Δ true e))
    (hCanonHooks : ∀ (vCtors : List VInductCtor),
      vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name) →
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      V2IndObsCanonHooksOk env vd) :
    let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
    let vd0 : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt0], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
    V2IndObsStage3Callees (Frame := Unit) InBound budSub env (fun _ _ _ _ _ _ => False) lkenv rt
      pool lps lkIt params indices resLvl okInd okV isKB hasLEB
      (fun _ _ _ _ _ _ _ _ => True)
      (v2ObsWireLctxOk (vd0.addIndTypes env) lkenvTmp lps)
      (ws3_posEnv (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) tdCicOk lkenvTmp rt pool
        st0) := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let Γp := ws3_posEnv Γc tdCicOk lkenvTmp rt pool st0
  have hMonoΓc : v2ObsEnvPostMono Γc :=
    sfV2IndCanonPreEnv_postMono L1Mod L2PlainMod semL2Plain ro hSemM
  have hAllΓc : v2ObsEnvAll Γc :=
    sfV2IndCanonPreEnv_all L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  have hSubNe : ∀ {f as bs xs m Q X},
      f ≠ "lk_v2_ind_tc_check" → f ≠ "lk_v2_ind_tc_infer" → f ≠ "lk_v2_ind_tc_ensure_sort" →
      Γc f as bs xs m Q X → Γp f as bs xs m Q X := by
    intro f as bs xs m Q X hc hi he h
    unfold Γp ws3_posEnv
    by_cases h1 : f = "lk_v2_ind_check_ctors" ∨ f = "lk_v2_ind_check_type"
    · rw [ite_eq_left h1]; trivial
    · rw [ite_eq_right h1]
      by_cases h2 : f = "lk_v2_ind_check_positivity" ∧ as = [i64, i64] ∧ bs = [i32]
      · rw [dite_eq_left h2]; exact fun _ => h
      · rw [dite_eq_right h2]
        by_cases h3 : f = "lk_v2_ind_mk_local_for" ∧ as = [i64, i64] ∧ bs = [i64]
        · rw [dite_eq_left h3]; exact fun _ => h
        · rw [dite_eq_right h3, dite_eq_right (fun x => hc x.1), dite_eq_right (fun x => hi x.1),
            dite_eq_right (fun x => he x.1)]
          exact h
  have hHasSub : ∀ {f as bs} {S : Spec as bs},
      f ≠ "lk_v2_ind_tc_check" → f ≠ "lk_v2_ind_tc_infer" → f ≠ "lk_v2_ind_tc_ensure_sort" →
      Γc.Has f S → Γp.Has f S :=
    fun hc hi he h xs m Q X hS => hSubNe hc hi he (h xs m Q X hS)
  have hnd := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hPosHelpΓc := v2Obs_posHelperCallees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM
    hSemA
  obtain ⟨hRt, hEL, hDC, hET⟩ := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  obtain ⟨_, _, _, hNoMf, hWhnfS, _, _, _, hDeqS, hMkLocS, hPosS, hChkTyS, _⟩ :=
    v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128
  obtain ⟨hWhnfC, _, _, _, _, _, _, _⟩ :=
    v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro
  have hPosHelpP : V2IndObsPosHelperCallees Γp := by
    obtain ⟨h1, _, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hPosHelpΓc
    have hAllP : v2ObsEnvAll Γp := ws3a_posEnv_all hMonoΓc hAllΓc
    refine ⟨ws3a_posEnv_postMono h1, v2ObsEnvAll_to_conj (ws3a_posEnv_postMono h1) hAllP,
      ?_, hHasSub (by decide) (by decide) (by decide) h4, ?_,
      hHasSub (by decide) (by decide) (by decide) h6,
      hHasSub (by decide) (by decide) (by decide) h7,
      hHasSub (by decide) (by decide) (by decide) h8,
      hHasSub (by decide) (by decide) (by decide) h9,
      hHasSub (by decide) (by decide) (by decide) h10,
      hHasSub (by decide) (by decide) (by decide) h11,
      hHasSub (by decide) (by decide) (by decide) h12,
      hHasSub (by decide) (by decide) (by decide) h13⟩
    · intro xs m Q X hS; rw [ws3a_hasOccSpec_eq] at hS
      exact hHasSub (by decide) (by decide) (by decide) h3 xs m Q X hS
    · intro xs m Q X hS; rw [ws3a_isValidAppSpec_eq] at hS
      exact hHasSub (by decide) (by decide) (by decide) h5 xs m Q X hS
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  have hLvlNz := ws3a_canon_has_level_is_never_zero deps api hL2Sub ro hL1Le hB128
  have hTdProps := hS3Tc.1
  have hS1Γp : V2IndObsStage3S1Callees InBound (addIndTypesBudget budSub vd0 okInd)
      (vd0.addIndTypes env) (fun _ _ _ _ _ _ => False) lkenvTmp rt pool lps okInd okV
      (v2ObsWireLctxOk (vd0.addIndTypes env) lkenvTmp lps) Γp := by
    refine ⟨ws3a_posEnv_postMono hMonoΓc, ws3a_posEnv_all hMonoΓc hAllΓc,
      ⟨hNE, hOkV, fun _ _ _ => ⟨hMeta3, trivial⟩⟩,
      (fun _ _ _ _ _ => by
        dsimp only [Γp]; unfold ws3_posEnv; rw [ite_eq_left (Or.inr rfl)]; trivial),
      hHasSub (by decide) (by decide) (by decide) hChkTyS,
      hHasSub (by decide) (by decide) (by decide) (ws3a_l1_to_canon deps api hL2Sub ro hL1Le hB128
        (sfCanonΓL1_has_env_contains_local ro hnd)),
      hHasSub (by decide) (by decide) (by decide) hRt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (fun m H ext R indName indNm F hInv hFr hNm hNmR hm => by
        obtain ⟨P, hP, hK⟩ := sfCanonΓL1_has_v2Obs_mkRecName ro hnd hInv hFr hNm hNmR hm
        have hHasMr : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_mk_rec_name"
            (fun (xs' : Tup Val [i64, i64]) m' (Q' : Post [i64]) (X' : XPost) =>
              xs' = (rt, indName, ()) ∧ m' = m ∧ Q' = P ∧ X' = fun _ _ _ _ => False) := by
          rintro _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩; exact hP
        exact ⟨P, hSubNe (by decide) (by decide) (by decide) (ws3a_l1_to_canon deps api hL2Sub ro
          hL1Le hB128 hHasMr (rt, indName, ()) m P (fun _ _ _ _ => False) ⟨rfl, rfl, rfl, rfl⟩),
          hK⟩),
      hHasSub (by decide) (by decide) (by decide) hEL.2.2.2.2.2.2.2.2.2.2.1,
      hHasSub (by decide) (by decide) (by decide) hEL.2.2.2.2.2.2.2.2.1,
      hHasSub (by decide) (by decide) (by decide) hNoMf,
      trivial, trivial,
      (fun ⟨st, e, ⟨⟩⟩ m Q X hS => by
        dsimp only [v2IndTcWhnfSpec] at hS
        rw [ws3a_tcExprWrap_eq Γc tdCicOk lkenvTmp rt pool st0 (by decide) (by decide) (by decide)
          (by decide)] at hS
        exact hHasSub (by decide) (by decide) (by decide) hWhnfC (st, e, ()) m Q X hS),
      hHasSub (by decide) (by decide) (by decide) hWhnfS,
      trivial, trivial,
      hHasSub (by decide) (by decide) (by decide) hEL.2.2.1,
      hHasSub (by decide) (by decide) (by decide) hRt.2.2.2.1,
      hHasSub (by decide) (by decide) (by decide) hRt.2.2.2.2.1,
      ⟨hHasSub (by decide) (by decide) (by decide) hMkLocS,
        hHasSub (by decide) (by decide) (by decide)
          (v2Obs_mkLocalForVal_of_canon deps api hL2Sub ro hL1Le hB128),
        hHasSub (by decide) (by decide) (by decide)
          (v2Obs_whnfEasy_of_canon deps api hL2Sub ro rt pool hL1Le hB128 hL1Wf hSemM hSemA),
        trivial⟩,
      hHasSub (by decide) (by decide) (by decide) hEL.2.2.2.2.2.2.2.2.2.2.2.1,
      hHasSub (by decide) (by decide) (by decide) hRt.2.2.2.2.2.1,
      hHasSub (by decide) (by decide) (by decide) hRt.2.2.2.2.2.2.1,
      hHasSub (by decide) (by decide) (by decide) hLvlNz,
      hHasSub (by decide) (by decide) (by decide) hEL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hCoh, v2ObsWire_lctxOk_nil, v2ObsWire_lctxOk_mono,
      ?_, ⟨?_, ?_, ?_⟩⟩
    · intro st piExpr lh ln ngPfx ngIdx H ext R lctxN pfxNm un domE bdE bi Δ A F m
        h168 h192 _ hLc hOk hPfx hPi hDomTr hPiR hInv hFr hm
      refine ⟨_, ?_, fun _ _ h => h⟩
      dsimp only [Γp]; unfold ws3_posEnv
      rw [ite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
      dsimp only
      intro ⟨hstEq, lh1, ngPfx1, ngIdx1, H1, lctxN1, pfxNm1, R1, hCells1, hLh1, hLc1, hPfx1,
        hNgLt1, hCd1, hFr1, hNd1⟩
      subst hstEq
      have hCells : (cell64 (st + 168#64) lh ⋆ cell64 (st + 192#64) ngPfx ⋆
          cell64 (st + 200#64) ngIdx ⋆
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
           cell64 (st + 168#64 + 8#64) ln ⋆ cell64 (st + 168#64 + 16#64) pool ⋆ F)) m := by
        unfold sfLocalCtxMem sfNameGenMem at hm
        rw [BitVec.add_assoc st 192#64 8#64, show (192#64 : BitVec 64) + 8#64 = 200#64 by decide]
          at hm
        fperm hm
      have hEqLh : lh1 = lh :=
        Option.some.inj ((loadVal_cell64 (by fperm hCells1)).symm.trans
          (loadVal_cell64 (by fperm hCells)))
      have hEqNgPfx : ngPfx1 = ngPfx :=
        Option.some.inj ((loadVal_cell64 (by fperm hCells1)).symm.trans
          (loadVal_cell64 (by fperm hCells)))
      have hEqNgIdx : ngIdx1 = ngIdx :=
        Option.some.inj ((loadVal_cell64 (by fperm hCells1)).symm.trans
          (loadVal_cell64 (by fperm hCells)))
      subst hEqLh; subst hEqNgPfx; subst hEqNgIdx
      have hLh : LkLiveHeapInv rt H m :=
        lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
      have hPfxEq : pfxNm1 = pfxNm := v2ObsWire_liveHeapInv_name_det hLh1 hLh hPfx1 hPfx
      subst hPfxEq
      have ⟨hFrL, hNdL⟩ := ws3a_mem_lctxFresh_noDup_transfer hLh1 hLh hLc1 hLc hCd1 hFr1 hNd1
      obtain ⟨Q1, hQ1, hk1⟩ := v2ObsWire_lctxOk_mkLoc deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM
        hSemA h168 h192 hNgLt1 hOk hFrL hNdL hPfx hPi hDomTr hPiR hInv hFr hm
      exact hMonoΓc _ _ _ _ _ _ _ _ (fun r m' hq => hk1 r m' hq) hQ1
    · intro st envRaw stRaw lh ln origTy lparams tmpErr H ext ed td lctxN rest origTyE F m
        hPre hAl hLc hOrig hOrigLc hOrigR hLps hLpsR hLvlsB
      refine ⟨_, ?_, fun _ _ h => h⟩
      dsimp only [Γp]; unfold ws3_posEnv
      rw [ite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
        dite_eq_left ⟨rfl, rfl, rfl⟩]
      dsimp only
      intro pfxNm ngIdx hG
      obtain ⟨rfl, hSlot, hMeta, hCd, hFr, hNd, hNl, hCl, hRdy⟩ :=
        ws3a_tcPreGuard_transfer hTdProps hPre hOrig hG
      obtain ⟨_, hNoFv, hNoEMv, hNoLMv⟩ := hCl rfl
      obtain ⟨Q1, hQ1, hk1⟩ := hS3Tc.2.1 hPre hAl hSlot hMeta hEnvNl hCd hFr hNd hLc hRdy
        (v2ObsWire_lctxFreshAt_of_tdNgenFresh hPre.2.2.2.2.2.2.2.2.1.1.1 hRdy.1)
        hOrig hNl hOrigLc hNoFv hNoEMv hNoLMv hOrigR hLps hLpsR hLvlsB
      refine hMonoΓc _ _ _ _ _ _ _ _ (fun ⟨r, ⟨⟩⟩ m' hq => ?_) hQ1
      obtain ⟨te', H', ext', td', hPost, h0, hne⟩ := hk1 (r, ()) m' hq
      exact ⟨⟨te', H', ext', td', hPost, h0, fun hr =>
          let ⟨h1, _, h3, h4⟩ := hne hr; ⟨h1, h3, h4⟩⟩,
        ws3a_tcPostGuard_of_post hTdProps hPost (fun hr => (hne hr).2.1)⟩
    · intro st envRaw stRaw lh ln e tmpErr H ext ed td lctxN rest Δ eE eV F m
        hPre hAl hLc hLive hReach hELc hETr hInfPre
      refine ⟨_, ?_, fun _ _ h => h⟩
      dsimp only [Γp]; unfold ws3_posEnv
      rw [ite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
        dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
      dsimp only
      intro pfxNm ngIdx hG
      obtain ⟨rfl, hSlot, hMeta, hCd, hFr, hNd, hNl, _, hRdy⟩ :=
        ws3a_tcPreGuard_transfer hTdProps hPre hLive hG
      obtain ⟨Q1, hQ1, hk1⟩ := hS3Tc.2.2.2.1 hPre hAl hSlot hMeta hEnvNl hCd hFr hNd hLc hRdy
        (v2ObsWire_lctxFreshAt_of_tdNgenFresh hPre.2.2.2.2.2.2.2.2.1.1.1 hRdy.1)
        hLive hNl hReach hELc hETr hInfPre
      refine hMonoΓc _ _ _ _ _ _ _ _ (fun ⟨r, ⟨⟩⟩ m' hq => ?_) hQ1
      obtain ⟨te', H', ext', td', hPost, h0, hne⟩ := hk1 (r, ()) m' hq
      refine ⟨⟨te', H', ext', td', hPost, h0, fun hr =>
          let ⟨h1, _, rE, rV, hL, _, hLcR, hTrR, hTyR⟩ := hne hr
          ⟨h1, rE, rV, hL, hLcR, hTrR, hTyR⟩⟩,
        ws3a_tcPostGuard_of_post hTdProps hPost (fun hr => (hne hr).2.1),
        fun hr H2 rE2 hLh2 hL2 => ?_⟩
      obtain ⟨_, _, rE1, _, hL1, hNl1, _, _, _⟩ := hne hr
      have hLh' : LkLiveHeapInv rt H' m' :=
        lkTwoZoneExt_to_liveHeapInv (by fperm hPost.2.2.2.2.2.2.2.2.2)
          hPost.2.2.2.2.2.2.1.1.2.2.2.2.2.1
      have hEq : rE2 = rE1 := v2Obs_liveHeapInv_expr_det hLh2 hLh' hL2 hL1
      exact hEq ▸ hNl1
    · intro st envRaw stRaw lh ln dty tmpErr H ext ed td lctxN rest Δ dtyE xV dtyV F m
        hPre hAl hLc hLive hReach hDLc hDTr hDTy
      refine ⟨_, ?_, fun _ _ h => h⟩
      dsimp only [Γp]; unfold ws3_posEnv
      rw [ite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
        dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
      dsimp only
      intro pfxNm ngIdx hG
      obtain ⟨rfl, hSlot, hMeta, hCd, hFr, hNd, hNl, _, hRdy⟩ :=
        ws3a_tcPreGuard_transfer hTdProps hPre hLive hG
      obtain ⟨Q1, hQ1, hk1⟩ := hS3Tc.2.2.2.2 hPre hAl hSlot hMeta hEnvNl hCd hFr hNd hLc hRdy
        (v2ObsWire_lctxFreshAt_of_tdNgenFresh hPre.2.2.2.2.2.2.2.2.1.1.1 hRdy.1)
        hLive hNl hReach hDLc hDTr hDTy
      refine hMonoΓc _ _ _ _ _ _ _ _ (fun ⟨r, ⟨⟩⟩ m' hq => ?_) hQ1
      obtain ⟨te', H', ext', td', hPost, h0, hne⟩ := hk1 (r, ()) m' hq
      exact ⟨⟨te', H', ext', td', hPost, h0, fun hr =>
          let ⟨h1, _, uE, uF, hL, hLv, hWf, hTy⟩ := hne hr
          ⟨h1, uE, uF, hL, hLv, hWf, hTy⟩⟩,
        ws3a_tcPostGuard_of_post hTdProps hPost (fun hr => (hne hr).2.1)⟩
  have hWirePos := v2ObsWire_checkPositivity_of_canon (env := env) (lkenv := lkenv) (lps := lps)
    (lkIt := lkIt) (params := params) (indices := indices) (resLvl := resLvl) (isKB := isKB)
    (hasLEB := hasLEB) (rt := rt) (pool := pool) deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  refine ⟨hPosHelpP, hS1Γp,
    (fun _ _ _ _ _ => by unfold ws3_posEnv; rw [ite_eq_left (Or.inl rfl)]; trivial),
    (fun _ _ _ _ _ => by unfold ws3_posEnv; rw [ite_eq_left (Or.inl rfl)]; trivial),
    trivial, trivial,
    hHasSub (by decide) (by decide) (by decide) hDeqS,
    hHasSub (by decide) (by decide) (by decide) hPosS,
    hHasSub (by decide) (by decide) (by decide)
      (v2Obs_canon_has_exprEqv deps api hL2Sub ro hL1Le hB128),
    hHasSub (by decide) (by decide) (by decide) hEL.2.2.2.1,
    hHasSub (by decide) (by decide) (by decide)
      (v2ObsWire_canon_has_level_is_geq_le deps api hL2Sub ro hL1Le hB128),
    hHasSub (by decide) (by decide) (by decide)
      (v2ObsWire_canon_has_level_norm_zero deps api hL2Sub ro hL1Le hB128),
    hHasSub (by decide) (by decide) (by decide) hDC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hHasSub (by decide) (by decide) (by decide) hDC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hHasSub (by decide) (by decide) (by decide)
      hDC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hHasSub (by decide) (by decide) (by decide) hET.2.2.1,
    hHasSub (by decide) (by decide) (by decide) hET.2.2.2.1,
    hHasSub (by decide) (by decide) (by decide) hEL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hHasSub (by decide) (by decide) (by decide) hDC.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hHasSub (by decide) (by decide) (by decide) hDC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hNonLit, hProjNoOcc, ?_, ?_, ?_, (fun h1 _ h3 _ h5 => v2ObsWire_lctxOk_par h1 h3 h5),
    hCtorLvls, hCanonHooks⟩
  · intro envRaw ciPtr H ext R ci envData F m hrtNe hEnv hAr hRecAr hCi hCiR hInv hSp hm hAl
    obtain ⟨P, hP, hk⟩ := sfCanonΓL1_has_v2Obs_envAddConst_aligned (pool := pool) ro hnd hrtNe
      hEnv hAr hRecAr hCi hCiR hInv hSp hm hAl
    have hHasAdd : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_add_const"
        (fun (xs' : Tup Val [i64, i64, i64, i64]) m' (Q' : Post [i32]) (X' : XPost) =>
          xs' = (rt, pool, envRaw, ciPtr, ()) ∧ m' = m ∧ Q' = P ∧
          X' = fun _ _ _ _ => False) := by
      rintro _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩; exact hP
    exact ⟨P, hSubNe (by decide) (by decide) (by decide) (ws3a_l1_to_canon deps api hL2Sub ro
      hL1Le hB128 hHasAdd (rt, pool, envRaw, ciPtr, ()) m P (fun _ _ _ _ => False)
      ⟨rfl, rfl, rfl, rfl⟩), hk⟩
  · intro envRaw nmPtr H ext R nm envData F m hEnv hAr hNm hNmR hInv hFr hm hAl hnmEq
    obtain ⟨P, hP, hk⟩ := sfCanonΓL1_has_v2Obs_envErase_aligned (pool := pool) ro hnd
      (ci := .axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩) hnmEq.symm (hnmEq ▸ hIndAbs) hEnv hAr
      hNm hNmR hInv hFr hm hAl
    have hHasEr : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_erase"
        (fun (xs' : Tup Val [i64, i64, i64, i64]) m' (Q' : Post [i32]) (X' : XPost) =>
          xs' = (rt, pool, envRaw, nmPtr, ()) ∧ m' = m ∧ Q' = P ∧
          X' = fun _ _ _ _ => False) := by
      rintro _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩; exact hP
    exact ⟨P, hSubNe (by decide) (by decide) (by decide) (ws3a_l1_to_canon deps api hL2Sub ro
      hL1Le hB128 hHasEr (rt, pool, envRaw, nmPtr, ()) m P (fun _ _ _ _ => False)
      ⟨rfl, rfl, rfl, rfl⟩), hk⟩
  · intro st envRaw stRaw lh ln tmpErr nparams indName indConst ngPfx ngIdx nindices par ta H ext
      envData td lctxN rest pfxNm dom domE domV Δ fi F m parFids hNd hParL hIdxL hFidsL hPosPre
      hParFids hIndNmRk hIcRk hDomL hDomR hDomLc hDomTr _ hAllLam hParLu hLctxOk _
    refine ⟨fun r m' => ∃ te' ng' ta' H' ext' td',
      v2IndPosPost st rt pool envRaw stRaw lh ln te' nparams indName indConst ngPfx ngIdx ng'
        nindices par ta' H H' ext ext' envData td' lctxN rest F m' ∧
      ngIdx.toNat ≤ ng'.toNat ∧ (r.1 = 0#32 →
        ({ uvars := lps.length, params := params,
           types := [⟨lkNameToVName lkIt.name, indices, []⟩],
           level := resLvl, largeElim := hasLEB, isK := isKB } : VInductDecl).IsPosField fi domV),
      ?_, fun _ _ h => h⟩
    unfold ws3_posEnv
    rw [ite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩]
    dsimp only
    intro ⟨hstEq, envRaw1, stRaw1, lh1, ngPfx1, ngIdx1, H1, ext1, ed1, td1, lctxN1, pfxNm1, domE1,
      R1, R2, R3, hCells1, hLh1, hEnv1, hTc1, hLc1, hPfx1, hDom1, hEd1, hTd1, hPi1, hSlot1, hCd1,
      hFr1, hNd1, hRdy1⟩
    subst hstEq
    have hPre := hPosPre.2.2.2.2.2.2.2.2.2.2.2.2
    have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
    have hLh : LkLiveHeapInv rt H m :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hm) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    have hCells : (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 168#64) lh ⋆
        cell64 (st + 192#64) ngPfx ⋆ cell64 (st + 200#64) ngIdx ⋆
        cell64 (st + 4912#64) stRaw ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
         envData.mem (H, ext) envRaw ⋆ cell64 st rt ⋆ cell (t := i32) (st + 164#64) tmpErr ⋆
         cell64 (st + 168#64 + 8#64) ln ⋆ cell64 (st + 168#64 + 16#64) pool ⋆
         cell64 (st + 4912#64 + 8#64) 0#64 ⋆ cell64 (st + 4912#64 + 16#64) 64#64 ⋆
         cell64 (st + 4912#64 + 24#64) 128#64 ⋆ cell (t := i32) (st + 4912#64 + 32#64) 0#32 ⋆
         cell (t := i32) (st + 4912#64 + 36#64) 0#32 ⋆ cell64 (st + 8#64) pool ⋆
         cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
         cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
         array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆ F)) m := by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem sfLocalCtxMem sfNameGenMem sfCtxMem
        at hm
      rw [BitVec.add_assoc st 192#64 8#64, show (192#64 : BitVec 64) + 8#64 = 200#64 by decide]
        at hm
      fperm hm
    have hEqEnv : envRaw1 = envRaw :=
      Option.some.inj ((loadVal_cell64 (by fperm hCells1)).symm.trans
        (loadVal_cell64 (by fperm hCells)))
    have hEqLh : lh1 = lh :=
      Option.some.inj ((loadVal_cell64 (by fperm hCells1)).symm.trans
        (loadVal_cell64 (by fperm hCells)))
    have hEqNgPfx : ngPfx1 = ngPfx :=
      Option.some.inj ((loadVal_cell64 (by fperm hCells1)).symm.trans
        (loadVal_cell64 (by fperm hCells)))
    have hEqNgIdx : ngIdx1 = ngIdx :=
      Option.some.inj ((loadVal_cell64 (by fperm hCells1)).symm.trans
        (loadVal_cell64 (by fperm hCells)))
    have hEqSt : stRaw1 = stRaw :=
      Option.some.inj ((loadVal_cell64 (by fperm hCells1)).symm.trans
        (loadVal_cell64 (by fperm hCells)))
    subst envRaw1; subst lh1; subst ngPfx1; subst ngIdx1; subst stRaw1
    have hPfxEq : pfxNm1 = pfxNm :=
      v2ObsWire_liveHeapInv_name_det hLh1 hLh hPfx1 hPosPre.2.2.2.2.2.2.1
    have hDomEq : domE1 = domE := v2Obs_liveHeapInv_expr_det hLh1 hLh hDom1 hDomL
    subst pfxNm1; subst domE1
    have hEdM : (envData.mem (H, ext) envRaw ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
         v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr
           (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta F)))
        m := by unfold v2IndTcSliceMem at hm; fperm hm
    have hTdM : (td.mem (H, ext) stRaw rt pool envRaw ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envData.mem (H, ext) envRaw ⋆
         v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr
           (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta F)))
        m := by unfold v2IndTcSliceMem at hm; fperm hm
    have hSlot := v2ObsWire_mem_envSlotsMatch_transfer hLh1 hLh hEnv1 hPre.2.2.2.1 hEd1 hEdM hSlot1
    have ⟨_, hCd⟩ := v2ObsWire_mem_lctxAllCdecl_transfer hLh1 hLh hLc1 hPre.2.2.2.2.2.2.2.1 hCd1
    have ⟨hFr, hNdL⟩ := ws3a_mem_lctxFresh_noDup_transfer hLh1 hLh hLc1 hPre.2.2.2.2.2.2.2.1 hCd1
      hFr1 hNd1
    have hRdy := v2ObsWire_mem_tcWhnfReady_transfer hLh1 hLh hEnv1 hPre.2.2.2.1 hTc1
      hPre.2.2.2.2.1 hEd1 hEdM hTd1 hTdM hRdy1
    have hΔInLctx : ∀ entry ∈ Δ.entries, ∀ f, entry.1 = some f →
        ∃ tyE, v2ObsLctxFvarTy H lctxN f tyE := fun entry hent f hf =>
      v2ObsWire_fvarInLctx_to_fvarTy hCd (v2ObsWire_lctxOk_fvar hLctxOk entry hent f hf)
    have hParInLctx : ∀ f ∈ parFids, ∃ tyE, v2ObsLctxFvarTy H lctxN f tyE := by
      intro f hf
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
      obtain ⟨e, he, h1⟩ := ws3a_lookupFVar_mem_entries (hParLu j (by omega) hj)
      exact hΔInLctx e he _ h1
    refine hWirePos (st, dom, ()) m _ _ ⟨envRaw, stRaw, lh, ln, nparams, indName, indConst, ngPfx,
      ngIdx, nindices, tmpErr, par, ta, lctxN, H, ext, envData, td, rest, parFids, pfxNm, domE,
      domV, Δ, fi, F, hNd, hParL, hIdxL, hFidsL, hNonLit, hProjNoOcc, hPosPre, hParFids,
      hIndNmRk, hIcRk, hDomL, hDomR, hDomLc, hPi1, hDomTr, hAllLam, hParLu, hParInLctx, hΔInLctx,
      hSlot, hCd, hFr, hNdL, hRdy, fun prc te' ng' ta' H' ext' td' m' hp hng _ _ _ _ _ hpos =>
        ⟨te', ng', ta', H', ext', td', hp, hng, hpos⟩⟩

/-! ## 3. Compiled `lk_v2_ind_check_positivity` Version Preservation -/

private def ws3aPosRdyEnd
    (tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop)
    (rt pool envRaw stRaw sh : BitVec 64) (ed : LkDecodeEnvData) (lctxN : List (BitVec 64))
    (pfxNm : LkName) (ngOut : BitVec 64) (m : Mem 64) : Prop :=
  ∃ (H : LkHeapMap) (ext : AllocMap) (td : LkDecodeTcStateData) (R1 R2 : Mem 64 → Prop),
    LkLiveHeapInv rt H m ∧ sfSafeEnvInv (H, ext) envRaw ed ∧
    sfSafeTcInv (H, ext) stRaw envRaw td ∧ LiveLctxChainMemSafe H lctxN sh ∧
    (ed.mem (H, ext) envRaw ⋆ R1) m ∧ (td.mem (H, ext) stRaw rt pool envRaw ⋆ R2) m ∧
    v2ObsWireS3CacheReady tdCicOk pfxNm ngOut H envRaw ed lctxN td

private theorem ws3a_posTail_ver {Γc : Env}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {st rt pool envRaw stRaw sh sn lh ln ngBase ngCur : BitVec 64}
    {cur steps : BitVec 64} {te rc : BitVec 32} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN lctxSav : List (BitVec 64)}
    {pfxNm : LkName} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hProps : v2ObsWireS3TdOkProps rt pool tdCicOk)
    (hNgGe : ngBase.toNat ≤ ngCur.toNat)
    (hNgF : ∀ mF, F mF → ∃ Rng, (cell64 (st + 200#64) ngCur ⋆ Rng) mF)
    (hVer : rc = 0#32 → td.envVer = lkTcEnvVerTag envRaw ed.ver)
    (hSav : LiveLctxChainMemSafe H lctxSav sh) (hSuf : ∃ extL, lctxN = extL ++ lctxSav)
    (hRdy : v2ObsWireS3CacheReady tdCicOk pfxNm ngCur H envRaw ed lctxN td)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) rest)) F m) :
    v2IndPosTail Γc st rt sh sn
      (fun r m' =>
        (∃ ngOut Rng, ngBase.toNat ≤ ngOut.toNat ∧ (cell64 (st + 200#64) ngOut ⋆ Rng) m' ∧
          ws3aPosRdyEnd tdCicOk rt pool envRaw stRaw sh ed lctxSav pfxNm ngOut m') ∧
        (r.1 = 0#32 → ∃ Rv,
          (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed.ver) ⋆ Rv) m'))
      cur steps rc m := by
  have hRest : ∀ (H1 : LkHeapMap) (m1 : Mem 64),
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H1 ext ed td F) m1 →
      sfSafeEnvInv (H1, ext) envRaw ed → sfSafeTcInv (H1, ext) stRaw envRaw td →
      LiveLctxChainMemSafe H1 lctxSav sh →
      v2ObsWireS3CacheReady tdCicOk pfxNm ngCur H1 envRaw ed lctxSav td →
      v2HeapInv H1 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr sh) rest)))) →
      LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H1 ext ed td F) →
      (v2Rd64 (st + 168#64) (fun oldH => v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
        (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) fun _ m' =>
          (∃ ngOut Rng, ngBase.toNat ≤ ngOut.toNat ∧ (cell64 (st + 200#64) ngOut ⋆ Rng) m' ∧
            ws3aPosRdyEnd tdCicOk rt pool envRaw stRaw sh ed lctxSav pfxNm ngOut m') ∧
          ((if ¬ (steps.ult 256#64 = true) ∧ rc = 0#32 then 13#32 else rc) = 0#32 →
            ∃ Rv, (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed.ver) ⋆ Rv) m'))))) m1 := by
    intro H1 m1 hm1 hEnv1 hTc1 hSav1 hRdy1 hInv1 hFr1
    have hm1Sp : (cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ td.mem (H1, ext) stRaw rt pool envRaw ⋆
         ed.mem (H1, ext) envRaw ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
         cell (t := i32) (st + 164#64) te ⋆ cell64 (st + 184#64) pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)) m1 := by
      unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm1
      rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
        show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
        show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm1
      fperm hm1
    refine ⟨lh, _, by fperm hm1Sp,
      ⟨lh, cell64 (st + 176#64) ln ⋆
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ td.mem (H1, ext) stRaw rt pool envRaw ⋆
         ed.mem (H1, ext) envRaw ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
         cell (t := i32) (st + 164#64) te ⋆ cell64 (st + 184#64) pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F),
        by fperm hm1Sp, fun m2 hm2 =>
      ⟨ln, cell64 (st + 168#64) sh ⋆
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ td.mem (H1, ext) stRaw rt pool envRaw ⋆
         ed.mem (H1, ext) envRaw ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
         cell (t := i32) (st + 164#64) te ⋆ cell64 (st + 184#64) pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F),
        by fperm hm2, fun m3 hm3 => ?_⟩⟩⟩
    have hLhNe0 : lh ≠ 0#64 := by
      cases hPre.2.2.2.2.2.2.2.1 with
      | nil => decide
      | cons _ hc _ _ => exact hc.1
    have hInvD : v2HeapInv H1 (rcAdd1 (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr sh) rest))) lh) := by
      have hEq : rcAdd1 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh) rest))) lh =
          bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr sh) rest))) := by
        funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLhNe0]
        simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv1
    have hFr3 : LkExtFramed ext (td.mem (H1, ext) stRaw rt pool envRaw ⋆
        ed.mem (H1, ext) envRaw ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
        cell (t := i32) (st + 164#64) te ⋆ cell64 (st + 168#64) sh ⋆ cell64 (st + 176#64) sn ⋆
        cell64 (st + 184#64) pool ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F) := by
      intro q c hqc mx hmx
      exact v2Obs_cell64_dom_eq (st + 168#64) lh sh
        (F := td.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H1, ext) envRaw ⋆ cell64 st rt ⋆
          cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆ cell64 (st + 176#64) sn ⋆
          cell64 (st + 184#64) pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)
        mx (by fperm hmx) fun my hmy =>
        v2Obs_cell64_dom_eq (st + 176#64) ln sn
          (F := td.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H1, ext) envRaw ⋆ cell64 st rt ⋆
            cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
            cell64 (st + 168#64) lh ⋆ cell64 (st + 184#64) pool ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)
          my (by fperm hmy) fun mz hmz => hFr1 q c hqc mz (by
            unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem
            rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
              show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
              show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]; fperm hmz)
    refine ⟨_, hDec (rt, lh, ()) m3 _ _ (v2HeapInv_dec hFr3 hInvD (by fperm hm3)
      fun _ H2 m4 hle12 _ hInv4 hm4 => ?_), fun _ _ h => h⟩
    refine ⟨?_, fun hrc0 => ?_⟩
    · obtain ⟨mF, mR, hu, hd, hmF, _⟩ := sep_iff.mp (by fperm hm4 : (F ⋆ _) m4)
      obtain ⟨Rng, hRng⟩ := hNgF mF hmF
      have h1 : ((cell64 (st + 200#64) ngCur ⋆ Rng) ⋆ Eq mR) m4 :=
        sep_iff.mpr ⟨mF, mR, hu, hd, hRng, rfl⟩
      have hEnv2 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv1
        (lkDecodePreservesOn_of_heapLeOn (hle12.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega) (fun _ _ _ h => h)) hInv4.1.1
      have hTc2 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc1
        (lkDecodePreservesOn_of_heapLeOn (hle12.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega) (fun _ _ _ h => h))
      have hSav2 : LiveLctxChainMemSafe H2 lctxSav sh := by
        cases hSav1 with
        | nil => exact .nil
        | cons hnin hc hent htl =>
          exact liveLctxChainMemSafe_mono_on hle12 (heapClosed_reach H1 _) (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle, ↓reduceIte]
            omega)) (.cons hnin hc hent htl)
      have hRdy2 := v2ObsWire_s3CacheReady_mono hProps hTc1 hSav1 hInv4.1.1 (Nat.le_refl _) hle12
        hRdy1
      exact ⟨ngCur, Rng ⋆ Eq mR, hNgGe, by fperm h1, H2, ext, td, _, _,
        lkTwoZoneExt_to_liveHeapInv (by fperm hm4) hInv4.1.2.2.2.2.2.1, hEnv2, hTc2, hSav2,
        sep_mono (fun _ => v2_pos_env_mem_mono (HA := H1) (HB := H2)) (by fperm hm4),
        sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H1) (HB := H2)) (by fperm hm4), hRdy2⟩
    · have hrcEq : rc = 0#32 := by split at hrc0; exact absurd hrc0 (by decide); exact hrc0
      exact ⟨_, by rw [← hVer hrcEq]; unfold LkDecodeTcStateData.mem at hm4; fperm hm4⟩
  obtain ⟨extL, hSufEq⟩ := hSuf
  have hRdySav : v2ObsWireS3CacheReady tdCicOk pfxNm ngCur H envRaw ed lctxSav td :=
    v2ObsWire_s3CacheReady_restore hProps (hSufEq ▸ hRdy)
  unfold v2IndPosTail
  by_cases hc0 : cur ≠ 0#64
  · rw [ite_eq_left hc0]
    refine ⟨_, v2_pos_dec_extra_step hDec hc0 hPre fun _ H1 m1 hle hPre1 => ?_, fun _ _ h => h⟩
    have hLeSav : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr lh) rest)))))) H H1 :=
      hle.anti fun _ => heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢
                                                            omega
    have hSav1 : LiveLctxChainMemSafe H1 lctxSav sh := by
      cases hSav with
      | nil => exact .nil
      | cons hnin hc hent htl =>
        exact liveLctxChainMemSafe_mono_on hLeSav (heapClosed_reach H _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle, ↓reduceIte]
          omega)) (.cons hnin hc hent htl)
    exact hRest H1 m1 hPre1.2.2.2.2.2.2.2.2.2.2.2 hPre1.2.2.2.1 hPre1.2.2.2.2.1 hSav1
      (v2ObsWire_s3CacheReady_mono hProps hPre.2.2.2.2.1 hSav hPre1.2.2.2.2.2.2.2.2.1.1.1
        (Nat.le_refl _) hLeSav hRdySav)
      hPre1.2.2.2.2.2.2.2.2.1 hPre1.2.2.2.2.2.2.2.2.2.2.1
  · rw [ite_eq_right hc0]
    have hcZ : cur = 0#64 := Classical.not_not.mp hc0
    have hInv0 : v2HeapInv H (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr sh) rest)))) := by
      have hEq : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) rest)))) =
          bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr sh) rest))) := by
        funext q; rw [hcZ]; simp only [v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega
      exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
    exact hRest H m hPre.2.2.2.2.2.2.2.2.2.2.2 hPre.2.2.2.1 hPre.2.2.2.2.1 hSav hRdySav hInv0
      hPre.2.2.2.2.2.2.2.2.2.2.1

private theorem ws3a_leOn_trans {H1 H2 H3 : LkHeapMap} {R1 R2 R3 : Bag}
    (h12 : LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2)
    (h23 : LkHeapLeOn (HeapReach H2 (rcSupp R2)) H2 H3)
    (hSub1 : ∀ q, R3 q ≤ R1 q) (hSub2 : ∀ q, R3 q ≤ R2 q) :
    LkHeapLeOn (HeapReach H1 (rcSupp R3)) H1 H3 :=
  LkHeapLeOn.trans (h12.anti fun _ => heapReach_mono_roots fun q hq => by
    have := hSub1 q; simp only [rcSupp] at hq ⊢; omega)
    (h23.anti fun p hp => heapReach_mono_roots
      (fun q hq => by have := hSub2 q; simp only [rcSupp] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H1 _)
        (h12.anti fun _ => heapReach_mono_roots fun q hq => by
          have := hSub1 q; simp only [rcSupp] at hq ⊢; omega)
        (fun _ hq => TwoZoneReach.root hq) p hp))

private theorem ws3a_posLoop_valApp_ver {Γc : Env}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx ngC nindices lhC lnC
      w steps : BitVec 64} {te1 : BitVec 32} {par taC lctxC lctxSav : List (BitVec 64)}
    {H2' : LkHeapMap} {ext1' : AllocMap} {ed : LkDecodeEnvData} {td1' : LkDecodeTcStateData}
    {rest : Bag} {pfxNm indNm : LkName} {icE wE : LkExpr} {F : Mem 64 → Prop} {m3 : Mem 64}
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hValAppS : Γc.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec)
    (hProps : v2ObsWireS3TdOkProps rt pool tdCicOk)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hparL : par.length = 16) (htaC : taC.length = 32)
    (hngGe : ngIdx.toNat ≤ ngC.toNat) (hVer1 : td1'.envVer = lkTcEnvVerTag envRaw ed.ver)
    (hSav2 : LiveLctxChainMemSafe H2' lctxSav lh) (hSuf : ∃ extL, lctxC = extL ++ lctxSav)
    (hRdy1 : v2ObsWireS3CacheReady tdCicOk pfxNm ngC H2' envRaw ed lctxC td1')
    (hwL2 : LiveExprIn H2' w wE) (hIndNm2 : LiveNameIn H2' indName indNm)
    (hIndNmR2 : HeapReach H2' (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))) indName)
    (hIc2 : LiveExprIn H2' indConst icE)
    (hIcR2 : HeapReach H2' (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))) indConst)
    (hwR2a : HeapReach H2' (rcSupp (bagAdd td1'.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lhC)
      (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) w)
    (hPar2 : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length), ∃ pe,
      LiveExprIn H2' (par[j]'hjl) pe ∧ HeapReach H2' (rcSupp (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) (par[j]'hjl))
    (hNgExtra : ∀ (ngX : BitVec 64) (taX : List (BitVec 64)) (mF : Mem 64),
      v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices par taX F mF →
      ∃ Rng, (cell64 (st + 200#64) ngX ⋆ Rng) mF)
    (hPre3 : v2IndTcPre st rt pool envRaw stRaw lhC lnC te1 H2' ext1' ed td1' lctxC
      (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngC nindices par taC F) m3) :
    v2Call1 Γc "lk_v2_ind_is_valid_app" [i64, i64, i64] i32 (st, w, 0#64, ()) (fun vid m4 =>
      v2IndPosTail Γc st rt lh ln
        (fun r m' =>
          (∃ ngOut Rng, ngIdx.toNat ≤ ngOut.toNat ∧ (cell64 (st + 200#64) ngOut ⋆ Rng) m' ∧
            ws3aPosRdyEnd tdCicOk rt pool envRaw stRaw lh ed lctxSav pfxNm ngOut m') ∧
          (r.1 = 0#32 → ∃ Rv,
            (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed.ver) ⋆ Rv) m'))
        w steps (if vid = 2#32 then 15#32 else if vid = 0#32 then 13#32 else 0#32) m4) m3 := by
  let R2all := bagAdd td1'.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lhC)
    (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))
  have hIndR2a : HeapReach H2' (rcSupp R2all) indName :=
    heapReach_mono_roots (fun q hq => by simp only [R2all, rcSupp, bagAdd] at hq ⊢; omega) hIndNmR2
  let Fva := td1'.mem (H2', ext1') stRaw rt pool envRaw ⋆ ed.mem (H2', ext1') envRaw ⋆
    cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te1 ⋆
    sfLocalCtxMem (st + 168#64) lhC lnC pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    sfNameGenMem (st + 192#64) ngPfx ngC ⋆ F
  have hF3eq : v2IndTcSliceMem st rt pool envRaw stRaw lhC lnC te1 H2' ext1' ed td1'
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngC nindices par taC F) =
      (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
       cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
       cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
       array64 (st + 2096#64) taC ⋆ Fva) := by
    funext mx; apply propext
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; dsimp only [Fva]
    constructor <;> intro h <;> fperm h
  refine v2Obs_call1_of_has hValAppS ⟨rt, pool, nparams, indName, indConst, nindices, par, taC, [],
    H2', ext1', R2all, wE, icE, indNm, Fva, hnpLe, hniLe, hparL, htaC, (fun h => absurd rfl h),
    hPre3.2.2.2.2.2.2.2.2.1, hwL2, hwR2a, hIc2,
    heapReach_mono_roots (fun q hq => by simp only [R2all, rcSupp, bagAdd] at hq ⊢; omega) hIcR2,
    hIndNm2, hIndR2a,
    (fun j hj hjl => let ⟨pe, hL, hR⟩ := hPar2 j hj hjl
      ⟨pe, hL, heapReach_mono_roots (fun q hq => by
        simp only [R2all, rcSupp, bagAdd] at hq ⊢; omega) hR⟩),
    (fun q c hqc mx hmx => hPre3.2.2.2.2.2.2.2.2.2.2.1 q c hqc mx (by
      rw [hF3eq]; simp only [ite_true, sep_emp] at hmx; fperm hmx)),
    (by have hm3 := hPre3.2.2.2.2.2.2.2.2.2.2.2
        rw [hF3eq] at hm3; simp only [ite_true, sep_emp]; fperm hm3),
    fun vid ta4 _ m4 _ hta4L _ _ hm4 => ?_⟩
  dsimp only
  have hSp4 := v2Obs_extSplit_dom_eq (F2 := v2IndTcOuterMem st rt pool envRaw stRaw lhC lnC te1
    (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngC nindices par ta4 F))
    hPre3.2.2.2.2.2.2.2.2.2.1 fun q mx hmx hq => by
      unfold v2IndTcOuterMem v2IndPosExtraMem at hmx
      exact v2ObsWire_array64_dom_eq (arr := st + 2096#64) (xs := taC) (ys := ta4) (by omega)
        mx (by fperm hmx) fun my hmy => hq my (by
          unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hmy)
  have hPre4 : v2IndTcPre st rt pool envRaw stRaw lhC lnC te1 H2' ext1' ed td1' lctxC
      (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngC nindices par ta4 F) m4 :=
    ⟨hPre3.1, hPre3.2.1, hPre3.2.2.1, hPre3.2.2.2.1, hPre3.2.2.2.2.1, hPre3.2.2.2.2.2.1,
     hPre3.2.2.2.2.2.2.1, hPre3.2.2.2.2.2.2.2.1, hPre3.2.2.2.2.2.2.2.2.1, hSp4,
     fun q c hq mx hmx => v2ExtFramed_of_split (H := H2') (rt := rt) (pool := pool) hSp4 q c hq
       mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
     by simp only [ite_true, sep_emp] at hm4
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; dsimp only [Fva] at hm4
        fperm hm4⟩
  exact ws3a_posTail_ver hDec hProps hngGe (hNgExtra ngC ta4) (fun _ => hVer1) hSav2 hSuf hRdy1
    hPre4

private theorem ws3a_posLoop_mkLoc_step {Γc : Env}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {st rt pool envRaw stRaw lh nparams indName indConst ngPfx ngC nindices lhC lnC w : BitVec 64}
    {te1 : BitVec 32} {par taC lctxC : List (BitVec 64)} {H2' : LkHeapMap} {ext1' : AllocMap}
    {ed : LkDecodeEnvData} {td1' : LkDecodeTcStateData} {rest : Bag} {lkenvTmp : LkEnv}
    {pfxNm unE : LkName} {dE bE : LkExpr} {biE : LkBinderInfo} {F : Mem 64 → Prop} {m4 : Mem 64}
    {K : BitVec 64 → Mem 64 → Prop}
    (hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForExactSpec)
    (hProps : v2ObsWireS3TdOkProps rt pool tdCicOk)
    (hst192 : st + 192#64 ≠ 0#64) (hngLt : ngC.toNat < 0xFFFFFFFF) (hwz : w ≠ 0#64)
    (hPfx2 : LiveNameIn H2' ngPfx pfxNm) (hwL2' : LiveExprIn H2' w (.forallE unE dE bE biE))
    (hSlot2 : v2ObsEnvSlotsMatch H2' ed lkenvTmp) (hCd2 : v2ObsLctxAllCdecl H2' lctxC)
    (hFr2 : v2ObsLctxFreshAt pfxNm ngC H2' lctxC) (hNd2 : v2ObsLctxNoDup H2' lctxC)
    (hRdy2 : v2ObsWireS3CacheReady tdCicOk pfxNm ngC H2' envRaw ed lctxC td1')
    (hPre4 : v2IndTcPre st rt pool envRaw stRaw lhC lnC te1 H2' ext1' ed td1' lctxC
      (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngC nindices par taC F) m4)
    (hK : ∀ loc lh3 ln3 ng3 H3' lctx3 m5,
      LkHeapLeOn (HeapReach H2' (rcSupp (bagAdd td1'.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lhC)
        (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))) H2' H3' →
      (ng3 = ngC ∨ ng3 = ngC + 1#64) →
      v2ObsEnvSlotsMatch H3' ed lkenvTmp → v2ObsLctxAllCdecl H3' lctx3 →
      v2ObsLctxFreshAt pfxNm ng3 H3' lctx3 → v2ObsLctxNoDup H3' lctx3 →
      v2ObsWireS3CacheReady tdCicOk pfxNm ng3 H3' envRaw ed lctx3 td1' →
      (loc = 0#64 → lctx3 = lctxC) →
      (loc ≠ 0#64 → ng3 = ngC + 1#64 ∧ LiveExprIn H3' loc (.fvar (.num pfxNm ngC.toNat)) ∧
        lctx3 = lh3 :: lctxC) →
      v2IndTcPre st rt pool envRaw stRaw lh3 ln3 te1 H3' ext1' ed td1' lctx3
        (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) rest))))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng3 nindices par taC F) m5 →
      K loc m5) :
    v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, w, ()) K m4 := by
  let Rloc := bagAdd td1'.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr w)
    (bagAdd (v2BagOfOptPtr lh) rest)))
  let R2all := bagAdd td1'.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lhC)
    (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))
  have hInvLoc : v2HeapInv H2' (bagAdd (v2BagOfOptPtr lhC) (bagAdd (v2BagOfOptPtr ngPfx) Rloc)) :=
    by have hEq : bagAdd (v2BagOfOptPtr lhC) (bagAdd (v2BagOfOptPtr ngPfx) Rloc) = R2all := by
         funext q; dsimp only [Rloc, R2all]; simp only [bagAdd]; omega
       exact hEq ▸ hPre4.2.2.2.2.2.2.2.2.1
  have hwRLoc : HeapReach H2' (rcSupp Rloc) w := TwoZoneReach.root (by
    simp only [Rloc, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hwz, bagSingle, ↓reduceIte]; omega)
  let FLoc := cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te1 ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
    array64 (st + 272#64) par ⋆ array64 (st + 2096#64) taC ⋆ F ⋆
    td1'.mem (H2', ext1') stRaw rt pool envRaw ⋆ ed.mem (H2', ext1') envRaw
  have hm4 := hPre4.2.2.2.2.2.2.2.2.2.2.2
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun loc m5 => ∃ lh3 ln3 ng3 H3' lctx3,
      LkHeapLeOn (HeapReach H2' (rcSupp (bagAdd (v2BagOfOptPtr lhC)
        (bagAdd (v2BagOfOptPtr ngPfx) Rloc)))) H2' H3' ∧
      (ng3 = ngC ∨ ng3 = ngC + 1#64) ∧ LiveLctxChainMemSafe H3' lctx3 lh3 ∧
      v2ObsLctxFreshAt pfxNm ng3 H3' lctx3 ∧ v2ObsLctxNoDup H3' lctx3 ∧
      v2HeapInv H3' (bagAdd (v2BagOfOptPtr loc)
        (bagAdd (v2BagOfOptPtr lh3) (bagAdd (v2BagOfOptPtr ngPfx) Rloc))) ∧
      (loc = 0#64 → lh3 = lhC ∧ lctx3 = lctxC) ∧
      (loc ≠ 0#64 → ng3 = ngC + 1#64 ∧ LiveExprIn H3' loc (.fvar (.num pfxNm ngC.toNat)) ∧
        lctx3 = lh3 :: lctxC ∧ v2FvarInLctx H3' lctx3 (.num pfxNm ngC.toNat) ∧
        v2ObsLctxFvarTy H3' lctx3 (.num pfxNm ngC.toNat) dE ∧
        (∀ fid' ty', v2ObsLctxFvarTy H2' lctxC fid' ty' → fid' ≠ .num pfxNm ngC.toNat)) ∧
      (LkTwoZoneExtInv rt H3' LkPersistMap.empty ext1' ⋆ cell64 st rt ⋆
        sfLocalCtxMem (st + 168#64) lh3 ln3 pool ⋆ sfNameGenMem (st + 192#64) ngPfx ng3 ⋆
        FLoc) m5) hMkLoc
    ⟨rt, lhC, lnC, pool, ngPfx, ngC, H2', ext1', Rloc, lctxC, pfxNm, unE, dE, bE, biE, FLoc,
     hPre4.2.2.1, hst192, hngLt, hPre4.2.2.2.2.2.2.2.1, hPfx2, hFr2, hNd2, hwL2', hwRLoc,
     hInvLoc,
     (fun q c hqc mx hmx => hPre4.2.2.2.2.2.2.2.2.2.2.1 q c hqc mx (by
       unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; dsimp only [FLoc] at hmx
       fperm hmx)),
     (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm4; dsimp only [FLoc]
         fperm hm4),
     fun loc lh3 ln3 ng3 H3' lctx3 m5 hle hng hLc3 hFr3 hNd3 hInv3 h0f hne hm5 =>
       ⟨lh3, ln3, ng3, H3', lctx3, hle, hng, hLc3, hFr3, hNd3, hInv3, h0f, hne, hm5⟩⟩)
    fun loc m5 ⟨lh3, ln3, ng3, H3', lctx3, hLe23, hng3, hLc3, hFr3, hNd3, hInv3, h0f, hne,
      hm5⟩ => ?_
  have hLe23T : LkHeapLeOn (HeapReach H2' (rcSupp R2all)) H2' H3' :=
    hLe23.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [Rloc, R2all] at hq ⊢; simp only [rcSupp, bagAdd] at hq ⊢; omega
  have hInv5 : v2HeapInv H3' (bagAdd td1'.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh3)
      (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) := by
    have hEq : bagAdd td1'.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh3) (bagAdd (v2BagOfOptPtr
        loc) (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) =
        bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr lh3)
          (bagAdd (v2BagOfOptPtr ngPfx) Rloc)) := by
      funext q; dsimp only [Rloc]; simp only [bagAdd]; omega
    exact hEq ▸ hInv3
  have hEnv5 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hPre4.2.2.2.1
    (lkDecodePreservesOn_of_heapLeOn (hLe23T.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [R2all, rcSupp, bagAdd] at hq ⊢; omega) (fun _ _ _ h => h)) hInv5.1.1
  have hTc5 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hPre4.2.2.2.2.1
    (lkDecodePreservesOn_of_heapLeOn (hLe23T.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [R2all, rcSupp, bagAdd] at hq ⊢; omega) (fun _ _ _ h => h))
  have hAr5 := v2_pos_envRecArityOk_mono (R := bagEmpty) hPre4.2.2.2.1 hPre4.2.2.2.2.2.1
    hInv5.1.1 (hLe23T.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [R2all, rcSupp, bagAdd, bagEmpty] at hq ⊢; omega)
  have hSp5 := v2Obs_extSplit_dom_eq (F2 := v2IndTcOuterMem st rt pool envRaw stRaw lh3 ln3 te1
    (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng3 nindices par taC F))
    hPre4.2.2.2.2.2.2.2.2.2.1 fun q mx hmx hq => by
      unfold v2IndTcOuterMem v2IndPosExtraMem sfLocalCtxMem sfNameGenMem at hmx
      rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
        show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
        show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hmx
      exact v2Obs_cell64_dom_eq (st + 168#64) lhC lh3 (F := cell64 st rt ⋆
        cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te1 ⋆
        cell64 (st + 176#64) ln3 ⋆ cell64 (st + 184#64) pool ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
        cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
        cell64 (st + 192#64) ngPfx ⋆ cell64 (st + 192#64 + 8#64) ng3 ⋆
        cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) taC ⋆ F)
        mx (by fperm hmx) fun mA hmA =>
        v2Obs_cell64_dom_eq (st + 176#64) lnC ln3 (F := cell64 st rt ⋆
          cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te1 ⋆
          cell64 (st + 168#64) lhC ⋆ cell64 (st + 184#64) pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
          cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
          cell64 (st + 104#64) indConst ⋆ cell64 (st + 192#64) ngPfx ⋆
          cell64 (st + 192#64 + 8#64) ng3 ⋆ cell64 (st + 216#64) nindices ⋆
          array64 (st + 272#64) par ⋆ array64 (st + 2096#64) taC ⋆ F) mA (by fperm hmA)
          fun mB hmB =>
          v2Obs_cell64_dom_eq (st + 192#64 + 8#64) ngC ng3 (F := cell64 st rt ⋆
            cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te1 ⋆
            cell64 (st + 168#64) lhC ⋆ cell64 (st + 176#64) lnC ⋆ cell64 (st + 184#64) pool ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
            cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
            cell64 (st + 104#64) indConst ⋆ cell64 (st + 192#64) ngPfx ⋆
            cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
            array64 (st + 2096#64) taC ⋆ F) mB (by fperm hmB) fun mC hmC => hq mC (by
              unfold v2IndTcOuterMem v2IndPosExtraMem sfLocalCtxMem sfNameGenMem
              rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]; fperm hmC)
  have hm5' : (LkTwoZoneExtInv rt H3' LkPersistMap.empty ext1' ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh3 ln3 te1 H3' ext1' ed td1'
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng3 nindices par taC F)) m5 := by
    have h1a := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H2') (HB := H3'))
      (by dsimp only [FLoc] at hm5; fperm hm5 : (td1'.mem (H2', ext1') stRaw rt pool envRaw ⋆ _) m5)
    have h2a := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H2') (HB := H3'))
      (by fperm h1a : (ed.mem (H2', ext1') envRaw ⋆ _) m5)
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm h2a
  have hPre5 : v2IndTcPre st rt pool envRaw stRaw lh3 ln3 te1 H3' ext1' ed td1' lctx3
      (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng3 nindices par taC F) m5 :=
    ⟨hPre4.1, hPre4.2.1, hPre4.2.2.1, hEnv5, hTc5, hAr5, hPre4.2.2.2.2.2.2.1, hLc3, hInv5, hSp5,
     fun q c hq mx hmx => v2ExtFramed_of_split (H := H3') (rt := rt) (pool := pool) hSp5 q c hq mx
       (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm5'⟩
  have hSlot3 := v2Obs_envSlotsMatch_mono (R := bagAdd td1'.bag (bagAdd (v2BagOfOptPtr lhC)
    (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))
    hPre4.2.2.2.1 hInv5.1.1 (hLe23T.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [R2all, rcSupp, bagAdd] at hq ⊢; omega) hSlot2
  have hLhCR : lhC ≠ 1#64 → HeapReach H2' (rcSupp R2all) lhC := fun hne =>
    heapReach_mono_roots (fun q hq => by simp only [R2all, rcSupp, bagAdd] at hq ⊢; omega)
      (ws3a_lctx_lh_reach hPre4.2.2.2.2.2.2.2.1 hne)
  have hCd3 : v2ObsLctxAllCdecl H3' lctx3 := by
    by_cases hloc0 : loc = 0#64
    · rw [(h0f hloc0).2]; exact v2Obs_lctxAllCdecl_mono hLe23T hPre4.2.2.2.2.2.2.2.1 hLhCR hCd2
    · obtain ⟨_, _, hPush, _, hTy1, _⟩ := hne hloc0
      rw [hPush] at hTy1 ⊢
      exact v2Obs_lctxAllCdecl_of_fvarTy hTy1
        (fun ty' hOld =>
          have ⟨p, dp, np, ip, fp, up, tp, idx, un, bi, hp, hcP, hcD, hIdx, hFp, hUp, hTp⟩ := hOld
          have hFrOld := v2ObsLctxFreshAt_mono hLe23T hInv5.1.1 hPre4.2.2.2.2.2.2.2.1 hLhCR
            (Nat.le_refl _) hFr2
          Nat.lt_irrefl _ (hFrOld p hp dp np _ (.num pfxNm ngC.toNat) hcP
            (Or.inl ⟨ip, fp, up, tp, idx, un, ty', bi, hcD, hIdx, hFp, hUp, hTp⟩) ngC.toNat rfl))
        (v2Obs_lctxAllCdecl_mono hLe23T hPre4.2.2.2.2.2.2.2.1 hLhCR hCd2)
  have hRdy3 : v2ObsWireS3CacheReady tdCicOk pfxNm ng3 H3' envRaw ed lctx3 td1' := by
    by_cases hloc0 : loc = 0#64
    · rw [(h0f hloc0).2]
      have hngGe : ngC.toNat ≤ ng3.toNat := by
        rcases hng3 with rfl | rfl
        · exact Nat.le_refl _
        · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
      exact v2ObsWire_s3CacheReady_mono hProps hPre4.2.2.2.2.1 hPre4.2.2.2.2.2.2.2.1 hInv5.1.1
        hngGe hLe23T hRdy2
    · obtain ⟨hngEq, _, hPush, _, hTy1, _⟩ := hne hloc0
      rw [hngEq]
      exact v2ObsWire_s3CacheReady_push hProps hPre4.2.2.2.2.1 hPre4.2.2.2.2.2.2.2.1 hLc3
        hInv5.1.1 hngLt hFr2 hNd2 hPush hTy1 hLe23T hRdy2
  exact hK loc lh3 ln3 ng3 H3' lctx3 m5 hLe23T hng3 hSlot3 hCd3 hFr3 hNd3 hRdy3
    (fun h => (h0f h).2) (fun h => let ⟨h1, h2, h3, _⟩ := hne h; ⟨h1, h2, h3⟩) hPre5

private theorem ws3a_posLoop_ver
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx nindices : BitVec 64}
    {par lctxSav : List (BitVec 64)} {ed : LkDecodeEnvData} {rest : Bag} {lkenvTmp : LkEnv}
    {pfxNm indNm : LkName} {icE : LkExpr} {F : Mem 64 → Prop}
    (hProps : v2ObsWireS3TdOkProps rt pool tdCicOk)
    (hst192 : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hparL : par.length = 16) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    ∀ (k : Nat) (cur steps lhC lnC ngC : BitVec 64) (teC : BitVec 32)
      (taC lctxC : List (BitVec 64)) (HC : LkHeapMap) (extC : AllocMap)
      (tdC : LkDecodeTcStateData) (curE : LkExpr) (mC : Mem 64),
      256 - steps.toNat ≤ k → steps.toNat ≤ 256 →
      ngIdx.toNat ≤ ngC.toNat → ngC.toNat + k ≤ 0xFFFFFFFF → taC.length = 32 →
      (steps.toNat > 0 → tdC.envVer = lkTcEnvVerTag envRaw ed.ver) →
      cur ≠ 0#64 → LiveExprIn HC cur curE →
      curE.structLooseBVarRange = 0 → v2ObsPiSpineInert lkenvTmp curE = true →
      v2ObsExprNoLet curE = true →
      v2ObsEnvSlotsMatch HC ed lkenvTmp → v2ObsLctxAllCdecl HC lctxC →
      v2ObsLctxFreshAt pfxNm ngC HC lctxC → v2ObsLctxNoDup HC lctxC →
      LiveLctxChainMemSafe HC lctxSav lh → (∃ extL, lctxC = extL ++ lctxSav) →
      v2ObsWireS3CacheReady tdCicOk pfxNm ngC HC envRaw ed lctxC tdC →
      LiveNameIn HC ngPfx pfxNm → LiveNameIn HC indName indNm →
      HeapReach HC (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))) indName →
      LiveExprIn HC indConst icE →
      HeapReach HC (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))) indConst →
      (∀ j (_hj : j < nparams.toNat) (hjl : j < par.length), ∃ pe,
        LiveExprIn HC (par[j]'hjl) pe ∧ HeapReach HC (rcSupp (bagAdd ed.bag
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) (par[j]'hjl)) →
      v2IndTcPre st rt pool envRaw stRaw lhC lnC teC HC extC ed tdC lctxC
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngC nindices par taC F) mC →
      v2IndPosLoop Γc st rt
        (v2IndPosTail Γc st rt lh ln
          (fun r m' =>
            (∃ ngOut Rng, ngIdx.toNat ≤ ngOut.toNat ∧ (cell64 (st + 200#64) ngOut ⋆ Rng) m' ∧
              ws3aPosRdyEnd tdCicOk rt pool envRaw stRaw lh ed lctxSav pfxNm ngOut m') ∧
            (r.1 = 0#32 → ∃ Rv,
              (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed.ver) ⋆ Rv) m')))
        k cur steps 0#32 mC := by
  dsimp only
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hConj : v2ObsEnvConj Γc :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  have hL12 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hPosHelp := v2Obs_posHelperCallees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hHasOccS : Γc.Has "lk_v2_ind_has_occ" lkV2IndHasOccSpec := hPosHelp.2.2.2.1
  have hMkLocE := v2Obs_mkLocalForExact_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hValAppS : Γc.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec := hPosHelp.2.2.2.2.2.1
  have hTag := hL12.1.2.2.2.1; have hGet := hL12.1.2.2.2.2.1
  have hDec := hL12.1.2.2.2.2.2.2.1; have hInst := hL12.2.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hNgExtra : ∀ (ngX : BitVec 64) (taX : List (BitVec 64)) (mF : Mem 64),
      v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices par taX F mF →
      ∃ Rng, (cell64 (st + 200#64) ngX ⋆ Rng) mF := by
    intro ngX taX mF hmF; unfold v2IndPosExtraMem sfNameGenMem at hmF
    rw [BitVec.add_assoc st 192#64 8#64, show (192#64 : BitVec 64) + 8#64 = 200#64 by decide]
      at hmF
    exact ⟨_, by fperm hmF⟩
  intro k; induction k with
  | zero =>
    intro cur steps lhC lnC ngC teC taC lctxC HC extC tdC curE mC hbd hle hngGe _ _ hV _ _ _ _ _
      _ _ _ _ hSavC hSufC hRdyC _ _ _ _ _ _ hPreC
    have h256 : steps.toNat = 256 := by omega
    exact ⟨by simp [BitVec.ult, h256], ws3a_posTail_ver hDec hProps hngGe (hNgExtra ngC taC)
      (fun _ => hV (by omega)) hSavC hSufC hRdyC hPreC⟩
  | succ k ih =>
    intro cur steps lhC lnC ngC teC taC lctxC HC extC tdC curE mC hbd hle hngGe hngC htaC hV
      hcurNe hcurL hcurLc hcurPi hcurNl hSlotC hCdC hFrC hNdC hSavC hSufC hRdyC hPfxC hIndNmC
      hIndNmRC hIcC hIcRC hParC hPreC
    unfold v2IndPosLoop
    by_cases hlt : steps.ult 256#64 = true
    · rw [ite_eq_left hlt]
      have hstLt : steps.toNat < 256 := by simpa [BitVec.ult] using hlt
      have hCurRC : HeapReach HC (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lhC)
          (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) cur := TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hcurNe, bagSingle, ↓reduceIte]
        omega)
      have hInertC : v2ObsWhnfInert HC ed curE :=
        v2Obs_piSpineInert_to_whnfInert hSlotC hcurPi hcurLc
      have hWhnf2 : v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, cur, ())
          (fun w m1 => ∃ te1 H1 ext1 td1,
            v2IndTcPost st rt pool envRaw stRaw lhC lnC w te1 HC H1 extC ext1 ed td1 lctxC
              (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh)
                (bagAdd (v2BagOfOptPtr ngPfx) rest)))
              (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngC nindices par taC F) m1 ∧
            v2ObsWireS3CacheReady tdCicOk pfxNm ngC H1 envRaw ed lctxC td1 ∧
            (w ≠ 0#64 → ∃ wE, LiveExprIn H1 w wE ∧ curE.eqv wE = true)) mC :=
        ⟨_, v2Obs_whnfInert_whnfNoLetReady_P_of_canon
          (P := fun Hx tdx => tdCicOk pfxNm ngC Hx ed lctxC tdx)
          deps api hL2Sub ro rt pool hL1Le hB128
          (fun H1 td1 c0 c1 c2 c3 c4 s0 s1 => hProps.1 pfxNm ngC H1 ed lctxC td1 c0 c1 c2 c3 c4 s0
            s1)
          (fun hTc hLc hWf hLe hC => hProps.2.1 hTc hLc hWf (Nat.le_refl _) hLe hC)
          (fun hTc hLc hWf hLe hPres hC => hProps.2.2.1 hTc hLc hWf hLe hPres hC)
          hPreC hcurL hInertC hcurNl hCdC hRdyC.2 hCurRC
          (fun w te1 H1 ext1 td1 m1 hp hrdy1 ⟨hNgEq, hLeNg⟩ _ hne =>
            ⟨te1, H1, ext1, td1, hp,
             ⟨⟨hRdyC.1.1, v2ObsWire_lctxAllFvarPfx_mono hp.1.2 hPreC.2.2.2.2.2.2.2.1
                (fun h => heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢
                                                               omega)
                  (ws3a_lctx_lh_reach hPreC.2.2.2.2.2.2.2.1 h)) hRdyC.1.2.1,
                let ⟨nm0, hNm0, hNe0⟩ := hRdyC.1.2.2
                ⟨nm0, hNgEq ▸ liveNameIn_mono_on hLeNg (heapClosed_reach HC _)
                  (TwoZoneReach.root (by simp only [rcSupp, bagSingle, ↓reduceIte]; omega)) hNm0,
                 hNe0⟩⟩, hrdy1⟩, fun hw => let ⟨_, wE, hL, hE⟩ := hne hw; ⟨wE, hL, hE⟩⟩),
         fun _ _ h => h⟩
      refine v2Call1_mono (v2Obs_call1_conj hConj
        (v2ObsWire_tcWhnf_ver_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
          hPreC hcurL hCurRC) hWhnf2)
        fun w m1 ⟨⟨te1, H1', ext1', td1', hPost1, hw0, hwNe⟩,
                  ⟨_, H1a, ext1a, td1a, hPost1a, hRdy1a, hwNea⟩⟩ => ?_
      have hPre1' := v2Obs_tcPost_to_tcPre hPreC.1 hPreC.2.1 hPreC.2.2.1 hPost1
      have hPre1a := v2Obs_tcPost_to_tcPre hPreC.1 hPreC.2.1 hPreC.2.2.1 hPost1a
      have hLh1' := lkTwoZoneExt_to_liveHeapInv (by fperm hPre1'.2.2.2.2.2.2.2.2.2.2.2)
        hPre1'.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
      have hLh1a := lkTwoZoneExt_to_liveHeapInv (by fperm hPre1a.2.2.2.2.2.2.2.2.2.2.2)
        hPre1a.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
      have hRdy1' : v2ObsWireS3CacheReady tdCicOk pfxNm ngC H1' envRaw ed lctxC td1' :=
        v2ObsWire_mem_s3CacheReady_transfer hProps hLh1a hLh1' hPre1a.2.2.2.1 hPre1'.2.2.2.1
          hPre1a.2.2.2.2.1 hPre1'.2.2.2.2.1 hPre1a.2.2.2.2.2.2.2.1 hPre1'.2.2.2.2.2.2.2.1
          (by have hm := hPre1a.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm; fperm hm)
          (by have hm := hPre1'.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm; fperm hm)
          (by have hm := hPre1a.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm; fperm hm)
          (by have hm := hPre1'.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm; fperm hm)
          hRdy1a
      have hPre1Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))) (fun q => by simp only [bagAdd]; omega) hPre1'
      refine ⟨_, v2_pos_dec_extra_step hDec hcurNe hPre1Sw fun _ H2' m2 hLe12' hPre2' => ?_,
        fun _ _ h => h⟩
      have hLeC2B : LkHeapLeOn (HeapReach HC (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lhC)
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) HC H2' :=
        ws3a_leOn_trans hPost1.1.2 hLe12' (fun q => by simp only [bagAdd]; omega)
          (fun q => by simp only [bagAdd]; omega)
      have hLeC2 : LkHeapLeOn (HeapReach HC (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) rest))))) HC H2' :=
        hLeC2B.anti fun _ => heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢
                                                                 omega
      have hWf2' := hPre2'.2.2.2.2.2.2.2.2.1.1.1
      have hLhRC : lhC ≠ 1#64 → HeapReach HC (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lhC)
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) lhC := fun hne =>
        heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (ws3a_lctx_lh_reach hPreC.2.2.2.2.2.2.2.1 hne)
      have hSlot2 := v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)) hPreC.2.2.2.1 hWf2' hLeC2 hSlotC
      have hCd2 := v2Obs_lctxAllCdecl_mono hLeC2B hPreC.2.2.2.2.2.2.2.1 hLhRC hCdC
      have hFr2 := v2ObsLctxFreshAt_mono hLeC2B hWf2' hPreC.2.2.2.2.2.2.2.1 hLhRC (Nat.le_refl _)
        hFrC
      have hNd2 := v2ObsLctxNoDup_mono hLeC2B hWf2' hPreC.2.2.2.2.2.2.2.1 hLhRC hNdC
      have hSav2 : LiveLctxChainMemSafe H2' lctxSav lh := by
        cases hSavC with
        | nil => exact .nil
        | cons hnin hc hent htl =>
          exact liveLctxChainMemSafe_mono_on hLeC2 (heapClosed_reach HC _) (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle, ↓reduceIte]
            omega)) (.cons hnin hc hent htl)
      have hRdy2 := v2ObsWire_s3CacheReady_mono hProps hPre1'.2.2.2.2.1 hPre1'.2.2.2.2.2.2.2.1
        hWf2' (Nat.le_refl _)
        (hLe12'.anti fun _ => heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢
                                                                  omega) hRdy1'
      by_cases hwz : w = 0#64
      · rw [ite_eq_left hwz]
        have hm2 := hPre2'.2.2.2.2.2.2.2.2.2.2.2
        refine ⟨te1, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm2; fperm hm2, ?_⟩
        exact ws3a_posTail_ver hDec hProps hngGe (hNgExtra ngC taC) (fun h => absurd h (hw0 hwz))
          hSav2 hSufC hRdy2 (hwz ▸ hPre2')
      · rw [ite_eq_right hwz]
        obtain ⟨_, hVer1, wE, hwL1⟩ := hwNe hwz
        obtain ⟨wEa, hwLa, hEqva⟩ := hwNea hwz
        have hwEqv : curE.eqv wE = true := by
          have hEq := v2Obs_liveHeapInv_expr_det hLh1a hLh1' hwLa hwL1; rwa [← hEq]
        have hwLc : wE.structLooseBVarRange = 0 := (v2Obs_eqv_bvarRange hwEqv).symm.trans hcurLc
        have hwPi : v2ObsPiSpineInert lkenvTmp wE = true := v2Obs_eqv_piSpineInert hwEqv hcurPi
        have hwNl : v2ObsExprNoLet wE = true := v2Obs_exprNoLet_of_eqv hwEqv hcurNl
        have hwL2 : LiveExprIn H2' w wE := liveExprIn_mono_on hLe12' (heapClosed_reach H1' _)
          (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hwz, bagSingle, ↓reduceIte]
            omega)) hwL1
        have hIndNm2 : LiveNameIn H2' indName indNm :=
          liveNameIn_mono_on hLeC2 (heapClosed_reach HC _) hIndNmRC hIndNmC
        have hIndNmR2 : HeapReach H2' (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr ngPfx) rest)))) indName :=
          heapReach_mono_leOn_sub (heapClosed_reach HC _) hLeC2 (fun _ hq => TwoZoneReach.root hq)
            indName hIndNmRC
        have hPfx2 : LiveNameIn H2' ngPfx pfxNm :=
          liveNameIn_mono_on hLeC2 (heapClosed_reach HC _) (TwoZoneReach.root (by
            have hne := v2_pos_liveName_ne_zero hPfxC
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle, ↓reduceIte]
            omega)) hPfxC
        have hIc2 : LiveExprIn H2' indConst icE :=
          liveExprIn_mono_on hLeC2 (heapClosed_reach HC _) hIcRC hIcC
        have hIcR2 : HeapReach H2' (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr ngPfx) rest)))) indConst :=
          heapReach_mono_leOn_sub (heapClosed_reach HC _) hLeC2 (fun _ hq => TwoZoneReach.root hq)
            indConst hIcRC
        have hPar2 : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length), ∃ pe,
            LiveExprIn H2' (par[j]'hjl) pe ∧ HeapReach H2' (rcSupp (bagAdd ed.bag
              (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) (par[j]'hjl) :=
          fun j hj hjl => let ⟨pe, hL, hR⟩ := hParC j hj hjl
            ⟨pe, liveExprIn_mono_on hLeC2 (heapClosed_reach HC _) hR hL,
              heapReach_mono_leOn_sub (heapClosed_reach HC _) hLeC2
                (fun _ hq => TwoZoneReach.root hq) _ hR⟩
        have hm2 := hPre2'.2.2.2.2.2.2.2.2.2.2.2
        refine ⟨pool, _, by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm2; fperm hm2,
          ⟨indName, _, by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm2; fperm hm2, ?_⟩⟩
        let R2all := bagAdd td1'.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lhC)
          (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr ngPfx) rest)))))
        have hIndR2a : HeapReach H2' (rcSupp R2all) indName :=
          heapReach_mono_roots (fun q hq => by simp only [R2all, rcSupp, bagAdd] at hq ⊢; omega)
            hIndNmR2
        have hwR2a : HeapReach H2' (rcSupp R2all) w := TwoZoneReach.root (by
          simp only [R2all, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hwz, bagSingle, ↓reduceIte]
          omega)
        refine v2Obs_call1_of_has hHasOccS ⟨H2', ext1', R2all, indNm, wE, _,
          hPre2'.2.2.2.2.2.2.2.2.1, hPre2'.2.2.2.2.2.2.2.2.2.2.1, hIndNm2, hIndR2a, hwL2, hwR2a,
          hm2, fun ho m3 _ hm3 => ?_⟩
        dsimp only
        have hPre3 : v2IndTcPre st rt pool envRaw stRaw lhC lnC te1 H2' ext1' ed td1' lctxC
            (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr ngPfx) rest)))
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngC nindices par taC F) m3 :=
          ⟨hPre2'.1, hPre2'.2.1, hPre2'.2.2.1, hPre2'.2.2.2.1, hPre2'.2.2.2.2.1, hPre2'.2.2.2.2.2.1,
           hPre2'.2.2.2.2.2.2.1, hPre2'.2.2.2.2.2.2.2.1, hPre2'.2.2.2.2.2.2.2.2.1,
           hPre2'.2.2.2.2.2.2.2.2.2.1, hPre2'.2.2.2.2.2.2.2.2.2.2.1, hm3⟩
        by_cases hho2 : ho = 2#32
        · rw [ite_eq_left hho2]
          exact ws3a_posTail_ver hDec hProps hngGe (hNgExtra ngC taC)
            (fun h => absurd h (by decide)) hSav2 hSufC hRdy2 hPre3
        · rw [ite_eq_right hho2]
          by_cases hho0 : ho = 0#32
          · rw [ite_eq_left hho0]
            exact ws3a_posTail_ver hDec hProps hngGe (hNgExtra ngC taC) (fun _ => hVer1)
              hSav2 hSufC hRdy2 hPre3
          · rw [ite_eq_right hho0]
            have hLh3 : LkLiveHeapInv rt H2' m3 :=
              lkTwoZoneExt_to_liveHeapInv (by fperm hm3) hPre3.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
            obtain ⟨tag, hTagSpec, hTagIff⟩ := v2Obs_ctor_tag_of_liveExpr hLh3 hwL2
            refine v2Call1_mono (v2Obs_call1_of_has (k := fun t mx => t = tag ∧ mx = m3) hTag
              hTagSpec) fun t mx ⟨htEq, hmx⟩ => ?_
            cases htEq; cases hmx
            by_cases htg7 : tag = 7#32
            · rw [ite_eq_left htg7]
              obtain ⟨unE, dE, bE, biE, rfl⟩ := hTagIff.mp htg7
              have hwL2' := hwL2; obtain ⟨_, dP, bP, hcW, _, hdL2, hbL2⟩ := hwL2
              have ⟨eD, _, _, hGetD⟩ := v2_ctor_obj_cell64 (rt := rt) hcW (k := 1) (by simp)
                (by simp)
              have ⟨eB, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcW (k := 2) (by simp) (by simp)
              refine ⟨pool, _, by
                  unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm3; fperm hm3,
                ⟨indName, _, by
                  unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm3; fperm hm3, ?_⟩⟩
              refine v2Call1_mono (v2Obs_call1_of_has (k := fun d mx => d = dP ∧ mx = m3) hGet
                (hGetD (by decide) m3 hLh3 _ _ ⟨rfl, rfl⟩)) fun d mx ⟨hdEq, hmx⟩ => ?_
              cases hdEq; cases hmx
              refine v2Obs_call1_of_has hHasOccS ⟨H2', ext1', R2all, indNm, dE, _,
                hPre3.2.2.2.2.2.2.2.2.1, hPre3.2.2.2.2.2.2.2.2.2.2.1, hIndNm2, hIndR2a, hdL2,
                TwoZoneReach.step hwR2a eD, hm3, fun dho m4 _ hm4 => ?_⟩
              dsimp only
              have hPre4 : v2IndTcPre st rt pool envRaw stRaw lhC lnC te1 H2' ext1' ed td1' lctxC
                  (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr lh)
                    (bagAdd (v2BagOfOptPtr ngPfx) rest)))
                  (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngC nindices par taC F)
                  m4 :=
                ⟨hPre3.1, hPre3.2.1, hPre3.2.2.1, hPre3.2.2.2.1, hPre3.2.2.2.2.1, hPre3.2.2.2.2.2.1,
                 hPre3.2.2.2.2.2.2.1, hPre3.2.2.2.2.2.2.2.1, hPre3.2.2.2.2.2.2.2.2.1,
                 hPre3.2.2.2.2.2.2.2.2.2.1, hPre3.2.2.2.2.2.2.2.2.2.2.1, hm4⟩
              by_cases hdho2 : dho = 2#32
              · rw [ite_eq_left hdho2]
                exact ws3a_posTail_ver hDec hProps hngGe (hNgExtra ngC taC)
                  (fun h => absurd h (by decide)) hSav2 hSufC hRdy2 hPre4
              · rw [ite_eq_right hdho2]
                by_cases hdho0 : dho ≠ 0#32
                · rw [ite_eq_left hdho0]
                  exact ws3a_posTail_ver hDec hProps hngGe (hNgExtra ngC taC)
                    (fun h => absurd h (by decide)) hSav2 hSufC hRdy2 hPre4
                · rw [ite_eq_right hdho0]
                  refine ws3a_posLoop_mkLoc_step hMkLocE hProps hst192 (by omega) hwz hPfx2 hwL2'
                    hSlot2 hCd2 hFr2 hNd2 hRdy2 hPre4
                    fun loc lh3 ln3 ng3 H3' lctx3 m5 hLe23T hng3 hSlot3 hCd3 hFr3 hNd3 hRdy3
                      hLoc0Eq hLocF hPre5 => ?_
                  have hSav3 : LiveLctxChainMemSafe H3' lctxSav lh := by
                    cases hSav2 with
                    | nil => exact .nil
                    | cons hnin hc hent htl =>
                      exact liveLctxChainMemSafe_mono_on hLe23T (heapClosed_reach H2' _)
                        (TwoZoneReach.root (by
                          simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle,
                            ↓reduceIte]; omega)) (.cons hnin hc hent htl)
                  have hng3Ge : ngIdx.toNat ≤ ng3.toNat := by
                    rcases hng3 with rfl | rfl
                    · exact hngGe
                    · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]; omega
                  by_cases hloc0 : loc = 0#64
                  · rw [ite_eq_left hloc0]
                    have hPre5' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr w)
                      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
                      (fun q => by rw [hloc0]; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte,
                        bagEmpty]; omega) hPre5
                    exact ws3a_posTail_ver hDec hProps hng3Ge (hNgExtra ng3 taC)
                      (fun h => absurd h (by decide)) hSav3 ((hLoc0Eq hloc0) ▸ hSufC) hRdy3 hPre5'
                  · rw [ite_eq_right hloc0]
                    obtain ⟨_, hLocL3, hPush3⟩ := hLocF hloc0
                    have hSuf3 : ∃ extL, lctx3 = extL ++ lctxSav := by
                      obtain ⟨eL, heL⟩ := hSufC; exact ⟨lh3 :: eL, by rw [hPush3, heL]; rfl⟩
                    have hLh5 : LkLiveHeapInv rt H3' m5 :=
                      lkTwoZoneExt_to_liveHeapInv (by fperm hPre5.2.2.2.2.2.2.2.2.2.2.2)
                        hPre5.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
                    have hcW3 := lkTwoZoneCtor_monoOn hLe23T.to_lkHeapMonoOn hwR2a hcW
                    have ⟨eB3, _, _, hGetB3⟩ := v2_ctor_obj_cell64 (rt := rt) hcW3 (k := 2)
                      (by simp) (by simp)
                    refine v2Call1_mono (v2Obs_call1_of_has (k := fun b mx => b = bP ∧ mx = m5)
                      hGet (hGetB3 (by decide) m5 hLh5 _ _ ⟨rfl, rfl⟩)) fun b mx ⟨hbEq, hmx⟩ => ?_
                    cases hbEq; cases hmx
                    have hbL3 : LiveExprIn H3' bP bE :=
                      liveExprIn_mono_on hLe23T (heapClosed_reach H2' _)
                        (TwoZoneReach.step hwR2a eB) hbL2
                    have hwR5 : HeapReach H3' (rcSupp (bagAdd td1'.bag (bagAdd ed.bag
                        (bagAdd (v2BagOfOptPtr lh3) (bagAdd (v2BagOfOptPtr loc)
                          (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr lh)
                            (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))) w := TwoZoneReach.root (by
                      simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hwz, bagSingle,
                        ↓reduceIte]; omega)
                    have hLocR5 : HeapReach H3' (rcSupp (bagAdd td1'.bag (bagAdd ed.bag
                        (bagAdd (v2BagOfOptPtr lh3) (bagAdd (v2BagOfOptPtr loc)
                          (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr lh)
                            (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))) loc := TwoZoneReach.root (by
                      simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hloc0, bagSingle,
                        ↓reduceIte]; omega)
                    refine ⟨_, v2Obs_p5_inst1_step hInst hPre5 hbL3 (TwoZoneReach.step hwR5 eB3)
                      hLocL3 hLocR5 fun nxt H4' m6 hLe34 hNxtL4 hPre6 => ?_, fun _ _ h => h⟩
                    have hPre6Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr loc)
                      (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr nxt)
                        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))
                      (fun q => by simp only [bagAdd]; omega) hPre6
                    refine ⟨_, v2_pos_dec_extra_step hDec hloc0 hPre6Sw
                      fun _ H5' m7 hLe45 hPre7 => ?_, fun _ _ h => h⟩
                    refine ⟨_, v2_pos_dec_extra_step hDec hwz hPre7
                      fun _ H6' m8 hLe56 hPre8 => ?_, fun _ _ h => h⟩
                    have hLe36T : LkHeapLeOn (HeapReach H3' (rcSupp (bagAdd td1'.bag
                        (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh3) (bagAdd (v2BagOfOptPtr lh)
                          (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) H3' H6' :=
                      ws3a_leOn_trans (ws3a_leOn_trans hLe34 hLe45
                        (fun q => by simp only [bagAdd]; omega)
                        (fun q => by simp only [bagAdd]; omega)) hLe56
                        (fun _ => Nat.le_refl _) (fun q => by simp only [bagAdd]; omega)
                    have hLe26 := ws3a_leOn_trans hLe23T hLe36T
                      (R3 := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
                        (bagAdd (v2BagOfOptPtr ngPfx) rest)))
                      (fun q => by simp only [bagAdd]; omega)
                      (fun q => by simp only [bagAdd]; omega)
                    have hWf6' := hPre8.2.2.2.2.2.2.2.2.1.1.1
                    have hLh3R : lh3 ≠ 1#64 → HeapReach H3' (rcSupp (bagAdd td1'.bag
                        (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh3) (bagAdd (v2BagOfOptPtr lh)
                          (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) lh3 := fun hne =>
                      heapReach_mono_roots
                        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                        (ws3a_lctx_lh_reach hPre5.2.2.2.2.2.2.2.1 hne)
                    have hSlot6 := v2Obs_envSlotsMatch_mono (R := bagAdd td1'.bag
                      (bagAdd (v2BagOfOptPtr lh3) (bagAdd (v2BagOfOptPtr lh)
                        (bagAdd (v2BagOfOptPtr ngPfx) rest)))) hPre5.2.2.2.1 hWf6'
                      (hLe36T.anti fun _ => heapReach_mono_roots fun q hq => by
                        simp only [rcSupp, bagAdd] at hq ⊢; omega) hSlot3
                    have hCd6 := v2Obs_lctxAllCdecl_mono hLe36T hPre5.2.2.2.2.2.2.2.1 hLh3R hCd3
                    have hFr6 := v2ObsLctxFreshAt_mono hLe36T hWf6' hPre5.2.2.2.2.2.2.2.1 hLh3R
                      (Nat.le_refl _) hFr3
                    have hNd6 := v2ObsLctxNoDup_mono hLe36T hWf6' hPre5.2.2.2.2.2.2.2.1 hLh3R hNd3
                    have hSav6 : LiveLctxChainMemSafe H6' lctxSav lh := by
                      cases hSav3 with
                      | nil => exact .nil
                      | cons hnin hc hent htl =>
                        exact liveLctxChainMemSafe_mono_on hLe36T (heapClosed_reach H3' _)
                          (TwoZoneReach.root (by
                            simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle,
                              ↓reduceIte]; omega)) (.cons hnin hc hent htl)
                    have hRdy6 := v2ObsWire_s3CacheReady_mono hProps hPre5.2.2.2.2.1
                      hPre5.2.2.2.2.2.2.2.1 hWf6' (Nat.le_refl _) hLe36T hRdy3
                    by_cases hnxt0 : nxt = 0#64
                    · rw [ite_eq_left hnxt0]
                      exact ws3a_posTail_ver hDec hProps hng3Ge (hNgExtra ng3 taC)
                        (fun h => absurd h (by decide)) hSav6 hSuf3 hRdy6 (hnxt0 ▸ hPre8)
                    · rw [ite_eq_right hnxt0]
                      have hLe46 := ws3a_leOn_trans hLe45 hLe56 (R3 := v2BagOfOptPtr nxt)
                        (fun q => by simp only [bagAdd]; omega)
                        (fun q => by simp only [bagAdd]; omega)
                      have hNxtL6 := liveExprIn_mono_on hLe46 (heapClosed_reach H4' _)
                        (TwoZoneReach.root (by
                          simp only [rcSupp, v2BagOfOptPtr, ite_eq_right hnxt0, bagSingle,
                            ↓reduceIte]; omega)) (hNxtL4 hnxt0)
                      have hst1 : (steps + 1#64).toNat = steps.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      have hng3B : ng3.toNat + k ≤ 0xFFFFFFFF := by
                        rcases hng3 with rfl | rfl
                        · omega
                        · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)]; omega
                      have hBdBv : bE.structLooseBVarRange ≤ 1 := by
                        simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hwLc; omega
                      exact ih nxt (steps + 1#64) lh3 ln3 ng3 te1 taC lctx3 H6' ext1' td1' _ m8
                        (by omega) (by omega) hng3Ge hng3B htaC (fun _ => hVer1) hnxt0 hNxtL6
                        (Nat.le_zero.mp (lc_of_open_fvar (off := 0) hBdBv))
                        (v2Obs_piSpineInert_inst1_fvar (.num pfxNm ngC.toNat) 0 hwPi)
                        (v2Obs_exprNoLet_inst1_fvar (.num pfxNm ngC.toNat) bE 0
                          (Bool.and_eq_true _ _ ▸ hwNl).2)
                        hSlot6 hCd6 hFr6 hNd6 hSav6 hSuf3 hRdy6
                        (liveNameIn_mono_on hLe26 (heapClosed_reach H2' _) (TwoZoneReach.root (by
                          have hne := v2_pos_liveName_ne_zero hPfx2
                          simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle,
                            ↓reduceIte]; omega)) hPfx2)
                        (liveNameIn_mono_on hLe26 (heapClosed_reach H2' _) hIndNmR2 hIndNm2)
                        (heapReach_mono_leOn_sub (heapClosed_reach H2' _) hLe26
                          (fun _ hq => TwoZoneReach.root hq) indName hIndNmR2)
                        (liveExprIn_mono_on hLe26 (heapClosed_reach H2' _) hIcR2 hIc2)
                        (heapReach_mono_leOn_sub (heapClosed_reach H2' _) hLe26
                          (fun _ hq => TwoZoneReach.root hq) indConst hIcR2)
                        (fun j hj hjl => let ⟨pe, hL, hR⟩ := hPar2 j hj hjl
                          ⟨pe, liveExprIn_mono_on hLe26 (heapClosed_reach H2' _) hR hL,
                            heapReach_mono_leOn_sub (heapClosed_reach H2' _) hLe26
                              (fun _ hq => TwoZoneReach.root hq) _ hR⟩) hPre8
            · rw [ite_eq_right htg7]
              exact ws3a_posLoop_valApp_ver hDec hValAppS hProps hnpLe hniLe hparL htaC hngGe
                hVer1 hSav2 hSufC hRdy2 hwL2 hIndNm2 hIndNmR2 hIc2 hIcR2 hwR2a hPar2 hNgExtra hPre3
    · rw [ite_eq_right hlt]
      exact ws3a_posTail_ver hDec hProps hngGe (hNgExtra ngC taC)
        (fun _ => hV (by simp [BitVec.ult] at hlt; omega)) hSavC hSufC hRdyC hPreC

/-- Compiled `lk_v2_ind_check_positivity` on `sfV2IndCanonPreEnv` upgraded with BOTH
`prc = 0#32 → td'.envVer = lkTcEnvVerTag envRaw envData.ver` AND `v2ObsWireS3CacheReady` (`c2`/`c3`
WHNF + all-5-cache `c0`..`c4` `.letE`-freedom + `tdCicOk`)! -/
theorem v2ObsWire_checkPositivity_ver_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx nindices dom : BitVec 64}
    {tmpErr : BitVec 32} {par ta lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {lkenvTmp : LkEnv} {pfxNm indNm : LkName} {icE domE : LkExpr}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hProps : v2ObsWireS3TdOkProps rt pool tdCicOk)
    (hPosPre : v2IndPosPre st rt pool envRaw stRaw lh ln tmpErr nparams indName indConst ngPfx
      ngIdx nindices par ta H ext ed td lctxN rest pfxNm indNm icE F m)
    (hDomL : LiveExprIn H dom domE)
    (hDomR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))) dom)
    (hDomLc : domE.structLooseBVarRange = 0)
    (hDomPi : v2ObsPiSpineInert lkenvTmp domE = true)
    (hDomNl : v2ObsExprNoLet domE = true)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenvTmp) (hCd : v2ObsLctxAllCdecl H lctxN)
    (hFr : v2ObsLctxFreshAt pfxNm ngIdx H lctxN) (hNd : v2ObsLctxNoDup H lctxN)
    (hRdy : v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H envRaw ed lctxN td) :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_check_positivity" [i64, i64] i32 (st, dom, ())
      (fun prc m' => ∃ te' ng' ta' H' ext' td',
        v2IndPosPost st rt pool envRaw stRaw lh ln te' nparams indName indConst ngPfx ngIdx ng'
          nindices par ta' H H' ext ext' ed td' lctxN rest F m' ∧
        ngIdx.toNat ≤ ng'.toNat ∧
        (prc = 0#32 → td'.envVer = lkTcEnvVerTag envRaw ed.ver) ∧
        v2ObsWireS3CacheReady tdCicOk pfxNm ng' H' envRaw ed lctxN td') m := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hConj : v2ObsEnvConj Γc :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  have hSafeAll := v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128
  have hSoundAll := v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro
  have hL12 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hPosSafe := hSafeAll.2.2.2.2.2.2.2.2.2.2.1
  have hPosSpec := hSoundAll.2.2.2.2.1
  have hInc := hL12.1.2.2.2.2.2.1
  have h1 : v2Call1 Γc "lk_v2_ind_check_positivity" [i64, i64] i32 (st, dom, ())
      (fun prc m' => ∃ te' ng' ta' H' ext' td',
        v2IndPosPost st rt pool envRaw stRaw lh ln te' nparams indName indConst ngPfx ngIdx ng'
          nindices par ta' H H' ext ext' ed td' lctxN rest F m') m :=
    v2Obs_call1_of_has hPosSafe ⟨envRaw, stRaw, lh, ln, tmpErr, nparams, indName, indConst, ngPfx,
      ngIdx, nindices, par, ta, H, ext, ed, td, lctxN, rest, pfxNm, indNm, icE, domE, F, hPosPre,
      hDomL, hDomR, fun _ te' ng' ta' H' ext' td' m' hp => ⟨te', ng', ta', H', ext', td', hp⟩⟩
  have h2 : v2Call1 Γc "lk_v2_ind_check_positivity" [i64, i64] i32 (st, dom, ())
      (fun prc m' =>
        (∃ ngOut Rng, ngIdx.toNat ≤ ngOut.toNat ∧ (cell64 (st + 200#64) ngOut ⋆ Rng) m' ∧
          ws3aPosRdyEnd tdCicOk rt pool envRaw stRaw lh ed lctxN pfxNm ngOut m') ∧
        (prc = 0#32 → ∃ Rv,
          (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed.ver) ⋆ Rv) m')) m := by
    refine ⟨_, hPosSpec (st, dom, ()) m _ _ ?_, fun _ _ h => h⟩
    obtain ⟨hst192, hngB, hnpLe, hniLe, hparL, htaL, hPfx, hIndNm, hIndNmR, hIc, hIcR, hPar0,
      hPre⟩ := hPosPre
    have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
    have hLhInfo := v2_pos_lctx_live_info hPre.2.2.2.2.2.2.2.1
    have hDomNe : dom ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hDomL).1
    have hm0Ln : (cell64 (st + 176#64) ln ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
         ed.mem (H, ext) envRaw ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
         cell (t := i32) (st + 164#64) tmpErr ⋆ cell64 (st + 168#64) lh ⋆
         cell64 (st + 184#64) pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
         v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta F)) m := by
      unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm0
      rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
        show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
        show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm0
      fperm hm0
    dsimp only [v2IndCheckPositivitySpec]
    refine ⟨rt, _, by fperm hm0Ln, ⟨lh, _, by fperm hm0Ln, ⟨ln, _, hm0Ln, ?_⟩⟩⟩
    dsimp only
    refine ⟨_, v2_pos_inc_step hInc hLhInfo.1 hPre hLhInfo.2.1
      (Or.inr (Or.inr (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLhInfo.1]
        simp only [bagSingle, ↓reduceIte]; omega))))
      fun m1 hLe01 hPre1 => ?_, fun _ _ h => h⟩
    let H1 := H.incAtN lh 1
    have hDomL1 : LiveExprIn H1 dom domE := liveExprIn_mono_on hLe01 (heapClosed_reach H _) hDomR
      hDomL
    have hDomR1 : HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) dom :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01 (fun _ hq => TwoZoneReach.root hq)
          dom hDomR)
    refine ⟨_, v2_pos_inc_step hInc hDomNe hPre1 (liveExprIn_liveObjAtH hDomL1)
      (Or.inr (Or.inr hDomR1)) fun m2 hLe12 hPre2 => ?_, fun _ _ h => h⟩
    let H2 := H1.incAtN dom 1
    let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
    have hIncLe : ∀ (Hx : LkHeapMap) (px : BitVec 64), Hx ⊆_heap Hx.incAtN px 1 := by
      intro Hx px q o _ hq; unfold LkHeapMap.incAtN
      cases hpx : Hx px with
      | none => exact ⟨o, hq, rfl, rfl, rfl, rfl⟩
      | some op =>
        by_cases hqp : q = px
        · subst hqp; rw [hq] at hpx; cases hpx
          have hf : (lkIncRcN o.hdr 1).tag = o.hdr.tag ∧
              (lkIncRcN o.hdr 1).other = o.hdr.other ∧
              (lkIncRcN o.hdr 1).csSz = o.hdr.csSz := by
            unfold lkIncRcN; split
            · exact ⟨rfl, rfl, rfl⟩
            · split
              · split <;> exact ⟨rfl, rfl, rfl⟩
              · split
                · exact ⟨rfl, rfl, rfl⟩
                · split <;> exact ⟨rfl, rfl, rfl⟩
          exact ⟨{ hdr := lkIncRcN o.hdr 1, cap := o.cap, pay := o.pay },
            by simp [LkHeapMap.insert], rfl, hf.1, hf.2.1, hf.2.2⟩
        · exact ⟨o, by unfold LkHeapMap.insert; simp [hqp, hq], rfl, rfl, rfl, rfl⟩
    have hLe02T : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag Rkeep)))) H H2 :=
      (LkHeapLe.trans (hIncLe H lh) (hIncLe H1 dom)).to_on.anti fun _ _ => trivial
    have hLe02 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag Rkeep))) H H2 :=
      hLe02T.anti fun _ => heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢
                                                               omega
    have hWf2 := hPre2.2.2.2.2.2.2.2.2.1.1.1
    have hLhR : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag Rkeep)) lh := fun hne =>
      heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (ws3a_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 hne)
    exact ⟨256, ws3a_posLoop_ver (lkenvTmp := lkenvTmp) deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM
      hSemA hProps hst192 hnpLe hniLe hparL 256 dom 0#64 lh ln ngIdx tmpErr ta lctxN H2 ext td
      domE m2 (by decide) (by decide) (Nat.le_refl _) hngB htaL (fun h => by simp at h) hDomNe
      (liveExprIn_mono_on hLe02 (heapClosed_reach H _) hDomR hDomL) hDomLc hDomPi hDomNl
      (v2Obs_envSlotsMatch_mono (R := Rkeep) hPre.2.2.2.1 hWf2 hLe02 hSlot)
      (v2Obs_lctxAllCdecl_mono hLe02 hPre.2.2.2.2.2.2.2.1 hLhR hCd)
      (v2ObsLctxFreshAt_mono hLe02 hWf2 hPre.2.2.2.2.2.2.2.1 hLhR (Nat.le_refl _) hFr)
      (v2ObsLctxNoDup_mono hLe02 hWf2 hPre.2.2.2.2.2.2.2.1 hLhR hNd)
      hPre2.2.2.2.2.2.2.2.1 ⟨[], rfl⟩
      (v2ObsWire_s3CacheReady_mono hProps hPre.2.2.2.2.1 hPre.2.2.2.2.2.2.2.1 hWf2 (Nat.le_refl _)
        hLe02T hRdy)
      (liveNameIn_mono_on hLe02 (heapClosed_reach H _) (TwoZoneReach.root (by
        have hne := v2_pos_liveName_ne_zero hPfx
        simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
        simp only [bagSingle, ↓reduceIte]; omega)) hPfx)
      (liveNameIn_mono_on hLe02 (heapClosed_reach H _) hIndNmR hIndNm)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02
        (fun _ hq => TwoZoneReach.root hq) indName hIndNmR)
      (liveExprIn_mono_on hLe02 (heapClosed_reach H _) hIcR hIc)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02
        (fun _ hq => TwoZoneReach.root hq) indConst hIcR)
      (fun j hj hjl => let ⟨pe, hL, hR⟩ := hPar0 j hj hjl
        ⟨pe, liveExprIn_mono_on hLe02 (heapClosed_reach H _) hR hL,
          heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02
            (fun _ hq => TwoZoneReach.root hq) _ hR⟩)
      hPre2⟩
  refine v2Call1_mono (v2Obs_call1_conj hConj h1 h2) fun prc m' ⟨⟨te', ng', ta', H', ext', td',
      hP⟩, ⟨⟨ngOut, Rng, hNgGe, hRng, hREnd⟩, hV⟩⟩ => ?_
  have hNgM : ∃ Rn, (cell64 (st + 200#64) ng' ⋆ Rn) m' :=
    ⟨_, by have hm' := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2
           unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem sfNameGenMem at hm'
           rw [BitVec.add_assoc st 192#64 8#64,
             show (192#64 : BitVec 64) + 8#64 = 200#64 by decide] at hm'
           fperm hm'⟩
  obtain ⟨_, hNgM⟩ := hNgM
  have hEq : ng' = ngOut :=
    Option.some.inj ((loadVal_cell64 hNgM).symm.trans (loadVal_cell64 hRng))
  subst hEq
  refine ⟨te', ng', ta', H', ext', td', hP, hNgGe, fun h0 => ?_, ?_⟩
  · obtain ⟨Rv, hRv⟩ := hV h0
    have hTdM : ∃ Rt, (cell64 (stRaw + 208#64) td'.envVer ⋆ Rt) m' :=
      ⟨_, by have hm' := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2
             unfold v2IndTcSliceMem LkDecodeTcStateData.mem at hm'; fperm hm'⟩
    obtain ⟨_, hTdM⟩ := hTdM
    exact Option.some.inj ((loadVal_cell64 hTdM).symm.trans (loadVal_cell64 hRv))
  · obtain ⟨He, exte, tde, R1e, R2e, hLhE, hEnvE, hTcE, hLcE, hEdE, hTdE, hRdyE⟩ := hREnd
    have hm' := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hLh' := lkTwoZoneExt_to_liveHeapInv (by fperm hm')
      hP.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    exact v2ObsWire_mem_s3CacheReady_transfer hProps hLhE hLh' hEnvE hP.2.2.2.2.2.2.1 hTcE
      hP.2.2.2.2.2.2.2.1 hLcE hP.2.2.2.2.2.2.2.2.2.2.1 hEdE
      (by unfold v2IndTcSliceMem at hm'; fperm hm') hTdE
      (by unfold v2IndTcSliceMem at hm'; fperm hm') hRdyE

end

#assert_std3 v2ObsWire_isPosField_of_wfCastB
#assert_std3 v2ObsWire_ctorFieldsClean_setConst_ax
#assert_std3 v2ObsWire_envNoLet_setConst_ax
#assert_std3 ws3a_lctx_get_type_noLet_step
#assert_std3 v2ObsWire_array64_dom_eq
#assert_std3 ws3PosGuard
#assert_std3 ws3MkLocGuard
#assert_std3 ws3_posEnv
#assert_std3 v2ObsWire_canon_has_level_norm_zero
#assert_std3 v2ObsWire_canon_has_level_is_geq_le
#assert_std3 v2ObsWire_posEnv_stage3Callees
#assert_std3 v2ObsWire_checkPositivity_ver_of_canon

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireStage3a
