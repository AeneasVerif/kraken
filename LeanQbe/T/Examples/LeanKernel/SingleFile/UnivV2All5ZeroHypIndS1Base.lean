/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypIndHdr
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage1Loop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireTcVer
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFullyClosedTcEasy
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseStages
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundL1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlue
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 All-5 Zero-Hyp Inductive Fusion — Shard 2c1: Stage-1 State, Helpers, Finish, & Tail
  (`SingleFile/UnivV2All5ZeroHypIndS1Base`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2All5ZeroHypSt1`**: Stage-1 post-state bundling `V2IndObsSt1` + exact `envRaw`/`nparams`
   loads + `v2ObsEnvSlotsMatch` + `v2ObsEnvMetaMatch` + `v2ObsLctxAllCdecl` +
   `td1.envVer = lkTcEnvVerTag envRaw ed1.ver` (**ZERO** `tdPfxNm ≠ lkKernelFreshName`!).
2. **`zs1_tail_walk`, `zs1_open_whnf_step`** (plus private helper `zs1_finish_all`):
   modular Stage-1 tail & open+WHNF steppers using `v2Obs_ensureSortEasy_of_canon` and
   `v2ObsWire_tcEnsureSort_ver_of_canon` (taking WHNF / `mkLocal` specs as parameters).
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
    throwError "SingleFile.UnivV2All5ZeroHypIndS1Base leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypIndS1Base

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsData Core.ProofsTwoZone Core.ProofsCoreAlgName
open Core.ProofsCoreAlgLevel Core.ProofsCoreAlgLevel2 Core.Cert Core.FullCert
open Env.Spec Env.ProofsUpstreamBase Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open TypeChecker.EngineWpState
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn liveLevelsIn_mono_on)
open UnivTcDefEqStructWpBase (vLCtxFreshFVar)
open UnivTcTotalTermBase (LiveLctxChainMemSafe LiveLctxEntryMemSafe liveLctxChainMemSafe_mono_on)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivMpzBoundLeEnv (sfMpzBoundLe_lift_asm)
open UnivV2Layer1bGlue (sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1)
open UnivTcBudgetStepSoundL1 (sfTcReachL1Fns)
open UnivTcCicRuntimeWp (lkUnivRtCoreSpecsTable lkUnivRtCoreEnv lkUnivRtCoreExtraSpecs)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSoundTop UnivV2SimpleIndExtractTop
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeTcAdapters
open UnivV2SimpleIndSafeChecks1 UnivV2SimpleIndSafeTop
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage1Loop
open UnivV2IndObsStage13SemProps (v2Obs_okInd1)
open UnivV2IndObsCalleesCloseSafe
open UnivV2IndObsFullyClosedTcEasy (v2Obs_ensureSortEasy_of_canon)
open UnivV2IndObsFieldBridgeBase (v2ObsEnvSlotsMatch v2Obs_envSlotsMatch_mono
  v2ObsLctxAllCdecl v2Obs_lctxAllCdecl_mono v2Obs_lctxAllCdecl_push)
open UnivV2IndObsWireBase (v2ObsEnvMetaMatch v2ObsWire_mem_envSlotsMatch_transfer
  v2ObsWire_mem_envMeta_eq v2ObsWire_mem_envData_eq v2ObsWire_mem_lctxAllCdecl_transfer
  v2ObsWire_mem_tdEnvVer_eq)
open UnivV2IndObsWireTcVer (v2ObsWire_tcEnsureSort_ver_of_canon)
open UnivV2All5ZeroHypDom UnivV2All5ZeroHypIndSpec UnivV2All5ZeroHypIndHdr
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Public Stage-1 Post-State & Helpers -/

public section

/-- Stage-1 post-state invariant immediately after `lk_v2_ind_check_type` returns `0#32`
(ZERO `tdPfxNm ≠ lkKernelFreshName`!): bundles `V2IndObsSt1`, exact `envRaw`/`nparams` cell
loads, `v2ObsEnvSlotsMatch`, `v2ObsEnvMetaMatch`, `v2ObsLctxAllCdecl`, and
`td1.envVer = lkTcEnvVerTag envRaw ed1.ver`. -/
@[expose] def v2All5ZeroHypSt1 (env : Spec.VEnv) (lkenv : LkEnv)
    (rt pool envRaw st : BitVec 64) (lps : List LkName) (lkIt : LkInductiveType)
    (params indices : List VExpr) (resLvl : VLevel) (m1 : Mem 64) : Prop :=
  V2IndObsSt1 env lkenv rt pool st lps lkIt params indices resLvl (v2Obs_okInd1 lps) m1 ∧
  loadVal m1 i64 (st + 16#64) = some envRaw ∧
  loadVal m1 i64 (st + 48#64) = some (BitVec.ofNat 64 params.length) ∧
  (∀ stRaw lh H1 ext1 ed1 (td1 : LkDecodeTcStateData) lctxN1 R_c R_e R_t,
    (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 168#64) lh ⋆
     cell64 (st + 4912#64) stRaw ⋆ R_c) m1 →
    LkLiveHeapInv rt H1 m1 → sfSafeEnvInv (H1, ext1) envRaw ed1 →
    LiveLctxChainMemSafe H1 lctxN1 lh →
    (ed1.mem (H1, ext1) envRaw ⋆ R_e) m1 →
    (td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ R_t) m1 →
    v2ObsEnvSlotsMatch H1 ed1 lkenv ∧ v2ObsEnvMetaMatch ed1 lkenv ∧
    v2ObsLctxAllCdecl H1 lctxN1 ∧ td1.envVer = lkTcEnvVerTag envRaw ed1.ver)

theorem zs1_l1_to_canon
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
  have h0 := hHas xs m Q X hs
  have hBoth : nm ∈ lkSfRtLiveMod.fns.map Fn.name ∧
      sfCanonΓL1 lkSfRtLiveMod ro nm as bs xs m Q (fun _ _ _ _ => False) := by
    unfold sfCanonΓL1 at h0 ⊢; generalize lkSfRtLiveMod.fns = fns at h0 ⊢
    have h1 := foldFnEnv_xFree ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) fns
      nm as bs xs m Q X (fun _ _ _ _ => False) h0
    have hDom : EnvDomSub (foldFnEnv ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) fns)
        (fns.map Fn.name) := by
      simpa only [List.append_nil] using
        envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := fns) envDomSub_bot
    exact ⟨hDom nm as bs xs m Q _ h1, h1⟩
  exact sfV2IndPreEnv_l1l2_le_canon deps api hL2Sub ro hL1Le hB128 _ _ _ xs m Q X
    (sfV2IndL1L2Base_le_preEnv ro sfBotCodeSpec _ _ _ xs m Q X (Or.inl hBoth))

private theorem zs1_canon_has_level_is_never_zero
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_level_is_never_zero" lkLevelIsNeverZeroSpec :=
  zs1_l1_to_canon deps api hL2Sub ro hL1Le hB128 (by
    have hSig : (sfTcReachL1Fns.map Fn.sig).contains
        ("lk_level_is_never_zero", [i64, i64], [i32]) = true := by t_kernel_rfl
    have hndU : (lkUnivRtCoreSpecsTable.map SpecEntry.name).Nodup := by
      have h1 : (lkCoreFullCertSpecs.map SpecEntry.name).Nodup := lkCoreFullCertSpecs_nodup
      have h2 : (lkUnivRtCoreExtraSpecs.map SpecEntry.name).Nodup := by
        change (["lk_nat_size_in_bytes", "lk_nat_to_u64_sat"] : List Sym).Nodup; decide
      rw [lkUnivRtCoreSpecsTable, List.map_append]
      refine List.nodup_append.mpr ⟨h1, h2, fun a ha b hb hab => ?_⟩
      have hb' : b = "lk_nat_size_in_bytes" ∨ b = "lk_nat_to_u64_sat" := by
        simpa [lkUnivRtCoreExtraSpecs] using hb
      rcases hb' with rfl | rfl <;> exact absurd (hab ▸ ha) (by decide)
    have hSp : ∀ {Γ : Env} {l1 l2 : List SpecEntry},
        Γ.Sat (l1 ++ l2) → Γ.Sat l1 ∧ Γ.Sat l2 := fun {Γ l1 l2} h =>
      ⟨fun e he => h e (List.mem_append_left l2 he),
       fun e he => h e (List.mem_append_right l1 he)⟩
    have hsatUniv : lkUnivRtCoreEnv.Sat lkUnivRtCoreSpecsTable := Env.Sat.ofTable_self hndU
    obtain ⟨hsatFull, _⟩ := hSp hsatUniv; obtain ⟨hF0, _⟩ := hSp hsatFull
    obtain ⟨hF1, _⟩ := hSp hF0; obtain ⟨hF2, _⟩ := hSp hF1
    obtain ⟨hsatCore, _⟩ := hSp hF2; obtain ⟨_, hsatStr⟩ := hSp hsatCore
    have hIn : (⟨"lk_level_is_never_zero", [i64, i64], [i32], lkLevelIsNeverZeroSpec, false⟩ :
        SpecEntry) ∈ Core.Cert.lkCoreStrUpdatersSpecs := by
      dsimp only [Core.Cert.lkCoreStrUpdatersSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
    have hCoreHas : lkUnivRtCoreEnv.Has "lk_level_is_never_zero" lkLevelIsNeverZeroSpec :=
      Env.Sat.has_of_noExit_false hsatStr hIn rfl
    intro xs m Q X hs
    obtain ⟨f, hf, hEq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hSig)
    cases f with
    | mk fn fa fr fb =>
      dsimp only [Fn.sig] at hEq
      rcases Prod.mk.inj hEq with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1 (Ψ := sfBotCodeSpec) ro
        (fun _ _ _ _ _ _ _ _ _ h => h.elim) hf
        (sfMpzBoundLe_lift_asm (Ψ := sfBotCodeSpec)
          (fun xs' m' Q' X' hs' =>
            Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hCoreHas xs' m' Q' X' hs'))))))
          xs m Q X hs))

theorem zs1_lctx_lhR {H : LkHeapMap} {lctxN : List (BitVec 64)} {lh : BitVec 64}
    {R : Bag} (hLctx : LiveLctxChainMemSafe H lctxN lh)
    (hSub : ∀ q, rcSupp (v2BagOfOptPtr lh) q → rcSupp R q) :
    lh ≠ 1#64 → HeapReach H (rcSupp R) lh := fun hne => by
  cases hLctx with
  | nil => exact absurd rfl hne
  | cons _ hc _ _ =>
    exact TwoZoneReach.root (hSub lh (by
      simp only [rcSupp, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
      simp only [bagSingle, ↓reduceIte]; omega))

theorem zs1_lctx_mono {H H' : LkHeapMap} {R : Bag} {lctxN : List (BitVec 64)} {lh : BitVec 64}
    (hLe : LkHeapLeOn (HeapReach H (rcSupp R)) H H')
    (hSub : ∀ q, rcSupp (v2BagOfOptPtr lh) q → rcSupp R q)
    (hLctx : LiveLctxChainMemSafe H lctxN lh) :
    LiveLctxChainMemSafe H' lctxN lh := by
  cases hLctx with
  | nil => exact .nil
  | cons hnin hc he htl =>
    exact liveLctxChainMemSafe_mono_on hLe (heapClosed_reach H _) (TwoZoneReach.root (hSub _ (by
      simp only [rcSupp, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle, ↓reduceIte]; omega)))
      (.cons hnin hc he htl)

theorem zs1_lctxAllCdecl_of_mkLocalFor {H H1 : LkHeapMap} {R : BitVec 64 → Prop}
    {lh lh1 : BitVec 64} {lctxN : List (BitVec 64)} {fid : LkName} {domE : LkExpr}
    (hLe : LkHeapLeOn (HeapReach H R) H H1)
    (hLc : LiveLctxChainMemSafe H lctxN lh) (hLhR : lh ≠ 1#64 → HeapReach H R lh)
    (hCd : v2ObsLctxAllCdecl H lctxN)
    (hTy : v2ObsLctxFvarTy H1 (lh1 :: lctxN) fid domE)
    (hFresh : ∀ fid' ty', v2ObsLctxFvarTy H lctxN fid' ty' → fid' ≠ fid)
    (hWf1 : LkHeapWf H1) :
    v2ObsLctxAllCdecl H1 (lh1 :: lctxN) := by
  have hCdTail : v2ObsLctxAllCdecl H1 lctxN := v2Obs_lctxAllCdecl_mono hLe hLc hLhR hCd
  obtain ⟨p, dp, np, ip, fp, up, tp, idx, un, bi, hpMem, hcP, hcD, hIdx, hFp, hUp, hTp⟩ := hTy
  rcases List.mem_cons.mp hpMem with rfl | hInTail
  · exact v2Obs_lctxAllCdecl_push ⟨dp, np, _, hcP, ip, fp, up, tp, _, hcD⟩ hCdTail
  · obtain ⟨dp0, np0, sc0, hcP0, ip0, fp0, up0, tp0, scD0, hcD0⟩ := hCd p hInTail
    have hEx : ∃ fid0 ty0, v2ObsLctxFvarTy H lctxN fid0 ty0 ∧ fid0 = fid := by
      have hpR : HeapReach H R p := by
        have go : ∀ {ns : List (BitVec 64)} {cur : BitVec 64},
            LiveLctxChainMemSafe H ns cur → (cur ≠ 1#64 → HeapReach H R cur) →
            p ∈ ns → HeapReach H R p := by
          intro ns cur hChain; induction hChain with
          | nil => intro _ hm; cases hm
          | @cons c _ _ _ _ _ hc0 _ htl ih =>
            intro hR0 hm
            have hne1 : c ≠ 1#64 := fun h => by
              have hs := hc0.2.1; rw [h] at hs; exact absurd hs (by decide)
            have hr0 := hR0 hne1
            rcases List.mem_cons.mp hm with rfl | htlM
            · exact hr0
            · have ⟨eNp, _, _, _⟩ :=
                v2_ctor_obj_cell64 (rt := 0#64) hc0 (k := 1) (by simp) (by simp)
              exact ih (fun _ => TwoZoneReach.step hr0 eNp) htlM
        exact go hLc hLhR hInTail
      have hDetC : ∀ {q tg1 tg2 os1 os2 sc1 sc2}, HeapReach H R q →
          LkTwoZoneCtor H LkPersistMap.empty q tg1 os1 sc1 →
          LkTwoZoneCtor H1 LkPersistMap.empty q tg2 os2 sc2 → os1 = os2 := by
        intro q tg1 tg2 os1 os2 sc1 sc2 hqR h1 h2
        rcases h1 with ⟨_, _, ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hpe, _⟩⟩
        · rcases h2 with ⟨_, _, ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hpe, _⟩⟩
          · obtain ⟨o1', ho1', hpay', _, _, _⟩ := hLe q o1 hqR ho1
            rw [ho1'] at ho2; cases ho2
            have he := hp1.symm.trans (hpay'.symm.trans hp2); injection he
          · cases hpe
        · cases hpe
      have hosP := hDetC hpR hcP0 hcP
      injection hosP with hdpEq _; subst hdpEq
      have ⟨eDp, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hcP0 (k := 0) (by simp) (by simp)
      have hDpR := TwoZoneReach.step hpR eDp
      have hosD := hDetC hDpR hcD0 hcD
      injection hosD with hiEq h1; injection h1 with hfEq h2
      injection h2 with huEq h3; injection h3 with htEq _
      subst hiEq hfEq huEq htEq
      have hEnt0 : ∃ dpX npX fid0,
          LkTwoZoneCtor H LkPersistMap.empty p 0 [dpX, npX] (scalarToBytes i64 fid0.hash) ∧
          LiveLctxEntryMemSafe H dpX fid0 := by
        have go : ∀ {ns : List (BitVec 64)} {cur : BitVec 64},
            LiveLctxChainMemSafe H ns cur → p ∈ ns →
            ∃ dpX npX fid0, LkTwoZoneCtor H LkPersistMap.empty p 0 [dpX, npX]
              (scalarToBytes i64 fid0.hash) ∧ LiveLctxEntryMemSafe H dpX fid0 := by
          intro ns cur hChain; induction hChain with
          | nil => intro hm; cases hm
          | cons _ hc0 he0 htl ih =>
            intro hm; rcases List.mem_cons.mp hm with rfl | htlM
            · exact ⟨_, _, _, hc0, he0⟩
            · exact ih htlM
        exact go hLc hInTail
      obtain ⟨dpX, npX, fid0, hcPX, hEntX⟩ := hEnt0
      have hosX : [dp0, np0] = [dpX, npX] := by
        rcases hcP0 with ⟨_, _, ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hpe, _⟩⟩
        · rcases hcPX with ⟨_, _, ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hpe, _⟩⟩
          · rw [ho1] at ho2; cases ho2; have := hp1.symm.trans hp2; injection this
          · cases hpe
        · cases hpe
      injection hosX with hdpX _; subst hdpX
      rcases hEntX with ⟨ipX, fpX, upX, tpX, idx0, un0, ty0, bi0, hcDX, hIdx0, hFp0, hUp0, hTp0⟩ |
          ⟨_, _, _, _, _, _, _, _, _, hcDX, _, _, _, _, _⟩
      · have hosDX : [ip0, fp0, up0, tp0] = [ipX, fpX, upX, tpX] := by
          rcases hcD0 with ⟨_, _, ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hpe, _⟩⟩
          · rcases hcDX with ⟨_, _, ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hpe, _⟩⟩
            · rw [ho1] at ho2; cases ho2; have := hp1.symm.trans hp2; injection this
            · cases hpe
          · cases hpe
        injection hosDX with _ hfX; injection hfX with hfX' _; subst hfX'
        have ⟨eFp, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hcD0 (k := 1) (by simp) (by simp)
        have hFp0_1 : LiveNameIn H1 fp0 fid0 :=
          liveNameIn_mono_on hLe (heapClosed_reach H _) (TwoZoneReach.step hDpR eFp) hFp0
        exact ⟨fid0, ty0, ⟨p, dp0, npX, ipX, fp0, upX, tpX, idx0, un0, bi0, hInTail, hcPX, hcDX,
          hIdx0, hFp0, hUp0, hTp0⟩, liveNameIn_func hWf1 hFp0_1 hFp⟩
      · rcases hcD0 with ⟨_, _, ⟨o1, ho1, ht1, _, _⟩ | ⟨_, hpe, _⟩⟩
        · rcases hcDX with ⟨_, _, ⟨o2, ho2, ht2, _, _⟩ | ⟨_, hpe, _⟩⟩
          · rw [ho1] at ho2; cases ho2; omega
          · cases hpe
        · cases hpe
    obtain ⟨fid0, ty0, hTy0, rfl⟩ := hEx
    exact absurd rfl (hFresh fid0 ty0 hTy0)

theorem zs1_lift_keep {H H' : LkHeapMap}
    {lparams indType indName origTy ctors ngPfx : BitVec 64} {rest : Bag}
    {lps : List LkName} {lkIt : LkInductiveType} {pfxNm : LkName}
    (hLe : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H H')
    (hLps : LiveLpsIn H lparams lps)
    (hIndT : LkInductiveType.Realizes H LkPersistMap.empty lkIt indType)
    (hIndNm : LiveNameIn H indName lkIt.name) (hOrig : LiveExprIn H origTy lkIt.type)
    (hCtors : LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
      lkIt.ctors ctors)
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hRk : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) lparams ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indType ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indName ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) origTy ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) ctors) :
    LiveLpsIn H' lparams lps ∧
    LkInductiveType.Realizes H' LkPersistMap.empty lkIt indType ∧
    LiveNameIn H' indName lkIt.name ∧ LiveExprIn H' origTy lkIt.type ∧
    LkListRealizes H' LkPersistMap.empty (LkConstructor.Realizes H' LkPersistMap.empty)
      lkIt.ctors ctors ∧
    LiveNameIn H' ngPfx pfxNm ∧
    (HeapReach H' (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) lparams ∧
     HeapReach H' (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indType ∧
     HeapReach H' (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indName ∧
     HeapReach H' (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) origTy ∧
     HeapReach H' (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) ctors) := by
  have hPfxNe : ngPfx ≠ 0#64 := v2_pos_liveName_ne_zero hPfx
  exact ⟨liveLpsIn_mono_on hLe (heapClosed_reach H _) hRk.1 hLps,
    v2Obs_indType_realizes_monoOn_s1 hLe (heapClosed_reach H _) hRk.2.1 hIndT,
    liveNameIn_mono_on hLe (heapClosed_reach H _) hRk.2.2.1 hIndNm,
    liveExprIn_mono_on hLe (heapClosed_reach H _) hRk.2.2.2.1 hOrig,
    v2Obs_listRealizes_monoOn_s1 (P := fun H => LkConstructor.Realizes H LkPersistMap.empty)
      hLe (heapClosed_reach H _)
      (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLe (heapClosed_reach H _) hq)
      hRk.2.2.2.2 hCtors,
    liveNameIn_mono_on hLe (heapClosed_reach H _) (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hPfxNe]
      simp only [bagSingle, ↓reduceIte]; omega)) hPfx,
    ⟨heapReach_mono_leOn_sub (heapClosed_reach H _) hLe (fun _ hq => TwoZoneReach.root hq)
       lparams hRk.1,
     heapReach_mono_leOn_sub (heapClosed_reach H _) hLe (fun _ hq => TwoZoneReach.root hq)
       indType hRk.2.1,
     heapReach_mono_leOn_sub (heapClosed_reach H _) hLe (fun _ hq => TwoZoneReach.root hq)
       indName hRk.2.2.1,
     heapReach_mono_leOn_sub (heapClosed_reach H _) hLe (fun _ hq => TwoZoneReach.root hq)
       origTy hRk.2.2.2.1,
     heapReach_mono_leOn_sub (heapClosed_reach H _) hLe (fun _ hq => TwoZoneReach.root hq)
       ctors hRk.2.2.2.2⟩⟩

theorem zs1_tr_sort_inv {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {Δ : VLCtx}
    {u0 : LkLevel} {remV : List VExpr} {resLvl : VLevel}
    (h : TrExprS env lkenv lps Δ (.sort u0) (VExpr.foralls remV (.sort resLvl))) :
    remV = [] ∧ lkLevelToVLevel lps u0 = some resLvl := by
  cases remV with
  | nil => cases h with | sort hl => exact ⟨rfl, hl⟩
  | cons _ _ => cases h

theorem zs1_tr_forall_inv {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {un : LkName} {dom bd : LkExpr} {bi : LkBinderInfo}
    {remV : List VExpr} {resLvl : VLevel}
    (h : TrExprS env lkenv lps Δ (.forallE un dom bd bi) (VExpr.foralls remV (.sort resLvl))) :
    ∃ A restV, remV = A :: restV ∧ TrExprS env lkenv lps Δ dom A ∧
      TrExprS env lkenv lps (Δ.pushLam none A) bd (VExpr.foralls restV (.sort resLvl)) := by
  cases remV with
  | nil => cases h
  | cons A restV =>
    cases h with | forallE hd hb => exact ⟨A, restV, rfl, hd, hb⟩

theorem zs1_vLCtxFresh_of_fids {Δ : VLCtx} {fids : List LkName} {vs : List VExpr}
    {fid : LkName} (hΔ : Δ = ⟨(fids.zip vs).reverse.map fun p => (some p.1, .vlam p.2)⟩)
    (hNotIn : fid ∉ fids) : vLCtxFreshFVar Δ fid := by
  rw [hΔ]; unfold vLCtxFreshFVar; dsimp only
  intro entry hmem
  obtain ⟨⟨f0, v0⟩, hzp, rfl⟩ := List.mem_map.mp hmem
  have h1 : f0 ∈ fids := (List.of_mem_zip (List.mem_reverse.mp hzp)).1
  intro he; injection he with hf; exact hNotIn (hf ▸ h1)

theorem zs1_lookupFVar_zip {fids : List LkName} {vs : List VExpr}
    (hLen : fids.length = vs.length) (hNd : fids.Nodup) (k : Nat) (hk : k < fids.length) :
    (⟨(fids.zip vs).reverse.map fun p => (some p.1, .vlam p.2)⟩ : VLCtx).lookupFVar
      (fids[k]'hk) = some (.bvar (fids.length - 1 - k)) := by
  have go : ∀ (xs : List (LkName × VExpr)), (xs.map Prod.fst).Nodup →
      ∀ (j : Nat) (hj : j < xs.length),
        vLCtxLookupFVar (xs.map fun p => (some p.1, .vlam p.2)) (xs[j]'hj).1 =
          some (.bvar j) := by
    intro xs; induction xs with
    | nil => intro _ _ hj; simp at hj
    | cons a as ih =>
      intro hnd j hj
      rw [List.map_cons, List.nodup_cons] at hnd
      cases j with
      | zero => simp [vLCtxLookupFVar]
      | succ j' =>
        have hj' : j' < as.length := Nat.lt_of_succ_lt_succ hj
        have hne : (a.1 == (as[j']'hj').1) = false := by
          rw [beq_eq_false_iff_ne]; intro he
          exact hnd.1 (he ▸ List.mem_map.mpr ⟨as[j']'hj', List.getElem_mem hj', rfl⟩)
        simp only [List.map_cons, List.getElem_cons_succ, vLCtxLookupFVar, hne,
          Bool.false_eq_true, ↓reduceIte, ih hnd.2 j' hj', Option.map_some, VExpr.liftN,
          Nat.zero_le]
  let xs := (fids.zip vs).reverse
  have hLenZ : xs.length = fids.length := by simp [xs, hLen]
  have hFst : xs.map Prod.fst = fids.reverse := by
    simp only [xs, List.map_reverse, List.map_fst_zip (Nat.le_of_eq hLen)]
  have hNdX : (xs.map Prod.fst).Nodup := by
    rw [hFst]
    have hRevNd : ∀ {l : List LkName}, l.Nodup → l.reverse.Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a tl ih =>
        intro h; rw [List.nodup_cons] at h; rw [List.reverse_cons]
        exact List.nodup_append.mpr ⟨ih h.2, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
          fun x hx y hy hxy => by
            subst hxy; rw [List.mem_singleton.mp hy] at hx
            exact h.1 (List.mem_reverse.mp hx)⟩
    exact hRevNd hNd
  have hj : fids.length - 1 - k < xs.length := by omega
  have hAt : (xs[fids.length - 1 - k]'hj).1 = fids[k]'hk := by
    have h1 : (xs.map Prod.fst)[fids.length - 1 - k]'(by rw [List.length_map]; exact hj) =
        (xs[fids.length - 1 - k]'hj).1 := List.getElem_map _
    rw [← h1]; simp only [hFst, List.getElem_reverse]
    congr 1; omega
  unfold VLCtx.lookupFVar; dsimp only
  rw [← hAt]; exact go xs hNdX (fids.length - 1 - k) hj

/-! ## 2. Stage-1 Finish (`zs1_finish_all`), Tail (`zs1_tail_walk`), & Open+WHNF Step -/

private theorem zs1_finish_all {Γc : Env} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx ngIdx :
      BitVec 64}
    {lhF lnF lvls rnm rlP nidx : BitVec 64}
    {nz isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 te2 : BitVec 32}
    {par ta seen0 added0 idx0 min0 : List (BitVec 64)} {H H4 H10 : LkHeapMap} {ext2 : AllocMap}
    {envData : LkDecodeEnvData} {td2 : LkDecodeTcStateData} {lctxNSav : List (BitVec 64)}
    {pfxNm : LkName} {parFids : List LkName} {Δpar : VLCtx}
    {rest : Bag} {lps : List LkName} {lkIt : LkInductiveType}
    {u0 : LkLevel} {resLvl : VLevel} {params indices : List VExpr}
    {F : Mem 64 → Prop} {m m10 : Mem 64}
    (hInc : Γc.Has "lk_inc" lkIncSpec)
    (hMkConst : Γc.Has "lk_expr_mk_const" v2ExprMkConstSpec)
    (hLpsNd : lps.Nodup) (hPiSort : v2ObsIsPiSort lkIt.type = true)
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64)
    (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hncEq : nctors.toNat = lkIt.ctors.length)
    (hncLe : lkIt.ctors.length ≤ 64) (hniLe : nidx.toNat ≤ 16)
    (hparL : par.length = 16) (htaL : ta.length = 32)
    (hseenL : seen0.length = 64) (haddL : added0.length = 68)
    (hidxL : idx0.length = 16) (hminL : min0.length = 64)
    (hngLe : ngIdx.toNat + 5000000 ≤ 0xFFFFFFFF)
    (hHook : V2IndObsHookGuard env lkenv lps nparams.toNat lkIt)
    (hParLen : nparams.toNat = params.length) (hIdxLen : nidx.toNat = indices.length)
    (hParFidsLen : parFids.length = nparams.toNat)
    (hΔparCtx : Δpar.toVCtx = params.reverse)
    (hΔparLu : ∀ k (_hk : k < nparams.toNat) (hkf : k < parFids.length),
      Δpar.lookupFVar (parFids[k]'hkf) = some (.bvar (nparams.toNat - 1 - k)))
    (hΔparLam : ∀ entry ∈ Δpar.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False)
    (hResTr : lkLevelToVLevel lps u0 = some resLvl)
    (hNzSound : nz ≠ 0#32 → resLvl.IsNotZero)
    (hIndTr : TrExprS env lkenv lps .empty lkIt.type
      (VExpr.foralls (params ++ indices) (.sort resLvl)))
    (hSavLctx : LiveLctxChainMemSafe H lctxNSav lhF)
    (hParFvars : ∀ k (_hk : k < nparams.toNat) (hkl : k < par.length) (hkf : k < parFids.length),
      LiveExprIn H (par[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
      v2FvarInLctx H lctxNSav (parFids[k]'hkf))
    (hParLctx : V2IndObsParLctxOk env lkenv lps params H lctxNSav par)
    (hFreshAt : v2ObsLctxFreshAt pfxNm ngIdx H lctxNSav)
    (hLctxNd : v2ObsLctxNoDup H lctxNSav) (hCdSav : v2ObsLctxAllCdecl H lctxNSav)
    (hLps : LiveLpsIn H lparams lps)
    (hIndT : LkInductiveType.Realizes H LkPersistMap.empty lkIt indType)
    (hIndNm : LiveNameIn H indName lkIt.name) (hOrig : LiveExprIn H origTy lkIt.type)
    (hCtors : LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
      lkIt.ctors ctors)
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hRnm : LiveNameIn H rnm (LkName.str lkIt.name "rec".toUTF8.toList)) (hRnmNe : rnm ≠ 0#64)
    (hLvls : LiveLevelsIn H lvls (lps.map LkLevel.param)) (hLvlsNe : lvls ≠ 0#64)
    (hRlLive4 : LiveLevelIn H4 rlP u0) (hRlNe : rlP ≠ 0#64)
    (hRkeepReach : let Rk := bagAdd (v2BagOfOptPtr ngPfx) rest
      HeapReach H (rcSupp Rk) lparams ∧ HeapReach H (rcSupp Rk) indType ∧
      HeapReach H (rcSupp Rk) indName ∧ HeapReach H (rcSupp Rk) origTy ∧
      HeapReach H (rcSupp Rk) ctors)
    (hAlH : ∃ ext0 R0 F0, sfSafeEnvInv (H, ext0) envRaw envData ∧
      v2HeapInv H (bagAdd envData.bag R0) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext0 ⋆ envData.mem (H, ext0) envRaw ⋆ F0) m ∧
      V2IndObsEnvTableAligned m envData lkenv)
    (hSlotH : v2ObsEnvSlotsMatch H envData lkenv) (hMetaH : v2ObsEnvMetaMatch envData lkenv)
    (hVer10 : td2.envVer = lkTcEnvVerTag envRaw envData.ver)
    (hLe010 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF)
        (bagAdd (v2BagOfArrPrefix nparams.toNat par)
          (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
            (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))) H H10)
    (hLe410 : LkHeapLeOn (HeapReach H4 (rcSupp (bagAdd (v2BagOfOptPtr rlP)
        (bagAdd (v2BagOfArrPrefix nparams.toNat par)
          (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
            (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) H4 H10)
    (hPre10 : v2IndTcPre st rt pool envRaw stRaw lhF lnF te2 H10 ext2 envData td2 lctxNSav
      (bagAdd (v2BagOfOptPtr rlP)
        (bagAdd (v2BagOfArrPrefix nparams.toNat par)
          (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
            (bagAdd (v2BagOfOptPtr ngPfx) rest)))))
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
        (v2CtExtraMem st lparams origTy lvls rlP rnm nz nparams
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
           cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
           cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
           cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
           cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F)))
      m10) :
    v2IndCheckTypeFinish Γc st rt nidx 0#32 (fun r m1 => r.1 = 0#32 →
      v2All5ZeroHypSt1 env lkenv rt pool envRaw st lps lkIt params indices resLvl m1) m10 := by
  let Rfin := bagAdd (v2BagOfOptPtr rlP) (bagAdd (v2BagOfArrPrefix nparams.toNat par)
    (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
  let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
    cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
    cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
    cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
    v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  let F11 (icV : BitVec 64) := v2IndPosExtraMem st pool nparams indName icV ngPfx ngIdx nidx par ta
    (v2CtExtraMem st lparams origTy lvls rlP rnm nz nparams Frest)
  obtain ⟨hrt, hctx, hlctx, hEnv10, hTc10, hAr10, hNg10, hLc10, hInv10, hSp10, _, hm10⟩ := hPre10
  have hIndNmNe : indName ≠ 0#64 := v2_pos_liveName_ne_zero hIndNm
  have hIndNm10 : LiveNameIn H10 indName lkIt.name :=
    liveNameIn_mono_on hLe010 (heapClosed_reach H _)
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        hRkeepReach.2.2.1) hIndNm
  have hIndNmR10 : HeapReach H10 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indName :=
    heapReach_mono_leOn_sub (heapClosed_reach H _)
      (hLe010.anti fun _ => heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢
                                                                omega)
      (fun _ hq => TwoZoneReach.root hq) indName hRkeepReach.2.2.1
  have hLvls10 : LiveLevelsIn H10 lvls (lps.map LkLevel.param) :=
    liveLevelsIn_mono_on hLe010 (heapClosed_reach H _) (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLvlsNe]
      simp only [bagSingle, ↓reduceIte]; omega)) hLvls
  let FniDom := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
    sfLocalCtxMem (st + 168#64) lhF lnF pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
    cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
    sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ array64 (st + 272#64) par ⋆
    array64 (st + 2096#64) ta ⋆ v2CtExtraMem st lparams origTy lvls rlP rnm nz nparams Frest
  have hSp11 : v2ExtFramedSplit ext2 0#64 stRaw envRaw envData td2
      (v2IndTcOuterMem st rt pool envRaw stRaw lhF lnF te2 (F11 0#64)) :=
    v2Obs_extSplit_dom_eq hSp10 fun q mx hmx hq =>
      v2Obs_cell64_dom_eq (st + 216#64) 0#64 nidx (F := FniDom) mx
        (by dsimp only [F11, FniDom] at hmx ⊢; unfold v2IndTcOuterMem v2IndPosExtraMem at hmx
            fperm hmx) fun mA hmA =>
        hq mA (by dsimp only [FniDom] at hmA; unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hmA)
  unfold v2IndCheckTypeFinish; rw [ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32))]
  refine ⟨0#64, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm10; fperm hm10,
    fun m11 hm11 => ?_⟩
  have hPre11 : v2IndTcPre st rt pool envRaw stRaw lhF lnF te2 H10 ext2 envData td2 lctxNSav
      Rfin (F11 0#64) m11 :=
    ⟨hrt, hctx, hlctx, hEnv10, hTc10, hAr10, hNg10, hLc10, hInv10, hSp11,
     fun q c hq mx hmx => v2ExtFramed_of_split (H := H10) (rt := rt) (pool := pool) hSp11 q c hq
       mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
     by dsimp only [F11]; unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm hm11⟩
  refine ⟨indName, _, by fperm hm11, ?_⟩
  refine ⟨_, v2_pos_inc_step hInc hIndNmNe hPre11 (v2_liveName_liveObj hIndNm10)
    (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
      simp only [Rfin, rcSupp, bagAdd] at hq ⊢; omega) hIndNmR10)))
    fun m12 hLe1112 hPre12 => ?_, fun _ _ h => h⟩
  let H12 := H10.incAtN indName 1
  have hLvlsR12 : HeapReach H12 (rcSupp (bagAdd td2.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lhF) (bagAdd (v2BagOfOptPtr indName) Rfin))))) lvls :=
    TwoZoneReach.root (by
      simp only [Rfin, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLvlsNe]
      simp only [bagSingle, ↓reduceIte]; omega)
  have hLvls12 : LiveLevelsIn H12 lvls (lps.map LkLevel.param) :=
    liveLevelsIn_mono_on hLe1112 (heapClosed_reach H10 _) (TwoZoneReach.root (by
      simp only [Rfin, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLvlsNe]
      simp only [bagSingle, ↓reduceIte]; omega)) hLvls10
  have hm12 := hPre12.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨lvls, _, by dsimp only [F11] at hm12
                      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm12
                      fperm hm12, ?_⟩
  refine ⟨_, v2_pos_inc_step hInc hLvlsNe hPre12 (v2_liveLevels_liveObj hLvls12).2
    (Or.inr (Or.inr hLvlsR12)) fun m13 hLe1213 hPre13 => ?_, fun _ _ h => h⟩
  let H13 := H12.incAtN lvls 1
  have hLe1013 : LkHeapLeOn (HeapReach H10 (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF)
      Rfin)))) H10 H13 :=
    LkHeapLeOn.trans (hLe1112.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (hLe1213.anti fun p hp => heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H10 _)
          (hLe1112.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (fun _ hq => TwoZoneReach.root hq) p hp))
  have hm13 := hPre13.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨indName, _, by dsimp only [F11] at hm13
                         unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm13
                         fperm hm13,
    ⟨lvls, _, by dsimp only [F11] at hm13
                 unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm13
                 fperm hm13, ?_⟩⟩
  have hIndNm13 : LiveNameIn H13 indName lkIt.name :=
    liveNameIn_mono_on hLe1013 (heapClosed_reach H10 _)
      (heapReach_mono_roots (fun q hq => by simp only [Rfin, rcSupp, bagAdd] at hq ⊢; omega)
        hIndNmR10) hIndNm10
  have hLvls13 : LiveLevelsIn H13 lvls (lps.map LkLevel.param) :=
    liveLevelsIn_mono_on hLe1013 (heapClosed_reach H10 _) (TwoZoneReach.root (by
      simp only [Rfin, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLvlsNe]
      simp only [bagSingle, ↓reduceIte]; omega)) hLvls10
  have hInv13 : v2HeapInv H13 (rcAdd1 (rcAdd1 (bagAdd td2.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lhF) Rfin))) indName) lvls) := by
    have hEq : rcAdd1 (rcAdd1 (bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF)
          Rfin))) indName) lvls =
        bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF) (bagAdd (v2BagOfOptPtr
          lvls) (bagAdd (v2BagOfOptPtr indName) Rfin)))) := by
      funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]
      rw [ite_eq_right hIndNmNe, ite_eq_right hLvlsNe]; simp only [bagSingle]
      by_cases h1 : q = indName <;> by_cases h2 : q = lvls <;> simp [h1, h2] <;> omega
    exact hEq ▸ hPre13.2.2.2.2.2.2.2.2.1
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun ic m14 => ic = 0#64 ∨ ∃ H14,
      LkHeapLeOn (HeapReach H13 (rcSupp (bagAdd td2.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lhF) Rfin))))) H13 H14 ∧
      v2HeapInv H14 (rcAdd1 (bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF) Rfin)))
        ic) ∧
      LiveExprIn H14 ic (.const lkIt.name (lps.map LkLevel.param)) ∧
      (LkTwoZoneExtInv rt H14 LkPersistMap.empty ext2 ⋆
       v2IndTcSliceMem st rt pool envRaw stRaw lhF lnF te2 H13 ext2 envData td2 (F11 0#64)) m14)
    hMkConst ⟨H13, ext2, bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF) Rfin)),
      lkIt.name, lps.map LkLevel.param, _, hInv13, hPre13.2.2.2.2.2.2.2.2.2.2.1, hIndNm13, hLvls13,
      (fun u hu => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
        unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide),
      hm13, fun ic H14 m14 hle hInv14 hicL hm14 => by
        by_cases hic0 : ic = 0#64
        · exact Or.inl hic0
        · rw [ite_eq_right hic0] at hInv14; exact Or.inr ⟨H14, hle, hInv14, hicL hic0, hm14⟩⟩)
    fun ic m14 hres => ?_
  by_cases hic0 : ic = 0#64
  · rw [ite_eq_left hic0]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hic0]
  rcases hres with h0 | ⟨H14, hLe1314, hInv14, hicL, hm14⟩
  · exact absurd h0 hic0
  refine ⟨0#64, _, by dsimp only [F11] at hm14
                      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm14
                      fperm hm14, fun m15 hm15 _ => ?_⟩
  have hLe1014 : LkHeapLeOn (HeapReach H10 (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF)
      Rfin)))) H10 H14 :=
    LkHeapLeOn.trans hLe1013 (hLe1314.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H10 _) hLe1013
        (fun _ hq => TwoZoneReach.root hq) p hp))
  have hLe014 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF)
      (bagAdd (v2BagOfArrPrefix nparams.toNat par) (bagAdd (v2BagOfOptPtr rnm)
        (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))) H H14 :=
    LkHeapLeOn.trans hLe010 (hLe1014.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rfin, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe010
        (fun _ hq => TwoZoneReach.root hq) p hp))
  have hLe414 : LkHeapLeOn (HeapReach H4 (rcSupp (bagAdd (v2BagOfOptPtr rlP)
      (bagAdd (v2BagOfArrPrefix nparams.toNat par) (bagAdd (v2BagOfOptPtr rnm)
        (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) H4 H14 :=
    LkHeapLeOn.trans hLe410 (hLe1014.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rfin, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H4 _) hLe410
        (fun _ hq => TwoZoneReach.root hq) p hp))
  let Rown14 := bagAdd (v2CtOwnedBag par nparams rnm rlP ic lvls ngPfx) rest
  have hInv14' : v2HeapInv H14 (bagAdd td2.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lhF) Rown14))) := by
    have hEq : bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF) Rown14)) =
        rcAdd1 (bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF) Rfin))) ic := by
      funext q; simp only [Rown14, Rfin, v2CtOwnedBag, rcAdd1, bagAdd, v2BagOfOptPtr]
      rw [ite_eq_right hic0]; simp only [bagSingle]
      by_cases hq : q = ic <;> simp [hq] <;> omega
    exact hEq ▸ hInv14
  let FicDom := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
    sfLocalCtxMem (st + 168#64) lhF lnF pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
    cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) nidx ⋆
    array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
    v2CtExtraMem st lparams origTy lvls rlP rnm nz nparams Frest
  have hSp15 : v2ExtFramedSplit ext2 0#64 stRaw envRaw envData td2
      (v2IndTcOuterMem st rt pool envRaw stRaw lhF lnF te2 (F11 ic)) :=
    v2Obs_extSplit_dom_eq hSp11 fun q mx hmx hq =>
      v2Obs_cell64_dom_eq (st + 104#64) 0#64 ic (F := FicDom) mx
        (by dsimp only [F11, FicDom] at hmx ⊢; unfold v2IndTcOuterMem v2IndPosExtraMem at hmx
            fperm hmx) fun mA hmA =>
        hq mA (by dsimp only [F11, FicDom] at hmA ⊢; unfold v2IndTcOuterMem v2IndPosExtraMem
                  fperm hmA)
  have hPre15 : v2IndTcPre st rt pool envRaw stRaw lhF lnF te2 H14 ext2 envData td2 lctxNSav
      Rown14 (F11 ic) m15 := by
    have hP14 := v2Obs_tcPre_of_heapStep_s1 (H := H13) (H' := H14) hPre13
      (hLe1314.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega) hInv14' hm14
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, _, _, _⟩ := hP14
    have hm15' : (LkTwoZoneExtInv rt H14 LkPersistMap.empty ext2 ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw lhF lnF te2 H14 ext2 envData td2 (F11 ic)) m15 := by
      have h1 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H13) (HB := H14))
        (by fperm hm15 : (envData.mem (H13, ext2) envRaw ⋆ _) m15)
      have h2 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H13) (HB := H14))
        (by fperm h1 : (td2.mem (H13, ext2) stRaw rt pool envRaw ⋆ _) m15)
      dsimp only [F11]; unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm h2
    exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, hSp15,
      fun q c hq mx hmx => v2ExtFramed_of_split (H := H14) (rt := rt) (pool := pool) hSp15 q c hq
        mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm15'⟩
  have hLe014Rk : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H H14 :=
    hLe014.anti fun _ => heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢
                                                             omega
  obtain ⟨hLps14, hIndT14, hIndNm14, hOrig14, hCtors14, hPfx14, hRk14⟩ :=
    zs1_lift_keep hLe014Rk hLps hIndT hIndNm hOrig hCtors hPfx hRkeepReach
  have hLiftRk : ∀ p, HeapReach H14 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) p →
      HeapReach H14 (rcSupp (bagAdd (v2BagOfOptPtr lhF) Rown14)) p := fun _ =>
    heapReach_mono_roots fun q hq => by simp only [Rown14, v2CtOwnedBag, rcSupp, bagAdd] at hq ⊢
                                        omega
  have hLhFR := zs1_lctx_lhR hSavLctx (R := bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF)
    (bagAdd (v2BagOfArrPrefix nparams.toNat par) (bagAdd (v2BagOfOptPtr rnm)
      (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))
    fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega
  have hAl15 : V2IndObsEnvTableAligned m15 envData lkenv := by
    obtain ⟨ext0, R0, F0, hEnvH, hInvH, hmH, hAlH'⟩ := hAlH
    have hInv14E : v2HeapInv H14 (bagAdd envData.bag (bagAdd td2.bag
        (bagAdd (v2BagOfOptPtr lhF) Rown14))) := by
      have hEq : bagAdd envData.bag (bagAdd td2.bag (bagAdd (v2BagOfOptPtr lhF) Rown14)) =
          bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF) Rown14)) := by
        funext q; simp only [bagAdd]; omega
      exact hEq ▸ hInv14'
    exact v2Obs_envTableAligned_of_leOn hEnvH
      (hLe014.anti fun _ => heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢
                                                                omega)
      hInvH hInv14E hmH
      (by have h := hPre15.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at h; fperm h) hAlH'
  have hWf14 : LkHeapWf H14 := hInv14'.1.1
  have hSt1 : V2IndObsSt1 env lkenv rt pool st lps lkIt params indices resLvl
      (v2Obs_okInd1 lps) m15 :=
    ⟨hLpsNd, hPiSort, envRaw, stRaw, lparams, nparams, indType, indName, origTy, ctors, nctors,
     ngPfx, ngIdx, lhF, lnF, ic, nidx, lvls, rlP, rnm, nz, isImp0, isK0, hasPrj0, hasEta0,
     hasLE0, isRec0, te2, par, ta, seen0, added0, idx0, min0, H14, ext2, envData, td2, lctxNSav,
     pfxNm, u0, parFids, Δpar, rest, F,
     hst192, hst2352, hst2480, hnpLe, hParLen, hncEq, hncLe, hIdxLen, hniLe, hparL, htaL,
     hseenL, haddL, hidxL, hminL, hngLe, hParFidsLen, hΔparCtx, hΔparLu, hΔparLam,
     hLps14, hLiftRk _ hRk14.1, hIndT14, hLiftRk _ hRk14.2.1, hIndNm14, hLiftRk _ hRk14.2.2.1,
     hOrig14, hLiftRk _ hRk14.2.2.2.1, hCtors14, hLiftRk _ hRk14.2.2.2.2, hPfx14,
     hRnmNe, liveNameIn_mono_on hLe014 (heapClosed_reach H _) (TwoZoneReach.root (by
       simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hRnmNe]
       simp only [bagSingle, ↓reduceIte]; omega)) hRnm,
     hLvlsNe, liveLevelsIn_mono_on hLe014 (heapClosed_reach H _) (TwoZoneReach.root (by
       simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLvlsNe]
       simp only [bagSingle, ↓reduceIte]; omega)) hLvls,
     hRlNe, liveLevelIn_mono_on hLe414 (heapClosed_reach H4 _) (TwoZoneReach.root (by
       simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hRlNe]
       simp only [bagSingle, ↓reduceIte]; omega)) hRlLive4,
     TwoZoneReach.root (by
       simp only [v2CtOwnedBag, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hRlNe]
       simp only [bagSingle, ↓reduceIte]; omega),
     hResTr, hic0, hicL,
     fun k hk hkl hkf =>
       let ⟨hFv, hIn⟩ := hParFvars k hk hkl hkf
       have hne : par[k]'hkl ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hFv).1
       ⟨liveExprIn_mono_on hLe014 (heapClosed_reach H _) (TwoZoneReach.root (by
          have hp := v2Obs_bagOfArrPrefix_pos hk hkl hne; simp only [rcSupp, bagAdd]; omega)) hFv,
        v2FvarInLctx_mono hLe014 hSavLctx hLhFR hIn⟩,
     v2Obs_parLctxOk_mono hLe014 hSavLctx hLhFR (fun k hk hkl =>
       have hne : par[k]'hkl ≠ 0#64 :=
         (v2Obs_liveExpr_ctor_s1 (hParFvars k (by omega) hkl (by omega)).1).1
       TwoZoneReach.root (by
         have hp := v2Obs_bagOfArrPrefix_pos (by omega : k < nparams.toNat) hkl hne
         simp only [rcSupp, bagAdd]; omega))
       hParLctx,
     v2ObsLctxFreshAt_mono hLe014 hWf14 hSavLctx hLhFR (Nat.le_refl _) hFreshAt,
     v2ObsLctxNoDup_mono hLe014 hWf14 hSavLctx hLhFR hLctxNd,
     hNzSound, hIndTr, hPre15, hAl15, hHook⟩
  have hLh14 : LkLiveHeapInv rt H14 m15 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm15) hInv14'.1.2.2.2.2.2.1
  have hSlot14 : v2ObsEnvSlotsMatch H14 envData lkenv := by
    obtain ⟨_, _, _, hEnvH, _, _, _⟩ := hAlH
    exact v2Obs_envSlotsMatch_mono hEnvH hWf14 hLe014 hSlotH
  have hCd14 : v2ObsLctxAllCdecl H14 lctxNSav :=
    v2Obs_lctxAllCdecl_mono hLe014 hSavLctx hLhFR hCdSav
  have hLc14 : LiveLctxChainMemSafe H14 lctxNSav lhF := hPre15.2.2.2.2.2.2.2.1
  have hNpBv : nparams = BitVec.ofNat 64 params.length := by
    apply BitVec.eq_of_toNat_eq; rw [hParLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hSt1, loadVal_cell64 (by fperm hm15), hNpBv ▸ loadVal_cell64 (by fperm hm15), ?_⟩
  intro stRaw1 lh1 H1 ext1 ed1 td1 lctxN1 R_c R_e R_t hCells hLh1 hEnv1 hLc1 hEd1 hTd1
  have hStRawEq : stRaw1 = stRaw := Option.some.inj
    ((loadVal_cell64 (by fperm hCells)).symm.trans
      (loadVal_cell64 (by unfold sfCtxMem at hm15; fperm hm15)))
  have hLhEq : lh1 = lhF := Option.some.inj
    ((loadVal_cell64 (by fperm hCells)).symm.trans
      (loadVal_cell64 (by unfold sfLocalCtxMem at hm15; fperm hm15)))
  subst hStRawEq; subst hLhEq
  have hPre15m := hPre15.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨_, hEd14Mem⟩ : ∃ R, (envData.mem (H14, ext2) envRaw ⋆ R) m15 :=
    ⟨_, by unfold v2IndTcSliceMem at hPre15m; fperm hPre15m⟩
  obtain ⟨_, hTd14Mem⟩ : ∃ R, (td2.mem (H14, ext2) stRaw1 rt pool envRaw ⋆ R) m15 :=
    ⟨_, by unfold v2IndTcSliceMem at hPre15m; fperm hPre15m⟩
  have hVerEq : ed1.ver = envData.ver :=
    (v2ObsWire_mem_envData_eq hEnv1 hPre15.2.2.2.1 hEd1 hEd14Mem).2.2.1
  have hTdVerEq : td1.envVer = td2.envVer := v2ObsWire_mem_tdEnvVer_eq hTd1 hTd14Mem
  have hMetaEq := v2ObsWire_mem_envMeta_eq hEnv1 hPre15.2.2.2.1 hEd1 hEd14Mem
  exact ⟨v2ObsWire_mem_envSlotsMatch_transfer hLh14 hLh1 hPre15.2.2.2.1 hEnv1 hEd14Mem hEd1 hSlot14,
    ⟨hMetaEq.1 ▸ hMetaH.1, hMetaEq.2 ▸ hMetaH.2⟩,
    (v2ObsWire_mem_lctxAllCdecl_transfer hLh14 hLh1 hLc14 hLc1 hCd14).2,
    by rw [hTdVerEq, hVer10, hVerEq]⟩

private theorem zs1_tail_restore_lctx {Γc : Env}
    {st rt pool envRaw stRaw lh ln sh sn rlP : BitVec 64} {hs te2 : BitVec 32}
    {H H4 H5 : LkHeapMap} {ext2 : AllocMap} {envData : LkDecodeEnvData} {td2 : LkDecodeTcStateData}
    {lctxN lctxNSav : List (BitVec 64)} {Rown : Bag} {F_ext : Mem 64 → Prop} {m9 : Mem 64}
    {k : BitVec 64 → BitVec 64 → LkHeapMap → Mem 64 → Prop}
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hSavLctx : LiveLctxChainMemSafe H lctxNSav (if hs ≠ 0#32 then sh else lh))
    (hLe04 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown))))) H H4)
    (hLe45 : LkHeapLeOn (HeapReach H4 (rcSupp (bagAdd td2.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr rlP)
        (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown))))))) H4 H5)
    (hPre9 : v2IndTcPre st rt pool envRaw stRaw lh ln te2 H5 ext2 envData td2 lctxN
      (bagAdd (v2BagOfOptPtr rlP)
        (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown)) F_ext m9)
    (hCont : ∀ (lhF lnF : BitVec 64) (H10 : LkHeapMap) (m10 : Mem 64),
      lhF = (if hs ≠ 0#32 then sh else lh) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF)
        Rown)))) H H10 →
      LkHeapLeOn (HeapReach H4 (rcSupp (bagAdd (v2BagOfOptPtr rlP) Rown))) H4 H10 →
      v2IndTcPre st rt pool envRaw stRaw lhF lnF te2 H10 ext2 envData td2 lctxNSav
        (bagAdd (v2BagOfOptPtr rlP) Rown) F_ext m10 →
      k lhF lnF H10 m10) :
    (if hs ≠ 0#32 then
      v2Rd64 (st + 168#64) (fun oldH => v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
        (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) fun _ m10 =>
          ∃ H10, k sh sn H10 m10))) m9
     else ∃ H10, k lh ln H10 m9) := by
  by_cases hhs : hs ≠ 0#32
  · rw [ite_eq_left hhs]
    have hm9 := hPre9.2.2.2.2.2.2.2.2.2.2.2
    let Frest9 := LkTwoZoneExtInv rt H5 LkPersistMap.empty ext2 ⋆
      td2.mem (H5, ext2) stRaw rt pool envRaw ⋆ envData.mem (H5, ext2) envRaw ⋆
      cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
      cell64 (st + 184#64) pool ⋆ sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      F_ext
    have hm9Sp : (cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆ Frest9) m9 := by
      dsimp only [Frest9]; unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm9
      rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
        show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
        show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm9; fperm hm9
    refine ⟨lh, cell64 (st + 176#64) ln ⋆ Frest9, by fperm hm9Sp,
      ⟨lh, cell64 (st + 176#64) ln ⋆ Frest9, by fperm hm9Sp, fun mA hmA =>
      ⟨ln, cell64 (st + 168#64) sh ⋆ Frest9, by fperm hmA, fun mB hmB => ?_⟩⟩⟩
    have hLe05 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr
        sh) Rown)))) H H5 :=
      LkHeapLeOn.trans (hLe04.anti fun _ => heapReach_mono_roots fun q hq => by
        rw [ite_eq_left hhs]; simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (hLe45.anti fun p hp => heapReach_mono_roots (fun q hq => by
          rw [ite_eq_left hhs]; simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _)
            (hLe04.anti fun _ => heapReach_mono_roots fun q hq => by
              rw [ite_eq_left hhs]; simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (fun _ hq => TwoZoneReach.root hq) p hp))
    have hSav5 : LiveLctxChainMemSafe H5 lctxNSav sh :=
      zs1_lctx_mono hLe05 (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (by rwa [ite_eq_left hhs] at hSavLctx)
    let FlcDom := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
      cell64 (st + 184#64) pool ⋆ sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F_ext
    have hPreB : v2IndTcPre st rt pool envRaw stRaw sh sn te2 H5 ext2 envData td2 lctxNSav
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr rlP) Rown)) F_ext mB := by
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, _, b9, hSp9, _, _⟩ := hPre9
      have hSpB : v2ExtFramedSplit ext2 0#64 stRaw envRaw envData td2
          (v2IndTcOuterMem st rt pool envRaw stRaw sh sn te2 F_ext) :=
        v2Obs_extSplit_dom_eq hSp9 fun q mx hmx hq =>
          v2Obs_cell64_dom_eq (st + 168#64) lh sh (F := cell64 (st + 176#64) sn ⋆ FlcDom) mx
            (by dsimp only [FlcDom]; unfold v2IndTcOuterMem sfLocalCtxMem at hmx
                rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                  show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                  show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hmx; fperm hmx)
            fun mX hmX =>
            v2Obs_cell64_dom_eq (st + 176#64) ln sn (F := cell64 (st + 168#64) lh ⋆ FlcDom) mX
              (by fperm hmX) fun mY hmY =>
              hq mY (by dsimp only [FlcDom] at hmY; unfold v2IndTcOuterMem sfLocalCtxMem
                        rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                          show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                          show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]; fperm hmY)
      have hInvB : v2HeapInv H5 (bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr rlP) Rown))))) := by
        rw [ite_eq_left hhs] at b9
        exact v2HeapInv_weaken (fun q => by simp only [bagAdd]; omega) b9
      exact ⟨b1, b2, b3, b4, b5, b6, b7, hSav5, hInvB, hSpB,
        fun q c hq mx hmx => v2ExtFramed_of_split (H := H5) (rt := rt) (pool := pool) hSpB q c hq
          mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
        by dsimp only [Frest9] at hmB; unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem
           rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
             show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
             show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]; fperm hmB⟩
    have hLhNe0 : lh ≠ 0#64 := by
      cases hPre9.2.2.2.2.2.2.2.1 with | nil => decide | cons _ hc _ _ => exact hc.1
    refine ⟨_, v2_pos_dec_extra_step hDec hLhNe0 hPreB fun _ H10 m10 hLe510 hPre10 => ?_,
      fun _ _ h => h⟩
    have hLe010 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr
        sh) Rown)))) H H10 :=
      LkHeapLeOn.trans hLe05 (hLe510.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe05
          (fun _ hq => TwoZoneReach.root hq) p hp))
    have hLe410 : LkHeapLeOn (HeapReach H4 (rcSupp (bagAdd (v2BagOfOptPtr rlP) Rown))) H4 H10 :=
      LkHeapLeOn.trans (hLe45.anti fun _ => heapReach_mono_roots fun q hq => by
        rw [ite_eq_left hhs]; simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (hLe510.anti fun p hp => heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H4 _)
            (hLe45.anti fun _ => heapReach_mono_roots fun q hq => by
              rw [ite_eq_left hhs]; simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (fun _ hq => TwoZoneReach.root hq) p hp))
    exact ⟨H10, hCont sh sn H10 m10 (by rw [ite_eq_left hhs]) hLe010 hLe410 hPre10⟩
  · rw [ite_eq_right hhs]
    have hLe05 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr
        lh) Rown)))) H H5 :=
      LkHeapLeOn.trans (hLe04.anti fun _ => heapReach_mono_roots fun q hq => by
        rw [ite_eq_right hhs]; simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (hLe45.anti fun p hp => heapReach_mono_roots (fun q hq => by
          rw [ite_eq_right hhs]; simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _)
            (hLe04.anti fun _ => heapReach_mono_roots fun q hq => by
              rw [ite_eq_right hhs]; simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (fun _ hq => TwoZoneReach.root hq) p hp))
    have hLe45' : LkHeapLeOn (HeapReach H4 (rcSupp (bagAdd (v2BagOfOptPtr rlP) Rown))) H4 H5 :=
      hLe45.anti fun _ => heapReach_mono_roots fun q hq => by
        rw [ite_eq_right hhs]; simp only [rcSupp, bagAdd] at hq ⊢; omega
    have hPre9' : v2IndTcPre st rt pool envRaw stRaw lh ln te2 H5 ext2 envData td2 lctxNSav
        (bagAdd (v2BagOfOptPtr rlP) Rown) F_ext m9 := by
      have hSav5 : LiveLctxChainMemSafe H5 lctxNSav lh :=
        zs1_lctx_mono hLe05 (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (by rwa [ite_eq_right hhs] at hSavLctx)
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, _, b9, hSp9, hFr9, hm9⟩ := hPre9
      rw [ite_eq_right hhs] at b9
      exact ⟨b1, b2, b3, b4, b5, b6, b7, hSav5, b9, hSp9, hFr9, hm9⟩
    exact ⟨H5, hCont lh ln H5 m9 (by rw [ite_eq_right hhs]) hLe05 hLe45' hPre9'⟩

theorem zs1_tail_walk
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
    {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx ngIdx :
      BitVec 64}
    {lh ln lvls rnm cur i nidx sh sn : BitVec 64}
    {hs isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 te : BitVec 32}
    {par ta seen0 added0 idx0 min0 : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN lctxNSav : List (BitVec 64)}
    {pfxNm : LkName} {parFids : List LkName} {Δpar : VLCtx}
    {rest : Bag} {lps : List LkName} {lkIt : LkInductiveType}
    {u0 : LkLevel} {resLvl : VLevel} {params indices : List VExpr}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hLpsNd : lps.Nodup) (hPiSort : v2ObsIsPiSort lkIt.type = true)
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64)
    (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hncEq : nctors.toNat = lkIt.ctors.length)
    (hncLe : lkIt.ctors.length ≤ 64) (hniLe : nidx.toNat ≤ 16)
    (hparL : par.length = 16) (htaL : ta.length = 32)
    (hseenL : seen0.length = 64) (haddL : added0.length = 68)
    (hidxL : idx0.length = 16) (hminL : min0.length = 64)
    (hngLe : ngIdx.toNat + 5000000 ≤ 0xFFFFFFFF)
    (hHook : V2IndObsHookGuard env lkenv lps nparams.toNat lkIt)
    (hIndTr : TrExprS env lkenv lps .empty lkIt.type
      (VExpr.foralls (params ++ indices) (.sort resLvl)))
    (hParLen : i.toNat = params.length) (hIdxLen : nidx.toNat = indices.length)
    (hParFidsLen : parFids.length = i.toNat)
    (hΔparCtx : Δpar.toVCtx = params.reverse)
    (hΔparLu : ∀ k (_hk : k < i.toNat) (hkf : k < parFids.length),
      Δpar.lookupFVar (parFids[k]'hkf) = some (.bvar (i.toNat - 1 - k)))
    (hΔparLam : ∀ entry ∈ Δpar.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False)
    (hCurLive : LiveExprIn H cur (.sort u0)) (hCurNe : cur ≠ 0#64)
    (hResTr : lkLevelToVLevel lps u0 = some resLvl)
    (hSavLctx : LiveLctxChainMemSafe H lctxNSav (if hs ≠ 0#32 then sh else lh))
    (hParFvars : ∀ k (_hk : k < i.toNat) (hkl : k < par.length) (hkf : k < parFids.length),
      LiveExprIn H (par[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
      v2FvarInLctx H lctxNSav (parFids[k]'hkf))
    (hParLctx : V2IndObsParLctxOk env lkenv lps params H lctxNSav par)
    (hFreshAt : v2ObsLctxFreshAt pfxNm ngIdx H lctxNSav)
    (hLctxNd : v2ObsLctxNoDup H lctxNSav) (hCdSav : v2ObsLctxAllCdecl H lctxNSav)
    (hLps : LiveLpsIn H lparams lps)
    (hIndT : LkInductiveType.Realizes H LkPersistMap.empty lkIt indType)
    (hIndNm : LiveNameIn H indName lkIt.name) (hOrig : LiveExprIn H origTy lkIt.type)
    (hCtors : LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
      lkIt.ctors ctors)
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hRnm : LiveNameIn H rnm (LkName.str lkIt.name "rec".toUTF8.toList)) (hRnmNe : rnm ≠ 0#64)
    (hLvls : LiveLevelsIn H lvls (lps.map LkLevel.param)) (hLvlsNe : lvls ≠ 0#64)
    (hRkeepReach : let Rk := bagAdd (v2BagOfOptPtr ngPfx) rest
      HeapReach H (rcSupp Rk) lparams ∧ HeapReach H (rcSupp Rk) indType ∧
      HeapReach H (rcSupp Rk) indName ∧ HeapReach H (rcSupp Rk) origTy ∧
      HeapReach H (rcSupp Rk) ctors)
    (hAl : V2IndObsEnvTableAligned m envData lkenv)
    (hSlot : v2ObsEnvSlotsMatch H envData lkenv) (hMeta : v2ObsEnvMetaMatch envData lkenv)
    (hPre :
      let Rown := bagAdd (v2BagOfArrPrefix i.toNat par)
        (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
        (bagAdd (v2BagOfOptPtr cur) (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown))
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
          (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i
            (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
             cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
             cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
             cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
             cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
             v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F)))
        m) :
    v2IndCheckTypeTail (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt
      (fun r m1 => r.1 = 0#32 →
        v2All5ZeroHypSt1 env lkenv rt pool envRaw st lps lkIt params indices resLvl m1)
      cur i nidx sh sn hs 0#32 m := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hConj : v2ObsEnvConj Γc :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  obtain ⟨hRt, hEL, _, _⟩ := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec := hRt.2.2.2.2.1
  have hInc : Γc.Has "lk_inc" lkIncSpec := hRt.2.2.2.2.2.1
  have hDec : Γc.Has "lk_dec" lkDecExtCoreSpec := hRt.2.2.2.2.2.2.1
  have hMkConst : Γc.Has "lk_expr_mk_const" v2ExprMkConstSpec :=
    hEL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hIsNz : Γc.Has "lk_level_is_never_zero" lkLevelIsNeverZeroSpec :=
    zs1_canon_has_level_is_never_zero deps api hL2Sub ro hL1Le hB128
  have hEsEasy := v2Obs_ensureSortEasy_of_canon deps api hL2Sub ro rt pool hL1Le hB128 hL1Wf
    hSemM hSemA
  let Rown := bagAdd (v2BagOfArrPrefix i.toNat par)
    (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
  let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
    cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
    cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
    cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
    v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  let Ftail (rlV : BitVec 64) (nzV : BitVec 32) :=
    v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
      (v2CtExtraMem st lparams origTy lvls rlV rnm nzV i Frest)
  unfold v2IndCheckTypeTail; rw [ite_eq_left rfl]
  have hmNp : ∃ Rnp, (cell64 (st + 48#64) nparams ⋆ Rnp) m := by
    have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; exact ⟨_, by fperm hm⟩
  obtain ⟨_, hmNp⟩ := hmNp
  refine ⟨nparams, _, hmNp, ?_⟩
  dsimp only
  by_cases hiNp : i ≠ nparams
  · rw [ite_eq_left hiNp]
    have hErr := v2Obs_checkTypeTail_err (i := i) (sn := sn) (nidx := nidx)
      (Q := fun r m1 => r.1 = 0#32 →
        v2All5ZeroHypSt1 env lkenv rt pool envRaw st lps lkIt params indices resLvl m1) hDec
      (by decide : (13#32 : BitVec 32) ≠ 0#32) (fun _ h0 => absurd h0 (by decide)) hPre
    unfold v2IndCheckTypeTail at hErr; dsimp only at hErr
    rw [ite_eq_right (by decide : (13#32 : BitVec 32) ≠ 0#32),
        ite_eq_right (by decide : (13#32 : BitVec 32) ≠ 0#32)] at hErr
    exact hErr
  rw [ite_eq_right hiNp, ite_eq_left rfl]
  have hiEq : i = nparams := Classical.not_not.mp hiNp; subst hiEq
  have hCurR : HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr cur) (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown
        else Rown))))) cur :=
    TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle, ↓reduceIte]; omega)
  have hEs1 : v2Call1 Γc "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, cur, ())
      (fun se m2 => ∃ te2 H2 ext2 td2,
        v2IndTcPost st rt pool envRaw stRaw lh ln se te2 H H2 ext ext2 envData td2 lctxN
          (bagAdd (v2BagOfOptPtr cur) (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown))
          (Ftail 0#64 isNz0) m2 ∧
        (se = 0#64 → te2 ≠ 0#32) ∧
        (se ≠ 0#64 → te2 = 0#32 ∧ se = cur ∧ LiveExprIn H2 se (.sort u0))) m :=
    v2Obs_call1_of_has hEsEasy ⟨envRaw, stRaw, lh, ln, te, H, ext, envData, td, lctxN,
      _, u0, Ftail 0#64 isNz0, hPre, hCurLive, hCurR,
      fun se te2 H2 ext2 td2 m2 hP h0 hNe => ⟨te2, H2, ext2, td2, hP, h0, hNe⟩⟩
  have hEsVer := v2ObsWire_tcEnsureSort_ver_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf
    hSemM hSemA hPre hCurLive hCurR
  refine v2Call1_mono (v2Obs_call1_conj hConj hEs1 hEsVer)
    fun se m2 ⟨⟨te2, H2, ext2, td2, hPost2, hse0, hseNe⟩,
      ⟨_, H2V, _, td2V, hPost2V, _, hVer2V⟩⟩ => ?_
  by_cases hse : se = 0#64
  · rw [ite_eq_left hse]
    have hteNe : te2 ≠ 0#32 := hse0 hse
    have hPre2 := v2Obs_tcPost_to_tcPre hPre.1 hPre.2.1 hPre.2.2.1 hPost2
    have hm2 := hPre2.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨te2, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm2; fperm hm2, ?_⟩
    dsimp only; subst hse
    have hPre2' : v2IndTcPre st rt pool envRaw stRaw lh ln te2 H2 ext2 envData td2 lctxN
        (bagAdd (v2BagOfOptPtr cur) (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown))
        (Ftail 0#64 isNz0) m2 := by
      have hEq : bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr cur)
          (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown)) =
          bagAdd (v2BagOfOptPtr cur)
            (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown) := by
        funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
      exact hEq ▸ hPre2
    have hErr := v2Obs_checkTypeTail_err (i := i) (sn := sn) (nidx := nidx)
      (Q := fun r m1 => r.1 = 0#32 →
        v2All5ZeroHypSt1 env lkenv rt pool envRaw st lps lkIt params indices resLvl m1) hDec hteNe
      (fun _ h0 => absurd h0 hteNe) hPre2'
    unfold v2IndCheckTypeTail at hErr; dsimp only at hErr
    rw [ite_eq_right hteNe, ite_eq_right hteNe] at hErr; exact hErr
  rw [ite_eq_right hse]
  obtain ⟨_, _, hSeLive⟩ := hseNe hse
  have hPre2 := v2Obs_tcPost_to_tcPre hPre.1 hPre.2.1 hPre.2.2.1 hPost2
  have hPre2V := v2Obs_tcPost_to_tcPre hPre.1 hPre.2.1 hPre.2.2.1 hPost2V
  have hTd2Ver : td2.envVer = lkTcEnvVerTag envRaw envData.ver := by
    have h1 := v2ObsWire_mem_tdEnvVer_eq (H1 := H2) (H2 := H2V)
      (by have h := hPre2.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at h; fperm h)
      (by have h := hPre2V.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at h; fperm h)
    rw [h1]; exact (hVer2V hse).2.1
  have hPre2Copy := hPre2
  obtain ⟨hrt2, hCtx2, hLctx2, hEnv2, hTc2, hAr2, hNg2, hLctxC2, hInv2, hSp2, hFr2Ext, hm2⟩ := hPre2
  have hLe02 := hPost2.1.2
  rcases hSeLive with ⟨rlP, hcSe, hRlLive2, _⟩
  have hLh2 : LkLiveHeapInv rt H2 m2 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm2) hInv2.1.2.2.2.2.2.1
  have ⟨eRl, _, _, hGetRl⟩ := v2_ctor_obj_cell64 (rt := rt) hcSe (k := 0) (by simp) (by simp)
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun rl m3 => rl = rlP ∧ m3 = m2) hGet
    (hGetRl (by decide) m2 hLh2 _ _ ⟨rfl, rfl⟩)) fun rl m3 ⟨hrlEq, hm3Eq⟩ => ?_
  cases hrlEq; cases hm3Eq
  have hRlNe0 : rlP ≠ 0#64 := (v2_liveLevel_liveObj hRlLive2).1
  have hRlReach2 : rlP = 0#64 ∨ isTaggedScalar rlP = true ∨
      HeapReach H2 (rcSupp (bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr se) (bagAdd (v2BagOfOptPtr cur)
          (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown))))))) rlP :=
    Or.inr (Or.inr (TwoZoneReach.step (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hse, bagSingle, ↓reduceIte]; omega))
      eRl))
  refine ⟨_, v2_pos_inc_step hInc hRlNe0 hPre2Copy (v2_liveLevel_liveObj hRlLive2).2 hRlReach2
    fun m4 hLe23 hPre4 => ?_, fun _ _ h => h⟩
  let H3 := H2.incAtN rlP 1
  have hPre4' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr se) (bagAdd (v2BagOfOptPtr rlP)
    (bagAdd (v2BagOfOptPtr cur) (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown))))
    (fun q => by simp only [bagAdd]; omega) hPre4
  refine ⟨_, v2_pos_dec_extra_step hDec hse hPre4' fun _ H4 m5 hLe34 hPre5 => ?_, fun _ _ h => h⟩
  have hm5 := hPre5.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨0#64, _, by dsimp only [Ftail] at hm5
                      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm5
                      fperm hm5, fun m6 hm6 => ?_⟩
  let FrlDom := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
    sfLocalCtxMem (st + 168#64) lh ln pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
    cell64 (st + 48#64) i ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
    sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) 0#64 ⋆
    array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆ cell64 (st + 40#64) lparams ⋆
    cell64 (st + 72#64) origTy ⋆ cell64 (st + 96#64) lvls ⋆ cell64 (st + 128#64) rnm ⋆
    cell (t := i32) (st + 136#64) isNz0 ⋆ cell64 (st + 208#64) i ⋆ Frest
  have hPre6 : v2IndTcPre st rt pool envRaw stRaw lh ln te2 H4 ext2 envData td2 lctxN
      (bagAdd (v2BagOfOptPtr rlP) (bagAdd (v2BagOfOptPtr cur)
        (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown)))
      (Ftail rlP isNz0) m6 := by
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, hSp5, _, _⟩ := hPre5
    have hSp6 : v2ExtFramedSplit ext2 0#64 stRaw envRaw envData td2
        (v2IndTcOuterMem st rt pool envRaw stRaw lh ln te2 (Ftail rlP isNz0)) :=
      v2Obs_extSplit_dom_eq hSp5 fun q mx hmx hq =>
        v2Obs_cell64_dom_eq (st + 112#64) 0#64 rlP (F := FrlDom) mx
          (by dsimp only [Ftail, FrlDom] at hmx ⊢
              unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hmx; fperm hmx)
          fun mA hmA => hq mA (by dsimp only [Ftail, FrlDom] at hmA ⊢
                                  unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hmA)
    exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, hSp6,
      fun q c hq mx hmx => v2ExtFramed_of_split (H := H4) (rt := rt) (pool := pool) hSp6 q c hq mx
        (by unfold v2IndTcSliceMem at hmx; fperm hmx),
      by dsimp only [Ftail]
         unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hm6⟩
  have hLe24 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur)
        (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown)))))) H2 H4 :=
    LkHeapLeOn.trans (hLe23.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (hLe34.anti fun p hp => heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H2 _)
          (hLe23.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (fun _ hq => TwoZoneReach.root hq) p hp))
  have hRlLive4 : LiveLevelIn H4 rlP u0 := by
    have hRl3 : LiveLevelIn H3 rlP u0 :=
      liveLevelIn_mono_on hLe23 (heapClosed_reach H2 _) (TwoZoneReach.step (TwoZoneReach.root
        (by simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hse, bagSingle, ↓reduceIte]
            omega)) eRl) hRlLive2
    exact liveLevelIn_mono_on hLe34 (heapClosed_reach H3 _) (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hRlNe0, bagSingle, ↓reduceIte]; omega))
      hRl3
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun nz m7 => (nz = (if u0.isNeverZero then 1#32 else 0#32) ∨ nz = 2#32) ∧
      (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext2 ⋆
       v2IndTcSliceMem st rt pool envRaw stRaw lh ln te2 H4 ext2 envData td2
         (Ftail rlP isNz0)) m7)
    hIsNz (v2Obs_twoZoneExt_level_is_never_zero hPre6.2.2.2.2.2.2.2.2.2.2.2 hRlLive4
      fun nz m7 hm7 hres => ⟨hres, hm7⟩)) fun nz m7 ⟨hnzRes, hm7⟩ => ?_
  have hPre6_7 : v2IndTcPre st rt pool envRaw stRaw lh ln te2 H4 ext2 envData td2 lctxN
      (bagAdd (v2BagOfOptPtr rlP) (bagAdd (v2BagOfOptPtr cur)
        (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown)))
      (Ftail rlP isNz0) m7 :=
    ⟨hPre6.1, hPre6.2.1, hPre6.2.2.1, hPre6.2.2.2.1, hPre6.2.2.2.2.1, hPre6.2.2.2.2.2.1,
     hPre6.2.2.2.2.2.2.1, hPre6.2.2.2.2.2.2.2.1, hPre6.2.2.2.2.2.2.2.2.1,
     hPre6.2.2.2.2.2.2.2.2.2.1, hPre6.2.2.2.2.2.2.2.2.2.2.1, hm7⟩
  by_cases hnz2 : nz = 2#32
  · rw [ite_eq_left hnz2]
    have hPre6' := v2_pos_tcPre_rebag
      (R2 := bagAdd (v2BagOfOptPtr cur) (if hs ≠ 0#32 then
        bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr rlP) Rown)
        else bagAdd (v2BagOfOptPtr rlP) Rown))
      (fun q => by
        by_cases hhs : hs ≠ 0#32
        · rw [ite_eq_left hhs, ite_eq_left hhs]; simp only [bagAdd]; omega
        · rw [ite_eq_right hhs, ite_eq_right hhs]; simp only [bagAdd]; omega)
      hPre6_7
    have hErr := v2Obs_checkTypeTail_err (i := i) (sn := sn) (nidx := nidx)
      (rest := bagAdd (v2BagOfOptPtr rlP) Rown)
      (Q := fun r m1 => r.1 = 0#32 →
        v2All5ZeroHypSt1 env lkenv rt pool envRaw st lps lkIt params indices resLvl m1) hDec
      (by decide : (15#32 : BitVec 32) ≠ 0#32) (fun _ h0 => absurd h0 (by decide)) hPre6'
    unfold v2IndCheckTypeTail at hErr; dsimp only at hErr
    rw [ite_eq_right (by decide : (15#32 : BitVec 32) ≠ 0#32),
        ite_eq_right (by decide : (15#32 : BitVec 32) ≠ 0#32)] at hErr
    exact hErr
  rw [ite_eq_right hnz2]
  have hnzEq : nz = if u0.isNeverZero then 1#32 else 0#32 := hnzRes.resolve_right hnz2
  have hNzSound : nz ≠ 0#32 → resLvl.IsNotZero := fun hne => by
    rw [hnzEq] at hne
    have hTrue : u0.isNeverZero = true := by
      cases hb : u0.isNeverZero
      · simp [hb] at hne
      · rfl
    exact lkLevel_isNeverZero_to_vLevel hResTr hTrue
  have hm6' := hPre6_7.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨isNz0, _, by dsimp only [Ftail] at hm6'
                       unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm6'
                       fperm hm6', fun m8 hm8 => ?_⟩
  let FnzDom := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
    sfLocalCtxMem (st + 168#64) lh ln pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
    cell64 (st + 48#64) i ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
    sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) 0#64 ⋆
    array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆ cell64 (st + 40#64) lparams ⋆
    cell64 (st + 72#64) origTy ⋆ cell64 (st + 96#64) lvls ⋆ cell64 (st + 112#64) rlP ⋆
    cell64 (st + 128#64) rnm ⋆ cell64 (st + 208#64) i ⋆ Frest
  have hPre8 : v2IndTcPre st rt pool envRaw stRaw lh ln te2 H4 ext2 envData td2 lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr rlP)
        (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown)))
      (Ftail rlP nz) m8 := by
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, hSp6, _, _⟩ := hPre6_7
    have hSp8 : v2ExtFramedSplit ext2 0#64 stRaw envRaw envData td2
        (v2IndTcOuterMem st rt pool envRaw stRaw lh ln te2 (Ftail rlP nz)) :=
      v2Obs_extSplit_dom_eq hSp6 fun q mx hmx hq =>
        v2Obs_cell_dom_eq (t := i32) (st + 136#64) isNz0 nz (F := FnzDom) mx
          (by dsimp only [Ftail, FnzDom] at hmx ⊢
              unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hmx; fperm hmx)
          fun mA hmA => hq mA (by dsimp only [Ftail, FnzDom] at hmA ⊢
                                  unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hmA)
    exact ⟨b1, b2, b3, b4, b5, b6, b7, b8,
      v2HeapInv_weaken (fun q => by simp only [bagAdd]; omega) b9, hSp8,
      fun q c hq mx hmx => v2ExtFramed_of_split (H := H4) (rt := rt) (pool := pool) hSp8 q c hq mx
        (by unfold v2IndTcSliceMem at hmx; fperm hmx),
      by dsimp only [Ftail]
         unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hm8⟩
  dsimp only; rw [ite_eq_left hCurNe]
  refine ⟨_, v2_pos_dec_extra_step hDec hCurNe hPre8 fun _ H5 m9 hLe45 hPre9 => ?_, fun _ _ h => h⟩
  have hAfterRest : ∀ (lhF lnF : BitVec 64) (H10 : LkHeapMap) (m10 : Mem 64),
      lhF = (if hs ≠ 0#32 then sh else lh) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF)
        Rown)))) H H10 →
      LkHeapLeOn (HeapReach H4 (rcSupp (bagAdd (v2BagOfOptPtr rlP) Rown))) H4 H10 →
      v2IndTcPre st rt pool envRaw stRaw lhF lnF te2 H10 ext2 envData td2 lctxNSav
        (bagAdd (v2BagOfOptPtr rlP) Rown)
        (v2IndPosExtraMem st pool i indName 0#64 ngPfx ngIdx 0#64 par ta
          (v2CtExtraMem st lparams origTy lvls rlP rnm nz i Frest)) m10 →
      v2IndCheckTypeFinish Γc st rt nidx 0#32 (fun r m1 => r.1 = 0#32 →
        v2All5ZeroHypSt1 env lkenv rt pool envRaw st lps lkIt params indices resLvl m1)
        m10 := fun lhF lnF H10 m10 hLhFeq hLe010 hLe410 hPre10 =>
    zs1_finish_all hInc hMkConst hLpsNd hPiSort hst192 hst2352 hst2480 hnpLe hncEq hncLe
      hniLe hparL htaL hseenL haddL hidxL hminL hngLe hHook hParLen hIdxLen hParFidsLen
      hΔparCtx hΔparLu hΔparLam hResTr hNzSound hIndTr (hLhFeq ▸ hSavLctx) hParFvars
      hParLctx hFreshAt hLctxNd hCdSav hLps hIndT hIndNm hOrig hCtors hPfx hRnm hRnmNe
      hLvls hLvlsNe hRlLive4 hRlNe0 hRkeepReach
      ⟨ext, bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur)
        (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown))),
       td.mem (H, ext) stRaw rt pool envRaw ⋆
         v2IndTcOuterMem st rt pool envRaw stRaw lh ln te (Ftail 0#64 isNz0),
       hPre.2.2.2.1,
       (show bagAdd envData.bag (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh)
           (bagAdd (v2BagOfOptPtr cur) (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown
             else Rown)))) =
           bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
             (bagAdd (v2BagOfOptPtr cur) (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown
               else Rown)))) from by funext q; simp only [bagAdd]; omega) ▸
         hPre.2.2.2.2.2.2.2.2.1,
       by have h := hPre.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at h; fperm h, hAl⟩
      hSlot hMeta hTd2Ver hLe010 hLe410 hPre10
  have hLe04 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown))))) H H4 :=
    LkHeapLeOn.trans (hLe02.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (hLe24.anti fun p hp => heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _)
          (hLe02.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (fun _ hq => TwoZoneReach.root hq) p hp))
  have hRes := zs1_tail_restore_lctx (sn := sn)
    (k := fun _ _ _ m10 => v2IndCheckTypeFinish Γc st rt nidx 0#32 (fun r m1 => r.1 = 0#32 →
      v2All5ZeroHypSt1 env lkenv rt pool envRaw st lps lkIt params indices resLvl m1) m10)
    hDec hSavLctx hLe04 hLe45 hPre9 hAfterRest
  by_cases hhs : hs ≠ 0#32
  · rw [ite_eq_left hhs] at hRes ⊢
    exact v2Rd64_mono hRes fun _ _ h1 => v2Wr64_mono h1 fun _ h2 => v2Wr64_mono h2 fun _ h3 =>
      v2Call_mono h3 fun _ _ ⟨_, h4⟩ => h4
  · rw [ite_eq_right hhs] at hRes ⊢; exact hRes.2

theorem zs1_open_whnf_step
    {Γc : Env} {st rt pool envRaw stRaw lh ln ngPfx ngIdx lparams nparams indName origTy lvls rnm
      cur fv bdE : BitVec 64} {isNz0 te : BitVec 32} {par ta : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {Rrest : Bag} {un : LkName} {domE bdExpr : LkExpr}
    {bi : LkBinderInfo} {fid : LkName} {Frest : Mem 64 → Prop} {m : Mem 64}
    {kInst0 kCur0 : Mem 64 → Prop} {k : BitVec 64 → Mem 64 → Prop}
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hWhnfEasy : Γc.Has "lk_v2_ind_tc_whnf" (v2ObsWhnfEasySpec rt pool))
    (hCurNe : cur ≠ 0#64) (hFvInR : 0 < Rrest fv)
    (hCurL : LiveExprIn H cur (.forallE un domE bdExpr bi))
    (hPiS : v2ObsIsPiSort (bdExpr.instantiatePure 0 [.fvar fid] false) = true)
    (hFvL : LiveExprIn H fv (.fvar fid))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
      (bagAdd (v2BagOfOptPtr cur) Rrest)
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
        (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 bdE Frest)) m)
    (hErrInst : ∀ (HE : LkHeapMap) (mE : Mem 64),
      v2IndTcPre st rt pool envRaw stRaw lh ln te HE ext envData td lctxN Rrest
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
          (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 bdE Frest)) mE →
      kInst0 mE)
    (hErrCur : ∀ (teE : BitVec 32) (HE : LkHeapMap) (extE : AllocMap)
        (tdE : LkDecodeTcStateData) (mE : Mem 64),
      teE ≠ 0#32 →
      v2IndTcPre st rt pool envRaw stRaw lh ln teE HE extE envData tdE lctxN Rrest
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
          (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 bdE Frest)) mE →
      kCur0 mE)
    (hOk : ∀ (cur' : BitVec 64) (te' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
      cur' ≠ 0#64 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) Rrest))))
        H H' →
      LiveExprIn H' cur' (bdExpr.instantiatePure 0 [.fvar fid] false) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te' H' ext' envData td' lctxN
        (bagAdd (v2BagOfOptPtr cur') Rrest)
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
          (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 bdE Frest)) m' →
      k cur' m') :
    v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m6 =>
      v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, fv, ()) (fun inst m7 =>
        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m8 =>
          if inst = 0#64 then kInst0 m8
          else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ()) (fun cur' m9 =>
            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m10 =>
              if cur' = 0#64 then kCur0 m10
              else k cur' m10) m9) m8) m7) m6) m := by
  let Ffull := v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
    (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 bdE Frest)
  have hPreCopy := hPre
  obtain ⟨hrt, hctx, hlctx, hEnv, hTc, hAr, hNg, hLc, hInv, hSp, hFr, hm⟩ := hPre
  rcases hCurL with ⟨_, _, bdP, hcCur, _, _, hBdL⟩
  have hLh : LkLiveHeapInv rt H m := lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
  have ⟨eBd, _, _, hGetBd⟩ := v2_ctor_obj_cell64 (rt := rt) hcCur (k := 2) (by simp) (by simp)
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun bd m6 => bd = bdP ∧ m6 = m) hGet
    (hGetBd (by decide) m hLh _ _ ⟨rfl, rfl⟩)) fun bd m6 ⟨hbdEq, hm6Eq⟩ => ?_
  cases hbdEq; cases hm6Eq
  have hBdR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr cur) Rrest))))) bdP :=
    TwoZoneReach.step (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle, ↓reduceIte]; omega))
      eBd
  have hFvR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr cur) Rrest))))) fv :=
    TwoZoneReach.root (by simp only [rcSupp, bagAdd]; omega)
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun inst m7 => ∃ H1,
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr cur) Rrest)))))) H H1 ∧
      v2HeapInv H1 (if inst = 0#64 then bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr cur) Rrest)))
        else rcAdd1 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr cur) Rrest)))) inst) ∧
      (inst ≠ 0#64 → LiveExprIn H1 inst (bdExpr.instantiatePure 0 [.fvar fid] false)) ∧
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
       v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext envData td Ffull) m7)
    hInst ⟨H, ext, bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr cur) Rrest))), bdExpr, .fvar fid, _, hInv, hFr, hBdL, hBdR, hFvL,
      hFvR, hm, fun inst H1 m7 hle hInv1 hIL hm7 =>
        ⟨H1, hle.anti (fun _ _ => trivial), hInv1, hIL, hm7⟩⟩)
    fun inst m7 ⟨H1, hLe01, hInv1, hInstL, hm7⟩ => ?_
  have hPre7 : v2IndTcPre st rt pool envRaw stRaw lh ln te H1 ext envData td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr inst) Rrest)) Ffull m7 := by
    have hInv1' : v2HeapInv H1 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr inst) Rrest))))) := by
      by_cases hi0 : inst = 0#64
      · subst hi0; rw [ite_eq_left rfl] at hInv1
        exact v2HeapInv_weaken (fun q => by
          simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hInv1
      · rw [ite_eq_right hi0] at hInv1
        have hEq : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr inst) Rrest)))) =
            rcAdd1 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr cur) Rrest)))) inst := by
          funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, ite_eq_right hi0, bagSingle]
          by_cases hq : q = inst <;> simp [hq] <;> omega
        exact hEq ▸ hInv1
    exact v2Obs_tcPre_of_heapStep_s1 hPreCopy
      (hLe01.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega) hInv1' hm7
  refine ⟨_, v2_pos_dec_extra_step hDec hCurNe hPre7 fun _ H2 m8 hLe12 hPre8 => ?_, fun _ _ h => h⟩
  by_cases hi0 : inst = 0#64
  · rw [ite_eq_left hi0]; subst hi0
    have hPre8' := v2_pos_tcPre_rebag (R2 := Rrest) (fun q => by
      simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre8
    exact hErrInst H2 m8 hPre8'
  rw [ite_eq_right hi0]
  have hInstL2 : LiveExprIn H2 inst (bdExpr.instantiatePure 0 [.fvar fid] false) :=
    liveExprIn_mono_on hLe12 (heapClosed_reach H1 _) (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hi0, bagSingle, ↓reduceIte]; omega))
      (hInstL hi0)
  have hInstR2 : HeapReach H2 (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr inst) Rrest)))) inst :=
    TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hi0, bagSingle, ↓reduceIte]; omega)
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun cur' m9 => ∃ te' H3 ext' td',
      v2IndTcPost st rt pool envRaw stRaw lh ln cur' te' H2 H3 ext ext' envData td' lctxN
        (bagAdd (v2BagOfOptPtr inst) Rrest) Ffull m9 ∧
      (cur' = 0#64 → te' ≠ 0#32) ∧
      (cur' ≠ 0#64 → te' = 0#32 ∧ cur' = inst ∧
        LiveExprIn H3 cur' (bdExpr.instantiatePure 0 [.fvar fid] false)))
    hWhnfEasy ⟨envRaw, stRaw, lh, ln, te, H2, ext, envData, td, lctxN,
      bagAdd (v2BagOfOptPtr inst) Rrest, bdExpr.instantiatePure 0 [.fvar fid] false, Ffull,
      hPre8, hInstL2, hPiS, hInstR2,
      fun cur' te' H3 ext' td' m9 hP h0 hNe => ⟨te', H3, ext', td', hP, h0, hNe⟩⟩)
    fun cur' m9 ⟨te', H3, ext', td', hPost3, hc0, hcNe⟩ => ?_
  have hPre9 := v2Obs_tcPost_to_tcPre hrt hctx hlctx hPost3
  have hPre9' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr inst)
    (bagAdd (v2BagOfOptPtr cur') Rrest)) (fun q => by simp only [bagAdd]; omega) hPre9
  refine ⟨_, v2_pos_dec_extra_step hDec hi0 hPre9' fun _ H4 m10 hLe34 hPre10 => ?_, fun _ _ h => h⟩
  by_cases hc'0 : cur' = 0#64
  · rw [ite_eq_left hc'0]; subst hc'0
    have hPre10' := v2_pos_tcPre_rebag (R2 := Rrest) (fun q => by
      simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre10
    exact hErrCur te' H4 ext' td' m10 (hc0 rfl) hPre10'
  rw [ite_eq_right hc'0]
  have hCur'L4 : LiveExprIn H4 cur' (bdExpr.instantiatePure 0 [.fvar fid] false) :=
    liveExprIn_mono_on hLe34 (heapClosed_reach H3 _) (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc'0, bagSingle, ↓reduceIte]; omega))
      (hcNe hc'0).2.2
  have hLe02 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      Rrest)))) H H2 :=
    LkHeapLeOn.trans (hLe01.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (hLe12.anti fun p hp => heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _)
          (hLe01.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (fun _ hq => TwoZoneReach.root hq) p hp))
  have hLe03 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      Rrest)))) H H3 :=
    LkHeapLeOn.trans hLe02 (hPost3.1.2.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02
        (fun _ hq => TwoZoneReach.root hq) p hp))
  have hLe04 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      Rrest)))) H H4 :=
    LkHeapLeOn.trans hLe03 (hLe34.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe03
        (fun _ hq => TwoZoneReach.root hq) p hp))
  exact hOk cur' te' H4 ext' td' m10 hc'0 hLe04 hCur'L4 hPre10

end

#assert_std3 v2All5ZeroHypSt1
#assert_std3 zs1_l1_to_canon
#assert_std3 zs1_lctx_lhR
#assert_std3 zs1_lctx_mono
#assert_std3 zs1_lctxAllCdecl_of_mkLocalFor
#assert_std3 zs1_lift_keep
#assert_std3 zs1_tr_sort_inv
#assert_std3 zs1_tr_forall_inv
#assert_std3 zs1_vLCtxFresh_of_fids
#assert_std3 zs1_lookupFVar_zip
#assert_std3 zs1_tail_walk
#assert_std3 zs1_open_whnf_step

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypIndS1Base
