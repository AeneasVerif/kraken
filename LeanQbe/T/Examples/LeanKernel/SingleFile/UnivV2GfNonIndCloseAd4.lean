/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverLoopStepBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesNonInd
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseTcBridge
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Grand Fusion Non-Inductive Closure — Shard 1b: Fused 4-Adapter Soundness Bridge
(`SingleFile/UnivV2GfNonIndCloseAd4`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Fuses `UnivV2GfNonIndClosePack.gfNi_mv_tc4_safe_pin` (real-driver LIVE Mode-V Kissat
`hooks = blk + 400#64 ≠ 0#64`, arbitrary stale `td.envVer`, arbitrary `cCap ≥ 40` / `oCap ≥ 56`,
UNMASKED `LkHeapLeOn`, exact `ed` pin) directly with MR 199's compiled 4-adapter 19-rule `CastB`
CIC soundness (`v2NonInd_ad{Check,EnsureSort,IsProp,IsDefEq}_cic_sound`) via
`v2ObsCodeSpecAll Ψ_ad` + `v2Obs_liveHeapInv_expr_det`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndCloseAd4

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv Env.AddDeclProofs
open Env.QuotProofs (SpecMono)
open TypeChecker.Spec
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Kernel KernelV2 Wp Wp2 FullWpCanon FullWpL2Api
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp
open UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase (sfSafeTcInv)
open UnivDeclStepTotalSafeDec (heapReach_mono_roots)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcDefEqDeltaWpBase (LiveFootprint)
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivTcFullCicBase UnivTcFullCicCic UnivTcFullCicCic2 UnivTcFullCicCic3 UnivTcFullCicCastEnv
open UnivTcFullCicSound (isDefEqCastB_wf)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken)
open UnivV2LoopAlignPostLeavesNonInd (v2AdAlignRunMem)
open UnivV2LoopAlignDriverLoopStepBase
open UnivV2IndObsBase (v2ObsCodeSpecAll)
open UnivV2IndObsFinalCloseTcBridge (v2Obs_liveHeapInv_expr_det)
open UnivV2NonIndTcBridgeBase
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfV2AdTcEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2GfNonIndCloseAd4 leaked arch imports: {arch.toList}"

private theorem ad4_sep_mem_of_left {P Q : Mem 64 → Prop} {m : Mem 64} {q : BitVec 64}
    (hm : (P ⋆ Q) m) (hP : ∀ m1, P m1 → q ∈ m1) : q ∈ m := by
  obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp hm
  rw [← hu, union_eq, mem_union_iff]; exact Or.inl (hP m1 h1)

private theorem ad4_envData_ver {H : LkHeapMap} {ext : AllocMap} {envPtr : BitVec 64}
    {ed : LkDecodeEnvData} {mE : Mem 64} (hm : ed.mem (H, ext) envPtr mE) :
    ∃ Rv, (cell64 (envPtr + 40#64) ed.ver ⋆ Rv) mE := by
  unfold LkDecodeEnvData.mem at hm; by_cases hes : ed.es = 0#64
  · rw [ite_eq_left hes] at hm; unfold lkEnvFullMem lkEnvStructMem at hm
    exact ⟨_, by fperm hm.2.2⟩
  · rw [ite_eq_right hes] at hm; cases htk : ed.tokEs with
    | none => rw [htk] at hm; exact False.elim hm
    | some _ => rw [htk] at hm; unfold lkEnvFullMem lkEnvStructMem at hm; exact ⟨_, by fperm hm.2.2⟩

private theorem ad4_envData_mem_es {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {mE : Mem 64} (hes : ed.es ≠ 0#64) (hm : ed.mem (H, ext) envRaw mE) :
    ed.es ∈ mE := by
  unfold LkDecodeEnvData.mem at hm; rw [ite_eq_right hes] at hm
  cases htk : ed.tokEs with
  | none => rw [htk] at hm; exact False.elim hm
  | some aSz =>
    rw [htk] at hm; rcases hm with ⟨hslen, hlv, hsp⟩
    have hS : ((lkEnvSlots ed.es ed.slots ⋆
        lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32) aSz) ⋆
        lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen) mE := by
      fperm hsp
    refine ad4_sep_mem_of_left hS fun _ hA => ?_
    have hreg := sep_mono (P := lkEnvSlots ed.es ed.slots) (fun _ hs => by
      have hle := hlv.2.2.1; have hnw := hlv.2.2.2.2
      have hr := lkEnvSlots_to_region ed.es ed.slots (by omega) hs
      rwa [hslen] at hr) hA
    exact lkDecodeRawLive_region_mem_base hlv hreg

private theorem ad4_run_split_for_cic
    {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {rest : Bag} {F_out : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest
      F_out H ext ex hBag ed td le errSlot m) :
    ∃ F_rest : Mem 64 → Prop,
      ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 ∧ envRaw ≠ 0#64 ∧ opsRaw + 48#64 ≠ 0#64 ∧
      sfSafeTcInv (H, ext) stRaw envRaw td ∧
      v2HeapInv H (bagAdd td.bag (bagAdd ex (bagAdd ed.bag (bagAdd hBag rest)))) ∧
      LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
        lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
        cell (t := i32) (opsRaw + 48#64) errSlot ⋆ F_rest) ∧
      (∀ mF, F_rest mF → ∃ Rv, (cell64 (envRaw + 40#64) ed.ver ⋆ Rv) mF) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
       lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
       cell (t := i32) (opsRaw + 48#64) errSlot ⋆ F_rest) m := by
  rcases hRun with ⟨_, hCtxNe, _, hOps48, hEnv, hTc, hInv, mH, _, hSp, hm⟩
  let F_rest : Mem 64 → Prop :=
    ed.mem (H, ext) envRaw ⋆ Eq mH ⋆
    cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
    cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
    cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out
  refine ⟨F_rest, hCtxNe, hTc.1.1, hEnv.1.1, hOps48, hTc.1,
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv, ?_, ?_, ?_⟩
  · intro q c hqc mx hmx
    rcases hSp q c hqc with rfl | rfl | ⟨hes, rfl⟩ | hBuf | hInH | rfl | rfl | hInF
    · exact ad4_sep_mem_of_left (by fperm hmx : (td.mem (H, ext) q rt 0#64 envRaw ⋆ _) mx)
        fun _ hT => dl_tc_mem_base hT
    · exact ad4_sep_mem_of_left (by dsimp only [F_rest] at hmx; fperm hmx :
        (ed.mem (H, ext) q ⋆ _) mx) fun _ hE => dl_env_mem_base hE
    · exact ad4_sep_mem_of_left (by dsimp only [F_rest] at hmx; fperm hmx :
        (ed.mem (H, ext) envRaw ⋆ _) mx) fun _ hE => ad4_envData_mem_es hes hE
    · exact ad4_sep_mem_of_left (by fperm hmx : (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ _) mx)
        fun _ hT => dl_tc_cacheBufs_mem hTc.1 hBuf hT
    · exact ad4_sep_mem_of_left (by dsimp only [F_rest] at hmx; fperm hmx : (Eq mH ⋆ _) mx)
        fun _ he => he ▸ hInH
    · exact ad4_sep_mem_of_left (by fperm hmx :
        (lkSfCtxMem q stRaw hooks 64#64 128#64 le 0#32 ⋆ _) mx)
        fun _ hC => by unfold lkSfCtxMem at hC
                       exact ad4_sep_mem_of_left (by fperm hC : (cell64 q stRaw ⋆ _) _)
                         fun _ hc => dl_cell64_base hc
    · exact ad4_sep_mem_of_left (by dsimp only [F_rest] at hmx; fperm hmx : (cell64 q pChk ⋆ _) mx)
        fun _ hc => dl_cell64_base hc
    · exact ad4_sep_mem_of_left (by dsimp only [F_rest] at hmx; fperm hmx : (F_out ⋆ _) mx) hInF
  · intro mF hmF
    obtain ⟨mE, mR, hu1, hd1, hE, _⟩ := sep_iff.mp (by dsimp only [F_rest] at hmF; fperm hmF :
      (ed.mem (H, ext) envRaw ⋆ _) mF)
    obtain ⟨Rv, hRv⟩ := ad4_envData_ver hE
    have hAll : ((cell64 (envRaw + 40#64) ed.ver ⋆ Rv) ⋆ Eq mR) mF :=
      sep_iff.mpr ⟨mE, mR, hu1, hd1, hRv, rfl⟩
    exact ⟨Rv ⋆ Eq mR, by fperm hAll⟩
  · dsimp only [F_rest]; unfold lkAddDeclTcOpsMem at hm; fperm hm

private theorem ad4_run_liveHeapInv
    {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {rest : Bag} {F_out : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest
      F_out H ext ex hBag ed td le errSlot m) : LkLiveHeapInv rt H m := by
  rcases hRun with ⟨_, _, _, _, _, _, hInv, _, _, _, hm⟩
  exact lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1

public section

/-- **Fused Adapter 1/4 (`lk_sf_v2_ad_check` on `v2AdAlignRunMem`, LIVE Mode-V):**
conjoins real-driver safety (`gfNi_mv_tc4_safe_pin.1`) with compiled 19-rule `CastB` CIC soundness
(`v2NonInd_adCheck_cic_sound`) via `v2ObsCodeSpecAll Ψ_ad` + `v2Obs_liveHeapInv_expr_det`! -/
theorem gfNi_adCheck_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} (Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {okVal : List Nat → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hΨAd : ∀ {xs m0 Q0 X0},
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0 X0)
    {rest : Bag} {e lp : BitVec 64} {eE : LkExpr} {lps : List LkName}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i64]}
    (hSafe : ∀ {Q0 : Post [i64]},
      (∀ r H' ext' ex' hBag' ed' td' errOut m',
        ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
        ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
          ed' td' le errOut m' →
        Q0 (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, 1#32, e, lp, opsRaw + 48#64, ()) m Q0 (fun _ _ _ _ => False))
    (hUses : EnvUsesOnlyDeclared env)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hNonEmpty : ∀ lps0 : List LkName, ∃ us, us.length = lps0.length ∧ okVal us)
    (hTriad : ∀ (v : Nat → Nat) (tc : BitVec 64), tc ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ {tc H0 ext0 R_keep F_rest lps0 m1} {us : List Nat},
      tc ≠ 0#64 → us.length = lps0.length → okVal us →
      v2NonIndTcAllocPostMem rt envRaw stRaw (blk + 400#64) tc H0 ext0 R_keep F_rest m1 →
      ∃ Fr, invH (fun i => us.getD i 0) tc H0 Fr .empty lps0 128 m1 ∧
        LiveFootprint H0 (HeapReach H0 (rcSupp R_keep)))
    (hExitInv : ∀ {tc r H_tc Fr lps0 m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps0.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps0 128 m2 →
      v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64) r H_tc m2)
    (he : LiveExprIn H e eE) (hRe : HeapReach H (fun q => 0 < rest q) e)
    (hlp : LiveLpsIn H lp lps)
    (hCohLvl : ∀ us, us.length = lps.length → okVal us →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty eE ∧
      LkExprLevelsBound (fun k => k ≤ 8) bud env lps (fun i => us.getD i 0) eE)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td le errSlot m)
    (hQ : ∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
        (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData)
        (errOut : BitVec 32) (m' : Mem 64),
      ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
      ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
        ed' td' le errOut m' →
      (r ≠ 0#64 → ∃ (rE : LkExpr) (e' ty' : VExpr),
        LiveExprIn H' r rE ∧ lkExprLC rE ∧
        TrExprS env lkenv lps .empty eE e' ∧ TrExprS env lkenv lps .empty rE ty' ∧
        e'.WF lps.length 0 ∧ ty'.WF lps.length 0 ∧
        e'.hasConst (fun n => (env.constants n).isNone) = false ∧
        ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty rE ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] e' ty' ∧
          ∃ u : VLevel, u.eval (fun i => us.getD i 0) ≤ 8 ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] ty'
              (.sort u))) →
      Q (r, ()) m') :
    Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envRaw, 1#32, e, lp, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False) := by
  let ι := Option { us : List Nat // us.length = lps.length ∧ okVal us }
  haveI : Nonempty ι := ⟨none⟩
  let Qs : ι → Post [i64] := fun
    | none => fun (r, ()) m' =>
      ∃ H' ext' ex' hBag' ed' td' errOut,
        (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
         ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) ∧
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' ∧
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) ∧
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
          ed' td' le errOut m'
    | some ⟨us, _, _⟩ => fun (r, ()) m' =>
      r ≠ 0#64 →
        ∃ (H_end : LkHeapMap) (rE : LkExpr) (e' ty' : VExpr) (u : VLevel),
          LkLiveHeapInv rt H_end m' ∧ LiveExprIn H_end r rE ∧ lkExprLC rE ∧
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty rE ∧
          TrExprS env lkenv lps .empty eE e' ∧ TrExprS env lkenv lps .empty rE ty' ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] e' ty' ∧
          u.eval (fun i => us.getD i 0) ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] ty'
            (.sort u)
  have hAll : ∀ i : ι, Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envRaw, 1#32, e, lp, opsRaw + 48#64, ()) m (Qs i) (fun _ _ _ _ => False) := by
    intro i; cases i with
    | none =>
      exact hSafe fun r H' ext' ex' hBag' ed' td' errOut m' hEd hle hRes hRun' =>
        ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRes, hRun'⟩
    | some uPkg =>
      rcases uPkg with ⟨us, hlen, hok⟩
      obtain ⟨F_rest, hCtxNe, hStNe, henvNe, hOps48, hTc, hV2k, hFr, hEnvVer, hmS⟩ :=
        ad4_run_split_for_cic hRun
      let R_keep := bagAdd ex (bagAdd ed.bag (bagAdd hBag rest))
      refine hΨAd (v2NonInd_adCheck_cic_sound deps api hL2Sub ro Ψ_tc Ψ1b
        hΨtcM hΨ1bLe hB (v := fun i => us.getD i 0)
        (okV := fun lps0 => ∃ us0, us0.length = lps0.length ∧ okVal us0 ∧
          (fun i => us.getD i 0) = fun i => us0.getD i 0)
        (R_keep := R_keep) (F_rest := F_rest) (invH := invH (fun i => us.getD i 0))
        hmE hCtxNe hStNe henvNe hOps48 hTc hV2k hFr hEnvVer hmS
        ⟨us, hlen, hok, rfl⟩ (hTriad (fun i => us.getD i 0))
        (fun tc m1 htc0 hPost => by
          obtain ⟨Fr, hInv1, hfp⟩ := hEnterInv htc0 hlen hok hPost
          have hSub : ∀ q, 0 < rest q → rcSupp R_keep q := fun q hq => by
            dsimp only [rcSupp, R_keep, bagAdd]; omega
          exact ⟨H, HeapReach H (rcSupp R_keep), Fr, hInv1, hfp,
            heapReach_mono_roots hSub hRe, he, hlp⟩)
        (fun tc r H_tc Fr m2 htc0 hInv2 => hExitInv htc0 hlen hok hInv2)
        (hCohLvl us hlen hok).2)
  refine hΨm _ _ _ _ _ _ _ (hΨA hAll) fun ⟨r, ⟨⟩⟩ m' hall => ?_
  obtain ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRes, hRun'⟩ := hall none
  refine hQ r H' ext' ex' hBag' ed' td' errOut m' hEd hle hRun' fun hr0 => ?_
  have hInv' := ad4_run_liveHeapInv hRun'
  obtain ⟨rE0', hrE0'⟩ := hRes hr0
  obtain ⟨us0, hlen0, hok0⟩ := hNonEmpty lps
  obtain ⟨H_end0, rE0, e', ty', _, hInvEnd0, hrE0, hlc0, _, htrE, htrR, hT0, _, hty0S⟩ :=
    hall (some ⟨us0, hlen0, hok0⟩) hr0
  have hrEq0 : rE0' = rE0 := v2Obs_liveHeapInv_expr_det hInv' hInvEnd0 hrE0' hrE0
  subst hrEq0
  have hwfE := (isDefEqCastB_wf hmE.metaCast.closed hT0).1
  have hwfTy := (isDefEqCastB_wf hmE.metaCast.closed hty0S).1
  have huseE :=
    (IsDefEqCastB.usesOnlyDeclared hUses (fun _ h => (List.not_mem_nil h).elim) hT0).1
  have huseTy :=
    (IsDefEqCastB.usesOnlyDeclared hUses (fun _ h => (List.not_mem_nil h).elim) hty0S).1
  refine ⟨rE0', e', ty', hrE0', hlc0, htrE, htrR, hwfE, hwfTy, huseE, huseTy,
    fun us hlen hok => ?_⟩
  obtain ⟨H_end1, rE1, e1', ty1', u1, hInvEnd1, hrE1, _, hcohR1, htrE1, htrR1, hT1, hBu1, hty1S⟩ :=
    hall (some ⟨us, hlen, hok⟩) hr0
  have hrEq1 : rE1 = rE0' := v2Obs_liveHeapInv_expr_det hInvEnd1 hInv' hrE1 hrE0'
  subst hrEq1
  have hEqE := hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl .empty) htrE1 htrE
    ((hCohLvl us hlen hok).1.top e1' e' htrE1 htrE) hT1
  have hEqR := hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl .empty) htrR1 htrR
    (hcohR1.top ty1' ty' htrR1 htrR) hty1S
  exact ⟨hcohR1, .defeq hBu1 hEqR (IsDefEqCastB.refl_r hEqE), u1, hBu1, IsDefEqCastB.refl_r hEqR⟩

/-- **Fused Adapter 2/4 (`lk_sf_v2_ad_ensure_sort` on `v2AdAlignRunMem`, LIVE Mode-V):**
conjoins real-driver safety (`gfNi_mv_tc4_safe_pin.2.1`) with compiled 19-rule `CastB` CIC
soundness (`v2NonInd_adEnsureSort_cic_sound`)! -/
theorem gfNi_adEnsureSort_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} (Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {okVal : List Nat → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hΨAd : ∀ {xs m0 Q0 X0},
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0
        (fun _ _ _ _ => False) →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0 X0)
    {rest : Bag} {se oe : BitVec 64} {sE : LkExpr} {x' sortE' : VExpr} {lps : List LkName}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i64]}
    (hSafe : ∀ {Q0 : Post [i64]},
      (∀ r H' ext' ex' hBag' ed' td' errOut m',
        ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
        ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
          ed' td' le errOut m' →
        Q0 (r, ()) m') →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, 1#32, se, oe, opsRaw + 48#64, ()) m Q0 (fun _ _ _ _ => False))
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hNonEmpty : ∀ lps0 : List LkName, ∃ us, us.length = lps0.length ∧ okVal us)
    (hTriad : ∀ (v : Nat → Nat) (tc : BitVec 64), tc ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ {tc H0 ext0 R_keep F_rest lps0 m1} {us : List Nat},
      tc ≠ 0#64 → us.length = lps0.length → okVal us →
      v2NonIndTcAllocPostMem rt envRaw stRaw (blk + 400#64) tc H0 ext0 R_keep F_rest m1 →
      ∃ Fr, invH (fun i => us.getD i 0) tc H0 Fr .empty lps0 128 m1 ∧
        LiveFootprint H0 (HeapReach H0 (rcSupp R_keep)))
    (hExitInv : ∀ {tc r H_tc Fr lps0 m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps0.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps0 128 m2 →
      v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64) r H_tc m2)
    (hse : LiveExprIn H se sE) (hRse : HeapReach H (fun q => 0 < rest q) se)
    (hoe : oe = 0#64 ∨ (∃ oeV : LkExpr, LiveExprIn H oe oeV) ∧ HeapReach H (fun q => 0 < rest q) oe)
    (hlcS : lkExprLC sE) (htrS : TrExprS env lkenv lps .empty sE sortE')
    (hAllS : ∀ us, us.length = lps.length → okVal us →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty sE ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] x' sortE' ∧
      ∃ w : VLevel, w.eval (fun i => us.getD i 0) ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] sortE'
          (.sort w))
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td le errSlot m)
    (hQ : ∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
        (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData)
        (errOut : BitVec 32) (m' : Mem 64),
      ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
      ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
        ed' td' le errOut m' →
      (r ≠ 0#64 → ∃ (uE : LkLevel) (u' : VLevel),
        u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
        ∀ us, us.length = lps.length → okVal us →
          u'.eval (fun i => us.getD i 0) ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] x'
            (.sort u')) →
      Q (r, ()) m') :
    Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envRaw, 1#32, se, oe, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False) := by
  let ι := Option { us : List Nat // us.length = lps.length ∧ okVal us }
  haveI : Nonempty ι := ⟨none⟩
  let Qs : ι → Post [i64] := fun
    | none => fun (r, ()) m' =>
      ∃ H' ext' ex' hBag' ed' td' errOut,
        (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
         ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) ∧
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' ∧
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) ∧
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
          ed' td' le errOut m'
    | some ⟨us, _, _⟩ => fun (r, ()) m' =>
      r ≠ 0#64 →
        ∃ (H_end : LkHeapMap) (uE : LkLevel) (u' : VLevel),
          LkLiveHeapInv rt H_end m' ∧ u'.WF lps.length ∧
          LiveExprIn H_end r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
          u'.eval (fun i => us.getD i 0) ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] x'
            (.sort u')
  have hAll : ∀ i : ι, Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envRaw, 1#32, se, oe, opsRaw + 48#64, ()) m (Qs i) (fun _ _ _ _ => False) := by
    intro i; cases i with
    | none =>
      exact hSafe fun r H' ext' ex' hBag' ed' td' errOut m' hEd hle hRes hRun' =>
        ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRes, hRun'⟩
    | some uPkg =>
      rcases uPkg with ⟨us, hlen, hok⟩
      obtain ⟨hcohS, hx, w, hBw, hsT⟩ := hAllS us hlen hok
      obtain ⟨F_rest, hCtxNe, hStNe, henvNe, hOps48, hTc, hV2k, hFr, hEnvVer, hmS⟩ :=
        ad4_run_split_for_cic hRun
      let R_keep := bagAdd ex (bagAdd ed.bag (bagAdd hBag rest))
      refine hΨAd (v2NonInd_adEnsureSort_cic_sound deps api hL2Sub ro Ψ_tc Ψ1b
        hΨtcM hΨ1bLe hB (v := fun i => us.getD i 0)
        (okV := fun lps0 => ∃ us0, us0.length = lps0.length ∧ okVal us0 ∧
          (fun i => us.getD i 0) = fun i => us0.getD i 0)
        (R_keep := R_keep) (F_rest := F_rest) (invH := invH (fun i => us.getD i 0))
        hmE hCtxNe hStNe henvNe hOps48 hTc hV2k hFr hEnvVer hmS
        ⟨us, hlen, hok, rfl⟩ hlcS hcohS htrS hBw hx hsT (hTriad (fun i => us.getD i 0))
        (fun tc m1 htc0 hPost => by
          obtain ⟨Fr, hInv1, hfp⟩ := hEnterInv htc0 hlen hok hPost
          have hSub : ∀ q, 0 < rest q → rcSupp R_keep q := fun q hq => by
            dsimp only [rcSupp, R_keep, bagAdd]; omega
          exact ⟨H, HeapReach H (rcSupp R_keep), Fr, hInv1, hfp,
            heapReach_mono_roots hSub hRse,
            hoe.imp id fun h => heapReach_mono_roots hSub h.2, hse⟩)
        (fun tc r H_tc Fr m2 htc0 hInv2 => hExitInv htc0 hlen hok hInv2))
  refine hΨm _ _ _ _ _ _ _ (hΨA hAll) fun ⟨r, ⟨⟩⟩ m' hall => ?_
  obtain ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRes, hRun'⟩ := hall none
  refine hQ r H' ext' ex' hBag' ed' td' errOut m' hEd hle hRun' fun hr0 => ?_
  have hInv' := ad4_run_liveHeapInv hRun'
  obtain ⟨uE0', huE0'⟩ := hRes hr0
  obtain ⟨us0, hlen0, hok0⟩ := hNonEmpty lps
  obtain ⟨H_end0, uE0, u', hInvEnd0, hwfU, huE0, huL0, _, _⟩ :=
    hall (some ⟨us0, hlen0, hok0⟩) hr0
  have hEq0 : LkExpr.sort uE0' = LkExpr.sort uE0 :=
    v2Obs_liveHeapInv_expr_det hInv' hInvEnd0 huE0' huE0
  injection hEq0 with huEq0; subst huEq0
  refine ⟨uE0', u', hwfU, huE0', huL0, fun us hlen hok => ?_⟩
  obtain ⟨H_end1, uE1, u1', hInvEnd1, _, huE1, huL1, hBu1, hT1⟩ :=
    hall (some ⟨us, hlen, hok⟩) hr0
  have hEq1 : LkExpr.sort uE1 = LkExpr.sort uE0' :=
    v2Obs_liveHeapInv_expr_det hInvEnd1 hInv' huE1 huE0'
  injection hEq1 with huEq1; subst huEq1
  rw [huL0] at huL1; injection huL1 with hu'Eq; subst hu'Eq
  exact ⟨hBu1, hT1⟩

/-- **Fused Adapter 3/4 (`lk_sf_v2_ad_is_prop` on `v2AdAlignRunMem`, LIVE Mode-V):**
conjoins real-driver safety (`gfNi_mv_tc4_safe_pin.2.2.1`) with compiled 19-rule `CastB` CIC
soundness (`v2NonInd_adIsProp_cic_sound`)! -/
theorem gfNi_adIsProp_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} (Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {okVal : List Nat → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hΨAd : ∀ {xs m0 Q0 X0},
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32] xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad pIP [i64, i64, i32, i64, i64] [i32] xs m0 Q0 X0)
    {rest : Bag} {ty : BitVec 64} {tyE : LkExpr} {ty' : VExpr} {u : VLevel} {lps : List LkName}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i32]}
    (hSafe : ∀ {Q0 : Post [i32]},
      (∀ res H' ext' ex' hBag' ed' td' errOut m',
        ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
        ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          rest F_out H' ext' ex' hBag' ed' td' le errOut m' →
        Q0 (res, ()) m') →
      Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envRaw, 1#32, ty, opsRaw + 48#64, ()) m Q0 (fun _ _ _ _ => False))
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hTriad : ∀ (v : Nat → Nat) (tc : BitVec 64), tc ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ {tc H0 ext0 R_keep F_rest lps0 m1} {us : List Nat},
      tc ≠ 0#64 → us.length = lps0.length → okVal us →
      v2NonIndTcAllocPostMem rt envRaw stRaw (blk + 400#64) tc H0 ext0 R_keep F_rest m1 →
      ∃ Fr, invH (fun i => us.getD i 0) tc H0 Fr .empty lps0 128 m1 ∧
        LiveFootprint H0 (HeapReach H0 (rcSupp R_keep)))
    (hExitInv : ∀ {tc r H_tc Fr lps0 m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps0.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps0 128 m2 →
      v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64) r H_tc m2)
    (hty : LiveExprIn H ty tyE) (hRty : HeapReach H (fun q => 0 < rest q) ty)
    (hlcTy : lkExprLC tyE) (htrTy : TrExprS env lkenv lps .empty tyE ty')
    (hAllTy : ∀ us, us.length = lps.length → okVal us →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty tyE ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] ty'
        (.sort u))
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td le errSlot m)
    (hQ : ∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
        (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData)
        (errOut : BitVec 32) (m' : Mem 64),
      ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
      ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex' hBag' ed' td' le errOut m' →
      (res ≠ 0#32 → ∀ us, us.length = lps.length → okVal us →
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] ty'
          (.sort .zero)) →
      Q (res, ()) m') :
    Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
      (ctxRaw, envRaw, 1#32, ty, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False) := by
  let ι := Option { us : List Nat // us.length = lps.length ∧ okVal us }
  haveI : Nonempty ι := ⟨none⟩
  let Qs : ι → Post [i32] := fun
    | none => fun (res, ()) m' =>
      ∃ H' ext' ex' hBag' ed' td' errOut,
        (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
         ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) ∧
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' ∧
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          rest F_out H' ext' ex' hBag' ed' td' le errOut m'
    | some ⟨us, _, _⟩ => fun (r, ()) _ =>
      r ≠ 0#32 → HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] ty'
        (.sort .zero)
  have hAll : ∀ i : ι, Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
      (ctxRaw, envRaw, 1#32, ty, opsRaw + 48#64, ()) m (Qs i) (fun _ _ _ _ => False) := by
    intro i; cases i with
    | none =>
      exact hSafe fun res H' ext' ex' hBag' ed' td' errOut m' hEd hle hRun' =>
        ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRun'⟩
    | some uPkg =>
      rcases uPkg with ⟨us, hlen, hok⟩
      obtain ⟨hcohTy, hTyS⟩ := hAllTy us hlen hok
      obtain ⟨F_rest, hCtxNe, hStNe, henvNe, hOps48, hTc, hV2k, hFr, hEnvVer, hmS⟩ :=
        ad4_run_split_for_cic hRun
      let R_keep := bagAdd ex (bagAdd ed.bag (bagAdd hBag rest))
      refine hΨAd (v2NonInd_adIsProp_cic_sound deps api hL2Sub ro Ψ_tc Ψ1b
        hΨtcM hΨ1bLe hB (v := fun i => us.getD i 0)
        (okV := fun lps0 => ∃ us0, us0.length = lps0.length ∧ okVal us0 ∧
          (fun i => us.getD i 0) = fun i => us0.getD i 0)
        (R_keep := R_keep) (F_rest := F_rest) (invH := invH (fun i => us.getD i 0))
        hmE hCtxNe hStNe henvNe hOps48 hTc hV2k hFr hEnvVer hmS
        ⟨us, hlen, hok, rfl⟩ hlcTy hcohTy htrTy hTyS (hTriad (fun i => us.getD i 0))
        (fun tc m1 htc0 hPost => by
          obtain ⟨Fr, hInv1, hfp⟩ := hEnterInv htc0 hlen hok hPost
          have hSub : ∀ q, 0 < rest q → rcSupp R_keep q := fun q hq => by
            dsimp only [rcSupp, R_keep, bagAdd]; omega
          exact ⟨H, HeapReach H (rcSupp R_keep), Fr, hInv1, hfp,
            heapReach_mono_roots hSub hRty, hty⟩)
        (fun tc H_tc Fr m2 htc0 hInv2 => hExitInv htc0 hlen hok hInv2))
  refine hΨm _ _ _ _ _ _ _ (hΨA hAll) fun ⟨res, ⟨⟩⟩ m' hall => ?_
  obtain ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRun'⟩ := hall none
  exact hQ res H' ext' ex' hBag' ed' td' errOut m' hEd hle hRun'
    fun hne us hlen hok => hall (some ⟨us, hlen, hok⟩) hne

/-- **Fused Adapter 4/4 (`lk_sf_v2_ad_is_def_eq` on `v2AdAlignRunMem`, LIVE Mode-V):**
conjoins real-driver safety (`gfNi_mv_tc4_safe_pin.2.2.2`) with compiled 19-rule `CastB` CIC
soundness (`v2NonInd_adIsDefEq_cic_sound`)! -/
theorem gfNi_adIsDefEq_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} (Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {okVal : List Nat → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hΨAd : ∀ {xs m0 Q0 X0},
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32] xs m0 Q0
        (fun _ _ _ _ => False) →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32] xs m0 Q0 X0)
    {rest : Bag} {t s : BitVec 64} {tE sE : LkExpr} {t' s' : VExpr} {lps : List LkName}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i32]}
    (hSafe : ∀ {Q0 : Post [i32]},
      (∀ res H' ext' ex' hBag' ed' td' errOut m',
        ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
        ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          rest F_out H' ext' ex' hBag' ed' td' le errOut m' →
        Q0 (res, ()) m') →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, 1#32, t, s, opsRaw + 48#64, ()) m Q0 (fun _ _ _ _ => False))
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hTriad : ∀ (v : Nat → Nat) (tc : BitVec 64), tc ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ {tc H0 ext0 R_keep F_rest lps0 m1} {us : List Nat},
      tc ≠ 0#64 → us.length = lps0.length → okVal us →
      v2NonIndTcAllocPostMem rt envRaw stRaw (blk + 400#64) tc H0 ext0 R_keep F_rest m1 →
      ∃ Fr, invH (fun i => us.getD i 0) tc H0 Fr .empty lps0 128 m1 ∧
        LiveFootprint H0 (HeapReach H0 (rcSupp R_keep)))
    (hExitInv : ∀ {tc r H_tc Fr lps0 m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps0.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps0 128 m2 →
      v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64) r H_tc m2)
    (ht : LiveExprIn H t tE) (hRt : HeapReach H (fun q => 0 < rest q) t)
    (hs : LiveExprIn H s sE) (hRs : HeapReach H (fun q => 0 < rest q) s)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (htrT : TrExprS env lkenv lps .empty tE t') (htrS : TrExprS env lkenv lps .empty sE s')
    (hAllTS : ∀ us, us.length = lps.length → okVal us →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty tE ∧
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty sE ∧
      ∃ w u : VLevel, w.eval (fun i => us.getD i 0) ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] t'
          (.sort w) ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] s'
          (.sort u))
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td le errSlot m)
    (hQ : ∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
        (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData)
        (errOut : BitVec 32) (m' : Mem 64),
      ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
      ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex' hBag' ed' td' le errOut m' →
      (res ≠ 0#32 → ∀ us, us.length = lps.length → okVal us →
        ∃ u' : VLevel, u'.eval (fun i => us.getD i 0) ≤ 8 ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] t' s'
            (.sort u')) →
      Q (res, ()) m') :
    Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
      (ctxRaw, envRaw, 1#32, t, s, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False) := by
  let ι := Option { us : List Nat // us.length = lps.length ∧ okVal us }
  haveI : Nonempty ι := ⟨none⟩
  let Qs : ι → Post [i32] := fun
    | none => fun (res, ()) m' =>
      ∃ H' ext' ex' hBag' ed' td' errOut,
        (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
         ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) ∧
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' ∧
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          rest F_out H' ext' ex' hBag' ed' td' le errOut m'
    | some ⟨us, _, _⟩ => fun (r, ()) _ =>
      r ≠ 0#32 → ∃ u' : VLevel, u'.eval (fun i => us.getD i 0) ≤ 8 ∧
        IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] t' s'
          (.sort u')
  have hAll : ∀ i : ι, Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
      (ctxRaw, envRaw, 1#32, t, s, opsRaw + 48#64, ()) m (Qs i) (fun _ _ _ _ => False) := by
    intro i; cases i with
    | none =>
      exact hSafe fun res H' ext' ex' hBag' ed' td' errOut m' hEd hle hRun' =>
        ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRun'⟩
    | some uPkg =>
      rcases uPkg with ⟨us, hlen, hok⟩
      obtain ⟨hcohT, hcohS, w, u, hBw, htW, hsU⟩ := hAllTS us hlen hok
      obtain ⟨F_rest, hCtxNe, hStNe, henvNe, hOps48, hTc, hV2k, hFr, hEnvVer, hmS⟩ :=
        ad4_run_split_for_cic hRun
      let R_keep := bagAdd ex (bagAdd ed.bag (bagAdd hBag rest))
      refine hΨAd (v2NonInd_adIsDefEq_cic_sound deps api hL2Sub ro Ψ_tc Ψ1b
        hΨtcM hΨ1bLe hB (v := fun i => us.getD i 0)
        (okV := fun lps0 => ∃ us0, us0.length = lps0.length ∧ okVal us0 ∧
          (fun i => us.getD i 0) = fun i => us0.getD i 0)
        (R_keep := R_keep) (F_rest := F_rest) (invH := invH (fun i => us.getD i 0))
        hmE hCtxNe hStNe henvNe hOps48 hTc hV2k hFr hEnvVer hmS
        ⟨us, hlen, hok, rfl⟩ hlcT hlcS hcohT hcohS htrT htrS hBw htW hsU
        (hTriad (fun i => us.getD i 0))
        (fun tc m1 htc0 hPost => by
          obtain ⟨Fr, hInv1, hfp⟩ := hEnterInv htc0 hlen hok hPost
          have hSub : ∀ q, 0 < rest q → rcSupp R_keep q := fun q hq => by
            dsimp only [rcSupp, R_keep, bagAdd]; omega
          exact ⟨H, HeapReach H (rcSupp R_keep), Fr, hInv1, hfp,
            heapReach_mono_roots hSub hRt, heapReach_mono_roots hSub hRs, ht, hs⟩)
        (fun tc H_tc Fr m2 htc0 hInv2 => hExitInv htc0 hlen hok hInv2))
  refine hΨm _ _ _ _ _ _ _ (hΨA hAll) fun ⟨res, ⟨⟩⟩ m' hall => ?_
  obtain ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRun'⟩ := hall none
  exact hQ res H' ext' ex' hBag' ed' td' errOut m' hEd hle hRun'
    fun hne us hlen hok => hall (some ⟨us, hlen, hok⟩) hne

end

#assert_std3 gfNi_adCheck_sound
#assert_std3 gfNi_adEnsureSort_sound
#assert_std3 gfNi_adIsProp_sound
#assert_std3 gfNi_adIsDefEq_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndCloseAd4
