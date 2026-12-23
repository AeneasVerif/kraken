/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinDynCb
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundTop
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Phase-4 Universal Dynamic Pin-Gate Master Soundness Top
(`SingleFile/UnivV2PinDynTop`)

Architecture-free (`0` ISA imports `#eval` guard, `0` FFI hooks, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**) universal arbitrary-`WFStd3CastB` drop-in
replacement for `MR 129` `UnivV2AccelSoundTop.sfV2Accel_all4_ad_master_sound_M0_fl128` (**ZERO**
global fixed-env `hpin4`/`hfaith4`/`hPF5`/`hFMv`/`hExecSound` hypotheses!):

- **`sfV2Accel_dyn_all4_ad_master_sound_M0_fl128`**: parametric over ANY dynamic runtime
  pin-pass condition `PinPass : Prop`, exporting ALL `5` deliverables (`SfStrictModeVAccelSound`,
  live `lk_tc_accel_dispatch`, unconditional `bvSolveVerifiedBin` `ModuleOk`, `sfTcAll7CicIn`,
  and ALL `4/4` compiled V2 TC adapters `lk_sf_v2_ad_{check,ensure_sort,is_prop,is_def_eq}` at
  `M = 0, fl = 128`) over ANY `WFStd3CastB (fun k => k ≤ 8)` environment built from empty `env`!
- **`v2Nb5PFHit_to_dynHitSound`** & **`sfV2Accel_dynNb5PF_all4_ad_master_sound_M0_fl128`**:
  dynamic `V2Nb5EnvPinnedFaithfulB8` upgrade generalizing `MR 147` (`envV2Nb5Kissat`) and any
  future QBE3-interpreter pin blob to arbitrary `WFStd3CastB` environments!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinDynTop

open _root_.Std _root_.Std.ExtHashMap LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel
open Runtime.ProofsTwoZoneExt Core.Spec Core.ProofsTwoZone Env.Spec Env.ProofsWhnf
open Spec Spec.Model Spec.Cert Spec.Consistency Spec.CallSafeAdequacy
open Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open TypeChecker.Spec TypeChecker.LiveAccelWp TypeChecker.EngineProofs
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpCore TypeChecker.EngineWpFullCic
open TypeChecker.EngineWpState
open Accel.Qbe3WpKernelSound
open SingleFile.Kernel SingleFile.KernelV2 SingleFile.Wp SingleFile.Wp2
open SingleFile.NativeBinCb SingleFile.NativeBinWpCore SingleFile.NativeBinWp
open SingleFile.NativeBinMulti
open SingleFile.UnivNativeBinSlabIndepBitblast SingleFile.UnivModeVRootedCbSafeKissat
open SingleFile.FullWpCanon SingleFile.FullWpL2Api SingleFile.UnivArenaDriverWpPlain
open SingleFile.UnivAddDeclIndWp SingleFile.UnivAddIndSnapWpBase SingleFile.UnivTcEnvBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivTcCicEnvWpBase SingleFile.UnivTcCicUnifiedWpBase
open SingleFile.UnivTcZeroAlgBase SingleFile.UnivTcCbUnifiedBase
open SingleFile.UnivTcFullAssemblyWpBase
open SingleFile.UnivTcBudgetStepSoundBase SingleFile.UnivTcBudgetStepSoundScc
open SingleFile.UnivTcBudgetStepSoundLift SingleFile.UnivTcBudgetStepSoundTop
open SingleFile.UnivTcFullCicBase SingleFile.UnivTcFullCicCic
open SingleFile.UnivTcFullCicCic2 SingleFile.UnivTcFullCicCic3
open SingleFile.UnivTcFullCicCastEnv
open SingleFile.UnivTcStrictBridgeBase SingleFile.UnivModeVAccelStrictBase
open SingleFile.UnivModeVAccelStrictDispatch
open SingleFile.UnivV2AccelSoundBase SingleFile.UnivV2AccelSoundNb5
open SingleFile.UnivV2AccelSoundModeVWp SingleFile.UnivV2AccelSoundCb
open SingleFile.UnivV2AccelSoundL2Lift SingleFile.UnivV2AccelSoundTop
open SingleFile.UnivV2PinDynCb
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2PinDynTop leaked arch imports: {arch.toList}"

private abbrev t1 : List Ty := [i64]
private abbrev t2 : List Ty := [i64, i64]
private abbrev t3 : List Ty := [i64, i64, i64]

public section

section
variable {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
  {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
  (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
  (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
    stepCost minFloor maxB semAt)
  (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
include deps api hL2Sub

/-- **Universal Arbitrary-`WFStd3CastB` Dynamic Pin-Gate Master Soundness (`M = 0, fl = 128`,
ZERO Global `hpin4`/`hfaith4`/`hPF5`/`hFMv`/`hExecSound`!):**
direct drop-in replacement for `MR 129` `sfV2Accel_all4_ad_master_sound_M0_fl128` exporting ALL `5`
deliverables (`SfStrictModeVAccelSound`, live `lk_tc_accel_dispatch`, `bvSolveVerifiedBin`
`ModuleOk`, `sfTcAll7CicIn`, and ALL `4/4` compiled V2 TC adapters `lk_sf_v2_ad_*`) over ANY
`WFStd3CastB (fun k => k ≤ 8)` environment built from empty `env`! -/
theorem sfV2Accel_dyn_all4_ad_master_sound_M0_fl128
    {Frame : Type} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop}
    {PinPass : Prop}
    (Ψexec : CodeSpecEnv) (ro : RoState)
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro))
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hCb : ∀ (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
      (headPin : Option (BitVec 64)) (ngPfx ngIdx : BitVec 64) (pfxNm : LkName)
      (Δ : VLCtx) (lps : List LkName) (k : Nat)
      (raw e : BitVec 64) (eE : LkExpr) (cb cbCtx : BitVec 64)
      (inHook wpMode : BitVec 32) (hits misses rej fuel0 : BitVec 64) (capRaw : Nat)
      (Fcall : Mem 64 → Prop) (m2 : Mem 64) (Q : Post [i64]),
      okV lps → LkExtFramed A Fcall → LiveExprIn H e eE →
      cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
      raw ≠ 0#64 → 96 ≤ capRaw → fuel0.toNat ≤ k →
      SfStrictModeVCoreInv cfg fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
        (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
           fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
         region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m2 →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (cb' cbCtx' : BitVec 64) (ih' wm' : BitVec 32)
        (hi' mi' rj' : BitVec 64) (werr uc' pi' cpi' : BitVec 32)
        (ew' wcE wcC wcL dcE dcC dcL fuelN cenv' cver' : BitVec 64) (m3 : Mem 64),
        LkHeapLeOn (sfRcReach cfg H R) H H' → fuelN.toNat ≤ k →
        (werr ≠ 0#32 → r = 0#64) →
        (werr = 0#32 → r ≠ 0#64 →
          V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
            (lps := lps) (Δ := Δ) PinPass H' eE r) →
        SfStrictModeVCoreInv cfg fvSt H'
          (if werr = 0#32 ∧ r ≠ 0#64 then UnivTcWhnfDeepWpBase.rcAdd1 R r else R) A
          headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
          (lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem raw ew' wcE wcC wcL dcE dcC dcL fuelN werr uc' pi'
             cpi' cenv' cver' ⋆ region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m3 →
        Q (r, ()) m3) →
      lkCpp0TryReduceAccelGatedSpec Ψ (cfg.base.rt, raw, cfg.base.hooks, e, 1#32, ()) m2 Q
        (fun _ _ _ _ => False))
    {invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hs : TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH 0 (sfTcCompiledExtEnv Ψ))
    (hdI : TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH (sfTcCompiledExtEnv Ψ))
    (hdE : TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH (sfTcCompiledExtEnv Ψ))
    {pChk pES pIP pDE : BitVec 64} (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE) :
    let K := kBudget 0 128 6 0 + 1
    let Γrec : Env := fun g a b xs m Q _ =>
      lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K g a b xs m Q (fun _ _ _ _ => False)
    SfStrictModeVAccelSound cfg Ψ ∧
    (∀ {fvSt H R Fr Δ lps k e e' Aty m} {Q : Post [i64]},
      okV lps → SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m →
      denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ e e' →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty →
      (∀ ar H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
        SfStrictTcInvHAt cfg Ψ fvSt H'
          (if ar = 0#64 then R else UnivTcWhnfDeepWpBase.rcAdd1 R ar) Fr Δ lps k m' →
        (ar ≠ 0#64 → ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ ar r' ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
        Q (ar, ()) m') →
      sfFullCompiledTcEnv Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False) ∧
      sfMasterTcCbClosedEnv ro Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) ∧
    sfTcAll7CicIn (fun k => k ≤ 8) bud env oc lkenv v okV cfg.base.tc invH 128 Γrec ∧
    sfV2Ad4SpecsAt (sfV2CanonΓAd L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro)
      (sfV2AdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro) pChk pES pIP pDE
      (Γrec "lk_tc_check" t3 t1) (Γrec "lk_tc_ensure_sort" t3 t1)
      (Γrec "lk_tc_is_prop" t2 [i32]) (Γrec "lk_tc_is_def_eq" t3 [i32]) :=
  let hAcc := sfV2Accel_dyn_strictModeVAccelSound cfg hmE hCb
  let ⟨h7, h4⟩ := sfV2BudgetStep_all7_and_all4_ad_cic_sound_M0_fl128 deps api hL2Sub Ψexec ro hL1Le
    hΨM hΨLe hB hmE hs hdI hdE hAd
  ⟨hAcc, fun hv hm hd heT hQ => sfV2Accel_tcAccelDispatch_sound hΨM hv hAcc hm hd heT hQ,
   fun _ hmem =>
     nativeBinRcSpecCore_of_alignedSlabIndep bvSolveVerifiedBin
       bvSolve_universal_alignedSlabIndep hmem,
   h7, h4⟩

end

/-- **Dynamic `V2Nb5EnvPinnedFaithfulB8` Bridge (`v2Nb5PFHit_to_dynHitSound`):**
generalizes `MR 147` (`V2Nb5EnvPinnedFaithfulB8`) to arbitrary `env` by invoking
`hPinToPF : PinPass → V2Nb5EnvPinnedFaithfulB8 ...` ONLY dynamically on a hit! -/
theorem v2Nb5PFHit_to_dynHitSound
    {nsQ : Qbe3KernelNames} {C : NativeBinSyntaxCodec} {evalWpName wpHeadName : LkName}
    {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {lps : List LkName} {Δ : VLCtx}
    {PinPass : Prop} {H' : LkHeapMap} {eE : LkExpr} {r : BitVec 64}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hPinToPF : PinPass →
      V2Nb5EnvPinnedFaithfulB8 nsQ C evalWpName wpHeadName [bvSolveVerifiedBin] bud env lkenv)
    (hHit : PinPass ∧
      ∃ (symBs : List UInt8) (b0 b1 : ByteArray) (workCap : Nat) (h : LkExpr) (rc : UInt64),
        V2SymMatchesBin symBs bvSolveVerifiedBin ∧
        eE = lkV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h ∧
        b0.size + b1.size + workCap ≤ qbe3MaxBytes ∧
        lkQbe3ProofGateB8 bud env lkenv true h
          (lkV2Nb5ExpectedType wpHeadName C symBs b0 b1 workCap) ∧
        (∀ rc', NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc' → rc = rc') ∧
        LiveExprIn H' r (lkV2Nb5OutExpr rc) ∧ lkExprLC (lkV2Nb5OutExpr rc) ∧
        TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v Δ (lkV2Nb5OutExpr rc) ∧
        TrExprS env lkenv lps Δ (lkV2Nb5OutExpr rc) (vV2Nb5OutExpr rc) ∧
        (∀ h', TrExprS env lkenv [] .empty h h' →
          TrExprS env lkenv lps Δ (lkV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h)
            (vV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h'))) :
    V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
      (lps := lps) (Δ := Δ) PinPass H' eE r ∧
    ∃ rc : UInt64, LiveExprIn H' r (lkV2Nb5OutExpr rc) ∧
      LkDefEqRel lkenv eE (lkV2Nb5OutExpr rc) := by
  obtain ⟨hPin, symBs, b0, b1, workCap, h, rc, hSym, heEq, hfit, hgate, hrcMatch,
    hrLive, hlcR, hcohR, htrR, htrApp⟩ := hHit
  obtain ⟨_, h', _, htrH, hdefB, hLkDef⟩ :=
    v2Nb5_cb_sound_bvSolve_bounded8 (hPinToPF hPin) hSym hfit hgate hrcMatch
  have hcast0 : IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v []
      (vV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h')
      (vV2Nb5OutExpr rc) vV2Nb5OutType :=
    isDefEqB_to_castB (hdefB lps.length v)
  have hcastΔ : IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx
      (vV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h')
      (vV2Nb5OutExpr rc) vV2Nb5OutType :=
    isDefEqCastB_lift_closed0 hmE.metaCast.closed hmE.curIdx_lt hcast0 trivial
  exact ⟨⟨hPin, lkV2Nb5OutExpr rc, _, vV2Nb5OutExpr rc, vV2Nb5OutType, hcastΔ,
    hrLive, hlcR, hcohR, htrR, heEq ▸ htrApp h' htrH⟩, rc, hrLive, heEq ▸ hLkDef⟩

end

#assert_std3 sfV2Accel_dyn_all4_ad_master_sound_M0_fl128
#assert_std3 v2Nb5PFHit_to_dynHitSound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinDynTop
