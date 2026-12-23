/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinDynTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinDynSem
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsAccel
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Phase-4 Concrete Kissat `mv_kissat_cic` & `V2Nb5` Dynamic Master Soundness
(`SingleFile/UnivV2PinDynKissat`)

Architecture-free (`0` ISA imports `#eval` guard, `0` FFI hooks, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**) concrete universal instantiations of
`UnivV2PinDynTop.sfV2Accel_dyn_all4_ad_master_sound_M0_fl128` (**ZERO** global
`hpin4`/`hfaith4`/`hPF5`/`hFMv`/`hExecSound` hypotheses!):

1. **`V2MvKissatCicHitB8`** & **`v2MvKissatCicHitB8_to_dynHitSound`**:
   for ANY `WFStd3CastB (fun k => k ≤ 8)` + `TrEnvCastB` environment `(env, lkenv)`, any 5-arg
   hit dynamically passing `mv_kissat_cic`'s 12 pins (`workCap = 8192`, `stubRet = 20`) forces
   `b0 = kissatUnsatBA ∧ b1 = kissatFuelBA ∧ workCap = 8192`, pins `rc = 20#64` via `MR 105`
   `bvSolve_kissatUnsat_alignedSlabIndep_20`, and proves BOTH `V2DynHitSoundB8` (`IsDefEqCastB`)
   AND `LkDefEqRel lkenv eE (.lit (.natVal 20))`!
2. **`sfV2Accel_mvKissatCic_all4_ad_master_sound_M0_fl128`**:
   universal arbitrary-`WFStd3CastB` instantiation of ALL `5` deliverables of `MR 129` on
   CIC-faithful `mv_kissat_cic` (`0` global `hpin4`/`hfaith4`/`hPF5`/`hFMv`/`hExecSound`!).
3. **`sfV2Accel_dynNb5PF_all4_ad_master_sound_M0_fl128`**:
   universal arbitrary-`WFStd3CastB` instantiation of ALL `5` deliverables of `MR 129` for any
   pin blob whose dynamic `PinPass` entails `V2Nb5EnvPinnedFaithfulB8` (generalizing `MR 147`
   `envV2Nb5Kissat` dynamically!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinDynKissat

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
open SingleFile.NativeBinMulti SingleFile.KissatWitness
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
open SingleFile.UnivMetaIndPreserveWitness
open SingleFile.UnivKissatGEnvEnv SingleFile.UnivKissatGEnvTrEnv
open SingleFile.UnivKissat10ModeVStepsAccel
open SingleFile.UnivV2AccelSoundBase SingleFile.UnivV2AccelSoundNb5
open SingleFile.UnivV2AccelSoundModeVWp SingleFile.UnivV2AccelSoundCb
open SingleFile.UnivV2AccelSoundL2Lift SingleFile.UnivV2AccelSoundTop
open SingleFile.UnivV2PinDynSem SingleFile.UnivV2PinDynCb SingleFile.UnivV2PinDynTop
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2PinDynKissat leaked arch imports: {arch.toList}"

private theorem hasTypeCastB_trNatLit_ks {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat} {Γ : List VExpr}
    (hNat : VEnvHasNatRec1 bud env) (n : Nat) :
    HasTypeCastB (fun k => k ≤ 8) bud env oc U v Γ (trNatLit n) (.const vNameNat []) := by
  induction n with
  | zero =>
    exact .constDF hNat.2.1 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      hNat.2.2.2.2.2.2.2.1
  | succ k ih =>
    have hSc : HasTypeCastB (fun k => k ≤ 8) bud env oc U v Γ (.const vNameNatSucc [])
        (.forallE (.const vNameNat []) (.const vNameNat [])) :=
      .constDF hNat.2.2.1 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
        hNat.2.2.2.2.2.2.2.2.1
    exact .appDF hSc ih

private theorem hasTypeCastB_vBAExpr_ks {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat} {Γ : List VExpr}
    (hNat : VEnvHasNatRec1 bud env) (hBa : VEnvHasByteArrayRec1 bud env) (n : Nat) :
    HasTypeCastB (fun k => k ≤ 8) bud env oc U v Γ (vBAExpr n) (.const vNameByteArray []) := by
  have hMk : HasTypeCastB (fun k => k ≤ 8) bud env oc U v Γ (.const vNameByteArrayMk [])
      (.forallE (.const vNameNat []) (.const vNameByteArray [])) :=
    .constDF hBa.2.2.1 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      hBa.2.2.2.2.2.2.2.1
  exact .appDF hMk (hasTypeCastB_trNatLit_ks hNat n)

private theorem hasTypeCastB_trNatLit_u64_ks {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat} {Γ : List VExpr}
    {symIdx : VExpr} {b0Nat b1Nat workCap : Nat}
    (hNat : VEnvHasNatRec1 bud env)
    (hWp : VEnvHasNativeBinWpRec0 bud env symIdx b0Nat b1Nat workCap) (n : Nat) :
    HasTypeCastB (fun k => k ≤ 8) bud env oc U v Γ (trNatLit n) (.const vNameUInt64W []) := by
  have hU64EqNat : IsDefEqCastB (fun k => k ≤ 8) bud env oc U v Γ
      (.const vNameUInt64W []) (.const vNameNat []) (.sort (.succ .zero)) := by
    have hEx := IsDefEqCastB.extra (InBound := fun k => k ≤ 8) (bud := bud) (env := env)
      (oneCtor := oc) (U := U) (v := v) (Γ := Γ) (ls := []) hWp.2.2.2.1 rfl
      (fun _ h => nomatch h) (by simpa using hWp.2.2.2.2.2.2.2.2.2.1)
    simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using hEx
  exact .defeq (u := .succ .zero) (by simp [VLevel.eval]) (.symm hU64EqNat)
    (hasTypeCastB_trNatLit_ks hNat n)

private abbrev t1 : List Ty := [i64]
private abbrev t2 : List Ty := [i64, i64]
private abbrev t3 : List Ty := [i64, i64, i64]

public section

/-- **Concrete `mv_kissat_cic` (`workCap = 8192`, `stubRet = 20`) Dynamic 5-Arg Hit Witness
(`V2MvKissatCicHitB8`, pure `def`, `0` Open Structures!):**
captures the exact runtime postcondition of `lk_sf_v2_native_bin5_cb` when `lk_sf_verify_env_pinned`
returns `1#32` against CIC-faithful `mv_kissat_cic`'s 12 pins on ANY `WFStd3CastB` + `TrEnvCastB`
environment — ALL 12-pin & environment properties live strictly inside the hit witness (**ZERO**
global hypotheses on `env`!). -/
@[expose] def V2MvKissatCicHitB8 (C : NativeBinSyntaxCodec)
    (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) (lps : List LkName) (Δ : VLCtx)
    (symIdx : VExpr) (H' : LkHeapMap) (eE : LkExpr) (r : BitVec 64) : Prop :=
  lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) ∧
  VEnvHasNatRec1 bud env ∧
  VEnvHasByteArrayRec1 bud env ∧
  VEnvHasNativeBinWpRec0 bud env symIdx kissatUnsatProgNat kissatFuelNat kissatWorkCap8K ∧
  symIdx.ClosedN 0 ∧
  HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] symIdx (.const vNameString []) ∧
  bud.okDefEq (vEvalBinDf 20) [] ∧
  ∃ (symBs : List UInt8) (b0 b1 : ByteArray) (workCap : Nat) (h : LkExpr) (rc : UInt64),
    V2SymMatchesBin symBs bvSolveVerifiedBin ∧
    eE = lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") C symBs b0 b1 workCap h ∧
    HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] (trStrLit symBs)
      (.const vNameString []) ∧
    HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx (trStrLit symBs)
      (.const vNameString []) ∧
    (∃ h', TrExprS env lkenv [] .empty h h' ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] h'
        (VExpr.apps (.const vNameNativeBinWp [])
          [trStrLit symBs, vBAExpr (encodeBytes b0.data.toList),
           vBAExpr (encodeBytes b1.data.toList), trNatLit workCap]) ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx h'
        (VExpr.apps (.const vNameNativeBinWp [])
          [trStrLit symBs, vBAExpr (encodeBytes b0.data.toList),
           vBAExpr (encodeBytes b1.data.toList), trNatLit workCap])) ∧
    (∀ rc', NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc' → rc = rc') ∧
    LiveExprIn H' r (lkV2Nb5OutExpr rc) ∧ lkExprLC (lkV2Nb5OutExpr rc) ∧
    TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v Δ (lkV2Nb5OutExpr rc) ∧
    TrExprS env lkenv lps Δ (lkV2Nb5OutExpr rc) (vV2Nb5OutExpr rc) ∧
    (∀ h', TrExprS env lkenv [] .empty h h' →
      TrExprS env lkenv lps Δ
        (lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") C symBs b0 b1 workCap h)
        (VExpr.apps (.const vNameEvalNativeBinRc [])
          [trStrLit symBs, vBAExpr (encodeBytes b0.data.toList),
           vBAExpr (encodeBytes b1.data.toList), trNatLit workCap, h']))

/-- **Dynamic `mv_kissat_cic` 12-Pin Hit → `V2DynHitSoundB8` + `LkDefEqRel` Bridge:**
for ANY `WFStd3CastB (fun k => k ≤ 8)` + `TrEnvCastB` environment `(env, lkenv)` (`0` global
`hpin4`/`hfaith4`/`hPF5`/`hFMv`!), any `V2MvKissatCicHitB8` hit forces
`b0 = kissatUnsatBA ∧ b1 = kissatFuelBA ∧ workCap = kissatWorkCap8K`, pins `rc = 20#64` via
`MR 105` `bvSolve_kissatUnsat_alignedSlabIndep_20`, and proves BOTH `V2DynHitSoundB8`
(`IsDefEqCastB`) AND `LkDefEqRel lkenv eE (.lit (.natVal 20))`! -/
theorem v2MvKissatCicHitB8_to_dynHitSound
    {C : NativeBinSyntaxCodec} {budSub bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {lps : List LkName} {Δ : VLCtx} {symIdx : VExpr}
    {H' : LkHeapMap} {eE : LkExpr} {r : BitVec 64}
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hHit : V2MvKissatCicHitB8 C bud env oc lkenv v lps Δ symIdx H' eE r) :
    V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
      (lps := lps) (Δ := Δ) (lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20)) H' eE r ∧
    LkDefEqRel lkenv eE (.lit (.natVal 20)) := by
  obtain ⟨hPins, hNat, hBa, hWp, hSymCl, hSymIdxTy, hOkDf20,
    symBs, b0, b1, workCap, h, rc, _, heEq, hSymArg0, hSymArgΔ, ⟨h', htrH, hPrf0, hPrfΔ⟩,
    hrcMatch, hrLive, hlcR, hcohR, htrR, htrApp⟩ := hHit
  have hrc20 : rc = 20 := by
    obtain ⟨hb0, hb1, hw⟩ := nativeBinWp_bytes_unique_of_wfStd3CastB hTr.wf_cast hNat hBa hWp
      hSymCl hSymIdxTy hSymArg0 hPrf0
    have hsi : NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap 20 := by
      rw [hb0, hb1, hw]
      exact bvSolve_kissatUnsat_alignedSlabIndep_20
    exact hrcMatch 20 hsi
  subst hrc20
  have hDefCast : IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx
      (VExpr.apps (.const vNameEvalNativeBinRc [])
        [trStrLit symBs, vBAExpr (encodeBytes b0.data.toList),
         vBAExpr (encodeBytes b1.data.toList), trNatLit workCap, h'])
      (trNatLit 20) (.const vNameNat []) :=
    v2Nb5_evalNativeBinRc_delta_beta_castB hTr hNat hWp hPins hOkDf20 hSymArgΔ
      (hasTypeCastB_vBAExpr_ks hNat hBa _) (hasTypeCastB_vBAExpr_ks hNat hBa _)
      (hasTypeCastB_trNatLit_u64_ks hNat hWp _) hPrfΔ
  have hLkDef : LkDefEqRel lkenv eE (.lit (.natVal 20)) := by
    rw [heEq]
    exact v2Nb5_evalNativeBinRc_lkDefEqRel hPins _ _ _ _ _
  refine ⟨⟨hPins, lkV2Nb5OutExpr 20, _, vV2Nb5OutExpr 20, .const vNameNat [], ?_,
    hrLive, hlcR, hcohR, htrR, heEq ▸ htrApp h' htrH⟩, hLkDef⟩
  simpa [vV2Nb5OutExpr] using hDefCast

section
variable {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
  {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
  (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
  (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
    stepCost minFloor maxB semAt)
  (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
include deps api hL2Sub

/-- **Concrete Universal `mv_kissat_cic` (`workCap = 8192`, `stubRet = 20`, 12 Pins) Master
Soundness (`M = 0, fl = 128`, ZERO Global `hpin4`/`hfaith4`/`hPF5`/`hFMv`/`hExecSound`!):**
for **ANY** `WFStd3CastB (fun k => k ≤ 8)` + `TrEnvCastB` environment `(env, lkenv)` built from
empty `env`, discharges ALL `5` deliverables of `MR 129` dynamically using `mv_kissat_cic`'s 12
pins and `MR 105` `bvSolve_kissatUnsat_alignedSlabIndep_20`! -/
theorem sfV2Accel_mvKissatCic_all4_ad_master_sound_M0_fl128
    {Frame : Type} {C : NativeBinSyntaxCodec} {budSub bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop} {symIdx : VExpr}
    (Ψexec : CodeSpecEnv) (ro : RoState)
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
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
          V2MvKissatCicHitB8 C bud env oc lkenv v lps Δ symIdx H' eE r) →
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
  sfV2Accel_dyn_all4_ad_master_sound_M0_fl128 deps api hL2Sub
    (PinPass := lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20)) Ψexec ro cfg hL1Le hΨM
    hΨLe hB hmE
    (fun fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e eE cb cbCtx inHook wpMode hits
        misses rej fuel0 capRaw Fcall m2 Q hv hFr he hcb0 hwp0 hin0 hraw0 h96 hfl0 hCore hQ =>
      hCb fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e eE cb cbCtx inHook wpMode hits
        misses rej fuel0 capRaw Fcall m2 Q hv hFr he hcb0 hwp0 hin0 hraw0 h96 hfl0 hCore
        fun r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
            fuelN cenv' cver' m3 hle hflN herr hhit hCore' =>
          hQ r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
            fuelN cenv' cver' m3 hle hflN herr
            (fun hw0 hr0 => (v2MvKissatCicHitB8_to_dynHitSound hTr (hhit hw0 hr0)).1) hCore')
    hs hdI hdE hAd

/-- **Dynamic `V2Nb5EnvPinnedFaithfulB8` Master Soundness (`M = 0, fl = 128`, ZERO Global
`hpin4`/`hfaith4`/`hPF5`/`hFMv`/`hExecSound`!):**
plugs ANY pin blob whose dynamic `PinPass` entails `V2Nb5EnvPinnedFaithfulB8` (such as `MR 147`'s
`envV2Nb5Kissat` or a future full QBE3-interpreter pin blob) directly into ALL `5` deliverables
of `MR 129`! -/
theorem sfV2Accel_dynNb5PF_all4_ad_master_sound_M0_fl128
    {Frame : Type} {nsQ : Qbe3KernelNames} {C : NativeBinSyntaxCodec}
    {evalWpName wpHeadName : LkName} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop} {PinPass : Prop}
    (Ψexec : CodeSpecEnv) (ro : RoState)
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro))
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hPinToPF : PinPass →
      V2Nb5EnvPinnedFaithfulB8 nsQ C evalWpName wpHeadName [bvSolveVerifiedBin] bud env lkenv)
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
          PinPass ∧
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
                (vV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h'))) →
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
  sfV2Accel_dyn_all4_ad_master_sound_M0_fl128 deps api hL2Sub (PinPass := PinPass) Ψexec ro cfg
    hL1Le hΨM hΨLe hB hmE
    (fun fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e eE cb cbCtx inHook wpMode hits
        misses rej fuel0 capRaw Fcall m2 Q hv hFr he hcb0 hwp0 hin0 hraw0 h96 hfl0 hCore hQ =>
      hCb fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e eE cb cbCtx inHook wpMode hits
        misses rej fuel0 capRaw Fcall m2 Q hv hFr he hcb0 hwp0 hin0 hraw0 h96 hfl0 hCore
        fun r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
            fuelN cenv' cver' m3 hle hflN herr hhit hCore' =>
          hQ r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
            fuelN cenv' cver' m3 hle hflN herr
            (fun hw0 hr0 => (v2Nb5PFHit_to_dynHitSound hmE hPinToPF (hhit hw0 hr0)).1) hCore')
    hs hdI hdE hAd

end
end

#assert_std3 V2MvKissatCicHitB8
#assert_std3 v2MvKissatCicHitB8_to_dynHitSound
#assert_std3 sfV2Accel_mvKissatCic_all4_ad_master_sound_M0_fl128
#assert_std3 sfV2Accel_dynNb5PF_all4_ad_master_sound_M0_fl128

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinDynKissat
