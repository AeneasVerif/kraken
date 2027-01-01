/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitKissatBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitKissatWhnf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatToCicDefEq
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arbitrary-Circuit ZERO-`hToCic` Live Kissat HIT `lk_tc_is_def_eq` & `lk_sf_v2_ad_is_def_eq`
(`SingleFile/UnivV2ArbCircuitKissatDefEq`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `XPost := False`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Generalizes MR 218's ZERO-`hToCic`, ZERO-`hHitToDyn`, ZERO-`hPrfTy`, ZERO-`hCb` compiled
`lk_tc_is_def_eq` and `lk_sf_v2_ad_is_def_eq` soundness to **ARBITRARY `BVP1` circuits
`(progBytes fuelBytes : List UInt8) (pinWorkCap stubRet : Nat)`** pinned via `mvKissatCicArb`:

1. **`v2ArbKissat_isDefEq_zeroToCic_sound`**: compiled `lk_tc_is_def_eq` soundness (`res = 1#32 →
   IsDefEqCastB`) for arbitrary `(progBytes, fuelBytes, pinWorkCap, stubRet)` with ZERO `hToCic`,
   ZERO `hHitToDyn`, ZERO `hPrfTy`, ZERO `hCb`.
2. **`v2ArbKissat_isDefEq_claim20_sound`**: on any `claimRet = 20` goal comparing the 5-arg
   `evalNativeBinRc` trigger against `.lit (.natVal 20)` in a pinned faithful environment,
   proves unconditionally that compiled `lk_tc_is_def_eq` returning `res = 1#32` implies
   `BVProg.parse progBytes = some e → e.Unsat`, AND for any satisfiable circuit (`¬ e.Unsat`),
   `res ≠ 1#32` (forging `claimRet = 20` is provably impossible!).
3. **`v2ArbKissat_adIsDefEq_zeroToCic_sound`**: compiled `lk_sf_v2_ad_is_def_eq` soundness
   wired directly to `lk_sf_v2_alloc_tc` → `lk_tc_is_def_eq` → `lk_sf_v2_free_tc`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitKissatDefEq

open Std.Tactic.BVDecide
open LeanQbe.T hiding VEnv
open LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.Bitblast.Ref
open Runtime.Spec Runtime.ProofsTwoZoneExt Core.Spec Core.ProofsTwoZone Env.Spec
open Core.ProofsCoreAlgReplace (lkExprAppNumArgs)
open Spec Spec.Model Spec.TcEnvMetaCastCore
open TypeChecker.EngineWpFullCic (lkMDataDepth)
open TypeChecker.EngineWpState (SpecMono)
open Kernel Wp FullWpCanon FullWpL2Api
open NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open UnivTcCicEnvWpCacheBase (sfGetMap)
open UnivTcCicUnifiedWpBase (SfUnifiedTcCfg)
open UnivTcWhnfDeepWpBase (rcSupp rcFull LkRcInv LkHeapMpzWf)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcDefEqDeltaWpBase (LkHeapNoDanglingH LkLiveObjAtH)
open UnivTcTotalTermBase
  (SfTcMemSafeCfg MsStep RcReachMs lkExprGetAppFn SfMemSafeCachesWf LiveLctxChainMemSafe)
open UnivTcTotalTermEnv (msLocRc AllocFramedIn)
open UnivAlgNatRecWpBase (LkHeapMpzBoundLe)
open UnivTcFullCicBase (denVOfHC TcCastMeta)
open UnivTcFullCicCastEnv (TrEnvCastB)
open UnivMpzBoundLeBase UnivMpzBoundLeReach
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivMetaIndPreserveWitness (vNameUInt64W)
open UnivKissatGEnvEnv (vNameEvalNativeBinRc vNameNativeBinWpCtor vBAExpr)
open UnivV2AccelSoundBase (lkV2BaMkApp lkV2Nb5TriggerExpr)
open UnivV2AccelTcSafeBase (lkSfV2AllocTcSpec)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2PinDynSem
open UnivV2PinFullLink (lkEnvPinsMatch_to_lkSfEnvPassesPins)
open UnivV2KissatSoundCbExec (lkEnvCovPinsCacheSound)
open UnivV2KissatSoundCb (SfV2KissatSoundExtInv)
open UnivV2LiveKissatHitDefEqBase (khdCsEmptyWhnfDefEq khdHasPiSpineToConst)
open UnivV2LiveKissatToCicBase (v2KissatLitNbCodec)
open UnivV2LiveKissatToCicDefEq
  (v2KissatToCic_tcIsDefEq_compiled_sound v2KissatToCic_adIsDefEq_compiled_sound)
open UnivV2ArbCircuitKissatPin
open UnivV2ArbCircuitKissatBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2ArbCircuitKissatDefEq leaked arch imports: {arch.toList}"

public section

/-- **Arbitrary-Circuit ZERO-`hToCic` Live Kissat HIT Compiled `lk_tc_is_def_eq` Soundness
(`v2ArbKissat_isDefEq_zeroToCic_sound`):**
for ANY `(progBytes fuelBytes : List UInt8) (pinWorkCap stubRet : Nat)` fitting within
`qbe3MaxBytes` with faithful `hStub`, discharges `hToCic` / `hHitToDyn` AUTOMATICALLY from
`TrEnvCastB` + dynamically gated `lkSfEnvPassesPins → V2ArbKissatPinnedEnvRecsOk` + well-typed
input `htT` (`Aty = UInt64 ∨ Aty = Nat`), proving `res = 1#32 → IsDefEqCastB` with ZERO
`hToCic`, ZERO `hHitToDyn`, ZERO `hPrfTy`, ZERO `hCb`! -/
theorem v2ArbKissat_isDefEq_zeroToCic_sound
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ Ψ1b : CodeSpecEnv)
    (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (hBud16 : minFloor + 16 * stepCost ≤ maxB)
    {progBytes fuelBytes : List UInt8} {pinWorkCap stubRet : Nat}
    (hFit : progBytes.length + fuelBytes.length + pinWorkCap ≤ qbe3MaxBytes)
    (hStub : ∀ rc : UInt64,
      NativeBinAlignedSlabIndep bvSolveVerifiedBin
        (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) pinWorkCap rc →
      rc.toNat = stubRet)
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {okV : List LkName → Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv (fun _ => 0) okV)
    (cfgMs : SfTcMemSafeCfg)
    (hCfgEq : cfgMs.tc = cfg.base.tc ∧ cfgMs.st = cfg.base.st ∧ cfgMs.rt = cfg.base.rt ∧
      cfgMs.pool = cfg.base.pool ∧ cfgMs.envP = cfg.base.envP ∧ cfgMs.envVer = cfg.base.envVer ∧
      cfgMs.hooks = cfg.base.hooks ∧ cfgMs.defSafety = cfg.base.defSafety ∧
      cfgMs.natMax = cfg.base.natMax ∧ cfgMs.M = 0 ∧
      cfgMs.R_env = cfg.R_env ∧ cfgMs.lkenv = lkenv)
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec t s : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawBase rawOuter A : AllocMap} {F_outer F : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {d : Nat}
    {t' s' Aty : VExpr} {m : Mem 64} {Q : Post [i32]}
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hHooksNe : cfg.base.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hEnvPin : ∀ mEnv, cfgMs.envMemPin mEnv →
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv)
    (hEnvPinOut : ∀ mEnv,
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv →
      cfgMs.envMemPin mEnv)
    (hHeapPinOut : ∀ H_r, cfgMs.heapEnvPin H_r)
    (hPinsEq : mvM.pins =
      ((kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet).map
        fun p => ⟨p.name, p.expected, p.pinKind⟩))
    (hEvEq : mvM.evalWpName = some (lkStrName1 "evalNativeBinRc"))
    (hRecs : lkSfEnvPassesPins lkenv
        (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet) →
      V2ArbKissatPinnedEnvRecsOk
        (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet bud env)
    (hAty : Aty = .const vNameUInt64W [] ∨ Aty = .const vNameNat [])
    (hProofShape : ∀ tE symBs b0 b1 workCap proofExpr,
      LiveExprIn H t tE →
      tE = lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
        symBs b0 b1 workCap proofExpr →
      (symBs = "bv_solve_bytes_buf".toUTF8.data.toList ∧
       proofExpr = .const (lkStrName2 "NativeBinWp" "mk_bv_unsat") []) ∨
      (∃ (prfNm : LkName) (ci : LkConstInfo),
        proofExpr = .const prfNm [] ∧
        lkenv.find? prfNm = some ci ∧
        ci.toConstantVal.levelParams = [] ∧
        ci.toConstantVal.type.eqv
          (lkMkAppSpine (.const (lkStrName1 "NativeBinWp") [])
            [.lit (.strVal symBs),
             lkV2BaMkApp (.lit (.natVal (encodeBytesU8 b0.data.toList))),
             lkV2BaMkApp (.lit (.natVal (encodeBytesU8 b1.data.toList))),
             .lit (.natVal workCap)]) = true ∧
        bud.okConst (lkNameToVName prfNm) []))
    (hEmpAt : ∃ (mF mExt mEnv : Mem 64) (H_real : LkHeapMap) (dyn : SfTcDyn) (cs : SfTcCaches)
        (R_pin R_ext : BitVec 64 → Nat) (A_ext : AllocMap)
        (ngPfx ngIdx : BitVec 64) (pfxNm : LkName) (lctxNodes : List (BitVec 64)),
      let R_loc : BitVec 64 → Nat := fun p => msLocRc dyn cs R_pin ngPfx p + R_ext p
      let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfgMs.R_env R p
      let A_base : AllocMap := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
      khdCsEmptyWhnfDefEq cs ∧
      (sfGetMap cs .inferOnly).cap = 0#64 ∧ (sfGetMap cs .inferOnly).es = [] ∧
      F mF ∧ AllocFramedIn A mF ∧ LkExtFramed A (Eq mF) ∧
      SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32 H_real R_ext A_ext mExt ∧
      SfEnvCovPinned cfgMs H_real mEnv ∧
      RawBaseFramedIn cfgMs rawBase mEnv ∧ LkHeapStrictSub H H_real (rcSupp R_tot) ∧
      (∀ p, rawBase p = none ∨ A_ext p = none) ∧
      (∀ p, rawBase p = none ∨ cs.bufLive p = none) ∧
      (∀ p, A_ext p = none ∨ cs.bufLive p = none) ∧
      (∀ p, A_base p = none ∨ A p = none) ∧
      LkHeapWf H_real ∧ LkHeapNoDanglingH H_real ∧
      (∀ p ex, LiveExprIn H_real p ex → lkMDataDepth ex ≤ cfgMs.M ∧ LkExprEmptyMData ex) ∧
      LkHeapMpzWf H_real ∧ LkHeapMpzBoundLe H_real ∧
      (∀ p o, H_real p = some o → LkObjCsSzWf o) ∧
      LkRcInv H_real R_tot ∧ (∀ p, rcSupp R_tot p → LkLiveObjAtH H_real p) ∧
      SfMemSafeCachesWf H_real R_pin cs ∧ dyn.fl.toNat ≤ 9 ∧
      (dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64) ∧
      LkLiveObjAtH H_real dyn.d1 ∧ LkLiveObjAtH H_real dyn.d2 ∧ LkLiveObjAtH H_real dyn.dn ∧
      lctxNodes.length = d ∧ LiveLctxChainMemSafe H_real lctxNodes dyn.head ∧
      (dyn.lpP = 0#64 ∨ (∃ lps0, LiveLpsIn H_real dyn.lpP lps0 ∧
        (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfgMs.R_env) dyn.lpP))) ∧
      LiveNameIn H_real ngPfx pfxNm ∧ ngIdx.toNat ≤ 0xFFFFFFFF ∧
      (LkTwoZoneExtInv cfgMs.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
       (msTcFixedMem cfgMs dyn ngPfx ngIdx ⋆ cs.mem cfgMs.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m)
    (hdt : denVOfHC (fun k => k ≤ 8) bud env oc lkenv [] (fun _ => 0) H .empty t t')
    (hds : denVOfHC (fun k => k ≤ 8) bud env oc lkenv [] (fun _ => 0) H .empty s s')
    (hRT : RcReachMs cfgMs.R_env R H t) (hRS : RcReachMs cfgMs.R_env R H s)
    (htT : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] t' Aty)
    (hGoal : ∃ tE lS fnNm tyNm,
      LiveExprIn H t tE ∧ LiveExprIn H s (.lit lS) ∧
      3 ≤ lkExprAppNumArgs tE ∧ lkExprGetAppFn tE = .const fnNm [] ∧ fnNm ≠ tyNm ∧
      fnNm ≠ .str (.str .anonymous "Quot".toUTF8.toList) "lift".toUTF8.toList ∧
      fnNm ≠ .str (.str .anonymous "Quot".toUTF8.toList) "ind".toUTF8.toList ∧
      (∀ cinfo, lkenv.find? fnNm = some cinfo →
        ∃ dv, cinfo = .defnInfo dv ∧ dv.toConstantVal.levelParams = [] ∧
          khdHasPiSpineToConst (lkExprAppNumArgs tE) tyNm dv.toConstantVal.type) ∧
      (∀ cinfo, lkenv.find? tyNm = some cinfo →
        cinfo.toConstantVal.levelParams = [] ∧
        ∃ u, cinfo.toConstantVal.type = .sort u ∧ u.isAlwaysZero = false))
    (hQ : ∀ res H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase
        (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
          mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
          rawOuter F_outer 0#32) H' R A F d 9 m' →
      (res = 1#32 →
        IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] t' s' Aty) →
      Q (res, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    semL2 Γ1b "lk_tc_is_def_eq" [i64, i64, i64] [i32] (cfgMs.tc, t, s, ()) m Q
      (fun _ _ _ _ => False) ∧
    extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b "lk_tc_is_def_eq"
      [i64, i64, i64] [i32] (cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hKw := kwPinSpecsArb_noMData_and_not_refl
    (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet
  have hInv0 : SfTcMemSafeInvAtMemReachEx cfgMs rawBase
      (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32) H R A F d 9 m :=
    let ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
      _, _, _, rest⟩ := hEmpAt
    ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes, rest⟩
  refine v2KissatToCic_tcIsDefEq_compiled_sound api apiP ro Ψ_in Ψ Ψ1b hΨinM hΨM hΨLe hΨNb
    hCkM hDqM hBud16 cfg cfgMs hCfgEq hmE hBP hHooksNe hCb0 hCbBind hEnvPin hEnvPinOut hHeapPinOut
    (PinPass := lkSfEnvPassesPins lkenv
      (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet))
    (fun tE H' res htE hLiveHit => ?_) hEmpAt hdt hds hRT hRS htT hGoal hQ
  have hPass : lkSfEnvPassesPins lkenv
      (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet) :=
    lkEnvPinsMatch_to_lkSfEnvPassesPins hKw.1 (fun p hp => (hKw.2.2.2 p hp).2)
      (hPinsEq ▸ hLiveHit.1)
  obtain ⟨tEd, htEd, _, _, htrTd⟩ := hdt
  have hEqT : tE = tEd :=
    lkExpr_realizes_det (lkHeapWf_twoZoneWf (msReach_to_heapWf hInv0)) htE htEd
  have htrT : TrExprS env lkenv [] .empty tE t' := hEqT ▸ htrTd
  have hLH := hLiveHit
  obtain ⟨_, evNm, symBs, b0, b1, workCap, proofExpr, _, hEvM, _, heEq, _⟩ := hLH
  have hEvNmEq : evNm = lkStrName1 "evalNativeBinRc" := Option.some.inj (hEvM.symm.trans hEvEq)
  subst hEvNmEq
  have heEqC : tE = lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
      symBs b0 b1 workCap proofExpr := heEq
  have hCic : V2ArbKissatCicHitB8 v2KissatLitNbCodec progBytes fuelBytes pinWorkCap stubRet
      bud env oc lkenv (fun _ => 0) [] .empty
      (trStrLit "bv_solve_bytes_buf".toUTF8.data.toList) H' tE res := by
    rcases hProofShape tE symBs b0 b1 workCap proofExpr htE heEqC with hCtor | hFast
    · refine v2ArbKissatToCic_of_trEnvCastB_pins_ctorProof hTr hPass (hRecs hPass) hEvEq hLiveHit
        htrT htT hAty fun symBs' b0' b1' wc' prf' heEq' => ?_
      have hSame : lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
          symBs' b0' b1' wc' prf' =
          lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
            symBs b0 b1 workCap proofExpr := heEq'.symm.trans heEqC
      dsimp only [lkV2Nb5TriggerExpr, lkMkAppSpine, List.foldl, v2KissatLitNbCodec,
        lkV2BaMkApp] at hSame
      injection hSame with h1 hP; injection h1 with h2 _; injection h2 with h3 _
      injection h3 with h4 _; injection h4 with _ hS; injection hS with hL; injection hL with hBs
      rw [hBs, hP]; exact hCtor
    · refine v2ArbKissatToCic_of_trEnvCastB_pins_constFastpath hTr hPass (hRecs hPass) hEvEq
        hLiveHit fun symBs' b0' b1' wc' prf' heEq' => ?_
      have hSame : lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
          symBs' b0' b1' wc' prf' =
          lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
            symBs b0 b1 workCap proofExpr := heEq'.symm.trans heEqC
      dsimp only [lkV2Nb5TriggerExpr, lkMkAppSpine, List.foldl, v2KissatLitNbCodec,
        lkV2BaMkApp] at hSame
      injection hSame with h1 hP; injection h1 with h2 hW; injection h2 with h3 hB1
      injection h3 with h4 hB0; injection h4 with _ hS
      injection hS with hL; injection hL with hBs
      injection hW with hWL; injection hWL with hWn
      injection hB1 with _ hB1L; injection hB1L with hB1N; injection hB1N with hB1Eq
      injection hB0 with _ hB0L; injection hB0L with hB0N; injection hB0N with hB0Eq
      rw [hBs, hWn, hB1Eq, hB0Eq, hP]; exact hFast
  obtain ⟨_, _, _, _, _, _, _, _, hDyn, _⟩ :=
    v2ArbKissatHitB8_to_dynHitSound hFit hStub hTr hCic
  exact hDyn

/-- **Arbitrary-Circuit `claimRet = 20` Compiled `lk_tc_is_def_eq` UNSAT Soundness & SAT
Non-Forgeability (`v2ArbKissat_isDefEq_claim20_sound`):**
when `t` encodes the 5-arg `evalNativeBinRc` trigger on `(progBytes, fuelBytes, pinWorkCap)` with
`NativeBinWp.mk_bv_unsat` and `s` encodes `.lit (.natVal 20)` in a pinned faithful environment,
compiled `lk_tc_is_def_eq` returning `res = 1#32` (`true`) unconditionally proves:
1. `IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] t' (trNatLit 20) Aty`,
2. `stubRet = 20 ∧ (∀ e, BVProg.parse progBytes = some e → e.Unsat)`,
3. And for ANY satisfiable circuit (`∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat`),
   **`res ≠ 1#32`** (compiled `lk_tc_is_def_eq` CANNOT accept `claimRet = 20`)! -/
theorem v2ArbKissat_isDefEq_claim20_sound
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ Ψ1b : CodeSpecEnv)
    (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (hBud16 : minFloor + 16 * stepCost ≤ maxB)
    {progBytes fuelBytes : List UInt8} {pinWorkCap stubRet : Nat}
    (hFit : progBytes.length + fuelBytes.length + pinWorkCap ≤ qbe3MaxBytes)
    (hStub : ∀ rc : UInt64,
      NativeBinAlignedSlabIndep bvSolveVerifiedBin
        (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) pinWorkCap rc →
      rc.toNat = stubRet)
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {okV : List LkName → Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv (fun _ => 0) okV)
    (cfgMs : SfTcMemSafeCfg)
    (hCfgEq : cfgMs.tc = cfg.base.tc ∧ cfgMs.st = cfg.base.st ∧ cfgMs.rt = cfg.base.rt ∧
      cfgMs.pool = cfg.base.pool ∧ cfgMs.envP = cfg.base.envP ∧ cfgMs.envVer = cfg.base.envVer ∧
      cfgMs.hooks = cfg.base.hooks ∧ cfgMs.defSafety = cfg.base.defSafety ∧
      cfgMs.natMax = cfg.base.natMax ∧ cfgMs.M = 0 ∧
      cfgMs.R_env = cfg.R_env ∧ cfgMs.lkenv = lkenv)
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec t s : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawBase rawOuter A : AllocMap} {F_outer F : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {d : Nat}
    {Aty : VExpr} {m : Mem 64} {Q : Post [i32]}
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hHooksNe : cfg.base.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hEnvPin : ∀ mEnv, cfgMs.envMemPin mEnv →
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv)
    (hEnvPinOut : ∀ mEnv,
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv →
      cfgMs.envMemPin mEnv)
    (hHeapPinOut : ∀ H_r, cfgMs.heapEnvPin H_r)
    (hPinsEq : mvM.pins =
      ((kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet).map
        fun p => ⟨p.name, p.expected, p.pinKind⟩))
    (hEvEq : mvM.evalWpName = some (lkStrName1 "evalNativeBinRc"))
    (hPass : lkSfEnvPassesPins lkenv
      (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet))
    (hRecs : V2ArbKissatPinnedEnvRecsOk
      (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet bud env)
    (hAty : Aty = .const vNameUInt64W [] ∨ Aty = .const vNameNat [])
    (hEmpAt : ∃ (mF mExt mEnv : Mem 64) (H_real : LkHeapMap) (dyn : SfTcDyn) (cs : SfTcCaches)
        (R_pin R_ext : BitVec 64 → Nat) (A_ext : AllocMap)
        (ngPfx ngIdx : BitVec 64) (pfxNm : LkName) (lctxNodes : List (BitVec 64)),
      let R_loc : BitVec 64 → Nat := fun p => msLocRc dyn cs R_pin ngPfx p + R_ext p
      let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfgMs.R_env R p
      let A_base : AllocMap := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
      khdCsEmptyWhnfDefEq cs ∧
      (sfGetMap cs .inferOnly).cap = 0#64 ∧ (sfGetMap cs .inferOnly).es = [] ∧
      F mF ∧ AllocFramedIn A mF ∧ LkExtFramed A (Eq mF) ∧
      SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32 H_real R_ext A_ext mExt ∧
      SfEnvCovPinned cfgMs H_real mEnv ∧
      RawBaseFramedIn cfgMs rawBase mEnv ∧ LkHeapStrictSub H H_real (rcSupp R_tot) ∧
      (∀ p, rawBase p = none ∨ A_ext p = none) ∧
      (∀ p, rawBase p = none ∨ cs.bufLive p = none) ∧
      (∀ p, A_ext p = none ∨ cs.bufLive p = none) ∧
      (∀ p, A_base p = none ∨ A p = none) ∧
      LkHeapWf H_real ∧ LkHeapNoDanglingH H_real ∧
      (∀ p ex, LiveExprIn H_real p ex → lkMDataDepth ex ≤ cfgMs.M ∧ LkExprEmptyMData ex) ∧
      LkHeapMpzWf H_real ∧ LkHeapMpzBoundLe H_real ∧
      (∀ p o, H_real p = some o → LkObjCsSzWf o) ∧
      LkRcInv H_real R_tot ∧ (∀ p, rcSupp R_tot p → LkLiveObjAtH H_real p) ∧
      SfMemSafeCachesWf H_real R_pin cs ∧ dyn.fl.toNat ≤ 9 ∧
      (dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64) ∧
      LkLiveObjAtH H_real dyn.d1 ∧ LkLiveObjAtH H_real dyn.d2 ∧ LkLiveObjAtH H_real dyn.dn ∧
      lctxNodes.length = d ∧ LiveLctxChainMemSafe H_real lctxNodes dyn.head ∧
      (dyn.lpP = 0#64 ∨ (∃ lps0, LiveLpsIn H_real dyn.lpP lps0 ∧
        (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfgMs.R_env) dyn.lpP))) ∧
      LiveNameIn H_real ngPfx pfxNm ∧ ngIdx.toNat ≤ 0xFFFFFFFF ∧
      (LkTwoZoneExtInv cfgMs.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
       (msTcFixedMem cfgMs dyn ngPfx ngIdx ⋆ cs.mem cfgMs.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m)
    (hLiveT : LiveExprIn H t
      (lkMkAppSpine (.const (lkStrName1 "evalNativeBinRc") [])
        [.lit (.strVal "bv_solve_bytes_buf".toUTF8.data.toList),
         lkV2BaMkApp (.lit (.natVal (encodeBytes progBytes))),
         lkV2BaMkApp (.lit (.natVal (encodeBytes fuelBytes))),
         .lit (.natVal pinWorkCap),
         .const (lkStrName2 "NativeBinWp" "mk_bv_unsat") []]))
    (hLiveS : LiveExprIn H s (.lit (.natVal 20)))
    (hdt : denVOfHC (fun k => k ≤ 8) bud env oc lkenv [] (fun _ => 0) H .empty t
      (VExpr.apps (.const vNameEvalNativeBinRc [])
        [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
         vBAExpr (encodeBytes progBytes), vBAExpr (encodeBytes fuelBytes),
         trNatLit pinWorkCap, .const vNameNativeBinWpCtor []]))
    (hds : denVOfHC (fun k => k ≤ 8) bud env oc lkenv [] (fun _ => 0) H .empty s (trNatLit 20))
    (hRT : RcReachMs cfgMs.R_env R H t) (hRS : RcReachMs cfgMs.R_env R H s)
    (htT : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (VExpr.apps (.const vNameEvalNativeBinRc [])
        [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
         vBAExpr (encodeBytes progBytes), vBAExpr (encodeBytes fuelBytes),
         trNatLit pinWorkCap, .const vNameNativeBinWpCtor []]) Aty)
    (hQ : ∀ res H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase
        (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
          mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
          rawOuter F_outer 0#32) H' R A F d 9 m' →
      (res = 1#32 →
        IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
          (VExpr.apps (.const vNameEvalNativeBinRc [])
            [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
             vBAExpr (encodeBytes progBytes), vBAExpr (encodeBytes fuelBytes),
             trNatLit pinWorkCap, .const vNameNativeBinWpCtor []])
          (trNatLit 20) Aty ∧
        stubRet = 20 ∧
        (∀ e, BVProg.parse progBytes = some e → e.Unsat)) →
      ((∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat) → res ≠ 1#32) →
      Q (res, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    semL2 Γ1b "lk_tc_is_def_eq" [i64, i64, i64] [i32] (cfgMs.tc, t, s, ()) m Q
      (fun _ _ _ _ => False) ∧
    extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b "lk_tc_is_def_eq"
      [i64, i64, i64] [i32] (cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hInv0 : SfTcMemSafeInvAtMemReachEx cfgMs rawBase
      (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32) H R A F d 9 m :=
    let ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
      _, _, _, rest⟩ := hEmpAt
    ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes, rest⟩
  have hPinExt := lkSfEnvPassesPins_kwPinSpecsArb_extract hPass
  have hNeName : ∀ {s1 s2 : String}, s1 ≠ s2 → lkStrName1 s1 ≠ lkStrName1 s2 :=
    fun hne heq => by
      simp only [lkStrName1] at heq; injection heq with _ hbs
      exact hne (String.toUTF8_toList_inj hbs)
  have hNeName12 : ∀ {s1 s2 s3 : String},
      lkStrName1 s1 ≠ .str (.str .anonymous s2.toUTF8.toList) s3.toUTF8.toList :=
    fun heq => by simp only [lkStrName1] at heq; cases heq
  have hGoal : ∃ tE lS fnNm tyNm,
      LiveExprIn H t tE ∧ LiveExprIn H s (.lit lS) ∧
      3 ≤ lkExprAppNumArgs tE ∧ lkExprGetAppFn tE = .const fnNm [] ∧ fnNm ≠ tyNm ∧
      fnNm ≠ .str (.str .anonymous "Quot".toUTF8.toList) "lift".toUTF8.toList ∧
      fnNm ≠ .str (.str .anonymous "Quot".toUTF8.toList) "ind".toUTF8.toList ∧
      (∀ cinfo, lkenv.find? fnNm = some cinfo →
        ∃ dv, cinfo = .defnInfo dv ∧ dv.toConstantVal.levelParams = [] ∧
          khdHasPiSpineToConst (lkExprAppNumArgs tE) tyNm dv.toConstantVal.type) ∧
      (∀ cinfo, lkenv.find? tyNm = some cinfo →
        cinfo.toConstantVal.levelParams = [] ∧
        ∃ u, cinfo.toConstantVal.type = .sort u ∧ u.isAlwaysZero = false) := by
    refine ⟨_, .natVal 20, lkStrName1 "evalNativeBinRc", lkStrName1 "UInt64",
      hLiveT, hLiveS, show 3 ≤ 5 from by decide, rfl, hNeName (by decide), hNeName12, hNeName12,
      ?_, ?_⟩
    · intro ci hci
      rw [hPinExt.2.2.2] at hci; injection hci with hEq; subst hEq
      exact ⟨_, rfl, rfl, rfl⟩
    · intro ci hci
      rw [hPinExt.1] at hci; injection hci with hEq; subst hEq
      exact ⟨rfl, .succ .zero, rfl, rfl⟩
  have hProofShape : ∀ tE symBs b0 b1 workCap proofExpr,
      LiveExprIn H t tE →
      tE = lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
        symBs b0 b1 workCap proofExpr →
      (symBs = "bv_solve_bytes_buf".toUTF8.data.toList ∧
       proofExpr = .const (lkStrName2 "NativeBinWp" "mk_bv_unsat") []) ∨
      (∃ (prfNm : LkName) (ci : LkConstInfo),
        proofExpr = .const prfNm [] ∧
        lkenv.find? prfNm = some ci ∧
        ci.toConstantVal.levelParams = [] ∧
        ci.toConstantVal.type.eqv
          (lkMkAppSpine (.const (lkStrName1 "NativeBinWp") [])
            [.lit (.strVal symBs),
             lkV2BaMkApp (.lit (.natVal (encodeBytesU8 b0.data.toList))),
             lkV2BaMkApp (.lit (.natVal (encodeBytesU8 b1.data.toList))),
             .lit (.natVal workCap)]) = true ∧
        bud.okConst (lkNameToVName prfNm) []) := by
    intro tE symBs b0 b1 workCap proofExpr htE heEq
    have hEq := lkExpr_realizes_det (lkHeapWf_twoZoneWf (msReach_to_heapWf hInv0)) htE hLiveT
    rw [hEq] at heEq
    dsimp only [lkV2Nb5TriggerExpr, lkMkAppSpine, List.foldl, v2KissatLitNbCodec,
      lkV2BaMkApp] at heEq
    injection heEq with h1 hP; injection h1 with h2 _; injection h2 with h3 _
    injection h3 with h4 _; injection h4 with _ hS; injection hS with hL; injection hL with hBs
    exact Or.inl ⟨hBs.symm, hP.symm⟩
  have hUnsatBridge := v2ArbKissat_isDefEq20_implies_unsat hFit hStub hTr hPass hRecs hAty
  exact v2ArbKissat_isDefEq_zeroToCic_sound api apiP ro Ψ_in Ψ Ψ1b hΨinM hΨM hΨLe hΨNb
    hCkM hDqM hBud16 hFit hStub cfg cfgMs hCfgEq hTr hmE hBP hHooksNe hCb0 hCbBind
    hEnvPin hEnvPinOut hHeapPinOut hPinsEq hEvEq (fun _ => hRecs) hAty hProofShape
    hEmpAt hdt hds hRT hRS htT hGoal
    fun res H' m' hMs hI hDef =>
      hQ res H' m' hMs hI
        (fun h1 => let hEq20 := hDef h1; let ⟨hS20, hU⟩ := hUnsatBridge.1 hEq20; ⟨hEq20, hS20, hU⟩)
        (fun hSat h1 => hUnsatBridge.2 hSat (hDef h1))

/-- **Arbitrary-Circuit Compiled `lk_sf_v2_ad_is_def_eq` Soundness
(`v2ArbKissat_adIsDefEq_zeroToCic_sound`):**
wires real compiled `lk_sf_v2_ad_is_def_eq` in `sfV2AdTcEnv ro Ψ_ad semL2 Γ1b` directly to
`lk_sf_v2_alloc_tc` → `lk_tc_is_def_eq` → `lk_sf_v2_free_tc`. -/
theorem v2ArbKissat_adIsDefEq_zeroToCic_sound (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (semL2 : Env → Env) (Γ1b : Env)
    {S_clr : Spec [i64] []} {S_mal : Spec [i64, i64] [i64]}
    {S_init : Spec [i64, i64, i32, i64, i64, i64] []}
    {S_dest : Spec [i64] []} {S_free : Spec [i64, i64] []}
    {S_de : Spec [i64, i64, i64] [i32]}
    (hClrM : SpecMono S_clr) (hMalM : SpecMono S_mal) (hInM : SpecMono S_init)
    (hDM : SpecMono S_dest) (hFM : SpecMono S_free) (hDeM : SpecMono S_de)
    (hClr : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has
      "lk_tc_state_clear_caches" S_clr)
    (hMal : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has
      "c0_mheap_malloc" S_mal)
    (hInit : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has
      "lk_tc_init" S_init)
    (hInc : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has
      "lk_inc" lkIncSpec)
    (hDest : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has
      "lk_tc_destroy" S_dest)
    (hFree : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has
      "c0_mheap_free" S_free)
    (hDe : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has
      "lk_tc_is_def_eq" S_de) :
    (sfV2AdTcEnv ro Ψ_ad semL2 Γ1b).Has "lk_sf_v2_ad_is_def_eq"
      (lkSfAdIsDefEqSpec (lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec S_clr) S_mal S_init)
        S_de (lkSfFreeTcSpec S_dest S_free)) :=
  v2KissatToCic_adIsDefEq_compiled_sound ro Ψ_ad semL2 Γ1b hClrM hMalM hInM hDM hFM hDeM
    hClr hMal hInit hInc hDest hFree hDe

end

#assert_std3 v2ArbKissat_isDefEq_zeroToCic_sound
#assert_std3 v2ArbKissat_isDefEq_claim20_sound
#assert_std3 v2ArbKissat_adIsDefEq_zeroToCic_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitKissatDefEq
