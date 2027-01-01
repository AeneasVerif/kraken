/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitKissatBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatToCicWhnf
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arbitrary-Circuit ZERO-`hToCic` Live Kissat HIT Compiled `lk_tc_whnf`
(`SingleFile/UnivV2ArbCircuitKissatWhnf`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `XPost := False`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Generalizes MR 218's ZERO-`hToCic`, ZERO-`hHitToDyn`, ZERO-`hPrfTy`, ZERO-`hCb` compiled
`lk_tc_whnf` live Kissat HIT soundness to **ARBITRARY `BVP1` circuits
`(progBytes fuelBytes : List UInt8) (pinWorkCap stubRet : Nat)`** pinned via `mvKissatCicArb`:

1. **`v2ArbKissat_whnf_zeroToCic_sound`**: compiled `lk_tc_whnf` in `lkTcFullRecEnv`, `semL2`,
   and `extendSemEnv ... semL2` for both `NativeBinWp.mk_bv_unsat` constructor triggers and
   `lk_env_const_proof_fastpath` constant proofs, delivering `IsDefEqCastB`, `LkDefEqRel`,
   UNSAT soundness (`rc = 20#64 → e.Unsat`), and SAT non-forgeability (`¬ e.Unsat → rc ≠ 20#64`).
2. **`v2ArbKissat_whnf_constFastpath_zeroToCic_sound`**: arbitrary-`(lps, v, Δ, Aty)` version
   for constant fastpath proofs.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitKissatWhnf

open Std.Tactic.BVDecide
open LeanQbe.T hiding VEnv
open LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.Bitblast.Ref
open Runtime.Spec Runtime.ProofsTwoZoneExt Core.Spec Core.ProofsTwoZone Env.Spec Env.ProofsWhnf
open Spec Spec.Model Spec.TcEnvMetaCastCore
open TypeChecker.EngineWpFullRec (lkTcFullRecEnv)
open TypeChecker.EngineWpFullCic (lkMDataDepth)
open TypeChecker.EngineWpState (SpecMono)
open Kernel FullWpCanon FullWpL2Api
open NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open UnivTcCicEnvWpCacheBase (sfGetMap)
open UnivTcCicUnifiedWpBase (SfUnifiedTcCfg)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull LkRcInv LkHeapMpzWf)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcDefEqDeltaWpBase (LkHeapNoDanglingH LkLiveObjAtH lkExprTag)
open UnivTcTotalTermBase
  (SfTcMemSafeCfg MsStep RcReachMs SfMemSafeCachesWf LiveLctxChainMemSafe)
open UnivTcTotalTermEnv (msLocRc AllocFramedIn)
open UnivAlgNatRecWpBase (LkHeapMpzBoundLe)
open UnivTcFullCicBase (denVOfHC TcCastMeta)
open UnivTcFullCicCastEnv (TrEnvCastB)
open UnivMpzBoundLeBase UnivMpzBoundLeReach
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivMetaIndPreserveWitness (vNameUInt64W)
open UnivV2AccelSoundBase (lkV2BaMkApp lkV2Nb5TriggerExpr)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2PinDynSem
open UnivV2PinFullLink (lkEnvPinsMatch_to_lkSfEnvPassesPins)
open UnivV2KissatSoundCbExec (lkEnvCovPinsCacheSound)
open UnivV2KissatSoundCb (SfV2KissatSoundExtInv V2KissatLiveNb5Hit)
open UnivV2LiveKissatToCicBase (v2KissatLitNbCodec)
open UnivV2LiveKissatToCicWhnf (v2KissatToCic_whnf_compiled_sound)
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
    throwError "SingleFile.UnivV2ArbCircuitKissatWhnf leaked arch imports: {arch.toList}"

public section

/-- **Arbitrary-Circuit ZERO-`hToCic` Live Kissat HIT Compiled `lk_tc_whnf` Soundness
(`v2ArbKissat_whnf_zeroToCic_sound`):**
for ANY `(progBytes fuelBytes : List UInt8) (pinWorkCap stubRet : Nat)` fitting within
`qbe3MaxBytes` with faithful `hStub`, discharges `hToCic` / `hHitToDyn` AUTOMATICALLY from
`TrEnvCastB` + dynamically gated `lkSfEnvPassesPins → V2ArbKissatPinnedEnvRecsOk` + well-typed
input `heT` (`Aty = UInt64 ∨ Aty = Nat`), delivering `IsDefEqCastB`, `LkDefEqRel`, UNSAT
soundness (`rc = 20#64 → e.Unsat`), and SAT non-forgeability (`¬ e.Unsat → rc ≠ 20#64`)! -/
theorem v2ArbKissat_whnf_zeroToCic_sound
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
    (hBud7 : minFloor + 7 * stepCost ≤ maxB)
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
      pins np tbl singH rsl ev csH pExec e : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawBase rawOuter A : AllocMap} {F_outer F : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {d : Nat}
    {e' Aty : VExpr} {m : Mem 64} {Q : Post [i64]}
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
    (hProofShape : ∀ eE symBs b0 b1 workCap proofExpr,
      LiveExprIn H e eE →
      eE = lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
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
      (sfGetMap cs .whnfCore).cap = 0#64 ∧ (sfGetMap cs .whnfCore).es = [] ∧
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
      SfMemSafeCachesWf H_real R_pin cs ∧ dyn.fl.toNat ≤ 0 ∧
      (dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64) ∧
      LkLiveObjAtH H_real dyn.d1 ∧ LkLiveObjAtH H_real dyn.d2 ∧ LkLiveObjAtH H_real dyn.dn ∧
      lctxNodes.length = d ∧ LiveLctxChainMemSafe H_real lctxNodes dyn.head ∧
      (dyn.lpP = 0#64 ∨ (∃ lps0, LiveLpsIn H_real dyn.lpP lps0 ∧
        (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfgMs.R_env) dyn.lpP))) ∧
      LiveNameIn H_real ngPfx pfxNm ∧ ngIdx.toNat ≤ 0xFFFFFFFF ∧
      (LkTwoZoneExtInv cfgMs.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
       (msTcFixedMem cfgMs dyn ngPfx ngIdx ⋆ cs.mem cfgMs.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m)
    (hd : denVOfHC (fun k => k ≤ 8) bud env oc lkenv [] (fun _ => 0) H .empty e e')
    (hRE : RcReachMs cfgMs.R_env R H e)
    (heT : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] e' Aty)
    (hAppOrEasy : ∃ eE, LiveExprIn H e eE ∧
      (lkExprTag eE = 5 ∨ lkExprTag eE = 0 ∨ lkExprTag eE = 3 ∨
       lkExprTag eE = 2 ∨ lkExprTag eE = 7 ∨ lkExprTag eE = 9))
    (hQ : ∀ r H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase
        (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
          mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
          rawOuter F_outer 0#32) H' (if r = 0#64 then R else rcAdd1 R r) A F d 0 m' →
      (r ≠ 0#64 →
        ((r = e ∧ IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] e' e' Aty) ∨
         (∃ (eE : LkExpr) (H_r : LkHeapMap) (rc : UInt64), LiveExprIn H e eE ∧
           lkSfEnvPassesPins lkenv
             (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet) ∧
           V2KissatLiveNb5Hit lkenv mvM H_r eE r ∧
           rc.toNat = stubRet ∧
           NativeBinAlignedSlabIndep bvSolveVerifiedBin
             (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) pinWorkCap rc ∧
           (rc = (20 : UInt64) → ∀ eB, BVProg.parse progBytes = some eB → eB.Unsat) ∧
           ((∃ eB, BVProg.parse progBytes = some eB ∧ ¬ eB.Unsat) → rc ≠ (20 : UInt64)) ∧
           LkDefEqRel lkenv eE (.lit (.natVal rc.toNat)))) ∧
        ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv [] (fun _ => 0) H' .empty r r' ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] e' r' Aty) →
      Q (r, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    lkTcFullRecEnv (semAt Γ1b (minFloor + 3 * stepCost)) 4 "lk_tc_whnf" [i64, i64] [i64]
      (cfgMs.tc, e, ()) m Q (fun _ _ _ _ => False) ∧
    semL2 Γ1b "lk_tc_whnf" [i64, i64] [i64] (cfgMs.tc, e, ()) m Q (fun _ _ _ _ => False) ∧
    extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b "lk_tc_whnf" [i64, i64] [i64]
      (cfgMs.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hKw := kwPinSpecsArb_noMData_and_not_refl
    (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet
  have hInv0 : SfTcMemSafeInvAtMemReachEx cfgMs rawBase
      (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32) H R A F d 0 m :=
    let ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
      _, _, rest⟩ := hEmpAt
    ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes, rest⟩
  have hHitToCic : ∀ eE H' res, LiveExprIn H e eE → V2KissatLiveNb5Hit lkenv mvM H' eE res →
      V2ArbKissatCicHitB8 v2KissatLitNbCodec progBytes fuelBytes pinWorkCap stubRet
        bud env oc lkenv (fun _ => 0) [] .empty
        (trStrLit "bv_solve_bytes_buf".toUTF8.data.toList) H' eE res := by
    intro eE H' res hE hLiveHit
    have hPass : lkSfEnvPassesPins lkenv
        (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet) :=
      lkEnvPinsMatch_to_lkSfEnvPassesPins hKw.1 (fun p hp => (hKw.2.2.2 p hp).2)
        (hPinsEq ▸ hLiveHit.1)
    obtain ⟨eEd, hEd, _, _, htrEd⟩ := hd
    have hEqE : eE = eEd :=
      lkExpr_realizes_det (lkHeapWf_twoZoneWf (msReach_to_heapWf hInv0)) hE hEd
    have htrE : TrExprS env lkenv [] .empty eE e' := hEqE ▸ htrEd
    have hLH := hLiveHit
    obtain ⟨_, evNm, symBs, b0, b1, workCap, proofExpr, _, hEvM, _, heEq, _⟩ := hLH
    have hEvNmEq : evNm = lkStrName1 "evalNativeBinRc" := Option.some.inj (hEvM.symm.trans hEvEq)
    subst hEvNmEq
    have heEqC : eE = lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
        symBs b0 b1 workCap proofExpr := heEq
    rcases hProofShape eE symBs b0 b1 workCap proofExpr hE heEqC with hCtor | hFast
    · refine v2ArbKissatToCic_of_trEnvCastB_pins_ctorProof hTr hPass (hRecs hPass) hEvEq hLiveHit
        htrE heT hAty fun symBs' b0' b1' wc' prf' heEq' => ?_
      have hSame : lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
          symBs' b0' b1' wc' prf' =
          lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
            symBs b0 b1 workCap proofExpr := heEq'.symm.trans heEqC
      dsimp only [lkV2Nb5TriggerExpr, lkMkAppSpine, List.foldl, v2KissatLitNbCodec,
        lkV2BaMkApp] at hSame
      injection hSame with h1 hP
      injection h1 with h2 _
      injection h2 with h3 _
      injection h3 with h4 _
      injection h4 with _ hS
      injection hS with hL
      injection hL with hBs
      rw [hBs, hP]; exact hCtor
    · refine v2ArbKissatToCic_of_trEnvCastB_pins_constFastpath hTr hPass (hRecs hPass) hEvEq
        hLiveHit fun symBs' b0' b1' wc' prf' heEq' => ?_
      have hSame : lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
          symBs' b0' b1' wc' prf' =
          lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
            symBs b0 b1 workCap proofExpr := heEq'.symm.trans heEqC
      dsimp only [lkV2Nb5TriggerExpr, lkMkAppSpine, List.foldl, v2KissatLitNbCodec,
        lkV2BaMkApp] at hSame
      injection hSame with h1 hP
      injection h1 with h2 hW
      injection h2 with h3 hB1
      injection h3 with h4 hB0
      injection h4 with _ hS
      injection hS with hL; injection hL with hBs
      injection hW with hWL; injection hWL with hWn
      injection hB1 with _ hB1L; injection hB1L with hB1N; injection hB1N with hB1Eq
      injection hB0 with _ hB0L; injection hB0L with hB0N; injection hB0N with hB0Eq
      rw [hBs, hWn, hB1Eq, hB0Eq, hP]; exact hFast
  exact v2KissatToCic_whnf_compiled_sound api apiP ro Ψ_in Ψ Ψ1b hΨinM hΨM hΨLe hΨNb hCkM hDqM
    hBud7 cfg cfgMs hCfgEq hmE hBP hHooksNe hCb0 hCbBind hEnvPin hEnvPinOut hHeapPinOut
    (PinPass := lkSfEnvPassesPins lkenv
      (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet))
    (fun eE H' res hE hLiveHit =>
      let ⟨_, _, _, _, _, _, _, _, hDyn, _⟩ :=
        v2ArbKissatHitB8_to_dynHitSound hFit hStub hTr (hHitToCic eE H' res hE hLiveHit)
      hDyn)
    hEmpAt hd hRE heT hAppOrEasy
    fun r H' m' hMs hI hPost => hQ r H' m' hMs hI fun hr0 => by
      obtain ⟨hBr, hDen⟩ := hPost hr0
      refine ⟨?_, hDen⟩
      rcases hBr with hSelf | ⟨eE, H_r, hE, hLiveHit, _⟩
      · exact Or.inl hSelf
      · have hPass : lkSfEnvPassesPins lkenv
            (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet) :=
          lkEnvPinsMatch_to_lkSfEnvPassesPins hKw.1 (fun p hp => (hKw.2.2.2 p hp).2)
            (hPinsEq ▸ hLiveHit.1)
        obtain ⟨_, _, rc, _, hrcStub, hSi, hUnsat, hSat, _, hLk⟩ :=
          v2ArbKissatHitB8_to_dynHitSound hFit hStub hTr (hHitToCic eE H_r r hE hLiveHit)
        exact Or.inr ⟨eE, H_r, rc, hE, hPass, hLiveHit, hrcStub, hSi, hUnsat, hSat, hLk⟩

/-- **Arbitrary-Circuit, Arbitrary-`(lps, v, Δ, Aty)` ZERO-`hToCic` Compiled `lk_tc_whnf`
Soundness for Constant Fastpath Proofs (`v2ArbKissat_whnf_constFastpath_zeroToCic_sound`).** -/
theorem v2ArbKissat_whnf_constFastpath_zeroToCic_sound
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
    (hBud7 : minFloor + 7 * stepCost ≤ maxB)
    {progBytes fuelBytes : List UInt8} {pinWorkCap stubRet : Nat}
    (hFit : progBytes.length + fuelBytes.length + pinWorkCap ≤ qbe3MaxBytes)
    (hStub : ∀ rc : UInt64,
      NativeBinAlignedSlabIndep bvSolveVerifiedBin
        (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) pinWorkCap rc →
      rc.toNat = stubRet)
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (cfgMs : SfTcMemSafeCfg)
    (hCfgEq : cfgMs.tc = cfg.base.tc ∧ cfgMs.st = cfg.base.st ∧ cfgMs.rt = cfg.base.rt ∧
      cfgMs.pool = cfg.base.pool ∧ cfgMs.envP = cfg.base.envP ∧ cfgMs.envVer = cfg.base.envVer ∧
      cfgMs.hooks = cfg.base.hooks ∧ cfgMs.defSafety = cfg.base.defSafety ∧
      cfgMs.natMax = cfg.base.natMax ∧ cfgMs.M = 0 ∧
      cfgMs.R_env = cfg.R_env ∧ cfgMs.lkenv = lkenv)
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec e : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawBase rawOuter A : AllocMap} {F_outer F : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {d : Nat}
    {e' Aty : VExpr} {lps : List LkName} {Δ : VLCtx}
    {m : Mem 64} {Q : Post [i64]}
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
    (hFast : ∀ eE symBs b0 b1 workCap proofExpr,
      LiveExprIn H e eE →
      eE = lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
        symBs b0 b1 workCap proofExpr →
      ∃ (prfNm : LkName) (ci : LkConstInfo),
        proofExpr = .const prfNm [] ∧
        lkenv.find? prfNm = some ci ∧
        ci.toConstantVal.levelParams = [] ∧
        ci.toConstantVal.type.eqv
          (lkMkAppSpine (.const (lkStrName1 "NativeBinWp") [])
            [.lit (.strVal symBs),
             lkV2BaMkApp (.lit (.natVal (encodeBytesU8 b0.data.toList))),
             lkV2BaMkApp (.lit (.natVal (encodeBytesU8 b1.data.toList))),
             .lit (.natVal workCap)]) = true ∧
        bud.okConst (lkNameToVName prfNm) [])
    (hEmpAt : ∃ (mF mExt mEnv : Mem 64) (H_real : LkHeapMap) (dyn : SfTcDyn) (cs : SfTcCaches)
        (R_pin R_ext : BitVec 64 → Nat) (A_ext : AllocMap)
        (ngPfx ngIdx : BitVec 64) (pfxNm : LkName) (lctxNodes : List (BitVec 64)),
      let R_loc : BitVec 64 → Nat := fun p => msLocRc dyn cs R_pin ngPfx p + R_ext p
      let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfgMs.R_env R p
      let A_base : AllocMap := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
      (sfGetMap cs .whnfCore).cap = 0#64 ∧ (sfGetMap cs .whnfCore).es = [] ∧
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
      SfMemSafeCachesWf H_real R_pin cs ∧ dyn.fl.toNat ≤ 0 ∧
      (dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64) ∧
      LkLiveObjAtH H_real dyn.d1 ∧ LkLiveObjAtH H_real dyn.d2 ∧ LkLiveObjAtH H_real dyn.dn ∧
      lctxNodes.length = d ∧ LiveLctxChainMemSafe H_real lctxNodes dyn.head ∧
      (dyn.lpP = 0#64 ∨ (∃ lps0, LiveLpsIn H_real dyn.lpP lps0 ∧
        (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfgMs.R_env) dyn.lpP))) ∧
      LiveNameIn H_real ngPfx pfxNm ∧ ngIdx.toNat ≤ 0xFFFFFFFF ∧
      (LkTwoZoneExtInv cfgMs.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
       (msTcFixedMem cfgMs dyn ngPfx ngIdx ⋆ cs.mem cfgMs.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m)
    (hd : denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ e e')
    (hRE : RcReachMs cfgMs.R_env R H e)
    (heT : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty)
    (hAppOrEasy : ∃ eE, LiveExprIn H e eE ∧
      (lkExprTag eE = 5 ∨ lkExprTag eE = 0 ∨ lkExprTag eE = 3 ∨
       lkExprTag eE = 2 ∨ lkExprTag eE = 7 ∨ lkExprTag eE = 9))
    (hQ : ∀ r H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase
        (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
          mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
          rawOuter F_outer 0#32) H' (if r = 0#64 then R else rcAdd1 R r) A F d 0 m' →
      (r ≠ 0#64 →
        ((r = e ∧ IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' e' Aty) ∨
         (∃ (eE : LkExpr) (H_r : LkHeapMap) (rc : UInt64), LiveExprIn H e eE ∧
           lkSfEnvPassesPins lkenv
             (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet) ∧
           V2KissatLiveNb5Hit lkenv mvM H_r eE r ∧
           rc.toNat = stubRet ∧
           NativeBinAlignedSlabIndep bvSolveVerifiedBin
             (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) pinWorkCap rc ∧
           (rc = (20 : UInt64) → ∀ eB, BVProg.parse progBytes = some eB → eB.Unsat) ∧
           ((∃ eB, BVProg.parse progBytes = some eB ∧ ¬ eB.Unsat) → rc ≠ (20 : UInt64)) ∧
           LkDefEqRel lkenv eE (.lit (.natVal rc.toNat)))) ∧
        ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      Q (r, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    lkTcFullRecEnv (semAt Γ1b (minFloor + 3 * stepCost)) 4 "lk_tc_whnf" [i64, i64] [i64]
      (cfgMs.tc, e, ()) m Q (fun _ _ _ _ => False) ∧
    semL2 Γ1b "lk_tc_whnf" [i64, i64] [i64] (cfgMs.tc, e, ()) m Q (fun _ _ _ _ => False) ∧
    extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b "lk_tc_whnf" [i64, i64] [i64]
      (cfgMs.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hKw := kwPinSpecsArb_noMData_and_not_refl
    (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet
  have hHitToCic : ∀ eE H' res, LiveExprIn H e eE → V2KissatLiveNb5Hit lkenv mvM H' eE res →
      V2ArbKissatCicHitB8 v2KissatLitNbCodec progBytes fuelBytes pinWorkCap stubRet
        bud env oc lkenv v lps Δ
        (trStrLit "bv_solve_bytes_buf".toUTF8.data.toList) H' eE res := by
    intro eE H' res hE hLiveHit
    have hPass : lkSfEnvPassesPins lkenv
        (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet) :=
      lkEnvPinsMatch_to_lkSfEnvPassesPins hKw.1 (fun p hp => (hKw.2.2.2 p hp).2)
        (hPinsEq ▸ hLiveHit.1)
    exact v2ArbKissatToCic_of_trEnvCastB_pins_constFastpath hTr hPass (hRecs hPass) hEvEq hLiveHit
      (fun symBs b0 b1 workCap proofExpr heEq => hFast eE symBs b0 b1 workCap proofExpr hE heEq)
  exact v2KissatToCic_whnf_compiled_sound api apiP ro Ψ_in Ψ Ψ1b hΨinM hΨM hΨLe hΨNb hCkM hDqM
    hBud7 cfg cfgMs hCfgEq hmE hBP hHooksNe hCb0 hCbBind hEnvPin hEnvPinOut hHeapPinOut
    (PinPass := lkSfEnvPassesPins lkenv
      (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet))
    (fun eE H' res hE hLiveHit =>
      let ⟨_, _, _, _, _, _, _, _, hDyn, _⟩ :=
        v2ArbKissatHitB8_to_dynHitSound hFit hStub hTr (hHitToCic eE H' res hE hLiveHit)
      hDyn)
    hEmpAt hd hRE heT hAppOrEasy
    fun r H' m' hMs hI hPost => hQ r H' m' hMs hI fun hr0 => by
      obtain ⟨hBr, hDen⟩ := hPost hr0
      refine ⟨?_, hDen⟩
      rcases hBr with hSelf | ⟨eE, H_r, hE, hLiveHit, _⟩
      · exact Or.inl hSelf
      · have hPass : lkSfEnvPassesPins lkenv
            (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet) :=
          lkEnvPinsMatch_to_lkSfEnvPassesPins hKw.1 (fun p hp => (hKw.2.2.2 p hp).2)
            (hPinsEq ▸ hLiveHit.1)
        obtain ⟨_, _, rc, _, hrcStub, hSi, hUnsat, hSat, _, hLk⟩ :=
          v2ArbKissatHitB8_to_dynHitSound hFit hStub hTr (hHitToCic eE H_r r hE hLiveHit)
        exact Or.inr ⟨eE, H_r, rc, hE, hPass, hLiveHit, hrcStub, hSi, hUnsat, hSat, hLk⟩

end

#assert_std3 v2ArbKissat_whnf_zeroToCic_sound
#assert_std3 v2ArbKissat_whnf_constFastpath_zeroToCic_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitKissatWhnf
