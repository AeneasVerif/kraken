/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcStage3a
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseSafe
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargePass5Base
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseInd
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Full `0`-TC-Hyp Closure — Shard 3b: `0`-TC-Hyp Stage-3 Field Step
  (`SingleFile/UnivV2IndObsFull0TcStage3b`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`f0_s3PlanPosBinders_le`, `f0_s3PlanFieldLoop_le`, `f0_tele_field_mkLoc_step`, &
   `f0_tele_field_afterSort`:**
   plan-monotonicity helpers plus the binder-push / instantiation and universe + positivity
   continuations for a constructor field (`i ≥ nparams`).
2. **`f0_tele_field_step` (`0` TC hyps!):**
   walks the compiled Stage-3 field-check step (`i ≥ nparams`) directly on real
   `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` using:
   - Wrapper 3 (`v2IndFull0Tc_s3_tcInfer_of_engine`),
   - Wrapper 4 (`v2IndFull0Tc_s3_tcEnsureSort_of_engine`),
   - `v2Obs_ctorFieldUniv_walk`,
   - **`v2IndFull0Tc_checkPositivity_of_canon`** (`0` TC hyps, `0` `v2ObsTcWhnfReady`!),
   - `v2Obs_mkLocalForExact_of_canon` + `lk_expr_instantiate1`,
   preserving `v2IndFull0TcS3CacheReady plan`, `v2ObsLctxMatchesPlan plan`,
   `v2IndTcEngS3LctxOk`, `td'.envVer = lkTcEnvVerTag envRaw ed.ver`, and exact `s3PlanFieldLoop`
   `ngIdx` advancement! (The full `f0_ctorTele_walk` loop lives in `UnivV2IndObsFull0TcStage3c`.)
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
    throwError "SingleFile.UnivV2IndObsFull0TcStage3b leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcStage3b

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open TypeChecker.EngineWpState
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec
open UnivTcCicEnvWpBase (SfFVarStore)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcDefEqStructWpBase (vLCtxFreshFVar)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcFullCicBase (lkExprLC)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundCtors
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeTcAdapters
open UnivV2SimpleIndSafeChecks1 UnivV2SimpleIndSafeCheckCtorsBase
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage3Base
open UnivV2IndObsStage3Walk UnivV2IndObsStage3TeleBase
open UnivV2IndObsDischargePass5Base (v2Obs_p5_inst1_step v2Obs_p5_lctxFvarTy_push)
open UnivV2IndObsCalleesCloseSafe UnivV2SoundStepLeafCloseInd
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnfCore
open UnivV2IndObsFieldBridgeC1 (v2ObsMkLocalForExactSpec v2Obs_mkLocalForExact_of_canon)
open UnivV2IndObsStage13SemProps (v2Obs_okInd1 v2Obs_noStructProj)
open UnivV2IndObsWireBase UnivV2IndObsWireTcVer UnivV2IndObsWirePos
open UnivV2IndObsWireStage3a (v2ObsWire_canon_has_level_norm_zero
  v2ObsWire_canon_has_level_is_geq_le)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData)
open UnivV2Tc4DischargeInv (v2TcFVarStoreWf)
open UnivV2Tc4Part2Meta (v2FvStSort7 v2Sort6Bound v2Sort6Bound_to_sort7Type
  v2Sort7OrBareSort_of_sort7)
open UnivV2IndObsTcEngCore
open UnivV2IndObsTcEngStage3TdOk (v2IndTcEngS3LctxOk)
open UnivV2IndObsFull0TcPlan
open UnivV2IndObsFull0TcWrappers
open UnivV2IndObsFull0TcPosBase
open UnivV2IndObsFull0TcPosHasOcc
open UnivV2IndObsFull0TcPos
open UnivV2IndObsFull0TcStage3a
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Field Binder Push & Instantiation Helper (`f0_tele_field_mkLoc_step`) -/

public theorem f0_s3PlanPosBinders_le (pfxNm indNm : LkName) :
    ∀ (k ng : Nat) (e : LkExpr), (s3PlanPosBinders pfxNm indNm k ng e).2 ≤ ng + k
  | 0, _, _ => Nat.le_refl _
  | k + 1, ng, e => by
    dsimp only [s3PlanPosBinders]
    split
    · omega
    · cases e with
      | forallE _ _ b _ =>
        have h := f0_s3PlanPosBinders_le pfxNm indNm k (ng + 1)
          (b.instantiatePure 0 [.fvar (.num pfxNm ng)] false)
        dsimp only; omega
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
        | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => dsimp only; omega

public theorem f0_s3PlanFieldLoop_le (pfxNm indNm : LkName) :
    ∀ (fl ng : Nat) (e : LkExpr), (s3PlanFieldLoop pfxNm indNm ng fl e).2 ≤ ng + fl * 257
  | 0, _, _ => Nat.le_refl _
  | fl + 1, ng, e => by
    cases e with
    | forallE _ d b _ =>
      dsimp only [s3PlanFieldLoop]
      have hP := f0_s3PlanPosBinders_le pfxNm indNm 256 ng d
      have hF := f0_s3PlanFieldLoop_le pfxNm indNm fl
        ((s3PlanPosBinders pfxNm indNm 256 ng d).2 + 1)
        (b.instantiatePure 0 [.fvar (.num pfxNm (s3PlanPosBinders pfxNm indNm 256 ng d).2)] false)
      omega
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => simp [s3PlanFieldLoop]

private theorem f0_leOn_t3 {H1 H2 H3 : LkHeapMap} {R1 R2 R3 : Bag}
    (h12 : LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2)
    (h23 : LkHeapLeOn (HeapReach H2 (rcSupp R2)) H2 H3)
    (hSub1 : ∀ q, R3 q ≤ R1 q) (hSub2 : ∀ q, R3 q ≤ R2 q) :
    LkHeapLeOn (HeapReach H1 (rcSupp R3)) H1 H3 :=
  LkHeapLeOn.trans
    (h12.anti fun _ => heapReach_mono_roots fun q hq => by
      have := hSub1 q; simp only [rcSupp] at hq ⊢; omega)
    (h23.anti fun p hp => heapReach_mono_roots
      (fun q hq => by have := hSub2 q; simp only [rcSupp] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H1 _)
        (h12.anti fun _ => heapReach_mono_roots fun q hq => by
          have := hSub1 q; simp only [rcSupp] at hq ⊢; omega)
        (fun _ hq => TwoZoneReach.root hq) p hp))

private theorem f0_mkLoc_outer_dom {st rt pool envRaw stRaw lh ln lh7 ln7 nparams indName ic
    ngPfx ngC ng7 nindices : BitVec 64} {te : BitVec 32} {par ta : List (BitVec 64)}
    {Fcc : Mem 64 → Prop} :
    ∀ q mx,
      v2IndTcOuterMem st rt pool envRaw stRaw lh7 ln7 te
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ng7 nindices par ta Fcc) mx →
      (∀ m0, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta Fcc) m0 →
          q ∈ m0) → q ∈ mx := fun q mx hmx h0 =>
  v2Obs_cell64_dom_eq (st + 168#64) lh lh7 (F := cell64 (st + 176#64) ln7 ⋆
    cell64 (st + 200#64) ng7 ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
    cell (t := i32) (st + 164#64) te ⋆ cell64 (st + 184#64) pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
    cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) ic ⋆
    cell64 (st + 192#64) ngPfx ⋆ cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
    array64 (st + 2096#64) ta ⋆ Fcc) mx
    (by unfold v2IndTcOuterMem sfLocalCtxMem v2IndPosExtraMem sfNameGenMem at hmx
        rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
          BitVec.add_assoc st 192#64 8#64,
          show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
          show (168#64 : BitVec 64) + 16#64 = 184#64 by decide,
          show (192#64 : BitVec 64) + 8#64 = 200#64 by decide] at hmx; fperm hmx)
    fun mA hmA =>
  v2Obs_cell64_dom_eq (st + 176#64) ln ln7 (F := cell64 (st + 168#64) lh ⋆
    cell64 (st + 200#64) ng7 ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
    cell (t := i32) (st + 164#64) te ⋆ cell64 (st + 184#64) pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
    cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) ic ⋆
    cell64 (st + 192#64) ngPfx ⋆ cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
    array64 (st + 2096#64) ta ⋆ Fcc) mA (by fperm hmA) fun mB hmB =>
  v2Obs_cell64_dom_eq (st + 200#64) ngC ng7 (F := cell64 (st + 168#64) lh ⋆
    cell64 (st + 176#64) ln ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
    cell (t := i32) (st + 164#64) te ⋆ cell64 (st + 184#64) pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
    cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) ic ⋆
    cell64 (st + 192#64) ngPfx ⋆ cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
    array64 (st + 2096#64) ta ⋆ Fcc) mB (by fperm hmB) fun mD hmD => h0 mD (by
    unfold v2IndTcOuterMem sfLocalCtxMem v2IndPosExtraMem sfNameGenMem
    rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
      BitVec.add_assoc st 192#64 8#64,
      show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
      show (168#64 : BitVec 64) + 16#64 = 184#64 by decide,
      show (192#64 : BitVec 64) + 8#64 = 200#64 by decide]; fperm hmD)

private theorem f0_tele_field_mkLoc_step {Γc : Env} {plan : SfFVarStore} {budInd : VBudget}
    {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lh ln sh lparams nparams indName origTy ctors ic ngPfx ngC
      nindices rl rn cur i : BitVec 64} {te isImp hasPrj hasLE : BitVec 32}
    {par ta seen lctxN lctxNSav : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {rest : Bag}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {resLvl : VLevel} {isKB hasLEB : Bool} {Δ : VLCtx}
    {unE : LkName} {domE bdE : LkExpr} {biE : LkBinderInfo} {domV : VExpr}
    {F : Mem 64 → Prop} {m : Mem 64}
    {onDone : BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop}
    {onNext : BitVec 64 → Mem 64 → Prop}
    (hPlanWf : ∀ tdPfxNm tdNgIdx, v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdNgIdx →
      v2TcFVarStoreWf lkKernelFreshName tdPfxNm 0 tdNgIdx plan)
    (hPlanS7 : v2FvStSort7 lps (fun j => (List.replicate lps.length 1).getD j 0) plan)
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForExactSpec)
    (hNoStruct : v2Obs_noStructProj (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩,
      false⟩)))
    (hst192 : st + 192#64 ≠ 0#64) (hngLt : ngC.toNat < 0xFFFFFFFF)
    (hCurNe : cur ≠ 0#64) (hCurL : LiveExprIn H cur (.forallE unE domE bdE biE))
    (hDomLc : lkExprLC domE) (hDomNo : tcNoLitProjMData domE = true)
    (hDomNl : v2ObsExprNoLet domE = true)
    (hDomS6 : v2Sort6Bound lps (fun j => (List.replicate lps.length 1).getD j 0) domE)
    (hDomTr :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps Δ domE domV)
    (huD : ∃ uD, uD.eval (fun j => (List.replicate lps.length 1).getD j 0) ≤ 8 ∧
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      HasTypeCastB (fun k => k ≤ 8) budInd (vd0.addIndTypes env) (fun _ _ _ _ _ _ => False)
        lps.length (fun j => (List.replicate lps.length 1).getD j 0) Δ.toVCtx domV (.sort uD))
    (hPlanHead : plan (.num lkKernelFreshName ngC.toNat) = some (.cdecl domE))
    (hPfx : LiveNameIn H ngPfx lkKernelFreshName)
    (hSav : LiveLctxChainMemSafe H lctxNSav sh) (hSub : ∀ p ∈ lctxNSav, p ∈ lctxN)
    (hAl : V2IndObsEnvTableAligned m ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩,
      false⟩)))
    (hSlot : v2ObsEnvSlotsMatch H ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩,
      false⟩)))
    (hCd : v2ObsLctxAllCdecl H lctxN)
    (hFr : v2ObsLctxFreshAt lkKernelFreshName ngC H lctxN) (hNdL : v2ObsLctxNoDup H lctxN)
    (hLctxOk :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndTcEngS3LctxOk budInd (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
        H lctxN lh Δ)
    (hMatchP : v2ObsLctxMatchesPlan plan H lctxN)
    (hRdy :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndFull0TcS3CacheReady plan budInd (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
        H envRaw ed lctxN td)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m)
    (hOnErr : ∀ (curX lhX lnX ngX : BitVec 64) (lctxNX : List (BitVec 64)) (HX : LkHeapMap)
      (mX : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H HX →
      v2IndTcPre st rt pool envRaw stRaw lhX lnX te HX ext ed td lctxNX
        (bagAdd (v2BagOfOptPtr curX) (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngX nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) mX →
      onDone curX i 15#32 mX)
    (hOnNxt : ∀ (lh' ln' ng' nxt : BitVec 64) (lctxN' : List (BitVec 64)) (H' : LkHeapMap)
      (m' : Mem 64),
      ng' = ngC + 1#64 → nxt ≠ 0#64 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H H' →
      LiveExprIn H' nxt (bdE.instantiatePure 0 [.fvar (.num lkKernelFreshName ngC.toNat)] false) →
      vLCtxFreshFVar Δ (.num lkKernelFreshName ngC.toNat) →
      LiveLctxChainMemSafe H' lctxNSav sh → (∀ p ∈ lctxNSav, p ∈ lctxN') →
      V2IndObsEnvTableAligned m' ed
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
      v2ObsEnvSlotsMatch H' ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
      v2ObsLctxAllCdecl H' lctxN' →
      v2ObsLctxFreshAt lkKernelFreshName ng' H' lctxN' → v2ObsLctxNoDup H' lctxN' →
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndTcEngS3LctxOk budInd (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
        H' lctxN' lh' (Δ.pushLam (some (.num lkKernelFreshName ngC.toNat)) domV) →
      v2ObsLctxMatchesPlan plan H' lctxN' →
      v2IndFull0TcS3CacheReady plan budInd (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
        H' envRaw ed lctxN' td →
      v2IndTcPre st rt pool envRaw stRaw lh' ln' te H' ext ed td lctxN'
        (bagAdd (v2BagOfOptPtr nxt) (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
      onNext nxt m') :
    v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ()) (fun loc m11 =>
      if loc = 0#64 then onDone cur i 15#32 m11
      else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd =>
        v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, loc, ()) fun nxt =>
          v2Call Γc "lk_dec" [i64, i64] [i32] (rt, loc, ()) fun _ =>
            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) fun _ m15 =>
              if nxt = 0#64 then onDone 0#64 i 15#32 m15 else onNext nxt m15) m11) m := by
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let envInd := vd0.addIndTypes env
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let us1 := List.replicate lps.length 1
  let v1 : Nat → Nat := fun j => us1.getD j 0
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let Fcc := v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F
  let fidNew : LkName := .num lkKernelFreshName ngC.toNat
  obtain ⟨uD, huDLe, hDomTy1⟩ := huD
  have hPre_ := hPre
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, hInv0, b10, hFr0, hm0⟩ := hPre_
  have hCurL' := hCurL; obtain ⟨_, _, bdP, hcPi, _, _, hBdL⟩ := hCurL'
  have ⟨eBd, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi (k := 2) (by simp) (by simp)
  have hCurRa : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr cur) Rkeep))))) cur := TwoZoneReach.root (by
    simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle, ↓reduceIte]; omega)
  let Rmk := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr cur)
    (bagAdd (v2BagOfOptPtr sh) rest)))
  let Fmk := td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
    cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 104#64) ic ⋆ cell64 (st + 216#64) nindices ⋆
    array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆ Fcc
  have hInvMk : v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rmk)) := by
    have hB : bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rmk) =
        bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr cur) Rkeep))) := by funext q; simp only [Rmk, Rkeep, bagAdd]; omega
    exact hB ▸ hInv0
  have hFrMk : LkExtFramed ext (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
      sfNameGenMem (st + 192#64) ngPfx ngC ⋆ Fmk) := fun q c hq mx hmx =>
    hFr0 q c hq mx (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; dsimp only [Fmk] at hmx; fperm hmx)
  have hmMk : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
      sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ngC ⋆ Fmk) m := by
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; dsimp only [Fmk]; fperm hm0
  have hCurRMk : HeapReach H (rcSupp Rmk) cur := TwoZoneReach.root (by
    simp only [Rmk, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle, ↓reduceIte]
    omega)
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun loc m7 => ∃ lh7 ln7 ng7 H7 lctxN7,
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rmk)))) H H7 ∧
      (ng7 = ngC ∨ ng7 = ngC + 1#64) ∧ LiveLctxChainMemSafe H7 lctxN7 lh7 ∧
      v2ObsLctxFreshAt lkKernelFreshName ng7 H7 lctxN7 ∧ v2ObsLctxNoDup H7 lctxN7 ∧
      v2HeapInv H7 (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr lh7)
        (bagAdd (v2BagOfOptPtr ngPfx) Rmk))) ∧
      (loc = 0#64 → lh7 = lh ∧ lctxN7 = lctxN) ∧
      (loc ≠ 0#64 → ng7 = ngC + 1#64 ∧ LiveExprIn H7 loc (.fvar fidNew) ∧
        lctxN7 = lh7 :: lctxN ∧ v2ObsLctxFvarTy H7 lctxN7 fidNew domE ∧
        ∀ fid' ty', v2ObsLctxFvarTy H lctxN fid' ty' → fid' ≠ fidNew) ∧
      (LkTwoZoneExtInv rt H7 LkPersistMap.empty ext ⋆ cell64 st rt ⋆
       sfLocalCtxMem (st + 168#64) lh7 ln7 pool ⋆ sfNameGenMem (st + 192#64) ngPfx ng7 ⋆ Fmk) m7)
    hMkLoc ⟨rt, lh, ln, pool, ngPfx, ngC, H, ext, Rmk, lctxN, lkKernelFreshName, unE, domE, bdE,
      biE, Fmk, b3, hst192, hngLt, hLctxOk.1.1, hPfx, hFr, hNdL, hCurL, hCurRMk, hInvMk, hFrMk,
      hmMk, fun loc lh7 ln7 ng7 H7 lctxN7 m7 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
        ⟨lh7, ln7, ng7, H7, lctxN7, a1, a2, a3, a4, a5, a6, a7,
          fun hne => let ⟨z1, z2, z3, _, z5, z6⟩ := a8 hne; ⟨z1, z2, z3, z5, z6⟩, a9⟩⟩)
    fun loc m7 ⟨lh7, ln7, ng7, H7, lctxN7, hLe07, _, hLc7, hFr7, hNd7, hInv7, hloc0f,
      hlocNe, hm7⟩ => ?_
  have hLe07_all : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur) Rkeep)))))) H H7 :=
    hLe07.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rmk, Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
  have hWf7 : LkHeapWf H7 := hInv7.1.1
  have hInv7' : v2HeapInv H7 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh7)
      (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr cur) Rkeep))))) := by
    have hB : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh7)
        (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr cur) Rkeep)))) =
        bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr lh7)
          (bagAdd (v2BagOfOptPtr ngPfx) Rmk)) := by funext q; simp only [Rmk, Rkeep, bagAdd]; omega
    exact hB ▸ hInv7
  have hSp7 := v2Obs_extSplit_dom_eq b10 (f0_mkLoc_outer_dom (lh7 := lh7) (ln7 := ln7)
    (ng7 := ng7))
  have hm7' : (LkTwoZoneExtInv rt H7 LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh7 ln7 te H7 ext ed td
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ng7 nindices par ta Fcc)) m7 := by
    have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H) (HB := H7))
      (by dsimp only [Fmk] at hm7; fperm hm7 : (td.mem (H, ext) stRaw rt pool envRaw ⋆ _) m7)
    have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H) (HB := H7))
      (by fperm h1 : (ed.mem (H, ext) envRaw ⋆ _) m7)
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm h2
  have hPre7 : v2IndTcPre st rt pool envRaw stRaw lh7 ln7 te H7 ext ed td lctxN7
      (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr cur) Rkeep))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ng7 nindices par ta Fcc) m7 :=
    ⟨b1, b2, b3,
     sfSafeEnvInv_preserve (KeepRaw := fun _ => True) b4
       (lkDecodePreservesOn_of_heapLeOn
         (hLe07_all.anti fun p hp => heapReach_mono_roots
           (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
         (fun _ _ _ h => h)) hWf7,
     sfSafeTcInv_preserve (KeepRaw := fun _ => True) b5
       (lkDecodePreservesOn_of_heapLeOn
         (hLe07_all.anti fun p hp => heapReach_mono_roots
           (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
         (fun _ _ _ h => h)),
     v2_pos_envRecArityOk_mono (R := bagEmpty) b4 b6 hWf7
       (hLe07_all.anti fun p hp => heapReach_mono_roots
         (fun q hq => by simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega) hp),
     b7, hLc7, hInv7', hSp7,
     fun q c hq mx hmx => v2ExtFramed_of_split (H := H7) (rt := rt) (pool := pool) hSp7 q c hq mx
       (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm7'⟩
  have hLe07_k : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag Rkeep))) H H7 :=
    hLe07_all.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
  by_cases hloc0 : loc = 0#64
  · rw [ite_eq_left hloc0]
    have hPre7' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur) Rkeep)
      (fun q => by subst hloc0; simp only [Rkeep, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]
                   omega) hPre7
    exact hOnErr cur lh7 ln7 ng7 lctxN7 H7 m7 hLe07_k hPre7'
  · rw [ite_eq_right hloc0]
    obtain ⟨hng7Eq, hLocL7, hPush7, hLocTy7, hFresh7⟩ := hlocNe hloc0
    have hLhR0 : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur) Rkeep))))) lh :=
      pl_lctx_lh_reach hLctxOk.1.1 fun q hq => by simp only [bagAdd]; omega
    have hSav7 : LiveLctxChainMemSafe H7 lctxNSav sh := by
      cases hSav with
      | nil => exact .nil
      | cons hnin hc hent hrest =>
        exact liveLctxChainMemSafe_mono_on hLe07_k (heapClosed_reach H _) (TwoZoneReach.root (by
          simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle, ↓reduceIte]
          omega)) (.cons hnin hc hent hrest)
    have hSub7 : ∀ p ∈ lctxNSav, p ∈ lctxN7 := fun p hp =>
      hPush7 ▸ List.mem_cons_of_mem _ (hSub p hp)
    have hSlot7 := v2Obs_envSlotsMatch_mono (R := bagAdd td.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr cur) Rkeep))) b4 hWf7
      (hLe07_all.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hSlot
    have hLocTy7' := hLocTy7
    obtain ⟨q1, dp1, np1, ip1, fp1, up1, tp1, idx1, un1, bi1, hq1, hcN1, hcD1, hi1, hf1, hu1,
      ht1⟩ := hLocTy7'
    have hq1Eq : q1 = lh7 := by
      rw [hPush7] at hq1; rcases List.mem_cons.mp hq1 with rfl | htl
      · rfl
      · exact False.elim (hFresh7 fidNew domE (pl_lctxFvarTy_back hLctxOk.1.1 hWf7 hLhR0 hLe07_all
          ⟨q1, dp1, np1, ip1, fp1, up1, tp1, idx1, un1, bi1, htl, hcN1, hcD1, hi1, hf1, hu1, ht1⟩)
          rfl)
    subst q1
    have hCd7 : v2ObsLctxAllCdecl H7 lctxN7 := fun q hq => by
      rw [hPush7] at hq; rcases List.mem_cons.mp hq with rfl | htl
      · exact ⟨dp1, np1, _, hcN1, ip1, fp1, up1, tp1, _, hcD1⟩
      · exact v2Obs_lctxAllCdecl_mono hLe07_all hLctxOk.1.1 hLhR0 hCd q htl
    have hPfxAll7 : v2ObsLctxAllFvarPfx lkKernelFreshName H7 lctxN7 := fun q hq => by
      rw [hPush7] at hq; rcases List.mem_cons.mp hq with rfl | htl
      · exact ⟨dp1, np1, _, hcN1, ip1, fp1, up1, tp1, _, ngC.toNat, hcD1, hf1⟩
      · exact v2ObsWire_lctxAllFvarPfx_mono hLe07_all hLctxOk.1.1 hLhR0 hLctxOk.2.2.2.1 q htl
    have hRdy7 : v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H7
        envRaw ed lctxN7 td := by
      have hR := v2IndFull0Tc_s3CacheReady_mono (rt := rt) (pool := pool)
        (R1 := bagAdd (v2BagOfOptPtr cur) Rkeep) hPlanWf hPlanS7 b5 hLctxOk.1.1 hWf7 hLe07_all hRdy
      exact ⟨⟨hR.1.1, hPfxAll7, hR.1.2.2⟩, hR.2.1, hR.2.2⟩
    have hBack7 : ∀ id tyE, v2ObsLctxFvarTy H7 lctxN7 id tyE →
        (id = fidNew ∧ tyE = domE) ∨ v2ObsLctxFvarTy H lctxN id tyE := by
      intro id tyE ⟨q0, dp0, np0, ip0, fp0, up0, tp0, idx0, un0, bi0, hq0, hcN, hcD, hi0, hf0,
        hu0, ht0⟩
      rw [hPush7] at hq0; rcases List.mem_cons.mp hq0 with rfl | htl
      · obtain ⟨_, hOs, _⟩ := lkTwoZoneCtor_det (fun _ => Or.inr rfl) hcN hcN1
        injection hOs with hdp _; subst dp0
        obtain ⟨_, hOsD, _⟩ := lkTwoZoneCtor_det (fun _ => Or.inr rfl) hcD hcD1
        injection hOsD with _ h1; injection h1 with hfp h2; injection h2 with _ h3
        injection h3 with htp _; subst fp0; subst tp0
        exact Or.inl ⟨liveNameIn_func hWf7 hf0 hf1, liveExprIn_func hWf7 ht0 ht1⟩
      · exact Or.inr (pl_lctxFvarTy_back hLctxOk.1.1 hWf7 hLhR0 hLe07_all
          ⟨q0, dp0, np0, ip0, fp0, up0, tp0, idx0, un0, bi0, htl, hcN, hcD, hi0, hf0, hu0, ht0⟩)
    have hMatchP7 : v2ObsLctxMatchesPlan plan H7 lctxN7 := fun id tyE hTy => by
      rcases hBack7 id tyE hTy with ⟨rfl, rfl⟩ | hOld
      · exact hPlanHead
      · exact hMatchP id tyE hOld
    have hFreshΔ : vLCtxFreshFVar Δ fidNew := fun entry hent heq =>
      let ⟨tyE, hty⟩ := v2ObsWire_fvarInLctx_to_fvarTy hCd
        (v2ObsWire_lctxOk_fvar hLctxOk.1 entry hent fidNew heq)
      hFresh7 fidNew tyE hty rfl
    have hLctx7 : v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps lkKernelFreshName H7 lctxN7 lh7
        (Δ.pushLam (some fidNew) domV) := by
      have hWire7 : v2ObsWireLctxOk (fun j => j ≤ 8) budInd envInd lkenvTmp lps
          (v2Obs_okInd1 lps) H7 lctxN7 lh7 (Δ.pushLam (some fidNew) domV) := by
        refine ⟨hLc7, ⟨hFreshΔ, hLctxOk.1.2.1⟩, fun e he => by
            rcases List.mem_cons.mp he with rfl | htl
            · trivial
            · exact hLctxOk.1.2.2.1 e htl,
          fun pfx fid A' tl hEq => ?_, fun us _ hOkUs => by
            have hEq : us = us1 := hOkUs; subst hEq
            exact .cons (hLctxOk.1.2.2.2.2 us1 List.length_replicate rfl) huDLe hDomTy1⟩
        cases pfx with
        | nil =>
          injection hEq with hhd htl; injection hhd with hfid hld
          injection hfid with hfid'; injection hld with hA'; subst hfid'; subst hA'
          have hΔEq : ({ entries := tl } : VLCtx) = Δ := by cases Δ; simpa using htl.symm
          exact ⟨domE, hLocTy7, hΔEq ▸ hDomTr⟩
        | cons _ pfx' =>
          injection hEq with _ htl
          obtain ⟨tyE, hTyOld, hTrOld⟩ := hLctxOk.1.2.2.2.1 pfx' fid A' tl htl
          exact ⟨tyE, v2Obs_p5_lctxFvarTy_push hLe07_all hLctxOk.1.1 hLhR0 hPush7 hTyOld, hTrOld⟩
      have hCh7 : UnivTcCicUnifiedWpBase.LiveVLCtxChainWfCastB (fun j => j ≤ 8) budInd envInd
          (fun _ _ _ _ _ _ => False) lkenvTmp lps v1 H7 lh7
          (Δ.pushLam (some fidNew) domV).entries := by
        have hLc7' := hLc7; rw [hPush7] at hLc7'
        cases hLc7' with
        | @cons _ dp0 np0 _ _ _ hcNd _ hrest0 =>
          have hNpEq : np0 = lh := by
            cases hLctxOk.1.1 with | nil => cases hrest0; rfl | cons _ _ _ _ => cases hrest0; rfl
          have hChOld : UnivTcCicUnifiedWpBase.LiveVLCtxChainWfCastB (fun j => j ≤ 8) budInd envInd
              (fun _ _ _ _ _ _ => False) lkenvTmp lps v1 H7 np0 Δ.entries := by
            rw [hNpEq]; have hCh0 := hLctxOk.2.2.1; have hLen0 := hLctxOk.2.1
            have hLc0 := hLctxOk.1.1; generalize Δ.entries = es at hCh0 hLen0 ⊢
            cases es with
            | nil => exact hCh0
            | cons _ _ =>
              have hne : lh ≠ 1#64 := by
                cases hLc0 with
                | nil => simp at hLen0
                | cons _ hc _ _ =>
                  exact fun h1 => by rw [h1] at hc; exact absurd hc.2.1 (by decide)
              exact UnivTcCicUnifiedWpBase.liveVLCtxChainWfCastB_mono_on
                hLe07_all (heapClosed_reach H _) (hLhR0 hne) hCh0
          obtain ⟨_, hOs1, _⟩ := lkTwoZoneCtor_det (fun _ => Or.inr rfl) hcNd hcN1
          injection hOs1 with hdp1 hnp1; injection hnp1 with hnp1' _; subst dp1; subst np1
          exact ⟨dp0, np0, ip1, fp1, up1, tp1, idx1, fidNew, un1, domE, bi1, uD, hcN1, hcD1, hi1,
            hf1, hu1, ht1, rfl, hDomLc,
            fun _ _ => UnivV2IndObsStage13SemProps.v2Obs_trExprCohSub_of_noStructProj hNoStruct _ _,
            hDomTr, huDLe, hDomTy1, hChOld⟩
      refine ⟨hWire7, by simp [VLCtx.pushLam, hPush7, hLctxOk.2.1], hCh7, hPfxAll7,
        fun id tyE hTy => ?_⟩
      rcases hBack7 id tyE hTy with ⟨_, rfl⟩ | hOld
      · exact ⟨v2Sort6Bound_to_sort7Type hDomS6, hDomNo, hDomNl⟩
      · exact hLctxOk.2.2.2.2 id tyE hOld
    have hLh7 := lkTwoZoneExt_to_liveHeapInv (by fperm hm7') hInv7'.1.2.2.2.2.2.1
    have hcPi7 := lkTwoZoneCtor_monoOn hLe07_all.to_lkHeapMonoOn hCurRa hcPi
    have ⟨eBd7, _, _, hGetBd7⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi7 (k := 2) (by simp) (by simp)
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun b mx => b = bdP ∧ mx = m7) hGet
      (hGetBd7 (by decide) m7 hLh7 _ _ ⟨rfl, rfl⟩)) fun b mx ⟨hbEq, hmx⟩ => ?_
    cases hbEq; cases hmx
    have hBdL7 := liveExprIn_mono_on hLe07_all (heapClosed_reach H _) (TwoZoneReach.step hCurRa eBd)
      hBdL
    have hBdR7 : HeapReach H7 (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh7)
        (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr cur) Rkeep)))))) bdP :=
      TwoZoneReach.step (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle, ↓reduceIte]
        omega)) eBd7
    have hLocR7 : HeapReach H7 (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh7)
        (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr cur) Rkeep)))))) loc :=
      TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hloc0, bagSingle, ↓reduceIte]; omega)
    refine ⟨_, v2Obs_p5_inst1_step hInst hPre7 hBdL7 hBdR7 hLocL7 hLocR7
      (fun nxt H8 m8 hLe78 hNxtL8 hPre8 => ?_), fun _ _ h => h⟩
    have hPre8Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr loc)
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr nxt) Rkeep)))
      (fun q => by simp only [bagAdd]; omega) hPre8
    refine ⟨_, v2_pos_dec_extra_step hDec hloc0 hPre8Sw fun _ H9 m9 hLe89 hPre9 => ?_,
      fun _ _ h => h⟩
    refine ⟨_, v2_pos_dec_extra_step hDec hCurNe hPre9 fun _ H10 m10 hLe910 hPre10 => ?_,
      fun _ _ h => h⟩
    let R710 := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh7) Rkeep))
    have hLe79 := f0_leOn_t3 hLe78 hLe89 (R3 := R710) (fun q => by simp only [R710, bagAdd]; omega)
      (fun q => by simp only [R710, bagAdd]; omega)
    have hLe710 := f0_leOn_t3 hLe79 hLe910 (R3 := R710)
      (fun q => by simp only [R710, bagAdd]; omega) (fun q => by simp only [R710, bagAdd]; omega)
    have hLe010_k := f0_leOn_t3 hLe07_k hLe710 (R3 := bagAdd ed.bag Rkeep)
      (fun q => by simp only [Rkeep, bagAdd]; omega)
      (fun q => by simp only [R710, Rkeep, bagAdd]; omega)
    have hWf10 := hPre10.2.2.2.2.2.2.2.2.1.1.1
    have hLh7R : lh7 ≠ 1#64 → HeapReach H7 (rcSupp R710) lh7 :=
      pl_lctx_lh_reach hLc7 fun q hq => by simp only [R710, bagAdd]; omega
    have hSav10 : LiveLctxChainMemSafe H10 lctxNSav sh := by
      cases hSav7 with
      | nil => exact .nil
      | cons hnin hc hent hrest =>
        exact liveLctxChainMemSafe_mono_on hLe710 (heapClosed_reach H7 _) (TwoZoneReach.root (by
          simp only [R710, Rkeep, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle,
            ↓reduceIte]; omega)) (.cons hnin hc hent hrest)
    by_cases hnxt0 : nxt = 0#64
    · rw [ite_eq_left hnxt0]
      exact hOnErr 0#64 lh7 ln7 ng7 lctxN7 H10 m10 hLe010_k (hnxt0 ▸ hPre10)
    · rw [ite_eq_right hnxt0]
      have hNxtL9 := liveExprIn_mono_on hLe89 (heapClosed_reach H8 _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hnxt0, bagSingle, ↓reduceIte]
        omega)) (hNxtL8 hnxt0)
      have hNxtL10 := liveExprIn_mono_on hLe910 (heapClosed_reach H9 _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hnxt0, bagSingle, ↓reduceIte]
        omega)) hNxtL9
      exact hOnNxt lh7 ln7 ng7 nxt lctxN7 H10 m10 hng7Eq hnxt0 hLe010_k hNxtL10 hFreshΔ hSav10 hSub7
        (v2Obs_al_of_tcPre hPre hPre10 (hLe010_k.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hAl)
        (v2Obs_envSlotsMatch_mono (R := bagAdd td.bag (bagAdd (v2BagOfOptPtr lh7) Rkeep))
          hPre7.2.2.2.1 hWf10 (hLe710.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [R710, rcSupp, bagAdd] at hq ⊢; omega) hSlot7)
        (v2Obs_lctxAllCdecl_mono hLe710 hLc7 hLh7R hCd7)
        (v2ObsLctxFreshAt_mono hLe710 hWf10 hLc7 hLh7R (Nat.le_refl _) hFr7)
        (v2ObsLctxNoDup_mono hLe710 hWf10 hLc7 hLh7R hNd7)
        (pl_s3LctxOk_mono (R := bagAdd td.bag (bagAdd ed.bag Rkeep)) hWf10
          (hLe710.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [R710, rcSupp, bagAdd] at hq ⊢; omega) hLctx7)
        (fun id tyE hTy => hMatchP7 id tyE (pl_lctxFvarTy_back hLc7 hWf10 hLh7R hLe710 hTy))
        (v2IndFull0Tc_s3CacheReady_mono (rt := rt) (pool := pool) (R1 := Rkeep) hPlanWf hPlanS7
          hPre7.2.2.2.2.1 hLc7 hWf10 hLe710 hRdy7)
        hPre10

/-! ## 2. Field Universe + Positivity + Binder-Push Continuation (`f0_tele_field_afterSort`) -/

private theorem f0_tele_field_pre4_of_univ
    {st rt pool envRaw stRaw lh ln lparams nparams indName origTy ctors ic ngPfx ngIdx nindices
      rl rn cur : BitVec 64} {te2 isImp hasPrj hasLE : BitVec 32}
    {par ta seen lctxN : List (BitVec 64)} {H3 H4 : LkHeapMap} {ext2 : AllocMap}
    {ed : LkDecodeEnvData} {td2 : LkDecodeTcStateData} {Rextra Rkeep : Bag}
    {F : Mem 64 → Prop} {m8 : Mem 64}
    (hPre3 : v2IndTcPre st rt pool envRaw stRaw lh ln te2 H3 ext2 ed td2 lctxN
      (bagAdd Rextra (bagAdd (v2BagOfOptPtr cur) Rkeep))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m8 → False → True)
    {R4 : Bag} (hR4 : R4 = bagAdd td2.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr cur) Rkeep))))
    (hPre3' : v2IndTcPre st rt pool envRaw stRaw lh ln te2 H3 ext2 ed td2 lctxN
      (bagAdd Rextra (bagAdd (v2BagOfOptPtr cur) Rkeep))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m8 → True)
    (c1 : rt ≠ 0#64) (c2 : st + 4912#64 ≠ 0#64) (c3 : st + 168#64 ≠ 0#64)
    (c4 : sfSafeEnvInv (H3, ext2) envRaw ed)
    (c5 : sfSafeTcInv (H3, ext2) stRaw envRaw td2)
    (c6 : v2EnvRecArityOk (H3, ext2) ed) (c7 : td2.ngIdx.toNat ≤ 0xFFFFFFFF)
    (c8 : LiveLctxChainMemSafe H3 lctxN lh)
    (c10 : v2ExtFramedSplit ext2 0#64 stRaw envRaw ed td2
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln te2
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F))))
    {Rnew : Bag} (hLe34 : LkHeapLeOn (HeapReach H3 (rcSupp R4)) H3 H4)
    (hInv4 : v2HeapInv H4 (bagAdd td2.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) Rnew))))
    (hm8 : (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext2 ⋆
      cell64 (st + 8#64) pool ⋆ cell64 (st + 112#64) rl ⋆
      cell (t := i32) (st + 140#64) isImp ⋆ cell (t := i32) (st + 148#64) hasPrj ⋆
      cell (t := i32) (st + 156#64) hasLE ⋆
      (td2.mem (H3, ext2) stRaw rt pool envRaw ⋆ ed.mem (H3, ext2) envRaw ⋆
       cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
       sfLocalCtxMem (st + 168#64) lh ln pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
       cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) ic ⋆
       sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) nindices ⋆
       array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
       cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆
       cell64 (st + 128#64) rn ⋆ array64 (st + 1584#64) seen ⋆ F)) m8) :
    v2IndTcPre st rt pool envRaw stRaw lh ln te2 H4 ext2 ed td2 lctxN Rnew
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m8 := by
  have _ := hPre3; have _ := hPre3'; subst hR4
  have hWf4 := hInv4.1.1
  have hm8' : (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext2 ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln te2 H4 ext2 ed td2
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F))) m8 := by
    have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H3) (HB := H4))
      (by fperm hm8 : (td2.mem (H3, ext2) stRaw rt pool envRaw ⋆ _) m8)
    have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H3) (HB := H4))
      (by fperm h1 : (ed.mem (H3, ext2) envRaw ⋆ _) m8)
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem; fperm h2
  exact ⟨c1, c2, c3,
    sfSafeEnvInv_preserve (KeepRaw := fun _ => True) c4
      (lkDecodePreservesOn_of_heapLeOn
        (hLe34.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega) (fun _ _ _ h => h)) hWf4,
    sfSafeTcInv_preserve (KeepRaw := fun _ => True) c5
      (lkDecodePreservesOn_of_heapLeOn
        (hLe34.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega) (fun _ _ _ h => h)),
    v2_pos_envRecArityOk_mono (R := bagEmpty) c4 c6 hWf4
      (hLe34.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega),
    c7,
    (by cases c8 with
        | nil => exact .nil
        | cons hnin hc hent htl =>
          exact liveLctxChainMemSafe_mono_on hLe34 (heapClosed_reach H3 _)
            (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle,
                ↓reduceIte]; omega)) (.cons hnin hc hent htl)),
    hInv4, c10,
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H4) (rt := rt) (pool := pool) c10
      q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm8'⟩

private theorem f0_tele_field_afterSort
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hMonoSemAt : ∀ {k'}, k' ≤ maxB → ∀ g a b xs m P Q E,
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m Q E)
    {plan : SfFVarStore} {budInd : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps parFids : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel}
    {isImpredB isKB hasProjsB hasLEB : Bool}
    {st envRaw stRaw lh ln sh lparams nparams indName origTy ctors ic ngPfx ngIdx nindices
      rl rn cur domP i ds : BitVec 64} {te te2 isImp hasPrj hasLE : BitVec 32}
    {par ta seen lctxN lctxNSav : List (BitVec 64)} {H H2 H3 : LkHeapMap}
    {ext ext2 : AllocMap} {ed : LkDecodeEnvData} {td td2 : LkDecodeTcStateData} {rest : Bag}
    {uRes uE : LkLevel} {uF : VLevel} {Δ : VLCtx} {unE : LkName} {domE bdE : LkExpr}
    {biE : LkBinderInfo} {domV : VExpr} {fi : Nat} {F : Mem 64 → Prop} {m m7 : Mem 64}
    {onDone : BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop}
    {onNext : BitVec 64 → Mem 64 → Prop}
    (hEnv :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndTcEngEnvOk budInd (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hPlanWf : ∀ tdPfxNm tdNgIdx, v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdNgIdx →
      v2TcFVarStoreWf lkKernelFreshName tdPfxNm 0 tdNgIdx plan)
    (hPlanS7 : v2FvStSort7 lps (fun j => (List.replicate lps.length 1).getD j 0) plan)
    (hPlanSent : plan (.num lkKernelFreshName (2 ^ 32)) = some (.cdecl (.sort .zero)))
    (hNd : lps.Nodup) (hst192 : st + 192#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParLen : nparams.toNat = params.length) (hIdxLen : nindices.toNat = indices.length)
    (hparL : par.length = 16) (htaL : ta.length = 32) (hFidsL : parFids.length = nparams.toNat)
    (hngB : ngIdx.toNat + 257 ≤ 0xFFFFFFFF)
    (hImpIff : (isImp ≠ 0#32) ↔ isImpredB = true)
    (hPrjIff : (hasPrj ≠ 0#32) ↔ hasProjsB = true)
    (hLEIff : (hasLE ≠ 0#32) ↔ hasLEB = true)
    (hResTr : lkLevelToVLevel lps uRes = some resLvl)
    (hFTr : lkLevelToVLevel lps uE = some uF) (hUFWf : uF.WF lps.length)
    (hUF1 : uF.eval (fun j => (List.replicate lps.length 1).getD j 0) ≤ 8 ∧
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      HasTypeCastB (fun k => k ≤ 8) budInd (vd0.addIndTypes env) (fun _ _ _ _ _ _ => False)
        lps.length (fun j => (List.replicate lps.length 1).getD j 0) Δ.toVCtx domV (.sort uF))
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
    (hCurNe : cur ≠ 0#64) (hCurL : LiveExprIn H cur (.forallE unE domE bdE biE))
    (hCurR0 : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) cur)
    (hDomR0 : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) domP)
    (hDomL : LiveExprIn H domP domE) (hDomLc : lkExprLC domE)
    (hDomNo : tcNoLitProjMData domE = true) (hDomNl : v2ObsExprNoLet domE = true)
    (hDomS6 : v2Sort6Bound lps (fun j => (List.replicate lps.length 1).getD j 0) domE)
    (hDomTr :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps Δ domE domV)
    (hParLu : ∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
      Δ.lookupFVar (parFids[j]'hjf) = some (.bvar (fi + (nparams.toNat - 1 - j))))
    (hPfx : LiveNameIn H ngPfx lkKernelFreshName)
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      indName)
    (hIc : LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      ic)
    (hRl : LiveLevelIn H rl uRes)
    (hRlR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      rl)
    (hParFids : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
      LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (par[j]'hjl))
    (hSav : LiveLctxChainMemSafe H lctxNSav sh) (hSub : ∀ p ∈ lctxNSav, p ∈ lctxN)
    (hAl : V2IndObsEnvTableAligned m ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩,
      false⟩)))
    (hSlot : v2ObsEnvSlotsMatch H ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩,
      false⟩)))
    (hMeta : v2ObsEnvMetaMatch ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hCd : v2ObsLctxAllCdecl H lctxN)
    (hFr : v2ObsLctxFreshAt lkKernelFreshName ngIdx H lctxN) (hNdL : v2ObsLctxNoDup H lctxN)
    (hLctxOk :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndTcEngS3LctxOk budInd (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
        H lctxN lh Δ)
    (hMatchP : v2ObsLctxMatchesPlan plan H lctxN)
    (hRdy2 :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndFull0TcS3CacheReady plan budInd (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
        H2 envRaw ed lctxN td2)
    (hPlanPos : ∀ p ∈ (s3PlanPosBinders lkKernelFreshName lkIt.name 256 ngIdx.toNat domE).1,
      plan p.1 = some (.cdecl p.2))
    (hPlanFld : plan (.num lkKernelFreshName
      (s3PlanPosBinders lkKernelFreshName lkIt.name 256 ngIdx.toNat domE).2) = some (.cdecl domE))
    (hPosWhnf :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndFull0TcPosWhnfOk budInd (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps parFids vd0 domE fi)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m)
    (hSafeTc2 : sfSafeTcInv (H2, ext2) stRaw envRaw td2)
    (hLc2 : LiveLctxChainMemSafe H2 lctxN lh)
    (hdsZ : ds ≠ 0#64) (hDsL3 : LiveExprIn H3 ds (.sort uE))
    (hLe03 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) H H3)
    (hLe23 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd td2.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ds) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))))) H2 H3)
    (hPre3 : v2IndTcPre st rt pool envRaw stRaw lh ln te2 H3 ext2 ed td2 lctxN
      (bagAdd (v2BagOfOptPtr ds) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m7)
    (hOnErr : ∀ (rcE : BitVec 32) (curX lhX lnX ngX : BitVec 64) (teX : BitVec 32)
      (taX lctxNX : List (BitVec 64)) (HX : LkHeapMap) (extX : AllocMap)
      (tdX : LkDecodeTcStateData) (mX : Mem 64), rcE ≠ 0#32 → taX.length = 32 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H HX →
      v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HX extX ed tdX lctxNX
        (bagAdd (v2BagOfOptPtr curX) (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngX nindices par taX
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) mX →
      onDone curX i rcE mX)
    (hOnNxt :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      let ng1Nat := (s3PlanPosBinders lkKernelFreshName lkIt.name 256 ngIdx.toNat domE).2
      ∀ (uF : VLevel) (lh' ln' ng' nxt : BitVec 64) (te' : BitVec 32)
        (ta' lctxN' : List (BitVec 64)) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
        ta'.length = 32 → ng'.toNat = ng1Nat + 1 → nxt ≠ 0#64 →
        uF.WF lps.length →
        uF.eval (fun j => (List.replicate lps.length 1).getD j 0) ≤ 8 →
        HasTypeCastB (fun k => k ≤ 8) budInd (vd0.addIndTypes env) (fun _ _ _ _ _ _ => False)
          lps.length (fun j => (List.replicate lps.length 1).getD j 0) Δ.toVCtx domV (.sort uF) →
        (isImpredB = false → uF.LE resLvl ∨ (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero)) →
        vd0.IsPosField fi domV →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H H' →
        LiveExprIn H' nxt (bdE.instantiatePure 0 [.fvar (.num lkKernelFreshName ng1Nat)] false) →
        vLCtxFreshFVar Δ (.num lkKernelFreshName ng1Nat) →
        LiveLctxChainMemSafe H' lctxNSav sh → (∀ p ∈ lctxNSav, p ∈ lctxN') →
        V2IndObsEnvTableAligned m' ed
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
        v2ObsEnvSlotsMatch H' ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
        v2ObsLctxAllCdecl H' lctxN' →
        v2ObsLctxFreshAt lkKernelFreshName ng' H' lctxN' → v2ObsLctxNoDup H' lctxN' →
        v2IndTcEngS3LctxOk budInd (vd0.addIndTypes env)
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
          H' lctxN' lh' (Δ.pushLam (some (.num lkKernelFreshName ng1Nat)) domV) →
        v2ObsLctxMatchesPlan plan H' lctxN' →
        v2IndFull0TcS3CacheReady plan budInd (vd0.addIndTypes env)
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
          H' envRaw ed lctxN' td' →
        td'.envVer = lkTcEnvVerTag envRaw ed.ver →
        v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' ed td' lctxN'
          (bagAdd (v2BagOfOptPtr nxt) (bagAdd (v2BagOfOptPtr sh)
            (bagAdd (v2BagOfOptPtr ngPfx) rest)))
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
            (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
        onNext nxt m') :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    v2IndCtorFieldUniv Γc st rt ds
      (v2IndCtorAfterUniv Γc st rt cur i domP ds onDone onNext)
      (fun rcE => onDone cur i rcE) m7 := by
  dsimp only
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let envInd := vd0.addIndTypes env
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let Fcc := v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F
  have hNoStruct : v2Obs_noStructProj lkenvTmp := fun nm iv hf =>
    False.elim (hEnv.2.2.2.2.2.2.2.2.2.2.1 nm (.inductInfo iv) hf)
  have hConj : v2ObsEnvConj Γc :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  have hL12 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hGet := hL12.1.2.2.2.2.1; have hDec := hL12.1.2.2.2.2.2.2.1
  have hInst := hL12.2.1.2.2.2.2.2.2.2.2.2.2.2.1; have hSafeGeq := hL12.2.1.2.2.2.1
  have hSemGeq := v2ObsWire_canon_has_level_is_geq_le deps api hL2Sub ro hL1Le hB128
  have hNormZ := v2ObsWire_canon_has_level_norm_zero deps api hL2Sub ro hL1Le hB128
  have hMkLoc := v2Obs_mkLocalForExact_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hLhR0 : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr cur) Rkeep)))) lh :=
    pl_lctx_lh_reach hLctxOk.1.1 fun q hq => by simp only [bagAdd]; omega
  have hLe03S : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag Rkeep))) H H3 :=
    hLe03.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega
  have hRl3 := liveLevelIn_mono_on hLe03S (heapClosed_reach H _)
    (heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
      hRlR) hRl
  have hRlR3 : HeapReach H3 (rcSupp (bagAdd (v2BagOfOptPtr ds) (bagAdd td2.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur) Rkeep)))))) rl :=
    heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _)
        (hLe03S.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (fun _ hq => TwoZoneReach.root hq) rl hRlR)
  let R4 := bagAdd td2.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
    (bagAdd (v2BagOfOptPtr cur) Rkeep)))
  let Ffu := td2.mem (H3, ext2) stRaw rt pool envRaw ⋆ ed.mem (H3, ext2) envRaw ⋆
    cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
    sfLocalCtxMem (st + 168#64) lh ln pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) ic ⋆
    sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) nindices ⋆
    array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
    cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 128#64) rn ⋆ array64 (st + 1584#64) seen ⋆ F
  have hInv3Fu : v2HeapInv H3 (bagAdd (v2BagOfOptPtr ds) R4) := by
    have hB : bagAdd (v2BagOfOptPtr ds) R4 = bagAdd td2.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ds)
          (bagAdd (v2BagOfOptPtr cur) Rkeep)))) := by
      funext q; simp only [R4, bagAdd]; omega
    exact hB ▸ hPre3.2.2.2.2.2.2.2.2.1
  have hPre3_ := hPre3; obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, _, c10, c11, hm7⟩ := hPre3_
  refine v2Obs_ctorFieldUniv_walk (R := R4) (F := Ffu) hConj hGet hSafeGeq hSemGeq hNormZ
    hDec hNd hImpIff hPrjIff hLEIff hResTr hFTr hInv3Fu hRl3 hRlR3 hDsL3
    (fun q c hq mx hmx => c11 q c hq mx (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem
      dsimp only [Ffu] at hmx; fperm hmx))
    (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm7
        dsimp only [Ffu]; fperm hm7)
    (fun H4 m8 hLe34 hInv4 hm8 hUnivOk => ?_)
    (fun rcE H4 m8 hrcNe hLe34 hInv4 hm8 => ?_)
  · have hInv4' : v2HeapInv H4 (bagAdd td2.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ds) (bagAdd (v2BagOfOptPtr cur) Rkeep))))) := by
      have hB : bagAdd td2.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ds) (bagAdd (v2BagOfOptPtr cur) Rkeep)))) =
          bagAdd (v2BagOfOptPtr ds) R4 := by funext q; simp only [R4, bagAdd]; omega
      exact hB ▸ hInv4
    have hPre4 := f0_tele_field_pre4_of_univ (cur := cur) (Rextra := v2BagOfOptPtr ds)
      (Rkeep := Rkeep) (fun _ _ => trivial) rfl (fun _ => trivial) c1 c2 c3 c4 c5 c6 c7 c8 c10
      (hLe34.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [R4, rcSupp, bagAdd] at hq ⊢; omega) hInv4' hm8
    unfold v2IndCtorAfterUniv
    refine ⟨_, v2_pos_dec_extra_step hDec hdsZ hPre4 fun _ H5 m9 hLe45 hPre5 => ?_,
      fun _ _ h => h⟩
    have hLe25 : LkHeapLeOn (HeapReach H2 (rcSupp R4)) H2 H5 :=
      f0_leOn_t3 (f0_leOn_t3 hLe23 hLe34 (R3 := R4)
        (fun q => by simp only [R4, Rkeep, bagAdd]; omega)
        (fun q => by simp only [R4, bagAdd]; omega)) hLe45 (R3 := R4)
        (fun _ => Nat.le_refl _) (fun q => by simp only [R4, bagAdd]; omega)
    have hLe05 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr cur) Rkeep))))) H H5 :=
      f0_leOn_t3 hLe03 (f0_leOn_t3 hLe34 hLe45 (R3 := R4)
        (fun q => by simp only [R4, bagAdd]; omega)
        (fun q => by simp only [R4, bagAdd]; omega))
        (fun _ => Nat.le_refl _) (fun q => by simp only [R4, bagAdd]; omega)
    have hLe05S : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag Rkeep))) H H5 :=
      hLe05.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega
    have hWf5 := hPre5.2.2.2.2.2.2.2.2.1.1.1
    have hPfx5 := liveNameIn_mono_on hLe05S (heapClosed_reach H _) (TwoZoneReach.root (by
      have hne := v2_pos_liveName_ne_zero hPfx
      simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr, hne, ↓reduceIte, bagSingle]; omega)) hPfx
    have hIndNm5 := liveNameIn_mono_on hLe05S (heapClosed_reach H _)
      (heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
        hIndNmR) hIndNm
    have hIndNmR5 : HeapReach H5 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) rest))))) indName :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) (hLe05S.anti fun _ => heapReach_mono_roots
          fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
          (fun _ hq => TwoZoneReach.root hq) indName hIndNmR)
    have hIc5 := liveExprIn_mono_on hLe05S (heapClosed_reach H _) (heapReach_mono_roots
      (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hIcR) hIc
    have hIcR5 : HeapReach H5 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) rest))))) ic :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) (hLe05S.anti fun _ => heapReach_mono_roots
          fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
          (fun _ hq => TwoZoneReach.root hq) ic hIcR)
    have hParFids5 : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length)
        (hjf : j < parFids.length), LiveExprIn H5 (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
        HeapReach H5 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
          (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) rest))))) (par[j]'hjl) :=
      fun j hj hjl hjf =>
        ⟨liveExprIn_mono_on hLe05S (heapClosed_reach H _) (heapReach_mono_roots (fun q hq => by
            simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) (hParFids j hj hjl hjf).2)
           (hParFids j hj hjl hjf).1,
         heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
           (heapReach_mono_leOn_sub (heapClosed_reach H _) (hLe05S.anti fun _ =>
             heapReach_mono_roots fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
             (fun _ hq => TwoZoneReach.root hq) (par[j]'hjl) (hParFids j hj hjl hjf).2)⟩
    have hPre5Pos := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) rest)))
      (fun q => by simp only [Rkeep, bagAdd]; omega) hPre5
    have hPosPre5 : v2IndPosPre st rt pool envRaw stRaw lh ln te2 nparams indName ic ngPfx
        ngIdx nindices par ta H5 ext2 ed td2 lctxN
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) rest))
        lkKernelFreshName lkIt.name (.const lkIt.name (lps.map LkLevel.param)) Fcc m9 :=
      ⟨hst192, by omega, hnpLe, hniLe, hparL, htaL, hPfx5, hIndNm5,
       heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hIndNmR5,
       hIc5, heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hIcR5,
       fun j hj hjl => ⟨_, (hParFids5 j hj hjl (by omega)).1,
         heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
           (hParFids5 j hj hjl (by omega)).2⟩, hPre5Pos⟩
    have hAl5 := v2Obs_al_of_tcPre hPre hPre5 (hLe05.anti fun _ => heapReach_mono_roots
      fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hAl
    have hSlot5 := v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr cur) Rkeep)) hPre.2.2.2.1 hWf5 hLe05 hSlot
    have hCd5 := v2Obs_lctxAllCdecl_mono hLe05 hLctxOk.1.1 hLhR0 hCd
    have hFr5 := v2ObsLctxFreshAt_mono hLe05 hWf5 hLctxOk.1.1 hLhR0 (Nat.le_refl _) hFr
    have hNd5 := v2ObsLctxNoDup_mono hLe05 hWf5 hLctxOk.1.1 hLhR0 hNdL
    have hLctx5 := pl_s3LctxOk_mono (R := bagAdd ed.bag (bagAdd (v2BagOfOptPtr cur) Rkeep))
      hWf5 (hLe05.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega) hLctxOk
    have hMatchP5 : v2ObsLctxMatchesPlan plan H5 lctxN := fun id tyE hTy =>
      hMatchP id tyE (pl_lctxFvarTy_back hLctxOk.1.1 hWf5 hLhR0 hLe05 hTy)
    have hRdy5 := v2IndFull0Tc_s3CacheReady_mono (rt := rt) (pool := pool)
      (R1 := bagAdd (v2BagOfOptPtr cur) Rkeep) hPlanWf hPlanS7 hSafeTc2 hLc2 hWf5 hLe25 hRdy2
    have hDomL5 := liveExprIn_mono_on hLe05 (heapClosed_reach H _) hDomR0 hDomL
    have hDomR5 : HeapReach H5 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
          (bagAdd (v2BagOfOptPtr sh) rest)))))) domP :=
      heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe05
          (fun _ hq => TwoZoneReach.root hq) domP hDomR0)
    refine v2Call1_mono (v2IndFull0Tc_checkPositivity_of_canon deps api hL2Sub ro rt pool
      hL1Le hB128 hL1Wf hSemM hSemA hMonoSemAt hEnv hPlanWf hPlanS7 hPlanSent hNd hParLen
      hIdxLen hFidsL hNonLit hProjNoOcc hPosPre5 hAl5 hMeta hParFids5 hIndNmR5 hIcR5 hDomL5
      hDomR5 hDomLc hDomNo hDomNl hDomS6 hDomTr ⟨uF, hUF1⟩ hParLu hSlot5 hCd5 hFr5 hNd5
      hLctx5 hMatchP5 hRdy5 hPlanPos hPosWhnf)
      fun prc m10 ⟨te6, ng6, ta6, H6, ext6, td6, hPosPost6, hngGe6, hSlot6, hCd6, hFr6,
        hNd6, hPosOk⟩ => ?_
    have hPre6 := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur) Rkeep)
      (fun q => by simp only [Rkeep, bagAdd]; omega) hPosPost6.2.2.2
    have hLe56 := hPosPost6.2.2.1.2
    have hLe06 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr cur) Rkeep))))) H H6 :=
      f0_leOn_t3 hLe05 hLe56 (fun _ => Nat.le_refl _) (fun q => by
        simp only [Rkeep, bagAdd]; omega)
    have hLe06S : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag Rkeep))) H H6 :=
      hLe06.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega
    by_cases hprc : prc ≠ 0#32
    · rw [ite_eq_left hprc]
      exact hOnErr prc cur lh ln ng6 te6 ta6 lctxN H6 ext6 td6 m10 hprc
        hPosPost6.1 hLe06S hPre6
    · rw [ite_eq_right hprc]
      have hprc0 : prc = 0#32 := Classical.not_not.mp hprc
      obtain ⟨hIsPos, hRdy6, hVer6, hNg6Eq⟩ := hPosOk hprc0
      have hWf6 := hPre6.2.2.2.2.2.2.2.2.1.1.1
      have hSav6 : LiveLctxChainMemSafe H6 lctxNSav sh := by
        cases hSav with
        | nil => exact .nil
        | cons hnin hc hent htl =>
          exact liveLctxChainMemSafe_mono_on hLe06S (heapClosed_reach H _) (TwoZoneReach.root
            (by simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1,
                  bagSingle, ↓reduceIte]; omega)) (.cons hnin hc hent htl)
      have hCurL6 := liveExprIn_mono_on hLe06 (heapClosed_reach H _) hCurR0 hCurL
      have hPfx6 := liveNameIn_mono_on hLe06S (heapClosed_reach H _) (TwoZoneReach.root (by
        have hne := v2_pos_liveName_ne_zero hPfx
        simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr, hne, ↓reduceIte, bagSingle]; omega)) hPfx
      have hAl6 := v2Obs_al_of_tcPre hPre hPre6 (hLe06.anti fun _ => heapReach_mono_roots
        fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hAl
      have hLctx6 := pl_s3LctxOk_mono (R := bagAdd ed.bag (bagAdd (v2BagOfOptPtr cur) Rkeep))
        hWf6 (hLe06.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega) hLctxOk
      have hMatchP6 : v2ObsLctxMatchesPlan plan H6 lctxN := fun id tyE hTy =>
        hMatchP id tyE (pl_lctxFvarTy_back hLctxOk.1.1 hWf6 hLhR0 hLe06 hTy)
      have hng6Lt : ng6.toNat < 0xFFFFFFFF := by
        have hPosB := f0_s3PlanPosBinders_le lkKernelFreshName lkIt.name 256 ngIdx.toNat domE
        omega
      refine f0_tele_field_mkLoc_step hPlanWf hPlanS7 hGet hDec hInst hMkLoc
        hNoStruct hst192 hng6Lt hCurNe hCurL6 hDomLc hDomNo hDomNl hDomS6 hDomTr ⟨uF, hUF1⟩
        (hNg6Eq.symm ▸ hPlanFld) hPfx6 hSav6 hSub hAl6 hSlot6 hCd6 hFr6 hNd6 hLctx6 hMatchP6
        hRdy6 hPre6
        (fun curX lhX lnX ngX lctxNX HX mX hLe6X hPreX =>
          hOnErr 15#32 curX lhX lnX ngX te6 ta6 lctxNX HX ext6 td6 mX (by decide)
            hPosPost6.1 (f0_leOn_t3 hLe06S hLe6X (fun _ => Nat.le_refl _)
              (fun _ => Nat.le_refl _)) hPreX)
        (fun lh7 ln7 ng7 nxt lctxN7 H7 m15 hng7Eq hnxt0 hLe67 hNxtL7 hFrΔ7 hSav7 hSub7 hAl7
          hSlot7 hCd7 hFr7 hNd7 hLctx7 hMatchP7 hRdy7 hPre7 =>
          have hng7Nat : ng7.toNat =
              (s3PlanPosBinders lkKernelFreshName lkIt.name 256 ngIdx.toNat domE).2 + 1 := by
            rw [hng7Eq, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega), hNg6Eq]
          hOnNxt uF lh7 ln7 ng7 nxt te6 ta6 lctxN7 H7 ext6 td6 m15 hPosPost6.1 hng7Nat hnxt0
            hUFWf hUF1.1 hUF1.2 hUnivOk hIsPos
            (f0_leOn_t3 hLe06S hLe67 (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _))
            (hNg6Eq ▸ hNxtL7) (hNg6Eq ▸ hFrΔ7) hSav7 hSub7 hAl7 hSlot7 hCd7 hFr7 hNd7
            (hNg6Eq ▸ hLctx7) hMatchP7 hRdy7 hVer6 hPre7)
  · have hPre4 := f0_tele_field_pre4_of_univ (cur := cur) (Rextra := v2BagOfOptPtr ds)
      (Rkeep := Rkeep) (fun _ _ => trivial) rfl (fun _ => trivial) c1 c2 c3 c4 c5 c6 c7 c8 c10
      hLe34 hInv4 hm8
    exact hOnErr rcE cur lh ln ngIdx te2 ta lctxN H4 ext2 td2 m8 hrcNe htaL
      (f0_leOn_t3 hLe03S hLe34 (fun _ => Nat.le_refl _)
        (fun q => by simp only [R4, Rkeep, bagAdd]; omega)) hPre4

/-! ## 3. Direct `0`-TC-Hyp Field-Check Step (`f0_tele_field_step`) -/

public theorem f0_tele_field_step
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hMonoSemAt : ∀ {k'}, k' ≤ maxB → ∀ g a b xs m P Q E,
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m Q E)
    {plan : SfFVarStore} {budInd : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps parFids : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel}
    {isImpredB isKB hasProjsB hasLEB : Bool}
    {st envRaw stRaw lh ln sh lparams nparams indName origTy ctors ic ngPfx ngIdx nindices
      rl rn cur domP i : BitVec 64} {te isImp hasPrj hasLE : BitVec 32}
    {par ta seen lctxN lctxNSav : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {rest : Bag}
    {uRes : LkLevel} {Δ : VLCtx} {unE : LkName} {domE bdE : LkExpr} {biE : LkBinderInfo}
    {domV : VExpr} {fi : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    {onDone : BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop}
    {onNext : BitVec 64 → Mem 64 → Prop}
    (hEnv :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndTcEngEnvOk budInd (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hPlanWf : ∀ tdPfxNm tdNgIdx, v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdNgIdx →
      v2TcFVarStoreWf lkKernelFreshName tdPfxNm 0 tdNgIdx plan)
    (hPlanS7 : v2FvStSort7 lps (fun j => (List.replicate lps.length 1).getD j 0) plan)
    (hPlanSent : plan (.num lkKernelFreshName (2 ^ 32)) = some (.cdecl (.sort .zero)))
    (hNd : lps.Nodup) (hst192 : st + 192#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParLen : nparams.toNat = params.length) (hIdxLen : nindices.toNat = indices.length)
    (hparL : par.length = 16) (htaL : ta.length = 32) (hFidsL : parFids.length = nparams.toNat)
    (hngB : ngIdx.toNat + 257 ≤ 0xFFFFFFFF)
    (hImpIff : (isImp ≠ 0#32) ↔ isImpredB = true)
    (hPrjIff : (hasPrj ≠ 0#32) ↔ hasProjsB = true)
    (hLEIff : (hasLE ≠ 0#32) ↔ hasLEB = true)
    (hResTr : lkLevelToVLevel lps uRes = some resLvl)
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
    (hCurNe : cur ≠ 0#64) (hCurL : LiveExprIn H cur (.forallE unE domE bdE biE))
    (hDomPEq : ∀ unP dp bp sc, LkTwoZoneCtor H LkPersistMap.empty cur 7 [unP, dp, bp] sc →
      dp = domP)
    (hDomL : LiveExprIn H domP domE) (hDomLc : lkExprLC domE)
    (hDomNo : tcNoLitProjMData domE = true) (hDomNl : v2ObsExprNoLet domE = true)
    (hDomS6 : v2Sort6Bound lps (fun j => (List.replicate lps.length 1).getD j 0) domE)
    (hDomTr :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps Δ domE domV)
    (hDomTy :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∃ u, u.eval (fun j => (List.replicate lps.length 1).getD j 0) ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) budInd (vd0.addIndTypes env) (fun _ _ _ _ _ _ => False)
          lps.length (fun j => (List.replicate lps.length 1).getD j 0) Δ.toVCtx domV (.sort u))
    (hParLu : ∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
      Δ.lookupFVar (parFids[j]'hjf) = some (.bvar (fi + (nparams.toNat - 1 - j))))
    (hPfx : LiveNameIn H ngPfx lkKernelFreshName)
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      indName)
    (hIc : LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      ic)
    (hRl : LiveLevelIn H rl uRes)
    (hRlR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      rl)
    (hParFids : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
      LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (par[j]'hjl))
    (hSav : LiveLctxChainMemSafe H lctxNSav sh) (hSub : ∀ p ∈ lctxNSav, p ∈ lctxN)
    (hAl : V2IndObsEnvTableAligned m ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩,
      false⟩)))
    (hSlot : v2ObsEnvSlotsMatch H ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩,
      false⟩)))
    (hMeta : v2ObsEnvMetaMatch ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hCd : v2ObsLctxAllCdecl H lctxN)
    (hFr : v2ObsLctxFreshAt lkKernelFreshName ngIdx H lctxN) (hNdL : v2ObsLctxNoDup H lctxN)
    (hLctxOk :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndTcEngS3LctxOk budInd (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
        H lctxN lh Δ)
    (hMatchP : v2ObsLctxMatchesPlan plan H lctxN)
    (hRdy :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndFull0TcS3CacheReady plan budInd (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
        H envRaw ed lctxN td)
    (hPlanPos : ∀ p ∈ (s3PlanPosBinders lkKernelFreshName lkIt.name 256 ngIdx.toNat domE).1,
      plan p.1 = some (.cdecl p.2))
    (hPlanFld : plan (.num lkKernelFreshName
      (s3PlanPosBinders lkKernelFreshName lkIt.name 256 ngIdx.toNat domE).2) = some (.cdecl domE))
    (hPosWhnf :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      v2IndFull0TcPosWhnfOk budInd (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps parFids vd0 domE fi)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m)
    (hOnErr : ∀ (rcE : BitVec 32) (curX lhX lnX ngX : BitVec 64) (teX : BitVec 32)
      (taX lctxNX : List (BitVec 64)) (HX : LkHeapMap) (extX : AllocMap)
      (tdX : LkDecodeTcStateData) (mX : Mem 64), rcE ≠ 0#32 → taX.length = 32 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H HX →
      v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HX extX ed tdX lctxNX
        (bagAdd (v2BagOfOptPtr curX) (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngX nindices par taX
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) mX →
      onDone curX i rcE mX)
    (hOnNxt :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      let ng1Nat := (s3PlanPosBinders lkKernelFreshName lkIt.name 256 ngIdx.toNat domE).2
      ∀ (uF : VLevel) (lh' ln' ng' nxt : BitVec 64) (te' : BitVec 32)
        (ta' lctxN' : List (BitVec 64)) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
        ta'.length = 32 → ng'.toNat = ng1Nat + 1 → nxt ≠ 0#64 →
        uF.WF lps.length →
        uF.eval (fun j => (List.replicate lps.length 1).getD j 0) ≤ 8 →
        HasTypeCastB (fun k => k ≤ 8) budInd (vd0.addIndTypes env) (fun _ _ _ _ _ _ => False)
          lps.length (fun j => (List.replicate lps.length 1).getD j 0) Δ.toVCtx domV (.sort uF) →
        (isImpredB = false → uF.LE resLvl ∨ (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero)) →
        vd0.IsPosField fi domV →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H H' →
        LiveExprIn H' nxt (bdE.instantiatePure 0 [.fvar (.num lkKernelFreshName ng1Nat)] false) →
        vLCtxFreshFVar Δ (.num lkKernelFreshName ng1Nat) →
        LiveLctxChainMemSafe H' lctxNSav sh → (∀ p ∈ lctxNSav, p ∈ lctxN') →
        V2IndObsEnvTableAligned m' ed
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
        v2ObsEnvSlotsMatch H' ed (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
        v2ObsLctxAllCdecl H' lctxN' →
        v2ObsLctxFreshAt lkKernelFreshName ng' H' lctxN' → v2ObsLctxNoDup H' lctxN' →
        v2IndTcEngS3LctxOk budInd (vd0.addIndTypes env)
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
          H' lctxN' lh' (Δ.pushLam (some (.num lkKernelFreshName ng1Nat)) domV) →
        v2ObsLctxMatchesPlan plan H' lctxN' →
        v2IndFull0TcS3CacheReady plan budInd (vd0.addIndTypes env)
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps lkKernelFreshName
          H' envRaw ed lctxN' td' →
        td'.envVer = lkTcEnvVerTag envRaw ed.ver →
        v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' ed td' lctxN'
          (bagAdd (v2BagOfOptPtr nxt) (bagAdd (v2BagOfOptPtr sh)
            (bagAdd (v2BagOfOptPtr ngPfx) rest)))
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
            (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
        onNext nxt m') :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    v2Rd64 (st + 48#64) (fun np2 m4 =>
      if ¬ ((i - np2).ult 64#64 = true) then onDone cur i 13#32 m4
      else v2Call1 Γc "lk_v2_ind_tc_infer" [i64, i64] i64 (st, domP, ()) (fun dty m5 =>
        if dty = 0#64 then v2Rd32 (st + 164#64) (fun te => onDone cur i te) m5
        else v2Call1 Γc "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, dty, ()) (fun ds =>
          v2Call Γc "lk_dec" [i64, i64] [i32] (rt, dty, ()) fun _ m7 =>
            if ds = 0#64 then v2Rd32 (st + 164#64) (fun te => onDone cur i te) m7
            else v2IndCtorFieldUniv Γc st rt ds
              (v2IndCtorAfterUniv Γc st rt cur i domP ds onDone onNext)
              (fun rcE => onDone cur i rcE) m7) m5) m4) m := by
  dsimp only
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let envInd := vd0.addIndTypes env
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let Fcc := v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F
  have hL12 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hDec := hL12.1.2.2.2.2.2.2.1
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨nparams, _, by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0, ?_⟩
  dsimp only
  by_cases hgt64 : ¬ ((i - nparams).ult 64#64 = true)
  · rw [ite_eq_left hgt64]
    exact hOnErr 13#32 cur lh ln ngIdx te ta lctxN H ext td m (by decide) htaL (LkHeapLeOn.refl _ H)
      hPre
  · rw [ite_eq_right hgt64]
    have hCurL' := hCurL; obtain ⟨_, domP0, bdP, hcCur, _, _, _⟩ := hCurL'
    have hDomP0Eq : domP0 = domP := hDomPEq _ domP0 bdP _ hcCur; subst domP0
    have ⟨eDom, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCur (k := 1) (by simp) (by simp)
    have hCurR0 : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr cur) Rkeep)))) cur := TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle, ↓reduceIte]; omega)
    have hLhR0 : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr cur) Rkeep)))) lh :=
      pl_lctx_lh_reach hLctxOk.1.1 fun q hq => by simp only [bagAdd]; omega
    -- Step 1: Wrapper 3 (`v2IndFull0Tc_s3_tcInfer_of_engine`, `0` TC hyps!)
    obtain ⟨u0, _, hDomTy0⟩ := hDomTy
    refine v2Call1_mono (v2IndFull0Tc_s3_tcInfer_of_engine deps api hL2Sub ro rt pool hL1Le hB128
      hMonoSemAt hEnv hPlanWf hPlanS7 hPlanSent hPre hAl hSlot hMeta hLctxOk hMatchP hRdy hDomL
      hDomNo hDomNl hDomS6 (TwoZoneReach.step hCurR0 eDom) hDomLc hDomTr
      (fun us _ hOkUs => by
        have hEq : us = List.replicate lps.length 1 := hOkUs; subst hEq; exact ⟨.sort u0, hDomTy0⟩))
      fun dty m5 ⟨te1, H1, ext1, td1, hPost1, hdty0, hdtyNe⟩ => ?_
    have hPre1 := v2Obs_tcPost_to_tcPre hPre.1 hPre.2.1 hPre.2.2.1 hPost1
    have hLe01 := hPost1.1.2
    have hLe01S : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag Rkeep))) H H1 :=
      hLe01.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega
    by_cases hd0 : dty = 0#64
    · rw [ite_eq_left hd0]
      have hteNe := hdty0 hd0
      have hPre1' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur) Rkeep)
        (fun q => by subst hd0; simp only [Rkeep, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]
                     omega) hPre1
      have hm5 := hPre1'.2.2.2.2.2.2.2.2.2.2.2
      exact ⟨te1, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm5; fperm hm5,
        hOnErr te1 cur lh ln ngIdx te1 ta lctxN H1 ext1 td1 m5 hteNe htaL hLe01S hPre1'⟩
    · rw [ite_eq_right hd0]
      obtain ⟨hte1z, hRdy1, dtyE, rV, hdtyL1, hdtyNo, hdtyLc, hdtyS7, hdtyTr, hdtyCb, hInfOk⟩ :=
        hdtyNe hd0
      have hWf1 := hPre1.2.2.2.2.2.2.2.2.1.1.1
      have hAl1 := v2Obs_al_of_tcPre hPre hPre1 (hLe01.anti fun _ => heapReach_mono_roots
        fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hAl
      have hSlot1 := v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr cur) Rkeep)) hPre.2.2.2.1 hWf1 hLe01 hSlot
      have hLctx1 := pl_s3LctxOk_mono (R := bagAdd ed.bag (bagAdd (v2BagOfOptPtr cur) Rkeep)) hWf1
        (hLe01.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hLctxOk
      have hMatchP1 : v2ObsLctxMatchesPlan plan H1 lctxN := fun id tyE hTy =>
        hMatchP id tyE (pl_lctxFvarTy_back hLctxOk.1.1 hWf1 hLhR0 hLe01 hTy)
      have hdtyR1 : HeapReach H1 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr dty) (bagAdd (v2BagOfOptPtr cur) Rkeep))))) dty :=
        TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hd0, bagSingle, ↓reduceIte]; omega)
      -- Step 2: Wrapper 4 (`v2IndFull0Tc_s3_tcEnsureSort_of_engine`, `0` TC hyps!)
      refine v2Call1_mono (v2IndFull0Tc_s3_tcEnsureSort_of_engine deps api hL2Sub ro rt pool hL1Le
        hB128 hMonoSemAt hEnv hPlanWf hPlanS7 hPlanSent hPre1 hAl1 hSlot1 hMeta hLctx1 hMatchP1
        hRdy1 hdtyL1 hdtyNo (v2Sort7OrBareSort_of_sort7 hdtyS7) hdtyR1 hdtyLc hdtyTr hdtyCb hInfOk)
        fun ds m6 ⟨te2, H2, ext2, td2, hPost2, hds0, hdsNe⟩ => ?_
      have hPre2 := v2Obs_tcPost_to_tcPre hPre1.1 hPre1.2.1 hPre1.2.2.1 hPost2
      have hPre2Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr dty)
        (bagAdd (v2BagOfOptPtr ds) (bagAdd (v2BagOfOptPtr cur) Rkeep)))
        (fun q => by simp only [Rkeep, bagAdd]; omega) hPre2
      refine ⟨_, v2_pos_dec_extra_step hDec hd0 hPre2Sw fun _ H3 m7 hLe23 hPre3 => ?_,
        fun _ _ h => h⟩
      have hLe13 := f0_leOn_t3 hPost2.1.2 hLe23
        (R3 := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur) Rkeep)))
        (fun q => by simp only [Rkeep, bagAdd]; omega)
        (fun q => by simp only [Rkeep, bagAdd]; omega)
      have hLe03 := f0_leOn_t3 hLe01 hLe13
        (R3 := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur) Rkeep)))
        (fun q => by simp only [Rkeep, bagAdd]; omega)
        (fun q => by simp only [Rkeep, bagAdd]; omega)
      have hLe03S : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag Rkeep))) H H3 :=
        hLe03.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega
      by_cases hdsZ : ds = 0#64
      · rw [ite_eq_left hdsZ]
        have hteNe := hds0 hdsZ
        have hPre3' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur) Rkeep)
          (fun q => by subst hdsZ; simp only [Rkeep, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]
                       omega) hPre3
        have hm7 := hPre3'.2.2.2.2.2.2.2.2.2.2.2
        exact ⟨te2, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm7; fperm hm7,
          hOnErr te2 cur lh ln ngIdx te2 ta lctxN H3 ext2 td2 m7 hteNe htaL hLe03S hPre3'⟩
      · rw [ite_eq_right hdsZ]
        obtain ⟨hte2z, hRdy2, uE, uF, hDsL2, hFTr, hUFWf, hUFHasTy⟩ := hdsNe hdsZ
        have hDsL3 := liveExprIn_mono_on hLe23 (heapClosed_reach H2 _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hdsZ, bagSingle, ↓reduceIte]
          omega)) hDsL2
        exact f0_tele_field_afterSort deps api hL2Sub ro rt pool hL1Le hB128 hL1Wf hSemM hSemA
          hMonoSemAt hEnv hPlanWf hPlanS7 hPlanSent hNd hst192 hnpLe hniLe hParLen hIdxLen hparL
          htaL hFidsL hngB hImpIff hPrjIff hLEIff hResTr hFTr hUFWf
          (hUFHasTy (List.replicate lps.length 1) List.length_replicate rfl) hNonLit hProjNoOcc
          hCurNe hCurL hCurR0 (TwoZoneReach.step hCurR0 eDom) hDomL hDomLc hDomNo hDomNl hDomS6
          hDomTr hParLu hPfx hIndNm hIndNmR hIc hIcR hRl hRlR hParFids hSav hSub hAl hSlot hMeta
          hCd hFr hNdL hLctxOk hMatchP hRdy2 hPlanPos hPlanFld hPosWhnf hPre hPre2.2.2.2.2.1
          hPre2.2.2.2.2.2.2.2.1 hdsZ hDsL3 hLe03 hLe23 hPre3 hOnErr hOnNxt

#assert_std3 f0_s3PlanPosBinders_le
#assert_std3 f0_s3PlanFieldLoop_le
#assert_std3 f0_tele_field_step

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcStage3b
