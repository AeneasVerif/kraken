/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage3TeleBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Stage-3 Single-Constructor Telescope Walk
(`SingleFile/UnivV2IndObsStage3Tele`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`,
`0` `maxHeartbeats`, `0` new `structure`/`inductive`/`class`/`abbrev .*Hyp`) constructive
compiled observation walk of ONE constructor through `v2IndCtorOnFresh` -> `v2IndCtorTeleLoop` ->
`v2IndCtorAfterTele` inside **Stage 3 (`lk_v2_ind_check_ctors`)** (`ZERO hSpecTriv`, `ZERO`
assumed single-constructor wrappers!).
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "LeanQbe.T.Arm64" || s.startsWith "Kraken.AArch64" ||
    s.startsWith "LeanQbe.T.X86" || s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "architecture-specific import leaked into UnivV2IndObsStage3Tele: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage3Tele

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsData Core.ProofsTwoZone Core.ProofsCoreAlgName
open Core.ProofsCoreAlgLevel Core.ProofsCoreAlgLevel2
open Env.Spec Env.ProofsUpstreamBase Env.ProofsEnv Env.ProofsDeclCtors
open Env.QuotProofs Env.AddDeclProofs Env.InductiveCicBridge Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open TypeChecker.EngineProofs
open Kernel SimpleInductV2 Wp
open FullWpCanon FullWpL1Env2 FullWpL2Api FullWpL3Plain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivAddDeclIndWpBase
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcDefEqDeltaWpBase (liveExprIn_liveObjAtH)
open UnivTcDefEqStructWpBase (trExprS_open_fvar lc_of_open_fvar)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcFullCicBase (TcInferPreCastB lkExprLC LkExprLevelsBound lkExprLevelsBound_stripMData
  lkExprLC_of_live_data_zero)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSoundCtors UnivV2SimpleIndSoundTop
open UnivV2SimpleIndExtractTop
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState
open UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeStOps
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeChecks1
open UnivV2SimpleIndSafeCheckCtorsBase
open UnivV2SimpleIndSafeTop
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1
open UnivV2IndObsStage1Loop UnivV2IndObsStage1Walk UnivV2IndObsStage12
open UnivV2IndObsStage3Base UnivV2IndObsStage3Pos UnivV2IndObsStage3Walk
open UnivV2IndObsStage3TeleBase

/-! ## 1. Post-Positivity & Post-Universe Field Steps (`v2IndCtorAfterUniv`) -/

private theorem v2Obs_savLctx_mono {H H' : LkHeapMap} {lctxNSav : List (BitVec 64)}
    {sh : BitVec 64} {R : Bag}
    (hLe : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) R))) H H')
    (hSav : LiveLctxChainMemSafe H lctxNSav sh) : LiveLctxChainMemSafe H' lctxNSav sh := by
  cases hSav with
  | nil => exact .nil
  | cons hnin hc hEnt hRest =>
    exact liveLctxChainMemSafe_mono_on hLe (heapClosed_reach H _) (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
      simp only [bagSingle, ↓reduceIte]; omega)) (.cons hnin hc hEnt hRest)

private theorem v2Obs_ctorAfterPos_step {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lh ln sh sn lparams nparams indName origTy ctors ic ngPfx ng6
      nindices rl rn cur i cs c0P tlP : BitVec 64}
    {te6 isImp hasPrj hasLE : BitVec 32}
    {par ta6 seen lctxN lctxNSav : List (BitVec 64)} {H6 : LkHeapMap} {ext6 : AllocMap}
    {envData : LkDecodeEnvData} {td6 : LkDecodeTcStateData} {rest : Bag}
    {lps : List LkName} {lkIt : LkInductiveType} {lkC : LkConstructor} {pfxNm : LkName}
    {params indices fields : List VExpr} {sorts : List VLevel} {resLvl uF : VLevel}
    {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {isRecB isImpredB isKB hasProjsB hasLEB : Bool}
    {parFids : List LkName} {Δ : VLCtx} {un : LkName} {domE bdE : LkExpr} {bi : LkBinderInfo}
    {domV bdV : VExpr}
    {invHInd : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOkInd : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {F : Mem 64 → Prop} {m6 : Mem 64} {Γc : Env}
    {onNext : BitVec 64 → BitVec 32 → Mem 64 → Prop} {k : Nat}
    (hCal : V2IndObsStage3Callees InBound budSub env oc lkenv rt pool lps lkIt params indices
      resLvl okInd okV isKB hasLEB invHInd lctxOkInd Γc)
    (hst192 : st + 192#64 ≠ 0#64) (hNg6Bud : ng6.toNat + 1 ≤ 0xFFFFFFFF)
    (hGe : nparams.toNat ≤ i.toNat)
    (hFieldLen : fields.length = i.toNat - nparams.toNat) (hSortsLen : sorts.length = fields.length)
    (hCurNe : cur ≠ 0#64) (hCurL6 : LiveExprIn H6 cur (.forallE un domE bdE bi))
    (hCurLc : lkExprLC (.forallE un domE bdE bi))
    (hCtxEq : Δ.toVCtx = fields.reverse ++ params.reverse)
    (hAllLam : ∀ entry ∈ Δ.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False)
    (hLctx6Ok : lctxOkInd H6 lctxN lh Δ)
    (hParLu : ∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
      Δ.lookupFVar (parFids[j]'hjf) = some (.bvar (fields.length + (nparams.toNat - 1 - j))))
    (hDomTr :
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, level := resLvl
        , types := [⟨lkNameToVName lkIt.name, indices, []⟩], largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps Δ domE domV)
    (hBdTr :
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, level := resLvl
        , types := [⟨lkNameToVName lkIt.name, indices, []⟩], largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps
        (Δ.pushLam none domV) bdE bdV)
    (hFullTr :
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, level := resLvl
        , types := [⟨lkNameToVName lkIt.name, indices, []⟩], largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps .empty lkC.type
        (VExpr.foralls params (VExpr.foralls fields (.forallE domV bdV))))
    (huFWf : uF.WF lps.length) (hULeOrZ : uF.LE resLvl ∨ resLvl.IsZero)
    (hUnivOk : isImpredB = false →
      uF.LE resLvl ∨ (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero))
    (hPosDom :
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, level := resLvl
        , types := [⟨lkNameToVName lkIt.name, indices, []⟩], largeElim := hasLEB, isK := isKB }
      vd0.IsPosField fields.length domV)
    (hDomAll :
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, level := resLvl
        , types := [⟨lkNameToVName lkIt.name, indices, []⟩], largeElim := hasLEB, isK := isKB }
      ∀ us, us.length = lps.length → okInd us →
        let v := fun j => us.getD j 0
        InBound (uF.eval v) ∧
        HasTypeCastB InBound (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env)
          oc lps.length v Δ.toVCtx domV (.sort uF))
    (hCurTy :
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, level := resLvl
        , types := [⟨lkNameToVName lkIt.name, indices, []⟩], largeElim := hasLEB, isK := isKB }
      ∀ us, us.length = lps.length → okInd us →
        let v := fun j => us.getD j 0
        V2IndObsCtorFieldsWFCastB InBound (addIndTypesBudget budSub vd0 okInd) vd0
          (vd0.addIndTypes env) oc v 0 params.reverse fields sorts ∧
        ∃ A, HasTypeCastB InBound (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env)
          oc lps.length v Δ.toVCtx (.forallE domV bdV) A)
    (hNoRecDom : isRecB = false →
      ∀ d, v2Obs_inForallDom (.forallE un domE bdE bi) d → v2Obs_lkExprHasOcc lkIt.name d = false)
    (hNoRecF : isRecB = false →
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ f ∈ fields, vd0.hasIndOcc f = false)
    (hFieldUniv : ∀ j < fields.length, isImpredB = false →
      (sorts.getD j .zero).LE resLvl ∨ (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero))
    (hPfx6 : LiveNameIn H6 ngPfx pfxNm)
    (hSav6 : LiveLctxChainMemSafe H6 lctxNSav sh)
    (hCs6 : LkTwoZoneCtor H6 LkPersistMap.empty cs 1 [c0P, tlP] [])
    (hCsR6 : HeapReach H6 (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd
      (v2BagOfOptPtr ngPfx) rest))) cs)
    (hPre6 : v2IndTcPre st rt pool envRaw stRaw lh ln te6 H6 ext6 envData td6 lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ng6 nindices par ta6
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m6)
    (hAl6 : V2IndObsEnvTableAligned m6 envData
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hOnErr : ∀ (rc2 : BitVec 32) (ng' : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
      rc2 ≠ 0#32 →
      LkHeapLeOn (HeapReach H6 (rcSupp (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))) H6 H' →
      v2IndTcPre st rt pool envRaw stRaw sh sn te6 H' ext6 envData td6 lctxNSav
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta6
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
      onNext tlP rc2 m')
    (hNext : ∀ (nxt lh' ln' ng' : BitVec 64) (lctxN' : List (BitVec 64))
      (H' : LkHeapMap) (fid : LkName) (m' : Mem 64),
      let Δ' := Δ.pushLam (some fid) domV
      let nxtE := bdE.instantiatePure 0 [.fvar fid] false
      let fields' := fields ++ [domV]
      let sorts' := sorts ++ [uF]
      nxt ≠ 0#64 → ng6.toNat ≤ ng'.toNat ∧ ng'.toNat ≤ ng6.toNat + 1 →
      LkHeapLeOn (HeapReach H6 (rcSupp (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))) H6 H' →
      LiveExprIn H' nxt nxtE → lkExprLC nxtE →
      fields'.length = (i.toNat + 1) - nparams.toNat → sorts'.length = fields'.length →
      Δ'.toVCtx = fields'.reverse ++ params.reverse →
      (∀ entry ∈ Δ'.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False) →
      lctxOkInd H' lctxN' lh' Δ' →
      (∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
        Δ'.lookupFVar (parFids[j]'hjf) = some (.bvar (fields'.length + (nparams.toNat - 1 - j)))) →
      (let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
       let vd0 : VInductDecl :=
         { uvars := lps.length, params := params, types := [vIt0], level := resLvl
         , largeElim := hasLEB, isK := isKB }
       let envInd := vd0.addIndTypes env
       let budInd := addIndTypesBudget budSub vd0 okInd
       let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
       TrExprS envInd lkenvTmp lps Δ' nxtE bdV ∧
       TrExprS envInd lkenvTmp lps .empty lkC.type (VExpr.foralls params (VExpr.foralls fields'
         bdV)) ∧
       (isRecB = false → ∀ d, v2Obs_inForallDom nxtE d → v2Obs_lkExprHasOcc lkIt.name d = false) ∧
       (isRecB = false → ∀ f ∈ fields', vd0.hasIndOcc f = false) ∧
       (∀ j < fields'.length, isImpredB = false →
         (sorts'.getD j .zero).LE resLvl ∨ (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero)) ∧
       ∀ us, us.length = lps.length → okInd us →
         let v := fun j => us.getD j 0
         V2IndObsCtorFieldsWFCastB InBound budInd vd0 envInd oc v 0 params.reverse fields' sorts' ∧
         ∃ A, HasTypeCastB InBound budInd envInd oc lps.length v Δ'.toVCtx bdV A) →
      v2IndTcPre st rt pool envRaw stRaw lh' ln' te6 H' ext6 envData td6 lctxN'
        (bagAdd (v2BagOfOptPtr nxt) (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta6
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
      V2IndObsEnvTableAligned m' envData
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
      v2IndCtorTeleLoop Γc st rt
        (v2IndCtorAfterTele Γc st rt sh sn fun rc2 =>
          v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onNext tl rc2)
        k nxt (i + 1#64) m') :
    let Pafter := v2IndCtorAfterTele Γc st rt sh sn fun rc2 =>
      v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onNext tl rc2
    v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ()) (fun loc m11 =>
      if loc = 0#64 then Pafter cur i 15#32 m11
      else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd =>
        v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, loc, ()) fun nxt =>
          v2Call Γc "lk_dec" [i64, i64] [i32] (rt, loc, ()) fun _ =>
            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) fun _ m15 =>
              if nxt = 0#64 then Pafter 0#64 i 15#32 m15
              else v2IndCtorTeleLoop Γc st rt Pafter k nxt (i + 1#64) m15) m11) m6 := by
  have hCal' := hCal
  rcases hCal' with ⟨_, hS1Cal, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hNonLit, hProjNoOcc, _, _, _, _, _, _⟩
  have hTcFam := hS1Cal.2.2.1
  rcases hS1Cal with ⟨hMono, hAll, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hGet,
    hMkLocSafe, hInst, _, hDec, _, _, _, _, hLctxMono, hMkLocOk, _⟩
  have hConj : v2ObsEnvConj Γc := v2ObsEnvAll_to_conj hMono hAll
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let Fext (ngV : BitVec 64) :=
    v2IndPosExtraMem st pool nparams indName ic ngPfx ngV nindices par ta6
      (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let R6mk := bagAdd td6.bag (bagAdd envData.bag
    (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) rest)))
  have hInv6Mk : v2HeapInv H6 (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R6mk)) := by
    have hEq : bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R6mk) =
        bagAdd td6.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr cur) Rkeep))) := by
      funext q; simp only [R6mk, Rkeep, bagAdd]; omega
    exact hEq ▸ hPre6.2.2.2.2.2.2.2.2.1
  have hCurR6mk : HeapReach H6 (rcSupp R6mk) cur := TwoZoneReach.root (by
    simp only [R6mk, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
    simp only [bagSingle, ↓reduceIte]; omega)
  let F6mk := td6.mem (H6, ext6) stRaw rt pool envRaw ⋆ envData.mem (H6, ext6) envRaw ⋆
    cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te6 ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 104#64) ic ⋆ cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
    array64 (st + 2096#64) ta6 ⋆
    v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F
  have hm6Mk : (LkTwoZoneExtInv rt H6 LkPersistMap.empty ext6 ⋆ cell64 st rt ⋆
      sfLocalCtxMem (st + 168#64) lh ln pool ⋆
      sfNameGenMem (st + 192#64) ngPfx ng6 ⋆ F6mk) m6 := by
    have hm := hPre6.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; dsimp only [F6mk]; fperm hm
  have hFr6Mk : LkExtFramed ext6 (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
      sfNameGenMem (st + 192#64) ngPfx ng6 ⋆ F6mk) := fun q c hq mx hmx =>
    hPre6.2.2.2.2.2.2.2.2.2.2.1 q c hq mx (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; dsimp only [F6mk] at hmx; fperm hmx)
  have hMkSafe : Γc "lk_v2_ind_mk_local_for" [i64, i64] [i64] (st, cur, ()) m6
      (fun r m7 => ∃ (lh7 ln7 ng7 : BitVec 64) (lctxN7 : List (BitVec 64)) (H7 : LkHeapMap),
        LkHeapLeOn (HeapReach H6 (rcSupp (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) R6mk)))) H6 H7 ∧
        ng6.toNat ≤ ng7.toNat ∧ ng7.toNat ≤ ng6.toNat + 1 ∧ LiveLctxChainMemSafe H7 lctxN7 lh7 ∧
        v2HeapInv H7 (bagAdd (v2BagOfOptPtr r.1) (bagAdd (v2BagOfOptPtr lh7)
          (bagAdd (v2BagOfOptPtr ngPfx) R6mk))) ∧
        (r.1 ≠ 0#64 → ∃ fid, LiveExprIn H7 r.1 (.fvar fid)) ∧
        (LkTwoZoneExtInv rt H7 LkPersistMap.empty ext6 ⋆ cell64 st rt ⋆
          sfLocalCtxMem (st + 168#64) lh7 ln7 pool ⋆
          sfNameGenMem (st + 192#64) ngPfx ng7 ⋆ F6mk) m7) (fun _ _ _ _ => False) :=
    hMkLocSafe.1 (st, cur, ()) m6 _ _
      ⟨rt, lh, ln, pool, ngPfx, ng6, H6, ext6, R6mk, lctxN, pfxNm, un, domE, bdE, bi,
       F6mk, hPre6.2.2.1, hst192, by omega, hPre6.2.2.2.2.2.2.2.1, hPfx6, hCurL6,
       hCurR6mk, hInv6Mk, hFr6Mk, hm6Mk,
       fun fv H7 lh7 ln7 ng7 lctxN7 m7 hLe67 hng7 hlc hInv7 hfv hm7 =>
         ⟨lh7, ln7, ng7, lctxN7, H7, hLe67, by
            rcases hng7 with rfl | rfl
            · omega
            · rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : ng6.toNat + 1 < 2 ^ 64)],
          by
            rcases hng7 with rfl | rfl
            · omega
            · rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : ng6.toNat + 1 < 2 ^ 64)],
          hlc, hInv7,
          fun hne => let ⟨fid, _, h1, _⟩ := hfv.2 hne; ⟨fid, h1⟩, hm7⟩⟩
  obtain ⟨PmkSem, hMkSemG, hMkSemImp⟩ := hMkLocOk (A := domV) hPre6.2.2.1 hst192 (by omega)
    hPre6.2.2.2.2.2.2.2.1 hLctx6Ok hPfx6 hCurL6 hDomTr hCurR6mk hInv6Mk hFr6Mk hm6Mk
  refine ⟨_, hConj hMkSafe hMkSemG, fun ⟨loc, ⟨⟩⟩ m7
    ⟨⟨lh7, ln7, ng7, lctxN7, H7, hSub67, hng7Ge, hng7Le, hLctxC7, hInv7, hLocFv, hm7⟩,
      hMkRaw7⟩ => ?_⟩
  dsimp only
  have hMkOk7 := hMkSemImp (loc, ()) m7 hMkRaw7
  have hLe67_k : LkHeapLeOn (HeapReach H6 (rcSupp Rkeep)) H6 H7 :=
    hSub67.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [R6mk, Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
  have hInv7' : v2HeapInv H7 (bagAdd td6.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh7)
      (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr cur) Rkeep))))) := by
    have hEq : bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr lh7)
        (bagAdd (v2BagOfOptPtr ngPfx) R6mk)) =
        bagAdd td6.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh7)
          (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr cur) Rkeep)))) := by
      funext q; simp only [R6mk, Rkeep, bagAdd]; omega
    exact hEq ▸ hInv7
  have hSp7 := v2_cc_split_upd (lh2 := lh7) (ln2 := ln7) (e2 := te6) (ng2 := ng7)
    (ta2 := ta6) (seen2 := seen) rfl rfl hPre6.2.2.2.2.2.2.2.2.2.1
  have hPre7 : v2IndTcPre st rt pool envRaw stRaw lh7 ln7 te6 H7 ext6 envData td6 lctxN7
      (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr cur) Rkeep)) (Fext ng7) m7 := by
    have hLe67_e : LkHeapLeOn (HeapReach H6 (rcSupp envData.bag)) H6 H7 :=
      hSub67.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [R6mk, rcSupp, bagAdd] at hq ⊢; omega) hp
    have hLe67_t : LkHeapLeOn (HeapReach H6 (rcSupp td6.bag)) H6 H7 :=
      hSub67.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [R6mk, rcSupp, bagAdd] at hq ⊢; omega) hp
    have hEnv7 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hPre6.2.2.2.1
      (lkDecodePreservesOn_of_heapLeOn hLe67_e fun _ _ _ h => h) hInv7'.1.1
    have hTc7 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hPre6.2.2.2.2.1
      (lkDecodePreservesOn_of_heapLeOn hLe67_t fun _ _ _ h => h)
    have hAr7 := v2_pos_envRecArityOk_mono (R := bagEmpty) hPre6.2.2.2.1
      hPre6.2.2.2.2.2.1 hInv7'.1.1 (hLe67_e.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega) hp)
    have hm7' : (LkTwoZoneExtInv rt H7 LkPersistMap.empty ext6 ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw lh7 ln7 te6 H7 ext6 envData td6 (Fext ng7)) m7 := by
      have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H6) (HB := H7))
        (by dsimp only [F6mk] at hm7; fperm hm7 :
          (td6.mem (H6, ext6) stRaw rt pool envRaw ⋆ _) m7)
      have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H6) (HB := H7)) (by fperm h1)
      unfold v2IndTcSliceMem v2IndTcOuterMem; dsimp only [Fext]; unfold v2IndPosExtraMem; fperm h2
    exact ⟨hPre6.1, hPre6.2.1, hPre6.2.2.1, hEnv7, hTc7, hAr7, hPre6.2.2.2.2.2.2.1,
      hLctxC7, hInv7', hSp7,
      fun q c hq mx hmx => v2ExtFramed_of_split (H := H7) (rt := rt) (pool := pool)
        hSp7 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm7'⟩
  have hAl7 := v2Obs_al_of_tcPre hPre6 hPre7
    (hSub67.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [R6mk, rcSupp, bagAdd] at hq ⊢; omega) hp) hAl6
  have hSav7 : LiveLctxChainMemSafe H7 lctxNSav sh := v2Obs_savLctx_mono hLe67_k hSav6
  have hCs7 := lkTwoZoneCtor_monoOn hLe67_k.to_lkHeapMonoOn hCsR6 hCs6
  have hCsR7 : HeapReach H7 (rcSupp Rkeep) cs :=
    heapReach_mono_leOn_sub (heapClosed_reach H6 _) hLe67_k (fun _ hq =>
      TwoZoneReach.root hq) cs hCsR6
  by_cases hloc0 : loc = 0#64
  · rw [ite_eq_left hloc0]
    have hPre7' : v2IndTcPre st rt pool envRaw stRaw lh7 ln7 te6 H7 ext6 envData td6 lctxN7
        (bagAdd (v2BagOfOptPtr cur) Rkeep) (Fext ng7) m7 := by
      have hBag : bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr cur) Rkeep) =
          bagAdd (v2BagOfOptPtr cur) Rkeep := by
        funext q; simp only [hloc0, v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega
      exact hBag ▸ hPre7
    exact v2Obs_ctorAfterTele_err (sn := sn) (i := i) (lctxNSav := lctxNSav)
      (onNext := onNext) hDec hGet (by decide : (15#32 : BitVec 32) ≠ 0#32)
      hSav7 hPre7' hCs7 hCsR7 (fun H' m' hle' hPre' => hOnErr 15#32 ng7 H' m' (by decide)
        (LkHeapLeOn.trans hLe67_k (hle'.anti fun p hp =>
          heapReach_mono_leOn_sub (heapClosed_reach H6 _) hLe67_k
            (fun _ hq => TwoZoneReach.root hq) p hp)) hPre')
  · rw [ite_eq_right hloc0]
    obtain ⟨fid, hLocFv7⟩ := hLocFv hloc0
    have hLh7 : LkLiveHeapInv rt H7 m7 :=
      lkTwoZoneExt_to_liveHeapInv (by have hm := hPre7.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
        (LkTwoZoneExtInv rt H7 LkPersistMap.empty ext6 ⋆ _) m7)
        hPre7.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    obtain ⟨hFreshFid, hLctx7Ok⟩ := hMkOk7 hloc0 H7 lh7 lctxN7 fid hLocFv7 hLctxC7 hLh7
      ⟨_, by unfold sfLocalCtxMem at hm7; fperm hm7⟩
    have hCurL7 : LiveExprIn H7 cur (.forallE un domE bdE bi) :=
      liveExprIn_mono_on hSub67 (heapClosed_reach H6 _)
        (TwoZoneReach.root (by
          simp only [R6mk, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
          simp only [bagSingle, ↓reduceIte]; omega)) hCurL6
    rcases hCurL7 with ⟨nmP7, domP7, bdP7, hcPi7, _, _, hBdL7⟩
    have ⟨hedBd7, _, _, hGetBd7⟩ :=
      v2_ctor_obj_cell64 (rt := rt) hcPi7 (k := 2) (by simp) (by simp)
    refine v2Obs_call1_of_has hGet (hGetBd7 (by decide) m7 hLh7 _ _ ?_)
    let R7all := bagAdd td6.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh7)
      (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr cur) Rkeep))))
    have hBdR7 : HeapReach H7 (rcSupp R7all) bdP7 :=
      TwoZoneReach.step (TwoZoneReach.root (by
        simp only [R7all, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
        simp only [bagSingle, ↓reduceIte]; omega)) hedBd7
    have hLocR7 : HeapReach H7 (rcSupp R7all) loc := TwoZoneReach.root (by
      simp only [R7all, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hloc0]
      simp only [bagSingle, ↓reduceIte]; omega)
    refine v2Obs_call1_of_has hInst ⟨H7, ext6, R7all, bdE, .fvar fid,
      v2IndTcSliceMem st rt pool envRaw stRaw lh7 ln7 te6 H7 ext6 envData td6 (Fext ng7),
      hPre7.2.2.2.2.2.2.2.2.1, hPre7.2.2.2.2.2.2.2.2.2.2.1, hBdL7, hBdR7, hLocFv7, hLocR7,
      hPre7.2.2.2.2.2.2.2.2.2.2.2, fun nxt H8 m8 hSub78 hInv8 hNxtL8 hm8 => ?_⟩
    have hInv8' : v2HeapInv H8 (bagAdd td6.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh7)
        (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr cur)
          (bagAdd (v2BagOfOptPtr nxt) Rkeep)))))) := by
      by_cases hn0 : nxt = 0#64
      · subst hn0; rw [ite_eq_left rfl] at hInv8
        have hEq : R7all = bagAdd td6.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh7)
            (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr cur)
              (bagAdd (v2BagOfOptPtr 0#64) Rkeep))))) := by
          funext q; simp only [R7all, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
        exact hEq ▸ hInv8
      · rw [ite_eq_right hn0] at hInv8
        have hEq : rcAdd1 R7all nxt = bagAdd td6.bag (bagAdd envData.bag
            (bagAdd (v2BagOfOptPtr lh7) (bagAdd (v2BagOfOptPtr loc)
              (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr nxt) Rkeep))))) := by
          funext q; simp only [R7all, rcAdd1, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hn0]; simp only [bagSingle]; split <;> omega
        exact hEq ▸ hInv8
    have hPre8 := v2_cc_tcPre_of_heapStep hPre7 (hSub78.anti fun _ _ => trivial) hInv8' hm8
    have hAl8 := v2Obs_al_of_tcPre hPre7 hPre8 (hSub78.anti fun _ _ => trivial) hAl7
    refine ⟨_, v2_pos_dec_extra_step hDec hloc0 hPre8 fun _ H9 m9 hLe89 hPre9 => ?_,
      fun _ _ h => h⟩
    have hAl9 := v2Obs_al_of_tcPre hPre8 hPre9 (hLe89.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hAl8
    refine ⟨_, v2_pos_dec_extra_step hDec hCurNe hPre9 fun _ H10 m10 hLe910 hPre10 => ?_,
      fun _ _ h => h⟩
    have hLe710 : LkHeapLeOn (HeapReach H7 (rcSupp (bagAdd (v2BagOfOptPtr lh7) Rkeep)))
        H7 H10 := by
      have h78 : LkHeapLeOn (HeapReach H7 (rcSupp (bagAdd (v2BagOfOptPtr lh7) Rkeep))) H7 H8 :=
        hSub78.anti fun _ _ => trivial
      have h79 := LkHeapLeOn.trans h78 (hLe89.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H7 _) h78 (fun _ hq =>
          TwoZoneReach.root hq) p hp))
      exact LkHeapLeOn.trans h79 (hLe910.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H7 _) h79 (fun _ hq =>
          TwoZoneReach.root hq) p hp))
    have hLe610_k : LkHeapLeOn (HeapReach H6 (rcSupp Rkeep)) H6 H10 :=
      LkHeapLeOn.trans hLe67_k (hLe710.anti fun p hp =>
        heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H6 _) hLe67_k
            (fun _ hq => TwoZoneReach.root hq) p hp))
    have hAl10 := v2Obs_al_of_tcPre hPre9 hPre10 (hLe910.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hAl9
    by_cases hn0 : nxt = 0#64
    · rw [ite_eq_left hn0]
      have hSav10 : LiveLctxChainMemSafe H10 lctxNSav sh := v2Obs_savLctx_mono hLe610_k hSav6
      have hCs10 := lkTwoZoneCtor_monoOn hLe610_k.to_lkHeapMonoOn hCsR6 hCs6
      have hCsR10 : HeapReach H10 (rcSupp Rkeep) cs :=
        heapReach_mono_leOn_sub (heapClosed_reach H6 _) hLe610_k
          (fun _ hq => TwoZoneReach.root hq) cs hCsR6
      exact v2Obs_ctorAfterTele_err (sn := sn) (i := i) (lctxNSav := lctxNSav)
        (onNext := onNext) hDec hGet (by decide : (15#32 : BitVec 32) ≠ 0#32)
        hSav10 (hn0 ▸ hPre10) hCs10 hCsR10 (fun H' m' hle' hPre' => hOnErr 15#32 ng7 H' m'
          (by decide) (LkHeapLeOn.trans hLe610_k (hle'.anti fun p hp =>
            heapReach_mono_leOn_sub (heapClosed_reach H6 _) hLe610_k
              (fun _ hq => TwoZoneReach.root hq) p hp)) hPre')
    · rw [ite_eq_right hn0]
      have hNxtL9 : LiveExprIn H9 nxt (bdE.instantiatePure 0 [.fvar fid] false) :=
        liveExprIn_mono_on hLe89 (heapClosed_reach H8 _)
          (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hn0]
            simp only [bagSingle, ↓reduceIte]; omega)) (hNxtL8 hn0)
      have hNxtL10 : LiveExprIn H10 nxt (bdE.instantiatePure 0 [.fvar fid] false) :=
        liveExprIn_mono_on hLe910 (heapClosed_reach H9 _)
          (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hn0]
            simp only [bagSingle, ↓reduceIte]; omega)) hNxtL9
      have hLctx10 : lctxOkInd H10 lctxN7 lh7 (Δ.pushLam (some fid) domV) :=
        hLctxMono hLe710 (heapClosed_reach H7 _) (TwoZoneReach.root (by
          have hne := (v2_pos_lctx_live_info hLctxC7).1
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
          simp only [bagSingle, ↓reduceIte]; omega)) hLctx7Ok
      have hBdBv : bdE.structLooseBVarRange ≤ 1 := by
        simp [lkExprLC, LkExpr.structLooseBVarRange] at hCurLc; omega
      refine hNext nxt lh7 ln7 ng7 lctxN7 H10 fid m10 hn0 ⟨hng7Ge, hng7Le⟩ hLe610_k hNxtL10
        (Nat.eq_zero_of_le_zero (lc_of_open_fvar (off := 0) hBdBv))
        (by simp [hFieldLen]; omega) (by simp [hSortsLen])
        (by change domV :: Δ.toVCtx = _; rw [hCtxEq]; simp)
        (fun entry he => by
          rcases List.mem_cons.mp he with rfl | he'
          · trivial
          · exact hAllLam entry he')
        hLctx10
        (fun j hj hjf => by
          have hlu := hParLu j hj hjf
          have hne := v2Obs_fresh_ne_of_lookup hFreshFid hlu
          have h1 := v2Obs_vLCtxLookupFVar_pushLam_ne (ty := domV) hne hlu
          have hidx : fields.length + (nparams.toNat - 1 - j) + 1 =
              (fields ++ [domV]).length + (nparams.toNat - 1 - j) := by simp; omega
          rwa [hidx] at h1)
        ⟨trExprS_open_fvar hFreshFid hBdBv hBdTr,
         by simpa [v2Obs_foralls_append, VExpr.foralls] using hFullTr,
         fun hnr => v2Obs_inForallDom_instantiate1_fvar bdE 0
           (fun d hd => hNoRecDom hnr d (Or.inr hd)),
         fun hnr f hf => by
           rcases List.mem_append.mp hf with hf' | hf'
           · exact hNoRecF hnr f hf'
           · rw [List.mem_singleton.mp hf']
             exact v2Obs_hasIndOcc_of_noOcc (decl := vd0) rfl hNonLit hProjNoOcc
               (v2Obs_lctxNoIndOcc_of_allLam hAllLam) hDomTr
               (hNoRecDom hnr domE (Or.inl rfl)),
         fun j hj himpb => by
           rw [v2Obs_getD_append_right sorts uF .zero j (by simp [hSortsLen] at hj ⊢; exact hj)]
           by_cases hlt : j < sorts.length
           · rw [ite_eq_left hlt]; exact hFieldUniv j (hSortsLen ▸ hlt) himpb
           · rw [ite_eq_right hlt]; exact hUnivOk himpb,
         fun us hlen hok => by
           obtain ⟨hFWF, A, hPi⟩ := hCurTy us hlen hok
           obtain ⟨hBuF, hDomS⟩ := hDomAll us hlen hok
           obtain ⟨uB, _, hCod⟩ :=
             (v2Obs_teleWFCastB_pi_step (hTcFam.2.2 us hlen hok).1 hPi).2
           rw [hCtxEq] at hDomS
           refine ⟨v2Obs_ctorFieldsWFCastB_append hFWF huFWf hULeOrZ hBuF hDomS
             (by simpa using hPosDom), .sort uB, hCod⟩⟩
        hPre10 hAl10

private theorem v2Obs_ctorAfterUniv_step {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lh ln sh sn lparams nparams indName origTy ctors ic ngPfx ngCur
      nindices rl rn cur i domP ds cs c0P tlP : BitVec 64}
    {te isImp hasPrj hasLE : BitVec 32}
    {par ta seen lctxN lctxNSav : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {rest : Bag}
    {lps : List LkName} {lkIt : LkInductiveType} {lkC : LkConstructor}
    {pfxNm : LkName}
    {params indices fields : List VExpr} {sorts : List VLevel} {resLvl uF : VLevel}
    {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {isRecB isImpredB isKB hasProjsB hasLEB : Bool}
    {parFids : List LkName} {Δ : VLCtx} {un : LkName} {domE bdE : LkExpr} {bi : LkBinderInfo}
    {domV bdV : VExpr}
    {invHInd : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOkInd : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {F : Mem 64 → Prop} {m : Mem 64} {Γc : Env}
    {onNext : BitVec 64 → BitVec 32 → Mem 64 → Prop} {k : Nat}
    (hCal : V2IndObsStage3Callees InBound budSub env oc lkenv rt pool lps lkIt params indices
      resLvl okInd okV isKB hasLEB invHInd lctxOkInd Γc)
    (hNd : lps.Nodup) (hst192 : st + 192#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParLen : nparams.toNat = params.length) (hIdxLen : nindices.toNat = indices.length)
    (hparL : par.length = 16) (htaL : ta.length = 32) (hFidsL : parFids.length = nparams.toNat)
    (hNgBud : ngCur.toNat + 257 ≤ 0xFFFFFFFF) (hGe : nparams.toNat ≤ i.toNat)
    (hFieldLen : fields.length = i.toNat - nparams.toNat) (hSortsLen : sorts.length = fields.length)
    (hCurNe : cur ≠ 0#64) (hDsNe : ds ≠ 0#64)
    (hCurLive : LiveExprIn H cur (.forallE un domE bdE bi))
    (hDomLive : LiveExprIn H domP domE)
    (hDomR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur)
      (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) domP)
    (hCurLc : lkExprLC (.forallE un domE bdE bi))
    (hCtxEq : Δ.toVCtx = fields.reverse ++ params.reverse)
    (hAllLam : ∀ entry ∈ Δ.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False)
    (hLctx : lctxOkInd H lctxN lh Δ)
    (hParLu : ∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
      Δ.lookupFVar (parFids[j]'hjf) = some (.bvar (fields.length + (nparams.toNat - 1 - j))))
    (hDomTr :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps Δ domE domV)
    (hBdTr :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps
        (Δ.pushLam none domV) bdE bdV)
    (hFullTr :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps .empty lkC.type
        (VExpr.foralls params (VExpr.foralls fields (.forallE domV bdV))))
    (huFWf : uF.WF lps.length) (hULeOrZ : uF.LE resLvl ∨ resLvl.IsZero)
    (hUnivOk : isImpredB = false →
      uF.LE resLvl ∨ (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero))
    (hDomAll :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ us, us.length = lps.length → okInd us →
        let v := fun j => us.getD j 0
        InBound (uF.eval v) ∧
        HasTypeCastB InBound (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env)
          oc lps.length v Δ.toVCtx domV (.sort uF))
    (hCurTy :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ us, us.length = lps.length → okInd us →
        let v := fun j => us.getD j 0
        V2IndObsCtorFieldsWFCastB InBound (addIndTypesBudget budSub vd0 okInd) vd0
          (vd0.addIndTypes env) oc v 0 params.reverse fields sorts ∧
        ∃ A, HasTypeCastB InBound (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env)
          oc lps.length v Δ.toVCtx (.forallE domV bdV) A)
    (hNoRecDom : isRecB = false →
      ∀ d, v2Obs_inForallDom (.forallE un domE bdE bi) d → v2Obs_lkExprHasOcc lkIt.name d = false)
    (hNoRecF : isRecB = false →
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ f ∈ fields, vd0.hasIndOcc f = false)
    (hFieldUniv : ∀ j < fields.length, isImpredB = false →
      (sorts.getD j .zero).LE resLvl ∨ (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero))
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indName)
    (hIc : LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) ic)
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hParLive : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
      LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (par[j]'hjl))
    (hSavLctx : LiveLctxChainMemSafe H lctxNSav sh)
    (hCsCons : LkTwoZoneCtor H LkPersistMap.empty cs 1 [c0P, tlP] [])
    (hCsR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest))) cs)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
      (bagAdd (v2BagOfOptPtr ds) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngCur nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m)
    (hAl : V2IndObsEnvTableAligned m envData
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hOnErr : ∀ (rc2 : BitVec 32) (ng' : BitVec 64) (te' : BitVec 32) (ta' : List (BitVec 64))
      (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
      rc2 ≠ 0#32 → ta'.length = 32 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))) H H' →
      v2IndTcPre st rt pool envRaw stRaw sh sn te' H' ext' envData td' lctxNSav
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
      onNext tlP rc2 m')
    (hNext : ∀ (nxt lh' ln' ng' : BitVec 64) (te' : BitVec 32)
      (ta' lctxN' : List (BitVec 64)) (H' : LkHeapMap) (ext' : AllocMap)
      (td' : LkDecodeTcStateData) (fid : LkName) (m' : Mem 64),
      let Δ' := Δ.pushLam (some fid) domV
      let nxtE := bdE.instantiatePure 0 [.fvar fid] false
      let fields' := fields ++ [domV]
      let sorts' := sorts ++ [uF]
      nxt ≠ 0#64 → ta'.length = 32 → ngCur.toNat ≤ ng'.toNat ∧ ng'.toNat ≤ ngCur.toNat + 257 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))) H H' →
      LiveExprIn H' nxt nxtE → lkExprLC nxtE →
      fields'.length = (i.toNat + 1) - nparams.toNat → sorts'.length = fields'.length →
      Δ'.toVCtx = fields'.reverse ++ params.reverse →
      (∀ entry ∈ Δ'.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False) →
      lctxOkInd H' lctxN' lh' Δ' →
      (∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
        Δ'.lookupFVar (parFids[j]'hjf) = some (.bvar (fields'.length + (nparams.toNat - 1 - j)))) →
      (let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
       let vd0 : VInductDecl :=
         { uvars := lps.length, params := params, types := [vIt0], level := resLvl
         , largeElim := hasLEB, isK := isKB }
       let envInd := vd0.addIndTypes env
       let budInd := addIndTypesBudget budSub vd0 okInd
       let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
       TrExprS envInd lkenvTmp lps Δ' nxtE bdV ∧
       TrExprS envInd lkenvTmp lps .empty lkC.type (VExpr.foralls params (VExpr.foralls fields'
         bdV)) ∧
       (isRecB = false → ∀ d, v2Obs_inForallDom nxtE d → v2Obs_lkExprHasOcc lkIt.name d = false) ∧
       (isRecB = false → ∀ f ∈ fields', vd0.hasIndOcc f = false) ∧
       (∀ j < fields'.length, isImpredB = false →
         (sorts'.getD j .zero).LE resLvl ∨ (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero)) ∧
       ∀ us, us.length = lps.length → okInd us →
         let v := fun j => us.getD j 0
         V2IndObsCtorFieldsWFCastB InBound budInd vd0 envInd oc v 0 params.reverse fields' sorts' ∧
         ∃ A, HasTypeCastB InBound budInd envInd oc lps.length v Δ'.toVCtx bdV A) →
      v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' envData td' lctxN'
        (bagAdd (v2BagOfOptPtr nxt) (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
      V2IndObsEnvTableAligned m' envData
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
      v2IndCtorTeleLoop Γc st rt
        (v2IndCtorAfterTele Γc st rt sh sn fun rc2 =>
          v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onNext tl rc2)
        k nxt (i + 1#64) m') :
    let Pafter := v2IndCtorAfterTele Γc st rt sh sn fun rc2 =>
      v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onNext tl rc2
    v2IndCtorAfterUniv Γc st rt cur i domP ds Pafter
      (fun nxt => v2IndCtorTeleLoop Γc st rt Pafter k nxt (i + 1#64)) m := by
  have hCal' := hCal
  rcases hCal' with ⟨_, hS1Cal, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hNonLit, hProjNoOcc, _, _, hPosSem, _, _, _⟩
  have hTcFam := hS1Cal.2.2.1
  rcases hS1Cal with ⟨hMono, hAll, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hGet,
    hMkLocSafe, hInst, _, hDec, _, _, _, _, hLctxMono, hMkLocOk, _⟩
  have hConj : v2ObsEnvConj Γc := v2ObsEnvAll_to_conj hMono hAll
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let Fext (ngV : BitVec 64) (taV : List (BitVec 64)) :=
    v2IndPosExtraMem st pool nparams indName ic ngPfx ngV nindices par taV
      (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  unfold v2IndCtorAfterUniv
  -- 1. `lk_dec(rt, ds)`
  refine ⟨_, v2_pos_dec_extra_step hDec hDsNe hPre fun _ H5 m5 hLe45 hPre5 => ?_, fun _ _ h => h⟩
  have hLe05_all : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr cur) Rkeep)))) H H5 :=
    hLe45.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
  have hLe05_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H5 :=
    hLe05_all.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
  have hAl5 : V2IndObsEnvTableAligned m5 envData lkenvTmp :=
    v2Obs_al_of_tcPre hPre hPre5 (hLe45.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hAl
  -- 2. `lk_v2_ind_check_positivity(st, dom)` via `hPosSem`
  have hCurR0 : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr cur) Rkeep))) cur := TwoZoneReach.root (by
    simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
    simp only [bagSingle, ↓reduceIte]; omega)
  have hDomL5 : LiveExprIn H5 domP domE :=
    liveExprIn_mono_on hLe05_all (heapClosed_reach H _) hDomR hDomLive
  have hCurL5 : LiveExprIn H5 cur (.forallE un domE bdE bi) :=
    liveExprIn_mono_on hLe05_all (heapClosed_reach H _) hCurR0 hCurLive
  let Rrest5 := bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) rest)
  have hBag5Eq : bagAdd (v2BagOfOptPtr cur) Rkeep = bagAdd (v2BagOfOptPtr ngPfx) Rrest5 := by
    funext q; simp only [Rkeep, Rrest5, bagAdd]; omega
  have hDomR5 : HeapReach H5 (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest5)))) domP :=
    heapReach_mono_roots (fun q hq => by simp only [Rkeep, Rrest5, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe05_all
        (fun _ hq => TwoZoneReach.root hq) domP hDomR)
  have hPosPre5 : v2IndPosPre st rt pool envRaw stRaw lh ln te nparams indName ic ngPfx
      ngCur nindices par ta H5 ext envData td lctxN Rrest5 pfxNm lkIt.name
      (.const lkIt.name (lps.map LkLevel.param))
      (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F) m5 :=
    ⟨hst192, by omega, hnpLe, hniLe, hparL, htaL,
     liveNameIn_mono_on hLe05_k (heapClosed_reach H _) (TwoZoneReach.root (by
       have hne := v2_pos_liveName_ne_zero hPfx
       simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
       simp only [bagSingle, ↓reduceIte]; omega)) hPfx,
     liveNameIn_mono_on hLe05_k (heapClosed_reach H _) hIndNmR hIndNm,
     heapReach_mono_roots (fun q hq => by simp only [Rkeep, Rrest5, rcSupp, bagAdd] at hq ⊢; omega)
       (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe05_k
         (fun _ hq => TwoZoneReach.root hq) indName hIndNmR),
     liveExprIn_mono_on hLe05_k (heapClosed_reach H _) hIcR hIc,
     heapReach_mono_roots (fun q hq => by simp only [Rkeep, Rrest5, rcSupp, bagAdd] at hq ⊢; omega)
       (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe05_k
         (fun _ hq => TwoZoneReach.root hq) ic hIcR),
     fun j hj hjl => ⟨.fvar (parFids[j]'(by omega)),
       liveExprIn_mono_on hLe05_k (heapClosed_reach H _) (hParLive j hj hjl (by omega)).2
         (hParLive j hj hjl (by omega)).1,
       heapReach_mono_roots (fun q hq =>
         by simp only [Rkeep, Rrest5, rcSupp, bagAdd] at hq ⊢; omega)
         (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe05_k
           (fun _ hq => TwoZoneReach.root hq) (par[j]'hjl) (hParLive j hj hjl (by omega)).2)⟩,
     hBag5Eq ▸ hPre5⟩
  have hCtxLen5 : Δ.toVCtx.length = params.length + fields.length := by
    rw [hCtxEq, List.length_append, List.length_reverse, List.length_reverse]; omega
  have hDomLc5 : lkExprLC domE := by
    simp [lkExprLC, LkExpr.structLooseBVarRange] at hCurLc ⊢; omega
  have hLctx5 : lctxOkInd H5 lctxN lh Δ :=
    hLctxMono hLe05_all (heapClosed_reach H _) (TwoZoneReach.root (by
      have hne := (v2_pos_lctx_live_info hPre.2.2.2.2.2.2.2.1).1
      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
      simp only [bagSingle, ↓reduceIte]; omega)) hLctx
  have hIndNmR5 : HeapReach H5 (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest5))) indName :=
    heapReach_mono_roots (fun q hq => by simp only [Rkeep, Rrest5, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe05_k
        (fun _ hq => TwoZoneReach.root hq) indName hIndNmR)
  have hIcR5 : HeapReach H5 (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest5))) ic :=
    heapReach_mono_roots (fun q hq => by simp only [Rkeep, Rrest5, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe05_k
        (fun _ hq => TwoZoneReach.root hq) ic hIcR)
  have hParLive5 : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
      LiveExprIn H5 (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      HeapReach H5 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest5)))
        (par[j]'hjl) := fun j hj hjl hjf =>
    ⟨liveExprIn_mono_on hLe05_k (heapClosed_reach H _) (hParLive j hj hjl hjf).2
       (hParLive j hj hjl hjf).1,
     heapReach_mono_roots (fun q hq => by simp only [Rkeep, Rrest5, rcSupp, bagAdd] at hq ⊢; omega)
       (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe05_k
         (fun _ hq => TwoZoneReach.root hq) (par[j]'hjl) (hParLive j hj hjl hjf).2)⟩
  refine v2Call1_mono (hPosSem hNd hParLen hIdxLen hFidsL hPosPre5 hParLive5 hIndNmR5 hIcR5
      hDomL5 hDomR5 hDomLc5 hDomTr (fun us hlen hok => ⟨.sort uF, (hDomAll us hlen hok).2⟩)
      hAllLam hParLu hLctx5 hCtxLen5)
    fun prc m6 ⟨te6, ng6, ta6, H6, ext6, td6, hPosPost6, hng6Ge, hPosOk⟩ => ?_
  obtain ⟨hta6L, hng6Le, hPres56, hPre6Raw⟩ := hPosPost6
  have hPre6 : v2IndTcPre st rt pool envRaw stRaw lh ln te6 H6 ext6 envData td6 lctxN
      (bagAdd (v2BagOfOptPtr cur) Rkeep) (Fext ng6 ta6) m6 := hBag5Eq.symm ▸ hPre6Raw
  have hLe56_all : LkHeapLeOn (HeapReach H5 (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr cur) Rkeep)))) H5 H6 :=
    hPres56.2.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rkeep, Rrest5, rcSupp, bagAdd] at hq ⊢; omega) hp
  have hLe06_all := LkHeapLeOn.trans hLe05_all (hLe56_all.anti fun p hp =>
    heapReach_mono_leOn_sub (heapClosed_reach H _) hLe05_all
      (fun _ hq => TwoZoneReach.root hq) p hp)
  have hLe06_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H6 :=
    hLe06_all.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
  have hAl6 : V2IndObsEnvTableAligned m6 envData lkenvTmp :=
    v2Obs_al_of_tcPre hPre5 hPre6 (hPres56.2.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rrest5, rcSupp, bagAdd] at hq ⊢; omega) hp) hAl5
  have hCs6 := lkTwoZoneCtor_monoOn hLe06_k.to_lkHeapMonoOn hCsR hCsCons
  have hCsR6 : HeapReach H6 (rcSupp Rkeep) cs :=
    heapReach_mono_leOn_sub (heapClosed_reach H _) hLe06_k (fun _ hq =>
      TwoZoneReach.root hq) cs hCsR
  have hSav6 : LiveLctxChainMemSafe H6 lctxNSav sh := by
    cases hSavLctx with
    | nil => exact .nil
    | cons hnin hc hEnt hRest =>
      exact liveLctxChainMemSafe_mono_on hLe06_k (heapClosed_reach H _)
        (TwoZoneReach.root (by
          simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
          simp only [bagSingle, ↓reduceIte]; omega)) (.cons hnin hc hEnt hRest)
  by_cases hprc0 : prc ≠ 0#32
  · rw [ite_eq_left hprc0]
    exact v2Obs_ctorAfterTele_err (sn := sn) (i := i) (lctxNSav := lctxNSav)
      (onNext := onNext) hDec hGet hprc0 hSav6 hPre6 hCs6 hCsR6
      (fun H' m' hle' hPre' => hOnErr prc ng6 te6 ta6 H' ext6 td6 m' hprc0 hta6L
        (LkHeapLeOn.trans hLe06_k (hle'.anti fun p hp =>
          heapReach_mono_leOn_sub (heapClosed_reach H _) hLe06_k
            (fun _ hq => TwoZoneReach.root hq) p hp)) hPre')
  · rw [ite_eq_right hprc0]
    have hPosDom : vd0.IsPosField fields.length domV := hPosOk (Classical.not_not.mp hprc0)
    have hCurL6 : LiveExprIn H6 cur (.forallE un domE bdE bi) :=
      liveExprIn_mono_on hLe56_all (heapClosed_reach H5 _)
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
          simp only [bagSingle, ↓reduceIte]; omega)) hCurL5
    have hLctx6Ok : lctxOkInd H6 lctxN lh Δ :=
      hLctxMono hLe06_all (heapClosed_reach H _) (TwoZoneReach.root (by
        have hne := (v2_pos_lctx_live_info hPre.2.2.2.2.2.2.2.1).1
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
        simp only [bagSingle, ↓reduceIte]; omega)) hLctx
    have hPfx6 : LiveNameIn H6 ngPfx pfxNm :=
      liveNameIn_mono_on hLe06_k (heapClosed_reach H _) (TwoZoneReach.root (by
        have hne := v2_pos_liveName_ne_zero hPfx
        simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
        simp only [bagSingle, ↓reduceIte]; omega)) hPfx
    exact v2Obs_ctorAfterPos_step (k := k) hCal hst192 (by omega) hGe hFieldLen
      hSortsLen hCurNe hCurL6 hCurLc hCtxEq hAllLam hLctx6Ok hParLu hDomTr hBdTr hFullTr
      huFWf hULeOrZ hUnivOk hPosDom hDomAll hCurTy hNoRecDom hNoRecF hFieldUniv hPfx6 hSav6
      hCs6 hCsR6 hPre6 hAl6
      (fun rc2 ng' H' m' hrc2 hle' hPre' => hOnErr rc2 ng' te6 ta6 H' ext6 td6 m' hrc2 hta6L
        (LkHeapLeOn.trans hLe06_k (hle'.anti fun p hp =>
          heapReach_mono_leOn_sub (heapClosed_reach H _) hLe06_k
            (fun _ hq => TwoZoneReach.root hq) p hp)) hPre')
      fun nxt lh' ln' ng' lctxN' H' fid m' hNxtNe hng'Bd hle' hNxtL hNxtLc hFLen' hSLen'
        hCtx' hLam' hLctx' hParLu' hSem' hPre' hAl' =>
        hNext nxt lh' ln' ng' te6 ta6 lctxN' H' ext6 td6 fid m' hNxtNe hta6L ⟨by omega, by omega⟩
          (LkHeapLeOn.trans hLe06_k (hle'.anti fun p hp =>
            heapReach_mono_leOn_sub (heapClosed_reach H _) hLe06_k
              (fun _ hq => TwoZoneReach.root hq) p hp))
          hNxtL hNxtLc hFLen' hSLen' hCtx' hLam' hLctx' hParLu' hSem' hPre' hAl'

/-! ## 2. Field Step (`i ≥ nparams`) & Telescope Loop Walk -/

private theorem v2Obs_ctorTele_field_onSort {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lh ln sh sn lparams nparams indName origTy ctors ic ngPfx ngCur
      nindices rl rn cur i cs c0P tlP domP ds : BitVec 64}
    {te2 isImp hasPrj hasLE : BitVec 32}
    {par ta seen lctxN lctxNSav : List (BitVec 64)} {H H3 : LkHeapMap} {ext2 : AllocMap}
    {envData : LkDecodeEnvData} {td2 : LkDecodeTcStateData} {rest : Bag}
    {lps : List LkName} {lkIt : LkInductiveType} {lkC : LkConstructor}
    {pfxNm : LkName} {uRes uFE : LkLevel}
    {params indices fields : List VExpr} {sorts : List VLevel} {resLvl uF : VLevel}
    {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {isRecB isImpredB isKB hasProjsB hasLEB : Bool}
    {parFids : List LkName} {Δ : VLCtx} {un : LkName} {domE bdE : LkExpr} {bi : LkBinderInfo}
    {domV bdV : VExpr}
    {invHInd : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOkInd : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {F : Mem 64 → Prop} {m3 : Mem 64} {Γc : Env}
    {onNext : BitVec 64 → BitVec 32 → Mem 64 → Prop} {k : Nat}
    (hCal : V2IndObsStage3Callees InBound budSub env oc lkenv rt pool lps lkIt params indices
      resLvl okInd okV isKB hasLEB invHInd lctxOkInd Γc)
    (hNd : lps.Nodup) (hst192 : st + 192#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParLen : nparams.toNat = params.length) (hIdxLen : nindices.toNat = indices.length)
    (hparL : par.length = 16) (htaL : ta.length = 32) (hFidsL : parFids.length = nparams.toNat)
    (hNgBud' : ngCur.toNat + 257 ≤ 0xFFFFFFFF) (hGe : nparams.toNat ≤ i.toNat)
    (h64Ok : (i - nparams).ult 64#64 = true)
    (hFieldLen : fields.length = i.toNat - nparams.toNat) (hSortsLen : sorts.length = fields.length)
    (hImpIff : (isImp ≠ 0#32) ↔ isImpredB = true)
    (hPrjIff : (hasPrj ≠ 0#32) ↔ hasProjsB = true)
    (hLEIff : (hasLE ≠ 0#32) ↔ hasLEB = true)
    (hImpZero : isImpredB = true → resLvl.IsZero)
    (hCurNe : cur ≠ 0#64) (hds0' : ds ≠ 0#64)
    (hCurLive' : LiveExprIn H cur (.forallE un domE bdE bi))
    (hCurR0 : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur)
      (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) cur)
    (hDomL : LiveExprIn H domP domE)
    (hDomR0 : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur)
      (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) domP)
    (hCurLc : lkExprLC (.forallE un domE bdE bi))
    (hCtxEq : Δ.toVCtx = fields.reverse ++ params.reverse)
    (hAllLam : ∀ entry ∈ Δ.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False)
    (hLctx : lctxOkInd H lctxN lh Δ) (hLctxH : LiveLctxChainMemSafe H lctxN lh)
    (hParLu : ∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
      Δ.lookupFVar (parFids[j]'hjf) = some (.bvar (fields.length + (nparams.toNat - 1 - j))))
    (hDomTr :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps Δ domE domV)
    (hBdTr :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps
        (Δ.pushLam none domV) bdE bdV)
    (hFullTr :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps .empty lkC.type
        (VExpr.foralls params (VExpr.foralls fields (.forallE domV bdV))))
    (hCurTy :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ us, us.length = lps.length → okInd us →
        let v := fun j => us.getD j 0
        V2IndObsCtorFieldsWFCastB InBound (addIndTypesBudget budSub vd0 okInd) vd0
          (vd0.addIndTypes env) oc v 0 params.reverse fields sorts ∧
        ∃ A, HasTypeCastB InBound (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env)
          oc lps.length v Δ.toVCtx (.forallE domV bdV) A)
    (hNoRecDom : isRecB = false →
      ∀ d, v2Obs_inForallDom (.forallE un domE bdE bi) d → v2Obs_lkExprHasOcc lkIt.name d = false)
    (hNoRecF : isRecB = false →
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ f ∈ fields, vd0.hasIndOcc f = false)
    (hFieldUniv : ∀ j < fields.length, isImpredB = false →
      (sorts.getD j .zero).LE resLvl ∨ (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero))
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indName)
    (hIc : LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) ic)
    (hRl : LiveLevelIn H rl uRes) (hResTr : lkLevelToVLevel lps uRes = some resLvl)
    (hRlR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) rl)
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hParLive : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
      LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (par[j]'hjl))
    (hSavLctx : LiveLctxChainMemSafe H lctxNSav sh)
    (hCsCons : LkTwoZoneCtor H LkPersistMap.empty cs 1 [c0P, tlP] [])
    (hCsR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest))) cs)
    (hLe03_all : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H H3)
    (hDsL3 : LiveExprIn H3 ds (.sort uFE))
    (huFTr : lkLevelToVLevel lps uFE = some uF) (huFWf : uF.WF lps.length)
    (hDomAll :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ us, us.length = lps.length → okInd us →
        let v := fun j => us.getD j 0
        InBound (uF.eval v) ∧
        HasTypeCastB InBound (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env)
          oc lps.length v Δ.toVCtx domV (.sort uF))
    (hPre3 : v2IndTcPre st rt pool envRaw stRaw lh ln te2 H3 ext2 envData td2 lctxN
      (bagAdd (v2BagOfOptPtr ds) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngCur nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m3)
    (hAl3 : V2IndObsEnvTableAligned m3 envData
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hOnErr : ∀ (rc2 : BitVec 32) (ng' : BitVec 64) (te' : BitVec 32) (ta' : List (BitVec 64))
      (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
      rc2 ≠ 0#32 → ta'.length = 32 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))) H H' →
      v2IndTcPre st rt pool envRaw stRaw sh sn te' H' ext' envData td' lctxNSav
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
      onNext tlP rc2 m')
    (hNext : ∀ (nxt lh' ln' ng' : BitVec 64) (te' : BitVec 32)
      (ta' lctxN' : List (BitVec 64)) (H' : LkHeapMap) (ext' : AllocMap)
      (td' : LkDecodeTcStateData) (fid : LkName) (uF : VLevel) (m' : Mem 64),
      let Δ' := Δ.pushLam (some fid) domV
      let nxtE := bdE.instantiatePure 0 [.fvar fid] false
      let fields' := fields ++ [domV]
      let sorts' := sorts ++ [uF]
      nxt ≠ 0#64 → ta'.length = 32 → ngCur.toNat ≤ ng'.toNat ∧ ng'.toNat ≤ ngCur.toNat + 257 →
      (i - nparams).ult 64#64 = true →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))) H H' →
      LiveExprIn H' nxt nxtE → lkExprLC nxtE →
      fields'.length = (i.toNat + 1) - nparams.toNat → sorts'.length = fields'.length →
      Δ'.toVCtx = fields'.reverse ++ params.reverse →
      (∀ entry ∈ Δ'.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False) →
      lctxOkInd H' lctxN' lh' Δ' →
      (∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
        Δ'.lookupFVar (parFids[j]'hjf) = some (.bvar (fields'.length + (nparams.toNat - 1 - j)))) →
      (let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
       let vd0 : VInductDecl :=
         { uvars := lps.length, params := params, types := [vIt0], level := resLvl
         , largeElim := hasLEB, isK := isKB }
       let envInd := vd0.addIndTypes env
       let budInd := addIndTypesBudget budSub vd0 okInd
       let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
       TrExprS envInd lkenvTmp lps Δ' nxtE bdV ∧
       TrExprS envInd lkenvTmp lps .empty lkC.type (VExpr.foralls params (VExpr.foralls fields'
         bdV)) ∧
       (isRecB = false → ∀ d, v2Obs_inForallDom nxtE d → v2Obs_lkExprHasOcc lkIt.name d = false) ∧
       (isRecB = false → ∀ f ∈ fields', vd0.hasIndOcc f = false) ∧
       (∀ j < fields'.length, isImpredB = false →
         (sorts'.getD j .zero).LE resLvl ∨ (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero)) ∧
       ∀ us, us.length = lps.length → okInd us →
         let v := fun j => us.getD j 0
         V2IndObsCtorFieldsWFCastB InBound budInd vd0 envInd oc v 0 params.reverse fields' sorts' ∧
         ∃ A, HasTypeCastB InBound budInd envInd oc lps.length v Δ'.toVCtx bdV A) →
      v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' envData td' lctxN'
        (bagAdd (v2BagOfOptPtr nxt) (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
      V2IndObsEnvTableAligned m' envData
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
      v2IndCtorTeleLoop Γc st rt
        (v2IndCtorAfterTele Γc st rt sh sn fun rc2 =>
          v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onNext tl rc2)
        k nxt (i + 1#64) m') :
    let Pafter := v2IndCtorAfterTele Γc st rt sh sn fun rc2 =>
      v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onNext tl rc2
    let Pnext := fun nxt => v2IndCtorTeleLoop Γc st rt Pafter k nxt (i + 1#64)
    v2IndCtorFieldUniv Γc st rt ds (v2IndCtorAfterUniv Γc st rt cur i domP ds Pafter Pnext)
      (fun rcE => Pafter cur i rcE) m3 := by
  have hCal' := hCal
  rcases hCal' with ⟨_, hS1Cal, _, _, _, _, _, _, _, hGeqSafe, hGeqTz, hNormZ, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _⟩
  rcases hS1Cal with ⟨hMono, hAll, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hGet,
    _, _, _, hDec, _, _, _, _, hLctxMono, _, _⟩
  have hConj : v2ObsEnvConj Γc := v2ObsEnvAll_to_conj hMono hAll
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let Fext (ngV : BitVec 64) (taV : List (BitVec 64)) :=
    v2IndPosExtraMem st pool nparams indName ic ngPfx ngV nindices par taV
      (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)
  have hLe03_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H3 :=
    hLe03_all.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
  have hRl3 : LiveLevelIn H3 rl uRes := liveLevelIn_mono_on hLe03_k (heapClosed_reach H _) hRlR hRl
  let R3noDs := bagAdd td2.bag (bagAdd envData.bag
    (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur) Rkeep)))
  have hInv3Ds : v2HeapInv H3 (bagAdd (v2BagOfOptPtr ds) R3noDs) := by
    have hEq : bagAdd (v2BagOfOptPtr ds) R3noDs = bagAdd td2.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ds)
          (bagAdd (v2BagOfOptPtr cur) Rkeep)))) := by
      funext q; simp only [R3noDs, bagAdd]; omega
    exact hEq ▸ hPre3.2.2.2.2.2.2.2.2.1
  let Ffu := td2.mem (H3, ext2) stRaw rt pool envRaw ⋆ envData.mem (H3, ext2) envRaw ⋆
    cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
    sfLocalCtxMem (st + 168#64) lh ln pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) ic ⋆
    sfNameGenMem (st + 192#64) ngPfx ngCur ⋆ cell64 (st + 216#64) nindices ⋆
    array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
    cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 128#64) rn ⋆ array64 (st + 1584#64) seen ⋆ F
  have hFuPre : (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext2 ⋆ cell64 (st + 8#64) pool ⋆
      cell64 (st + 112#64) rl ⋆ cell (t := i32) (st + 140#64) isImp ⋆
      cell (t := i32) (st + 148#64) hasPrj ⋆ cell (t := i32) (st + 156#64) hasLE ⋆ Ffu) m3 := by
    have hm := hPre3.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm
    dsimp only [Ffu]; fperm hm
  have hFuFr : LkExtFramed ext2 (cell64 (st + 8#64) pool ⋆ cell64 (st + 112#64) rl ⋆
      cell (t := i32) (st + 140#64) isImp ⋆ cell (t := i32) (st + 148#64) hasPrj ⋆
      cell (t := i32) (st + 156#64) hasLE ⋆ Ffu) := fun q c hq mx hmx =>
    hPre3.2.2.2.2.2.2.2.2.2.2.1 q c hq mx (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem
      dsimp only [Ffu] at hmx; fperm hmx)
  have hRlR3' : HeapReach H3 (rcSupp (bagAdd (v2BagOfOptPtr ds) R3noDs)) rl :=
    heapReach_mono_roots (fun q hq => by simp only [R3noDs, Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe03_k
        (fun _ hq => TwoZoneReach.root hq) rl hRlR)
  refine v2Obs_ctorFieldUniv_walk (R := R3noDs) (F := Ffu) hConj hGet hGeqSafe hGeqTz
    hNormZ hDec hNd hImpIff hPrjIff hLEIff hResTr huFTr hInv3Ds hRl3 hRlR3'
    hDsL3 hFuFr hFuPre
    (fun H4 m4 hLe34 hInv4 hm4 hUnivOk => ?_)
    fun rcE H4 m4 hrcNe hLe34 hInv4 hm4 => ?_
  · have hInv4' : v2HeapInv H4 (bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ds) (bagAdd (v2BagOfOptPtr cur) Rkeep))))) := by
      have hEq : bagAdd (v2BagOfOptPtr ds) R3noDs = bagAdd td2.bag (bagAdd envData.bag
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ds)
            (bagAdd (v2BagOfOptPtr cur) Rkeep)))) := by
        funext q; simp only [R3noDs, bagAdd]; omega
      exact hEq ▸ hInv4
    have hLe34' : LkHeapLeOn (HeapReach H3 (rcSupp (bagAdd td2.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ds)
          (bagAdd (v2BagOfOptPtr cur) Rkeep))))))) H3 H4 :=
      hLe34.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [R3noDs, rcSupp, bagAdd] at hq ⊢; omega) hp
    have hPre4 := v2_cc_tcPre_of_heapStep hPre3 hLe34' hInv4' (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem
      dsimp only [Ffu] at hm4; fperm hm4)
    have hAl4 := v2Obs_al_of_tcPre hPre3 hPre4 (hLe34'.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hAl3
    have hLe04_all := LkHeapLeOn.trans hLe03_all
      (hLe34'.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe03_all
          (fun _ hq => TwoZoneReach.root hq) p hp))
    have hLe04_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H4 :=
      hLe04_all.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
    have hULeOrZ : uF.LE resLvl ∨ resLvl.IsZero := by
      cases himpb : isImpredB
      · rcases hUnivOk himpb with hle | ⟨_, _, hz⟩
        · exact Or.inl hle
        · exact Or.inr hz
      · exact Or.inr (hImpZero himpb)
    have hSav4 : LiveLctxChainMemSafe H4 lctxNSav sh := v2Obs_savLctx_mono hLe04_k hSavLctx
    exact v2Obs_ctorAfterUniv_step (k := k) hCal hNd hst192 hnpLe hniLe hParLen hIdxLen hparL
      htaL hFidsL
      hNgBud' hGe hFieldLen hSortsLen hCurNe hds0'
      (liveExprIn_mono_on hLe04_all (heapClosed_reach H _) hCurR0 hCurLive')
      (liveExprIn_mono_on hLe04_all (heapClosed_reach H _) hDomR0 hDomL)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe04_all
        (fun _ hq => TwoZoneReach.root hq) domP hDomR0)
      hCurLc hCtxEq hAllLam
      (hLctxMono hLe04_all (heapClosed_reach H _) (TwoZoneReach.root (by
        have hne := (v2_pos_lctx_live_info hLctxH).1
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
        simp only [bagSingle, ↓reduceIte]; omega)) hLctx)
      hParLu hDomTr hBdTr hFullTr huFWf hULeOrZ hUnivOk hDomAll hCurTy hNoRecDom hNoRecF
      hFieldUniv
      (liveNameIn_mono_on hLe04_k (heapClosed_reach H _) hIndNmR hIndNm)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe04_k
        (fun _ hq => TwoZoneReach.root hq) indName hIndNmR)
      (liveExprIn_mono_on hLe04_k (heapClosed_reach H _) hIcR hIc)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe04_k
        (fun _ hq => TwoZoneReach.root hq) ic hIcR)
      (liveNameIn_mono_on hLe04_k (heapClosed_reach H _) (TwoZoneReach.root (by
        have hne := v2_pos_liveName_ne_zero hPfx
        simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
        simp only [bagSingle, ↓reduceIte]; omega)) hPfx)
      (fun j hj hjl hjf =>
        ⟨liveExprIn_mono_on hLe04_k (heapClosed_reach H _) (hParLive j hj hjl hjf).2
           (hParLive j hj hjl hjf).1,
         heapReach_mono_leOn_sub (heapClosed_reach H _) hLe04_k
           (fun _ hq => TwoZoneReach.root hq) (par[j]'hjl) (hParLive j hj hjl hjf).2⟩)
      hSav4
      (lkTwoZoneCtor_monoOn hLe04_k.to_lkHeapMonoOn hCsR hCsCons)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe04_k
        (fun _ hq => TwoZoneReach.root hq) cs hCsR)
      hPre4 hAl4
      (fun rc2 ng' te' ta' H' ext' td' m' hrc2 hta'L hle' hPre' =>
        hOnErr rc2 ng' te' ta' H' ext' td' m' hrc2 hta'L
          (LkHeapLeOn.trans hLe04_k (hle'.anti fun p hp =>
            heapReach_mono_leOn_sub (heapClosed_reach H _) hLe04_k
              (fun _ hq => TwoZoneReach.root hq) p hp)) hPre')
      fun nxt lh' ln' ng' te' ta' lctxN' H' ext' td' fid m'
        hNxtNe hta'L hng'Le hLe4' hNxtL hNxtLc hFLen' hSLen' hCtx' hLam' hLctx' hParLu'
        hSem' hPre' hAl' =>
        hNext nxt lh' ln' ng' te' ta' lctxN' H' ext' td' fid uF m' hNxtNe hta'L hng'Le h64Ok
          (LkHeapLeOn.trans hLe04_k (hLe4'.anti fun p hp =>
            heapReach_mono_leOn_sub (heapClosed_reach H _) hLe04_k
              (fun _ hq => TwoZoneReach.root hq) p hp))
          hNxtL hNxtLc hFLen' hSLen' hCtx' hLam' hLctx' hParLu' hSem' hPre' hAl'
  · have hPre4 : v2IndTcPre st rt pool envRaw stRaw lh ln te2 H4 ext2 envData td2 lctxN
        (bagAdd (v2BagOfOptPtr cur) Rkeep) (Fext ngCur ta) m4 :=
      v2_cc_tcPre_of_baseStep (restBase := bagAdd (v2BagOfOptPtr cur) Rkeep) hPre3 hLe34
        hInv4 (by
          unfold v2IndTcSliceMem v2IndTcOuterMem; dsimp only [Fext]
          unfold v2IndPosExtraMem v2CcExtraMem; dsimp only [Ffu] at hm4; fperm hm4)
    have hLe04_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H4 :=
      LkHeapLeOn.trans hLe03_k (hLe34.anti fun p hp =>
        heapReach_mono_roots (fun q hq =>
          by simp only [R3noDs, Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe03_k
            (fun _ hq => TwoZoneReach.root hq) p hp))
    have hSav4 : LiveLctxChainMemSafe H4 lctxNSav sh := v2Obs_savLctx_mono hLe04_k hSavLctx
    have hCs4 := lkTwoZoneCtor_monoOn hLe04_k.to_lkHeapMonoOn hCsR hCsCons
    have hCsR4 : HeapReach H4 (rcSupp Rkeep) cs :=
      heapReach_mono_leOn_sub (heapClosed_reach H _) hLe04_k
        (fun _ hq => TwoZoneReach.root hq) cs hCsR
    exact v2Obs_ctorAfterTele_err (sn := sn) (i := i) (lctxNSav := lctxNSav)
      (onNext := onNext) hDec hGet hrcNe hSav4 hPre4 hCs4 hCsR4
      (fun H' m' hle' hPre' => hOnErr rcE ngCur te2 ta H' ext2 td2 m' hrcNe htaL
        (LkHeapLeOn.trans hLe04_k (hle'.anti fun p hp =>
          heapReach_mono_leOn_sub (heapClosed_reach H _) hLe04_k
            (fun _ hq => TwoZoneReach.root hq) p hp)) hPre')

private theorem v2Obs_ctorTele_field_step {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lh ln sh sn lparams nparams indName origTy ctors ic ngPfx ngCur
      nindices rl rn cur i cs c0P tlP : BitVec 64}
    {te isImp hasPrj hasLE : BitVec 32}
    {par ta seen lctxN lctxNSav : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {rest : Bag}
    {lps : List LkName} {lkIt : LkInductiveType} {lkC : LkConstructor}
    {pfxNm : LkName} {uRes : LkLevel}
    {params indices fields : List VExpr} {sorts : List VLevel} {resLvl : VLevel}
    {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {isRecB isImpredB isKB hasProjsB hasLEB : Bool}
    {parFids : List LkName} {Δ : VLCtx} {un : LkName} {domE bdE : LkExpr} {bi : LkBinderInfo}
    {domV bdV : VExpr}
    {invHInd : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOkInd : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {F : Mem 64 → Prop} {m : Mem 64} {Γc : Env}
    {onNext : BitVec 64 → BitVec 32 → Mem 64 → Prop} {k : Nat}
    (hCal : V2IndObsStage3Callees InBound budSub env oc lkenv rt pool lps lkIt params indices
      resLvl okInd okV isKB hasLEB invHInd lctxOkInd Γc)
    (hNd : lps.Nodup)
    (hst192 : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParLen : nparams.toNat = params.length) (hIdxLen : nindices.toNat = indices.length)
    (hparL : par.length = 16) (htaL : ta.length = 32) (hFidsL : parFids.length = nparams.toNat)
    (hNgBud : (i - nparams).ult 64#64 = true → ngCur.toNat + 257 ≤ 0xFFFFFFFF)
    (hNotUlt : ¬ (i.ult nparams = true))
    (hFieldLen : fields.length = i.toNat - nparams.toNat) (hSortsLen : sorts.length = fields.length)
    (hImpIff : (isImp ≠ 0#32) ↔ isImpredB = true)
    (hPrjIff : (hasPrj ≠ 0#32) ↔ hasProjsB = true)
    (hLEIff : (hasLE ≠ 0#32) ↔ hasLEB = true)
    (hImpZero : isImpredB = true → resLvl.IsZero)
    (hCurNe : cur ≠ 0#64) (hCurLive : LiveExprIn H cur (.forallE un domE bdE bi))
    (hCurLc : lkExprLC (.forallE un domE bdE bi))
    (hCtxEq : Δ.toVCtx = fields.reverse ++ params.reverse)
    (hAllLam : ∀ entry ∈ Δ.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False)
    (hLctx : lctxOkInd H lctxN lh Δ)
    (hParLu : ∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
      Δ.lookupFVar (parFids[j]'hjf) = some (.bvar (fields.length + (nparams.toNat - 1 - j))))
    (hCurTr :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps Δ
        (.forallE un domE bdE bi) (.forallE domV bdV))
    (hCurTy :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ us, us.length = lps.length → okInd us →
        let v := fun j => us.getD j 0
        LkExprLevelsBound InBound (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env) lps v
          (.forallE un domE bdE bi) ∧
        V2IndObsCtorFieldsWFCastB InBound (addIndTypesBudget budSub vd0 okInd) vd0
          (vd0.addIndTypes env) oc v 0 params.reverse fields sorts ∧
        ∃ A, HasTypeCastB InBound (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env)
          oc lps.length v Δ.toVCtx (.forallE domV bdV) A)
    (hNoRecDom : isRecB = false →
      ∀ d, v2Obs_inForallDom (.forallE un domE bdE bi) d → v2Obs_lkExprHasOcc lkIt.name d = false)
    (hNoRecF : isRecB = false →
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ f ∈ fields, vd0.hasIndOcc f = false)
    (hFieldUniv : ∀ j < fields.length, isImpredB = false →
      (sorts.getD j .zero).LE resLvl ∨ (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero))
    (hFullTr :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps .empty lkC.type
        (VExpr.foralls params (VExpr.foralls fields (.forallE domV bdV))))
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indName)
    (hIc : LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) ic)
    (hRl : LiveLevelIn H rl uRes) (hResTr : lkLevelToVLevel lps uRes = some resLvl)
    (hRlR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) rl)
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hParLive : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
      LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (par[j]'hjl))
    (hSavLctx : LiveLctxChainMemSafe H lctxNSav sh)
    (hCsCons : LkTwoZoneCtor H LkPersistMap.empty cs 1 [c0P, tlP] [])
    (hCsR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest))) cs)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngCur nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m)
    (hAl : V2IndObsEnvTableAligned m envData
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hOnErr : ∀ (rc2 : BitVec 32) (ng' : BitVec 64) (te' : BitVec 32) (ta' : List (BitVec 64))
      (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
      rc2 ≠ 0#32 → ta'.length = 32 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))) H H' →
      v2IndTcPre st rt pool envRaw stRaw sh sn te' H' ext' envData td' lctxNSav
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
      onNext tlP rc2 m')
    (hNext : ∀ (nxt lh' ln' ng' : BitVec 64) (te' : BitVec 32)
      (ta' lctxN' : List (BitVec 64)) (H' : LkHeapMap) (ext' : AllocMap)
      (td' : LkDecodeTcStateData) (fid : LkName) (uF : VLevel) (m' : Mem 64),
      let Δ' := Δ.pushLam (some fid) domV
      let nxtE := bdE.instantiatePure 0 [.fvar fid] false
      let fields' := fields ++ [domV]
      let sorts' := sorts ++ [uF]
      nxt ≠ 0#64 → ta'.length = 32 → ngCur.toNat ≤ ng'.toNat ∧ ng'.toNat ≤ ngCur.toNat + 257 →
      (i - nparams).ult 64#64 = true →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))) H H' →
      LiveExprIn H' nxt nxtE → lkExprLC nxtE →
      fields'.length = (i.toNat + 1) - nparams.toNat → sorts'.length = fields'.length →
      Δ'.toVCtx = fields'.reverse ++ params.reverse →
      (∀ entry ∈ Δ'.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False) →
      lctxOkInd H' lctxN' lh' Δ' →
      (∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
        Δ'.lookupFVar (parFids[j]'hjf) = some (.bvar (fields'.length + (nparams.toNat - 1 - j)))) →
      (let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
       let vd0 : VInductDecl :=
         { uvars := lps.length, params := params, types := [vIt0], level := resLvl
         , largeElim := hasLEB, isK := isKB }
       let envInd := vd0.addIndTypes env
       let budInd := addIndTypesBudget budSub vd0 okInd
       let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
       TrExprS envInd lkenvTmp lps Δ' nxtE bdV ∧
       TrExprS envInd lkenvTmp lps .empty lkC.type (VExpr.foralls params (VExpr.foralls fields'
         bdV)) ∧
       (isRecB = false → ∀ d, v2Obs_inForallDom nxtE d → v2Obs_lkExprHasOcc lkIt.name d = false) ∧
       (isRecB = false → ∀ f ∈ fields', vd0.hasIndOcc f = false) ∧
       (∀ j < fields'.length, isImpredB = false →
         (sorts'.getD j .zero).LE resLvl ∨ (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero)) ∧
       ∀ us, us.length = lps.length → okInd us →
         let v := fun j => us.getD j 0
         V2IndObsCtorFieldsWFCastB InBound budInd vd0 envInd oc v 0 params.reverse fields' sorts' ∧
         ∃ A, HasTypeCastB InBound budInd envInd oc lps.length v Δ'.toVCtx bdV A) →
      v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' envData td' lctxN'
        (bagAdd (v2BagOfOptPtr nxt) (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
      V2IndObsEnvTableAligned m' envData
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
      v2IndCtorTeleLoop Γc st rt
        (v2IndCtorAfterTele Γc st rt sh sn fun rc2 =>
          v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onNext tl rc2)
        k nxt (i + 1#64) m') :
    let Pafter := v2IndCtorAfterTele Γc st rt sh sn fun rc2 =>
      v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onNext tl rc2
    v2IndCtorTeleStep Γc st rt cur i Pafter
      (fun nxt => v2IndCtorTeleLoop Γc st rt Pafter k nxt (i + 1#64)) m := by
  have hCal' := hCal
  rcases hCal' with ⟨_, hS1Cal, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hS1Cal' := hS1Cal
  have hTcFam := hS1Cal'.2.2.1
  rcases hS1Cal' with ⟨hMono, hAll, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hGet,
    _, _, _, hDec, _, _, _, _, hLctxMono, _, ⟨_, hS3Inf, hS3Es⟩⟩
  have hConj : v2ObsEnvConj Γc := v2ObsEnvAll_to_conj hMono hAll
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let Fext (ngV : BitVec 64) (taV : List (BitVec 64)) :=
    v2IndPosExtraMem st pool nparams indName ic ngPfx ngV nindices par taV
      (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let envInd := vd0.addIndTypes env
  let budInd := addIndTypesBudget budSub vd0 okInd
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  have hGe : nparams.toNat ≤ i.toNat := by
    have hf : i.ult nparams = false := Bool.eq_false_iff.mpr hNotUlt
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hf; exact hf
  have hLh : LkLiveHeapInv rt H m :=
    lkTwoZoneExt_to_liveHeapInv (by have hm := hPre.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  rcases hCurLive with ⟨nmP, domP, bdP, hcPi, hNmL, hDomL, hBdL⟩
  have hCurLive' : LiveExprIn H cur (.forallE un domE bdE bi) :=
    ⟨nmP, domP, bdP, hcPi, hNmL, hDomL, hBdL⟩
  have ⟨hedDom, _, _, hGetDom⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi (k := 1) (by simp) (by simp)
  have hCurR0 : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr cur) Rkeep))) cur := TwoZoneReach.root (by
    simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
    simp only [bagSingle, ↓reduceIte]; omega)
  have hDomR0 : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr cur) Rkeep))) domP := TwoZoneReach.step hCurR0 hedDom
  have hDomR : HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr cur) Rkeep)))) domP :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hDomR0
  have hDomTr : TrExprS envInd lkenvTmp lps Δ domE domV := by
    cases hCurTr with | forallE hd _ => exact hd
  have hBdTr : TrExprS envInd lkenvTmp lps (Δ.pushLam none domV) bdE bdV := by
    cases hCurTr with | forallE _ hb => exact hb
  unfold v2IndCtorTeleStep
  refine v2Obs_call1_of_has hGet (hGetDom (by decide) m hLh _ _ ?_)
  refine ⟨nparams, _, by
      have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm, ?_⟩
  dsimp only; rw [ite_eq_right hNotUlt]
  refine ⟨nparams, _, by
      have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm, ?_⟩
  dsimp only
  by_cases hLt64 : ¬ ((i - nparams).ult 64#64 = true)
  · rw [ite_eq_left hLt64]
    exact v2Obs_ctorAfterTele_err (sn := sn) (i := i) (lctxNSav := lctxNSav)
      (onNext := onNext) hDec hGet (by decide : (13#32 : BitVec 32) ≠ 0#32)
      hSavLctx hPre hCsCons hCsR
      (fun H' m' hle' hPre' => hOnErr 13#32 ngCur te ta H' ext td m' (by decide) htaL hle' hPre')
  · rw [ite_eq_right hLt64]
    have h64Ok : (i - nparams).ult 64#64 = true := Classical.not_not.mp hLt64
    have hNgBud' : ngCur.toNat + 257 ≤ 0xFFFFFFFF := hNgBud h64Ok
    have hDomLc : lkExprLC domE := by
      simp [lkExprLC, LkExpr.structLooseBVarRange] at hCurLc ⊢; omega
    have hDomInfPre : ∀ us, us.length = lps.length → okInd us →
        TcInferPreCastB InBound budInd envInd oc lkenvTmp lps (fun j => us.getD j 0) Δ true domE :=
      fun us hlen hok =>
        ⟨fun h => Bool.noConfusion h, fun _ =>
          ⟨by obtain ⟨_, _, A, hPi⟩ := hCurTy us hlen hok
              obtain ⟨uA, _, hDomS⟩ := (v2Obs_teleWFCastB_pi_step (hTcFam.2.2 us hlen hok).1 hPi).1
              exact ⟨domV, .sort uA, hDomTr, hDomS⟩,
           fun _ _ hst huL => lkExprLevelsBound_stripMData (hCurTy us hlen hok).1.1 hst huL⟩⟩
    refine v2Call1_mono (hS3Inf hPre hAl hLctx hDomL hDomR
        hDomLc hDomTr hDomInfPre) fun dty m1 ⟨te1, H1, ext1, td1, hPost1, hdty0, hdtyNe⟩ => ?_
    have hLe01_all : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr cur) Rkeep)))) H H1 :=
      hPost1.1.2.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
    have hLe01_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H1 :=
      hLe01_all.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
    have hPre1 := v2Obs_tcPost_to_tcPre hPre.1 hPre.2.1 hPre.2.2.1 hPost1
    have hAl1 := v2Obs_al_of_tcPre hPre hPre1 (hPost1.1.2.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hAl
    have hSav1 : LiveLctxChainMemSafe H1 lctxNSav sh := v2Obs_savLctx_mono hLe01_k hSavLctx
    have hCs1 := lkTwoZoneCtor_monoOn hLe01_k.to_lkHeapMonoOn hCsR hCsCons
    have hCsR1 : HeapReach H1 (rcSupp Rkeep) cs :=
      heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01_k (fun _ hq =>
        TwoZoneReach.root hq) cs hCsR
    by_cases hd0 : dty = 0#64
    · rw [ite_eq_left hd0]
      have hPre1' : v2IndTcPre st rt pool envRaw stRaw lh ln te1 H1 ext1 envData td1 lctxN
          (bagAdd (v2BagOfOptPtr cur) Rkeep) (Fext ngCur ta) m1 := by
        have hBag : bagAdd (v2BagOfOptPtr dty) (bagAdd (v2BagOfOptPtr cur) Rkeep) =
            bagAdd (v2BagOfOptPtr cur) Rkeep := by
          funext q; simp only [hd0, v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega
        exact hBag ▸ hPre1
      refine ⟨te1, _, by
          have hm := hPre1'.2.2.2.2.2.2.2.2.2.2.2
          unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm,
        v2Obs_ctorAfterTele_err (sn := sn) (i := i) (lctxNSav := lctxNSav)
          (onNext := onNext) hDec hGet (hdty0 hd0) hSav1 hPre1' hCs1 hCsR1
          (fun H' m' hle' hPre' => hOnErr te1 ngCur te1 ta H' ext1 td1 m' (hdty0 hd0) htaL
            (LkHeapLeOn.trans hLe01_k (hle'.anti fun p hp =>
              heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01_k
                (fun _ hq => TwoZoneReach.root hq) p hp)) hPre')⟩
    · rw [ite_eq_right hd0]
      obtain ⟨_, dtyE, dtyV, hdtyL, hdtyLc, hdtyTr, hdtyTy⟩ := hdtyNe hd0
      have hLctx1 : lctxOkInd H1 lctxN lh Δ :=
        hLctxMono hPost1.1.2 (heapClosed_reach H _) (TwoZoneReach.root (by
          have hne := (v2_pos_lctx_live_info hPre.2.2.2.2.2.2.2.1).1
          simp only [bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
          simp only [bagSingle, ↓reduceIte]; omega)) hLctx
      have hdtyR : HeapReach H1 (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr dty) (bagAdd (v2BagOfOptPtr cur) Rkeep))))) dty :=
        TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hd0]
          simp only [bagSingle, ↓reduceIte]; omega)
      refine v2Call1_mono (hS3Es hPre1 hAl1 hLctx1 hdtyL hdtyR
          hdtyLc hdtyTr hdtyTy) fun ds m2 ⟨te2, H2, ext2, td2, hPost2, hds0, hdsNe⟩ => ?_
      have hLe12_all : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr cur) Rkeep)))) H1 H2 :=
        hPost2.1.2.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
      have hPre2 := v2Obs_tcPost_to_tcPre hPre1.1 hPre1.2.1 hPre1.2.2.1 hPost2
      have hAl2 := v2Obs_al_of_tcPre hPre1 hPre2 (hPost2.1.2.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hAl1
      have hPre2Sw : v2IndTcPre st rt pool envRaw stRaw lh ln te2 H2 ext2 envData td2 lctxN
          (bagAdd (v2BagOfOptPtr dty) (bagAdd (v2BagOfOptPtr ds)
            (bagAdd (v2BagOfOptPtr cur) Rkeep))) (Fext ngCur ta) m2 := by
        have hBag : bagAdd (v2BagOfOptPtr ds) (bagAdd (v2BagOfOptPtr dty)
            (bagAdd (v2BagOfOptPtr cur) Rkeep)) =
            bagAdd (v2BagOfOptPtr dty) (bagAdd (v2BagOfOptPtr ds)
              (bagAdd (v2BagOfOptPtr cur) Rkeep)) := by
          funext q; simp only [bagAdd]; omega
        exact hBag ▸ hPre2
      refine ⟨_, v2_pos_dec_extra_step hDec hd0 hPre2Sw fun _ H3 m3 hLe23 hPre3 => ?_,
        fun _ _ h => h⟩
      have hLe03_all : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr cur) Rkeep)))) H H3 := by
        have h02 := LkHeapLeOn.trans hLe01_all (hLe12_all.anti fun p hp =>
          heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01_all
            (fun _ hq => TwoZoneReach.root hq) p hp)
        have h23 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr cur) Rkeep)))) H2 H3 :=
          hLe23.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
        exact LkHeapLeOn.trans h02 (h23.anti fun p hp =>
          heapReach_mono_leOn_sub (heapClosed_reach H _) h02
            (fun _ hq => TwoZoneReach.root hq) p hp)
      have hLe03_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H3 :=
        hLe03_all.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
      have hAl3 := v2Obs_al_of_tcPre hPre2Sw hPre3 (hLe23.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hAl2
      have hSav3 : LiveLctxChainMemSafe H3 lctxNSav sh := v2Obs_savLctx_mono hLe03_k hSavLctx
      have hCs3 := lkTwoZoneCtor_monoOn hLe03_k.to_lkHeapMonoOn hCsR hCsCons
      have hCsR3 : HeapReach H3 (rcSupp Rkeep) cs :=
        heapReach_mono_leOn_sub (heapClosed_reach H _) hLe03_k (fun _ hq =>
          TwoZoneReach.root hq) cs hCsR
      by_cases hds0' : ds = 0#64
      · rw [ite_eq_left hds0']
        have hPre3' : v2IndTcPre st rt pool envRaw stRaw lh ln te2 H3 ext2 envData td2 lctxN
            (bagAdd (v2BagOfOptPtr cur) Rkeep) (Fext ngCur ta) m3 := by
          have hBag : bagAdd (v2BagOfOptPtr ds) (bagAdd (v2BagOfOptPtr cur) Rkeep) =
              bagAdd (v2BagOfOptPtr cur) Rkeep := by
            funext q; simp only [hds0', v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega
          exact hBag ▸ hPre3
        refine ⟨te2, _, by
            have hm := hPre3'.2.2.2.2.2.2.2.2.2.2.2
            unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm,
          v2Obs_ctorAfterTele_err (sn := sn) (i := i) (lctxNSav := lctxNSav)
            (onNext := onNext) hDec hGet (hds0 hds0') hSav3 hPre3' hCs3 hCsR3
            (fun H' m' hle' hPre' => hOnErr te2 ngCur te2 ta H' ext2 td2 m' (hds0 hds0') htaL
              (LkHeapLeOn.trans hLe03_k (hle'.anti fun p hp =>
                heapReach_mono_leOn_sub (heapClosed_reach H _) hLe03_k
                  (fun _ hq => TwoZoneReach.root hq) p hp)) hPre')⟩
      · rw [ite_eq_right hds0']
        obtain ⟨_, uFE, uF, hDsL2, huFTr, huFWf, hDomAll⟩ := hdsNe hds0'
        have hDsL3 : LiveExprIn H3 ds (.sort uFE) :=
          liveExprIn_mono_on hLe23 (heapClosed_reach H2 _)
            (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hds0']
              simp only [bagSingle, ↓reduceIte]; omega)) hDsL2
        exact v2Obs_ctorTele_field_onSort (k := k) hCal hNd hst192 hnpLe hniLe hParLen hIdxLen
          hparL htaL
          hFidsL hNgBud' hGe h64Ok hFieldLen hSortsLen hImpIff hPrjIff hLEIff hImpZero hCurNe hds0'
          hCurLive' hCurR0 hDomL hDomR0 hCurLc hCtxEq hAllLam hLctx hPre.2.2.2.2.2.2.2.1 hParLu
          hDomTr hBdTr hFullTr (fun us hlen hok => (hCurTy us hlen hok).2) hNoRecDom hNoRecF
          hFieldUniv hIndNm hIndNmR hIc hIcR hRl
          hResTr hRlR hPfx hParLive hSavLctx hCsCons hCsR hLe03_all hDsL3 huFTr huFWf hDomAll
          hPre3 hAl3 hOnErr hNext

private theorem v2Obs_parDom_mono {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {params : List VExpr} {parFids : List LkName} {H H' : LkHeapMap}
    {lctxNSav : List (BitVec 64)} {sh : BitVec 64} {R : BitVec 64 → Prop}
    (hLe : LkHeapLeOn (HeapReach H R) H H') (hSav : LiveLctxChainMemSafe H lctxNSav sh)
    (hShR : sh ≠ 1#64 → HeapReach H R sh)
    (h : ∃ parDomEs : List LkExpr, parDomEs.length = params.length ∧
      ∀ k (hk : k < params.length) (hkf : k < parFids.length) (hkd : k < parDomEs.length),
        v2ObsLctxFvarTy H lctxNSav (parFids[k]'hkf) (parDomEs[k]'hkd) ∧
        TrExprS env lkenv lps
          ⟨((parFids.take k).zip (params.take k)).reverse.map (fun p => (some p.1, .vlam p.2))⟩
          (parDomEs[k]'hkd) (params[k]'hk)) :
    ∃ parDomEs : List LkExpr, parDomEs.length = params.length ∧
      ∀ k (hk : k < params.length) (hkf : k < parFids.length) (hkd : k < parDomEs.length),
        v2ObsLctxFvarTy H' lctxNSav (parFids[k]'hkf) (parDomEs[k]'hkd) ∧
        TrExprS env lkenv lps
          ⟨((parFids.take k).zip (params.take k)).reverse.map (fun p => (some p.1, .vlam p.2))⟩
          (parDomEs[k]'hkd) (params[k]'hk) := by
  obtain ⟨pds, hpdsL, hpd⟩ := h
  exact ⟨pds, hpdsL, fun j hj hjf hjd =>
    ⟨v2ObsLctxFvarTy_mono hLe hSav hShR (hpd j hj hjf hjd).1, (hpd j hj hjf hjd).2⟩⟩

private theorem v2Obs_parEntries_split {xs : List LkName} {ys : List VExpr} :
    ∀ {n : Nat} (hnx : n ≤ xs.length) (hny : n ≤ ys.length)
      {pfx : List (Option LkName × VLocalDecl)} {fid : LkName} {A : VExpr}
      {tl : List (Option LkName × VLocalDecl)},
      ((xs.take n).zip (ys.take n)).reverse.map (fun p => (some p.1, VLocalDecl.vlam p.2)) =
        pfx ++ (some fid, .vlam A) :: tl →
      ∃ (k : Nat) (hk : k < n),
        fid = xs[k]'(by omega) ∧ A = ys[k]'(by omega) ∧
        tl = ((xs.take k).zip (ys.take k)).reverse.map (fun p => (some p.1, .vlam p.2))
  | 0, _, _, pfx, _, _, _, h => by cases pfx <;> cases h
  | n + 1, hnx, hny, pfx, fid, A, tl, h => by
    have hEq : ((xs.take (n + 1)).zip (ys.take (n + 1))).reverse.map
        (fun p => (some p.1, VLocalDecl.vlam p.2)) =
        (some (xs[n]'(by omega)), .vlam (ys[n]'(by omega))) ::
          ((xs.take n).zip (ys.take n)).reverse.map (fun p => (some p.1, .vlam p.2)) := by
      rw [List.take_succ_eq_append_getElem (by omega), List.take_succ_eq_append_getElem (by omega),
        List.zip_append (by simp [List.length_take]; omega), List.reverse_append]; simp
    rw [hEq] at h
    cases pfx with
    | nil =>
      injection h with hHd hTl; injection hHd with hF hD
      exact ⟨n, Nat.lt_succ_self n, (Option.some.inj hF).symm, (VLocalDecl.vlam.inj hD).symm,
        hTl.symm⟩
    | cons _ pfx' =>
      injection h with _ hTl
      obtain ⟨k, hk, h1, h2, h3⟩ := v2Obs_parEntries_split (by omega) (by omega) hTl
      exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2, h3⟩

private theorem v2Obs_ctorTeleLoop_walk {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st envRaw stRaw sh sn lparams nparams indName origTy ctors ic ngPfx nindices rl rn
      cs c0P tlP : BitVec 64} {isImp hasPrj hasLE : BitVec 32}
    {par seen lctxNSav : List (BitVec 64)} {envData : LkDecodeEnvData} {rest : Bag}
    {lps parFids : List LkName} {lkIt : LkInductiveType} {lkC : LkConstructor} {pfxNm : LkName}
    {uRes : LkLevel} {resLvl : VLevel} {params indices : List VExpr} {restV : VExpr}
    {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {isRecB isImpredB isKB hasProjsB hasLEB : Bool}
    {invHInd : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOkInd : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {F : Mem 64 → Prop} {Γc : Env} {onNext : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hCal : V2IndObsStage3Callees InBound budSub env oc lkenv rt pool lps lkIt params indices
      resLvl okInd okV isKB hasLEB invHInd lctxOkInd Γc)
    (hNd : lps.Nodup) (hst192 : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16)
    (hniLe : nindices.toNat ≤ 16) (hParLen : nparams.toNat = params.length)
    (hIdxLen : nindices.toNat = indices.length) (hparL : par.length = 16)
    (hFidsL : parFids.length = nparams.toNat) (hParNd : parFids.Nodup)
    (hImpIff : (isImp ≠ 0#32) ↔ isImpredB = true)
    (hPrjIff : (hasPrj ≠ 0#32) ↔ hasProjsB = true) (hLEIff : (hasLE ≠ 0#32) ↔ hasLEB = true)
    (hImpZero : isImpredB = true → resLvl.IsZero)
    (hIsKArity : isKB = true → v2ForallArity lkC.type ≤ nparams.toNat)
    (hResTr : lkLevelToVLevel lps uRes = some resLvl) :
    ∀ (k : Nat) (cur i lh ln ngCur : BitVec 64) (te : BitVec 32) (ta lctxN : List (BitVec 64))
      (H : LkHeapMap) (ext : AllocMap) (td : LkDecodeTcStateData) (Δ : VLCtx) (curE : LkExpr)
      (curV : VExpr) (fields : List VExpr) (sorts : List VLevel) (m : Mem 64),
      let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
      v2ForallArity curE ≤ k → i.toNat + v2ForallArity curE = v2ForallArity lkC.type →
      i.toNat ≤ nparams.toNat + 64 → ta.length = 32 →
      ngCur.toNat + (64 - (i.toNat - nparams.toNat)) * 257 ≤ 0xFFFFFFFF →
      cur ≠ 0#64 → LiveExprIn H cur curE → lkExprLC curE → sorts.length = fields.length →
      (∀ entry ∈ Δ.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False) →
      (i.toNat < nparams.toNat →
        lh = sh ∧ ln = sn ∧ lctxN = lctxNSav ∧ fields = [] ∧ sorts = [] ∧
        Δ.toVCtx = (params.take i.toNat).reverse ∧
        Δ.entries = ((parFids.take i.toNat).zip (params.take i.toNat)).reverse.map
          (fun p => (some p.1, .vlam p.2)) ∧
        curV = VExpr.foralls (params.drop i.toNat) restV ∧
        (∀ j (_hj : j < i.toNat) (hjf : j < parFids.length),
          Δ.lookupFVar (parFids[j]'hjf) = some (.bvar (i.toNat - 1 - j))) ∧
        (∀ entry ∈ Δ.entries,
          ∃ j, j < i.toNat ∧ ∃ hjf : j < parFids.length, entry.1 = some (parFids[j]'hjf)) ∧
        (let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
         let vd0 : VInductDecl :=
           { uvars := lps.length, params := params, types := [vIt0], level := resLvl
           , largeElim := hasLEB, isK := isKB }
         TrExprS (vd0.addIndTypes env)
           (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps .empty lkC.type
           (VExpr.foralls params restV) ∧
         ∀ us, us.length = lps.length → okInd us →
           let v := fun j => us.getD j 0
           ∃ A, HasTypeCastB InBound (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env)
             oc lps.length v Δ.toVCtx curV A)) →
      (nparams.toNat ≤ i.toNat →
        fields.length = i.toNat - nparams.toNat ∧
        Δ.toVCtx = fields.reverse ++ params.reverse ∧
        lctxOkInd H lctxN lh Δ ∧
        (∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
          Δ.lookupFVar (parFids[j]'hjf) =
            some (.bvar (fields.length + (nparams.toNat - 1 - j)))) ∧
        (let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
         let vd0 : VInductDecl :=
           { uvars := lps.length, params := params, types := [vIt0], level := resLvl
           , largeElim := hasLEB, isK := isKB }
         TrExprS (vd0.addIndTypes env)
           (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps .empty lkC.type
           (VExpr.foralls params (VExpr.foralls fields curV)) ∧
         ∀ us, us.length = lps.length → okInd us →
           let v := fun j => us.getD j 0
           V2IndObsCtorFieldsWFCastB InBound (addIndTypesBudget budSub vd0 okInd) vd0
             (vd0.addIndTypes env) oc v 0 params.reverse fields sorts ∧
           ∃ A, HasTypeCastB InBound (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env)
             oc lps.length v Δ.toVCtx curV A)) →
      (let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
       let vd0 : VInductDecl :=
         { uvars := lps.length, params := params, types := [vIt0], level := resLvl
         , largeElim := hasLEB, isK := isKB }
       TrExprS (vd0.addIndTypes env)
         (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps Δ curE curV ∧
       (isRecB = false → ∀ d, v2Obs_inForallDom curE d → v2Obs_lkExprHasOcc lkIt.name d = false) ∧
       (isRecB = false → ∀ f ∈ fields, vd0.hasIndOcc f = false) ∧
       (∀ j < fields.length, isImpredB = false →
         (sorts.getD j .zero).LE resLvl ∨ (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero)) ∧
       ∀ us, us.length = lps.length → okInd us →
         LkExprLevelsBound InBound (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env) lps
           (fun j => us.getD j 0) curE) →
      LiveNameIn H indName lkIt.name → HeapReach H (rcSupp Rkeep) indName →
      LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)) → HeapReach H (rcSupp Rkeep) ic →
      LiveLevelIn H rl uRes → HeapReach H (rcSupp Rkeep) rl →
      LiveNameIn H ngPfx pfxNm →
      (∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
        LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
        v2FvarInLctx H lctxNSav (parFids[j]'hjf) ∧ HeapReach H (rcSupp Rkeep) (par[j]'hjl)) →
      (let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
       let vd0 : VInductDecl :=
         { uvars := lps.length, params := params, types := [vIt0], level := resLvl
         , largeElim := hasLEB, isK := isKB }
       ∃ parDomEs : List LkExpr, parDomEs.length = params.length ∧
         ∀ k (hk : k < params.length) (hkf : k < parFids.length) (hkd : k < parDomEs.length),
           v2ObsLctxFvarTy H lctxNSav (parFids[k]'hkf) (parDomEs[k]'hkd) ∧
           TrExprS (vd0.addIndTypes env)
             (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps
             ⟨((parFids.take k).zip (params.take k)).reverse.map (fun p => (some p.1, .vlam p.2))⟩
             (parDomEs[k]'hkd) (params[k]'hk)) →
      v2ObsLctxNoDup H lctxNSav →
      LiveLctxChainMemSafe H lctxNSav sh →
      LkTwoZoneCtor H LkPersistMap.empty cs 1 [c0P, tlP] [] → HeapReach H (rcSupp Rkeep) cs →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
        (bagAdd (v2BagOfOptPtr cur) Rkeep)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngCur nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m →
      V2IndObsEnvTableAligned m envData
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
      (∀ (rc2 : BitVec 32) (ng' : BitVec 64) (te' : BitVec 32) (ta' : List (BitVec 64))
        (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
        rc2 ≠ 0#32 → ta'.length = 32 →
        LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H' →
        v2IndTcPre st rt pool envRaw stRaw sh sn te' H' ext' envData td' lctxNSav
          (bagAdd (v2BagOfOptPtr ngPfx) rest)
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
            (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
        onNext tlP rc2 m') →
      (∀ (vC : VInductCtor) (ng' : BitVec 64) (te' : BitVec 32) (ta' : List (BitVec 64))
        (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
        ta'.length = 32 →
        ngCur.toNat ≤ ng'.toNat ∧ ng'.toNat ≤ ngCur.toNat + (64 - (i.toNat - nparams.toNat)) * 257 →
        LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H' →
        V2IndObsCtorChecked InBound budSub env oc lkenv lps lkIt params indices resLvl okInd
          isRecB isImpredB isKB hasProjsB hasLEB lkC vC →
        v2IndTcPre st rt pool envRaw stRaw sh sn te' H' ext' envData td' lctxNSav
          (bagAdd (v2BagOfOptPtr ngPfx) rest)
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
            (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
        V2IndObsEnvTableAligned m' envData
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
        onNext tlP 0#32 m') →
      v2IndCtorTeleLoop Γc st rt
        (v2IndCtorAfterTele Γc st rt sh sn fun rc2 =>
          v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onNext tl rc2)
        k cur i m := by
  have hCal' := hCal
  rcases hCal' with ⟨hPosCal, hS1Cal, _, _, _, _, _, _, hEqv, _, _, _, _, _, _, _, _, _, _, _,
    hNonLit, hProjNoOcc, _, _, _, hLctxPar, _, _⟩
  have hTag := hPosCal.2.2.2.2.2.2.2.1
  have hDec := hS1Cal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro k; induction k with
  | zero =>
    intro cur i lh ln ngCur te ta lctxN H ext td Δ curE curV fields sorts m
    dsimp only
    intro hArLe hArSum hiBd htaL _ hCurNe hCurLive _ hSortsL hAllLam _ hGeSt hSem
      hIndNm hIndNmR hIc hIcR _ _ _ hParL _ _ hSavLctx hCsCons hCsR hPre hAl hOnErr hOnOk
    have hLh : LkLiveHeapInv rt H m :=
      lkTwoZoneExt_to_liveHeapInv (by have hm := hPre.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    obtain ⟨tag, hTagSpec, hTagIff⟩ := v2Obs_ctor_tag_of_liveExpr hLh hCurLive
    have hTagNe7 : tag ≠ 7#32 := by
      intro h7; obtain ⟨un, d, b, bi, rfl⟩ := hTagIff.mp h7; simp [v2ForallArity] at hArLe
    unfold v2IndCtorTeleLoop
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun t m' => t = tag ∧ m' = m) hTag hTagSpec)
      fun t m1 ⟨ht, hm1⟩ => ?_
    cases ht; cases hm1
    have hAr0 : v2ForallArity curE = 0 := Nat.eq_zero_of_le_zero hArLe
    refine ⟨hTagNe7, v2Obs_ctorAfterTele_ok hPosCal hDec hEqv hNonLit hProjNoOcc hNd
      hnpLe hniLe hParLen hIdxLen hparL htaL hFidsL hCurNe hCurLive (by omega) hiBd hIsKArity
      (fun h => (hGeSt h).1) hSortsL (fun h => (hGeSt h).2.1) hAllLam
      (fun h => (hGeSt h).2.2.2.1) hSem.2.2.1 hSem.2.2.2.1 (fun h => (hGeSt h).2.2.2.2.2)
      hSem.1 (fun h => (hGeSt h).2.2.2.2.1) hIndNm hIndNmR hIc hIcR
      (fun j hj hjl hjf => (hParL j hj hjl hjf).1) (fun j hj hjl => (hParL j hj hjl (by omega)).2.2)
      hSavLctx hCsCons hCsR hPre hAl
      (fun rc2 ta' H' m' hrc2 hta'L hle' hPre' =>
        hOnErr rc2 ngCur te ta' H' ext td m' hrc2 hta'L hle' hPre')
      fun vC ta' H' m' hta'L hle' hChk hPre' hAl' =>
        hOnOk vC ngCur te ta' H' ext td m' hta'L ⟨Nat.le_refl _, Nat.le_add_right _ _⟩ hle' hChk
          hPre' hAl'⟩
  | succ k ih =>
    intro cur i lh ln ngCur te ta lctxN H ext td Δ curE curV fields sorts m
    dsimp only
    intro hArLe hArSum hiBd htaL hNgBud hCurNe hCurLive hCurLc hSortsL hAllLam hLtSt hGeSt hSem
      hIndNm hIndNmR hIc hIcR hRl hRlR hPfx hParL hParDom hSavNd hSavLctx hCsCons hCsR hPre hAl
      hOnErr hOnOk
    let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
    have hLh : LkLiveHeapInv rt H m :=
      lkTwoZoneExt_to_liveHeapInv (by have hm := hPre.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    obtain ⟨tag, hTagSpec, hTagIff⟩ := v2Obs_ctor_tag_of_liveExpr hLh hCurLive
    unfold v2IndCtorTeleLoop
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun t m' => t = tag ∧ m' = m) hTag hTagSpec)
      fun t m1 ⟨ht, hm1⟩ => ?_
    cases ht; cases hm1
    by_cases ht7 : tag = 7#32
    · rw [ite_eq_left ht7]
      obtain ⟨un, domE, bdE, bi, rfl⟩ := hTagIff.mp ht7
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : i.toNat + 1 < 2 ^ 64)]
      by_cases hlt : i.ult nparams = true
      · have hiLt : i.toNat < nparams.toNat := by simpa [BitVec.ult] using hlt
        obtain ⟨hlhEq, hlnEq, hlctxEq, rfl, rfl, hCtxEq, hEntEq, rfl, hParLu, hParFr, hFullTr,
          hCurTy⟩ := hLtSt hiLt
        subst lh ln lctxN
        refine v2Obs_ctorTele_param_step (k := k) (restV := restV) hCal hnpLe hParLen hparL
          hFidsL hParNd hlt hCurNe hCurLive hCurLc hCtxEq hAllLam hParLu hParFr hSem.1 hCurTy
          hParL hCsCons hCsR hPre hAl
          (fun rc2 te' H' ext' td' m' hrc2 hle' hPre' =>
            hOnErr rc2 ngCur te' ta H' ext' td' m' hrc2 htaL hle' hPre')
          fun nxt te' H' ext' td' m' hNxtNe hLe' hNxtL hNxtLc hCtx' hLam' hParLu' hParFr'
            ⟨hNxtTr, hNxtTy⟩ hPre' hAl' => ?_
        have hArNxt :
            v2ForallArity (bdE.instantiatePure 0 [.fvar (parFids[i.toNat]'(by omega))] false) =
            v2ForallArity bdE := v2Obs_forallArity_instantiate1_fvar bdE 0
        have hParL' : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf :
            j < parFids.length),
            LiveExprIn H' (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
            v2FvarInLctx H' lctxNSav (parFids[j]'hjf) ∧ HeapReach H' (rcSupp Rkeep) (par[j]'hjl) :=
          fun j hj hjl hjf =>
            ⟨liveExprIn_mono_on hLe' (heapClosed_reach H _) (hParL j hj hjl hjf).2.2
              (hParL j hj hjl hjf).1,
             v2FvarInLctx_mono hLe' hSavLctx (fun hne => by
               cases hSavLctx with
               | nil => exact absurd rfl hne
               | cons _ hc _ _ =>
                 exact TwoZoneReach.root (by
                   simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
                   simp only [bagSingle, ↓reduceIte]; omega)) (hParL j hj hjl hjf).2.1,
             heapReach_mono_leOn_sub (heapClosed_reach H _) hLe'
               (fun _ hq => TwoZoneReach.root hq) _ (hParL j hj hjl hjf).2.2⟩
        have hShRk : sh ≠ 1#64 → HeapReach H (rcSupp Rkeep) sh := fun hne => by
          cases hSavLctx with
          | nil => exact absurd rfl hne
          | cons _ hc _ _ =>
            exact TwoZoneReach.root (by
              simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
              simp only [bagSingle, ↓reduceIte]; omega)
        have hSav' : LiveLctxChainMemSafe H' lctxNSav sh := by
          cases hSavLctx with
          | nil => exact .nil
          | cons hnin hc hEnt hRest =>
            exact liveLctxChainMemSafe_mono_on hLe' (heapClosed_reach H _)
              (hShRk (fun h1 => by rw [h1] at hc; exact absurd hc.2.1 (by decide)))
              (.cons hnin hc hEnt hRest)
        have hParDom' := v2Obs_parDom_mono hLe' hSavLctx hShRk hParDom
        have hSavNd' : v2ObsLctxNoDup H' lctxNSav :=
          v2ObsLctxNoDup_mono hLe' hPre'.2.2.2.2.2.2.2.2.1.1.1 hSavLctx hShRk hSavNd
        have hEnt' : (Δ.pushLam (some (parFids[i.toNat]'(by omega)))
            (params[i.toNat]'(by omega))).entries =
            ((parFids.take (i.toNat + 1)).zip (params.take (i.toNat + 1))).reverse.map
              (fun p => (some p.1, .vlam p.2)) := by
          change (some (parFids[i.toNat]'(by omega)), .vlam (params[i.toNat]'(by omega))) ::
            Δ.entries = _
          rw [hEntEq, List.take_succ_eq_append_getElem (by omega),
            List.take_succ_eq_append_getElem (by omega),
            List.zip_append (by simp [List.length_take]; omega), List.reverse_append]; simp
        exact ih nxt (i + 1#64) sh sn ngCur te' ta lctxNSav H' ext' td'
          (Δ.pushLam (some (parFids[i.toNat]'(by omega))) (params[i.toNat]'(by omega)))
          (bdE.instantiatePure 0 [.fvar (parFids[i.toNat]'(by omega))] false)
          (VExpr.foralls (params.drop (i.toNat + 1)) restV) [] [] m'
          (by rw [hArNxt]; simp [v2ForallArity] at hArLe; omega)
          (by rw [hArNxt, hi1]; simp [v2ForallArity] at hArSum; omega) (by omega) htaL
          (by rw [show (i + 1#64).toNat - nparams.toNat = 0 by omega]
              rw [show i.toNat - nparams.toNat = 0 by omega] at hNgBud; exact hNgBud)
          hNxtNe hNxtL hNxtLc rfl hLam'
          (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, by rwa [hi1], by rwa [hi1], by rw [hi1],
            by rwa [hi1], by rwa [hi1], hFullTr, hNxtTy⟩)
          (fun hGe1 => by
            have hiEq : i.toNat + 1 = nparams.toNat := by omega
            have hDropNil : params.drop (i.toNat + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
            have hTakeAll : params.take (i.toNat + 1) = params :=
              List.take_of_length_le (by omega)
            have hCtxPar : (Δ.pushLam (some (parFids[i.toNat]'(by omega)))
                (params[i.toNat]'(by omega))).toVCtx = params.reverse := by rw [hCtx', hTakeAll]
            refine ⟨by simp; omega, by simpa using hCtxPar,
              hLctxPar hSav' hCtxPar hLam' hSavNd' (fun pfx fid A tl hSpl => by
                rw [hEnt'] at hSpl
                obtain ⟨j, hj, rfl, rfl, rfl⟩ := v2Obs_parEntries_split (by omega) (by omega) hSpl
                obtain ⟨pds, hpdsL, hpd⟩ := hParDom'
                exact ⟨pds[j]'(by omega), hpd j (by omega) (by omega) (by omega)⟩),
              fun j hj hjf => by simpa [hiEq] using hParLu' j (by omega) hjf,
              by simpa [hDropNil, VExpr.foralls] using hFullTr,
              fun us hlen hok => ⟨trivial, hNxtTy us hlen hok⟩⟩)
          ⟨hNxtTr,
           (fun hnr => v2Obs_inForallDom_instantiate1_fvar bdE 0
             (fun d hd => hSem.2.1 hnr d (Or.inr hd))),
           (fun _ _ hf => nomatch hf), (fun _ hj => nomatch hj),
           fun us hlen hok => v2Obs_lkExprLevelsBound_instFvar bdE 0 (hSem.2.2.2.2 us hlen hok).2⟩
          (liveNameIn_mono_on hLe' (heapClosed_reach H _) hIndNmR hIndNm)
          (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe' (fun _ hq => TwoZoneReach.root hq)
            indName hIndNmR)
          (liveExprIn_mono_on hLe' (heapClosed_reach H _) hIcR hIc)
          (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe' (fun _ hq => TwoZoneReach.root hq)
            ic hIcR)
          (liveLevelIn_mono_on hLe' (heapClosed_reach H _) hRlR hRl)
          (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe' (fun _ hq => TwoZoneReach.root hq)
            rl hRlR)
          (liveNameIn_mono_on hLe' (heapClosed_reach H _) (TwoZoneReach.root (by
            have hne := v2_pos_liveName_ne_zero hPfx
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
            simp only [bagSingle, ↓reduceIte]; omega)) hPfx)
          hParL' hParDom' hSavNd' hSav'
          (lkTwoZoneCtor_monoOn hLe'.to_lkHeapMonoOn hCsR hCsCons)
          (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe' (fun _ hq => TwoZoneReach.root hq)
            cs hCsR)
          hPre' hAl'
          (fun rc2 ngF teF taF HF extF tdF mF hrc2 htaFL hLeF hPreF =>
            hOnErr rc2 ngF teF taF HF extF tdF mF hrc2 htaFL
              (LkHeapLeOn.trans hLe' (hLeF.anti fun p hp =>
                heapReach_mono_leOn_sub (heapClosed_reach H _) hLe'
                  (fun _ hq => TwoZoneReach.root hq) p hp)) hPreF)
          fun vC ngF teF taF HF extF tdF mF htaFL hngFL hLeF hChk hPreF hAlF =>
            hOnOk vC ngF teF taF HF extF tdF mF htaFL (by
              have hsub0 : (i + 1#64).toNat - nparams.toNat = 0 := by omega
              have hsub1 : i.toNat - nparams.toNat = 0 := by omega
              rw [hsub1]; rw [hsub0] at hngFL; exact hngFL)
              (LkHeapLeOn.trans hLe' (hLeF.anti fun p hp =>
                heapReach_mono_leOn_sub (heapClosed_reach H _) hLe'
                  (fun _ hq => TwoZoneReach.root hq) p hp))
              hChk hPreF hAlF
      · have hGe : nparams.toNat ≤ i.toNat := by
          have hf : i.ult nparams = false := Bool.eq_false_iff.mpr hlt
          simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hf; exact hf
        obtain ⟨hFLen, hCtxEq, hLctx, hParLu, hFullTr, hCurTy⟩ := hGeSt hGe
        cases hCurTr : hSem.1 with
        | forallE hDomTr hBdTr =>
          rename_i domV bdV
          refine v2Obs_ctorTele_field_step (k := k) hCal hNd hst192 hnpLe hniLe
            hParLen hIdxLen hparL htaL hFidsL (fun h64 => by
              have h64' : (i - nparams).toNat < 64 := by simpa [BitVec.ult] using h64
              have hsub : (i - nparams).toNat = i.toNat - nparams.toNat :=
                BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using hGe)
              have h1 : 1 ≤ 64 - (i.toNat - nparams.toNat) := by omega
              have h2 : 257 ≤ (64 - (i.toNat - nparams.toNat)) * 257 := by omega
              omega)
            hlt hFLen hSortsL hImpIff hPrjIff hLEIff hImpZero hCurNe hCurLive hCurLc hCtxEq
            hAllLam hLctx hParLu hSem.1 (fun us hlen hok =>
              ⟨hSem.2.2.2.2 us hlen hok, hCurTy us hlen hok⟩) hSem.2.1 hSem.2.2.1 hSem.2.2.2.1
            hFullTr
            hIndNm hIndNmR hIc hIcR hRl hResTr hRlR hPfx
            (fun j hj hjl hjf => ⟨(hParL j hj hjl hjf).1, (hParL j hj hjl hjf).2.2⟩)
            hSavLctx hCsCons hCsR hPre hAl hOnErr
            fun nxt lh' ln' ng' te' ta' lctxN' H' ext' td' fid uF m'
              hNxtNe hta'L ⟨hng'Ge, hng'Le⟩ h64Ok hLe' hNxtL hNxtLc hFLen' hSLen' hCtx' hLam'
              hLctx' hParLu'
              ⟨hNxtTr, hFullTr', hNoRecD', hNoRecF', hUniv', hFieldsWF'⟩ hPre' hAl' => ?_
          have hArNxt : v2ForallArity (bdE.instantiatePure 0 [.fvar fid] false) =
              v2ForallArity bdE := v2Obs_forallArity_instantiate1_fvar bdE 0
          have h64Lt : i.toNat - nparams.toNat < 64 := by
            have h64' : (i - nparams).toNat < 64 := by simpa [BitVec.ult] using h64Ok
            have hsub : (i - nparams).toNat = i.toNat - nparams.toNat :=
              BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using hGe)
            omega
          have hParL' : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf :
              j < parFids.length),
              LiveExprIn H' (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
              v2FvarInLctx H' lctxNSav (parFids[j]'hjf) ∧
                HeapReach H' (rcSupp Rkeep) (par[j]'hjl) :=
            fun j hj hjl hjf =>
              ⟨liveExprIn_mono_on hLe' (heapClosed_reach H _) (hParL j hj hjl hjf).2.2
                (hParL j hj hjl hjf).1,
               v2FvarInLctx_mono hLe' hSavLctx (fun hne => by
                 cases hSavLctx with
                 | nil => exact absurd rfl hne
                 | cons _ hc _ _ =>
                   exact TwoZoneReach.root (by
                     simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
                     simp only [bagSingle, ↓reduceIte]; omega)) (hParL j hj hjl hjf).2.1,
               heapReach_mono_leOn_sub (heapClosed_reach H _) hLe'
                 (fun _ hq => TwoZoneReach.root hq) _ (hParL j hj hjl hjf).2.2⟩
          have hShRk : sh ≠ 1#64 → HeapReach H (rcSupp Rkeep) sh := fun hne => by
            cases hSavLctx with
            | nil => exact absurd rfl hne
            | cons _ hc _ _ =>
              exact TwoZoneReach.root (by
                simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
                simp only [bagSingle, ↓reduceIte]; omega)
          have hSav' : LiveLctxChainMemSafe H' lctxNSav sh := by
            cases hSavLctx with
            | nil => exact .nil
            | cons hnin hc hEnt hRest =>
              exact liveLctxChainMemSafe_mono_on hLe' (heapClosed_reach H _)
                (hShRk (fun h1 => by rw [h1] at hc; exact absurd hc.2.1 (by decide)))
                (.cons hnin hc hEnt hRest)
          have hParDom' := v2Obs_parDom_mono hLe' hSavLctx hShRk hParDom
          have hSavNd' : v2ObsLctxNoDup H' lctxNSav :=
            v2ObsLctxNoDup_mono hLe' hPre'.2.2.2.2.2.2.2.2.1.1.1 hSavLctx hShRk hSavNd
          exact ih nxt (i + 1#64) lh' ln' ng' te' ta' lctxN' H' ext' td'
            (Δ.pushLam (some fid) domV) (bdE.instantiatePure 0 [.fvar fid] false) bdV
            (fields ++ [domV]) (sorts ++ [uF]) m'
            (by rw [hArNxt]; simp [v2ForallArity] at hArLe; omega)
            (by rw [hArNxt, hi1]; simp [v2ForallArity] at hArSum; omega) (by omega) hta'L
            (by rw [hi1]
                have hdiff : (64 - (i.toNat + 1 - nparams.toNat)) * 257 + 257 =
                    (64 - (i.toNat - nparams.toNat)) * 257 := by omega
                omega)
            hNxtNe hNxtL hNxtLc hSLen' hLam' (fun hlt1 => by omega)
            (fun _ => ⟨by rwa [hi1], hCtx', hLctx', hParLu', hFullTr', hFieldsWF'⟩)
            ⟨hNxtTr, hNoRecD', hNoRecF', hUniv',
             fun us hlen hok => v2Obs_lkExprLevelsBound_instFvar bdE 0
               (hSem.2.2.2.2 us hlen hok).2⟩
            (liveNameIn_mono_on hLe' (heapClosed_reach H _) hIndNmR hIndNm)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe' (fun _ hq => TwoZoneReach.root hq)
              indName hIndNmR)
            (liveExprIn_mono_on hLe' (heapClosed_reach H _) hIcR hIc)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe' (fun _ hq => TwoZoneReach.root hq)
              ic hIcR)
            (liveLevelIn_mono_on hLe' (heapClosed_reach H _) hRlR hRl)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe' (fun _ hq => TwoZoneReach.root hq)
              rl hRlR)
            (liveNameIn_mono_on hLe' (heapClosed_reach H _) (TwoZoneReach.root (by
              have hne := v2_pos_liveName_ne_zero hPfx
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
              simp only [bagSingle, ↓reduceIte]; omega)) hPfx)
            hParL' hParDom' hSavNd' hSav'
            (lkTwoZoneCtor_monoOn hLe'.to_lkHeapMonoOn hCsR hCsCons)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe' (fun _ hq => TwoZoneReach.root hq)
              cs hCsR)
            hPre' hAl'
            (fun rc2 ngF teF taF HF extF tdF mF hrc2 htaFL hLeF hPreF =>
              hOnErr rc2 ngF teF taF HF extF tdF mF hrc2 htaFL
                (LkHeapLeOn.trans hLe' (hLeF.anti fun p hp =>
                  heapReach_mono_leOn_sub (heapClosed_reach H _) hLe'
                    (fun _ hq => TwoZoneReach.root hq) p hp)) hPreF)
            fun vC ngF teF taF HF extF tdF mF htaFL hngFL hLeF hChk hPreF hAlF =>
              hOnOk vC ngF teF taF HF extF tdF mF htaFL (by
                rw [hi1] at hngFL
                have hdiff : (64 - (i.toNat + 1 - nparams.toNat)) * 257 + 257 =
                    (64 - (i.toNat - nparams.toNat)) * 257 := by omega
                exact ⟨by omega, by omega⟩)
                (LkHeapLeOn.trans hLe' (hLeF.anti fun p hp =>
                  heapReach_mono_leOn_sub (heapClosed_reach H _) hLe'
                    (fun _ hq => TwoZoneReach.root hq) p hp))
                hChk hPreF hAlF
    · rw [ite_eq_right ht7]
      have hAr0 : v2ForallArity curE = 0 := by
        cases curE with
        | forallE un d b bi => exact absurd (hTagIff.mpr ⟨un, d, b, bi, rfl⟩) ht7
        | _ => rfl
      exact v2Obs_ctorAfterTele_ok hPosCal hDec hEqv hNonLit hProjNoOcc hNd
        hnpLe hniLe hParLen hIdxLen hparL htaL hFidsL hCurNe hCurLive (by omega) hiBd hIsKArity
        (fun h => (hGeSt h).1) hSortsL (fun h => (hGeSt h).2.1) hAllLam
        (fun h => (hGeSt h).2.2.2.1) hSem.2.2.1 hSem.2.2.2.1 (fun h => (hGeSt h).2.2.2.2.2)
        hSem.1 (fun h => (hGeSt h).2.2.2.2.1) hIndNm hIndNmR hIc hIcR
        (fun j hj hjl hjf => (hParL j hj hjl hjf).1) (fun j hj hjl =>
          (hParL j hj hjl (by omega)).2.2)
        hSavLctx hCsCons hCsR hPre hAl
        (fun rc2 ta' H' m' hrc2 hta'L hle' hPre' =>
          hOnErr rc2 ngCur te ta' H' ext td m' hrc2 hta'L hle' hPre')
        fun vC ta' H' m' hta'L hle' hChk hPre' hAl' =>
          hOnOk vC ngCur te ta' H' ext td m' hta'L ⟨Nat.le_refl _, Nat.le_add_right _ _⟩ hle' hChk
            hPre' hAl'

/-! ## 3. Full Single-Constructor Walk (`v2Obs_ctorOnFresh_walk`) — ZERO Extra Wrappers! -/

public section

/-- **Constructive Single-Constructor Stage-3 Walk (`v2Obs_ctorOnFresh_walk`) — ZERO `hSpecTriv`,
ZERO assumed single-constructor wrapper**: walks `v2IndCtorOnFresh` (`seen_ctors[seen_n] = cnm`,
`lk_expr_check_structural`, `lk_expr_has_loose_bvars`, `lk_v2_ind_check_no_mvar_fvar`,
`v2Obs_indTcCheck_step`, `lk_dec chk`, `sh/sn` save + `lk_inc × 2`, `v2Obs_ctorTeleLoop_walk`),
delivering `V2IndObsCtorChecked` and restored Stage-3 loop state on every `rc2 = 0#32` return! -/
theorem v2Obs_ctorOnFresh_walk {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st envRaw stRaw sh sn lparams nparams indName origTy ctors ic ngPfx ngCur
      nindices rl rn cs c0P tlP seen_n cnm t0 : BitVec 64}
    {te isImp hasPrj hasLE : BitVec 32}
    {par ta seen lctxNSav : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {rest : Bag}
    {lps : List LkName} {lkIt : LkInductiveType} {lkC : LkConstructor}
    {pfxNm : LkName} {uRes : LkLevel}
    {params indices : List VExpr} {resLvl : VLevel}
    {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {isRecB isImpredB isKB hasProjsB hasLEB : Bool}
    {parFids : List LkName}
    {invHInd : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOkInd : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {F : Mem 64 → Prop} {m : Mem 64} {Γc : Env}
    {onDone : BitVec 32 → Mem 64 → Prop} {onNext : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hCal : V2IndObsStage3Callees InBound budSub env oc lkenv rt pool lps lkIt params indices
      resLvl okInd okV isKB hasLEB invHInd lctxOkInd Γc)
    (hParamAl : V2IndObsCtorParamAlign env lkenv lps lkIt params indices resLvl isKB hasLEB)
    (hLctxEmpty : ∀ {H' lctxN' lh'}, LiveLctxChainMemSafe H' lctxN' lh' →
      lctxOkInd H' lctxN' lh' .empty)
    (hlkCMem : lkC ∈ lkIt.ctors) (hNd : lps.Nodup)
    (hst192 : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParLen : nparams.toNat = params.length) (hIdxLen : nindices.toNat = indices.length)
    (hparL : par.length = 16) (htaL : ta.length = 32) (hseenL : seen.length = 64)
    (hSeenLt : seen_n.toNat < 64) (hFidsL : parFids.length = nparams.toNat) (hParNd : parFids.Nodup)
    (hNgBud : ngCur.toNat + 16448 ≤ 0xFFFFFFFF)
    (hImpIff : (isImp ≠ 0#32) ↔ isImpredB = true)
    (hPrjIff : (hasPrj ≠ 0#32) ↔ hasProjsB = true)
    (hLEIff : (hasLE ≠ 0#32) ↔ hasLEB = true)
    (hImpZero : isImpredB = true → resLvl.IsZero)
    (hIsKArity : isKB = true → v2ForallArity lkC.type ≤ nparams.toNat)
    (hNoRecDom : isRecB = false →
      ∀ d, v2Obs_inForallDom lkC.type d → v2Obs_lkExprHasOcc lkIt.name d = false)
    (hResTr : lkLevelToVLevel lps uRes = some resLvl)
    (hLps : LiveLpsIn H lparams lps)
    (hLpsR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      lparams)
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      indName)
    (hIc : LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest))) ic)
    (hRl : LiveLevelIn H rl uRes)
    (hRlR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest))) rl)
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hT0 : LiveExprIn H t0 lkC.type)
    (hT0R : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest))) t0)
    (hParLive : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
      LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      v2FvarInLctx H lctxNSav (parFids[j]'hjf) ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (par[j]'hjl))
    (hParDom :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∃ parDomEs : List LkExpr, parDomEs.length = params.length ∧
        ∀ k (hk : k < params.length) (hkf : k < parFids.length) (hkd : k < parDomEs.length),
          v2ObsLctxFvarTy H lctxNSav (parFids[k]'hkf) (parDomEs[k]'hkd) ∧
          TrExprS (vd0.addIndTypes env)
            (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps
            ⟨((parFids.take k).zip (params.take k)).reverse.map (fun p => (some p.1, .vlam p.2))⟩
            (parDomEs[k]'hkd) (params[k]'hk))
    (hSavNd : v2ObsLctxNoDup H lctxNSav)
    (hCsCons : LkTwoZoneCtor H LkPersistMap.empty cs 1 [c0P, tlP] [])
    (hCsR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest))) cs)
    (hPre : v2IndTcPre st rt pool envRaw stRaw sh sn te H ext envData td lctxNSav
      (bagAdd (v2BagOfOptPtr ngPfx) rest)
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngCur nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m)
    (hAl : V2IndObsEnvTableAligned m envData
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hOnDoneErr : ∀ (rc te' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
      (td' : LkDecodeTcStateData) (m' : Mem 64),
      rc ≠ 0#32 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))) H H' →
      v2IndTcPre st rt pool envRaw stRaw sh sn te' H' ext' envData td' lctxNSav
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngCur nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE
            (seen.set seen_n.toNat cnm) F)) m' →
      onDone rc m')
    (hOnNextErr : ∀ (rc2 : BitVec 32) (ng' : BitVec 64) (te' : BitVec 32) (ta' : List (BitVec 64))
      (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
      rc2 ≠ 0#32 → ta'.length = 32 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))) H H' →
      v2IndTcPre st rt pool envRaw stRaw sh sn te' H' ext' envData td' lctxNSav
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE
            (seen.set seen_n.toNat cnm) F)) m' →
      onNext tlP rc2 m')
    (hOnNextOk : ∀ (vC : VInductCtor) (ng' : BitVec 64) (te' : BitVec 32) (ta' : List (BitVec 64))
      (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
      ta'.length = 32 → ngCur.toNat ≤ ng'.toNat ∧ ng'.toNat ≤ ngCur.toNat + 16448 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))) H H' →
      V2IndObsCtorChecked InBound budSub env oc lkenv lps lkIt params indices resLvl okInd
        isRecB isImpredB isKB hasProjsB hasLEB lkC vC →
      v2IndTcPre st rt pool envRaw stRaw sh sn te' H' ext' envData td' lctxNSav
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta'
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE
            (seen.set seen_n.toNat cnm) F)) m' →
      V2IndObsEnvTableAligned m' envData
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
      onNext tlP 0#32 m') :
    v2IndCtorOnFresh Γc st rt cs seen_n cnm t0 onDone onNext m := by
  have hCal' := hCal
  rcases hCal' with ⟨_, hS1Cal, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, hLctxPar, hCtorPre, _⟩
  have hS1Cal' := hS1Cal
  rcases hS1Cal' with ⟨_, _, _, _, _, _, _, _, hStruct, hLoose, hNoMv, _, _, _, _, _, _, _, _,
    _, _, _, hInc, hDec, _, _, _, _, _, _, ⟨hS3Chk, _, _⟩⟩
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let seen1 := seen.set seen_n.toNat cnm
  let Fext (ngV : BitVec 64) (taV : List (BitVec 64)) :=
    v2IndPosExtraMem st pool nparams indName ic ngPfx ngV nindices par taV
      (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen1 F)
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  -- 1. `st->seen_ctors[seen_n] = cnm`
  have hSeen1L : seen1.length = 64 := by simp [seen1, hseenL]
  have hAddrS : st + 1584#64 + seen_n * 8#64 =
      st + 1584#64 + BitVec.ofNat 64 (seen_n.toNat * 8) :=
    congrArg (st + 1584#64 + ·) (by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega : seen_n.toNat * 8 < 2 ^ 64)])
  obtain ⟨Rs, hS1, hS2⟩ := v2Obs_array64_split_idx seen (st + 1584#64) seen_n.toNat
    (by omega) cnm
  unfold v2IndCtorOnFresh
  refine ⟨seen[seen_n.toNat]'(by omega), _, by
      rw [hAddrS]; have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm
      rw [hS1] at hm; fperm hm,
    fun m1 hm1 => ?_⟩
  have hSp1 := v2_cc_split_upd (lh2 := sh) (ln2 := sn) (e2 := te) (ng2 := ngCur)
    (ta2 := ta) (seen2 := seen1) rfl (by omega) hPre.2.2.2.2.2.2.2.2.2.1
  have hPre1 : v2IndTcPre st rt pool envRaw stRaw sh sn te H ext envData td lctxNSav
      (bagAdd (v2BagOfOptPtr ngPfx) rest) (Fext ngCur ta) m1 :=
    ⟨hPre.1, hPre.2.1, hPre.2.2.1, hPre.2.2.2.1, hPre.2.2.2.2.1, hPre.2.2.2.2.2.1,
     hPre.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.2.1, hSp1,
     fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool)
       hSp1 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
     by unfold v2IndTcSliceMem v2IndTcOuterMem; dsimp only [Fext]
        unfold v2IndPosExtraMem v2CcExtraMem; rw [hS2]; rw [hAddrS] at hm1; fperm hm1⟩
  have hAl1 := v2Obs_al_of_tcPre hPre hPre1 (fun _ o _ h => ⟨o, h, rfl, rfl, rfl, rfl⟩) hAl
  -- 2. `lk_expr_check_structural(rt, t0)`
  have hT0Rall : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag Rkeep))) t0 :=
    heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hT0R
  refine ⟨_, v2_cc_check_struct_step hStruct hPre1 hT0 hT0Rall fun sr m2 hPre2 => ?_, fun _ _ h =>
    h⟩
  dsimp only
  by_cases hsr : sr ≠ 0#32
  · rw [ite_eq_left hsr]
    exact hOnDoneErr _ te H ext td m2 (by by_cases h15 : sr = 15#32 <;> simp [h15])
      (fun _ o _ h => ⟨o, h, rfl, rfl, rfl, rfl⟩) hPre2
  · rw [ite_eq_right hsr]
    have hAl2 := v2Obs_al_of_tcPre hPre1 hPre2 (fun _ o _ h => ⟨o, h, rfl, rfl, rfl, rfl⟩) hAl1
    -- 3. `lk_expr_has_loose_bvars(t0)`
    have hLh2 : LkLiveHeapInv rt H m2 :=
      lkTwoZoneExt_to_liveHeapInv (by have hm := hPre2.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m2) hPre2.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    obtain ⟨hdrO, RO, hmO⟩ := v2_liveExpr_objDataAt hLh2 hT0
    refine v2Call1_mono (v2Obs_call1_of_has
      (k := fun lb m3 => m3 = m2 ∧ (lb = 0#32 → lkDataLooseBVarRange lkC.type.data = 0))
      hLoose ⟨hdrO, lkC.type.data, RO, hmO, rfl, fun h0 => by
        by_cases hz : lkDataLooseBVarRange lkC.type.data = 0
        · exact hz
        · rw [ite_eq_left hz] at h0; exact absurd h0 (by decide)⟩) fun lb m3 ⟨hm3, hLb0⟩ => ?_
    cases hm3
    by_cases hlb0 : lb ≠ 0#32
    · rw [ite_eq_left hlb0]
      exact hOnDoneErr 13#32 te H ext td m2 (by decide) (fun _ o _ h => ⟨o, h, rfl, rfl, rfl, rfl⟩)
        hPre2
    · rw [ite_eq_right hlb0]
      have hT0Lc : lkExprLC lkC.type :=
        lkExprLC_of_live_data_zero hT0 (hLb0 (Classical.not_not.mp hlb0))
      -- 4. `lk_v2_ind_check_no_mvar_fvar(t0)`
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun _ m4 => m4 = m2) hNoMv
        ⟨rt, H, lkC.type, hLh2, hT0, fun _ _ => rfl⟩) fun nf m4 hm4 => ?_
      cases hm4
      by_cases hnf0 : nf ≠ 0#32
      · rw [ite_eq_left hnf0]
        exact hOnDoneErr nf te H ext td m2 hnf0 (fun _ o _ h => ⟨o, h, rfl, rfl, rfl, rfl⟩) hPre2
      · rw [ite_eq_right hnf0]
        -- 5. `chk := lk_v2_ind_tc_check(st, t0, lps)` via `v2Obs_indTcCheck_step` at `.empty`!
        refine ⟨lparams, _, by
            have hm := hPre2.2.2.2.2.2.2.2.2.2.2.2
            unfold v2IndTcSliceMem v2IndTcOuterMem at hm; dsimp only [Fext] at hm
            unfold v2IndPosExtraMem v2CcExtraMem at hm; fperm hm,
          ?_⟩
        dsimp only
        have hT0Renv : HeapReach H (rcSupp (bagAdd envData.bag Rkeep)) t0 :=
          heapReach_mono_roots (fun q hq =>
            by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hT0R
        have hLpsRenv : HeapReach H (rcSupp (bagAdd envData.bag Rkeep)) lparams :=
          heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
            hLpsR
        refine v2Call1_mono (hS3Chk hPre2 hAl2 (hLctxEmpty hPre2.2.2.2.2.2.2.2.1) hT0 hT0Lc
            hT0Renv hLps hLpsRenv (hCtorPre lkC hlkCMem))
          fun chk m5 ⟨te5, H5, ext5, td5, hPost5, hchk0, hchkNe⟩ => ?_
        have hLe05_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H5 :=
          hPost5.1.2.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
        have hPre5 := v2Obs_tcPost_to_tcPre hPre2.1 hPre2.2.1 hPre2.2.2.1 hPost5
        have hAl5 := v2Obs_al_of_tcPre hPre2 hPre5 (hPost5.1.2.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hAl2
        by_cases hchk : chk = 0#64
        · rw [ite_eq_left hchk]
          have hPre5' : v2IndTcPre st rt pool envRaw stRaw sh sn te5 H5 ext5 envData td5 lctxNSav
              (bagAdd (v2BagOfOptPtr ngPfx) rest) (Fext ngCur ta) m5 := by
            have hBag : bagAdd (v2BagOfOptPtr chk) (bagAdd (v2BagOfOptPtr ngPfx) rest) =
                bagAdd (v2BagOfOptPtr ngPfx) rest := by
              funext q; simp only [hchk, v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega
            exact hBag ▸ hPre5
          refine ⟨te5, _, by
              have hm := hPre5'.2.2.2.2.2.2.2.2.2.2.2
              unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm,
            hOnDoneErr te5 te5 H5 ext5 td5 m5 (hchk0 hchk) hLe05_k hPre5'⟩
        · rw [ite_eq_right hchk]
          obtain ⟨_, _, t0V, hT0Tr, hT0Ty⟩ := hchkNe hchk
          obtain ⟨restV, hT0Eq⟩ := hParamAl lkC hlkCMem t0V hT0Tr
          subst hT0Eq
          -- 6. `lk_dec(rt, chk)`, read `sh/sn`, `lk_inc(sh)`, `lk_inc(t0)`, enter
          -- `v2IndCtorTeleLoop`
          refine ⟨_, v2_pos_dec_extra_step hDec hchk hPre5 fun _ H6 m6 hLe56 hPre6 => ?_,
            fun _ _ h => h⟩
          have hLe06_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H6 :=
            LkHeapLeOn.trans hLe05_k (hLe56.anti fun p hp =>
              heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
                (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe05_k
                  (fun _ hq => TwoZoneReach.root hq) p hp))
          have hAl6 := v2Obs_al_of_tcPre hPre5 hPre6 (hLe56.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hAl5
          have hm6Sh : (cell64 (st + 168#64) sh ⋆ cell64 (st + 176#64) sn ⋆
              (LkTwoZoneExtInv rt H6 LkPersistMap.empty ext5 ⋆
               td5.mem (H6, ext5) stRaw rt pool envRaw ⋆ envData.mem (H6, ext5) envRaw ⋆
               cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te5 ⋆
               cell64 (st + 184#64) pool ⋆
               sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Fext ngCur ta)) m6 := by
            have hm := hPre6.2.2.2.2.2.2.2.2.2.2.2
            unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm
            rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
              show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
              show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm; fperm hm
          refine ⟨sh, _, by fperm hm6Sh, ⟨sn, _, by fperm hm6Sh, ?_⟩⟩
          dsimp only
          have hShInfo := v2_pos_lctx_live_info hPre6.2.2.2.2.2.2.2.1
          have hShR6 : HeapReach H6 (rcSupp (bagAdd td5.bag (bagAdd envData.bag Rkeep))) sh :=
            TwoZoneReach.root (by
              simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hShInfo.1]
              simp only [bagSingle, ↓reduceIte]; omega)
          refine ⟨_, v2_pos_inc_step hInc hShInfo.1 hPre6 hShInfo.2.1 (Or.inr (Or.inr hShR6))
              fun m7 hLe67 hPre7 => ?_, fun _ _ h => h⟩
          let H7 := H6.incAtN sh 1
          have hLe67_k : LkHeapLeOn (HeapReach H6 (rcSupp Rkeep)) H6 H7 :=
            hLe67.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
          have hLe07_k := LkHeapLeOn.trans hLe06_k (hLe67_k.anti fun p hp =>
            heapReach_mono_leOn_sub (heapClosed_reach H _) hLe06_k
              (fun _ hq => TwoZoneReach.root hq) p hp)
          have hT0L7 : LiveExprIn H7 t0 lkC.type :=
            liveExprIn_mono_on hLe07_k (heapClosed_reach H _) hT0R hT0
          have hT0Ne : t0 ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hT0).1
          have hT0R7 : HeapReach H7 (rcSupp (bagAdd td5.bag (bagAdd envData.bag
              (bagAdd (v2BagOfOptPtr sh) Rkeep)))) t0 :=
            heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe07_k
                (fun _ hq => TwoZoneReach.root hq) t0 hT0R)
          refine ⟨_, v2_pos_inc_step hInc hT0Ne hPre7 (liveExprIn_liveObjAtH hT0L7)
              (Or.inr (Or.inr hT0R7)) fun m8 hLe78 hPre8 => ?_, fun _ _ h => h⟩
          let H8 := H7.incAtN t0 1
          have hLe78_k : LkHeapLeOn (HeapReach H7 (rcSupp Rkeep)) H7 H8 :=
            hLe78.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
          have hLe08_k := LkHeapLeOn.trans hLe07_k (hLe78_k.anti fun p hp =>
            heapReach_mono_leOn_sub (heapClosed_reach H _) hLe07_k
              (fun _ hq => TwoZoneReach.root hq) p hp)
          have hLe67_e : LkHeapLeOn (HeapReach H6 (rcSupp envData.bag)) H6 H7 :=
            hLe67.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
          have hLe78_e : LkHeapLeOn (HeapReach H7 (rcSupp envData.bag)) H7 H8 :=
            hLe78.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
          have hAl8 := v2Obs_al_of_tcPre hPre6 hPre8
            (LkHeapLeOn.trans hLe67_e (hLe78_e.anti fun p hp =>
              heapReach_mono_leOn_sub (heapClosed_reach H6 _) hLe67_e
                (fun _ hq => TwoZoneReach.root hq) p hp)) hAl6
          have hSav8 : LiveLctxChainMemSafe H8 lctxNSav sh := hPre8.2.2.2.2.2.2.2.1
          have hParL8 : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length)
              (hjf : j < parFids.length),
              LiveExprIn H8 (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
              v2FvarInLctx H8 lctxNSav (parFids[j]'hjf) ∧
                HeapReach H8 (rcSupp Rkeep) (par[j]'hjl) :=
            fun j hj hjl hjf =>
              ⟨liveExprIn_mono_on hLe08_k (heapClosed_reach H _) (hParLive j hj hjl hjf).2.2
                 (hParLive j hj hjl hjf).1,
               v2FvarInLctx_mono hLe08_k hPre.2.2.2.2.2.2.2.1 (fun hne => by
                 cases hPre.2.2.2.2.2.2.2.1 with
                 | nil => exact absurd rfl hne
                 | cons _ hc _ _ =>
                   exact TwoZoneReach.root (by
                     simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
                     simp only [bagSingle, ↓reduceIte]; omega))
                 (hParLive j hj hjl hjf).2.1,
               heapReach_mono_leOn_sub (heapClosed_reach H _) hLe08_k
                 (fun _ hq => TwoZoneReach.root hq) _ (hParLive j hj hjl hjf).2.2⟩
          have hShRk0 : sh ≠ 1#64 → HeapReach H (rcSupp Rkeep) sh := fun hne => by
            cases hPre.2.2.2.2.2.2.2.1 with
            | nil => exact absurd rfl hne
            | cons _ hc _ _ =>
              exact TwoZoneReach.root (by
                simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
                simp only [bagSingle, ↓reduceIte]; omega)
          have hParDom8 := v2Obs_parDom_mono hLe08_k hPre.2.2.2.2.2.2.2.1 hShRk0 hParDom
          have hSavNd8 : v2ObsLctxNoDup H8 lctxNSav :=
            v2ObsLctxNoDup_mono hLe08_k hPre8.2.2.2.2.2.2.2.2.1.1.1 hPre.2.2.2.2.2.2.2.1 hShRk0
              hSavNd
          -- Launch `v2Obs_ctorTeleLoop_walk` with `kt = v2ForallArity lkC.type`!
          refine ⟨v2ForallArity lkC.type, v2Obs_ctorTeleLoop_walk (restV := restV) hCal hNd
            hst192 hnpLe hniLe hParLen hIdxLen hparL hFidsL hParNd hImpIff hPrjIff hLEIff
            hImpZero hIsKArity hResTr
            (v2ForallArity lkC.type) t0 0#64 sh sn ngCur te5 ta lctxNSav H8 ext5 td5 .empty
            lkC.type (VExpr.foralls params restV) [] [] m8 (Nat.le_refl _) (by simp) (by simp)
            htaL (by
              have h0s : (0#64 : BitVec 64).toNat - nparams.toNat = 0 := by simp
              rw [h0s]; omega) hT0Ne
            (liveExprIn_mono_on hLe08_k (heapClosed_reach H _) hT0R hT0) hT0Lc rfl
            (fun _ h => nomatch h)
            (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, (fun _ hj _ => by simp at hj),
              (fun _ h => nomatch h), hT0Tr, hT0Ty⟩)
            (fun hnp0 => by
              have hP0 : params = [] := List.eq_nil_of_length_eq_zero (by simp at hnp0; omega)
              subst hP0
              refine ⟨by simp, rfl,
                hLctxPar hSav8 rfl (fun _ h => nomatch h) hSavNd8
                  (fun pfx _ _ _ h => by cases pfx <;> cases h),
                (fun _ hj _ => by simp at hnp0; omega), by simpa [VExpr.foralls] using hT0Tr,
                fun us hlen hok => ⟨trivial, by
                  simpa [VExpr.foralls, VLCtx.toVCtx, VLCtx.empty, vLCtxToVCtx] using
                    hT0Ty us hlen hok⟩⟩)
            ⟨hT0Tr, hNoRecDom, (fun _ _ hf => nomatch hf), (fun _ hj => nomatch hj),
             hCtorPre lkC hlkCMem⟩
            (liveNameIn_mono_on hLe08_k (heapClosed_reach H _) hIndNmR hIndNm)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe08_k
              (fun _ hq => TwoZoneReach.root hq) indName hIndNmR)
            (liveExprIn_mono_on hLe08_k (heapClosed_reach H _) hIcR hIc)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe08_k
              (fun _ hq => TwoZoneReach.root hq) ic hIcR)
            (liveLevelIn_mono_on hLe08_k (heapClosed_reach H _) hRlR hRl)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe08_k
              (fun _ hq => TwoZoneReach.root hq) rl hRlR)
            (liveNameIn_mono_on hLe08_k (heapClosed_reach H _) (TwoZoneReach.root (by
              have hne := v2_pos_liveName_ne_zero hPfx
              simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
              simp only [bagSingle, ↓reduceIte]; omega)) hPfx)
            hParL8 hParDom8 hSavNd8 hSav8
            (lkTwoZoneCtor_monoOn hLe08_k.to_lkHeapMonoOn hCsR hCsCons)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe08_k
              (fun _ hq => TwoZoneReach.root hq) cs hCsR)
            hPre8 hAl8
            (fun rc2 ngF teF taF HF extF tdF mF hrc2 htaFL hLeF hPreF =>
              hOnNextErr rc2 ngF teF taF HF extF tdF mF hrc2 htaFL
                (LkHeapLeOn.trans hLe08_k (hLeF.anti fun p hp =>
                  heapReach_mono_leOn_sub (heapClosed_reach H _) hLe08_k
                    (fun _ hq => TwoZoneReach.root hq) p hp)) hPreF)
            fun vC ngF teF taF HF extF tdF mF htaFL ⟨hngFGe, hngFLe⟩ hLeF hChk hPreF hAlF =>
              hOnNextOk vC ngF teF taF HF extF tdF mF htaFL
                ⟨hngFGe, by simp at hngFLe; omega⟩
                (LkHeapLeOn.trans hLe08_k (hLeF.anti fun p hp =>
                  heapReach_mono_leOn_sub (heapClosed_reach H _) hLe08_k
                    (fun _ hq => TwoZoneReach.root hq) p hp))
                hChk hPreF hAlF⟩

end

#assert_std3 v2Obs_ctorOnFresh_walk

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage3Tele
