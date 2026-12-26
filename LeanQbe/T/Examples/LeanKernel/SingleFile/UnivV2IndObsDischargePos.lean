/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargeL1
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Compiled `SimpleInductV2` Observation Discharge — Bridge 1 (`lk_v2_ind_check_positivity`)
(`SingleFile/UnivV2IndObsDischargePos`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`,
`0` `maxHeartbeats`, `0` new `structure`/`inductive`/`class`/`abbrev .*Hyp`) direct compiled walk
of **`lk_v2_ind_check_positivity`** (`v2IndCheckPositivitySpec`, `SimpleInductV2.lean`):

1. **Backward `IsPosField` Stepper (`v2Obs_isPosField_forallE`)**:
   - Proves `vd.hasIndOcc d = false → vd.IsPosField (fi + 1) b → vd.IsPosField fi (.forallE d b)`
     directly on `VInductDecl.parseRecFieldAux`!
2. **Compiled `v2IndPosTail` & `v2IndPosLoop` Walk (`v2Obs_posTail_walk`, `v2Obs_posLoop_walk`)**:
   - Steps `lk_v2_ind_tc_whnf` (`v2Obs_indTcWhnf_step`), `lk_dec`, `lk_v2_ind_has_occ`
     (`v2Obs_hasOcc_walk`), `lk_obj_tag`, `lk_ctor_get`, `lk_v2_ind_mk_local_for`
     (`v2Obs_mkLocalFor_step`), `lk_expr_instantiate1` (`trExprS_open_fvar`, `lc_of_open_fvar`),
     and `lk_v2_ind_is_valid_app` (`v2Obs_validApp_walk`) across all `k ≤ 256` iterations!
   - Discharges `prc = 0#32 → vd0.IsPosField fi domV` constructively using
     `v2Obs_isPosField_of_noOcc`, `v2Obs_isPosField_of_recTele`, and `v2Obs_isPosField_forallE`!
3. **Full Conjoined `lk_v2_ind_check_positivity` Extraction (`v2Obs_checkPositivity_walk`)**:
   - Conjoins `lkV2IndCheckPositivitySpec` (memory/RC/lctx safety) with `v2IndCheckPositivitySpec`
     (semantic positivity walk) via `v2ObsEnvConj Γc`, discharging the Stage-3 positivity callee
     contract (`UnivV2IndObsStage3Walk.lean:452-468`) constructively!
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
    throwError "architecture-specific import leaked into UnivV2IndObsDischargePos: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargePos

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsData Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv Env.AddDeclProofs Env.InductiveCicBridge Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open Kernel SimpleInductV2 Wp
open FullWpL1Env2 FullWpL2Api FullWpL3Plain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicRuntimeWpCore (LkHeapTcWf)
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcCicUnifiedWpExprEq (lkExprEqvHeapSpec)
open UnivTcDefEqStructWpBase (vLCtxFreshFVar trExprS_open_fvar lc_of_open_fvar)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcFullCicBase (lkExprLC)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeTcAdapters
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage1Loop
open UnivV2IndObsStage3Base UnivV2IndObsStage3Pos UnivV2IndObsStage3Walk
open UnivV2IndObsStage3TeleBase

/-! ## 1. Pure Layer-1 Backward `IsPosField` Stepper -/

private theorem v2Obs_parseRecFieldAux_shift (vd : VInductDecl) :
    ∀ (fi : Nat) (acc1 acc2 : List VExpr) (e : VExpr),
      (vd.parseRecFieldAux (fi + acc1.length) acc2 e).isSome = true →
      (vd.parseRecFieldAux fi (acc1 ++ acc2) e).isSome = true := by
  intro fi acc1 acc2 e
  induction e generalizing acc2 with
  | forallE d b _ ihb =>
    intro h
    unfold VInductDecl.parseRecFieldAux at h ⊢
    by_cases hd : vd.hasIndOcc d = true
    · simp [hd] at h
    · simp only [hd] at h ⊢
      have h1 := ihb (acc2 ++ [d]) h
      simpa [List.append_assoc] using h1
  | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
    intro h
    unfold VInductDecl.parseRecFieldAux at h ⊢
    have hEq : fi + (acc1 ++ acc2).length = (fi + acc1.length) + acc2.length := by
      simp [List.length_append, Nat.add_assoc]
    rw [hEq]
    cases hp : vd.parseValidIndApp (fi + acc1.length + acc2.length) _ with
    | none => rw [hp] at h; cases h
    | some p => simp

public section

/-- Backward `∀`-step for `VInductDecl.IsPosField`: if domain `d` has no inductive occurrence
and codomain `b` is a valid positive field at depth `fi + 1`, then `∀ d, b` is a valid positive
field at depth `fi`! -/
theorem v2Obs_isPosField_forallE {vd : VInductDecl} {fi : Nat} {d b : VExpr}
    (hd : vd.hasIndOcc d = false) (hb : vd.IsPosField (fi + 1) b) :
    vd.IsPosField fi (.forallE d b) := by
  rcases hb with hno | hrec
  · exact v2Obs_isPosField_of_noOcc (by
      unfold VInductDecl.hasIndOcc at hd hno ⊢; simp only [VExpr.hasConst, hd, hno]; rfl)
  · right
    unfold VInductDecl.parseRecField VInductDecl.parseRecFieldAux
    simp only [hd, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    exact v2Obs_parseRecFieldAux_shift vd fi [d] [] b hrec

/-- Honest WHNF positivity-reflection callee spec for `lk_v2_ind_tc_whnf(st, cur)` inside
`lk_v2_ind_check_positivity`: when `cur` translates to `curV` at field depth `curFi`, any
non-null WHNF result `w` in `v2IndTcPost` satisfies `vd0.IsPosField curFi wV →
vd0.IsPosField curFi curV` (satisfied directly whenever `cur` is in WHNF so `wV = curV`,
avoiding the vacuous universal `IsDefEqCastB` reflection!). -/
@[expose] def v2ObsWhnfPosSpec (envInd : Spec.VEnv) (lkenvTmp : LkEnv) (lps : List LkName)
    (vd0 : VInductDecl) (rt pool : BitVec 64) : Spec [i64, i64] [i64] :=
  fun (st, cur, ()) m Q _ =>
    ∃ (envRaw stRaw lh ln : BitVec 64) (te : BitVec 32)
      (H : LkHeapMap) (ext : AllocMap) (envData : LkDecodeEnvData) (td : LkDecodeTcStateData)
      (lctxN : List (BitVec 64)) (rest : Bag) (Δ : VLCtx) (curE : LkExpr) (curV : VExpr)
      (curFi : Nat) (F : Mem 64 → Prop),
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN rest F m ∧
      LiveExprIn H cur curE ∧
      HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))) cur ∧
      TrExprS envInd lkenvTmp lps Δ curE curV ∧
      ∀ (w : BitVec 64) (m1 : Mem 64),
        (w ≠ 0#64 → ∀ (te1 : BitVec 32) (H1 : LkHeapMap) (ext1 : AllocMap)
            (td1 : LkDecodeTcStateData) (wE : LkExpr) (wV : VExpr),
          v2IndTcPost st rt pool envRaw stRaw lh ln w te1 H H1 ext ext1 envData td1 lctxN
            rest F m1 →
          LiveExprIn H1 w wE → TrExprS envInd lkenvTmp lps Δ wE wV →
          vd0.IsPosField curFi wV → vd0.IsPosField curFi curV) →
        Q (w, ()) m1

end

/-! ## 2. Compiled `v2IndPosTail` & `v2IndPosLoop` Walkers (ZERO `hSpecTriv`!) -/

private def v2ObsPosNgPost (st ngBase : BitVec 64) (m : Mem 64) : Prop :=
  ∃ ngEnd Rng, ngBase.toNat ≤ ngEnd.toNat ∧ (cell64 (st + 200#64) ngEnd ⋆ Rng) m

private theorem v2Obs_posMem_ngGe {st pool nparams indName indConst ngPfx ngBase ngIdx nindices :
    BitVec 64} {par ta : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (hge : ngBase.toNat ≤ ngIdx.toNat)
    (hm : ∃ Rng, (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices
      par ta F ⋆ Rng) m) : v2ObsPosNgPost st ngBase m := by
  obtain ⟨Rng, hm⟩ := hm
  unfold v2IndPosExtraMem sfNameGenMem at hm
  rw [BitVec.add_assoc st 192#64 8#64, show (192#64 : BitVec 64) + 8#64 = 200#64 by decide] at hm
  exact ⟨ngIdx, _, hge, by fperm hm⟩

private theorem v2Obs_posTail_walk {Γc : Env}
    {st rt pool envRaw stRaw lh ln sh sn cur steps : BitVec 64} {te rc : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN lctxNSav : List (BitVec 64)} {Rrest : Bag} {F Qmem : Mem 64 → Prop} {m : Mem 64}
    {P : Prop}
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hSav : LiveLctxChainMemSafe H lctxNSav sh)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) Rrest)) F m)
    (hMem : ∀ m', (∃ Rng, (F ⋆ Rng) m') → Qmem m')
    (hOk : (steps.ult 256#64 = true ∧ rc = 0#32) → P) :
    v2IndPosTail Γc st rt sh sn (fun r m' => (r.1 = 0#32 → P) ∧ Qmem m') cur steps rc m := by
  let rc1 : BitVec 32 := if ¬ (steps.ult 256#64 = true) ∧ rc = 0#32 then 13#32 else rc
  have hRc1 : rc1 = 0#32 → P := fun h0 => by
    by_cases hc : ¬ (steps.ult 256#64 = true) ∧ rc = 0#32
    · simp only [rc1, hc] at h0; exact absurd h0 (by decide)
    · simp only [rc1, hc, ↓reduceIte] at h0
      have hult : steps.ult 256#64 = true := Classical.byContradiction fun hn => hc ⟨hn, h0⟩
      exact hOk ⟨hult, h0⟩
  have hRestore : ∀ (H1 : LkHeapMap) (m1 : Mem 64),
      LiveLctxChainMemSafe H1 lctxNSav sh →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H1 ext envData td lctxN
        (bagAdd (v2BagOfOptPtr sh) Rrest) F m1 →
      v2Rd64 (st + 168#64) (fun oldH =>
        v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
          (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ())
            (fun _ m4 => (rc1 = 0#32 → P) ∧ Qmem m4)))) m1 := by
    intro H1 m1 _ hPre1
    obtain ⟨_, _, _, _, _, _, _, hLc1, hInv1, hSp1, _, hm1⟩ := hPre1
    have hLhNe : lh ≠ 0#64 := (v2_pos_lctx_live_info hLc1).1
    have hm1Sp : (cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
         td.mem (H1, ext) stRaw rt pool envRaw ⋆ envData.mem (H1, ext) envRaw ⋆
         cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
         cell64 (st + 184#64) pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)) m1 := by
      unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm1
      rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
        show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
        show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm1
      fperm hm1
    refine ⟨lh, _, by fperm hm1Sp, ⟨lh, _, by fperm hm1Sp, fun m2 hm2 => ?_⟩⟩
    refine ⟨ln, _, by fperm hm2, fun m3 hm3 => ?_⟩
    have hInvD : v2HeapInv H1 (rcAdd1 (bagAdd td.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr sh) Rrest))) lh) := by
      have hEq : rcAdd1 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr sh) Rrest))) lh =
          bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr sh) Rrest))) := by
        funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLhNe]
        simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv1
    have hDomLctx : ∀ q mx,
        v2IndTcOuterMem st rt pool envRaw stRaw sh sn te F mx →
        (∀ m0, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te F m0 → q ∈ m0) → q ∈ mx :=
      fun q mx hmx h0 =>
        v2Obs_cell64_dom_eq (st + 168#64) lh sh
          (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
            cell64 (st + 176#64) sn ⋆ cell64 (st + 184#64) pool ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F) mx
          (by unfold v2IndTcOuterMem sfLocalCtxMem at hmx
              rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hmx; fperm hmx)
          fun mA hmA =>
          v2Obs_cell64_dom_eq (st + 176#64) ln sn
            (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
              cell64 (st + 168#64) lh ⋆ cell64 (st + 184#64) pool ⋆
              sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F) mA
            (by fperm hmA) fun mB hmB => h0 mB (by
              unfold v2IndTcOuterMem sfLocalCtxMem
              rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]; fperm hmB)
    have hSp3 := v2Obs_extSplit_dom_eq hSp1 hDomLctx
    have hFr3 : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw sh sn te H1 ext envData
        td F) := fun q c hq mx hmx =>
      v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool) hSp3 q c hq mx
        (by unfold v2IndTcSliceMem at hmx; fperm hmx)
    have hm3Tz : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw sh sn te H1 ext envData td F) m3 := by
      unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem
      rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
        show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
        show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]; fperm hm3
    exact ⟨_, hDec (rt, lh, ()) m3 _ _ (v2HeapInv_dec hFr3 hInvD hm3Tz fun _ _ m4 _ _ _ hm4 =>
      ⟨hRc1, hMem m4 ⟨_, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm4; fperm hm4⟩⟩),
      fun _ _ h => h⟩
  unfold v2IndPosTail
  by_cases hc0 : cur ≠ 0#64
  · rw [ite_eq_left hc0]
    refine ⟨_, v2_pos_dec_extra_step hDec hc0 hPre fun _ H1 m1 hle hPre1 => ?_, fun _ _ h => h⟩
    have hSav1 : LiveLctxChainMemSafe H1 lctxNSav sh := by
      cases hSav with
      | nil => exact .nil
      | cons hnin hc hEnt hRest =>
        exact liveLctxChainMemSafe_mono_on hle (heapClosed_reach H _)
          (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
            simp only [bagSingle, ↓reduceIte]; omega)) (.cons hnin hc hEnt hRest)
    exact hRestore H1 m1 hSav1 hPre1
  · rw [ite_eq_right hc0]
    have hcEq : cur = 0#64 := Classical.not_not.mp hc0
    subst hcEq
    have hBagEq : bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr sh) Rrest) =
        bagAdd (v2BagOfOptPtr sh) Rrest := by
      funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
    exact hRestore H m hSav (hBagEq ▸ hPre)

private theorem v2Obs_indTcWhnf_step_deq {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lh ln e : BitVec 64} {tmpErr : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {lps : List LkName} {Δ : VLCtx}
    {eE : LkExpr} {eV : VExpr}
    {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {F : Mem 64 → Prop} {m : Mem 64} {Γc : Env}
    (hCal : V2IndObsStage1Callees InBound budSub env oc lkenv rt pool lps okInd okV invH lctxOk Γc)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext envData td lctxN rest F m)
    (hLctx : lctxOk H lctxN lh Δ)
    (hLive : LiveExprIn H e eE)
    (hReach : HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))) e)
    (hLc : lkExprLC eE) (hTr : TrExprS env lkenv lps Δ eE eV)
    (hTyped : ∀ us, us.length = lps.length → okInd us →
      let v := fun i => us.getD i 0
      ∃ A, HasTypeCastB InBound budSub env oc lps.length v Δ.toVCtx eV A) :
    v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, e, ())
      (fun r m' =>
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' envData td'
            lctxN rest F m' ∧
          (r = 0#64 → tmpErr' ≠ 0#32) ∧
          (r ≠ 0#64 → tmpErr' = 0#32 ∧
            ∃ (rE : LkExpr) (rV : VExpr),
              LiveExprIn H' r rE ∧ lkExprLC rE ∧ TrExprS env lkenv lps Δ rE rV ∧
              ∀ us, us.length = lps.length → okInd us →
                let v := fun i => us.getD i 0
                ∃ A, IsDefEqCastB InBound budSub env oc lps.length v Δ.toVCtx eV rV A)) m := by
  have hCal' := hCal
  obtain ⟨hMono, hAll, ⟨⟨us0, hus0L, hus0Ok⟩, hOkV, hTcAll⟩,
    _, _, _, _, _, _, _, _, _, _, hWrapW, hSafeW, _, _, _, _, _, _, _, _, _, _, _,
    hCohAll, _, _, _, hAllocBr⟩ := hCal'
  have hConj : v2ObsEnvConj Γc := v2ObsEnvAll_to_conj hMono hAll
  have hSafe : Γc "lk_v2_ind_tc_whnf" [i64, i64] [i64] (st, e, ()) m
      (fun r m' => ∃ tmpErr' H' ext' td',
        v2IndTcPost st rt pool envRaw stRaw lh ln r.1 tmpErr' H H' ext ext' envData td'
          lctxN rest F m' ∧
        (r.1 = 0#64 → tmpErr' ≠ 0#32) ∧
        (r.1 ≠ 0#64 → tmpErr' = 0#32 ∧ ∃ rE, LiveExprIn H' r.1 rE))
      (fun _ _ _ _ => False) :=
    hSafeW (st, e, ()) m _ _
      ⟨envRaw, stRaw, lh, ln, tmpErr, H, ext, envData, td, lctxN, rest, eE, F,
       hPre, hLive, hReach,
       fun r te' H' ext' td' m' hp h0 hne => ⟨te', H', ext', td', hp, h0, hne⟩⟩
  let Rall := bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hfp : UnivTcDefEqDeltaWpBase.LiveFootprint H (HeapReach H (rcSupp Rall)) :=
    UnivTcDefEqDeltaWpBase.liveFootprint_reach hPre.2.2.2.2.2.2.2.2.1.1.2.1
      hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.2.2
  have hReachAll : HeapReach H (rcSupp Rall) e :=
    heapReach_mono_roots (fun q hq => by simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega) hReach
  have hSem : Γc "lk_v2_ind_tc_whnf" [i64, i64] [i64] (st, e, ()) m
      (fun r m' => r.1 ≠ 0#64 →
        ∀ (H' : LkHeapMap) (rE : LkExpr), LkLiveHeapInv rt H' m' → LiveExprIn H' r.1 rE →
          lkExprLC rE ∧ ∃ rV, TrExprS env lkenv lps Δ rE rV ∧
            ∀ us, us.length = lps.length → okInd us →
              let v := fun i => us.getD i 0
              ∃ A, IsDefEqCastB InBound budSub env oc lps.length v Δ.toVCtx eV rV A)
      (fun _ _ _ _ => False) := by
    have hmCells : (cell (t := i32) (st + 164#64) tmpErr ⋆ cell64 (st + 16#64) envRaw ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
         td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆
         cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)) m := by
      have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm
    refine hWrapW (st, e, ()) m _ _ (by
      dsimp only [v2IndTcWhnfSpec]
      refine v2Obs_tcExprWrap_build (P_res := fun r m' =>
        ∀ (H' : LkHeapMap) (rE : LkExpr), LkLiveHeapInv rt H' m' → LiveExprIn H' r rE →
          lkExprLC rE ∧ ∃ rV, TrExprS env lkenv lps Δ rE rV ∧
            ∀ us, us.length = lps.length → okInd us →
              let v := fun i => us.getD i 0
              ∃ A, IsDefEqCastB InBound budSub env oc lps.length v Δ.toVCtx eV rV A)
        hmCells fun m0 hm0 => ?_
      have hPre0 : v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H ext envData td lctxN rest F
          m0 := by
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, _, _⟩ := hPre
        have hSp0 := v2Obs_extSplit_tmpErr_upd (te2 := 0#32) a10
        refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, hSp0,
          fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool)
            hSp0 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
          by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm0⟩
      refine v2Call1_mono (hAllocBr hPre0 hLctx) fun tc m1 ⟨hTc0, hTcNe⟩ => ⟨hTc0, fun htcNe => ?_⟩
      obtain ⟨hInvUs, hFreeOf⟩ := hTcNe htcNe
      let ι := { us : List Nat // us.length = lps.length ∧ okInd us }
      haveI : Nonempty ι := ⟨⟨us0, hus0L, hus0Ok⟩⟩
      have hEach : ∀ i : ι,
          Γc "lk_tc_whnf" [i64, i64] [i64] (tc, e, ()) m1
            (fun (r, ()) m2 =>
              ∃ H_tc Fr, invH (fun j => i.1.getD j 0) tc H_tc Fr Δ lps 128 m2 ∧
                (r ≠ 0#64 → ∃ rE rV A, LiveExprIn H_tc r rE ∧ lkExprLC rE ∧
                  TrExprS env lkenv lps Δ rE rV ∧
                  IsDefEqCastB InBound budSub env oc lps.length (fun j => i.1.getD j 0)
                    Δ.toVCtx eV rV A))
            (fun _ _ _ _ => False) := fun i => by
        obtain ⟨Fr, hInv0⟩ := hInvUs i.1 i.2.1 i.2.2
        obtain ⟨hmE, hTc⟩ := hTcAll i.1 i.2.1 i.2.2
        obtain ⟨A0, hTy0⟩ := hTyped i.1 i.2.1 i.2.2
        have hW := (hTc tc).1.1 (X := fun _ _ _ _ => False) (Nat.le_refl 128) hOkV hInv0 hfp
          hReachAll ⟨eE, hLive, hLc, hCohAll i.1 i.2.1 i.2.2 Δ eE, hTr⟩ hTy0
        refine hMono _ _ _ _ _ _ _ _ ?_ hW
        rintro ⟨r, ⟨⟩⟩ m2 ⟨H_tc, _, hInv2, hrOk⟩
        refine ⟨H_tc, Fr, hInv2, fun hrNe => ?_⟩
        obtain ⟨_, rV, ⟨rE, hrL, hrLc, _, hrTr⟩, hDeq⟩ := hrOk hrNe
        exact ⟨rE, rV, A0, hrL, hrLc, hrTr, hDeq⟩
      refine ⟨_, hAll (ι := ι) hEach, fun ⟨r, ⟨⟩⟩ m2 hall => ?_⟩
      obtain ⟨H_tc0, Fr0, hInv20, hOk0⟩ := hall ⟨us0, hus0L, hus0Ok⟩
      obtain ⟨te, R2, hmTe, hFree⟩ := hFreeOf r m2 13#32 ⟨us0, H_tc0, Fr0, hus0L, hus0Ok, hInv20⟩
      refine ⟨te, R2, hmTe, v2Call_mono hFree fun _ m3 ⟨hBad, hPres⟩ =>
        ⟨hBad, fun hGood H' rE hLh' hrL' => ?_⟩⟩
      have hrNe : r ≠ 0#64 := fun h => hGood (Or.inl h)
      obtain ⟨rE0, rV0, _, hrL0, hrLc0, hrTr0, _⟩ := hOk0 hrNe
      have hEqE : rE = rE0 := hPres hGood us0 _ _ hus0L hus0Ok hInv20 rE0 hrL0 H' rE hLh' hrL'
      subst hEqE
      refine ⟨hrLc0, rV0, hrTr0, fun us hlen hok => ?_⟩
      obtain ⟨H_tcI, FrI, hInv2I, hOkI⟩ := hall ⟨us, hlen, hok⟩
      obtain ⟨rEI, rVI, AI, hrLI, _, hrTrI, hDeqI⟩ := hOkI hrNe
      have hEqI : rE = rEI := hPres hGood us _ _ hlen hok hInv2I rEI hrLI H' rE hLh' hrL'
      subst hEqI
      obtain ⟨hmE, _⟩ := hTcAll us hlen hok
      have hEqV := hmE.metaCast.tr_defeq (p := 0#64) trivial
        (LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound.VLCtxDefEqCastB.refl Δ) hrTrI hrTr0
        ((hCohAll us hlen hok Δ rE).top rVI rV0 hrTrI hrTr0)
        (IsDefEqCastB.trans (.symm hDeqI) hDeqI)
      exact ⟨AI, IsDefEqCastB.trans hDeqI hEqV⟩)
  refine ⟨_, hConj hSafe hSem, fun ⟨r, ⟨⟩⟩ m' ⟨⟨te', H', ext', td', hp, h0, hne⟩, hsem⟩ =>
    ⟨te', H', ext', td', hp, h0, fun hrNe => ?_⟩⟩
  obtain ⟨hte0, rE, hrL⟩ := hne hrNe
  have hPre' := v2Obs_tcPost_to_tcPre hPre.1 hPre.2.1 hPre.2.2.1 hp
  have hLh' : LkLiveHeapInv rt H' m' :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hPre'.2.2.2.2.2.2.2.2.2.2.2)
      hPre'.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  obtain ⟨hLc', rV, hTr', hDeq'⟩ := hsem hrNe H' rE hLh' hrL
  exact ⟨hte0, rE, rV, hrL, hLc', hTr', hDeq'⟩

private theorem v2Obs_posLoop_mono {Γc : Env} {st rt sh sn : BitVec 64} :
    ∀ (n : Nat) (Q1 Q2 : Post [i32]) (c0 s0 : BitVec 64) (r0 : BitVec 32) (mx : Mem 64),
      (∀ r my, Q1 r my → Q2 r my) →
      v2IndPosLoop Γc st rt (v2IndPosTail Γc st rt sh sn Q1) n c0 s0 r0 mx →
      v2IndPosLoop Γc st rt (v2IndPosTail Γc st rt sh sn Q2) n c0 s0 r0 mx := by
  have hTailMono : ∀ (Q1 Q2 : Post [i32]) (c0 s0 : BitVec 64) (r0 : BitVec 32) (mx : Mem 64),
      (∀ r my, Q1 r my → Q2 r my) →
      v2IndPosTail Γc st rt sh sn Q1 c0 s0 r0 mx →
      v2IndPosTail Γc st rt sh sn Q2 c0 s0 r0 mx := fun Q1 Q2 c0 s0 r0 mx imp ht => by
    unfold v2IndPosTail at ht ⊢; dsimp only at ht ⊢
    let rc1 : BitVec 32 := if ¬ (s0.ult 256#64 = true) ∧ r0 = 0#32 then 13#32 else r0
    have hR : ∀ my,
        v2Rd64 (st + 168#64) (fun oldH =>
          v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
            (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => Q1 (rc1, ()))))) my →
        v2Rd64 (st + 168#64) (fun oldH =>
          v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
            (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => Q2 (rc1, ()))))) my :=
      fun my h => v2Rd64_mono h fun _ _ h => v2Wr64_mono h fun _ h =>
        v2Wr64_mono h fun _ h => v2Call_mono h fun _ _ hq => imp _ _ hq
    exact v2Obs_if_mono ht (fun _ h => v2Call_mono h fun _ _ h => hR _ h) fun _ h => hR _ h
  intro n; induction n with
  | zero =>
    intro Q1 Q2 c0 s0 r0 mx imp ⟨h1, h2⟩
    exact ⟨h1, hTailMono Q1 Q2 c0 s0 r0 mx imp h2⟩
  | succ n ihn =>
    intro Q1 Q2 c0 s0 r0 mx imp hl
    unfold v2IndPosLoop at hl ⊢
    exact v2Obs_if_mono hl (fun _ h =>
      v2Call1_mono h fun _ _ h => v2Call_mono h fun _ _ h =>
      v2Obs_if_mono h (fun _ h => v2Rd32_mono h fun _ _ h =>
        hTailMono _ _ _ _ _ _ imp h) fun _ h =>
      v2Rd64_mono h fun _ _ h => v2Rd64_mono h fun _ _ h =>
      v2Call1_mono h fun _ _ h =>
      v2Obs_if_mono h (fun _ h => hTailMono _ _ _ _ _ _ imp h) fun _ h =>
      v2Obs_if_mono h (fun _ h => hTailMono _ _ _ _ _ _ imp h) fun _ h =>
      v2Call1_mono h fun _ _ h =>
      v2Obs_if_mono h (fun _ h =>
        v2Rd64_mono h fun _ _ h => v2Rd64_mono h fun _ _ h =>
        v2Call1_mono h fun _ _ h => v2Call1_mono h fun _ _ h =>
        v2Obs_if_mono h (fun _ h => hTailMono _ _ _ _ _ _ imp h) fun _ h =>
        v2Obs_if_mono h (fun _ h => hTailMono _ _ _ _ _ _ imp h) fun _ h =>
        v2Call1_mono h fun _ _ h =>
        v2Obs_if_mono h (fun _ h => hTailMono _ _ _ _ _ _ imp h) fun _ h =>
        v2Call1_mono h fun _ _ h => v2Call1_mono h fun _ _ h =>
        v2Call_mono h fun _ _ h => v2Call_mono h fun _ _ h =>
        v2Obs_if_mono h (fun _ h => hTailMono _ _ _ _ _ _ imp h) fun _ h =>
        ihn Q1 Q2 _ _ _ _ imp h)
      fun _ h => v2Call1_mono h fun _ _ h => hTailMono _ _ _ _ _ _ imp h)
      fun _ h => hTailMono Q1 Q2 c0 s0 r0 mx imp h

private theorem v2Obs_posLoop_nonPi_step
    {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envRaw stRaw sh sn lh ln nparams indName indConst ngPfx ngIdx nindices w
      steps : BitVec 64} {te1 : BitVec 32}
    {par ta lctxN lctxNSav : List (BitVec 64)} {H2 : LkHeapMap} {ext1 : AllocMap}
    {envData : LkDecodeEnvData} {td1 : LkDecodeTcStateData} {rest : Bag}
    {lps parFids : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {resLvl : VLevel} {isKB hasLEB : Bool}
    {Δ : VLCtx} {wE : LkExpr} {curV wV : VExpr} {curFi : Nat}
    {F : Mem 64 → Prop} {m3 : Mem 64} {Γc : Env}
    (hPosHelp : V2IndObsPosHelperCallees Γc)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hEqvH : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec)
    (hNonLit : lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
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
    (hPosOfW :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      vd0.IsPosField curFi wV → vd0.IsPosField curFi curV)
    (hNd : lps.Nodup) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParLen : nparams.toNat = params.length) (hIdxLen : nindices.toNat = indices.length)
    (hparL : par.length = 16) (htaL : ta.length = 32) (hFidsL : parFids.length = nparams.toNat)
    (hAllLam : ∀ entry ∈ Δ.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False)
    (hParLu : ∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
      Δ.lookupFVar (parFids[j]'hjf) = some (.bvar (curFi + (nparams.toNat - 1 - j))))
    (hSav2 : LiveLctxChainMemSafe H2 lctxNSav sh)
    (hwL2 : LiveExprIn H2 w wE)
    (hwR2a : HeapReach H2 (rcSupp (bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) w)
    (hIndNm2 : LiveNameIn H2 indName lkIt.name)
    (hIndNmR2a : HeapReach H2 (rcSupp (bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) indName)
    (hIc2 : LiveExprIn H2 indConst (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR2 : HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indConst)
    (hParLive2 : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
      LiveExprIn H2 (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (par[j]'hjl))
    (hwTr :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps Δ wE wV)
    {ngBase : BitVec 64} (hngGe : ngBase.toNat ≤ ngIdx.toNat)
    (hPre3 : v2IndTcPre st rt pool envRaw stRaw lh ln te1 H2 ext1 envData td1 lctxN
      (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta F) m3) :
    let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
    let vd0 : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt0], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    v2Call1 Γc "lk_v2_ind_is_valid_app" [i64, i64, i64] i32 (st, w, 0#64, ())
      (fun vid => v2IndPosTail Γc st rt sh sn
        (fun r m' => (r.1 = 0#32 → vd0.IsPosField curFi curV) ∧ v2ObsPosNgPost st ngBase m')
        w steps (if vid = 2#32 then 15#32 else if vid = 0#32 then 13#32 else 0#32)) m3 := by
  dsimp only
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let envInd := vd0.addIndTypes env
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let Rall2 := bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
    (bagAdd (v2BagOfOptPtr w) Rkeep)))
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, hInv2, b10, _, hm3⟩ := hPre3
  let Fva := td1.mem (H2, ext1) stRaw rt pool envRaw ⋆ envData.mem (H2, ext1) envRaw ⋆
    cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te1 ⋆
    sfLocalCtxMem (st + 168#64) lh ln pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F
  have hTaDomEq : ∀ (ta' : List (BitVec 64)), ta'.length = 32 →
      ∀ q mA, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te1
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta' F) mA →
      (∀ m0, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te1
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta F) m0 →
          q ∈ m0) → q ∈ mA := by
    intro ta' hta'L q mA hmA h0
    have hArrDom : ∀ (a : BitVec 64) (xs ys : List (BitVec 64)) (R : Mem 64 → Prop)
        (mx : Mem 64), xs.length = ys.length → (array64 a xs ⋆ R) mx →
        (∀ m0, (array64 a ys ⋆ R) m0 → q ∈ m0) → q ∈ mx := by
      intro a xs; induction xs generalizing a with
      | nil =>
        intro ys R mx hl hmx hy; cases ys with
        | nil => exact hy mx hmx
        | cons _ _ => simp at hl
      | cons x xs ihx =>
        intro ys R mx hl hmx hy; cases ys with
        | nil => simp at hl
        | cons y ys =>
          rw [array64_cons] at hmx
          exact v2Obs_cell64_dom_eq a y x (F := array64 (a + 8#64) xs ⋆ R) mx (by fperm hmx)
            fun m1 hm1 => ihx (a + 8#64) ys (cell64 a y ⋆ R) m1 (by simpa using hl)
              (by fperm hm1) fun m2 hm2 => hy m2 (by rw [array64_cons]; fperm hm2)
    exact hArrDom (st + 2096#64) ta' ta _ mA (by omega)
      (by unfold v2IndTcOuterMem v2IndPosExtraMem at hmA; fperm hmA)
      fun m0 hm0 => h0 m0 (by unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hm0)
  have hFrVa : ∀ ta' : List (BitVec 64), ta'.length = 32 →
      LkExtFramed ext1 (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
        cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
        array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta' ⋆ Fva) :=
    fun ta' hta'L q c hq mx hmx =>
      v2ExtFramed_of_split (H := H2) (rt := rt) (pool := pool)
        (v2Obs_extSplit_dom_eq b10 (hTaDomEq ta' hta'L)) q c hq mx (by
          unfold v2IndTcOuterMem v2IndPosExtraMem; dsimp only [Fva] at hmx; fperm hmx)
  have hmVa : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆ cell64 st rt ⋆
      cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
      cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
      cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
      array64 (st + 2096#64) ta ⋆ Fva) m3 := by
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm3; dsimp only [Fva]; fperm hm3
  refine v2Call1_mono (v2Obs_validApp_walk hPosHelp hEqvH hnpLe hniLe hparL htaL hFidsL
    hInv2 hwL2 hwR2a hIc2
    (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hIcR2)
    hIndNm2 hIndNmR2a
    (fun j hj hjl =>
      ⟨(hParLive2 j hj hjl (by omega)).1,
       heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
         (hParLive2 j hj hjl (by omega)).2⟩)
    hFrVa hmVa) fun vid m5 ⟨⟨ta5, hta5L, hm5⟩, hvidR, hvidOk⟩ => ?_
  have hPre5 : v2IndTcPre st rt pool envRaw stRaw lh ln te1 H2 ext1 envData td1 lctxN
      (bagAdd (v2BagOfOptPtr w) Rkeep)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta5 F) m5 :=
    ⟨b1, b2, b3, b4, b5, b6, b7, b8, hInv2, v2Obs_extSplit_dom_eq b10 (hTaDomEq ta5 hta5L),
     fun q c hq mx hmx => hFrVa ta5 hta5L q c hq mx (by
       unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hmx; dsimp only [Fva]; fperm hmx),
     by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; dsimp only [Fva] at hm5; fperm hm5⟩
  refine v2Obs_posTail_walk hDec hSav2 hPre5 (fun _ => v2Obs_posMem_ngGe hngGe) fun ⟨_, hrc0⟩ => ?_
  have hvid1 : vid = 1#32 := by
    rcases hvidR with rfl | rfl | rfl
    · simp at hrc0
    · rfl
    · simp at hrc0
  obtain ⟨idxEs, hIdxELen, hwEqApp, hIdxNoOcc⟩ := hvidOk hvid1
  have hwTrApp : TrExprS envInd lkenvTmp lps Δ
      (v2Obs_lkMkAppN (.const lkIt.name (lps.map LkLevel.param))
        (parFids.map LkExpr.fvar ++ idxEs)) wV := hwEqApp ▸ hwTr
  have ⟨idxVs, hIdxVLen, hwVEq, hIdxVTr⟩ :
      ∃ idxVs : List VExpr, idxVs.length = idxEs.length ∧
        wV = VExpr.apps (.const vIt0.name vd0.indLvls)
          (VExpr.bvars params.length curFi ++ idxVs) ∧
        ∀ j (h1 : j < idxEs.length) (h2 : j < idxVs.length),
          TrExprS envInd lkenvTmp lps Δ (idxEs[j]'h1) (idxVs[j]'h2) := by
    have hInv : ∀ (fn : LkExpr) (as : List LkExpr) (eV : VExpr),
        TrExprS envInd lkenvTmp lps Δ (v2Obs_lkMkAppN fn as) eV →
        ∃ fnV asV, asV.length = as.length ∧ eV = VExpr.apps fnV asV ∧
          TrExprS envInd lkenvTmp lps Δ fn fnV ∧
          ∀ j (h1 : j < as.length) (h2 : j < asV.length),
            TrExprS envInd lkenvTmp lps Δ (as[j]'h1) (asV[j]'h2) := by
      intro fn as; induction as generalizing fn with
      | nil => intro eV h; exact ⟨eV, [], rfl, rfl, h, fun _ h1 => nomatch h1⟩
      | cons a as iha =>
        intro eV h
        obtain ⟨faV, asV, hlen, heq, hfa, hall⟩ := iha (.app fn a) eV h
        cases hfa with
        | app hfn ha =>
          rename_i fnV aV
          refine ⟨fnV, aV :: asV, by simp [hlen], by simpa [VExpr.apps] using heq, hfn,
            fun j h1 h2 => ?_⟩
          cases j with
          | zero => exact ha
          | succ j' => exact hall j' (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
    obtain ⟨fnV, allVs, hAllL, heqV, hFnTr, hAllTr⟩ := hInv _ _ _ hwTrApp
    have hFnEq : fnV = .const vIt0.name vd0.indLvls := by
      cases hFnTr with
      | const hl =>
        rw [v2Obs_lkLevelsToVLevels_params hNd] at hl; injection hl with hlEq; rw [← hlEq]; rfl
    have hParLenAll : params.length ≤ allVs.length := by
      rw [hAllL, List.length_append, List.length_map, hFidsL, hParLen]; omega
    have hTakeEq : allVs.take params.length = VExpr.bvars params.length curFi := by
      apply List.ext_getElem (by rw [List.length_take, VExpr.bvars_length]; omega)
      intro j hj1 hj2
      have hjP : j < params.length := by rw [VExpr.bvars_length] at hj2; exact hj2
      have hTrJ := hAllTr j (by rw [List.length_append, List.length_map, hFidsL]; omega) (by omega)
      rw [List.getElem_append_left (by simp [hFidsL]; omega), List.getElem_map] at hTrJ
      cases hTrJ with
      | fvar hlu =>
        rw [hParLu j (by omega) (by omega)] at hlu; injection hlu with hbv
        rw [List.getElem_take, ← hbv]
        have hBvGet : ∀ (n off k : Nat) (hk : k < n),
            (VExpr.bvars n off)[k]'(by rw [VExpr.bvars_length]; exact hk) =
              .bvar (off + (n - 1 - k)) := by
          intro n; induction n with
          | zero => intro _ _ hk; exact absurd hk (Nat.not_lt_zero _)
          | succ n ihn =>
            intro off k hk; cases k with
            | zero => simp [VExpr.bvars]
            | succ k' =>
              simp only [VExpr.bvars, List.getElem_cons_succ,
                ihn off k' (Nat.lt_of_succ_lt_succ hk)]
              congr 1; omega
        rw [hBvGet params.length curFi j hjP, hParLen]
    refine ⟨allVs.drop params.length, by
      rw [List.length_drop, hAllL, List.length_append, List.length_map, hFidsL, hParLen]; omega,
      ?_, fun j h1 h2 => ?_⟩
    · rw [heqV, hFnEq, ← hTakeEq, List.take_append_drop]
    · have hTrJ := hAllTr (params.length + j)
        (by rw [List.length_append, List.length_map, hFidsL, hParLen]; omega)
        (by rw [hAllL, List.length_append, List.length_map, hFidsL, hParLen]; omega)
      rw [List.getElem_append_right (by rw [List.length_map, hFidsL, hParLen]; omega)] at hTrJ
      have hSub : params.length + j - (parFids.map LkExpr.fvar).length = j := by
        rw [List.length_map, hFidsL, hParLen]; omega
      simp only [hSub] at hTrJ; simpa [List.getElem_drop] using hTrJ
  have hIdxVNoOcc : ∀ idx ∈ idxVs, vd0.hasIndOcc idx = false := by
    intro idx hidx; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hidx
    have hjE : j < idxEs.length := by omega
    exact v2Obs_hasIndOcc_of_noOcc (decl := vd0) rfl hNonLit
      (fun htr hno hpr => hProjNoOcc htr hno hpr)
      (v2Obs_lctxNoIndOcc_of_allLam hAllLam) (hIdxVTr j hjE hj)
      (hIdxNoOcc (idxEs[j]'hjE) (List.getElem_mem hjE))
  have hPosW : vd0.IsPosField curFi wV := by
    rw [hwVEq]
    have hRec0 := v2Obs_isPosField_of_recTele (vd := vd0) (vIt := vIt0) (fi := curFi)
      (xs := []) (recIdxs := idxVs) rfl (fun _ h => nomatch h)
      (by dsimp only [vIt0]; omega) hIdxVNoOcc
    simpa [VExpr.foralls, VInductDecl.numParams, vd0] using hRec0
  exact hPosOfW hPosW

private theorem v2Obs_posLoop_pi_step {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st envRaw stRaw sh sn lh ln nparams indName indConst ngPfx ngIdx nindices w
      steps : BitVec 64} {te1 : BitVec 32}
    {par ta lctxN lctxNSav : List (BitVec 64)} {H2 : LkHeapMap} {ext1 : AllocMap}
    {envData : LkDecodeEnvData} {td1 : LkDecodeTcStateData} {rest : Bag}
    {lps parFids : List LkName} {lkIt : LkInductiveType} {pfxNm : LkName}
    {params indices : List VExpr} {resLvl : VLevel} {okInd : List Nat → Prop}
    {okV : List LkName → Prop} {isKB hasLEB : Bool}
    {invHInd : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOkInd : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {k curFi : Nat} {Δ : VLCtx} {un : LkName} {domW bdW : LkExpr} {bi : LkBinderInfo}
    {curV domWV bdWV : VExpr} {F : Mem 64 → Prop} {m3 : Mem 64} {Γc : Env}
    (hPosHelp : V2IndObsPosHelperCallees Γc)
    (hS1Cal :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      V2IndObsStage1Callees InBound (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env) oc
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩))
        rt pool lps okInd okV invHInd lctxOkInd Γc)
    (hNonLit : lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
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
    (hPosOfW :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      vd0.IsPosField curFi (.forallE domWV bdWV) → vd0.IsPosField curFi curV)
    (hst192 : st + 192#64 ≠ 0#64) (hSteps : steps.toNat + (k + 1) = 256)
    (hngB : ngIdx.toNat + (k + 1) ≤ 0xFFFFFFFF) (htaL : ta.length = 32)
    (hw0b : w ≠ 0#64) (hwL2 : LiveExprIn H2 w (.forallE un domW bdW bi))
    (hwLc : lkExprLC (.forallE un domW bdW bi))
    (hwR2a : HeapReach H2 (rcSupp (bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) w)
    (hDomWTr :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps Δ domW domWV)
    (hBdWTr :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps
        (Δ.pushLam none domWV) bdW bdWV)
    (hwDeq :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ us, us.length = lps.length → okInd us →
        ∃ A, IsDefEqCastB InBound (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env) oc
          lps.length (fun i => us.getD i 0) Δ.toVCtx curV (.forallE domWV bdWV) A)
    (hAllLam : ∀ entry ∈ Δ.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False)
    (hParLu : ∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
      Δ.lookupFVar (parFids[j]'hjf) = some (.bvar (curFi + (nparams.toNat - 1 - j))))
    (hLctx2 : lctxOkInd H2 lctxN lh Δ) (hSav2 : LiveLctxChainMemSafe H2 lctxNSav sh)
    (hPfx2 : LiveNameIn H2 ngPfx pfxNm) (hIndNm2 : LiveNameIn H2 indName lkIt.name)
    (hIndNmR2 : HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indName)
    (hIndNmR2a : HeapReach H2 (rcSupp (bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) indName)
    (hIc2 : LiveExprIn H2 indConst (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR2 : HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indConst)
    (hParLive2 : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
      LiveExprIn H2 (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (par[j]'hjl))
    {ngBase : BitVec 64} (hngGe : ngBase.toNat ≤ ngIdx.toNat)
    (hPre3 : v2IndTcPre st rt pool envRaw stRaw lh ln te1 H2 ext1 envData td1 lctxN
      (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta F) m3)
    (ih : ∀ {lh' ln' ngIdx' cur' steps' : BitVec 64} {te' : BitVec 32}
        {ta' lctxN' : List (BitVec 64)} {H' : LkHeapMap} {ext' : AllocMap}
        {td' : LkDecodeTcStateData} {Δ' : VLCtx} {curE' : LkExpr} {curV' : VExpr}
        {curFi' : Nat} {m' : Mem 64},
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
      steps'.toNat + k = 256 → ngBase.toNat ≤ ngIdx'.toNat → ngIdx'.toNat + k ≤ 0xFFFFFFFF →
      ta'.length = 32 → cur' ≠ 0#64 →
      LiveExprIn H' cur' curE' → lkExprLC curE' →
      TrExprS (vd0.addIndTypes env)
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps Δ' curE' curV' →
      (∀ us, us.length = lps.length → okInd us →
        ∃ A, HasTypeCastB InBound (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env) oc
          lps.length (fun i => us.getD i 0) Δ'.toVCtx curV' A) →
      (∀ entry ∈ Δ'.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False) →
      (∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
        Δ'.lookupFVar (parFids[j]'hjf) = some (.bvar (curFi' + (nparams.toNat - 1 - j)))) →
      lctxOkInd H' lctxN' lh' Δ' → LiveLctxChainMemSafe H' lctxNSav sh →
      LiveNameIn H' ngPfx pfxNm → LiveNameIn H' indName lkIt.name →
      HeapReach H' (rcSupp Rkeep) indName →
      LiveExprIn H' indConst (.const lkIt.name (lps.map LkLevel.param)) →
      HeapReach H' (rcSupp Rkeep) indConst →
      (∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
        LiveExprIn H' (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
        HeapReach H' (rcSupp Rkeep) (par[j]'hjl)) →
      v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' envData td' lctxN'
        (bagAdd (v2BagOfOptPtr cur') Rkeep)
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx' nindices par ta' F) m' →
      v2IndPosLoop Γc st rt
        (v2IndPosTail Γc st rt sh sn
          (fun r m' => (r.1 = 0#32 → vd0.IsPosField curFi' curV') ∧ v2ObsPosNgPost st ngBase m'))
        k cur' steps' 0#32 m') :
    let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
    let vd0 : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt0], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    let onDone := v2IndPosTail Γc st rt sh sn
      (fun r m' => (r.1 = 0#32 → vd0.IsPosField curFi curV) ∧ v2ObsPosNgPost st ngBase m')
    v2Rd64 (st + 8#64) (fun pool2 =>
      v2Rd64 (st + 64#64) (fun inm2 =>
        v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (w, 1#32, ()) (fun dom m5 =>
          v2Call1 Γc "lk_v2_ind_has_occ" [i64, i64, i64, i64] i32 (rt, pool2, inm2, dom, ())
            (fun dho m6 =>
              if dho = 2#32 then onDone w steps 15#32 m6
              else if dho ≠ 0#32 then onDone w steps 13#32 m6
              else v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, w, ()) (fun loc m7 =>
                if loc = 0#64 then onDone w steps 15#32 m7
                else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (w, 2#32, ()) (fun bd m8 =>
                  v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, loc, ())
                    (fun nxt m9 =>
                      v2Call Γc "lk_dec" [i64, i64] [i32] (rt, loc, ()) (fun _ m10 =>
                        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, w, ()) (fun _ m11 =>
                          if nxt = 0#64 then onDone 0#64 steps 15#32 m11
                          else v2IndPosLoop Γc st rt onDone k nxt (steps + 1#64) 0#32 m11)
                        m10) m9) m8) m7) m6) m5))) m3 := by
  dsimp only
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let envInd := vd0.addIndTypes env
  let budInd := addIndTypesBudget budSub vd0 okInd
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let Rall2 := bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
    (bagAdd (v2BagOfOptPtr w) Rkeep)))
  have hS1Cal' := hS1Cal
  obtain ⟨_, _, ⟨_, _, hTcAll⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hGet, _, hInst, _, hDec, _, _, _, _, hLctxMono, _, _⟩ := hS1Cal'
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, hInv2, b10, hFr2, hm3⟩ := hPre3
  have hLh3 : LkLiveHeapInv rt H2 m3 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm3 :
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆ _) m3) hInv2.1.2.2.2.2.2.1
  rcases hwL2 with ⟨unP, domP, bdP, hcPi, hUnL, hDomL2, hBdL2⟩
  have ⟨eDom, _, _, hGetDom⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi (k := 1) (by simp) (by simp)
  have ⟨eBd, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi (k := 2) (by simp) (by simp)
  refine ⟨pool, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm3; fperm hm3,
    ⟨indName, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm3; fperm hm3, ?_⟩⟩
  dsimp only
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun d mx => d = domP ∧ mx = m3) hGet
    (hGetDom (by decide) m3 hLh3 _ _ ⟨rfl, rfl⟩)) fun d mx ⟨hdEq, hmx⟩ => ?_
  cases hdEq; cases hmx
  have hDomR2a : HeapReach H2 (rcSupp Rall2) domP := TwoZoneReach.step hwR2a eDom
  refine v2Call1_mono (v2Obs_hasOcc_walk hPosHelp hInv2 hFr2 hIndNm2 hIndNmR2a hDomL2 hDomR2a hm3)
    fun dho m6 ⟨hm6, _, hNoDom⟩ => ?_
  have hPre6 : v2IndTcPre st rt pool envRaw stRaw lh ln te1 H2 ext1 envData td1 lctxN
      (bagAdd (v2BagOfOptPtr w) Rkeep)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta F) m6 :=
    ⟨b1, b2, b3, b4, b5, b6, b7, b8, hInv2, b10, hFr2, hm6⟩
  by_cases hdho2 : dho = 2#32
  · rw [ite_eq_left hdho2]
    exact v2Obs_posTail_walk hDec hSav2 hPre6 (fun _ => v2Obs_posMem_ngGe hngGe)
      fun ⟨_, h0⟩ => absurd h0 (by decide)
  · rw [ite_eq_right hdho2]
    by_cases hdhoNe : dho ≠ 0#32
    · rw [ite_eq_left hdhoNe]
      exact v2Obs_posTail_walk hDec hSav2 hPre6 (fun _ => v2Obs_posMem_ngGe hngGe)
        fun ⟨_, h0⟩ => absurd h0 (by decide)
    · rw [ite_eq_right hdhoNe]
      have hDomNoOcc : vd0.hasIndOcc domWV = false :=
        v2Obs_hasIndOcc_of_noOcc (decl := vd0) rfl hNonLit
          (fun htr hno hpr => hProjNoOcc htr hno hpr)
          (v2Obs_lctxNoIndOcc_of_allLam hAllLam) hDomWTr (hNoDom (Classical.not_not.mp hdhoNe))
      let Rrest6 := bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr sh) rest)
      have hBag6 : bagAdd (v2BagOfOptPtr w) Rkeep = bagAdd (v2BagOfOptPtr ngPfx) Rrest6 := by
        funext q; simp only [Rkeep, Rrest6, bagAdd]; omega
      have hPre6Ng : v2IndTcPre st rt pool envRaw stRaw lh ln te1 H2 ext1 envData td1 lctxN
          (bagAdd (v2BagOfOptPtr ngPfx) Rrest6)
          (sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆
            (cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
             cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
             cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
             array64 (st + 2096#64) ta ⋆ F)) m6 := by
        have hEqF : v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx
            nindices par ta F =
            (sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆
              (cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
               cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
               cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
               array64 (st + 2096#64) ta ⋆ F)) := by
          funext mx; apply propext; unfold v2IndPosExtraMem; constructor <;> intro hm <;> fperm hm
        rw [← hEqF, ← hBag6]; exact hPre6
      have hwR6 : HeapReach H2 (rcSupp (bagAdd td1.bag (bagAdd envData.bag Rrest6))) w :=
        TwoZoneReach.root (by
          simp only [Rrest6, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hw0b]
          simp only [bagSingle, ↓reduceIte]; omega)
      refine v2Call1_mono (v2Obs_mkLocalFor_step (A := domWV) hS1Cal hst192 (by omega) hPfx2
        ⟨unP, domP, bdP, hcPi, hUnL, hDomL2, hBdL2⟩ hwR6 hLctx2 hPre6Ng)
        fun loc m7 ⟨H7, lh7, ln7, ng7, lctxN7, hLe27, hng7, hPre7Ng, _, hlocNe⟩ => ?_
      have hPre7 : v2IndTcPre st rt pool envRaw stRaw lh7 ln7 te1 H7 ext1 envData td1 lctxN7
          (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr w) Rkeep))
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng7 nindices par ta F) m7 := by
        have hEqF : v2IndPosExtraMem st pool nparams indName indConst ngPfx ng7
            nindices par ta F =
            (sfNameGenMem (st + 192#64) ngPfx ng7 ⋆
              (cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
               cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
               cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
               array64 (st + 2096#64) ta ⋆ F)) := by
          funext mx; apply propext; unfold v2IndPosExtraMem; constructor <;> intro hm <;> fperm hm
        have hBag7 : bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr w) Rkeep) =
            bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr ngPfx) Rrest6) := by rw [hBag6]
        rw [hEqF, hBag7]; exact hPre7Ng
      have hLe27_k : LkHeapLeOn (HeapReach H2 (rcSupp Rkeep)) H2 H7 :=
        hLe27.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rkeep, Rrest6, rcSupp, bagAdd] at hq ⊢; omega) hp
      have hSav7 : LiveLctxChainMemSafe H7 lctxNSav sh := by
        cases hSav2 with
        | nil => exact .nil
        | cons hnin hc hEnt hRest =>
          exact liveLctxChainMemSafe_mono_on hLe27_k (heapClosed_reach H2 _)
            (TwoZoneReach.root (by
              simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
              simp only [bagSingle, ↓reduceIte]; omega)) (.cons hnin hc hEnt hRest)
      have hng7Ge : ngBase.toNat ≤ ng7.toNat := by
        rcases hng7 with rfl | rfl
        · exact hngGe
        · rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : ngIdx.toNat + 1 < 2 ^ 64)]
          omega
      by_cases hloc0b : loc = 0#64
      · rw [ite_eq_left hloc0b]
        have hBag0 : bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr w) Rkeep) =
            bagAdd (v2BagOfOptPtr w) Rkeep := by
          funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
        exact v2Obs_posTail_walk hDec hSav7 (hBag0 ▸ hloc0b ▸ hPre7)
          (fun _ => v2Obs_posMem_ngGe hng7Ge) fun ⟨_, h0⟩ => absurd h0 (by decide)
      · rw [ite_eq_right hloc0b]
        obtain ⟨fid, hLocL7, _, _, hFreshFid, hLctx7⟩ := hlocNe hloc0b
        have hLh7 := lkTwoZoneExt_to_liveHeapInv (by fperm hPre7.2.2.2.2.2.2.2.2.2.2.2 :
          (LkTwoZoneExtInv rt H7 LkPersistMap.empty ext1 ⋆ _) m7)
          hPre7.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
        have hLe27_w : LkHeapLeOn (HeapReach H2 (rcSupp Rall2)) H2 H7 :=
          hLe27.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [Rall2, Rkeep, Rrest6, rcSupp, bagAdd] at hq ⊢; omega) hp
        have hcPi7 := lkTwoZoneCtor_monoOn hLe27_w.to_lkHeapMonoOn hwR2a hcPi
        have ⟨eBd7, _, _, hGetBd7⟩ :=
          v2_ctor_obj_cell64 (rt := rt) hcPi7 (k := 2) (by simp) (by simp)
        refine v2Call1_mono (v2Obs_call1_of_has (k := fun b mx => b = bdP ∧ mx = m7) hGet
          (hGetBd7 (by decide) m7 hLh7 _ _ ⟨rfl, rfl⟩)) fun b mx ⟨hbEq, hmx⟩ => ?_
        cases hbEq; cases hmx
        have hBdL7 : LiveExprIn H7 bdP bdW :=
          liveExprIn_mono_on hLe27_w (heapClosed_reach H2 _) (TwoZoneReach.step hwR2a eBd) hBdL2
        let Rall7 := bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh7)
          (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr w) Rkeep))))
        have hBdR7 : HeapReach H7 (rcSupp Rall7) bdP :=
          TwoZoneReach.step (TwoZoneReach.root (by
            simp only [Rall7, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hw0b]
            simp only [bagSingle, ↓reduceIte]; omega)) eBd7
        have hLocR7 : HeapReach H7 (rcSupp Rall7) loc := TwoZoneReach.root (by
          simp only [Rall7, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hloc0b]
          simp only [bagSingle, ↓reduceIte]; omega)
        refine v2Call1_mono (v2Obs_call1_of_has
          (k := fun nxt m9 => ∃ H9, H7 ⊆_heap H9 ∧
            v2HeapInv H9 (if nxt = 0#64 then Rall7 else rcAdd1 Rall7 nxt) ∧
            (nxt ≠ 0#64 → LiveExprIn H9 nxt (bdW.instantiatePure 0 [.fvar fid] false)) ∧
            (LkTwoZoneExtInv rt H9 LkPersistMap.empty ext1 ⋆
             v2IndTcSliceMem st rt pool envRaw stRaw lh7 ln7 te1 H7 ext1 envData td1
               (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng7 nindices
                 par ta F)) m9)
          hInst ⟨H7, ext1, Rall7, bdW, .fvar fid, _, hPre7.2.2.2.2.2.2.2.2.1,
            hPre7.2.2.2.2.2.2.2.2.2.2.1, hBdL7, hBdR7, hLocL7, hLocR7,
            hPre7.2.2.2.2.2.2.2.2.2.2.2,
            fun nxt H9 m9 hsub hinv9 hnxtL hm9 => ⟨H9, hsub, hinv9, hnxtL, hm9⟩⟩)
          fun nxt m9 ⟨H9, hSub79, hInv9, hNxtL9, hm9⟩ => ?_
        have hInv9' : v2HeapInv H9 (bagAdd td1.bag (bagAdd envData.bag
            (bagAdd (v2BagOfOptPtr lh7) (bagAdd (v2BagOfOptPtr loc)
              (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr nxt) Rkeep)))))) := by
          by_cases hn0 : nxt = 0#64
          · subst hn0; rw [ite_eq_left rfl] at hInv9
            have hEq : Rall7 = bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh7)
                (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr w)
                  (bagAdd (v2BagOfOptPtr 0#64) Rkeep))))) := by
              funext q; simp only [Rall7, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
            exact hEq ▸ hInv9
          · rw [ite_eq_right hn0] at hInv9
            have hEq : rcAdd1 Rall7 nxt = bagAdd td1.bag (bagAdd envData.bag
                (bagAdd (v2BagOfOptPtr lh7) (bagAdd (v2BagOfOptPtr loc)
                  (bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr nxt) Rkeep))))) := by
              funext q; simp only [Rall7, rcAdd1, bagAdd, v2BagOfOptPtr]
              rw [ite_eq_right hn0]; simp only [bagSingle]; split <;> omega
            exact hEq ▸ hInv9
        have hPre9 : v2IndTcPre st rt pool envRaw stRaw lh7 ln7 te1 H9 ext1 envData td1 lctxN7
            (bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr w)
              (bagAdd (v2BagOfOptPtr nxt) Rkeep)))
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng7 nindices par ta F) m9 :=
          v2Obs_tcPre_of_heapStep_s1 hPre7 (hSub79.anti fun _ _ => trivial) hInv9' hm9
        refine ⟨_, v2_pos_dec_extra_step hDec hloc0b hPre9
          fun _ H10 m10 hLe910 hPre10 => ?_, fun _ _ h => h⟩
        refine ⟨_, v2_pos_dec_extra_step hDec hw0b hPre10
          fun _ H11 m11 hLe1011 hPre11 => ?_, fun _ _ h => h⟩
        have hLe711 : LkHeapLeOn (HeapReach H7 (rcSupp (bagAdd td1.bag (bagAdd envData.bag
            (bagAdd (v2BagOfOptPtr lh7) Rkeep))))) H7 H11 :=
          LkHeapLeOn.trans (hSub79.anti fun _ _ => trivial)
            (LkHeapLeOn.trans
              (hLe910.anti fun p hp => heapReach_mono_roots
                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                (heapReach_mono_leOn_sub (heapClosed_reach H7 _)
                  (hSub79.anti fun _ _ => trivial) (fun _ hq => TwoZoneReach.root hq) p hp))
              (hLe1011.anti fun p hp => heapReach_mono_roots
                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                (heapReach_mono_leOn_sub (heapClosed_reach H7 _)
                  (LkHeapLeOn.trans (hSub79.anti fun _ _ => trivial)
                    (hLe910.anti fun p' hp' => heapReach_mono_roots
                      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                      (heapReach_mono_leOn_sub (heapClosed_reach H7 _)
                        (hSub79.anti fun _ _ => trivial)
                        (fun _ hq => TwoZoneReach.root hq) p' hp')))
                  (fun _ hq => TwoZoneReach.root hq) p hp)))
        have hLe711_k : LkHeapLeOn (HeapReach H7 (rcSupp Rkeep)) H7 H11 :=
          hLe711.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
        have hLe211_k : LkHeapLeOn (HeapReach H2 (rcSupp Rkeep)) H2 H11 :=
          LkHeapLeOn.trans hLe27_k (hLe711_k.anti fun p hp =>
            heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe27_k
              (fun _ hq => TwoZoneReach.root hq) p hp)
        have hSav11 : LiveLctxChainMemSafe H11 lctxNSav sh := by
          cases hSav7 with
          | nil => exact .nil
          | cons hnin hc hEnt hRest =>
            exact liveLctxChainMemSafe_mono_on hLe711_k (heapClosed_reach H7 _)
              (TwoZoneReach.root (by
                simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
                simp only [bagSingle, ↓reduceIte]; omega)) (.cons hnin hc hEnt hRest)
        by_cases hn0b : nxt = 0#64
        · rw [ite_eq_left hn0b]
          exact v2Obs_posTail_walk hDec hSav11 (hn0b ▸ hPre11) (fun _ => v2Obs_posMem_ngGe hng7Ge)
            fun ⟨_, h0⟩ => absurd h0 (by decide)
        · rw [ite_eq_right hn0b]
          have hNxtL10 : LiveExprIn H10 nxt (bdW.instantiatePure 0 [.fvar fid] false) :=
            liveExprIn_mono_on hLe910 (heapClosed_reach H9 _) (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hn0b]
              simp only [bagSingle, ↓reduceIte]; omega)) (hNxtL9 hn0b)
          have hNxtL11 : LiveExprIn H11 nxt (bdW.instantiatePure 0 [.fvar fid] false) :=
            liveExprIn_mono_on hLe1011 (heapClosed_reach H10 _) (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hn0b]
              simp only [bagSingle, ↓reduceIte]; omega)) hNxtL10
          have hbv : bdW.structLooseBVarRange ≤ 1 := by
            have h1 := hwLc; unfold lkExprLC LkExpr.structLooseBVarRange at h1
            simp only [Nat.max_def] at h1; split at h1 <;> omega
          have hNxtLc : lkExprLC (bdW.instantiatePure 0 [.fvar fid] false) :=
            Nat.le_zero.mp (lc_of_open_fvar (off := 0) hbv)
          have hNxtTr : TrExprS envInd lkenvTmp lps (Δ.pushLam (some fid) domWV)
              (bdW.instantiatePure 0 [.fvar fid] false) bdWV :=
            trExprS_open_fvar hFreshFid hbv hBdWTr
          have hNxtTy : ∀ us, us.length = lps.length → okInd us →
              ∃ A, HasTypeCastB InBound budInd envInd oc lps.length (fun i => us.getD i 0)
                (Δ.pushLam (some fid) domWV).toVCtx bdWV A := by
            intro us hlen hok
            obtain ⟨hmE, _⟩ := hTcAll us hlen hok
            obtain ⟨A, hDeq⟩ := hwDeq us hlen hok
            obtain ⟨uB, _, hB⟩ := hmE.metaCast.pi_inv_cod
              (IsDefEqCastB.trans (IsDefEqCastB.symm hDeq) hDeq)
            exact ⟨.sort uB, hB⟩
          have hAllLam' : ∀ entry ∈ (Δ.pushLam (some fid) domWV).entries,
              match entry.2 with | .vlam _ => True | .vlet _ _ => False := fun entry he =>
            (List.mem_cons.mp he).elim (fun h => h ▸ trivial) (hAllLam entry)
          have hParLu' : ∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
              (Δ.pushLam (some fid) domWV).lookupFVar (parFids[j]'hjf) =
                some (.bvar ((curFi + 1) + (nparams.toNat - 1 - j))) := by
            intro j hj hjf
            have hOld := hParLu j hj hjf
            have hNe := v2Obs_fresh_ne_of_lookup hFreshFid hOld
            have h1 := v2Obs_vLCtxLookupFVar_pushLam_ne (ty := domWV) hNe hOld
            simpa [Nat.add_assoc, Nat.add_comm 1] using h1
          have hLctx11 : lctxOkInd H11 lctxN7 lh7 (Δ.pushLam (some fid) domWV) :=
            hLctxMono hLe711 (heapClosed_reach H7 _) (TwoZoneReach.root (by
              have hne := (v2_pos_lctx_live_info hPre7.2.2.2.2.2.2.2.1).1
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
              simp only [bagSingle, ↓reduceIte]; omega)) hLctx7
          have h1n : (1#64 : BitVec 64).toNat = 1 := rfl
          have hSteps1 : (steps + 1#64).toNat = steps.toNat + 1 := by
            rw [BitVec.toNat_add, h1n, Nat.mod_eq_of_lt (by omega)]
          have hNg11 : ng7.toNat + k ≤ 0xFFFFFFFF := by
            rcases hng7 with rfl | rfl
            · omega
            · rw [BitVec.toNat_add, h1n, Nat.mod_eq_of_lt (by omega)]; omega
          have hRec := ih (lh' := lh7) (ln' := ln7) (ngIdx' := ng7) (cur' := nxt)
            (steps' := steps + 1#64) (te' := te1) (ta' := ta) (lctxN' := lctxN7)
            (H' := H11) (ext' := ext1) (td' := td1) (Δ' := Δ.pushLam (some fid) domWV)
            (curE' := bdW.instantiatePure 0 [.fvar fid] false) (curV' := bdWV)
            (curFi' := curFi + 1) (m' := m11)
            (by omega) hng7Ge hNg11 htaL hn0b hNxtL11 hNxtLc hNxtTr hNxtTy hAllLam' hParLu'
            hLctx11 hSav11
            (liveNameIn_mono_on hLe211_k (heapClosed_reach H2 _) (TwoZoneReach.root (by
              have hne := v2_pos_liveName_ne_zero hPfx2
              simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
              simp only [bagSingle, ↓reduceIte]; omega)) hPfx2)
            (liveNameIn_mono_on hLe211_k (heapClosed_reach H2 _) hIndNmR2 hIndNm2)
            (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe211_k
              (fun _ hq => TwoZoneReach.root hq) indName hIndNmR2)
            (liveExprIn_mono_on hLe211_k (heapClosed_reach H2 _) hIcR2 hIc2)
            (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe211_k
              (fun _ hq => TwoZoneReach.root hq) indConst hIcR2)
            (fun j hj hjl hjf =>
              ⟨liveExprIn_mono_on hLe211_k (heapClosed_reach H2 _)
                 (hParLive2 j hj hjl hjf).2 (hParLive2 j hj hjl hjf).1,
               heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe211_k
                 (fun _ hq => TwoZoneReach.root hq) (par[j]'hjl) (hParLive2 j hj hjl hjf).2⟩)
            hPre11
          exact v2Obs_posLoop_mono k _ _ nxt (steps + 1#64) 0#32 m11
            (fun _ _ ⟨h, hng⟩ => ⟨fun h0 => hPosOfW (v2Obs_isPosField_forallE hDomNoOcc (h h0)),
              hng⟩) hRec

private theorem v2Obs_posLoop_walk {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st envRaw stRaw sh sn nparams indName indConst ngPfx nindices : BitVec 64}
    {par : List (BitVec 64)} {envData : LkDecodeEnvData} {lctxNSav : List (BitVec 64)}
    {rest : Bag} {lps parFids : List LkName} {lkIt : LkInductiveType} {pfxNm : LkName}
    {params indices : List VExpr} {resLvl : VLevel} {okInd : List Nat → Prop}
    {okV : List LkName → Prop} {isKB hasLEB : Bool}
    {invHInd : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOkInd : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {F : Mem 64 → Prop} {Γc : Env} {ngBase : BitVec 64}
    (hPosHelp : V2IndObsPosHelperCallees Γc)
    (hS1Cal :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      V2IndObsStage1Callees InBound (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env) oc
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩))
        rt pool lps okInd okV invHInd lctxOkInd Γc)
    (hEqvH : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec)
    (hNonLit : lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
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
    (hWhnfPos :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      Γc.Has "lk_v2_ind_tc_whnf"
        (v2ObsWhnfPosSpec (vd0.addIndTypes env)
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps vd0 rt pool))
    (hNd : lps.Nodup) (hst192 : st + 192#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParLen : nparams.toNat = params.length) (hIdxLen : nindices.toNat = indices.length)
    (hparL : par.length = 16) (hFidsL : parFids.length = nparams.toNat) :
    let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
    let vd0 : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt0], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    let envInd := vd0.addIndTypes env
    let budInd := addIndTypesBudget budSub vd0 okInd
    let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
    let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
    ∀ (k : Nat) {lh ln ngIdx cur steps : BitVec 64} {te : BitVec 32}
      {ta lctxN : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
      {td : LkDecodeTcStateData} {Δ : VLCtx} {curE : LkExpr} {curV : VExpr}
      {curFi : Nat} {m : Mem 64},
      steps.toNat + k = 256 →
      ngBase.toNat ≤ ngIdx.toNat →
      ngIdx.toNat + k ≤ 0xFFFFFFFF →
      ta.length = 32 →
      cur ≠ 0#64 → LiveExprIn H cur curE → lkExprLC curE →
      TrExprS envInd lkenvTmp lps Δ curE curV →
      (∀ us, us.length = lps.length → okInd us →
        ∃ A, HasTypeCastB InBound budInd envInd oc lps.length (fun i => us.getD i 0)
          Δ.toVCtx curV A) →
      (∀ entry ∈ Δ.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False) →
      (∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
        Δ.lookupFVar (parFids[j]'hjf) = some (.bvar (curFi + (nparams.toNat - 1 - j)))) →
      lctxOkInd H lctxN lh Δ →
      LiveLctxChainMemSafe H lctxNSav sh →
      LiveNameIn H ngPfx pfxNm →
      LiveNameIn H indName lkIt.name → HeapReach H (rcSupp Rkeep) indName →
      LiveExprIn H indConst (.const lkIt.name (lps.map LkLevel.param)) →
      HeapReach H (rcSupp Rkeep) indConst →
      (∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
        LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
        HeapReach H (rcSupp Rkeep) (par[j]'hjl)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
        (bagAdd (v2BagOfOptPtr cur) Rkeep)
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta F) m →
      v2IndPosLoop Γc st rt
        (v2IndPosTail Γc st rt sh sn
          (fun r m' => (r.1 = 0#32 → vd0.IsPosField curFi curV) ∧ v2ObsPosNgPost st ngBase m'))
        k cur steps 0#32 m := by
  dsimp only
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let envInd := vd0.addIndTypes env
  let budInd := addIndTypesBudget budSub vd0 okInd
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  have hS1Cal' := hS1Cal
  obtain ⟨hMono, hAll, ⟨_, _, hTcAll⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hObjTag, hGet, _, hInst, _, hDec, _, _, _, _, hLctxMono, _, _⟩ := hS1Cal'
  intro k; induction k with
  | zero =>
    intro lh ln ngIdx cur steps te ta lctxN H ext td Δ curE curV curFi m
      hSum hngGe _ _ _ _ _ _ _ _ _ _ hSav _ _ _ _ _ _ hPre
    have hGe : ¬ (steps.ult 256#64 = true) := by simp [BitVec.ult]; omega
    exact ⟨hGe, v2Obs_posTail_walk hDec hSav hPre (fun _ => v2Obs_posMem_ngGe hngGe)
      fun ⟨hult, _⟩ => absurd hult hGe⟩
  | succ k ih =>
    intro lh ln ngIdx cur steps te ta lctxN H ext td Δ curE curV curFi m
      hSum hngGe hngB htaL hCurNe hCurL hCurLc hCurTr hCurTy hAllLam hParLu hLctx hSav
      hPfx hIndNm hIndNmR hIc hIcR hParLive hPre
    have hUlt : steps.ult 256#64 = true := by simp [BitVec.ult]; omega
    unfold v2IndPosLoop
    rw [ite_eq_left hUlt]
    have hCurR : HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr cur) Rkeep)))) cur := TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
      simp only [bagSingle, ↓reduceIte]; omega)
    -- Step 1: `w := lk_v2_ind_tc_whnf(st, cur)` conjoined with `hWhnfPos`
    have hWhnfStep := v2Obs_call1_conj (v2ObsEnvAll_to_conj hMono hAll)
      (v2Obs_indTcWhnf_step_deq hS1Cal hPre hLctx hCurL hCurR hCurLc hCurTr hCurTy)
      (v2Obs_call1_of_has hWhnfPos
        (k := fun w m1 => w ≠ 0#64 → ∀ te1 H1 ext1 td1 wE wV,
          v2IndTcPost st rt pool envRaw stRaw lh ln w te1 H H1 ext ext1 envData td1 lctxN
            (bagAdd (v2BagOfOptPtr cur) Rkeep)
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta F) m1 →
          LiveExprIn H1 w wE → TrExprS envInd lkenvTmp lps Δ wE wV →
          vd0.IsPosField curFi wV → vd0.IsPosField curFi curV)
        ⟨envRaw, stRaw, lh, ln, te, H, ext, envData, td, lctxN,
          bagAdd (v2BagOfOptPtr cur) Rkeep, Δ, curE, curV, curFi,
          v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta F,
          hPre, hCurL, hCurR, hCurTr, fun _ _ h => h⟩)
    refine v2Call1_mono hWhnfStep fun w m1 ⟨⟨te1, H1, ext1, td1, hPost1, hw0, hwNe⟩, hPosW⟩ => ?_
    have hPre1 := v2Obs_tcPost_to_tcPre hPre.1 hPre.2.1 hPre.2.2.1 hPost1
    have hLe01_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H1 :=
      hPost1.1.2.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
    -- Step 2: `lk_dec(rt, cur)`
    have hBag1 : bagAdd (v2BagOfOptPtr w) (bagAdd (v2BagOfOptPtr cur) Rkeep) =
        bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr w) Rkeep) := by
      funext q; simp only [bagAdd]; omega
    refine ⟨_, v2_pos_dec_extra_step hDec hCurNe (hBag1 ▸ hPre1)
      fun _ H2 m2 hLe12 hPre2 => ?_, fun _ _ h => h⟩
    have hLe02_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H2 :=
      LkHeapLeOn.trans hLe01_k (hLe12.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01_k
          (fun _ hq => TwoZoneReach.root hq) p hp))
    have hSav2 : LiveLctxChainMemSafe H2 lctxNSav sh := by
      cases hSav with
      | nil => exact .nil
      | cons hnin hc hEnt hRest =>
        exact liveLctxChainMemSafe_mono_on hLe02_k (heapClosed_reach H _)
          (TwoZoneReach.root (by
            simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
            simp only [bagSingle, ↓reduceIte]; omega)) (.cons hnin hc hEnt hRest)
    by_cases hw0b : w = 0#64
    · rw [ite_eq_left hw0b]
      have hteNe : te1 ≠ 0#32 := hw0 hw0b
      have hPre2_ := hPre2
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hm2⟩ := hPre2_
      refine ⟨te1, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm2; fperm hm2, ?_⟩
      exact v2Obs_posTail_walk hDec hSav2 (hw0b ▸ hPre2) (fun _ => v2Obs_posMem_ngGe hngGe)
        fun ⟨_, h0⟩ => absurd h0 hteNe
    · rw [ite_eq_right hw0b]
      obtain ⟨_, wE, wV, hwL1, hwLc, hwTr, hwDeq⟩ := hwNe hw0b
      have hwL2 : LiveExprIn H2 w wE :=
        liveExprIn_mono_on hLe12 (heapClosed_reach H1 _)
          (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hw0b]
            simp only [bagSingle, ↓reduceIte]; omega)) hwL1
      have hIndNm2 : LiveNameIn H2 indName lkIt.name :=
        liveNameIn_mono_on hLe02_k (heapClosed_reach H _) hIndNmR hIndNm
      have hIndNmR2 : HeapReach H2 (rcSupp Rkeep) indName :=
        heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02_k
          (fun _ hq => TwoZoneReach.root hq) indName hIndNmR
      have hIc2 : LiveExprIn H2 indConst (.const lkIt.name (lps.map LkLevel.param)) :=
        liveExprIn_mono_on hLe02_k (heapClosed_reach H _) hIcR hIc
      have hIcR2 : HeapReach H2 (rcSupp Rkeep) indConst :=
        heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02_k
          (fun _ hq => TwoZoneReach.root hq) indConst hIcR
      have hPfx2 : LiveNameIn H2 ngPfx pfxNm :=
        liveNameIn_mono_on hLe02_k (heapClosed_reach H _) (TwoZoneReach.root (by
          have hne := v2_pos_liveName_ne_zero hPfx
          simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
          simp only [bagSingle, ↓reduceIte]; omega)) hPfx
      have hParLive2 : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length)
          (hjf : j < parFids.length),
          LiveExprIn H2 (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
          HeapReach H2 (rcSupp Rkeep) (par[j]'hjl) := fun j hj hjl hjf =>
        ⟨liveExprIn_mono_on hLe02_k (heapClosed_reach H _) (hParLive j hj hjl hjf).2
           (hParLive j hj hjl hjf).1,
         heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02_k
           (fun _ hq => TwoZoneReach.root hq) (par[j]'hjl) (hParLive j hj hjl hjf).2⟩
      have hLe02_lh : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag
          (bagAdd (v2BagOfOptPtr lh) Rkeep)))) H H2 :=
        LkHeapLeOn.trans
          (hPost1.1.2.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
          (hLe12.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H _)
              (hPost1.1.2.anti fun p' hp' => heapReach_mono_roots
                (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp')
              (fun _ hq => TwoZoneReach.root hq) p hp))
      have hLctx2 : lctxOkInd H2 lctxN lh Δ :=
        hLctxMono hLe02_lh (heapClosed_reach H _) (TwoZoneReach.root (by
          have hne := (v2_pos_lctx_live_info hPre.2.2.2.2.2.2.2.1).1
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
          simp only [bagSingle, ↓reduceIte]; omega)) hLctx
      -- Step 3: `ho := lk_v2_ind_has_occ(rt, pool, indName, w)`
      have hPre2_ := hPre2
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, hInv2, b10, hFr2, hm2⟩ := hPre2_
      refine ⟨pool, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm2; fperm hm2,
        ⟨indName, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm2; fperm hm2,
         ?_⟩⟩
      dsimp only
      let Rall2 := bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr w) Rkeep)))
      have hIndNmR2a : HeapReach H2 (rcSupp Rall2) indName :=
        heapReach_mono_roots (fun q hq => by simp only [Rall2, rcSupp, bagAdd] at hq ⊢; omega)
          hIndNmR2
      have hwR2a : HeapReach H2 (rcSupp Rall2) w := TwoZoneReach.root (by
        simp only [Rall2, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hw0b]
        simp only [bagSingle, ↓reduceIte]; omega)
      refine v2Call1_mono (v2Obs_hasOcc_walk hPosHelp hInv2 hFr2 hIndNm2 hIndNmR2a hwL2 hwR2a hm2)
        fun ho m3 ⟨hm3, _, hNoW⟩ => ?_
      have hPre3 : v2IndTcPre st rt pool envRaw stRaw lh ln te1 H2 ext1 envData td1 lctxN
          (bagAdd (v2BagOfOptPtr w) Rkeep)
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices par ta F) m3 :=
        ⟨b1, b2, b3, b4, b5, b6, b7, b8, hInv2, b10, hFr2, hm3⟩
      by_cases hho2 : ho = 2#32
      · rw [ite_eq_left hho2]
        exact v2Obs_posTail_walk hDec hSav2 hPre3 (fun _ => v2Obs_posMem_ngGe hngGe)
          fun ⟨_, h0⟩ => absurd h0 (by decide)
      · rw [ite_eq_right hho2]
        by_cases hho0 : ho = 0#32
        · rw [ite_eq_left hho0]
          have hNoOccW : vd0.hasIndOcc wV = false :=
            v2Obs_hasIndOcc_of_noOcc (decl := vd0) rfl hNonLit
              (fun htr hno hpr => hProjNoOcc htr hno hpr)
              (v2Obs_lctxNoIndOcc_of_allLam hAllLam) hwTr (hNoW hho0)
          exact v2Obs_posTail_walk hDec hSav2 hPre3 (fun _ => v2Obs_posMem_ngGe hngGe) fun _ =>
            hPosW hw0b te1 H1 ext1 td1 wE wV hPost1 hwL1 hwTr (v2Obs_isPosField_of_noOcc hNoOccW)
        · rw [ite_eq_right hho0]
          -- Step 4: `tag := lk_obj_tag(w)`
          obtain ⟨_, _, tg, _, _, hcW⟩ := v2Obs_liveExpr_ctor_s1 hwL2
          have hLh3 := lkTwoZoneExt_to_liveHeapInv (by fperm hm3 :
            (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆ _) m3) hInv2.1.2.2.2.2.2.1
          obtain ⟨hdrW, _, htgW, _, _, hmHdrW⟩ := liveCtor_sep hLh3 hcW
          refine v2Call1_mono (v2Obs_call1_of_has
            (k := fun tag m4 => tag = BitVec.ofNat 32 tg ∧ m4 = m3) hObjTag
            (by dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcW.2.1]; decide)]
                refine ⟨hdrW, _, by fperm hmHdrW, ?_, rfl⟩
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htgW]))
            fun tag m4 ⟨htag, hm4⟩ => ?_
          cases htag; cases hm4
          by_cases htg7 : BitVec.ofNat 32 tg = 7#32
          · rw [ite_eq_left htg7]
            -- `w` is a `.forallE un domW bdW bi`!
            have htg7n : tg = 7 := by
              have hlt : tg < 256 := by rw [← htgW]; exact hdrW.tag.isLt
              have h1 := congrArg BitVec.toNat htg7
              simp [Nat.mod_eq_of_lt (by omega : tg < 2 ^ 32)] at h1; exact h1
            have ⟨un, domW, bdW, bi, hwEq⟩ : ∃ un domW bdW bi, wE = .forallE un domW bdW bi :=
              v2Obs_liveExprIn_tag7_s1 hwL2 (htg7n ▸ hcW)
            subst hwEq
            cases hwTr with
            | forallE hDomWTr hBdWTr =>
              exact v2Obs_posLoop_pi_step hPosHelp hS1Cal hNonLit hProjNoOcc
                (hPosW hw0b te1 H1 ext1 td1 _ _ hPost1 hwL1 (.forallE hDomWTr hBdWTr)) hst192
                hSum hngB htaL hw0b hwL2 hwLc hwR2a hDomWTr hBdWTr hwDeq hAllLam hParLu
                hLctx2 hSav2 hPfx2 hIndNm2 hIndNmR2 hIndNmR2a hIc2 hIcR2 hParLive2 hngGe hPre3 ih
          · rw [ite_eq_right htg7]
            exact v2Obs_posLoop_nonPi_step hPosHelp hDec hEqvH hNonLit hProjNoOcc
              (hPosW hw0b te1 H1 ext1 td1 wE wV hPost1 hwL1 hwTr)
              hNd hnpLe hniLe hParLen hIdxLen hparL htaL hFidsL hAllLam hParLu hSav2
              hwL2 hwR2a hIndNm2 hIndNmR2a hIc2 hIcR2 hParLive2 hwTr hngGe hPre3

public section

/-- **Bridge 1 Master Discharge (`v2Obs_checkPositivity_walk`) — ZERO `hSpecTriv`, ZERO assumed
`hPosSem`**: constructively walks compiled `v2IndCheckPositivitySpec` (conjoined with
`lkV2IndCheckPositivitySpec` via `v2ObsEnvConj Γc`) using `v2Obs_indTcWhnf_step_deq`,
`v2Obs_hasOcc_walk`, `v2Obs_validApp_walk`, `v2Obs_isPosField_of_noOcc`,
`v2Obs_isPosField_of_recTele`, and `v2Obs_isPosField_forallE` to prove
`prc = 0#32 → vd0.IsPosField fi domV` directly! -/
theorem v2Obs_checkPositivity_walk {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx nindices dom : BitVec 64}
    {tmpErr : BitVec 32} {par ta lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {lps parFids : List LkName} {lkIt : LkInductiveType} {pfxNm : LkName}
    {domE : LkExpr} {domV : VExpr} {params indices : List VExpr} {resLvl : VLevel}
    {okInd : List Nat → Prop} {okV : List LkName → Prop} {isKB hasLEB : Bool}
    {Δ : VLCtx} {fi : Nat}
    {invHInd : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOkInd : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {F : Mem 64 → Prop} {m : Mem 64} {Γc : Env}
    (hPosSpec : Γc.Has "lk_v2_ind_check_positivity" (v2IndCheckPositivitySpec Γc))
    (hPosSafe : Γc.Has "lk_v2_ind_check_positivity" (lkV2IndCheckPositivitySpec rt pool))
    (hPosHelp : V2IndObsPosHelperCallees Γc)
    (hS1Cal :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      V2IndObsStage1Callees InBound (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env) oc
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩))
        rt pool lps okInd okV invHInd lctxOkInd Γc)
    (hEqvH : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec)
    (hNonLit : lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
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
    (hWhnfPos :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      Γc.Has "lk_v2_ind_tc_whnf"
        (v2ObsWhnfPosSpec (vd0.addIndTypes env)
          (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps vd0 rt pool))
    (hNd : lps.Nodup)
    (hParLen : nparams.toNat = params.length) (hIdxLen : nindices.toNat = indices.length)
    (hFidsL : parFids.length = nparams.toNat)
    (hPosPre : v2IndPosPre st rt pool envRaw stRaw lh ln tmpErr nparams indName indConst ngPfx
      ngIdx nindices par ta H ext envData td lctxN rest pfxNm lkIt.name
      (.const lkIt.name (lps.map LkLevel.param)) F m)
    (hParFids : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
      LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (par[j]'hjl))
    (hIndNmRk : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indName)
    (hIcRk : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indConst)
    (hDomL : LiveExprIn H dom domE)
    (hDomR : HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))) dom)
    (hDomLc : lkExprLC domE)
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
      ∀ us, us.length = lps.length → okInd us →
        ∃ A, HasTypeCastB InBound (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env) oc
          lps.length (fun i => us.getD i 0) Δ.toVCtx domV A)
    (hAllLam : ∀ entry ∈ Δ.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False)
    (hParLu : ∀ j (_hj : j < nparams.toNat) (hjf : j < parFids.length),
      Δ.lookupFVar (parFids[j]'hjf) = some (.bvar (fi + (nparams.toNat - 1 - j))))
    (hLctx : lctxOkInd H lctxN lh Δ) :
    let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
    let vd0 : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt0], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    v2Call1 Γc "lk_v2_ind_check_positivity" [i64, i64] i32 (st, dom, ())
      (fun prc m' => ∃ te' ng' ta' H' ext' td',
        v2IndPosPost st rt pool envRaw stRaw lh ln te' nparams indName indConst ngPfx ngIdx ng'
          nindices par ta' H H' ext ext' envData td' lctxN rest F m' ∧
        ngIdx.toNat ≤ ng'.toNat ∧
        (prc = 0#32 → vd0.IsPosField fi domV)) m := by
  dsimp only
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  have hS1Cal' := hS1Cal
  obtain ⟨hMono, hAll, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hInc, _, _, _, _,
    _, hLctxMono, _, _⟩ := hS1Cal'
  have hConj : v2ObsEnvConj Γc := v2ObsEnvAll_to_conj hMono hAll
  have hSafe : Γc "lk_v2_ind_check_positivity" [i64, i64] [i32] (st, dom, ()) m
      (fun r m' => ∃ te' ng' ta' H' ext' td',
        v2IndPosPost st rt pool envRaw stRaw lh ln te' nparams indName indConst ngPfx ngIdx ng'
          nindices par ta' H H' ext ext' envData td' lctxN rest F m')
      (fun _ _ _ _ => False) :=
    hPosSafe (st, dom, ()) m _ _
      ⟨envRaw, stRaw, lh, ln, tmpErr, nparams, indName, indConst, ngPfx, ngIdx, nindices,
       par, ta, H, ext, envData, td, lctxN, rest, pfxNm, lkIt.name,
       .const lkIt.name (lps.map LkLevel.param), domE, F, hPosPre, hDomL, hDomR,
       fun _ te' ng' ta' H' ext' td' m' hp => ⟨te', ng', ta', H', ext', td', hp⟩⟩
  have hSem : Γc "lk_v2_ind_check_positivity" [i64, i64] [i32] (st, dom, ()) m
      (fun r m' => (r.1 = 0#32 → vd0.IsPosField fi domV) ∧ v2ObsPosNgPost st ngIdx m')
      (fun _ _ _ _ => False) := by
    refine hPosSpec (st, dom, ()) m _ _ ?_
    obtain ⟨hst192, hngB, hnpLe, hniLe, hparL, htaL, hPfx, hIndNm, _, hIc, _, _, hPre⟩ := hPosPre
    have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
    have hLhInfo := v2_pos_lctx_live_info hPre.2.2.2.2.2.2.2.1
    have hDomNe : dom ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hDomL).1
    have hm0Ln : (cell64 (st + 176#64) ln ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
         envData.mem (H, ext) envRaw ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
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
    -- `lk_inc(lh)`
    refine ⟨_, v2_pos_inc_step hInc hLhInfo.1 hPre hLhInfo.2.1
      (Or.inr (Or.inr (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLhInfo.1]
        simp only [bagSingle, ↓reduceIte]; omega))))
      fun m1 hLe01 hPre1 => ?_, fun _ _ h => h⟩
    let H1 := H.incAtN lh 1
    have hDomL1 : LiveExprIn H1 dom domE :=
      liveExprIn_mono_on hLe01 (heapClosed_reach H _) hDomR hDomL
    have hDomR1 : HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) dom :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01
          (fun _ hq => TwoZoneReach.root hq) dom hDomR)
    -- `lk_inc(dom)`
    refine ⟨_, v2_pos_inc_step hInc hDomNe hPre1
      (UnivTcDefEqDeltaWpBase.liveExprIn_liveObjAtH hDomL1)
      (Or.inr (Or.inr hDomR1)) fun m2 hLe12 hPre2 => ?_, fun _ _ h => h⟩
    let H2 := H1.incAtN dom 1
    have hLe02 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H H2 :=
      LkHeapLeOn.trans hLe01 (hLe12.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01
          (fun _ hq => TwoZoneReach.root hq) p hp))
    let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
    have hLe02_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H2 :=
      hLe02.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
    have hSav2 : LiveLctxChainMemSafe H2 lctxN lh := by
      cases hPre.2.2.2.2.2.2.2.1 with
      | nil => exact .nil
      | cons hnin hc hEnt hRest =>
        exact liveLctxChainMemSafe_mono_on hLe02_k (heapClosed_reach H _)
          (TwoZoneReach.root (by
            simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
            simp only [bagSingle, ↓reduceIte]; omega)) (.cons hnin hc hEnt hRest)
    refine ⟨256, v2Obs_posLoop_walk (ngBase := ngIdx) hPosHelp hS1Cal hEqvH hNonLit hProjNoOcc
      hWhnfPos hNd hst192 hnpLe hniLe hParLen hIdxLen hparL hFidsL 256 (lh := lh) (ln := ln)
      (ngIdx := ngIdx) (cur := dom) (steps := 0#64) (te := tmpErr) (ta := ta) (lctxN := lctxN)
      (H := H2) (ext := ext) (td := td) (Δ := Δ) (curE := domE) (curV := domV) (curFi := fi)
      (m := m2) (by decide) (Nat.le_refl _) hngB htaL hDomNe
      (liveExprIn_mono_on hLe02 (heapClosed_reach H _) hDomR hDomL)
      hDomLc hDomTr hDomTy hAllLam hParLu
      (hLctxMono hLe02_k (heapClosed_reach H _) (TwoZoneReach.root (by
        simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLhInfo.1]
        simp only [bagSingle, ↓reduceIte]; omega)) hLctx)
      hSav2
      (liveNameIn_mono_on hLe02_k (heapClosed_reach H _) (TwoZoneReach.root (by
        have hne := v2_pos_liveName_ne_zero hPfx
        simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
        simp only [bagSingle, ↓reduceIte]; omega)) hPfx)
      (liveNameIn_mono_on hLe02_k (heapClosed_reach H _) hIndNmRk hIndNm)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02_k
        (fun _ hq => TwoZoneReach.root hq) indName hIndNmRk)
      (liveExprIn_mono_on hLe02_k (heapClosed_reach H _) hIcRk hIc)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02_k
        (fun _ hq => TwoZoneReach.root hq) indConst hIcRk)
      (fun j hj hjl hjf =>
        ⟨liveExprIn_mono_on hLe02_k (heapClosed_reach H _) (hParFids j hj hjl hjf).2
           (hParFids j hj hjl hjf).1,
         heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02_k
           (fun _ hq => TwoZoneReach.root hq) (par[j]'hjl) (hParFids j hj hjl hjf).2⟩)
      hPre2⟩
  exact ⟨_, hConj hSafe hSem, fun _ m' ⟨⟨te', ng', ta', H', ext', td', hp⟩, hpos, hng⟩ => by
    obtain ⟨ngEnd, Rng, hge, hmEnd⟩ := hng
    have hmPost := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem sfNameGenMem at hmPost
    rw [BitVec.add_assoc st 192#64 8#64, show (192#64 : BitVec 64) + 8#64 = 200#64 by decide]
      at hmPost
    have hNgCell : (cell64 (st + 200#64) ng' ⋆
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
          cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te' ⋆
          sfLocalCtxMem (st + 168#64) lh ln pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
          cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
          cell64 (st + 192#64) ngPfx ⋆ cell64 (st + 216#64) nindices ⋆
          array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta' ⋆ F ⋆
          td'.mem (H', ext') stRaw rt pool envRaw ⋆ envData.mem (H', ext') envRaw)) m' := by
      fperm hmPost
    have hEq : ng' = ngEnd :=
      v2Obs_cell_eq_of_sep (t := i64) hNgCell hmEnd (by decide) fun x y hxy => by
        have h := congrArg (scalarFromBytes i64) hxy
        rwa [scalarFromBytes_toBytes i64 rfl, scalarFromBytes_toBytes i64 rfl] at h
    exact ⟨te', ng', ta', H', ext', td', hp, hEq ▸ hge, hpos⟩⟩

end

#assert_std3 v2Obs_isPosField_forallE
#assert_std3 v2ObsWhnfPosSpec
#assert_std3 v2Obs_checkPositivity_walk

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargePos
