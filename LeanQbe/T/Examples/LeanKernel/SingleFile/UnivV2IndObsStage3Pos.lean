/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage3Base
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpExprEq
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart1Cache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Valid-App & Positivity Walks (`SingleFile/UnivV2IndObsStage3Pos`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`,
`0` `maxHeartbeats`, `0` new `structure`/`inductive`/`class`/`abbrev .*Hyp`) compiled
observation walks for Stage 3's two recursive structural checkers:

1. **Two-Zone `lk_expr_eqv` Bridge (`v2Obs_twoZoneExt_expr_eqv`)**:
   - Bridges `LkTwoZoneExtInv` into `lkExprEqvHeapSpec` (`UnivTcCicUnifiedWpExprEq`), returning
     `res = (if ea.eqv eb then 1#32 else 0#32) ∨ res = 2#32` without modifying `H` or `ext`.
2. **Compiled `lk_v2_ind_is_valid_app` Walk (`v2Obs_validApp_walk`) — ZERO `hSpecTriv`**:
   - Constructively walks all 4 loops of `v2IndIsValidAppSpec` (`v2IndValidAppUnwind`,
     `v2IndValidAppRev`, `v2IndValidAppParams`, `v2IndValidAppIdxs`) using
     `v2Obs_twoZoneExt_expr_eqv` + `v2Obs_hasOcc_walk`, proving on `res = 1#32` that
     `tE = v2Obs_lkMkAppN (.const indNm (lps.map .param)) (parFids.map .fvar ++ idxEs)` with
     `idxEs.length = nindices.toNat` and `∀ ie ∈ idxEs, v2Obs_lkExprHasOcc indNm ie = false`.
3. **Stage-3 Valid-App Spine Invariants**:
   - Exported ready for direct consumption by `UnivV2IndObsStage3Walk` (`lk_v2_ind_check_positivity`
     and `lk_v2_ind_check_ctors`).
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
    throwError "architecture-specific import leaked into UnivV2IndObsStage3Pos: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage3Pos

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
open UnivAlgLevelWpBase (lkTwoZoneExt_split_ro)
open UnivTcCicEnvWpBase (liveNameIn_to_upNameAt liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcCicUnifiedWpExprEq (lkExprEqvHeapSpec)
open UnivTcCicRuntimeWpCore (LkHeapTcWf)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn LiveFootprint BorrowStepH FreshOwnedH
  liveFootprint_reach liveFootprint_mono_on liveExprIn_liveObjAtH)
open UnivTcDefEqStructWpBase (vLCtxFreshFVar trExprS_open_fvar lc_of_open_fvar)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcFullCicBase (TcCastMeta TcInferPreCastB TcInferPostCastB TrExprCohSub denVOfHC
  denVOfHC_mono_on lkExprLC LkExprLevelsBound lkExprLC_of_live_data_zero)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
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
open UnivV2IndObsStage3Base

/-! ## 1. Two-Zone `lk_expr_eqv` Bridge & Pure App-Depth Helper -/

public section

/-- Number of head-nested `.app` constructors of an `LkExpr`. -/
@[expose] def v2Obs_appDepth : LkExpr → Nat
  | .app f _ => v2Obs_appDepth f + 1
  | _ => 0

/-- Exact `LkTwoZoneExtInv` bridge into `lkExprEqvHeapSpec`: returns
`res = (if ea.eqv eb then 1#32 else 0#32) ∨ res = 2#32`, preserving
`(LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)` (ZERO global `LkHeapTcWf 0 H` assumption!). -/
theorem v2Obs_twoZoneExt_expr_eqv {Γc : Env} {rt pool a b : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {R : Bag} {ea eb : LkExpr}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hEqv : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec)
    (hInv : v2HeapInv H R)
    (ha : LiveExprIn H a ea) (haR : HeapReach H (rcSupp R) a)
    (hb : LiveExprIn H b eb) (hbR : HeapReach H (rcSupp R) b)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    v2Call1 Γc "lk_expr_eqv" [i64, i64, i64, i64] i32 (rt, pool, a, b, ())
      (fun res m' => (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' ∧
        (res = (if ea.eqv eb then 1#32 else 0#32) ∨ res = 2#32)) m := by
  have hSub := v2HeapInv_strictSub hInv
  let H_sub := UnivMpzBoundLeBase.lkHeapReachPart H (rcSupp R)
  let H_ex := UnivMpzBoundLePart1Cache.lkExprSubHeap H_sub
  have hLeSub : LkHeapLeOn (HeapReach H (rcSupp R)) H H_sub :=
    fun p o hp ho => ⟨o, hSub.2.2.2 p o hp ho, rfl, rfl, rfl, rfl⟩
  have hclR : HeapClosed H (HeapReach H (rcSupp R)) := fun _ _ hx he => TwoZoneReach.step hx he
  have hSubExH : ∀ p o, H_ex p = some o → H p = some o := fun p o hp =>
    hSub.1 p o (UnivMpzBoundLePart1Cache.lkExprSubHeap_sub p o hp)
  have hmpzEx : UnivTcWhnfDeepWpInstBase.LkHeapMpzBoundWf H_ex :=
    UnivMpzBoundLePart1Cache.lkExprSubHeap_mpzBound hSub.2.1
  obtain ⟨regs, live, addrsH, mR, Fsub, hndH, hdomH, hwfH, hwfOH, hmMH, hmSub, _, hRep⟩ :=
    UnivMpzBoundLeCoreOps.lkAlgLe_split_multiHeap_sub hInv.1.1 hSubExH hmpzEx hm
  have hwfAll : ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap := by
    obtain ⟨_, _, _, _, _, _, hwfO, _, _, _⟩ := lkTwoZoneExt_split_ro hm
    exact hwfO
  have hndEx : UnivTcWhnfDeepWpBase.LkHeapNoDanglingH H_ex :=
    UnivMpzBoundLePart1Cache.lkExprSubHeap_noDangling hSub hInv.1.1 hInv.1.2.1 hwfAll
  have hExLeH : H_ex ⊆_heap H := fun p o _ hp => ⟨o, hSubExH p o hp, rfl, rfl, rfl, rfl⟩
  have hTcWfEx : LkHeapTcWf 0 H_ex :=
    ⟨hmpzEx, hndEx, fun p e he => hInv.1.2.2.1 p e (liveExprIn_mono hExLeH he)⟩
  have haEx : LiveExprIn H_ex a ea :=
    UnivMpzBoundLePart1Cache.lkExprSubHeap_liveExpr (liveExprIn_mono_on hLeSub hclR haR ha)
  have hbEx : LiveExprIn H_ex b eb :=
    UnivMpzBoundLePart1Cache.lkExprSubHeap_liveExpr (liveExprIn_mono_on hLeSub hclR hbR hb)
  exact v2Obs_call1_of_has hEqv ⟨0, H_ex, addrsH, Fsub, ea, eb, regs, live, mR, hndH, hdomH,
    hwfH, hwfOH, hTcWfEx, hmMH, hmSub, haEx, hbEx,
    fun res regs' m' _ hm' hres => ⟨hRep regs' m' hm', hres⟩⟩

end

/-! ## 2. Compiled `lk_v2_ind_is_valid_app` Walk (`v2Obs_validApp_walk`) -/

private theorem v2Obs_bv64_mul8 (x : BitVec 64) :
    x * 8#64 = BitVec.ofNat 64 (x.toNat * 8) :=
  BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_mul, BitVec.toNat_ofNat])

private theorem v2Obs_list_getD_eq {α : Type} {xs : List α} {i : Nat} {d : α}
    (hi : i < xs.length) : xs.getD i d = xs[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private theorem v2Obs_validApp_unwind {Γc : Env}
    {st rt pool nparams indName indConst nindices : BitVec 64}
    {params : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {F : Mem 64 → Prop}
    (hIsSc : Γc.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γc.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hInv : v2HeapInv H R) :
    ∀ (tE : LkExpr) (curP cnt : BitVec 64) (ta : List (BitVec 64)) (revEs : List LkExpr)
      (m : Mem 64) (onDone : BitVec 64 → BitVec 64 → Mem 64 → Prop) (onFail : Mem 64 → Prop),
      ta.length = 32 → cnt.toNat = revEs.length → cnt.toNat ≤ 32 →
      LiveExprIn H curP tE → HeapReach H (rcSupp R) curP →
      (∀ i (hi : i < revEs.length) (hl : i < ta.length),
        LiveExprIn H (ta[i]'hl) (revEs[i]'hi) ∧ HeapReach H (rcSupp R) (ta[i]'hl)) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
        array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta ⋆ F) m →
      (∀ mx, onFail mx) →
      (∀ (headP cnt' : BitVec 64) (headE : LkExpr) (revEs' : List LkExpr) (ta' : List (BitVec 64))
          (m' : Mem 64),
        ta'.length = 32 → cnt'.toNat = revEs'.length → cnt'.toNat ≤ 32 →
        v2Obs_lkMkAppN headE revEs'.reverse = v2Obs_lkMkAppN tE revEs.reverse →
        LiveExprIn H headP headE → HeapReach H (rcSupp R) headP →
        (∀ i (hi : i < revEs'.length) (hl : i < ta'.length),
          LiveExprIn H (ta'[i]'hl) (revEs'[i]'hi) ∧ HeapReach H (rcSupp R) (ta'[i]'hl)) →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
          cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
          array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta' ⋆ F) m' →
        onDone headP cnt' m') →
      v2IndValidAppUnwind Γc st onDone onFail (v2Obs_appDepth tE) curP cnt m := by
  intro tE; induction tE with
  | app fE aE ihf _ =>
    intro curP cnt ta revEs m onDone onFail htaL hcntEq hcntLe hcurL hcurR htaLive hm hFail hDone
    change v2IndValidAppUnwind Γc st onDone onFail (v2Obs_appDepth fE + 1) curP cnt m
    unfold v2IndValidAppUnwind
    rcases hcurL with ⟨fP, aP, hcA, hfL, haL⟩
    have hLh := lkTwoZoneExt_to_liveHeapInv (by fperm hm :
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m) hInv.1.2.2.2.2.2.1
    obtain ⟨hdr, _, htgEq, _, _, hmHdr⟩ := liveCtor_sep hLh hcA
    have ⟨eF, _, _, hGetF⟩ := v2_ctor_obj_cell64 (rt := rt) hcA (k := 0) (by simp) (by simp)
    have ⟨eA, _, _, hGetA⟩ := v2_ctor_obj_cell64 (rt := rt) hcA (k := 1) (by simp) (by simp)
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m1 => sc = 0#32 ∧ m1 = m) hIsSc
      (by dsimp only [lkIsScalarSpec]; rw [hcA.2.1]; exact ⟨rfl, rfl⟩)) fun sc m1 ⟨hsc, hm1⟩ => ?_
    cases hsc; cases hm1; rw [ite_eq_right (by decide)]
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun tag m2 => tag = 5#32 ∧ m2 = m) hTag
      (by dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcA.2.1]; decide)]
          refine ⟨hdr, _, by fperm hmHdr, ?_, rfl⟩
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htgEq]))
      fun tag m2 ⟨htag, hm2⟩ => ?_
    cases htag; cases hm2; rw [ite_eq_right (by decide)]
    by_cases hlt32 : cnt.ult 32#64 = true
    · rw [ite_eq_right (Classical.not_not.mpr hlt32)]
      have hcntLt : cnt.toNat < 32 := by simpa [BitVec.ult] using hlt32
      have htaLt : cnt.toNat < ta.length := by omega
      have hAddr : st + 2096#64 + cnt * 8#64 = st + 2096#64 + BitVec.ofNat 64 (cnt.toNat * 8) :=
        congrArg (st + 2096#64 + ·) (v2Obs_bv64_mul8 cnt)
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun arg m3 => arg = aP ∧ m3 = m) hGet
        (hGetA (by decide) m hLh _ _ ⟨rfl, rfl⟩)) fun arg m3 ⟨harg, hm3⟩ => ?_
      cases harg; cases hm3
      obtain ⟨Rta, hA1, hA2⟩ := v2Obs_array64_split_idx ta (st + 2096#64) cnt.toNat htaLt aP
      refine ⟨ta[cnt.toNat]'htaLt, _, by rw [hAddr]; have h1 := hm; rw [hA1] at h1; fperm h1,
        fun m4 hm4 => ?_⟩
      rw [hAddr] at hm4
      let ta' := ta.set cnt.toNat aP
      have hm4' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
          cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
          array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta' ⋆ F) m4 := by
        dsimp only [ta']; rw [hA2]; fperm hm4
      have hLh4 := lkTwoZoneExt_to_liveHeapInv (by fperm hm4' :
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m4) hInv.1.2.2.2.2.2.1
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun fn m5 => fn = fP ∧ m5 = m4) hGet
        (hGetF (by decide) m4 hLh4 _ _ ⟨rfl, rfl⟩)) fun fn m5 ⟨hfn, hm5⟩ => ?_
      cases hfn; cases hm5
      have hCnt1 : (cnt + 1#64).toNat = cnt.toNat + 1 := by
        rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : cnt.toNat + 1 < 2 ^ 64)]
      refine ihf fP (cnt + 1#64) ta' (revEs ++ [aE]) m4 onDone onFail (by simp [ta', htaL])
        (by simp [hCnt1, hcntEq]) (by omega) hfL (TwoZoneReach.step hcurR eF) (fun i hi hl => ?_)
        hm4' hFail (fun hP c' hE rE' tA' m' htL hcE hcL hAppEq hhL hhR hta' hm' =>
            hDone hP c' hE rE' tA' m' htL hcE hcL (by
              rw [hAppEq, List.reverse_append]; rfl) hhL hhR hta' hm')
      by_cases hiC : i = cnt.toNat
      · subst hiC
        have hE : (revEs ++ [aE])[cnt.toNat]'hi = aE := by
          simp only [List.getElem_append_right (by omega : revEs.length ≤ cnt.toNat)]
          have hz : cnt.toNat - revEs.length = 0 := by omega
          simp [hz]
        rw [hE, List.getElem_set_self]; exact ⟨haL, TwoZoneReach.step hcurR eA⟩
      · have hi0 : i < revEs.length := by simp at hi; omega
        rw [List.getElem_append_left hi0, List.getElem_set_ne (Ne.symm hiC)]
        exact htaLive i hi0 _
    · rw [ite_eq_left hlt32]; exact hFail m
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    intro curP cnt ta revEs m onDone onFail htaL hcntEq hcntLe hcurL hcurR htaLive hm _ hDone
    dsimp only [v2Obs_appDepth, v2IndValidAppUnwind]
    obtain ⟨_, hcurNs, tg, _, _, hcCur⟩ := v2Obs_liveExpr_ctor_s1 hcurL
    have hLh := lkTwoZoneExt_to_liveHeapInv (by fperm hm :
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m) hInv.1.2.2.2.2.2.1
    obtain ⟨hdr, _, htgEq, _, _, hmHdr⟩ := liveCtor_sep hLh hcCur
    have hNe5 : tg ≠ 5 := by
      have hTE : ∀ t0 objs0 sc0, LkTwoZoneCtor H LkPersistMap.empty curP t0 objs0 sc0 →
          tg = t0 := fun t0 objs0 sc0 hc0 => by
        rcases hcCur.2.2 with ⟨o1, ho1, ht1, _, _⟩ | ⟨_, hp, _⟩
        · rcases hc0.2.2 with ⟨o2, ho2, ht2, _, _⟩ | ⟨_, hp2, _⟩
          · rw [ho1] at ho2; cases ho2; omega
          · cases hp2
        · cases hp
      first
      | (rcases hcurL with ⟨_, hc0, _⟩; have := hTE _ _ _ hc0; omega)
      | (rcases hcurL with ⟨_, _, hc0, _⟩; have := hTE _ _ _ hc0; omega)
      | (rcases hcurL with ⟨_, _, _, hc0, _⟩; have := hTE _ _ _ hc0; omega)
      | (rcases hcurL with ⟨_, _, _, _, hc0, _⟩; have := hTE _ _ _ hc0; omega)
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m1 => sc = 0#32 ∧ m1 = m) hIsSc
      (by dsimp only [lkIsScalarSpec]; rw [hcurNs]; exact ⟨rfl, rfl⟩)) fun sc m1 ⟨hsc, hm1⟩ => ?_
    cases hsc; cases hm1; rw [ite_eq_right (by decide)]
    refine v2Call1_mono (v2Obs_call1_of_has
      (k := fun tag m2 => tag = BitVec.ofNat 32 tg ∧ m2 = m) hTag
      (by dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcurNs]; decide)]
          refine ⟨hdr, _, by fperm hmHdr, ?_, rfl⟩
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htgEq]))
      fun tag m2 ⟨htag, hm2⟩ => ?_
    cases htag; cases hm2
    have hlt256 : tg < 256 := by rw [← htgEq]; exact hdr.tag.isLt
    have hBvNe5 : BitVec.ofNat 32 tg ≠ 5#32 := fun h => hNe5 (by
      have h1 := congrArg BitVec.toNat h
      simp [Nat.mod_eq_of_lt (by omega : tg < 2 ^ 32)] at h1; exact h1)
    exact ⟨hBvNe5, hDone curP cnt _ revEs ta m htaL hcntEq hcntLe rfl hcurL hcurR htaLive hm⟩

private theorem v2Obs_validApp_rev {st rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {F : Mem 64 → Prop} :
    ∀ (k : Nat) (lo hi : BitVec 64) (ta : List (BitVec 64)) (es : List LkExpr) (m : Mem 64)
      (Q : Mem 64 → Prop),
      lo.toNat ≤ hi.toNat → hi.toNat ≤ es.length → es.length ≤ 32 → ta.length = 32 →
      hi.toNat - lo.toNat ≤ 2 * k + 1 →
      (∀ i (hiE : i < es.length) (hl : i < ta.length),
        LiveExprIn H (ta[i]'hl) (es[i]'hiE) ∧ HeapReach H (rcSupp R) (ta[i]'hl)) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 (st + 2096#64) ta ⋆ F) m →
      (∀ (ta' : List (BitVec 64)) (es' : List LkExpr) (m' : Mem 64),
        ta'.length = 32 → es'.length = es.length →
        (∀ i (h1 : i < es.length) (h2 : i < es'.length),
          es'[i]'h2 =
            if lo.toNat ≤ i ∧ i < hi.toNat then
              es.getD (lo.toNat + hi.toNat - 1 - i) (.bvar 0)
            else es[i]'h1) →
        (∀ i (hiE : i < es'.length) (hl : i < ta'.length),
          LiveExprIn H (ta'[i]'hl) (es'[i]'hiE) ∧ HeapReach H (rcSupp R) (ta'[i]'hl)) →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 (st + 2096#64) ta' ⋆ F) m' →
        Q m') →
      v2IndValidAppRev st Q k lo hi m := by
  intro k; induction k with
  | zero =>
    intro lo hi ta es m Q hle hhi hes htaL hbd htaLive hm hQ
    have hNotLt : ¬ ((lo + 1#64).ult hi = true) := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add]
      have hlt : lo.toNat + 1 < 2 ^ 64 := by omega
      simp [Nat.mod_eq_of_lt hlt]; omega
    refine ⟨hNotLt, hQ ta es m htaL rfl (fun i h1 _ => ?_) htaLive hm⟩
    by_cases hIn : lo.toNat ≤ i ∧ i < hi.toNat
    · rw [ite_eq_left hIn, v2Obs_list_getD_eq (by omega)]; congr 1; omega
    · rw [ite_eq_right hIn]
  | succ k ih =>
    intro lo hi ta es m Q hle hhi hes htaL hbd htaLive hm hQ
    unfold v2IndValidAppRev
    by_cases hlt : (lo + 1#64).ult hi = true
    · rw [ite_eq_left hlt]
      have hlo1 : (lo + 1#64).toNat = lo.toNat + 1 := by
        rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : lo.toNat + 1 < 2 ^ 64)]
      have hSpan : lo.toNat + 1 < hi.toNat := by
        simp only [BitVec.ult, decide_eq_true_eq] at hlt; omega
      have hHi1 : (hi - 1#64).toNat = hi.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; rfl
      have hloLt : lo.toNat < ta.length := by omega
      have hhiLt : hi.toNat - 1 < ta.length := by omega
      have hAddrLo : st + 2096#64 + lo * 8#64 = st + 2096#64 + BitVec.ofNat 64 (lo.toNat * 8) :=
        congrArg (st + 2096#64 + ·) (v2Obs_bv64_mul8 lo)
      have hAddrHi : st + 2096#64 + (hi - 1#64) * 8#64 =
          st + 2096#64 + BitVec.ofNat 64 ((hi.toNat - 1) * 8) := by
        rw [← hHi1]; exact congrArg (st + 2096#64 + ·) (v2Obs_bv64_mul8 (hi - 1#64))
      let sw := ta[lo.toNat]'hloLt
      let hv := ta[hi.toNat - 1]'hhiLt
      obtain ⟨Rlo, hLo1, hLo2⟩ := v2Obs_array64_split_idx ta (st + 2096#64) lo.toNat hloLt hv
      obtain ⟨Rhi0, hHi0, _⟩ := v2Obs_array64_split_idx ta (st + 2096#64) (hi.toNat - 1) hhiLt sw
      have hmLo : (cell64 (st + 2096#64 + lo * 8#64) sw ⋆
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ Rlo ⋆ F)) m := by
        rw [hAddrLo]; have h1 := hm; rw [hLo1] at h1; fperm h1
      have hmHi0 : (cell64 (st + 2096#64 + (hi - 1#64) * 8#64) hv ⋆
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ Rhi0 ⋆ F)) m := by
        rw [hAddrHi]; have h1 := hm; rw [hHi0] at h1; fperm h1
      refine ⟨sw, _, hmLo, ⟨hv, _, hmHi0, ⟨sw, _, hmLo, fun m1 hm1 => ?_⟩⟩⟩
      rw [hAddrLo] at hm1
      let ta1 := ta.set lo.toNat hv
      have hm1' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 (st + 2096#64) ta1 ⋆
        F) m1 := by
        dsimp only [ta1]; rw [hLo2]; fperm hm1
      have hhiLt1 : hi.toNat - 1 < ta1.length := by simp [ta1, htaL]; omega
      obtain ⟨Rhi1, hHi1a, hHi1b⟩ :=
        v2Obs_array64_split_idx ta1 (st + 2096#64) (hi.toNat - 1) hhiLt1 sw
      have hmHi1 : (cell64 (st + 2096#64 + (hi - 1#64) * 8#64) (ta1[hi.toNat - 1]'hhiLt1) ⋆
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ Rhi1 ⋆ F)) m1 := by
        rw [hAddrHi]; have h1 := hm1'; rw [hHi1a] at h1; fperm h1
      refine ⟨ta1[hi.toNat - 1]'hhiLt1, _, hmHi1, fun m2 hm2 => ?_⟩
      rw [hAddrHi] at hm2
      let ta2 := ta1.set (hi.toNat - 1) sw
      have hm2' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 (st + 2096#64) ta2 ⋆
        F) m2 := by
        dsimp only [ta2]; rw [hHi1b]; fperm hm2
      let es1 := (es.set lo.toNat (es[hi.toNat - 1]'(by omega))).set (hi.toNat - 1)
        (es[lo.toNat]'(by omega))
      have hes1L : es1.length = es.length := by simp [es1]
      have hta2Live : ∀ i (hiE : i < es1.length) (hl : i < ta2.length),
          LiveExprIn H (ta2[i]'hl) (es1[i]'hiE) ∧ HeapReach H (rcSupp R) (ta2[i]'hl) := by
        intro i hiE hl
        by_cases h1 : i = hi.toNat - 1
        · subst h1
          have hP : ta2[hi.toNat - 1]'hl = sw := by simp [ta2, ta1]
          have hE : es1[hi.toNat - 1]'hiE = es[lo.toNat]'(by omega) := by simp [es1]
          rw [hP, hE]; exact htaLive lo.toNat (by omega) hloLt
        · by_cases h2 : i = lo.toNat
          · subst h2
            have hP : ta2[lo.toNat]'hl = hv := by
              simp [ta2, ta1, List.getElem_set_ne (Ne.symm h1)]
            have hE : es1[lo.toNat]'hiE = es[hi.toNat - 1]'(by omega) := by
              simp [es1, List.getElem_set_ne (Ne.symm h1)]
            rw [hP, hE]; exact htaLive (hi.toNat - 1) (by omega) hhiLt
          · have hP : ta2[i]'hl = ta[i]'(by simp [ta2, ta1] at hl; exact hl) := by
              simp [ta2, ta1, List.getElem_set_ne (Ne.symm h1), List.getElem_set_ne (Ne.symm h2)]
            have hE : es1[i]'hiE = es[i]'(by rw [← hes1L]; exact hiE) := by
              simp [es1, List.getElem_set_ne (Ne.symm h1), List.getElem_set_ne (Ne.symm h2)]
            rw [hP, hE]; exact htaLive i _ _
      refine ih (lo + 1#64) (hi - 1#64) ta2 es1 m2 Q (by omega) (by omega) (by omega)
        (by simp [ta2, ta1,
          htaL]) (by omega) hta2Live hm2' fun ta' es' m' hta'L hes'L hMap hLive' hm' =>
        hQ ta' es' m' hta'L (hes'L.trans hes1L) (fun i h1 h2 => ?_) hLive' hm'
      have hM := hMap i (hes1L.symm ▸ h1) h2
      by_cases hIn : lo.toNat ≤ i ∧ i < hi.toNat
      · rw [ite_eq_left hIn, v2Obs_list_getD_eq (by omega)]
        by_cases hInner : (lo + 1#64).toNat ≤ i ∧ i < (hi - 1#64).toNat
        · rw [ite_eq_left hInner, v2Obs_list_getD_eq (by omega)] at hM; rw [hM]
          have hIdx : (lo + 1#64).toNat + (hi - 1#64).toNat - 1 - i =
            lo.toNat + hi.toNat - 1 - i := by
            omega
          have hNe1 : lo.toNat + hi.toNat - 1 - i ≠ hi.toNat - 1 := by omega
          have hNe2 : lo.toNat + hi.toNat - 1 - i ≠ lo.toNat := by omega
          simp only [es1, hIdx, List.getElem_set_ne hNe1.symm, List.getElem_set_ne hNe2.symm]
        · rw [ite_eq_right hInner] at hM; rw [hM]
          by_cases hiLo : i = lo.toNat
          · subst hiLo
            have hEq : lo.toNat + hi.toNat - 1 - lo.toNat = hi.toNat - 1 := by omega
            have hNe : lo.toNat ≠ hi.toNat - 1 := by omega
            simp only [es1, hEq, List.getElem_set_ne hNe.symm, List.getElem_set_self]
          · have hiHi : i = hi.toNat - 1 := by omega
            subst hiHi
            have hEq : lo.toNat + hi.toNat - 1 - (hi.toNat - 1) = lo.toNat := by omega
            simp only [es1, hEq, List.getElem_set_self]
      · rw [ite_eq_right hIn]
        have hOut : ¬ ((lo + 1#64).toNat ≤ i ∧ i < (hi - 1#64).toNat) := by omega
        rw [ite_eq_right hOut] at hM; rw [hM]
        have hNe1 : i ≠ hi.toNat - 1 := by omega
        have hNe2 : i ≠ lo.toNat := by omega
        simp only [es1, List.getElem_set_ne hNe1.symm, List.getElem_set_ne hNe2.symm]
    · rw [ite_eq_right hlt]
      have hSpan : hi.toNat ≤ lo.toNat + 1 := by
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add] at hlt
        have hlt1 : lo.toNat + 1 < 2 ^ 64 := by omega
        simp [Nat.mod_eq_of_lt hlt1] at hlt; omega
      refine hQ ta es m htaL rfl (fun i h1 _ => ?_) htaLive hm
      by_cases hIn : lo.toNat ≤ i ∧ i < hi.toNat
      · rw [ite_eq_left hIn, v2Obs_list_getD_eq (by omega)]; congr 1; omega
      · rw [ite_eq_right hIn]

private theorem v2Obs_validApp_params {Γc : Env}
    {st rt pool nparams indName indConst nindices : BitVec 64}
    {params ta : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {parFids : List LkName} {argEs : List LkExpr} {F : Mem 64 → Prop}
    (hEqv : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec)
    (hInv : v2HeapInv H R)
    (hnpLe : nparams.toNat ≤ 16) (hParLen : params.length = 16) (htaL : ta.length = 32)
    (hFidsLen : parFids.length = nparams.toNat) (hArgLen : nparams.toNat ≤ argEs.length)
    (hParLive : ∀ k (hk : k < nparams.toNat) (hl : k < params.length),
      LiveExprIn H (params[k]'hl) (.fvar (parFids[k]'(by omega))) ∧
      HeapReach H (rcSupp R) (params[k]'hl))
    (hArgLive : ∀ k (hk : k < argEs.length) (hl : k < ta.length),
      LiveExprIn H (ta[k]'hl) (argEs[k]'hk) ∧ HeapReach H (rcSupp R) (ta[k]'hl)) :
    ∀ (k : Nat) (i : BitVec 64) (m : Mem 64)
      (onDone : BitVec 64 → Mem 64 → Prop) (onRet : BitVec 32 → Mem 64 → Prop),
      i.toNat ≤ nparams.toNat → nparams.toNat - i.toNat ≤ k →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
        array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta ⋆ F) m →
      (∀ rc m', rc ≠ 1#32 → onRet rc m') →
      (∀ m', (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
        array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta ⋆ F) m' →
        (∀ j, i.toNat ≤ j → ∀ (hj2 : j < nparams.toNat),
          argEs[j]'(by omega) = .fvar (parFids[j]'(by omega))) →
        onDone nparams m') →
      v2IndValidAppParams Γc st onDone onRet k i m := by
  intro k; induction k with
  | zero =>
    intro i m onDone _ hiLe hbd hm _ hDone
    have hiEq : i = nparams := BitVec.eq_of_toNat_eq (by omega)
    rw [hiEq]
    refine ⟨nparams, _, by fperm hm,
      by simp [BitVec.ult], hDone m hm fun j hj1 hj2 => by omega⟩
  | succ k ih =>
    intro i m onDone onRet hiLe hbd hm hRet hDone
    unfold v2IndValidAppParams
    refine ⟨nparams, _, by fperm hm, ?_⟩
    dsimp only
    by_cases hlt : i.ult nparams = true
    · rw [ite_eq_left hlt]
      have hiLt : i.toNat < nparams.toNat := by simpa [BitVec.ult] using hlt
      have hPiLt : i.toNat < params.length := by omega
      have hAiLt : i.toNat < ta.length := by omega
      have hAddrP : st + 272#64 + i * 8#64 = st + 272#64 + BitVec.ofNat 64 (i.toNat * 8) :=
        congrArg (st + 272#64 + ·) (v2Obs_bv64_mul8 i)
      have hAddrA : st + 2096#64 + i * 8#64 = st + 2096#64 + BitVec.ofNat 64 (i.toNat * 8) :=
        congrArg (st + 2096#64 + ·) (v2Obs_bv64_mul8 i)
      obtain ⟨Rp, hP1, _⟩ := v2Obs_array64_split_idx params (st + 272#64) i.toNat hPiLt 0#64
      obtain ⟨Ra, hA1, _⟩ := v2Obs_array64_split_idx ta (st + 2096#64) i.toNat hAiLt 0#64
      refine ⟨rt, _, by fperm hm, ⟨pool, _, by fperm hm,
        ⟨params[i.toNat]'hPiLt, _, by rw [hAddrP]; have h1 := hm; rw [hP1] at h1; fperm h1,
         ⟨ta[i.toNat]'hAiLt, _, by rw [hAddrA]; have h1 := hm; rw [hA1] at h1; fperm h1, ?_⟩⟩⟩⟩
      dsimp only
      refine v2Call1_mono (v2Obs_twoZoneExt_expr_eqv hEqv hInv
        (hParLive i.toNat hiLt hPiLt).1 (hParLive i.toNat hiLt hPiLt).2
        (hArgLive i.toNat (by omega) hAiLt).1 (hArgLive i.toNat (by omega) hAiLt).2
        (by fperm hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
          (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
           cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
           cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
           array64 (st + 2096#64) ta ⋆ F)) m))
        fun peq m2 ⟨hm2', hpeq⟩ => ?_
      have hm2 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
        array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta ⋆ F) m2 := by fperm hm2'
      by_cases h2 : peq = 2#32
      · rw [ite_eq_left h2]; exact hRet 2#32 m2 (by decide)
      · rw [ite_eq_right h2]
        by_cases h0 : peq = 0#32
        · rw [ite_eq_left h0]; exact hRet 0#32 m2 (by decide)
        · rw [ite_eq_right h0]
          have hEqvT : (LkExpr.fvar (parFids[i.toNat]'(by omega))).eqv
              (argEs[i.toNat]'(by omega)) = true := by
            rcases hpeq with rfl | rfl
            · cases h : (LkExpr.fvar (parFids[i.toNat]'(by omega))).eqv
                  (argEs[i.toNat]'(by omega))
              · simp [h] at h0
              · rfl
            · exact absurd rfl h2
          have hArgEq : argEs[i.toNat]'(by omega) = .fvar (parFids[i.toNat]'(by omega)) := by
            cases hA : argEs[i.toNat]'(by omega) with
            | fvar fid' =>
              rw [hA] at hEqvT
              simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at hEqvT
              rw [hEqvT]
            | bvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
              | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
              rw [hA] at hEqvT; simp [LkExpr.eqv, LkExpr.eqWith] at hEqvT
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : i.toNat + 1 < 2 ^ 64)]
          exact ih (i + 1#64) m2 onDone onRet (by omega) (by omega) hm2 hRet
            fun m' hm' hRest => hDone m' hm' fun j hj1 hj2 => by
              by_cases hji : j = i.toNat
              · subst hji; exact hArgEq
              · exact hRest j (by omega) hj2
    · rw [ite_eq_right hlt]
      have hiEq : i = nparams := BitVec.eq_of_toNat_eq (by
        simp only [BitVec.ult, decide_eq_true_eq] at hlt; omega)
      subst hiEq
      exact hDone m hm fun j hj1 hj2 => by omega

private theorem v2Obs_validApp_idxs {Γc : Env}
    {st rt pool nparams indName indConst nindices cnt : BitVec 64}
    {params ta : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {indNm : LkName} {argEs : List LkExpr} {F : Mem 64 → Prop}
    (hCal : V2IndObsPosHelperCallees Γc)
    (hInv : v2HeapInv H R)
    (hFr : LkExtFramed ext (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
      cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
      cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
      array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta ⋆ F))
    (hIndNm : LiveNameIn H indName indNm) (hIndNmR : HeapReach H (rcSupp R) indName)
    (htaL : ta.length = 32) (hcntEq : cnt.toNat = argEs.length) (hcntLe : cnt.toNat ≤ 32)
    (hArgLive : ∀ k (hk : k < argEs.length) (hl : k < ta.length),
      LiveExprIn H (ta[k]'hl) (argEs[k]'hk) ∧ HeapReach H (rcSupp R) (ta[k]'hl)) :
    ∀ (k : Nat) (i : BitVec 64) (m : Mem 64),
      i.toNat ≤ cnt.toNat → cnt.toNat - i.toNat ≤ k →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
        array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta ⋆ F) m →
      v2IndValidAppIdxs Γc st cnt 0#64
        (fun r _ => r.1 = 1#32 → ∀ j, i.toNat ≤ j → ∀ (hj2 : j < argEs.length),
          v2Obs_lkExprHasOcc indNm (argEs[j]'hj2) = false) k i m := by
  intro k; induction k with
  | zero =>
    intro i m hiLe hbd _
    have hNotLt : ¬ (i.ult cnt = true) := by simp [BitVec.ult]; omega
    exact ⟨hNotLt, fun _ j hj1 hj2 => by omega⟩
  | succ k ih =>
    intro i m hiLe hbd hm
    unfold v2IndValidAppIdxs
    by_cases hlt : i.ult cnt = true
    · rw [ite_eq_left hlt]
      have hiLt : i.toNat < cnt.toNat := by simpa [BitVec.ult] using hlt
      have hAiLt : i.toNat < ta.length := by omega
      have hAddrA : st + 2096#64 + i * 8#64 = st + 2096#64 + BitVec.ofNat 64 (i.toNat * 8) :=
        congrArg (st + 2096#64 + ·) (v2Obs_bv64_mul8 i)
      obtain ⟨Ra, hA1, _⟩ := v2Obs_array64_split_idx ta (st + 2096#64) i.toNat hAiLt 0#64
      refine ⟨rt, _, by fperm hm, ⟨pool, _, by fperm hm, ⟨indName, _, by fperm hm,
        ⟨ta[i.toNat]'hAiLt, _, by rw [hAddrA]; have h1 := hm; rw [hA1] at h1; fperm h1, ?_⟩⟩⟩⟩
      dsimp only
      obtain ⟨hAiL, hAiR⟩ := hArgLive i.toNat (by omega) hAiLt
      refine v2Call1_mono (v2Obs_hasOcc_walk hCal hInv hFr hIndNm hIndNmR hAiL hAiR
        (by fperm hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
          (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
           cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
           cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
           array64 (st + 2096#64) ta ⋆ F)) m))
        fun ho m1 ⟨hm1', _, hno⟩ => ?_
      have hm1 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
        array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta ⋆ F) m1 := by fperm hm1'
      by_cases h2 : ho = 2#32
      · rw [ite_eq_left h2]; intro h1; exact absurd h1 (by decide)
      · rw [ite_eq_right h2]
        by_cases h0 : ho ≠ 0#32
        · rw [ite_eq_left h0]; intro h1; exact absurd h1 (by decide)
        · rw [ite_eq_right h0, ite_eq_left rfl]
          have hNoI : v2Obs_lkExprHasOcc indNm (argEs[i.toNat]'(by omega)) = false :=
            hno (Classical.not_not.mp h0)
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : i.toNat + 1 < 2 ^ 64)]
          have hSub := ih (i + 1#64) m1 (by omega) (by omega) hm1
          have hMono : ∀ (n : Nat) (j0 : BitVec 64) (mx : Mem 64) (Q1 Q2 : Post [i32]),
              (∀ r my, Q1 r my → Q2 r my) →
              v2IndValidAppIdxs Γc st cnt 0#64 Q1 n j0 mx →
              v2IndValidAppIdxs Γc st cnt 0#64 Q2 n j0 mx := by
            intro n; induction n with
            | zero => intro _ _ _ _ imp ⟨h1, h2⟩; exact ⟨h1, imp _ _ h2⟩
            | succ n ihn =>
              intro j0 mx Q1 Q2 imp hl
              unfold v2IndValidAppIdxs at hl ⊢
              refine v2Obs_if_mono hl (fun _ h => v2Rd64_mono h fun _ _ h =>
                v2Rd64_mono h fun _ _ h => v2Rd64_mono h fun _ _ h =>
                v2Rd64_mono h fun _ _ h => v2Call1_mono h fun _ _ h =>
                v2Obs_if_mono h (fun _ h => imp _ _ h) fun _ h =>
                v2Obs_if_mono h (fun _ h => imp _ _ h) fun _ h =>
                by rw [ite_eq_left rfl] at h ⊢; exact ihn _ _ _ _ imp h)
                (fun _ h => imp _ _ h)
          exact hMono k (i + 1#64) m1 _ _ (fun r _ hRest h1 j hj1 hj2 => by
            by_cases hji : j = i.toNat
            · subst hji; exact hNoI
            · exact hRest h1 j (by omega) hj2) hSub
    · rw [ite_eq_right hlt]
      have hge : cnt.toNat ≤ i.toNat := by simp [BitVec.ult] at hlt; omega
      exact fun _ j hj1 hj2 => by omega

public section

/-- **Compiled `lk_v2_ind_is_valid_app` Observation Walk (`v2Obs_validApp_walk`, `outIdxs = 0`)
— ZERO `hSpecTriv`**: constructively walks all 4 loops of `v2IndIsValidAppSpec` and conjoins with
`lkV2IndIsValidAppSpec`, proving on `res = 1#32` that `tE` is syntactically
`v2Obs_lkMkAppN (.const indNm (lps.map .param)) (parFids.map .fvar ++ idxEs)` with
`idxEs.length = nindices.toNat` and `∀ ie ∈ idxEs, v2Obs_lkExprHasOcc indNm ie = false`! -/
theorem v2Obs_validApp_walk {Γc : Env}
    {st rt pool nparams indName indConst nindices t : BitVec 64}
    {params ta : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {lps parFids : List LkName} {indNm : LkName} {tE : LkExpr}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hCal : V2IndObsPosHelperCallees Γc)
    (hEqvH : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParLen : params.length = 16) (htaL : ta.length = 32)
    (hFidsLen : parFids.length = nparams.toNat)
    (hInv : v2HeapInv H R)
    (htL : LiveExprIn H t tE) (htR : HeapReach H (rcSupp R) t)
    (hIcL : LiveExprIn H indConst (.const indNm (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp R) indConst)
    (hIndNm : LiveNameIn H indName indNm) (hIndNmR : HeapReach H (rcSupp R) indName)
    (hParLive : ∀ k (hk : k < nparams.toNat) (hl : k < params.length),
      LiveExprIn H (params[k]'hl) (.fvar (parFids[k]'(by omega))) ∧
      HeapReach H (rcSupp R) (params[k]'hl))
    (hFrOf : ∀ ta' : List (BitVec 64), ta'.length = 32 →
      LkExtFramed ext (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
        cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
        cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
        array64 (st + 2096#64) ta' ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
      cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
      cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
      array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta ⋆ F) m) :
    v2Call1 Γc "lk_v2_ind_is_valid_app" [i64, i64, i64] i32 (st, t, 0#64, ())
      (fun res m' =>
        (∃ ta', ta'.length = 32 ∧
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
            cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
            cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
            array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta' ⋆ F) m') ∧
        (res = 0#32 ∨ res = 1#32 ∨ res = 2#32) ∧
        (res = 1#32 → ∃ idxEs : List LkExpr,
          idxEs.length = nindices.toNat ∧
          tE = v2Obs_lkMkAppN (.const indNm (lps.map LkLevel.param))
            (parFids.map LkExpr.fvar ++ idxEs) ∧
          ∀ ie ∈ idxEs, v2Obs_lkExprHasOcc indNm ie = false)) m := by
  have hCal' := hCal
  obtain ⟨_, hConj, _, _, hVaSpec, hVaSafe, hIsSc, hTag, hGet, _, _, _, _⟩ := hCal'
  have hSafe : Γc "lk_v2_ind_is_valid_app" [i64, i64, i64] [i32] (st, t, 0#64, ()) m
      (fun r m' => (∃ ta', ta'.length = 32 ∧
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
          cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
          array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta' ⋆ F) m') ∧
        (r.1 = 0#32 ∨ r.1 = 1#32 ∨ r.1 = 2#32)) (fun _ _ _ _ => False) :=
    hVaSafe (st, t, 0#64, ()) m _ _
      ⟨rt, pool, nparams, indName, indConst, nindices, params, ta, [], H, ext, R, tE,
       .const indNm (lps.map LkLevel.param), indNm, F,
       hnpLe, hniLe, hParLen, htaL, fun h => absurd rfl h,
       hInv, htL, htR, hIcL, hIcR, hIndNm, hIndNmR,
       fun k hk hl => ⟨_, (hParLive k hk hl).1, (hParLive k hk hl).2⟩,
       by simp only [↓reduceIte]; exact fun q c hq mx hmx => hFrOf ta htaL q c hq mx (by fperm hmx),
       by simp only [↓reduceIte]; fperm hm,
       fun res ta' _ m' hres hta'L _ _ hm' =>
         ⟨⟨ta', hta'L, by simp only [↓reduceIte] at hm'; fperm hm'⟩, hres⟩⟩
  have hSem : Γc "lk_v2_ind_is_valid_app" [i64, i64, i64] [i32] (st, t, 0#64, ()) m
      (fun r _ => r.1 = 1#32 → ∃ idxEs : List LkExpr,
        idxEs.length = nindices.toNat ∧
        tE = v2Obs_lkMkAppN (.const indNm (lps.map LkLevel.param))
          (parFids.map LkExpr.fvar ++ idxEs) ∧
        ∀ ie ∈ idxEs, v2Obs_lkExprHasOcc indNm ie = false) (fun _ _ _ _ => False) := by
    refine hVaSpec (st, t, 0#64, ()) m _ _ ?_
    dsimp only [v2IndIsValidAppSpec]
    refine ⟨nparams, _, by fperm hm, ⟨nindices, _, by fperm hm, ⟨v2Obs_appDepth tE, ?_⟩⟩⟩
    refine v2Obs_validApp_unwind hIsSc hTag hGet hInv tE t 0#64 ta [] m _ _ htaL rfl (by decide)
      htL htR (fun _ hi _ => nomatch hi) hm (fun _ h1 => absurd h1 (by decide))
      fun headP cnt headE revEs ta1 m1 hta1L hcntEq hcntLe hAppEq hHeadL hHeadR hta1Live hm1 => ?_
    by_cases hNeCnt : cnt ≠ nparams + nindices
    · rw [ite_eq_left hNeCnt]; intro h1; exact absurd h1 (by decide)
    · rw [ite_eq_right hNeCnt]
      have hCntSum : cnt = nparams + nindices := Classical.not_not.mp hNeCnt
      have hCntNat : cnt.toNat = nparams.toNat + nindices.toNat := by
        rw [hCntSum, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      refine ⟨cnt.toNat, v2Obs_validApp_rev cnt.toNat 0#64 cnt ta1 revEs m1 _
        (Nat.zero_le _) (by omega) (by omega) hta1L (by omega) hta1Live
        (by fperm hm1) fun ta2 argEs m2 hta2L hargLen hRevMap hta2Live hm2 => ?_⟩
      have hm2' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
          cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
          array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta2 ⋆ F) m2 := by fperm hm2
      have hArgEqRev : argEs = revEs.reverse := by
        apply List.ext_getElem (by simp [hargLen])
        intro i hi1 hi2
        have hm := hRevMap i (by omega) hi1
        have hIn : (0#64 : BitVec 64).toNat ≤ i ∧ i < cnt.toNat := by simp; omega
        rw [ite_eq_left hIn, v2Obs_list_getD_eq (by simp; omega)] at hm
        rw [hm, List.getElem_reverse]
        congr 1; simp; omega
      refine ⟨rt, _, by fperm hm2', ⟨pool, _, by fperm hm2', ⟨indConst, _, by fperm hm2', ?_⟩⟩⟩
      dsimp only
      refine v2Call1_mono (v2Obs_twoZoneExt_expr_eqv hEqvH hInv hHeadL hHeadR hIcL hIcR
        (by fperm hm2' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
          (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
           cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
           cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
           array64 (st + 2096#64) ta2 ⋆ F)) m2))
        fun heq m3 ⟨hm3', hheq⟩ => ?_
      have hm3 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
          cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
          array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta2 ⋆ F) m3 := by fperm hm3'
      by_cases h2 : heq = 2#32
      · rw [ite_eq_left h2]; intro h1; exact absurd h1 (by decide)
      · rw [ite_eq_right h2]
        by_cases h0 : heq = 0#32
        · rw [ite_eq_left h0]; intro h1; exact absurd h1 (by decide)
        · rw [ite_eq_right h0]
          have hHeadEq : headE = .const indNm (lps.map LkLevel.param) := by
            apply v2Obs_eqv_const_inv
            rcases hheq with rfl | rfl
            · cases h : headE.eqv (.const indNm (lps.map LkLevel.param))
              · simp [h] at h0
              · rfl
            · exact absurd rfl h2
          refine ⟨nparams.toNat, v2Obs_validApp_params hEqvH hInv hnpLe hParLen hta2L
            hFidsLen (by omega) hParLive hta2Live nparams.toNat 0#64 m3 _ _ (Nat.zero_le _)
            (by simp) hm3 (fun rc _ hne h1 => absurd h1 hne) fun m4 hm4 hParEqs => ?_⟩
          refine ⟨nindices.toNat, ?_⟩
          have hIdxs := v2Obs_validApp_idxs hCal hInv (hFrOf ta2 hta2L) hIndNm hIndNmR hta2L
            (by omega) hcntLe hta2Live nindices.toNat nparams m4 (by omega) (by omega) hm4
          have hMono : ∀ (n : Nat) (j0 : BitVec 64) (mx : Mem 64) (Q1 Q2 : Post [i32]),
              (∀ r my, Q1 r my → Q2 r my) →
              v2IndValidAppIdxs Γc st cnt 0#64 Q1 n j0 mx →
              v2IndValidAppIdxs Γc st cnt 0#64 Q2 n j0 mx := by
            intro n; induction n with
            | zero => intro _ _ _ _ imp ⟨h1, h2⟩; exact ⟨h1, imp _ _ h2⟩
            | succ n ihn =>
              intro j0 mx Q1 Q2 imp hl
              unfold v2IndValidAppIdxs at hl ⊢
              refine v2Obs_if_mono hl (fun _ h => v2Rd64_mono h fun _ _ h =>
                v2Rd64_mono h fun _ _ h => v2Rd64_mono h fun _ _ h =>
                v2Rd64_mono h fun _ _ h => v2Call1_mono h fun _ _ h =>
                v2Obs_if_mono h (fun _ h => imp _ _ h) fun _ h =>
                v2Obs_if_mono h (fun _ h => imp _ _ h) fun _ h =>
                by rw [ite_eq_left rfl] at h ⊢; exact ihn _ _ _ _ imp h)
                (fun _ h => imp _ _ h)
          refine hMono nindices.toNat nparams m4 _ _ (fun r _ hNo h1 => ?_) hIdxs
          refine ⟨argEs.drop nparams.toNat, by simp [hargLen]; omega, ?_, fun ie hie => ?_⟩
          · have hTake : argEs.take nparams.toNat = parFids.map LkExpr.fvar := by
              apply List.ext_getElem (by simp [hFidsLen, hargLen]; omega)
              intro j hj1 hj2
              rw [List.getElem_take, List.getElem_map]
              exact hParEqs j (Nat.zero_le _) (by simp [hFidsLen] at hj2; omega)
            have hSplit : argEs = parFids.map LkExpr.fvar ++ argEs.drop nparams.toNat := by
              rw [← hTake, List.take_append_drop]
            rw [← hSplit, hArgEqRev, ← hHeadEq]
            simpa [v2Obs_lkMkAppN] using hAppEq.symm
          · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hie
            rw [List.getElem_drop]
            exact hNo h1 (nparams.toNat + j) (Nat.le_add_right _ _)
              (by simp at hj; omega)
  exact ⟨_, hConj hSafe hSem, fun _ _ ⟨⟨hta', hres⟩, hok⟩ => ⟨hta', hres, hok⟩⟩

end

#assert_std3 v2Obs_appDepth
#assert_std3 v2Obs_twoZoneExt_expr_eqv
#assert_std3 v2Obs_validApp_walk

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage3Pos
