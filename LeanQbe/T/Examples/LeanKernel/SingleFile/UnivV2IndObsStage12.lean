/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage1Walk
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Compiled Stages 1 & 2 Observation Hub
(`SingleFile/UnivV2IndObsStage12`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`,
`0` `maxHeartbeats`, `0` new `structure`/`inductive`/`class`/`abbrev .*Hyp`) compiled observation
extraction for **Stage 1 (`lk_v2_ind_check_type`)** (re-exported via `UnivV2IndObsStage1Walk`) and
**Stage 2 (`lk_v2_ind_check_flags_and_elim`)** of `SimpleInductV2`:

1. **Zero `hSpecTriv` Stage-2 Execution Witness (`v2Obs_checkFlags_spec_triv`)**:
   - Directly constructs `v2IndCheckFlagsAndElimSpec Γc (st, ()) m1 (fun _ _ => True) _` from
     `V2IndObsStage2Callees Γc` + `V2IndObsSt1` using finite termination bounds
     (`lkIt.ctors.length`, `v2ForallArity`, `v2_elimCand_exists_fresh` pigeonhole).
2. **Stage 2 (`lk_v2_ind_check_flags_and_elim`) Observation Walk (`v2Obs_checkFlags_walk` &
   `v2Obs_stage2_check_flags_and_elim`)**:
   - Steps `v2IndCheckFlagsAndElimSpec` directly from `V2IndObsSt1` (ZERO `hSpecTriv`!), proving
     ALL 6 conjuncts of `v2Stage2CheckOk` from compiled flag guards + `lk_level_normalizes_to_zero`
     (`lkLevel_isAlwaysZero_to_vLevel`), while preserving full Stage-3-ready `V2IndObsSt2`
     (`v2IndTcPre`, `V2IndObsEnvTableAligned`, `lctx`, `par`, `indConst`, `lvls`, `rnm`, `elimLvl`,
     `V2IndObsHookGuard`) — matching `v2IndStagesObs.2` directly.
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
    throwError "architecture-specific import leaked into UnivV2IndObsStage12: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage12

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsData Core.ProofsTwoZone Core.ProofsCoreAlgName Core.ProofsCoreAlgName2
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
open UnivAlgLevelWpBase (lkTwoZoneExt_split_ro lkTwoZoneExt_level_is_never_zero)
open UnivTcCicRuntimeWpBase (lkHeapObjsMem_to_levelMemAt)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcCicEnvWpBase (liveNameIn_to_upNameAt liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivMpzBoundLeBase (LkHeapStrictSub lkHeapReachPart lkHeapStrictSub_le heapReach_mono_le_sub
  heapReach_mono_leOn_sub lkNatPairCompat_of_liveHeapInv_sub)
open UnivMpzBoundLeCache (lkLiveHeapInv_of_sub)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSoundTop
open UnivV2SimpleIndExtractTop
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState
open UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeStOps
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeChecks1
open UnivV2SimpleIndSafeTop
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1
open UnivV2IndObsStage1Loop UnivV2IndObsStage1Walk

/-! ## 1. Stage-2 Callee Bundle & Direct `v2IndCheckFlagsAndElimSpec` Execution Witness -/

public section

/-- Pure-`Prop` L1 + Stage-2 callee bundle for `lk_v2_ind_check_flags_and_elim` (ZERO TC calls!). -/
@[expose] def V2IndObsStage2Callees (Γc : Env) : Prop :=
  v2ObsEnvPostMono Γc ∧ v2ObsEnvConj Γc ∧
  Γc.Has "lk_v2_ind_check_flags_and_elim" lkV2IndCheckFlagsSpec ∧
  Γc.Has "lk_v2_ind_check_flags_and_elim" (v2IndCheckFlagsAndElimSpec Γc) ∧
  Γc.Has "lk_level_normalizes_to_zero" lkLevelNormalizesToZeroSpec ∧
  Γc.Has "lk_indtype_is_impredicative" (lkScalarU8GetSpec 24) ∧
  Γc.Has "lk_indtype_is_k" (lkScalarU8GetSpec 25) ∧
  Γc.Has "lk_indtype_has_projections" (lkScalarU8GetSpec 26) ∧
  Γc.Has "lk_indtype_has_eta" (lkScalarU8GetSpec 27) ∧
  Γc.Has "lk_indtype_has_large_elim" (lkScalarU8GetSpec 28) ∧
  Γc.Has "lk_is_scalar" lkIsScalarSpec ∧
  Γc.Has "lk_obj_tag" lkObjTagSpec ∧
  Γc.Has "lk_ctor_get" lkCtorGetSpec ∧
  Γc.Has "lk_ctor_decl_type" (lkFieldGetSpec 1) ∧
  (Γc.Has "lk_v2_ind_has_occ" lkV2IndHasOccSpec ∧
   Γc.Has "lk_v2_ind_has_occ" v2ObsHasOccValSpec) ∧
  Γc.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameSpec ∧
  Γc.Has "lk_inc" lkIncSpec ∧
  Γc.Has "lk_dec" lkDecExtCoreSpec ∧
  Γc.Has "lk_v2_ind_name_in_list" lkV2IndNameInListSpec ∧
  Γc.Has "lk_name_append_index_after" v2NameAppendIdxAfterSpec ∧
  Γc.Has "lk_level_mk_param" v2LevelMkParamSpec ∧
  Γc.Has "lk_level_zero" lkLevelZeroSpec

end

private theorem v2Obs_triv_pickElim {Γc : Env}
    {st rt pool lparams nparams indType indName ctors nctors resLvlPtr nindices : BitVec 64}
    {isNz bImp bK bPrj bEta bLE isRec1 : BitVec 32}
    {H0 : LkHeapMap} {ext : AllocMap} {R : Bag} {lps : List LkName}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hCal : V2IndObsStage2Callees Γc)
    (hLpsNd : lps.Nodup) (hLps : LiveLpsIn H0 lparams lps) (hLpsR : HeapReach H0 (rcSupp R) lparams)
    (hInv : v2HeapInv H0 R)
    (hFr : LkExtFramed ext (v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
      resLvlPtr 0#64 isNz bImp bK bPrj bEta bLE isRec1 nindices F))
    (hm : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
      v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
        resLvlPtr 0#64 isNz bImp bK bPrj bEta bLE isRec1 nindices F) m) :
    v2IndFlagsPickElim Γc st rt (fun _ _ => True) m := by
  have hCal' := hCal
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hMkShort, hInc, hDec, hNmInL,
    hAppendIdx, hMkParam, _⟩ := hCal'
  let Sl := v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
    resLvlPtr 0#64 isNz bImp bK bPrj bEta bLE isRec1 nindices F
  unfold v2IndFlagsPickElim
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun ub m4 => ub = 0#64 ∨ ∃ H1, ub ≠ 0#64 ∧ H0 ⊆_heap H1 ∧
      v2HeapInv H1 (rcAdd1 R ub) ∧ LiveNameIn H1 ub (v2ElimCandName 0) ∧
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ Sl) m4)
    hMkShort ⟨H0, ext, R, Sl, by decide, hInv, hFr, hm,
      fun _ _ _ _ _ => Or.inl rfl,
      fun ub H1 m4 huNe hSub hInv1 huNm hm4 => Or.inr ⟨H1, huNe, hSub, hInv1, huNm, hm4⟩⟩)
    fun ub m4 hub => ?_
  by_cases hub0 : ub = 0#64
  · rw [ite_eq_left hub0]; trivial
  · rw [ite_eq_right hub0]
    rcases hub with h0 | ⟨H1, _, hSub01, hInv1, huNm1, hm4⟩
    · exact absurd h0 hub0
    have hLe01 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H1 := hSub01.anti fun _ _ => trivial
    refine v2Call_mono (v2Obs_call0_of_has hInc
      (v2HeapInv_inc hInv1 (v2_liveName_liveObj huNm1)
        (Or.inr (Or.inr (TwoZoneReach.root (by
          simp only [rcSupp, rcAdd1, ↓reduceIte]; omega)))) hm4
        (fun m5 hle12 hInv2 hm5 => And.intro hle12 (And.intro hInv2 hm5))))
      fun _ m5 ⟨hle12, hInv2, hm5⟩ => ?_
    let H2 := H1.incAtN ub 1
    have hLe02 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H2 :=
      LkHeapLeOn.trans hLe01
        ((hle12.anti fun _ _ => trivial).anti fun _ _ => trivial)
    have huBase2 : LiveNameIn H2 ub (v2ElimCandName 0) :=
      liveNameIn_mono_on (hle12.anti fun _ _ => trivial) (heapClosed_reach H1 _)
        (TwoZoneReach.root (R := fun _ => True) trivial) huNm1
    have hLh2 : LkLiveHeapInv rt H2 m5 :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hm5) hInv2.1.2.2.2.2.2.1
    have hLps2 : LiveLpsIn H2 lparams lps :=
      liveLpsIn_mono_on hLe02 (heapClosed_reach H0 _) hLpsR hLps
    obtain ⟨target, hTgtLe, hTgtNotIn⟩ := v2_elimCand_exists_fresh lps
    have hLenLe : lps.length ≤ 2 ^ 60 + 1 := v2_liveLps_nodup_len_le hLh2 hLps2 hLpsNd
    have hInv2' : v2HeapInv H2 (bagAdd (v2BagOfOptPtr ub) (bagAdd (v2BagOfOptPtr ub) R)) := by
      have hEq : rcAdd1 (rcAdd1 R ub) ub =
          bagAdd (v2BagOfOptPtr ub) (bagAdd (v2BagOfOptPtr ub) R) := by
        funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hub0]
        simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv2
    have hOnDone : ∀ (ucur : BitVec 64) (HI : LkHeapMap) (m6 : Mem 64),
        ucur ≠ 0#64 → (∃ nmC, LiveNameIn HI ucur nmC) →
        v2HeapInv HI (bagAdd (v2BagOfOptPtr ucur) (bagAdd (v2BagOfOptPtr ub) R)) →
        (LkTwoZoneExtInv rt HI LkPersistMap.empty ext ⋆ Sl) m6 →
        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ub, ()) (fun _ m7 =>
          v2Call1 Γc "lk_level_mk_param" [i64, i64] i64 (rt, ucur, ()) (fun el m8 =>
            if el = 0#64 then True else v2Wr64 (st + 120#64) el (fun _ => True) m8) m7) m6 := by
      intro ucur HI m6 huCNe ⟨nmC, hucL⟩ hInvI hm6
      have hInvID : v2HeapInv HI (rcAdd1 (rcAdd1 R ucur) ub) := by
        have hEq : rcAdd1 (rcAdd1 R ucur) ub =
            bagAdd (v2BagOfOptPtr ucur) (bagAdd (v2BagOfOptPtr ub) R) := by
          funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right huCNe, ite_eq_right hub0]; simp only [bagSingle]
          by_cases h1 : q = ub <;> by_cases h2 : q = ucur <;> simp [h1, h2] <;> omega
        exact hEq ▸ hInvI
      refine ⟨_, hDec (rt, ub, ()) m6 _ _ (v2HeapInv_dec hFr hInvID hm6
        fun _ H7 m7 hle67 _ hInv7 hm7 => ?_), fun _ _ h => h⟩
      have hucL7 : LiveNameIn H7 ucur nmC :=
        liveNameIn_mono_on hle67 (heapClosed_reach HI _)
          (TwoZoneReach.root (by simp only [rcSupp, rcAdd1, ↓reduceIte]; omega)) hucL
      refine v2Call1_mono (v2Obs_call1_of_has
        (k := fun el m8 => ∃ H8, (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext ⋆ Sl) m8)
        hMkParam ⟨H7, ext, R, nmC, Sl, hInv7, hFr, hucL7, hm7,
          fun _ H8 m8 _ _ _ hm8 => ⟨H8, hm8⟩⟩) fun el m8 ⟨H8, hm8⟩ => ?_
      by_cases hel0 : el = 0#64
      · rw [ite_eq_left hel0]; trivial
      · rw [ite_eq_right hel0]
        refine ⟨0#64, _, by dsimp only [Sl] at hm8; unfold v2CfSliceMem at hm8; fperm hm8,
          fun _ _ => trivial⟩
    have hLoop : ∀ (rem : Nat) (ucur idx : BitVec 64) (HI : LkHeapMap) (mI : Mem 64),
        1 ≤ idx.toNat → idx.toNat ≤ target + 1 → target + 1 - idx.toNat ≤ rem →
        ucur ≠ 0#64 → LiveNameIn HI ub (v2ElimCandName 0) →
        LiveNameIn HI ucur (v2ElimCandName (idx.toNat - 1)) →
        LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 HI →
        v2HeapInv HI (bagAdd (v2BagOfOptPtr ucur) (bagAdd (v2BagOfOptPtr ub) R)) →
        (LkTwoZoneExtInv rt HI LkPersistMap.empty ext ⋆ Sl) mI →
        v2IndFreshElimLoop Γc st rt ub (fun ucur' m6 =>
          v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ub, ()) (fun _ m7 =>
            v2Call1 Γc "lk_level_mk_param" [i64, i64] i64 (rt, ucur', ()) (fun el m8 =>
              if el = 0#64 then True else v2Wr64 (st + 120#64) el (fun _ => True) m8) m7) m6)
          (fun _ => True) rem ucur idx mI := by
      intro rem; induction rem with
      | zero =>
        intro ucur idx HI mI hidx1 hidxLe hrem huCNe _ huCI hle0I hInvI hmI
        have hEqT : idx.toNat - 1 = target := by omega
        have hLpsI : LiveLpsIn HI lparams lps :=
          liveLpsIn_mono_on hle0I (heapClosed_reach H0 _) hLpsR hLps
        have hLhI : LkLiveHeapInv rt HI mI :=
          lkTwoZoneExt_to_liveHeapInv (by fperm hmI) hInvI.1.2.2.2.2.2.1
        let RI := bagAdd (v2BagOfOptPtr ucur) (bagAdd (v2BagOfOptPtr ub) R)
        let HI_sub := lkHeapReachPart HI (rcSupp RI)
        have hSub := v2HeapInv_strictSub hInvI
        have hLePart : LkHeapLeOn (HeapReach HI (rcSupp RI)) HI HI_sub := fun p o hp hHI =>
          ⟨o, by unfold HI_sub lkHeapReachPart; rw [ite_eq_left hp]; exact hHI,
            rfl, rfl, rfl, rfl⟩
        have hLpsRI : HeapReach HI (rcSupp RI) lparams :=
          heapReach_mono_roots (fun q hq => by simp only [RI, rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hle0I
              (fun _ hq => TwoZoneReach.root hq) lparams hLpsR)
        have huCRI : HeapReach HI (rcSupp RI) ucur := TwoZoneReach.root (by
          simp only [RI, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right huCNe]
          simp only [bagSingle, ↓reduceIte]; omega)
        unfold v2IndFreshElimLoop
        refine ⟨pool, _, by dsimp only [Sl] at hmI; unfold v2CfSliceMem at hmI; fperm hmI,
          ⟨lparams, _, by dsimp only [Sl] at hmI; unfold v2CfSliceMem at hmI; fperm hmI, ?_⟩⟩
        dsimp only
        refine v2Obs_call1_of_has hNmInL ⟨HI_sub, rt, lps, v2ElimCandName (idx.toNat - 1),
          lkLiveHeapInv_of_sub hLhI hSub.1, lkNatPairCompat_of_liveHeapInv_sub hLhI hSub.1 hSub.2.1,
          liveLpsIn_mono_on hLePart (heapClosed_reach HI _) hLpsRI hLpsI,
          liveNameIn_mono_on hLePart (heapClosed_reach HI _) huCRI huCI, ?_⟩
        rw [hEqT, ite_eq_right hTgtNotIn]
        exact ⟨rfl, hOnDone ucur HI mI huCNe ⟨_, huCI⟩ hInvI hmI⟩
      | succ rem ih =>
        intro ucur idx HI mI hidx1 hidxLe hrem huCNe huBI huCI hle0I hInvI hmI
        have hLpsI : LiveLpsIn HI lparams lps :=
          liveLpsIn_mono_on hle0I (heapClosed_reach H0 _) hLpsR hLps
        have hLhI : LkLiveHeapInv rt HI mI :=
          lkTwoZoneExt_to_liveHeapInv (by fperm hmI) hInvI.1.2.2.2.2.2.1
        let RI := bagAdd (v2BagOfOptPtr ucur) (bagAdd (v2BagOfOptPtr ub) R)
        let HI_sub := lkHeapReachPart HI (rcSupp RI)
        have hSub := v2HeapInv_strictSub hInvI
        have hLePart : LkHeapLeOn (HeapReach HI (rcSupp RI)) HI HI_sub := fun p o hp hHI =>
          ⟨o, by unfold HI_sub lkHeapReachPart; rw [ite_eq_left hp]; exact hHI,
            rfl, rfl, rfl, rfl⟩
        have hLpsRI : HeapReach HI (rcSupp RI) lparams :=
          heapReach_mono_roots (fun q hq => by simp only [RI, rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hle0I
              (fun _ hq => TwoZoneReach.root hq) lparams hLpsR)
        have huCRI : HeapReach HI (rcSupp RI) ucur := TwoZoneReach.root (by
          simp only [RI, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right huCNe]
          simp only [bagSingle, ↓reduceIte]; omega)
        unfold v2IndFreshElimLoop
        refine ⟨pool, _, by dsimp only [Sl] at hmI; unfold v2CfSliceMem at hmI; fperm hmI,
          ⟨lparams, _, by dsimp only [Sl] at hmI; unfold v2CfSliceMem at hmI; fperm hmI, ?_⟩⟩
        dsimp only
        refine v2Call1_mono (v2Obs_call1_of_has
          (k := fun hit m1 => m1 = mI ∧ hit = if v2ElimCandName (idx.toNat - 1) ∈ lps then 1#32
            else 0#32)
          hNmInL ⟨HI_sub, rt, lps, v2ElimCandName (idx.toNat - 1),
            lkLiveHeapInv_of_sub hLhI hSub.1,
            lkNatPairCompat_of_liveHeapInv_sub hLhI hSub.1 hSub.2.1,
            liveLpsIn_mono_on hLePart (heapClosed_reach HI _) hLpsRI hLpsI,
            liveNameIn_mono_on hLePart (heapClosed_reach HI _) huCRI huCI, ⟨rfl, rfl⟩⟩)
          fun hit m1 ⟨hm1Eq, hhit⟩ => ?_
        cases hm1Eq
        by_cases hhitNe : hit ≠ 0#32
        · rw [ite_eq_left hhitNe]
          have hInLps : v2ElimCandName (idx.toNat - 1) ∈ lps :=
            Classical.byContradiction fun hnot => by
              rw [ite_eq_right hnot] at hhit; exact hhitNe hhit
          have hIdxLt : idx.toNat < target + 1 :=
            Classical.byContradiction fun hge => by
              have hEqT : idx.toNat - 1 = target := by omega
              rw [hEqT] at hInLps; exact hTgtNotIn hInLps
          have hubRI : HeapReach HI (rcSupp RI) ub := TwoZoneReach.root (by
            simp only [RI, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hub0]
            simp only [bagSingle, ↓reduceIte]; omega)
          refine v2Call1_mono (v2Obs_call1_of_has
            (k := fun nu m2 => ∃ Hn, LkHeapLeOn (HeapReach HI (rcSupp RI)) HI Hn ∧
              v2HeapInv Hn (if nu = 0#64 then RI else rcAdd1 RI nu) ∧
              (nu ≠ 0#64 → LiveNameIn Hn nu
                ((v2ElimCandName 0).appendAfter ((95 : UInt8) :: lkNatDecBytes idx.toNat))) ∧
              (LkTwoZoneExtInv rt Hn LkPersistMap.empty ext ⋆ Sl) m2)
            hAppendIdx ⟨HI, ext, RI, v2ElimCandName 0, Sl, hInvI, hFr, huBI, hubRI, hmI,
              fun nu Hn m2 hleIn hInvN hnuL hm2 => ⟨Hn, hleIn, hInvN, hnuL, hm2⟩⟩)
            fun nu m2 ⟨Hn, hleIn, hInvN, hnuL, hm2⟩ => ?_
          have hInvND : v2HeapInv Hn (rcAdd1 (bagAdd (v2BagOfOptPtr nu)
              (bagAdd (v2BagOfOptPtr ub) R)) ucur) := by
            have hEq : rcAdd1 (bagAdd (v2BagOfOptPtr nu) (bagAdd (v2BagOfOptPtr ub) R)) ucur =
                if nu = 0#64 then RI else rcAdd1 RI nu := by
              funext q; by_cases hnu0 : nu = 0#64
              · subst hnu0; simp only [RI, rcAdd1, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]
                rw [ite_eq_right huCNe]; simp only [bagSingle]; split <;> omega
              · rw [ite_eq_right hnu0]
                simp only [RI, rcAdd1, bagAdd, v2BagOfOptPtr]
                rw [ite_eq_right hnu0, ite_eq_right huCNe]; simp only [bagSingle]
                by_cases h1 : q = ucur <;> by_cases h2 : q = nu <;> simp [h1, h2] <;> omega
            exact hEq ▸ hInvN
          refine ⟨_, hDec (rt, ucur, ()) m2 _ _ (v2HeapInv_dec hFr hInvND hm2
            fun _ H3 m3 hleN3 _ hInv3 hm3 => ?_), fun _ _ h => h⟩
          by_cases hnu0 : nu = 0#64
          · rw [ite_eq_left hnu0]
            have hInv3D : v2HeapInv H3 (rcAdd1 R ub) := by
              subst hnu0
              have hEq : rcAdd1 R ub =
                  bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr ub) R) := by
                funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]
                rw [ite_eq_right hub0]; simp only [bagSingle]; split <;> omega
              exact hEq ▸ hInv3
            exact ⟨_, hDec (rt, ub, ()) m3 _ _ (v2HeapInv_dec hFr hInv3D hm3
              fun _ _ _ _ _ _ _ => trivial), fun _ _ h => h⟩
          · rw [ite_eq_right hnu0]
            have hIdx1Nat : (idx + 1#64).toNat = idx.toNat + 1 := by
              rw [BitVec.toNat_add]; simp; omega
            have hLeI3 : LkHeapLeOn (HeapReach HI (rcSupp (bagAdd (v2BagOfOptPtr ub) R))) HI H3 :=
              LkHeapLeOn.trans
                (hleIn.anti fun p hp => heapReach_mono_roots
                  (fun q hq => by simp only [RI, rcSupp, bagAdd] at hq ⊢; omega) hp)
                (hleN3.anti fun p hp => heapReach_mono_roots
                  (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                  (heapReach_mono_leOn_sub (heapClosed_reach HI _)
                    (hleIn.anti fun p' hp' => heapReach_mono_roots
                      (fun q hq => by simp only [RI, rcSupp, bagAdd] at hq ⊢; omega) hp')
                    (fun _ hq => TwoZoneReach.root hq) p hp))
            have hLe03 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H3 :=
              LkHeapLeOn.trans hle0I
                (hLeI3.anti fun p hp => heapReach_mono_roots
                  (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                  (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hle0I
                    (fun _ hq => TwoZoneReach.root hq) p hp))
            have huB3 : LiveNameIn H3 ub (v2ElimCandName 0) :=
              liveNameIn_mono_on hLeI3 (heapClosed_reach HI _) (TwoZoneReach.root (by
                simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hub0]
                simp only [bagSingle, ↓reduceIte]; omega)) huBI
            have hnu3 : LiveNameIn H3 nu (v2ElimCandName ((idx + 1#64).toNat - 1)) := by
              have hCand : (v2ElimCandName 0).appendAfter ((95 : UInt8) :: lkNatDecBytes idx.toNat)
                  = v2ElimCandName ((idx + 1#64).toNat - 1) := by
                have hPos : idx.toNat = (idx.toNat - 1) + 1 := by omega
                rw [hIdx1Nat, Nat.add_sub_cancel, hPos]; rfl
              rw [← hCand]
              exact liveNameIn_mono_on hleN3 (heapClosed_reach Hn _) (TwoZoneReach.root (by
                simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hnu0]
                simp only [bagSingle, ↓reduceIte]; omega)) (hnuL hnu0)
            exact ih nu (idx + 1#64) H3 m3 (by omega) (by omega) (by omega) hnu0 huB3 hnu3
              hLe03 hInv3 hm3
        · rw [ite_eq_right hhitNe]
          exact hOnDone ucur HI mI huCNe ⟨_, huCI⟩ hInvI hmI
    exact ⟨target, hLoop target ub 1#64 H2 m5 (by decide) (by simp) (by simp) hub0 huBase2 huBase2
      hLe02 hInv2' hm5⟩

private theorem v2Obs_triv_afterK {Γc : Env}
    {st rt pool lparams nparams indType indName ctors nctors resLvlPtr nindices : BitVec 64}
    {isNz bImp bK bPrj bEta bLE isRec1 : BitVec 32}
    {H0 : LkHeapMap} {ext : AllocMap} {R : Bag} {lps : List LkName}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hCal : V2IndObsStage2Callees Γc)
    (hLpsNd : lps.Nodup) (hLps : LiveLpsIn H0 lparams lps) (hLpsR : HeapReach H0 (rcSupp R) lparams)
    (hInv : v2HeapInv H0 R)
    (hFr : LkExtFramed ext (v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
      resLvlPtr 0#64 isNz bImp bK bPrj bEta bLE isRec1 nindices F))
    (hm : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
      v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
        resLvlPtr 0#64 isNz bImp bK bPrj bEta bLE isRec1 nindices F) m) :
    v2IndFlagsAfterK Γc st rt (fun _ _ => True) m := by
  have hLvlZero := hCal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hPick := v2Obs_triv_pickElim hCal hLpsNd hLps hLpsR hInv hFr hm
  unfold v2IndFlagsAfterK
  refine ⟨bLE, _, by unfold v2CfSliceMem at hm; fperm hm, ?_⟩
  dsimp only
  by_cases hle : bLE ≠ 0#32
  · rw [ite_eq_left hle]
    refine ⟨bImp, _, by unfold v2CfSliceMem at hm; fperm hm, ?_⟩
    dsimp only
    by_cases himp : bImp ≠ 0#32
    · rw [ite_eq_left himp]; trivial
    · rw [ite_eq_right himp]
      refine ⟨isNz, _, by unfold v2CfSliceMem at hm; fperm hm, ?_⟩
      dsimp only
      by_cases hnz : isNz = 0#32
      · rw [ite_eq_left hnz]
        refine ⟨nctors, _, by unfold v2CfSliceMem at hm; fperm hm, ?_⟩
        dsimp only
        by_cases hlt : (1#64 : BitVec 64).ult nctors = true
        · rw [ite_eq_left hlt]; trivial
        · rw [ite_eq_right hlt]
          refine ⟨nctors, _, by unfold v2CfSliceMem at hm; fperm hm, ?_⟩
          dsimp only
          by_cases hnc1 : nctors = 1#64
          · rw [ite_eq_left hnc1]
            refine ⟨bEta, _, by unfold v2CfSliceMem at hm; fperm hm, ?_⟩
            dsimp only
            by_cases he : bEta = 0#32
            · rw [ite_eq_left he]
              refine ⟨bK, _, by unfold v2CfSliceMem at hm; fperm hm, ?_⟩
              dsimp only
              by_cases hk : bK = 0#32
              · rw [ite_eq_left hk]; trivial
              · rw [ite_eq_right hk]; exact hPick
            · rw [ite_eq_right he]; exact hPick
          · rw [ite_eq_right hnc1]; exact hPick
      · rw [ite_eq_right hnz]; exact hPick
  · rw [ite_eq_right hle]
    refine ⟨bK, _, by unfold v2CfSliceMem at hm; fperm hm, ?_⟩
    dsimp only
    by_cases hk : bK ≠ 0#32
    · rw [ite_eq_left hk]; trivial
    · rw [ite_eq_right hk]
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun _ m' => m' = m) hLvlZero rfl)
        fun lz m' hm' => by
          cases hm'
          exact ⟨0#64, _, by unfold v2CfSliceMem at hm; fperm hm, fun _ _ => trivial⟩

private theorem v2Obs_triv_elimTail {Γc : Env}
    {st rt pool lparams nparams indType indName ctors nctors resLvlPtr nindices : BitVec 64}
    {isNz bImp bK bPrj bEta bLE isRec1 : BitVec 32}
    {H0 : LkHeapMap} {ext : AllocMap} {R : Bag} {lps : List LkName}
    {lkIt : LkInductiveType} {uRes : LkLevel} {F : Mem 64 → Prop} {m : Mem 64}
    (hCal : V2IndObsStage2Callees Γc)
    (hLpsNd : lps.Nodup) (hncEq : nctors.toNat = lkIt.ctors.length)
    (hLps : LiveLpsIn H0 lparams lps) (hLpsR : HeapReach H0 (rcSupp R) lparams)
    (hCtors : LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
      lkIt.ctors ctors)
    (hResLvl : LiveLevelIn H0 resLvlPtr uRes)
    (hInv : v2HeapInv H0 R)
    (hFr : LkExtFramed ext (v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
      resLvlPtr 0#64 isNz bImp bK bPrj bEta bLE isRec1 nindices F))
    (hm : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
      v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
        resLvlPtr 0#64 isNz bImp bK bPrj bEta bLE isRec1 nindices F) m) :
    v2IndFlagsElimTail Γc st rt (fun _ _ => True) m := by
  have hCal' := hCal
  obtain ⟨_, _, _, _, hNZ, _, _, _, _, _, hIsSc, hTag, hGet, hCtorTy, _, _, _, _, _, _, _, _⟩ :=
    hCal'
  have hAfterProj : v2IndFlagsAfterProj Γc st rt (fun _ _ => True) m := by
    unfold v2IndFlagsAfterProj
    refine ⟨bK, _, by unfold v2CfSliceMem at hm; fperm hm, ?_⟩
    dsimp only
    by_cases hk : bK ≠ 0#32
    · rw [ite_eq_left hk]
      refine ⟨resLvlPtr, _, by unfold v2CfSliceMem at hm; fperm hm, ?_⟩
      dsimp only
      refine v2Call1_mono (v2Obs_call1_of_has
        (k := fun _ m2 => (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
          v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
            resLvlPtr 0#64 isNz bImp bK bPrj bEta bLE isRec1 nindices F) m2)
        hNZ (v2Obs_twoZoneExt_level_norm_zero hm hResLvl fun _ _ hm2 _ => hm2))
        fun nz m2 hm2 => ?_
      by_cases hnz2 : nz = 2#32
      · rw [ite_eq_left hnz2]; trivial
      · rw [ite_eq_right hnz2]
        by_cases hnz0 : nz = 0#32
        · rw [ite_eq_left hnz0]; trivial
        · rw [ite_eq_right hnz0]
          refine ⟨nctors, _, by unfold v2CfSliceMem at hm2; fperm hm2, ?_⟩
          dsimp only
          by_cases hnc1 : nctors ≠ 1#64
          · rw [ite_eq_left hnc1]; trivial
          · rw [ite_eq_right hnc1]
            have hlen1 : lkIt.ctors.length = 1 := by
              have h1 := Classical.not_not.mp hnc1; rw [← hncEq, h1]; rfl
            rcases hC : lkIt.ctors with _ | ⟨c0, ctTl⟩
            · simp [hC] at hlen1
            rw [hC] at hCtors
            rcases hCtors with ⟨c0P, _, hcCs, ⟨_, c0TyP, hcC0, _, hC0Ty⟩, _⟩
            have hLh2 : LkLiveHeapInv rt H0 m2 :=
              lkTwoZoneExt_to_liveHeapInv (by fperm hm2) hInv.1.2.2.2.2.2.1
            have ⟨_, _, _, hGetCs0⟩ :=
              v2_ctor_obj_cell64 (rt := rt) hcCs (k := 0) (by simp) (by simp)
            have ⟨_, _, hC0TyCell, _⟩ :=
              v2_ctor_obj_cell64 (rt := rt) hcC0 (k := 1) (by simp) (by simp)
            refine ⟨ctors, _, by unfold v2CfSliceMem at hm2; fperm hm2, ?_⟩
            dsimp only
            refine v2Call1_mono (v2Obs_call1_of_has (k := fun c m4 => c = c0P ∧ m4 = m2) hGet
              (hGetCs0 (by decide) m2 hLh2 _ _ ⟨rfl, rfl⟩)) fun c m4 ⟨hcEq, hm4Eq⟩ => ?_
            cases hcEq; cases hm4Eq
            refine v2Call1_mono (v2Obs_call1_of_has (k := fun ct m5 => ct = c0TyP ∧ m5 = m2)
              hCtorTy (hC0TyCell m2 hLh2 _ _ ⟨rfl, rfl⟩)) fun ct m5 ⟨hctEq, hm5Eq⟩ => ?_
            cases hctEq; cases hm5Eq
            have hArity : ∀ (e : LkExpr) (ep kv : BitVec 64), LiveExprIn H0 ep e →
                v2IndIsKArityLoop Γc st (v2IndFlagsAfterK Γc st rt (fun _ _ => True))
                  (fun _ => True) (v2ForallArity e) ep kv m2 := by
              intro e; induction e with
              | forallE un dom bd bi _ ih =>
                intro ep kv he
                have hF : v2ForallArity (.forallE un dom bd bi) = v2ForallArity bd + 1 := by
                  simp [v2ForallArity]; omega
                rw [hF]; unfold v2IndIsKArityLoop
                obtain ⟨_, hns, tg, objs, sc, hc⟩ := v2Obs_liveExpr_ctor_s1 he
                refine v2Call1_mono (v2Obs_call1_of_has
                  (k := fun s m' => s = 0#32 ∧ m' = m2) hIsSc (by
                    dsimp only [lkIsScalarSpec]; rw [hns]; exact ⟨rfl, rfl⟩))
                  fun sc' m' ⟨hsc', hm'⟩ => ?_
                cases hsc'; cases hm'; rw [ite_eq_right (by decide)]
                rcases he with ⟨_, _, bdP, hcPi, _, _, hBd⟩
                rcases hcPi with ⟨h1, h2, ⟨o, ho, htg, hch, hpay⟩ | ⟨_, hp, _⟩⟩
                · obtain ⟨Fo, hmo⟩ := lkLiveHeapInv_obj_sep hLh2 ho
                  refine v2Call1_mono (v2Obs_call1_of_has
                    (k := fun t m' => t = 7#32 ∧ m' = m2) hTag (by
                      dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [h2]; decide)]
                      refine ⟨o.hdr, _, by dsimp only [LkHeapObj.atPtr] at hmo; fperm hmo, ?_, rfl⟩
                      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htg]))
                    fun t m' ⟨ht, hm'⟩ => ?_
                  cases ht; cases hm'; rw [ite_eq_right (by decide)]
                  refine ⟨nparams, _, by unfold v2CfSliceMem at hm2; fperm hm2, ?_⟩
                  dsimp only
                  by_cases hknp : ¬ (kv.ult nparams = true)
                  · rw [ite_eq_left hknp]; trivial
                  · rw [ite_eq_right hknp]
                    have ⟨_, _, _, hGetBd⟩ := v2_ctor_obj_cell64 (rt := rt)
                      ⟨h1, h2, Or.inl ⟨o, ho, htg, hch, hpay⟩⟩ (k := 2) (by simp) (by simp)
                    refine v2Call1_mono (v2Obs_call1_of_has
                      (k := fun b m' => b = bdP ∧ m' = m2) hGet
                      (hGetBd (by decide) m2 hLh2 _ _ ⟨rfl, rfl⟩))
                      fun b m' ⟨hb, hm'⟩ => by cases hb; cases hm'; exact ih bdP (kv + 1#64) hBd
                · cases hp
              | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
                | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
                intro ep kv he
                dsimp only [v2ForallArity, v2IndIsKArityLoop]
                obtain ⟨_, hns, tg, objs, sc, hc⟩ := v2Obs_liveExpr_ctor_s1 he
                refine v2Call1_mono (v2Obs_call1_of_has
                  (k := fun s m' => s = 0#32 ∧ m' = m2) hIsSc (by
                    dsimp only [lkIsScalarSpec]; rw [hns]; exact ⟨rfl, rfl⟩))
                  fun sc' m' ⟨hsc', hm'⟩ => ?_
                cases hsc'; cases hm'; rw [ite_eq_right (by decide)]
                rcases hc with ⟨h1, h2, ⟨o, ho, htg, hch, hpay⟩ | ⟨_, hp, _⟩⟩
                · obtain ⟨Fo, hmo⟩ := lkLiveHeapInv_obj_sep hLh2 ho
                  refine v2Call1_mono (v2Obs_call1_of_has
                    (k := fun t m' => t = o.hdr.tag.setWidth 32 ∧ m' = m2) hTag (by
                      dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [h2]; decide)]
                      exact ⟨o.hdr, _, by
                        dsimp only [LkHeapObj.atPtr] at hmo; fperm hmo, rfl, rfl⟩))
                    fun t m' ⟨ht, hm'⟩ => ?_
                  cases ht; cases hm'
                  have hNe7 : o.hdr.tag.setWidth 32 ≠ 7#32 := fun h7 => by
                    have htg7 : tg = 7 := by
                      have h7n := congrArg BitVec.toNat h7
                      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow,
                        Nat.reduceMod] at h7n
                      have ho8 : o.hdr.tag.toNat < 256 := o.hdr.tag.isLt
                      omega
                    subst htg7
                    obtain ⟨_, _, _, _, hfe⟩ :=
                      v2Obs_liveExprIn_tag7_s1 he ⟨h1, h2, Or.inl ⟨o, ho, htg, hch, hpay⟩⟩
                    cases hfe
                  exact ⟨hNe7, v2Obs_triv_afterK hCal hLpsNd hLps hLpsR hInv hFr hm2⟩
                · cases hp
            exact ⟨v2ForallArity c0.type, hArity c0.type c0TyP 0#64 hC0Ty⟩
    · rw [ite_eq_right hk]
      exact v2Obs_triv_afterK hCal hLpsNd hLps hLpsR hInv hFr hm
  unfold v2IndFlagsElimTail
  refine ⟨bPrj, _, by unfold v2CfSliceMem at hm; fperm hm, ?_⟩
  dsimp only
  by_cases hp : bPrj = 0#32
  · rw [ite_eq_left hp]
    refine ⟨bEta, _, by unfold v2CfSliceMem at hm; fperm hm, ?_⟩
    dsimp only; by_cases he : bEta ≠ 0#32
    · rw [ite_eq_left he]; trivial
    · rw [ite_eq_right he]; exact hAfterProj
  · rw [ite_eq_right hp]
    refine ⟨nctors, _, by unfold v2CfSliceMem at hm; fperm hm, ?_⟩
    dsimp only; by_cases hnc : nctors ≠ 1#64
    · rw [ite_eq_left hnc]; trivial
    · rw [ite_eq_right hnc]
      refine ⟨nindices, _, by unfold v2CfSliceMem at hm; fperm hm, ?_⟩
      dsimp only; by_cases hni : nindices ≠ 0#64
      · rw [ite_eq_left hni]; trivial
      · rw [ite_eq_right hni]
        refine ⟨bImp, _, by unfold v2CfSliceMem at hm; fperm hm, ?_⟩
        dsimp only; by_cases himp : bImp ≠ 0#32
        · rw [ite_eq_left himp]; trivial
        · rw [ite_eq_right himp]
          refine ⟨bEta, _, by unfold v2CfSliceMem at hm; fperm hm, ?_⟩
          dsimp only; by_cases he : bEta ≠ 0#32
          · rw [ite_eq_left he]
            refine ⟨isRec1, _, by unfold v2CfSliceMem at hm; fperm hm, ?_⟩
            dsimp only; by_cases hir : isRec1 ≠ 0#32
            · rw [ite_eq_left hir]; trivial
            · rw [ite_eq_right hir]; exact hAfterProj
          · rw [ite_eq_right he]; exact hAfterProj

private theorem v2Obs_triv_isRecOuter {Γc : Env}
    {st rt pool lparams nparams indType indName ctors nctors resLvlPtr nindices : BitVec 64}
    {isNz bImp bK bPrj bEta bLE : BitVec 32}
    {H0 : LkHeapMap} {ext : AllocMap} {R : Bag} {lps : List LkName}
    {lkIt : LkInductiveType} {uRes : LkLevel} {F : Mem 64 → Prop}
    (hCal : V2IndObsStage2Callees Γc)
    (hLpsNd : lps.Nodup) (hncEq : nctors.toNat = lkIt.ctors.length)
    (hLps : LiveLpsIn H0 lparams lps) (hLpsR : HeapReach H0 (rcSupp R) lparams)
    (hIndNm : LiveNameIn H0 indName lkIt.name) (hIndNmR : HeapReach H0 (rcSupp R) indName)
    (hCtors : LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
      lkIt.ctors ctors)
    (hResLvl : LiveLevelIn H0 resLvlPtr uRes)
    (hInv : v2HeapInv H0 R)
    (hFrOf : ∀ ir, LkExtFramed ext (v2CfSliceMem st rt pool lparams nparams indType indName ctors
      nctors resLvlPtr 0#64 isNz bImp bK bPrj bEta bLE ir nindices F)) :
    ∀ (csL : List LkConstructor) (csP : BitVec 64) (ir : BitVec 32) (m : Mem 64),
      LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty) csL csP →
      HeapReach H0 (rcSupp R) csP →
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
        v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
          resLvlPtr 0#64 isNz bImp bK bPrj bEta bLE ir nindices F) m →
      v2IndIsRecOuterLoop Γc st rt
        (v2IndFlagsElimTail Γc st rt (fun _ _ => True)) (fun _ => True) csL.length csP m := by
  have hCal' := hCal
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hIsSc, hTag, hGet, hCtorTy, hHasOcc, _, _, _, _, _, _, _⟩ :=
    hCal'
  let SlOf (ir : BitVec 32) := v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
    resLvlPtr 0#64 isNz bImp bK bPrj bEta bLE ir nindices F
  have hInner : ∀ (e : LkExpr) (ep : BitVec 64) (ir : BitVec 32) (m : Mem 64)
      (onD : Mem 64 → Prop),
      (∀ ir' m', (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ SlOf ir') m' → onD m') →
      LiveExprIn H0 ep e → HeapReach H0 (rcSupp R) ep →
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ SlOf ir) m →
      v2IndIsRecInnerLoop Γc st rt onD (fun _ => True) (v2ForallArity e) ep m := by
    intro e; induction e with
    | forallE un domE bdE bi _ ih =>
      intro ep ir m onD hOnD he hepR hm
      have hF : v2ForallArity (.forallE un domE bdE bi) = v2ForallArity bdE + 1 := by
        simp [v2ForallArity]; omega
      rw [hF]; unfold v2IndIsRecInnerLoop
      obtain ⟨_, hns, _, _, _, _⟩ := v2Obs_liveExpr_ctor_s1 he
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun s m' => s = 0#32 ∧ m' = m) hIsSc (by
        dsimp only [lkIsScalarSpec]; rw [hns]; exact ⟨rfl, rfl⟩)) fun sc m1 ⟨hsc, hm1⟩ => ?_
      cases hsc; cases hm1; rw [ite_eq_right (by decide)]
      have hLh : LkLiveHeapInv rt H0 m :=
        lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
      rcases he with ⟨_, domP, bdP, hcPi, _, hDom, hBd⟩
      rcases hcPi with ⟨h1, h2, ⟨o, ho, htg, hch, hpay⟩ | ⟨_, hp, _⟩⟩
      · obtain ⟨Fo, hmo⟩ := lkLiveHeapInv_obj_sep hLh ho
        refine v2Call1_mono (v2Obs_call1_of_has (k := fun t m' => t = 7#32 ∧ m' = m) hTag (by
          dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [h2]; decide)]
          refine ⟨o.hdr, _, by dsimp only [LkHeapObj.atPtr] at hmo; fperm hmo, ?_, rfl⟩
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htg]))
          fun t m2 ⟨ht, hm2⟩ => ?_
        cases ht; cases hm2; rw [ite_eq_right (by decide)]
        have hcPi' : LkTwoZoneCtor H0 LkPersistMap.empty ep 7 _ _ :=
          ⟨h1, h2, Or.inl ⟨o, ho, htg, hch, hpay⟩⟩
        have ⟨eDom, _, _, hGetDom⟩ :=
          v2_ctor_obj_cell64 (rt := rt) hcPi' (k := 1) (by simp) (by simp)
        have ⟨eBd, _, _, hGetBd⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi' (k := 2) (by simp) (by simp)
        refine ⟨pool, _, by dsimp only [SlOf] at hm; unfold v2CfSliceMem at hm; fperm hm,
          ⟨indName, _, by dsimp only [SlOf] at hm; unfold v2CfSliceMem at hm; fperm hm, ?_⟩⟩
        dsimp only
        refine v2Call1_mono (v2Obs_call1_of_has (k := fun d m3 => d = domP ∧ m3 = m) hGet
          (hGetDom (by decide) m hLh _ _ ⟨rfl, rfl⟩)) fun d m3 ⟨hd, hm3⟩ => ?_
        cases hd; cases hm3
        refine v2Call1_mono (v2Obs_call1_of_has
          (k := fun _ m4 => (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ SlOf ir) m4)
          hHasOcc.1 ⟨H0, ext, R, lkIt.name, domE, SlOf ir, hInv, hFrOf ir, hIndNm, hIndNmR,
            hDom, TwoZoneReach.step hepR eDom, hm, fun _ _ _ hm4 => hm4⟩) fun ho m4 hm4 => ?_
        by_cases hho2 : ho = 2#32
        · rw [ite_eq_left hho2]; trivial
        · rw [ite_eq_right hho2]
          by_cases hho0 : ho ≠ 0#32
          · rw [ite_eq_left hho0]
            refine ⟨ir, _, by dsimp only [SlOf] at hm4; unfold v2CfSliceMem at hm4; fperm hm4,
              fun m5 hm5 => hOnD 1#32 m5 (by dsimp only [SlOf]; unfold v2CfSliceMem; fperm hm5)⟩
          · rw [ite_eq_right hho0]
            have hLh4 : LkLiveHeapInv rt H0 m4 :=
              lkTwoZoneExt_to_liveHeapInv (by fperm hm4) hInv.1.2.2.2.2.2.1
            refine v2Call1_mono (v2Obs_call1_of_has (k := fun b m5 => b = bdP ∧ m5 = m4) hGet
              (hGetBd (by decide) m4 hLh4 _ _ ⟨rfl, rfl⟩)) fun b m5 ⟨hb, hm5⟩ => ?_
            cases hb; cases hm5
            exact ih bdP ir m4 onD hOnD hBd (TwoZoneReach.step hepR eBd) hm4
      · cases hp
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      intro ep ir m onD hOnD he _ hm
      dsimp only [v2ForallArity, v2IndIsRecInnerLoop]
      obtain ⟨_, hns, tg, objs, sc, hc⟩ := v2Obs_liveExpr_ctor_s1 he
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun s m' => s = 0#32 ∧ m' = m) hIsSc (by
        dsimp only [lkIsScalarSpec]; rw [hns]; exact ⟨rfl, rfl⟩)) fun sc m1 ⟨hsc, hm1⟩ => ?_
      cases hsc; cases hm1; rw [ite_eq_right (by decide)]
      have hLh : LkLiveHeapInv rt H0 m :=
        lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
      rcases hc with ⟨h1, h2, ⟨o, ho, htg, hch, hpay⟩ | ⟨_, hp, _⟩⟩
      · obtain ⟨Fo, hmo⟩ := lkLiveHeapInv_obj_sep hLh ho
        refine v2Call1_mono (v2Obs_call1_of_has
          (k := fun t m' => t = o.hdr.tag.setWidth 32 ∧ m' = m) hTag (by
            dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [h2]; decide)]
            exact ⟨o.hdr, _, by dsimp only [LkHeapObj.atPtr] at hmo; fperm hmo, rfl, rfl⟩))
          fun t m2 ⟨ht, hm2⟩ => ?_
        cases ht; cases hm2
        have hNe7 : o.hdr.tag.setWidth 32 ≠ 7#32 := fun h7 => by
          have htg7 : tg = 7 := by
            have h7n := congrArg BitVec.toNat h7
            simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow,
              Nat.reduceMod] at h7n
            have ho8 : o.hdr.tag.toNat < 256 := o.hdr.tag.isLt
            omega
          subst htg7
          obtain ⟨_, _, _, _, hfe⟩ :=
            v2Obs_liveExprIn_tag7_s1 he ⟨h1, h2, Or.inl ⟨o, ho, htg, hch, hpay⟩⟩
          cases hfe
        exact ⟨hNe7, hOnD ir m hm⟩
      · cases hp
  intro csL; induction csL with
  | nil =>
    intro csP ir m hCs _ hm
    have h1 : csP = 1#64 := hCs
    subst h1
    dsimp only [List.length, v2IndIsRecOuterLoop]
    refine v2Obs_call1_of_has hIsSc (by
      dsimp only [lkIsScalarSpec, show isTaggedScalar 1#64 = true by decide, ↓reduceIte]
      exact ⟨by decide, v2Obs_triv_elimTail hCal hLpsNd hncEq hLps hLpsR hCtors hResLvl
        hInv (hFrOf ir) hm⟩)
  | cons c0 csTl ih =>
    intro csP ir m hCs hCsR hm
    rcases hCs with ⟨c0P, tlP, hcCs, ⟨_, t0P, hcC0, _, hT0⟩, hTl⟩
    dsimp only [List.length, v2IndIsRecOuterLoop]
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun s m' => s = 0#32 ∧ m' = m) hIsSc (by
      dsimp only [lkIsScalarSpec]; rw [hcCs.2.1]; exact ⟨rfl, rfl⟩)) fun sc m1 ⟨hsc, hm1⟩ => ?_
    cases hsc; cases hm1; rw [ite_eq_right (by decide)]
    have hLh : LkLiveHeapInv rt H0 m :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
    have ⟨eC0, _, _, hGet0⟩ := v2_ctor_obj_cell64 (rt := rt) hcCs (k := 0) (by simp) (by simp)
    have ⟨eTl, _, _, hGet1⟩ := v2_ctor_obj_cell64 (rt := rt) hcCs (k := 1) (by simp) (by simp)
    have ⟨eT0, _, hTyCell, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcC0 (k := 1) (by simp) (by simp)
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun c m2 => c = c0P ∧ m2 = m) hGet
      (hGet0 (by decide) m hLh _ _ ⟨rfl, rfl⟩)) fun c m2 ⟨hcEq, hm2⟩ => ?_
    cases hcEq; cases hm2
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun t m3 => t = t0P ∧ m3 = m) hCtorTy
      (hTyCell m hLh _ _ ⟨rfl, rfl⟩)) fun t m3 ⟨htEq, hm3⟩ => ?_
    cases htEq; cases hm3
    refine ⟨v2ForallArity c0.type, hInner c0.type t0P ir m _ (fun ir' m4 hm4 => ?_)
      hT0 (TwoZoneReach.step (TwoZoneReach.step hCsR eC0) eT0) hm⟩
    refine ⟨ir', _, by dsimp only [SlOf] at hm4; unfold v2CfSliceMem at hm4; fperm hm4, ?_⟩
    dsimp only
    by_cases hir : ir' ≠ 0#32
    · rw [ite_eq_left hir]
      exact v2Obs_triv_elimTail hCal hLpsNd hncEq hLps hLpsR hCtors hResLvl hInv (hFrOf ir') hm4
    · rw [ite_eq_right hir]
      have hLh4 : LkLiveHeapInv rt H0 m4 :=
        lkTwoZoneExt_to_liveHeapInv (by fperm hm4) hInv.1.2.2.2.2.2.1
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun tl m6 => tl = tlP ∧ m6 = m4) hGet
        (hGet1 (by decide) m4 hLh4 _ _ ⟨rfl, rfl⟩)) fun tl m6 ⟨htl, hm6⟩ => ?_
      cases htl; cases hm6
      exact ih tlP ir' m4 hTl (TwoZoneReach.step hCsR eTl) hm4

private theorem v2Obs_checkFlags_spec_triv {Γc : Env} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {okInd : List Nat → Prop} {m1 : Mem 64}
    (hCal : V2IndObsStage2Callees Γc)
    (hSt1 : V2IndObsSt1 env lkenv rt pool st lps lkIt params indices resLvl okInd m1) :
    v2IndCheckFlagsAndElimSpec Γc (st, ()) m1 (fun _ _ => True) (fun _ _ _ _ => False) := by
  have hCal' := hCal
  obtain ⟨_, _, _, _, hNZ, hImp, hIsK, hPrj, hEta, hLE, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    hCal'
  obtain ⟨hLpsNd, _, envRaw, stRaw, lparams, nparams, indType, indName, origTy, ctors, nctors,
    ngPfx, ngIdx', lh', ln', ic', nindices, lv', rl', rn',
    isNz, isImp0, isK0, hasPrj0, hasEta0, hasLE0, isRec0, tmpErr', par', ta,
    seen0, added0, idx0, min0, H1, ext1, envData, td1, lctxN', pfxNm, uRes, parFids, Δpar,
    rest, F,
    _, _, _, _, _, hncEq, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hLps1, hLpsR1, hIndT, _, hIndNm, hIndNmR, _, _, hCtors1, hCtorsR1, _, _, _, _, _,
    _, hResLvl, _, _, _, _, _, _, _, _, _, _, hPre1, _, _⟩ := hSt1
  obtain ⟨_, _, _, _, _, _, _, _, hInv1, _, hFr1, hm1⟩ := hPre1
  let F36 := v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  have hEqCf := @v2Obs_tcPre_to_cfSlice_eq st rt pool envRaw stRaw lh' ln' ic' ngPfx ngIdx'
    nindices lv' rl' rn' lparams nparams indType indName origTy ctors nctors 0#64
    tmpErr' isNz isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 par' ta H1 ext1 envData td1 F36
  rw [hEqCf] at hFr1 hm1
  let Fcf := td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ envData.mem (H1, ext1) envRaw ⋆
    cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) tmpErr' ⋆
    sfLocalCtxMem (st + 168#64) lh' ln' pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    cell64 (st + 104#64) ic' ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆
    array64 (st + 272#64) par' ⋆ array64 (st + 2096#64) ta ⋆
    cell64 (st + 72#64) origTy ⋆ cell64 (st + 96#64) lv' ⋆
    cell64 (st + 128#64) rn' ⋆ cell64 (st + 208#64) nparams ⋆ F36
  have hLpsR1' : HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx)
        rest))))) lparams :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hLpsR1
  have hIndNmR1' : HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx)
        rest))))) indName :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hIndNmR
  have hCtorsR1' : HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx)
        rest))))) ctors :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hCtorsR1
  rcases hIndT with ⟨_, _, _, hcInd, _, _, _⟩
  let bImp : BitVec 32 := if lkIt.isImpredicative then 1#32 else 0#32
  let bK : BitVec 32 := if lkIt.isK then 1#32 else 0#32
  let bPrj : BitVec 32 := if lkIt.hasProjections then 1#32 else 0#32
  let bEta : BitVec 32 := if lkIt.hasEta then 1#32 else 0#32
  let bLE : BitVec 32 := if lkIt.hasLargeElim then 1#32 else 0#32
  let SlOf (vI vK vP vE vL vR : BitVec 32) :=
    v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors rl' 0#64 isNz
      vI vK vP vE vL vR nindices Fcf
  have hFl : ∀ {k : Nat} (hk : k < 5) (b : Bool) (mx : Mem 64) (Fm : Mem 64 → Prop),
      ([if lkIt.isImpredicative then (1 : UInt8) else 0, if lkIt.isK then 1 else 0,
        if lkIt.hasProjections then 1 else 0, if lkIt.hasEta then 1 else 0,
        if lkIt.hasLargeElim then 1 else 0][k]'(by simp; omega) = if b then 1 else 0) →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆ Fm) mx →
      lkScalarU8GetSpec (24 + k) (indType, ()) mx
        (fun r m' => r.1 = (if b then 1#32 else 0#32) ∧ m' = mx) (fun _ _ _ _ => False) := by
    intro k hk b mx Fm hbk hmx
    have hLh := lkTwoZoneExt_to_liveHeapInv hmx hInv1.1.2.2.2.2.2.1
    refine v2_ctor_scalar_u8 (rt := rt) hcInd (k := k) (by simp; omega) (by simp) mx hLh _ _ ?_
    rw [hbk]; cases b <;> exact ⟨rfl, rfl⟩
  have hB32 : ∀ b : Bool, (if (if b then 1#32 else 0#32) ≠ 0#32 then 1#32 else 0#32) =
      (if b then 1#32 else 0#32) := fun b => by cases b <;> decide
  unfold v2IndCheckFlagsAndElimSpec
  refine ⟨rt, _, by unfold v2CfSliceMem at hm1; fperm hm1, ?_⟩
  dsimp only
  -- 5 flag loads: `is_impred`, `is_k`, `has_projections`, `has_eta`, `has_large_elim`
  unfold v2IndLoadFlag
  refine ⟨indType, _, by unfold v2CfSliceMem at hm1; fperm hm1, ?_⟩; dsimp only
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun v m' => v = bImp ∧ m' = m1) hImp
    (hFl (k := 0) (by decide) lkIt.isImpredicative m1 _ rfl hm1)) fun v _ ⟨hv, hmEq⟩ => ?_
  subst hmEq; rw [hv]
  refine ⟨isImp0, _, by unfold v2CfSliceMem at hm1; fperm hm1, fun m2 hm2 => ?_⟩
  have hm2' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
      SlOf bImp isK0 hasPrj0 hasEta0 hasLE0 isRec0) m2 := by
    rw [show (if bImp ≠ 0#32 then 1#32 else 0#32) = bImp from hB32 _] at hm2
    dsimp only [SlOf]; unfold v2CfSliceMem; fperm hm2
  refine ⟨indType, _, by dsimp only [SlOf] at hm2'; unfold v2CfSliceMem at hm2'; fperm hm2', ?_⟩
  dsimp only
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun v m' => v = bK ∧ m' = m2) hIsK
    (hFl (k := 1) (by decide) lkIt.isK m2 _ rfl hm2')) fun v _ ⟨hv, hmEq⟩ => ?_
  subst hmEq; rw [hv]
  refine ⟨isK0, _, by dsimp only [SlOf] at hm2'; unfold v2CfSliceMem at hm2'; fperm hm2',
    fun m3 hm3 => ?_⟩
  have hm3' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
      SlOf bImp bK hasPrj0 hasEta0 hasLE0 isRec0) m3 := by
    rw [show (if bK ≠ 0#32 then 1#32 else 0#32) = bK from hB32 _] at hm3
    dsimp only [SlOf]; unfold v2CfSliceMem; fperm hm3
  refine ⟨indType, _, by dsimp only [SlOf] at hm3'; unfold v2CfSliceMem at hm3'; fperm hm3', ?_⟩
  dsimp only
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun v m' => v = bPrj ∧ m' = m3) hPrj
    (hFl (k := 2) (by decide) lkIt.hasProjections m3 _ rfl hm3')) fun v _ ⟨hv, hmEq⟩ => ?_
  subst hmEq; rw [hv]
  refine ⟨hasPrj0, _, by dsimp only [SlOf] at hm3'; unfold v2CfSliceMem at hm3'; fperm hm3',
    fun m4 hm4 => ?_⟩
  have hm4' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
      SlOf bImp bK bPrj hasEta0 hasLE0 isRec0) m4 := by
    rw [show (if bPrj ≠ 0#32 then 1#32 else 0#32) = bPrj from hB32 _] at hm4
    dsimp only [SlOf]; unfold v2CfSliceMem; fperm hm4
  refine ⟨indType, _, by dsimp only [SlOf] at hm4'; unfold v2CfSliceMem at hm4'; fperm hm4', ?_⟩
  dsimp only
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun v m' => v = bEta ∧ m' = m4) hEta
    (hFl (k := 3) (by decide) lkIt.hasEta m4 _ rfl hm4')) fun v _ ⟨hv, hmEq⟩ => ?_
  subst hmEq; rw [hv]
  refine ⟨hasEta0, _, by dsimp only [SlOf] at hm4'; unfold v2CfSliceMem at hm4'; fperm hm4',
    fun m5 hm5 => ?_⟩
  have hm5' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
      SlOf bImp bK bPrj bEta hasLE0 isRec0) m5 := by
    rw [show (if bEta ≠ 0#32 then 1#32 else 0#32) = bEta from hB32 _] at hm5
    dsimp only [SlOf]; unfold v2CfSliceMem; fperm hm5
  refine ⟨indType, _, by dsimp only [SlOf] at hm5'; unfold v2CfSliceMem at hm5'; fperm hm5', ?_⟩
  dsimp only
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun v m' => v = bLE ∧ m' = m5) hLE
    (hFl (k := 4) (by decide) lkIt.hasLargeElim m5 _ rfl hm5')) fun v _ ⟨hv, hmEq⟩ => ?_
  subst hmEq; rw [hv]
  refine ⟨hasLE0, _, by dsimp only [SlOf] at hm5'; unfold v2CfSliceMem at hm5'; fperm hm5',
    fun m6 hm6 => ?_⟩
  have hm6' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
      SlOf bImp bK bPrj bEta bLE isRec0) m6 := by
    rw [show (if bLE ≠ 0#32 then 1#32 else 0#32) = bLE from hB32 _] at hm6
    dsimp only [SlOf]; unfold v2CfSliceMem; fperm hm6
  have hFrOf : ∀ ir, LkExtFramed ext1 (SlOf bImp bK bPrj bEta bLE ir) := fun ir =>
    v2_cf_extFramed_upd hFr1
  have hAfterImp : ∀ m7, (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
      SlOf bImp bK bPrj bEta bLE isRec0) m7 →
      v2Rd64 (st + 80#64) (fun cs0 m8 =>
        ∃ n, v2IndIsRecOuterLoop Γc st rt (v2IndFlagsElimTail Γc st rt (fun _ _ => True))
          (fun _ => True) n cs0 m8) m7 := fun m7 hm7 => by
    have hm7Cs : (cell64 (st + 80#64) ctors ⋆
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
         cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 56#64) indType ⋆
         cell64 (st + 64#64) indName ⋆ cell64 (st + 88#64) nctors ⋆ cell64 (st + 112#64) rl' ⋆
         cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 136#64) isNz ⋆
         cell (t := i32) (st + 140#64) bImp ⋆ cell (t := i32) (st + 144#64) bK ⋆
         cell (t := i32) (st + 148#64) bPrj ⋆ cell (t := i32) (st + 152#64) bEta ⋆
         cell (t := i32) (st + 156#64) bLE ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
         cell64 (st + 216#64) nindices ⋆ Fcf)) m7 := by
      dsimp only [SlOf] at hm7; unfold v2CfSliceMem at hm7; fperm hm7
    exact ⟨ctors, _, hm7Cs,
      ⟨lkIt.ctors.length, v2Obs_triv_isRecOuter hCal hLpsNd hncEq hLps1 hLpsR1' hIndNm hIndNmR1'
        hCtors1 hResLvl hInv1 hFrOf lkIt.ctors ctors isRec0 m7 hCtors1 hCtorsR1' hm7⟩⟩
  refine ⟨bImp, _, by dsimp only [SlOf] at hm6'; unfold v2CfSliceMem at hm6'; fperm hm6', ?_⟩
  dsimp only
  by_cases himp : bImp ≠ 0#32
  · rw [ite_eq_left himp]
    refine ⟨rl', _, by dsimp only [SlOf] at hm6'; unfold v2CfSliceMem at hm6'; fperm hm6', ?_⟩
    dsimp only
    refine v2Call1_mono (v2Obs_call1_of_has
      (k := fun _ m7 => (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
        SlOf bImp bK bPrj bEta bLE isRec0) m7)
      hNZ (v2Obs_twoZoneExt_level_norm_zero hm6' hResLvl fun _ _ hm7 _ => hm7))
      fun z m7 hm7 => ?_
    by_cases hz2 : z = 2#32
    · rw [ite_eq_left hz2]; trivial
    · rw [ite_eq_right hz2]
      by_cases hz0 : z = 0#32
      · rw [ite_eq_left hz0]; trivial
      · rw [ite_eq_right hz0]; exact hAfterImp m7 hm7
  · rw [ite_eq_right himp]; exact hAfterImp m6 hm6'

/-! ## 2. Stage-2 Compiled Observation Walk (`v2Stage2CheckOk` + Stage-3-Ready `V2IndObsSt2`) -/

private theorem v2Obs_flagsPickElim_mono {Γc : Env} {st rt : BitVec 64}
    {Q1 Q2 : Post [i32]} {m : Mem 64} (himp : ∀ r m', Q1 r m' → Q2 r m')
    (hPick : v2IndFlagsPickElim Γc st rt Q1 m) :
    v2IndFlagsPickElim Γc st rt Q2 m := by
  have hFreshMono : ∀ (ub : BitVec 64) (n : Nat) (ucur idx : BitVec 64) (mx : Mem 64)
      (onD1 onD2 : BitVec 64 → Mem 64 → Prop) (onO1 onO2 : Mem 64 → Prop),
      (∀ u mx', onD1 u mx' → onD2 u mx') → (∀ mx', onO1 mx' → onO2 mx') →
      v2IndFreshElimLoop Γc st rt ub onD1 onO1 n ucur idx mx →
      v2IndFreshElimLoop Γc st rt ub onD2 onO2 n ucur idx mx := by
    intro ub n; induction n with
    | zero =>
      intro ucur idx mx onD1 onD2 onO1 onO2 hD _ hl
      exact v2Rd64_mono hl fun _ _ hl => v2Rd64_mono hl fun _ _ hl =>
        v2Call1_mono hl fun _ _ ⟨h0, hd⟩ => ⟨h0, hD _ _ hd⟩
    | succ n ih =>
      intro ucur idx mx onD1 onD2 onO1 onO2 hD hO hl
      exact v2Rd64_mono hl fun _ _ hl => v2Rd64_mono hl fun _ _ hl =>
        v2Call1_mono hl fun _ _ hl => v2Obs_if_mono hl
          (fun _ hl => v2Call1_mono hl fun _ _ hl => v2Call_mono hl fun _ _ hl =>
            v2Obs_if_mono hl (fun _ hl => v2Call_mono hl fun _ _ h => hO _ h)
              (fun _ hl => ih _ _ _ _ _ _ _ hD hO hl))
          (fun _ hd => hD _ _ hd)
  unfold v2IndFlagsPickElim at hPick ⊢
  refine v2Call1_mono hPick fun ub m4 h4 =>
    v2Obs_if_mono h4 (fun _ hq => himp _ _ hq) fun _ h4 => ?_
  refine v2Call_mono h4 fun _ m5 ⟨n, hn⟩ => ⟨n, hFreshMono ub n ub 1#64 m5 _ _ _ _
    (fun ucur m6 h6 => v2Call_mono h6 fun _ _ h7 => v2Call1_mono h7 fun el _ h8 =>
      v2Obs_if_mono h8 (fun _ hq => himp _ _ hq)
        (fun _ h8 => v2Wr64_mono h8 fun _ hq => himp _ _ hq))
    (fun _ hq => himp _ _ hq) hn⟩

private theorem v2Obs_call_conj {Γc : Env} {nm : Sym} {as rs : List Ty}
    {args : Tup Val as} {P1 P2 : Post rs} {m : Mem 64}
    (hConj : v2ObsEnvConj Γc)
    (h1 : v2Call Γc nm as rs args P1 m) (h2 : v2Call Γc nm as rs args P2 m) :
    v2Call Γc nm as rs args (fun r m' => P1 r m' ∧ P2 r m') m := by
  obtain ⟨Q1, hg1, hq1⟩ := h1
  obtain ⟨Q2, hg2, hq2⟩ := h2
  exact ⟨fun r m' => Q1 r m' ∧ Q2 r m', hConj hg1 hg2,
    fun r m' ⟨a, b⟩ => ⟨hq1 r m' a, hq2 r m' b⟩⟩

private theorem v2Obs_flagsPickElim_cells {Γc : Env} {st rt pool lparams nparams indType indName
    ctors nctors resLvlPtr nindices : BitVec 64}
    {isNz bImp bK bPrj bEta bLE isRecCur : BitVec 32}
    {H0 : LkHeapMap} {ext : AllocMap} {R : Bag} {lps : List LkName} {F : Mem 64 → Prop}
    {Q : Post [i32]} {m : Mem 64} {P : Prop}
    (hConj : v2ObsEnvConj Γc)
    (hMkNm : Γc.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameSpec)
    (hInc : Γc.Has "lk_inc" lkIncSpec)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hInL : Γc.Has "lk_v2_ind_name_in_list" lkV2IndNameInListSpec)
    (hAppIdx : Γc.Has "lk_name_append_index_after" v2NameAppendIdxAfterSpec)
    (hMkPar : Γc.Has "lk_level_mk_param" v2LevelMkParamSpec)
    (hLps : LiveLpsIn H0 lparams lps) (hLpsR : HeapReach H0 (rcSupp R) lparams)
    (hInv0 : v2HeapInv H0 R)
    (hFr : LkExtFramed ext (v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
      resLvlPtr 0#64 isNz bImp bK bPrj bEta bLE isRecCur nindices F))
    (hm : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
      v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
        resLvlPtr 0#64 isNz bImp bK bPrj bEta bLE isRecCur nindices F) m)
    (hP : P)
    (hPick : v2IndFlagsPickElim Γc st rt Q m) :
    v2IndFlagsPickElim Γc st rt (fun r m' => Q r m' ∧ (r.1 = 0#32 →
      P ∧ ∃ (el' : BitVec 64) (H' : LkHeapMap) (uNm : LkName),
        el' ≠ 0#64 ∧ uNm ∉ lps ∧ LiveLevelIn H' el' (.param uNm) ∧
        LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H' ∧
        v2HeapInv H' (bagAdd (v2BagOfOptPtr el') R) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
          v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
            resLvlPtr el' isNz bImp bK bPrj bEta bLE isRecCur nindices F) m')) m := by
  have h15 : (15#32 : BitVec 32) ≠ 0#32 := by decide
  let Sl := v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
    resLvlPtr 0#64 isNz bImp bK bPrj bEta bLE isRecCur nindices F
  let Good (m' : Mem 64) : Prop :=
    P ∧ ∃ (el' : BitVec 64) (H' : LkHeapMap) (uNm : LkName),
      el' ≠ 0#64 ∧ uNm ∉ lps ∧ LiveLevelIn H' el' (.param uNm) ∧
      LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H' ∧
      v2HeapInv H' (bagAdd (v2BagOfOptPtr el') R) ∧
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
        v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
          resLvlPtr el' isNz bImp bK bPrj bEta bLE isRecCur nindices F) m'
  have hMkRun : v2Call1 Γc "lk_v2_ind_mk_short_name" [i64, i64, i64] i64 (rt, 0x75#64, 1#64, ())
      (fun ub m4 => ub ≠ 0#64 → ∃ H4 uNm,
        H0 ⊆_heap H4 ∧ v2HeapInv H4 (rcAdd1 R ub) ∧ LiveNameIn H4 ub uNm ∧
        (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext ⋆ Sl) m4) m :=
    v2Obs_call1_of_has hMkNm ⟨H0, ext, R, Sl, by decide, hInv0, hFr, hm,
      fun _ _ _ _ _ hne => absurd rfl hne,
      fun ub H4 m4 _ hLe hInv4 hNm4 hm4 _ => ⟨H4, _, hLe, hInv4, hNm4, hm4⟩⟩
  unfold v2IndFlagsPickElim at hPick ⊢
  refine v2Call1_mono (v2Obs_call1_conj hConj hPick hMkRun) fun ub m4 ⟨h4, hUb⟩ => ?_
  refine v2Obs_if_mono h4 (fun _ hq => ⟨hq, fun h0 => absurd h0 h15⟩) fun hubNe h4 => ?_
  obtain ⟨H4, uBaseNm, hLe4, hInv4, hUbNm4, hm4⟩ := hUb hubNe
  have hUbLive4 : LkLiveObjAtH H4 ub :=
    hInv4.1.2.2.2.2.2.2.2 ub (by dsimp only [rcSupp, rcAdd1]; simp)
  have hIncRun : v2Call0 Γc "lk_inc" [i64] (ub, ())
      (fun m5 => ∃ H5, H4 ⊆_heap H5 ∧
        v2HeapInv H5 (rcAdd1 (rcAdd1 R ub) ub) ∧
        (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext ⋆ Sl) m5) m4 :=
    v2Obs_call0_of_has hInc (v2HeapInv_inc hInv4 hUbLive4
      (Or.inr (Or.inr (TwoZoneReach.root (by dsimp only [rcSupp, rcAdd1]; simp)))) hm4
      fun m5 hle hinv hm5 => ⟨H4.incAtN ub 1, hle, hinv, hm5⟩)
  refine v2Call_mono (v2Obs_call0_conj hConj h4 hIncRun)
    fun _ m5 ⟨⟨n, hn⟩, H5, hLe5, hInv5, hm5⟩ => ?_
  have hOnDone : ∀ (ucur : BitVec 64) (Hk : LkHeapMap) (uCurNm : LkName) (mk : Mem 64),
      uCurNm ∉ lps → LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 Hk →
      LiveNameIn Hk ucur uCurNm →
      v2HeapInv Hk (rcAdd1 (rcAdd1 R ub) ucur) →
      (LkTwoZoneExtInv rt Hk LkPersistMap.empty ext ⋆ Sl) mk →
      v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ub, ()) (fun _ m7 =>
        v2Call1 Γc "lk_level_mk_param" [i64, i64] i64 (rt, ucur, ()) (fun el m8 =>
          if el = 0#64 then Q (15#32, ()) m8 else v2Wr64 (st + 120#64) el (Q (0#32, ())) m8)
          m7) mk →
      v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ub, ()) (fun _ m7 =>
        v2Call1 Γc "lk_level_mk_param" [i64, i64] i64 (rt, ucur, ()) (fun el m8 =>
          if el = 0#64 then Q (15#32, ()) m8 ∧ (15#32 = 0#32 → Good m8)
          else v2Wr64 (st + 120#64) el
            (fun m' => Q (0#32, ()) m' ∧ (0#32 = 0#32 → Good m')) m8) m7) mk := by
    intro ucur Hk uCurNm mk hNotIn hLe0K hUcK hInvK hmK h6
    have hInvSwap : v2HeapInv Hk (rcAdd1 (rcAdd1 R ucur) ub) := by
      have hEq : rcAdd1 (rcAdd1 R ucur) ub = rcAdd1 (rcAdd1 R ub) ucur := by
        funext q; dsimp only [rcAdd1]; split <;> split <;> omega
      rwa [hEq]
    have hDecRun : v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ub, ())
        (fun _ m7 => ∃ H7, LkHeapLeOn (HeapReach Hk (rcSupp (rcAdd1 R ucur))) Hk H7 ∧
          v2HeapInv H7 (rcAdd1 R ucur) ∧
          (LkTwoZoneExtInv rt H7 LkPersistMap.empty ext ⋆ Sl) m7) mk :=
      ⟨_, hDec (rt, ub, ()) mk _ _ (v2HeapInv_dec hFr hInvSwap hmK
        (fun _ H7 m7 hle _ hinv hm7 => ⟨H7, hle, hinv, hm7⟩)), fun _ _ h => h⟩
    refine v2Call_mono (v2Obs_call_conj hConj h6 hDecRun)
      fun _ m7 ⟨h7, H7, hLe7, hInv7, hm7⟩ => ?_
    have hUc7 : LiveNameIn H7 ucur uCurNm :=
      liveNameIn_mono_on hLe7 (heapClosed_reach Hk _)
        (TwoZoneReach.root (by dsimp only [rcSupp, rcAdd1]; simp)) hUcK
    have hParRun : v2Call1 Γc "lk_level_mk_param" [i64, i64] i64 (rt, ucur, ())
        (fun el m8 => ∃ H8, LkHeapLeOn (HeapReach H7 (rcSupp R)) H7 H8 ∧
          v2HeapInv H8 (if el = 0#64 then R else rcAdd1 R el) ∧
          (el ≠ 0#64 → LiveLevelIn H8 el (.param uCurNm)) ∧
          (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext ⋆ Sl) m8) m7 :=
      v2Obs_call1_of_has hMkPar ⟨H7, ext, R, uCurNm, Sl, hInv7, hFr, hUc7, hm7,
        fun el H8 m8 hle8 hinv8 hel8 hm8 => ⟨H8, hle8, hinv8, hel8, hm8⟩⟩
    refine v2Call1_mono (v2Obs_call1_conj hConj h7 hParRun)
      fun el m8 ⟨h8, H8, hLe8, hInv8, hEl8, hm8⟩ => ?_
    refine v2Obs_if_mono h8 (fun _ hq => ⟨hq, fun h0 => absurd h0 h15⟩) fun helNe h8 => ?_
    have hLe07 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H7 :=
      LkHeapLeOn.trans hLe0K (hLe7.anti fun p hp =>
        heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, rcAdd1] at hq ⊢; split <;> omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0K
            (fun _ hq => TwoZoneReach.root hq) p hp))
    have hLe08 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H8 :=
      LkHeapLeOn.trans hLe07 (hLe8.anti fun p hp =>
        heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe07
          (fun _ hq => TwoZoneReach.root hq) p hp)
    have hInv8' : v2HeapInv H8 (bagAdd (v2BagOfOptPtr el) R) := by
      rw [ite_eq_right helNe] at hInv8
      have hEq : bagAdd (v2BagOfOptPtr el) R = rcAdd1 R el := by
        funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right helNe]
        simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv8
    have hm8Sl : (cell64 (st + 120#64) 0#64 ⋆
        (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext ⋆
         cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 40#64) lparams ⋆
         cell64 (st + 48#64) nparams ⋆ cell64 (st + 56#64) indType ⋆
         cell64 (st + 64#64) indName ⋆ cell64 (st + 80#64) ctors ⋆
         cell64 (st + 88#64) nctors ⋆ cell64 (st + 112#64) resLvlPtr ⋆
         cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 140#64) bImp ⋆
         cell (t := i32) (st + 144#64) bK ⋆ cell (t := i32) (st + 148#64) bPrj ⋆
         cell (t := i32) (st + 152#64) bEta ⋆ cell (t := i32) (st + 156#64) bLE ⋆
         cell (t := i32) (st + 160#64) isRecCur ⋆ cell64 (st + 216#64) nindices ⋆ F)) m8 := by
      dsimp only [Sl] at hm8; unfold v2CfSliceMem at hm8; fperm hm8
    exact v2Obs_wr64_step hm8Sl h8 fun m' hm' hq =>
      ⟨hq, fun _ => ⟨hP, el, H8, uCurNm, helNe, hNotIn, hEl8 helNe, hLe08, hInv8',
        by unfold v2CfSliceMem; fperm hm'⟩⟩
  -- Walk `v2IndFreshElimLoop` by structural induction on `n`, keeping `Sl` framed throughout!
  have hLoop : ∀ (k : Nat) (ucur idx : BitVec 64) (Hk : LkHeapMap) (uCurNm : LkName) (mk : Mem 64),
      LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 Hk →
      LiveLpsIn Hk lparams lps → HeapReach Hk (rcSupp R) lparams →
      LiveNameIn Hk ub uBaseNm → HeapReach Hk (rcSupp (rcAdd1 R ub)) ub →
      LiveNameIn Hk ucur uCurNm →
      v2HeapInv Hk (rcAdd1 (rcAdd1 R ub) ucur) →
      (LkTwoZoneExtInv rt Hk LkPersistMap.empty ext ⋆ Sl) mk →
      v2IndFreshElimLoop Γc st rt ub
        (fun ucur' m6 => v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ub, ()) (fun _ m7 =>
          v2Call1 Γc "lk_level_mk_param" [i64, i64] i64 (rt, ucur', ()) (fun el m8 =>
            if el = 0#64 then Q (15#32, ()) m8 else v2Wr64 (st + 120#64) el (Q (0#32, ())) m8)
            m7) m6)
        (Q (15#32, ())) k ucur idx mk →
      v2IndFreshElimLoop Γc st rt ub
        (fun ucur' m6 => v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ub, ()) (fun _ m7 =>
          v2Call1 Γc "lk_level_mk_param" [i64, i64] i64 (rt, ucur', ()) (fun el m8 =>
            if el = 0#64 then Q (15#32, ()) m8 ∧ (15#32 = 0#32 → Good m8)
            else v2Wr64 (st + 120#64) el
              (fun m' => Q (0#32, ()) m' ∧ (0#32 = 0#32 → Good m')) m8) m7) m6)
        (fun mx => Q (15#32, ()) mx ∧ (15#32 = 0#32 → Good mx))
      k ucur idx mk := by
    intro k; induction k with
    | zero =>
      intro ucur idx Hk uCurNm mk hLe0K hLpK hLpRK hUbK hUbRK hUcK hInvK hmK hl
      have hmSlK : ∃ Rk, (cell64 (st + 8#64) pool ⋆ cell64 (st + 40#64) lparams ⋆ Rk) mk := by
        dsimp only [Sl] at hmK; unfold v2CfSliceMem at hmK; exact ⟨_, by fperm hmK⟩
      obtain ⟨_, hmSlK⟩ := hmSlK
      refine v2Obs_rd64_step (by fperm hmSlK) hl fun hl => ?_
      refine v2Obs_rd64_step (by fperm hmSlK) hl fun hl => ?_
      have hSubK := v2HeapInv_strictSub hInvK
      have hInRun : v2Call1 Γc "lk_v2_ind_name_in_list" [i64, i64, i64] i32
          (pool, lparams, ucur, ())
          (fun hit m1 => m1 = mk ∧ hit = (if uCurNm ∈ lps then 1#32 else 0#32)) mk := by
        have hLhK := lkTwoZoneExt_to_liveHeapInv hmK hInvK.1.2.2.2.2.2.1
        refine v2Obs_call1_of_has hInL ⟨lkHeapReachPart Hk (rcSupp (rcAdd1 (rcAdd1 R ub) ucur)),
          rt, lps, uCurNm,
          lkLiveHeapInv_of_sub hLhK hSubK.1,
          lkNatPairCompat_of_liveHeapInv_sub hLhK hSubK.1 hSubK.2.1,
          liveLpsIn_mono_on (fun q o hrq hq => ⟨o, hSubK.2.2.2 q o hrq hq, rfl, rfl, rfl, rfl⟩)
            (heapClosed_reach Hk _)
            (heapReach_mono_roots
              (fun q hq => by dsimp only [rcSupp, rcAdd1] at hq ⊢; split <;> omega) hLpRK) hLpK,
          liveNameIn_mono_on (fun q o hrq hq => ⟨o, hSubK.2.2.2 q o hrq hq, rfl, rfl, rfl, rfl⟩)
            (heapClosed_reach Hk _)
            (TwoZoneReach.root (by dsimp only [rcSupp, rcAdd1]; simp)) hUcK, ⟨rfl, rfl⟩⟩
      refine v2Call1_mono (v2Obs_call1_conj hConj hl hInRun) fun hit m6 ⟨⟨h0, h6⟩, hm6, hhit⟩ => ?_
      cases hm6
      have hNotIn : uCurNm ∉ lps := fun hmem => by
        rw [ite_eq_left hmem] at hhit; exact absurd (hhit.symm.trans h0) (by decide)
      exact ⟨h0, hOnDone ucur Hk uCurNm mk hNotIn hLe0K hUcK hInvK hmK h6⟩
    | succ k ih =>
      intro ucur idx Hk uCurNm mk hLe0K hLpK hLpRK hUbK hUbRK hUcK hInvK hmK hl
      have hmSlK : ∃ Rk, (cell64 (st + 8#64) pool ⋆ cell64 (st + 40#64) lparams ⋆ Rk) mk := by
        dsimp only [Sl] at hmK; unfold v2CfSliceMem at hmK; exact ⟨_, by fperm hmK⟩
      obtain ⟨_, hmSlK⟩ := hmSlK
      refine v2Obs_rd64_step (by fperm hmSlK) hl fun hl => ?_
      refine v2Obs_rd64_step (by fperm hmSlK) hl fun hl => ?_
      have hSubK := v2HeapInv_strictSub hInvK
      have hInRun : v2Call1 Γc "lk_v2_ind_name_in_list" [i64, i64, i64] i32
          (pool, lparams, ucur, ())
          (fun hit m1 => m1 = mk ∧ hit = (if uCurNm ∈ lps then 1#32 else 0#32)) mk := by
        have hLhK := lkTwoZoneExt_to_liveHeapInv hmK hInvK.1.2.2.2.2.2.1
        refine v2Obs_call1_of_has hInL ⟨lkHeapReachPart Hk (rcSupp (rcAdd1 (rcAdd1 R ub) ucur)),
          rt, lps, uCurNm,
          lkLiveHeapInv_of_sub hLhK hSubK.1,
          lkNatPairCompat_of_liveHeapInv_sub hLhK hSubK.1 hSubK.2.1,
          liveLpsIn_mono_on (fun q o hrq hq => ⟨o, hSubK.2.2.2 q o hrq hq, rfl, rfl, rfl, rfl⟩)
            (heapClosed_reach Hk _)
            (heapReach_mono_roots
              (fun q hq => by dsimp only [rcSupp, rcAdd1] at hq ⊢; split <;> omega) hLpRK) hLpK,
          liveNameIn_mono_on (fun q o hrq hq => ⟨o, hSubK.2.2.2 q o hrq hq, rfl, rfl, rfl, rfl⟩)
            (heapClosed_reach Hk _)
            (TwoZoneReach.root (by dsimp only [rcSupp, rcAdd1]; simp)) hUcK, ⟨rfl, rfl⟩⟩
      refine v2Call1_mono (v2Obs_call1_conj hConj hl hInRun) fun hit m1 ⟨h1, hm1, hhit⟩ => ?_
      cases hm1
      refine v2Obs_if_mono h1
        (fun _ h1 => by
          have hAppRun : v2Call1 Γc "lk_name_append_index_after" [i64, i64, i64] i64
              (rt, ub, idx, ())
              (fun nu m2 => ∃ H2,
                LkHeapLeOn (HeapReach Hk (rcSupp (rcAdd1 (rcAdd1 R ub) ucur))) Hk H2 ∧
                v2HeapInv H2 (if nu = 0#64 then rcAdd1 (rcAdd1 R ub) ucur
                  else rcAdd1 (rcAdd1 (rcAdd1 R ub) ucur) nu) ∧
                (nu ≠ 0#64 → ∃ nuNm, LiveNameIn H2 nu nuNm) ∧
                (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ Sl) m2) mk :=
            v2Obs_call1_of_has hAppIdx ⟨Hk, ext, rcAdd1 (rcAdd1 R ub) ucur, uBaseNm, Sl,
              hInvK, hFr, hUbK,
              heapReach_mono_roots (fun q hq => by
                by_cases hqu : q = ucur <;> by_cases hqb : q = ub <;>
                  simp [rcSupp, rcAdd1, hqu, hqb] at hq ⊢ <;> omega) hUbRK,
              hmK, fun nu H2 m2 hle hinv hnu hm2 =>
                ⟨H2, hle, hinv, fun hne => ⟨_, hnu hne⟩, hm2⟩⟩
          refine v2Call1_mono (v2Obs_call1_conj hConj h1 hAppRun)
            fun nu m2 ⟨h2, H2, hLe2, hInv2, hNu2, hm2⟩ => ?_
          by_cases hnu0 : nu = 0#64
          · subst hnu0
            refine v2Call_mono h2 fun _ m3 h3 => v2Obs_if_mono h3
              (fun _ h3 => v2Call_mono h3 fun _ _ hq => ⟨hq, fun h0 => absurd h0 h15⟩)
              (fun hne _ => absurd rfl hne)
          · rw [ite_eq_right hnu0] at hInv2
            have hInv2Sw : v2HeapInv H2 (rcAdd1 (rcAdd1 (rcAdd1 R ub) nu) ucur) := by
              have hEq : rcAdd1 (rcAdd1 (rcAdd1 R ub) nu) ucur =
                  rcAdd1 (rcAdd1 (rcAdd1 R ub) ucur) nu := by
                funext q; dsimp only [rcAdd1]; split <;> split <;> omega
              rwa [hEq]
            have hDecRun : v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ucur, ())
                (fun _ m3 => ∃ H3,
                  LkHeapLeOn (HeapReach H2 (rcSupp (rcAdd1 (rcAdd1 R ub) nu))) H2 H3 ∧
                  v2HeapInv H3 (rcAdd1 (rcAdd1 R ub) nu) ∧
                  (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆ Sl) m3) m2 :=
              ⟨_, hDec (rt, ucur, ()) m2 _ _ (v2HeapInv_dec hFr hInv2Sw hm2
                (fun _ H3 m3 hle _ hinv hm3 => ⟨H3, hle, hinv, hm3⟩)), fun _ _ h => h⟩
            refine v2Call_mono (v2Obs_call_conj hConj h2 hDecRun)
              fun _ m3 ⟨h3, H3, hLe3, hInv3, hm3⟩ => ?_
            refine v2Obs_if_mono h3 (fun h0 => absurd h0 hnu0) fun _ h3 => ?_
            obtain ⟨nuNm, hNuNm2⟩ := hNu2 hnu0
            have hLe02 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H2 :=
              LkHeapLeOn.trans hLe0K (hLe2.anti fun p hp =>
                heapReach_mono_roots (fun q hq => by
                  by_cases hqu : q = ucur <;> by_cases hqb : q = ub <;>
                    simp [rcSupp, rcAdd1, hqu, hqb] at hq ⊢ <;> omega)
                  (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0K
                    (fun _ hq => TwoZoneReach.root hq) p hp))
            have hLe03 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H3 :=
              LkHeapLeOn.trans hLe02 (hLe3.anti fun p hp =>
                heapReach_mono_roots (fun q hq => by
                  by_cases hqn : q = nu <;> by_cases hqb : q = ub <;>
                    simp [rcSupp, rcAdd1, hqn, hqb] at hq ⊢ <;> omega)
                  (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe02
                    (fun _ hq => TwoZoneReach.root hq) p hp))
            have hLp2 : LiveLpsIn H2 lparams lps :=
              liveLpsIn_mono_on hLe2 (heapClosed_reach Hk _)
                (heapReach_mono_roots (fun q hq => by
                  by_cases hqu : q = ucur <;> by_cases hqb : q = ub <;>
                    simp [rcSupp, rcAdd1, hqu, hqb] at hq ⊢ <;> omega) hLpRK) hLpK
            have hLpR2 : HeapReach H2 (rcSupp R) lparams :=
              heapReach_mono_leOn_sub (heapClosed_reach Hk _) hLe2
                (fun q hq => TwoZoneReach.root (by
                  by_cases hqu : q = ucur <;> by_cases hqb : q = ub <;>
                    simp [rcSupp, rcAdd1, hqu, hqb] at hq ⊢ <;> omega))
                lparams hLpRK
            have hUb2 : LiveNameIn H2 ub uBaseNm :=
              liveNameIn_mono_on hLe2 (heapClosed_reach Hk _)
                (heapReach_mono_roots (fun q hq => by
                  by_cases hqu : q = ucur <;> by_cases hqb : q = ub <;>
                    simp [rcSupp, rcAdd1, hqu, hqb] at hq ⊢ <;> omega) hUbRK) hUbK
            have hUbR2 : HeapReach H2 (rcSupp (rcAdd1 R ub)) ub :=
              heapReach_mono_leOn_sub (heapClosed_reach Hk _) hLe2
                (fun q hq => TwoZoneReach.root (by
                  by_cases hqu : q = ucur <;> by_cases hqb : q = ub <;>
                    simp [rcSupp, rcAdd1, hqu, hqb] at hq ⊢ <;> omega)) ub hUbRK
            have hLp3 : LiveLpsIn H3 lparams lps :=
              liveLpsIn_mono_on hLe3 (heapClosed_reach H2 _)
                (heapReach_mono_roots (fun q hq => by
                  by_cases hqn : q = nu <;> by_cases hqb : q = ub <;>
                    simp [rcSupp, rcAdd1, hqn, hqb] at hq ⊢ <;> omega) hLpR2) hLp2
            have hLpR3 : HeapReach H3 (rcSupp R) lparams :=
              heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe3
                (fun q hq => TwoZoneReach.root (by
                  by_cases hqn : q = nu <;> by_cases hqb : q = ub <;>
                    simp [rcSupp, rcAdd1, hqn, hqb] at hq ⊢ <;> omega))
                lparams hLpR2
            have hUb3 : LiveNameIn H3 ub uBaseNm :=
              liveNameIn_mono_on hLe3 (heapClosed_reach H2 _)
                (heapReach_mono_roots (fun q hq => by
                  by_cases hqn : q = nu <;> by_cases hqb : q = ub <;>
                    simp [rcSupp, rcAdd1, hqn, hqb] at hq ⊢ <;> omega) hUbR2) hUb2
            have hUbR3 : HeapReach H3 (rcSupp (rcAdd1 R ub)) ub :=
              heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe3
                (fun q hq => TwoZoneReach.root (by
                  by_cases hqn : q = nu <;> by_cases hqb : q = ub <;>
                    simp [rcSupp, rcAdd1, hqn, hqb] at hq ⊢ <;> omega)) ub hUbR2
            have hNu3 : LiveNameIn H3 nu nuNm :=
              liveNameIn_mono_on hLe3 (heapClosed_reach H2 _)
                (TwoZoneReach.root (by dsimp only [rcSupp, rcAdd1]; simp)) hNuNm2
            exact ih nu (idx + 1#64) H3 nuNm m3 hLe03 hLp3 hLpR3 hUb3 hUbR3 hNu3 hInv3 hm3 h3)
        (fun hhit0 h6 => by
          have hNotIn : uCurNm ∉ lps := fun hmem => by
            rw [ite_eq_left hmem] at hhit; exact hhit0 (hhit ▸ by decide)
          exact hOnDone ucur Hk uCurNm mk hNotIn hLe0K hUcK hInvK hmK h6)
  have hLe05 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H5 :=
    LkHeapLeOn.trans (hLe4.anti fun _ _ => trivial) (hLe5.anti fun _ _ => trivial)
  have hLp4 : LiveLpsIn H4 lparams lps := liveLpsIn_mono hLe4 hLps
  have hLpR4 : HeapReach H4 (rcSupp R) lparams := heapReach_mono_le_sub hLe4 lparams hLpsR
  have hUbR4 : HeapReach H4 (rcSupp (rcAdd1 R ub)) ub :=
    TwoZoneReach.root (by dsimp only [rcSupp, rcAdd1]; simp)
  have hLp5 : LiveLpsIn H5 lparams lps := liveLpsIn_mono hLe5 hLp4
  have hLpR5 : HeapReach H5 (rcSupp R) lparams := heapReach_mono_le_sub hLe5 lparams hLpR4
  have hUb5 : LiveNameIn H5 ub uBaseNm := liveNameIn_mono hLe5 hUbNm4
  have hUbR5 : HeapReach H5 (rcSupp (rcAdd1 R ub)) ub := heapReach_mono_le_sub hLe5 ub hUbR4
  exact ⟨n, hLoop n ub 1#64 H5 uBaseNm m5 hLe05 hLp5 hLpR5 hUb5 hUbR5 hUb5 hInv5 hm5 hn⟩

private theorem v2Obs_isKArityLoop_preserve {Γc : Env} {st nparams : BitVec 64}
    {onD1 onD2 onE1 onE2 : Mem 64 → Prop} {m0 : Mem 64}
    (hConj : v2ObsEnvConj Γc)
    (hIsSc : Γc.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γc.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hNpar : ∃ Rnp, (cell64 (st + 48#64) nparams ⋆ Rnp) m0)
    (hE : onE1 m0 → onE2 m0) :
    ∀ (n : Nat) (ct k : BitVec 64) {rt : BitVec 64} {H : LkHeapMap} {e : LkExpr},
      k.toNat ≤ nparams.toNat →
      (k.toNat + v2ForallArity e ≤ nparams.toNat → onD1 m0 → onD2 m0) →
      LkLiveHeapInv rt H m0 → LiveExprIn H ct e →
      v2IndIsKArityLoop Γc st onD1 onE1 n ct k m0 →
      v2IndIsKArityLoop Γc st onD2 onE2 n ct k m0
  | 0, ct, k, rt, H, e, hkLe, hD, hLh, he, hl => by
    have hScRun : v2Call1 Γc "lk_is_scalar" [i64] i32 (ct, ())
        (fun sc m' => sc = (if isTaggedScalar ct then 1#32 else 0#32) ∧ m' = m0) m0 :=
      v2Obs_call1_of_has hIsSc ⟨rfl, rfl⟩
    refine v2Call1_mono (v2Obs_call1_conj hConj hl hScRun) fun sc m1 ⟨h1, hsc, hm1⟩ => ?_
    cases hm1
    obtain ⟨_, hns, tg, objs, scB, hc⟩ := v2Obs_liveExpr_ctor_s1 he
    rw [hns] at hsc; simp only [Bool.false_eq_true, ↓reduceIte] at hsc
    refine v2Obs_if_mono h1 (fun hsc1 _ => absurd hsc hsc1) fun _ h1 => ?_
    obtain ⟨hdr, _, htg, _, _, hmh⟩ := liveCtor_sep hLh hc
    have hTagRun : v2Call1 Γc "lk_obj_tag" [i64] i32 (ct, ())
        (fun tv m' => tv = BitVec.setWidth 32 hdr.tag ∧ m' = m0) m0 :=
      v2Obs_call1_of_has hTag (by dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hns]; decide)]
                                  exact ⟨hdr, _, by fperm hmh, rfl, rfl⟩)
    refine v2Call1_mono (v2Obs_call1_conj hConj h1 hTagRun) fun tv m2 ⟨⟨ht, hd⟩, htv, hm2⟩ => ?_
    cases hm2
    have hAr0 : v2ForallArity e = 0 := by
      cases e with
      | forallE _ _ _ _ =>
        rcases he with ⟨_, _, _, hcF, _, _, _⟩
        rcases hc with ⟨_, _, ⟨o1, ho1, htg1, _, _⟩ | ⟨_, hp, _⟩⟩
        · rcases hcF with ⟨_, _, ⟨o2, ho2, htg2, _, _⟩ | ⟨_, hp2, _⟩⟩
          · rw [ho1] at ho2; cases ho2
            have : tv = 7#32 := by rw [htv]; apply BitVec.eq_of_toNat_eq; simp [htg]; omega
            exact absurd this ht
          · cases hp2
        · cases hp
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
        | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => rfl
    exact ⟨ht, hD (by omega) hd⟩
  | n + 1, ct, k, rt, H, e, hkLe, hD, hLh, he, hl => by
    have hScRun : v2Call1 Γc "lk_is_scalar" [i64] i32 (ct, ())
        (fun sc m' => sc = (if isTaggedScalar ct then 1#32 else 0#32) ∧ m' = m0) m0 :=
      v2Obs_call1_of_has hIsSc ⟨rfl, rfl⟩
    refine v2Call1_mono (v2Obs_call1_conj hConj hl hScRun) fun sc m1 ⟨h1, hsc, hm1⟩ => ?_
    cases hm1
    obtain ⟨_, hns, tg, objs, scB, hc⟩ := v2Obs_liveExpr_ctor_s1 he
    rw [hns] at hsc; simp only [Bool.false_eq_true, ↓reduceIte] at hsc
    refine v2Obs_if_mono h1 (fun hsc1 _ => absurd hsc hsc1) fun _ h1 => ?_
    obtain ⟨hdr, _, htg, _, _, hmh⟩ := liveCtor_sep hLh hc
    have hTagRun : v2Call1 Γc "lk_obj_tag" [i64] i32 (ct, ())
        (fun tv m' => tv = BitVec.setWidth 32 hdr.tag ∧ m' = m0) m0 :=
      v2Obs_call1_of_has hTag (by dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hns]; decide)]
                                  exact ⟨hdr, _, by fperm hmh, rfl, rfl⟩)
    refine v2Call1_mono (v2Obs_call1_conj hConj h1 hTagRun) fun tv m2 ⟨h2, htv, hm2⟩ => ?_
    cases hm2
    refine v2Obs_if_mono h2 (fun ht hd => by
      have hAr0 : v2ForallArity e = 0 := by
        cases e with
        | forallE _ _ _ _ =>
          rcases he with ⟨_, _, _, hcF, _, _, _⟩
          rcases hc with ⟨_, _, ⟨o1, ho1, htg1, _, _⟩ | ⟨_, hp, _⟩⟩
          · rcases hcF with ⟨_, _, ⟨o2, ho2, htg2, _, _⟩ | ⟨_, hp2, _⟩⟩
            · rw [ho1] at ho2; cases ho2
              have : tv = 7#32 := by rw [htv]; apply BitVec.eq_of_toNat_eq; simp [htg]; omega
              exact absurd this ht
            · cases hp2
          · cases hp
        | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
          | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => rfl
      exact hD (by omega) hd) fun htv7 h2 => ?_
    have htg7 : tg = 7 := by
      have h7 := Classical.not_not.mp htv7; rw [h7] at htv
      have := congrArg BitVec.toNat htv; simp [htg] at this; omega
    subst htg7
    obtain ⟨nm, dom, bd, bi, rfl⟩ := v2Obs_liveExprIn_tag7_s1 he hc
    rcases he with ⟨nmP, domP, bdP, hcF, _, _, hBd⟩
    have ⟨_, _, _, hGet2⟩ := v2_ctor_obj_cell64 (rt := rt) hcF (k := 2) (by simp) (by simp)
    obtain ⟨Rnp, hmNp⟩ := hNpar
    refine v2Obs_rd64_step hmNp h2 fun h3 => ?_
    refine v2Obs_if_mono h3 (fun _ he => hE he) fun hknp h3 => ?_
    have hkLt : k.toNat < nparams.toNat := by
      have h := Classical.not_not.mp hknp
      simpa [BitVec.ult, decide_eq_true_eq] using h
    have hk1Nat : (k + 1#64).toNat = k.toNat + 1 := by
      rw [BitVec.toNat_add]; simp; omega
    have hBdRun : v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (ct, 2#32, ())
        (fun b m' => b = bdP ∧ m' = m0) m0 :=
      v2Obs_call1_of_has hGet (hGet2 (by decide) m0 hLh _ _ ⟨rfl, rfl⟩)
    refine v2Call1_mono (v2Obs_call1_conj hConj h3 hBdRun) fun b m4 ⟨h4, hb, hm4⟩ => ?_
    cases hb; cases hm4
    exact v2Obs_isKArityLoop_preserve hConj hIsSc hTag hGet ⟨Rnp, hmNp⟩ hE n bdP (k + 1#64)
      (by omega) (fun hle => hD (by simp [v2ForallArity]; omega)) hLh hBd h4

private def v2ObsStage2WalkPost
    (st rt pool lparams nparams indType indName ctors nctors resLvlPtr nindices : BitVec 64)
    (isNz : BitVec 32) (H1 : LkHeapMap) (ext : AllocMap) (R : Bag) (lps : List LkName)
    (lkIt : LkInductiveType) (indices : List VExpr) (resLvl : VLevel)
    (F : Mem 64 → Prop) (m' : Mem 64) : Prop :=
  ∃ (isImp' isK' hasPrj' hasEta' hasLE' isRec' : BitVec 32) (el' : BitVec 64) (H2 : LkHeapMap),
    LkHeapLeOn (HeapReach H1 (rcSupp R)) H1 H2 ∧
    v2HeapInv H2 (bagAdd (v2BagOfOptPtr el') R) ∧
    el' ≠ 0#64 ∧
    ((hasLE' = 0#32 ∧ el' = 1#64 ∧ LiveLevelIn H2 el' .zero) ∨
      (hasLE' ≠ 0#32 ∧ ∃ uNm, uNm ∉ lps ∧ LiveLevelIn H2 el' (.param uNm))) ∧
    isImp' = (if lkIt.isImpredicative then 1#32 else 0#32) ∧
    isK' = (if lkIt.isK then 1#32 else 0#32) ∧
    hasPrj' = (if lkIt.hasProjections then 1#32 else 0#32) ∧
    hasEta' = (if lkIt.hasEta then 1#32 else 0#32) ∧
    hasLE' = (if lkIt.hasLargeElim then 1#32 else 0#32) ∧
    (isK' ≠ 0#32 → ∀ c ∈ lkIt.ctors, v2ForallArity c.type ≤ nparams.toNat) ∧
    (isRec' = 0#32 → ∀ c ∈ lkIt.ctors, ∀ dom, v2Obs_inForallDom c.type dom →
      v2Obs_lkExprHasOcc lkIt.name dom = false) ∧
    (isImp' ≠ 0#32 → resLvl.IsZero) ∧
    (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
      v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
        resLvlPtr el' isNz isImp' isK' hasPrj' hasEta' hasLE' isRec' nindices F) m' ∧
    v2Stage2CheckOk lkIt indices resLvl
      (isRec' != 0#32) (isImp' != 0#32) (isK' != 0#32) (hasPrj' != 0#32)
      (hasEta' != 0#32) (hasLE' != 0#32) (isNz != 0#32) ∧
    (lkIt.hasLargeElim = false → lkIt.isK = false)

private theorem v2Obs_checkFlags_elimTail_walk {Γc : Env}
    {st rt pool lparams nparams indType indName ctors nctors resLvlPtr nindices : BitVec 64}
    {isNz bImp bK bPrj bEta bLE isRecCur : BitVec 32}
    {H1 : LkHeapMap} {ext : AllocMap} {R : Bag} {lps : List LkName} {lkIt : LkInductiveType}
    {indices : List VExpr} {resLvl : VLevel} {uRes : LkLevel}
    {F : Mem 64 → Prop} {Q1 : Post [i32]} {Ppost : Mem 64 → Prop} {mT : Mem 64}
    (hCal : V2IndObsStage2Callees Γc)
    (hncEq : nctors.toNat = lkIt.ctors.length)
    (hniEq : nindices.toNat = indices.length)
    (hLps1 : LiveLpsIn H1 lparams lps) (hLpsR1 : HeapReach H1 (rcSupp R) lparams)
    (hCtors1 : LkListRealizes H1 LkPersistMap.empty
      (LkConstructor.Realizes H1 LkPersistMap.empty) lkIt.ctors ctors)
    (hResLvl : LiveLevelIn H1 resLvlPtr uRes) (hResTr : lkLevelToVLevel lps uRes = some resLvl)
    (hNzImp : isNz ≠ 0#32 → resLvl.IsNotZero)
    (hImpZ : bImp ≠ 0#32 → resLvl.IsZero)
    (hImpB : bImp = if lkIt.isImpredicative then 1#32 else 0#32)
    (hKb : bK = if lkIt.isK then 1#32 else 0#32)
    (hPrjB : bPrj = if lkIt.hasProjections then 1#32 else 0#32)
    (hEtaB : bEta = if lkIt.hasEta then 1#32 else 0#32)
    (hLEb : bLE = if lkIt.hasLargeElim then 1#32 else 0#32)
    (hRecOcc : isRecCur = 0#32 → ∀ c ∈ lkIt.ctors, ∀ dom, v2Obs_inForallDom c.type dom →
      v2Obs_lkExprHasOcc lkIt.name dom = false)
    (hInv1 : v2HeapInv H1 R)
    (hFrCur : LkExtFramed ext (v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
      resLvlPtr 0#64 isNz bImp bK bPrj bEta bLE isRecCur nindices F))
    (hmT : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
      v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
        resLvlPtr 0#64 isNz bImp bK bPrj bEta bLE isRecCur nindices F) mT)
    (hPack : ∀ m', v2ObsStage2WalkPost st rt pool lparams nparams indType indName ctors nctors
      resLvlPtr nindices isNz H1 ext R lps lkIt indices resLvl F m' → Ppost m')
    (hT : v2IndFlagsElimTail Γc st rt Q1 mT) :
    v2IndFlagsElimTail Γc st rt (fun r m' => Q1 r m' ∧ (r.1 = 0#32 → Ppost m')) mT := by
  obtain ⟨_, hConj, _, _, hNZ, _, _, _, _, _, hIsSc, hTag, hGet, hCtorTy,
    _, hMkNm, hInc, hDec, hInL, hAppIdx, hMkPar, hLvlZ⟩ := hCal
  have h13 : (13#32 : BitVec 32) ≠ 0#32 := by decide
  have h15 : (15#32 : BitVec 32) ≠ 0#32 := by decide
  let Sl := v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
    resLvlPtr 0#64 isNz bImp bK bPrj bEta bLE isRecCur nindices F
  have hAfterK : ∀ (mK : Mem 64),
      (bPrj = 0#32 → bEta = 0#32) →
      (bPrj ≠ 0#32 → lkIt.ctors.length = 1 ∧ indices = [] ∧ bImp = 0#32 ∧
        (bEta ≠ 0#32 → isRecCur = 0#32)) →
      (bK ≠ 0#32 → resLvl.IsZero ∧ lkIt.ctors.length = 1) →
      (bK ≠ 0#32 → ∀ c ∈ lkIt.ctors, v2ForallArity c.type ≤ nparams.toNat) →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ Sl) mK →
      v2IndFlagsAfterK Γc st rt Q1 mK →
      v2IndFlagsAfterK Γc st rt (fun r m' => Q1 r m' ∧ (r.1 = 0#32 → Ppost m')) mK := by
    intro mK hPrjF hPrjT hKT hKAr hmK hK
    have hMkOk :
        (bLE ≠ 0#32 → bImp = 0#32 ∧ (isNz = 0#32 → lkIt.ctors.length ≤ 1 ∧
          (lkIt.ctors.length = 1 → bEta ≠ 0#32 ∨ bK ≠ 0#32))) →
        (lkIt.hasLargeElim = false → lkIt.isK = false) →
        v2Stage2CheckOk lkIt indices resLvl
          (isRecCur != 0#32) (bImp != 0#32) (bK != 0#32) (bPrj != 0#32)
          (bEta != 0#32) (bLE != 0#32) (isNz != 0#32) ∧
        (lkIt.hasLargeElim = false → lkIt.isK = false) := by
      intro hLEOk hNoLEK
      have hBne : ∀ x : BitVec 32, (x != 0#32) = true ↔ x ≠ 0#32 := fun x => by
        simp [bne_iff_ne]
      have hBeq : ∀ x : BitVec 32, (x != 0#32) = false ↔ x = 0#32 := fun x => by
        simp [bne_eq_false_iff_eq]
      refine ⟨⟨fun h => hImpZ ((hBne _).mp h),
        fun h => (hBeq _).mpr (hPrjF ((hBeq _).mp h)),
        fun h => by
          obtain ⟨h1, h2, h3, h4⟩ := hPrjT ((hBne _).mp h)
          exact ⟨h1, h2, (hBeq _).mpr h3, fun he => (hBeq _).mpr (h4 ((hBne _).mp he))⟩,
        fun h => hKT ((hBne _).mp h),
        fun h => by
          obtain ⟨h1, h2⟩ := hLEOk ((hBne _).mp h)
          refine ⟨(hBeq _).mpr h1, fun hnz => ?_⟩
          obtain ⟨hle1, heq1⟩ := h2 ((hBeq _).mp hnz)
          exact ⟨hle1, fun hc1 => (heq1 hc1).imp (hBne _).mpr (hBne _).mpr⟩,
        fun h => hNzImp ((hBne _).mp h)⟩, hNoLEK⟩
    have hPickWrap : ∀ (hleNe : bLE ≠ 0#32),
        (v2Stage2CheckOk lkIt indices resLvl
          (isRecCur != 0#32) (bImp != 0#32) (bK != 0#32) (bPrj != 0#32)
          (bEta != 0#32) (bLE != 0#32) (isNz != 0#32) ∧
         (lkIt.hasLargeElim = false → lkIt.isK = false)) →
        v2IndFlagsPickElim Γc st rt Q1 mK →
        v2IndFlagsPickElim Γc st rt (fun r m' => Q1 r m' ∧ (r.1 = 0#32 → Ppost m')) mK :=
      fun hleNe hOk hPick =>
        v2Obs_flagsPickElim_mono (fun r mx ⟨hq, hr⟩ => ⟨hq, fun h0 => by
          obtain ⟨⟨hS2, hNoLEK⟩, el', H2, uNm, helNe, huNotIn, helLive, hLe2, hInv2, hm2⟩ := hr h0
          exact hPack mx ⟨bImp, bK, bPrj, bEta, bLE, isRecCur, el', H2, hLe2, hInv2, helNe,
            Or.inr ⟨hleNe, uNm, huNotIn, helLive⟩, hImpB, hKb, hPrjB, hEtaB, hLEb,
            hKAr, hRecOcc, hImpZ, hm2, hS2, hNoLEK⟩⟩)
          (v2Obs_flagsPickElim_cells hConj hMkNm hInc hDec hInL hAppIdx hMkPar
            hLps1 hLpsR1 hInv1 hFrCur hmK hOk hPick)
    unfold v2IndFlagsAfterK at hK ⊢
    refine v2Obs_rd32_step (by dsimp only [Sl] at hmK; unfold v2CfSliceMem at hmK; fperm hmK)
      hK fun hK => ?_
    refine v2Obs_if_mono hK
      (fun hleNe hK => by
        refine v2Obs_rd32_step
          (by dsimp only [Sl] at hmK; unfold v2CfSliceMem at hmK; fperm hmK) hK fun hK => ?_
        refine v2Obs_if_mono hK (fun _ hq => ⟨hq, fun h0 => absurd h0 h13⟩) fun himp0 hK => ?_
        have himpEq : bImp = 0#32 := Classical.not_not.mp himp0
        refine v2Obs_rd32_step
          (by dsimp only [Sl] at hmK; unfold v2CfSliceMem at hmK; fperm hmK) hK fun hK => ?_
        refine v2Obs_if_mono hK
          (fun hnz0 hK => by
            refine v2Obs_rd64_step
              (by dsimp only [Sl] at hmK; unfold v2CfSliceMem at hmK; fperm hmK) hK fun hK => ?_
            refine v2Obs_if_mono hK (fun _ hq => ⟨hq, fun h0 => absurd h0 h13⟩) fun hncLe1 hK => ?_
            have hlenLe1 : lkIt.ctors.length ≤ 1 := by
              simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hncLe1; omega
            refine v2Obs_rd64_step
              (by dsimp only [Sl] at hmK; unfold v2CfSliceMem at hmK; fperm hmK) hK fun hK => ?_
            refine v2Obs_if_mono hK
              (fun hnc1 hK => by
                refine v2Obs_rd32_step
                  (by dsimp only [Sl] at hmK; unfold v2CfSliceMem at hmK; fperm hmK) hK fun hK => ?_
                refine v2Obs_if_mono hK
                  (fun heta0 hK => by
                    refine v2Obs_rd32_step
                      (by dsimp only [Sl] at hmK; unfold v2CfSliceMem at hmK; fperm hmK) hK
                      fun hK => ?_
                    refine v2Obs_if_mono hK (fun _ hq => ⟨hq, fun h0 => absurd h0 h13⟩)
                      fun hkNe hK => ?_
                    exact hPickWrap hleNe
                      (hMkOk (fun _ => ⟨himpEq, fun _ => ⟨hlenLe1, fun _ => Or.inr hkNe⟩⟩)
                        (fun hF => by rw [hF] at hLEb; exact absurd hLEb hleNe)) hK)
                  (fun hetaNe hK => hPickWrap hleNe
                    (hMkOk (fun _ => ⟨himpEq, fun _ => ⟨hlenLe1, fun _ => Or.inl hetaNe⟩⟩)
                      (fun hF => by rw [hF] at hLEb; exact absurd hLEb hleNe)) hK))
              (fun hncNe1 hK => hPickWrap hleNe
                (hMkOk (fun _ => ⟨himpEq, fun _ => ⟨hlenLe1, fun hc1 =>
                  absurd (BitVec.eq_of_toNat_eq (by rw [hncEq, hc1]; rfl)) hncNe1⟩⟩)
                  (fun hF => by rw [hF] at hLEb; exact absurd hLEb hleNe)) hK))
          (fun hnzNe hK => hPickWrap hleNe
            (hMkOk (fun _ => ⟨himpEq, fun h0 => absurd h0 hnzNe⟩)
              (fun hF => by rw [hF] at hLEb; exact absurd hLEb hleNe)) hK))
      (fun hle0 hK => by
        have hleEq : bLE = 0#32 := Classical.not_not.mp hle0
        refine v2Obs_rd32_step
          (by dsimp only [Sl] at hmK; unfold v2CfSliceMem at hmK; fperm hmK) hK fun hK => ?_
        refine v2Obs_if_mono hK (fun _ hq => ⟨hq, fun h0 => absurd h0 h13⟩) fun hk0 hK => ?_
        have ⟨hS2, hNoLEK⟩ := hMkOk (fun h => absurd h hle0) (fun _ => by
          cases hk : lkIt.isK
          · rfl
          · rw [hk] at hKb; exact absurd (hKb ▸ by decide) hk0)
        have hLzRun : v2Call1 Γc "lk_level_zero" [] i64 ()
            (fun lz mx => lz = 1#64 ∧ mx = mK) mK :=
          v2Obs_call1_of_has hLvlZ ⟨rfl, rfl⟩
        refine v2Call1_mono (v2Obs_call1_conj hConj hK hLzRun) fun lz mx ⟨hK', hlz, hmx⟩ => ?_
        cases hmx; subst hlz
        have hmK120 : (cell64 (st + 120#64) 0#64 ⋆
            (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
             cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 40#64) lparams ⋆
             cell64 (st + 48#64) nparams ⋆ cell64 (st + 56#64) indType ⋆
             cell64 (st + 64#64) indName ⋆ cell64 (st + 80#64) ctors ⋆
             cell64 (st + 88#64) nctors ⋆ cell64 (st + 112#64) resLvlPtr ⋆
             cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 140#64) bImp ⋆
             cell (t := i32) (st + 144#64) bK ⋆ cell (t := i32) (st + 148#64) bPrj ⋆
             cell (t := i32) (st + 152#64) bEta ⋆ cell (t := i32) (st + 156#64) bLE ⋆
             cell (t := i32) (st + 160#64) isRecCur ⋆ cell64 (st + 216#64) nindices ⋆ F)) mK := by
          dsimp only [Sl] at hmK; unfold v2CfSliceMem at hmK; fperm hmK
        have hInv1' : v2HeapInv H1 (bagAdd (v2BagOfOptPtr 1#64) R) := by
          have hS := v2HeapInv_add_scalar (s := 1#64) hInv1 (Or.inr (by decide))
          have hEq : bagAdd (v2BagOfOptPtr 1#64) R = rcAdd1 R 1#64 := by
            funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]
            rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
            simp only [bagSingle]; split <;> omega
          exact hEq ▸ hS
        exact v2Obs_wr64_step hmK120 hK' fun m' hm' hq =>
          ⟨hq, fun _ => hPack m' ⟨bImp, bK, bPrj, bEta, bLE, isRecCur, 1#64, H1,
            LkHeapLeOn.refl _ H1, hInv1', by decide, Or.inl ⟨hleEq, rfl, rfl⟩,
            hImpB, hKb, hPrjB, hEtaB, hLEb, hKAr, hRecOcc, hImpZ,
            by unfold v2CfSliceMem; fperm hm', hS2, hNoLEK⟩⟩)
  have hAfterProj :
      (bPrj = 0#32 → bEta = 0#32) →
      (bPrj ≠ 0#32 → lkIt.ctors.length = 1 ∧ indices = [] ∧ bImp = 0#32 ∧
        (bEta ≠ 0#32 → isRecCur = 0#32)) →
      v2IndFlagsAfterProj Γc st rt Q1 mT →
      v2IndFlagsAfterProj Γc st rt (fun r m' => Q1 r m' ∧ (r.1 = 0#32 → Ppost m')) mT := by
    intro hPrjF hPrjT hP
    unfold v2IndFlagsAfterProj at hP ⊢
    refine v2Obs_rd32_step (by unfold v2CfSliceMem at hmT; fperm hmT)
      hP fun hP => ?_
    refine v2Obs_if_mono hP
      (fun _ hP => by
        refine v2Obs_rd64_step
          (by unfold v2CfSliceMem at hmT; fperm hmT) hP fun hP => ?_
        have hNzRun : v2Call1 Γc "lk_level_normalizes_to_zero" [i64, i64] i32
            (rt, resLvlPtr, ())
            (fun z m' => (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ Sl) m' ∧
              (z = (if uRes.isAlwaysZero then 1#32 else 0#32) ∨ z = 2#32)) mT :=
          v2Obs_call1_of_has hNZ (v2Obs_twoZoneExt_level_norm_zero hmT hResLvl
            fun res m' hm' hres => ⟨hm', hres⟩)
        refine v2Call1_mono (v2Obs_call1_conj hConj hP hNzRun) fun z m2 ⟨h2, hm2', hz⟩ => ?_
        refine v2Obs_if_mono h2 (fun _ hq => ⟨hq, fun h0 => absurd h0 h15⟩) fun hz2 h2 => ?_
        refine v2Obs_if_mono h2 (fun _ hq => ⟨hq, fun h0 => absurd h0 h13⟩) fun hz0 h2 => ?_
        have hResZ : resLvl.IsZero := by
          rcases hz with rfl | rfl
          · cases hlu : uRes.isAlwaysZero
            · simp [hlu] at hz0
            · exact lkLevel_isAlwaysZero_to_vLevel hResTr hlu
          · exact absurd rfl hz2
        refine v2Obs_rd64_step
          (by dsimp only [Sl] at hm2'; unfold v2CfSliceMem at hm2'; fperm hm2') h2 fun h2 => ?_
        refine v2Obs_if_mono h2 (fun _ hq => ⟨hq, fun h0 => absurd h0 h13⟩) fun hnc1 h2 => ?_
        have hlen1 : lkIt.ctors.length = 1 := by
          have h1 := Classical.not_not.mp hnc1; rw [← hncEq, h1]; rfl
        refine v2Obs_rd64_step
          (by dsimp only [Sl] at hm2'; unfold v2CfSliceMem at hm2'; fperm hm2') h2 fun h2 => ?_
        cases hcs : lkIt.ctors with
        | nil => rw [hcs] at hlen1; cases hlen1
        | cons c0 csRest =>
          have hcsNil : csRest = [] := by
            rw [hcs] at hlen1; exact List.eq_nil_of_length_eq_zero (by simpa using hlen1)
          subst hcsNil
          rw [hcs] at hCtors1
          rcases hCtors1 with ⟨c0P, csTl, hcCs, hC0R, _⟩
          rcases hC0R with ⟨_, c0TyP, hcC0, _, hC0Ty⟩
          have hLh2 := lkTwoZoneExt_to_liveHeapInv hm2' hInv1.1.2.2.2.2.2.1
          have ⟨_, _, _, hGetCs0⟩ :=
            v2_ctor_obj_cell64 (rt := rt) hcCs (k := 0) (by simp) (by simp)
          have ⟨_, _, hC0TyCell, _⟩ :=
            v2_ctor_obj_cell64 (rt := rt) hcC0 (k := 1) (by simp) (by simp)
          have hCsRun : v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (ctors, 0#32, ())
              (fun c m' => c = c0P ∧ m' = m2) m2 :=
            v2Obs_call1_of_has hGet (hGetCs0 (by decide) m2 hLh2 _ _ ⟨rfl, rfl⟩)
          refine v2Call1_mono (v2Obs_call1_conj hConj h2 hCsRun) fun c m4 ⟨h4, hc, hm4⟩ => ?_
          cases hc; cases hm4
          have hTyRun : v2Call1 Γc "lk_ctor_decl_type" [i64] i64 (c0P, ())
              (fun ct m' => ct = c0TyP ∧ m' = m2) m2 :=
            v2Obs_call1_of_has hCtorTy (hC0TyCell m2 hLh2 _ _ ⟨rfl, rfl⟩)
          refine v2Call1_mono (v2Obs_call1_conj hConj h4 hTyRun)
            fun ct m5 ⟨⟨n, hn⟩, hct, hm5⟩ => ?_
          cases hct; cases hm5
          have hNpar2 : ∃ Rnp, (cell64 (st + 48#64) nparams ⋆ Rnp) m2 := by
            dsimp only [Sl] at hm2'; unfold v2CfSliceMem at hm2'; exact ⟨_, by fperm hm2'⟩
          exact ⟨n, v2Obs_isKArityLoop_preserve hConj hIsSc hTag hGet hNpar2
            (fun hq => ⟨hq, fun h0 => absurd h0 h13⟩) n c0TyP 0#64 (by simp)
            (fun har => hAfterK m2 hPrjF hPrjT (fun _ => ⟨hResZ, hlen1⟩)
              (fun _ c hc => by
                rw [hcs, List.mem_singleton] at hc; subst hc; simpa using har) hm2')
            hLh2 hC0Ty hn⟩)
      (fun hk0 hP => hAfterK mT hPrjF hPrjT (fun h => absurd h hk0) (fun h => absurd h hk0)
        hmT hP)
  unfold v2IndFlagsElimTail at hT ⊢
  refine v2Obs_rd32_step (by unfold v2CfSliceMem at hmT; fperm hmT)
    hT fun hT => ?_
  refine v2Obs_if_mono hT
    (fun hprj0 hT => by
      refine v2Obs_rd32_step
        (by unfold v2CfSliceMem at hmT; fperm hmT) hT fun hT => ?_
      refine v2Obs_if_mono hT (fun _ hq => ⟨hq, fun h0 => absurd h0 h13⟩) fun heta0 hT => ?_
      exact hAfterProj (fun _ => Classical.not_not.mp heta0) (fun h => absurd hprj0 h) hT)
    (fun hprjNe hT => by
      refine v2Obs_rd64_step
        (by unfold v2CfSliceMem at hmT; fperm hmT) hT fun hT => ?_
      refine v2Obs_if_mono hT (fun _ hq => ⟨hq, fun h0 => absurd h0 h13⟩) fun hnc1 hT => ?_
      have hlen1 : lkIt.ctors.length = 1 := by
        have h1 := Classical.not_not.mp hnc1; rw [← hncEq, h1]; rfl
      refine v2Obs_rd64_step
        (by unfold v2CfSliceMem at hmT; fperm hmT) hT fun hT => ?_
      refine v2Obs_if_mono hT (fun _ hq => ⟨hq, fun h0 => absurd h0 h13⟩) fun hni0 hT => ?_
      have hidxNil : indices = [] := by
        have h0 := Classical.not_not.mp hni0
        have hlen0 : indices.length = 0 := by rw [← hniEq, h0]; rfl
        exact List.eq_nil_of_length_eq_zero hlen0
      refine v2Obs_rd32_step
        (by unfold v2CfSliceMem at hmT; fperm hmT) hT fun hT => ?_
      refine v2Obs_if_mono hT (fun _ hq => ⟨hq, fun h0 => absurd h0 h13⟩) fun himp0 hT => ?_
      have himpEq : bImp = 0#32 := Classical.not_not.mp himp0
      refine v2Obs_rd32_step
        (by unfold v2CfSliceMem at hmT; fperm hmT) hT fun hT => ?_
      refine v2Obs_if_mono hT
        (fun hetaNe hT => by
          refine v2Obs_rd32_step
            (by unfold v2CfSliceMem at hmT; fperm hmT) hT fun hT => ?_
          refine v2Obs_if_mono hT (fun _ hq => ⟨hq, fun h0 => absurd h0 h13⟩) fun hir0 hT => ?_
          exact hAfterProj (fun h => absurd h hprjNe)
            (fun _ => ⟨hlen1, hidxNil, himpEq, fun _ => Classical.not_not.mp hir0⟩) hT)
        (fun heta0 hT => hAfterProj (fun h => absurd h hprjNe)
          (fun _ => ⟨hlen1, hidxNil, himpEq, fun h => absurd h heta0⟩) hT))

private theorem v2Obs_extSplit_cfFlags_upd {ext : AllocMap}
    {st rt pool envRaw stRaw lh ln ic ngPfx ngIdx nindices lv rl rn
      lparams nparams indType indName origTy ctors nctors el1 el2 : BitVec 64}
    {tmpErr isNz iI1 iI2 iK1 iK2 hP1 hP2 hE1 hE2 hL1 hL2 iR1 iR2 : BitVec 32}
    {par ta : List (BitVec 64)} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {F : Mem 64 → Prop}
    (hSp : v2ExtFramedSplit ext 0#64 stRaw envRaw envData td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
          (v2CtExtraMem st lparams origTy lv rl rn isNz nparams
            (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
             cell64 (st + 120#64) el1 ⋆ cell (t := i32) (st + 140#64) iI1 ⋆
             cell (t := i32) (st + 144#64) iK1 ⋆ cell (t := i32) (st + 148#64) hP1 ⋆
             cell (t := i32) (st + 152#64) hE1 ⋆ cell (t := i32) (st + 156#64) hL1 ⋆
             cell (t := i32) (st + 160#64) iR1 ⋆ F))))) :
    v2ExtFramedSplit ext 0#64 stRaw envRaw envData td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nindices par ta
          (v2CtExtraMem st lparams origTy lv rl rn isNz nparams
            (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
             cell64 (st + 120#64) el2 ⋆ cell (t := i32) (st + 140#64) iI2 ⋆
             cell (t := i32) (st + 144#64) iK2 ⋆ cell (t := i32) (st + 148#64) hP2 ⋆
             cell (t := i32) (st + 152#64) hE2 ⋆ cell (t := i32) (st + 156#64) hL2 ⋆
             cell (t := i32) (st + 160#64) iR2 ⋆ F)))) := by
  let Fbase := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) tmpErr ⋆
    sfLocalCtxMem (st + 168#64) lh ln pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 104#64) ic ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆
    cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
    cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆ cell64 (st + 96#64) lv ⋆
    cell64 (st + 112#64) rl ⋆ cell64 (st + 128#64) rn ⋆ cell (t := i32) (st + 136#64) isNz ⋆
    cell64 (st + 208#64) nparams ⋆ cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 88#64) nctors ⋆ F
  refine v2Obs_extSplit_dom_eq hSp fun q m2 hm2 h1 => ?_
  refine v2Obs_cell64_dom_eq (st + 120#64) el1 el2
    (F := cell (t := i32) (st + 140#64) iI2 ⋆ cell (t := i32) (st + 144#64) iK2 ⋆
      cell (t := i32) (st + 148#64) hP2 ⋆ cell (t := i32) (st + 152#64) hE2 ⋆
      cell (t := i32) (st + 156#64) hL2 ⋆ cell (t := i32) (st + 160#64) iR2 ⋆ Fbase) m2
    (by unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm2; dsimp only [Fbase]; fperm hm2)
    fun mA hmA => ?_
  refine v2Obs_cell_dom_eq (t := i32) (st + 140#64) iI1 iI2
    (F := cell64 (st + 120#64) el1 ⋆ cell (t := i32) (st + 144#64) iK2 ⋆
      cell (t := i32) (st + 148#64) hP2 ⋆ cell (t := i32) (st + 152#64) hE2 ⋆
      cell (t := i32) (st + 156#64) hL2 ⋆ cell (t := i32) (st + 160#64) iR2 ⋆ Fbase) mA
    (by fperm hmA) fun mB hmB => ?_
  refine v2Obs_cell_dom_eq (t := i32) (st + 144#64) iK1 iK2
    (F := cell64 (st + 120#64) el1 ⋆ cell (t := i32) (st + 140#64) iI1 ⋆
      cell (t := i32) (st + 148#64) hP2 ⋆ cell (t := i32) (st + 152#64) hE2 ⋆
      cell (t := i32) (st + 156#64) hL2 ⋆ cell (t := i32) (st + 160#64) iR2 ⋆ Fbase) mB
    (by fperm hmB) fun mC hmC => ?_
  refine v2Obs_cell_dom_eq (t := i32) (st + 148#64) hP1 hP2
    (F := cell64 (st + 120#64) el1 ⋆ cell (t := i32) (st + 140#64) iI1 ⋆
      cell (t := i32) (st + 144#64) iK1 ⋆ cell (t := i32) (st + 152#64) hE2 ⋆
      cell (t := i32) (st + 156#64) hL2 ⋆ cell (t := i32) (st + 160#64) iR2 ⋆ Fbase) mC
    (by fperm hmC) fun mD hmD => ?_
  refine v2Obs_cell_dom_eq (t := i32) (st + 152#64) hE1 hE2
    (F := cell64 (st + 120#64) el1 ⋆ cell (t := i32) (st + 140#64) iI1 ⋆
      cell (t := i32) (st + 144#64) iK1 ⋆ cell (t := i32) (st + 148#64) hP1 ⋆
      cell (t := i32) (st + 156#64) hL2 ⋆ cell (t := i32) (st + 160#64) iR2 ⋆ Fbase) mD
    (by fperm hmD) fun mE hmE => ?_
  refine v2Obs_cell_dom_eq (t := i32) (st + 156#64) hL1 hL2
    (F := cell64 (st + 120#64) el1 ⋆ cell (t := i32) (st + 140#64) iI1 ⋆
      cell (t := i32) (st + 144#64) iK1 ⋆ cell (t := i32) (st + 148#64) hP1 ⋆
      cell (t := i32) (st + 152#64) hE1 ⋆ cell (t := i32) (st + 160#64) iR2 ⋆ Fbase) mE
    (by fperm hmE) fun mG hmG => ?_
  refine v2Obs_cell_dom_eq (t := i32) (st + 160#64) iR1 iR2
    (F := cell64 (st + 120#64) el1 ⋆ cell (t := i32) (st + 140#64) iI1 ⋆
      cell (t := i32) (st + 144#64) iK1 ⋆ cell (t := i32) (st + 148#64) hP1 ⋆
      cell (t := i32) (st + 152#64) hE1 ⋆ cell (t := i32) (st + 156#64) hL1 ⋆ Fbase) mG
    (by fperm hmG) fun mH hmH =>
    h1 mH (by unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; dsimp only [Fbase] at hmH
              fperm hmH)

private theorem v2Obs_checkFlags_pack_st2 {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx ngIdx'
      lh' ln' ic' nindices lv' resLvlPtr rn' : BitVec 64}
    {isNz isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 tmpErr' : BitVec 32}
    {par' ta seen0 added0 idx0 min0 lctxN' : List (BitVec 64)}
    {H1 : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td1 : LkDecodeTcStateData}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr} {resLvl : VLevel}
    {okInd : List Nat → Prop} {pfxNm : LkName} {uRes : LkLevel} {parFids : List LkName}
    {Δpar : VLCtx} {rest : Bag} {F0 : Mem 64 → Prop} {m1 m2 : Mem 64}
    (hLpsNd : lps.Nodup) (hPiSort : v2ObsIsPiSort lkIt.type = true)
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64) (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hParLen : nparams.toNat = params.length)
    (hncEq : nctors.toNat = lkIt.ctors.length) (hncLe : lkIt.ctors.length ≤ 64)
    (hniEq : nindices.toNat = indices.length) (hniLe : nindices.toNat ≤ 16)
    (hparL : par'.length = 16) (htaL : ta.length = 32) (hseenL : seen0.length = 64)
    (haddL : added0.length = 68) (hidxL : idx0.length = 16) (hminL : min0.length = 64)
    (hngLe : ngIdx'.toNat + 5000000 ≤ 0xFFFFFFFF) (hPfLen : parFids.length = nparams.toNat)
    (hΔToV : Δpar.toVCtx = params.reverse)
    (hΔLu : ∀ k (_hk : k < nparams.toNat) (hkf : k < parFids.length),
      Δpar.lookupFVar (parFids[k]'hkf) = some (.bvar (nparams.toNat - 1 - k)))
    (hΔLam : ∀ e ∈ Δpar.entries, match e.2 with | .vlam _ => True | .vlet _ _ => False)
    (hLps1 : LiveLpsIn H1 lparams lps)
    (hIndT : LkInductiveType.Realizes H1 LkPersistMap.empty lkIt indType)
    (hIndNm : LiveNameIn H1 indName lkIt.name) (hOrig1 : LiveExprIn H1 origTy lkIt.type)
    (hCtors1 : LkListRealizes H1 LkPersistMap.empty (LkConstructor.Realizes H1 LkPersistMap.empty)
      lkIt.ctors ctors)
    (hPfx1 : LiveNameIn H1 ngPfx pfxNm) (hRnNe : rn' ≠ 0#64)
    (hRn1 : LiveNameIn H1 rn' (LkName.str lkIt.name "rec".toUTF8.toList))
    (hLvNe : lv' ≠ 0#64) (hLv1 : LiveLevelsIn H1 lv' (lps.map LkLevel.param))
    (hRlNe : resLvlPtr ≠ 0#64) (hResLvl : LiveLevelIn H1 resLvlPtr uRes)
    (hReach6 : let Rk := rcSupp (bagAdd (v2BagOfOptPtr lh')
        (bagAdd (v2CtOwnedBag par' nparams rn' resLvlPtr ic' lv' ngPfx) rest))
      HeapReach H1 Rk lparams ∧ HeapReach H1 Rk indType ∧ HeapReach H1 Rk indName ∧
      HeapReach H1 Rk origTy ∧ HeapReach H1 Rk ctors ∧ HeapReach H1 Rk resLvlPtr)
    (hResTr : lkLevelToVLevel lps uRes = some resLvl) (hIcNe : ic' ≠ 0#64)
    (hIc1 : LiveExprIn H1 ic' (.const lkIt.name (lps.map LkLevel.param)))
    (hParFvars : ∀ k (_hk : k < nparams.toNat) (hkl : k < par'.length) (hkf : k < parFids.length),
      LiveExprIn H1 (par'[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
      v2FvarInLctx H1 lctxN' (parFids[k]'hkf))
    (hParLctx1 : V2IndObsParLctxOk env lkenv lps params H1 lctxN' par')
    (hFrL1 : v2ObsLctxFreshAt pfxNm ngIdx' H1 lctxN') (hNdL1 : v2ObsLctxNoDup H1 lctxN')
    (hNzImp : isNz ≠ 0#32 → resLvl.IsNotZero)
    (hIndTr : TrExprS env lkenv lps .empty lkIt.type
      (VExpr.foralls (params ++ indices) (.sort resLvl)))
    (hPre1 : v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' H1 ext envData td1 lctxN'
      (bagAdd (v2CtOwnedBag par' nparams rn' resLvlPtr ic' lv' ngPfx) rest)
      (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
        (v2CtExtraMem st lparams origTy lv' resLvlPtr rn' isNz nparams
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
           cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
           cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
           cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
           cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F0))) m1)
    (hAl1 : V2IndObsEnvTableAligned m1 envData lkenv)
    (hHook : V2IndObsHookGuard env lkenv lps nparams.toNat lkIt)
    (hWPost : v2ObsStage2WalkPost st rt pool lparams nparams indType indName ctors nctors
      resLvlPtr nindices isNz H1 ext
      (bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh')
        (bagAdd (v2CtOwnedBag par' nparams rn' resLvlPtr ic' lv' ngPfx) rest))))
      lps lkIt indices resLvl
      (td1.mem (H1, ext) stRaw rt pool envRaw ⋆ envData.mem (H1, ext) envRaw ⋆
        cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) tmpErr' ⋆
        sfLocalCtxMem (st + 168#64) lh' ln' pool ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        cell64 (st + 104#64) ic' ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆
        array64 (st + 272#64) par' ⋆ array64 (st + 2096#64) ta ⋆
        cell64 (st + 72#64) origTy ⋆ cell64 (st + 96#64) lv' ⋆
        cell64 (st + 128#64) rn' ⋆ cell64 (st + 208#64) nparams ⋆
        v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F0) m2) :
    ∃ isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB,
      v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
        isNotZeroB ∧
      (lkIt.hasLargeElim = false → lkIt.isK = false) ∧
      V2IndObsSt2 env lkenv rt pool st lps lkIt params indices resLvl okInd
        isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m2 := by
  obtain ⟨hLpsR1, hIndTR, hIndNmR, hOrigR1, hCtorsR1, hResLvlR⟩ := hReach6
  obtain ⟨hrt1, hCtx1, hLctx1, hEnv1, hTc1, hAr1, hNg1, hLctxC1, hInv1, hSp1, _, hm1⟩ := hPre1
  let F36 := v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F0
  let R := bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh')
    (bagAdd (v2CtOwnedBag par' nparams rn' resLvlPtr ic' lv' ngPfx) rest)))
  have hRkeepSub : ∀ q, rcSupp (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2CtOwnedBag par' nparams rn' resLvlPtr ic' lv' ngPfx) rest)) q →
      rcSupp R q := fun q hq => by simp only [R, rcSupp, bagAdd] at hq ⊢; omega
  rcases hWPost with ⟨isImp', isK', hasPrj', hasEta', hasLE', isRec', el', H2, hLe2, hInv2, hElNe,
    hElSplit, hImpB, hKb, hPrjB, hEtaB, hLEb, hKAr, hRecOcc, hImpZ, hm2, hS2Ok, hNoLEK⟩
  have hInv2' : v2HeapInv H2 (bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr el')
        (bagAdd (v2CtOwnedBag par' nparams rn' resLvlPtr ic' lv' ngPfx) rest))))) := by
    have hEq : bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh')
        (bagAdd (v2BagOfOptPtr el')
          (bagAdd (v2CtOwnedBag par' nparams rn' resLvlPtr ic' lv' ngPfx) rest)))) =
        bagAdd (v2BagOfOptPtr el') R := by funext q; simp only [R, bagAdd]; omega
    exact hEq ▸ hInv2
  have hEqCf2 := @v2Obs_tcPre_to_cfSlice_eq st rt pool envRaw stRaw lh' ln' ic' ngPfx ngIdx'
    nindices lv' resLvlPtr rn' lparams nparams indType indName origTy ctors nctors el'
    tmpErr' isNz isImp' isK' hasPrj' hasEta' hasLE' isRec' par' ta H1 ext envData td1 F36
  have hm2Tc := hEqCf2.symm ▸ hm2
  have hSp2 := v2Obs_extSplit_cfFlags_upd (el2 := el') (iI2 := isImp') (iK2 := isK')
    (hP2 := hasPrj') (hE2 := hasEta') (hL2 := hasLE') (iR2 := isRec') hSp1
  have hPre2 : v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' H2 ext envData td1 lctxN'
      (bagAdd (v2BagOfOptPtr el')
        (bagAdd (v2CtOwnedBag par' nparams rn' resLvlPtr ic' lv' ngPfx) rest))
      (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta
        (v2CtExtraMem st lparams origTy lv' resLvlPtr rn' isNz nparams
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 120#64) el' ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
           cell (t := i32) (st + 144#64) isK' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
           cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
           cell (t := i32) (st + 160#64) isRec' ⋆ F36))) m2 := by
    have hLeEnv : LkHeapLeOn (HeapReach H1 (rcSupp envData.bag)) H1 H2 :=
      hLe2.anti fun _ hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
    have hLeTd : LkHeapLeOn (HeapReach H1 (rcSupp td1.bag)) H1 H2 :=
      hLe2.anti fun _ hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
    have hEnv2 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv1
      (lkDecodePreservesOn_of_heapLeOn hLeEnv fun _ _ _ h => h) hInv2'.1.1
    have hTc2 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc1
      (lkDecodePreservesOn_of_heapLeOn hLeTd fun _ _ _ h => h)
    have hAr2 := v2_pos_envRecArityOk_mono (R := bagEmpty) hEnv1 hAr1 hInv2'.1.1
      (hLeEnv.anti fun _ hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega) hp)
    have hLctxC2 : LiveLctxChainMemSafe H2 lctxN' lh' := by
      cases hLctxC1 with
      | nil => exact .nil
      | cons hnin hc hEnt hRest =>
        exact liveLctxChainMemSafe_mono_on hLe2 (heapClosed_reach H1 _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
          simp only [bagSingle, ↓reduceIte]; omega)) (.cons hnin hc hEnt hRest)
    have hm2' := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H1) (HB := H2))
      (by have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H1) (HB := H2))
            (by unfold v2IndTcSliceMem at hm2Tc; fperm hm2Tc)
          fperm h1)
    exact ⟨hrt1, hCtx1, hLctx1, hEnv2, hTc2, hAr2, hNg1, hLctxC2, hInv2', hSp2,
      fun q c hq mx hmx => v2ExtFramed_of_split (H := H2) (rt := rt) (pool := pool)
        hSp2 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
      by unfold v2IndTcSliceMem; fperm hm2'⟩
  have hAl2 : V2IndObsEnvTableAligned m2 envData lkenv := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hm2'⟩ := hPre2
    have hSw : ∀ (a b c : Bag), bagAdd a (bagAdd b c) = bagAdd b (bagAdd a c) := fun a b c => by
      funext q; simp only [bagAdd]; omega
    exact v2Obs_envTableAligned_of_leOn hEnv1
      (hLe2.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
      (hSw _ _ _ ▸ hInv1) (hSw _ _ _ ▸ hInv2')
      (by unfold v2IndTcSliceMem at hm1; fperm hm1)
      (by unfold v2IndTcSliceMem at hm2'; fperm hm2') hAl1
  have hLeRk : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2CtOwnedBag par' nparams rn' resLvlPtr ic' lv' ngPfx) rest)))) H1 H2 :=
    hLe2.anti fun p hp => heapReach_mono_roots hRkeepSub hp
  have hRsub : ∀ q, rcSupp (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2CtOwnedBag par' nparams rn' resLvlPtr ic' lv' ngPfx) rest)) q →
      rcSupp (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr el')
        (bagAdd (v2CtOwnedBag par' nparams rn' resLvlPtr ic' lv' ngPfx) rest))) q :=
    fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega
  have hLiftR := fun p hp => heapReach_mono_roots hRsub
    (heapReach_mono_leOn_sub (heapClosed_reach H1 _) hLeRk (fun _ hq => TwoZoneReach.root hq) p hp)
  have hRootOpt : ∀ {p : BitVec 64}, 0 < R p → HeapReach H1 (rcSupp R) p := fun hpos =>
    TwoZoneReach.root (by simp only [rcSupp]; exact hpos)
  have hLh1R : lh' ≠ 1#64 → HeapReach H1 (rcSupp R) lh' := fun hne => by
    cases hLctxC1 with
    | nil => exact absurd rfl hne
    | cons _ hc _ _ =>
      exact hRootOpt (by
        dsimp only [R]; simp only [bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
        simp only [bagSingle, ↓reduceIte]; omega)
  have hParR1 : ∀ k (_hk : k < params.length) (hkl : k < par'.length),
      HeapReach H1 (rcSupp R) (par'[k]'hkl) := fun k hk hkl => by
    have hNe : par'[k]'hkl ≠ 0#64 :=
      (v2Obs_liveExpr_ctor_s1 (hParFvars k (by omega) hkl (by omega)).1).1
    exact hRootOpt (by
      have hpos := v2Obs_bagOfArrPrefix_pos (hParLen ▸ hk) hkl hNe
      dsimp only [R]; unfold v2CtOwnedBag; simp only [bagAdd]; omega)
  have hParFvars2 : ∀ k (_hk : k < nparams.toNat) (hkl : k < par'.length)
      (hkf : k < parFids.length),
      LiveExprIn H2 (par'[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
      v2FvarInLctx H2 lctxN' (parFids[k]'hkf) := fun k hk hkl hkf => by
    obtain ⟨hfv, hmem⟩ := hParFvars k hk hkl hkf
    exact ⟨liveExprIn_mono_on hLe2 (heapClosed_reach H1 _) (hParR1 k (by omega) hkl) hfv,
      v2FvarInLctx_mono hLe2 hLctxC1 hLh1R hmem⟩
  have hBne : ∀ x : BitVec 32, (x ≠ 0#32) ↔ (x != 0#32) = true := fun x => by simp [bne_iff_ne]
  have hBoolEq : ∀ (b : Bool), ((if b then (1#32 : BitVec 32) else 0#32) != 0#32) = b :=
    fun b => by cases b <;> decide
  have hPfxNe : ngPfx ≠ 0#64 := by
    cases pfxNm with
    | anonymous => rw [hPfx1]; decide
    | str _ _ => rcases hPfx1 with ⟨_, _, hc, _, _⟩; exact hc.1
    | num _ _ => rcases hPfx1 with ⟨_, _, hc, _, _⟩; exact hc.1
  have hOwnR : ∀ p, 0 < v2CtOwnedBag par' nparams rn' resLvlPtr ic' lv' ngPfx p →
      HeapReach H1 (rcSupp R) p := fun p hp =>
    hRootOpt (by dsimp only [R]; simp only [bagAdd]; omega)
  have hOptPos : ∀ {p : BitVec 64}, p ≠ 0#64 → 0 < v2BagOfOptPtr p p := fun {p} hne => by
    simp only [v2BagOfOptPtr, ite_eq_right hne, bagSingle, ↓reduceIte]; omega
  refine ⟨isRec' != 0#32, isImp' != 0#32, isK' != 0#32, hasPrj' != 0#32,
    hasEta' != 0#32, hasLE' != 0#32, isNz != 0#32, hS2Ok, hNoLEK,
    hLpsNd, hPiSort, envRaw, stRaw, lparams, nparams, indType, indName, origTy, ctors, nctors,
    ngPfx, ngIdx', lh', ln', ic', nindices, lv', resLvlPtr, rn', el',
    isNz, isImp', isK', hasPrj', hasEta', hasLE', isRec', tmpErr', par', ta,
    seen0, added0, idx0, min0, H2, ext, envData, td1, lctxN', pfxNm, uRes, parFids, Δpar,
    rest, F0, hst192, hst2352, hst2480, hnpLe, hParLen, hncEq, hncLe, hniEq, hniLe, hparL, htaL,
    hseenL, haddL, hidxL, hminL, hngLe, hPfLen, hΔToV, hΔLu, hΔLam,
    liveLpsIn_mono_on hLeRk (heapClosed_reach H1 _) hLpsR1 hLps1, hLiftR lparams hLpsR1,
    v2Obs_indType_realizes_monoOn_s1 hLeRk (heapClosed_reach H1 _) hIndTR hIndT,
    hLiftR indType hIndTR,
    liveNameIn_mono_on hLeRk (heapClosed_reach H1 _) hIndNmR hIndNm, hLiftR indName hIndNmR,
    liveExprIn_mono_on hLeRk (heapClosed_reach H1 _) hOrigR1 hOrig1, hLiftR origTy hOrigR1,
    v2Obs_listRealizes_monoOn_s1 (P := fun H => LkConstructor.Realizes H LkPersistMap.empty)
      hLeRk (heapClosed_reach H1 _)
      (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLeRk (heapClosed_reach H1 _) hq)
      hCtorsR1 hCtors1, hLiftR ctors hCtorsR1,
    liveNameIn_mono_on hLe2 (heapClosed_reach H1 _)
      (hOwnR _ (by unfold v2CtOwnedBag; simp only [bagAdd]; have := hOptPos hPfxNe; omega)) hPfx1,
    hRnNe,
    liveNameIn_mono_on hLe2 (heapClosed_reach H1 _)
      (hOwnR _ (by unfold v2CtOwnedBag; simp only [bagAdd]; have := hOptPos hRnNe; omega)) hRn1,
    hLvNe,
    v2Obs_listRealizes_monoOn_s1 (P := fun H p u => LiveLevelIn H u p)
      hLe2 (heapClosed_reach H1 _)
      (fun _ _ hS hl => liveLevelIn_mono_on hLe2 (heapClosed_reach H1 _) hS hl)
      (hOwnR _ (by unfold v2CtOwnedBag; simp only [bagAdd]; have := hOptPos hLvNe; omega)) hLv1,
    hRlNe, liveLevelIn_mono_on hLeRk (heapClosed_reach H1 _) hResLvlR hResLvl,
    hLiftR resLvlPtr hResLvlR, hResTr, hIcNe,
    liveExprIn_mono_on hLe2 (heapClosed_reach H1 _)
      (hOwnR _ (by unfold v2CtOwnedBag; simp only [bagAdd]; have := hOptPos hIcNe; omega)) hIc1,
    hParFvars2, v2Obs_parLctxOk_mono hLe2 hLctxC1 hLh1R hParR1 hParLctx1,
    v2ObsLctxFreshAt_mono hLe2 hInv2'.1.1 hLctxC1 hLh1R (Nat.le_refl _) hFrL1,
    v2ObsLctxNoDup_mono hLe2 hInv2'.1.1 hLctxC1 hLh1R hNdL1, hElNe,
    hElSplit.imp (fun ⟨h0, h1, h2⟩ => ⟨by simp [h0], h1, h2⟩)
      (fun ⟨hne, h⟩ => ⟨(hBne _).mp hne, h⟩),
    hBne isRec', hBne isImp', hBne isK', hBne hasPrj', hBne hasEta', hBne hasLE', hBne isNz,
    hKb ▸ hBoolEq _, hLEb ▸ hBoolEq _, hImpB ▸ hBoolEq _, hPrjB ▸ hBoolEq _, hEtaB ▸ hBoolEq _,
    fun h => hKAr ((hBne _).mpr h), fun h => hRecOcc (bne_eq_false_iff_eq.mp h),
    fun h => hImpZ ((hBne _).mpr h), fun h => hNzImp ((hBne _).mpr h),
    hIndTr, hPre2, hAl2, hHook⟩

/-- **Stage-2 Compiled CPS Walk (`v2Obs_checkFlags_walk`) — ZERO `hSpecTriv`**:
discharges `v2IndCheckFlagsAndElimSpec` directly from `V2IndObsStage2Callees` + `V2IndObsSt1`
via `v2Obs_checkFlags_spec_triv` and walks every flag guard + `lk_v2_ind_has_occ` +
`lk_level_normalizes_to_zero` + `v2IndIsKArityLoop` + `v2IndFlagsPickElim`, proving ALL 6
conjuncts of `v2Stage2CheckOk`, `lkIt.hasLargeElim = false → lkIt.isK = false`, AND full
Stage-3-ready `V2IndObsSt2`! -/
public theorem v2Obs_checkFlags_walk {Γc : Env} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {okInd : List Nat → Prop}
    {m1 : Mem 64}
    (hCal : V2IndObsStage2Callees Γc)
    (hSt1 : V2IndObsSt1 env lkenv rt pool st lps lkIt params indices resLvl okInd m1) :
    v2IndCheckFlagsAndElimSpec Γc (st, ()) m1
      (fun r m2 => True ∧ (r.1 = 0#32 →
        ∃ isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB,
          v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
            isNotZeroB ∧
          (lkIt.hasLargeElim = false → lkIt.isK = false) ∧
          V2IndObsSt2 env lkenv rt pool st lps lkIt params indices resLvl okInd
            isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m2))
      (fun _ _ _ _ => False) := by
  have hCal' := hCal
  obtain ⟨_, hConj, _, _, hNZ, hImp, hIsK, hPrj, hEta, hLE, hIsSc, hTag, hGet, hCtorTy,
    hHasOcc, _, _, _, _, _, _, _⟩ := hCal'
  have hSpec := v2Obs_checkFlags_spec_triv hCal hSt1
  let Q1 : Post [i32] := fun _ _ => True
  let Ppost (m2 : Mem 64) : Prop :=
    ∃ isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB,
      v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
        isNotZeroB ∧
      (lkIt.hasLargeElim = false → lkIt.isK = false) ∧
      V2IndObsSt2 env lkenv rt pool st lps lkIt params indices resLvl okInd
        isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m2
  obtain ⟨hLpsNd, hPiSort, envRaw, stRaw, lparams, nparams, indType, indName, origTy, ctors, nctors,
    ngPfx, ngIdx', lh', ln', ic', nindices, lv', resLvlPtr, rn',
    isNz, isImp0, isK0, hasPrj0, hasEta0, hasLE0, isRec0, tmpErr', par', ta,
    seen0, added0, idx0, min0, H1, ext, envData, td1, lctxN', pfxNm, uRes, parFids, Δpar,
    rest, F0,
    hst192, hst2352, hst2480, hnpLe, hParLen, hncEq, hncLe, hniEq, hniLe, hparL, htaL,
    hseenL, haddL, hidxL, hminL, hngLe, hPfLen, hΔToV, hΔLu, hΔLam,
    hLps1, hLpsR1, hIndT, hIndTR, hIndNm, hIndNmR, hOrig1, hOrigR1, hCtors1, hCtorsR1,
    hPfx1, hRnNe, hRn1, hLvNe, hLv1, hRlNe, hResLvl, hResLvlR, hResTr, hIcNe, hIc1,
    hParFvars, hParLctx1, hFrL1, hNdL1, hNzImp, hIndTr, hPre1, hAl1, hHook⟩ := hSt1
  have hPre1_ := hPre1
  obtain ⟨hrt1, hCtx1, hLctx1, hEnv1, hTc1, hAr1, hNg1, hLctxC1, hInv1, hSp1, hFr1, hm1⟩ := hPre1_
  let F36 := v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F0
  have hEqCf := @v2Obs_tcPre_to_cfSlice_eq st rt pool envRaw stRaw lh' ln' ic' ngPfx ngIdx'
    nindices lv' resLvlPtr rn' lparams nparams indType indName origTy ctors nctors 0#64
    tmpErr' isNz isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 par' ta H1 ext envData td1 F36
  have hFr1Cf := hEqCf ▸ hFr1
  have hm1Cf := hEqCf ▸ hm1
  let F := td1.mem (H1, ext) stRaw rt pool envRaw ⋆ envData.mem (H1, ext) envRaw ⋆
    cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) tmpErr' ⋆
    sfLocalCtxMem (st + 168#64) lh' ln' pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    cell64 (st + 104#64) ic' ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆
    array64 (st + 272#64) par' ⋆ array64 (st + 2096#64) ta ⋆
    cell64 (st + 72#64) origTy ⋆ cell64 (st + 96#64) lv' ⋆
    cell64 (st + 128#64) rn' ⋆ cell64 (st + 208#64) nparams ⋆ F36
  let R := bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh')
    (bagAdd (v2CtOwnedBag par' nparams rn' resLvlPtr ic' lv' ngPfx) rest)))
  have hRkeepSub : ∀ q, rcSupp (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2CtOwnedBag par' nparams rn' resLvlPtr ic' lv' ngPfx) rest)) q →
      rcSupp R q := fun q hq => by simp only [R, rcSupp, bagAdd] at hq ⊢; omega
  have hLpsR1' := heapReach_mono_roots hRkeepSub hLpsR1
  have hIndNmR1' := heapReach_mono_roots hRkeepSub hIndNmR
  have hCtorsR1' := heapReach_mono_roots hRkeepSub hCtorsR1
  have hPack : ∀ m2, v2ObsStage2WalkPost st rt pool lparams nparams indType indName ctors nctors
      resLvlPtr nindices isNz H1 ext R lps lkIt indices resLvl F m2 → Ppost m2 :=
    fun _ hW => v2Obs_checkFlags_pack_st2 hLpsNd hPiSort hst192 hst2352 hst2480 hnpLe hParLen
      hncEq hncLe hniEq hniLe hparL htaL hseenL haddL hidxL hminL hngLe hPfLen hΔToV hΔLu hΔLam
      hLps1 hIndT hIndNm hOrig1 hCtors1 hPfx1 hRnNe hRn1 hLvNe hLv1 hRlNe hResLvl
      ⟨hLpsR1, hIndTR, hIndNmR, hOrigR1, hCtorsR1, hResLvlR⟩
      hResTr hIcNe hIc1 hParFvars hParLctx1 hFrL1 hNdL1 hNzImp hIndTr hPre1 hAl1 hHook hW
  have h13 : (13#32 : BitVec 32) ≠ 0#32 := by decide
  have h15 : (15#32 : BitVec 32) ≠ 0#32 := by decide
  rcases hIndT with ⟨inmP, otyP, ctP, hcInd, _, _, _⟩
  let bImp : BitVec 32 := if lkIt.isImpredicative then 1#32 else 0#32
  let bK : BitVec 32 := if lkIt.isK then 1#32 else 0#32
  let bPrj : BitVec 32 := if lkIt.hasProjections then 1#32 else 0#32
  let bEta : BitVec 32 := if lkIt.hasEta then 1#32 else 0#32
  let bLE : BitVec 32 := if lkIt.hasLargeElim then 1#32 else 0#32
  have hFl : ∀ {k : Nat} (hk : k < 5) (b : Bool) (mx : Mem 64) (Fm : Mem 64 → Prop),
      ([if lkIt.isImpredicative then (1 : UInt8) else 0, if lkIt.isK then 1 else 0,
        if lkIt.hasProjections then 1 else 0, if lkIt.hasEta then 1 else 0,
        if lkIt.hasLargeElim then 1 else 0][k]'(by simp; omega) = if b then 1 else 0) →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ Fm) mx →
      lkScalarU8GetSpec (24 + k) (indType, ()) mx
        (fun r m' => r.1 = (if b then 1#32 else 0#32) ∧ m' = mx) (fun _ _ _ _ => False) := by
    intro k hk b mx Fm hbk hmx
    have hLh := lkTwoZoneExt_to_liveHeapInv hmx hInv1.1.2.2.2.2.2.1
    have hs := v2_ctor_scalar_u8 (rt := rt) hcInd (k := k) (by simp; omega) (by simp) mx hLh
      (fun r m' => r.1 = (if b then 1#32 else 0#32) ∧ m' = mx) (fun _ _ _ _ => False)
    simp only [List.length_cons, List.length_nil] at hs
    apply hs; rw [hbk]; cases b <;> exact ⟨by decide, trivial⟩
  let SlOf := fun iI iK iP iE iL iR =>
    v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
      resLvlPtr 0#64 isNz iI iK iP iE iL iR nindices F
  have hLoad1 : ∀ (off : BitVec 64) (k : Nat) (hk : k < 5) (b : Bool) (fn : Sym)
      (old0 : BitVec 32) (Fm : Mem 64 → Prop) (mx : Mem 64) (k1 k2 : Mem 64 → Prop),
      Γc.Has fn (lkScalarU8GetSpec (24 + k)) →
      ([if lkIt.isImpredicative then (1 : UInt8) else 0, if lkIt.isK then 1 else 0,
        if lkIt.hasProjections then 1 else 0, if lkIt.hasEta then 1 else 0,
        if lkIt.hasLargeElim then 1 else 0][k]'(by simp; omega) = if b then 1 else 0) →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        cell64 (st + 56#64) indType ⋆ cell (t := i32) (st + off) old0 ⋆ Fm) mx →
      v2IndLoadFlag Γc st off fn k1 mx →
      (∀ m', (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        cell64 (st + 56#64) indType ⋆ cell (t := i32) (st + off) (if b then 1#32 else 0#32) ⋆
        Fm) m' → k1 m' → k2 m') →
      v2IndLoadFlag Γc st off fn k2 mx := by
    intro off k hk b fn old0 Fm mx k1 k2 hFn hbk hmx hl himp
    unfold v2IndLoadFlag at hl ⊢
    refine v2Obs_rd64_step (by fperm hmx) hl fun h1 => ?_
    have hRun : v2Call1 Γc fn [i64] i32 (indType, ())
        (fun fv m' => fv = (if b then 1#32 else 0#32) ∧ m' = mx) mx :=
      v2Obs_call1_of_has hFn (hFl hk b mx _ hbk (by fperm hmx))
    refine v2Call1_mono (v2Obs_call1_conj hConj h1 hRun) fun fv m' ⟨h2, hfv, hm'⟩ => ?_
    cases hm'; subst hfv
    have hIte : (if (if b then (1#32 : BitVec 32) else 0#32) ≠ 0#32 then (1#32 : BitVec 32)
        else 0#32) = (if b then 1#32 else 0#32) := by cases b <;> decide
    rw [hIte] at h2 ⊢
    exact v2Obs_wr32_step (by fperm hmx) h2 fun m'' hm'' hk1 => himp m'' (by fperm hm'') hk1
  -- Step 0: Read `st->rt`, load all 5 flags into `st + 140..156`
  unfold v2IndCheckFlagsAndElimSpec at hSpec ⊢; dsimp only at hSpec ⊢
  refine v2Obs_rd64_step (by unfold v2CfSliceMem at hm1Cf; fperm hm1Cf) hSpec fun h1 => ?_
  refine hLoad1 140#64 0 (by decide) lkIt.isImpredicative "lk_indtype_is_impredicative" isImp0 _
    m1 _ _ hImp rfl (by unfold v2CfSliceMem at hm1Cf; fperm hm1Cf) h1 fun m_a hm_a h2 => ?_
  refine hLoad1 144#64 1 (by decide) lkIt.isK "lk_indtype_is_k" isK0 _
    m_a _ _ hIsK rfl (by fperm hm_a) h2 fun m_b hm_b h3 => ?_
  refine hLoad1 148#64 2 (by decide) lkIt.hasProjections "lk_indtype_has_projections" hasPrj0 _
    m_b _ _ hPrj rfl (by fperm hm_b) h3 fun m_c hm_c h4 => ?_
  refine hLoad1 152#64 3 (by decide) lkIt.hasEta "lk_indtype_has_eta" hasEta0 _
    m_c _ _ hEta rfl (by fperm hm_c) h4 fun m_d hm_d h5 => ?_
  refine hLoad1 156#64 4 (by decide) lkIt.hasLargeElim "lk_indtype_has_large_elim" hasLE0 _
    m_d _ _ hLE rfl (by fperm hm_d) h5 fun m_f hm_f h6 => ?_
  have hmFl : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
      SlOf bImp bK bPrj bEta bLE isRec0) m_f := by
    dsimp only [SlOf]; unfold v2CfSliceMem; fperm hm_f
  -- Helper handling `afterImp` (`v2IndIsRecOuterLoop` -> `v2IndFlagsElimTail` -> AfterProj/AfterK)
  have hAfterImp : ∀ (m2 : Mem 64),
      (bImp ≠ 0#32 → resLvl.IsZero) →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ SlOf bImp bK bPrj bEta bLE isRec0) m2 →
      v2Rd64 (st + 80#64) (fun cs0 m3 =>
        ∃ n, v2IndIsRecOuterLoop Γc st rt (v2IndFlagsElimTail Γc st rt Q1) (Q1 (15#32, ()))
          n cs0 m3) m2 →
      v2Rd64 (st + 80#64) (fun cs0 m3 =>
        ∃ n, v2IndIsRecOuterLoop Γc st rt
          (v2IndFlagsElimTail Γc st rt (fun r m' => Q1 r m' ∧ (r.1 = 0#32 → Ppost m')))
          (fun mx => Q1 (15#32, ()) mx ∧ (15#32 = 0#32 → Ppost mx)) n cs0 m3) m2 := by
    intro m2 hImpZ hm2 hRdCs
    have hTail : ∀ (isRecCur : BitVec 32) (mT : Mem 64),
        (isRecCur = 0#32 → ∀ c ∈ lkIt.ctors, ∀ dom, v2Obs_inForallDom c.type dom →
          v2Obs_lkExprHasOcc lkIt.name dom = false) →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ SlOf bImp bK bPrj bEta bLE isRecCur) mT →
        v2IndFlagsElimTail Γc st rt Q1 mT →
        v2IndFlagsElimTail Γc st rt (fun r m' => Q1 r m' ∧ (r.1 = 0#32 → Ppost m')) mT :=
      fun isRecCur mT hRecOcc hmT hT =>
        v2Obs_checkFlags_elimTail_walk hCal hncEq hniEq hLps1 hLpsR1' hCtors1 hResLvl hResTr
          hNzImp hImpZ rfl rfl rfl rfl rfl hRecOcc hInv1 (v2_cf_extFramed_upd hFr1Cf) hmT hPack hT
    -- Walk `v2IndIsRecInnerLoop` tracking `ir' = 0#32 → isRecCur = 0#32 ∧ no occ in `e` domains`!
    have hInner : ∀ (ki : Nat) (tP : BitVec 64) (e : LkExpr) (isRecCur : BitVec 32) (mi : Mem 64)
        (onD1 onD2 : Mem 64 → Prop),
        (∀ ir' mx,
          (ir' = 0#32 → isRecCur = 0#32 ∧ ∀ dom, v2Obs_inForallDom e dom →
            v2Obs_lkExprHasOcc lkIt.name dom = false) →
          (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
            SlOf bImp bK bPrj bEta bLE ir') mx → onD1 mx → onD2 mx) →
        LiveExprIn H1 tP e → HeapReach H1 (rcSupp R) tP →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ SlOf bImp bK bPrj bEta bLE isRecCur) mi →
        v2IndIsRecInnerLoop Γc st rt onD1 (Q1 (15#32, ())) ki tP mi →
        v2IndIsRecInnerLoop Γc st rt onD2
          (fun mx => Q1 (15#32, ()) mx ∧ (15#32 = 0#32 → Ppost mx)) ki tP mi := by
      intro ki; induction ki with
      | zero =>
        intro tP e isRecCur mi onD1 onD2 hD he _ hmi hl
        have hScRun : v2Call1 Γc "lk_is_scalar" [i64] i32 (tP, ())
            (fun sc m' => sc = (if isTaggedScalar tP then 1#32 else 0#32) ∧ m' = mi) mi :=
          v2Obs_call1_of_has hIsSc ⟨rfl, rfl⟩
        refine v2Call1_mono (v2Obs_call1_conj hConj hl hScRun) fun sc m1 ⟨h1, hsc, hm1⟩ => ?_
        cases hm1
        obtain ⟨_, hns, tg, _, _, hc⟩ := v2Obs_liveExpr_ctor_s1 he
        rw [hns] at hsc; simp only [Bool.false_eq_true, ↓reduceIte] at hsc
        refine v2Obs_if_mono h1 (fun hsc1 _ => absurd hsc hsc1) fun _ h1 => ?_
        have hLh := lkTwoZoneExt_to_liveHeapInv hmi hInv1.1.2.2.2.2.2.1
        obtain ⟨hdr, _, htg, _, _, hmh⟩ := liveCtor_sep hLh hc
        have hTagRun : v2Call1 Γc "lk_obj_tag" [i64] i32 (tP, ())
            (fun tv m' => tv = BitVec.setWidth 32 hdr.tag ∧ m' = mi) mi :=
          v2Obs_call1_of_has hTag (by dsimp only [lkObjTagSpec]
                                      rw [ite_eq_right (by rw [hns]; decide)]
                                      exact ⟨hdr, _, by fperm hmh, rfl, rfl⟩)
        refine v2Call1_mono (v2Obs_call1_conj hConj h1 hTagRun) fun tv m2 ⟨⟨ht, hd⟩, htv, hm2⟩ => ?_
        cases hm2
        have hNoDom : ∀ dom, v2Obs_inForallDom e dom → False := by
          cases e with
          | forallE _ _ _ _ =>
            rcases he with ⟨_, _, _, hcF, _, _, _⟩
            rcases hc with ⟨_, _, ⟨o1, ho1, htg1, _, _⟩ | ⟨_, hp, _⟩⟩
            · rcases hcF with ⟨_, _, ⟨o2, ho2, htg2, _, _⟩ | ⟨_, hp2, _⟩⟩
              · rw [ho1] at ho2; cases ho2
                have : tv = 7#32 := by rw [htv]; apply BitVec.eq_of_toNat_eq; simp [htg]; omega
                exact absurd this ht
              · cases hp2
            · cases hp
          | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
            | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => intro _ h; exact h
        exact ⟨ht, hD isRecCur mi (fun h0 => ⟨h0, fun dom hd => False.elim (hNoDom dom hd)⟩)
          hmi hd⟩
      | succ ki ih =>
        intro tP e isRecCur mi onD1 onD2 hD he heR hmi hl
        have hScRun : v2Call1 Γc "lk_is_scalar" [i64] i32 (tP, ())
            (fun sc m' => sc = (if isTaggedScalar tP then 1#32 else 0#32) ∧ m' = mi) mi :=
          v2Obs_call1_of_has hIsSc ⟨rfl, rfl⟩
        refine v2Call1_mono (v2Obs_call1_conj hConj hl hScRun) fun sc m1 ⟨h1, hsc, hm1⟩ => ?_
        cases hm1
        obtain ⟨_, hns, tg, _, _, hc⟩ := v2Obs_liveExpr_ctor_s1 he
        rw [hns] at hsc; simp only [Bool.false_eq_true, ↓reduceIte] at hsc
        refine v2Obs_if_mono h1 (fun hsc1 _ => absurd hsc hsc1) fun _ h1 => ?_
        have hLh := lkTwoZoneExt_to_liveHeapInv hmi hInv1.1.2.2.2.2.2.1
        obtain ⟨hdr, _, htg, _, _, hmh⟩ := liveCtor_sep hLh hc
        have hTagRun : v2Call1 Γc "lk_obj_tag" [i64] i32 (tP, ())
            (fun tv m' => tv = BitVec.setWidth 32 hdr.tag ∧ m' = mi) mi :=
          v2Obs_call1_of_has hTag (by dsimp only [lkObjTagSpec]
                                      rw [ite_eq_right (by rw [hns]; decide)]
                                      exact ⟨hdr, _, by fperm hmh, rfl, rfl⟩)
        refine v2Call1_mono (v2Obs_call1_conj hConj h1 hTagRun) fun tv m2 ⟨h2, htv, hm2⟩ => ?_
        cases hm2
        refine v2Obs_if_mono h2 (fun ht hd => by
          have hNoDom : ∀ dom, v2Obs_inForallDom e dom → False := by
            cases e with
            | forallE _ _ _ _ =>
              rcases he with ⟨_, _, _, hcF, _, _, _⟩
              rcases hc with ⟨_, _, ⟨o1, ho1, htg1, _, _⟩ | ⟨_, hp, _⟩⟩
              · rcases hcF with ⟨_, _, ⟨o2, ho2, htg2, _, _⟩ | ⟨_, hp2, _⟩⟩
                · rw [ho1] at ho2; cases ho2
                  have : tv = 7#32 := by rw [htv]; apply BitVec.eq_of_toNat_eq; simp [htg]; omega
                  exact absurd this ht
                · cases hp2
              · cases hp
            | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
              | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => intro _ h; exact h
          exact hD isRecCur mi (fun h0 => ⟨h0, fun dom hd => False.elim (hNoDom dom hd)⟩) hmi hd)
          fun htv7 h2 => ?_
        have htg7 : tg = 7 := by
          have h7 := Classical.not_not.mp htv7; rw [h7] at htv
          have := congrArg BitVec.toNat htv; simp [htg] at this; omega
        subst htg7
        obtain ⟨_, domE, bdE, _, rfl⟩ := v2Obs_liveExprIn_tag7_s1 he hc
        rcases he with ⟨nmP, domP, bdP, hcF, _, hDom, hBd⟩
        have ⟨eDom, _, _, hGet1⟩ := v2_ctor_obj_cell64 (rt := rt) hcF (k := 1) (by simp) (by simp)
        have ⟨eBd, _, _, hGet2⟩ := v2_ctor_obj_cell64 (rt := rt) hcF (k := 2) (by simp) (by simp)
        refine v2Obs_rd64_step
          (by dsimp only [SlOf] at hmi; unfold v2CfSliceMem at hmi; fperm hmi) h2 fun h2 => ?_
        refine v2Obs_rd64_step
          (by dsimp only [SlOf] at hmi; unfold v2CfSliceMem at hmi; fperm hmi) h2 fun h2 => ?_
        have hDomRun : v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (tP, 1#32, ())
            (fun d m' => d = domP ∧ m' = mi) mi :=
          v2Obs_call1_of_has hGet (hGet1 (by decide) mi hLh _ _ ⟨rfl, rfl⟩)
        refine v2Call1_mono (v2Obs_call1_conj hConj h2 hDomRun) fun d m3 ⟨h3, hd, hm3⟩ => ?_
        cases hd; cases hm3
        have hHoRun : v2Call1 Γc "lk_v2_ind_has_occ" [i64, i64, i64, i64] i32
            (rt, pool, indName, domP, ())
            (fun ho m4 => (ho = 0#32 → v2Obs_lkExprHasOcc lkIt.name domE = false) ∧
              (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
                SlOf bImp bK bPrj bEta bLE isRecCur) m4) mi :=
          v2Obs_call1_of_has hHasOcc.2 ⟨H1, ext, R, lkIt.name, domE,
            SlOf bImp bK bPrj bEta bLE isRecCur,
            hInv1, v2_cf_extFramed_upd hFr1Cf, hIndNm, hIndNmR1', hDom,
            TwoZoneReach.step heR eDom, hmi, fun ho m4 _ hocc hm4 => ⟨hocc, hm4⟩⟩
        refine v2Call1_mono (v2Obs_call1_conj hConj h3 hHoRun) fun ho m4 ⟨h4, hocc, hm4⟩ => ?_
        refine v2Obs_if_mono h4 (fun _ hq => ⟨hq, fun h0 => absurd h0 h15⟩) fun _ h4 => ?_
        refine v2Obs_if_mono h4
          (fun _ h4 => by
            have hm4_w : (cell (t := i32) (st + 160#64) isRecCur ⋆
                (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ cell64 st rt ⋆
                 cell64 (st + 8#64) pool ⋆ cell64 (st + 40#64) lparams ⋆
                 cell64 (st + 48#64) nparams ⋆ cell64 (st + 56#64) indType ⋆
                 cell64 (st + 64#64) indName ⋆ cell64 (st + 80#64) ctors ⋆
                 cell64 (st + 88#64) nctors ⋆ cell64 (st + 112#64) resLvlPtr ⋆
                 cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 136#64) isNz ⋆
                 cell (t := i32) (st + 140#64) bImp ⋆ cell (t := i32) (st + 144#64) bK ⋆
                 cell (t := i32) (st + 148#64) bPrj ⋆ cell (t := i32) (st + 152#64) bEta ⋆
                 cell (t := i32) (st + 156#64) bLE ⋆ cell64 (st + 216#64) nindices ⋆ F)) m4 := by
              dsimp only [SlOf] at hm4; unfold v2CfSliceMem at hm4; fperm hm4
            exact v2Obs_wr32_step hm4_w h4 fun m5 hm5 hd =>
              hD 1#32 m5 (fun h0 => absurd h0 (by decide))
                (by dsimp only [SlOf]; unfold v2CfSliceMem; fperm hm5) hd)
          (fun hho0 h4 => by
            have hDomNoOcc : v2Obs_lkExprHasOcc lkIt.name domE = false :=
              hocc (Classical.not_not.mp hho0)
            have hLh4 := lkTwoZoneExt_to_liveHeapInv hm4 hInv1.1.2.2.2.2.2.1
            have hBdRun : v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (tP, 2#32, ())
                (fun b m' => b = bdP ∧ m' = m4) m4 :=
              v2Obs_call1_of_has hGet (hGet2 (by decide) m4 hLh4 _ _ ⟨rfl, rfl⟩)
            refine v2Call1_mono (v2Obs_call1_conj hConj h4 hBdRun) fun b m5 ⟨h5, hb, hm5⟩ => ?_
            cases hb; cases hm5
            exact ih bdP bdE isRecCur m4 onD1 onD2
              (fun ir' mx hBdOcc => hD ir' mx fun hir0 =>
                let ⟨hirCur0, hBdF⟩ := hBdOcc hir0
                ⟨hirCur0, fun dom hdom => by
                  rcases hdom with rfl | hbd
                  · exact hDomNoOcc
                  · exact hBdF dom hbd⟩)
              hBd (TwoZoneReach.step heR eBd) hm4 h5)
    have hOuter : ∀ (ko : Nat) (csP : BitVec 64) (done csL : List LkConstructor)
        (isRecCur : BitVec 32) (mo : Mem 64),
        done ++ csL = lkIt.ctors →
        (isRecCur = 0#32 → ∀ c ∈ done, ∀ dom, v2Obs_inForallDom c.type dom →
          v2Obs_lkExprHasOcc lkIt.name dom = false) →
        LkListRealizes H1 LkPersistMap.empty (LkConstructor.Realizes H1 LkPersistMap.empty)
          csL csP →
        HeapReach H1 (rcSupp R) csP →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ SlOf bImp bK bPrj bEta bLE isRecCur) mo →
        v2IndIsRecOuterLoop Γc st rt (v2IndFlagsElimTail Γc st rt Q1) (Q1 (15#32, ())) ko csP mo →
        v2IndIsRecOuterLoop Γc st rt
          (v2IndFlagsElimTail Γc st rt (fun r m' => Q1 r m' ∧ (r.1 = 0#32 → Ppost m')))
          (fun mx => Q1 (15#32, ()) mx ∧ (15#32 = 0#32 → Ppost mx)) ko csP mo := by
      intro ko; induction ko with
      | zero =>
        intro csP done csL isRecCur mo hSplit hPrev hCs _ hmo hl
        have hScRun : v2Call1 Γc "lk_is_scalar" [i64] i32 (csP, ())
            (fun sc m' => sc = (if isTaggedScalar csP then 1#32 else 0#32) ∧ m' = mo) mo :=
          v2Obs_call1_of_has hIsSc ⟨rfl, rfl⟩
        refine v2Call1_mono (v2Obs_call1_conj hConj hl hScRun)
          fun sc m1 ⟨⟨hsc, hd⟩, hscEq, hm1⟩ => ?_
        cases hm1
        have hCsNil : csL = [] := by
          cases csL with
          | nil => rfl
          | cons _ _ =>
            rcases hCs with ⟨_, _, hcCs, _, _⟩
            rw [hcCs.2.1] at hscEq; simp only [Bool.false_eq_true, ↓reduceIte] at hscEq
            exact absurd hscEq hsc
        subst hCsNil; rw [List.append_nil] at hSplit; subst hSplit
        exact ⟨hsc, hTail isRecCur mo hPrev hmo hd⟩
      | succ ko ih =>
        intro csP done csL isRecCur mo hSplit hPrev hCs hCsR hmo hl
        have hScRun : v2Call1 Γc "lk_is_scalar" [i64] i32 (csP, ())
            (fun sc m' => sc = (if isTaggedScalar csP then 1#32 else 0#32) ∧ m' = mo) mo :=
          v2Obs_call1_of_has hIsSc ⟨rfl, rfl⟩
        refine v2Call1_mono (v2Obs_call1_conj hConj hl hScRun) fun sc m1 ⟨h1, hsc, hm1⟩ => ?_
        cases hm1
        refine v2Obs_if_mono h1
          (fun hscNe hd => by
            have hCsNil : csL = [] := by
              cases csL with
              | nil => rfl
              | cons _ _ =>
                rcases hCs with ⟨_, _, hcCs, _, _⟩
                rw [hcCs.2.1] at hsc; simp only [Bool.false_eq_true, ↓reduceIte] at hsc
                exact absurd hsc hscNe
            subst hCsNil; rw [List.append_nil] at hSplit; subst hSplit
            exact hTail isRecCur mo hPrev hmo hd)
          fun hsc0 h1 => ?_
        cases csL with
        | nil =>
          subst hCs; simp only [show isTaggedScalar 1#64 = true by decide, ↓reduceIte] at hsc
          exact False.elim (hsc0 (hsc ▸ by decide))
        | cons c0 csTl =>
          rcases hCs with ⟨c0P, tlP, hcCs, hC0, hTl⟩
          rcases hC0 with ⟨_, t0P, hcC0, _, hT0⟩
          have hLh := lkTwoZoneExt_to_liveHeapInv hmo hInv1.1.2.2.2.2.2.1
          have ⟨eC0, _, _, hGet0⟩ := v2_ctor_obj_cell64 (rt := rt) hcCs (k := 0) (by simp) (by simp)
          have ⟨eTl, _, _, hGet1⟩ := v2_ctor_obj_cell64 (rt := rt) hcCs (k := 1) (by simp) (by simp)
          have ⟨eT0, _, hTyCell, _⟩ :=
            v2_ctor_obj_cell64 (rt := rt) hcC0 (k := 1) (by simp) (by simp)
          have hC0Run : v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (csP, 0#32, ())
              (fun c m' => c = c0P ∧ m' = mo) mo :=
            v2Obs_call1_of_has hGet (hGet0 (by decide) mo hLh _ _ ⟨rfl, rfl⟩)
          refine v2Call1_mono (v2Obs_call1_conj hConj h1 hC0Run) fun c m2 ⟨h2, hc, hm2⟩ => ?_
          cases hc; cases hm2
          have hT0Run : v2Call1 Γc "lk_ctor_decl_type" [i64] i64 (c0P, ())
              (fun t m' => t = t0P ∧ m' = mo) mo :=
            v2Obs_call1_of_has hCtorTy (hTyCell mo hLh _ _ ⟨rfl, rfl⟩)
          refine v2Call1_mono (v2Obs_call1_conj hConj h2 hT0Run) fun t m3 ⟨⟨ki, hki⟩, ht, hm3⟩ => ?_
          cases ht; cases hm3
          refine ⟨ki, hInner ki t0P c0.type isRecCur mo _ _ (fun ir' m4 hC0Occ hm4 h4 => ?_)
            hT0 (TwoZoneReach.step (TwoZoneReach.step hCsR eC0) eT0) hmo hki⟩
          refine v2Obs_rd32_step
            (by dsimp only [SlOf] at hm4; unfold v2CfSliceMem at hm4; fperm hm4) h4 fun h4 => ?_
          refine v2Obs_if_mono h4
            (fun hirNe hd => hTail ir' m4 (fun hir0 => absurd hir0 hirNe) hm4 hd)
            fun hir0 h4 => ?_
          have hLh4 := lkTwoZoneExt_to_liveHeapInv hm4 hInv1.1.2.2.2.2.2.1
          have hTlRun : v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (csP, 1#32, ())
              (fun tl m' => tl = tlP ∧ m' = m4) m4 :=
            v2Obs_call1_of_has hGet (hGet1 (by decide) m4 hLh4 _ _ ⟨rfl, rfl⟩)
          refine v2Call1_mono (v2Obs_call1_conj hConj h4 hTlRun) fun tl m6 ⟨h6, htl, hm6⟩ => ?_
          cases htl; cases hm6
          exact ih tlP (done ++ [c0]) csTl ir' m4 (by simp [hSplit])
            (fun hir0' c hc => by
              obtain ⟨hirCur0, hC0F⟩ := hC0Occ hir0'
              rcases List.mem_append.mp hc with hd | hc0
              · exact hPrev hirCur0 c hd
              · rw [List.mem_singleton] at hc0; subst hc0; exact hC0F)
            hTl (TwoZoneReach.step hCsR eTl) hm4 h6
    refine v2Obs_rd64_step
      (by dsimp only [SlOf] at hm2; unfold v2CfSliceMem at hm2; fperm hm2) hRdCs fun ⟨n, hn⟩ =>
      ⟨n, hOuter n ctors [] lkIt.ctors isRec0 m2 rfl (fun _ _ hc => nomatch hc)
        hCtors1 hCtorsR1' hm2 hn⟩
  -- Step 1: `if st->is_impred != 0 { lk_level_normalizes_to_zero(...) }` -> `afterImp`
  refine v2Obs_rd32_step (by dsimp only [SlOf] at hmFl; unfold v2CfSliceMem at hmFl; fperm hmFl)
    h6 fun h7 => ?_
  refine v2Obs_if_mono h7
    (fun himpNe h7 => by
      refine v2Obs_rd64_step (by dsimp only [SlOf] at hmFl; unfold v2CfSliceMem at hmFl; fperm hmFl)
        h7 fun h7 => ?_
      have hNzRun : v2Call1 Γc "lk_level_normalizes_to_zero" [i64, i64] i32 (rt, resLvlPtr, ())
          (fun z m3 => (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
              SlOf bImp bK bPrj bEta bLE isRec0) m3 ∧
            (z = (if uRes.isAlwaysZero then 1#32 else 0#32) ∨ z = 2#32)) m_f :=
        v2Obs_call1_of_has hNZ (v2Obs_twoZoneExt_level_norm_zero hmFl hResLvl
          fun res m' hm' hres => ⟨hm', hres⟩)
      refine v2Call1_mono (v2Obs_call1_conj hConj h7 hNzRun) fun z m3 ⟨h8, hm3, hz⟩ => ?_
      refine v2Obs_if_mono h8 (fun _ hq => ⟨hq, fun h0 => absurd h0 h15⟩) fun hz2 h8 => ?_
      refine v2Obs_if_mono h8 (fun _ hq => ⟨hq, fun h0 => absurd h0 h13⟩) fun hz0 h8 => ?_
      have hResZ : resLvl.IsZero := by
        rcases hz with rfl | rfl
        · cases hlu : uRes.isAlwaysZero
          · simp [hlu] at hz0
          · exact lkLevel_isAlwaysZero_to_vLevel hResTr hlu
        · exact absurd rfl hz2
      exact hAfterImp m3 (fun _ => hResZ) hm3 h8)
    (fun himp0 h7 => hAfterImp m_f (fun h => absurd h himp0) hmFl h7)

public section

/-- **Stage-2 Compiled Observation Extraction with MR 171 Guard**:
combines arbitrary caller `Q1` with `v2Obs_checkFlags_walk` via `v2ObsEnvConj Γc`, producing
`v2Stage2CheckOk`, `lkIt.hasLargeElim = false → lkIt.isK = false`, AND full Stage-3-ready
`V2IndObsSt2` (matching `V2IndObsFullSt2` 1-to-1)! -/
theorem v2Obs_stage2_check_flags_and_elim_mr171 {Γc : Env} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {okInd : List Nat → Prop}
    {m1 : Mem 64} {Q1 : Post [i32]}
    (hCal : V2IndObsStage2Callees Γc)
    (hSt1 : V2IndObsSt1 env lkenv rt pool st lps lkIt params indices resLvl okInd m1)
    (hQ1 : Γc "lk_v2_ind_check_flags_and_elim" [i64] [i32] (st, ()) m1 Q1 (fun _ _ _ _ => False)) :
    Γc "lk_v2_ind_check_flags_and_elim" [i64] [i32] (st, ()) m1
      (fun r m2 => Q1 r m2 ∧ (r.1 = 0#32 →
        ∃ isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB,
          v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
            isNotZeroB ∧
          (lkIt.hasLargeElim = false → lkIt.isK = false) ∧
          V2IndObsSt2 env lkenv rt pool st lps lkIt params indices resLvl okInd
            isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m2))
      (fun _ _ _ _ => False) := by
  have hCal' := hCal
  obtain ⟨hMono, hConj, _, hSpecHas, _⟩ := hCal'
  have hSem := hMono _ _ _ _ _ _ _ _ (fun _ _ h => h.2)
    (hSpecHas (st, ()) m1 _ _ (v2Obs_checkFlags_walk hCal hSt1))
  exact hConj hQ1 hSem

/-- **Stage-2 Compiled Observation Extraction (EXACT `v2IndStagesObs.2` signature — ZERO
`hSpecTriv`!)**: combines arbitrary caller `Q1` and `v2Obs_checkFlags_walk` via
`v2ObsEnvConj Γc`, retaining full Stage-3-ready `V2IndObsSt2`. -/
theorem v2Obs_stage2_check_flags_and_elim {Γc : Env} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {okInd : List Nat → Prop}
    {m1 : Mem 64} {Q1 : Post [i32]}
    (hCal : V2IndObsStage2Callees Γc)
    (hSt1 : V2IndObsSt1 env lkenv rt pool st lps lkIt params indices resLvl okInd m1)
    (hQ1 : Γc "lk_v2_ind_check_flags_and_elim" [i64] [i32] (st, ()) m1 Q1 (fun _ _ _ _ => False)) :
    Γc "lk_v2_ind_check_flags_and_elim" [i64] [i32] (st, ()) m1
      (fun r m2 => Q1 r m2 ∧ (r.1 = 0#32 →
        ∃ isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB,
          v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
            isNotZeroB ∧
          V2IndObsSt2 env lkenv rt pool st lps lkIt params indices resLvl okInd
            isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m2))
      (fun _ _ _ _ => False) :=
  hCal.1 _ _ _ _ _ _ _ _ (fun _ _ ⟨hq, hok⟩ => ⟨hq, fun h0 =>
    let ⟨r1, r2, r3, r4, r5, r6, r7, h2, _, hst2⟩ := hok h0
    ⟨r1, r2, r3, r4, r5, r6, r7, h2, hst2⟩⟩)
    (v2Obs_stage2_check_flags_and_elim_mr171 hCal hSt1 hQ1)

end

#assert_std3 V2IndObsStage2Callees
#assert_std3 v2Obs_checkFlags_walk
#assert_std3 v2Obs_stage2_check_flags_and_elim_mr171
#assert_std3 v2Obs_stage2_check_flags_and_elim

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage12
