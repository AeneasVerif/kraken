/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermInfer
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Total Memory-Safe Termination of Recursor Reduction (`SingleFile/UnivTcTotalTermRec`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) Track `hSafe-A1` shard proving
total memory-safe termination for ALL 9 Recursor functions of `lkTcFullRecMod`:
`quot_reduce_rec`, `mk_nullary_cnstr`, `expand_eta_struct`, `to_cnstr_when_K`,
`to_cnstr_when_structure`, `inductive_reduce_rec`, `lk_tc_inductive_reduce_rec`,
`reduce_recursor`, and `lk_tc_reduce_recursor`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermRec

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Recursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
  (kBudget kBudget_pos kBudget_sub1_rank)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (rcAdd1 rc_le_add1 bufA bufF BufTok LiveInductValIn LiveRecValIn
   liveInductValIn_mono_on liveRecValIn_mono_on)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  (LkHeapExt LkLiveObjAtH LiveLevelsIn liveExprIn_liveObjAtH liveLevelsIn_mono_on)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermInfer
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcTotalTermRec leaked arch imports: {arch.toList}"

private theorem ext_mem_rec (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩; rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact he

private theorem cCall_ext_rec {Γext : Env} {n : Nat} {nm : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {cont : Post bs}
    (h : Γext nm as bs xs m cont (fun _ _ _ _ => False))
    (hex : (lkTcFullRecExterns.any fun e =>
      e.name == nm && Ty.listBeq e.as as && Ty.listBeq e.rs bs) = true) :
    cCall (lkTcFullStepPrev Γext n) nm as bs xs cont m :=
  cCall_fullRec_ext (ex := Extern.mk nm as bs) (ext_mem_rec _ hex) h

local macro "ecallC" h:term : tactic =>
  `(tactic| (refine cCall_ext_rec ($h) (by decide)))

local macro "mlistC" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

public section

/-! ## 1. Reusable Recursor CPS Helpers -/

theorem liveLevelsIn_liveObjAtH {H : LkHeapMap} {p : BitVec 64} {ls : List LkLevel}
    (h : LiveLevelsIn H p ls) : LkLiveObjAtH H p := by
  cases ls with
  | nil => rw [h]; exact Or.inr (Or.inl (by decide))
  | cons _ _ =>
    rcases h with ⟨_, _, hc, _, _⟩
    rcases hc with ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hpo, _⟩⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hpo

private theorem liveInductValIn_msStep {R_env R : BitVec 64 → Nat} {H H' : LkHeapMap}
    {p : BitVec 64} {iv : LkInductiveVal} (hst : MsStep R_env R H H')
    (hp : RcReachMs R_env R H p) (hiv : LiveInductValIn H p iv) : LiveInductValIn H' p iv :=
  liveInductValIn_mono_on hst (heapClosed_reach H _) hp hiv

private theorem liveRecValIn_msStep {R_env R : BitVec 64 → Nat} {H H' : LkHeapMap}
    {p : BitVec 64} {rv : LkRecursorVal} (hst : MsStep R_env R H H')
    (hp : RcReachMs R_env R H p) (hrv : LiveRecValIn H p rv) : LiveRecValIn H' p rv :=
  liveRecValIn_mono_on hst (heapClosed_reach H _) hp hrv

private theorem liveLevelsIn_mono {H H' : LkHeapMap} {p : BitVec 64} {ls : List LkLevel}
    (hle : H ⊆_heap H') (hls : LiveLevelsIn H p ls) : LiveLevelsIn H' p ls :=
  liveLevelsIn_mono_on hle (fun _ _ _ _ => trivial) trivial hls

private theorem liveInductValIn_mono {H H' : LkHeapMap} {p : BitVec 64} {iv : LkInductiveVal}
    (hle : H ⊆_heap H') (hiv : LiveInductValIn H p iv) : LiveInductValIn H' p iv :=
  liveInductValIn_mono_on hle (fun _ _ _ _ => trivial) trivial hiv

private theorem liveRecValIn_mono {H H' : LkHeapMap} {p : BitVec 64} {rv : LkRecursorVal}
    (hle : H ⊆_heap H') (hrv : LiveRecValIn H p rv) : LiveRecValIn H' p rv :=
  liveRecValIn_mono_on hle (fun _ _ _ _ => trivial) trivial hrv

private theorem msRecInferExt {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    {rk H R A F d k e eE m onErr onOk} (hrk : 2 < rk) (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hE : ∀ ec H' m', MsStep R_env R H H' → invMs H' R A F d k m' → onErr ec m')
    (hO : ∀ r rE H' m', MsStep R_env R H H' → invMs H' (rcAdd1 R r) A F d k m' →
      LiveExprIn H' r rE → onOk r m') :
    recInferExt (lkTcFullStepPrev Γext (kBudget M k rk 0 - 1)) rt tc e onErr onOk m := by
  dsimp only [recInferExt]
  have hmem : lk_tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_rank hrk (Nat.zero_le M)) hmem
    (msRank2_lkInfer hs.inv hcut hk hm he hRe fun raw H1 m1 hst1 hm1 hraw => ?_)
  refine msAdoptTcRes hs.inv hm1
    (fun ec H2 m2 hst2 hm2 => hE ec H2 m2 (msStep_trans_inv hs.inv hm hst1 hst2) hm2)
    fun hr0 hm1' => ?_
  obtain ⟨_, _, _, rE, hrE⟩ := hraw hr0; exact hO raw rE H1 m1 hst1 hm1' hrE

private theorem msRecWhnfMajor {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {rk H R A F d k e eE flags m onErr onOk} (hrk : 3 < rk) (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hE : ∀ ec H' m', MsStep R_env R H H' → invMs H' R A F d k m' → onErr ec m')
    (hO : ∀ r rE H' m', MsStep R_env R H H' → invMs H' (rcAdd1 R r) A F d k m' →
      LiveExprIn H' r rE → onOk r m') :
    recWhnfMajor (lkTcFullStepPrev Γext (kBudget M k rk 0 - 1)) rt tc e flags onErr onOk m := by
  dsimp only [recWhnfMajor]
  by_cases hfl : (flags &&& 1#32) ≠ 0#32
  · rw [ite_eq_left hfl]
    have hmem : lk_tc_whnf_core ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
    refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le M)) hmem
      (msRank2_lkWhnfCore hs.inv hcut hk hm he hRe fun raw H1 m1 hst1 hm1 hraw => ?_)
    refine msAdoptTcRes hs.inv hm1
      (fun ec H2 m2 hst2 hm2 => hE ec H2 m2 (msStep_trans_inv hs.inv hm hst1 hst2) hm2)
      fun hr0 hm1' => ?_
    obtain ⟨_, _, _, rE, hrE⟩ := hraw hr0; exact hO raw rE H1 m1 hst1 hm1' hrE
  · rw [ite_eq_right hfl]
    have hmem : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
    refine cCall_fullRec_fn (kBudget_sub1_rank hrk (Nat.zero_le M)) hmem
      (msRank3_lkWhnf hs hcut hprev hk hm he hRe fun raw H1 m1 hst1 hm1 hraw => ?_)
    refine msAdoptTcRes hs.inv hm1
      (fun ec H2 m2 hst2 hm2 => hE ec H2 m2 (msStep_trans_inv hs.inv hm hst1 hst2) hm2)
      fun hr0 hm1' => ?_
    obtain ⟨rE, hrE⟩ := hraw hr0; exact hO raw rE H1 m1 hst1 hm1' hrE

private theorem msRecIsDefEqExt {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    {rk H R A F d k t s tE sE m onErr onOk} (hrk : 2 < rk) (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (ht : LiveExprIn H t tE) (hRt : RcReachMs R_env R H t)
    (hsE : LiveExprIn H s sE) (hRs : RcReachMs R_env R H s)
    (hE : ∀ ec H' m', MsStep R_env R H H' → invMs H' R A F d k m' → onErr ec m')
    (hO : ∀ eq H' m', MsStep R_env R H H' → invMs H' R A F d k m' → onOk eq m') :
    recIsDefEqExt (lkTcFullStepPrev Γext (kBudget M k rk 0 - 1)) tc t s onErr onOk m := by
  dsimp only [recIsDefEqExt]
  have hmem : lk_tc_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_rank hrk (Nat.zero_le M)) hmem
    (msRank2_lkIsDefEq hs.inv hcut hk hm ht hRt hsE hRs fun r H1 m1 hst1 hm1 => ?_); dsimp only
  by_cases hr2 : r = 2#32
  · rw [ite_eq_left hr2]
    exact msErrCode hs.inv hm1 fun ec H2 m2 hext2 hm2 =>
      hE ec H2 m2 (msStep_ext_inv hs.inv hm hst1 hext2) hm2
  · rw [ite_eq_right hr2]; exact hO (decide (r ≠ 0#32)) H1 m1 hst1 hm1

private theorem msRecIsPropExt {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {rk H R A F d k e eE m onErr onOk} (hrk : 6 < rk) (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hE : ∀ ec H' m', MsStep R_env R H H' → invMs H' R A F d k m' → onErr ec m')
    (hO : ∀ isP H' m', MsStep R_env R H H' → invMs H' R A F d k m' → onOk isP m') :
    recIsPropExt (lkTcFullStepPrev Γext (kBudget M k rk 0 - 1)) tc e onErr onOk m := by
  dsimp only [recIsPropExt]
  have hmem : lk_tc_is_prop ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_rank hrk (Nat.zero_le M)) hmem
    (msRank6_lkIsProp hs hcut hprev hk hm he hRe fun r H1 m1 hst1 hm1 _ => ?_); dsimp only
  by_cases hr2 : r = 2#32
  · rw [ite_eq_left hr2]
    exact msErrCode hs.inv hm1 fun ec H2 m2 hext2 hm2 =>
      hE ec H2 m2 (msStep_ext_inv hs.inv hm hst1 hext2) hm2
  · rw [ite_eq_right hr2]; exact hO (decide (r ≠ 0#32)) H1 m1 hst1 hm1

private theorem msRecIsInductConst {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {n H R A F d k inductVal iv fn fnE m onNo onYes}
    (hm : invMs H R A F d k m) (hiv : LiveInductValIn H inductVal iv)
    (hRiv : RcReachMs R_env R H inductVal)
    (hfn : LiveExprIn H fn fnE) (hRfn : RcReachMs R_env R H fn)
    (hNo : onNo m) (hYes : onYes m) :
    recIsInductConst (lkTcFullStepPrev Γext n) tc inductVal fn onNo onYes m := by
  dsimp only [recIsInductConst]
  ecallC hs.inv.tag_expr_ok hm hfn fun ft _ _ _ _ h4 _ _ _ _ _ _ _ _ => ?_; dsimp only
  by_cases hft4 : ft ≠ 4#32
  · rw [ite_eq_left hft4]; exact hNo
  · rw [ite_eq_right hft4]; obtain ⟨nm, us, rfl⟩ := h4 (Decidable.of_not_not hft4)
    refine cgetConst0 hs.inv hm hfn hRfn fun fnNm _ hfnN => ?_
    obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv.inv_ptrs hm
    refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
    ecallC hs.env.ctorGet_inductCval_ok hm hiv hRiv fun cval hcval hRcval => ?_
    ecallC hs.env.cvalName_ok hm hcval hRcval fun indNm hindN _ => ?_; dsimp only [recNameEq]
    by_cases heq : fnNm = indNm
    · rw [ite_eq_left heq]; simp only [Bool.true_eq_false, ↓reduceIte]; exact hYes
    · rw [ite_eq_right heq]
      ecallC hs.expr.nameEq_ok hm hfnN hindN fun r => ?_; dsimp only
      by_cases hr0 : r = 0#32
      · simp only [hr0, ne_eq, not_true_eq_false, decide_false, ↓reduceIte]; exact hNo
      · simp only [hr0, ne_eq, not_false_eq_true, decide_true, Bool.true_eq_false, ↓reduceIte]
        exact hYes

/-! ## 2. `lean__tc_quot_reduce_rec` (Rank 4) -/

theorem msRank4_quotRec {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k e eE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ ok hv r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true ∧ hv = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → hv = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_quot_reduce_rec" t3 tExpOE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_quot_reduce_rec ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_quot_reduce_rec) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcQuotReduceRecSpec]
  ecallC hs.expr.getAppFn_ok hm he hRe fun fn hRfn hfn => ?_
  ecallC hs.inv.tag_expr_ok hm hfn fun ft _ _ _ _ h4 _ _ _ _ _ _ _ _ => ?_; dsimp only
  by_cases hft4 : ft ≠ 4#32
  · rw [ite_eq_left hft4]
    exact hQ true false 0#64 0#32 H m (msStep_refl _ _ H) (by simpa using hm) fun _ h => by cases h
  · rw [ite_eq_right hft4]; obtain ⟨nm, us, hfnEq⟩ := h4 (Decidable.of_not_not hft4)
    rw [hfnEq] at hfn
    refine cgetConst0 hs.inv hm hfn hRfn fun fnNm _ hfnN => ?_
    ecallC hs.expr.isQuotName_ok hm hfnN fun qk => ?_; dsimp only
    by_cases hqk : qk ≠ 2#32 ∧ qk ≠ 3#32
    · rw [ite_eq_left hqk]
      exact hQ true false 0#64 0#32 H m (msStep_refl _ _ H) (by simpa using hm)
        fun _ h => by cases h
    · rw [ite_eq_right hqk]
      let mkPos : BitVec 64 := if qk = 2#32 then 5#64 else 4#64
      have hmkPosB : 3 < mkPos.toNat ∧ mkPos.toNat ≤ 5 := by
        dsimp only [mkPos]; split <;> decide
      dsimp only [leanTcQuotReduceBody]
      refine msCollectAppArgs hs hm he hRe
        (fun m1 hm1 => by
          rw [ite_eq_left rfl]
          exact msFail hs.inv hm1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
            fun ec H1 m2 hext1 hm2 => by
            have hm2b : invMs H1 R (bufA A 0#64 0) (bufF 0#64 0 [] F) d k m2 := by
              simpa [bufA, bufF] using hm2
            ecallC hs.vl.u64VecFree_ok (bufTok_zero A) hm2b fun m3 hm3 =>
              hQ false false 0#64 ec H1 m3 (msStep_of_heapExt hext1) (by simpa using hm3)
                fun h => by cases h)
        fun data sz hd hdE capB ptrs m1 hhd0 hlen hszLe hd0 htok _ _ hptrs hm1 => ?_
      rw [ite_eq_right hhd0]
      by_cases hmp : mkPos.ult sz = false
      · rw [ite_eq_left hmp]
        ecallC hs.vl.u64VecFree_ok (bufTok_of_imp htok) hm1 fun m2 hm2 =>
          hQ true false 0#64 0#32 H m2 (msStep_refl _ _ H) (by simpa using hm2)
            fun _ h => by cases h
      · rw [ite_eq_right hmp]
        have hmpLt : mkPos.toNat < ptrs.length := by
          have : mkPos.ult sz = true := by cases h : mkPos.ult sz <;> simp_all
          simp only [BitVec.ult, decide_eq_true_eq] at this; omega
        have hdNe : data ≠ 0#64 := fun hz => by
          rw [(hd0 hz).2.2] at hmpLt; simp at hmpLt
        have hOffM : data + mkPos * 8#64 = data + BitVec.ofNat 64 (mkPos.toNat * 8) := by
          rw [show mkPos * 8#64 = BitVec.ofNat 64 (mkPos.toNat * 8) by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]]
        obtain ⟨Rm, hmm⟩ := hs.inv.inv_bufF_rd64 hm1 hdNe mkPos.toNat hmpLt
        rw [← hOffM] at hmm
        refine ⟨ptrs[mkPos.toNat], Rm, hmm, ?_⟩
        obtain ⟨majE, hmajE, hRmaj⟩ := hptrs _ (List.getElem_mem hmpLt)
        have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
          lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
        refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemW
          (msRank3_lkWhnf hs hcut hprev hk hm1 hmajE hRmaj fun rawMk H1 m2 hst1 hm2 hrawMk => ?_)
        refine msAdoptTcRes hs.inv hm2
          (fun ec H2 m3 hst2 hm3 => by
            ecallC hs.vl.u64VecFree_ok (bufTok_of_imp htok) hm3 fun m4 hm4 =>
              hQ false false 0#64 ec H2 m4 (msStep_trans_inv hs.inv hm1 hst1 hst2)
                (by simpa using hm4) fun h => by cases h)
          fun hmk0 hm2' => ?_
        obtain ⟨mkE, hmkE⟩ := hrawMk hmk0
        have hDecFree : ∀ ok hv r err H2 m3, MsStep R_env R H1 H2 →
            invMs H2 (if ok = true ∧ hv = true then rcAdd1 (rcAdd1 R rawMk) r else rcAdd1 R rawMk)
              (bufA A data capB) (bufF data capB ptrs F) d k m3 →
            (ok = true → hv = true → ∃ rE, LiveExprIn H2 r rE) →
            cDec (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt rawMk
              (cCall0 (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) "lk_tc_u64_vec_free" t2
                (rt, data, ()) (fun m' => Q (ok, hv, r, err, ()) m')) m3 := by
          intro ok hv r err H2 m3 hst12 hm3 hres
          by_cases hokv : ok = true ∧ hv = true
          · rw [ite_eq_left hokv] at hm3
            obtain ⟨rE, hrE⟩ := hres hokv.1 hokv.2
            have hm3c := hs.inv.inv_R_eq (rcAdd1_comm_c R rawMk r) hm3
            ecallC hs.inv.dec_ok hm3c fun _ H3 m4 hst3 hm4 => by
              ecallC hs.vl.u64VecFree_ok (bufTok_of_imp htok) hm4 fun m5 hm5 =>
                hQ ok hv r err H3 m5 (msStep_trans_inv hs.inv hm1
                  (msStep_trans_inv hs.inv hm1 hst1 hst12) (msStep_weaken_add1 hst3))
                  (by rw [ite_eq_left hokv]; exact hm5) fun _ _ =>
                    ⟨rE, liveExprIn_msStep hst3 (rcReachMs_self_add1 R_env R H2 r) hrE⟩
          · rw [ite_eq_right hokv] at hm3
            ecallC hs.inv.dec_ok hm3 fun _ H3 m4 hst3 hm4 => by
              ecallC hs.vl.u64VecFree_ok (bufTok_of_imp htok) hm4 fun m5 hm5 =>
                hQ ok hv r err H3 m5 (msStep_trans_inv hs.inv hm1
                  (msStep_trans_inv hs.inv hm1 hst1 hst12) hst3)
                  (by rw [ite_eq_right hokv]; exact hm5) fun h1 h2 => absurd ⟨h1, h2⟩ hokv
        ecallC hs.expr.getAppFn_ok hm2' hmkE (rcReachMs_self_add1 R_env R H1 rawMk)
          fun mkFn hRmkFn hmkFn => ?_
        ecallC hs.inv.tag_expr_ok hm2' hmkFn fun mt _ _ _ _ h4m _ _ _ _ _ _ _ _ => ?_; dsimp only
        by_cases hmt4 : mt ≠ 4#32
        · rw [ite_eq_left hmt4]
          exact hDecFree true false 0#64 0#32 H1 m2 (msStep_refl _ _ H1) (by simpa using hm2')
            fun _ h => by cases h
        · rw [ite_eq_right hmt4]; obtain ⟨mkN, mkUs, hmkFEq⟩ := h4m (Decidable.of_not_not hmt4)
          rw [hmkFEq] at hmkFn
          refine cgetConst0 hs.inv hm2' hmkFn hRmkFn fun mkNm _ hmkN => ?_
          ecallC hs.expr.isQuotName_ok hm2' hmkN fun mq => ?_; dsimp only
          by_cases hmq1 : mq ≠ 1#32
          · rw [ite_eq_left hmq1]
            exact hDecFree true false 0#64 0#32 H1 m2 (msStep_refl _ _ H1) (by simpa using hm2')
              fun _ h => by cases h
          · rw [ite_eq_right hmq1]
            ecallC hs.expr.getAppNumArgs_ok hm2' hmkE fun ma _ _ _ hmaApp => ?_; dsimp only
            by_cases hma3 : ma ≠ 3#64
            · rw [ite_eq_left hma3]
              exact hDecFree true false 0#64 0#32 H1 m2 (msStep_refl _ _ H1) (by simpa using hm2')
                fun _ h => by cases h
            · rw [ite_eq_right hma3]
              have hmaEq : ma = 3#64 := Decidable.of_not_not hma3
              obtain ⟨mkF, mkA, rfl⟩ := hmaApp.mp (by rw [hmaEq]; decide)
              have h3Lt : 3 < ptrs.length := by omega
              obtain ⟨Rf, hmf⟩ := hs.inv.inv_bufF_rd64 hm2' hdNe 3 h3Lt
              refine ⟨ptrs[3], Rf, hmf, ?_⟩
              obtain ⟨fE, hfE, hRf⟩ := hptrs _ (List.getElem_mem h3Lt)
              have hfE1 := liveExprIn_msStep hst1 hRf hfE
              refine cgetApp1 hs.inv hm2' hmkE (rcReachMs_self_add1 R_env R H1 rawMk)
                fun a _ ha => ?_
              ecallC hs.inv.inc_ok hm2' (liveExprIn_liveObjAtH hfE1) fun H2 m3 hext2 hm3 => ?_
              ecallC hs.inv.inc_ok hm3 (liveExprIn_liveObjAtH (liveExprIn_mono hext2.1 ha))
                fun H3 m4 hext3 hm4 => ?_
              ecallC hs.expr.exprMkApp_ok hm4 (liveExprIn_mono (hext2.trans hext3).1 hfE1)
                (liveExprIn_mono (hext2.trans hext3).1 ha) fun rRaw H4 m5 hst4 hm5 hr => ?_
              have hst14 : MsStep R_env (rcAdd1 R rawMk) H1 H4 :=
                msStep_trans_inv hs.inv hm2' (msStep_of_heapExt (hext2.trans hext3)) hst4
              refine msAdoptExpr hs.inv hm5
                (fun ec H5 m6 hext5 hm6 =>
                  hDecFree false false 0#64 ec H5 m6
                    (msStep_trans_le hs.inv (rc_le_add1 R rawMk) hm2'
                      (msStep_weaken_add1 hst14) (msStep_of_heapExt hext5))
                    (by simpa using hm6) fun h => by cases h)
                fun hr0 hm5' => ?_
              obtain ⟨rE, hrE⟩ := hr hr0
              by_cases hea : (mkPos + 1#64).ult sz = true
              · rw [ite_eq_left hea]
                have heaN : (mkPos + 1#64).toNat = mkPos.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have heaLt : (mkPos + 1#64).toNat < sz.toNat := by
                  simp only [BitVec.ult, decide_eq_true_eq] at hea; exact hea
                have hsub : (mkPos + 1#64).toNat + (sz - (mkPos + 1#64)).toNat ≤ ptrs.length := by
                  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), hlen]; omega
                have hst04 : MsStep R_env R H H4 :=
                  msStep_trans_inv hs.inv hm1 hst1 (msStep_weaken_add1 hst14)
                have hptrs4 : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H4 p aE ∧
                    RcReachMs R_env (rcAdd1 R rawMk) H4 p := fun p hp =>
                  let ⟨aE, haE, hRp⟩ := hptrs p hp
                  ⟨aE, liveExprIn_msStep hst04 hRp haE,
                    rcReachMs_add1 (rcReach_step_inv hs.inv hm1 hst04 hRp)⟩
                ecallC hs.expr.mkAppSlice_buf_ok hm5' (fun h => (hd0 h).2.2) (by omega)
                  hrE hptrs4 hsub
                  fun r2 H5 m6 hst5 hm6 hr2 => ?_; dsimp only
                have hst15 : MsStep R_env R H1 H5 :=
                  msStep_trans_le hs.inv (rc_le_add1 R rawMk) hm2'
                    (msStep_weaken_add1 hst14) (msStep_weaken_add1 hst5)
                by_cases hr20 : r2 = 0#64
                · rw [ite_eq_left hr20]; rw [ite_eq_left hr20] at hm6
                  exact msFail hs.inv hm6 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
                    fun ec H6 m7 hext6 hm7 => by
                      ecallC hs.inv.dec_scalar_ok hm7 fun _ m8 hm8 =>
                        hDecFree false false 0#64 ec H6 m8
                          (msStep_trans_le hs.inv (rc_le_add1 R rawMk) hm2' hst15
                            (msStep_of_heapExt hext6)) (by simpa using hm8) fun h => by cases h
                · rw [ite_eq_right hr20]; rw [ite_eq_right hr20] at hm6
                  obtain ⟨r2E, hr2E⟩ := hr2 hr20
                  ecallC hs.inv.dec_scalar_ok hm6 fun _ m7 hm7 =>
                    hDecFree true true r2 0#32 H5 m7 hst15 (by simpa using hm7)
                      fun _ _ => ⟨r2E, hr2E⟩
              · rw [ite_eq_right hea]
                exact hDecFree true true rRaw 0#32 H4 m5 (msStep_weaken_add1 hst14)
                  (by simpa using hm5') fun _ _ => ⟨rE, hrE⟩

/-! ## 3. `lean__tc_mk_nullary_cnstr` & `lean__tc_expand_eta_struct` (Rank 1) -/

theorem msRank1_mkNullaryCnstr {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {H R A F d k inductVal iv ty tyE numParams m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (hiv : LiveInductValIn H inductVal iv)
    (hRiv : RcReachMs R_env R H inductVal)
    (hty : LiveExprIn H ty tyE) (hRty : RcReachMs R_env R H ty)
    (hQ : ∀ ok hv r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true ∧ hv = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → hv = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_mk_nullary_cnstr" t5 tExpOE
      (rt, tc, inductVal, ty, numParams, ()) m Q (fun _ _ _ _ => False) := by
  have _ := hk
  have hmem : lean__tc_mk_nullary_cnstr ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_mk_nullary_cnstr) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcMkNullaryCnstrSpec]
  refine msCollectAppArgs hs hm hty hRty
    (fun m1 hm1 => by
      rw [ite_eq_left rfl]
      exact msFail hs.inv hm1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H1 m2 hext1 hm2 => by
        have hm2b : invMs H1 R (bufA A 0#64 0) (bufF 0#64 0 [] F) d k m2 := by
          simpa [bufA, bufF] using hm2
        ecallC hs.vl.u64VecFree_ok (bufTok_zero A) hm2b fun m3 hm3 =>
          hQ false false 0#64 ec H1 m3 (msStep_of_heapExt hext1) (by simpa using hm3)
            fun h => by cases h)
    fun data sz dP dE capB ptrs m1 hdP0 hlen hszLe hd0 htok hdP hRdP hptrs hm1 => ?_
  rw [ite_eq_right hdP0]
  ecallC hs.inv.tag_expr_ok hm1 hdP fun dt _ _ _ _ h4 _ _ _ _ _ _ _ _ => ?_; dsimp only
  by_cases hdt4 : dt ≠ 4#32
  · rw [ite_eq_left hdt4]
    ecallC hs.vl.u64VecFree_ok (bufTok_of_imp htok) hm1 fun m2 hm2 =>
      hQ true false 0#64 0#32 H m2 (msStep_refl _ _ H) (by simpa using hm2) fun _ h => by cases h
  · rw [ite_eq_right hdt4]; obtain ⟨dN, dUs, rfl⟩ := h4 (Decidable.of_not_not hdt4)
    ecallC hs.env.inductValCtors_ok hm1 hiv hRiv fun ctors hctors hRctors => ?_; dsimp only
    by_cases hct0 : ctors = 0#64 ∨ (ctors &&& 1#64) ≠ 0#64
    · rw [ite_eq_left hct0]
      ecallC hs.vl.u64VecFree_ok (bufTok_of_imp htok) hm1 fun m2 hm2 =>
        hQ true false 0#64 0#32 H m2 (msStep_refl _ _ H) (by simpa using hm2) fun _ h => by cases h
    · rw [ite_eq_right hct0]
      have hctNs : (ctors &&& 1#64) = 0#64 := Decidable.of_not_not fun h => hct0 (Or.inr h)
      obtain ⟨cN, cRest, hctCons⟩ := liveLps_cons_of_nonScalar hctors hctNs
      rw [hctCons] at hctors
      ecallC hs.env.listHead_lps_ok hm1 hctors hRctors fun cn hcn _ => ?_
      refine cgetConst1 hs.inv hm1 hdP hRdP fun lvls _ hlvls => ?_
      ecallC hs.inv.inc_ok hm1 (liveObj_of_name_c hcn) fun H1 m2 hext1 hm2 => ?_
      ecallC hs.inv.inc_ok hm2 (liveLevelsIn_liveObjAtH (liveLevelsIn_mono hext1.1 hlvls))
        fun H2 m3 hext2 hm3 => ?_
      ecallC hs.expr.exprMkConst_ok hm3 (liveNameIn_mono (hext1.trans hext2).1 hcn)
        (liveLevelsIn_mono (hext1.trans hext2).1 hlvls) (liveExprIn_const_db hdP)
        fun cRaw H3 m4 hst3 hm4 hc => ?_
      have hst03 : MsStep R_env R H H3 :=
        msStep_trans_inv hs.inv hm1 (msStep_of_heapExt (hext1.trans hext2)) hst3
      refine msAdoptExpr hs.inv hm4
        (fun ec H4 m5 hext4 hm5 => by
          ecallC hs.vl.u64VecFree_ok (bufTok_of_imp htok) hm5 fun m6 hm6 =>
            hQ false false 0#64 ec H4 m6 (msStep_ext_inv hs.inv hm1 hst03 hext4)
              (by simpa using hm6) fun h => by cases h)
        fun hc0 hm4' => ?_
      obtain ⟨cE, hcE⟩ := hc hc0
      have hcntLe : (0#64 : BitVec 64).toNat +
          (if numParams.ult sz = true then numParams else sz).toNat ≤ ptrs.length := by
        rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; split
        · rename_i hlt; simp only [BitVec.ult, decide_eq_true_eq] at hlt; rw [hlen]; omega
        · rw [hlen]; omega
      have hptrs3 : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H3 p aE ∧ RcReachMs R_env R H3 p := fun p hp =>
        let ⟨aE, haE, hRp⟩ := hptrs p hp
        ⟨aE, liveExprIn_msStep hst03 hRp haE, rcReach_step_inv hs.inv hm1 hst03 hRp⟩
      ecallC hs.expr.mkAppSlice_buf_ok hm4' (fun h => (hd0 h).2.2) (by omega) hcE hptrs3 hcntLe
        fun r H4 m5 hst4 hm5 hr => ?_; dsimp only
      have hst04 := msStep_trans_inv hs.inv hm1 hst03 hst4
      by_cases hr0 : r = 0#64
      · rw [ite_eq_left hr0]; rw [ite_eq_left hr0] at hm5
        exact msFail hs.inv hm5 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H5 m6 hext5 hm6 => by
          ecallC hs.inv.dec_scalar_ok hm6 fun _ m7 hm7 => by
            ecallC hs.vl.u64VecFree_ok (bufTok_of_imp htok) hm7 fun m8 hm8 =>
              hQ false false 0#64 ec H5 m8 (msStep_ext_inv hs.inv hm1 hst04 hext5)
                (by simpa using hm8) fun h => by cases h
      · rw [ite_eq_right hr0]; rw [ite_eq_right hr0] at hm5
        obtain ⟨rE, hrE⟩ := hr hr0
        ecallC hs.inv.dec_scalar_ok hm5 fun _ m6 hm6 => by
          ecallC hs.vl.u64VecFree_ok (bufTok_of_imp htok) hm6 fun m7 hm7 =>
            hQ true true r 0#32 H4 m7 hst04 (by simpa using hm7) fun _ _ => ⟨rE, hrE⟩

private theorem msRecExpandEtaLoop_ok {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {n R A F d k iName iN e eE data capB ptrs Q} (htok : BufTok A data capB ptrs) :
    ∀ (rem : Nat) {H i result resE m},
      invMs H (rcAdd1 R result) (bufA A data capB) (bufF data capB ptrs F) d k m →
      LiveExprIn H result resE →
      LiveNameIn H iName iN → RcReachMs R_env R H iName →
      LiveExprIn H e eE → RcReachMs R_env R H e →
      (∀ ok r err H' m', MsStep R_env R H H' →
        invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
        (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') →
      recExpandEtaLoop (lkTcFullStepPrev Γext n) rt tc iName e data Q rem i result m := by
  intro rem; induction rem with
  | zero =>
    intro H _ result resE m hm hres _ _ _ _ hQ
    dsimp only [recExpandEtaLoop]
    ecallC hs.inv.dec_scalar_ok hm fun _ m1 hm1 => by
      ecallC hs.vl.u64VecFree_ok htok hm1 fun m2 hm2 =>
        hQ true result 0#32 H m2 (msStep_refl _ _ H) (by simpa using hm2) fun _ => ⟨resE, hres⟩
  | succ rem ih =>
    intro H i result resE m hm hres hin hRin he hRe hQ
    dsimp only [recExpandEtaLoop]
    ecallC hs.inv.inc_ok hm (liveObj_of_name_c hin) fun H1 m1 hext1 hm1 => ?_
    ecallC hs.inv.box_ok hm1 fun boxI hbiN hbiSc => ?_; dsimp only
    have hm1b := hs.inv.inv_rcAdd1_scalar hbiSc hm1
    ecallC hs.inv.inc_ok hm1b (liveExprIn_liveObjAtH (liveExprIn_mono hext1.1 he))
      fun H2 m2 hext2 hm2 => ?_
    ecallC hs.expr.exprMkProj_ok hm2 (liveNameIn_mono (hext1.trans hext2).1 hin)
      (liveNatIn_mono hext2.1 hbiN) (liveExprIn_mono (hext1.trans hext2).1 he)
      fun prRaw H3 m3 hst3 hm3 hpr => ?_
    have hst03 : MsStep R_env (rcAdd1 R result) H H3 :=
      msStep_trans_inv hs.inv hm (msStep_of_heapExt (hext1.trans hext2)) hst3
    refine msAdoptExpr hs.inv hm3
      (fun ec H4 m4 hext4 hm4 => by
        ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 => by
          ecallC hs.inv.dec_scalar_ok hm5 fun _ m6 hm6 => by
            ecallC hs.vl.u64VecFree_ok htok hm6 fun m7 hm7 =>
              hQ false 0#64 ec H5 m7 (msStep_trans_le hs.inv (rc_le_add1 R result) hm
                (msStep_trans_le hs.inv (rc_le_add1 R result) hm
                  (msStep_weaken_add1 hst03) (msStep_of_heapExt hext4)) hst5)
                (by simpa using hm7) fun h => by cases h)
      fun hpr0 hm3' => ?_
    obtain ⟨prE, hprE⟩ := hpr hpr0
    have hres3 := liveExprIn_msStep hst03 (rcReachMs_self_add1 R_env R H result) hres
    ecallC hs.expr.exprMkApp_ok hm3' hres3 hprE fun nxt H4 m4 hst4 hm4 hnxt => ?_; dsimp only
    have hst04 : MsStep R_env R H H4 :=
      msStep_trans_le hs.inv (rc_le_add1 R result) hm (msStep_weaken_add1 hst03) hst4
    by_cases hnxt0 : nxt = 0#64
    · rw [ite_eq_left hnxt0]; rw [ite_eq_left hnxt0] at hm4
      exact msFail hs.inv hm4 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H5 m5 hext5 hm5 => by
        ecallC hs.inv.dec_scalar_ok hm5 fun _ m6 hm6 => by
          ecallC hs.inv.dec_scalar_ok hm6 fun _ m7 hm7 => by
            ecallC hs.inv.dec_scalar_ok hm7 fun _ m8 hm8 => by
              ecallC hs.vl.u64VecFree_ok htok hm8 fun m9 hm9 =>
                hQ false 0#64 ec H5 m9 (msStep_trans_le hs.inv (rc_le_add1 R result) hm hst04
                  (msStep_of_heapExt hext5)) (by simpa using hm9) fun h => by cases h
    · rw [ite_eq_right hnxt0]; rw [ite_eq_right hnxt0] at hm4
      obtain ⟨nxtE, hnxtE⟩ := hnxt hnxt0
      ecallC hs.inv.dec_scalar_ok hm4 fun _ m5 hm5 => by
        ecallC hs.inv.dec_scalar_ok hm5 fun _ m6 hm6 =>
          ih hm6 hnxtE (liveNameIn_msStep hst04 hRin hin)
            (rcReach_step_le hs.inv (rc_le_add1 R result) hm hst04 hRin)
            (liveExprIn_msStep hst04 hRe he)
            (rcReach_step_le hs.inv (rc_le_add1 R result) hm hst04 hRe)
            fun ok r err H' m' hst' hm' hres' =>
              hQ ok r err H' m' (msStep_trans_le hs.inv (rc_le_add1 R result) hm hst04 hst')
                hm' hres'

theorem msRank1_expandEtaStruct {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {H R A F d k inductVal iv eType eTypeE e eE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (hiv : LiveInductValIn H inductVal iv)
    (hRiv : RcReachMs R_env R H inductVal)
    (het : LiveExprIn H eType eTypeE) (hRet : RcReachMs R_env R H eType)
    (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_expand_eta_struct" t5 tExpE
      (rt, tc, inductVal, eType, e, ()) m Q (fun _ _ _ _ => False) := by
  have _ := hk
  have hmem : lean__tc_expand_eta_struct ∈ lkTcRecursorRemFns := by
    dsimp only [lkTcRecursorRemFns]; mlistC
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_recRem_intro (fn := lean__tc_expand_eta_struct) hmem ?_
  change leanTcExpandEtaStructSpec _ (rt, tc, inductVal, eType, e, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcExpandEtaStructSpec]
  refine msCollectAppArgs hs hm het hRet
    (fun m1 hm1 => by
      dsimp only [recEtaAfterCollect]; rw [ite_eq_left rfl]
      exact msFail hs.inv hm1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H1 m2 hext1 hm2 => by
        have hm2b : invMs H1 R (bufA A 0#64 0) (bufF 0#64 0 [] F) d k m2 := by
          simpa [bufA, bufF] using hm2
        ecallC hs.vl.u64VecFree_ok (bufTok_zero A) hm2b fun m3 hm3 =>
          hQ false 0#64 ec H1 m3 (msStep_of_heapExt hext1) (by simpa using hm3)
            fun h => by cases h)
    fun data sz ind indE capB ptrs m1 hind0 hlen hszLe hd0 htok hind hRind hptrs hm1 => ?_
  dsimp only [recEtaAfterCollect]; rw [ite_eq_right hind0]
  have hRetOrig : ∀ m2, invMs H R (bufA A data capB) (bufF data capB ptrs F) d k m2 →
      cInc (lkTcFullStepPrev Γext (kBudget M k 1 0 - 1)) e
        (cCall0 (lkTcFullStepPrev Γext (kBudget M k 1 0 - 1)) "lk_tc_u64_vec_free" t2 (rt, data, ())
          (fun m' => Q (true, e, 0#32, ()) m')) m2 := fun m2 hm2 => by
    ecallC hs.inv.inc_ok hm2 (liveExprIn_liveObjAtH he) fun H1 m3 hext1 hm3 => by
      ecallC hs.vl.u64VecFree_ok (bufTok_of_imp htok) hm3 fun m4 hm4 =>
        hQ true e 0#32 H1 m4 (msStep_of_heapExt hext1) (by simpa using hm4)
          fun _ => ⟨eE, liveExprIn_mono hext1.1 he⟩
  ecallC hs.inv.tag_expr_ok hm1 hind fun it _ _ _ _ h4 _ _ _ _ _ _ _ _ => ?_; dsimp only
  by_cases hit4 : it ≠ 4#32
  · rw [ite_eq_left hit4]; exact hRetOrig m1 hm1
  · rw [ite_eq_right hit4]; obtain ⟨iN, iUs, rfl⟩ := h4 (Decidable.of_not_not hit4)
    ecallC hs.env.inductValCtors_ok hm1 hiv hRiv fun ctors hctors hRctors => ?_; dsimp only
    by_cases hct0 : ctors = 0#64 ∨ (ctors &&& 1#64) ≠ 0#64
    · rw [ite_eq_left hct0]; exact hRetOrig m1 hm1
    · rw [ite_eq_right hct0]
      have hctNs : (ctors &&& 1#64) = 0#64 := Decidable.of_not_not fun h => hct0 (Or.inr h)
      obtain ⟨cN, cRest, hctCons⟩ := liveLps_cons_of_nonScalar hctors hctNs
      rw [hctCons] at hctors
      ecallC hs.env.listHead_lps_ok hm1 hctors hRctors fun ctorNm hctorN _ => ?_
      refine msInferFindCinfo hs hm1 hctorN fun ctorCi hctorCi => ?_
      dsimp only [recEtaAfterCtorCi]
      by_cases hci0 : ctorCi = 0#64
      · rw [ite_eq_left hci0]
        exact msFail hs.inv hm1 (Or.inl rfl) (Or.inl rfl) (liveObj_of_name_c hctorN)
          fun ec H1 m2 hext1 hm2 => by
            ecallC hs.vl.u64VecFree_ok (bufTok_of_imp htok) hm2 fun m3 hm3 =>
              hQ false 0#64 ec H1 m3 (msStep_of_heapExt hext1) (by simpa using hm3)
                fun h => by cases h
      · rw [ite_eq_right hci0]; obtain ⟨cCi, hcCi, hRcCi⟩ := hctorCi hci0
        ecallC hs.env.cinfoIsCtor_ok hm1 hcCi fun isC hisC => ?_; dsimp only
        by_cases hisC0 : isC = 0#32
        · rw [ite_eq_left hisC0]; exact hRetOrig m1 hm1
        · rw [ite_eq_right hisC0]; obtain ⟨cv, rfl⟩ := hisC hisC0
          ecallC hs.env.cinfoVal_ok hm1 hcCi hRcCi fun ctorVal hRcv _ _ hcv _ => ?_; dsimp only
          have hcvL := hcv cv rfl
          ecallC hs.env.ctorValNparams_ok hm1 hcvL hRcv fun npRaw hnp _ => ?_
          ecallC hs.expr.natToU64Sat_ok hm1 hnp fun nparams _ => ?_
          ecallC hs.env.ctorValNfields_ok hm1 hcvL hRcv fun nfRaw hnf _ => ?_
          ecallC hs.expr.natToU64Sat_ok hm1 hnf fun nfields _ => ?_
          refine cgetConst0 hs.inv hm1 hind hRind fun iName hRiName hiName => ?_
          refine cgetConst1 hs.inv hm1 hind hRind fun lvls _ hlvls => ?_
          ecallC hs.inv.inc_ok hm1 (liveObj_of_name_c hctorN) fun H1 m2 hext1 hm2 => ?_
          ecallC hs.inv.inc_ok hm2 (liveLevelsIn_liveObjAtH (liveLevelsIn_mono hext1.1 hlvls))
            fun H2 m3 hext2 hm3 => ?_
          ecallC hs.expr.exprMkConst_ok hm3 (liveNameIn_mono (hext1.trans hext2).1 hctorN)
            (liveLevelsIn_mono (hext1.trans hext2).1 hlvls) (liveExprIn_const_db hind)
            fun cRaw H3 m4 hst3 hm4 hc => ?_
          have hst03 : MsStep R_env R H H3 :=
            msStep_trans_inv hs.inv hm1 (msStep_of_heapExt (hext1.trans hext2)) hst3
          refine msAdoptExpr hs.inv hm4
            (fun ec H4 m5 hext4 hm5 => by
              ecallC hs.vl.u64VecFree_ok (bufTok_of_imp htok) hm5 fun m6 hm6 =>
                hQ false 0#64 ec H4 m6 (msStep_ext_inv hs.inv hm1 hst03 hext4)
                  (by simpa using hm6) fun h => by cases h)
            fun hc0 hm4' => ?_
          obtain ⟨cE, hcE⟩ := hc hc0
          have hcntLe : (0#64 : BitVec 64).toNat +
              (if nparams.ult sz = true then nparams else sz).toNat ≤ ptrs.length := by
            rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; split
            · rename_i hlt; simp only [BitVec.ult, decide_eq_true_eq] at hlt; rw [hlen]; omega
            · rw [hlen]; omega
          have hptrs3 : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H3 p aE ∧ RcReachMs R_env R H3 p := fun p hp =>
            let ⟨aE, haE, hRp⟩ := hptrs p hp
            ⟨aE, liveExprIn_msStep hst03 hRp haE, rcReach_step_inv hs.inv hm1 hst03 hRp⟩
          ecallC hs.expr.mkAppSlice_buf_ok hm4' (fun h => (hd0 h).2.2) (by omega)
            hcE hptrs3 hcntLe fun rRaw H4 m5 hst4 hm5 hr => ?_
          have hst04 := msStep_trans_inv hs.inv hm1 hst03 hst4
          refine msAdoptExpr hs.inv hm5
            (fun ec H5 m6 hext5 hm6 => by
              ecallC hs.inv.dec_scalar_ok hm6 fun _ m7 hm7 => by
                ecallC hs.vl.u64VecFree_ok (bufTok_of_imp htok) hm7 fun m8 hm8 =>
                  hQ false 0#64 ec H5 m8 (msStep_ext_inv hs.inv hm1 hst04 hext5)
                    (by simpa using hm8) fun h => by cases h)
            fun hr0 hm5' => ?_
          obtain ⟨resE, hresE⟩ := hr hr0
          exact msRecExpandEtaLoop_ok hs (bufTok_of_imp htok) nfields.toNat hm5' hresE
            (liveNameIn_msStep hst04 hRiName hiName) (rcReach_step_inv hs.inv hm1 hst04 hRiName)
            (liveExprIn_msStep hst04 hRe he) (rcReach_step_inv hs.inv hm1 hst04 hRe)
            fun ok r err H' m' hst' hm' hres' =>
              hQ ok r err H' m' (msStep_trans_inv hs.inv hm1 hst04 hst') hm' hres'

/-! ## 4. `lean__tc_to_cnstr_when_K` & `lean__tc_to_cnstr_when_structure` (Rank 4) -/

theorem msRank4_toCnstrWhenK {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k inductVal iv numParams e eE flags m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (hiv : LiveInductValIn H inductVal iv)
    (hRiv : RcReachMs R_env R H inductVal)
    (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_to_cnstr_when_K" recT5i tExpE
      (rt, tc, inductVal, numParams, e, flags, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_to_cnstr_when_K ∈ lkTcRecursorRemFns := by
    dsimp only [lkTcRecursorRemFns]; mlistC
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_recRem_intro (fn := lean__tc_to_cnstr_when_K) hmem ?_
  change leanTcToCnstrWhenKSpec _ (rt, tc, inductVal, numParams, e, flags, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [leanTcToCnstrWhenKSpec]
  refine msRecInferExt hs hcut (by decide) hk hm he hRe
    (fun ec H1 m1 hst1 hm1 => hQ false 0#64 ec H1 m1 hst1 (by simpa using hm1) fun h => by cases h)
    fun eTy eTyE H1 m1 hst1 hm1 heTy => ?_
  refine msRecWhnfMajor hs hcut hprev (by decide) hk hm1 heTy (rcReachMs_self_add1 R_env R H1 eTy)
    (fun ec H2 m2 hst2 hm2 => by
      ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 =>
        hQ false 0#64 ec H3 m3 (msStep_trans_inv hs.inv hm
          (msStep_trans_inv hs.inv hm hst1 (msStep_weaken_add1 hst2)) hst3)
          (by simpa using hm3) fun h => by cases h)
    fun appType appTyE H2 m2 hst2 hm2 happTy => ?_
  have hst02 := msStep_trans_inv hs.inv hm hst1 (msStep_weaken_add1 hst2)
  have hiv2 := liveInductValIn_msStep hst02 hRiv hiv
  have hRiv2 := rcReach_step_inv hs.inv hm hst02 hRiv
  have he2 := liveExprIn_msStep hst02 hRe he
  have hRe2 := rcReach_step_inv hs.inv hm hst02 hRe
  have hRetOrig : ∀ H3 m3, MsStep R_env R H H3 →
      invMs H3 (rcAdd1 (rcAdd1 R eTy) appType) A F d k m3 →
      cInc (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) e
        (cDec (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt appType
          (cDec (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt eTy
            (fun m'' => Q (true, e, 0#32, ()) m''))) m3 := by
    intro H3 m3 hst03 hm3
    have he3 := liveExprIn_msStep hst03 hRe he
    ecallC hs.inv.inc_ok hm3 (liveExprIn_liveObjAtH he3) fun H4 m4 hext4 hm4 => ?_
    have hm4a := hs.inv.inv_R_eq (rcAdd1_comm_c (rcAdd1 R eTy) appType e) hm4
    ecallC hs.inv.dec_ok hm4a fun _ H5 m5 hst5 hm5 => by
      have hm5a := hs.inv.inv_R_eq (rcAdd1_comm_c R eTy e) hm5
      ecallC hs.inv.dec_ok hm5a fun _ H6 m6 hst6 hm6 =>
        have he5 := liveExprIn_msStep hst5 (rcReachMs_self_add1 R_env _ H4 e)
          (liveExprIn_mono hext4.1 he3)
        have he6 := liveExprIn_msStep hst6 (rcReachMs_self_add1 R_env R H5 e) he5
        hQ true e 0#32 H6 m6 (msStep_trans_inv hs.inv hm
          (msStep_trans_inv hs.inv hm (msStep_ext_inv hs.inv hm hst03 hext4)
            (msStep_weaken_add1 (msStep_weaken_add1 hst5))) (msStep_weaken_add1 hst6))
          (by simpa using hm6) fun _ => ⟨eE, he6⟩
  dsimp only [recKAfterAppType]
  ecallC hs.expr.getAppFn_ok hm2 happTy (rcReachMs_self_add1 R_env _ H2 appType)
    fun appTypeI hRati hati => ?_
  refine msRecIsInductConst hs hm2 hiv2 (rcReachMs_add1 (rcReachMs_add1 hRiv2)) hati hRati
    (hRetOrig H2 m2 hst02 hm2) ?_
  dsimp only [recKAfterIndConst]
  have hmemN : lean__tc_mk_nullary_cnstr ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemN
    (msRank1_mkNullaryCnstr hs hk hm2 hiv2 (rcReachMs_add1 (rcReachMs_add1 hRiv2)) happTy
      (rcReachMs_self_add1 R_env _ H2 appType) fun okN hvN nc errN H3 m3 hst3 hm3 hnc => ?_)
  have hst03 := msStep_trans_inv hs.inv hm hst02 (msStep_weaken_add1 (msStep_weaken_add1 hst3))
  cases okN
  · simp only [Bool.false_eq_true, ↓reduceIte, false_and] at hm3 ⊢
    ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 => by
      ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 =>
        hQ false 0#64 errN H5 m5 (msStep_trans_inv hs.inv hm
          (msStep_trans_inv hs.inv hm hst03 (msStep_weaken_add1 hst4)) hst5)
          (by simpa using hm5) fun h => by cases h
  · simp only [Bool.true_eq_false, ↓reduceIte, true_and] at hm3 ⊢
    cases hvN
    · simp only [Bool.false_eq_true, ↓reduceIte] at hm3 ⊢
      exact hRetOrig H3 m3 hst03 hm3
    · simp only [Bool.true_eq_false, ↓reduceIte] at hm3 ⊢
      obtain ⟨ncE, hncE⟩ := hnc rfl rfl
      refine msRecInferExt hs hcut (by decide) hk hm3 hncE (rcReachMs_self_add1 R_env _ H3 nc)
        (fun ec H4 m4 hst4 hm4 => by
          have hst04 := msStep_trans_inv hs.inv hm hst03
            (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst4)))
          ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 => by
            ecallC hs.inv.dec_ok hm5 fun _ H6 m6 hst6 hm6 => by
              ecallC hs.inv.dec_ok hm6 fun _ H7 m7 hst7 hm7 =>
                hQ false 0#64 ec H7 m7 (msStep_trans_inv hs.inv hm
                  (msStep_trans_inv hs.inv hm (msStep_trans_inv hs.inv hm hst04
                    (msStep_weaken_add1 (msStep_weaken_add1 hst5)))
                    (msStep_weaken_add1 hst6)) hst7) (by simpa using hm7) fun h => by cases h)
        fun newTy newTyE H4 m4 hst4 hm4 hnewTy => ?_
      have hst24 := msStep_trans_inv hs.inv hm2 hst3 (msStep_weaken_add1 hst4)
      have hst04 := msStep_trans_inv hs.inv hm hst02 (msStep_weaken_add1 (msStep_weaken_add1 hst24))
      have happ4 := liveExprIn_msStep hst24 (rcReachMs_self_add1 R_env _ H2 appType) happTy
      have hRapp4 : RcReachMs R_env (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R eTy) appType) nc) newTy)
          H4 appType := rcReachMs_add1 (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H4 appType))
      refine msRecIsDefEqExt hs hcut (by decide) hk hm4 happ4 hRapp4 hnewTy
        (rcReachMs_self_add1 R_env _ H4 newTy)
        (fun ec H5 m5 hst5 hm5 => by
          have hst05 := msStep_trans_inv hs.inv hm hst04
            (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst5))))
          ecallC hs.inv.dec_ok hm5 fun _ H6 m6 hst6 hm6 => by
            ecallC hs.inv.dec_ok hm6 fun _ H7 m7 hst7 hm7 => by
              ecallC hs.inv.dec_ok hm7 fun _ H8 m8 hst8 hm8 => by
                ecallC hs.inv.dec_ok hm8 fun _ H9 m9 hst9 hm9 =>
                  hQ false 0#64 ec H9 m9 (msStep_trans_inv hs.inv hm
                    (msStep_trans_inv hs.inv hm (msStep_trans_inv hs.inv hm
                      (msStep_trans_inv hs.inv hm hst05
                        (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst6))))
                      (msStep_weaken_add1 (msStep_weaken_add1 hst7)))
                      (msStep_weaken_add1 hst8)) hst9) (by simpa using hm9) fun h => by cases h)
        fun deq H5 m5 hst5 hm5 => ?_
      have hst05 := msStep_trans_inv hs.inv hm hst04
        (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst5))))
      cases deq
      · simp only [↓reduceIte]
        have he5 := liveExprIn_msStep hst05 hRe he
        ecallC hs.inv.inc_ok hm5 (liveExprIn_liveObjAtH he5) fun H6 m6 hext6 hm6 => ?_
        have hm6a := hs.inv.inv_R_eq (rcAdd1_comm_c _ newTy e) hm6
        ecallC hs.inv.dec_ok hm6a fun _ H7 m7 hst7 hm7 => by
          have hm7a := hs.inv.inv_R_eq (rcAdd1_comm_c _ nc e) hm7
          ecallC hs.inv.dec_ok hm7a fun _ H8 m8 hst8 hm8 => by
            have hm8a := hs.inv.inv_R_eq (rcAdd1_comm_c _ appType e) hm8
            ecallC hs.inv.dec_ok hm8a fun _ H9 m9 hst9 hm9 => by
              have hm9a := hs.inv.inv_R_eq (rcAdd1_comm_c R eTy e) hm9
              ecallC hs.inv.dec_ok hm9a fun _ H10 m10 hst10 hm10 =>
                have he7 := liveExprIn_msStep hst7 (rcReachMs_self_add1 R_env _ H6 e)
                  (liveExprIn_mono hext6.1 he5)
                have he8 := liveExprIn_msStep hst8 (rcReachMs_self_add1 R_env _ H7 e) he7
                have he9 := liveExprIn_msStep hst9 (rcReachMs_self_add1 R_env _ H8 e) he8
                have he10 := liveExprIn_msStep hst10 (rcReachMs_self_add1 R_env R H9 e) he9
                hQ true e 0#32 H10 m10 (msStep_trans_inv hs.inv hm
                  (msStep_trans_inv hs.inv hm (msStep_trans_inv hs.inv hm
                    (msStep_trans_inv hs.inv hm (msStep_ext_inv hs.inv hm hst05 hext6)
                      (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1
                        (msStep_weaken_add1 hst7)))))
                    (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst8))))
                    (msStep_weaken_add1 (msStep_weaken_add1 hst9)))
                  (msStep_weaken_add1 hst10)) (by simpa using hm10) fun _ => ⟨eE, he10⟩
      · simp only [Bool.true_eq_false, ↓reduceIte]
        have hnc5 := liveExprIn_msStep
          (msStep_trans_inv hs.inv hm3 hst4 (msStep_weaken_add1 hst5))
          (rcReachMs_self_add1 R_env _ H3 nc) hncE
        ecallC hs.inv.dec_ok hm5 fun _ H6 m6 hst6 hm6 => by
          have hm6a := hs.inv.inv_R_eq (rcAdd1_comm_c (rcAdd1 R eTy) appType nc) hm6
          ecallC hs.inv.dec_ok hm6a fun _ H7 m7 hst7 hm7 => by
            have hm7a := hs.inv.inv_R_eq (rcAdd1_comm_c R eTy nc) hm7
            ecallC hs.inv.dec_ok hm7a fun _ H8 m8 hst8 hm8 =>
              have hnc6 := liveExprIn_msStep hst6 (rcReachMs_self_add1 R_env _ H5 nc) hnc5
              have hnc7 := liveExprIn_msStep hst7 (rcReachMs_self_add1 R_env _ H6 nc) hnc6
              have hnc8 := liveExprIn_msStep hst8 (rcReachMs_self_add1 R_env R H7 nc) hnc7
              hQ true nc 0#32 H8 m8 (msStep_trans_inv hs.inv hm
                (msStep_trans_inv hs.inv hm (msStep_trans_inv hs.inv hm hst05
                  (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst6))))
                  (msStep_weaken_add1 (msStep_weaken_add1 hst7)))
                (msStep_weaken_add1 hst8)) (by simpa using hm8) fun _ => ⟨ncE, hnc8⟩

theorem msRank4_toCnstrWhenStruct {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k inductVal iv e eE flags m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (hiv : LiveInductValIn H inductVal iv)
    (hRiv : RcReachMs R_env R H inductVal)
    (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_to_cnstr_when_structure" recT4i tExpE
      (rt, tc, inductVal, e, flags, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_to_cnstr_when_structure ∈ lkTcRecursorRemFns := by
    dsimp only [lkTcRecursorRemFns]; mlistC
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_recRem_intro (fn := lean__tc_to_cnstr_when_structure) hmem ?_
  change leanTcToCnstrWhenStructureSpec _ (rt, tc, inductVal, e, flags, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [leanTcToCnstrWhenStructureSpec]
  have hRetE : ∀ m1, invMs H R A F d k m1 →
      cInc (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) e
        (fun m'' => Q (true, e, 0#32, ()) m'') m1 := fun m1 hm1 => by
    ecallC hs.inv.inc_ok hm1 (liveExprIn_liveObjAtH he) fun H1 m2 hext1 hm2 =>
      hQ true e 0#32 H1 m2 (msStep_of_heapExt hext1) (by simpa using hm2)
        fun _ => ⟨eE, liveExprIn_mono hext1.1 he⟩
  ecallC hs.env.inductValHasEta_ok hm hiv fun heta => ?_; dsimp only
  by_cases hhe0 : heta = 0#32
  · rw [ite_eq_left hhe0]; exact hRetE m hm
  · rw [ite_eq_right hhe0]
    ecallC hs.expr.isCtorApp_ok hm he fun ica => ?_; dsimp only
    by_cases hica : ica ≠ 0#32
    · rw [ite_eq_left hica]; exact hRetE m hm
    · rw [ite_eq_right hica]
      refine msRecInferExt hs hcut (by decide) hk hm he hRe
        (fun ec H1 m1 hst1 hm1 =>
          hQ false 0#64 ec H1 m1 hst1 (by simpa using hm1) fun h => by cases h)
        fun eTy0 eTy0E H1 m1 hst1 hm1 heTy0 => ?_
      refine msRecWhnfMajor hs hcut hprev (by decide) hk hm1 heTy0
        (rcReachMs_self_add1 R_env R H1 eTy0)
        (fun ec H2 m2 hst2 hm2 => by
          ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 =>
            hQ false 0#64 ec H3 m3 (msStep_trans_inv hs.inv hm
              (msStep_trans_inv hs.inv hm hst1 (msStep_weaken_add1 hst2)) hst3)
              (by simpa using hm3) fun h => by cases h)
        fun eType eTypeE H2 m2 hst2 hm2 heType => ?_
      have hst02 := msStep_trans_inv hs.inv hm hst1 (msStep_weaken_add1 hst2)
      have hiv2 := liveInductValIn_msStep hst02 hRiv hiv
      have hRiv2 := rcReach_step_inv hs.inv hm hst02 hRiv
      have he2 := liveExprIn_msStep hst02 hRe he
      have hRe2 := rcReach_step_inv hs.inv hm hst02 hRe
      dsimp only [recStructAfterEType]
      ecallC hs.expr.getAppFn_ok hm2 heType (rcReachMs_self_add1 R_env _ H2 eType)
        fun fn hRfn hfn => ?_
      refine msRecIsInductConst hs hm2 hiv2 (rcReachMs_add1 (rcReachMs_add1 hRiv2)) hfn hRfn ?_ ?_
      · ecallC hs.inv.inc_ok hm2 (liveExprIn_liveObjAtH he2) fun H3 m3 hext3 hm3 => ?_
        have hm3a := hs.inv.inv_R_eq (rcAdd1_comm_c (rcAdd1 R eTy0) eType e) hm3
        ecallC hs.inv.dec_ok hm3a fun _ H4 m4 hst4 hm4 => by
          have hm4a := hs.inv.inv_R_eq (rcAdd1_comm_c R eTy0 e) hm4
          ecallC hs.inv.dec_ok hm4a fun _ H5 m5 hst5 hm5 =>
            have he4 := liveExprIn_msStep hst4 (rcReachMs_self_add1 R_env _ H3 e)
              (liveExprIn_mono hext3.1 he2)
            have he5 := liveExprIn_msStep hst5 (rcReachMs_self_add1 R_env R H4 e) he4
            hQ true e 0#32 H5 m5 (msStep_trans_inv hs.inv hm
              (msStep_trans_inv hs.inv hm (msStep_ext_inv hs.inv hm hst02 hext3)
                (msStep_weaken_add1 (msStep_weaken_add1 hst4))) (msStep_weaken_add1 hst5))
              (by simpa using hm5) fun _ => ⟨eE, he5⟩
      · have hmemE : lean__tc_expand_eta_struct ∈ lkTcFullRecMod.fns :=
          lkTcFullRecMod_mem_recRem (by dsimp only [lkTcRecursorRemFns]; mlistC)
        refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemE
          (msRank1_expandEtaStruct hs hk hm2 hiv2 (rcReachMs_add1 (rcReachMs_add1 hRiv2))
            heType (rcReachMs_self_add1 R_env _ H2 eType) he2 (rcReachMs_add1 (rcReachMs_add1 hRe2))
            fun ok r err H3 m3 hst3 hm3 hres => ?_)
        have hst03 :=
          msStep_trans_inv hs.inv hm hst02 (msStep_weaken_add1 (msStep_weaken_add1 hst3))
        cases ok
        · simp only [Bool.false_eq_true, ↓reduceIte] at hm3
          ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 => by
            ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 =>
              hQ false r err H5 m5 (msStep_trans_inv hs.inv hm
                (msStep_trans_inv hs.inv hm hst03 (msStep_weaken_add1 hst4)) hst5)
                (by simpa using hm5) fun h => by cases h
        · simp only [↓reduceIte] at hm3
          obtain ⟨rE, hrE⟩ := hres rfl
          have hm3a := hs.inv.inv_R_eq (rcAdd1_comm_c (rcAdd1 R eTy0) eType r) hm3
          ecallC hs.inv.dec_ok hm3a fun _ H4 m4 hst4 hm4 => by
            have hm4a := hs.inv.inv_R_eq (rcAdd1_comm_c R eTy0 r) hm4
            ecallC hs.inv.dec_ok hm4a fun _ H5 m5 hst5 hm5 =>
              have hr4 := liveExprIn_msStep hst4 (rcReachMs_self_add1 R_env _ H3 r) hrE
              have hr5 := liveExprIn_msStep hst5 (rcReachMs_self_add1 R_env R H4 r) hr4
              hQ true r err H5 m5 (msStep_trans_inv hs.inv hm
                (msStep_trans_inv hs.inv hm hst03
                  (msStep_weaken_add1 (msStep_weaken_add1 hst4))) (msStep_weaken_add1 hst5))
                (by simpa using hm5) fun _ => ⟨rE, hr5⟩

/-! ## 5. `lean__tc_inductive_reduce_rec`, `lk_tc_inductive_reduce_rec`,
`lean__tc_reduce_recursor`, `lk_tc_reduce_recursor` (Ranks 7–9) -/

private theorem msRecIndAfterRhs {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {n H R A F d k recVal rv recData recCapB recPtrs recSz majorIdx major majData majCapB majPtrs
      majSz ruleNf rhs0 rhsE m Q}
    (hm : invMs H (rcAdd1 (rcAdd1 R major) rhs0)
      (bufA (bufA A recData recCapB) majData majCapB)
      (bufF majData majCapB majPtrs (bufF recData recCapB recPtrs F)) d k m)
    (hrv : LiveRecValIn H recVal rv) (hRrv : RcReachMs R_env R H recVal)
    (hrhs : LiveExprIn H rhs0 rhsE)
    (hlenR : recPtrs.length = recSz.toNat) (hszRLe : recSz.toNat ≤ 0x01000000)
    (hrd0 : recData = 0#64 → recPtrs = []) (hrecTok : BufTok A recData recCapB recPtrs)
    (hmajEq : majorIdx.toNat = rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices)
    (hmajLt : majorIdx.toNat < recSz.toNat)
    (hlenM : majPtrs.length = majSz.toNat) (hszMLe : majSz.toNat ≤ 0x01000000)
    (hmd0 : majData = 0#64 → majPtrs = [])
    (hmajTok : BufTok (bufA A recData recCapB) majData majCapB majPtrs)
    (hnfLe : ruleNf.toNat ≤ majSz.toNat)
    (hrecP : ∀ p ∈ recPtrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env R H p)
    (hmajP : ∀ p ∈ majPtrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env (rcAdd1 R major) H p)
    (hFreeAll : ∀ ok hv r err H' m', MsStep R_env (rcAdd1 R major) H H' →
      invMs H' (if ok = true ∧ hv = true then rcAdd1 (rcAdd1 R major) r else rcAdd1 R major)
        (bufA (bufA A recData recCapB) majData majCapB)
        (bufF majData majCapB majPtrs (bufF recData recCapB recPtrs F)) d k m' →
      (ok = true → hv = true → ∃ rE, LiveExprIn H' r rE) →
      cCall0 (lkTcFullStepPrev Γext n) "lk_tc_u64_vec_free" t2 (rt, majData, ())
        (cDec (lkTcFullStepPrev Γext n) rt major
          (cCall0 (lkTcFullStepPrev Γext n) "lk_tc_u64_vec_free" t2 (rt, recData, ())
            (fun m'' => Q (ok, hv, r, err, ()) m''))) m') :
    recIndAfterRhs (lkTcFullStepPrev Γext n) rt tc recVal recData recSz majorIdx major majData
      majSz ruleNf rhs0 Q m := by
  dsimp only [recIndAfterRhs]
  have hRrv2 : RcReachMs R_env (rcAdd1 (rcAdd1 R major) rhs0) H recVal :=
    rcReachMs_add1 (rcReachMs_add1 hRrv)
  ecallC hs.env.recValNparams_ok hm hrv hRrv2 fun npR hnp _ => ?_
  ecallC hs.expr.natToU64Sat_ok hm hnp fun np hnpS => ?_
  ecallC hs.env.recValNmotives_ok hm hrv hRrv2 fun nmR hnm _ => ?_
  ecallC hs.expr.natToU64Sat_ok hm hnm fun nm hnmS => ?_
  ecallC hs.env.recValNminors_ok hm hrv hRrv2 fun nmiR hnmi _ => ?_
  ecallC hs.expr.natToU64Sat_ok hm hnmi fun nmi hnmiS => ?_
  have hnpEq : np.toNat = rv.numParams := hnpS (by omega)
  have hnmEq : nm.toNat = rv.numMotives := hnmS (by omega)
  have hnmiEq : nmi.toNat = rv.numMinors := hnmiS (by omega)
  have hpmm : (0#64 : BitVec 64).toNat + (np + nm + nmi).toNat ≤ recPtrs.length := by
    have h12 : (np + nm).toNat = np.toNat + nm.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have h123 : (np + nm + nmi).toNat = np.toNat + nm.toNat + nmi.toNat := by
      rw [BitVec.toNat_add, h12, Nat.mod_eq_of_lt (by omega)]
    rw [show (0#64 : BitVec 64).toNat = 0 from rfl, h123, hlenR]; omega
  have ⟨hmajTok0, hrecTok2⟩ := bufTok_swap hrecTok hmajTok
  have hmSw := hs.inv.inv_buf_swap hrecTok hmajTok hm
  have hrecP1 : ∀ p ∈ recPtrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env (rcAdd1 R major) H p :=
    fun p hp => let ⟨aE, haE, hRp⟩ := hrecP p hp; ⟨aE, haE, rcReachMs_add1 hRp⟩
  ecallC hs.expr.mkAppSlice_buf_ok hmSw hrd0 (by omega) hrhs hrecP1 hpmm
    fun r1 H1 m1 hst1 hm1 hr1 => ?_; dsimp only
  have hm1b := hs.inv.inv_buf_swap hmajTok0 hrecTok2 hm1
  by_cases hr10 : r1 = 0#64
  · rw [ite_eq_left hr10]; rw [ite_eq_left hr10] at hm1b
    exact msFail hs.inv hm1b (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H2 m2 hext2 hm2 => by
      ecallC hs.inv.dec_scalar_ok hm2 fun _ m3 hm3 =>
        hFreeAll false false 0#64 ec H2 m3
          (msStep_trans_le hs.inv (rc_le_add1 _ rhs0) hm hst1 (msStep_of_heapExt hext2))
          (by simpa using hm3) fun h => by cases h
  · rw [ite_eq_right hr10]; rw [ite_eq_right hr10] at hm1b
    obtain ⟨r1E, hr1E⟩ := hr1 hr10
    ecallC hs.inv.dec_scalar_ok hm1b fun _ m2 hm2 => ?_
    have hsubM : (majSz - ruleNf).toNat + ruleNf.toNat ≤ majPtrs.length := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), hlenM]; omega
    have hmajP1 : ∀ p ∈ majPtrs, ∃ aE, LiveExprIn H1 p aE ∧ RcReachMs R_env (rcAdd1 R major) H1 p :=
      fun p hp => let ⟨aE, haE, hRp⟩ := hmajP p hp
        ⟨aE, liveExprIn_msStep hst1 hRp haE, rcReach_step_le hs.inv (rc_le_add1 _ rhs0) hm hst1 hRp⟩
    ecallC hs.expr.mkAppSlice_buf_ok hm2 hmd0 (by omega) hr1E hmajP1 hsubM
      fun r2 H2 m3 hst2 hm3 hr2 => ?_; dsimp only
    have hst02 : MsStep R_env (rcAdd1 R major) H H2 :=
      msStep_trans_le hs.inv (rc_le_add1 _ rhs0) hm hst1 hst2
    by_cases hr20 : r2 = 0#64
    · rw [ite_eq_left hr20]; rw [ite_eq_left hr20] at hm3
      exact msFail hs.inv hm3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H3 m4 hext3 hm4 => by
        ecallC hs.inv.dec_scalar_ok hm4 fun _ m5 hm5 =>
          hFreeAll false false 0#64 ec H3 m5
            (msStep_trans_le hs.inv (rc_le_add1 _ rhs0) hm hst02 (msStep_of_heapExt hext3))
            (by simpa using hm5) fun h => by cases h
    · rw [ite_eq_right hr20]; rw [ite_eq_right hr20] at hm3
      obtain ⟨r2E, hr2E⟩ := hr2 hr20
      ecallC hs.inv.dec_scalar_ok hm3 fun _ m4 hm4 => ?_
      by_cases hrem : (majorIdx + 1#64).ult recSz = true
      · rw [ite_eq_left hrem]
        have hm1N : (majorIdx + 1#64).toNat = majorIdx.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hremLe :
            (majorIdx + 1#64).toNat + (recSz - majorIdx - 1#64).toNat ≤ recPtrs.length := by
          have hsub1 : (recSz - majorIdx).toNat = recSz.toNat - majorIdx.toNat :=
            BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
          have hsub2 : (recSz - majorIdx - 1#64).toNat = (recSz - majorIdx).toNat - 1 := by
            rw [BitVec.toNat_sub_of_le (by
              rw [BitVec.le_def, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega)]; rfl
          omega
        have hrecP2 : ∀ p ∈ recPtrs, ∃ aE, LiveExprIn H2 p aE ∧
            RcReachMs R_env (rcAdd1 R major) H2 p := fun p hp =>
          let ⟨aE, haE, hRp⟩ := hrecP1 p hp
          ⟨aE, liveExprIn_msStep hst02 hRp haE,
            rcReach_step_le hs.inv (rc_le_add1 _ rhs0) hm hst02 hRp⟩
        have hm4Sw := hs.inv.inv_buf_swap hrecTok hmajTok hm4
        ecallC hs.expr.mkAppSlice_buf_ok hm4Sw hrd0 (by omega) hr2E hrecP2 hremLe
          fun r3 H3 m5 hst3 hm5 hr3 => ?_; dsimp only
        have hm5b := hs.inv.inv_buf_swap hmajTok0 hrecTok2 hm5
        have hst03 := msStep_trans_le hs.inv (rc_le_add1 _ rhs0) hm hst02 hst3
        by_cases hr30 : r3 = 0#64
        · rw [ite_eq_left hr30]; rw [ite_eq_left hr30] at hm5b
          exact msFail hs.inv hm5b (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
            fun ec H4 m6 hext4 hm6 => by
              ecallC hs.inv.dec_scalar_ok hm6 fun _ m7 hm7 =>
                hFreeAll false false 0#64 ec H4 m7
                  (msStep_trans_le hs.inv (rc_le_add1 _ rhs0) hm hst03 (msStep_of_heapExt hext4))
                  (by simpa using hm7) fun h => by cases h
        · rw [ite_eq_right hr30]; rw [ite_eq_right hr30] at hm5b
          obtain ⟨r3E, hr3E⟩ := hr3 hr30
          ecallC hs.inv.dec_scalar_ok hm5b fun _ m6 hm6 =>
            hFreeAll true true r3 0#32 H3 m6 hst03 (by simpa using hm6) fun _ _ => ⟨r3E, hr3E⟩
      · rw [ite_eq_right hrem]
        exact hFreeAll true true r2 0#32 H2 m4 hst02 (by simpa using hm4) fun _ _ => ⟨r2E, hr2E⟩

private theorem msRecIndAfterNorm {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {n H R A F d k recFn recN recUs recInfo recCi recVal rv recData recCapB recPtrs recSz majorIdx
      major majE m Q}
    (hm : invMs H (rcAdd1 R major) (bufA A recData recCapB) (bufF recData recCapB recPtrs F) d k m)
    (hrf : LiveExprIn H recFn (.const recN recUs)) (hRrf : RcReachMs R_env R H recFn)
    (hrci : LiveCInfoIn H recInfo recCi) (hRrci : RcReachMs R_env R H recInfo)
    (hrv : LiveRecValIn H recVal rv) (hRrv : RcReachMs R_env R H recVal)
    (hmaj : LiveExprIn H major majE)
    (hlenR : recPtrs.length = recSz.toNat) (hszRLe : recSz.toNat ≤ 0x01000000)
    (hrd0 : recData = 0#64 → recPtrs = []) (hrecTok : BufTok A recData recCapB recPtrs)
    (hmajEq : majorIdx.toNat = rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices)
    (hmajLt : majorIdx.toNat < recSz.toNat)
    (hrecP : ∀ p ∈ recPtrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env R H p)
    (hFreeMaj : ∀ ok hv r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true ∧ hv = true then rcAdd1 (rcAdd1 R major) r else rcAdd1 R major)
        (bufA A recData recCapB) (bufF recData recCapB recPtrs F) d k m' →
      (ok = true → hv = true → ∃ rE, LiveExprIn H' r rE) →
      cDec (lkTcFullStepPrev Γext n) rt major
        (cCall0 (lkTcFullStepPrev Γext n) "lk_tc_u64_vec_free" t2 (rt, recData, ())
          (fun m'' => Q (ok, hv, r, err, ()) m'')) m') :
    recIndAfterNorm (lkTcFullStepPrev Γext n) rt tc recFn recInfo recVal recData recSz majorIdx
      major Q m := by
  dsimp only [recIndAfterNorm]
  ecallC hs.env.getRecRuleFor_ok hm hrv (rcReachMs_add1 hRrv) hmaj fun rule hrule => ?_; dsimp only
  by_cases hrl0 : rule = 0#64
  · rw [ite_eq_left hrl0]
    exact hFreeMaj true false 0#64 0#32 H m (msStep_refl _ _ H) (by simpa using hm)
      fun _ h => by cases h
  · rw [ite_eq_right hrl0]; obtain ⟨rl, hrlL, hRrl⟩ := hrule hrl0
    refine msCollectAppArgs hs hm hmaj (rcReachMs_self_add1 R_env R H major)
      (fun m1 hm1 => by
        dsimp only [recIndAfterMajorArgs]; rw [ite_eq_left rfl]
        exact msFail hs.inv hm1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H1 m2 hext1 hm2 => by
          have hm2b : invMs H1 (rcAdd1 R major)
              (bufA (bufA A recData recCapB) 0#64 0)
              (bufF 0#64 0 [] (bufF recData recCapB recPtrs F)) d k m2 := by
            simpa [bufA, bufF] using hm2
          ecallC hs.vl.u64VecFree_ok (bufTok_zero _) hm2b fun m3 hm3 =>
            hFreeMaj false false 0#64 ec H1 m3 (msStep_of_heapExt hext1) (by simpa using hm3)
              fun h => by cases h)
      fun majData majSz majHd _ majCapB majPtrs m1 hmh0 hlenM hszMLe hmd0 hmajTok _ _ hmajP
          hm1 => ?_
    dsimp only [recIndAfterMajorArgs]; rw [ite_eq_right hmh0]
    have hFreeAll : ∀ ok hv r err H' m', MsStep R_env (rcAdd1 R major) H H' →
        invMs H' (if ok = true ∧ hv = true then rcAdd1 (rcAdd1 R major) r else rcAdd1 R major)
          (bufA (bufA A recData recCapB) majData majCapB)
          (bufF majData majCapB majPtrs (bufF recData recCapB recPtrs F)) d k m' →
        (ok = true → hv = true → ∃ rE, LiveExprIn H' r rE) →
        cCall0 (lkTcFullStepPrev Γext n) "lk_tc_u64_vec_free" t2 (rt, majData, ())
          (cDec (lkTcFullStepPrev Γext n) rt major
            (cCall0 (lkTcFullStepPrev Γext n) "lk_tc_u64_vec_free" t2 (rt, recData, ())
              (fun m'' => Q (ok, hv, r, err, ()) m''))) m' := by
      intro ok hv r err H' m' hst' hm' hres'
      ecallC hs.vl.u64VecFree_ok (bufTok_of_imp hmajTok) hm' fun m'' hm'' =>
        hFreeMaj ok hv r err H' m'' (msStep_weaken_add1 hst') hm'' hres'
    ecallC hs.env.recRuleNfields_ok hm1 hrlL hRrl fun rfRaw hrfRaw _ => ?_
    ecallC hs.expr.natToU64Sat_ok hm1 hrfRaw fun ruleNf _ => ?_; dsimp only
    by_cases hltNf : majSz.ult ruleNf = true
    · rw [ite_eq_left hltNf]
      exact hFreeAll true false 0#64 0#32 H m1 (msStep_refl _ _ H) (by simpa using hm1)
        fun _ h => by cases h
    · rw [ite_eq_right hltNf]
      have hnfLe : ruleNf.toNat ≤ majSz.toNat := by
        simp only [BitVec.ult, decide_eq_true_eq] at hltNf; omega
      refine cgetConst1 hs.inv hm1 hrf (rcReachMs_add1 hRrf) fun recUsP hRrecUs hrecUs => ?_
      ecallC hs.env.cinfoLparams_ok hm1 hrci (rcReachMs_add1 hRrci)
        fun recLps hrecLps hRrecLps => ?_
      ecallC hs.env.listLength_lvls_ok hm1 hrecUs fun usLen => ?_
      ecallC hs.env.listLength_lps_ok hm1 hrecLps fun lpsLen => ?_; dsimp only
      by_cases hlenNe : usLen ≠ lpsLen
      · rw [ite_eq_left hlenNe]
        exact hFreeAll true false 0#64 0#32 H m1 (msStep_refl _ _ H) (by simpa using hm1)
          fun _ h => by cases h
      · rw [ite_eq_right hlenNe]
        obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv.inv_ptrs hm1
        refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
        ecallC hs.env.recRuleRhs_ok hm1 hrlL hRrl fun ruleRhs hruleRhs hRruleRhs => ?_
        ecallC hs.expr.instLParams_ok hm1 hruleRhs hRruleRhs hrecLps hRrecLps hrecUs
          (liveExprIn_const_db hrf) hRrecUs
          fun rhsRaw H1 m2 hst1 hm2 hrhs => ?_
        refine msAdoptExpr hs.inv hm2
          (fun ec H2 m3 hext2 hm3 =>
            hFreeAll false false 0#64 ec H2 m3 (msStep_ext_inv hs.inv hm1 hst1 hext2)
              (by simpa using hm3) fun h => by cases h)
          fun hrhs0 hm2' => ?_
        obtain ⟨rhsE, hrhsE⟩ := hrhs hrhs0
        have hst1R := msStep_weaken_add1 hst1
        exact msRecIndAfterRhs hs hm2' (liveRecValIn_msStep hst1R hRrv hrv)
          (rcReach_step_le hs.inv (rc_le_add1 R major) hm1 hst1R hRrv) hrhsE hlenR hszRLe
          hrd0 hrecTok hmajEq hmajLt hlenM hszMLe (fun h => (hmd0 h).2.2)
          (bufTok_of_imp hmajTok) hnfLe
          (fun p hp => let ⟨aE, haE, hRp⟩ := hrecP p hp
            ⟨aE, liveExprIn_msStep hst1R hRp haE,
              rcReach_step_le hs.inv (rc_le_add1 R major) hm1 hst1R hRp⟩)
          (fun p hp => let ⟨aE, haE, hRp⟩ := hmajP p hp
            ⟨aE, liveExprIn_msStep hst1 hRp haE, rcReach_step_inv hs.inv hm1 hst1 hRp⟩)
          fun ok hv r err H' m' hst' hm' hres' =>
            hFreeAll ok hv r err H' m' (msStep_trans_inv hs.inv hm1 hst1 hst') hm' hres'

private theorem msRecIndAfterK {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k recFn recN recUs recInfo recCi recVal rv inductVal iv recData recCapB recPtrs
      recSz majorIdx flags major majE m Q} (hk : k ≤ fl)
    (hm : invMs H (rcAdd1 R major) (bufA A recData recCapB) (bufF recData recCapB recPtrs F) d k m)
    (hrf : LiveExprIn H recFn (.const recN recUs)) (hRrf : RcReachMs R_env R H recFn)
    (hrci : LiveCInfoIn H recInfo recCi) (hRrci : RcReachMs R_env R H recInfo)
    (hrv : LiveRecValIn H recVal rv) (hRrv : RcReachMs R_env R H recVal)
    (hiv : LiveInductValIn H inductVal iv) (hRiv : RcReachMs R_env R H inductVal)
    (hmaj : LiveExprIn H major majE)
    (hlenR : recPtrs.length = recSz.toNat) (hszRLe : recSz.toNat ≤ 0x01000000)
    (hrd0 : recData = 0#64 → recPtrs = []) (hrecTok : BufTok A recData recCapB recPtrs)
    (hmajEq : majorIdx.toNat = rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices)
    (hmajLt : majorIdx.toNat < recSz.toNat)
    (hrecP : ∀ p ∈ recPtrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env R H p)
    (hFreeRec : ∀ ok hv r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true ∧ hv = true then rcAdd1 R r else R)
        (bufA A recData recCapB) (bufF recData recCapB recPtrs F) d k m' →
      (ok = true → hv = true → ∃ rE, LiveExprIn H' r rE) →
      cCall0 (lkTcFullStepPrev Γext (kBudget M k 7 0 - 1)) "lk_tc_u64_vec_free" t2 (rt, recData, ())
        (fun m'' => Q (ok, hv, r, err, ()) m'') m') :
    recIndAfterK (lkTcFullStepPrev Γext (kBudget M k 7 0 - 1)) rt tc recFn recInfo recVal inductVal
      recData recSz majorIdx flags major Q m := by
  have hFreeMaj : ∀ {H1 m1 maj1 ok hv r err}, MsStep R_env R H H1 →
      invMs H1 (if ok = true ∧ hv = true then rcAdd1 (rcAdd1 R maj1) r else rcAdd1 R maj1)
        (bufA A recData recCapB) (bufF recData recCapB recPtrs F) d k m1 →
      (ok = true → hv = true → ∃ rE, LiveExprIn H1 r rE) →
      cDec (lkTcFullStepPrev Γext (kBudget M k 7 0 - 1)) rt maj1
        (cCall0 (lkTcFullStepPrev Γext (kBudget M k 7 0 - 1)) "lk_tc_u64_vec_free" t2
          (rt, recData, ()) (fun m'' => Q (ok, hv, r, err, ()) m'')) m1 := by
    intro H1 m1 maj1 ok hv r err hst01 hm1 hres
    by_cases hokv : ok = true ∧ hv = true
    · rw [ite_eq_left hokv] at hm1
      obtain ⟨rE, hrE⟩ := hres hokv.1 hokv.2
      have hm1c := hs.inv.inv_R_eq (rcAdd1_comm_c R maj1 r) hm1
      ecallC hs.inv.dec_ok hm1c fun _ H2 m2 hst2 hm2 =>
        hFreeRec ok hv r err H2 m2
          (msStep_trans_le hs.inv (rc_le_add1 R major) hm hst01 (msStep_weaken_add1 hst2))
          (by rw [ite_eq_left hokv]; exact hm2) fun _ _ =>
            ⟨rE, liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env R H1 r) hrE⟩
    · rw [ite_eq_right hokv] at hm1
      ecallC hs.inv.dec_ok hm1 fun _ H2 m2 hst2 hm2 =>
        hFreeRec ok hv r err H2 m2
          (msStep_trans_le hs.inv (rc_le_add1 R major) hm hst01 hst2)
          (by rw [ite_eq_right hokv]; exact hm2) fun h1 h2 => absurd ⟨h1, h2⟩ hokv
  have hGoNorm : ∀ {H1 m1 maj1 maj1E}, MsStep R_env R H H1 →
      invMs H1 (rcAdd1 R maj1) (bufA A recData recCapB) (bufF recData recCapB recPtrs F) d k m1 →
      LiveExprIn H1 maj1 maj1E →
      recIndAfterNorm (lkTcFullStepPrev Γext (kBudget M k 7 0 - 1)) rt tc recFn recInfo recVal
        recData recSz majorIdx maj1 Q m1 := fun {H1 m1 maj1 maj1E} hst01 hm1 hmaj1 =>
    msRecIndAfterNorm hs hm1 (liveExprIn_msStep hst01 hRrf hrf)
      (rcReach_step_le hs.inv (rc_le_add1 R major) hm hst01 hRrf)
      (liveCInfoIn_msStep hst01 hRrci hrci)
      (rcReach_step_le hs.inv (rc_le_add1 R major) hm hst01 hRrci)
      (liveRecValIn_msStep hst01 hRrv hrv)
      (rcReach_step_le hs.inv (rc_le_add1 R major) hm hst01 hRrv)
      hmaj1 hlenR hszRLe hrd0 hrecTok hmajEq hmajLt
      (fun p hp => let ⟨aE, haE, hRp⟩ := hrecP p hp
        ⟨aE, liveExprIn_msStep hst01 hRp haE,
          rcReach_step_le hs.inv (rc_le_add1 R major) hm hst01 hRp⟩)
      fun ok hv r err H' m' hst' hm' hres' =>
        hFreeMaj (msStep_trans_le hs.inv (rc_le_add1 R major) hm hst01 hst') hm' hres'
  have hGoWhnf : ∀ {H1 m1 maj1 maj1E}, MsStep R_env R H H1 →
      invMs H1 (rcAdd1 R maj1) (bufA A recData recCapB) (bufF recData recCapB recPtrs F) d k m1 →
      LiveExprIn H1 maj1 maj1E →
      recIndAfterWhnf (lkTcFullStepPrev Γext (kBudget M k 7 0 - 1)) rt tc recFn recInfo recVal
        inductVal recData recSz majorIdx flags maj1 Q m1 := by
    intro H1 m1 maj1 maj1E hst01 hm1 hmaj1
    dsimp only [recIndAfterWhnf]
    ecallC hs.inv.tag_expr_ok hm1 hmaj1 fun mt _ _ _ _ _ _ _ _ _ h9 _ _ _ => ?_; dsimp only
    by_cases hmt9 : mt = 9#32
    · rw [ite_eq_left hmt9]; obtain ⟨litV, rfl⟩ := h9 hmt9
      refine cgetLit hs.inv hm1 hmaj1 (rcReachMs_self_add1 R_env R H1 maj1) fun lv _ hlv => ?_
      ecallC hs.inv.tag_lit_ok hm1 hlv fun lt _ _ => ?_; dsimp only
      by_cases hlt0 : lt = 0#32
      · rw [ite_eq_left hlt0]
        obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv.inv_ptrs hm1
        refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
        ecallC hs.expr.natLitToCtor_ok hm1 hmaj1 (rcReachMs_self_add1 R_env R H1 maj1)
          fun ncRaw H2 m2 hst2 hm2 hnc => ?_
        have hst02 := msStep_trans_le hs.inv (rc_le_add1 R major) hm hst01 (msStep_weaken_add1 hst2)
        refine msAdoptExpr hs.inv hm2
          (fun ec H3 m3 hext3 hm3 =>
            hFreeMaj (msStep_trans_le hs.inv (rc_le_add1 R major) hm hst02
              (msStep_of_heapExt hext3))
              (by simpa using hm3) fun h => by cases h)
          fun hnc0 hm2' => ?_
        obtain ⟨ncE, hncE⟩ := hnc hnc0
        have hm2c := hs.inv.inv_R_eq (rcAdd1_comm_c R maj1 ncRaw) hm2'
        ecallC hs.inv.dec_ok hm2c fun _ H3 m3 hst3 hm3 => by
          ecallC hs.inv.dec_scalar_ok hm3 fun _ m4 hm4 =>
            hGoNorm (msStep_trans_le hs.inv (rc_le_add1 R major) hm hst02 (msStep_weaken_add1 hst3))
              hm4 (liveExprIn_msStep hst3 (rcReachMs_self_add1 R_env R H2 ncRaw) hncE)
      · rw [ite_eq_right hlt0]
        ecallC hs.expr.strLitToCtor_ok hm1 hmaj1 (rcReachMs_self_add1 R_env R H1 maj1)
          fun scRaw H2 m2 hst2 hm2 hsc => ?_
        have hst02 := msStep_trans_le hs.inv (rc_le_add1 R major) hm hst01 (msStep_weaken_add1 hst2)
        refine msAdoptExpr hs.inv hm2
          (fun ec H3 m3 hext3 hm3 =>
            hFreeMaj (msStep_trans_le hs.inv (rc_le_add1 R major) hm hst02
              (msStep_of_heapExt hext3))
              (by simpa using hm3) fun h => by cases h)
          fun hsc0 hm2' => ?_
        obtain ⟨scE, hscE⟩ := hsc hsc0
        refine msRecWhnfMajor hs hcut hprev (by decide) hk hm2' hscE
          (rcReachMs_self_add1 R_env _ H2 scRaw)
          (fun ec H3 m3 hst3 hm3 => by
            ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 =>
              hFreeMaj (msStep_trans_le hs.inv (rc_le_add1 R major) hm
                (msStep_trans_le hs.inv (rc_le_add1 R major) hm hst02
                  (msStep_weaken_add1 (msStep_weaken_add1 hst3))) (msStep_weaken_add1 hst4))
                (by simpa using hm4) fun h => by cases h)
          fun wsc wscE H3 m3 hst3 hm3 hwsc => ?_
        have hst03 := msStep_trans_le hs.inv (rc_le_add1 R major) hm hst02
          (msStep_weaken_add1 (msStep_weaken_add1 hst3))
        have hm3a := hs.inv.inv_R_eq (rcAdd1_rot3_c R maj1 scRaw wsc) hm3
        ecallC hs.inv.dec_ok hm3a fun _ H4 m4 hst4 hm4 => by
          ecallC hs.inv.dec_scalar_ok hm4 fun _ m5 hm5 => by
            ecallC hs.inv.dec_ok hm5 fun _ H5 m6 hst5 hm6 =>
              have hwsc4 := liveExprIn_msStep hst4
                (rcReachMs_add1 (rcReachMs_self_add1 R_env R H3 wsc)) hwsc
              have hwsc5 := liveExprIn_msStep hst5 (rcReachMs_self_add1 R_env R H4 wsc) hwsc4
              hGoNorm (msStep_trans_le hs.inv (rc_le_add1 R major) hm
                (msStep_trans_le hs.inv (rc_le_add1 R major) hm hst03
                  (msStep_weaken_add1 (msStep_weaken_add1 hst4))) (msStep_weaken_add1 hst5))
                hm6 hwsc5
    · rw [ite_eq_right hmt9]
      have hmemS : lean__tc_to_cnstr_when_structure ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_recRem (by dsimp only [lkTcRecursorRemFns]; mlistC)
      refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemS
        (msRank4_toCnstrWhenStruct hs hcut hprev hk hm1
          (liveInductValIn_msStep hst01 hRiv hiv)
          (rcReachMs_add1 (rcReach_step_le hs.inv (rc_le_add1 R major) hm hst01 hRiv))
          hmaj1 (rcReachMs_self_add1 R_env R H1 maj1) fun okS sm errS H2 m2 hst2 hm2 hsm => ?_)
      have hst02 := msStep_trans_le hs.inv (rc_le_add1 R major) hm hst01 (msStep_weaken_add1 hst2)
      cases okS
      · simp only [Bool.false_eq_true, ↓reduceIte] at hm2 ⊢
        exact hFreeMaj hst02 (by simpa using hm2) fun h => by cases h
      · simp only [Bool.true_eq_false, ↓reduceIte] at hm2 ⊢
        obtain ⟨smE, hsmE⟩ := hsm rfl
        have hm2c := hs.inv.inv_R_eq (rcAdd1_comm_c R maj1 sm) hm2
        ecallC hs.inv.dec_ok hm2c fun _ H3 m3 hst3 hm3 => by
          ecallC hs.inv.dec_scalar_ok hm3 fun _ m4 hm4 =>
            hGoNorm (msStep_trans_le hs.inv (rc_le_add1 R major) hm hst02 (msStep_weaken_add1 hst3))
              hm4 (liveExprIn_msStep hst3 (rcReachMs_self_add1 R_env R H2 sm) hsmE)
  dsimp only [recIndAfterK]
  refine msRecInferExt hs hcut (by decide) hk hm hmaj (rcReachMs_self_add1 R_env R H major)
    (fun ec H1 m1 hst1 hm1 => hFreeMaj (msStep_weaken_add1 hst1) (by simpa using hm1)
      fun h => by cases h)
    fun mty mtyE H1 m1 hst1 hm1 hmty => ?_
  refine msRecIsPropExt hs hcut hprev (by decide) hk hm1 hmty (rcReachMs_self_add1 R_env _ H1 mty)
    (fun ec H2 m2 hst2 hm2 => by
      ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 =>
        hFreeMaj (msStep_trans_le hs.inv (rc_le_add1 R major) hm
          (msStep_trans_le hs.inv (rc_le_add1 R major) hm
            (msStep_weaken_add1 hst1) (msStep_weaken_add1 (msStep_weaken_add1 hst2)))
          (msStep_weaken_add1 hst3)) (by simpa using hm3) fun h => by cases h)
    fun isP H2 m2 hst2 hm2 => ?_
  have hst02M : MsStep R_env (rcAdd1 R major) H H2 :=
    msStep_trans_inv hs.inv hm hst1 (msStep_weaken_add1 hst2)
  cases isP
  · simp only [↓reduceIte]
    have hmaj2 := liveExprIn_msStep hst02M (rcReachMs_self_add1 R_env R H major) hmaj
    refine msRecWhnfMajor hs hcut hprev (by decide) hk hm2 hmaj2
      (rcReachMs_add1 (rcReachMs_self_add1 R_env R H2 major))
      (fun ec H3 m3 hst3 hm3 => by
        ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 =>
          hFreeMaj (msStep_trans_le hs.inv (rc_le_add1 R major) hm
            (msStep_trans_le hs.inv (rc_le_add1 R major) hm (msStep_weaken_add1 hst02M)
              (msStep_weaken_add1 (msStep_weaken_add1 hst3))) (msStep_weaken_add1 hst4))
            (by simpa using hm4) fun h => by cases h)
      fun wm wmE H3 m3 hst3 hm3 hwm => ?_
    have hst03 := msStep_trans_le hs.inv (rc_le_add1 R major) hm (msStep_weaken_add1 hst02M)
      (msStep_weaken_add1 (msStep_weaken_add1 hst3))
    have hm3a := hs.inv.inv_R_eq (rcAdd1_rot3_c R major mty wm) hm3
    ecallC hs.inv.dec_ok hm3a fun _ H4 m4 hst4 hm4 => by
      ecallC hs.inv.dec_scalar_ok hm4 fun _ m5 hm5 => by
        ecallC hs.inv.dec_ok hm5 fun _ H5 m6 hst5 hm6 =>
          have hwm4 := liveExprIn_msStep hst4
            (rcReachMs_add1 (rcReachMs_self_add1 R_env R H3 wm)) hwm
          have hwm5 := liveExprIn_msStep hst5 (rcReachMs_self_add1 R_env R H4 wm) hwm4
          hGoWhnf (msStep_trans_le hs.inv (rc_le_add1 R major) hm
            (msStep_trans_le hs.inv (rc_le_add1 R major) hm hst03
              (msStep_weaken_add1 (msStep_weaken_add1 hst4))) (msStep_weaken_add1 hst5)) hm6 hwm5
  · simp only [Bool.true_eq_false, ↓reduceIte]
    ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 =>
      have hst03M := msStep_trans_inv hs.inv hm hst02M hst3
      hGoWhnf (msStep_weaken_add1 hst03M) hm3
        (liveExprIn_msStep hst03M (rcReachMs_self_add1 R_env R H major) hmaj)

theorem msRank7_inductRec {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k e eE cr cp m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ ok hv r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true ∧ hv = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → hv = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 7 0) "lean__tc_inductive_reduce_rec" t3bb tExpOE
      (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_inductive_reduce_rec ∈ lkTcRecursorRemFns := by
    dsimp only [lkTcRecursorRemFns]; mlistC
  have hpos := kBudget_pos M k 7 0
  rw [show kBudget M k 7 0 = (kBudget M k 7 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_recRem_intro (fn := lean__tc_inductive_reduce_rec) hmem ?_
  change leanTcInductiveReduceRecSpec _ (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcInductiveReduceRecSpec]
  ecallC hs.expr.getAppFn_ok hm he hRe fun recFn hRrf hrf => ?_
  ecallC hs.inv.tag_expr_ok hm hrf fun ft _ _ _ _ h4 _ _ _ _ _ _ _ _ => ?_; dsimp only
  by_cases hft4 : ft ≠ 4#32
  · rw [ite_eq_left hft4]
    exact hQ true false 0#64 0#32 H m (msStep_refl _ _ H) (by simpa using hm) fun _ h => by cases h
  · rw [ite_eq_right hft4]; obtain ⟨recN, recUs, hrfEq⟩ := h4 (Decidable.of_not_not hft4)
    rw [hrfEq] at hrf
    refine cgetConst0 hs.inv hm hrf hRrf fun recNm _ hrecN => ?_
    obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩, ⟨R3, h3⟩, ⟨envP, R4, h4, henv0⟩⟩ := hs.inv.inv_ptrs hm
    refine ⟨st, R1, h1, envP, R4, h4, ?_⟩; dsimp only
    rw [ite_eq_left henv0]; refine ⟨rt, R2, h2, pool, R3, h3, ?_⟩
    ecallC hs.env.envFind_ok hm ⟨R4, h4⟩ hrecN fun recInfo hrecInfo => ?_
    dsimp only [recIndAfterRecInfo]
    by_cases hri0 : recInfo = 0#64
    · rw [ite_eq_left hri0]
      exact hQ true false 0#64 0#32 H m (msStep_refl _ _ H) (by simpa using hm)
        fun _ h => by cases h
    · rw [ite_eq_right hri0]; obtain ⟨recCi, hrecCi, hRrecCi, hrecArity⟩ := hrecInfo hri0
      ecallC hs.env.cinfoIsRec_ok hm hrecCi fun isRec hisRec => ?_; dsimp only
      by_cases hisRec0 : isRec = 0#32
      · rw [ite_eq_left hisRec0]
        exact hQ true false 0#64 0#32 H m (msStep_refl _ _ H) (by simpa using hm)
          fun _ h => by cases h
      · rw [ite_eq_right hisRec0]; obtain ⟨rv, rfl⟩ := hisRec hisRec0
        ecallC hs.env.cinfoVal_ok hm hrecCi hRrecCi fun recVal hRrv _ _ _ hrv => ?_; dsimp only
        have hrvL := hrv rv rfl
        ecallC hs.env.recValRules_ok hm hrvL hRrv fun rules _ _ => ?_; dsimp only
        by_cases hrl0 : rules = 0#64 ∨ (rules &&& 1#64) ≠ 0#64
        · rw [ite_eq_left hrl0]
          exact hQ true false 0#64 0#32 H m (msStep_refl _ _ H) (by simpa using hm)
            fun _ h => by cases h
        · rw [ite_eq_right hrl0]
          ecallC hs.env.recValMajorInduct_ok hm hrvL hRrv fun majIndNm majIndN hmajIndN => ?_
          refine msInferFindCinfo hs hm hmajIndN fun indCi hindCi => ?_
          dsimp only [recIndAfterIndCi]
          by_cases hici0 : indCi = 0#64
          · rw [ite_eq_left hici0]
            exact hQ true false 0#64 0#32 H m (msStep_refl _ _ H) (by simpa using hm)
              fun _ h => by cases h
          · rw [ite_eq_right hici0]; obtain ⟨indC, hindC, hRindC⟩ := hindCi hici0
            ecallC hs.env.cinfoIsInduct_ok hm hindC fun isInd hisInd => ?_; dsimp only
            by_cases hisInd0 : isInd = 0#32
            · rw [ite_eq_left hisInd0]
              exact hQ true false 0#64 0#32 H m (msStep_refl _ _ H) (by simpa using hm)
                fun _ h => by cases h
            · rw [ite_eq_right hisInd0]; obtain ⟨iv, rfl⟩ := hisInd hisInd0
              ecallC hs.env.cinfoVal_ok hm hindC hRindC
                fun inductVal hRiv _ hiv _ _ => ?_; dsimp only
              have hivL := hiv iv rfl
              ecallC hs.env.inductValHasLargeElim_ok hm hivL fun hle => ?_; dsimp only
              by_cases hle0 : hle = 0#32
              · rw [ite_eq_left hle0]
                exact hQ true false 0#64 0#32 H m (msStep_refl _ _ H) (by simpa using hm)
                  fun _ h => by cases h
              · rw [ite_eq_right hle0]
                refine msCollectAppArgs hs hm he hRe
                  (fun m1 hm1 => by
                    dsimp only [recIndAfterRecArgs]; rw [ite_eq_left rfl]
                    exact msFail hs.inv hm1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
                      fun ec H1 m2 hext1 hm2 => by
                        have hm2b : invMs H1 R (bufA A 0#64 0) (bufF 0#64 0 [] F) d k m2 := by
                          simpa [bufA, bufF] using hm2
                        ecallC hs.vl.u64VecFree_ok (bufTok_zero A) hm2b fun m3 hm3 =>
                          hQ false false 0#64 ec H1 m3 (msStep_of_heapExt hext1)
                            (by simpa using hm3) fun h => by cases h)
                  fun recData recSz recHd _ recCapB recPtrs m1 hrhd0 hlenR hszRLe hd0 hrecTok _ _
                    hrecP hm1 => ?_
                dsimp only [recIndAfterRecArgs]; rw [ite_eq_right hrhd0]
                have hFreeRec : ∀ ok hv r err H' m', MsStep R_env R H H' →
                    invMs H' (if ok = true ∧ hv = true then rcAdd1 R r else R)
                      (bufA A recData recCapB) (bufF recData recCapB recPtrs F) d k m' →
                    (ok = true → hv = true → ∃ rE, LiveExprIn H' r rE) →
                    cCall0 (lkTcFullStepPrev Γext (kBudget M k 7 0 - 1)) "lk_tc_u64_vec_free" t2
                      (rt, recData, ()) (fun m'' => Q (ok, hv, r, err, ()) m'') m' := by
                  intro ok hv r err H' m' hst' hm' hres'
                  ecallC hs.vl.u64VecFree_ok (bufTok_of_imp hrecTok) hm' fun m'' hm'' =>
                    hQ ok hv r err H' m'' hst' hm'' hres'
                ecallC hs.env.recValMajorIdx_ok hm1 hrvL fun majorIdx hmajEq0 => ?_; dsimp only
                have hmajEq := hmajEq0 (hrecArity rv rfl)
                by_cases hltM : majorIdx.ult recSz = false
                · rw [ite_eq_left hltM]
                  exact hFreeRec true false 0#64 0#32 H m1 (msStep_refl _ _ H)
                    (by simpa using hm1) fun _ h => by cases h
                · rw [ite_eq_right hltM]
                  have hmajLt : majorIdx.toNat < recSz.toNat := by
                    have : majorIdx.ult recSz = true := by cases h : majorIdx.ult recSz <;> simp_all
                    simp only [BitVec.ult, decide_eq_true_eq] at this; exact this
                  have hdNe : recData ≠ 0#64 := fun hz => by
                    have := (hd0 hz).1; rw [this] at hmajLt; simp at hmajLt
                  have hOff : recData + majorIdx * 8#64 =
                      recData + BitVec.ofNat 64 (majorIdx.toNat * 8) := by
                    rw [show majorIdx * 8#64 = BitVec.ofNat 64 (majorIdx.toNat * 8) by
                      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]]
                  dsimp only [recIndAfterFlags]
                  obtain ⟨Rm, hmm⟩ := hs.inv.inv_bufF_rd64 hm1 hdNe majorIdx.toNat
                    (by rw [hlenR]; exact hmajLt)
                  rw [← hOff] at hmm
                  refine ⟨recPtrs[majorIdx.toNat]'(by rw [hlenR]; exact hmajLt), Rm, hmm, ?_⟩
                  obtain ⟨maj0E, hmaj0E, _⟩ :=
                    hrecP _ (List.getElem_mem (by rw [hlenR]; exact hmajLt))
                  ecallC hs.inv.inc_ok hm1 (liveExprIn_liveObjAtH hmaj0E) fun H1 m2 hext1 hm2 => ?_
                  have hst01 : MsStep R_env R H H1 := msStep_of_heapExt hext1
                  have hrf1 := liveExprIn_mono hext1.1 hrf
                  have hRrf1 := rcReach_step_inv hs.inv hm1 hst01 hRrf
                  have hrci1 := liveCInfoIn_mono hext1.1 hrecCi
                  have hRrci1 := rcReach_step_inv hs.inv hm1 hst01 hRrecCi
                  have hrv1 := liveRecValIn_mono hext1.1 hrvL
                  have hRrv1 := rcReach_step_inv hs.inv hm1 hst01 hRrv
                  have hiv1 := liveInductValIn_mono hext1.1 hivL
                  have hRiv1 := rcReach_step_inv hs.inv hm1 hst01 hRiv
                  have hrecP1 : ∀ p ∈ recPtrs, ∃ aE, LiveExprIn H1 p aE ∧
                      RcReachMs R_env R H1 p := fun p hp =>
                    let ⟨aE, haE, hRp⟩ := hrecP p hp
                    ⟨aE, liveExprIn_mono hext1.1 haE, rcReach_step_inv hs.inv hm1 hst01 hRp⟩
                  ecallC hs.env.recValK_ok hm2 hrv1 fun isK => ?_; dsimp only
                  by_cases hisK0 : isK ≠ 0#32
                  · rw [ite_eq_left hisK0]
                    ecallC hs.env.recValNparams_ok hm2 hrv1 (rcReachMs_add1 hRrv1)
                      fun npR hnpR _ => ?_
                    ecallC hs.expr.natToU64Sat_ok hm2 hnpR fun nparams _ => ?_
                    have hmemK : lean__tc_to_cnstr_when_K ∈ lkTcFullRecMod.fns :=
                      lkTcFullRecMod_mem_recRem (by dsimp only [lkTcRecursorRemFns]; mlistC)
                    refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemK
                      (msRank4_toCnstrWhenK hs hcut hprev hk hm2 hiv1 (rcReachMs_add1 hRiv1)
                        (liveExprIn_mono hext1.1 hmaj0E) (rcReachMs_self_add1 R_env R H1 _)
                        fun okK mkV errK H2 m3 hst2 hm3 hmkV => ?_)
                    have hst02 := msStep_trans_inv hs.inv hm1 hst01 (msStep_weaken_add1 hst2)
                    cases okK
                    · simp only [Bool.false_eq_true, ↓reduceIte] at hm3 ⊢
                      ecallC hs.inv.dec_ok hm3 fun _ H3 m4 hst3 hm4 =>
                        hFreeRec false false 0#64 errK H3 m4
                          (msStep_trans_inv hs.inv hm1 hst02 hst3)
                          (by simpa using hm4) fun h => by cases h
                    · simp only [Bool.true_eq_false, ↓reduceIte] at hm3 ⊢
                      obtain ⟨mkVE, hmkVE⟩ := hmkV rfl
                      have hm3c := hs.inv.inv_R_eq (rcAdd1_comm_c R _ mkV) hm3
                      ecallC hs.inv.dec_ok hm3c fun _ H3 m4 hst3 hm4 => by
                        ecallC hs.inv.dec_scalar_ok hm4 fun _ m5 hm5 => ?_
                        have hst03 := msStep_trans_inv hs.inv hm1 hst02 (msStep_weaken_add1 hst3)
                        exact msRecIndAfterK hs hcut hprev hk hm5
                          (liveExprIn_msStep hst03 hRrf hrf)
                          (rcReach_step_inv hs.inv hm1 hst03 hRrf)
                          (liveCInfoIn_msStep hst03 hRrecCi hrecCi)
                          (rcReach_step_inv hs.inv hm1 hst03 hRrecCi)
                          (liveRecValIn_msStep hst03 hRrv hrvL)
                          (rcReach_step_inv hs.inv hm1 hst03 hRrv)
                          (liveInductValIn_msStep hst03 hRiv hivL)
                          (rcReach_step_inv hs.inv hm1 hst03 hRiv)
                          (liveExprIn_msStep hst3 (rcReachMs_self_add1 R_env R H2 mkV) hmkVE)
                          hlenR hszRLe (fun h => (hd0 h).2.2) (bufTok_of_imp hrecTok)
                          hmajEq hmajLt
                          (fun p hp => let ⟨aE, haE, hRp⟩ := hrecP p hp
                            ⟨aE, liveExprIn_msStep hst03 hRp haE,
                              rcReach_step_inv hs.inv hm1 hst03 hRp⟩)
                          fun ok hv r err H' m' hst' hm' hres' =>
                            hFreeRec ok hv r err H' m' (msStep_trans_inv hs.inv hm1 hst03 hst')
                              hm' hres'
                  · rw [ite_eq_right hisK0]
                    exact msRecIndAfterK hs hcut hprev hk hm2 hrf1 hRrf1 hrci1 hRrci1 hrv1 hRrv1
                      hiv1 hRiv1 (liveExprIn_mono hext1.1 hmaj0E) hlenR hszRLe
                      (fun h => (hd0 h).2.2) (bufTok_of_imp hrecTok) hmajEq hmajLt hrecP1
                      fun ok hv r err H' m' hst' hm' hres' =>
                        hFreeRec ok hv r err H' m'
                          (msStep_trans_inv hs.inv hm1 hst01 hst') hm' hres'

theorem msRank8_lkInductRec {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k e eE cr cp m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 8 0) "lk_tc_inductive_reduce_rec" t2ii t1
      (tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_inductive_reduce_rec ∈ lkTcRecursorRemFns := by
    dsimp only [lkTcRecursorRemFns]; mlistC
  have hpos := kBudget_pos M k 8 0
  rw [show kBudget M k 8 0 = (kBudget M k 8 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_recRem_intro (fn := lk_tc_inductive_reduce_rec) hmem ?_
  change lkTcInductiveReduceRecSpec _ (tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False)
  dsimp only [lkTcInductiveReduceRecSpec]
  exact msWrapExpOE (fn := lean__tc_inductive_reduce_rec) hs.inv
    (lkTcFullRecMod_mem_recRem (by dsimp only [lkTcRecursorRemFns]; mlistC))
    rfl rfl (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hm
    (fun _ h => msRank7_inductRec hs hcut hprev hk hm he hRe h) hQ

theorem msRank8_reduceRecursor {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k e eE cr cp m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ ok hv r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true ∧ hv = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → hv = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 8 0) "lean__tc_reduce_recursor" t3bb tExpOE
      (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_reduce_recursor ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 8 0
  rw [show kBudget M k 8 0 = (kBudget M k 8 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_reduce_recursor) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcReduceRecursorSpec]
  obtain ⟨⟨R1, h1⟩, _, _, ⟨envP, R4, h4, henvNe⟩⟩ := hs.inv.inv_ptrs hm
  refine ⟨st, R1, h1, envP, R4, h4, ?_⟩; dsimp only
  rw [ite_eq_left henvNe]
  have hmemI : lean__tc_inductive_reduce_rec ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_recRem (by dsimp only [lkTcRecursorRemFns]; mlistC)
  ecallC hs.env.isQuotInit_ok hm ⟨R4, h4⟩ fun qi => ?_; dsimp only
  by_cases hqi0 : qi ≠ 0#32
  · rw [ite_eq_left hqi0]
    have hmemQ : lean__tc_quot_reduce_rec ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
    refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemQ
      (msRank4_quotRec hs hcut hprev hk hm he hRe fun okQ hvQ qr errQ H1 m1 hst1 hm1 hqr => ?_)
    cases okQ
    · simp only [Bool.false_eq_true, ↓reduceIte, false_and] at hm1 ⊢
      exact hQ false false 0#64 errQ H1 m1 hst1 (by simpa using hm1) fun h => by cases h
    · simp only [Bool.true_eq_false, ↓reduceIte, true_and] at hm1 ⊢
      cases hvQ
      · simp only [Bool.false_eq_true, ↓reduceIte] at hm1 ⊢
        exact cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemI
          (msRank7_inductRec hs hcut hprev hk hm1 (liveExprIn_msStep hst1 hRe he)
            (rcReach_step_inv hs.inv hm hst1 hRe) fun ok hv r err H2 m2 hst2 hm2 hres =>
              hQ ok hv r err H2 m2 (msStep_trans_inv hs.inv hm hst1 hst2) hm2 hres)
      · simp only [↓reduceIte] at hm1 ⊢
        exact hQ true true qr 0#32 H1 m1 hst1 (by simpa using hm1) fun _ _ => hqr rfl rfl
  · rw [ite_eq_right hqi0]
    exact cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemI
      (msRank7_inductRec hs hcut hprev hk hm he hRe hQ)

theorem msRank9_lkReduceRecursor {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k e eE cr cp m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 9 0) "lk_tc_reduce_recursor" t2ii t1
      (tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_reduce_recursor ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 9 0
  rw [show kBudget M k 9 0 = (kBudget M k 9 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_reduce_recursor) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcReduceRecursorSpec]
  exact msWrapExpOE (fn := lean__tc_reduce_recursor) hs.inv
    (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC))
    rfl rfl (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hm
    (fun _ h => msRank8_reduceRecursor hs hcut hprev hk hm he hRe h) hQ

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 liveLevelsIn_liveObjAtH
#assert_std3 msRank4_quotRec
#assert_std3 msRank1_mkNullaryCnstr
#assert_std3 msRank1_expandEtaStruct
#assert_std3 msRank4_toCnstrWhenK
#assert_std3 msRank4_toCnstrWhenStruct
#assert_std3 msRank7_inductRec
#assert_std3 msRank8_lkInductRec
#assert_std3 msRank8_reduceRecursor
#assert_std3 msRank9_lkReduceRecursor

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermRec
