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
# Total Memory-Safe Termination of `DefEq.lean` Part 1 (`SingleFile/UnivTcTotalTermDefEq`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) Track `hSafe-A1` shard proving
total memory-safe termination for 9 `DefEq.lean` functions of `lkTcFullRecMod`:
`is_def_eq_offset`, `is_def_eq_binding`, `is_def_eq_app`, `is_def_eq_args`,
`try_unfold_proj_app`, `try_string_lit_expansion_core`, `quick_is_def_eq`,
`is_def_eq_proof_irrel`, and `try_eta_struct_core`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermDefEq

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
  (kBudget kBudget_pos kBudget_sub1_rank)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (rcAdd1 rc_le_add1 bufA bufF BufTok LiveCtorValIn liveCtorValIn_mono_on)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase (rcAddList)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  (LkHeapExt liveExprIn_liveObjAtH)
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
    throwError "SingleFile.UnivTcTotalTermDefEq leaked arch imports: {arch.toList}"

private theorem ext_mem_de (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩; rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact he

private theorem cCall_ext_de {Γext : Env} {n : Nat} {nm : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {cont : Post bs}
    (h : Γext nm as bs xs m cont (fun _ _ _ _ => False))
    (hex : (lkTcFullRecExterns.any fun e =>
      e.name == nm && Ty.listBeq e.as as && Ty.listBeq e.rs bs) = true) :
    cCall (lkTcFullStepPrev Γext n) nm as bs xs cont m :=
  cCall_fullRec_ext (ex := Extern.mk nm as bs) (ext_mem_de _ hex) h

local macro "ecallC" h:term : tactic =>
  `(tactic| (refine cCall_ext_de ($h) (by decide)))

local macro "mlistC" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

public section

/-! ## 1. Public Shared `DefEq` Combinators (`msHasEta`, `msExprEqv`, `msTcGetCinfo`) -/

theorem msTcGetCinfo {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {n H R A F d k nm nmN m onErr onOk} (hm : invMs H R A F d k m)
    (hnm : LiveNameIn H nm nmN)
    (hE : ∀ ec H' m', LkHeapExt H H' → invMs H' R A F d k m' → onErr ec m')
    (hO : ∀ ci cinfo, LiveCInfoIn H ci cinfo → RcReachMs R_env R H ci → onOk ci m) :
    mTcGetCinfo (lkTcFullStepPrev Γext n) tc nm onErr onOk m := by
  dsimp only [mTcGetCinfo]
  refine msTcFindCinfo hs hm hnm fun ci hci => ?_
  by_cases hci0 : ci = 0#64
  · rw [ite_eq_left hci0]
    exact msFail hs.inv hm (Or.inl rfl) (Or.inl rfl) (liveObj_of_name_c hnm) hE
  · rw [ite_eq_right hci0]
    obtain ⟨cinfo, hciL, hRci⟩ := hci hci0
    exact hO ci cinfo hciL hRci

theorem msHasEta {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {n H R A F d k nm nmN m onErr onOk} (hm : invMs H R A F d k m)
    (hnm : LiveNameIn H nm nmN)
    (hE : ∀ ec H' m', LkHeapExt H H' → invMs H' R A F d k m' → onErr ec m')
    (hO : ∀ hasE : Bool, onOk hasE m) :
    mTcHasEta (lkTcFullStepPrev Γext n) tc nm onErr onOk m := by
  dsimp only [mTcHasEta]
  refine msTcGetCinfo hs hm hnm hE fun ci cinfo hci hRci => ?_
  ecallC hs.env.cinfoIsInduct_ok hm hci fun isI hisI => ?_; dsimp only
  by_cases hisI0 : isI ≠ 0#32
  · rw [ite_eq_left hisI0]; obtain ⟨iv, rfl⟩ := hisI hisI0
    ecallC hs.env.cinfoVal_ok hm hci hRci fun ivP _ _ hiv _ _ => ?_
    ecallC hs.env.inductValHasEta_ok hm (hiv iv rfl) fun he => ?_
    exact hO (decide (he ≠ 0#32))
  · rw [ite_eq_right hisI0]; exact hO false

theorem msExprEqv {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {n H R A F d k a aE b bE m onErr onOk} (hm : invMs H R A F d k m)
    (ha : LiveExprIn H a aE) (hb : LiveExprIn H b bE)
    (hE : ∀ ec H' m', LkHeapExt H H' → invMs H' R A F d k m' → onErr ec m')
    (hO : ∀ eq : Bool, ∀ m', invMs H R A F d k m' → onOk eq m') :
    mTcExprEqv (lkTcFullStepPrev Γext n) rt tc a b onErr onOk m := by
  dsimp only [mTcExprEqv]
  by_cases hab : a = b
  · rw [ite_eq_left hab]; exact hO true m hm
  · rw [ite_eq_right hab]
    obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv.inv_ptrs hm
    refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
    ecallC hs.expr.exprEqv_ok hm ha hb fun eqv m1 hm1 => ?_; dsimp only
    by_cases heqv2 : eqv = 2#32
    · rw [ite_eq_left heqv2]; exact msFail hs.inv hm1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hE
    · rw [ite_eq_right heqv2]; exact hO (decide (eqv ≠ 0#32)) m1 hm1

/-! ## 2. `lean__tc_is_def_eq_offset` (Rank 1) -/

theorem msRank1_isDefEqOffset {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    {H R A F d k t s tE sE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (ht : LiveExprIn H t tE) (hRt : RcReachMs R_env R H t)
    (hsE : LiveExprIn H s sE) (hRs : RcReachMs R_env R H s)
    (hQ : ∀ ok r err H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_is_def_eq_offset" t4 tExpU
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_is_def_eq_offset ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_is_def_eq_offset) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcIsDefEqOffsetSpec]
  have hBody : ∀ m0, invMs H R A F d k m0 →
      leanTcOffsetBody (lkTcFullStepPrev Γext (kBudget M k 1 0 - 1)) rt tc t s Q m0 := by
    intro m0 hm0
    dsimp only [leanTcOffsetBody]
    ecallC hs.expr.isNatSucc_ok hm0 ht hRt fun rawPt H1 m1 hst1 hm1 hpt => ?_
    have hs1 := liveExprIn_msStep hst1 hRs hsE
    have hRs1 := rcReach_step_inv hs.inv hm0 hst1 hRs
    refine msAdoptTcOptRes hs.inv hm1
      (fun ec H2 m2 hst2 hm2 => hQ false 0#32 ec H2 m2 (msStep_trans_inv hs.inv hm0 hst1 hst2) hm2)
      (fun m2 hm2 => by
        ecallC hs.expr.isNatSucc_ok hm2 hs1 hRs1 fun rawPs H2 m3 hst2 hm3 hps => ?_
        have hst02 := msStep_trans_inv hs.inv hm0 hst1 hst2
        refine msAdoptTcOptRes hs.inv hm3
          (fun ec H3 m4 hst3 hm4 =>
            hQ false 0#32 ec H3 m4 (msStep_trans_inv hs.inv hm0 hst02 hst3) hm4)
          (fun m4 hm4 => hQ true 2#32 0#32 H2 m4 hst02 hm4)
          fun hps0 hm3' => by
            ecallC hs.inv.dec_ok hm3' fun _ H3 m4 hst3 hm4 =>
              hQ true 2#32 0#32 H3 m4 (msStep_trans_inv hs.inv hm0 hst02 hst3) hm4)
      fun hpt0 hm1' => ?_
    obtain ⟨ptE, hptE⟩ := hpt hpt0
    ecallC hs.expr.isNatSucc_ok hm1' hs1 (rcReachMs_add1 hRs1) fun rawPs H2 m2 hst2 hm2 hps => ?_
    have hst02 := msStep_trans_inv hs.inv hm0 hst1 (msStep_weaken_add1 hst2)
    refine msAdoptTcOptRes hs.inv hm2
      (fun ec H3 m3 hst3 hm3 => by
        ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 =>
          hQ false 0#32 ec H4 m4 (msStep_trans_inv hs.inv hm0
            (msStep_trans_inv hs.inv hm0 hst02 (msStep_weaken_add1 hst3)) hst4) hm4)
      (fun m3 hm3 => by
        ecallC hs.inv.dec_ok hm3 fun _ H3 m4 hst3 hm4 =>
          hQ true 2#32 0#32 H3 m4 (msStep_trans_inv hs.inv hm0 hst02 hst3) hm4)
      fun hps0 hm2' => ?_
    obtain ⟨psE, hpsE⟩ := hps hps0
    have hpt2 := liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env R H1 rawPt) hptE
    have hmemC : lean__tc_is_def_eq_core ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistC)
    refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemC
      (hcut.isDefEqCore_ok hk hm2' hpt2 (rcReachMs_add1 (rcReachMs_self_add1 R_env R H2 rawPt))
        hpsE (rcReachMs_self_add1 R_env _ H2 rawPs) fun ok eq err H3 m3 hst3 hm3 => ?_)
    have hst03 := msStep_trans_inv hs.inv hm0 hst02 (msStep_weaken_add1 (msStep_weaken_add1 hst3))
    cases ok
    · simp only [↓reduceIte]
      ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 => by
        ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 =>
          hQ false 0#32 err H5 m5 (msStep_trans_inv hs.inv hm0
            (msStep_trans_inv hs.inv hm0 hst03 (msStep_weaken_add1 hst4)) hst5) hm5
    · simp only [Bool.true_eq_false, ↓reduceIte]
      ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 => by
        ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 =>
          hQ true (if eq then 1#32 else 0#32) 0#32 H5 m5 (msStep_trans_inv hs.inv hm0
            (msStep_trans_inv hs.inv hm0 hst03 (msStep_weaken_add1 hst4)) hst5) hm5
  ecallC hs.expr.isNatZero_ok hm ht fun zt => ?_; dsimp only
  by_cases hzt0 : zt ≠ 0#32
  · rw [ite_eq_left hzt0]
    ecallC hs.expr.isNatZero_ok hm hsE fun zs => ?_; dsimp only
    by_cases hzs0 : zs ≠ 0#32
    · rw [ite_eq_left hzs0]; exact hQ true 1#32 0#32 H m (msStep_refl _ _ H) hm
    · rw [ite_eq_right hzs0]; exact hBody m hm
  · rw [ite_eq_right hzt0]; exact hBody m hm

/-! ## 3. `lean__tc_is_def_eq_args` & `lean__tc_is_def_eq_app` (Rank 2) -/

private theorem msDefEqArgsLoop_ok {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    {R A F d k Q} (hk : k ≤ fl) :
    ∀ (steps : Nat) {H t s tE sE m}, lkExprSize tE ≤ steps →
      invMs H R A F d k m → LiveExprIn H t tE → RcReachMs R_env R H t →
      LiveExprIn H s sE → RcReachMs R_env R H s →
      (∀ ok eq err H' m', MsStep R_env R H H' → invMs H' R A F d k m' → Q (ok, eq, err, ()) m') →
      leanTcDefEqArgsLoop (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) rt tc Q
        (steps + 1) t s m := by
  intro steps; induction steps with
  | zero =>
    intro _ _ _ tE _ _ hle; exact absurd hle (by have := lkExprSize_pos tE; omega)
  | succ steps ih =>
    intro H t s tE sE m hle hm ht hRt hsE hRs hQ
    dsimp only [leanTcDefEqArgsLoop]
    have hExit : ∀ m1, invMs H R A F d k m1 →
        cTag (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) t (fun tt m2 =>
          if tt ≠ 5#32 then
            cTag (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) s
              (fun ts m3 => Q (true, decide (ts ≠ 5#32), 0#32, ()) m3) m2
          else Q (true, false, 0#32, ()) m2) m1 := fun m1 hm1 => by
      ecallC hs.inv.tag_expr_ok hm1 ht fun tt _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_; dsimp only
      by_cases htt : tt ≠ 5#32
      · rw [ite_eq_left htt]
        ecallC hs.inv.tag_expr_ok hm1 hsE fun ts _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          hQ true (decide (ts ≠ 5#32)) 0#32 H m1 (msStep_refl _ _ H) hm1
      · rw [ite_eq_right htt]; exact hQ true false 0#32 H m1 (msStep_refl _ _ H) hm1
    ecallC hs.inv.tag_expr_ok hm ht fun tt _ _ _ _ _ h5t _ _ _ _ _ _ _ => ?_; dsimp only
    by_cases htt5 : tt = 5#32
    · rw [ite_eq_left htt5]; obtain ⟨tfE, taE, rfl⟩ := h5t htt5
      ecallC hs.inv.tag_expr_ok hm hsE fun ts _ _ _ _ _ h5s _ _ _ _ _ _ _ => ?_; dsimp only
      by_cases hts5 : ts = 5#32
      · rw [ite_eq_left hts5]; obtain ⟨sfE, saE, rfl⟩ := h5s hts5
        refine cgetApp1 hs.inv hm ht hRt fun ta hRta hta => ?_
        refine cgetApp1 hs.inv hm hsE hRs fun sa hRsa hsa => ?_
        have hmemD : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
          lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
        refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemD
          (msRank1_isDefEq hs.inv hcut hk hm hta hRta hsa hRsa fun ok eq err H1 m1 hst1 hm1 => ?_)
        cases ok
        · simp only [↓reduceIte]; exact hQ false false err H1 m1 hst1 hm1
        · simp only [Bool.true_eq_false, ↓reduceIte]
          cases eq
          · simp only [↓reduceIte]; exact hQ true false 0#32 H1 m1 hst1 hm1
          · simp only [Bool.true_eq_false, ↓reduceIte]
            have ht1 := liveExprIn_msStep hst1 hRt ht
            have hRt1 := rcReach_step_inv hs.inv hm hst1 hRt
            have hs1 := liveExprIn_msStep hst1 hRs hsE
            have hRs1 := rcReach_step_inv hs.inv hm hst1 hRs
            refine cgetApp0 hs.inv hm1 ht1 hRt1 fun tf hRtf htf => ?_
            refine cgetApp0 hs.inv hm1 hs1 hRs1 fun sf hRsf hsf => ?_
            exact ih (by unfold lkExprSize at hle; omega) hm1 htf hRtf hsf hRsf
              fun ok2 eq2 err2 H2 m2 hst2 hm2 =>
                hQ ok2 eq2 err2 H2 m2 (msStep_trans_inv hs.inv hm hst1 hst2) hm2
      · rw [ite_eq_right hts5]; exact hExit m hm
    · rw [ite_eq_right htt5]; exact hExit m hm

theorem msRank2_isDefEqArgs {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    {H R A F d k t s tE sE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (ht : LiveExprIn H t tE) (hRt : RcReachMs R_env R H t)
    (hsE : LiveExprIn H s sE) (hRs : RcReachMs R_env R H s)
    (hQ : ∀ ok eq err H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lean__tc_is_def_eq_args" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_is_def_eq_args ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 2 0
  rw [show kBudget M k 2 0 = (kBudget M k 2 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_is_def_eq_args) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcIsDefEqArgsSpec]
  exact ⟨lkExprSize tE + 1,
    msDefEqArgsLoop_ok hs hcut hk (lkExprSize tE) (Nat.le_refl _) hm ht hRt hsE hRs hQ⟩

private theorem msDefEqAppLoop_ok {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    {H0 R A F d k tData tCapB tPtrs tSz sData sCapB sPtrs freeRet} (hk : k ≤ fl)
    (htLen : tPtrs.length = tSz.toNat) (hsLen : sPtrs.length = tSz.toNat)
    (htLe : tSz.toNat ≤ 0x01000000)
    (ht0 : tData = 0#64 → tSz = 0#64) (hs0 : sData = 0#64 → tSz = 0#64)
    (htTok : BufTok A tData tCapB tPtrs) (hsTok : BufTok (bufA A tData tCapB) sData sCapB sPtrs)
    (hCh0 : ∀ {Ha Hb}, MsStep R_env R H0 Ha → MsStep R_env R Ha Hb → MsStep R_env R H0 Hb)
    (hFree : ∀ ok eq err H' m', MsStep R_env R H0 H' →
      invMs H' R (bufA (bufA A tData tCapB) sData sCapB)
        (bufF sData sCapB sPtrs (bufF tData tCapB tPtrs F)) d k m' →
      freeRet (ok, eq, err, ()) m') :
    ∀ (steps : Nat) {H i m}, tSz.toNat - i.toNat ≤ steps → i.toNat ≤ tSz.toNat →
      MsStep R_env R H0 H →
      invMs H R (bufA (bufA A tData tCapB) sData sCapB)
        (bufF sData sCapB sPtrs (bufF tData tCapB tPtrs F)) d k m →
      (∀ p ∈ tPtrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env R H p) →
      (∀ p ∈ sPtrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env R H p) →
      leanTcDefEqAppLoop (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1))
        rt tc tData tSz sData freeRet (steps + 1) i m := by
  intro steps; induction steps with
  | zero =>
    intro H i m hrem hle hst0 hm _ _
    dsimp only [leanTcDefEqAppLoop]
    have hult : i.ult tSz = false := by simp only [BitVec.ult, decide_eq_false_iff_not]; omega
    rw [ite_eq_right (by rw [hult]; decide)]
    exact hFree true true 0#32 H m hst0 hm
  | succ steps ih =>
    intro H i m hrem hle hst0 hm htP hsP
    dsimp only [leanTcDefEqAppLoop]
    by_cases hult : i.ult tSz = true
    · rw [ite_eq_left hult]
      have hilt : i.toNat < tSz.toNat := by
        simp only [BitVec.ult, decide_eq_true_eq] at hult; exact hult
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have htNe : tData ≠ 0#64 := fun hz => by have := ht0 hz; rw [this] at hilt; simp at hilt
      have hsNe : sData ≠ 0#64 := fun hz => by have := hs0 hz; rw [this] at hilt; simp at hilt
      have hOffT : tData + i * 8#64 = tData + BitVec.ofNat 64 (i.toNat * 8) := by
        rw [show i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]]
      have hOffS : sData + i * 8#64 = sData + BitVec.ofNat 64 (i.toNat * 8) := by
        rw [show i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]]
      have hmSw := hs.inv.inv_buf_swap htTok hsTok hm
      obtain ⟨Rt, hmt⟩ := hs.inv.inv_bufF_rd64 hmSw htNe i.toNat (by rw [htLen]; exact hilt)
      obtain ⟨Rs, hms⟩ := hs.inv.inv_bufF_rd64 hm hsNe i.toNat (by rw [hsLen]; exact hilt)
      rw [← hOffT] at hmt; rw [← hOffS] at hms
      refine ⟨tPtrs[i.toNat]'(by rw [htLen]; exact hilt), Rt, hmt,
        sPtrs[i.toNat]'(by rw [hsLen]; exact hilt), Rs, hms, ?_⟩
      obtain ⟨taE, htaE, hRta⟩ := htP _ (List.getElem_mem (by rw [htLen]; exact hilt))
      obtain ⟨saE, hsaE, hRsa⟩ := hsP _ (List.getElem_mem (by rw [hsLen]; exact hilt))
      have hmemD : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
      refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemD
        (msRank1_isDefEq hs.inv hcut hk hm htaE hRta hsaE hRsa fun ok eq err H1 m1 hst1 hm1 => ?_)
      have hst01 := hCh0 hst0 hst1
      cases ok
      · simp only [↓reduceIte]; exact hFree false false err H1 m1 hst01 hm1
      · simp only [Bool.true_eq_false, ↓reduceIte]
        cases eq
        · simp only [↓reduceIte]; exact hFree true false 0#32 H1 m1 hst01 hm1
        · simp only [Bool.true_eq_false, ↓reduceIte]
          exact ih (by omega) (by omega) hst01 hm1
            (fun p hp => let ⟨aE, haE, hRp⟩ := htP p hp
              ⟨aE, liveExprIn_msStep hst1 hRp haE, rcReach_step_inv hs.inv hm hst1 hRp⟩)
            fun p hp => let ⟨aE, haE, hRp⟩ := hsP p hp
              ⟨aE, liveExprIn_msStep hst1 hRp haE, rcReach_step_inv hs.inv hm hst1 hRp⟩
    · rw [ite_eq_right hult]; exact hFree true true 0#32 H m hst0 hm

theorem msRank2_isDefEqApp {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    {H R A F d k t s tE sE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (ht : LiveExprIn H t tE) (hRt : RcReachMs R_env R H t)
    (hsE : LiveExprIn H s sE) (hRs : RcReachMs R_env R H s)
    (hQ : ∀ ok eq err H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lean__tc_is_def_eq_app" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_is_def_eq_app ∈ lkTcDefEqExtFns := by dsimp only [lkTcDefEqExtFns]; mlistC
  have hpos := kBudget_pos M k 2 0
  rw [show kBudget M k 2 0 = (kBudget M k 2 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_is_def_eq_app) hmem ?_
  change leanTcIsDefEqAppSpec _ (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcIsDefEqAppSpec]
  ecallC hs.inv.tag_expr_ok hm ht fun tt _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_; dsimp only
  by_cases htt5 : tt ≠ 5#32
  · rw [ite_eq_left htt5]; exact hQ true false 0#32 H m (msStep_refl _ _ H) hm
  · rw [ite_eq_right htt5]
    ecallC hs.inv.tag_expr_ok hm hsE fun ts _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_; dsimp only
    by_cases hts5 : ts ≠ 5#32
    · rw [ite_eq_left hts5]; exact hQ true false 0#32 H m (msStep_refl _ _ H) hm
    · rw [ite_eq_right hts5]
      refine msCollectAppArgs hs hm ht hRt
        (fun m1 hm1 => by
          rw [ite_eq_left rfl]
          exact msFail hs.inv hm1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
            fun ec H1 m2 hext1 hm2 => by
            have hm2b : invMs H1 R (bufA (bufA A 0#64 0) 0#64 0)
                (bufF 0#64 0 [] (bufF 0#64 0 [] F)) d k m2 := by simpa [bufA, bufF] using hm2
            ecallC hs.vl.u64VecFree_ok (bufTok_zero _) hm2b fun m3 hm3 => by
              ecallC hs.vl.u64VecFree_ok (bufTok_zero _) hm3 fun m4 hm4 =>
                hQ false false ec H1 m4 (msStep_of_heapExt hext1) hm4)
        fun tData tSz tFn tFnE tCapB tPtrs m1 htf0 htLen htLe ht0 htTok htFn hRtFn htPtrs hm1 => ?_
      rw [ite_eq_right htf0]
      refine msCollectAppArgs hs hm1 hsE hRs
        (fun m2 hm2 => by
          rw [ite_eq_left rfl]
          exact msFail hs.inv hm2 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
            fun ec H1 m3 hext1 hm3 => by
            have hm3b : invMs H1 R (bufA (bufA A tData tCapB) 0#64 0)
                (bufF 0#64 0 [] (bufF tData tCapB tPtrs F)) d k m3 := by
              simpa [bufA, bufF] using hm3
            ecallC hs.vl.u64VecFree_ok (bufTok_zero _) hm3b fun m4 hm4 => by
              ecallC hs.vl.u64VecFree_ok (bufTok_of_imp htTok) hm4 fun m5 hm5 =>
                hQ false false ec H1 m5 (msStep_of_heapExt hext1) hm5)
        fun sData sSz sFn sFnE sCapB sPtrs m2 hsf0 hsLen _ hs0 hsTok hsFn hRsFn hsPtrs hm2 => ?_
      rw [ite_eq_right hsf0]
      have hFree : ∀ ok eq err H' m', MsStep R_env R H H' →
          invMs H' R (bufA (bufA A tData tCapB) sData sCapB)
            (bufF sData sCapB sPtrs (bufF tData tCapB tPtrs F)) d k m' →
          cCall0 (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1))
            "lk_tc_u64_vec_free" t2 (rt, sData, ())
            (cCall0 (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) "lk_tc_u64_vec_free" t2
              (rt, tData, ()) (fun m'' => Q (ok, eq, err, ()) m'')) m' := by
        intro ok eq err H' m' hst' hm'
        ecallC hs.vl.u64VecFree_ok (bufTok_of_imp hsTok) hm' fun m3 hm3 => by
          ecallC hs.vl.u64VecFree_ok (bufTok_of_imp htTok) hm3 fun m4 hm4 =>
            hQ ok eq err H' m4 hst' hm4
      have hmemD : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
      refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemD
        (msRank1_isDefEq hs.inv hcut hk hm2 htFn hRtFn hsFn hRsFn
          fun okF feq errF H1 m3 hst1 hm3 => ?_)
      cases okF
      · simp only [↓reduceIte]; exact hFree false false errF H1 m3 hst1 hm3
      · simp only [Bool.true_eq_false, ↓reduceIte]
        cases feq
        · simp only [↓reduceIte]; exact hFree true false 0#32 H1 m3 hst1 hm3
        · simp only [Bool.true_eq_false, ↓reduceIte]
          by_cases hszNe : tSz ≠ sSz
          · rw [ite_eq_left hszNe]; exact hFree true false 0#32 H1 m3 hst1 hm3
          · rw [ite_eq_right hszNe]
            have hszEq : tSz = sSz := Decidable.of_not_not hszNe
            have hCh0 : ∀ {Ha Hb}, MsStep R_env R H Ha → MsStep R_env R Ha Hb →
                MsStep R_env R H Hb :=
              fun h1 h2 => msStep_trans_inv hs.inv hm2 h1 h2
            exact ⟨tSz.toNat + 1, msDefEqAppLoop_ok hs hcut hk htLen (by rw [hszEq]; exact hsLen)
              htLe (fun h => (ht0 h).1) (fun h => by rw [hszEq]; exact (hs0 h).1)
              (bufTok_of_imp htTok) (bufTok_of_imp hsTok) hCh0 hFree
              tSz.toNat (by omega) (Nat.zero_le _) hst1 hm3
              (fun p hp => let ⟨aE, haE, hRp⟩ := htPtrs p hp
                ⟨aE, liveExprIn_msStep hst1 hRp haE, rcReach_step_inv hs.inv hm2 hst1 hRp⟩)
              fun p hp => let ⟨aE, haE, hRp⟩ := hsPtrs p hp
                ⟨aE, liveExprIn_msStep hst1 hRp haE, rcReach_step_inv hs.inv hm2 hst1 hRp⟩⟩

/-! ## 4. `lean__tc_is_def_eq_binding` (Rank 2) -/

private theorem msDefEqBindLoop_afterDom {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {H0 R0 A0 F0 sh sn kb steps A F d data sz cap capB ptrs t s tE sE sd sdE k}
    {Q : Post tExpB}
    (hCh0 : ∀ {Ha Hb}, MsStep R_env (rcAdd1 R0 sh) H0 Ha →
      MsStep R_env (rcAdd1 R0 sh) Ha Hb → MsStep R_env (rcAdd1 R0 sh) H0 Hb)
    (hClean : ∀ ok eq err {H1 d1 m1 d1p s1p c1p b1p ptrs1 A1 F1},
      MsStep R_env (rcAdd1 R0 sh) H0 H1 →
      ObjVecTok A0 F0 d1p s1p c1p b1p ptrs1 A1 F1 →
      invMs H1 (rcAddList (rcAdd1 R0 sh) ptrs1) A1 F1 d1 k m1 →
      leanTcBindClean (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) rt tc sh sn d1p s1p Q
        (ok, eq, err, ()) m1)
    (ih : ∀ {H A F d data sz cap capB ptrs t s tE sE first m},
      lkExprSize tE ≤ steps → MsStep R_env (rcAdd1 R0 sh) H0 H →
      ObjVecTok A0 F0 data sz cap capB ptrs A F →
      invMs H (rcAddList (rcAdd1 R0 sh) ptrs) A F d k m →
      LiveExprIn H t tE → RcReachMs R_env (rcAdd1 R0 sh) H t →
      LiveExprIn H s sE → RcReachMs R_env (rcAdd1 R0 sh) H s →
      (∀ p ∈ ptrs, ∃ fE, LiveExprIn H p fE) → (kb = 6#32 ∨ kb = 7#32) →
      (first = true → ((kb = 6#32 ∧ (∃ nm a b bi, tE = .lam nm a b bi) ∧
          (∃ nm a b bi, sE = .lam nm a b bi)) ∨
        (kb = 7#32 ∧ (∃ nm a b bi, tE = .forallE nm a b bi) ∧
          (∃ nm a b bi, sE = .forallE nm a b bi)))) →
      leanTcDefEqBindLoop (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1))
        rt tc st sh sn kb Q (steps + 1) data sz cap t s first m)
    (hle : lkExprSize tE ≤ steps + 1) (htok : ObjVecTok A0 F0 data sz cap capB ptrs A F)
    (hkb : kb = 6#32 ∨ kb = 7#32)
    (hPair : (∃ nm a b bi, tE = .lam nm a b bi) ∧ (∃ nm a b bi, sE = .lam nm a b bi) ∨
      (∃ nm a b bi, tE = .forallE nm a b bi) ∧ (∃ nm a b bi, sE = .forallE nm a b bi))
    {H2 m2 vst hasVst vstE} (hst02 : MsStep R_env (rcAdd1 R0 sh) H0 H2)
    (hm2 : invMs H2 (if hasVst = true then rcAdd1 (rcAddList (rcAdd1 R0 sh) ptrs) vst
      else rcAddList (rcAdd1 R0 sh) ptrs) A F d k m2)
    (hVst0 : hasVst = false → vst = 1#64) (hVstE : hasVst = true → LiveExprIn H2 vst vstE)
    (ht2 : LiveExprIn H2 t tE) (hRt2 : RcReachMs R_env (rcAdd1 R0 sh) H2 t)
    (hs2 : LiveExprIn H2 s sE) (hRs2 : RcReachMs R_env (rcAdd1 R0 sh) H2 s)
    (hsd2 : LiveExprIn H2 sd sdE) (hRsd2 : RcReachMs R_env (rcAdd1 R0 sh) H2 sd)
    (hptrs2 : ∀ p ∈ ptrs, ∃ fE, LiveExprIn H2 p fE) :
    cGet (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) t 2#32 (fun tb =>
      cGet (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) s 2#32 (fun sb =>
      let pushNext (d' s' c' vst' : BitVec 64) (m3 : Mem 64) : Prop :=
        cDec (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) rt vst'
          (leanTcDefEqBindLoop (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1))
            rt tc st sh sn kb Q (steps + 1) d' s' c' tb sb false) m3
      let doLoose (m3 : Mem 64) : Prop :=
        let mkFresh (vstF : BitVec 64) (m4 : Mem 64) : Prop :=
          cGet (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) s 0#32 (fun sNm =>
          cCall1 (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) "lk_expr_binder_info" t1 i32
            (s, ()) (fun sBi =>
          cCall1 (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) "lk_lctx_mk_cdecl_fresh"
            [i64, i64, i64, i64, i64, i32] i64 (rt, tc + 8#64, st + 24#64, sNm, vstF, sBi, ())
            (fun fvRaw => mAdoptExpr (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) tc fvRaw
              (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) rt vstF
                (leanTcBindClean (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1))
                  rt tc sh sn data sz Q (false, false, ec, ())))
              (fun fv => mObjVecPushExpr (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1))
                rt data sz cap fv (fun d' s' c' okP m5 =>
                  if okP = 0#32 then
                    mTcFailOom (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) tc (fun ec =>
                      cDec (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) rt vstF
                        (leanTcBindClean (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1))
                          rt tc sh sn d' s' Q (false, false, ec, ()))) m5
                  else pushNext d' s' c' vstF m5))))) m4
        if hasVst = true then mkFresh vst m3
        else cCall1 (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) "lk_expr_instantiate_rev"
          t4 i64 (rt, sd, sz, data, ()) (fun rawV =>
            mAdoptExpr (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) tc rawV
              (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) rt vst
                (leanTcBindClean (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1))
                  rt tc sh sn data sz Q (false, false, ec, ())))
              (fun vNew => cDec (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) rt vst
                (mkFresh vNew))) m3
      cCall1 (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) "lk_expr_has_loose_bvars" t1 i32
        (tb, ()) (fun htb m3 =>
        if htb ≠ 0#32 then doLoose m3
        else cCall1 (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) "lk_expr_has_loose_bvars"
          t1 i32 (sb, ()) (fun hsb m4 =>
          if hsb ≠ 0#32 then doLoose m4
          else cCall1 (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) "lk_tc_mk_dont_care"
            t1 i64 (rt, ()) (fun dcRaw =>
            mAdoptExpr (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) tc dcRaw
              (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) rt vst
                (leanTcBindClean (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1))
                  rt tc sh sn data sz Q (false, false, ec, ())))
              (fun dc => mObjVecPushExpr (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1))
                rt data sz cap dc (fun d' s' c' okP m5 =>
                  if okP = 0#32 then
                    mTcFailOom (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) tc (fun ec =>
                      cDec (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) rt vst
                        (leanTcBindClean (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1))
                          rt tc sh sn d' s' Q (false, false, ec, ()))) m5
                  else pushNext d' s' c' vst m5))) m4) m3))) m2 := by
  have hLeB : ∀ p, rcAdd1 R0 sh p ≤ rcAddList (rcAdd1 R0 sh) ptrs p := rcAddList_le _ ptrs
  let Rcur := if hasVst = true then rcAdd1 (rcAddList (rcAdd1 R0 sh) ptrs) vst
    else rcAddList (rcAdd1 R0 sh) ptrs
  have hLeC : ∀ p, rcAdd1 R0 sh p ≤ Rcur p := fun p => by
    dsimp only [Rcur]; cases hasVst
    · exact hLeB p
    · exact Nat.le_trans (hLeB p) (rc_le_add1 _ _ p)
  have hDecVst : ∀ {Hx Rx Ax Fx dx mx cont},
      invMs Hx (if hasVst = true then rcAdd1 Rx vst else Rx) Ax Fx dx k mx →
      (∀ Hy my, MsStep R_env Rx Hx Hy → invMs Hy Rx Ax Fx dx k my → cont my) →
      cDec (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) rt vst cont mx := by
    intro Hx Rx Ax Fx dx mx cont hmx hkD
    cases hasVst
    · simp only [Bool.false_eq_true, ↓reduceIte] at hmx; rw [hVst0 rfl]
      ecallC hs.inv.dec_scalar_ok hmx fun _ my hmy => hkD Hx my (msStep_refl _ _ Hx) hmy
    · simp only [↓reduceIte] at hmx
      ecallC hs.inv.dec_ok hmx fun _ Hy my hst hmy => hkD Hy my hst hmy
  have hGetB : ∀ {contB : BitVec 64 → BitVec 64 → Mem 64 → Prop},
      (∀ tb tbE sb sbE,
        (∀ R', RcReachMs R_env R' H2 t → RcReachMs R_env R' H2 tb) → LiveExprIn H2 tb tbE →
        (∀ R', RcReachMs R_env R' H2 s → RcReachMs R_env R' H2 sb) → LiveExprIn H2 sb sbE →
        lkExprSize tbE ≤ steps → contB tb sb m2) →
      cGet (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) t 2#32 (fun tb =>
        cGet (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) s 2#32 (contB tb)) m2 := by
    intro contB hkB
    rcases hPair with ⟨⟨n1, d1, b1, bi1, rfl⟩, ⟨n2, d2, b2, bi2, rfl⟩⟩ |
      ⟨⟨n1, d1, b1, bi1, rfl⟩, ⟨n2, d2, b2, bi2, rfl⟩⟩
    · exact cgetLam2 hs.inv hm2 ht2 (rcReachMs_mono_le hLeC hRt2) fun tb hRtb htb =>
        cgetLam2 hs.inv hm2 hs2 (rcReachMs_mono_le hLeC hRs2) fun sb hRsb hsb =>
          hkB tb b1 sb b2 hRtb htb hRsb hsb (by unfold lkExprSize at hle; omega)
    · exact cgetPi2 hs.inv hm2 ht2 (rcReachMs_mono_le hLeC hRt2) fun tb hRtb htb =>
        cgetPi2 hs.inv hm2 hs2 (rcReachMs_mono_le hLeC hRs2) fun sb hRsb hsb =>
          hkB tb b1 sb b2 hRtb htb hRsb hsb (by unfold lkExprSize at hle; omega)
  refine hGetB fun tb tbE sb sbE hRtb htb hRsb hsb htbLe => ?_
  have hRtb0 := hRtb (rcAdd1 R0 sh) hRt2
  have hRsb0 := hRsb (rcAdd1 R0 sh) hRs2
  have hDoLoose : ∀ m3, invMs H2 Rcur A F d k m3 →
      (let mkFresh (vstF : BitVec 64) (m4 : Mem 64) : Prop :=
        cGet (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) s 0#32 (fun sNm =>
        cCall1 (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) "lk_expr_binder_info" t1 i32
          (s, ()) (fun sBi =>
        cCall1 (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) "lk_lctx_mk_cdecl_fresh"
          [i64, i64, i64, i64, i64, i32] i64 (rt, tc + 8#64, st + 24#64, sNm, vstF, sBi, ())
          (fun fvRaw => mAdoptExpr (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) tc fvRaw
            (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) rt vstF
              (leanTcBindClean (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1))
                rt tc sh sn data sz Q (false, false, ec, ())))
            (fun fv => mObjVecPushExpr (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1))
              rt data sz cap fv (fun d' s' c' okP m5 =>
                if okP = 0#32 then
                  mTcFailOom (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) tc (fun ec =>
                    cDec (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) rt vstF
                      (leanTcBindClean (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1))
                        rt tc sh sn d' s' Q (false, false, ec, ()))) m5
                else cDec (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) rt vstF
                  (leanTcDefEqBindLoop (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1))
                    rt tc st sh sn kb Q (steps + 1) d' s' c' tb sb false) m5))))) m4
      if hasVst = true then mkFresh vst m3
      else cCall1 (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) "lk_expr_instantiate_rev"
        t4 i64 (rt, sd, sz, data, ()) (fun rawV =>
          mAdoptExpr (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) tc rawV
            (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) rt vst
              (leanTcBindClean (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1))
                rt tc sh sn data sz Q (false, false, ec, ())))
            (fun vNew => cDec (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) rt vst
              (mkFresh vNew))) m3) := by
    intro m3 hm3
    have hMkFresh : ∀ {H3 m4 vstF vstFE}, MsStep R_env (rcAdd1 R0 sh) H0 H3 →
        invMs H3 (rcAdd1 (rcAddList (rcAdd1 R0 sh) ptrs) vstF) A F d k m4 →
        LiveExprIn H3 vstF vstFE →
        LiveExprIn H3 s sE → RcReachMs R_env (rcAdd1 R0 sh) H3 s →
        LiveExprIn H3 tb tbE → RcReachMs R_env (rcAdd1 R0 sh) H3 tb →
        LiveExprIn H3 sb sbE → RcReachMs R_env (rcAdd1 R0 sh) H3 sb →
        (∀ p ∈ ptrs, ∃ fE, LiveExprIn H3 p fE) →
        cGet (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) s 0#32 (fun sNm =>
        cCall1 (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) "lk_expr_binder_info" t1 i32
          (s, ()) (fun sBi =>
        cCall1 (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) "lk_lctx_mk_cdecl_fresh"
          [i64, i64, i64, i64, i64, i32] i64 (rt, tc + 8#64, st + 24#64, sNm, vstF, sBi, ())
          (fun fvRaw => mAdoptExpr (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) tc fvRaw
            (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) rt vstF
              (leanTcBindClean (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1))
                rt tc sh sn data sz Q (false, false, ec, ())))
            (fun fv => mObjVecPushExpr (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1))
              rt data sz cap fv (fun d' s' c' okP m5 =>
                if okP = 0#32 then
                  mTcFailOom (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) tc (fun ec =>
                    cDec (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) rt vstF
                      (leanTcBindClean (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1))
                        rt tc sh sn d' s' Q (false, false, ec, ()))) m5
                else cDec (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) rt vstF
                  (leanTcDefEqBindLoop (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1))
                    rt tc st sh sn kb Q (steps + 1) d' s' c' tb sb false) m5))))) m4 := by
      intro H3 m4 vstF vstFE hst03 hm4 hvF hs3 hRs3 htb3 hRtb3 hsb3 hRsb3 hptrs3
      have hLe3 : ∀ p, rcAdd1 R0 sh p ≤ rcAdd1 (rcAddList (rcAdd1 R0 sh) ptrs) vstF p :=
        fun p => Nat.le_trans (hLeB p) (rc_le_add1 _ _ p)
      have hGetSNm : ∀ {contN : BitVec 64 → Mem 64 → Prop},
          (∀ sNm sN, RcReachMs R_env (rcAdd1 (rcAddList (rcAdd1 R0 sh) ptrs) vstF) H3 sNm →
            LiveNameIn H3 sNm sN → contN sNm m4) →
          cGet (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) s 0#32 contN m4 := by
        intro contN hkN
        rcases hPair with ⟨_, ⟨n2, d2, b2, bi2, rfl⟩⟩ | ⟨_, ⟨n2, d2, b2, bi2, rfl⟩⟩
        · exact cgetLam0 hs.inv hm4 hs3 (rcReachMs_mono_le hLe3 hRs3)
            fun sNm hRsNm hsNm => hkN sNm n2 hRsNm hsNm
        · exact cgetPi0 hs.inv hm4 hs3 (rcReachMs_mono_le hLe3 hRs3)
            fun sNm hRsNm hsNm => hkN sNm n2 hRsNm hsNm
      have hBiS : (∃ nm a b bi, sE = .lam nm a b bi) ∨
          (∃ nm a b bi, sE = .forallE nm a b bi) := by
        rcases hPair with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inl h2
        · exact Or.inr h2
      refine hGetSNm fun sNm sN hRsNm hsNm => ?_
      ecallC hs.expr.binderInfo_ok hm4 hs3 hBiS fun sBi m5 hm5 => ?_; dsimp only
      ecallC hs.vl.lctxMkCdeclFresh_ok hm5 hsNm hRsNm hvF
        (rcReachMs_self_add1 R_env _ H3 vstF) fun fvRaw H4 m6 hst4 hm6 hfv => ?_
      have hst04 := hCh0 hst03 (msStep_weaken hLe3 hst4)
      refine msAdoptExpr hs.inv hm6
        (fun ec H5 m7 hext5 hm7 => by
          ecallC hs.inv.dec_ok hm7 fun _ H6 m8 hst6 hm8 =>
            hClean false false ec (hCh0 (hCh0 hst04 (msStep_of_heapExt hext5))
              (msStep_weaken hLeB hst6)) htok hm8)
        fun hfv0 hm6' => ?_
      rw [ite_eq_right hfv0] at hm6'
      obtain ⟨fid, hfvE⟩ := hfv hfv0
      have htb4 := liveExprIn_msStep (msStep_weaken hLe3 hst4) hRtb3 htb3
      have hRtb4 := rcReach_step_le hs.inv hLe3 hm5 (msStep_weaken hLe3 hst4) hRtb3
      have hsb4 := liveExprIn_msStep (msStep_weaken hLe3 hst4) hRsb3 hsb3
      have hRsb4 := rcReach_step_le hs.inv hLe3 hm5 (msStep_weaken hLe3 hst4) hRsb3
      have hptrs4 : ∀ p ∈ ptrs, ∃ fE, LiveExprIn H4 p fE := fun p hp =>
        let ⟨fE, hfE⟩ := hptrs3 p hp
        ⟨fE, liveExprIn_msStep hst4 (rcReachMs_add1 (rcReachMs_of_mem_rcAddList hp)) hfE⟩
      have hm6c := hs.inv.inv_R_eq (by rw [rcAddList_comm_add1]) hm6'
      refine msObjVecPushExpr hs htok hm6c
        (fun H5 m7 hst5 hm7 => by
          rw [ite_eq_left rfl]
          exact msFail hs.inv hm7 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
            fun ec H6 m8 hext6 hm8 => by
              have hm8a := hs.inv.inv_R_eq
                (rcAddList_comm_add1 (rcAdd1 R0 sh) ptrs vstF).symm hm8
              ecallC hs.inv.dec_ok hm8a fun _ H7 m9 hst7 hm9 =>
                hClean false false ec (hCh0 (hCh0 (hCh0 hst04
                  (msStep_weaken (fun p => Nat.le_trans (rc_le_add1 _ _ p)
                    (rcAddList_le _ ptrs p)) hst5))
                  (msStep_of_heapExt hext6)) (msStep_weaken hLeB hst7)) htok hm9)
        fun d' c' capB' A' F' m7 htok' hm7 => ?_
      rw [ite_eq_right (by decide)]
      have hm7a := hs.inv.inv_R_eq
        (rcAddList_comm_add1 (rcAdd1 R0 sh) (ptrs ++ [fvRaw]) vstF).symm hm7
      ecallC hs.inv.dec_ok hm7a fun _ H5 m8 hst5 hm8 => ?_
      have hLeP' := rcAddList_le (rcAdd1 R0 sh) (ptrs ++ [fvRaw])
      have hst05 := hCh0 hst04 (msStep_weaken hLeP' hst5)
      have hptrs5 : ∀ p ∈ ptrs ++ [fvRaw], ∃ fE, LiveExprIn H5 p fE := fun p hp => by
        rcases List.mem_append.mp hp with hp1 | hp2
        · obtain ⟨fE, hfE⟩ := hptrs4 p hp1
          exact ⟨fE, liveExprIn_msStep hst5
            (rcReachMs_of_mem_rcAddList (List.mem_append_left _ hp1)) hfE⟩
        · rw [List.mem_singleton.mp hp2]
          exact ⟨.fvar fid, liveExprIn_msStep hst5
            (rcReachMs_of_mem_rcAddList
              (List.mem_append_right _ (List.mem_singleton_self _))) hfvE⟩
      exact ih htbLe hst05 htok' hm8
        (liveExprIn_msStep (msStep_weaken hLeP' hst5) hRtb4 htb4)
        (rcReach_step_le hs.inv (fun p => Nat.le_trans (hLeP' p) (rc_le_add1 _ _ p))
          hm7a (msStep_weaken hLeP' hst5) hRtb4)
        (liveExprIn_msStep (msStep_weaken hLeP' hst5) hRsb4 hsb4)
        (rcReach_step_le hs.inv (fun p => Nat.le_trans (hLeP' p) (rc_le_add1 _ _ p))
          hm7a (msStep_weaken hLeP' hst5) hRsb4)
        hptrs5 hkb fun hc => by cases hc
    cases hasVst
    · simp only [Bool.false_eq_true, ↓reduceIte] at hm3 ⊢
      have hptrs2R : ∀ p ∈ ptrs, ∃ fE, LiveExprIn H2 p fE ∧
          RcReachMs R_env (rcAddList (rcAdd1 R0 sh) ptrs) H2 p := fun p hp =>
        let ⟨fE, hfE⟩ := hptrs2 p hp; ⟨fE, hfE, rcReachMs_of_mem_rcAddList hp⟩
      ecallC hs.expr.instRev_objVec_ok htok hm3 hsd2 (rcReachMs_mono_le hLeB hRsd2) hptrs2R
        fun rawV H3 m4 hst3 hm4 hvNew => ?_
      have hst03 := hCh0 hst02 (msStep_weaken hLeB hst3)
      refine msAdoptExpr hs.inv hm4
        (fun ec H4 m5 hext4 hm5 => by
          rw [hVst0 rfl]
          ecallC hs.inv.dec_scalar_ok hm5 fun _ m6 hm6 =>
            hClean false false ec (hCh0 hst03 (msStep_of_heapExt hext4)) htok hm6)
        fun hv0 hm4' => ?_
      obtain ⟨vNewE, hvNewE⟩ := hvNew hv0
      rw [hVst0 rfl]
      ecallC hs.inv.dec_scalar_ok hm4' fun _ m5 hm5 =>
        hMkFresh hst03 hm5 hvNewE
          (liveExprIn_msStep (msStep_weaken hLeB hst3) hRs2 hs2)
          (rcReach_step_le hs.inv hLeB hm3 (msStep_weaken hLeB hst3) hRs2)
          (liveExprIn_msStep (msStep_weaken hLeB hst3) hRtb0 htb)
          (rcReach_step_le hs.inv hLeB hm3 (msStep_weaken hLeB hst3) hRtb0)
          (liveExprIn_msStep (msStep_weaken hLeB hst3) hRsb0 hsb)
          (rcReach_step_le hs.inv hLeB hm3 (msStep_weaken hLeB hst3) hRsb0)
          fun p hp => let ⟨fE, hfE, hRp⟩ := hptrs2R p hp
            ⟨fE, liveExprIn_msStep hst3 hRp hfE⟩
    · simp only [↓reduceIte] at hm3 ⊢
      exact hMkFresh hst02 hm3 (hVstE rfl) hs2 hRs2 htb hRtb0 hsb hRsb0 hptrs2
  ecallC hs.expr.hasLooseBvars_ok hm2 htb fun htbF m3 hm3 => ?_; dsimp only
  by_cases htb0 : htbF ≠ 0#32
  · rw [ite_eq_left htb0]; exact hDoLoose m3 hm3
  · rw [ite_eq_right htb0]
    ecallC hs.expr.hasLooseBvars_ok hm3 hsb fun hsbF m4 hm4 => ?_; dsimp only
    by_cases hsb0 : hsbF ≠ 0#32
    · rw [ite_eq_left hsb0]; exact hDoLoose m4 hm4
    · rw [ite_eq_right hsb0]
      ecallC hs.expr.mkDontCare_ok hm4 fun dcRaw H3 m5 hst3 hm5 hdc => ?_
      have hst03 := hCh0 hst02 (msStep_weaken hLeC hst3)
      refine msAdoptExpr hs.inv hm5
        (fun ec H4 m6 hext4 hm6 =>
          hDecVst hm6 fun H5 m7 hst5 hm7 =>
            hClean false false ec (hCh0 (hCh0 hst03 (msStep_of_heapExt hext4))
              (msStep_weaken hLeB hst5)) htok hm7)
        fun hdc0 hm5' => ?_
      obtain ⟨dcE, hdcE⟩ := hdc hdc0
      have htb3 := liveExprIn_msStep (msStep_weaken hLeC hst3) hRtb0 htb
      have hRtb3 := rcReach_step_le hs.inv hLeC hm4 (msStep_weaken hLeC hst3) hRtb0
      have hsb3 := liveExprIn_msStep (msStep_weaken hLeC hst3) hRsb0 hsb
      have hRsb3 := rcReach_step_le hs.inv hLeC hm4 (msStep_weaken hLeC hst3) hRsb0
      have hptrs3 : ∀ p ∈ ptrs, ∃ fE, LiveExprIn H3 p fE := fun p hp =>
        let ⟨fE, hfE⟩ := hptrs2 p hp
        ⟨fE, liveExprIn_msStep hst3 (by
          cases hasVst
          · exact rcReachMs_of_mem_rcAddList hp
          · exact rcReachMs_add1 (rcReachMs_of_mem_rcAddList hp)) hfE⟩
      let RbaseD := if hasVst = true then rcAdd1 (rcAdd1 R0 sh) vst else rcAdd1 R0 sh
      have hRdcEq : rcAdd1 Rcur dcRaw = rcAdd1 (rcAddList RbaseD ptrs) dcRaw := by
        dsimp only [Rcur, RbaseD]; cases hasVst
        · rfl
        · simp only [↓reduceIte]; rw [rcAddList_comm_add1]
      have hm5c := hs.inv.inv_R_eq hRdcEq hm5'
      refine msObjVecPushExpr hs htok hm5c
        (fun H4 m6 hst4 hm6 => by
          rw [ite_eq_left rfl]
          exact msFail hs.inv hm6 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
            fun ec H5 m7 hext5 hm7 => by
              have hm7a : invMs H5 (if hasVst = true then
                  rcAdd1 (rcAddList (rcAdd1 R0 sh) ptrs) vst
                  else rcAddList (rcAdd1 R0 sh) ptrs) A F d k m7 := by
                refine hs.inv.inv_R_eq ?_ hm7
                dsimp only [RbaseD]; cases hasVst
                · rfl
                · simp only [↓reduceIte]; exact (rcAddList_comm_add1 _ ptrs vst).symm
              exact hDecVst hm7a fun H6 m8 hst6 hm8 =>
                hClean false false ec (hCh0 (hCh0 (hCh0 hst03
                  (msStep_weaken (fun p => by
                    dsimp only [RbaseD]; cases hasVst
                    · exact hLeB p
                    · exact Nat.le_trans (rc_le_add1 _ _ p) (rcAddList_le _ ptrs p)) hst4))
                  (msStep_of_heapExt hext5)) (msStep_weaken hLeB hst6)) htok hm8)
        fun d' c' capB' A' F' m6 htok' hm6 => ?_
      rw [ite_eq_right (by decide)]
      have hm6a : invMs H3 (if hasVst = true then
          rcAdd1 (rcAddList (rcAdd1 R0 sh) (ptrs ++ [dcRaw])) vst
          else rcAddList (rcAdd1 R0 sh) (ptrs ++ [dcRaw])) A' F' d k m6 := by
        refine hs.inv.inv_R_eq ?_ hm6
        dsimp only [RbaseD]; cases hasVst
        · rfl
        · simp only [↓reduceIte]; exact (rcAddList_comm_add1 _ (ptrs ++ [dcRaw]) vst).symm
      refine hDecVst hm6a fun H4 m7 hst4 hm7 => ?_
      have hLeP' := rcAddList_le (rcAdd1 R0 sh) (ptrs ++ [dcRaw])
      have hst04 := hCh0 hst03 (msStep_weaken hLeP' hst4)
      have hLe6a : ∀ p, rcAdd1 R0 sh p ≤
          (if hasVst = true then rcAdd1 (rcAddList (rcAdd1 R0 sh) (ptrs ++ [dcRaw])) vst
           else rcAddList (rcAdd1 R0 sh) (ptrs ++ [dcRaw])) p := fun p => by
        cases hasVst
        · exact hLeP' p
        · exact Nat.le_trans (hLeP' p) (rc_le_add1 _ _ p)
      have hptrs4 : ∀ p ∈ ptrs ++ [dcRaw], ∃ fE, LiveExprIn H4 p fE := fun p hp => by
        rcases List.mem_append.mp hp with hp1 | hp2
        · obtain ⟨fE, hfE⟩ := hptrs3 p hp1
          exact ⟨fE, liveExprIn_msStep hst4
            (rcReachMs_of_mem_rcAddList (List.mem_append_left _ hp1)) hfE⟩
        · rw [List.mem_singleton.mp hp2]
          exact ⟨dcE, liveExprIn_msStep hst4
            (rcReachMs_of_mem_rcAddList
              (List.mem_append_right _ (List.mem_singleton_self _))) hdcE⟩
      exact ih htbLe hst04 htok' hm7
        (liveExprIn_msStep (msStep_weaken hLeP' hst4) hRtb3 htb3)
        (rcReach_step_le hs.inv hLe6a hm6a (msStep_weaken hLeP' hst4) hRtb3)
        (liveExprIn_msStep (msStep_weaken hLeP' hst4) hRsb3 hsb3)
        (rcReach_step_le hs.inv hLe6a hm6a (msStep_weaken hLeP' hst4) hRsb3)
        hptrs4 hkb fun hc => by cases hc

private theorem msDefEqBindLoop_ok {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    {H0 R0 A0 F0 d0 k sh sn kb} {Q : Post tExpB} (hk : k ≤ fl)
    (hCh0 : ∀ {Ha Hb}, MsStep R_env (rcAdd1 R0 sh) H0 Ha →
      MsStep R_env (rcAdd1 R0 sh) Ha Hb → MsStep R_env (rcAdd1 R0 sh) H0 Hb)
    (hChR0 : ∀ {Ha Hb}, MsStep R_env R0 H0 Ha → MsStep R_env R0 Ha Hb → MsStep R_env R0 H0 Hb)
    (hrest : ∀ H' R' d' k' m', MsStep R_env (rcAdd1 (fun _ => 0) sh) H0 H' →
      invMs H' (rcAdd1 R' sh) A0 F0 d' k' m' →
      ∃ cur oldN R2, (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R2) m' ∧
        ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R2) m'' →
          invMs H' (rcAdd1 R' cur) A0 F0 d0 k' m'')
    (hQ : ∀ ok eq err H' m', MsStep R_env R0 H0 H' → invMs H' R0 A0 F0 d0 k m' →
      Q (ok, eq, err, ()) m') :
    ∀ (steps : Nat) {H A F d data sz cap capB ptrs t s tE sE first m},
      lkExprSize tE ≤ steps → MsStep R_env (rcAdd1 R0 sh) H0 H →
      ObjVecTok A0 F0 data sz cap capB ptrs A F →
      invMs H (rcAddList (rcAdd1 R0 sh) ptrs) A F d k m →
      LiveExprIn H t tE → RcReachMs R_env (rcAdd1 R0 sh) H t →
      LiveExprIn H s sE → RcReachMs R_env (rcAdd1 R0 sh) H s →
      (∀ p ∈ ptrs, ∃ fE, LiveExprIn H p fE) →
      (kb = 6#32 ∨ kb = 7#32) →
      (first = true → ((kb = 6#32 ∧ (∃ nm a b bi, tE = .lam nm a b bi) ∧
          (∃ nm a b bi, sE = .lam nm a b bi)) ∨
        (kb = 7#32 ∧ (∃ nm a b bi, tE = .forallE nm a b bi) ∧
          (∃ nm a b bi, sE = .forallE nm a b bi)))) →
      leanTcDefEqBindLoop (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1))
        rt tc st sh sn kb Q (steps + 1) data sz cap t s first m := by
  have hClean : ∀ ok eq err {H1 d1 m1 d1p s1p c1p b1p ptrs1 A1 F1},
      MsStep R_env (rcAdd1 R0 sh) H0 H1 →
      ObjVecTok A0 F0 d1p s1p c1p b1p ptrs1 A1 F1 →
      invMs H1 (rcAddList (rcAdd1 R0 sh) ptrs1) A1 F1 d1 k m1 →
      leanTcBindClean (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) rt tc sh sn d1p s1p Q
        (ok, eq, err, ()) m1 := by
    intro ok eq err H1 d1 m1 d1p s1p c1p b1p ptrs1 A1 F1 hst1 htok1 hm1
    dsimp only [leanTcBindClean]
    ecallC hs.vl.objVecFree_ok htok1 hm1 fun H2 m2 hst2 hm2 =>
      have h02 := hCh0 hst1 hst2
      msScopedLctxExit hs.inv hrest h02 hm2 fun H3 m3 hst3 hm3 =>
        hQ ok eq err H3 m3 (hChR0 (msStep_weaken_add1 h02) hst3) hm3
  intro steps; induction steps with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ tE _ _ _ hle
    exact absurd hle (by have := lkExprSize_pos tE; omega)
  | succ steps ih =>
    intro H A F d data sz cap capB ptrs t s tE sE first m hle hst0 htok hm ht hRt hsE hRs
      hptrs hkb hfirst
    dsimp only [leanTcDefEqBindLoop]
    have hLeB : ∀ p, rcAdd1 R0 sh p ≤ rcAddList (rcAdd1 R0 sh) ptrs p := rcAddList_le _ ptrs
    have hptrsR : ∀ p ∈ ptrs, ∃ fE, LiveExprIn H p fE ∧
        RcReachMs R_env (rcAddList (rcAdd1 R0 sh) ptrs) H p := fun p hp =>
      let ⟨fE, hfE⟩ := hptrs p hp; ⟨fE, hfE, rcReachMs_of_mem_rcAddList hp⟩
    have hFinish : ∀ m1, invMs H (rcAddList (rcAdd1 R0 sh) ptrs) A F d k m1 →
        leanTcBindFinish (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) rt tc sh sn data sz t s Q
          m1 := by
      intro m1 hm1
      dsimp only [leanTcBindFinish]
      ecallC hs.expr.instRev_objVec_ok htok hm1 ht (rcReachMs_mono_le hLeB hRt) hptrsR
        fun tiRaw H1 m2 hst1 hm2 hti => ?_
      have hst01 := hCh0 hst0 (msStep_weaken hLeB hst1)
      refine msAdoptExpr hs.inv hm2
        (fun ec H2 m3 hext2 hm3 =>
          hClean false false ec (hCh0 hst01 (msStep_of_heapExt hext2)) htok hm3)
        fun hti0 hm2' => ?_
      obtain ⟨tiE, htiE⟩ := hti hti0
      have hLe1 : ∀ p, rcAdd1 R0 sh p ≤ rcAdd1 (rcAddList (rcAdd1 R0 sh) ptrs) tiRaw p :=
        fun p => Nat.le_trans (hLeB p) (rc_le_add1 _ _ p)
      have hs1 := liveExprIn_msStep (msStep_weaken hLeB hst1) hRs hsE
      have hRs1 := rcReach_step_le hs.inv hLeB hm1 (msStep_weaken hLeB hst1) hRs
      have hptrs1R : ∀ p ∈ ptrs, ∃ fE, LiveExprIn H1 p fE ∧
          RcReachMs R_env (rcAdd1 (rcAddList (rcAdd1 R0 sh) ptrs) tiRaw) H1 p := fun p hp =>
        let ⟨fE, hfE, hRp⟩ := hptrsR p hp
        ⟨fE, liveExprIn_msStep hst1 hRp hfE, rcReachMs_add1 (rcReachMs_of_mem_rcAddList hp)⟩
      ecallC hs.expr.instRev_objVec_ok htok hm2' hs1 (rcReachMs_mono_le hLe1 hRs1) hptrs1R
        fun siRaw H2 m3 hst2 hm3 hsi => ?_
      have hst02 := hCh0 hst01 (msStep_weaken hLe1 hst2)
      refine msAdoptExpr hs.inv hm3
        (fun ec H3 m4 hext3 hm4 => by
          ecallC hs.inv.dec_ok hm4 fun _ H4 m5 hst4 hm5 =>
            hClean false false ec (hCh0 (hCh0 hst02 (msStep_of_heapExt hext3))
              (msStep_weaken hLeB hst4)) htok hm5)
        fun hsi0 hm3' => ?_
      obtain ⟨siE, hsiE⟩ := hsi hsi0
      have hti2 := liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env _ H1 tiRaw) htiE
      have hmemD : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
      refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemD
        (msRank1_isDefEq hs.inv hcut hk hm3' hti2
          (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H2 tiRaw))
          hsiE (rcReachMs_self_add1 R_env _ H2 siRaw) fun ok eq err H3 m4 hst3 hm4 => ?_)
      have hst03 := hCh0 hst02 (msStep_weaken hLe1 (msStep_weaken_add1 hst3))
      ecallC hs.inv.dec_ok hm4 fun _ H4 m5 hst4 hm5 => by
        ecallC hs.inv.dec_ok hm5 fun _ H5 m6 hst5 hm6 =>
          hClean ok eq err (hCh0 (hCh0 hst03 (msStep_weaken hLe1 hst4)) (msStep_weaken hLeB hst5))
            htok hm6
    have hBody : ∀ {m1}, invMs H (rcAddList (rcAdd1 R0 sh) ptrs) A F d k m1 →
        ((∃ nm a b bi, tE = .lam nm a b bi) ∧ (∃ nm a b bi, sE = .lam nm a b bi) ∨
         (∃ nm a b bi, tE = .forallE nm a b bi) ∧ (∃ nm a b bi, sE = .forallE nm a b bi)) →
        leanTcBindBody (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) rt tc st sh sn data sz cap t s
          (fun d' s' c' tb sb => leanTcDefEqBindLoop (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1))
            rt tc st sh sn kb Q (steps + 1) d' s' c' tb sb false) Q m1 := by
      intro m1 hm1 hPair
      dsimp only [leanTcBindBody]
      have hGet : ∀ {H' R' A' F' d' m'} {contT : BitVec 64 → BitVec 64 → Mem 64 → Prop},
          invMs H' R' A' F' d' k m' →
          LiveExprIn H' t tE → RcReachMs R_env R' H' t →
          LiveExprIn H' s sE → RcReachMs R_env R' H' s →
          (∀ td tdE sd sdE,
            (∀ Rx, RcReachMs R_env Rx H' t → RcReachMs R_env Rx H' td) → LiveExprIn H' td tdE →
            (∀ Rx, RcReachMs R_env Rx H' s → RcReachMs R_env Rx H' sd) → LiveExprIn H' sd sdE →
            contT td sd m') →
          cGet (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) t 1#32 (fun td =>
            cGet (lkTcFullStepPrev Γext (kBudget M k 2 0 - 1)) s 1#32 (contT td)) m' := by
        intro H' R' A' F' d' m' contT hm' ht' hRt' hs' hRs' hkG
        rcases hPair with ⟨⟨n1, d1, b1, bi1, rfl⟩, ⟨n2, d2, b2, bi2, rfl⟩⟩ |
          ⟨⟨n1, d1, b1, bi1, rfl⟩, ⟨n2, d2, b2, bi2, rfl⟩⟩
        · exact cCall_ext_de (hs.inv.ctorGet_expr_ok hm' ht' hRt'
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨rfl, n1, d1, b1, bi1, rfl⟩))))))))
            fun td hRtd _ _ _ _ _ _ _ h1 _ _ _ _ _ _ _ _ _ _ _ _ =>
              cCall_ext_de (hs.inv.ctorGet_expr_ok hm' hs' hRs'
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inl ⟨rfl, n2, d2, b2, bi2, rfl⟩))))))))
                fun sd hRsd _ _ _ _ _ _ _ h2 _ _ _ _ _ _ _ _ _ _ _ _ =>
                  hkG td d1 sd d2 hRtd (h1 n1 d1 b1 bi1 rfl rfl) hRsd (h2 n2 d2 b2 bi2 rfl rfl))
                (by decide)) (by decide)
        · exact cCall_ext_de (hs.inv.ctorGet_expr_ok hm' ht' hRt'
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨rfl, n1, d1, b1, bi1, rfl⟩)))))))))))
            fun td hRtd _ _ _ _ _ _ _ _ _ _ h1 _ _ _ _ _ _ _ _ _ =>
              cCall_ext_de (hs.inv.ctorGet_expr_ok hm' hs' hRs'
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inl ⟨rfl, n2, d2, b2, bi2, rfl⟩)))))))))))
                fun sd hRsd _ _ _ _ _ _ _ _ _ _ h2 _ _ _ _ _ _ _ _ _ =>
                  hkG td d1 sd d2 hRtd (h1 n1 d1 b1 bi1 rfl rfl) hRsd (h2 n2 d2 b2 bi2 rfl rfl))
                (by decide)) (by decide)
      refine hGet hm1 ht (rcReachMs_mono_le hLeB hRt) hsE (rcReachMs_mono_le hLeB hRs)
        fun td tdE sd sdE hRtd htd hRsd hsd => ?_
      have hAfterDom := @msDefEqBindLoop_afterDom R_env rt pool st tc M invMs Γext hs
        H0 R0 A0 F0 sh sn kb steps A F d data sz cap capB ptrs t s tE sE sd sdE k Q
        hCh0 hClean ih hle htok hkb hPair
      have hRsd0 : RcReachMs R_env (rcAdd1 R0 sh) H sd := hRsd (rcAdd1 R0 sh) hRs
      have hRtd0 : RcReachMs R_env (rcAdd1 R0 sh) H td := hRtd (rcAdd1 R0 sh) hRt
      refine msExprEqv hs hm1 htd hsd
        (fun ec H2 m2 hext2 hm2 => by
          ecallC hs.inv.dec_scalar_ok hm2 fun _ m3 hm3 =>
            hClean false false ec (hCh0 hst0 (msStep_of_heapExt hext2)) htok hm3)
        fun sameD m2 hm2 => ?_
      cases sameD
      · simp only [Bool.false_eq_true, ↓reduceIte]
        ecallC hs.expr.instRev_objVec_ok htok hm2 hsd (rcReachMs_mono_le hLeB hRsd0) hptrsR
          fun rawV H2 m3 hst2 hm3 hvst => ?_
        have hst02 := hCh0 hst0 (msStep_weaken hLeB hst2)
        refine msAdoptExpr hs.inv hm3
          (fun ec H3 m4 hext3 hm4 => by
            ecallC hs.inv.dec_scalar_ok hm4 fun _ m5 hm5 =>
              hClean false false ec (hCh0 hst02 (msStep_of_heapExt hext3)) htok hm5)
          fun hv0 hm3' => ?_
        obtain ⟨vstE, hvstE⟩ := hvst hv0
        ecallC hs.inv.dec_scalar_ok hm3' fun _ m4 hm4 => ?_
        have hLe2 : ∀ p, rcAdd1 R0 sh p ≤ rcAdd1 (rcAddList (rcAdd1 R0 sh) ptrs) rawV p :=
          fun p => Nat.le_trans (hLeB p) (rc_le_add1 _ _ p)
        have htd2 := liveExprIn_msStep (msStep_weaken hLeB hst2) hRtd0 htd
        have hRtd2 := rcReach_step_le hs.inv hLeB hm2 (msStep_weaken hLeB hst2) hRtd0
        have hptrs2R : ∀ p ∈ ptrs, ∃ fE, LiveExprIn H2 p fE ∧
            RcReachMs R_env (rcAdd1 (rcAddList (rcAdd1 R0 sh) ptrs) rawV) H2 p := fun p hp =>
          let ⟨fE, hfE, hRp⟩ := hptrsR p hp
          ⟨fE, liveExprIn_msStep hst2 hRp hfE, rcReachMs_add1 (rcReachMs_of_mem_rcAddList hp)⟩
        ecallC hs.expr.instRev_objVec_ok htok hm4 htd2 (rcReachMs_mono_le hLe2 hRtd2) hptrs2R
          fun rawT H3 m5 hst3 hm5 hvtt => ?_
        have hst03 := hCh0 hst02 (msStep_weaken hLe2 hst3)
        refine msAdoptExpr hs.inv hm5
          (fun ec H4 m6 hext4 hm6 => by
            ecallC hs.inv.dec_ok hm6 fun _ H5 m7 hst5 hm7 =>
              hClean false false ec (hCh0 (hCh0 hst03 (msStep_of_heapExt hext4))
                (msStep_weaken hLeB hst5)) htok hm7)
          fun ht0 hm5' => ?_
        obtain ⟨vttE, hvttE⟩ := hvtt ht0
        have hvst3 := liveExprIn_msStep hst3 (rcReachMs_self_add1 R_env _ H2 rawV) hvstE
        have hmemD : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
          lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
        refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemD
          (msRank1_isDefEq hs.inv hcut hk hm5' hvttE (rcReachMs_self_add1 R_env _ H3 rawT)
            hvst3 (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H3 rawV))
            fun ok eq err H4 m6 hst4 hm6 => ?_)
        have hst04 := hCh0 hst03 (msStep_weaken hLe2 (msStep_weaken_add1 hst4))
        cases ok
        · simp only [↓reduceIte]
          ecallC hs.inv.dec_ok hm6 fun _ H5 m7 hst5 hm7 => by
            ecallC hs.inv.dec_ok hm7 fun _ H6 m8 hst6 hm8 =>
              hClean false false err (hCh0 (hCh0 hst04 (msStep_weaken hLe2 hst5))
                (msStep_weaken hLeB hst6)) htok hm8
        · simp only [Bool.true_eq_false, ↓reduceIte]
          cases eq
          · simp only [↓reduceIte]
            ecallC hs.inv.dec_ok hm6 fun _ H5 m7 hst5 hm7 => by
              ecallC hs.inv.dec_ok hm7 fun _ H6 m8 hst6 hm8 =>
                hClean true false 0#32 (hCh0 (hCh0 hst04 (msStep_weaken hLe2 hst5))
                  (msStep_weaken hLeB hst6)) htok hm8
          · simp only [Bool.true_eq_false, ↓reduceIte]
            ecallC hs.inv.dec_ok hm6 fun _ H5 m7 hst5 hm7 => ?_
            have hst25 : MsStep R_env (rcAdd1 (rcAddList (rcAdd1 R0 sh) ptrs) rawV) H2 H5 :=
              msStep_trans_inv hs.inv hm4
                (msStep_trans_inv hs.inv hm4 hst3 (msStep_weaken_add1 hst4))
                hst5
            have hst05 : MsStep R_env (rcAdd1 R0 sh) H H5 :=
              msStep_trans_le hs.inv hLeB hm2 (msStep_weaken hLeB hst2) (msStep_weaken hLe2 hst25)
            exact hAfterDom (hasVst := true) (vstE := vstE) (hCh0 hst0 hst05) (by simpa using hm7)
              (fun hc => by cases hc)
              (fun _ => liveExprIn_msStep hst25 (rcReachMs_self_add1 R_env _ H2 rawV) hvstE)
              (liveExprIn_msStep hst05 hRt ht) (rcReach_step_le hs.inv hLeB hm2 hst05 hRt)
              (liveExprIn_msStep hst05 hRs hsE) (rcReach_step_le hs.inv hLeB hm2 hst05 hRs)
              (liveExprIn_msStep hst05 hRsd0 hsd) (rcReach_step_le hs.inv hLeB hm2 hst05 hRsd0)
              fun p hp => let ⟨fE, hfE, hRp⟩ := hptrs2R p hp
                ⟨fE, liveExprIn_msStep hst25 hRp hfE⟩
      · simp only [↓reduceIte]
        exact hAfterDom (hasVst := false) (vstE := sdE) hst0 (by simpa using hm2) (fun _ => rfl)
          (fun hc => by cases hc) ht hRt hsE hRs hsd hRsd0 hptrs
    cases first
    · simp only [Bool.false_eq_true, ↓reduceIte]
      ecallC hs.inv.tag_expr_ok hm ht fun tt _ _ _ _ _ _ h6t h7t _ _ _ _ _ => ?_; dsimp only
      by_cases httk : tt = kb
      · rw [ite_eq_left httk]
        ecallC hs.inv.tag_expr_ok hm hsE fun ts _ _ _ _ _ _ h6s h7s _ _ _ _ _ => ?_; dsimp only
        by_cases htsk : ts = kb
        · rw [ite_eq_left htsk]
          have hP : (∃ nm a b bi, tE = .lam nm a b bi) ∧ (∃ nm a b bi, sE = .lam nm a b bi) ∨
              (∃ nm a b bi, tE = .forallE nm a b bi) ∧ (∃ nm a b bi, sE = .forallE nm a b bi) := by
            rcases hkb with rfl | rfl
            · exact Or.inl ⟨h6t httk, h6s htsk⟩
            · exact Or.inr ⟨h7t httk, h7s htsk⟩
          exact hBody hm hP
        · rw [ite_eq_right htsk]; exact hFinish m hm
      · rw [ite_eq_right httk]; exact hFinish m hm
    · simp only [↓reduceIte]
      have hP : (∃ nm a b bi, tE = .lam nm a b bi) ∧ (∃ nm a b bi, sE = .lam nm a b bi) ∨
          (∃ nm a b bi, tE = .forallE nm a b bi) ∧ (∃ nm a b bi, sE = .forallE nm a b bi) := by
        rcases hfirst rfl with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
      exact hBody hm hP

theorem msRank2_isDefEqBinding {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    {H R A F d k t s tE sE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (ht : LiveExprIn H t tE) (hRt : RcReachMs R_env R H t)
    (hsE : LiveExprIn H s sE) (hRs : RcReachMs R_env R H s)
    (hPair : ((∃ nm a b bi, tE = .lam nm a b bi) ∧ (∃ nm a b bi, sE = .lam nm a b bi)) ∨
      ((∃ nm a b bi, tE = .forallE nm a b bi) ∧ (∃ nm a b bi, sE = .forallE nm a b bi)))
    (hQ : ∀ ok eq err H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lean__tc_is_def_eq_binding" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_is_def_eq_binding ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mlistC
  have hpos := kBudget_pos M k 2 0
  rw [show kBudget M k 2 0 = (kBudget M k 2 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_is_def_eq_binding) hmem ?_
  change leanTcIsDefEqBindingSpec _ (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcIsDefEqBindingSpec]
  obtain ⟨⟨R1, h1⟩, _, _, _⟩ := hs.inv.inv_ptrs hm
  refine ⟨st, R1, h1, ?_⟩
  refine msScopedLctxEnter hs.inv hm fun sh sn H0 m0 hext0 hm0 hrest => ?_
  have ht0 := liveExprIn_mono hext0.1 ht
  have hs0 := liveExprIn_mono hext0.1 hsE
  have hRt0 := rcReachMs_add1 (x := sh) (rcReach_step_inv hs.inv hm (msStep_of_heapExt hext0) hRt)
  have hRs0 := rcReachMs_add1 (x := sh) (rcReach_step_inv hs.inv hm (msStep_of_heapExt hext0) hRs)
  ecallC hs.inv.tag_expr_ok hm0 ht0 fun kb h0 h1t h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => ?_
  dsimp only
  have hkb : kb = 6#32 ∨ kb = 7#32 := by
    rcases hPair with ⟨⟨_, _, _, _, rfl⟩, _⟩ | ⟨⟨_, _, _, _, rfl⟩, _⟩
    · rcases h12 with h12 | ⟨_, _, _, _, _, hc⟩
      · rcases h12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact Or.inl rfl
          | exact Or.inr rfl
          | (obtain ⟨_, h⟩ := h0 rfl; cases h)
          | (obtain ⟨_, h⟩ := h1t rfl; cases h)
          | (obtain ⟨_, h⟩ := h2 rfl; cases h)
          | (obtain ⟨_, h⟩ := h3 rfl; cases h)
          | (obtain ⟨_, _, h⟩ := h4 rfl; cases h)
          | (obtain ⟨_, _, h⟩ := h5 rfl; cases h)
          | (obtain ⟨_, _, _, _, h⟩ := h7 rfl; cases h)
          | (obtain ⟨_, h⟩ := h9 rfl; cases h)
          | (obtain ⟨_, _, h⟩ := h10 rfl; cases h)
          | (obtain ⟨_, _, _, h⟩ := h11 rfl; cases h)
      · cases hc
    · rcases h12 with h12 | ⟨_, _, _, _, _, hc⟩
      · rcases h12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact Or.inl rfl
          | exact Or.inr rfl
          | (obtain ⟨_, h⟩ := h0 rfl; cases h)
          | (obtain ⟨_, h⟩ := h1t rfl; cases h)
          | (obtain ⟨_, h⟩ := h2 rfl; cases h)
          | (obtain ⟨_, h⟩ := h3 rfl; cases h)
          | (obtain ⟨_, _, h⟩ := h4 rfl; cases h)
          | (obtain ⟨_, _, h⟩ := h5 rfl; cases h)
          | (obtain ⟨_, _, _, _, h⟩ := h6 rfl; cases h)
          | (obtain ⟨_, h⟩ := h9 rfl; cases h)
          | (obtain ⟨_, _, h⟩ := h10 rfl; cases h)
          | (obtain ⟨_, _, _, h⟩ := h11 rfl; cases h)
      · cases hc
  have hCh0 : ∀ {Ha Hb}, MsStep R_env (rcAdd1 R sh) H0 Ha →
      MsStep R_env (rcAdd1 R sh) Ha Hb → MsStep R_env (rcAdd1 R sh) H0 Hb :=
    fun h1 h2 => msStep_trans_inv hs.inv hm0 h1 h2
  have hChR0 : ∀ {Ha Hb}, MsStep R_env R H0 Ha → MsStep R_env R Ha Hb → MsStep R_env R H0 Hb :=
    fun h1 h2 => msStep_trans_le hs.inv (rc_le_add1 R sh) hm0 h1 h2
  have hQ0 : ∀ ok eq err H' m', MsStep R_env R H0 H' → invMs H' R A F d k m' →
      Q (ok, eq, err, ()) m' := fun ok eq err H' m' hst' hm' =>
    hQ ok eq err H' m' (msStep_trans_inv hs.inv hm (msStep_of_heapExt hext0) hst') hm'
  refine ⟨lkExprSize tE + 1, msDefEqBindLoop_ok hs hcut hk hCh0 hChR0 hrest hQ0 (lkExprSize tE)
    (Nat.le_refl _) (msStep_refl _ _ H0) (objVecTok_empty A F) (by simpa [rcAddList] using hm0)
    ht0 hRt0 hs0 hRs0 (fun _ h => by cases h) hkb fun _ => ?_⟩
  rcases hkb with rfl | rfl
  · rcases hPair with ⟨h1, h2⟩ | ⟨⟨_, _, _, _, rfl⟩, _⟩
    · exact Or.inl ⟨rfl, h1, h2⟩
    · obtain ⟨_, _, _, _, hc⟩ := h6 rfl; cases hc
  · rcases hPair with ⟨⟨_, _, _, _, rfl⟩, _⟩ | ⟨h1, h2⟩
    · obtain ⟨_, _, _, _, hc⟩ := h7 rfl; cases hc
    · exact Or.inr ⟨rfl, h1, h2⟩

/-! ## 5. `try_unfold_proj_app`, `quick_is_def_eq`, `try_string_lit_expansion_core`,
`is_def_eq_proof_irrel`, & `try_eta_struct_core` (Ranks 3–7) -/

theorem msRank3_tryUnfoldProjApp {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    {H R A F d k e eE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ ok hv r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true ∧ hv = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → hv = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_try_unfold_proj_app" t3 tExpOE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_try_unfold_proj_app ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_try_unfold_proj_app) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcTryUnfoldProjAppSpec]
  ecallC hs.expr.getAppFn_ok hm he hRe fun f _ hf => ?_
  ecallC hs.inv.tag_expr_ok hm hf fun ft _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_; dsimp only
  by_cases hft11 : ft ≠ 11#32
  · rw [ite_eq_left hft11]
    exact hQ true false 0#64 0#32 H m (msStep_refl _ _ H) (by simpa using hm) fun _ h => by cases h
  · rw [ite_eq_right hft11]
    have hmemW : lk_tc_whnf_core ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
    refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemW
      (msRank2_lkWhnfCore hs.inv hcut hk hm he hRe fun rawEn H1 m1 hst1 hm1 hraw => ?_)
    refine msAdoptTcRes hs.inv hm1
      (fun ec H2 m2 hst2 hm2 =>
        hQ false false 0#64 ec H2 m2 (msStep_trans_inv hs.inv hm hst1 hst2)
          (by simpa using hm2) fun h => by cases h)
      fun hr0 hm1' => ?_
    obtain ⟨_, _, _, enE, henE⟩ := hraw hr0
    by_cases hsame : rawEn = e
    · rw [ite_eq_left hsame]
      ecallC hs.inv.dec_ok hm1' fun _ H2 m2 hst2 hm2 =>
        hQ true false 0#64 0#32 H2 m2 (msStep_trans_inv hs.inv hm hst1 hst2)
          (by simpa using hm2) fun _ h => by cases h
    · rw [ite_eq_right hsame]
      obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv.inv_ptrs hm1'
      refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
      ecallC hs.expr.exprEqv_ok hm1' henE (liveExprIn_msStep hst1 hRe he)
        fun eqv m2 hm2 => ?_; dsimp only
      by_cases heqv2 : eqv = 2#32
      · rw [ite_eq_left heqv2]
        exact msFail hs.inv hm2 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H2 m3 hext2 hm3 => by
          ecallC hs.inv.dec_ok hm3 fun _ H3 m4 hst3 hm4 =>
            hQ false false 0#64 ec H3 m4
              (msStep_trans_inv hs.inv hm (msStep_ext_inv hs.inv hm hst1 hext2) hst3)
              (by simpa using hm4) fun h => by cases h
      · rw [ite_eq_right heqv2]
        by_cases heqv0 : eqv = 0#32
        · rw [ite_eq_left heqv0]
          exact hQ true true rawEn 0#32 H1 m2 hst1 (by simpa using hm2) fun _ _ => ⟨enE, henE⟩
        · rw [ite_eq_right heqv0]
          ecallC hs.inv.dec_ok hm2 fun _ H2 m3 hst2 hm3 =>
            hQ true false 0#64 0#32 H2 m3 (msStep_trans_inv hs.inv hm hst1 hst2)
              (by simpa using hm3) fun _ h => by cases h

theorem msRank3_quickIsDefEq {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    {H R A F d k t s tE sE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (ht : LiveExprIn H t tE) (hRt : RcReachMs R_env R H t)
    (hsE : LiveExprIn H s sE) (hRs : RcReachMs R_env R H s)
    (hQ : ∀ ok r err H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_quick_is_def_eq" t4 tExpU
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_quick_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_quick_is_def_eq) hmem ?_
  change leanTcQuickIsDefEqSpec _ (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcQuickIsDefEqSpec]
  by_cases hts : t = s
  · rw [ite_eq_left hts]; exact hQ true 1#32 0#32 H m (msStep_refl _ _ H) hm
  · rw [ite_eq_right hts]
    obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv.inv_ptrs hm
    refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
    ecallC hs.expr.exprEqv_ok hm ht hsE fun eqv m1 hm1 => ?_; dsimp only
    by_cases heqv2 : eqv = 2#32
    · rw [ite_eq_left heqv2]
      exact msFail hs.inv hm1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H1 m2 hext1 hm2 =>
        hQ false 0#32 ec H1 m2 (msStep_of_heapExt hext1) hm2
    · rw [ite_eq_right heqv2]
      by_cases heqv0 : eqv ≠ 0#32
      · rw [ite_eq_left heqv0]; exact hQ true 1#32 0#32 H m1 (msStep_refl _ _ H) hm1
      · rw [ite_eq_right heqv0]; dsimp only [leanTcQuickAfterEqv]
        obtain ⟨⟨R1', h1'⟩, _, ⟨R3', h3'⟩, _⟩ := hs.inv.inv_ptrs hm1
        refine ⟨st, R1', h1', pool, R3', h3', ?_⟩
        ecallC hs.inv.psetContains_ok hm1 (Or.inl rfl) ht hsE fun sc m2 hm2 => ?_; dsimp only
        by_cases hsc2 : sc = 2#32
        · rw [ite_eq_left hsc2]
          exact msFail hs.inv hm2 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H1 m3 hext1 hm3 =>
            hQ false 0#32 ec H1 m3 (msStep_of_heapExt hext1) hm3
        · rw [ite_eq_right hsc2]
          by_cases hsc0 : sc ≠ 0#32
          · rw [ite_eq_left hsc0]; exact hQ true 1#32 0#32 H m2 (msStep_refl _ _ H) hm2
          · rw [ite_eq_right hsc0]
            ecallC hs.inv.tag_expr_ok hm2 ht fun tk _ _ _ h3t _ _ h6t h7t _ h9t h10t _ _ => ?_
            ecallC hs.inv.tag_expr_ok hm2 hsE fun sk _ _ _ h3s _ _ h6s h7s _ h9s h10s _ _ => ?_
            dsimp only
            by_cases heqT : tk = sk
            · rw [ite_eq_left heqT]
              by_cases h67 : tk = 6#32 ∨ tk = 7#32
              · rw [ite_eq_left h67]
                have hPair : ((∃ nm a b bi, tE = .lam nm a b bi) ∧
                    (∃ nm a b bi, sE = .lam nm a b bi)) ∨
                    ((∃ nm a b bi, tE = .forallE nm a b bi) ∧
                    (∃ nm a b bi, sE = .forallE nm a b bi)) := by
                  rcases h67 with h6 | h7
                  · exact Or.inl ⟨h6t h6, h6s (heqT ▸ h6)⟩
                  · exact Or.inr ⟨h7t h7, h7s (heqT ▸ h7)⟩
                have hmemB : lean__tc_is_def_eq_binding ∈ lkTcFullRecMod.fns :=
                  lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistC)
                refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemB
                  (msRank2_isDefEqBinding hs hcut hk hm2 ht hRt hsE hRs hPair
                    fun ok r err H1 m3 hst1 hm3 => ?_)
                cases ok
                · simp only [↓reduceIte]; exact hQ false 0#32 err H1 m3 hst1 hm3
                · simp only [Bool.true_eq_false, ↓reduceIte]
                  exact hQ true (if r then 1#32 else 0#32) 0#32 H1 m3 hst1 hm3
              · rw [ite_eq_right h67]
                by_cases h3 : tk = 3#32
                · rw [ite_eq_left h3]
                  obtain ⟨u1E, rfl⟩ := h3t h3; obtain ⟨u2E, rfl⟩ := h3s (heqT ▸ h3)
                  obtain ⟨⟨R1a, h1a⟩, _, ⟨R3a, h3a⟩, _⟩ := hs.inv.inv_ptrs hm2
                  refine ⟨st, R1a, h1a, pool, R3a, h3a, ?_⟩
                  refine cgetSort hs.inv hm2 ht hRt fun u1 hRu1 hu1 => ?_
                  refine cgetSort hs.inv hm2 hsE hRs fun u2 hRu2 hu2 => ?_
                  ecallC hs.expr.levelEquiv_ok hm2 hu1 hRu1 hu2 hRu2
                    fun r H1 m3 hst1 hm3 => ?_; dsimp only
                  by_cases hr2 : r = 2#32
                  · rw [ite_eq_left hr2]
                    exact msFail hs.inv hm3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
                      fun ec H2 m4 hext2 hm4 =>
                        hQ false 0#32 ec H2 m4 (msStep_ext_inv hs.inv hm2 hst1 hext2) hm4
                  · rw [ite_eq_right hr2]
                    exact hQ true (if r ≠ 0#32 then 1#32 else 0#32) 0#32 H1 m3 hst1 hm3
                · rw [ite_eq_right h3]
                  by_cases h10 : tk = 10#32
                  · rw [ite_eq_left h10]
                    obtain ⟨md1, ch1, rfl⟩ := h10t h10; obtain ⟨md2, ch2, rfl⟩ := h10s (heqT ▸ h10)
                    refine cgetMData1 hs.inv hm2 ht hRt fun t1 hRt1 ht1 => ?_
                    refine cgetMData1 hs.inv hm2 hsE hRs fun s1 hRs1 hs1 => ?_
                    have hmemD : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
                      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
                    refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemD
                      (msRank1_isDefEq hs.inv hcut hk hm2 ht1 hRt1 hs1 hRs1
                        fun ok r err H1 m3 hst1 hm3 => ?_)
                    cases ok
                    · simp only [↓reduceIte]; exact hQ false 0#32 err H1 m3 hst1 hm3
                    · simp only [Bool.true_eq_false, ↓reduceIte]
                      exact hQ true (if r then 1#32 else 0#32) 0#32 H1 m3 hst1 hm3
                  · rw [ite_eq_right h10]
                    by_cases h9 : tk = 9#32
                    · rw [ite_eq_left h9]
                      obtain ⟨l1V, rfl⟩ := h9t h9; obtain ⟨l2V, rfl⟩ := h9s (heqT ▸ h9)
                      obtain ⟨⟨R1a, h1a⟩, _, ⟨R3a, h3a⟩, _⟩ := hs.inv.inv_ptrs hm2
                      refine ⟨st, R1a, h1a, pool, R3a, h3a, ?_⟩
                      refine cgetLit hs.inv hm2 ht hRt fun l1 _ hl1 => ?_
                      refine cgetLit hs.inv hm2 hsE hRs fun l2 _ hl2 => ?_
                      ecallC hs.expr.litEq_ok hm2 hl1 hl2 fun leq m3 hm3 =>
                        hQ true (if leq ≠ 0#32 then 1#32 else 0#32) 0#32 H m3
                          (msStep_refl _ _ H) hm3
                    · rw [ite_eq_right h9]; exact hQ true 2#32 0#32 H m2 (msStep_refl _ _ H) hm2
            · rw [ite_eq_right heqT]; exact hQ true 2#32 0#32 H m2 (msStep_refl _ _ H) hm2

theorem msRank4_tryStrLitExp {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k t s tE sE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (ht : LiveExprIn H t tE) (hRt : RcReachMs R_env R H t)
    (hsE : LiveExprIn H s sE) (hRs : RcReachMs R_env R H s)
    (hQ : ∀ ok r err H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_try_string_lit_expansion_core" t4 tExpU
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_try_string_lit_expansion_core ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_try_string_lit_expansion_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcTryStrLitExpSpec]
  ecallC hs.inv.tag_expr_ok hm ht fun tt _ _ _ _ _ _ _ _ _ h9 _ _ _ => ?_; dsimp only
  by_cases htt9 : tt ≠ 9#32
  · rw [ite_eq_left htt9]; exact hQ true 2#32 0#32 H m (msStep_refl _ _ H) hm
  · rw [ite_eq_right htt9]; obtain ⟨litV, rfl⟩ := h9 (Decidable.of_not_not htt9)
    refine cgetLit hs.inv hm ht hRt fun l _ hl => ?_
    ecallC hs.inv.tag_lit_ok hm hl fun lt _ _ => ?_; dsimp only
    by_cases hlt1 : lt ≠ 1#32
    · rw [ite_eq_left hlt1]; exact hQ true 2#32 0#32 H m (msStep_refl _ _ H) hm
    · rw [ite_eq_right hlt1]
      ecallC hs.expr.isStrOfList_ok hm hsE fun iso => ?_; dsimp only
      by_cases hiso0 : iso = 0#32
      · rw [ite_eq_left hiso0]; exact hQ true 2#32 0#32 H m (msStep_refl _ _ H) hm
      · rw [ite_eq_right hiso0]
        ecallC hs.expr.strLitToCtor_ok hm ht hRt fun scRaw H1 m1 hst1 hm1 hsc => ?_
        refine msAdoptExpr hs.inv hm1
          (fun ec H2 m2 hext2 hm2 =>
            hQ false 0#32 ec H2 m2 (msStep_ext_inv hs.inv hm hst1 hext2) hm2)
          fun hsc0 hm1' => ?_
        obtain ⟨scE, hscE⟩ := hsc hsc0
        have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
          lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
        refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemW
          (msRank3_lkWhnf hs hcut hprev hk hm1' hscE (rcReachMs_self_add1 R_env R H1 scRaw)
            fun wscRaw H2 m2 hst2 hm2 hwsc => ?_)
        have hst02 := msStep_trans_inv hs.inv hm hst1 (msStep_weaken_add1 hst2)
        refine msAdoptTcRes hs.inv hm2
          (fun ec H3 m3 hst3 hm3 => by
            ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 =>
              hQ false 0#32 ec H4 m4 (msStep_trans_inv hs.inv hm
                (msStep_trans_inv hs.inv hm hst02 (msStep_weaken_add1 hst3)) hst4) hm4)
          fun hwsc0 hm2' => ?_
        obtain ⟨wscE, hwscE⟩ := hwsc hwsc0
        have hs2 := liveExprIn_msStep hst02 hRs hsE
        have hRs2 := rcReachMs_add1 (x := wscRaw)
          (rcReachMs_add1 (x := scRaw) (rcReach_step_inv hs.inv hm hst02 hRs))
        have hmemC : lean__tc_is_def_eq_core ∈ lkTcFullRecMod.fns :=
          lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistC)
        refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemC
          (hcut.isDefEqCore_ok hk hm2' hwscE (rcReachMs_self_add1 R_env _ H2 wscRaw) hs2 hRs2
            fun ok eq err H3 m3 hst3 hm3 => ?_)
        have hst03 :=
          msStep_trans_inv hs.inv hm hst02 (msStep_weaken_add1 (msStep_weaken_add1 hst3))
        cases ok
        · simp only [↓reduceIte]
          ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 => by
            ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 =>
              hQ false 0#32 err H5 m5 (msStep_trans_inv hs.inv hm
                (msStep_trans_inv hs.inv hm hst03 (msStep_weaken_add1 hst4)) hst5) hm5
        · simp only [Bool.true_eq_false, ↓reduceIte]
          ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 => by
            ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 =>
              hQ true (if eq then 1#32 else 0#32) 0#32 H5 m5 (msStep_trans_inv hs.inv hm
                (msStep_trans_inv hs.inv hm hst03 (msStep_weaken_add1 hst4)) hst5) hm5

theorem msRank7_isDefEqProofIrrel {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k t s tE sE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (ht : LiveExprIn H t tE) (hRt : RcReachMs R_env R H t)
    (hsE : LiveExprIn H s sE) (hRs : RcReachMs R_env R H s)
    (hQ : ∀ ok r err H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 7 0) "lean__tc_is_def_eq_proof_irrel" t4 tExpU
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_is_def_eq_proof_irrel ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 7 0
  rw [show kBudget M k 7 0 = (kBudget M k 7 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_is_def_eq_proof_irrel) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcIsDefEqProofIrrelSpec]
  have hmemI : lk_tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemI
    (msRank2_lkInfer hs.inv hcut hk hm ht hRt fun rawT H1 m1 hst1 hm1 hrawT => ?_)
  refine msAdoptTcRes hs.inv hm1
    (fun ec H2 m2 hst2 hm2 => hQ false 0#32 ec H2 m2 (msStep_trans_inv hs.inv hm hst1 hst2) hm2)
    fun ht0 hm1' => ?_
  obtain ⟨_, _, _, tTyE, htTyE⟩ := hrawT ht0
  have hmemP : lk_tc_is_prop ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemP
    (msRank6_lkIsProp hs hcut hprev hk hm1' htTyE (rcReachMs_self_add1 R_env R H1 rawT)
      fun p H2 m2 hst2 hm2 _ => ?_); dsimp only
  have hst02 := msStep_trans_inv hs.inv hm hst1 (msStep_weaken_add1 hst2)
  by_cases hp2 : p = 2#32
  · rw [ite_eq_left hp2]
    exact msErrCode hs.inv hm2 fun ec H3 m3 hext3 hm3 => by
      ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 =>
        hQ false 0#32 ec H4 m4
          (msStep_trans_inv hs.inv hm (msStep_ext_inv hs.inv hm hst02 hext3) hst4) hm4
  · rw [ite_eq_right hp2]
    by_cases hp1 : p ≠ 1#32
    · rw [ite_eq_left hp1]
      ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 =>
        hQ true 2#32 0#32 H3 m3 (msStep_trans_inv hs.inv hm hst02 hst3) hm3
    · rw [ite_eq_right hp1]
      have hs2 := liveExprIn_msStep hst02 hRs hsE
      have hRs2 := rcReachMs_add1 (x := rawT) (rcReach_step_inv hs.inv hm hst02 hRs)
      refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemI
        (msRank2_lkInfer hs.inv hcut hk hm2 hs2 hRs2 fun rawS H3 m3 hst3 hm3 hrawS => ?_)
      have hst03 := msStep_trans_inv hs.inv hm hst02 (msStep_weaken_add1 hst3)
      refine msAdoptTcRes hs.inv hm3
        (fun ec H4 m4 hst4 hm4 => by
          ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 =>
            hQ false 0#32 ec H5 m5 (msStep_trans_inv hs.inv hm
              (msStep_trans_inv hs.inv hm hst03 (msStep_weaken_add1 hst4)) hst5) hm5)
        fun hs0 hm3' => ?_
      obtain ⟨_, _, _, sTyE, hsTyE⟩ := hrawS hs0
      have htTy3 := liveExprIn_msStep (msStep_trans_inv hs.inv hm1' hst2 hst3)
        (rcReachMs_self_add1 R_env R H1 rawT) htTyE
      have hmemD : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
      refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemD
        (msRank1_isDefEq hs.inv hcut hk hm3' htTy3
          (rcReachMs_add1 (rcReachMs_self_add1 R_env R H3 rawT))
          hsTyE (rcReachMs_self_add1 R_env _ H3 rawS) fun ok eq err H4 m4 hst4 hm4 => ?_)
      have hst04 := msStep_trans_inv hs.inv hm hst03 (msStep_weaken_add1 (msStep_weaken_add1 hst4))
      cases ok
      · simp only [↓reduceIte]
        ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 => by
          ecallC hs.inv.dec_ok hm5 fun _ H6 m6 hst6 hm6 =>
            hQ false 0#32 err H6 m6 (msStep_trans_inv hs.inv hm
              (msStep_trans_inv hs.inv hm hst04 (msStep_weaken_add1 hst5)) hst6) hm6
      · simp only [Bool.true_eq_false, ↓reduceIte]
        ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 => by
          ecallC hs.inv.dec_ok hm5 fun _ H6 m6 hst6 hm6 =>
            hQ true (if eq then 1#32 else 0#32) 0#32 H6 m6 (msStep_trans_inv hs.inv hm
              (msStep_trans_inv hs.inv hm hst04 (msStep_weaken_add1 hst5)) hst6) hm6

/-! ## 6. `lean__tc_try_eta_struct_core` (Rank 5) -/

private theorem msEtaStructFieldLoop_ok {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    {H0 R A F d k indNm indN nparams sData sCapB sPtrs sSz ownT ownTE cleanPost} (hk : k ≤ fl)
    (hlen : sPtrs.length = sSz.toNat) (hszLe : sSz.toNat ≤ 0x01000000)
    (hd0 : sData = 0#64 → sSz = 0#64)
    (hCh0 : ∀ {Ha Hb}, MsStep R_env R H0 Ha → MsStep R_env R Ha Hb → MsStep R_env R H0 Hb)
    (hCl : ∀ ok eq err H' m', MsStep R_env R H0 H' →
      invMs H' R (bufA A sData sCapB) (bufF sData sCapB sPtrs F) d k m' →
      cleanPost (ok, eq, err, ()) m') :
    ∀ (steps : Nat) {H i m}, sSz.toNat - i.toNat ≤ steps →
      MsStep R_env R H0 H →
      invMs H R (bufA A sData sCapB) (bufF sData sCapB sPtrs F) d k m →
      LiveNameIn H indNm indN → RcReachMs R_env R H indNm →
      LiveExprIn H ownT ownTE → RcReachMs R_env R H ownT →
      (∀ p ∈ sPtrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env R H p) →
      leanTcEtaStructFieldLoop (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
        rt tc indNm nparams sData sSz ownT cleanPost (steps + 1) i m := by
  intro steps; induction steps with
  | zero =>
    intro H i m hrem hst0 hm _ _ _ _ _
    dsimp only [leanTcEtaStructFieldLoop]
    have hult : i.ult sSz = false := by simp only [BitVec.ult, decide_eq_false_iff_not]; omega
    rw [ite_eq_right (by rw [hult]; decide)]; exact hCl true true 0#32 H m hst0 hm
  | succ steps ih =>
    intro H i m hrem hst0 hm hin hRin hot hRot hsP
    dsimp only [leanTcEtaStructFieldLoop]
    by_cases hult : i.ult sSz = true
    · rw [ite_eq_left hult]
      have hilt : i.toNat < sSz.toNat := by
        simp only [BitVec.ult, decide_eq_true_eq] at hult; exact hult
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hdNe : sData ≠ 0#64 := fun hz => by have := hd0 hz; rw [this] at hilt; simp at hilt
      ecallC hs.inv.inc_ok hm (liveObj_of_name_c hin) fun H1 m1 hext1 hm1 => ?_
      ecallC hs.inv.box_ok hm1 fun bx hbxN hbxSc => ?_; dsimp only
      have hm1b := hs.inv.inv_rcAdd1_scalar hbxSc hm1
      ecallC hs.inv.inc_ok hm1b (liveExprIn_liveObjAtH (liveExprIn_mono hext1.1 hot))
        fun H2 m2 hext2 hm2 => ?_
      ecallC hs.expr.exprMkProj_ok hm2 (liveNameIn_mono (hext1.trans hext2).1 hin)
        (liveNatIn_mono hext2.1 hbxN) (liveExprIn_mono (hext1.trans hext2).1 hot)
        fun prRaw H3 m3 hst3 hm3 hpr => ?_
      have hst03 : MsStep R_env R H H3 :=
        msStep_trans_inv hs.inv hm (msStep_of_heapExt (hext1.trans hext2)) hst3
      refine msAdoptExpr hs.inv hm3
        (fun ec H4 m4 hext4 hm4 =>
          hCl false false ec H4 m4 (hCh0 hst0 (msStep_ext_inv hs.inv hm hst03 hext4)) hm4)
        fun hpr0 hm3' => ?_
      obtain ⟨prE, hprE⟩ := hpr hpr0
      have hOff : sData + i * 8#64 = sData + BitVec.ofNat 64 (i.toNat * 8) := by
        rw [show i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]]
      obtain ⟨Ra, hma⟩ := hs.inv.inv_bufF_rd64 hm3' hdNe i.toNat (by rw [hlen]; exact hilt)
      rw [← hOff] at hma
      refine ⟨sPtrs[i.toNat]'(by rw [hlen]; exact hilt), Ra, hma, ?_⟩
      obtain ⟨aiE, haiE, hRai⟩ := hsP _ (List.getElem_mem (by rw [hlen]; exact hilt))
      have hai3 := liveExprIn_msStep hst03 hRai haiE
      have hRai3 := rcReachMs_add1 (x := prRaw) (rcReach_step_inv hs.inv hm hst03 hRai)
      have hmemD : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
      refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemD
        (msRank1_isDefEq hs.inv hcut hk hm3' hprE (rcReachMs_self_add1 R_env R H3 prRaw)
          hai3 hRai3 fun ok eq err H4 m4 hst4 hm4 => ?_)
      have hst04 := msStep_trans_inv hs.inv hm hst03 (msStep_weaken_add1 hst4)
      cases ok
      · simp only [↓reduceIte]
        ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 =>
          hCl false false err H5 m5 (hCh0 hst0 (msStep_trans_inv hs.inv hm hst04 hst5)) hm5
      · simp only [Bool.true_eq_false, ↓reduceIte]
        cases eq
        · simp only [↓reduceIte]
          ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 =>
            hCl true false 0#32 H5 m5 (hCh0 hst0 (msStep_trans_inv hs.inv hm hst04 hst5)) hm5
        · simp only [Bool.true_eq_false, ↓reduceIte]
          ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 => ?_
          have hst05 := msStep_trans_inv hs.inv hm hst04 hst5
          exact ih (by omega) (hCh0 hst0 hst05) hm5
            (liveNameIn_msStep hst05 hRin hin) (rcReach_step_inv hs.inv hm hst05 hRin)
            (liveExprIn_msStep hst05 hRot hot) (rcReach_step_inv hs.inv hm hst05 hRot)
            fun p hp => let ⟨aE, haE, hRp⟩ := hsP p hp
              ⟨aE, liveExprIn_msStep hst05 hRp haE, rcReach_step_inv hs.inv hm hst05 hRp⟩
    · rw [ite_eq_right hult]; exact hCl true true 0#32 H m hst0 hm

private theorem msEtaStructPiLoop_ok {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {H0 R0 A0 F0 k sh sn indNm indN nparams tTy t0 s0 t0E s0E} {Q : Post tExpB}
    (hCh0 : ∀ {Ha Hb}, MsStep R_env (rcAdd1 (rcAdd1 R0 tTy) sh) H0 Ha →
      MsStep R_env (rcAdd1 (rcAdd1 R0 tTy) sh) Ha Hb →
      MsStep R_env (rcAdd1 (rcAdd1 R0 tTy) sh) H0 Hb)
    (hPost : ∀ {H1 d1 m1 sTy ownT ownS ownTE ownSE},
      MsStep R_env (rcAdd1 (rcAdd1 R0 tTy) sh) H0 H1 →
      invMs H1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R0 tTy) sh) sTy) ownT) ownS) A0 F0 d1 k m1 →
      LiveNameIn H1 indNm indN → RcReachMs R_env (rcAdd1 (rcAdd1 R0 tTy) sh) H1 indNm →
      LiveExprIn H1 ownT ownTE → LiveExprIn H1 ownS ownSE →
      leanTcEtaStructPost (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
        rt tc sh sn indNm nparams tTy sTy ownT ownS Q m1)
    (hClean : ∀ {H1 d1 m1 fd1 fs1 fc1 b1 ptrs1 A1 F1 sTy oT oS ok eq err} (isOT isOS : Bool),
      (isOT = false → oT = 1#64) → (isOS = false → oS = 1#64) →
      MsStep R_env (rcAdd1 (rcAdd1 R0 tTy) sh) H0 H1 →
      ObjVecTok A0 F0 fd1 fs1 fc1 b1 ptrs1 A1 F1 →
      invMs H1 (rcAddList (if isOS = true then
        (if isOT = true then rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R0 tTy) sh) sTy) oT) oS
         else rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R0 tTy) sh) sTy) oS)
        else (if isOT = true then rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R0 tTy) sh) sTy) oT
         else rcAdd1 (rcAdd1 (rcAdd1 R0 tTy) sh) sTy)) ptrs1) A1 F1 d1 k m1 →
      cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
        "lk_tc_obj_vec_free" t3 (rt, fd1, fs1, ())
        (leanTcEtaStructClean (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
          rt tc sh sn tTy sTy oT oS Q (ok, eq, err, ())) m1) :
    ∀ (steps : Nat) {H A F d sTy sTyE fd fs fc capB ptrs m}, lkExprSize sTyE ≤ steps →
      MsStep R_env (rcAdd1 (rcAdd1 R0 tTy) sh) H0 H →
      ObjVecTok A0 F0 fd fs fc capB ptrs A F →
      invMs H (rcAddList (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R0 tTy) sh) sTy) t0) s0) ptrs)
        A F d k m →
      LiveExprIn H sTy sTyE → LiveNameIn H indNm indN →
      RcReachMs R_env (rcAdd1 (rcAdd1 R0 tTy) sh) H indNm →
      LiveExprIn H t0 t0E → LiveExprIn H s0 s0E →
      (∀ p ∈ ptrs, ∃ fE, LiveExprIn H p fE) →
      leanTcEtaStructPiLoop (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
        rt tc st sh sn indNm nparams tTy t0 s0 Q (steps + 1) sTy fd fs fc m := by
  intro steps; induction steps with
  | zero =>
    intro _ _ _ _ _ sTyE _ _ _ _ _ _ hle
    exact absurd hle (by have := lkExprSize_pos sTyE; omega)
  | succ steps ih =>
    intro H A F d sTy sTyE fd fs fc capB ptrs m hle hst0 htok hm hsTy hin hRin ht0 hs0 hptrs
    dsimp only [leanTcEtaStructPiLoop]
    let Rsh := rcAdd1 (rcAdd1 R0 tTy) sh
    let Rbase := rcAdd1 (rcAdd1 (rcAdd1 Rsh sTy) t0) s0
    have hLeSh : ∀ p, Rsh p ≤ rcAddList Rbase ptrs p := fun p =>
      Nat.le_trans (Nat.le_trans (rc_le_add1 _ _ p) (Nat.le_trans (rc_le_add1 _ _ p)
        (rc_le_add1 _ _ p))) (rcAddList_le _ ptrs p)
    have hRsTy : RcReachMs R_env (rcAddList Rbase ptrs) H sTy :=
      rcReachMs_mono_le (rcAddList_le _ ptrs)
        (rcReachMs_add1 (rcReachMs_add1 (rcReachMs_self_add1 R_env Rsh H sTy)))
    ecallC hs.inv.tag_expr_ok hm hsTy fun tag _ _ _ _ _ _ _ h7 _ _ _ _ _ => ?_; dsimp only
    by_cases ht7 : tag = 7#32
    · rw [ite_eq_left ht7]; obtain ⟨bnE, bdE, bbE, biE, rfl⟩ := h7 ht7
      refine cgetPi0 hs.inv hm hsTy hRsTy fun bn hRbn hbn => ?_
      refine cgetPi1 hs.inv hm hsTy hRsTy fun bd hRbd hbd => ?_
      ecallC hs.expr.binderInfo_ok hm hsTy (Or.inr ⟨bnE, bdE, bbE, biE, rfl⟩)
        fun bi m1 hm1 => ?_; dsimp only
      ecallC hs.vl.lctxMkCdeclFresh_ok hm1 hbn hRbn hbd hRbd fun xRaw H1 m2 hst1 hm2 hx => ?_
      have hst01 := hCh0 hst0 (msStep_weaken hLeSh hst1)
      refine msAdoptExpr hs.inv hm2
        (fun ec H2 m3 hext2 hm3 =>
          hClean true true (fun h => by cases h) (fun h => by cases h)
            (hCh0 hst01 (msStep_of_heapExt hext2)) htok hm3)
        fun hx0 hm2' => ?_
      rw [ite_eq_right hx0] at hm2'
      obtain ⟨fid, hxE⟩ := hx hx0
      have hsTy1 := liveExprIn_msStep hst1 hRsTy hsTy
      have hin1 := liveNameIn_msStep (msStep_weaken hLeSh hst1) hRin hin
      have hRin1 := rcReach_step_le hs.inv hLeSh hm1 (msStep_weaken hLeSh hst1) hRin
      have ht01 := liveExprIn_msStep hst1
        (rcReachMs_mono_le (rcAddList_le _ ptrs)
          (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H t0))) ht0
      have hs01 := liveExprIn_msStep hst1
        (rcReachMs_mono_le (rcAddList_le _ ptrs) (rcReachMs_self_add1 R_env _ H s0)) hs0
      have hptrs1 : ∀ p ∈ ptrs, ∃ fE, LiveExprIn H1 p fE := fun p hp =>
        let ⟨fE, hfE⟩ := hptrs p hp
        ⟨fE, liveExprIn_msStep hst1 (rcReachMs_of_mem_rcAddList hp) hfE⟩
      refine msObjVecPushExpr hs htok hm2'
        (fun H2 m3 hst2 hm3 => by
          rw [ite_eq_left rfl]
          exact msFail hs.inv hm3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H3 m4 hext3 hm4 =>
            hClean true true (fun h => by cases h) (fun h => by cases h)
              (hCh0 (hCh0 hst01 (msStep_weaken hLeSh hst2)) (msStep_of_heapExt hext3)) htok hm4)
        fun fd' fc' capB' A' F' m3 htok' hm3 => ?_
      rw [ite_eq_right (by decide)]
      have hRsTy' : RcReachMs R_env (rcAddList Rbase (ptrs ++ [xRaw])) H1 sTy :=
        rcReachMs_mono_le (rcAddList_le _ (ptrs ++ [xRaw]))
          (rcReachMs_add1 (rcReachMs_add1 (rcReachMs_self_add1 R_env Rsh H1 sTy)))
      refine cgetPi2 hs.inv hm3 hsTy1 hRsTy' fun bb hRbb hbb => ?_
      have hfs1 : (fs + 1#64 - 1#64).toNat = ptrs.length := by
        have hlen := htok.1; have hcap := htok.2.2.1; have hsz := htok.2.1
        rw [show fs + 1#64 - 1#64 = fs by bv_omega]; exact hlen
      have hOff : fd' + (fs + 1#64 - 1#64) * 8#64 =
          fd' + BitVec.ofNat 64 (ptrs.length * 8) := by
        rw [show (fs + 1#64 - 1#64) * 8#64 = BitVec.ofNat 64 (ptrs.length * 8) by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hfs1]]
      have hidxLt : ptrs.length < (ptrs ++ [xRaw]).length := by simp
      obtain ⟨Rx, hmx⟩ := hs.inv.inv_objVec_rd64 htok' hm3 ptrs.length hidxLt
      rw [← hOff] at hmx
      have hElem : (ptrs ++ [xRaw])[ptrs.length]'hidxLt = xRaw := by simp
      rw [hElem] at hmx
      refine ⟨xRaw, Rx, hmx, ?_⟩
      have hRx' : RcReachMs R_env (rcAddList Rbase (ptrs ++ [xRaw])) H1 xRaw :=
        rcReachMs_of_mem_rcAddList (List.mem_append_right _ (List.mem_singleton_self _))
      ecallC hs.expr.inst1_ok hm3 hbb (hRbb _ hRsTy') hxE hRx' fun nxtRaw H2 m4 hst2 hm4 hnxt => ?_
      have hLeSh' : ∀ p, Rsh p ≤ rcAddList Rbase (ptrs ++ [xRaw]) p := fun p =>
        Nat.le_trans (Nat.le_trans (rc_le_add1 _ _ p) (Nat.le_trans (rc_le_add1 _ _ p)
          (rc_le_add1 _ _ p))) (rcAddList_le _ (ptrs ++ [xRaw]) p)
      have hst02 := hCh0 hst01 (msStep_weaken hLeSh' hst2)
      refine msAdoptExpr hs.inv hm4
        (fun ec H3 m5 hext3 hm5 =>
          hClean true true (fun h => by cases h) (fun h => by cases h)
            (hCh0 hst02 (msStep_of_heapExt hext3)) htok' hm5)
        fun hnxt0 hm4' => ?_
      obtain ⟨nxtE, hnxtE, hnxtSz⟩ := hnxt hnxt0
      have hnxtLe : lkExprSize nxtE ≤ steps := by
        rw [hnxtSz fid rfl]; unfold lkExprSize at hle; omega
      have hRswap : rcAdd1 (rcAddList Rbase (ptrs ++ [xRaw])) nxtRaw =
          rcAdd1 (rcAddList (rcAdd1 (rcAdd1 (rcAdd1 Rsh nxtRaw) t0) s0) (ptrs ++ [xRaw])) sTy := by
        dsimp only [Rbase]
        rw [rcAddList_comm_add1, rcAddList_comm_add1]
        congr 1; funext p; unfold rcAdd1; omega
      have hm4a := hs.inv.inv_R_eq hRswap hm4'
      ecallC hs.inv.dec_ok hm4a fun _ H3 m5 hst3 hm5 => ?_
      have hLeShN : ∀ p, Rsh p ≤
          rcAddList (rcAdd1 (rcAdd1 (rcAdd1 Rsh nxtRaw) t0) s0) (ptrs ++ [xRaw]) p := fun p =>
        Nat.le_trans (Nat.le_trans (rc_le_add1 _ _ p) (Nat.le_trans (rc_le_add1 _ _ p)
          (rc_le_add1 _ _ p))) (rcAddList_le _ (ptrs ++ [xRaw]) p)
      have hst03 := hCh0 hst02 (msStep_weaken hLeShN hst3)
      have hst13N : MsStep R_env (rcAdd1 (rcAdd1 (rcAdd1 Rsh t0) s0) nxtRaw) H2 H3 :=
        msStep_weaken (fun p => by
          have := rcAddList_le (rcAdd1 (rcAdd1 (rcAdd1 Rsh nxtRaw) t0) s0) (ptrs ++ [xRaw]) p
          unfold rcAdd1 at this ⊢; omega) hst3
      have hnxt3 := liveExprIn_msStep hst3
        (rcReachMs_mono_le (rcAddList_le _ (ptrs ++ [xRaw]))
          (rcReachMs_add1 (rcReachMs_add1 (rcReachMs_self_add1 R_env Rsh H2 nxtRaw)))) hnxtE
      have hin3 := liveNameIn_msStep (msStep_weaken hLeShN hst3)
        (rcReach_step_le hs.inv hLeSh' hm3 (msStep_weaken hLeSh' hst2) hRin1)
        (liveNameIn_msStep (msStep_weaken hLeSh' hst2) hRin1 hin1)
      have hRin3 := rcReach_step_le hs.inv
        (fun p => Nat.le_trans (hLeShN p) (rc_le_add1 _ _ p)) hm4a (msStep_weaken hLeShN hst3)
        (rcReach_step_le hs.inv hLeSh' hm3 (msStep_weaken hLeSh' hst2) hRin1)
      have ht03 := liveExprIn_msStep hst3
        (rcReachMs_mono_le (rcAddList_le _ (ptrs ++ [xRaw]))
          (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H2 t0)))
        (liveExprIn_msStep hst2 (rcReachMs_mono_le (rcAddList_le _ (ptrs ++ [xRaw]))
          (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H1 t0))) ht01)
      have hs03 := liveExprIn_msStep hst3
        (rcReachMs_mono_le (rcAddList_le _ (ptrs ++ [xRaw])) (rcReachMs_self_add1 R_env _ H2 s0))
        (liveExprIn_msStep hst2 (rcReachMs_mono_le (rcAddList_le _ (ptrs ++ [xRaw]))
          (rcReachMs_self_add1 R_env _ H1 s0)) hs01)
      have hptrs3 : ∀ p ∈ ptrs ++ [xRaw], ∃ fE, LiveExprIn H3 p fE := fun p hp => by
        rcases List.mem_append.mp hp with hp1 | hp2
        · obtain ⟨fE, hfE⟩ := hptrs1 p hp1
          have h2 := liveExprIn_msStep hst2
            (rcReachMs_of_mem_rcAddList (List.mem_append_left _ hp1)) hfE
          exact ⟨fE, liveExprIn_msStep hst3
            (rcReachMs_of_mem_rcAddList (List.mem_append_left _ hp1)) h2⟩
        · rw [List.mem_singleton.mp hp2]
          have h2 := liveExprIn_msStep hst2 hRx' hxE
          exact ⟨.fvar fid, liveExprIn_msStep hst3
            (rcReachMs_of_mem_rcAddList (List.mem_append_right _ (List.mem_singleton_self _))) h2⟩
      exact ih hnxtLe hst03 htok' hm5 hnxt3 hin3 hRin3 ht03 hs03 hptrs3
    · rw [ite_eq_right ht7]
      have hRmkT : rcAddList Rbase ptrs =
          rcAdd1 (rcAddList (rcAdd1 (rcAdd1 Rsh sTy) s0) ptrs) t0 := by
        dsimp only [Rbase]
        rw [rcAddList_comm_add1, rcAdd1_comm_c (rcAdd1 Rsh sTy) t0 s0]
      have hmT := hs.inv.inv_R_eq hRmkT hm
      have hptrsR : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧
          RcReachMs R_env (rcAddList (rcAdd1 (rcAdd1 Rsh sTy) s0) ptrs) H p := fun p hp =>
        let ⟨fE, hfE⟩ := hptrs p hp; ⟨fE, hfE, rcReachMs_of_mem_rcAddList hp⟩
      ecallC hs.expr.mkAppSlice_objVec_ok htok hmT ht0 hptrsR fun ntRaw H1 m1 hst1 hm1 hnt => ?_
      have hLeSh1 : ∀ p, Rsh p ≤ rcAddList (rcAdd1 (rcAdd1 Rsh sTy) s0) ptrs p := fun p =>
        Nat.le_trans (Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p)) (rcAddList_le _ ptrs p)
      have hst01 := hCh0 hst0 (msStep_weaken hLeSh1 hst1)
      refine msAdoptExpr hs.inv hm1
        (fun ec H2 m2 hext2 hm2 =>
          hClean false true (fun _ => rfl) (fun h => by cases h)
            (hCh0 hst01 (msStep_of_heapExt hext2)) htok hm2)
        fun hnt0 hm1' => ?_
      obtain ⟨ntE, hntE⟩ := hnt hnt0
      ecallC hs.inv.dec_scalar_ok hm1' fun _ m2 hm2 => ?_
      have hRmkS : rcAdd1 (rcAddList (rcAdd1 (rcAdd1 Rsh sTy) s0) ptrs) ntRaw =
          rcAdd1 (rcAddList (rcAdd1 (rcAdd1 Rsh sTy) ntRaw) ptrs) s0 := by
        rw [rcAddList_comm_add1, rcAddList_comm_add1, rcAdd1_comm_c (rcAdd1 Rsh sTy) s0 ntRaw]
      have hm2S := hs.inv.inv_R_eq hRmkS hm2
      have hs01 := liveExprIn_msStep hst1
        (rcReachMs_mono_le (rcAddList_le _ ptrs) (rcReachMs_self_add1 R_env _ H s0)) hs0
      have hptrs1R : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H1 p aE ∧
          RcReachMs R_env (rcAddList (rcAdd1 (rcAdd1 Rsh sTy) ntRaw) ptrs) H1 p := fun p hp =>
        let ⟨fE, hfE, hRp⟩ := hptrsR p hp
        ⟨fE, liveExprIn_msStep hst1 hRp hfE, rcReachMs_of_mem_rcAddList hp⟩
      ecallC hs.expr.mkAppSlice_objVec_ok htok hm2S hs01 hptrs1R fun nsRaw H2 m3 hst2 hm3 hns => ?_
      have hLeSh2 : ∀ p, Rsh p ≤ rcAddList (rcAdd1 (rcAdd1 Rsh sTy) ntRaw) ptrs p := fun p =>
        Nat.le_trans (Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p)) (rcAddList_le _ ptrs p)
      have hst02 := hCh0 hst01 (msStep_weaken hLeSh2 hst2)
      refine msAdoptExpr hs.inv hm3
        (fun ec H3 m4 hext3 hm4 =>
          hClean true false (fun h => by cases h) (fun _ => rfl)
            (hCh0 hst02 (msStep_of_heapExt hext3)) htok hm4)
        fun hns0 hm3' => ?_
      obtain ⟨nsE, hnsE⟩ := hns hns0
      ecallC hs.inv.dec_scalar_ok hm3' fun _ m4 hm4 => ?_
      have hm4F := hs.inv.inv_R_eq (rcAddList_comm_add1 _ ptrs nsRaw) hm4
      ecallC hs.vl.objVecFree_ok htok hm4F fun H3 m5 hst3 hm5 => ?_
      have hLeSh3 : ∀ p, Rsh p ≤ rcAdd1 (rcAdd1 (rcAdd1 Rsh sTy) ntRaw) nsRaw p := fun p =>
        Nat.le_trans (rc_le_add1 _ _ p) (Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p))
      have hst03 := hCh0 hst02 (msStep_weaken hLeSh3 hst3)
      have hst03H : MsStep R_env Rsh H H3 :=
        msStep_trans_le hs.inv hLeSh hm (msStep_weaken hLeSh1 hst1)
          (msStep_trans_le hs.inv (fun p => Nat.le_trans (hLeSh2 p) (rc_le_add1 _ _ p)) hm2S
            (msStep_weaken hLeSh2 hst2) (msStep_weaken hLeSh3 hst3))
      have hnt2 := liveExprIn_msStep hst2
        (rcReachMs_mono_le (rcAddList_le _ ptrs) (rcReachMs_self_add1 R_env _ H1 ntRaw)) hntE
      have hnt3 := liveExprIn_msStep hst3
        (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H2 ntRaw)) hnt2
      have hns3 := liveExprIn_msStep hst3 (rcReachMs_self_add1 R_env _ H2 nsRaw) hnsE
      exact hPost hst03 hm5 (liveNameIn_msStep hst03H hRin hin)
        (rcReach_step_le hs.inv hLeSh hm hst03H hRin) hnt3 hns3

theorem msRank5_tryEtaStruct {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    {H R A F d k t s tE sE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (ht : LiveExprIn H t tE) (hRt : RcReachMs R_env R H t)
    (hsE : LiveExprIn H s sE) (hRs : RcReachMs R_env R H s)
    (hQ : ∀ ok eq err H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_try_eta_struct_core" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_try_eta_struct_core ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mlistC
  have hpos := kBudget_pos M k 5 0
  rw [show kBudget M k 5 0 = (kBudget M k 5 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_try_eta_struct_core) hmem ?_
  change leanTcTryEtaStructCoreSpec _ (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcTryEtaStructCoreSpec]
  ecallC hs.expr.getAppFn_ok hm hsE hRs fun sf hRsf hsf => ?_
  ecallC hs.inv.tag_expr_ok hm hsf fun sft _ _ _ _ h4 _ _ _ _ _ _ _ _ => ?_; dsimp only
  by_cases hsft4 : sft ≠ 4#32
  · rw [ite_eq_left hsft4]; exact hQ true false 0#32 H m (msStep_refl _ _ H) hm
  · rw [ite_eq_right hsft4]; obtain ⟨sfN, sfUs, hsfEq⟩ := h4 (Decidable.of_not_not hsft4)
    rw [hsfEq] at hsf
    obtain ⟨⟨R1, h1⟩, _, _, _⟩ := hs.inv.inv_ptrs hm
    refine ⟨st, R1, h1, ?_⟩
    refine cgetConst0 hs.inv hm hsf hRsf fun sfNm _ hsfN => ?_
    refine msTcFindCinfo hs hm hsfN fun sfInfo hsfInfo => ?_
    by_cases hsi0 : sfInfo = 0#64
    · rw [ite_eq_left hsi0]
      exact msFail hs.inv hm (liveExprIn_liveObjAtH hsE) (Or.inl rfl) (liveObj_of_name_c hsfN)
        fun ec H1 m1 hext1 hm1 => hQ false false ec H1 m1 (msStep_of_heapExt hext1) hm1
    · rw [ite_eq_right hsi0]; obtain ⟨sfCi, hsfCi, hRsfCi⟩ := hsfInfo hsi0
      ecallC hs.env.cinfoIsCtor_ok hm hsfCi fun isC hisC => ?_; dsimp only
      by_cases hisC0 : isC = 0#32
      · rw [ite_eq_left hisC0]; exact hQ true false 0#32 H m (msStep_refl _ _ H) hm
      · rw [ite_eq_right hisC0]; obtain ⟨cv, rfl⟩ := hisC hisC0
        ecallC hs.env.cinfoVal_ok hm hsfCi hRsfCi fun cvP hRcvP _ _ hcv _ => ?_; dsimp only
        have hcvL := hcv cv rfl
        ecallC hs.env.ctorValInduct_ok hm hcvL hRcvP fun indNm hindN hRindN => ?_
        refine msHasEta hs hm hindN
          (fun ec H1 m1 hext1 hm1 => hQ false false ec H1 m1 (msStep_of_heapExt hext1) hm1)
          fun hasE => ?_
        cases hasE
        · simp only [↓reduceIte]; exact hQ true false 0#32 H m (msStep_refl _ _ H) hm
        · simp only [Bool.true_eq_false, ↓reduceIte]
          have hmemI : lk_tc_infer ∈ lkTcFullRecMod.fns :=
            lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
          refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemI
            (msRank2_lkInfer hs.inv hcut hk hm ht hRt fun rawTt H1 m1 hst1 hm1 hrawTt => ?_)
          refine msAdoptTcRes hs.inv hm1
            (fun ec H2 m2 hst2 hm2 =>
              hQ false false ec H2 m2 (msStep_trans_inv hs.inv hm hst1 hst2) hm2)
            fun htt0 hm1' => ?_
          obtain ⟨_, _, _, tTyE, htTyE⟩ := hrawTt htt0
          have hs1 := liveExprIn_msStep hst1 hRs hsE
          have hRs1 := rcReachMs_add1 (x := rawTt) (rcReach_step_inv hs.inv hm hst1 hRs)
          refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemI
            (msRank2_lkInfer hs.inv hcut hk hm1' hs1 hRs1 fun rawSt H2 m2 hst2 hm2 hrawSt => ?_)
          have hst02 := msStep_trans_inv hs.inv hm hst1 (msStep_weaken_add1 hst2)
          refine msAdoptTcRes hs.inv hm2
            (fun ec H3 m3 hst3 hm3 => by
              ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 =>
                hQ false false ec H4 m4 (msStep_trans_inv hs.inv hm
                  (msStep_trans_inv hs.inv hm hst02 (msStep_weaken_add1 hst3)) hst4) hm4)
            fun hst0 hm2' => ?_
          obtain ⟨_, _, _, sTy0E, hsTy0E⟩ := hrawSt hst0
          have htTy2 := liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env R H1 rawTt) htTyE
          have hmemD : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
            lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
          refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemD
            (msRank1_isDefEq hs.inv hcut hk hm2' htTy2
              (rcReachMs_add1 (rcReachMs_self_add1 R_env R H2 rawTt))
              hsTy0E (rcReachMs_self_add1 R_env _ H2 rawSt) fun ok eq err H3 m3 hst3 hm3 => ?_)
          have hst03 :=
          msStep_trans_inv hs.inv hm hst02 (msStep_weaken_add1 (msStep_weaken_add1 hst3))
          cases ok
          · simp only [↓reduceIte]
            ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 => by
              ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 =>
                hQ false false err H5 m5 (msStep_trans_inv hs.inv hm
                  (msStep_trans_inv hs.inv hm hst03 (msStep_weaken_add1 hst4)) hst5) hm5
          · simp only [Bool.true_eq_false, ↓reduceIte]
            cases eq
            · simp only [↓reduceIte]
              ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 => by
                ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 =>
                  hQ true false 0#32 H5 m5 (msStep_trans_inv hs.inv hm
                    (msStep_trans_inv hs.inv hm hst03 (msStep_weaken_add1 hst4)) hst5) hm5
            · simp only [Bool.true_eq_false, ↓reduceIte]
              refine msScopedLctxEnter hs.inv hm3 fun sh sn H4 m4 hext4 hm4 hrest => ?_
              have hst04 := msStep_ext_inv hs.inv hm hst03 hext4
              have hst24 := msStep_ext_inv hs.inv hm2' hst3 hext4
              have hcv4 : LiveCtorValIn H4 cvP cv :=
                liveCtorValIn_mono_on hst04 (heapClosed_reach H _) hRcvP hcvL
              have hRcv4 : RcReachMs R_env (rcAdd1 (rcAdd1 (rcAdd1 R rawTt) rawSt) sh) H4 cvP :=
                rcReachMs_add1 (rcReachMs_add1 (rcReachMs_add1
                  (rcReach_step_inv hs.inv hm hst04 hRcvP)))
              ecallC hs.env.ctorValNparams_ok hm4 hcv4 hRcv4 fun npRaw hnp _ => ?_
              ecallC hs.expr.natToU64Sat_ok hm4 hnp fun nparams _ => ?_
              ecallC hs.env.ctorValNfields_ok hm4 hcv4 hRcv4 fun nfRaw hnf _ => ?_
              ecallC hs.expr.natToU64Sat_ok hm4 hnf fun nfields _ => ?_
              have ht4 := liveExprIn_msStep hst04 hRt ht
              have hs4 := liveExprIn_msStep hst04 hRs hsE
              ecallC hs.inv.inc_ok hm4 (liveExprIn_liveObjAtH ht4) fun H5 m5 hext5 hm5 => ?_
              ecallC hs.inv.inc_ok hm5 (liveExprIn_liveObjAtH (liveExprIn_mono hext5.1 hs4))
                fun H6 m6 hext6 hm6 => ?_
              have hst46 : MsStep R_env (rcAdd1 (rcAdd1 (rcAdd1 R rawTt) rawSt) sh) H4 H6 :=
                msStep_of_heapExt (hext5.trans hext6)
              have hst06 := msStep_ext_inv hs.inv hm hst04 (hext5.trans hext6)
              have hs6 := liveExprIn_mono (hext5.trans hext6).1 hs4
              have ht6 := liveExprIn_mono (hext5.trans hext6).1 ht4
              have hsTy6 := liveExprIn_msStep (msStep_ext_inv hs.inv hm2' hst24 (hext5.trans hext6))
                (rcReachMs_self_add1 R_env _ H2 rawSt) hsTy0E
              have hin6 := liveNameIn_msStep hst06 hRindN hindN
              have hRin6 : RcReachMs R_env (rcAdd1 (rcAdd1 R rawTt) sh) H6 indNm :=
                rcReachMs_add1 (rcReachMs_add1 (rcReach_step_inv hs.inv hm hst06 hRindN))
              have hm6r : invMs H6
                  (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R rawTt) sh) rawSt) t) s) A F d k m6 :=
                hs.inv.inv_R_eq (by
                  rw [rcAdd1_comm_c (rcAdd1 R rawTt) rawSt sh]) hm6
              have hLeR6 : ∀ p, R p ≤
                  rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R rawTt) sh) rawSt) t) s p :=
                fun p => Nat.le_trans (rc_le_add1 _ _ p) (Nat.le_trans (rc_le_add1 _ _ p)
                  (Nat.le_trans (rc_le_add1 _ _ p) (Nat.le_trans (rc_le_add1 _ _ p)
                    (rc_le_add1 _ _ p))))
              have hLeSh6 : ∀ p, rcAdd1 (rcAdd1 R rawTt) sh p ≤
                  rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R rawTt) sh) rawSt) t) s p := fun p =>
                Nat.le_trans (rc_le_add1 _ _ p) (Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p))
              have hCh6 : ∀ {Ha Hb}, MsStep R_env (rcAdd1 (rcAdd1 R rawTt) sh) H6 Ha →
                  MsStep R_env (rcAdd1 (rcAdd1 R rawTt) sh) Ha Hb →
                  MsStep R_env (rcAdd1 (rcAdd1 R rawTt) sh) H6 Hb :=
                fun h1 h2 => msStep_trans_le hs.inv hLeSh6 hm6r h1 h2
              have hCleanCore : ∀ {H7 d7 m7 sTy oT oS ok eq err} (isOT isOS : Bool),
                  (isOT = false → oT = 1#64) → (isOS = false → oS = 1#64) →
                  MsStep R_env (rcAdd1 (rcAdd1 R rawTt) sh) H6 H7 →
                  invMs H7 (if isOS = true then
                    (if isOT = true then
                      rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R rawTt) sh) sTy) oT) oS
                     else rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R rawTt) sh) sTy) oS)
                    else (if isOT = true then rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R rawTt) sh) sTy) oT
                     else rcAdd1 (rcAdd1 (rcAdd1 R rawTt) sh) sTy)) A F d7 k m7 →
                  leanTcEtaStructClean (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                    rt tc sh sn rawTt sTy oT oS Q (ok, eq, err, ()) m7 := by
                intro H7 d7 m7 sTy oT oS ok eq err isOT isOS hOT0 hOS0 hst67 hm7
                dsimp only [leanTcEtaStructClean]
                have hDecT : ∀ {H8 m8}, MsStep R_env (rcAdd1 (rcAdd1 R rawTt) sh) H6 H8 →
                    invMs H8 (if isOT = true then
                      rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R rawTt) sh) sTy) oT
                      else rcAdd1 (rcAdd1 (rcAdd1 R rawTt) sh) sTy) A F d7 k m8 →
                    cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt oT
                      (mScopedLctxExit (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt tc sh sn
                        (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt sTy
                          (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt rawTt
                            (fun m' => Q (ok, eq, err, ()) m')))) m8 := by
                  intro H8 m8 hst68 hm8
                  have hFin : ∀ {H9 m9}, MsStep R_env (rcAdd1 (rcAdd1 R rawTt) sh) H6 H9 →
                      invMs H9 (rcAdd1 (rcAdd1 (rcAdd1 R rawTt) sh) sTy) A F d7 k m9 →
                      mScopedLctxExit (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt tc sh sn
                        (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt sTy
                          (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt rawTt
                            (fun m' => Q (ok, eq, err, ()) m'))) m9 := by
                    intro H9 m9 hst69 hm9
                    have hst49 : MsStep R_env (rcAdd1 (fun _ => 0) sh) H4 H9 :=
                      msStep_trans_le hs.inv (fun p => by simp only [rcAdd1]; omega) hm4
                        (msStep_of_heapExt (hext5.trans hext6))
                        (msStep_weaken (fun p => by simp only [rcAdd1]; omega) hst69)
                    have hm9c := hs.inv.inv_R_eq (rcAdd1_comm_c (rcAdd1 R rawTt) sh sTy) hm9
                    refine msScopedLctxExit hs.inv hrest hst49 hm9c fun H10 m10 hst10 hm10 => by
                      ecallC hs.inv.dec_ok hm10 fun _ H11 m11 hst11 hm11 => by
                        ecallC hs.inv.dec_ok hm11 fun _ H12 m12 hst12 hm12 =>
                          have h09 : MsStep R_env R H H9 :=
                            msStep_trans_inv hs.inv hm hst06
                              (msStep_weaken_add1 (msStep_weaken_add1 hst69))
                          hQ ok eq err H12 m12 (msStep_trans_inv hs.inv hm
                            (msStep_trans_inv hs.inv hm (msStep_trans_inv hs.inv hm h09
                              (msStep_weaken_add1 (msStep_weaken_add1 hst10)))
                              (msStep_weaken_add1 hst11)) hst12) hm12
                  cases isOT
                  · simp only [Bool.false_eq_true, ↓reduceIte] at hm8; rw [hOT0 rfl]
                    ecallC hs.inv.dec_scalar_ok hm8 fun _ m9 hm9 => hFin hst68 hm9
                  · simp only [↓reduceIte] at hm8
                    ecallC hs.inv.dec_ok hm8 fun _ H9 m9 hst9 hm9 =>
                      hFin (hCh6 hst68 (msStep_weaken_add1 hst9)) hm9
                cases isOS
                · simp only [Bool.false_eq_true, ↓reduceIte] at hm7; rw [hOS0 rfl]
                  ecallC hs.inv.dec_scalar_ok hm7 fun _ m8 hm8 => hDecT hst67 hm8
                · simp only [↓reduceIte] at hm7
                  have hm7o : invMs H7 (rcAdd1 (if isOT = true then
                      rcAdd1 (rcAdd1 (rcAdd1 R rawTt) sh) sTy |> fun X => rcAdd1 X oT
                      else rcAdd1 (rcAdd1 (rcAdd1 R rawTt) sh) sTy) oS) A F d7 k m7 :=
                    hs.inv.inv_R_eq (by cases isOT <;> rfl) hm7
                  ecallC hs.inv.dec_ok hm7o fun _ H8 m8 hst8 hm8 =>
                    hDecT (hCh6 hst67 (msStep_weaken (fun p => by
                      cases isOT
                      · exact rc_le_add1 _ _ p
                      · exact Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p)) hst8)) hm8
              have hPost : ∀ {H7 d7 m7 sTy ownT ownS ownTE ownSE},
                  MsStep R_env (rcAdd1 (rcAdd1 R rawTt) sh) H6 H7 →
                  invMs H7 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R rawTt) sh) sTy) ownT) ownS)
                    A F d7 k m7 →
                  LiveNameIn H7 indNm cv.induct →
                  RcReachMs R_env (rcAdd1 (rcAdd1 R rawTt) sh) H7 indNm →
                  LiveExprIn H7 ownT ownTE → LiveExprIn H7 ownS ownSE →
                  leanTcEtaStructPost (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                    rt tc sh sn indNm nparams rawTt sTy ownT ownS Q m7 := by
                intro H7 d7 m7 sTy ownT ownS ownTE ownSE hst67 hm7 hin7 hRin7 hot7 hos7
                dsimp only [leanTcEtaStructPost]
                have hLe7 : ∀ p, rcAdd1 (rcAdd1 R rawTt) sh p ≤
                    rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R rawTt) sh) sTy) ownT) ownS p :=
                  fun p => Nat.le_trans (rc_le_add1 _ _ p)
                    (Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p))
                refine msCollectAppArgs hs hm7 hos7 (rcReachMs_self_add1 R_env _ H7 ownS)
                  (fun m8 hm8 => by
                    rw [ite_eq_left rfl]
                    exact msFail hs.inv hm8 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
                      fun ec H8 m9 hext8 hm9 => by
                        have hm9b : invMs H8 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R rawTt) sh)
                            sTy) ownT) ownS) (bufA A 0#64 0) (bufF 0#64 0 [] F) d7 k m9 := by
                          simpa [bufA, bufF] using hm9
                        ecallC hs.vl.u64VecFree_ok (bufTok_zero A) hm9b fun m10 hm10 =>
                          hCleanCore true true (fun h => by cases h) (fun h => by cases h)
                            (hCh6 hst67 (msStep_of_heapExt hext8)) hm10)
                  fun sData sSz sHd _ sCapB sPtrs m8 hshd0 hsLen hsLe hsd0 hsTok _ _ hsPtrs
                      hm8 => ?_
                rw [ite_eq_right hshd0]
                have hCh7 : ∀ {Ha Hb}, MsStep R_env (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R rawTt)
                    sh) sTy) ownT) ownS) H7 Ha →
                    MsStep R_env (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R rawTt)
                      sh) sTy) ownT) ownS) Ha Hb →
                    MsStep R_env (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R rawTt)
                      sh) sTy) ownT) ownS) H7 Hb := fun h1 h2 => msStep_trans_inv hs.inv hm8 h1 h2
                exact ⟨sSz.toNat + 1, msEtaStructFieldLoop_ok hs hcut hk hsLen hsLe
                  (fun h => (hsd0 h).1) hCh7
                  (fun ok eq err H8 m9 hst78 hm9 => by
                    ecallC hs.vl.u64VecFree_ok (bufTok_of_imp hsTok) hm9 fun m10 hm10 =>
                      hCleanCore true true (fun h => by cases h) (fun h => by cases h)
                        (hCh6 hst67 (msStep_weaken hLe7 hst78)) hm10)
                  sSz.toNat (by omega) (msStep_refl _ _ H7) hm8 hin7
                  (rcReachMs_mono_le hLe7 hRin7) hot7
                  (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H7 ownT)) hsPtrs⟩
              have hCleanVec : ∀ {H7 d7 m7 fd1 fs1 fc1 b1 ptrs1 A1 F1 sTy oT oS ok eq err}
                  (isOT isOS : Bool), (isOT = false → oT = 1#64) → (isOS = false → oS = 1#64) →
                  MsStep R_env (rcAdd1 (rcAdd1 R rawTt) sh) H6 H7 →
                  ObjVecTok A F fd1 fs1 fc1 b1 ptrs1 A1 F1 →
                  invMs H7 (rcAddList (if isOS = true then
                    (if isOT = true then
                      rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R rawTt) sh) sTy) oT) oS
                     else rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R rawTt) sh) sTy) oS)
                    else (if isOT = true then rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R rawTt) sh) sTy) oT
                     else rcAdd1 (rcAdd1 (rcAdd1 R rawTt) sh) sTy)) ptrs1) A1 F1 d7 k m7 →
                  cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) "lk_tc_obj_vec_free" t3
                    (rt, fd1, fs1, ())
                    (leanTcEtaStructClean (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                      rt tc sh sn rawTt sTy oT oS Q (ok, eq, err, ())) m7 := by
                intro H7 d7 m7 fd1 fs1 fc1 b1 ptrs1 A1 F1 sTy oT oS ok eq err isOT isOS hOT0 hOS0
                  hst67 htok1 hm7
                ecallC hs.vl.objVecFree_ok htok1 hm7 fun H8 m8 hst8 hm8 =>
                  hCleanCore isOT isOS hOT0 hOS0 (hCh6 hst67 (msStep_weaken (fun p => by
                    cases isOS <;> cases isOT
                    · exact rc_le_add1 _ _ p
                    · exact Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p)
                    · exact Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p)
                    · exact Nat.le_trans (rc_le_add1 _ _ p)
                        (Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p))) hst8)) hm8
              ecallC hs.expr.getAppNumArgs_ok hm6r hs6 fun nArgs _ _ _ _ => ?_; dsimp only
              by_cases hltN : nArgs.ult (nparams + nfields) = true
              · rw [ite_eq_left hltN]
                exact ⟨lkExprSize sTy0E + 1, msEtaStructPiLoop_ok hs hCh6 hPost hCleanVec
                  (lkExprSize sTy0E) (Nat.le_refl _) (msStep_refl _ _ H6) (objVecTok_empty A F)
                  (by simpa [rcAddList] using hm6r) hsTy6 hin6 hRin6 ht6 hs6 fun _ h => by cases h⟩
              · rw [ite_eq_right hltN]
                exact hPost (msStep_refl _ _ H6) hm6r hin6 hRin6 ht6 hs6

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 msTcGetCinfo
#assert_std3 msHasEta
#assert_std3 msExprEqv
#assert_std3 msRank1_isDefEqOffset
#assert_std3 msRank2_isDefEqArgs
#assert_std3 msRank2_isDefEqApp
#assert_std3 msRank2_isDefEqBinding
#assert_std3 msRank3_tryUnfoldProjApp
#assert_std3 msRank3_quickIsDefEq
#assert_std3 msRank4_tryStrLitExp
#assert_std3 msRank7_isDefEqProofIrrel
#assert_std3 msRank5_tryEtaStruct

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermDefEq
