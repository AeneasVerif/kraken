/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermWhnfNat
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermRec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermDefEq
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Total Memory-Safe Termination of `DefEq.lean` Part 2 (`SingleFile/UnivTcTotalTermDefEq2`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) Track `hSafe-A1` shard proving
total memory-safe termination for the remaining 7 `DefEq.lean` functions of `lkTcFullRecMod`:
1. **`lean__tc_is_unit_like` (Rank 7):** Unconditional termination on arbitrary ill-typed/cyclic
   terms via `2 ^ 64 - d` (`Nodup` `LocalCtx` chain bound!) on BOTH `leanTcUnitPiLoop` AND
   `leanTcUnitFieldLoop` (plus `k' < k` from `msRank6_lkIsProp` on the recursive `is_unit_like`
   call!).
2. **`lean__tc_is_def_eq_unit_like` (Rank 8)**
3. **`lean__tc_eta_expand_iota_reduce_recursor` (Rank 10)** & **`lean__tc_try_eta_expansion_core`
   (Rank 11)**
4. **`lean__tc_lazy_delta_reduction_step` (Rank 4)**, **`lean__tc_lazy_delta_proj_reduction`
   (Rank 5)**, & **`lean__tc_lazy_delta_reduction` (Rank 6)** (explicit `tc->fuel` decrement loops).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermDefEq2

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
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
  (kBudget kBudget_pos kBudget_sub1_fuel kBudget_sub1_rank)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (rcAdd1 rc_le_add1 bufA bufF BufTok)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase (rcAddList)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  (LkHeapExt liveExprIn_liveObjAtH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermWhnfNat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermInfer
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermDefEq
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcTotalTermDefEq2 leaked arch imports: {arch.toList}"

private theorem ext_mem_de2 (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩; rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact he

private theorem cCall_ext_de2 {Γext : Env} {n : Nat} {nm : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {cont : Post bs}
    (h : Γext nm as bs xs m cont (fun _ _ _ _ => False))
    (hex : (lkTcFullRecExterns.any fun e =>
      e.name == nm && Ty.listBeq e.as as && Ty.listBeq e.rs bs) = true) :
    cCall (lkTcFullStepPrev Γext n) nm as bs xs cont m :=
  cCall_fullRec_ext (ex := Extern.mk nm as bs) (ext_mem_de2 _ hex) h

local macro "ecallC" h:term : tactic =>
  `(tactic| (refine cCall_ext_de2 ($h) (by decide)))

local macro "mlistC" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

public section

/-! ## 1. `lean__tc_is_unit_like` (Rank 7, `2 ^ 64 - d` Unconditional Termination!) -/

private theorem msUnitFieldLoop_ok {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H0 R0 A0 F0 k sh sn ind aData aCapB aPtrs} {Q : Post tExpB}
    (hCh0 : ∀ {Ha Hb}, MsStep R_env (rcAdd1 R0 sh) H0 Ha →
      MsStep R_env (rcAdd1 R0 sh) Ha Hb → MsStep R_env (rcAdd1 R0 sh) H0 Hb)
    (hClean : ∀ ok eq err {H1 d1 m1}, MsStep R_env (rcAdd1 R0 sh) H0 H1 →
      invMs H1 (rcAdd1 (rcAdd1 R0 sh) ind) (bufA A0 aData aCapB) (bufF aData aCapB aPtrs F0)
        d1 k m1 →
      leanTcUnitClean (lkTcFullStepPrev Γext (kBudget M k 7 0 - 1)) rt tc sh sn ind aData Q
        (ok, eq, err, ()) m1) :
    ∀ (rem : Nat) {H d cTy cTyE m}, 2 ^ 64 - d ≤ rem → k ≤ fl →
      MsStep R_env (rcAdd1 R0 sh) H0 H →
      invMs H (rcAdd1 (rcAdd1 (rcAdd1 R0 sh) ind) cTy)
        (bufA A0 aData aCapB) (bufF aData aCapB aPtrs F0) d k m →
      LiveExprIn H cTy cTyE →
      leanTcUnitFieldLoop (lkTcFullStepPrev Γext (kBudget M k 7 0 - 1))
        rt tc st sh sn ind aData Q (rem + 1) cTy m := by
  intro rem; induction rem with
  | zero =>
    intro H d cTy cTyE m hrem hk hst0 hm hcTy
    dsimp only [leanTcUnitFieldLoop]
    have hdGe : d = 2 ^ 64 := by have := hs.inv.inv_lctx_le hm; omega
    have hLeSh : ∀ p, rcAdd1 R0 sh p ≤ rcAdd1 (rcAdd1 (rcAdd1 R0 sh) ind) cTy p := fun p =>
      Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p)
    ecallC hs.inv.tag_expr_ok hm hcTy fun tag _ _ _ _ _ _ _ h7 _ _ _ _ _ => ?_; dsimp only
    by_cases ht7 : tag ≠ 7#32
    · rw [ite_eq_left ht7]
      ecallC hs.inv.dec_ok hm fun _ H1 m1 hst1 hm1 =>
        hClean true true 0#32 (hCh0 hst0 (msStep_weaken_add1 hst1)) hm1
    · rw [ite_eq_right ht7]; obtain ⟨bnE, bdE, bbE, biE, rfl⟩ := h7 (Decidable.of_not_not ht7)
      refine cgetPi1 hs.inv hm hcTy (rcReachMs_self_add1 R_env _ H cTy) fun hdDom hRhd hhd => ?_
      have hNextDom : ∀ {H1 m1}, MsStep R_env (rcAdd1 (rcAdd1 (rcAdd1 R0 sh) ind) cTy) H H1 →
          invMs H1 (rcAdd1 (rcAdd1 (rcAdd1 R0 sh) ind) cTy)
            (bufA A0 aData aCapB) (bufF aData aCapB aPtrs F0) d k m1 →
          leanTcUnitFieldStep (lkTcFullStepPrev Γext (kBudget M k 7 0 - 1))
            rt tc st sh sn ind aData cTy hdDom Q
            (leanTcUnitFieldLoop (lkTcFullStepPrev Γext (kBudget M k 7 0 - 1))
              rt tc st sh sn ind aData Q 0) m1 := by
        intro H1 m1 hst1 hm1
        dsimp only [leanTcUnitFieldStep]
        have hcTy1 := liveExprIn_msStep hst1 (rcReachMs_self_add1 R_env _ H cTy) hcTy
        have hhd1 := liveExprIn_msStep hst1 hRhd hhd
        have hRhd1 := rcReach_step_inv hs.inv hm hst1 hRhd
        refine cgetPi0 hs.inv hm1 hcTy1 (rcReachMs_self_add1 R_env _ H1 cTy) fun bn hRbn hbn => ?_
        ecallC hs.expr.binderInfo_ok hm1 hcTy1 (Or.inr ⟨bnE, bdE, bbE, biE, rfl⟩)
          fun bi m2 hm2 => ?_; dsimp only
        ecallC hs.vl.lctxMkCdeclFresh_ok hm2 hbn hRbn hhd1 hRhd1 fun xRaw H2 m3 hst2 hm3 hx => ?_
        have hst02 := hCh0 hst0 (msStep_weaken hLeSh (msStep_trans_inv hs.inv hm hst1 hst2))
        refine msAdoptExpr hs.inv hm3
          (fun ec H3 m4 hext3 hm4 => by
            ecallC hs.inv.dec_ok hm4 fun _ H4 m5 hst4 hm5 =>
              hClean false false ec
                (hCh0 (hCh0 hst02 (msStep_of_heapExt hext3)) (msStep_weaken_add1 hst4)) hm5)
          fun hx0 hm3' => ?_
        rw [ite_eq_right hx0] at hm3'
        have hdLt := hs.inv.inv_lctx_le hm3'; omega
      dsimp only [mTcIsPropCall]
      have hmemP : lk_tc_is_prop ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
      refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemP
        (msRank6_lkIsProp hs hcut hprev hk hm hhd hRhd fun p H1 m1 hst1 hm1 hlt1 => ?_); dsimp only
      by_cases hp2 : p = 2#32
      · rw [ite_eq_left hp2]
        exact msErrCode hs.inv hm1 fun ec H2 m2 hext2 hm2 => by
          ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 =>
            hClean false false ec (hCh0 (hCh0 (hCh0 hst0 (msStep_weaken hLeSh hst1))
              (msStep_of_heapExt hext2)) (msStep_weaken_add1 hst3)) hm3
      · rw [ite_eq_right hp2]
        by_cases hp1 : p = 1#32
        · rw [ite_eq_left (by simp [hp1])]; exact hNextDom hst1 hm1
        · rw [ite_eq_right (by simp [hp1])]
          obtain ⟨k1, hk1, hm1k⟩ := hlt1 hp2
          have hmemU : lean__tc_is_unit_like ∈ lkTcFullRecMod.fns :=
            lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistC)
          refine cCall_fullRec_fn (kBudget_sub1_fuel hk1 (by decide) (Nat.zero_le M)) hmemU
            ((hprev k1 (Nat.lt_of_lt_of_le hk1 hk)).isUnitLike_ok (Nat.le_refl k1) hm1k
              (liveExprIn_msStep hst1 hRhd hhd) (rcReach_step_inv hs.inv hm hst1 hRhd)
              fun ok hu err H2 m2 hst2 hm2 => ?_)
          have hm2' := hs.inv.inv_mono (Nat.le_of_lt hk1) hm2
          have hst02 := msStep_trans_inv hs.inv hm hst1 hst2
          cases ok
          · simp only [↓reduceIte]
            ecallC hs.inv.dec_ok hm2' fun _ H3 m3 hst3 hm3 =>
              hClean false false err (hCh0 (hCh0 hst0 (msStep_weaken hLeSh hst02))
                (msStep_weaken_add1 hst3)) hm3
          · simp only [Bool.true_eq_false, ↓reduceIte]
            cases hu
            · simp only [↓reduceIte]
              ecallC hs.inv.dec_ok hm2' fun _ H3 m3 hst3 hm3 =>
                hClean true false 0#32 (hCh0 (hCh0 hst0 (msStep_weaken hLeSh hst02))
                  (msStep_weaken_add1 hst3)) hm3
            · simp only [Bool.true_eq_false, ↓reduceIte]; exact hNextDom hst02 hm2'
  | succ rem ih =>
    intro H d cTy cTyE m hrem hk hst0 hm hcTy
    dsimp only [leanTcUnitFieldLoop]
    have hLeSh : ∀ p, rcAdd1 R0 sh p ≤ rcAdd1 (rcAdd1 (rcAdd1 R0 sh) ind) cTy p := fun p =>
      Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p)
    ecallC hs.inv.tag_expr_ok hm hcTy fun tag _ _ _ _ _ _ _ h7 _ _ _ _ _ => ?_; dsimp only
    by_cases ht7 : tag ≠ 7#32
    · rw [ite_eq_left ht7]
      ecallC hs.inv.dec_ok hm fun _ H1 m1 hst1 hm1 =>
        hClean true true 0#32 (hCh0 hst0 (msStep_weaken_add1 hst1)) hm1
    · rw [ite_eq_right ht7]; obtain ⟨bnE, bdE, bbE, biE, rfl⟩ := h7 (Decidable.of_not_not ht7)
      refine cgetPi1 hs.inv hm hcTy (rcReachMs_self_add1 R_env _ H cTy) fun hdDom hRhd hhd => ?_
      have hNextDom : ∀ {H1 m1}, MsStep R_env (rcAdd1 (rcAdd1 (rcAdd1 R0 sh) ind) cTy) H H1 →
          invMs H1 (rcAdd1 (rcAdd1 (rcAdd1 R0 sh) ind) cTy)
            (bufA A0 aData aCapB) (bufF aData aCapB aPtrs F0) d k m1 →
          leanTcUnitFieldStep (lkTcFullStepPrev Γext (kBudget M k 7 0 - 1))
            rt tc st sh sn ind aData cTy hdDom Q
            (leanTcUnitFieldLoop (lkTcFullStepPrev Γext (kBudget M k 7 0 - 1))
              rt tc st sh sn ind aData Q (rem + 1)) m1 := by
        intro H1 m1 hst1 hm1
        dsimp only [leanTcUnitFieldStep]
        have hcTy1 := liveExprIn_msStep hst1 (rcReachMs_self_add1 R_env _ H cTy) hcTy
        have hhd1 := liveExprIn_msStep hst1 hRhd hhd
        have hRhd1 := rcReach_step_inv hs.inv hm hst1 hRhd
        refine cgetPi0 hs.inv hm1 hcTy1 (rcReachMs_self_add1 R_env _ H1 cTy) fun bn hRbn hbn => ?_
        ecallC hs.expr.binderInfo_ok hm1 hcTy1 (Or.inr ⟨bnE, bdE, bbE, biE, rfl⟩)
          fun bi m2 hm2 => ?_; dsimp only
        ecallC hs.vl.lctxMkCdeclFresh_ok hm2 hbn hRbn hhd1 hRhd1 fun xRaw H2 m3 hst2 hm3 hx => ?_
        have hst02 := hCh0 hst0 (msStep_weaken hLeSh (msStep_trans_inv hs.inv hm hst1 hst2))
        refine msAdoptExpr hs.inv hm3
          (fun ec H3 m4 hext3 hm4 => by
            ecallC hs.inv.dec_ok hm4 fun _ H4 m5 hst4 hm5 =>
              hClean false false ec
                (hCh0 (hCh0 hst02 (msStep_of_heapExt hext3)) (msStep_weaken_add1 hst4)) hm5)
          fun hx0 hm3' => ?_
        rw [ite_eq_right hx0] at hm3'
        obtain ⟨fid, hxE⟩ := hx hx0
        have hcTy2 := liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env _ H1 cTy) hcTy1
        refine cgetPi2 hs.inv hm3' hcTy2 (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H2 cTy))
          fun bb hRbb hbb => ?_
        ecallC hs.expr.inst1_ok hm3' hbb
          (hRbb _ (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H2 cTy)))
          hxE (rcReachMs_self_add1 R_env _ H2 xRaw) fun nxt0Raw H3 m4 hst3 hm4 hnxt0 => ?_
        have hst03 := hCh0 hst02 (msStep_weaken hLeSh (msStep_weaken_add1 hst3))
        refine msAdoptExpr hs.inv hm4
          (fun ec H4 m5 hext4 hm5 => by
            ecallC hs.inv.dec_ok hm5 fun _ H5 m6 hst5 hm6 => by
              ecallC hs.inv.dec_ok hm6 fun _ H6 m7 hst6 hm7 =>
                hClean false false ec (hCh0 (hCh0 (hCh0 hst03 (msStep_of_heapExt hext4))
                  (msStep_weaken hLeSh hst5)) (msStep_weaken_add1 hst6)) hm7)
          fun hn00 hm4' => ?_
        obtain ⟨nxt0E, hnxt0E, _⟩ := hnxt0 hn00
        have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
          lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
        refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemW
          (msRank3_lkWhnf hs hcut hprev hk hm4' hnxt0E (rcReachMs_self_add1 R_env _ H3 nxt0Raw)
            fun nxtRaw H4 m5 hst4 hm5 hnxt => ?_)
        have hst04 :=
          hCh0 hst03 (msStep_weaken hLeSh (msStep_weaken_add1 (msStep_weaken_add1 hst4)))
        refine msAdoptTcRes hs.inv hm5
          (fun ec H5 m6 hst5 hm6 => by
            have hst05 := hCh0 hst04
              (msStep_weaken hLeSh (msStep_weaken_add1 (msStep_weaken_add1 hst5)))
            ecallC hs.inv.dec_ok hm6 fun _ H6 m7 hst6 hm7 => by
              ecallC hs.inv.dec_ok hm7 fun _ H7 m8 hst7 hm8 => by
                ecallC hs.inv.dec_ok hm8 fun _ H8 m9 hst8 hm9 =>
                  hClean false false ec (hCh0 (hCh0 (hCh0 hst05
                    (msStep_weaken hLeSh (msStep_weaken_add1 hst6)))
                    (msStep_weaken hLeSh hst7)) (msStep_weaken_add1 hst8)) hm9)
          fun hnxt0' hm5' => ?_
        obtain ⟨nxtE, hnxtE⟩ := hnxt hnxt0'
        have hR4 : rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R0 sh) ind) cTy) xRaw) nxt0Raw)
            nxtRaw = rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R0 sh) ind) nxtRaw) xRaw)
            nxt0Raw) cTy := by funext p; unfold rcAdd1; omega
        have hm5a := hs.inv.inv_R_eq hR4 hm5'
        ecallC hs.inv.dec_ok hm5a fun _ H5 m6 hst5 hm6 => by
          ecallC hs.inv.dec_ok hm6 fun _ H6 m7 hst6 hm7 => by
            ecallC hs.inv.dec_ok hm7 fun _ H7 m8 hst7 hm8 => ?_
            have hst47 : MsStep R_env (rcAdd1 (rcAdd1 (rcAdd1 R0 sh) ind) nxtRaw) H4 H7 :=
              msStep_trans_le hs.inv (fun p => Nat.le_trans (rc_le_add1 _ _ p)
                (Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p))) hm5a
                (msStep_trans_le hs.inv (fun p => Nat.le_trans (rc_le_add1 _ _ p)
                  (Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p))) hm5a
                  (msStep_weaken_add1 (msStep_weaken_add1 hst5)) (msStep_weaken_add1 hst6)) hst7
            have hnxt7 := liveExprIn_msStep hst47 (rcReachMs_self_add1 R_env _ H4 nxtRaw) hnxtE
            have hst07 := hCh0 hst04 (msStep_weaken (fun p =>
              Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p)) hst47)
            have hdLe' := hs.inv.inv_lctx_le hm8
            exact ih (by omega) hk hst07 hm8 hnxt7
      dsimp only [mTcIsPropCall]
      have hmemP : lk_tc_is_prop ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
      refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemP
        (msRank6_lkIsProp hs hcut hprev hk hm hhd hRhd fun p H1 m1 hst1 hm1 hlt1 => ?_); dsimp only
      by_cases hp2 : p = 2#32
      · rw [ite_eq_left hp2]
        exact msErrCode hs.inv hm1 fun ec H2 m2 hext2 hm2 => by
          ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 =>
            hClean false false ec (hCh0 (hCh0 (hCh0 hst0 (msStep_weaken hLeSh hst1))
              (msStep_of_heapExt hext2)) (msStep_weaken_add1 hst3)) hm3
      · rw [ite_eq_right hp2]
        by_cases hp1 : p = 1#32
        · rw [ite_eq_left (by simp [hp1])]; exact hNextDom hst1 hm1
        · rw [ite_eq_right (by simp [hp1])]
          obtain ⟨k1, hk1, hm1k⟩ := hlt1 hp2
          have hmemU : lean__tc_is_unit_like ∈ lkTcFullRecMod.fns :=
            lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistC)
          refine cCall_fullRec_fn (kBudget_sub1_fuel hk1 (by decide) (Nat.zero_le M)) hmemU
            ((hprev k1 (Nat.lt_of_lt_of_le hk1 hk)).isUnitLike_ok (Nat.le_refl k1) hm1k
              (liveExprIn_msStep hst1 hRhd hhd) (rcReach_step_inv hs.inv hm hst1 hRhd)
              fun ok hu err H2 m2 hst2 hm2 => ?_)
          have hm2' := hs.inv.inv_mono (Nat.le_of_lt hk1) hm2
          have hst02 := msStep_trans_inv hs.inv hm hst1 hst2
          cases ok
          · simp only [↓reduceIte]
            ecallC hs.inv.dec_ok hm2' fun _ H3 m3 hst3 hm3 =>
              hClean false false err (hCh0 (hCh0 hst0 (msStep_weaken hLeSh hst02))
                (msStep_weaken_add1 hst3)) hm3
          · simp only [Bool.true_eq_false, ↓reduceIte]
            cases hu
            · simp only [↓reduceIte]
              ecallC hs.inv.dec_ok hm2' fun _ H3 m3 hst3 hm3 =>
                hClean true false 0#32 (hCh0 (hCh0 hst0 (msStep_weaken hLeSh hst02))
                  (msStep_weaken_add1 hst3)) hm3
            · simp only [Bool.true_eq_false, ↓reduceIte]; exact hNextDom hst02 hm2'

private theorem instRev_buf0_ok {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {H R A F d k e eE data capB ptrs cnt m} {Q : Post t1}
    (hm : invMs H R (bufA A data capB) (bufF data capB ptrs F) d k m)
    (hd0 : data = 0#64 → ptrs = []) (hlenLe : ptrs.length ≤ 0x01000000)
    (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hptrs : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env R H p)
    (hcnt : cnt.toNat ≤ ptrs.length)
    (hk : ∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r)
        (bufA A data capB) (bufF data capB ptrs F) d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    Γext "lk_expr_instantiate_rev" t4 t1 (rt, e, cnt, data, ()) m Q (fun _ _ _ _ => False) := by
  have hEq : data + 0#64 * 8#64 = data := by bv_omega
  rw [← hEq]
  exact hs.expr.instRev_buf_ok hm hd0 hlenLe he hRe hptrs
    (by rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega) hk

private theorem msUnitParamLoop_ok {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H0 R0 A0 F0 k sh sn ind aData aCapB aPtrs aSz} {Q : Post tExpB} (hk : k ≤ fl)
    (hlen : aPtrs.length = aSz.toNat) (hszLe : aSz.toNat ≤ 0x01000000)
    (ha0 : aData = 0#64 → aPtrs = [])
    (hCh0 : ∀ {Ha Hb}, MsStep R_env (rcAdd1 R0 sh) H0 Ha →
      MsStep R_env (rcAdd1 R0 sh) Ha Hb → MsStep R_env (rcAdd1 R0 sh) H0 Hb)
    (hClean : ∀ ok eq err {H1 d1 m1}, MsStep R_env (rcAdd1 R0 sh) H0 H1 →
      invMs H1 (rcAdd1 (rcAdd1 R0 sh) ind) (bufA A0 aData aCapB) (bufF aData aCapB aPtrs F0)
        d1 k m1 →
      leanTcUnitClean (lkTcFullStepPrev Γext (kBudget M k 7 0 - 1)) rt tc sh sn ind aData Q
        (ok, eq, err, ()) m1) :
    ∀ (steps : Nat) {H d cTy cTyE i m}, aSz.toNat - i.toNat ≤ steps → i.toNat ≤ aSz.toNat →
      MsStep R_env (rcAdd1 R0 sh) H0 H →
      invMs H (rcAdd1 (rcAdd1 (rcAdd1 R0 sh) ind) cTy)
        (bufA A0 aData aCapB) (bufF aData aCapB aPtrs F0) d k m →
      LiveExprIn H cTy cTyE →
      (∀ p ∈ aPtrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env (rcAdd1 (rcAdd1 R0 sh) ind) H p) →
      leanTcUnitParamLoop (lkTcFullStepPrev Γext (kBudget M k 7 0 - 1))
        rt tc st sh sn ind aData aSz Q (steps + 1) cTy i m := by
  intro steps; induction steps with
  | zero =>
    intro H d cTy cTyE i m hrem hle hst0 hm hcTy haP
    dsimp only [leanTcUnitParamLoop]
    have hult : i.ult aSz = false := by simp only [BitVec.ult, decide_eq_false_iff_not]; omega
    rw [ite_eq_right (by rw [hult]; decide)]
    have haP1 : ∀ p ∈ aPtrs, ∃ aE, LiveExprIn H p aE ∧
        RcReachMs R_env (rcAdd1 (rcAdd1 (rcAdd1 R0 sh) ind) cTy) H p := fun p hp =>
      let ⟨aE, haE, hRp⟩ := haP p hp; ⟨aE, haE, rcReachMs_add1 hRp⟩
    ecallC instRev_buf0_ok hs hm ha0 (by omega) hcTy (rcReachMs_self_add1 R_env _ H cTy) haP1
      (by rw [hlen]; exact Nat.le_refl _)
      fun cty1Raw H1 m1 hst1 hm1 hcty1 => ?_
    have hLeSh : ∀ p, rcAdd1 R0 sh p ≤ rcAdd1 (rcAdd1 (rcAdd1 R0 sh) ind) cTy p := fun p =>
      Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p)
    have hst01 := hCh0 hst0 (msStep_weaken hLeSh hst1)
    refine msAdoptExpr hs.inv hm1
      (fun ec H2 m2 hext2 hm2 => by
        ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 =>
          hClean false false ec
            (hCh0 (hCh0 hst01 (msStep_of_heapExt hext2)) (msStep_weaken_add1 hst3)) hm3)
      fun hc10 hm1' => ?_
    obtain ⟨cty1E, hcty1E⟩ := hcty1 hc10
    have hm1c := hs.inv.inv_R_eq (rcAdd1_comm_c (rcAdd1 (rcAdd1 R0 sh) ind) cTy cty1Raw) hm1'
    ecallC hs.inv.dec_ok hm1c fun _ H2 m2 hst2 hm2 =>
      ⟨2 ^ 64 - d + 1, msUnitFieldLoop_ok hs hcut hprev hCh0 hClean (2 ^ 64 - d) (Nat.le_refl _)
        hk (hCh0 hst01 (msStep_weaken (fun p => Nat.le_trans (rc_le_add1 _ _ p)
          (rc_le_add1 _ _ p)) hst2)) hm2
        (liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env _ H1 cty1Raw) hcty1E)⟩
  | succ steps ih =>
    intro H d cTy cTyE i m hrem hle hst0 hm hcTy haP
    dsimp only [leanTcUnitParamLoop]
    by_cases hult : i.ult aSz = true
    · rw [ite_eq_left hult]
      have hilt : i.toNat < aSz.toNat := by
        simp only [BitVec.ult, decide_eq_true_eq] at hult; exact hult
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      ecallC hs.inv.tag_expr_ok hm hcTy fun tag _ _ _ _ _ _ _ h7 _ _ _ _ _ => ?_; dsimp only
      by_cases ht7 : tag ≠ 7#32
      · rw [ite_eq_left ht7]
        ecallC hs.inv.dec_ok hm fun _ H1 m1 hst1 hm1 =>
          hClean true false 0#32 (hCh0 hst0 (msStep_weaken_add1 hst1)) hm1
      · rw [ite_eq_right ht7]; obtain ⟨nm, domE, bbE, bi, rfl⟩ := h7 (Decidable.of_not_not ht7)
        refine cgetPi2 hs.inv hm hcTy (rcReachMs_self_add1 R_env _ H cTy) fun bb _ hbb => ?_
        ecallC hs.inv.inc_ok hm (liveExprIn_liveObjAtH hbb) fun H1 m1 hext1 hm1 => ?_
        have hm1c := hs.inv.inv_R_eq (rcAdd1_comm_c (rcAdd1 (rcAdd1 R0 sh) ind) cTy bb) hm1
        ecallC hs.inv.dec_ok hm1c fun _ H2 m2 hst2 hm2 => ?_
        have hst02I : MsStep R_env (rcAdd1 (rcAdd1 R0 sh) ind) H H2 :=
          msStep_trans_le hs.inv (rc_le_add1 _ cTy) hm
            (msStep_of_heapExt hext1) (msStep_weaken_add1 hst2)
        exact ih (by omega) (by omega) (hCh0 hst0 (msStep_weaken_add1 hst02I)) hm2
          (liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env _ H1 bb) (liveExprIn_mono hext1.1 hbb))
          fun p hp => let ⟨aE, haE, hRp⟩ := haP p hp
            ⟨aE, liveExprIn_msStep hst02I hRp haE,
              rcReach_step_le hs.inv (rc_le_add1 _ cTy) hm hst02I hRp⟩
    · rw [ite_eq_right hult]
      have haP1 : ∀ p ∈ aPtrs, ∃ aE, LiveExprIn H p aE ∧
          RcReachMs R_env (rcAdd1 (rcAdd1 (rcAdd1 R0 sh) ind) cTy) H p := fun p hp =>
        let ⟨aE, haE, hRp⟩ := haP p hp; ⟨aE, haE, rcReachMs_add1 hRp⟩
      ecallC instRev_buf0_ok hs hm ha0 (by omega) hcTy (rcReachMs_self_add1 R_env _ H cTy) haP1
        (by rw [hlen]; exact Nat.le_refl _)
        fun cty1Raw H1 m1 hst1 hm1 hcty1 => ?_
      have hLeSh : ∀ p, rcAdd1 R0 sh p ≤ rcAdd1 (rcAdd1 (rcAdd1 R0 sh) ind) cTy p := fun p =>
        Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p)
      have hst01 := hCh0 hst0 (msStep_weaken hLeSh hst1)
      refine msAdoptExpr hs.inv hm1
        (fun ec H2 m2 hext2 hm2 => by
          ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 =>
            hClean false false ec
              (hCh0 (hCh0 hst01 (msStep_of_heapExt hext2)) (msStep_weaken_add1 hst3)) hm3)
        fun hc10 hm1' => ?_
      obtain ⟨cty1E, hcty1E⟩ := hcty1 hc10
      have hm1c := hs.inv.inv_R_eq (rcAdd1_comm_c (rcAdd1 (rcAdd1 R0 sh) ind) cTy cty1Raw) hm1'
      ecallC hs.inv.dec_ok hm1c fun _ H2 m2 hst2 hm2 =>
        ⟨2 ^ 64 - d + 1, msUnitFieldLoop_ok hs hcut hprev hCh0 hClean (2 ^ 64 - d) (Nat.le_refl _)
          hk (hCh0 hst01 (msStep_weaken (fun p => Nat.le_trans (rc_le_add1 _ _ p)
            (rc_le_add1 _ _ p)) hst2)) hm2
          (liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env _ H1 cty1Raw) hcty1E)⟩

private theorem msUnitPiLoop_ok {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H0 R0 A0 F0 d0 k t tE sh sn} {Q : Post tExpB} (hk : k ≤ fl)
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
    ∀ (rem : Nat) {H d ind indE m}, 2 ^ 64 - d ≤ rem →
      MsStep R_env (rcAdd1 R0 sh) H0 H →
      invMs H (rcAdd1 (rcAdd1 R0 sh) ind) A0 F0 d k m →
      LiveExprIn H ind indE → LiveExprIn H t tE → RcReachMs R_env (rcAdd1 R0 sh) H t →
      leanTcUnitPiLoop (lkTcFullStepPrev Γext (kBudget M k 7 0 - 1))
        rt tc st pool t sh sn Q (rem + 1) ind m := by
  have hCl0 : ∀ {H1 d1 m1 ind1 ok eq err}, MsStep R_env (rcAdd1 R0 sh) H0 H1 →
      invMs H1 (rcAdd1 (rcAdd1 R0 sh) ind1) A0 F0 d1 k m1 →
      cDec (lkTcFullStepPrev Γext (kBudget M k 7 0 - 1)) rt ind1
        (mScopedLctxExit (lkTcFullStepPrev Γext (kBudget M k 7 0 - 1)) rt tc sh sn
          (fun m' => Q (ok, eq, err, ()) m')) m1 := by
    intro H1 d1 m1 ind1 ok eq err hst1 hm1
    ecallC hs.inv.dec_ok hm1 fun _ H2 m2 hst2 hm2 =>
      have h02 := hCh0 hst1 hst2
      msScopedLctxExit hs.inv hrest h02 hm2 fun H3 m3 hst3 hm3 =>
        hQ ok eq err H3 m3 (hChR0 (msStep_weaken_add1 h02) hst3) hm3
  have hAfterPi : ∀ {H d ind indE m}, MsStep R_env (rcAdd1 R0 sh) H0 H →
      invMs H (rcAdd1 (rcAdd1 R0 sh) ind) A0 F0 d k m →
      LiveExprIn H ind indE → LiveExprIn H t tE → RcReachMs R_env (rcAdd1 R0 sh) H t →
      leanTcUnitAfterPi (lkTcFullStepPrev Γext (kBudget M k 7 0 - 1))
        rt tc st pool t sh sn ind Q m := by
    intro H d ind indE m hst0 hm hind ht hRt
    dsimp only [leanTcUnitAfterPi]
    refine msCollectAppArgs hs hm hind (rcReachMs_self_add1 R_env _ H ind)
      (fun m1 hm1 => by
        rw [ite_eq_left rfl]
        exact msFail hs.inv hm1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H1 m2 hext1 hm2 => by
          dsimp only [leanTcUnitClean]
          have hm2b : invMs H1 (rcAdd1 (rcAdd1 R0 sh) ind)
              (bufA A0 0#64 0) (bufF 0#64 0 [] F0) d k m2 := by simpa [bufA, bufF] using hm2
          ecallC hs.vl.u64VecFree_ok (bufTok_zero A0) hm2b fun m3 hm3 =>
            hCl0 (hCh0 hst0 (msStep_of_heapExt hext1)) hm3)
      fun aData aSz hd hdE aCapB aPtrs m1 hhd0 hlen hszLe ha0 haTok hhd hRhd haPtrs hm1 => ?_
    rw [ite_eq_right hhd0]
    have hClean : ∀ ok eq err {H1 d1 m1}, MsStep R_env (rcAdd1 R0 sh) H0 H1 →
        invMs H1 (rcAdd1 (rcAdd1 R0 sh) ind) (bufA A0 aData aCapB) (bufF aData aCapB aPtrs F0)
          d1 k m1 →
        leanTcUnitClean (lkTcFullStepPrev Γext (kBudget M k 7 0 - 1)) rt tc sh sn ind aData Q
          (ok, eq, err, ()) m1 := by
      intro ok eq err H1 d1 m1 hst1 hm1'
      dsimp only [leanTcUnitClean]
      ecallC hs.vl.u64VecFree_ok (bufTok_of_imp haTok) hm1' fun m2 hm2 => hCl0 hst1 hm2
    ecallC hs.inv.tag_expr_ok hm1 hhd fun tag _ _ _ _ h4 _ _ _ _ _ _ _ _ => ?_; dsimp only
    by_cases ht4 : tag ≠ 4#32
    · rw [ite_eq_left ht4]; exact hClean true false 0#32 hst0 hm1
    · rw [ite_eq_right ht4]; obtain ⟨iN, iUs, rfl⟩ := h4 (Decidable.of_not_not ht4)
      refine cgetConst0 hs.inv hm1 hhd hRhd fun iNm _ hiN => ?_
      refine msHasEta hs hm1 hiN
        (fun ec H1 m2 hext1 hm2 => hClean false false ec (hCh0 hst0 (msStep_of_heapExt hext1)) hm2)
        fun hasE => ?_
      cases hasE
      · simp only [↓reduceIte]; exact hClean true false 0#32 hst0 hm1
      · simp only [Bool.true_eq_false, ↓reduceIte]
        refine msTcGetCinfo hs hm1 hiN
          (fun ec H1 m2 hext1 hm2 =>
            hClean false false ec (hCh0 hst0 (msStep_of_heapExt hext1)) hm2)
          fun iInfo iCi hiCi hRiCi => ?_
        ecallC hs.env.cinfoIsInduct_ok hm1 hiCi fun isI hisI => ?_; dsimp only
        by_cases hisI0 : isI = 0#32
        · rw [ite_eq_left hisI0]; exact hClean true false 0#32 hst0 hm1
        · rw [ite_eq_right hisI0]; obtain ⟨iv, rfl⟩ := hisI hisI0
          ecallC hs.env.cinfoVal_ok hm1 hiCi hRiCi fun ivP hRiv _ hiv _ _ => ?_; dsimp only
          ecallC hs.env.inductValCtors_ok hm1 (hiv iv rfl) hRiv fun ctors hctors hRctors => ?_
          dsimp only
          by_cases hct0 : ctors = 0#64 ∨ (ctors &&& 1#64) ≠ 0#64
          · rw [ite_eq_left hct0]; exact hClean true false 0#32 hst0 hm1
          · rw [ite_eq_right hct0]; dsimp only [leanTcUnitAfterCtors]
            have hctNs : (ctors &&& 1#64) = 0#64 := Decidable.of_not_not fun h => hct0 (Or.inr h)
            obtain ⟨cN, cRest, hctCons⟩ := liveLps_cons_of_nonScalar hctors hctNs
            rw [hctCons] at hctors
            ecallC hs.env.listHead_lps_ok hm1 hctors hRctors fun ctorNm hctorN _ => ?_
            refine msTcFindCinfo hs hm1 hctorN fun ctorCi hctorCi => ?_
            by_cases hci0 : ctorCi = 0#64
            · rw [ite_eq_left hci0]
              exact msFail hs.inv hm1 (liveExprIn_liveObjAtH ht) (Or.inl rfl)
                (liveObj_of_name_c hctorN) fun ec H1 m2 hext1 hm2 =>
                  hClean false false ec (hCh0 hst0 (msStep_of_heapExt hext1)) hm2
            · rw [ite_eq_right hci0]; obtain ⟨cCi, hcCi, hRcCi⟩ := hctorCi hci0
              ecallC hs.env.cinfoType_ok hm1 hcCi hRcCi fun cTy0 hcTy0 hRcTy0 => ?_
              ecallC hs.env.cinfoLparams_ok hm1 hcCi hRcCi fun cLps hcLps hRcLps => ?_
              refine cgetConst1 hs.inv hm1 hhd hRhd fun hLvls hRhLvls hhLvls => ?_
              ecallC hs.expr.instLParams_ok hm1 hcTy0 hRcTy0 hcLps hRcLps hhLvls
                (liveExprIn_const_db hhd) hRhLvls
                fun ctRaw H1 m2 hst1 hm2 hct => ?_
              have hst01 := hCh0 hst0 (msStep_weaken_add1 hst1)
              refine msAdoptExpr hs.inv hm2
                (fun ec H2 m3 hext2 hm3 =>
                  hClean false false ec (hCh0 hst01 (msStep_of_heapExt hext2)) hm3)
                fun hct0' hm2' => ?_
              obtain ⟨ctE, hctE⟩ := hct hct0'
              exact ⟨aSz.toNat + 1, msUnitParamLoop_ok hs hcut hprev hk hlen hszLe
                (fun h => (ha0 h).2.2) hCh0 hClean
                aSz.toNat (by omega) (Nat.zero_le _) hst01 hm2' hctE fun p hp =>
                  let ⟨aE, haE, hRp⟩ := haPtrs p hp
                  ⟨aE, liveExprIn_msStep hst1 hRp haE, rcReach_step_inv hs.inv hm1 hst1 hRp⟩⟩
  intro rem; induction rem with
  | zero =>
    intro H d ind indE m hrem hst0 hm hind ht hRt
    dsimp only [leanTcUnitPiLoop]
    have hdGe : d = 2 ^ 64 := by have := hs.inv.inv_lctx_le hm; omega
    ecallC hs.inv.tag_expr_ok hm hind fun tag _ _ _ _ _ _ _ h7 _ _ _ _ _ => ?_; dsimp only
    by_cases ht7 : tag = 7#32
    · rw [ite_eq_left ht7]; obtain ⟨bnE, bdE, bbE, biE, rfl⟩ := h7 ht7
      refine cgetPi0 hs.inv hm hind (rcReachMs_self_add1 R_env _ H ind) fun bn hRbn hbn => ?_
      refine cgetPi1 hs.inv hm hind (rcReachMs_self_add1 R_env _ H ind) fun bd hRbd hbd => ?_
      ecallC hs.expr.binderInfo_ok hm hind (Or.inr ⟨bnE, bdE, bbE, biE, rfl⟩)
        fun bi m1 hm1 => ?_; dsimp only
      ecallC hs.vl.lctxMkCdeclFresh_ok hm1 hbn hRbn hbd hRbd fun xRaw H1 m2 hst1 hm2 hx => ?_
      have hst01 := hCh0 hst0 (msStep_weaken_add1 hst1)
      refine msAdoptExpr hs.inv hm2
        (fun ec H2 m3 hext2 hm3 => hCl0 (hCh0 hst01 (msStep_of_heapExt hext2)) hm3)
        fun hx0 hm2' => ?_
      rw [ite_eq_right hx0] at hm2'
      have hdLt := hs.inv.inv_lctx_le hm2'; omega
    · rw [ite_eq_right ht7]; exact hAfterPi hst0 hm hind ht hRt
  | succ rem ih =>
    intro H d ind indE m hrem hst0 hm hind ht hRt
    dsimp only [leanTcUnitPiLoop]
    ecallC hs.inv.tag_expr_ok hm hind fun tag _ _ _ _ _ _ _ h7 _ _ _ _ _ => ?_; dsimp only
    by_cases ht7 : tag = 7#32
    · rw [ite_eq_left ht7]; obtain ⟨bnE, bdE, bbE, biE, rfl⟩ := h7 ht7
      refine cgetPi0 hs.inv hm hind (rcReachMs_self_add1 R_env _ H ind) fun bn hRbn hbn => ?_
      refine cgetPi1 hs.inv hm hind (rcReachMs_self_add1 R_env _ H ind) fun bd hRbd hbd => ?_
      ecallC hs.expr.binderInfo_ok hm hind (Or.inr ⟨bnE, bdE, bbE, biE, rfl⟩)
        fun bi m1 hm1 => ?_; dsimp only
      ecallC hs.vl.lctxMkCdeclFresh_ok hm1 hbn hRbn hbd hRbd fun xRaw H1 m2 hst1 hm2 hx => ?_
      have hst01 := hCh0 hst0 (msStep_weaken_add1 hst1)
      refine msAdoptExpr hs.inv hm2
        (fun ec H2 m3 hext2 hm3 => hCl0 (hCh0 hst01 (msStep_of_heapExt hext2)) hm3)
        fun hx0 hm2' => ?_
      rw [ite_eq_right hx0] at hm2'
      obtain ⟨fid, hxE⟩ := hx hx0
      have hind1 := liveExprIn_msStep hst1 (rcReachMs_self_add1 R_env _ H ind) hind
      refine cgetPi2 hs.inv hm2' hind1 (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H1 ind))
        fun bb hRbb hbb => ?_
      ecallC hs.expr.inst1_ok hm2' hbb
        (hRbb _ (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H1 ind)))
        hxE (rcReachMs_self_add1 R_env _ H1 xRaw) fun nxt0Raw H2 m3 hst2 hm3 hnxt0 => ?_
      have hst02 := hCh0 hst01 (msStep_weaken_add1 (msStep_weaken_add1 hst2))
      refine msAdoptExpr hs.inv hm3
        (fun ec H3 m4 hext3 hm4 => by
          ecallC hs.inv.dec_ok hm4 fun _ H4 m5 hst4 hm5 =>
            hCl0 (hCh0 (hCh0 hst02 (msStep_of_heapExt hext3)) (msStep_weaken_add1 hst4)) hm5)
        fun hn00 hm3' => ?_
      obtain ⟨nxt0E, hnxt0E, _⟩ := hnxt0 hn00
      have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
      refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemW
        (msRank3_lkWhnf hs hcut hprev hk hm3' hnxt0E (rcReachMs_self_add1 R_env _ H2 nxt0Raw)
          fun nxtRaw H3 m4 hst3 hm4 hnxt => ?_)
      have hst03 := hCh0 hst02
        (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst3)))
      refine msAdoptTcRes hs.inv hm4
        (fun ec H4 m5 hst4 hm5 => by
          have hst04 := hCh0 hst03
            (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst4)))
          ecallC hs.inv.dec_ok hm5 fun _ H5 m6 hst5 hm6 => by
            ecallC hs.inv.dec_ok hm6 fun _ H6 m7 hst6 hm7 =>
              hCl0 (hCh0 (hCh0 hst04 (msStep_weaken_add1 (msStep_weaken_add1 hst5)))
                (msStep_weaken_add1 hst6)) hm7)
        fun hnxt0' hm4' => ?_
      obtain ⟨nxtE, hnxtE⟩ := hnxt hnxt0'
      have hR4 : rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R0 sh) ind) xRaw) nxt0Raw) nxtRaw =
          rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R0 sh) nxtRaw) xRaw) nxt0Raw) ind := by
        funext p; unfold rcAdd1; omega
      have hm4a := hs.inv.inv_R_eq hR4 hm4'
      ecallC hs.inv.dec_ok hm4a fun _ H4 m5 hst4 hm5 => by
        ecallC hs.inv.dec_ok hm5 fun _ H5 m6 hst5 hm6 => by
          ecallC hs.inv.dec_ok hm6 fun _ H6 m7 hst6 hm7 => ?_
          have hst36 : MsStep R_env (rcAdd1 (rcAdd1 R0 sh) nxtRaw) H3 H6 :=
            msStep_trans_le hs.inv (fun p => Nat.le_trans (rc_le_add1 _ _ p)
              (Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p))) hm4a
              (msStep_trans_le hs.inv (fun p => Nat.le_trans (rc_le_add1 _ _ p)
                (Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p))) hm4a
                (msStep_weaken_add1 (msStep_weaken_add1 hst4)) (msStep_weaken_add1 hst5)) hst6
          have hst06H : MsStep R_env (rcAdd1 R0 sh) H H6 :=
            msStep_trans_le hs.inv (rc_le_add1 _ ind) hm
              (msStep_trans_le hs.inv (rc_le_add1 _ ind) hm
                (msStep_trans_le hs.inv (rc_le_add1 _ ind) hm
                  (msStep_weaken_add1 hst1) (msStep_weaken_add1 (msStep_weaken_add1 hst2)))
                (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst3))))
              (msStep_weaken_add1 hst36)
          have hnxt6 := liveExprIn_msStep hst36 (rcReachMs_self_add1 R_env _ H3 nxtRaw) hnxtE
          exact ih (by omega) (hCh0 hst0 hst06H) hm7 hnxt6
            (liveExprIn_msStep hst06H hRt ht)
            (rcReach_step_le hs.inv (rc_le_add1 _ ind) hm hst06H hRt)
    · rw [ite_eq_right ht7]; exact hAfterPi hst0 hm hind ht hRt

theorem msRank7_isUnitLike {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k t tE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (ht : LiveExprIn H t tE) (hRt : RcReachMs R_env R H t)
    (hQ : ∀ ok eq err H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 7 0) "lean__tc_is_unit_like" t3 tExpB
      (rt, tc, t, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_is_unit_like ∈ lkTcDefEqExtFns := by dsimp only [lkTcDefEqExtFns]; mlistC
  have hpos := kBudget_pos M k 7 0
  rw [show kBudget M k 7 0 = (kBudget M k 7 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_is_unit_like) hmem ?_
  change leanTcIsUnitLikeSpec _ (rt, tc, t, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcIsUnitLikeSpec]
  obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv.inv_ptrs hm
  refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
  refine msScopedLctxEnter hs.inv hm fun sh sn H0 m0 hext0 hm0 hrest => ?_
  have ht0 := liveExprIn_mono hext0.1 ht
  have hRt0 := rcReachMs_add1 (x := sh) (rcReach_step_inv hs.inv hm (msStep_of_heapExt hext0) hRt)
  have hCh0 : ∀ {Ha Hb}, MsStep R_env (rcAdd1 R sh) H0 Ha →
      MsStep R_env (rcAdd1 R sh) Ha Hb → MsStep R_env (rcAdd1 R sh) H0 Hb :=
    fun h1 h2 => msStep_trans_inv hs.inv hm0 h1 h2
  have hChR0 : ∀ {Ha Hb}, MsStep R_env R H0 Ha → MsStep R_env R Ha Hb → MsStep R_env R H0 Hb :=
    fun h1 h2 => msStep_trans_le hs.inv (rc_le_add1 R sh) hm0 h1 h2
  have hQ0 : ∀ ok eq err H' m', MsStep R_env R H0 H' → invMs H' R A F d k m' →
      Q (ok, eq, err, ()) m' := fun ok eq err H' m' hst' hm' =>
    hQ ok eq err H' m' (msStep_trans_inv hs.inv hm (msStep_of_heapExt hext0) hst') hm'
  have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemW
    (msRank3_lkWhnf hs hcut hprev hk hm0 ht0 hRt0 fun rawInd H1 m1 hst1 hm1 hind => ?_)
  refine msAdoptTcRes hs.inv hm1
    (fun ec H2 m2 hst2 hm2 =>
      msScopedLctxExit hs.inv hrest (hCh0 hst1 hst2) hm2 fun H3 m3 hst3 hm3 =>
        hQ0 false false ec H3 m3 (hChR0 (msStep_weaken_add1 (hCh0 hst1 hst2)) hst3) hm3)
    fun hind0 hm1' => ?_
  obtain ⟨indE, hindE⟩ := hind hind0
  exact ⟨2 ^ 64 - d + 1, msUnitPiLoop_ok hs hcut hprev hk hCh0 hChR0 hrest hQ0
    (2 ^ 64 - d) (Nat.le_refl _) hst1 hm1' hindE (liveExprIn_msStep hst1 hRt0 ht0)
    (rcReach_step_inv hs.inv hm0 hst1 hRt0)⟩

/-! ## 2. `lean__tc_is_def_eq_unit_like` (Rank 8) -/

theorem msRank8_isDefEqUnitLike {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k t s tE sE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (ht : LiveExprIn H t tE) (hRt : RcReachMs R_env R H t)
    (hsE : LiveExprIn H s sE) (hRs : RcReachMs R_env R H s)
    (hQ : ∀ ok eq err H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 8 0) "lean__tc_is_def_eq_unit_like" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_is_def_eq_unit_like ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 8 0
  rw [show kBudget M k 8 0 = (kBudget M k 8 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_is_def_eq_unit_like) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcIsDefEqUnitLikeSpec]
  have hmemI : lk_tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemI
    (msRank2_lkInfer hs.inv hcut hk hm ht hRt fun rawTt0 H1 m1 hst1 hm1 htt0 => ?_)
  refine msAdoptTcRes hs.inv hm1
    (fun ec H2 m2 hst2 hm2 => hQ false false ec H2 m2 (msStep_trans_inv hs.inv hm hst1 hst2) hm2)
    fun ht00 hm1' => ?_
  obtain ⟨_, _, _, tt0E, htt0E⟩ := htt0 ht00
  have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemW
    (msRank3_lkWhnf hs hcut hprev hk hm1' htt0E (rcReachMs_self_add1 R_env R H1 rawTt0)
      fun rawTty H2 m2 hst2 hm2 htty => ?_)
  have hst02 := msStep_trans_inv hs.inv hm hst1 (msStep_weaken_add1 hst2)
  refine msAdoptTcRes hs.inv hm2
    (fun ec H3 m3 hst3 hm3 => by
      ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 =>
        hQ false false ec H4 m4 (msStep_trans_inv hs.inv hm
          (msStep_trans_inv hs.inv hm hst02 (msStep_weaken_add1 hst3)) hst4) hm4)
    fun htty0 hm2' => ?_
  obtain ⟨tTyE, htTyE⟩ := htty htty0
  have hmemU : lean__tc_is_unit_like ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemU
    (msRank7_isUnitLike hs hcut hprev hk hm2' htTyE (rcReachMs_self_add1 R_env _ H2 rawTty)
      fun okU ul errU H3 m3 hst3 hm3 => ?_)
  have hst03 := msStep_trans_inv hs.inv hm hst02 (msStep_weaken_add1 (msStep_weaken_add1 hst3))
  cases okU
  · simp only [↓reduceIte]
    ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 => by
      ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 =>
        hQ false false errU H5 m5 (msStep_trans_inv hs.inv hm
          (msStep_trans_inv hs.inv hm hst03 (msStep_weaken_add1 hst4)) hst5) hm5
  · simp only [Bool.true_eq_false, ↓reduceIte]
    cases ul
    · simp only [↓reduceIte]
      ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 => by
        ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 =>
          hQ true false 0#32 H5 m5 (msStep_trans_inv hs.inv hm
            (msStep_trans_inv hs.inv hm hst03 (msStep_weaken_add1 hst4)) hst5) hm5
    · simp only [Bool.true_eq_false, ↓reduceIte]
      have hs3 := liveExprIn_msStep hst03 hRs hsE
      have hRs3 := rcReachMs_add1 (x := rawTty)
        (rcReachMs_add1 (x := rawTt0) (rcReach_step_inv hs.inv hm hst03 hRs))
      refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemI
        (msRank2_lkInfer hs.inv hcut hk hm3 hs3 hRs3 fun rawSty H4 m4 hst4 hm4 hsty => ?_)
      have hst04 := msStep_trans_inv hs.inv hm hst03 (msStep_weaken_add1 (msStep_weaken_add1 hst4))
      refine msAdoptTcRes hs.inv hm4
        (fun ec H5 m5 hst5 hm5 => by
          ecallC hs.inv.dec_ok hm5 fun _ H6 m6 hst6 hm6 => by
            ecallC hs.inv.dec_ok hm6 fun _ H7 m7 hst7 hm7 =>
              hQ false false ec H7 m7 (msStep_trans_inv hs.inv hm
                (msStep_trans_inv hs.inv hm (msStep_trans_inv hs.inv hm hst04
                  (msStep_weaken_add1 (msStep_weaken_add1 hst5))) (msStep_weaken_add1 hst6)) hst7)
                hm7)
        fun hsty0 hm4' => ?_
      obtain ⟨_, _, _, sTyE, hsTyE⟩ := hsty hsty0
      have htTy4 := liveExprIn_msStep (msStep_trans_inv hs.inv hm2' hst3 hst4)
        (rcReachMs_self_add1 R_env _ H2 rawTty) htTyE
      have hmemC : lean__tc_is_def_eq_core ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistC)
      refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemC
        (hcut.isDefEqCore_ok hk hm4' htTy4
          (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H4 rawTty))
          hsTyE (rcReachMs_self_add1 R_env _ H4 rawSty) fun ok eq err H5 m5 hst5 hm5 => ?_)
      have hst05 := msStep_trans_inv hs.inv hm hst04
        (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst5)))
      ecallC hs.inv.dec_ok hm5 fun _ H6 m6 hst6 hm6 => by
        ecallC hs.inv.dec_ok hm6 fun _ H7 m7 hst7 hm7 => by
          ecallC hs.inv.dec_ok hm7 fun _ H8 m8 hst8 hm8 =>
            hQ ok eq err H8 m8 (msStep_trans_inv hs.inv hm
              (msStep_trans_inv hs.inv hm (msStep_trans_inv hs.inv hm hst05
                (msStep_weaken_add1 (msStep_weaken_add1 hst6))) (msStep_weaken_add1 hst7)) hst8)
              hm8

/-! ## 3. `lean__tc_eta_expand_iota_reduce_recursor` (Rank 10) & `try_eta_expansion_core` (11) -/

private theorem msEtaRecLoop_ok {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H0 R0 A0 F0 d0 k s sE sh sn sData sCapB sPtrs ty0 nExps} {Q : Post tExpOE} (hk : k ≤ fl)
    (hsTok : BufTok A0 sData sCapB sPtrs)
    (hCh0 : ∀ {Ha Hb}, MsStep R_env (rcAdd1 (rcAdd1 R0 ty0) sh) H0 Ha →
      MsStep R_env (rcAdd1 (rcAdd1 R0 ty0) sh) Ha Hb →
      MsStep R_env (rcAdd1 (rcAdd1 R0 ty0) sh) H0 Hb)
    (hChR0 : ∀ {Ha Hb}, MsStep R_env R0 H0 Ha → MsStep R_env R0 Ha Hb → MsStep R_env R0 H0 Hb)
    (hrest : ∀ H' R' d' k' m', MsStep R_env (rcAdd1 (fun _ => 0) sh) H0 H' →
      invMs H' (rcAdd1 R' sh) (bufA A0 sData sCapB) (bufF sData sCapB sPtrs F0) d' k' m' →
      ∃ cur oldN R2, (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R2) m' ∧
        ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R2) m'' →
          invMs H' (rcAdd1 R' cur) (bufA A0 sData sCapB) (bufF sData sCapB sPtrs F0) d0 k' m'')
    (hQ : ∀ ok hv r err H' m', MsStep R_env R0 H0 H' →
      invMs H' (if ok = true ∧ hv = true then rcAdd1 R0 r else R0) A0 F0 d0 k m' →
      (ok = true → hv = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, hv, r, err, ()) m') :
    ∀ (steps : Nat) {H A F d sType sTypeE fvData fvSz fvCap fvCapB fvPtrs i m},
      nExps.toNat - i.toNat ≤ steps → i.toNat ≤ nExps.toNat →
      MsStep R_env (rcAdd1 (rcAdd1 R0 ty0) sh) H0 H →
      ObjVecTok (bufA A0 sData sCapB) (bufF sData sCapB sPtrs F0)
        fvData fvSz fvCap fvCapB fvPtrs A F →
      invMs H (rcAddList (rcAdd1 (rcAdd1 (rcAdd1 R0 ty0) sh) sType) fvPtrs) A F d k m →
      LiveExprIn H sType sTypeE →
      LiveExprIn H s sE → RcReachMs R_env (rcAdd1 (rcAdd1 R0 ty0) sh) H s →
      (∀ p ∈ fvPtrs, ∃ fE, LiveExprIn H p fE) →
      leanTcEtaRecLoop (lkTcFullStepPrev Γext (kBudget M k 10 0 - 1))
        rt tc st s sh sn sData ty0 nExps Q (steps + 1) sType fvData fvSz fvCap i m := by
  let Rsh := rcAdd1 (rcAdd1 R0 ty0) sh
  have hClean : ∀ ok hv r err {H1 d1 m1 sT1 fd1 fs1 fc1 fb1 fp1 A1 F1},
      MsStep R_env Rsh H0 H1 →
      ObjVecTok (bufA A0 sData sCapB) (bufF sData sCapB sPtrs F0) fd1 fs1 fc1 fb1 fp1 A1 F1 →
      invMs H1 (rcAddList (if ok = true ∧ hv = true then rcAdd1 (rcAdd1 Rsh sT1) r
        else rcAdd1 Rsh sT1) fp1) A1 F1 d1 k m1 →
      (ok = true → hv = true → ∃ rE, LiveExprIn H1 r rE) →
      leanTcEtaRecClean (lkTcFullStepPrev Γext (kBudget M k 10 0 - 1))
        rt tc sh sn sData ty0 sT1 fd1 fs1 Q (ok, hv, r, err, ()) m1 := by
    intro ok hv r err H1 d1 m1 sT1 fd1 fs1 fc1 fb1 fp1 A1 F1 hst1 htok1 hm1 hres
    dsimp only [leanTcEtaRecClean]
    ecallC hs.vl.objVecFree_ok htok1 hm1 fun H2 m2 hst2 hm2 => ?_
    by_cases hokv : ok = true ∧ hv = true
    · rw [ite_eq_left hokv] at hst2 hm2
      obtain ⟨rE, hrE⟩ := hres hokv.1 hokv.2
      have h02 := hCh0 hst1 (msStep_weaken (fun p => Nat.le_trans (rc_le_add1 _ _ p)
        (rc_le_add1 _ _ p)) hst2)
      have hrE2 := liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env _ H1 r) hrE
      have hm2c : invMs H2 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R0 ty0) sT1) r) sh)
          (bufA A0 sData sCapB) (bufF sData sCapB sPtrs F0) d1 k m2 :=
        hs.inv.inv_R_eq (by dsimp only [Rsh]; funext p; simp only [rcAdd1]; omega) hm2
      refine msScopedLctxExit hs.inv hrest h02 hm2c fun H3 m3 hst3 hm3 => by
        have hm3a : invMs H3 (rcAdd1 (rcAdd1 (rcAdd1 R0 ty0) r) sT1)
            (bufA A0 sData sCapB) (bufF sData sCapB sPtrs F0) d0 k m3 :=
          hs.inv.inv_R_eq (by funext p; simp only [rcAdd1]; omega) hm3
        ecallC hs.inv.dec_ok hm3a fun _ H4 m4 hst4 hm4 => by
          have hm4a := hs.inv.inv_R_eq (rcAdd1_comm_c R0 ty0 r) hm4
          ecallC hs.inv.dec_ok hm4a fun _ H5 m5 hst5 hm5 => by
            ecallC hs.vl.u64VecFree_ok hsTok hm5 fun m6 hm6 =>
              have hr3 := liveExprIn_msStep hst3 (rcReachMs_self_add1 R_env _ H2 r) hrE2
              have hr4 := liveExprIn_msStep hst4 (rcReachMs_self_add1 R_env _ H3 r) hr3
              have hr5 := liveExprIn_msStep hst5 (rcReachMs_self_add1 R_env R0 H4 r) hr4
              have h05 : MsStep R_env R0 H0 H5 :=
                hChR0 (hChR0 (hChR0 (msStep_weaken_add1 (msStep_weaken_add1 h02))
                  (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst3))))
                  (msStep_weaken_add1 (msStep_weaken_add1 hst4))) (msStep_weaken_add1 hst5)
              hQ ok hv r err H5 m6 h05 (by rw [ite_eq_left hokv]; exact hm6) fun _ _ => ⟨rE, hr5⟩
    · rw [ite_eq_right hokv] at hst2 hm2
      have h02 := hCh0 hst1 (msStep_weaken_add1 hst2)
      have hm2c := hs.inv.inv_R_eq (rcAdd1_comm_c (rcAdd1 R0 ty0) sh sT1) hm2
      refine msScopedLctxExit hs.inv hrest h02 hm2c fun H3 m3 hst3 hm3 => by
        ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 => by
          ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 => by
            ecallC hs.vl.u64VecFree_ok hsTok hm5 fun m6 hm6 =>
              have h05 : MsStep R_env R0 H0 H5 :=
                hChR0 (hChR0 (hChR0 (msStep_weaken_add1 (msStep_weaken_add1 h02))
                  (msStep_weaken_add1 (msStep_weaken_add1 hst3))) (msStep_weaken_add1 hst4)) hst5
              hQ ok hv r err H5 m6 h05 (by rw [ite_eq_right hokv]; exact hm6)
                fun h1 h2 => absurd ⟨h1, h2⟩ hokv
  have hTail : ∀ {H A F d sType fvData fvSz fvCap fvCapB fvPtrs m},
      MsStep R_env Rsh H0 H →
      ObjVecTok (bufA A0 sData sCapB) (bufF sData sCapB sPtrs F0)
        fvData fvSz fvCap fvCapB fvPtrs A F →
      invMs H (rcAddList (rcAdd1 Rsh sType) fvPtrs) A F d k m →
      LiveExprIn H s sE → RcReachMs R_env Rsh H s →
      (∀ p ∈ fvPtrs, ∃ fE, LiveExprIn H p fE) →
      cInc (lkTcFullStepPrev Γext (kBudget M k 10 0 - 1)) s (
      cCall1 (lkTcFullStepPrev Γext (kBudget M k 10 0 - 1)) "lk_tc_mk_app_slice" t5 i64
        (rt, s, fvData, 0#64, fvSz, ()) (fun appRaw =>
        mAdoptExpr (lkTcFullStepPrev Γext (kBudget M k 10 0 - 1)) tc appRaw
          (fun ec => leanTcEtaRecClean (lkTcFullStepPrev Γext (kBudget M k 10 0 - 1))
            rt tc sh sn sData ty0 sType fvData fvSz Q (false, false, 0#64, ec, ()))
          (fun appS => cCall1 (lkTcFullStepPrev Γext (kBudget M k 10 0 - 1))
            "lk_tc_inductive_reduce_rec" t2ii i64 (tc, appS, 0#32, 0#32, ()) (fun recRaw =>
              mAdoptTcOptRes (lkTcFullStepPrev Γext (kBudget M k 10 0 - 1)) rt tc recRaw
                (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M k 10 0 - 1)) rt appS
                  (leanTcEtaRecClean (lkTcFullStepPrev Γext (kBudget M k 10 0 - 1))
                    rt tc sh sn sData ty0 sType fvData fvSz Q (false, false, 0#64, ec, ())))
                (cDec (lkTcFullStepPrev Γext (kBudget M k 10 0 - 1)) rt appS
                  (leanTcEtaRecClean (lkTcFullStepPrev Γext (kBudget M k 10 0 - 1))
                    rt tc sh sn sData ty0 sType fvData fvSz Q (true, false, 0#64, 0#32, ())))
                (fun r => mTcLctxMkLambda (lkTcFullStepPrev Γext (kBudget M k 10 0 - 1))
                  rt tc fvSz fvData r
                  (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M k 10 0 - 1)) rt r
                    (cDec (lkTcFullStepPrev Γext (kBudget M k 10 0 - 1)) rt appS
                      (leanTcEtaRecClean (lkTcFullStepPrev Γext (kBudget M k 10 0 - 1))
                        rt tc sh sn sData ty0 sType fvData fvSz Q (false, false, 0#64, ec, ()))))
                  (fun lam => cDec (lkTcFullStepPrev Γext (kBudget M k 10 0 - 1)) rt r
                    (cDec (lkTcFullStepPrev Γext (kBudget M k 10 0 - 1)) rt appS
                      (leanTcEtaRecClean (lkTcFullStepPrev Γext (kBudget M k 10 0 - 1))
                        rt tc sh sn sData ty0 sType fvData fvSz Q
                          (true, true, lam, 0#32, ())))))))))
        m := by
    intro H A F d sType fvData fvSz fvCap fvCapB fvPtrs m hst0 htok hm hsL _ hptrs
    have hLeB : ∀ p, Rsh p ≤ rcAddList (rcAdd1 Rsh sType) fvPtrs p := fun p =>
      Nat.le_trans (rc_le_add1 _ _ p) (rcAddList_le _ fvPtrs p)
    ecallC hs.inv.inc_ok hm (liveExprIn_liveObjAtH hsL) fun H1 m1 hext1 hm1 => ?_
    have hst01 := hCh0 hst0 (msStep_of_heapExt hext1)
    have hptrs1R : ∀ p ∈ fvPtrs, ∃ aE, LiveExprIn H1 p aE ∧
        RcReachMs R_env (rcAddList (rcAdd1 Rsh sType) fvPtrs) H1 p := fun p hp =>
      let ⟨fE, hfE⟩ := hptrs p hp
      ⟨fE, liveExprIn_mono hext1.1 hfE, rcReachMs_of_mem_rcAddList hp⟩
    ecallC hs.expr.mkAppSlice_objVec_ok htok hm1 (liveExprIn_mono hext1.1 hsL) hptrs1R
      fun appRaw H2 m2 hst2 hm2 happ => ?_
    have hst02 := hCh0 hst01 (msStep_weaken hLeB hst2)
    refine msAdoptExpr hs.inv hm2
      (fun ec H3 m3 hext3 hm3 =>
        hClean false false 0#64 ec (hCh0 hst02 (msStep_of_heapExt hext3)) htok hm3
          fun h => by cases h)
      fun happ0 hm2' => ?_
    obtain ⟨appE, happE⟩ := happ happ0
    have hptrs2 : ∀ p ∈ fvPtrs, ∃ fE, LiveExprIn H2 p fE := fun p hp =>
      let ⟨fE, hfE, hRp⟩ := hptrs1R p hp; ⟨fE, liveExprIn_msStep hst2 hRp hfE⟩
    have hmemIR : lk_tc_inductive_reduce_rec ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_recRem (by dsimp only [lkTcRecursorRemFns]; mlistC)
    refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemIR
      (msRank8_lkInductRec hs hcut hprev hk hm2' happE (rcReachMs_self_add1 R_env _ H2 appRaw)
        fun recRaw H3 m3 hst3 hm3 hrec => ?_)
    have hst03 := hCh0 hst02 (msStep_weaken hLeB (msStep_weaken_add1 hst3))
    refine msAdoptTcOptRes hs.inv hm3
      (fun ec H4 m4 hst4 hm4 => by
        ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 =>
          hClean false false 0#64 ec (hCh0 (hCh0 hst03
            (msStep_weaken hLeB (msStep_weaken_add1 hst4))) (msStep_weaken hLeB hst5)) htok hm5
            fun h => by cases h)
      (fun m4 hm4 => by
        ecallC hs.inv.dec_ok hm4 fun _ H4 m5 hst4 hm5 =>
          hClean true false 0#64 0#32 (hCh0 hst03 (msStep_weaken hLeB hst4)) htok hm5
            fun _ h => by cases h)
      fun hrec0 hm3' => ?_
    obtain ⟨rE, hrE⟩ := hrec hrec0
    have hptrs3R : ∀ p ∈ fvPtrs, ∃ fE, LiveExprIn H3 p fE ∧
        RcReachMs R_env (rcAdd1 (rcAdd1 (rcAddList (rcAdd1 Rsh sType) fvPtrs) appRaw) recRaw)
          H3 p := fun p hp =>
      let ⟨fE, hfE⟩ := hptrs2 p hp
      ⟨fE, liveExprIn_msStep hst3 (rcReachMs_add1 (rcReachMs_of_mem_rcAddList hp)) hfE,
        rcReachMs_add1 (rcReachMs_add1 (rcReachMs_of_mem_rcAddList hp))⟩
    refine msLctxMkLambda hs htok hm3' hptrs3R hrE (rcReachMs_self_add1 R_env _ H3 recRaw)
      (fun ec H4 m4 hst4 hm4 => by
        have hst04 := hCh0 hst03
          (msStep_weaken hLeB (msStep_weaken_add1 (msStep_weaken_add1 hst4)))
        ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 => by
          ecallC hs.inv.dec_ok hm5 fun _ H6 m6 hst6 hm6 =>
            hClean false false 0#64 ec (hCh0 (hCh0 hst04
              (msStep_weaken hLeB (msStep_weaken_add1 hst5))) (msStep_weaken hLeB hst6)) htok hm6
              fun h => by cases h)
      fun lam lamE H4 m4 hst4 hm4 hlamE => ?_
    have hst04 := hCh0 hst03 (msStep_weaken hLeB (msStep_weaken_add1 (msStep_weaken_add1 hst4)))
    have hm4a := hs.inv.inv_R_eq (rcAdd1_comm_c _ recRaw lam) hm4
    ecallC hs.inv.dec_ok hm4a fun _ H5 m5 hst5 hm5 => by
      have hm5a := hs.inv.inv_R_eq (rcAdd1_comm_c _ appRaw lam) hm5
      ecallC hs.inv.dec_ok hm5a fun _ H6 m6 hst6 hm6 => ?_
      have hlam5 := liveExprIn_msStep hst5 (rcReachMs_self_add1 R_env _ H4 lam) hlamE
      have hlam6 := liveExprIn_msStep hst6 (rcReachMs_self_add1 R_env _ H5 lam) hlam5
      have hst06 := hCh0 (hCh0 hst04
        (msStep_weaken hLeB (msStep_weaken_add1 (msStep_weaken_add1 hst5))))
        (msStep_weaken hLeB (msStep_weaken_add1 hst6))
      exact hClean true true lam 0#32 hst06 htok
        (by simpa using hs.inv.inv_R_eq (rcAddList_comm_add1 (rcAdd1 Rsh sType) fvPtrs lam) hm6)
        fun _ _ => ⟨lamE, hlam6⟩
  intro steps; induction steps with
  | zero =>
    intro H A F d sType sTypeE fvData fvSz fvCap fvCapB fvPtrs i m
      hrem hle hst0 htok hm _ hsL hRs hptrs
    dsimp only [leanTcEtaRecLoop]
    have hult : i.ult nExps = false := by simp only [BitVec.ult, decide_eq_false_iff_not]; omega
    rw [ite_eq_right (by rw [hult]; decide)]
    exact hTail hst0 htok hm hsL hRs hptrs
  | succ steps ih =>
    intro H A F d sType sTypeE fvData fvSz fvCap fvCapB fvPtrs i m hrem hle hst0 htok hm hsTy
      hsL hRs hptrs
    dsimp only [leanTcEtaRecLoop]
    by_cases hult : i.ult nExps = true
    · rw [ite_eq_left hult]
      have hilt : i.toNat < nExps.toNat := by
        simp only [BitVec.ult, decide_eq_true_eq] at hult; exact hult
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by have := nExps.isLt; omega)]
      have hLeB : ∀ p, Rsh p ≤ rcAddList (rcAdd1 Rsh sType) fvPtrs p := fun p =>
        Nat.le_trans (rc_le_add1 _ _ p) (rcAddList_le _ fvPtrs p)
      have hRsT : RcReachMs R_env (rcAddList (rcAdd1 Rsh sType) fvPtrs) H sType :=
        rcReachMs_mono_le (rcAddList_le _ fvPtrs) (rcReachMs_self_add1 R_env Rsh H sType)
      ecallC hs.inv.tag_expr_ok hm hsTy fun tag _ _ _ _ _ _ _ h7 _ _ _ _ _ => ?_; dsimp only
      by_cases ht7 : tag ≠ 7#32
      · rw [ite_eq_left ht7]
        exact hClean true false 0#64 0#32 hst0 htok hm fun _ h => by cases h
      · rw [ite_eq_right ht7]; obtain ⟨bnE, bdE, bbE, biE, rfl⟩ := h7 (Decidable.of_not_not ht7)
        refine cgetPi0 hs.inv hm hsTy hRsT fun bn hRbn hbn => ?_
        refine cgetPi1 hs.inv hm hsTy hRsT fun bd hRbd hbd => ?_
        ecallC hs.expr.binderInfo_ok hm hsTy (Or.inr ⟨bnE, bdE, bbE, biE, rfl⟩)
          fun bi m1 hm1 => ?_; dsimp only
        ecallC hs.vl.lctxMkCdeclFresh_ok hm1 hbn hRbn hbd hRbd fun fvRaw H1 m2 hst1 hm2 hfv => ?_
        have hst01 := hCh0 hst0 (msStep_weaken hLeB hst1)
        refine msAdoptExpr hs.inv hm2
          (fun ec H2 m3 hext2 hm3 =>
            hClean false false 0#64 ec (hCh0 hst01 (msStep_of_heapExt hext2)) htok hm3
              fun h => by cases h)
          fun hfv0 hm2' => ?_
        rw [ite_eq_right hfv0] at hm2'
        obtain ⟨fid, hfvE⟩ := hfv hfv0
        have hsTy1 := liveExprIn_msStep hst1 hRsT hsTy
        have hs1 := liveExprIn_msStep (msStep_weaken hLeB hst1) hRs hsL
        have hRs1 := rcReach_step_le hs.inv hLeB hm1 (msStep_weaken hLeB hst1) hRs
        have hptrs1 : ∀ p ∈ fvPtrs, ∃ fE, LiveExprIn H1 p fE := fun p hp =>
          let ⟨fE, hfE⟩ := hptrs p hp
          ⟨fE, liveExprIn_msStep hst1 (rcReachMs_of_mem_rcAddList hp) hfE⟩
        refine msObjVecPushExpr hs htok hm2'
          (fun H2 m3 hst2 hm3 => by
            rw [ite_eq_left rfl]
            exact msFail hs.inv hm3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H3 m4 hext3 hm4 =>
              hClean false false 0#64 ec
                (hCh0 (hCh0 hst01 (msStep_weaken hLeB hst2)) (msStep_of_heapExt hext3)) htok hm4
                fun h => by cases h)
          fun fd' fc' fb' A' F' m3 htok' hm3 => ?_
        rw [ite_eq_right (by decide)]
        have hRsT' : RcReachMs R_env (rcAddList (rcAdd1 Rsh sType) (fvPtrs ++ [fvRaw])) H1 sType :=
          rcReachMs_mono_le (rcAddList_le _ (fvPtrs ++ [fvRaw]))
            (rcReachMs_self_add1 R_env Rsh H1 sType)
        refine cgetPi2 hs.inv hm3 hsTy1 hRsT' fun bb hRbb hbb => ?_
        have hfs1 : (fvSz + 1#64 - 1#64).toNat = fvPtrs.length := by
          have hlen := htok.1; rw [show fvSz + 1#64 - 1#64 = fvSz by bv_omega]; exact hlen
        have hOff : fd' + (fvSz + 1#64 - 1#64) * 8#64 =
            fd' + BitVec.ofNat 64 (fvPtrs.length * 8) := by
          rw [show (fvSz + 1#64 - 1#64) * 8#64 = BitVec.ofNat 64 (fvPtrs.length * 8) by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hfs1]]
        have hidxLt : fvPtrs.length < (fvPtrs ++ [fvRaw]).length := by simp
        obtain ⟨Rf, hmf⟩ := hs.inv.inv_objVec_rd64 htok' hm3 fvPtrs.length hidxLt
        rw [← hOff] at hmf
        have hElem : (fvPtrs ++ [fvRaw])[fvPtrs.length]'hidxLt = fvRaw := by simp
        rw [hElem] at hmf
        refine ⟨fvRaw, Rf, hmf, ?_⟩
        have hRf' : RcReachMs R_env (rcAddList (rcAdd1 Rsh sType) (fvPtrs ++ [fvRaw])) H1 fvRaw :=
          rcReachMs_of_mem_rcAddList (List.mem_append_right _ (List.mem_singleton_self _))
        ecallC hs.expr.inst1_ok hm3 hbb (hRbb _ hRsT') hfvE hRf'
          fun instRaw H2 m4 hst2 hm4 hinst => ?_
        have hLeB' : ∀ p, Rsh p ≤ rcAddList (rcAdd1 Rsh sType) (fvPtrs ++ [fvRaw]) p := fun p =>
          Nat.le_trans (rc_le_add1 _ _ p) (rcAddList_le _ (fvPtrs ++ [fvRaw]) p)
        have hst02 := hCh0 hst01 (msStep_weaken hLeB' hst2)
        refine msAdoptExpr hs.inv hm4
          (fun ec H3 m5 hext3 hm5 =>
            hClean false false 0#64 ec (hCh0 hst02 (msStep_of_heapExt hext3)) htok' hm5
              fun h => by cases h)
          fun hinst0 hm4' => ?_
        obtain ⟨instE, hinstE, _⟩ := hinst hinst0
        have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
          lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
        refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemW
          (msRank3_lkWhnf hs hcut hprev hk hm4' hinstE (rcReachMs_self_add1 R_env _ H2 instRaw)
            fun nxtRaw H3 m5 hst3 hm5 hnxt => ?_)
        have hst03 := hCh0 hst02 (msStep_weaken hLeB' (msStep_weaken_add1 hst3))
        refine msAdoptTcRes hs.inv hm5
          (fun ec H4 m6 hst4 hm6 => by
            ecallC hs.inv.dec_ok hm6 fun _ H5 m7 hst5 hm7 =>
              hClean false false 0#64 ec (hCh0 (hCh0 hst03
                (msStep_weaken hLeB' (msStep_weaken_add1 hst4))) (msStep_weaken hLeB' hst5))
                htok' hm7 fun h => by cases h)
          fun hnxt0 hm5' => ?_
        obtain ⟨nxtE, hnxtE⟩ := hnxt hnxt0
        have hRswap : rcAdd1 (rcAdd1 (rcAddList (rcAdd1 Rsh sType) (fvPtrs ++ [fvRaw])) instRaw)
            nxtRaw = rcAdd1 (rcAdd1 (rcAddList (rcAdd1 Rsh nxtRaw) (fvPtrs ++ [fvRaw])) instRaw)
            sType := by
          rw [rcAddList_comm_add1, rcAddList_comm_add1, rcAddList_comm_add1, rcAddList_comm_add1]
          congr 1; funext p; unfold rcAdd1; omega
        have hm5a := hs.inv.inv_R_eq hRswap hm5'
        ecallC hs.inv.dec_ok hm5a fun _ H4 m6 hst4 hm6 => by
          ecallC hs.inv.dec_ok hm6 fun _ H5 m7 hst5 hm7 => ?_
          have hst35 : MsStep R_env (rcAddList (rcAdd1 Rsh nxtRaw) (fvPtrs ++ [fvRaw])) H3 H5 :=
            msStep_trans_le hs.inv (fun p => Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p))
              hm5a (msStep_weaken_add1 hst4) hst5
          have hLeN : ∀ p, Rsh p ≤ rcAddList (rcAdd1 Rsh nxtRaw) (fvPtrs ++ [fvRaw]) p := fun p =>
            Nat.le_trans (rc_le_add1 _ _ p) (rcAddList_le _ (fvPtrs ++ [fvRaw]) p)
          have hst05 := hCh0 hst03 (msStep_weaken hLeN hst35)
          have hst15S : MsStep R_env Rsh H1 H5 :=
            msStep_trans_le hs.inv hLeB' hm3
              (msStep_trans_le hs.inv hLeB' hm3 (msStep_weaken hLeB' hst2)
                (msStep_weaken hLeB' (msStep_weaken_add1 hst3)))
              (msStep_weaken hLeN hst35)
          have hnxt5 := liveExprIn_msStep hst35
            (rcReachMs_mono_le (rcAddList_le _ (fvPtrs ++ [fvRaw]))
              (rcReachMs_self_add1 R_env Rsh H3 nxtRaw)) hnxtE
          have hptrs5 : ∀ p ∈ fvPtrs ++ [fvRaw], ∃ fE, LiveExprIn H5 p fE := fun p hp => by
            rcases List.mem_append.mp hp with hp1 | hp2
            · obtain ⟨fE, hfE⟩ := hptrs1 p hp1
              have h2 := liveExprIn_msStep hst2
                (rcReachMs_of_mem_rcAddList (List.mem_append_left _ hp1)) hfE
              have h3 := liveExprIn_msStep hst3
                (rcReachMs_add1 (rcReachMs_of_mem_rcAddList (List.mem_append_left _ hp1))) h2
              exact ⟨fE, liveExprIn_msStep hst35
                (rcReachMs_of_mem_rcAddList (List.mem_append_left _ hp1)) h3⟩
            · rw [List.mem_singleton.mp hp2]
              have h2 := liveExprIn_msStep hst2 hRf' hfvE
              have h3 := liveExprIn_msStep hst3
                (rcReachMs_add1 (rcReachMs_of_mem_rcAddList
                  (List.mem_append_right _ (List.mem_singleton_self _)))) h2
              exact ⟨.fvar fid, liveExprIn_msStep hst35
                (rcReachMs_of_mem_rcAddList (List.mem_append_right _ (List.mem_singleton_self _)))
                h3⟩
          exact ih (by omega) (by omega) hst05 htok' hm7 hnxt5
            (liveExprIn_msStep hst15S hRs1 hs1)
            (rcReach_step_le hs.inv hLeB' hm3 hst15S hRs1) hptrs5
    · rw [ite_eq_right hult]; exact hTail hst0 htok hm hsL hRs hptrs

theorem msRank10_etaExpandIota {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k s sE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (hsE : LiveExprIn H s sE) (hRs : RcReachMs R_env R H s)
    (hQ : ∀ ok hv r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true ∧ hv = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → hv = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, hv, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 10 0) "lean__tc_eta_expand_iota_reduce_recursor" t3 tExpOE
      (rt, tc, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_eta_expand_iota_reduce_recursor ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mlistC
  have hpos := kBudget_pos M k 10 0
  rw [show kBudget M k 10 0 = (kBudget M k 10 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_eta_expand_iota_reduce_recursor) hmem ?_
  change leanTcEtaExpandIotaReduceRecSpec _ (rt, tc, s, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcEtaExpandIotaReduceRecSpec]
  obtain ⟨⟨R1, h1⟩, _, _, _⟩ := hs.inv.inv_ptrs hm
  refine ⟨st, R1, h1, ?_⟩
  refine msCollectAppArgs hs hm hsE hRs
    (fun m1 hm1 => by
      rw [ite_eq_left rfl]
      exact msFail hs.inv hm1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H1 m2 hext1 hm2 => by
        have hm2b : invMs H1 R (bufA A 0#64 0) (bufF 0#64 0 [] F) d k m2 := by
          simpa [bufA, bufF] using hm2
        ecallC hs.vl.u64VecFree_ok (bufTok_zero A) hm2b fun m3 hm3 =>
          hQ false false 0#64 ec H1 m3 (msStep_of_heapExt hext1) (by simpa using hm3)
            fun h => by cases h)
    fun sData sSz sFn sFnE sCapB sPtrs m1 hsf0 _ _ _ hsTok hsFn hRsFn _ hm1 => ?_
  rw [ite_eq_right hsf0]
  have hFreeS : ∀ ok hv r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true ∧ hv = true then rcAdd1 R r else R)
        (bufA A sData sCapB) (bufF sData sCapB sPtrs F) d k m' →
      (ok = true → hv = true → ∃ rE, LiveExprIn H' r rE) →
      cCall0 (lkTcFullStepPrev Γext (kBudget M k 10 0 - 1)) "lk_tc_u64_vec_free" t2 (rt, sData, ())
        (fun m'' => Q (ok, hv, r, err, ()) m'') m' := by
    intro ok hv r err H' m' hst' hm' hres'
    ecallC hs.vl.u64VecFree_ok (bufTok_of_imp hsTok) hm' fun m'' hm'' =>
      hQ ok hv r err H' m'' hst' hm'' hres'
  ecallC hs.inv.tag_expr_ok hm1 hsFn fun ft _ _ _ _ h4 _ _ _ _ _ _ _ _ => ?_; dsimp only
  by_cases hft4 : ft ≠ 4#32
  · rw [ite_eq_left hft4]
    exact hFreeS true false 0#64 0#32 H m1 (msStep_refl _ _ H) (by simpa using hm1)
      fun _ h => by cases h
  · rw [ite_eq_right hft4]; obtain ⟨fnN, fnUs, rfl⟩ := h4 (Decidable.of_not_not hft4)
    refine cgetConst0 hs.inv hm1 hsFn hRsFn fun fnNm _ hfnN => ?_
    refine msTcFindCinfo hs hm1 hfnN fun ci hci => ?_
    by_cases hci0 : ci = 0#64
    · rw [ite_eq_left hci0]
      exact msFail hs.inv hm1 (liveExprIn_liveObjAtH hsE) (Or.inl rfl) (liveObj_of_name_c hfnN)
        fun ec H1 m2 hext1 hm2 =>
          hFreeS false false 0#64 ec H1 m2 (msStep_of_heapExt hext1) (by simpa using hm2)
            fun h => by cases h
    · rw [ite_eq_right hci0]; obtain ⟨cCi, hcCi, hRcCi⟩ := hci hci0
      ecallC hs.env.cinfoIsRec_ok hm1 hcCi fun isRec hisRec => ?_; dsimp only
      by_cases hisRec0 : isRec = 0#32
      · rw [ite_eq_left hisRec0]
        exact hFreeS true false 0#64 0#32 H m1 (msStep_refl _ _ H) (by simpa using hm1)
          fun _ h => by cases h
      · rw [ite_eq_right hisRec0]; obtain ⟨rv, rfl⟩ := hisRec hisRec0
        ecallC hs.env.cinfoVal_ok hm1 hcCi hRcCi fun rvP hRrv _ _ _ hrv => ?_; dsimp only
        have hrvL := hrv rv rfl
        ecallC hs.env.recValMajorIdx_ok hm1 hrvL fun majIdx _ => ?_; dsimp only
        by_cases hbad : majIdx.ult sSz = true ∨ majIdx = 0xFFFFFFFFFFFFFFFF#64
        · rw [ite_eq_left hbad]
          exact hFreeS true false 0#64 0#32 H m1 (msStep_refl _ _ H) (by simpa using hm1)
            fun _ h => by cases h
        · rw [ite_eq_right hbad]
          have hBody : leanTcEtaRecBody (lkTcFullStepPrev Γext (kBudget M k 10 0 - 1))
              rt tc st s sData sSz majIdx Q m1 := by
            dsimp only [leanTcEtaRecBody]
            have hmemI : lk_tc_infer ∈ lkTcFullRecMod.fns :=
              lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
            refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemI
              (msRank2_lkInfer hs.inv hcut hk hm1 hsE hRs fun rawTy0 H1 m2 hst1 hm2 hty0 => ?_)
            refine msAdoptTcRes hs.inv hm2
              (fun ec H2 m3 hst2 hm3 =>
                hFreeS false false 0#64 ec H2 m3 (msStep_trans_inv hs.inv hm1 hst1 hst2)
                  (by simpa using hm3) fun h => by cases h)
              fun hty00 hm2' => ?_
            obtain ⟨_, _, _, ty0E, hty0E⟩ := hty0 hty00
            have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
              lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
            refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemW
              (msRank3_lkWhnf hs hcut hprev hk hm2' hty0E (rcReachMs_self_add1 R_env R H1 rawTy0)
                fun rawTy H2 m3 hst2 hm3 hsTy0 => ?_)
            have hst02 := msStep_trans_inv hs.inv hm1 hst1 (msStep_weaken_add1 hst2)
            refine msAdoptTcRes hs.inv hm3
              (fun ec H3 m4 hst3 hm4 => by
                ecallC hs.inv.dec_ok hm4 fun _ H4 m5 hst4 hm5 =>
                  hFreeS false false 0#64 ec H4 m5 (msStep_trans_inv hs.inv hm1
                    (msStep_trans_inv hs.inv hm1 hst02 (msStep_weaken_add1 hst3)) hst4)
                    (by simpa using hm5) fun h => by cases h)
              fun hsTy00 hm3' => ?_
            obtain ⟨sTy0E, hsTy0E⟩ := hsTy0 hsTy00
            refine msScopedLctxEnter hs.inv hm3' fun sh sn H3 m4 hext3 hm4 hrest => ?_
            have hst03 := msStep_ext_inv hs.inv hm1 hst02 hext3
            have hm4r : invMs H3 (rcAdd1 (rcAdd1 (rcAdd1 R rawTy0) sh) rawTy)
                (bufA A sData sCapB) (bufF sData sCapB sPtrs F) d k m4 :=
              hs.inv.inv_R_eq (rcAdd1_comm_c (rcAdd1 R rawTy0) rawTy sh) hm4
            have hCh3 : ∀ {Ha Hb}, MsStep R_env (rcAdd1 (rcAdd1 R rawTy0) sh) H3 Ha →
                MsStep R_env (rcAdd1 (rcAdd1 R rawTy0) sh) Ha Hb →
                MsStep R_env (rcAdd1 (rcAdd1 R rawTy0) sh) H3 Hb :=
              fun h1 h2 => msStep_trans_le hs.inv (rc_le_add1 _ rawTy) hm4r h1 h2
            have hChR3 : ∀ {Ha Hb}, MsStep R_env R H3 Ha → MsStep R_env R Ha Hb →
                MsStep R_env R H3 Hb := fun h1 h2 =>
              msStep_trans_le hs.inv (fun p => Nat.le_trans (rc_le_add1 _ _ p)
                (Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p))) hm4r h1 h2
            have hQ3 : ∀ ok hv r err H' m', MsStep R_env R H3 H' →
                invMs H' (if ok = true ∧ hv = true then rcAdd1 R r else R) A F d k m' →
                (ok = true → hv = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, hv, r, err, ()) m' :=
              fun ok hv r err H' m' hst' hm' hres' =>
                hQ ok hv r err H' m' (msStep_trans_inv hs.inv hm1 hst03 hst') hm' hres'
            exact ⟨(majIdx - sSz + 1#64).toNat + 1, msEtaRecLoop_ok hs hcut hprev hk
              (bufTok_of_imp hsTok) hCh3 hChR3
              hrest hQ3 (majIdx - sSz + 1#64).toNat (by omega) (Nat.zero_le _)
              (msStep_refl _ _ H3) (objVecTok_empty _ _) (by simpa [rcAddList] using hm4r)
              (liveExprIn_mono hext3.1 hsTy0E) (liveExprIn_msStep hst03 hRs hsE)
              (rcReachMs_add1 (rcReachMs_add1 (rcReach_step_inv hs.inv hm1 hst03 hRs)))
              fun _ h => by cases h⟩
          ecallC hs.env.recValK_ok hm1 hrvL fun isK => ?_; dsimp only
          by_cases hisK0 : isK ≠ 0#32
          · rw [ite_eq_left hisK0]; exact hBody
          · rw [ite_eq_right hisK0]
            ecallC hs.env.recValMajorInduct_ok hm1 hrvL hRrv fun majInd majIndN hmajInd => ?_
            refine msHasEta hs hm1 hmajInd
              (fun ec H1 m2 hext1 hm2 =>
                hFreeS false false 0#64 ec H1 m2 (msStep_of_heapExt hext1)
                  (by simpa using hm2) fun h => by cases h)
              fun hasE => ?_
            cases hasE
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact hFreeS true false 0#64 0#32 H m1 (msStep_refl _ _ H)
                (by simpa using hm1) fun _ h => by cases h
            · simp only [↓reduceIte]; exact hBody

theorem msRank11_tryEtaExp {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k t s tE sE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (ht : LiveExprIn H t tE) (hRt : RcReachMs R_env R H t)
    (hsE : LiveExprIn H s sE) (hRs : RcReachMs R_env R H s)
    (hQ : ∀ ok eq err H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 11 0) "lean__tc_try_eta_expansion_core" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_try_eta_expansion_core ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mlistC
  have hpos := kBudget_pos M k 11 0
  rw [show kBudget M k 11 0 = (kBudget M k 11 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_try_eta_expansion_core) hmem ?_
  change leanTcTryEtaExpansionCoreSpec _ (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcTryEtaExpansionCoreSpec]
  have hFallback : leanTcTryEtaExpFallback (lkTcFullStepPrev Γext (kBudget M k 11 0 - 1))
      rt tc t s Q m := by
    dsimp only [leanTcTryEtaExpFallback]
    have hmemE : lean__tc_eta_expand_iota_reduce_recursor ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistC)
    refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemE
      (msRank10_etaExpandIota hs hcut hprev hk hm hsE hRs fun ok hv ns err H1 m1 hst1 hm1 hns => ?_)
    cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte, false_and] at hm1 ⊢
      exact hQ false false err H1 m1 hst1 hm1
    · simp only [Bool.true_eq_false, ↓reduceIte, true_and] at hm1 ⊢
      cases hv
      · simp only [Bool.false_eq_true, ↓reduceIte] at hm1 ⊢
        exact hQ true false 0#32 H1 m1 hst1 hm1
      · simp only [↓reduceIte] at hm1 ⊢
        obtain ⟨nsE, hnsE⟩ := hns rfl rfl
        have hmemD : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
          lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
        refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemD
          (msRank1_isDefEq hs.inv hcut hk hm1 (liveExprIn_msStep hst1 hRt ht)
            (rcReachMs_add1 (rcReach_step_inv hs.inv hm hst1 hRt))
            hnsE (rcReachMs_self_add1 R_env R H1 ns) fun ok2 eq2 err2 H2 m2 hst2 hm2 => ?_)
        ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 =>
          hQ ok2 eq2 err2 H3 m3 (msStep_trans_inv hs.inv hm
            (msStep_trans_inv hs.inv hm hst1 (msStep_weaken_add1 hst2)) hst3) hm3
  ecallC hs.inv.tag_expr_ok hm ht fun tt _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_; dsimp only
  by_cases htt6 : tt = 6#32
  · rw [ite_eq_left htt6]
    ecallC hs.inv.tag_expr_ok hm hsE fun ts _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_; dsimp only
    by_cases hts6 : ts = 6#32
    · rw [ite_eq_left hts6]; exact hFallback
    · rw [ite_eq_right hts6]
      have hmemI : lk_tc_infer ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
      refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemI
        (msRank2_lkInfer hs.inv hcut hk hm hsE hRs fun rawSt0 H1 m1 hst1 hm1 hst0 => ?_)
      refine msAdoptTcRes hs.inv hm1
        (fun ec H2 m2 hst2 hm2 =>
          hQ false false ec H2 m2 (msStep_trans_inv hs.inv hm hst1 hst2) hm2)
        fun hst00 hm1' => ?_
      obtain ⟨_, _, _, st0E, hst0E⟩ := hst0 hst00
      have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
      refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemW
        (msRank3_lkWhnf hs hcut hprev hk hm1' hst0E (rcReachMs_self_add1 R_env R H1 rawSt0)
          fun rawSty H2 m2 hst2 hm2 hsty => ?_)
      have hst02 := msStep_trans_inv hs.inv hm hst1 (msStep_weaken_add1 hst2)
      refine msAdoptTcRes hs.inv hm2
        (fun ec H3 m3 hst3 hm3 => by
          ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 =>
            hQ false false ec H4 m4 (msStep_trans_inv hs.inv hm
              (msStep_trans_inv hs.inv hm hst02 (msStep_weaken_add1 hst3)) hst4) hm4)
        fun hsty0 hm2' => ?_
      obtain ⟨sTyE, hsTyE⟩ := hsty hsty0
      ecallC hs.inv.tag_expr_ok hm2' hsTyE fun stTag _ _ _ _ _ _ _ h7 _ _ _ _ _ => ?_; dsimp only
      by_cases hst7 : stTag ≠ 7#32
      · rw [ite_eq_left hst7]
        ecallC hs.inv.dec_ok hm2' fun _ H3 m3 hst3 hm3 => by
          ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 =>
            hQ true false 0#32 H4 m4 (msStep_trans_inv hs.inv hm
              (msStep_trans_inv hs.inv hm hst02 (msStep_weaken_add1 hst3)) hst4) hm4
      · rw [ite_eq_right hst7]; obtain ⟨bnE, bdE, bbE, biE, rfl⟩ := h7 (Decidable.of_not_not hst7)
        ecallC hs.inv.box_ok hm2' fun bx hbxN hbxSc => ?_; dsimp only
        have hm2b := hs.inv.inv_rcAdd1_scalar hbxSc hm2'
        ecallC hs.expr.exprMkBVar_ok hm2b hbxN fun b0Raw H3 m3 hst3 hm3 hb0 => ?_
        have hst03 :=
          msStep_trans_inv hs.inv hm hst02 (msStep_weaken_add1 (msStep_weaken_add1 hst3))
        refine msAdoptExpr hs.inv hm3
          (fun ec H4 m4 hext4 hm4 => by
            ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 => by
              ecallC hs.inv.dec_ok hm5 fun _ H6 m6 hst6 hm6 =>
                hQ false false ec H6 m6 (msStep_trans_inv hs.inv hm
                  (msStep_trans_inv hs.inv hm (msStep_ext_inv hs.inv hm hst03 hext4)
                    (msStep_weaken_add1 hst5)) hst6) hm6)
          fun hb00 hm3' => ?_
        obtain ⟨b0E, hb0E⟩ := hb0 hb00
        have hs3 := liveExprIn_msStep hst03 hRs hsE
        ecallC hs.inv.inc_ok hm3' (liveExprIn_liveObjAtH hs3) fun H4 m4 hext4 hm4 => ?_
        have hm4c := hs.inv.inv_R_eq (rcAdd1_comm_c (rcAdd1 (rcAdd1 R rawSt0) rawSty) b0Raw s) hm4
        ecallC hs.expr.exprMkApp_ok hm4c (liveExprIn_mono hext4.1 hs3)
          (liveExprIn_mono hext4.1 hb0E)
          fun appRaw H5 m5 hst5 hm5 happ => ?_
        have hst25 : MsStep R_env (rcAdd1 (rcAdd1 R rawSt0) rawSty) H2 H5 :=
          msStep_trans_inv hs.inv hm2' hst3 (msStep_trans_le hs.inv (rc_le_add1 _ b0Raw) hm3'
            (msStep_of_heapExt hext4) hst5)
        have hst05 :=
          msStep_trans_inv hs.inv hm hst02 (msStep_weaken_add1 (msStep_weaken_add1 hst25))
        refine msAdoptExpr hs.inv hm5
          (fun ec H6 m6 hext6 hm6 => by
            ecallC hs.inv.dec_scalar_ok hm6 fun _ m7 hm7 => by
              ecallC hs.inv.dec_ok hm7 fun _ H7 m8 hst7 hm8 => by
                ecallC hs.inv.dec_ok hm8 fun _ H8 m9 hst8 hm9 =>
                  hQ false false ec H8 m9 (msStep_trans_inv hs.inv hm
                    (msStep_trans_inv hs.inv hm (msStep_ext_inv hs.inv hm hst05 hext6)
                      (msStep_weaken_add1 hst7)) hst8) hm9)
          fun happ0 hm5' => ?_
        obtain ⟨appE, happE⟩ := happ happ0
        have hsTy5 := liveExprIn_msStep hst25 (rcReachMs_self_add1 R_env _ H2 rawSty) hsTyE
        have hRsTy5 : RcReachMs R_env (rcAdd1 (rcAdd1 (rcAdd1 R rawSt0) rawSty) appRaw) H5 rawSty :=
          rcReachMs_add1 (rcReachMs_self_add1 R_env _ H5 rawSty)
        refine cgetPi0 hs.inv hm5' hsTy5 hRsTy5 fun bn _ hbn => ?_
        ecallC hs.inv.inc_ok hm5' (liveObj_of_name_c hbn) fun H6 m6 hext6 hm6 => ?_
        have hsTy6 := liveExprIn_mono hext6.1 hsTy5
        refine cgetPi1 hs.inv hm6 hsTy6 (rcReachMs_add1 (rcReachMs_add1
          (rcReachMs_self_add1 R_env _ H6 rawSty))) fun bd _ hbd => ?_
        ecallC hs.inv.inc_ok hm6 (liveExprIn_liveObjAtH hbd) fun H7 m7 hext7 hm7 => ?_
        have hsTy7 := liveExprIn_mono hext7.1 hsTy6
        ecallC hs.expr.binderInfo_ok hm7 hsTy7 (Or.inr ⟨bnE, bdE, bbE, biE, rfl⟩)
          fun bi m8 hm8 => ?_; dsimp only
        have hm8c : invMs H7
            (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R rawSt0) rawSty) bn) bd) appRaw)
            A F d k m8 := hs.inv.inv_R_eq (by funext p; simp only [rcAdd1]; omega) hm8
        ecallC hs.expr.exprMkLam_ok hm8c (liveNameIn_mono (hext6.trans hext7).1 hbn)
          (liveExprIn_mono hext7.1 hbd) (liveExprIn_mono (hext6.trans hext7).1 happE)
          fun lamRaw H8 m9 hst8 hm9 hlam => ?_
        have hst08 := msStep_trans_inv hs.inv hm hst05
          (msStep_trans_le hs.inv (fun p => Nat.le_trans (rc_le_add1 _ _ p)
              (Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p)))
            hm5' (msStep_of_heapExt (hext6.trans hext7))
            (msStep_weaken_add1 (msStep_weaken_add1 hst8)))
        refine msAdoptExpr hs.inv hm9
          (fun ec H9 m10 hext9 hm10 =>
            msDec1N hs.inv 2 hm10 fun m11 hm11 => by
              ecallC hs.inv.dec_ok hm11 fun _ H10 m12 hst10 hm12 => by
                ecallC hs.inv.dec_ok hm12 fun _ H11 m13 hst11 hm13 =>
                  hQ false false ec H11 m13 (msStep_trans_inv hs.inv hm
                    (msStep_trans_inv hs.inv hm (msStep_ext_inv hs.inv hm hst08 hext9)
                      (msStep_weaken_add1 hst10)) hst11) hm13)
          fun hlam0 hm9' => ?_
        obtain ⟨lamE, hlamE⟩ := hlam hlam0
        have hmemD : lean__tc_is_def_eq ∈ lkTcFullRecMod.fns :=
          lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
        refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemD
          (msRank1_isDefEq hs.inv hcut hk hm9' (liveExprIn_msStep hst08 hRt ht)
            (rcReachMs_add1 (rcReachMs_add1 (rcReachMs_add1
              (rcReach_step_inv hs.inv hm hst08 hRt))))
            hlamE (rcReachMs_self_add1 R_env _ H8 lamRaw) fun ok eq err H9 m10 hst9 hm10 => ?_)
        have hst09 := msStep_trans_inv hs.inv hm hst08
          (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst9)))
        ecallC hs.inv.dec_ok hm10 fun _ H10 m11 hst10 hm11 =>
          msDec1N hs.inv 2 hm11 fun m12 hm12 => by
            ecallC hs.inv.dec_ok hm12 fun _ H11 m13 hst11 hm13 => by
              ecallC hs.inv.dec_ok hm13 fun _ H12 m14 hst12 hm14 =>
                hQ ok eq err H12 m14 (msStep_trans_inv hs.inv hm
                  (msStep_trans_inv hs.inv hm (msStep_trans_inv hs.inv hm hst09
                    (msStep_weaken_add1 (msStep_weaken_add1 hst10))) (msStep_weaken_add1 hst11))
                  hst12) hm14
  · rw [ite_eq_right htt6]; exact hFallback

/-! ## 4. `lazy_delta_reduction_step` (Rank 4), `lazy_delta_proj_reduction` (Rank 5),
& `lazy_delta_reduction` (Rank 6) -/

private theorem msUnfoldWhnfCore {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    {H R A F d k e eE m onErr onOk} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hE : ∀ ec H' m', MsStep R_env R H H' → invMs H' R A F d k m' → onErr ec m')
    (hO : ∀ w wE H' m', MsStep R_env R H H' → invMs H' (rcAdd1 R w) A F d k m' →
      LiveExprIn H' w wE → onOk w m') :
    mTcUnfoldWhnfCore (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt tc e onErr onOk m := by
  dsimp only [mTcUnfoldWhnfCore]
  ecallC hs.expr.unfoldDef_ok hm he hRe fun rawU H1 m1 hst1 hm1 hrawU => ?_
  refine msAdoptTcRes hs.inv hm1
    (fun ec H2 m2 hst2 hm2 => hE ec H2 m2 (msStep_trans_inv hs.inv hm hst1 hst2) hm2)
    fun hu0 hm1' => ?_
  obtain ⟨uE, huE⟩ := hrawU hu0
  have hmemW : lk_tc_whnf_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemW
    (msRank2_lkWhnfCore hs.inv hcut hk hm1' huE (rcReachMs_self_add1 R_env R H1 rawU)
      fun rawW H2 m2 hst2 hm2 hrawW => ?_)
  have hst02 := msStep_trans_inv hs.inv hm hst1 (msStep_weaken_add1 hst2)
  refine msAdoptTcRes hs.inv hm2
    (fun ec H3 m3 hst3 hm3 => by
      ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 =>
        hE ec H4 m4 (msStep_trans_inv hs.inv hm
          (msStep_trans_inv hs.inv hm hst02 (msStep_weaken_add1 hst3)) hst4) hm4)
    fun hw0 hm2' => ?_
  obtain ⟨_, _, _, wE, hwE⟩ := hrawW hw0
  have hm2c := hs.inv.inv_R_eq (rcAdd1_comm_c R rawU rawW) hm2'
  ecallC hs.inv.dec_ok hm2c fun _ H3 m3 hst3 hm3 =>
    hO rawW wE H3 m3 (msStep_trans_inv hs.inv hm hst02 (msStep_weaken_add1 hst3)) hm3
      (liveExprIn_msStep hst3 (rcReachMs_self_add1 R_env R H2 rawW) hwE)

theorem msRank4_lazyDeltaStep {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    {H R A F d k p0 p1 p0E p1E m Q} (hk : k ≤ fl)
    (hm : invMs H (rcAdd1 (rcAdd1 R p0) p1) A F d k m)
    (hp0 : LiveExprIn H p0 p0E) (hp1 : LiveExprIn H p1 p1E)
    (hQ : ∀ a' b' stV err H' m', MsStep R_env R H H' →
      invMs H' (rcAdd1 (rcAdd1 R a') b') A F d k m' →
      (∃ aE bE, LiveExprIn H' a' aE ∧ LiveExprIn H' b' bE) → Q (a', b', stV, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes
      (rt, tc, p0, p1, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_lazy_delta_reduction_step ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mlistC
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_lazy_delta_reduction_step) hmem ?_
  change leanTcLazyDeltaReductionStepSpec _ (rt, tc, p0, p1, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcLazyDeltaReductionStepSpec]
  have hLeR : ∀ p, R p ≤ rcAdd1 (rcAdd1 R p0) p1 p := fun p =>
    Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p)
  have hRetD : ∀ a b aE bE stV err H1 m1, MsStep R_env R H H1 →
      invMs H1 (rcAdd1 (rcAdd1 R a) b) A F d k m1 → LiveExprIn H1 a aE → LiveExprIn H1 b bE →
      cDec1N (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt 4
        (fun m' => Q (a, b, stV, err, ()) m') m1 := fun a b aE bE stV err H1 m1 hst1 hm1 ha hb =>
    msDec1N hs.inv 4 hm1 fun m' hm' => hQ a b stV err H1 m' hst1 hm' ⟨aE, bE, ha, hb⟩
  have hQuick : ∀ a b aE bE H1 m1, MsStep R_env R H H1 →
      invMs H1 (rcAdd1 (rcAdd1 R a) b) A F d k m1 → LiveExprIn H1 a aE → LiveExprIn H1 b bE →
      leanTcDeltaStepQuick (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt tc a b Q m1 := by
    intro a b aE bE H1 m1 hst1 hm1 ha hb
    dsimp only [leanTcDeltaStepQuick]
    have hmemQ : lean__tc_quick_is_def_eq ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
    refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemQ
      (msRank3_quickIsDefEq hs hcut hk hm1 ha (rcReachMs_add1 (rcReachMs_self_add1 R_env R H1 a))
        hb (rcReachMs_self_add1 R_env _ H1 b) fun ok q err H2 m2 hst2 hm2 => ?_)
    have hst02 := msStep_trans_le hs.inv hLeR hm hst1 (msStep_weaken_add1 (msStep_weaken_add1 hst2))
    have ha2 := liveExprIn_msStep hst2 (rcReachMs_add1 (rcReachMs_self_add1 R_env R H1 a)) ha
    have hb2 := liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env _ H1 b) hb
    cases ok
    · simp only [↓reduceIte]; exact hRetD a b aE bE 4#32 err H2 m2 hst02 hm2 ha2 hb2
    · simp only [Bool.true_eq_false, ↓reduceIte]
      by_cases hq1 : q = 1#32
      · rw [ite_eq_left hq1]; exact hRetD a b aE bE 2#32 0#32 H2 m2 hst02 hm2 ha2 hb2
      · rw [ite_eq_right hq1]
        by_cases hq0 : q = 0#32
        · rw [ite_eq_left hq0]; exact hRetD a b aE bE 3#32 0#32 H2 m2 hst02 hm2 ha2 hb2
        · rw [ite_eq_right hq0]; exact hRetD a b aE bE 0#32 0#32 H2 m2 hst02 hm2 ha2 hb2
  have hUnf0 : ∀ m1, invMs H (rcAdd1 (rcAdd1 R p0) p1) A F d k m1 →
      mTcUnfoldWhnfCore (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt tc p0
        (fun ec => cDec1N (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt 4
          (fun m' => Q (p0, p1, 4#32, ec, ()) m'))
        (fun wt => cDec (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt p0
          (cDec (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt 1#64
            (leanTcDeltaStepQuick (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt tc wt p1 Q)))
        m1 := by
    intro m1 hm1
    refine msUnfoldWhnfCore hs hcut hk hm1 hp0 (rcReachMs_add1 (rcReachMs_self_add1 R_env R H p0))
      (fun ec H1 m2 hst1 hm2 =>
        hRetD p0 p1 p0E p1E 4#32 ec H1 m2 (msStep_weaken_add1 (msStep_weaken_add1 hst1)) hm2
          (liveExprIn_msStep hst1 (rcReachMs_add1 (rcReachMs_self_add1 R_env R H p0)) hp0)
          (liveExprIn_msStep hst1 (rcReachMs_self_add1 R_env _ H p1) hp1))
      fun wt wtE H1 m2 hst1 hm2 hwt => ?_
    have hp1_1 := liveExprIn_msStep hst1 (rcReachMs_self_add1 R_env _ H p1) hp1
    have hm2a := hs.inv.inv_R_eq (rcAdd1_rot3_c R p0 p1 wt) hm2
    ecallC hs.inv.dec_ok hm2a fun _ H2 m3 hst2 hm3 => by
      ecallC hs.inv.dec_scalar_ok hm3 fun _ m4 hm4 =>
        hQuick wt p1 wtE p1E H2 m4 (msStep_trans_le hs.inv hLeR hm
          (msStep_weaken_add1 (msStep_weaken_add1 hst1))
          (msStep_weaken_add1 (msStep_weaken_add1 hst2))) hm4
          (liveExprIn_msStep hst2 (rcReachMs_add1 (rcReachMs_self_add1 R_env R H1 wt)) hwt)
          (liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env _ H1 p1) hp1_1)
  have hUnf1 : ∀ m1, invMs H (rcAdd1 (rcAdd1 R p0) p1) A F d k m1 →
      mTcUnfoldWhnfCore (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt tc p1
        (fun ec => cDec1N (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt 4
          (fun m' => Q (p0, p1, 4#32, ec, ()) m'))
        (fun ws => cDec (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt p1
          (cDec (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt 1#64
            (leanTcDeltaStepQuick (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt tc p0 ws Q)))
        m1 := by
    intro m1 hm1
    refine msUnfoldWhnfCore hs hcut hk hm1 hp1 (rcReachMs_self_add1 R_env _ H p1)
      (fun ec H1 m2 hst1 hm2 =>
        hRetD p0 p1 p0E p1E 4#32 ec H1 m2 (msStep_weaken_add1 (msStep_weaken_add1 hst1)) hm2
          (liveExprIn_msStep hst1 (rcReachMs_add1 (rcReachMs_self_add1 R_env R H p0)) hp0)
          (liveExprIn_msStep hst1 (rcReachMs_self_add1 R_env _ H p1) hp1))
      fun ws wsE H1 m2 hst1 hm2 hws => ?_
    have hp0_1 := liveExprIn_msStep hst1 (rcReachMs_add1 (rcReachMs_self_add1 R_env R H p0)) hp0
    have hm2a := hs.inv.inv_R_eq (rcAdd1_comm_c (rcAdd1 R p0) p1 ws) hm2
    ecallC hs.inv.dec_ok hm2a fun _ H2 m3 hst2 hm3 => by
      ecallC hs.inv.dec_scalar_ok hm3 fun _ m4 hm4 =>
        hQuick p0 ws p0E wsE H2 m4 (msStep_trans_le hs.inv hLeR hm
          (msStep_weaken_add1 (msStep_weaken_add1 hst1))
          (msStep_weaken_add1 (msStep_weaken_add1 hst2))) hm4
          (liveExprIn_msStep hst2 (rcReachMs_add1 (rcReachMs_self_add1 R_env R H1 p0)) hp0_1)
          (liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env _ H1 ws) hws)
  obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv.inv_ptrs hm
  refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
  ecallC hs.expr.isDelta_ok hm hp0 fun dt hdt => ?_
  ecallC hs.expr.isDelta_ok hm hp1 fun ds hds => ?_; dsimp only
  by_cases h00 : dt = 0#64 ∧ ds = 0#64
  · rw [ite_eq_left h00]; exact hRetD p0 p1 p0E p1E 1#32 0#32 H m (msStep_refl _ _ H) hm hp0 hp1
  · rw [ite_eq_right h00]
    by_cases h10 : dt ≠ 0#64 ∧ ds = 0#64
    · rw [ite_eq_left h10]
      have hmemP : lean__tc_try_unfold_proj_app ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
      refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemP
        (msRank3_tryUnfoldProjApp hs hcut hk hm hp1 (rcReachMs_self_add1 R_env _ H p1)
          fun ok hv sn err H1 m1 hst1 hm1 hsn => ?_)
      have hp0_1 := liveExprIn_msStep hst1 (rcReachMs_add1 (rcReachMs_self_add1 R_env R H p0)) hp0
      have hp1_1 := liveExprIn_msStep hst1 (rcReachMs_self_add1 R_env _ H p1) hp1
      cases ok
      · simp only [Bool.false_eq_true, ↓reduceIte, false_and] at hm1 ⊢
        exact hRetD p0 p1 p0E p1E 4#32 err H1 m1 (msStep_weaken_add1 (msStep_weaken_add1 hst1))
          hm1 hp0_1 hp1_1
      · simp only [Bool.true_eq_false, ↓reduceIte, true_and] at hm1 ⊢
        cases hv
        · simp only [Bool.false_eq_true, ↓reduceIte] at hm1 ⊢
          refine msUnfoldWhnfCore hs hcut hk hm1 hp0_1
            (rcReachMs_add1 (rcReachMs_self_add1 R_env R H1 p0))
            (fun ec H2 m2 hst2 hm2 =>
              have hst12 := msStep_trans_inv hs.inv hm hst1 hst2
              hRetD p0 p1 p0E p1E 4#32 ec H2 m2 (msStep_weaken_add1 (msStep_weaken_add1 hst12)) hm2
                (liveExprIn_msStep hst2 (rcReachMs_add1 (rcReachMs_self_add1 R_env R H1 p0)) hp0_1)
                (liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env _ H1 p1) hp1_1))
            fun wt wtE H2 m2 hst2 hm2 hwt => ?_
          have hp1_2 := liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env _ H1 p1) hp1_1
          have hm2a := hs.inv.inv_R_eq (rcAdd1_rot3_c R p0 p1 wt) hm2
          ecallC hs.inv.dec_ok hm2a fun _ H3 m3 hst3 hm3 => by
            ecallC hs.inv.dec_scalar_ok hm3 fun _ m4 hm4 =>
              have hst03 := msStep_trans_le hs.inv hLeR hm
                (msStep_weaken_add1 (msStep_weaken_add1 (msStep_trans_inv hs.inv hm hst1 hst2)))
                (msStep_weaken_add1 (msStep_weaken_add1 hst3))
              hQuick wt p1 wtE p1E H3 m4 hst03 hm4
                (liveExprIn_msStep hst3 (rcReachMs_add1 (rcReachMs_self_add1 R_env R H2 wt)) hwt)
                (liveExprIn_msStep hst3 (rcReachMs_self_add1 R_env _ H2 p1) hp1_2)
        · simp only [↓reduceIte] at hm1 ⊢
          obtain ⟨snE, hsnE⟩ := hsn rfl rfl
          have hm1c := hs.inv.inv_R_eq (rcAdd1_comm_c (rcAdd1 R p0) p1 sn) hm1
          ecallC hs.inv.dec_ok hm1c fun _ H2 m2 hst2 hm2 => by
            ecallC hs.inv.dec_scalar_ok hm2 fun _ m3 hm3 =>
              hQuick p0 sn p0E snE H2 m3 (msStep_trans_le hs.inv hLeR hm
                (msStep_weaken_add1 (msStep_weaken_add1 hst1))
                (msStep_weaken_add1 (msStep_weaken_add1 hst2))) hm3
                (liveExprIn_msStep hst2 (rcReachMs_add1 (rcReachMs_self_add1 R_env R H1 p0)) hp0_1)
                (liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env _ H1 sn) hsnE)
    · rw [ite_eq_right h10]
      by_cases h01 : dt = 0#64 ∧ ds ≠ 0#64
      · rw [ite_eq_left h01]
        have hmemP : lean__tc_try_unfold_proj_app ∈ lkTcFullRecMod.fns :=
          lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
        refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemP
          (msRank3_tryUnfoldProjApp hs hcut hk hm hp0
            (rcReachMs_add1 (rcReachMs_self_add1 R_env R H p0))
            fun ok hv tn err H1 m1 hst1 hm1 htn => ?_)
        have hp0_1 := liveExprIn_msStep hst1 (rcReachMs_add1 (rcReachMs_self_add1 R_env R H p0)) hp0
        have hp1_1 := liveExprIn_msStep hst1 (rcReachMs_self_add1 R_env _ H p1) hp1
        cases ok
        · simp only [Bool.false_eq_true, ↓reduceIte, false_and] at hm1 ⊢
          exact hRetD p0 p1 p0E p1E 4#32 err H1 m1 (msStep_weaken_add1 (msStep_weaken_add1 hst1))
            hm1 hp0_1 hp1_1
        · simp only [Bool.true_eq_false, ↓reduceIte, true_and] at hm1 ⊢
          cases hv
          · simp only [Bool.false_eq_true, ↓reduceIte] at hm1 ⊢
            refine msUnfoldWhnfCore hs hcut hk hm1 hp1_1 (rcReachMs_self_add1 R_env _ H1 p1)
              (fun ec H2 m2 hst2 hm2 =>
                have hst12 := msStep_trans_inv hs.inv hm hst1 hst2
                hRetD p0 p1 p0E p1E 4#32 ec H2 m2 (msStep_weaken_add1 (msStep_weaken_add1 hst12))
                  hm2 (liveExprIn_msStep hst2 (rcReachMs_add1 (rcReachMs_self_add1 R_env R H1 p0))
                    hp0_1)
                  (liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env _ H1 p1) hp1_1))
              fun ws wsE H2 m2 hst2 hm2 hws => ?_
            have hp0_2 := liveExprIn_msStep hst2
              (rcReachMs_add1 (rcReachMs_self_add1 R_env R H1 p0)) hp0_1
            have hm2c := hs.inv.inv_R_eq (rcAdd1_comm_c (rcAdd1 R p0) p1 ws) hm2
            ecallC hs.inv.dec_ok hm2c fun _ H3 m3 hst3 hm3 => by
              ecallC hs.inv.dec_scalar_ok hm3 fun _ m4 hm4 =>
                have hst03 := msStep_trans_le hs.inv hLeR hm
                  (msStep_weaken_add1 (msStep_weaken_add1 (msStep_trans_inv hs.inv hm hst1 hst2)))
                  (msStep_weaken_add1 (msStep_weaken_add1 hst3))
                hQuick p0 ws p0E wsE H3 m4 hst03 hm4
                  (liveExprIn_msStep hst3
                    (rcReachMs_add1 (rcReachMs_self_add1 R_env R H2 p0)) hp0_2)
                  (liveExprIn_msStep hst3 (rcReachMs_self_add1 R_env _ H2 ws) hws)
          · simp only [↓reduceIte] at hm1 ⊢
            obtain ⟨tnE, htnE⟩ := htn rfl rfl
            have hm1a := hs.inv.inv_R_eq (rcAdd1_rot3_c R p0 p1 tn) hm1
            ecallC hs.inv.dec_ok hm1a fun _ H2 m2 hst2 hm2 => by
              ecallC hs.inv.dec_scalar_ok hm2 fun _ m3 hm3 =>
                hQuick tn p1 tnE p1E H2 m3 (msStep_trans_le hs.inv hLeR hm
                  (msStep_weaken_add1 (msStep_weaken_add1 hst1))
                  (msStep_weaken_add1 (msStep_weaken_add1 hst2))) hm3
                  (liveExprIn_msStep hst2 (rcReachMs_add1 (rcReachMs_self_add1 R_env R H1 tn)) htnE)
                  (liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env _ H1 p1) hp1_1)
      · rw [ite_eq_right h01]
        have hdtNe : dt ≠ 0#64 := fun hz => by
          by_cases hdz : ds = 0#64
          · exact h00 ⟨hz, hdz⟩
          · exact h01 ⟨hz, hdz⟩
        have hdsNe : ds ≠ 0#64 := fun hz => h10 ⟨hdtNe, hz⟩
        obtain ⟨⟨dtCi, hdtCi, hRdtCi⟩, ⟨nm0, us0, hfn0⟩⟩ := hdt hdtNe
        obtain ⟨⟨dsCi, hdsCi, hRdsCi⟩, ⟨nm1, us1, hfn1⟩⟩ := hds hdsNe
        ecallC hs.env.cinfoHints_ok hm hdtCi hRdtCi fun htP _ hhtR => ?_
        ecallC hs.env.cinfoHints_ok hm hdsCi hRdsCi fun hsP _ hhsR => ?_
        ecallC hs.env.rhCompare_ok hm hhtR hhsR fun cmp => ?_; dsimp only
        by_cases hcmp0 : cmp = 0#32
        · rw [ite_eq_left hcmp0]; exact hUnf0 m hm
        · rw [ite_eq_right hcmp0]
          by_cases hcmp2 : cmp = 2#32
          · rw [ite_eq_left hcmp2]; exact hUnf1 m hm
          · rw [ite_eq_right hcmp2]; dsimp only [leanTcDeltaStepEqHints]
            have hUnfBoth : ∀ H1 m1, MsStep R_env (rcAdd1 (rcAdd1 R p0) p1) H H1 →
                invMs H1 (rcAdd1 (rcAdd1 R p0) p1) A F d k m1 →
                mTcUnfoldWhnfCore (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt tc p0
                  (fun ec => cDec1N (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt 4
                    (fun m' => Q (p0, p1, 4#32, ec, ()) m'))
                  (fun wt => cDec (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt p0
                    (cDec (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt 1#64
                      (mTcUnfoldWhnfCore (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt tc p1
                        (fun ec => cDec1N (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt 4
                          (fun m' => Q (wt, p1, 4#32, ec, ()) m'))
                        (fun ws => cDec (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt p1
                          (cDec (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt 1#64
                            (leanTcDeltaStepQuick (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1))
                              rt tc wt ws Q)))))) m1 := by
              intro H1 m1 hst1 hm1
              have hp0_1 := liveExprIn_msStep hst1
                (rcReachMs_add1 (rcReachMs_self_add1 R_env R H p0)) hp0
              have hp1_1 := liveExprIn_msStep hst1 (rcReachMs_self_add1 R_env _ H p1) hp1
              refine msUnfoldWhnfCore hs hcut hk hm1 hp0_1
                (rcReachMs_add1 (rcReachMs_self_add1 R_env R H1 p0))
                (fun ec H2 m2 hst2 hm2 =>
                  have hst02 := msStep_trans_inv hs.inv hm hst1 hst2
                  hRetD p0 p1 p0E p1E 4#32 ec H2 m2 (msStep_weaken_add1 (msStep_weaken_add1 hst02))
                    hm2 (liveExprIn_msStep hst2 (rcReachMs_add1 (rcReachMs_self_add1 R_env R H1 p0))
                      hp0_1)
                    (liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env _ H1 p1) hp1_1))
                fun wt wtE H2 m2 hst2 hm2 hwt => ?_
              have hp1_2 := liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env _ H1 p1) hp1_1
              have hm2a := hs.inv.inv_R_eq (rcAdd1_rot3_c R p0 p1 wt) hm2
              ecallC hs.inv.dec_ok hm2a fun _ H3 m3 hst3 hm3 => by
                ecallC hs.inv.dec_scalar_ok hm3 fun _ m4 hm4 => ?_
                have hst03 := msStep_trans_le hs.inv hLeR hm
                  (msStep_weaken_add1 (msStep_weaken_add1 (msStep_trans_inv hs.inv hm hst1 hst2)))
                  (msStep_weaken_add1 (msStep_weaken_add1 hst3))
                have hwt3 := liveExprIn_msStep hst3
                  (rcReachMs_add1 (rcReachMs_self_add1 R_env R H2 wt)) hwt
                have hp1_3 := liveExprIn_msStep hst3 (rcReachMs_self_add1 R_env _ H2 p1) hp1_2
                refine msUnfoldWhnfCore hs hcut hk hm4 hp1_3 (rcReachMs_self_add1 R_env _ H3 p1)
                  (fun ec H4 m5 hst4 hm5 =>
                    hRetD wt p1 wtE p1E 4#32 ec H4 m5
                      (msStep_trans_le hs.inv hLeR hm hst03
                        (msStep_weaken_add1 (msStep_weaken_add1 hst4))) hm5
                      (liveExprIn_msStep hst4 (rcReachMs_add1 (rcReachMs_self_add1 R_env R H3 wt))
                        hwt3)
                      (liveExprIn_msStep hst4 (rcReachMs_self_add1 R_env _ H3 p1) hp1_3))
                  fun ws wsE H4 m5 hst4 hm5 hws => ?_
                have hwt4 := liveExprIn_msStep hst4
                  (rcReachMs_add1 (rcReachMs_self_add1 R_env R H3 wt)) hwt3
                have hm5c := hs.inv.inv_R_eq (rcAdd1_comm_c (rcAdd1 R wt) p1 ws) hm5
                ecallC hs.inv.dec_ok hm5c fun _ H5 m6 hst5 hm6 => by
                  ecallC hs.inv.dec_scalar_ok hm6 fun _ m7 hm7 =>
                    have hst05 := msStep_trans_le hs.inv hLeR hm
                      (msStep_trans_le hs.inv hLeR hm hst03
                        (msStep_weaken_add1 (msStep_weaken_add1 hst4)))
                      (msStep_weaken_add1 (msStep_weaken_add1 hst5))
                    hQuick wt ws wtE wsE H5 m7 hst05 hm7
                      (liveExprIn_msStep hst5 (rcReachMs_add1 (rcReachMs_self_add1 R_env R H4 wt))
                        hwt4)
                      (liveExprIn_msStep hst5 (rcReachMs_self_add1 R_env _ H4 ws) hws)
            suffices hAfterSame : ∀ sameDecl : Bool, _ by
              by_cases hdsNe : dt ≠ ds
              · rw [ite_eq_right (fun h => hdsNe h)]
                ecallC hs.env.cinfoName_ok hm hdtCi hRdtCi fun nt hnt _ => ?_
                ecallC hs.env.cinfoName_ok hm hdsCi hRdsCi fun ns hns _ => ?_
                exact msNameEq hs hm hnt hns hAfterSame
              · rw [ite_eq_left (Decidable.of_not_not hdsNe)]; exact hAfterSame true
            intro sameDecl
            ecallC hs.inv.tag_expr_ok hm hp0 fun tag0 _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_; dsimp only
            by_cases ht05 : tag0 ≠ 5#32
            · rw [ite_eq_left ht05]; exact hUnfBoth H m (msStep_refl _ _ H) hm
            · rw [ite_eq_right ht05]
              ecallC hs.inv.tag_expr_ok hm hp1 fun tag1 _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_; dsimp only
              by_cases ht15 : tag1 ≠ 5#32
              · rw [ite_eq_left ht15]; exact hUnfBoth H m (msStep_refl _ _ H) hm
              · rw [ite_eq_right ht15]
                cases sameDecl
                · simp only [↓reduceIte]; exact hUnfBoth H m (msStep_refl _ _ H) hm
                · simp only [Bool.true_eq_false, ↓reduceIte]
                  ecallC hs.env.cinfoHints_ok hm hdtCi hRdtCi fun h2P _ hh2R => ?_
                  ecallC hs.env.rhIsRegular_ok hm hh2R fun reg => ?_; dsimp only
                  by_cases hreg0 : reg = 0#32
                  · rw [ite_eq_left hreg0]; exact hUnfBoth H m (msStep_refl _ _ H) hm
                  · rw [ite_eq_right hreg0]
                    refine msPsetContains hs.inv hm (Or.inr rfl) hp0 hp1
                      (fun ec H1 m1 hext1 hm1 =>
                        hRetD p0 p1 p0E p1E 4#32 ec H1 m1 (msStep_of_heapExt hext1) hm1
                          (liveExprIn_mono hext1.1 hp0) (liveExprIn_mono hext1.1 hp1))
                      fun inFail m1 hm1 => ?_
                    cases inFail
                    · simp only [Bool.false_eq_true, ↓reduceIte]
                      ecallC hs.expr.getAppFn_ok hm1 hp0
                        (rcReachMs_add1 (rcReachMs_self_add1 R_env R H p0)) fun ft hRft hft => ?_
                      ecallC hs.expr.getAppFn_ok hm1 hp1 (rcReachMs_self_add1 R_env _ H p1)
                        fun fs hRfs hfs => ?_
                      rw [hfn0] at hft; rw [hfn1] at hfs
                      refine cgetConst1 hs.inv hm1 hft hRft fun lt hRlt hlt => ?_
                      refine cgetConst1 hs.inv hm1 hfs hRfs fun ls hRls hls => ?_
                      refine msLevelListEquiv hs hm1 hlt hRlt hls hRls
                        (fun ec H1 m2 hst1 hm2 =>
                          hRetD p0 p1 p0E p1E 4#32 ec H1 m2
                            (msStep_weaken_add1 (msStep_weaken_add1 hst1)) hm2
                            (liveExprIn_msStep hst1
                              (rcReachMs_add1 (rcReachMs_self_add1 R_env R H p0)) hp0)
                            (liveExprIn_msStep hst1 (rcReachMs_self_add1 R_env _ H p1) hp1))
                        fun leq H1 m2 hst1 hm2 => ?_
                      have hAfterArgs : ∀ okA H2 m3, MsStep R_env (rcAdd1 (rcAdd1 R p0) p1) H H2 →
                          invMs H2 (rcAdd1 (rcAdd1 R p0) p1) A F d k m3 →
                          (if okA = true then cDec1N (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1))
                              rt 4 (fun m' => Q (p0, p1, 2#32, 0#32, ()) m') m3
                            else mTcPsetInsert (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1))
                              rt tc (st + 184#64) p0 p1
                              (fun ec => cDec1N (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1))
                                rt 4 (fun m' => Q (p0, p1, 4#32, ec, ()) m'))
                              (mTcUnfoldWhnfCore (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1))
                                rt tc p0
                                (fun ec => cDec1N (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1))
                                  rt 4 (fun m' => Q (p0, p1, 4#32, ec, ()) m'))
                                (fun wt => cDec (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt p0
                                  (cDec (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt 1#64
                                    (mTcUnfoldWhnfCore (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1))
                                      rt tc p1
                                      (fun ec =>
                                        cDec1N (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1))
                                        rt 4 (fun m' => Q (wt, p1, 4#32, ec, ()) m'))
                                      (fun ws => cDec (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1))
                                        rt p1 (cDec (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1))
                                          rt 1#64 (leanTcDeltaStepQuick
                                            (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1))
                                            rt tc wt ws Q))))))) m3) := by
                        intro okA H2 m3 hst2 hm3
                        have hp0_2 := liveExprIn_msStep hst2
                          (rcReachMs_add1 (rcReachMs_self_add1 R_env R H p0)) hp0
                        have hp1_2 := liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env _ H p1) hp1
                        cases okA
                        · simp only [Bool.false_eq_true, ↓reduceIte]
                          exact msPsetInsert hs.inv hm3 (Or.inr rfl) hp0_2
                            (rcReachMs_add1 (rcReachMs_self_add1 R_env R H2 p0))
                            hp1_2 (rcReachMs_self_add1 R_env _ H2 p1)
                            (fun ec H3 m4 hst3 hm4 =>
                              have hst03 := msStep_trans_inv hs.inv hm hst2 hst3
                              hRetD p0 p1 p0E p1E 4#32 ec H3 m4
                                (msStep_weaken_add1 (msStep_weaken_add1 hst03)) hm4
                                (liveExprIn_msStep hst3
                                  (rcReachMs_add1 (rcReachMs_self_add1 R_env R H2 p0)) hp0_2)
                                (liveExprIn_msStep hst3 (rcReachMs_self_add1 R_env _ H2 p1) hp1_2))
                            fun H3 m4 hst3 hm4 =>
                              hUnfBoth H3 m4 (msStep_trans_inv hs.inv hm hst2 hst3) hm4
                        · simp only [↓reduceIte]
                          exact hRetD p0 p1 p0E p1E 2#32 0#32 H2 m3
                            (msStep_weaken_add1 (msStep_weaken_add1 hst2)) hm3 hp0_2 hp1_2
                      cases leq
                      · simp only [Bool.false_eq_true, ↓reduceIte]
                        exact hAfterArgs false H1 m2 hst1 hm2
                      · simp only [↓reduceIte]
                        have hmemA : lean__tc_is_def_eq_args ∈ lkTcFullRecMod.fns :=
                          lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
                        refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M))
                          hmemA (msRank2_isDefEqArgs hs hcut hk hm2
                            (liveExprIn_msStep hst1
                              (rcReachMs_add1 (rcReachMs_self_add1 R_env R H p0)) hp0)
                            (rcReachMs_add1 (rcReachMs_self_add1 R_env R H1 p0))
                            (liveExprIn_msStep hst1 (rcReachMs_self_add1 R_env _ H p1) hp1)
                            (rcReachMs_self_add1 R_env _ H1 p1)
                            fun ok aeq err H2 m3 hst2 hm3 => ?_)
                        have hst02 := msStep_trans_inv hs.inv hm hst1 hst2
                        cases ok
                        · simp only [↓reduceIte]
                          exact hRetD p0 p1 p0E p1E 4#32 err H2 m3
                            (msStep_weaken_add1 (msStep_weaken_add1 hst02)) hm3
                            (liveExprIn_msStep hst02
                              (rcReachMs_add1 (rcReachMs_self_add1 R_env R H p0)) hp0)
                            (liveExprIn_msStep hst02 (rcReachMs_self_add1 R_env _ H p1) hp1)
                        · simp only [Bool.true_eq_false, ↓reduceIte]
                          exact hAfterArgs aeq H2 m3 hst02 hm3
                    · simp only [↓reduceIte]; exact hUnfBoth H m1 (msStep_refl _ _ H) hm1

private theorem msLazyDeltaProjLoop_ok {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {kOut R A F d sname snN idxNat idxN Q} :
    ∀ (steps : Nat) {k H a b aE bE m}, k ≤ steps → k ≤ kOut → k ≤ fl →
      invMs H (rcAdd1 (rcAdd1 R a) b) A F d k m →
      LiveExprIn H a aE → LiveExprIn H b bE →
      LiveNameIn H sname snN → RcReachMs R_env R H sname →
      LiveNatIn H idxNat idxN → RcReachMs R_env R H idxNat →
      (∀ ok eq err H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
        Q (ok, eq, err, ()) m') →
      leanTcLazyDeltaProjLoop (lkTcFullStepPrev Γext (kBudget M kOut 5 0 - 1))
        rt tc sname idxNat Q (steps + 1) a b m := by
  intro steps; induction steps with
  | zero =>
    intro k H a b aE bE m hk0 _ _ hm _ _ _ _ _ _ hQ
    have hkZ : k = 0 := Nat.eq_zero_of_le_zero hk0; subst hkZ
    dsimp only [leanTcLazyDeltaProjLoop]
    obtain ⟨flV, Rfl, hmfl, hfle, _⟩ := hs.inv.inv_fuel hm
    have hfl0 : flV = 0#64 :=
      BitVec.eq_of_toNat_eq (by rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega)
    refine ⟨flV, Rfl, hmfl, ?_⟩; rw [ite_eq_left hfl0]
    exact msFail hs.inv hm (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H1 m1 hext1 hm1 => by
      have hm1c := hs.inv.inv_R_eq (rcAdd1_comm_c R a b) hm1
      ecallC hs.inv.dec_ok hm1c fun _ H2 m2 hst2 hm2 => by
        ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 =>
          have hLe : ∀ p, R p ≤ rcAdd1 (rcAdd1 R a) b p := fun p =>
            Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p)
          hQ false false ec H3 m3 (msStep_trans_le hs.inv hLe hm
            (msStep_trans_le hs.inv hLe hm (msStep_of_heapExt hext1) (msStep_weaken_add1 hst2))
            hst3) hm3
  | succ steps ih =>
    intro k H a b aE bE m hkS hkOut hkfl hm ha hb hsn hRsn hidx hRidx hQ
    dsimp only [leanTcLazyDeltaProjLoop]
    have hLe : ∀ p, R p ≤ rcAdd1 (rcAdd1 R a) b p := fun p =>
      Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p)
    obtain ⟨flV, Rfl, hmfl, hfle, hdec⟩ := hs.inv.inv_fuel hm
    refine ⟨flV, Rfl, hmfl, ?_⟩
    by_cases hfl0 : flV = 0#64
    · rw [ite_eq_left hfl0]
      exact msFail hs.inv hm (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H1 m1 hext1 hm1 => by
        have hm1c := hs.inv.inv_R_eq (rcAdd1_comm_c R a b) hm1
        ecallC hs.inv.dec_ok hm1c fun _ H2 m2 hst2 hm2 => by
          ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 =>
            hQ false false ec H3 m3 (msStep_trans_le hs.inv hLe hm
              (msStep_trans_le hs.inv hLe hm (msStep_of_heapExt hext1) (msStep_weaken_add1 hst2))
              hst3) hm3
    · rw [ite_eq_right hfl0]; intro m1 hm1
      have hm1k := hdec hfl0 m1 hm1
      have hflPos : 0 < flV.toNat := by
        have : flV.toNat ≠ 0 := fun hz => hfl0 (BitVec.eq_of_toNat_eq hz); omega
      let k1 := flV.toNat - 1
      have hk1Lt : k1 < k := by omega
      have hmemS : lean__tc_lazy_delta_reduction_step ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistC)
      have hltS : kBudget M k1 4 0 ≤ kBudget M kOut 5 0 - 1 :=
        kBudget_sub1_fuel (Nat.lt_of_lt_of_le hk1Lt hkOut) (by decide) (Nat.zero_le M)
      refine cCall_fullRec_fn hltS hmemS
        (msRank4_lazyDeltaStep hs hcut (Nat.le_trans (Nat.le_of_lt hk1Lt) hkfl) hm1k ha hb
          fun a' b' stV err H1 m2 hst1 hm2 hab' => ?_)
      obtain ⟨a'E, b'E, ha', hb'⟩ := hab'
      have hDecPair : ∀ ok eq ec H2 m3, MsStep R_env R H H2 →
          invMs H2 (rcAdd1 (rcAdd1 R a') b') A F d k1 m3 →
          cDec1N (lkTcFullStepPrev Γext (kBudget M kOut 5 0 - 1)) rt 2
            (cDec (lkTcFullStepPrev Γext (kBudget M kOut 5 0 - 1)) rt a'
              (cDec (lkTcFullStepPrev Γext (kBudget M kOut 5 0 - 1)) rt b'
                (fun m' => Q (ok, eq, ec, ()) m'))) m3 := by
        intro ok eq ec H2 m3 hst02 hm3
        refine msDec1N hs.inv 2 hm3 fun m4 hm4 => ?_
        have hm4c := hs.inv.inv_R_eq (rcAdd1_comm_c R a' b') hm4
        ecallC hs.inv.dec_ok hm4c fun _ H3 m5 hst3 hm5 => by
          ecallC hs.inv.dec_ok hm5 fun _ H4 m6 hst4 hm6 =>
            hQ ok eq ec H4 m6 (msStep_trans_le hs.inv hLe hm
              (msStep_trans_le hs.inv hLe hm hst02 (msStep_weaken_add1 hst3)) hst4)
              (hs.inv.inv_mono (Nat.le_of_lt hk1Lt) hm6)
      refine msDec1N hs.inv 4 hm2 fun m3 hm3 => ?_
      by_cases herr0 : err ≠ 0#32
      · rw [ite_eq_left herr0]; exact hDecPair false false err H1 m3 hst1 hm3
      · rw [ite_eq_right herr0]
        by_cases hst2 : stV = 2#32
        · rw [ite_eq_left hst2]; exact hDecPair true true 0#32 H1 m3 hst1 hm3
        · rw [ite_eq_right hst2]
          by_cases hst13 : stV = 1#32 ∨ stV = 3#32
          · rw [ite_eq_left hst13]
            have hFall : ∀ m4, invMs H1 (rcAdd1 (rcAdd1 R a') b') A F d k1 m4 →
                cCall (lkTcFullStepPrev Γext (kBudget M kOut 5 0 - 1)) "lean__tc_is_def_eq_core"
                  t4 tExpB (rt, tc, a', b', ())
                  (fun res => cDec1N (lkTcFullStepPrev Γext (kBudget M kOut 5 0 - 1)) rt 2
                    (cDec (lkTcFullStepPrev Γext (kBudget M kOut 5 0 - 1)) rt a'
                      (cDec (lkTcFullStepPrev Γext (kBudget M kOut 5 0 - 1)) rt b'
                        (fun m' => Q res m')))) m4 := by
              intro m4 hm4
              have hmemC : lean__tc_is_def_eq_core ∈ lkTcFullRecMod.fns :=
                lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistC)
              have hltC : kBudget M k1 0 0 ≤ kBudget M kOut 5 0 - 1 :=
                kBudget_sub1_fuel (Nat.lt_of_lt_of_le hk1Lt hkOut) (by decide) (Nat.zero_le M)
              exact cCall_fullRec_fn hltC hmemC
                (hcut.isDefEqCore_ok (Nat.le_trans (Nat.le_of_lt hk1Lt) hkfl) hm4 ha'
                  (rcReachMs_add1 (rcReachMs_self_add1 R_env R H1 a')) hb'
                  (rcReachMs_self_add1 R_env _ H1 b') fun ok eq ec H2 m5 hst2 hm5 =>
                    hDecPair ok eq ec H2 m5 (msStep_trans_le hs.inv hLe hm hst1
                      (msStep_weaken_add1 (msStep_weaken_add1 hst2))) hm5)
            have hidx1 := liveNatIn_msStep hst1 hRidx hidx
            have hsn1 := liveNameIn_msStep hst1 hRsn hsn
            have hRsn1 := rcReach_step_le hs.inv hLe hm hst1 hRsn
            ecallC hs.expr.toProjIdx_ok hm3 hidx1 fun idx => ?_; dsimp only
            by_cases hbad : idx = 0xFFFFFFFFFFFFFFFF#64
            · rw [ite_eq_left hbad]; exact hFall m3 hm3
            · rw [ite_eq_right hbad]
              have hmemRP : lk_tc_reduce_proj_core ∈ lkTcFullRecMod.fns :=
                lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlistC)
              have hltRP : kBudget M k1 4 0 ≤ kBudget M kOut 5 0 - 1 :=
                kBudget_sub1_fuel (Nat.lt_of_lt_of_le hk1Lt hkOut) (by decide) (Nat.zero_le M)
              refine cCall_fullRec_fn hltRP hmemRP
                (msRank4_lkReduceProjCore hs hcut hprev (Nat.le_trans (Nat.le_of_lt hk1Lt) hkfl)
                  hm3 ha' (rcReachMs_add1 (rcReachMs_self_add1 R_env R H1 a')) hsn1
                  (rcReachMs_add1 (rcReachMs_add1 hRsn1)) fun rawPt H2 m4 hst2 hm4 hpt => ?_)
              have hst02 := msStep_trans_le hs.inv hLe hm hst1
                (msStep_weaken_add1 (msStep_weaken_add1 hst2))
              refine msAdoptTcOptRes hs.inv hm4
                (fun ec H3 m5 hst3 hm5 => hDecPair false false ec H3 m5
                  (msStep_trans_le hs.inv hLe hm hst02
                    (msStep_weaken_add1 (msStep_weaken_add1 hst3))) hm5)
                (fun m5 hm5 =>
                  have hmemC : lean__tc_is_def_eq_core ∈ lkTcFullRecMod.fns :=
                    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistC)
                  have hltC : kBudget M k1 0 0 ≤ kBudget M kOut 5 0 - 1 :=
                    kBudget_sub1_fuel (Nat.lt_of_lt_of_le hk1Lt hkOut) (by decide) (Nat.zero_le M)
                  cCall_fullRec_fn hltC hmemC
                    (hcut.isDefEqCore_ok (Nat.le_trans (Nat.le_of_lt hk1Lt) hkfl) hm5
                      (liveExprIn_msStep hst2
                        (rcReachMs_add1 (rcReachMs_self_add1 R_env R H1 a')) ha')
                      (rcReachMs_add1 (rcReachMs_self_add1 R_env R H2 a'))
                      (liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env _ H1 b') hb')
                      (rcReachMs_self_add1 R_env _ H2 b') fun ok eq ec H3 m6 hst3 hm6 =>
                        hDecPair ok eq ec H3 m6 (msStep_trans_le hs.inv hLe hm hst02
                          (msStep_weaken_add1 (msStep_weaken_add1 hst3))) hm6))
                fun hpt0 hm4' => ?_
              obtain ⟨ptE, hptE⟩ := hpt hpt0
              have hb2 := liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env _ H1 b') hb'
              have hsn2 := liveNameIn_msStep hst02 hRsn hsn
              have hRsn2 := rcReach_step_le hs.inv hLe hm hst02 hRsn
              refine cCall_fullRec_fn hltRP hmemRP
                (msRank4_lkReduceProjCore hs hcut hprev (Nat.le_trans (Nat.le_of_lt hk1Lt) hkfl)
                  hm4' hb2 (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H2 b')) hsn2
                  (rcReachMs_add1 (rcReachMs_add1 (rcReachMs_add1 hRsn2)))
                  fun rawPs H3 m5 hst3 hm5 hps => ?_)
              have hst03 := msStep_trans_le hs.inv hLe hm hst02
                (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst3)))
              refine msAdoptTcOptRes hs.inv hm5
                (fun ec H4 m6 hst4 hm6 => by
                  ecallC hs.inv.dec_ok hm6 fun _ H5 m7 hst5 hm7 =>
                    hDecPair false false ec H5 m7 (msStep_trans_le hs.inv hLe hm
                      (msStep_trans_le hs.inv hLe hm hst03
                        (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst4))))
                      (msStep_weaken_add1 (msStep_weaken_add1 hst5))) hm7)
                (fun m6 hm6 => by
                  ecallC hs.inv.dec_ok hm6 fun _ H4 m7 hst4 hm7 =>
                    have hst04 := msStep_trans_le hs.inv hLe hm hst03
                      (msStep_weaken_add1 (msStep_weaken_add1 hst4))
                    have hst14 : MsStep R_env (rcAdd1 (rcAdd1 R a') b') H1 H4 :=
                      msStep_trans_inv hs.inv hm3 hst2
                        (msStep_trans_le hs.inv (rc_le_add1 _ rawPt) hm4'
                          (msStep_weaken_add1 hst3) hst4)
                    have hmemC : lean__tc_is_def_eq_core ∈ lkTcFullRecMod.fns :=
                      lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistC)
                    have hltC : kBudget M k1 0 0 ≤ kBudget M kOut 5 0 - 1 :=
                      kBudget_sub1_fuel (Nat.lt_of_lt_of_le hk1Lt hkOut) (by decide) (Nat.zero_le M)
                    cCall_fullRec_fn hltC hmemC
                      (hcut.isDefEqCore_ok (Nat.le_trans (Nat.le_of_lt hk1Lt) hkfl) hm7
                        (liveExprIn_msStep hst14
                          (rcReachMs_add1 (rcReachMs_self_add1 R_env R H1 a')) ha')
                        (rcReachMs_add1 (rcReachMs_self_add1 R_env R H4 a'))
                        (liveExprIn_msStep hst14 (rcReachMs_self_add1 R_env _ H1 b') hb')
                        (rcReachMs_self_add1 R_env _ H4 b') fun ok eq ec H5 m8 hst5 hm8 =>
                          hDecPair ok eq ec H5 m8 (msStep_trans_le hs.inv hLe hm hst04
                            (msStep_weaken_add1 (msStep_weaken_add1 hst5))) hm8))
                fun hps0 hm5' => ?_
              obtain ⟨psE, hpsE⟩ := hps hps0
              have hpt3 := liveExprIn_msStep hst3 (rcReachMs_self_add1 R_env _ H2 rawPt) hptE
              have hmemC : lean__tc_is_def_eq_core ∈ lkTcFullRecMod.fns :=
                lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistC)
              have hltC : kBudget M k1 0 0 ≤ kBudget M kOut 5 0 - 1 :=
                kBudget_sub1_fuel (Nat.lt_of_lt_of_le hk1Lt hkOut) (by decide) (Nat.zero_le M)
              refine cCall_fullRec_fn hltC hmemC
                (hcut.isDefEqCore_ok (Nat.le_trans (Nat.le_of_lt hk1Lt) hkfl) hm5' hpt3
                  (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H3 rawPt))
                  hpsE (rcReachMs_self_add1 R_env _ H3 rawPs) fun ok eq ec H4 m6 hst4 hm6 => ?_)
              have hst04 := msStep_trans_le hs.inv hLe hm hst03
                (msStep_weaken_add1 (msStep_weaken_add1
                  (msStep_weaken_add1 (msStep_weaken_add1 hst4))))
              ecallC hs.inv.dec_ok hm6 fun _ H5 m7 hst5 hm7 => by
                ecallC hs.inv.dec_ok hm7 fun _ H6 m8 hst6 hm8 =>
                  hDecPair ok eq ec H6 m8 (msStep_trans_le hs.inv hLe hm
                    (msStep_trans_le hs.inv hLe hm hst04
                      (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst5))))
                    (msStep_weaken_add1 (msStep_weaken_add1 hst6))) hm8
          · rw [ite_eq_right hst13]
            exact msDec1N hs.inv 2 hm3 fun m4 hm4 =>
              ih (k := k1) (by omega) (by omega) (by omega) hm4 ha' hb'
                (liveNameIn_msStep hst1 hRsn hsn) (rcReach_step_le hs.inv hLe hm hst1 hRsn)
                (liveNatIn_msStep hst1 hRidx hidx) (rcReach_step_le hs.inv hLe hm hst1 hRidx)
                fun ok eq ec H' m' hst' hm' =>
                  hQ ok eq ec H' m' (msStep_trans_le hs.inv hLe hm hst1 hst')
                    (hs.inv.inv_mono (Nat.le_of_lt hk1Lt) hm')

theorem msRank5_lazyDeltaProj {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k tc0 sc0 tc0E sc0E sname snN idxNat idxN m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (ht : LiveExprIn H tc0 tc0E) (hRt : RcReachMs R_env R H tc0)
    (hsE : LiveExprIn H sc0 sc0E) (hRs : RcReachMs R_env R H sc0)
    (hsn : LiveNameIn H sname snN) (hRsn : RcReachMs R_env R H sname)
    (hidx : LiveNatIn H idxNat idxN) (hRidx : RcReachMs R_env R H idxNat)
    (hQ : ∀ ok eq err H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_lazy_delta_proj_reduction" t6 tExpB
      (rt, tc, tc0, sc0, sname, idxNat, ()) m Q (fun _ _ _ _ => False) := by
  have _ := hRt; have _ := hRs
  have hmem : lean__tc_lazy_delta_proj_reduction ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mlistC
  have hpos := kBudget_pos M k 5 0
  rw [show kBudget M k 5 0 = (kBudget M k 5 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_lazy_delta_proj_reduction) hmem ?_
  change leanTcLazyDeltaProjReductionSpec _ (rt, tc, tc0, sc0, sname, idxNat, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [leanTcLazyDeltaProjReductionSpec]
  ecallC hs.inv.inc_ok hm (liveExprIn_liveObjAtH ht) fun H1 m1 hext1 hm1 => ?_
  ecallC hs.inv.inc_ok hm1 (liveExprIn_liveObjAtH (liveExprIn_mono hext1.1 hsE))
    fun H2 m2 hext2 hm2 => ?_
  have h02 := msStep_of_heapExt (R_env := R_env) (R := R) (hext1.trans hext2)
  exact ⟨k + 1, msLazyDeltaProjLoop_ok hs hcut hprev k (Nat.le_refl k) (Nat.le_refl k) hk hm2
    (liveExprIn_mono (hext1.trans hext2).1 ht) (liveExprIn_mono (hext1.trans hext2).1 hsE)
    (liveNameIn_mono (hext1.trans hext2).1 hsn) (rcReach_step_inv hs.inv hm h02 hRsn)
    (liveNatIn_mono (hext1.trans hext2).1 hidx) (rcReach_step_inv hs.inv hm h02 hRidx)
    fun ok eq err H' m' hst' hm' => hQ ok eq err H' m' (msStep_trans_inv hs.inv hm h02 hst') hm'⟩

private theorem msLazyDeltaLoop_ok {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {kOut R A F d Q} :
    ∀ (steps : Nat) {k H a b aE bE m}, k ≤ steps → k ≤ kOut → k ≤ fl →
      invMs H (rcAdd1 (rcAdd1 R a) b) A F d k m →
      LiveExprIn H a aE → LiveExprIn H b bE →
      (∀ a' b' stV err H' m', MsStep R_env R H H' →
        invMs H' (rcAdd1 (rcAdd1 R a') b') A F d k m' →
        (∃ aE' bE', LiveExprIn H' a' aE' ∧ LiveExprIn H' b' bE') → Q (a', b', stV, err, ()) m') →
      leanTcLazyDeltaLoop (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) rt tc Q
        (steps + 1) a b m := by
  intro steps; induction steps with
  | zero =>
    intro k H a b aE bE m hk0 _ _ hm ha hb hQ
    have hkZ : k = 0 := Nat.eq_zero_of_le_zero hk0; subst hkZ
    dsimp only [leanTcLazyDeltaLoop]
    obtain ⟨flV, Rfl, hmfl, hfle, _⟩ := hs.inv.inv_fuel hm
    have hfl0 : flV = 0#64 :=
      BitVec.eq_of_toNat_eq (by rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega)
    refine ⟨flV, Rfl, hmfl, ?_⟩; rw [ite_eq_left hfl0]
    exact msFail hs.inv hm (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H1 m1 hext1 hm1 =>
      msDec1N hs.inv 4 hm1 fun m2 hm2 =>
        hQ a b 3#32 ec H1 m2 (msStep_of_heapExt hext1) hm2
          ⟨aE, bE, liveExprIn_mono hext1.1 ha, liveExprIn_mono hext1.1 hb⟩
  | succ steps ih =>
    intro k H a b aE bE m hkS hkOut hkfl hm ha hb hQ
    dsimp only [leanTcLazyDeltaLoop]
    have hLe : ∀ p, R p ≤ rcAdd1 (rcAdd1 R a) b p := fun p =>
      Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p)
    obtain ⟨flV, Rfl, hmfl, hfle, hdec⟩ := hs.inv.inv_fuel hm
    refine ⟨flV, Rfl, hmfl, ?_⟩
    by_cases hfl0 : flV = 0#64
    · rw [ite_eq_left hfl0]
      exact msFail hs.inv hm (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H1 m1 hext1 hm1 =>
        msDec1N hs.inv 4 hm1 fun m2 hm2 =>
          hQ a b 3#32 ec H1 m2 (msStep_of_heapExt hext1) hm2
            ⟨aE, bE, liveExprIn_mono hext1.1 ha, liveExprIn_mono hext1.1 hb⟩
    · rw [ite_eq_right hfl0]; intro m1 hm1
      have hm1k := hdec hfl0 m1 hm1
      have hflPos : 0 < flV.toNat := by
        have : flV.toNat ≠ 0 := fun hz => hfl0 (BitVec.eq_of_toNat_eq hz); omega
      let k1 := flV.toNat - 1
      have hk1Lt : k1 < k := by omega
      have hmemO : lean__tc_is_def_eq_offset ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
      have hltO : kBudget M k1 1 0 ≤ kBudget M kOut 6 0 - 1 :=
        kBudget_sub1_fuel (Nat.lt_of_lt_of_le hk1Lt hkOut) (by decide) (Nat.zero_le M)
      refine cCall_fullRec_fn hltO hmemO
        (msRank1_isDefEqOffset hs hcut (Nat.le_trans (Nat.le_of_lt hk1Lt) hkfl) hm1k ha
          (rcReachMs_add1 (rcReachMs_self_add1 R_env R H a)) hb (rcReachMs_self_add1 R_env _ H b)
          fun ok rOff err H1 m2 hst1 hm2 => ?_)
      have ha1 := liveExprIn_msStep hst1 (rcReachMs_add1 (rcReachMs_self_add1 R_env R H a)) ha
      have hb1 := liveExprIn_msStep hst1 (rcReachMs_self_add1 R_env _ H b) hb
      have hst01 : MsStep R_env R H H1 := msStep_weaken_add1 (msStep_weaken_add1 hst1)
      have hRetD : ∀ x y xE yE stV ec H2 m3, MsStep R_env R H H2 →
          invMs H2 (rcAdd1 (rcAdd1 R x) y) A F d k1 m3 → LiveExprIn H2 x xE → LiveExprIn H2 y yE →
          cDec1N (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) rt 4
            (fun m' => Q (x, y, stV, ec, ()) m') m3 := fun x y xE yE stV ec H2 m3 hst02 hm3 hx hy =>
        msDec1N hs.inv 4 hm3 fun m' hm' =>
          hQ x y stV ec H2 m' hst02 (hs.inv.inv_mono (Nat.le_of_lt hk1Lt) hm') ⟨xE, yE, hx, hy⟩
      cases ok
      · simp only [↓reduceIte]; exact hRetD a b aE bE 3#32 err H1 m2 hst01 hm2 ha1 hb1
      · simp only [Bool.true_eq_false, ↓reduceIte]
        by_cases hr2 : rOff ≠ 2#32
        · rw [ite_eq_left hr2]; exact hRetD a b aE bE rOff 0#32 H1 m2 hst01 hm2 ha1 hb1
        · rw [ite_eq_right hr2]
          let doStepK := fun (a', b', st, err, ()) m2 =>
            cDec1N (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) rt 4 (fun m3 =>
              if err ≠ 0#32 then
                cDec1N (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) rt 4
                  (cDec1N (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) rt 2
                    (fun m' => Q (a', b', 3#32, err, ()) m')) m3
              else if st = 1#32 then
                cDec1N (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) rt 4
                  (cDec1N (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) rt 2
                    (fun m' => Q (a', b', 2#32, 0#32, ()) m')) m3
              else if st = 2#32 then
                cDec1N (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) rt 4
                  (cDec1N (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) rt 2
                    (fun m' => Q (a', b', 1#32, 0#32, ()) m')) m3
              else if st = 3#32 then
                cDec1N (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) rt 4
                  (cDec1N (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) rt 2
                    (fun m' => Q (a', b', 0#32, 0#32, ()) m')) m3
              else cDec1N (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) rt 2
                (leanTcLazyDeltaLoop (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1))
                  rt tc Q (steps + 1) a' b') m3) m2
          have hDoStep : ∀ H2 m3, MsStep R_env (rcAdd1 (rcAdd1 R a) b) H H2 →
              invMs H2 (rcAdd1 (rcAdd1 R a) b) A F d k1 m3 →
              cCall (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1))
                "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes (rt, tc, a, b, ())
                doStepK m3 := by
            intro H2 m3 hst02B hm3
            have hst02 := msStep_weaken_add1 (msStep_weaken_add1 hst02B)
            have hmemS : lean__tc_lazy_delta_reduction_step ∈ lkTcFullRecMod.fns :=
              lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistC)
            have hltS : kBudget M k1 4 0 ≤ kBudget M kOut 6 0 - 1 :=
              kBudget_sub1_fuel (Nat.lt_of_lt_of_le hk1Lt hkOut) (by decide) (Nat.zero_le M)
            refine cCall_fullRec_fn hltS hmemS
              (msRank4_lazyDeltaStep hs hcut (Nat.le_trans (Nat.le_of_lt hk1Lt) hkfl) hm3
                (liveExprIn_msStep hst02B (rcReachMs_add1 (rcReachMs_self_add1 R_env R H a)) ha)
                (liveExprIn_msStep hst02B (rcReachMs_self_add1 R_env _ H b) hb)
                fun a' b' stV errS H3 m4 hst3 hm4 hab' => ?_)
            obtain ⟨a'E, b'E, ha', hb'⟩ := hab'
            have hst03 := msStep_trans_le hs.inv hLe hm hst02 hst3
            refine msDec1N hs.inv 4 hm4 fun m5 hm5 => ?_
            have hRet6 : ∀ sOut eOut, cDec1N (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) rt 4
                (cDec1N (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) rt 2
                  (fun m' => Q (a', b', sOut, eOut, ()) m')) m5 := fun sOut eOut =>
              msDec1N hs.inv 4 hm5 fun m6 hm6 => msDec1N hs.inv 2 hm6 fun m7 hm7 =>
                hQ a' b' sOut eOut H3 m7 hst03 (hs.inv.inv_mono (Nat.le_of_lt hk1Lt) hm7)
                  ⟨a'E, b'E, ha', hb'⟩
            by_cases heS : errS ≠ 0#32
            · rw [ite_eq_left heS]; exact hRet6 3#32 errS
            · rw [ite_eq_right heS]
              by_cases hs1 : stV = 1#32
              · rw [ite_eq_left hs1]; exact hRet6 2#32 0#32
              · rw [ite_eq_right hs1]
                by_cases hs2 : stV = 2#32
                · rw [ite_eq_left hs2]; exact hRet6 1#32 0#32
                · rw [ite_eq_right hs2]
                  by_cases hs3 : stV = 3#32
                  · rw [ite_eq_left hs3]; exact hRet6 0#32 0#32
                  · rw [ite_eq_right hs3]
                    exact msDec1N hs.inv 2 hm5 fun m6 hm6 =>
                      ih (k := k1) (by omega) (by omega) (by omega) hm6 ha' hb'
                        fun a'' b'' st'' err'' H' m' hst' hm' hab'' =>
                          hQ a'' b'' st'' err'' H' m' (msStep_trans_le hs.inv hLe hm hst03 hst')
                            (hs.inv.inv_mono (Nat.le_of_lt hk1Lt) hm') hab''
          let tryNatP (m3 : Mem 64) : Prop :=
            cCall1 (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) "lk_tc_reduce_nat" t2 i64
              (tc, a, ()) (fun tvRaw =>
                mAdoptTcOptRes (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) rt tc tvRaw
                  (fun ec => cDec1N (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) rt 4
                    (fun m' => Q (a, b, 3#32, ec, ()) m'))
                  (cCall1 (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) "lk_tc_reduce_nat"
                    t2 i64 (tc, b, ()) (fun svRaw =>
                      mAdoptTcOptRes (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) rt tc svRaw
                        (fun ec => cDec1N (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) rt 4
                          (fun m' => Q (a, b, 3#32, ec, ()) m'))
                        (cCall (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1))
                          "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes (rt, tc, a, b, ())
                          doStepK)
                        (fun sv => cCall (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1))
                          "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, a, sv, ())
                          (fun (ok, eq, err, ()) m2 =>
                            if ok = false then
                              cDec1N (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) rt 4
                                (cDec (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) rt sv
                                  (fun m' => Q (a, b, 3#32, err, ()) m')) m2
                            else cDec1N (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) rt 4
                              (cDec (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) rt sv
                                (fun m' => Q (a, b, if eq then 1#32 else 0#32, 0#32, ()) m'))
                              m2))))
                  (fun tv => cCall (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1))
                    "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, tv, b, ())
                    (fun (ok, eq, err, ()) m2 =>
                      if ok = false then
                        cDec1N (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) rt 4
                          (cDec (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) rt tv
                            (fun m' => Q (a, b, 3#32, err, ()) m')) m2
                      else cDec1N (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) rt 4
                        (cDec (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1)) rt tv
                          (fun m' => Q (a, b, if eq then 1#32 else 0#32, 0#32, ()) m')) m2))) m3
          have hTryNat : ∀ m3, invMs H1 (rcAdd1 (rcAdd1 R a) b) A F d k1 m3 → tryNatP m3 := by
            intro m3 hm3
            have hmemRN : lk_tc_reduce_nat ∈ lkTcFullRecMod.fns :=
              lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlistC)
            have hltRN : kBudget M k1 5 0 ≤ kBudget M kOut 6 0 - 1 :=
              kBudget_sub1_fuel (Nat.lt_of_lt_of_le hk1Lt hkOut) (by decide) (Nat.zero_le M)
            have hmemC : lean__tc_is_def_eq_core ∈ lkTcFullRecMod.fns :=
              lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistC)
            have hltC : kBudget M k1 0 0 ≤ kBudget M kOut 6 0 - 1 :=
              kBudget_sub1_fuel (Nat.lt_of_lt_of_le hk1Lt hkOut) (by decide) (Nat.zero_le M)
            refine cCall_fullRec_fn hltRN hmemRN
              (msRank5_lkReduceNat hs hcut hprev (Nat.le_trans (Nat.le_of_lt hk1Lt) hkfl) hm3 ha1
                (rcReachMs_add1 (rcReachMs_self_add1 R_env R H1 a))
                fun tvRaw H2 m4 hst2 hm4 htv => ?_)
            have hst12 := msStep_trans_inv hs.inv hm1k hst1 hst2
            have hst02 := msStep_weaken_add1 (msStep_weaken_add1 hst12)
            refine msAdoptTcOptRes hs.inv hm4
              (fun ec H3 m5 hst3 hm5 =>
                have hst13 := msStep_trans_inv hs.inv hm1k hst12 hst3
                hRetD a b aE bE 3#32 ec H3 m5 (msStep_weaken_add1 (msStep_weaken_add1 hst13)) hm5
                  (liveExprIn_msStep hst13 (rcReachMs_add1 (rcReachMs_self_add1 R_env R H a)) ha)
                  (liveExprIn_msStep hst13 (rcReachMs_self_add1 R_env _ H b) hb))
              (fun m5 hm5 => by
                have hb2 := liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env _ H1 b) hb1
                refine cCall_fullRec_fn hltRN hmemRN
                  (msRank5_lkReduceNat hs hcut hprev (Nat.le_trans (Nat.le_of_lt hk1Lt) hkfl) hm5
                    hb2 (rcReachMs_self_add1 R_env _ H2 b) fun svRaw H3 m6 hst3 hm6 hsv => ?_)
                have hst13 := msStep_trans_inv hs.inv hm1k hst12 hst3
                refine msAdoptTcOptRes hs.inv hm6
                  (fun ec H4 m7 hst4 hm7 =>
                    have hst14 := msStep_trans_inv hs.inv hm1k hst13 hst4
                    hRetD a b aE bE 3#32 ec H4 m7 (msStep_weaken_add1 (msStep_weaken_add1 hst14))
                      hm7 (liveExprIn_msStep hst14
                        (rcReachMs_add1 (rcReachMs_self_add1 R_env R H a)) ha)
                      (liveExprIn_msStep hst14 (rcReachMs_self_add1 R_env _ H b) hb))
                  (fun m7 hm7 => hDoStep H3 m7 hst13 hm7)
                  fun hsv0 hm6' => ?_
                obtain ⟨svE, hsvE⟩ := hsv hsv0
                have ha3 := liveExprIn_msStep hst13
                  (rcReachMs_add1 (rcReachMs_self_add1 R_env R H a)) ha
                refine cCall_fullRec_fn hltC hmemC
                  (hcut.isDefEqCore_ok (Nat.le_trans (Nat.le_of_lt hk1Lt) hkfl) hm6' ha3
                    (rcReachMs_add1 (rcReachMs_add1 (rcReachMs_self_add1 R_env R H3 a)))
                    hsvE (rcReachMs_self_add1 R_env _ H3 svRaw) fun ok eq err H4 m7 hst4 hm7 => ?_)
                have hst14 := msStep_trans_inv hs.inv hm1k hst13 (msStep_weaken_add1 hst4)
                cases ok
                · simp only [↓reduceIte]
                  exact msDec1N hs.inv 4 hm7 fun m8 hm8 => by
                    ecallC hs.inv.dec_ok hm8 fun _ H5 m9 hst5 hm9 =>
                      have hst15 := msStep_trans_inv hs.inv hm1k hst14 hst5
                      hQ a b 3#32 err H5 m9 (msStep_weaken_add1 (msStep_weaken_add1 hst15))
                        (hs.inv.inv_mono (Nat.le_of_lt hk1Lt) hm9)
                        ⟨aE, bE,
                          liveExprIn_msStep hst15
                            (rcReachMs_add1 (rcReachMs_self_add1 R_env R H a)) ha,
                          liveExprIn_msStep hst15 (rcReachMs_self_add1 R_env _ H b) hb⟩
                · simp only [Bool.true_eq_false, ↓reduceIte]
                  exact msDec1N hs.inv 4 hm7 fun m8 hm8 => by
                    ecallC hs.inv.dec_ok hm8 fun _ H5 m9 hst5 hm9 =>
                      have hst15 := msStep_trans_inv hs.inv hm1k hst14 hst5
                      hQ a b (if eq then 1#32 else 0#32) 0#32 H5 m9
                        (msStep_weaken_add1 (msStep_weaken_add1 hst15))
                        (hs.inv.inv_mono (Nat.le_of_lt hk1Lt) hm9)
                        ⟨aE, bE,
                          liveExprIn_msStep hst15
                            (rcReachMs_add1 (rcReachMs_self_add1 R_env R H a)) ha,
                          liveExprIn_msStep hst15 (rcReachMs_self_add1 R_env _ H b) hb⟩)
              fun htv0 hm4' => ?_
            obtain ⟨tvE, htvE⟩ := htv htv0
            have hb2 := liveExprIn_msStep hst12 (rcReachMs_self_add1 R_env _ H b) hb
            refine cCall_fullRec_fn hltC hmemC
              (hcut.isDefEqCore_ok (Nat.le_trans (Nat.le_of_lt hk1Lt) hkfl) hm4' htvE
                (rcReachMs_self_add1 R_env _ H2 tvRaw) hb2
                (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H2 b))
                fun ok eq err H3 m5 hst3 hm5 => ?_)
            have hst13 := msStep_trans_inv hs.inv hm1k hst12 (msStep_weaken_add1 hst3)
            cases ok
            · simp only [↓reduceIte]
              exact msDec1N hs.inv 4 hm5 fun m6 hm6 => by
                ecallC hs.inv.dec_ok hm6 fun _ H4 m7 hst4 hm7 =>
                  have hst14 := msStep_trans_inv hs.inv hm1k hst13 hst4
                  hQ a b 3#32 err H4 m7 (msStep_weaken_add1 (msStep_weaken_add1 hst14))
                    (hs.inv.inv_mono (Nat.le_of_lt hk1Lt) hm7)
                    ⟨aE, bE,
                      liveExprIn_msStep hst14 (rcReachMs_add1 (rcReachMs_self_add1 R_env R H a)) ha,
                      liveExprIn_msStep hst14 (rcReachMs_self_add1 R_env _ H b) hb⟩
            · simp only [Bool.true_eq_false, ↓reduceIte]
              exact msDec1N hs.inv 4 hm5 fun m6 hm6 => by
                ecallC hs.inv.dec_ok hm6 fun _ H4 m7 hst4 hm7 =>
                  have hst14 := msStep_trans_inv hs.inv hm1k hst13 hst4
                  hQ a b (if eq then 1#32 else 0#32) 0#32 H4 m7
                    (msStep_weaken_add1 (msStep_weaken_add1 hst14))
                    (hs.inv.inv_mono (Nat.le_of_lt hk1Lt) hm7)
                    ⟨aE, bE,
                      liveExprIn_msStep hst14 (rcReachMs_add1 (rcReachMs_self_add1 R_env R H a)) ha,
                      liveExprIn_msStep hst14 (rcReachMs_self_add1 R_env _ H b) hb⟩
          have hChkEager : ∀ m3, invMs H1 (rcAdd1 (rcAdd1 R a) b) A F d k1 m3 →
              mRd32 (tc + 36#64) (fun er m5 => if er ≠ 0#32 then tryNatP m5
                else cCall (lkTcFullStepPrev Γext (kBudget M kOut 6 0 - 1))
                  "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes (rt, tc, a, b, ())
                  doStepK m5) m3 := fun m3 hm3 => by
            obtain ⟨er, Rer, hmer, _⟩ := hs.inv.inv_eager hm3
            refine ⟨er, Rer, hmer, ?_⟩; dsimp only
            by_cases her : er ≠ 0#32
            · rw [ite_eq_left her]; exact hTryNat m3 hm3
            · rw [ite_eq_right her]; exact hDoStep H1 m3 hst1 hm3
          ecallC hs.expr.hasFvar_ok hm2 ha1 fun hfa m3 hm3 => ?_; dsimp only
          by_cases hfa0 : hfa ≠ 0#32
          · rw [ite_eq_left hfa0]; exact hChkEager m3 hm3
          · rw [ite_eq_right hfa0]
            ecallC hs.expr.hasFvar_ok hm3 hb1 fun hfb m4 hm4 => ?_; dsimp only
            by_cases hfb0 : hfb ≠ 0#32
            · rw [ite_eq_left hfb0]; exact hChkEager m4 hm4
            · rw [ite_eq_right hfb0]; exact hTryNat m4 hm4

theorem msRank6_lazyDelta {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k t s tE sE m Q} (hk : k ≤ fl)
    (hm : invMs H (rcAdd1 (rcAdd1 R t) s) A F d k m)
    (ht : LiveExprIn H t tE) (hsE : LiveExprIn H s sE)
    (hQ : ∀ a' b' stV err H' m', MsStep R_env R H H' →
      invMs H' (rcAdd1 (rcAdd1 R a') b') A F d k m' →
      (∃ aE bE, LiveExprIn H' a' aE ∧ LiveExprIn H' b' bE) → Q (a', b', stV, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 6 0) "lean__tc_lazy_delta_reduction" t4 tDeltaRes
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_lazy_delta_reduction ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mlistC
  have hpos := kBudget_pos M k 6 0
  rw [show kBudget M k 6 0 = (kBudget M k 6 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_lazy_delta_reduction) hmem ?_
  change leanTcLazyDeltaReductionSpec _ (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcLazyDeltaReductionSpec]
  exact ⟨k + 1, msLazyDeltaLoop_ok hs hcut hprev k (Nat.le_refl k) (Nat.le_refl k) hk hm ht hsE hQ⟩

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 msRank7_isUnitLike
#assert_std3 msRank8_isDefEqUnitLike
#assert_std3 msRank10_etaExpandIota
#assert_std3 msRank11_tryEtaExp
#assert_std3 msRank4_lazyDeltaStep
#assert_std3 msRank5_lazyDeltaProj
#assert_std3 msRank6_lazyDelta

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermDefEq2
