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
# Total Memory-Safe Termination of `infer_app` & `infer_proj` (`SingleFile/UnivTcTotalTermInfer2`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) Track `hSafe-A1` shard proving
total memory-safe termination for `lean__tc_infer_app` (Rank 5) and `lean__tc_infer_proj` (Rank 4)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermInfer2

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
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
  (kBudget kBudget_pos kBudget_sub1_rank)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (rcAdd1 rc_le_add1 bufA bufF BufTok)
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
    throwError "SingleFile.UnivTcTotalTermInfer2 leaked arch imports: {arch.toList}"

private theorem ext_mem_inf2 (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩; rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact he

private theorem cCall_ext_inf2 {Γext : Env} {n : Nat} {nm : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {cont : Post bs}
    (h : Γext nm as bs xs m cont (fun _ _ _ _ => False))
    (hex : (lkTcFullRecExterns.any fun e =>
      e.name == nm && Ty.listBeq e.as as && Ty.listBeq e.rs bs) = true) :
    cCall (lkTcFullStepPrev Γext n) nm as bs xs cont m :=
  cCall_fullRec_ext (ex := Extern.mk nm as bs) (ext_mem_inf2 _ hex) h

local macro "ecallC" h:term : tactic =>
  `(tactic| (refine cCall_ext_inf2 ($h) (by decide)))

local macro "mlistC" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

public section

/-! ## 5. `lean__tc_infer_app` (Rank 5) -/

private theorem msInferAppLoop_ok {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {R A F d k e eE data capB ptrs nargs Q} (hk : k ≤ fl)
    (hlen : ptrs.length = nargs.toNat) (hnLe : nargs.toNat ≤ 0x01000000)
    (hd0 : data = 0#64 → ptrs = []) (htok : BufTok A data capB ptrs) :
    ∀ (steps : Nat) {H i j fType ftE m}, nargs.toNat - i.toNat ≤ steps →
      j.toNat ≤ i.toNat → i.toNat ≤ nargs.toNat →
      invMs H (rcAdd1 R fType) (bufA A data capB) (bufF data capB ptrs F) d k m →
      LiveExprIn H e eE → RcReachMs R_env R H e → LiveExprIn H fType ftE →
      (∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env R H p) →
      (∀ ok r err H' m', MsStep R_env R H H' →
        invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
        (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') →
      leanTcInferAppLoop (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
        rt tc e data nargs Q (steps + 1) i j fType m := by
  intro steps; induction steps with
  | zero =>
    intro H i j fType ftE m hrem hji hin hm _ _ hft hptrs hQ
    dsimp only [leanTcInferAppLoop]
    have hult : i.ult nargs = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not]; omega
    rw [ite_eq_right (by rw [hult]; decide)]
    have hsub : j.toNat + (nargs - j).toNat ≤ ptrs.length := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), hlen]; omega
    have hptrs1 : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env (rcAdd1 R fType) H p :=
      fun p hp => let ⟨aE, haE, hRp⟩ := hptrs p hp; ⟨aE, haE, rcReachMs_add1 hRp⟩
    ecallC hs.expr.instRev_buf_ok hm hd0 (by omega) hft
      (rcReachMs_self_add1 R_env R H fType) hptrs1 hsub
      fun resRaw H1 m1 hst1 hm1 hres => ?_
    refine msAdoptExpr hs.inv hm1
      (fun ec H2 m2 hext2 hm2 => by
        ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 => by
          ecallC hs.vl.u64VecFree_ok htok hm3 fun m4 hm4 =>
            hQ false 0#64 ec H3 m4 (msStep_trans_le hs.inv (rc_le_add1 R fType) hm
              (msStep_trans_le hs.inv (rc_le_add1 R fType) hm
                (msStep_weaken_add1 hst1) (msStep_of_heapExt hext2)) hst3)
              (by simpa using hm4) fun h => by cases h)
      fun hres0 hm1' => ?_
    obtain ⟨resE, hresE⟩ := hres hres0
    have hm1c := hs.inv.inv_R_eq (rcAdd1_comm_c R fType resRaw) hm1'
    ecallC hs.inv.dec_ok hm1c fun _ H2 m2 hst2 hm2 => by
      ecallC hs.vl.u64VecFree_ok htok hm2 fun m3 hm3 =>
        hQ true resRaw 0#32 H2 m3 (msStep_trans_le hs.inv (rc_le_add1 R fType) hm
          (msStep_weaken_add1 hst1) (msStep_weaken_add1 hst2))
          (by simpa using hm3) fun _ =>
            ⟨resE, liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env R H1 resRaw) hresE⟩
  | succ steps ih =>
    intro H i j fType ftE m hrem hji hin hm he hRe hft hptrs hQ
    dsimp only [leanTcInferAppLoop]
    by_cases hult : i.ult nargs = true
    · rw [ite_eq_left hult]
      have hilt : i.toNat < nargs.toNat := by
        simp only [BitVec.ult, decide_eq_true_eq] at hult; exact hult
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      ecallC hs.inv.tag_expr_ok hm hft fun tag _ _ _ _ _ _ _ h7 _ _ _ _ _ => ?_; dsimp only
      by_cases ht7 : tag = 7#32
      · rw [ite_eq_left ht7]; obtain ⟨nm, dom, bE, bi, rfl⟩ := h7 ht7
        refine cgetPi2 hs.inv hm hft (rcReachMs_self_add1 R_env R H fType) fun b hRb hb => ?_
        ecallC hs.inv.inc_ok hm (liveExprIn_liveObjAtH hb) fun H1 m1 hext1 hm1 => ?_
        have hm1c := hs.inv.inv_R_eq (rcAdd1_comm_c R fType b) hm1
        ecallC hs.inv.dec_ok hm1c fun _ H2 m2 hst2 hm2 => ?_
        have hst02 : MsStep R_env R H H2 :=
          msStep_trans_le hs.inv (rc_le_add1 R fType) hm
            (msStep_of_heapExt hext1) (msStep_weaken_add1 hst2)
        exact ih (by omega) (by omega) (by omega) hm2
          (liveExprIn_msStep hst02 hRe he)
          (rcReach_step_le hs.inv (rc_le_add1 R fType) hm hst02 hRe)
          (liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env R H1 b) (liveExprIn_mono hext1.1 hb))
          (fun p hp => let ⟨aE, haE, hRp⟩ := hptrs p hp
            ⟨aE, liveExprIn_msStep hst02 hRp haE,
              rcReach_step_le hs.inv (rc_le_add1 R fType) hm hst02 hRp⟩)
          fun ok r err H' m' hst' hm' hres' =>
            hQ ok r err H' m' (msStep_trans_le hs.inv (rc_le_add1 R fType) hm hst02 hst') hm' hres'
      · rw [ite_eq_right ht7]
        have hsub : j.toNat + (i - j).toNat ≤ ptrs.length := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), hlen]; omega
        have hptrs1 : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env (rcAdd1 R fType) H p :=
          fun p hp => let ⟨aE, haE, hRp⟩ := hptrs p hp; ⟨aE, haE, rcReachMs_add1 hRp⟩
        ecallC hs.expr.instRev_buf_ok hm hd0 (by omega) hft
          (rcReachMs_self_add1 R_env R H fType) hptrs1 hsub
          fun instRaw H1 m1 hst1 hm1 hinst => ?_
        refine msAdoptExpr hs.inv hm1
          (fun ec H2 m2 hext2 hm2 => by
            ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 => by
              ecallC hs.vl.u64VecFree_ok htok hm3 fun m4 hm4 =>
                hQ false 0#64 ec H3 m4 (msStep_trans_le hs.inv (rc_le_add1 R fType) hm
                  (msStep_trans_le hs.inv (rc_le_add1 R fType) hm
                    (msStep_weaken_add1 hst1) (msStep_of_heapExt hext2)) hst3)
                  (by simpa using hm4) fun h => by cases h)
          fun hinst0 hm1' => ?_
        obtain ⟨instE, hinstE⟩ := hinst hinst0
        have hm1c := hs.inv.inv_R_eq (rcAdd1_comm_c R fType instRaw) hm1'
        ecallC hs.inv.dec_ok hm1c fun _ H2 m2 hst2 hm2 => ?_
        have hst02 := msStep_trans_le hs.inv (rc_le_add1 R fType) hm
          (msStep_weaken_add1 hst1) (msStep_weaken_add1 hst2)
        have hinst2 := liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env R H1 instRaw) hinstE
        have he2 := liveExprIn_msStep hst02 hRe he
        have hRe2 := rcReach_step_le hs.inv (rc_le_add1 R fType) hm hst02 hRe
        refine msInferEnsurePi hs hcut hprev hk hm2 hinst2 (rcReachMs_self_add1 R_env R H2 instRaw)
          (liveExprIn_liveObjAtH he2) (Or.inr (rcReachMs_add1 hRe2))
          (fun ec H3 m3 hst3 hm3 => by
            ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 => by
              ecallC hs.vl.u64VecFree_ok htok hm4 fun m5 hm5 =>
                hQ false 0#64 ec H4 m5 (msStep_trans_le hs.inv (rc_le_add1 R fType) hm
                  (msStep_trans_le hs.inv (rc_le_add1 R fType) hm hst02 (msStep_weaken_add1 hst3))
                  hst4) (by simpa using hm5) fun h => by cases h)
          fun pi nm dom bE bi H3 m3 hst3 hm3 hpi => ?_
        have hm3c := hs.inv.inv_R_eq (rcAdd1_comm_c R instRaw pi) hm3
        ecallC hs.inv.dec_ok hm3c fun _ H4 m4 hst4 hm4 => ?_
        have hst04 := msStep_trans_le hs.inv (rc_le_add1 R fType) hm
          (msStep_trans_le hs.inv (rc_le_add1 R fType) hm hst02 (msStep_weaken_add1 hst3))
          (msStep_weaken_add1 hst4)
        have hpi4 := liveExprIn_msStep hst4 (rcReachMs_self_add1 R_env R H3 pi) hpi
        refine cgetPi2 hs.inv hm4 hpi4 (rcReachMs_self_add1 R_env R H4 pi) fun b hRb hb => ?_
        ecallC hs.inv.inc_ok hm4 (liveExprIn_liveObjAtH hb) fun H5 m5 hext5 hm5 => ?_
        have hm5c := hs.inv.inv_R_eq (rcAdd1_comm_c R pi b) hm5
        ecallC hs.inv.dec_ok hm5c fun _ H6 m6 hst6 hm6 => ?_
        have hst06 := msStep_trans_le hs.inv (rc_le_add1 R fType) hm
          (msStep_trans_le hs.inv (rc_le_add1 R fType) hm hst04 (msStep_of_heapExt hext5))
          (msStep_weaken_add1 hst6)
        exact ih (by omega) (by omega) (by omega) hm6
          (liveExprIn_msStep hst06 hRe he)
          (rcReach_step_le hs.inv (rc_le_add1 R fType) hm hst06 hRe)
          (liveExprIn_msStep hst6 (rcReachMs_self_add1 R_env R H5 b) (liveExprIn_mono hext5.1 hb))
          (fun p hp => let ⟨aE, haE, hRp⟩ := hptrs p hp
            ⟨aE, liveExprIn_msStep hst06 hRp haE,
              rcReach_step_le hs.inv (rc_le_add1 R fType) hm hst06 hRp⟩)
          fun ok r err H' m' hst' hm' hres' =>
            hQ ok r err H' m' (msStep_trans_le hs.inv (rc_le_add1 R fType) hm hst06 hst') hm' hres'
    · rw [ite_eq_right hult]
      have hsub : j.toNat + (nargs - j).toNat ≤ ptrs.length := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), hlen]; omega
      have hptrs1 : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env (rcAdd1 R fType) H p :=
        fun p hp => let ⟨aE, haE, hRp⟩ := hptrs p hp; ⟨aE, haE, rcReachMs_add1 hRp⟩
      ecallC hs.expr.instRev_buf_ok hm hd0 (by omega) hft
        (rcReachMs_self_add1 R_env R H fType) hptrs1 hsub
        fun resRaw H1 m1 hst1 hm1 hres => ?_
      refine msAdoptExpr hs.inv hm1
        (fun ec H2 m2 hext2 hm2 => by
          ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 => by
            ecallC hs.vl.u64VecFree_ok htok hm3 fun m4 hm4 =>
              hQ false 0#64 ec H3 m4 (msStep_trans_le hs.inv (rc_le_add1 R fType) hm
                (msStep_trans_le hs.inv (rc_le_add1 R fType) hm
                  (msStep_weaken_add1 hst1) (msStep_of_heapExt hext2)) hst3)
                (by simpa using hm4) fun h => by cases h)
        fun hres0 hm1' => ?_
      obtain ⟨resE, hresE⟩ := hres hres0
      have hm1c := hs.inv.inv_R_eq (rcAdd1_comm_c R fType resRaw) hm1'
      ecallC hs.inv.dec_ok hm1c fun _ H2 m2 hst2 hm2 => by
        ecallC hs.vl.u64VecFree_ok htok hm2 fun m3 hm3 =>
          hQ true resRaw 0#32 H2 m3 (msStep_trans_le hs.inv (rc_le_add1 R fType) hm
            (msStep_weaken_add1 hst1) (msStep_weaken_add1 hst2))
            (by simpa using hm3) fun _ =>
              ⟨resE, liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env R H1 resRaw) hresE⟩

theorem msRank5_inferApp {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k e fE aE io m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e (.app fE aE)) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_infer_app" t3b tExpE
      (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer_app ∈ lkTcInferRemFns := by dsimp only [lkTcInferRemFns]; mlistC
  have hpos := kBudget_pos M k 5 0
  rw [show kBudget M k 5 0 = (kBudget M k 5 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_inferRem_intro (fn := lean__tc_infer_app) hmem ?_
  change leanTcInferAppSpec _ (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcInferAppSpec]
  have hmemI : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  cases io
  · rw [ite_eq_left rfl]
    refine cgetApp0 hs.inv hm he hRe fun fn hRfn hfn => ?_
    refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemI
      (hcut.inferTypeCore_ok hk hm hfn hRfn fun ok0 ft0 err0 H1 m1 hst1 hm1 hft0 => ?_)
    cases ok0
    · simp only [Bool.false_eq_true, ↓reduceIte] at hm1 ⊢
      exact hQ false 0#64 err0 H1 m1 hst1 (by simpa using hm1) fun h => by cases h
    · simp only [↓reduceIte, Bool.true_eq_false] at hm1 ⊢
      obtain ⟨_, _, _, ft0E, hft0E⟩ := hft0 rfl
      have he1 := liveExprIn_msStep hst1 hRe he
      have hRe1 := rcReach_step_inv hs.inv hm hst1 hRe
      refine msInferEnsurePi hs hcut hprev hk hm1 hft0E (rcReachMs_self_add1 R_env R H1 ft0)
        (liveExprIn_liveObjAtH he1) (Or.inr (rcReachMs_add1 hRe1))
        (fun ec H2 m2 hst2 hm2 => by
          ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 =>
            hQ false 0#64 ec H3 m3 (msStep_trans_inv hs.inv hm
              (msStep_trans_inv hs.inv hm hst1 (msStep_weaken_add1 hst2)) hst3)
              (by simpa using hm3) fun h => by cases h)
        fun fType nm dE bE bi H2 m2 hst2 hm2 hfType => ?_
      have hst02 := msStep_trans_inv hs.inv hm hst1 (msStep_weaken_add1 hst2)
      have he2 := liveExprIn_msStep hst02 hRe he
      have hRe2 := rcReach_step_inv hs.inv hm hst02 hRe
      refine cgetApp1 hs.inv hm2 he2 (rcReachMs_add1 (rcReachMs_add1 hRe2))
        fun arg hRarg harg => ?_
      refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemI
        (hcut.inferTypeCore_ok hk hm2 harg hRarg fun okA aType errA H3 m3 hst3 hm3 haType => ?_)
      have hst03 := msStep_trans_inv hs.inv hm hst02
        (msStep_weaken_add1 (msStep_weaken_add1 hst3))
      cases okA
      · simp only [Bool.false_eq_true, ↓reduceIte] at hm3 ⊢
        ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 => by
          ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 =>
            hQ false 0#64 errA H5 m5 (msStep_trans_inv hs.inv hm
              (msStep_trans_inv hs.inv hm hst03 (msStep_weaken_add1 hst4)) hst5)
              (by simpa using hm5) fun h => by cases h
      · simp only [↓reduceIte, Bool.true_eq_false] at hm3 ⊢
        obtain ⟨_, _, _, aTypeE, haTypeE⟩ := haType rfl
        have hft3 := liveExprIn_msStep hst3 (rcReachMs_self_add1 R_env _ H2 fType) hfType
        have harg3 := liveExprIn_msStep hst3 hRarg harg
        have hRarg3 := rcReachMs_add1 (x := aType) (rcReach_step_inv hs.inv hm2 hst3 hRarg)
        have hDec3Err : ∀ ec H4 m4, MsStep R_env R H H4 →
            invMs H4 (rcAdd1 (rcAdd1 (rcAdd1 R ft0) fType) aType) A F d k m4 →
            cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt aType
              (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt fType
                (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt ft0
                  (fun m'' => Q (false, 0#64, ec, ()) m''))) m4 := by
          intro ec H4 m4 hst04 hm4
          ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 => by
            ecallC hs.inv.dec_ok hm5 fun _ H6 m6 hst6 hm6 => by
              ecallC hs.inv.dec_ok hm6 fun _ H7 m7 hst7 hm7 =>
                hQ false 0#64 ec H7 m7 (msStep_trans_inv hs.inv hm
                  (msStep_trans_inv hs.inv hm (msStep_trans_inv hs.inv hm hst04
                    (msStep_weaken_add1 (msStep_weaken_add1 hst5)))
                    (msStep_weaken_add1 hst6)) hst7) (by simpa using hm7) fun h => by cases h
        have hAfterEq : ∀ eq H4 m4,
            MsStep R_env (rcAdd1 (rcAdd1 (rcAdd1 R ft0) fType) aType) H3 H4 →
            invMs H4 (rcAdd1 (rcAdd1 (rcAdd1 R ft0) fType) aType) A F d k m4 →
            (if eq = false then
              mTcFail (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) tc 10#32 e aType 0#64
                (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt aType
                  (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt fType
                    (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt ft0
                      (fun m'' => Q (false, 0#64, ec, ()) m'')))) m4
            else cGet (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) fType 2#32 (fun fb =>
              cCall1 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) "lk_expr_instantiate1" t3 i64
                (rt, fb, arg, ()) (fun resRaw =>
                  mAdoptExpr (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) tc resRaw
                    (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt aType
                      (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt fType
                        (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt ft0
                          (fun m'' => Q (false, 0#64, ec, ()) m''))))
                    (fun res => cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt aType
                      (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt fType
                        (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt ft0
                          (fun m'' => Q (true, res, 0#32, ()) m'')))))) m4) := by
          intro eq H4 m4 hst34 hm4
          have hst04 := msStep_trans_inv hs.inv hm hst03
            (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst34)))
          cases eq
          · simp only [↓reduceIte]
            have he4 := liveExprIn_msStep hst04 hRe he
            have haT4 := liveExprIn_msStep hst34 (rcReachMs_self_add1 R_env _ H3 aType) haTypeE
            exact msFail hs.inv hm4 (liveExprIn_liveObjAtH he4) (liveExprIn_liveObjAtH haT4)
              (Or.inl rfl) fun ec H5 m5 hext5 hm5 =>
                hDec3Err ec H5 m5 (msStep_ext_inv hs.inv hm hst04 hext5) hm5
          · simp only [Bool.true_eq_false, ↓reduceIte]
            have hft4 := liveExprIn_msStep hst34
              (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H3 fType)) hft3
            have harg4 := liveExprIn_msStep hst34 hRarg3 harg3
            have hRarg4 := rcReach_step_inv hs.inv hm3 hst34 hRarg3
            refine cgetPi2 hs.inv hm4 hft4 (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H4 fType))
              fun fb hRfb hfb => ?_
            ecallC hs.expr.inst1_ok hm4 hfb
              (hRfb _ (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H4 fType)))
              harg4 hRarg4 fun resRaw H5 m5 hst5 hm5 hres => ?_
            have hst05 := msStep_trans_inv hs.inv hm hst04
              (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst5)))
            refine msAdoptExpr hs.inv hm5
              (fun ec H6 m6 hext6 hm6 =>
                hDec3Err ec H6 m6 (msStep_ext_inv hs.inv hm hst05 hext6) hm6)
              fun hres0 hm5' => ?_
            obtain ⟨resE, hresE, _⟩ := hres hres0
            have hm5a := hs.inv.inv_R_eq (rcAdd1_comm_c _ aType resRaw) hm5'
            ecallC hs.inv.dec_ok hm5a fun _ H6 m6 hst6 hm6 => by
              have hm6a := hs.inv.inv_R_eq (rcAdd1_comm_c _ fType resRaw) hm6
              ecallC hs.inv.dec_ok hm6a fun _ H7 m7 hst7 hm7 => by
                have hm7a := hs.inv.inv_R_eq (rcAdd1_comm_c R ft0 resRaw) hm7
                ecallC hs.inv.dec_ok hm7a fun _ H8 m8 hst8 hm8 =>
                  have hres6 := liveExprIn_msStep hst6 (rcReachMs_self_add1 R_env _ H5 resRaw) hresE
                  have hres7 := liveExprIn_msStep hst7 (rcReachMs_self_add1 R_env _ H6 resRaw) hres6
                  have hres8 := liveExprIn_msStep hst8 (rcReachMs_self_add1 R_env R H7 resRaw) hres7
                  hQ true resRaw 0#32 H8 m8 (msStep_trans_inv hs.inv hm
                    (msStep_trans_inv hs.inv hm (msStep_trans_inv hs.inv hm hst05
                      (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst6))))
                      (msStep_weaken_add1 (msStep_weaken_add1 hst7)))
                    (msStep_weaken_add1 hst8)) (by simpa using hm8) fun _ => ⟨resE, hres8⟩
        refine cgetPi1 hs.inv hm3 hft3 (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H3 fType))
          fun dType hRdType hdType => ?_
        ecallC hs.expr.isEagerReduce_ok hm3 harg3 fun er => ?_; dsimp only
        by_cases her : er ≠ 0#32
        · rw [ite_eq_left her]
          obtain ⟨prevEr, Rer, hmer, hupd⟩ := hs.inv.inv_eager hm3
          refine ⟨prevEr, Rer, hmer, fun m4 hm4 => ?_⟩
          have hm4i := hupd 1#32 m4 hm4
          refine msInferIsDefEq hs hcut hk hm4i haTypeE (rcReachMs_self_add1 R_env _ H3 aType)
            hdType hRdType
            (fun ec H4 m5 hst4 hm5 => by
              obtain ⟨curEr, Rer2, hmer2, hupd2⟩ := hs.inv.inv_eager hm5
              refine ⟨curEr, Rer2, hmer2, fun m6 hm6 =>
                hDec3Err ec H4 m6 (msStep_trans_inv hs.inv hm hst03
                  (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst4))))
                  (hupd2 prevEr m6 hm6)⟩)
            fun eq H4 m5 hst4 hm5 => by
              obtain ⟨curEr, Rer2, hmer2, hupd2⟩ := hs.inv.inv_eager hm5
              exact ⟨curEr, Rer2, hmer2, fun m6 hm6 => hAfterEq eq H4 m6 hst4 (hupd2 prevEr m6 hm6)⟩
        · rw [ite_eq_right her]
          exact msInferIsDefEq hs hcut hk hm3 haTypeE (rcReachMs_self_add1 R_env _ H3 aType)
            hdType hRdType
            (fun ec H4 m4 hst4 hm4 => hDec3Err ec H4 m4 (msStep_trans_inv hs.inv hm hst03
              (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst4)))) hm4)
            fun eq H4 m4 hst4 hm4 => hAfterEq eq H4 m4 hst4 hm4
  · rw [ite_eq_right (by decide)]
    refine msCollectAppArgs hs hm he hRe
      (fun m1 hm1 => by
        rw [ite_eq_left rfl]
        exact msFail hs.inv hm1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H1 m2 hext1 hm2 => by
          have hm2b : invMs H1 R (bufA A 0#64 0) (bufF 0#64 0 [] F) d k m2 := by
            simpa [bufA, bufF] using hm2
          ecallC hs.vl.u64VecFree_ok (bufTok_zero A) hm2b fun m3 hm3 =>
            hQ false 0#64 ec H1 m3 (msStep_of_heapExt hext1) (by simpa using hm3)
              fun h => by cases h)
      fun data nargs fRaw hdE capB ptrs m1 hf0 hlen hnLe hd0 htok hhd hRhd hptrs hm1 => ?_
    rw [ite_eq_right hf0]
    refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemI
      (hcut.inferTypeCore_ok hk hm1 hhd hRhd fun okF fType errF H2 m2 hst2 hm2 hft => ?_)
    cases okF
    · simp only [Bool.false_eq_true, ↓reduceIte] at hm2 ⊢
      ecallC hs.vl.u64VecFree_ok (bufTok_of_imp htok) hm2 fun m3 hm3 =>
        hQ false 0#64 errF H2 m3 hst2 (by simpa using hm3) fun h => by cases h
    · simp only [↓reduceIte, Bool.true_eq_false] at hm2 ⊢
      obtain ⟨_, _, _, ftE, hftE⟩ := hft rfl
      refine ⟨nargs.toNat + 1, msInferAppLoop_ok hs hcut hprev hk hlen hnLe
        (fun h => (hd0 h).2.2) (bufTok_of_imp htok) nargs.toNat
        (by omega) (Nat.le_refl _) (Nat.zero_le _) hm2 (liveExprIn_msStep hst2 hRe he)
        (rcReach_step_inv hs.inv hm1 hst2 hRe) hftE
        (fun p hp => let ⟨aE, haE, hRp⟩ := hptrs p hp
          ⟨aE, liveExprIn_msStep hst2 hRp haE, rcReach_step_inv hs.inv hm1 hst2 hRp⟩)
        fun ok r err H' m' hst' hm' hres' =>
          hQ ok r err H' m' (msStep_trans_inv hs.inv hm1 hst2 hst') hm' hres'⟩

/-! ## 6. `lean__tc_infer_proj` (Rank 4) -/

private theorem msInferProjFieldsLoop_ok {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H0 R A F d k e sname pe snN idxN peE idx cleanR} (hk : k ≤ fl)
    (hCh0 : ∀ {Ha Hb}, MsStep R_env R H0 Ha → MsStep R_env R Ha Hb → MsStep R_env R H0 Hb)
    (hCleanR : ∀ r ok res err H1 m1, MsStep R_env R H0 H1 →
      invMs H1 (if ok = true then rcAdd1 (rcAdd1 R r) res else rcAdd1 R r) A F d k m1 →
      (ok = true → ∃ rE, LiveExprIn H1 res rE) → cleanR r (ok, res, err, ()) m1) :
    ∀ (steps : Nat) {H i r rE m}, idx.toNat - i.toNat ≤ steps → i.toNat ≤ idx.toNat →
      MsStep R_env R H0 H → invMs H (rcAdd1 R r) A F d k m → LiveExprIn H r rE →
      LiveExprIn H e (.proj snN idxN peE) → RcReachMs R_env R H e →
      LiveNameIn H sname snN → RcReachMs R_env R H sname →
      LiveExprIn H pe peE → RcReachMs R_env R H pe →
      leanTcInferProjFieldsLoop (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1))
        rt tc e sname pe idx cleanR (steps + 1) i r m := by
  intro steps; induction steps with
  | zero =>
    intro H i r rE m hrem hle hst0 hm hr he hRe hsn hRsn hpe hRpe
    dsimp only [leanTcInferProjFieldsLoop]
    have hult : i.ult idx = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not]; omega
    rw [ite_eq_right (by rw [hult]; decide)]
    refine msInferWhnf hs hcut hprev hk hm hr (rcReachMs_self_add1 R_env R H r)
      (fun ec H1 m1 hst1 hm1 =>
        hCleanR r false 0#64 ec H1 m1 (hCh0 hst0 (msStep_weaken_add1 hst1))
          (by simpa using hm1) fun h => by cases h)
      fun wr wrE H1 m1 hst1 hm1 hwr => ?_
    have hm1c := hs.inv.inv_R_eq (rcAdd1_comm_c R r wr) hm1
    ecallC hs.inv.dec_ok hm1c fun _ H2 m2 hst2 hm2 => ?_
    have hst02 := msStep_trans_le hs.inv (rc_le_add1 R r) hm
      (msStep_weaken_add1 hst1) (msStep_weaken_add1 hst2)
    have hwr2 := liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env R H1 wr) hwr
    ecallC hs.inv.tag_expr_ok hm2 hwr2 fun wt _ _ _ _ _ _ _ h7 _ _ _ _ _ => ?_; dsimp only
    by_cases hwt7 : wt ≠ 7#32
    · rw [ite_eq_left hwt7]
      have he2 := liveExprIn_msStep hst02 hRe he
      have hsn2 := liveNameIn_msStep hst02 hRsn hsn
      exact msFail hs.inv hm2 (liveExprIn_liveObjAtH he2) (Or.inl rfl) (liveObj_of_name_c hsn2)
        fun ec H3 m3 hext3 hm3 =>
          hCleanR wr false 0#64 ec H3 m3 (hCh0 (hCh0 hst0 hst02) (msStep_of_heapExt hext3))
            (by simpa using hm3) fun h => by cases h
    · rw [ite_eq_right hwt7]; obtain ⟨nm, domE, bE, bi, rfl⟩ := h7 (Decidable.of_not_not hwt7)
      refine cgetPi1 hs.inv hm2 hwr2 (rcReachMs_self_add1 R_env R H2 wr) fun dom _ hdom => ?_
      ecallC hs.inv.inc_ok hm2 (liveExprIn_liveObjAtH hdom) fun H3 m3 hext3 hm3 =>
        hCleanR wr true dom 0#32 H3 m3 (hCh0 (hCh0 hst0 hst02) (msStep_of_heapExt hext3))
          (by simpa using hm3) fun _ => ⟨domE, liveExprIn_mono hext3.1 hdom⟩
  | succ steps ih =>
    intro H i r rE m hrem hle hst0 hm hr he hRe hsn hRsn hpe hRpe
    dsimp only [leanTcInferProjFieldsLoop]
    by_cases hult : i.ult idx = true
    · rw [ite_eq_left hult]
      have hilt : i.toNat < idx.toNat := by
        simp only [BitVec.ult, decide_eq_true_eq] at hult; exact hult
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by have := idx.isLt; omega)]
      refine msInferWhnf hs hcut hprev hk hm hr (rcReachMs_self_add1 R_env R H r)
        (fun ec H1 m1 hst1 hm1 =>
          hCleanR r false 0#64 ec H1 m1 (hCh0 hst0 (msStep_weaken_add1 hst1))
            (by simpa using hm1) fun h => by cases h)
        fun wr wrE H1 m1 hst1 hm1 hwr => ?_
      have hm1c := hs.inv.inv_R_eq (rcAdd1_comm_c R r wr) hm1
      ecallC hs.inv.dec_ok hm1c fun _ H2 m2 hst2 hm2 => ?_
      have hst02 := msStep_trans_le hs.inv (rc_le_add1 R r) hm
        (msStep_weaken_add1 hst1) (msStep_weaken_add1 hst2)
      have hstA2 := hCh0 hst0 hst02
      have hwr2 := liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env R H1 wr) hwr
      have he2 := liveExprIn_msStep hst02 hRe he
      have hRe2 := rcReach_step_le hs.inv (rc_le_add1 R r) hm hst02 hRe
      have hsn2 := liveNameIn_msStep hst02 hRsn hsn
      have hRsn2 := rcReach_step_le hs.inv (rc_le_add1 R r) hm hst02 hRsn
      have hpe2 := liveExprIn_msStep hst02 hRpe hpe
      have hRpe2 := rcReach_step_le hs.inv (rc_le_add1 R r) hm hst02 hRpe
      ecallC hs.inv.tag_expr_ok hm2 hwr2 fun wt _ _ _ _ _ _ _ h7 _ _ _ _ _ => ?_; dsimp only
      by_cases hwt7 : wt ≠ 7#32
      · rw [ite_eq_left hwt7]
        exact msFail hs.inv hm2 (liveExprIn_liveObjAtH he2) (Or.inl rfl) (liveObj_of_name_c hsn2)
          fun ec H3 m3 hext3 hm3 =>
            hCleanR wr false 0#64 ec H3 m3 (hCh0 hstA2 (msStep_of_heapExt hext3))
              (by simpa using hm3) fun h => by cases h
      · rw [ite_eq_right hwt7]; obtain ⟨nm, domE, bE, bi, rfl⟩ := h7 (Decidable.of_not_not hwt7)
        refine cgetPi2 hs.inv hm2 hwr2 (rcReachMs_self_add1 R_env R H2 wr)
          fun body hRbody hbody => ?_
        ecallC hs.expr.hasLooseBvars_ok hm2 hbody fun hlb m3 hm3 => ?_; dsimp only
        by_cases hlb0 : hlb ≠ 0#32
        · rw [ite_eq_left hlb0]
          ecallC hs.inv.inc_ok hm3 (liveObj_of_name_c hsn2) fun H3 m4 hext3 hm4 => ?_
          ecallC hs.inv.box_ok hm4 fun biV hbiN hbiSc => ?_; dsimp only
          have hm4b := hs.inv.inv_rcAdd1_scalar hbiSc hm4
          ecallC hs.inv.inc_ok hm4b (liveExprIn_liveObjAtH (liveExprIn_mono hext3.1 hpe2))
            fun H4 m5 hext4 hm5 => ?_
          ecallC hs.expr.exprMkProj_ok hm5 (liveNameIn_mono (hext3.trans hext4).1 hsn2)
            (liveNatIn_mono hext4.1 hbiN) (liveExprIn_mono (hext3.trans hext4).1 hpe2)
            fun prRaw H5 m6 hst5 hm6 hpr => ?_
          have hst25 : MsStep R_env (rcAdd1 R wr) H2 H5 :=
            msStep_trans_inv hs.inv hm3 (msStep_of_heapExt (hext3.trans hext4)) hst5
          refine msAdoptExpr hs.inv hm6
            (fun ec H6 m7 hext6 hm7 =>
              hCleanR wr false 0#64 ec H6 m7
                (hCh0 (hCh0 hstA2 (msStep_weaken_add1 hst25)) (msStep_of_heapExt hext6))
                (by simpa using hm7) fun h => by cases h)
            fun hpr0 hm6' => ?_
          obtain ⟨prE, hprE⟩ := hpr hpr0
          have hbody5 :=
            liveExprIn_msStep hst25 (hRbody _ (rcReachMs_self_add1 R_env R H2 wr)) hbody
          have hRbody5 := rcReachMs_add1 (x := prRaw)
            (rcReach_step_inv hs.inv hm3 hst25 (hRbody _ (rcReachMs_self_add1 R_env R H2 wr)))
          ecallC hs.expr.inst1_ok hm6' hbody5 hRbody5 hprE (rcReachMs_self_add1 R_env _ H5 prRaw)
            fun nxtRaw H6 m7 hst6 hm7 hnxt => ?_
          refine msAdoptExpr hs.inv hm7
            (fun ec H7 m8 hext7 hm8 => by
              ecallC hs.inv.dec_ok hm8 fun _ H8 m9 hst8 hm9 =>
                hCleanR wr false 0#64 ec H8 m9
                  (hCh0 (hCh0 (hCh0 (hCh0 hstA2 (msStep_weaken_add1 hst25))
                    (msStep_weaken_add1 (msStep_weaken_add1 hst6)))
                    (msStep_of_heapExt hext7)) (msStep_weaken_add1 hst8))
                  (by simpa using hm9) fun h => by cases h)
            fun hnxt0 hm7' => ?_
          obtain ⟨nxtE, hnxtE, _⟩ := hnxt hnxt0
          have hm7a := hs.inv.inv_R_eq (rcAdd1_rot3_c R wr prRaw nxtRaw) hm7'
          ecallC hs.inv.dec_ok hm7a fun _ H7 m8 hst7 hm8 => by
            ecallC hs.inv.dec_ok hm8 fun _ H8 m9 hst8 hm9 => ?_
            have hst28 : MsStep R_env R H2 H8 :=
              msStep_trans_le hs.inv (rc_le_add1 R wr) hm3
                (msStep_trans_le hs.inv (rc_le_add1 R wr) hm3
                  (msStep_trans_le hs.inv (rc_le_add1 R wr) hm3 (msStep_weaken_add1 hst25)
                    (msStep_weaken_add1 (msStep_weaken_add1 hst6)))
                  (msStep_weaken_add1 (msStep_weaken_add1 hst7)))
                (msStep_weaken_add1 hst8)
            have hnxt7 := liveExprIn_msStep hst7
              (rcReachMs_add1 (rcReachMs_self_add1 R_env R H6 nxtRaw)) hnxtE
            have hnxt8 := liveExprIn_msStep hst8 (rcReachMs_self_add1 R_env R H7 nxtRaw) hnxt7
            exact ih (by omega) (by omega) (hCh0 hstA2 hst28) hm9 hnxt8
              (liveExprIn_msStep hst28 hRe2 he2)
              (rcReach_step_le hs.inv (rc_le_add1 R wr) hm3 hst28 hRe2)
              (liveNameIn_msStep hst28 hRsn2 hsn2)
              (rcReach_step_le hs.inv (rc_le_add1 R wr) hm3 hst28 hRsn2)
              (liveExprIn_msStep hst28 hRpe2 hpe2)
              (rcReach_step_le hs.inv (rc_le_add1 R wr) hm3 hst28 hRpe2)
        · rw [ite_eq_right hlb0]
          ecallC hs.inv.inc_ok hm3 (liveExprIn_liveObjAtH hbody) fun H3 m4 hext3 hm4 => ?_
          have hm4c := hs.inv.inv_R_eq (rcAdd1_comm_c R wr body) hm4
          ecallC hs.inv.dec_ok hm4c fun _ H4 m5 hst4 hm5 => ?_
          have hst24 := msStep_trans_le hs.inv (rc_le_add1 R wr) hm3
            (msStep_of_heapExt hext3) (msStep_weaken_add1 hst4)
          exact ih (by omega) (by omega) (hCh0 hstA2 hst24) hm5
            (liveExprIn_msStep hst4 (rcReachMs_self_add1 R_env R H3 body)
              (liveExprIn_mono hext3.1 hbody))
            (liveExprIn_msStep hst24 hRe2 he2)
            (rcReach_step_le hs.inv (rc_le_add1 R wr) hm3 hst24 hRe2)
            (liveNameIn_msStep hst24 hRsn2 hsn2)
            (rcReach_step_le hs.inv (rc_le_add1 R wr) hm3 hst24 hRsn2)
            (liveExprIn_msStep hst24 hRpe2 hpe2)
            (rcReach_step_le hs.inv (rc_le_add1 R wr) hm3 hst24 hRpe2)
    · rw [ite_eq_right hult]
      refine msInferWhnf hs hcut hprev hk hm hr (rcReachMs_self_add1 R_env R H r)
        (fun ec H1 m1 hst1 hm1 =>
          hCleanR r false 0#64 ec H1 m1 (hCh0 hst0 (msStep_weaken_add1 hst1))
            (by simpa using hm1) fun h => by cases h)
        fun wr wrE H1 m1 hst1 hm1 hwr => ?_
      have hm1c := hs.inv.inv_R_eq (rcAdd1_comm_c R r wr) hm1
      ecallC hs.inv.dec_ok hm1c fun _ H2 m2 hst2 hm2 => ?_
      have hst02 := msStep_trans_le hs.inv (rc_le_add1 R r) hm
        (msStep_weaken_add1 hst1) (msStep_weaken_add1 hst2)
      have hwr2 := liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env R H1 wr) hwr
      ecallC hs.inv.tag_expr_ok hm2 hwr2 fun wt _ _ _ _ _ _ _ h7 _ _ _ _ _ => ?_; dsimp only
      by_cases hwt7 : wt ≠ 7#32
      · rw [ite_eq_left hwt7]
        have he2 := liveExprIn_msStep hst02 hRe he
        have hsn2 := liveNameIn_msStep hst02 hRsn hsn
        exact msFail hs.inv hm2 (liveExprIn_liveObjAtH he2) (Or.inl rfl) (liveObj_of_name_c hsn2)
          fun ec H3 m3 hext3 hm3 =>
            hCleanR wr false 0#64 ec H3 m3 (hCh0 (hCh0 hst0 hst02) (msStep_of_heapExt hext3))
              (by simpa using hm3) fun h => by cases h
      · rw [ite_eq_right hwt7]; obtain ⟨nm, domE, bE, bi, rfl⟩ := h7 (Decidable.of_not_not hwt7)
        refine cgetPi1 hs.inv hm2 hwr2 (rcReachMs_self_add1 R_env R H2 wr) fun dom _ hdom => ?_
        ecallC hs.inv.inc_ok hm2 (liveExprIn_liveObjAtH hdom) fun H3 m3 hext3 hm3 =>
          hCleanR wr true dom 0#32 H3 m3 (hCh0 (hCh0 hst0 hst02) (msStep_of_heapExt hext3))
            (by simpa using hm3) fun _ => ⟨domE, liveExprIn_mono hext3.1 hdom⟩

private theorem msInferProjParamsLoop_ok {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H0 R A F d k e sname pe snN idxN peE data capB ptrs nparams idx cleanR} (hk : k ≤ fl)
    (hlen : ptrs.length = nparams.toNat) (hnLe : nparams.toNat ≤ 0x01000000)
    (hd0 : data = 0#64 → nparams = 0#64)
    (hCh0 : ∀ {Ha Hb}, MsStep R_env R H0 Ha → MsStep R_env R Ha Hb → MsStep R_env R H0 Hb)
    (hCleanR : ∀ r ok res err H1 m1, MsStep R_env R H0 H1 →
      invMs H1 (if ok = true then rcAdd1 (rcAdd1 R r) res else rcAdd1 R r)
        (bufA A data capB) (bufF data capB ptrs F) d k m1 →
      (ok = true → ∃ rE, LiveExprIn H1 res rE) → cleanR r (ok, res, err, ()) m1) :
    ∀ (steps : Nat) {H i r rE m}, nparams.toNat - i.toNat ≤ steps → i.toNat ≤ nparams.toNat →
      MsStep R_env R H0 H →
      invMs H (rcAdd1 R r) (bufA A data capB) (bufF data capB ptrs F) d k m → LiveExprIn H r rE →
      LiveExprIn H e (.proj snN idxN peE) → RcReachMs R_env R H e →
      LiveNameIn H sname snN → RcReachMs R_env R H sname →
      LiveExprIn H pe peE → RcReachMs R_env R H pe →
      (∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env R H p) →
      leanTcInferProjParamsLoop (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1))
        rt tc e sname pe data nparams idx cleanR (steps + 1) i r m := by
  intro steps; induction steps with
  | zero =>
    intro H i r rE m hrem hle hst0 hm hr he hRe hsn hRsn hpe hRpe _
    dsimp only [leanTcInferProjParamsLoop]
    have hult : i.ult nparams = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not]; omega
    rw [ite_eq_right (by rw [hult]; decide)]
    exact ⟨idx.toNat + 1, msInferProjFieldsLoop_ok hs hcut hprev hk hCh0 hCleanR idx.toNat
      (by omega) (Nat.zero_le _) hst0 hm hr he hRe hsn hRsn hpe hRpe⟩
  | succ steps ih =>
    intro H i r rE m hrem hle hst0 hm hr he hRe hsn hRsn hpe hRpe hptrs
    dsimp only [leanTcInferProjParamsLoop]
    by_cases hult : i.ult nparams = true
    · rw [ite_eq_left hult]
      have hilt : i.toNat < nparams.toNat := by
        simp only [BitVec.ult, decide_eq_true_eq] at hult; exact hult
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hdNe : data ≠ 0#64 := fun hz => by have := hd0 hz; rw [this] at hilt; simp at hilt
      refine msInferWhnf hs hcut hprev hk hm hr (rcReachMs_self_add1 R_env R H r)
        (fun ec H1 m1 hst1 hm1 =>
          hCleanR r false 0#64 ec H1 m1 (hCh0 hst0 (msStep_weaken_add1 hst1))
            (by simpa using hm1) fun h => by cases h)
        fun wr wrE H1 m1 hst1 hm1 hwr => ?_
      have hm1c := hs.inv.inv_R_eq (rcAdd1_comm_c R r wr) hm1
      ecallC hs.inv.dec_ok hm1c fun _ H2 m2 hst2 hm2 => ?_
      have hst02 := msStep_trans_le hs.inv (rc_le_add1 R r) hm
        (msStep_weaken_add1 hst1) (msStep_weaken_add1 hst2)
      have hstA2 := hCh0 hst0 hst02
      have hwr2 := liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env R H1 wr) hwr
      have he2 := liveExprIn_msStep hst02 hRe he
      have hRe2 := rcReach_step_le hs.inv (rc_le_add1 R r) hm hst02 hRe
      have hsn2 := liveNameIn_msStep hst02 hRsn hsn
      have hRsn2 := rcReach_step_le hs.inv (rc_le_add1 R r) hm hst02 hRsn
      have hpe2 := liveExprIn_msStep hst02 hRpe hpe
      have hRpe2 := rcReach_step_le hs.inv (rc_le_add1 R r) hm hst02 hRpe
      have hptrs2 : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H2 p aE ∧ RcReachMs R_env R H2 p := fun p hp =>
        let ⟨aE, haE, hRp⟩ := hptrs p hp
        ⟨aE, liveExprIn_msStep hst02 hRp haE, rcReach_step_le hs.inv (rc_le_add1 R r) hm hst02 hRp⟩
      ecallC hs.inv.tag_expr_ok hm2 hwr2 fun wt _ _ _ _ _ _ _ h7 _ _ _ _ _ => ?_; dsimp only
      by_cases hwt7 : wt ≠ 7#32
      · rw [ite_eq_left hwt7]
        exact msFail hs.inv hm2 (liveExprIn_liveObjAtH he2) (Or.inl rfl) (liveObj_of_name_c hsn2)
          fun ec H3 m3 hext3 hm3 =>
            hCleanR wr false 0#64 ec H3 m3 (hCh0 hstA2 (msStep_of_heapExt hext3))
              (by simpa using hm3) fun h => by cases h
      · rw [ite_eq_right hwt7]; obtain ⟨nm, domE, bE, bi, rfl⟩ := h7 (Decidable.of_not_not hwt7)
        refine cgetPi2 hs.inv hm2 hwr2 (rcReachMs_self_add1 R_env R H2 wr)
          fun body hRbody hbody => ?_
        have hiLtP : i.toNat < ptrs.length := by omega
        have hOff : data + i * 8#64 = data + BitVec.ofNat 64 (i.toNat * 8) := by
          rw [show i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]]
        obtain ⟨Ra, hma⟩ := hs.inv.inv_bufF_rd64 hm2 hdNe i.toNat hiLtP
        rw [← hOff] at hma
        refine ⟨ptrs[i.toNat], Ra, hma, ?_⟩
        obtain ⟨aiE, haiE, hRai⟩ := hptrs2 _ (List.getElem_mem hiLtP)
        ecallC hs.expr.inst1_ok hm2 hbody (hRbody _ (rcReachMs_self_add1 R_env R H2 wr))
          haiE (rcReachMs_add1 hRai) fun nxtRaw H3 m3 hst3 hm3 hnxt => ?_
        refine msAdoptExpr hs.inv hm3
          (fun ec H4 m4 hext4 hm4 =>
            hCleanR wr false 0#64 ec H4 m4
              (hCh0 (hCh0 hstA2 (msStep_weaken_add1 hst3)) (msStep_of_heapExt hext4))
              (by simpa using hm4) fun h => by cases h)
          fun hnxt0 hm3' => ?_
        obtain ⟨nxtE, hnxtE, _⟩ := hnxt hnxt0
        have hm3c := hs.inv.inv_R_eq (rcAdd1_comm_c R wr nxtRaw) hm3'
        ecallC hs.inv.dec_ok hm3c fun _ H4 m4 hst4 hm4 => ?_
        have hst24 := msStep_trans_le hs.inv (rc_le_add1 R wr) hm2
          (msStep_weaken_add1 hst3) (msStep_weaken_add1 hst4)
        exact ih (by omega) (by omega) (hCh0 hstA2 hst24) hm4
          (liveExprIn_msStep hst4 (rcReachMs_self_add1 R_env R H3 nxtRaw) hnxtE)
          (liveExprIn_msStep hst24 hRe2 he2)
          (rcReach_step_le hs.inv (rc_le_add1 R wr) hm2 hst24 hRe2)
          (liveNameIn_msStep hst24 hRsn2 hsn2)
          (rcReach_step_le hs.inv (rc_le_add1 R wr) hm2 hst24 hRsn2)
          (liveExprIn_msStep hst24 hRpe2 hpe2)
          (rcReach_step_le hs.inv (rc_le_add1 R wr) hm2 hst24 hRpe2)
          fun p hp => let ⟨aE, haE, hRp⟩ := hptrs2 p hp
            ⟨aE, liveExprIn_msStep hst24 hRp haE,
              rcReach_step_le hs.inv (rc_le_add1 R wr) hm2 hst24 hRp⟩
    · rw [ite_eq_right hult]
      exact ⟨idx.toNat + 1, msInferProjFieldsLoop_ok hs hcut hprev hk hCh0 hCleanR idx.toNat
        (by omega) (Nat.zero_le _) hst0 hm hr he hRe hsn hRsn hpe hRpe⟩

theorem msRank4_inferProj {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k e snN idxN peE io m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e (.proj snN idxN peE))
    (hRe : RcReachMs R_env R H e)
    (hQ : ∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_infer_proj" t3b tExpE
      (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer_proj ∈ lkTcInferRemFns := by dsimp only [lkTcInferRemFns]; mlistC
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_inferRem_intro (fn := lean__tc_infer_proj) hmem ?_
  dsimp only [lkTcInferRemStepEnv, leanTcInferProjSpec]
  obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv.inv_ptrs hm
  refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
  refine cgetProj0 hs.inv hm he hRe fun sname hRsn hsn => ?_
  refine cgetProj1 hs.inv hm he hRe fun idxNat hRidx hidxNat => ?_
  refine cgetProj2 hs.inv hm he hRe fun pe hRpe hpe => ?_
  have hmemI : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemI
    (hcut.inferTypeCore_ok hk hm hpe hRpe fun ok0 ty0 err0 H1 m1 hst1 hm1 hty0 => ?_)
  cases ok0
  · simp only [Bool.false_eq_true, ↓reduceIte] at hm1 ⊢
    exact hQ false 0#64 err0 H1 m1 hst1 (by simpa using hm1) fun h => by cases h
  · simp only [↓reduceIte, Bool.true_eq_false] at hm1 ⊢
    obtain ⟨_, _, _, ty0E, hty0E⟩ := hty0 rfl
    refine msInferWhnf hs hcut hprev hk hm1 hty0E (rcReachMs_self_add1 R_env R H1 ty0)
      (fun ec H2 m2 hst2 hm2 => by
        ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 =>
          hQ false 0#64 ec H3 m3 (msStep_trans_inv hs.inv hm
            (msStep_trans_inv hs.inv hm hst1 (msStep_weaken_add1 hst2)) hst3)
            (by simpa using hm3) fun h => by cases h)
      fun type typeE H2 m2 hst2 hm2 htype => ?_
    have hst02 := msStep_trans_inv hs.inv hm hst1 (msStep_weaken_add1 hst2)
    have he2 := liveExprIn_msStep hst02 hRe he
    have hRe2 := rcReach_step_inv hs.inv hm hst02 hRe
    have hsn2 := liveNameIn_msStep hst02 hRsn hsn
    have hRsn2 := rcReach_step_inv hs.inv hm hst02 hRsn
    have hpe2 := liveExprIn_msStep hst02 hRpe hpe
    have hRpe2 := rcReach_step_inv hs.inv hm hst02 hRpe
    have hidx2 : LiveNatIn H2 idxNat idxN := liveNatIn_msStep hst02 hRidx hidxNat
    ecallC hs.expr.toProjIdx_ok hm2 hidx2 fun idx => ?_; dsimp only
    by_cases hbad : idx = 0xFFFFFFFFFFFFFFFF#64
    · rw [ite_eq_left hbad]
      exact msFail hs.inv hm2 (liveExprIn_liveObjAtH he2) (Or.inl rfl) (liveObj_of_name_c hsn2)
        fun ec H3 m3 hext3 hm3 => by
          ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 => by
            ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 =>
              hQ false 0#64 ec H5 m5 (msStep_trans_inv hs.inv hm
                (msStep_trans_inv hs.inv hm (msStep_ext_inv hs.inv hm hst02 hext3)
                  (msStep_weaken_add1 hst4)) hst5) (by simpa using hm5) fun h => by cases h
    · rw [ite_eq_right hbad]
      refine msCollectAppArgs hs hm2 htype (rcReachMs_self_add1 R_env _ H2 type)
        (fun m3 hm3 => by
          dsimp only [leanTcInferProjAfterArgs]; rw [ite_eq_left rfl]
          exact msFail hs.inv hm3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
            fun ec H3 m4 hext3 hm4 => by
            have hm4b : invMs H3 (rcAdd1 (rcAdd1 R ty0) type) (bufA A 0#64 0) (bufF 0#64 0 [] F)
                d k m4 := by simpa [bufA, bufF] using hm4
            ecallC hs.vl.u64VecFree_ok (bufTok_zero A) hm4b fun m5 hm5 => by
              ecallC hs.inv.dec_ok hm5 fun _ H4 m6 hst4 hm6 => by
                ecallC hs.inv.dec_ok hm6 fun _ H5 m7 hst5 hm7 =>
                  hQ false 0#64 ec H5 m7 (msStep_trans_inv hs.inv hm
                    (msStep_trans_inv hs.inv hm (msStep_ext_inv hs.inv hm hst02 hext3)
                      (msStep_weaken_add1 hst4)) hst5) (by simpa using hm7) fun h => by cases h)
        fun data sz ind indE capB ptrs m3 hind0 hlen hszLe hd0 htok hind hRind hptrs hm3 => ?_
      dsimp only [leanTcInferProjAfterArgs]; rw [ite_eq_right hind0]
      let R2 := rcAdd1 (rcAdd1 R ty0) type
      have hClean : ∀ ok res err H3 m4, MsStep R_env R2 H2 H3 →
          invMs H3 (if ok = true then rcAdd1 R2 res else R2)
            (bufA A data capB) (bufF data capB ptrs F) d k m4 →
          (ok = true → ∃ rE, LiveExprIn H3 res rE) →
          cCall0 (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1))
            "lk_tc_u64_vec_free" t2 (rt, data, ())
            (cDec (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt type
              (cDec (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt ty0
                (fun m'' => Q (ok, res, err, ()) m''))) m4 := by
        intro ok res err H3 m4 hst23 hm4 hres
        have hst03 :=
          msStep_trans_inv hs.inv hm hst02 (msStep_weaken_add1 (msStep_weaken_add1 hst23))
        ecallC hs.vl.u64VecFree_ok (bufTok_of_imp htok) hm4 fun m5 hm5 => ?_
        cases ok
        · simp only [Bool.false_eq_true, ↓reduceIte] at hm5 ⊢
          ecallC hs.inv.dec_ok hm5 fun _ H4 m6 hst4 hm6 => by
            ecallC hs.inv.dec_ok hm6 fun _ H5 m7 hst5 hm7 =>
              hQ false res err H5 m7 (msStep_trans_inv hs.inv hm
                (msStep_trans_inv hs.inv hm hst03 (msStep_weaken_add1 hst4)) hst5)
                (by simpa using hm7) fun h => by cases h
        · simp only [↓reduceIte] at hm5 ⊢
          obtain ⟨rE, hrE⟩ := hres rfl
          have hm5a := hs.inv.inv_R_eq (rcAdd1_comm_c (rcAdd1 R ty0) type res) hm5
          ecallC hs.inv.dec_ok hm5a fun _ H4 m6 hst4 hm6 => by
            have hm6a := hs.inv.inv_R_eq (rcAdd1_comm_c R ty0 res) hm6
            ecallC hs.inv.dec_ok hm6a fun _ H5 m7 hst5 hm7 =>
              have hres4 := liveExprIn_msStep hst4 (rcReachMs_self_add1 R_env _ H3 res) hrE
              have hres5 := liveExprIn_msStep hst5 (rcReachMs_self_add1 R_env R H4 res) hres4
              hQ true res err H5 m7 (msStep_trans_inv hs.inv hm
                (msStep_trans_inv hs.inv hm hst03 (msStep_weaken_add1 (msStep_weaken_add1 hst4)))
                (msStep_weaken_add1 hst5)) (by simpa using hm7) fun _ => ⟨rE, hres5⟩
      have hInvProj : ∀ m4, invMs H2 R2 (bufA A data capB) (bufF data capB ptrs F) d k m4 →
          mTcFail (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) tc 11#32 e 0#64 sname
            (fun ec => cCall0 (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) "lk_tc_u64_vec_free" t2
              (rt, data, ()) (cDec (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt type
                (cDec (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt ty0
                  (fun m'' => Q (false, 0#64, ec, ()) m'')))) m4 := fun m4 hm4 =>
        msFail hs.inv hm4 (liveExprIn_liveObjAtH he2) (Or.inl rfl) (liveObj_of_name_c hsn2)
          fun ec H3 m5 hext3 hm5 =>
            hClean false 0#64 ec H3 m5 (msStep_of_heapExt hext3) (by simpa using hm5)
              fun h => by cases h
      ecallC hs.inv.tag_expr_ok hm3 hind fun it _ _ _ _ h4 _ _ _ _ _ _ _ _ => ?_; dsimp only
      by_cases hit4 : it ≠ 4#32
      · rw [ite_eq_left hit4]; exact hInvProj m3 hm3
      · rw [ite_eq_right hit4]; obtain ⟨indN, indUs, rfl⟩ := h4 (Decidable.of_not_not hit4)
        refine cgetConst0 hs.inv hm3 hind hRind fun indNm _ hindN => ?_
        refine msInferNameEq hs hm3 hindN hsn2 fun eqN => ?_
        cases eqN
        · simp only [↓reduceIte]; exact hInvProj m3 hm3
        · simp only [Bool.true_eq_false, ↓reduceIte]
          refine msInferFindCinfo hs hm3 hindN fun iInfo hiInfo => ?_
          by_cases hii0 : iInfo = 0#64
          · rw [ite_eq_left hii0]
            exact msFail hs.inv hm3 (liveExprIn_liveObjAtH he2) (Or.inl rfl)
              (liveObj_of_name_c hindN) fun ec H3 m4 hext3 hm4 =>
                hClean false 0#64 ec H3 m4 (msStep_of_heapExt hext3) (by simpa using hm4)
                  fun h => by cases h
          · rw [ite_eq_right hii0]; obtain ⟨iCi, hiCi, hRiCi⟩ := hiInfo hii0
            ecallC hs.env.cinfoIsInduct_ok hm3 hiCi fun isi hisi => ?_; dsimp only
            by_cases hisi0 : isi = 0#32
            · rw [ite_eq_left hisi0]; exact hInvProj m3 hm3
            · rw [ite_eq_right hisi0]; obtain ⟨iv, rfl⟩ := hisi hisi0
              ecallC hs.env.cinfoVal_ok hm3 hiCi hRiCi fun iVal hRiVal _ hiv _ _ => ?_; dsimp only
              have hivL := hiv iv rfl
              ecallC hs.env.inductValHasProj_ok hm3 hivL fun hp => ?_; dsimp only
              by_cases hhp0 : hp = 0#32
              · rw [ite_eq_left hhp0]; exact hInvProj m3 hm3
              · rw [ite_eq_right hhp0]
                ecallC hs.env.inductValNparams_ok hm3 hivL hRiVal fun npRaw _ _ => ?_; dsimp only
                by_cases hnp0 : (npRaw &&& 1#64) = 0#64
                · rw [ite_eq_left hnp0]; exact hInvProj m3 hm3
                · rw [ite_eq_right hnp0]
                  by_cases hsz : sz ≠ npRaw >>> 1#64
                  · rw [ite_eq_left hsz]; exact hInvProj m3 hm3
                  · rw [ite_eq_right hsz]
                    have hszEq : sz = npRaw >>> 1#64 := Decidable.of_not_not hsz
                    ecallC hs.env.inductValCtors_ok hm3 hivL hRiVal fun ctors hctors hRctors => ?_
                    dsimp only
                    by_cases hct0 : ctors = 0#64 ∨ (ctors &&& 1#64) ≠ 0#64
                    · rw [ite_eq_left hct0]; exact hInvProj m3 hm3
                    · rw [ite_eq_right hct0]
                      have hctNs : (ctors &&& 1#64) = 0#64 :=
                        Decidable.of_not_not fun h => hct0 (Or.inr h)
                      obtain ⟨ctorN, restC, hctCons⟩ := liveLps_cons_of_nonScalar hctors hctNs
                      rw [hctCons] at hctors
                      ecallC hs.env.listHead_lps_ok hm3 hctors hRctors fun ctorNm hctorNm _ => ?_
                      refine msInferFindCinfo hs hm3 hctorNm fun cInfo hcInfo => ?_
                      by_cases hci0 : cInfo = 0#64
                      · rw [ite_eq_left hci0]
                        exact msFail hs.inv hm3 (liveExprIn_liveObjAtH he2) (Or.inl rfl)
                          (liveObj_of_name_c hctorNm) fun ec H3 m4 hext3 hm4 =>
                            hClean false 0#64 ec H3 m4 (msStep_of_heapExt hext3)
                              (by simpa using hm4) fun h => by cases h
                      · rw [ite_eq_right hci0]; obtain ⟨cCi, hcCi, hRcCi⟩ := hcInfo hci0
                        ecallC hs.env.cinfoLparams_ok hm3 hcCi hRcCi fun clp hclp _ => ?_
                        ecallC hs.env.listLength_lps_ok hm3 hclp fun nclp => ?_
                        refine cgetConst1 hs.inv hm3 hind hRind fun indLvls1 _ hindLvls1 => ?_
                        ecallC hs.env.listLength_lvls_ok hm3 hindLvls1 fun nil => ?_; dsimp only
                        by_cases hnl : nclp ≠ nil
                        · rw [ite_eq_left hnl]; exact hInvProj m3 hm3
                        · rw [ite_eq_right hnl]
                          ecallC hs.env.cinfoType_ok hm3 hcCi hRcCi fun cTy hcTy hRcTy => ?_
                          ecallC hs.env.cinfoLparams_ok hm3 hcCi hRcCi fun clp2 hclp2 hRclp2 => ?_
                          refine cgetConst1 hs.inv hm3 hind hRind fun indLvls2 hRil2 hil2 => ?_
                          ecallC hs.expr.instLParams_ok hm3 hcTy hRcTy hclp2 hRclp2 hil2
                            (liveExprIn_const_db hind) hRil2
                            fun rRaw H3 m4 hst3 hm4 hrRaw => ?_
                          refine msAdoptExpr hs.inv hm4
                            (fun ec H4 m5 hext4 hm5 =>
                              hClean false 0#64 ec H4 m5 (msStep_ext_inv hs.inv hm3 hst3 hext4)
                                (by simpa using hm5) fun h => by cases h)
                            fun hr0 hm4' => ?_
                          obtain ⟨rE, hrE⟩ := hrRaw hr0
                          have hCh2 : ∀ {Ha Hb}, MsStep R_env R2 H2 Ha →
                              MsStep R_env R2 Ha Hb → MsStep R_env R2 H2 Hb :=
                            fun h1 h2 => msStep_trans_inv hs.inv hm3 h1 h2
                          have hCleanR : ∀ r ok res err H4 m5, MsStep R_env R2 H2 H4 →
                              invMs H4 (if ok = true then rcAdd1 (rcAdd1 R2 r) res else rcAdd1 R2 r)
                                (bufA A data capB) (bufF data capB ptrs F) d k m5 →
                              (ok = true → ∃ rE, LiveExprIn H4 res rE) →
                              cDec (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt r
                                (cCall0 (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1))
                                  "lk_tc_u64_vec_free" t2 (rt, data, ())
                                  (cDec (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt type
                                    (cDec (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt ty0
                                      (fun m'' => Q (ok, res, err, ()) m'')))) m5 := by
                            intro r ok res err H4 m5 hst24 hm5 hres
                            cases ok
                            · simp only [Bool.false_eq_true, ↓reduceIte] at hm5 ⊢
                              ecallC hs.inv.dec_ok hm5 fun _ H5 m6 hst5 hm6 =>
                                hClean false res err H5 m6 (hCh2 hst24 hst5)
                                  (by simpa using hm6) fun h => by cases h
                            · simp only [↓reduceIte] at hm5 ⊢
                              obtain ⟨resE, hresE⟩ := hres rfl
                              have hm5c := hs.inv.inv_R_eq (rcAdd1_comm_c R2 r res) hm5
                              ecallC hs.inv.dec_ok hm5c fun _ H5 m6 hst5 hm6 =>
                                hClean true res err H5 m6 (hCh2 hst24 (msStep_weaken_add1 hst5))
                                  (by simpa using hm6) fun _ =>
                                    ⟨resE, liveExprIn_msStep hst5
                                      (rcReachMs_self_add1 R_env R2 H4 res) hresE⟩
                          have hRe2' : RcReachMs R_env R2 H2 e :=
                            rcReachMs_add1 (rcReachMs_add1 hRe2)
                          have hRsn2' : RcReachMs R_env R2 H2 sname :=
                            rcReachMs_add1 (rcReachMs_add1 hRsn2)
                          have hRpe2' : RcReachMs R_env R2 H2 pe :=
                            rcReachMs_add1 (rcReachMs_add1 hRpe2)
                          exact ⟨(npRaw >>> 1#64).toNat + 1,
                            msInferProjParamsLoop_ok hs hcut hprev hk
                              (by rw [← hszEq]; exact hlen) (by rw [← hszEq]; exact hszLe)
                              (fun h => by rw [← hszEq]; exact (hd0 h).1) hCh2 hCleanR
                              (npRaw >>> 1#64).toNat (by omega) (Nat.zero_le _) hst3 hm4' hrE
                              (liveExprIn_msStep hst3 hRe2' he2)
                              (rcReach_step_inv hs.inv hm3 hst3 hRe2')
                              (liveNameIn_msStep hst3 hRsn2' hsn2)
                              (rcReach_step_inv hs.inv hm3 hst3 hRsn2')
                              (liveExprIn_msStep hst3 hRpe2' hpe2)
                              (rcReach_step_inv hs.inv hm3 hst3 hRpe2')
                              fun p hp => let ⟨aE, haE, hRp⟩ := hptrs p hp
                                ⟨aE, liveExprIn_msStep hst3 hRp haE,
                                  rcReach_step_inv hs.inv hm3 hst3 hRp⟩⟩

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 msRank5_inferApp
#assert_std3 msRank4_inferProj

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermInfer2
