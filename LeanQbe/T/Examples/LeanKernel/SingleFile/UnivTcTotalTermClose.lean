/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermInfer2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermDefEq2
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Total Memory-Safe Mutual-Induction Closure (`SingleFile/UnivTcTotalTermClose`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) Track `hSafe-A1` master
closure closing the `102`-fn cyclic TypeChecker `lkTcFullRecMod` by strong induction on fuel `fl`:
1. All 3 Rank-0 fuel-cut theorems (`msFuelCut_inferTypeCore`, `msFuelCut_whnfCoreCached`,
   `msFuelCut_isDefEqCore`) discharging `TcMemSafeCutAt` from `∀ fl' < fl, TcMemSafeAt ... fl'`.
2. Master mutual-induction closure `lkTcFullMemSafe_ind : ∀ fl, TcMemSafeAt ... fl`.
3. Top-level closed `Func.wp (Env.ofModuleRec lkTcFullRecMod ...)` total no-UB memory-safety
   theorems for ALL 6(+1) compiled TypeChecker entry points (`lk_tc_whnf`, `lk_tc_infer`,
   `lk_tc_is_def_eq`, `lk_tc_check`, `lk_tc_ensure_sort_core`, `lk_tc_ensure_sort`, `lk_tc_is_prop`)
   on ARBITRARY live well-formed expressions (including ill-typed / rejected terms, OOM,
   `recD ≥ maxRecD`, and `fl = 0` fuel exhaustion)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermClose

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
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
  (kBudget kBudget_pos kBudget_sub1_fuel kBudget_sub1_rank)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (rcAdd1 rcSupp rc_le_add1 bufA bufF)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  (LkHeapExt LkLiveObjAtH liveExprIn_liveObjAtH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermWhnfNat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermInfer
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermInfer2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermDefEq2
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcTotalTermClose leaked arch imports: {arch.toList}"

private theorem ext_mem_cl (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩; rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact he

private theorem cCall_ext_cl {Γext : Env} {n : Nat} {nm : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {cont : Post bs}
    (h : Γext nm as bs xs m cont (fun _ _ _ _ => False))
    (hex : (lkTcFullRecExterns.any fun e =>
      e.name == nm && Ty.listBeq e.as as && Ty.listBeq e.rs bs) = true) :
    cCall (lkTcFullStepPrev Γext n) nm as bs xs cont m :=
  cCall_fullRec_ext (ex := Extern.mk nm as bs) (ext_mem_cl _ hex) h

local macro "ecallC" h:term : tactic =>
  `(tactic| (refine cCall_ext_cl ($h) (by decide)))

local macro "mlistC" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

public section

/-! ## 1. Shared `ScopedRecDepth` Fuel-Cut Entry Helper -/

private theorem msScopedRecDepthEnter {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k m onFail onOk} (hm : invMs H R A F d k m)
    (hFail : ∀ H1 m1, LkHeapExt H H1 → invMs H1 R A F d k m1 → onFail m1)
    (hOk : ∀ k1 m1, k1 < k → invMs H R A F d k1 m1 → onOk m1) :
    scopedRecDepthEnter (lkTcFullStepPrev Γext n) tc onFail onOk m := by
  dsimp only [scopedRecDepthEnter]
  obtain ⟨err0, Re0, hme0⟩ := hs.inv_err hm
  refine ⟨err0, Re0, hme0, ?_⟩; dsimp only
  by_cases herr0 : err0 ≠ 0#32
  · rw [ite_eq_left herr0]; exact hFail H m (LkHeapExt.refl H) hm
  · rw [ite_eq_right herr0]
    obtain ⟨rd, maxRd, flV, Rr, hmr, hfle, hstep⟩ := hs.inv_rec hm
    refine ⟨rd, maxRd, flV, Rr, hmr, ?_⟩
    by_cases hrd : rd.ult maxRd = false
    · rw [ite_eq_left hrd]
      ecallC hs.setErr_ok hm (by decide) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun H1 m1 hext1 hm1 => hFail H1 m1 hext1 hm1
    · rw [ite_eq_right hrd]
      have hrdT : rd.ult maxRd = true := by cases h : rd.ult maxRd <;> simp_all
      by_cases hfl0 : flV = 0#64
      · rw [ite_eq_left hfl0]
        ecallC hs.setErr_ok hm (by decide) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
          fun H1 m1 hext1 hm1 => hFail H1 m1 hext1 hm1
      · rw [ite_eq_right hfl0]; intro m1 hm1
        have hflPos : 0 < flV.toNat := by
          have : flV.toNat ≠ 0 := fun hz => hfl0 (BitVec.eq_of_toNat_eq hz); omega
        exact hOk (flV.toNat - 1) m1 (by omega) (hstep hrdT hfl0 m1 hm1)

/-! ## 2. Rank-0 Fuel Cut 1: `lean__tc_infer_type_core` -/

theorem msFuelCut_inferTypeCore {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k e io eE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧
        ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 0 0) "lean__tc_infer_type_core" t3b tExpE
      (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer_type_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 0 0
  rw [show kBudget M k 0 0 = (kBudget M k 0 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_infer_type_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcInferTypeCoreSpec]
  ecallC hs.expr.hasLooseBvars_ok hm he fun hlb m1 hm1 => ?_; dsimp only
  by_cases hlb0 : hlb ≠ 0#32
  · rw [ite_eq_left hlb0]
    exact msFail hs.inv hm1 (liveExprIn_liveObjAtH he) (Or.inl rfl) (Or.inl rfl)
      fun ec H1 m2 hext1 hm2 =>
        hQ false 0#64 ec H1 m2 (msStep_of_heapExt hext1) (by simpa using hm2) fun h => by cases h
  · rw [ite_eq_right hlb0]
    refine msScopedRecDepthEnter hs.inv hm1
      (fun H1 m2 hext1 hm2 => msErrCode hs.inv hm2 fun ec H2 m3 hext2 hm3 =>
        hQ false 0#64 ec H2 m3 (msStep_of_heapExt (hext1.trans hext2))
          (by simpa using hm3) fun h => by cases h)
      fun k1 m2 hk1Lt hm2 => ?_
    have hpf := hprev k1 (Nat.lt_of_lt_of_le hk1Lt hk)
    ecallC hs.inv.syncEnv_ok hm2 fun m3 hm3 => ?_
    obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv.inv_ptrs hm3
    refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
    dsimp only [leanTcInferCoreCache]
    have hMp : (if io = true then st + 64#64 else st + 40#64) = st + 40#64 ∨
        (if io = true then st + 64#64 else st + 40#64) = st + 64#64 ∨
        (if io = true then st + 64#64 else st + 40#64) = st + 88#64 ∨
        (if io = true then st + 64#64 else st + 40#64) = st + 112#64 ∨
        (if io = true then st + 64#64 else st + 40#64) = st + 136#64 := by
      cases io <;> simp
    have hOnErr : ∀ ec H1 m4, MsStep R_env R H H1 → invMs H1 R A F d k1 m4 →
        scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m'') m4 := fun ec H1 m4 hst hm4 =>
      msRecDepthExit hs.inv hm4 fun m5 hm5 =>
        hQ false 0#64 ec H1 m5 hst (by simpa using hs.inv.inv_mono (Nat.le_of_lt hk1Lt) hm5)
          fun h => by cases h
    have hOnErrR : ∀ ec H1 m4, MsStep R_env R H H1 → invMs H1 R A F d k1 m4 →
        cDec (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) rt 1#64
          (scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m'')) m4 :=
      fun ec H1 m4 hst hm4 => by
        ecallC hs.inv.dec_scalar_ok hm4 fun _ m5 hm5 => hOnErr ec H1 m5 hst hm5
    have hAfterR : ∀ r rE H1 m4, MsStep R_env R H H1 → invMs H1 (rcAdd1 R r) A F d k1 m4 →
        LiveExprIn H1 r rE →
        cCall1 (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) "lk_expr_map_insert" t5 i32
          (rt, pool, if io = true then st + 64#64 else st + 40#64, e, r, ()) (fun ins m5 =>
            if ins = 2#32 then mTcFailOom (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) tc
              (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) rt r
                (scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m''))) m5
            else scopedRecDepthExit tc (fun m'' => Q (true, r, 0#32, ()) m'') m5) m4 := by
      intro r rE H1 m4 hst1 hm4 hrE
      ecallC hs.inv.mapInsert_ok hm4 hMp (liveExprIn_msStep hst1 hRe he)
        (rcReachMs_add1 (rcReach_step_inv hs.inv hm3 hst1 hRe)) hrE
        (rcReachMs_self_add1 R_env R H1 r) fun ins H2 m5 hst2 hm5 => ?_; dsimp only
      have hst02 := msStep_trans_inv hs.inv hm3 hst1 (msStep_weaken_add1 hst2)
      by_cases hi2 : ins = 2#32
      · rw [ite_eq_left hi2]
        exact msFail hs.inv hm5 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H3 m6 hext3 hm6 => by
          ecallC hs.inv.dec_ok hm6 fun _ H4 m7 hst4 hm7 =>
            hOnErr ec H4 m7 (msStep_trans_inv hs.inv hm3 (msStep_ext_inv hs.inv hm3 hst02 hext3)
              hst4) hm7
      · rw [ite_eq_right hi2]
        exact msRecDepthExit hs.inv hm5 fun m6 hm6 =>
          hQ true r 0#32 H2 m6 hst02 (by simpa using hs.inv.inv_mono (Nat.le_of_lt hk1Lt) hm6)
            fun _ => ⟨k1, hk1Lt, hm6, rE,
              liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env R H1 r) hrE⟩
    have hAfterT : ∀ ok r err H1 m4, MsStep R_env R H H1 →
        invMs H1 (if ok = true then rcAdd1 R r else R) A F d k1 m4 →
        (ok = true → ∃ rE, LiveExprIn H1 r rE) →
        (if ok = false then cDec (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) rt 1#64
          (scopedRecDepthExit tc (fun m'' => Q (false, 0#64, err, ()) m'')) m4
        else cDec (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) rt 1#64
          (cCall1 (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) "lk_expr_map_insert" t5 i32
            (rt, pool, if io = true then st + 64#64 else st + 40#64, e, r, ()) (fun ins m5 =>
              if ins = 2#32 then mTcFailOom (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) tc
                (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) rt r
                  (scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m''))) m5
              else scopedRecDepthExit tc (fun m'' => Q (true, r, 0#32, ()) m'') m5)) m4) := by
      intro ok r err H1 m4 hst1 hm4 hres
      cases ok
      · simp only [Bool.false_eq_true, ↓reduceIte] at hm4 ⊢; exact hOnErrR err H1 m4 hst1 hm4
      · simp only [Bool.true_eq_false, ↓reduceIte] at hm4 ⊢
        obtain ⟨rE, hrE⟩ := hres rfl
        ecallC hs.inv.dec_scalar_ok hm4 fun _ m5 hm5 => hAfterR r rE H1 m5 hst1 hm5 hrE
    ecallC hs.inv.mapFind_ok hm3 hMp he hRe fun hit m4 hm4 hhit => ?_; dsimp only
    by_cases hh2 : hit = 2#64
    · rw [ite_eq_left hh2]
      exact msFail hs.inv hm4 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H1 m5 hext1 hm5 =>
        hOnErr ec H1 m5 (msStep_of_heapExt hext1) hm5
    · rw [ite_eq_right hh2]
      by_cases hh0 : hit ≠ 0#64
      · rw [ite_eq_left hh0]
        obtain ⟨hitE, hhitE⟩ := hhit hh0 hh2
        ecallC hs.inv.inc_ok hm4 (liveExprIn_liveObjAtH hhitE) fun H1 m5 hext1 hm5 =>
          msRecDepthExit hs.inv hm5 fun m6 hm6 =>
            hQ true hit 0#32 H1 m6 (msStep_of_heapExt hext1)
              (by simpa using hs.inv.inv_mono (Nat.le_of_lt hk1Lt) hm6) fun _ =>
                ⟨k1, hk1Lt, hm6, hitE, liveExprIn_mono hext1.1 hhitE⟩
      · rw [ite_eq_right hh0]
        ecallC hs.inv.tag_expr_ok hm4 he
          fun tag _ h1 _ h3 h4 h5 _ _ _ h9 h10 h11 _ => ?_; dsimp only
        by_cases ht9 : tag = 9#32
        · rw [ite_eq_left ht9]; obtain ⟨litV, rfl⟩ := h9 ht9
          have hmemL : lean__tc_infer_lit ∈ lkTcFullRecMod.fns :=
            lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
          exact cCall_fullRec_fn (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M)) hmemL
            (hpf.inferLit_ok (Nat.le_refl k1) hm4 he hRe hAfterT)
        · rw [ite_eq_right ht9]
          by_cases ht10 : tag = 10#32
          · rw [ite_eq_left ht10]; obtain ⟨md, chE, rfl⟩ := h10 ht10
            refine cgetMData1 hs.inv hm4 he hRe fun ch hRch hch => ?_
            exact cCall_fullRec_fn (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M))
              (lkTcFullRecMod_mem_core hmem)
              (hpf.cut.inferTypeCore_ok (Nat.le_refl k1) hm4 hch hRch
                fun ok r err H1 m5 hst1 hm5 hres =>
                  hAfterT ok r err H1 m5 hst1 hm5 fun hok =>
                    let ⟨_, _, _, rE, hrE⟩ := hres hok; ⟨rE, hrE⟩)
          · rw [ite_eq_right ht10]
            by_cases ht11 : tag = 11#32
            · rw [ite_eq_left ht11]; obtain ⟨sn, idx, pe, rfl⟩ := h11 ht11
              have hmemP : lean__tc_infer_proj ∈ lkTcFullRecMod.fns :=
                lkTcFullRecMod_mem_inferRem (by dsimp only [lkTcInferRemFns]; mlistC)
              exact cCall_fullRec_fn (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M)) hmemP
                (hpf.inferProj_ok (Nat.le_refl k1) hm4 he hRe hAfterT)
            · rw [ite_eq_right ht11]
              by_cases ht1 : tag = 1#32
              · rw [ite_eq_left ht1]; obtain ⟨fid, rfl⟩ := h1 ht1
                have hmemF : lean__tc_infer_fvar ∈ lkTcFullRecMod.fns :=
                  lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
                exact cCall_fullRec_fn (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M)) hmemF
                  (hpf.inferFvar_ok (Nat.le_refl k1) hm4 he hRe hAfterT)
              · rw [ite_eq_right ht1]
                by_cases ht20 : tag = 2#32 ∨ tag = 0#32
                · rw [ite_eq_left ht20]
                  exact msFail hs.inv hm4 (liveExprIn_liveObjAtH he) (Or.inl rfl) (Or.inl rfl)
                    fun ec H1 m5 hext1 hm5 => hOnErrR ec H1 m5 (msStep_of_heapExt hext1) hm5
                · rw [ite_eq_right ht20]
                  by_cases ht3 : tag = 3#32
                  · rw [ite_eq_left ht3]; obtain ⟨uE, rfl⟩ := h3 ht3
                    refine cgetSort hs.inv hm4 he hRe fun u hRu hu => ?_
                    have hMkSort : ∀ H1 m5, LkHeapExt H H1 → invMs H1 R A F d k1 m5 →
                        cInc (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) u (
                        cCall1 (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) "lk_level_mk_succ"
                          t2 i64 (rt, u, ()) (fun su =>
                            mAdoptExpr (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) tc su
                              (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) rt 1#64
                                (scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m'')))
                              (fun suOk => cCall1 (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
                                "lk_expr_mk_sort" t2 i64 (rt, suOk, ()) (fun tRaw =>
                                  mAdoptExpr (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) tc tRaw
                                    (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
                                      rt 1#64 (cDec (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
                                        rt 1#64 (scopedRecDepthExit tc
                                          (fun m'' => Q (false, 0#64, ec, ()) m''))))
                                    (fun tOk => cDec (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
                                      rt 1#64 (cDec (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
                                        rt 1#64 (cCall1
                                          (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
                                          "lk_expr_map_insert" t5 i32
                                          (rt, pool, if io = true then st + 64#64 else st + 40#64,
                                            e, tOk, ()) (fun ins m6 =>
                                            if ins = 2#32 then
                                              mTcFailOom
                                                (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
                                                tc (fun ec =>
                                                  cDec (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
                                                    rt tOk (scopedRecDepthExit tc
                                                      (fun m'' => Q (false, 0#64, ec, ()) m''))) m6
                                            else scopedRecDepthExit tc
                                              (fun m'' => Q (true, tOk, 0#32, ()) m'') m6))))))))
                        m5 := by
                      intro H1 m5 hext1 hm5
                      have hu1 := liveLevelIn_mono hext1.1 hu
                      ecallC hs.inv.inc_ok hm5 (liveLevelIn_liveObjAtH hu1)
                        fun H2 m6 hext2 hm6 => ?_
                      ecallC hs.expr.levelMkSucc_ok hm6 (liveLevelIn_mono hext2.1 hu1)
                        (liveExprIn_sort_db he) fun su H3 m7 hst3 hm7 hsu => ?_
                      have hst03 := msStep_trans_inv hs.inv hm4
                        (msStep_of_heapExt (hext1.trans hext2)) hst3
                      refine msAdoptExpr hs.inv hm7
                        (fun ec H4 m8 hext4 hm8 =>
                          hOnErrR ec H4 m8 (msStep_ext_inv hs.inv hm4 hst03 hext4) hm8)
                        fun hsu0 hm7' => ?_
                      obtain ⟨suE, hsuE, hsuDb⟩ := hsu hsu0
                      ecallC hs.expr.exprMkSort_ok hm7' hsuE hsuDb fun tRaw H4 m8 hst4 hm8 htR => ?_
                      have hst04 := msStep_trans_inv hs.inv hm4 hst03 hst4
                      refine msAdoptExpr hs.inv hm8
                        (fun ec H5 m9 hext5 hm9 => by
                          ecallC hs.inv.dec_scalar_ok hm9 fun _ m10 hm10 =>
                            hOnErrR ec H5 m10 (msStep_ext_inv hs.inv hm4 hst04 hext5) hm10)
                        fun ht0 hm8' => ?_
                      obtain ⟨tE, htE⟩ := htR ht0
                      ecallC hs.inv.dec_scalar_ok hm8' fun _ m9 hm9 => by
                        ecallC hs.inv.dec_scalar_ok hm9 fun _ m10 hm10 =>
                          hAfterR tRaw tE H4 m10 hst04 hm10 htE
                    cases io
                    · simp only [↓reduceIte]
                      ecallC hs.expr.checkLevel_ok hm4 hu hRu
                        fun ok H1 m5 hext1 hm5 => ?_; dsimp only
                      by_cases hok0 : ok = 0#32
                      · rw [ite_eq_left hok0]
                        exact msErrCode hs.inv hm5 fun ec H2 m6 hext2 hm6 =>
                          hOnErrR ec H2 m6 (msStep_of_heapExt (hext1.trans hext2)) hm6
                      · rw [ite_eq_right hok0]; exact hMkSort H1 m5 hext1 hm5
                    · simp only [Bool.true_eq_false, ↓reduceIte]
                      exact hMkSort H m4 (LkHeapExt.refl H) hm4
                  · rw [ite_eq_right ht3]
                    by_cases ht4 : tag = 4#32
                    · rw [ite_eq_left ht4]; obtain ⟨nm, us, rfl⟩ := h4 ht4
                      have hmemC : lean__tc_infer_constant ∈ lkTcFullRecMod.fns :=
                        lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
                      exact cCall_fullRec_fn (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M))
                        hmemC (hpf.inferConstant_ok (Nat.le_refl k1) hm4 he hRe hAfterT)
                    · rw [ite_eq_right ht4]
                      by_cases ht6 : tag = 6#32
                      · rw [ite_eq_left ht6]
                        have hmemL : lean__tc_infer_lambda ∈ lkTcFullRecMod.fns :=
                          lkTcFullRecMod_mem_inferRem (by dsimp only [lkTcInferRemFns]; mlistC)
                        exact cCall_fullRec_fn (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M))
                          hmemL (hpf.inferLambda_ok (Nat.le_refl k1) hm4 he hRe hAfterT)
                      · rw [ite_eq_right ht6]
                        by_cases ht7 : tag = 7#32
                        · rw [ite_eq_left ht7]
                          have hmemP : lean__tc_infer_pi ∈ lkTcFullRecMod.fns :=
                            lkTcFullRecMod_mem_inferRem (by dsimp only [lkTcInferRemFns]; mlistC)
                          exact cCall_fullRec_fn
                            (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M)) hmemP
                            (hpf.inferPi_ok (Nat.le_refl k1) hm4 he hRe hAfterT)
                        · rw [ite_eq_right ht7]
                          by_cases ht5 : tag = 5#32
                          · rw [ite_eq_left ht5]; obtain ⟨fE, aE, rfl⟩ := h5 ht5
                            have hmemA : lean__tc_infer_app ∈ lkTcFullRecMod.fns :=
                              lkTcFullRecMod_mem_inferRem (by dsimp only [lkTcInferRemFns]; mlistC)
                            exact cCall_fullRec_fn
                              (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M)) hmemA
                              (hpf.inferApp_ok (Nat.le_refl k1) hm4 he hRe hAfterT)
                          · rw [ite_eq_right ht5]
                            by_cases ht8 : tag = 8#32
                            · rw [ite_eq_left ht8]
                              have hmemLt : lean__tc_infer_let ∈ lkTcFullRecMod.fns :=
                                lkTcFullRecMod_mem_inferRem
                                  (by dsimp only [lkTcInferRemFns]; mlistC)
                              exact cCall_fullRec_fn
                                (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M)) hmemLt
                                (hpf.inferLet_ok (Nat.le_refl k1) hm4 he hRe hAfterT)
                            · rw [ite_eq_right ht8]
                              exact msFail hs.inv hm4 (liveExprIn_liveObjAtH he)
                                (Or.inl rfl) (Or.inl rfl) fun ec H1 m5 hext1 hm5 =>
                                  hOnErrR ec H1 m5 (msStep_of_heapExt hext1) hm5

/-! ## 3. Rank-0 Fuel Cut 2: `lean__tc_whnf_core_cached` -/

private theorem msWhnfBetaLoop_ok {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {n H R A F d k numArgs cont} (hnLe : numArgs.toNat ≤ 0x01000000) :
    ∀ (steps : Nat) {curF nm dom b bi mCnt m},
      numArgs.toNat - mCnt.toNat ≤ steps → mCnt.toNat ≤ numArgs.toNat →
      invMs H R A F d k m → LiveExprIn H curF (.lam nm dom b bi) → RcReachMs R_env R H curF →
      (∀ cF nm' dom' b' bi' mC, mC.toNat ≤ numArgs.toNat →
        LiveExprIn H cF (.lam nm' dom' b' bi') → RcReachMs R_env R H cF → cont cF mC m) →
      leanTcWhnfBetaLoop (lkTcFullStepPrev Γext n) numArgs cont (steps + 1) curF mCnt m := by
  intro steps; induction steps with
  | zero =>
    intro curF nm dom b bi mCnt m hrem hle hm hcF hRcF hK
    dsimp only [leanTcWhnfBetaLoop]
    refine cgetLam2 hs.inv hm hcF hRcF fun body _ hbody => ?_
    ecallC hs.inv.tag_expr_ok hm hbody fun bt _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_; dsimp only
    have hult : mCnt.ult numArgs = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not]; omega
    rw [ite_eq_right (fun h => by rw [hult] at h; cases h.2)]
    exact hK curF nm dom b bi mCnt hle hcF hRcF
  | succ steps ih =>
    intro curF nm dom b bi mCnt m hrem hle hm hcF hRcF hK
    dsimp only [leanTcWhnfBetaLoop]
    refine cgetLam2 hs.inv hm hcF hRcF fun body _ hbody => ?_
    ecallC hs.inv.tag_expr_ok hm hbody fun bt _ _ _ _ _ _ h6 _ _ _ _ _ _ => ?_; dsimp only
    by_cases hcond : bt = 6#32 ∧ mCnt.ult numArgs = true
    · rw [ite_eq_left hcond]
      obtain ⟨nm2, dom2, b2, bi2, rfl⟩ := h6 hcond.1
      have hlt : mCnt.toNat < numArgs.toNat := by
        have := hcond.2; simp only [BitVec.ult, decide_eq_true_eq] at this; exact this
      have hm1 : (mCnt + 1#64).toNat = mCnt.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      refine cgetLam2 hs.inv hm hcF hRcF fun body2 hRb2 hb2 => ?_
      exact ih (by omega) (by omega) hm hb2 (hRb2 R hRcF) hK
    · rw [ite_eq_right hcond]; exact hK curF nm dom b bi mCnt hle hcF hRcF

private theorem msWhnfCoreCached_disp {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {H R A F d k k1 e cr cp cache eE tag m2 Q} (hk1Lt : k1 < k)
    (hpf : TcMemSafeAt R_env rt tc M invMs Γext k1)
    (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (h5 : tag = 5#32 → ∃ f a, eE = .app f a)
    (h11 : tag = 11#32 → ∃ sn idx pe, eE = .proj sn idx pe)
    (hTagOk : tag = 1#32 ∨ tag = 11#32 ∨ tag = 5#32 ∨
      ∃ nm ty val b nd, eE = .letE nm ty val b nd)
    (hQ : ∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧
        ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m')
    (hOnErr : ∀ ec H1 m1, MsStep R_env R H H1 → invMs H1 R A F d k1 m1 →
      scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m'') m1)
    (hCacheStore : ∀ r rE H1 m1, MsStep R_env R H H1 → invMs H1 (rcAdd1 R r) A F d k1 m1 →
      LiveExprIn H1 r rE →
      leanTcWhnfCoreCacheStore (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
        rt tc st pool e cr cp cache r Q m1)
    (hm2 : invMs H R A F d k1 m2) :
    leanTcWhnfCoreDisp (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
      rt tc st pool e tag cr cp cache Q m2 := by
  have hmem : lean__tc_whnf_core_cached ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mlistC
  dsimp only [leanTcWhnfCoreDisp]
  have hOnErrR : ∀ ec H1 m3, MsStep R_env R H H1 → invMs H1 R A F d k1 m3 →
      cDec (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) rt 1#64
        (scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m'')) m3 :=
    fun ec H1 m3 hst hm3 => by
      ecallC hs.inv.dec_scalar_ok hm3 fun _ m4 hm4 => hOnErr ec H1 m4 hst hm4
  by_cases ht1 : tag = 1#32
  · rw [ite_eq_left ht1]
    have hmemF : lean__tc_whnf_fvar ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
    refine cCall_fullRec_fn (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M)) hmemF
      (hpf.whnfFvar_ok (Nat.le_refl k1) hm2 he hRe fun ok r err H1 m3 hst1 hm3 hres => ?_)
    exact msRecDepthExit hs.inv hm3 fun m4 hm4 =>
      hQ ok r err H1 m4 hst1 (hs.inv.inv_mono (Nat.le_of_lt hk1Lt) hm4) fun hok =>
        let ⟨rE, hrE⟩ := hres hok; ⟨k1, hk1Lt, by simpa [hok] using hm4, rE, hrE⟩
  · rw [ite_eq_right ht1]
    by_cases ht11 : tag = 11#32
    · rw [ite_eq_left ht11]; obtain ⟨sn, idx, pe, rfl⟩ := h11 ht11
      have hmemP : lean__tc_reduce_proj ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
      refine cCall_fullRec_fn (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M)) hmemP
        (hpf.reduceProj_ok (Nat.le_refl k1) hm2 he hRe
          fun okP hasP mp errP H1 m3 hst1 hm3 hmp => ?_)
      cases okP
      · simp only [Bool.false_eq_true, ↓reduceIte, false_and] at hm3 ⊢
        exact hOnErrR errP H1 m3 hst1 hm3
      · simp only [Bool.true_eq_false, ↓reduceIte, true_and] at hm3 ⊢
        cases hasP
        · simp only [Bool.false_eq_true, ↓reduceIte] at hm3 ⊢
          have he1 := liveExprIn_msStep hst1 hRe he
          ecallC hs.inv.inc_ok hm3 (liveExprIn_liveObjAtH he1) fun H2 m4 hext2 hm4 => by
            ecallC hs.inv.dec_scalar_ok hm4 fun _ m5 hm5 =>
              hCacheStore e (.proj sn idx pe) H2 m5 (msStep_ext_inv hs.inv hm2 hst1 hext2) hm5
                (liveExprIn_mono hext2.1 he1)
        · simp only [↓reduceIte] at hm3 ⊢
          obtain ⟨mpE, hmpE⟩ := hmp rfl rfl
          refine cCall_fullRec_fn (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M))
            (lkTcFullRecMod_mem_whnfRem hmem)
            (hpf.cut.whnfCoreCached_ok (Nat.le_refl k1) hm3 hmpE
              (rcReachMs_self_add1 R_env R H1 mp) fun okW rwV errW H2 m4 hst2 hm4 hrw => ?_)
          have hst02 := msStep_trans_inv hs.inv hm2 hst1 (msStep_weaken_add1 hst2)
          cases okW
          · simp only [Bool.false_eq_true, ↓reduceIte] at hm4 ⊢
            ecallC hs.inv.dec_ok hm4 fun _ H3 m5 hst3 hm5 =>
              hOnErrR errW H3 m5 (msStep_trans_inv hs.inv hm2 hst02 hst3) hm5
          · simp only [Bool.true_eq_false, ↓reduceIte] at hm4 ⊢
            obtain ⟨_, _, _, rwE, hrwE⟩ := hrw rfl
            ecallC hs.inv.dec_scalar_ok hm4 fun _ m5 hm5 => by
              ecallC hs.inv.dec_scalar_ok hm5 fun _ m6 hm6 => ?_
              have hm6c := hs.inv.inv_R_eq (rcAdd1_comm_c R mp rwV) hm6
              ecallC hs.inv.dec_ok hm6c fun _ H3 m7 hst3 hm7 =>
                hCacheStore rwV rwE H3 m7
                  (msStep_trans_inv hs.inv hm2 hst02 (msStep_weaken_add1 hst3)) hm7
                  (liveExprIn_msStep hst3 (rcReachMs_self_add1 R_env R H2 rwV) hrwE)
    · rw [ite_eq_right ht11]
      by_cases ht5 : tag = 5#32
      · rw [ite_eq_left ht5]; obtain ⟨afE, aaE, rfl⟩ := h5 ht5
        dsimp only [leanTcWhnfCoreApp]
        refine msWhnfCollectAppRevArgs hs hm2 he hRe
          (fun m3 hm3 => by
            dsimp only [leanTcWhnfAppAfterVec]; rw [ite_eq_left rfl]
            exact msFail hs.inv hm3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
              fun ec H1 m4 hext1 hm4 => by
                have hm4b : invMs H1 R (bufA A 0#64 0) (bufF 0#64 0 [] F) d k1 m4 := by
                  simpa [bufA, bufF] using hm4
                ecallC hs.vl.u64VecFree_ok (bufTok_zero A) hm4b fun m5 hm5 =>
                  hOnErrR ec H1 m5 (msStep_of_heapExt hext1) hm5)
          fun data sz f0 f0E capB ptrs m3 hf00 hlen hszLe hApp hd0 htok hf0 hRf0 hptrs hm3 => ?_
        have hszNe0 : sz ≠ 0#64 := hApp ⟨afE, aaE, rfl⟩
        have hszPos : 1 ≤ sz.toNat := by
          have : sz.toNat ≠ 0 := fun hz => hszNe0 (BitVec.eq_of_toNat_eq hz); omega
        dsimp only [leanTcWhnfAppAfterVec]; rw [ite_eq_right hf00]
        have hFreeErr : ∀ ec H1 m4, MsStep R_env R H H1 →
            invMs H1 R (bufA A data capB) (bufF data capB ptrs F) d k1 m4 →
            cCall0 (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) "lk_tc_u64_vec_free" t2
              (rt, data, ()) (cDec (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) rt 1#64
                (scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m''))) m4 := by
          intro ec H1 m4 hst1 hm4
          ecallC hs.vl.u64VecFree_ok (bufTok_of_imp htok) hm4 fun m5 hm5 =>
            hOnErrR ec H1 m5 hst1 hm5
        have hmemWC : lean__tc_whnf_core ∈ lkTcFullRecMod.fns :=
          lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
        refine cCall_fullRec_fn (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M)) hmemWC
          (hpf.whnfCore_ok (Nat.le_refl k1) hm3 hf0 hRf0 fun okF f errF H1 m4 hst1 hm4 hf => ?_)
        cases okF
        · simp only [Bool.false_eq_true, ↓reduceIte] at hm4 ⊢
          exact hFreeErr errF H1 m4 hst1 hm4
        · simp only [Bool.true_eq_false, ↓reduceIte] at hm4 ⊢
          obtain ⟨_, _, _, fE, hfE⟩ := hf rfl
          have hptrs1 : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H1 p aE ∧ RcReachMs R_env R H1 p :=
            fun p hp => let ⟨aE, haE, hRp⟩ := hptrs p hp
              ⟨aE, liveExprIn_msStep hst1 hRp haE, rcReach_step_inv hs.inv hm3 hst1 hRp⟩
          ecallC hs.inv.tag_expr_ok hm4 hfE fun ft _ _ _ _ _ _ h6 _ _ _ _ _ _ => ?_; dsimp only
          by_cases hft6 : ft = 6#32
          · rw [ite_eq_left hft6]; obtain ⟨nm, dom, bE, bi, rfl⟩ := h6 hft6
            refine ⟨sz.toNat + 1, msWhnfBetaLoop_ok hs hszLe sz.toNat (by omega) hszPos hm4
              hfE (rcReachMs_self_add1 R_env R H1 f)
              fun cF nm' dom' b' bi' mCnt hmLe hcF hRcF => ?_⟩
            dsimp only [leanTcWhnfBetaCont]
            refine cgetLam2 hs.inv hm4 hcF hRcF fun body hRbody hbody => ?_
            have hsub : (sz - mCnt).toNat + mCnt.toNat ≤ ptrs.length := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), hlen]; omega
            have hptrs1R : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H1 p aE ∧
                RcReachMs R_env (rcAdd1 R f) H1 p := fun p hp =>
              let ⟨aE, haE, hRp⟩ := hptrs1 p hp; ⟨aE, haE, rcReachMs_add1 hRp⟩
            ecallC hs.expr.inst_buf_ok hm4 (fun h => (hd0 h).2.2) (by omega)
              hbody (hRbody _ hRcF) hptrs1R hsub
              fun instRaw H2 m5 hst2 hm5 hinst => ?_
            have hst02 := msStep_trans_inv hs.inv hm3 hst1 (msStep_weaken_add1 hst2)
            refine msAdoptExpr hs.inv hm5
              (fun ec H3 m6 hext3 hm6 => by
                ecallC hs.inv.dec_ok hm6 fun _ H4 m7 hst4 hm7 =>
                  hFreeErr ec H4 m7 (msStep_trans_inv hs.inv hm3
                    (msStep_ext_inv hs.inv hm3 hst02 hext3) hst4) hm7)
              fun hinst0 hm5' => ?_
            obtain ⟨instE, hinstE⟩ := hinst hinst0
            have hptrs2 : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H2 p aE ∧
                RcReachMs R_env (rcAdd1 R f) H2 p := fun p hp =>
              let ⟨aE, haE, hRp⟩ := hptrs1R p hp
              ⟨aE, liveExprIn_msStep hst2 hRp haE, rcReach_step_inv hs.inv hm4 hst2 hRp⟩
            have hremLe : (sz - mCnt).toNat ≤ ptrs.length := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), hlen]; omega
            ecallC hs.expr.applyRevArgs_ok hm5' (fun h => (hd0 h).2.2) (by omega)
              hinstE hptrs2 hremLe
              fun appRaw H3 m6 hst3 hm6 happ => ?_
            have hst03 := msStep_trans_inv hs.inv hm3 hst02 (msStep_weaken_add1 hst3)
            refine msAdoptExpr hs.inv hm6
              (fun ec H4 m7 hext4 hm7 => by
                ecallC hs.inv.dec_scalar_ok hm7 fun _ m8 hm8 => by
                  ecallC hs.inv.dec_ok hm8 fun _ H5 m9 hst5 hm9 =>
                    hFreeErr ec H5 m9 (msStep_trans_inv hs.inv hm3
                      (msStep_ext_inv hs.inv hm3 hst03 hext4) hst5) hm9)
              fun happ0 hm6' => ?_
            obtain ⟨appE, happE⟩ := happ happ0
            refine cCall_fullRec_fn (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M))
              (lkTcFullRecMod_mem_whnfRem hmem)
              (hpf.cut.whnfCoreCached_ok (Nat.le_refl k1) hm6' happE
                (rcReachMs_self_add1 R_env _ H3 appRaw)
                fun okB rB errB H4 m7 hst4 hm7 hrB => ?_)
            have hst04 := msStep_trans_inv hs.inv hm3 hst03
              (msStep_weaken_add1 (msStep_weaken_add1 hst4))
            cases okB
            · simp only [Bool.false_eq_true, ↓reduceIte] at hm7 ⊢
              ecallC hs.inv.dec_ok hm7 fun _ H5 m8 hst5 hm8 => by
                ecallC hs.inv.dec_scalar_ok hm8 fun _ m9 hm9 => by
                  ecallC hs.inv.dec_ok hm9 fun _ H6 m10 hst6 hm10 =>
                    hFreeErr errB H6 m10 (msStep_trans_inv hs.inv hm3
                      (msStep_trans_inv hs.inv hm3 hst04 (msStep_weaken_add1 hst5)) hst6) hm10
            · simp only [Bool.true_eq_false, ↓reduceIte] at hm7 ⊢
              obtain ⟨_, _, _, rBE, hrBE⟩ := hrB rfl
              ecallC hs.inv.dec_scalar_ok hm7 fun _ m8 hm8 => by
                ecallC hs.inv.dec_scalar_ok hm8 fun _ m9 hm9 => ?_
                have hm9a := hs.inv.inv_R_eq (rcAdd1_comm_c (rcAdd1 R f) appRaw rB) hm9
                ecallC hs.inv.dec_ok hm9a fun _ H5 m10 hst5 hm10 => by
                  ecallC hs.inv.dec_scalar_ok hm10 fun _ m11 hm11 => ?_
                  have hm11a := hs.inv.inv_R_eq (rcAdd1_comm_c R f rB) hm11
                  ecallC hs.inv.dec_ok hm11a fun _ H6 m12 hst6 hm12 => by
                    ecallC hs.vl.u64VecFree_ok (bufTok_of_imp htok) hm12 fun m13 hm13 =>
                      have hrB5 :=
                        liveExprIn_msStep hst5 (rcReachMs_self_add1 R_env _ H4 rB) hrBE
                      have hrB6 :=
                        liveExprIn_msStep hst6 (rcReachMs_self_add1 R_env R H5 rB) hrB5
                      hCacheStore rB rBE H6 m13 (msStep_trans_inv hs.inv hm3
                        (msStep_trans_inv hs.inv hm3 hst04
                          (msStep_weaken_add1 (msStep_weaken_add1 hst5)))
                        (msStep_weaken_add1 hst6)) hm13 hrB6
          · rw [ite_eq_right hft6]
            have hSameCont : ∀ same m5, invMs H1 (rcAdd1 R f) (bufA A data capB)
                (bufF data capB ptrs F) d k1 m5 →
                leanTcWhnfSameCont (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
                  rt tc st pool e data sz f cr cp cache Q same m5 := by
              intro same m5 hm5
              dsimp only [leanTcWhnfSameCont]
              by_cases hs2 : same = 2#32
              · rw [ite_eq_left hs2]
                exact msFail hs.inv hm5 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
                  fun ec H2 m6 hext2 hm6 => by
                    ecallC hs.inv.dec_ok hm6 fun _ H3 m7 hst3 hm7 =>
                      hFreeErr ec H3 m7 (msStep_trans_inv hs.inv hm3
                        (msStep_ext_inv hs.inv hm3 hst1 hext2) hst3) hm7
              · rw [ite_eq_right hs2]
                by_cases hs0 : same ≠ 0#32
                · rw [ite_eq_left hs0]
                  have hmemRR : lk_tc_reduce_recursor ∈ lkTcFullRecMod.fns :=
                    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
                  refine cCall_fullRec_fn (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M))
                    hmemRR (hpf.lkReduceRecursor_ok (Nat.le_refl k1) hm5
                      (liveExprIn_msStep hst1 hRe he)
                      (rcReachMs_add1 (rcReach_step_inv hs.inv hm3 hst1 hRe))
                      fun rawRr H2 m6 hst2 hm6 hrr => ?_)
                  have hst02 := msStep_trans_inv hs.inv hm3 hst1 (msStep_weaken_add1 hst2)
                  refine msAdoptTcOptRes hs.inv hm6
                    (fun ec H3 m7 hst3 hm7 => by
                      ecallC hs.inv.dec_ok hm7 fun _ H4 m8 hst4 hm8 =>
                        hFreeErr ec H4 m8 (msStep_trans_inv hs.inv hm3
                          (msStep_trans_inv hs.inv hm3 hst02 (msStep_weaken_add1 hst3)) hst4)
                          hm8)
                    (fun m7 hm7 => by
                      have he2 := liveExprIn_msStep hst02 hRe he
                      ecallC hs.inv.inc_ok hm7 (liveExprIn_liveObjAtH he2)
                        fun H3 m8 hext3 hm8 => ?_
                      have hm8c := hs.inv.inv_R_eq (rcAdd1_comm_c R f e) hm8
                      ecallC hs.inv.dec_ok hm8c fun _ H4 m9 hst4 hm9 => by
                        ecallC hs.vl.u64VecFree_ok (bufTok_of_imp htok) hm9 fun m10 hm10 => by
                          ecallC hs.inv.dec_scalar_ok hm10 fun _ m11 hm11 =>
                            msRecDepthExit hs.inv hm11 fun m12 hm12 =>
                              hQ true e 0#32 H4 m12 (msStep_trans_inv hs.inv hm3
                                (msStep_ext_inv hs.inv hm3 hst02 hext3)
                                (msStep_weaken_add1 hst4))
                                (by simpa using hs.inv.inv_mono (Nat.le_of_lt hk1Lt) hm12)
                                fun _ => ⟨k1, hk1Lt, hm12, .app afE aaE,
                                  liveExprIn_msStep hst4 (rcReachMs_self_add1 R_env R H3 e)
                                    (liveExprIn_mono hext3.1 he2)⟩)
                    fun hrr0 hm6' => ?_
                  obtain ⟨rrE, hrrE⟩ := hrr hrr0
                  refine cCall_fullRec_fn (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M))
                    (lkTcFullRecMod_mem_whnfRem hmem)
                    (hpf.cut.whnfCoreCached_ok (Nat.le_refl k1) hm6' hrrE
                      (rcReachMs_self_add1 R_env _ H2 rawRr)
                      fun okW rW errW H3 m7 hst3 hm7 hrW => ?_)
                  have hst03 := msStep_trans_inv hs.inv hm3 hst02
                    (msStep_weaken_add1 (msStep_weaken_add1 hst3))
                  cases okW
                  · simp only [Bool.false_eq_true, ↓reduceIte] at hm7
                    ecallC hs.inv.dec_ok hm7 fun _ H4 m8 hst4 hm8 => by
                      ecallC hs.inv.dec_ok hm8 fun _ H5 m9 hst5 hm9 => by
                        ecallC hs.vl.u64VecFree_ok (bufTok_of_imp htok) hm9 fun m10 hm10 => by
                          ecallC hs.inv.dec_scalar_ok hm10 fun _ m11 hm11 =>
                            msRecDepthExit hs.inv hm11 fun m12 hm12 =>
                              hQ false rW errW H5 m12 (msStep_trans_inv hs.inv hm3
                                (msStep_trans_inv hs.inv hm3 hst03 (msStep_weaken_add1 hst4))
                                hst5) (by simpa using hs.inv.inv_mono (Nat.le_of_lt hk1Lt) hm12)
                                fun h => by cases h
                  · simp only [↓reduceIte] at hm7
                    obtain ⟨_, _, _, rWE, hrWE⟩ := hrW rfl
                    have hm7a := hs.inv.inv_R_eq (rcAdd1_comm_c (rcAdd1 R f) rawRr rW) hm7
                    ecallC hs.inv.dec_ok hm7a fun _ H4 m8 hst4 hm8 => by
                      have hm8a := hs.inv.inv_R_eq (rcAdd1_comm_c R f rW) hm8
                      ecallC hs.inv.dec_ok hm8a fun _ H5 m9 hst5 hm9 => by
                        ecallC hs.vl.u64VecFree_ok (bufTok_of_imp htok) hm9 fun m10 hm10 => by
                          ecallC hs.inv.dec_scalar_ok hm10 fun _ m11 hm11 =>
                            msRecDepthExit hs.inv hm11 fun m12 hm12 =>
                              have hrW4 := liveExprIn_msStep hst4
                                (rcReachMs_self_add1 R_env _ H3 rW) hrWE
                              have hrW5 := liveExprIn_msStep hst5
                                (rcReachMs_self_add1 R_env R H4 rW) hrW4
                              hQ true rW errW H5 m12 (msStep_trans_inv hs.inv hm3
                                (msStep_trans_inv hs.inv hm3 hst03
                                  (msStep_weaken_add1 (msStep_weaken_add1 hst4)))
                                (msStep_weaken_add1 hst5))
                                (by simpa using hs.inv.inv_mono (Nat.le_of_lt hk1Lt) hm12)
                                fun _ => ⟨k1, hk1Lt, hm12, rWE, hrW5⟩
                · rw [ite_eq_right hs0]
                  ecallC hs.expr.applyRevArgs_ok hm5 (fun h => (hd0 h).2.2) (by omega)
                    hfE hptrs1
                    (by rw [hlen]; exact Nat.le_refl _)
                    fun appRaw H2 m6 hst2 hm6 happ => ?_
                  have hst02 := msStep_trans_inv hs.inv hm3 hst1 hst2
                  refine msAdoptExpr hs.inv hm6
                    (fun ec H3 m7 hext3 hm7 => by
                      ecallC hs.inv.dec_scalar_ok hm7 fun _ m8 hm8 =>
                        hFreeErr ec H3 m8 (msStep_ext_inv hs.inv hm3 hst02 hext3) hm8)
                    fun happ0 hm6' => ?_
                  obtain ⟨appE, happE⟩ := happ happ0
                  refine cCall_fullRec_fn (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M))
                    (lkTcFullRecMod_mem_whnfRem hmem)
                    (hpf.cut.whnfCoreCached_ok (Nat.le_refl k1) hm6' happE
                      (rcReachMs_self_add1 R_env R H2 appRaw)
                      fun okA rA errA H3 m7 hst3 hm7 hrA => ?_)
                  have hst03 := msStep_trans_inv hs.inv hm3 hst02 (msStep_weaken_add1 hst3)
                  cases okA
                  · simp only [Bool.false_eq_true, ↓reduceIte] at hm7 ⊢
                    ecallC hs.inv.dec_ok hm7 fun _ H4 m8 hst4 hm8 => by
                      ecallC hs.inv.dec_scalar_ok hm8 fun _ m9 hm9 =>
                        hFreeErr errA H4 m9 (msStep_trans_inv hs.inv hm3 hst03 hst4) hm9
                  · simp only [Bool.true_eq_false, ↓reduceIte] at hm7 ⊢
                    obtain ⟨_, _, _, rAE, hrAE⟩ := hrA rfl
                    ecallC hs.inv.dec_scalar_ok hm7 fun _ m8 hm8 => by
                      ecallC hs.inv.dec_scalar_ok hm8 fun _ m9 hm9 => ?_
                      have hm9a := hs.inv.inv_R_eq (rcAdd1_comm_c R appRaw rA) hm9
                      ecallC hs.inv.dec_ok hm9a fun _ H4 m10 hst4 hm10 => by
                        ecallC hs.inv.dec_scalar_ok hm10 fun _ m11 hm11 => by
                          ecallC hs.vl.u64VecFree_ok (bufTok_of_imp htok) hm11 fun m12 hm12 =>
                            hCacheStore rA rAE H4 m12
                              (msStep_trans_inv hs.inv hm3 hst03 (msStep_weaken_add1 hst4)) hm12
                              (liveExprIn_msStep hst4 (rcReachMs_self_add1 R_env R H3 rA) hrAE)
            by_cases hfeq : f = f0
            · rw [ite_eq_left hfeq]; exact hSameCont 1#32 m4 hm4
            · rw [ite_eq_right hfeq]
              ecallC hs.expr.exprEqv_ok hm4 hfE (liveExprIn_msStep hst1 hRf0 hf0)
                fun same m5 hm5 => hSameCont same m5 hm5
      · rw [ite_eq_right ht5]
        have hLet : ∃ nm ty val b nd, eE = .letE nm ty val b nd := by
          rcases hTagOk with h | h | h | h
          · exact absurd h ht1
          · exact absurd h ht11
          · exact absurd h ht5
          · exact h
        obtain ⟨nm, ty, val, bE, nd, rfl⟩ := hLet
        refine cgetLet3 hs.inv hm2 he hRe fun lb hRlb hlb => ?_
        refine cgetLet2 hs.inv hm2 he hRe fun lv hRlv hlv => ?_
        ecallC hs.expr.inst1_ok hm2 hlb (hRlb R hRe) hlv hRlv
          fun instRaw H1 m3 hst1 hm3 hinst => ?_
        refine msAdoptExpr hs.inv hm3
          (fun ec H2 m4 hext2 hm4 =>
            hOnErrR ec H2 m4 (msStep_ext_inv hs.inv hm2 hst1 hext2) hm4)
          fun hi0 hm3' => ?_
        obtain ⟨instE, hinstE, _⟩ := hinst hi0
        refine cCall_fullRec_fn (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M))
          (lkTcFullRecMod_mem_whnfRem hmem)
          (hpf.cut.whnfCoreCached_ok (Nat.le_refl k1) hm3' hinstE
            (rcReachMs_self_add1 R_env R H1 instRaw) fun okL rl errL H2 m4 hst2 hm4 hrl => ?_)
        have hst02 := msStep_trans_inv hs.inv hm2 hst1 (msStep_weaken_add1 hst2)
        cases okL
        · simp only [Bool.false_eq_true, ↓reduceIte] at hm4 ⊢
          ecallC hs.inv.dec_ok hm4 fun _ H3 m5 hst3 hm5 =>
            hOnErrR errL H3 m5 (msStep_trans_inv hs.inv hm2 hst02 hst3) hm5
        · simp only [Bool.true_eq_false, ↓reduceIte] at hm4 ⊢
          obtain ⟨_, _, _, rlE, hrlE⟩ := hrl rfl
          ecallC hs.inv.dec_scalar_ok hm4 fun _ m5 hm5 => by
            ecallC hs.inv.dec_scalar_ok hm5 fun _ m6 hm6 => ?_
            have hm6c := hs.inv.inv_R_eq (rcAdd1_comm_c R instRaw rl) hm6
            ecallC hs.inv.dec_ok hm6c fun _ H3 m7 hst3 hm7 =>
              hCacheStore rl rlE H3 m7
                (msStep_trans_inv hs.inv hm2 hst02 (msStep_weaken_add1 hst3)) hm7
                (liveExprIn_msStep hst3 (rcReachMs_self_add1 R_env R H2 rl) hrlE)

theorem msFuelCut_whnfCoreCached {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k e cr cp cache eE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧
        ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 0 0) "lean__tc_whnf_core_cached" t3bbb tExpE
      (rt, tc, e, cr, cp, cache, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_whnf_core_cached ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mlistC
  have hpos := kBudget_pos M k 0 0
  rw [show kBudget M k 0 0 = (kBudget M k 0 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_whnfRem_intro (fn := lean__tc_whnf_core_cached) hmem ?_
  change leanTcWhnfCoreCachedSpec _ (rt, tc, e, cr, cp, cache, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcWhnfCoreCachedSpec]
  refine msScopedRecDepthEnter hs.inv hm
    (fun H1 m1 hext1 hm1 => msErrCode hs.inv hm1 fun ec H2 m2 hext2 hm2 =>
      hQ false 0#64 ec H2 m2 (msStep_of_heapExt (hext1.trans hext2))
        (by simpa using hm2) fun h => by cases h)
    fun k1 m0 hk1Lt hm0 => ?_
  have hpf := hprev k1 (Nat.lt_of_lt_of_le hk1Lt hk)
  have hRetE : ∀ m1, invMs H R A F d k1 m1 →
      cInc (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) e
        (scopedRecDepthExit tc (fun m' => Q (true, e, 0#32, ()) m')) m1 := fun m1 hm1 => by
    ecallC hs.inv.inc_ok hm1 (liveExprIn_liveObjAtH he) fun H1 m2 hext1 hm2 =>
      msRecDepthExit hs.inv hm2 fun m3 hm3 =>
        hQ true e 0#32 H1 m3 (msStep_of_heapExt hext1)
          (by simpa using hs.inv.inv_mono (Nat.le_of_lt hk1Lt) hm3) fun _ =>
            ⟨k1, hk1Lt, hm3, eE, liveExprIn_mono hext1.1 he⟩
  have hOnErr : ∀ ec H1 m1, MsStep R_env R H H1 → invMs H1 R A F d k1 m1 →
      scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m'') m1 := fun ec H1 m1 hst hm1 =>
    msRecDepthExit hs.inv hm1 fun m2 hm2 =>
      hQ false 0#64 ec H1 m2 hst (by simpa using hs.inv.inv_mono (Nat.le_of_lt hk1Lt) hm2)
        fun h => by cases h
  have hCacheStore : ∀ r rE H1 m1, MsStep R_env R H H1 → invMs H1 (rcAdd1 R r) A F d k1 m1 →
      LiveExprIn H1 r rE →
      leanTcWhnfCoreCacheStore (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
        rt tc st pool e cr cp cache r Q m1 := by
    intro r rE H1 m1 hst1 hm1 hrE
    dsimp only [leanTcWhnfCoreCacheStore]
    by_cases hcs : cache = true ∧ cr = false ∧ cp = false
    · rw [ite_eq_left hcs]
      ecallC hs.inv.mapInsert_ok hm1 (Or.inr (Or.inr (Or.inl rfl))) (liveExprIn_msStep hst1 hRe he)
        (rcReachMs_add1 (rcReach_step_inv hs.inv hm0 hst1 hRe)) hrE
        (rcReachMs_self_add1 R_env R H1 r)
        fun ins H2 m2 hst2 hm2 => ?_; dsimp only
      have hst02 := msStep_trans_inv hs.inv hm0 hst1 (msStep_weaken_add1 hst2)
      by_cases hi2 : ins = 2#32
      · rw [ite_eq_left hi2]
        exact msFail hs.inv hm2 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H3 m3 hext3 hm3 => by
          ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 =>
            hOnErr ec H4 m4 (msStep_trans_inv hs.inv hm0 (msStep_ext_inv hs.inv hm0 hst02 hext3)
              hst4) hm4
      · rw [ite_eq_right hi2]
        exact msRecDepthExit hs.inv hm2 fun m3 hm3 =>
          hQ true r 0#32 H2 m3 hst02 (by simpa using hs.inv.inv_mono (Nat.le_of_lt hk1Lt) hm3)
            fun _ => ⟨k1, hk1Lt, hm3, rE,
              liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env R H1 r) hrE⟩
    · rw [ite_eq_right hcs]
      exact msRecDepthExit hs.inv hm1 fun m2 hm2 =>
        hQ true r 0#32 H1 m2 hst1 (by simpa using hs.inv.inv_mono (Nat.le_of_lt hk1Lt) hm2)
          fun _ => ⟨k1, hk1Lt, hm2, rE, hrE⟩
  ecallC hs.inv.tag_expr_ok hm0 he fun tag _ _ _ _ _ h5 _ _ _ _ h10 h11 hExh => ?_; dsimp only
  have hAfterEasy : ∀ m1, invMs H R A F d k1 m1 →
      (tag = 1#32 ∨ tag = 11#32 ∨ tag = 5#32 ∨ ∃ nm ty val b nd, eE = .letE nm ty val b nd) →
      leanTcWhnfCoreAfterEasy (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
        rt tc e tag cr cp cache Q m1 := by
    intro m1 hm1 hTagOk
    dsimp only [leanTcWhnfCoreAfterEasy]
    obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv.inv_ptrs hm1
    refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
    have hDisp : ∀ m2, invMs H R A F d k1 m2 →
        leanTcWhnfCoreDisp (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
          rt tc st pool e tag cr cp cache Q m2 := fun m2 hm2 =>
      msWhnfCoreCached_disp hs hk1Lt hpf he hRe h5 h11 hTagOk hQ hOnErr hCacheStore hm2
    cases cache
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hDisp m1 hm1
    · simp only [↓reduceIte]
      ecallC hs.inv.syncEnv_ok hm1 fun m2 hm2 => ?_
      ecallC hs.inv.mapFind_ok hm2 (Or.inr (Or.inr (Or.inl rfl))) he hRe
        fun hit m3 hm3 hhit => ?_; dsimp only
      by_cases hh2 : hit = 2#64
      · rw [ite_eq_left hh2]
        exact msFail hs.inv hm3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H1 m4 hext1 hm4 =>
          hOnErr ec H1 m4 (msStep_of_heapExt hext1) hm4
      · rw [ite_eq_right hh2]
        by_cases hh0 : hit ≠ 0#64
        · rw [ite_eq_left hh0]
          obtain ⟨hitE, hhitE⟩ := hhit hh0 hh2
          ecallC hs.inv.inc_ok hm3 (liveExprIn_liveObjAtH hhitE) fun H1 m4 hext1 hm4 =>
            msRecDepthExit hs.inv hm4 fun m5 hm5 =>
              hQ true hit 0#32 H1 m5 (msStep_of_heapExt hext1)
                (by simpa using hs.inv.inv_mono (Nat.le_of_lt hk1Lt) hm5) fun _ =>
                  ⟨k1, hk1Lt, hm5, hitE, liveExprIn_mono hext1.1 hhitE⟩
        · rw [ite_eq_right hh0]; exact hDisp m3 hm3
  by_cases heasy : tag = 0#32 ∨ tag = 3#32 ∨ tag = 2#32 ∨ tag = 7#32 ∨ tag = 4#32 ∨
      tag = 6#32 ∨ tag = 9#32
  · rw [ite_eq_left heasy]; exact hRetE m0 hm0
  · rw [ite_eq_right heasy]
    by_cases ht10 : tag = 10#32
    · rw [ite_eq_left ht10]; obtain ⟨md, chE, rfl⟩ := h10 ht10
      refine cgetMData1 hs.inv hm0 he hRe fun inner hRin hin => ?_
      refine cCall_fullRec_fn (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M))
        (lkTcFullRecMod_mem_whnfRem hmem)
        (hpf.cut.whnfCoreCached_ok (Nat.le_refl k1) hm0 hin hRin
          fun ok r err H1 m1 hst1 hm1 hres => ?_)
      exact msRecDepthExit hs.inv hm1 fun m2 hm2 =>
        hQ ok r err H1 m2 hst1 (hs.inv.inv_mono (Nat.le_of_lt hk1Lt) hm2) fun hok =>
          let ⟨_, _, _, rE, hrE⟩ := hres hok; ⟨k1, hk1Lt, by simpa [hok] using hm2, rE, hrE⟩
    · rw [ite_eq_right ht10]
      by_cases ht1 : tag = 1#32
      · rw [ite_eq_left ht1]
        ecallC hs.vl.lctxIsLetFvar_ok hm0 he fun il m1 hm1 => ?_; dsimp only
        by_cases hil0 : il = 0#32
        · rw [ite_eq_left hil0]; exact hRetE m1 hm1
        · rw [ite_eq_right hil0]; exact hAfterEasy m1 hm1 (Or.inl ht1)
      · rw [ite_eq_right ht1]
        refine hAfterEasy m0 hm0 ?_
        rcases hExh with hExh | hLet
        · rcases hExh with h | h | h | h | h | h | h | h | h | h | h
          · exact absurd (Or.inl h) heasy
          · exact absurd (Or.inr (Or.inl h)) heasy
          · exact absurd (Or.inr (Or.inr (Or.inl h))) heasy
          · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl h)))) heasy
          · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) heasy
          · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) heasy
          · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))) heasy
          · exact absurd h ht10
          · exact absurd h ht1
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr hLet))

/-! ## 4. Rank-0 Fuel Cut 3: `lean__tc_is_def_eq_core` -/

private theorem msDefEqCore_fallbacks {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {H H7 H8 R A F d k k1 tN sN tNE sNE m1 m10 Q} (hk1Lt : k1 < k)
    (hpf : TcMemSafeAt R_env rt tc M invMs Γext k1)
    (hm1 : invMs H R A F d k1 m1) (hst07 : MsStep R_env R H H7)
    (htNE : LiveExprIn H7 tN tNE) (hsNE : LiveExprIn H7 sN sNE)
    (hCl : ∀ ok eq ec H8 m9, MsStep R_env R H H8 →
      invMs H8 (rcAdd1 (rcAdd1 R tN) sN) A F d k1 m9 →
      leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
        rt tc tN sN Q (ok, eq, ec, ()) m9)
    (hst78 : MsStep R_env (rcAdd1 (rcAdd1 R tN) sN) H7 H8)
    (hm10 : invMs H8 (rcAdd1 (rcAdd1 R tN) sN) A F d k1 m10) :
    leanTcDefEqCoreFallbacks (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
      rt tc tN sN Q m10 := by
  have hmem : lean__tc_is_def_eq_core ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mlistC
  have hmemWC : lk_tc_whnf_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  dsimp only [leanTcDefEqCoreFallbacks]
  have hst08 := msStep_trans_inv hs.inv hm1 hst07
    (msStep_weaken_add1 (msStep_weaken_add1 hst78))
  have htN8 := liveExprIn_msStep hst78
    (rcReachMs_add1 (rcReachMs_self_add1 R_env R H7 tN)) htNE
  have hsN8 := liveExprIn_msStep hst78 (rcReachMs_self_add1 R_env _ H7 sN) hsNE
  refine cCall_fullRec_fn (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M))
    hmemWC (hpf.lkWhnfCore_ok (Nat.le_refl k1) hm10 htN8
      (rcReachMs_add1 (rcReachMs_self_add1 R_env R H8 tN))
      fun tNNRaw H9 m11 hst9 hm11 htNN => ?_)
  have hst09 := msStep_trans_inv hs.inv hm1 hst08
    (msStep_weaken_add1 (msStep_weaken_add1 hst9))
  refine msAdoptTcRes hs.inv hm11
    (fun ec H10 m12 hst10 hm12 => hCl false false ec H10 m12
      (msStep_trans_inv hs.inv hm1 hst09
        (msStep_weaken_add1 (msStep_weaken_add1 hst10))) hm12)
    fun htNN0 hm11' => ?_
  obtain ⟨_, _, _, tNNE, htNNE⟩ := htNN htNN0
  have hsN9 := liveExprIn_msStep hst9 (rcReachMs_self_add1 R_env _ H8 sN) hsN8
  refine cCall_fullRec_fn (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M))
    hmemWC (hpf.lkWhnfCore_ok (Nat.le_refl k1) hm11' hsN9
      (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H9 sN))
      fun sNNRaw H10 m12 hst10 hm12 hsNN => ?_)
  have hst010 := msStep_trans_inv hs.inv hm1 hst09
    (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst10)))
  refine msAdoptTcRes hs.inv hm12
    (fun ec H11 m13 hst11 hm13 => by
      ecallC hs.inv.dec_ok hm13 fun _ H12 m14 hst12 hm14 =>
        hCl false false ec H12 m14 (msStep_trans_inv hs.inv hm1
          (msStep_trans_inv hs.inv hm1 hst010
            (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst11))))
          (msStep_weaken_add1 (msStep_weaken_add1 hst12))) hm14)
    fun hsNN0 hm12' => ?_
  obtain ⟨_, _, _, sNNE, hsNNE⟩ := hsNN hsNN0
  by_cases hchg : tNNRaw ≠ tN ∨ sNNRaw ≠ sN
  · rw [ite_eq_left hchg]
    have htNN10 := liveExprIn_msStep hst10
      (rcReachMs_self_add1 R_env _ H9 tNNRaw) htNNE
    refine cCall_fullRec_fn (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M))
      (lkTcFullRecMod_mem_defEqExt hmem)
      (hpf.cut.isDefEqCore_ok (Nat.le_refl k1) hm12' htNN10
        (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H10 tNNRaw))
        hsNNE (rcReachMs_self_add1 R_env _ H10 sNNRaw)
        fun ok eq err H11 m13 hst11 hm13 => ?_)
    have hst011 := msStep_trans_inv hs.inv hm1 hst010
      (msStep_weaken_add1 (msStep_weaken_add1
        (msStep_weaken_add1 (msStep_weaken_add1 hst11))))
    ecallC hs.inv.dec_ok hm13 fun _ H12 m14 hst12 hm14 => by
      ecallC hs.inv.dec_ok hm14 fun _ H13 m15 hst13 hm15 =>
        hCl ok eq err H13 m15 (msStep_trans_inv hs.inv hm1
          (msStep_trans_inv hs.inv hm1 hst011
            (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst12))))
          (msStep_weaken_add1 (msStep_weaken_add1 hst13))) hm15
  · rw [ite_eq_right hchg]
    ecallC hs.inv.dec_ok hm12' fun _ H11 m13 hst11 hm13 => by
      ecallC hs.inv.dec_ok hm13 fun _ H12 m14 hst12 hm14 => ?_
      have hst812 : MsStep R_env (rcAdd1 (rcAdd1 R tN) sN) H8 H12 :=
        msStep_trans_inv hs.inv hm10 hst9
          (msStep_trans_le hs.inv (rc_le_add1 _ tNNRaw) hm11'
            (msStep_trans_le hs.inv (rc_le_add1 _ tNNRaw) hm11'
              (msStep_weaken_add1 hst10) (msStep_weaken_add1 hst11)) hst12)
      have hst012 := msStep_trans_inv hs.inv hm1 hst08
        (msStep_weaken_add1 (msStep_weaken_add1 hst812))
      have htN12 := liveExprIn_msStep hst812
        (rcReachMs_add1 (rcReachMs_self_add1 R_env R H8 tN)) htN8
      have hsN12 := liveExprIn_msStep hst812
        (rcReachMs_self_add1 R_env _ H8 sN) hsN8
      have hmemApp : lean__tc_is_def_eq_app ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistC)
      refine cCall_fullRec_fn
        (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M))
        hmemApp (hpf.isDefEqApp_ok (Nat.le_refl k1) hm14 htN12
          (rcReachMs_add1 (rcReachMs_self_add1 R_env R H12 tN))
          hsN12 (rcReachMs_self_add1 R_env _ H12 sN)
          fun ok1 a1 err1 H13 m15 hst13 hm15 => ?_)
      have hst013 := msStep_trans_inv hs.inv hm1 hst012
        (msStep_weaken_add1 (msStep_weaken_add1 hst13))
      cases ok1
      · simp only [↓reduceIte]; exact hCl false false err1 H13 m15 hst013 hm15
      · simp only [Bool.true_eq_false, ↓reduceIte]
        cases a1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have htN13 := liveExprIn_msStep hst13
            (rcReachMs_add1 (rcReachMs_self_add1 R_env R H12 tN)) htN12
          have hsN13 := liveExprIn_msStep hst13
            (rcReachMs_self_add1 R_env _ H12 sN) hsN12
          have hmemEE : lean__tc_try_eta_expansion_core ∈ lkTcFullRecMod.fns :=
            lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistC)
          refine cCall_fullRec_fn
            (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M)) hmemEE
            (hpf.tryEtaExp_ok (Nat.le_refl k1) hm15 htN13
              (rcReachMs_add1 (rcReachMs_self_add1 R_env R H13 tN))
              hsN13 (rcReachMs_self_add1 R_env _ H13 sN)
              fun ok2 e1 err2 H14 m16 hst14 hm16 => ?_)
          have hst014 := msStep_trans_inv hs.inv hm1 hst013
            (msStep_weaken_add1 (msStep_weaken_add1 hst14))
          cases ok2
          · simp only [↓reduceIte]; exact hCl false false err2 H14 m16 hst014 hm16
          · simp only [Bool.true_eq_false, ↓reduceIte]
            cases e1
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have htN14 := liveExprIn_msStep hst14
                (rcReachMs_add1 (rcReachMs_self_add1 R_env R H13 tN)) htN13
              have hsN14 := liveExprIn_msStep hst14
                (rcReachMs_self_add1 R_env _ H13 sN) hsN13
              refine cCall_fullRec_fn
                (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M)) hmemEE
                (hpf.tryEtaExp_ok (Nat.le_refl k1) hm16 hsN14
                  (rcReachMs_self_add1 R_env _ H14 sN) htN14
                  (rcReachMs_add1 (rcReachMs_self_add1 R_env R H14 tN))
                  fun ok3 e2 err3 H15 m17 hst15 hm17 => ?_)
              have hst015 := msStep_trans_inv hs.inv hm1 hst014
                (msStep_weaken_add1 (msStep_weaken_add1 hst15))
              cases ok3
              · simp only [↓reduceIte]
                exact hCl false false err3 H15 m17 hst015 hm17
              · simp only [Bool.true_eq_false, ↓reduceIte]
                cases e2
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  have htN15 := liveExprIn_msStep hst15
                    (rcReachMs_add1 (rcReachMs_self_add1 R_env R H14 tN)) htN14
                  have hsN15 := liveExprIn_msStep hst15
                    (rcReachMs_self_add1 R_env _ H14 sN) hsN14
                  have hmemES :
                      lean__tc_try_eta_struct_core ∈ lkTcFullRecMod.fns :=
                    lkTcFullRecMod_mem_defEqExt
                      (by dsimp only [lkTcDefEqExtFns]; mlistC)
                  refine cCall_fullRec_fn
                    (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M)) hmemES
                    (hpf.tryEtaStruct_ok (Nat.le_refl k1) hm17 htN15
                      (rcReachMs_add1 (rcReachMs_self_add1 R_env R H15 tN))
                      hsN15 (rcReachMs_self_add1 R_env _ H15 sN)
                      fun ok4 es1 err4 H16 m18 hst16 hm18 => ?_)
                  have hst016 := msStep_trans_inv hs.inv hm1 hst015
                    (msStep_weaken_add1 (msStep_weaken_add1 hst16))
                  cases ok4
                  · simp only [↓reduceIte]
                    exact hCl false false err4 H16 m18 hst016 hm18
                  · simp only [Bool.true_eq_false, ↓reduceIte]
                    cases es1
                    · simp only [Bool.false_eq_true, ↓reduceIte]
                      have htN16 := liveExprIn_msStep hst16
                        (rcReachMs_add1
                          (rcReachMs_self_add1 R_env R H15 tN)) htN15
                      have hsN16 := liveExprIn_msStep hst16
                        (rcReachMs_self_add1 R_env _ H15 sN) hsN15
                      refine cCall_fullRec_fn
                        (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M))
                        hmemES (hpf.tryEtaStruct_ok (Nat.le_refl k1) hm18 hsN16
                          (rcReachMs_self_add1 R_env _ H16 sN) htN16
                          (rcReachMs_add1 (rcReachMs_self_add1 R_env R H16 tN))
                          fun ok5 es2 err5 H17 m19 hst17 hm19 => ?_)
                      have hst017 := msStep_trans_inv hs.inv hm1 hst016
                        (msStep_weaken_add1 (msStep_weaken_add1 hst17))
                      cases ok5
                      · simp only [↓reduceIte]
                        exact hCl false false err5 H17 m19 hst017 hm19
                      · simp only [Bool.true_eq_false, ↓reduceIte]
                        cases es2
                        · simp only [Bool.false_eq_true, ↓reduceIte]
                          have htN17 := liveExprIn_msStep hst17
                            (rcReachMs_add1 (rcReachMs_self_add1 R_env R H16 tN))
                            htN16
                          have hsN17 := liveExprIn_msStep hst17
                            (rcReachMs_self_add1 R_env _ H16 sN) hsN16
                          have hmemSL : lean__tc_try_string_lit_expansion_core ∈
                              lkTcFullRecMod.fns :=
                            lkTcFullRecMod_mem_core
                              (by dsimp only [lkTcCoreRecFns]; mlistC)
                          refine cCall_fullRec_fn
                            (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M))
                            hmemSL (hpf.tryStrLitExp_ok (Nat.le_refl k1) hm19
                              htN17
                              (rcReachMs_add1
                                (rcReachMs_self_add1 R_env R H17 tN))
                              hsN17 (rcReachMs_self_add1 R_env _ H17 sN)
                              fun ok6 sl1 err6 H18 m20 hst18 hm20 => ?_)
                          have hst018 := msStep_trans_inv hs.inv hm1 hst017
                            (msStep_weaken_add1 (msStep_weaken_add1 hst18))
                          cases ok6
                          · simp only [↓reduceIte]
                            exact hCl false false err6 H18 m20 hst018 hm20
                          · simp only [Bool.true_eq_false, ↓reduceIte]
                            by_cases hsl1 : sl1 ≠ 2#32
                            · rw [ite_eq_left hsl1]
                              exact hCl true (decide (sl1 = 1#32)) 0#32 H18 m20
                                hst018 hm20
                            · rw [ite_eq_right hsl1]
                              have htN18 := liveExprIn_msStep hst18
                                (rcReachMs_add1
                                  (rcReachMs_self_add1 R_env R H17 tN)) htN17
                              have hsN18 := liveExprIn_msStep hst18
                                (rcReachMs_self_add1 R_env _ H17 sN) hsN17
                              refine cCall_fullRec_fn
                                (kBudget_sub1_fuel hk1Lt (by decide)
                                  (Nat.zero_le M)) hmemSL
                                (hpf.tryStrLitExp_ok (Nat.le_refl k1) hm20 hsN18
                                  (rcReachMs_self_add1 R_env _ H18 sN) htN18
                                  (rcReachMs_add1
                                    (rcReachMs_self_add1 R_env R H18 tN))
                                  fun ok7 sl2 err7 H19 m21 hst19 hm21 => ?_)
                              have hst019 := msStep_trans_inv hs.inv hm1 hst018
                                (msStep_weaken_add1 (msStep_weaken_add1 hst19))
                              cases ok7
                              · simp only [↓reduceIte]
                                exact hCl false false err7 H19 m21 hst019 hm21
                              · simp only [Bool.true_eq_false, ↓reduceIte]
                                by_cases hsl2 : sl2 ≠ 2#32
                                · rw [ite_eq_left hsl2]
                                  exact hCl true (decide (sl2 = 1#32)) 0#32 H19
                                    m21 hst019 hm21
                                · rw [ite_eq_right hsl2]
                                  have hmemUL : lean__tc_is_def_eq_unit_like ∈
                                      lkTcFullRecMod.fns :=
                                    lkTcFullRecMod_mem_core
                                      (by dsimp only [lkTcCoreRecFns]; mlistC)
                                  exact cCall_fullRec_fn
                                    (kBudget_sub1_fuel hk1Lt (by decide)
                                      (Nat.zero_le M)) hmemUL
                                    (hpf.isDefEqUnitLike_ok (Nat.le_refl k1) hm21
                                      (liveExprIn_msStep hst19
                                        (rcReachMs_add1
                                          (rcReachMs_self_add1 R_env R H18 tN))
                                        htN18)
                                      (rcReachMs_add1
                                        (rcReachMs_self_add1 R_env R H19 tN))
                                      (liveExprIn_msStep hst19
                                        (rcReachMs_self_add1 R_env _ H18 sN)
                                        hsN18)
                                      (rcReachMs_self_add1 R_env _ H19 sN)
                                      fun ok8 u8 err8 H20 m22 hst20 hm22 =>
                                        hCl ok8 u8 err8 H20 m22
                                          (msStep_trans_inv hs.inv hm1 hst019
                                            (msStep_weaken_add1
                                              (msStep_weaken_add1 hst20))) hm22)
                        · simp only [↓reduceIte]
                          exact hCl true true 0#32 H17 m19 hst017 hm19
                    · simp only [↓reduceIte]
                      exact hCl true true 0#32 H16 m18 hst016 hm18
                · simp only [↓reduceIte]
                  exact hCl true true 0#32 H15 m17 hst015 hm17
            · simp only [↓reduceIte]
              exact hCl true true 0#32 H14 m16 hst014 hm16
        · simp only [↓reduceIte]
          exact hCl true true 0#32 H13 m15 hst013 hm15

theorem msFuelCut_isDefEqCore {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k t s tE sE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (ht : LiveExprIn H t tE) (hRt : RcReachMs R_env R H t)
    (hsE : LiveExprIn H s sE) (hRs : RcReachMs R_env R H s)
    (hQ : ∀ ok eq err H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 0 0) "lean__tc_is_def_eq_core" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_is_def_eq_core ∈ lkTcDefEqExtFns := by dsimp only [lkTcDefEqExtFns]; mlistC
  have hpos := kBudget_pos M k 0 0
  rw [show kBudget M k 0 0 = (kBudget M k 0 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_defEqExt_intro (fn := lean__tc_is_def_eq_core) hmem ?_
  change leanTcIsDefEqCoreSpec _ (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcIsDefEqCoreSpec]
  refine msScopedRecDepthEnter hs.inv hm
    (fun H1 m1 hext1 hm1 => msErrCode hs.inv hm1 fun ec H2 m2 hext2 hm2 =>
      hQ false false ec H2 m2 (msStep_of_heapExt (hext1.trans hext2)) hm2)
    fun k1 m0 hk1Lt hm0 => ?_
  have hpf := hprev k1 (Nat.lt_of_lt_of_le hk1Lt hk)
  have hExitRet : ∀ ok eq err H1 m1, MsStep R_env R H H1 → invMs H1 R A F d k1 m1 →
      scopedRecDepthExit tc (fun m' => Q (ok, eq, err, ()) m') m1 := fun ok eq err H1 m1 hst hm1 =>
    msRecDepthExit hs.inv hm1 fun m2 hm2 =>
      hQ ok eq err H1 m2 hst (hs.inv.inv_mono (Nat.le_of_lt hk1Lt) hm2)
  ecallC hs.inv.syncEnv_ok hm0 fun m1 hm1 => ?_
  have hmemQ : lean__tc_quick_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M)) hmemQ
    (hpf.quickIsDefEq_ok (Nat.le_refl k1) hm1 ht hRt hsE hRs fun ok r err H1 m2 hst1 hm2 => ?_)
  cases ok
  · simp only [↓reduceIte]; exact hExitRet false false err H1 m2 hst1 hm2
  · simp only [Bool.true_eq_false, ↓reduceIte]
    by_cases hr2 : r ≠ 2#32
    · rw [ite_eq_left hr2]; exact hExitRet true (decide (r = 1#32)) 0#32 H1 m2 hst1 hm2
    · rw [ite_eq_right hr2]
      have hAfterBool : ∀ H2 m3, MsStep R_env R H H2 → invMs H2 R A F d k1 m3 →
          leanTcDefEqCoreAfterBool (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
            rt tc t s Q m3 := by
        intro H2 m3 hst02 hm3
        dsimp only [leanTcDefEqCoreAfterBool]
        have ht2 := liveExprIn_msStep hst02 hRt ht
        have hRt2 := rcReach_step_inv hs.inv hm1 hst02 hRt
        have hs2 := liveExprIn_msStep hst02 hRs hsE
        have hRs2 := rcReach_step_inv hs.inv hm1 hst02 hRs
        have hmemPI : lean__tc_is_def_eq_proof_irrel ∈ lkTcFullRecMod.fns :=
          lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
        refine cCall_fullRec_fn (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M)) hmemPI
          (hpf.isDefEqProofIrrel_ok (Nat.le_refl k1) hm3 ht2 hRt2 hs2 hRs2
            fun okP piR errP H3 m4 hst3 hm4 => ?_)
        have hst03 := msStep_trans_inv hs.inv hm1 hst02 hst3
        cases okP
        · simp only [↓reduceIte]; exact hExitRet false false errP H3 m4 hst03 hm4
        · simp only [Bool.true_eq_false, ↓reduceIte]
          by_cases hpi2 : piR ≠ 2#32
          · rw [ite_eq_left hpi2]; exact hExitRet true (decide (piR = 1#32)) 0#32 H3 m4 hst03 hm4
          · rw [ite_eq_right hpi2]
            have ht3 := liveExprIn_msStep hst03 hRt ht
            have hRt3 := rcReach_step_inv hs.inv hm1 hst03 hRt
            have hmemWC : lk_tc_whnf_core ∈ lkTcFullRecMod.fns :=
              lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
            refine cCall_fullRec_fn (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M)) hmemWC
              (hpf.lkWhnfCore_ok (Nat.le_refl k1) hm4 ht3 hRt3
                fun tN0Raw H4 m5 hst4 hm5 htN0 => ?_)
            have hst04 := msStep_trans_inv hs.inv hm1 hst03 hst4
            refine msAdoptTcRes hs.inv hm5
              (fun ec H5 m6 hst5 hm6 =>
                hExitRet false false ec H5 m6 (msStep_trans_inv hs.inv hm1 hst04 hst5) hm6)
              fun ht00 hm5' => ?_
            obtain ⟨_, _, _, tN0E, htN0E⟩ := htN0 ht00
            have hs4 := liveExprIn_msStep hst04 hRs hsE
            have hRs4 := rcReachMs_add1 (x := tN0Raw) (rcReach_step_inv hs.inv hm1 hst04 hRs)
            refine cCall_fullRec_fn (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M)) hmemWC
              (hpf.lkWhnfCore_ok (Nat.le_refl k1) hm5' hs4 hRs4
                fun sN0Raw H5 m6 hst5 hm6 hsN0 => ?_)
            have hst05 := msStep_trans_inv hs.inv hm1 hst04 (msStep_weaken_add1 hst5)
            refine msAdoptTcRes hs.inv hm6
              (fun ec H6 m7 hst6 hm7 => by
                ecallC hs.inv.dec_ok hm7 fun _ H7 m8 hst7 hm8 =>
                  hExitRet false false ec H7 m8 (msStep_trans_inv hs.inv hm1
                    (msStep_trans_inv hs.inv hm1 hst05 (msStep_weaken_add1 hst6)) hst7) hm8)
              fun hs00 hm6' => ?_
            obtain ⟨_, _, _, sN0E, hsN0E⟩ := hsN0 hs00
            have htN0_5 := liveExprIn_msStep hst5 (rcReachMs_self_add1 R_env R H4 tN0Raw) htN0E
            let doDeltaK := fun (tN, sN, dSt, dErr, ()) m4 =>
              cDec1N (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) rt 4 (fun m5 =>
                if dErr ≠ 0#32 then
                  leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
                    rt tc tN sN Q (false, false, dErr, ()) m5
                else if dSt ≠ 2#32 then
                  leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
                    rt tc tN sN Q (true, decide (dSt = 1#32), 0#32, ()) m5
                else leanTcDefEqCoreAfterDelta (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
                  rt tc tN sN Q m5) m4
            have hDoDelta : ∀ H6 m7, MsStep R_env (rcAdd1 (rcAdd1 R tN0Raw) sN0Raw) H5 H6 →
                invMs H6 (rcAdd1 (rcAdd1 R tN0Raw) sN0Raw) A F d k1 m7 →
                cCall (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) "lean__tc_lazy_delta_reduction"
                  t4 tDeltaRes (rt, tc, tN0Raw, sN0Raw, ()) doDeltaK m7 := by
              intro H6 m7 hst56 hm7
              have hst06 := msStep_trans_inv hs.inv hm1 hst05
                (msStep_weaken_add1 (msStep_weaken_add1 hst56))
              have hmemLD : lean__tc_lazy_delta_reduction ∈ lkTcFullRecMod.fns :=
                lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistC)
              refine cCall_fullRec_fn (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M)) hmemLD
                (hpf.lazyDelta_ok (Nat.le_refl k1) hm7
                  (liveExprIn_msStep hst56 (rcReachMs_add1 (rcReachMs_self_add1 R_env R H5 tN0Raw))
                    htN0_5)
                  (liveExprIn_msStep hst56 (rcReachMs_self_add1 R_env _ H5 sN0Raw) hsN0E)
                  fun tN sN dSt dErr H7 m8 hst7 hm8 htNsN => ?_)
              obtain ⟨tNE, sNE, htNE, hsNE⟩ := htNsN
              have hst07 := msStep_trans_inv hs.inv hm1 hst06 hst7
              have hCl : ∀ ok eq ec H8 m9, MsStep R_env R H H8 →
                  invMs H8 (rcAdd1 (rcAdd1 R tN) sN) A F d k1 m9 →
                  leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
                    rt tc tN sN Q (ok, eq, ec, ()) m9 := by
                intro ok eq ec H8 m9 hst08 hm9
                dsimp only [leanTcDefEqCoreClean]
                refine msDec1N hs.inv 2 hm9 fun m10 hm10 => ?_
                have hm10c := hs.inv.inv_R_eq (rcAdd1_comm_c R tN sN) hm10
                ecallC hs.inv.dec_ok hm10c fun _ H9 m11 hst9 hm11 => by
                  ecallC hs.inv.dec_ok hm11 fun _ H10 m12 hst10 hm12 =>
                    msDec1N hs.inv 2 hm12 fun m13 hm13 =>
                      hExitRet ok eq ec H10 m13 (msStep_trans_inv hs.inv hm1
                        (msStep_trans_inv hs.inv hm1 hst08 (msStep_weaken_add1 hst9)) hst10) hm13
              refine msDec1N hs.inv 4 hm8 fun m9 hm9 => ?_
              by_cases hde0 : dErr ≠ 0#32
              · rw [ite_eq_left hde0]; exact hCl false false dErr H7 m9 hst07 hm9
              · rw [ite_eq_right hde0]
                by_cases hds2 : dSt ≠ 2#32
                · rw [ite_eq_left hds2]
                  exact hCl true (decide (dSt = 1#32)) 0#32 H7 m9 hst07 hm9
                · rw [ite_eq_right hds2]; dsimp only [leanTcDefEqCoreAfterDelta]
                  obtain ⟨⟨R1a, h1a⟩, _, ⟨R3a, h3a⟩, _⟩ := hs.inv.inv_ptrs hm9
                  refine ⟨st, R1a, h1a, pool, R3a, h3a, ?_⟩
                  have hFb : ∀ H8 m10, MsStep R_env (rcAdd1 (rcAdd1 R tN) sN) H7 H8 →
                      invMs H8 (rcAdd1 (rcAdd1 R tN) sN) A F d k1 m10 →
                      leanTcDefEqCoreFallbacks (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
                        rt tc tN sN Q m10 := fun H8 m10 hst78 hm10 =>
                    msDefEqCore_fallbacks hs hk1Lt hpf hm1 hst07 htNE hsNE hCl hst78 hm10
                  let chkProjP (m10 : Mem 64) : Prop :=
                    cTag (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) tN (fun tt m2 =>
                      if tt ≠ 11#32 then
                        leanTcDefEqCoreFallbacks (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
                          rt tc tN sN Q m2
                      else cTag (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) sN (fun ts m3 =>
                        if ts ≠ 11#32 then
                          leanTcDefEqCoreFallbacks (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
                            rt tc tN sN Q m3
                        else cGet (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) tN 0#32 (fun tn =>
                          cGet (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) sN 0#32 (fun sn =>
                          mNameEq (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) pool tn sn
                            (fun neq m4 =>
                              if neq = false then
                                leanTcDefEqCoreFallbacks
                                  (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) rt tc tN sN Q m4
                              else cGet (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) tN 1#32
                                (fun ti =>
                                cGet (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) sN 1#32
                                  (fun si =>
                                  cCall1 (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) "lk_nat_beq"
                                    t3 i64 (pool, ti, si, ()) (fun ib m5 =>
                                    if ib = 0#64 then
                                      leanTcDefEqCoreFallbacks
                                        (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
                                        rt tc tN sN Q m5
                                    else cGet (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) tN 2#32
                                      (fun te =>
                                      cGet (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) sN 2#32
                                        (fun se =>
                                        cGet (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) tN 0#32
                                          (fun sn2 =>
                                          cGet (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) tN 1#32
                                            (fun ti2 =>
                                            cCall (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
                                              "lean__tc_lazy_delta_proj_reduction" t6 tExpB
                                              (rt, tc, te, se, sn2, ti2, ())
                                              (fun (ok, pr, err, ()) m6 =>
                                                if ok = false then
                                                  leanTcDefEqCoreClean
                                                    (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
                                                    rt tc tN sN Q (false, false, err, ()) m6
                                                else if pr = true then
                                                  leanTcDefEqCoreClean
                                                    (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
                                                    rt tc tN sN Q (true, true, 0#32, ()) m6
                                                else leanTcDefEqCoreFallbacks
                                                  (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
                                                  rt tc tN sN Q m6))))) m5))) m4))) m3) m2) m10
                  have hChkProj : ∀ m10, invMs H7 (rcAdd1 (rcAdd1 R tN) sN) A F d k1 m10 →
                      chkProjP m10 := by
                    intro m10 hm10
                    ecallC hs.inv.tag_expr_ok hm10 htNE fun tt _ _ _ _ _ _ _ _ _ _ _ h11t _ => ?_
                    dsimp only
                    by_cases htt11 : tt ≠ 11#32
                    · rw [ite_eq_left htt11]; exact hFb H7 m10 (msStep_refl _ _ H7) hm10
                    · rw [ite_eq_right htt11]
                      obtain ⟨sn1, idx1, pe1, rfl⟩ := h11t (Decidable.of_not_not htt11)
                      ecallC hs.inv.tag_expr_ok hm10 hsNE fun ts _ _ _ _ _ _ _ _ _ _ _ h11s _ => ?_
                      dsimp only
                      by_cases hts11 : ts ≠ 11#32
                      · rw [ite_eq_left hts11]; exact hFb H7 m10 (msStep_refl _ _ H7) hm10
                      · rw [ite_eq_right hts11]
                        obtain ⟨sn2, idx2, pe2, rfl⟩ := h11s (Decidable.of_not_not hts11)
                        refine cgetProj0 hs.inv hm10 htNE
                          (rcReachMs_add1 (rcReachMs_self_add1 R_env R H7 tN)) fun tn _ htn => ?_
                        refine cgetProj0 hs.inv hm10 hsNE (rcReachMs_self_add1 R_env _ H7 sN)
                          fun sn _ hsn => ?_
                        refine msNameEq hs hm10 htn hsn fun neq => ?_
                        cases neq
                        · simp only [↓reduceIte]; exact hFb H7 m10 (msStep_refl _ _ H7) hm10
                        · simp only [Bool.true_eq_false, ↓reduceIte]
                          refine cgetProj1 hs.inv hm10 htNE
                            (rcReachMs_add1 (rcReachMs_self_add1 R_env R H7 tN)) fun ti _ hti => ?_
                          refine cgetProj1 hs.inv hm10 hsNE (rcReachMs_self_add1 R_env _ H7 sN)
                            fun si _ hsi => ?_
                          ecallC hs.expr.natBeq_ok hm10 hti hsi fun ib => ?_; dsimp only
                          by_cases hib0 : ib = 0#64
                          · rw [ite_eq_left hib0]; exact hFb H7 m10 (msStep_refl _ _ H7) hm10
                          · rw [ite_eq_right hib0]
                            refine cgetProj2 hs.inv hm10 htNE
                              (rcReachMs_add1 (rcReachMs_self_add1 R_env R H7 tN))
                              fun te hRte hte => ?_
                            refine cgetProj2 hs.inv hm10 hsNE (rcReachMs_self_add1 R_env _ H7 sN)
                              fun se hRse hse => ?_
                            refine cgetProj0 hs.inv hm10 htNE
                              (rcReachMs_add1 (rcReachMs_self_add1 R_env R H7 tN))
                              fun sn2P hRsn2 hsn2 => ?_
                            refine cgetProj1 hs.inv hm10 htNE
                              (rcReachMs_add1 (rcReachMs_self_add1 R_env R H7 tN))
                              fun ti2 hRti2 hti2 => ?_
                            have hmemDP : lean__tc_lazy_delta_proj_reduction ∈ lkTcFullRecMod.fns :=
                              lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistC)
                            refine cCall_fullRec_fn
                              (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M)) hmemDP
                              (msRank5_lazyDeltaProj hs hpf.cut
                                (fun fl' hlt =>
                                  hprev fl' (Nat.lt_trans hlt (Nat.lt_of_lt_of_le hk1Lt hk)))
                                (Nat.le_refl k1) hm10 hte hRte hse hRse hsn2 hRsn2 hti2 hRti2
                                fun okP pr errP H8 m11 hst8 hm11 => ?_)
                            cases okP
                            · simp only [↓reduceIte]
                              exact hCl false false errP H8 m11 (msStep_trans_inv hs.inv hm1 hst07
                                (msStep_weaken_add1 (msStep_weaken_add1 hst8))) hm11
                            · simp only [Bool.true_eq_false, ↓reduceIte]
                              cases pr
                              · simp only [Bool.false_eq_true, ↓reduceIte]
                                exact hFb H8 m11 hst8 hm11
                              · simp only [↓reduceIte]
                                exact hCl true true 0#32 H8 m11 (msStep_trans_inv hs.inv hm1 hst07
                                  (msStep_weaken_add1 (msStep_weaken_add1 hst8))) hm11
                  let chkFvarP (m10 : Mem 64) : Prop :=
                    cTag (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) tN (fun tt m2 =>
                      if tt ≠ 1#32 then chkProjP m2
                      else cTag (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) sN (fun ts m3 =>
                        if ts ≠ 1#32 then chkProjP m3
                        else cGet (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) tN 0#32 (fun tn =>
                          cGet (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) sN 0#32 (fun sn =>
                          mNameEq (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) pool tn sn
                            (fun neq m4 =>
                              if neq = true then
                                leanTcDefEqCoreClean (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
                                  rt tc tN sN Q (true, true, 0#32, ()) m4
                              else chkProjP m4))) m3) m2) m10
                  have hChkFvar : ∀ m10, invMs H7 (rcAdd1 (rcAdd1 R tN) sN) A F d k1 m10 →
                      chkFvarP m10 := by
                    intro m10 hm10
                    ecallC hs.inv.tag_expr_ok hm10 htNE fun tt _ h1t _ _ _ _ _ _ _ _ _ _ _ => ?_
                    dsimp only
                    by_cases htt1 : tt ≠ 1#32
                    · rw [ite_eq_left htt1]; exact hChkProj m10 hm10
                    · rw [ite_eq_right htt1]; obtain ⟨id1, rfl⟩ := h1t (Decidable.of_not_not htt1)
                      ecallC hs.inv.tag_expr_ok hm10 hsNE fun ts _ h1s _ _ _ _ _ _ _ _ _ _ _ => ?_
                      dsimp only
                      by_cases hts1 : ts ≠ 1#32
                      · rw [ite_eq_left hts1]; exact hChkProj m10 hm10
                      · rw [ite_eq_right hts1]; obtain ⟨id2, rfl⟩ := h1s (Decidable.of_not_not hts1)
                        ecallC hs.inv.ctorGet_fvar_ok hm10 htNE
                          (rcReachMs_add1 (rcReachMs_self_add1 R_env R H7 tN)) fun tn htn => ?_
                        ecallC hs.inv.ctorGet_fvar_ok hm10 hsNE (rcReachMs_self_add1 R_env _ H7 sN)
                          fun sn hsn => ?_
                        refine msNameEq hs hm10 htn hsn fun neq => ?_
                        cases neq
                        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hChkProj m10 hm10
                        · simp only [↓reduceIte]; exact hCl true true 0#32 H7 m10 hst07 hm10
                  ecallC hs.inv.tag_expr_ok hm9 htNE fun tt _ _ _ _ h4t _ _ _ _ _ _ _ _ => ?_
                  dsimp only
                  by_cases htt4 : tt ≠ 4#32
                  · rw [ite_eq_left htt4]; exact hChkFvar m9 hm9
                  · rw [ite_eq_right htt4]; obtain ⟨n1, u1, rfl⟩ := h4t (Decidable.of_not_not htt4)
                    ecallC hs.inv.tag_expr_ok hm9 hsNE fun ts _ _ _ _ h4s _ _ _ _ _ _ _ _ => ?_
                    dsimp only
                    by_cases hts4 : ts ≠ 4#32
                    · rw [ite_eq_left hts4]; exact hChkFvar m9 hm9
                    · rw [ite_eq_right hts4]
                      obtain ⟨n2, u2, rfl⟩ := h4s (Decidable.of_not_not hts4)
                      refine cgetConst0 hs.inv hm9 htNE
                        (rcReachMs_add1 (rcReachMs_self_add1 R_env R H7 tN)) fun tn _ htn => ?_
                      refine cgetConst0 hs.inv hm9 hsNE (rcReachMs_self_add1 R_env _ H7 sN)
                        fun sn _ hsn => ?_
                      refine msNameEq hs hm9 htn hsn fun neq => ?_
                      cases neq
                      · simp only [↓reduceIte]; exact hChkFvar m9 hm9
                      · simp only [Bool.true_eq_false, ↓reduceIte]
                        refine cgetConst1 hs.inv hm9 htNE
                          (rcReachMs_add1 (rcReachMs_self_add1 R_env R H7 tN))
                          fun tl hRtl htl => ?_
                        refine cgetConst1 hs.inv hm9 hsNE (rcReachMs_self_add1 R_env _ H7 sN)
                          fun sl hRsl hsl => ?_
                        refine msLevelListEquiv hs hm9 htl hRtl hsl hRsl
                          (fun ec H8 m10 hst8 hm10 => hCl false false ec H8 m10
                            (msStep_trans_inv hs.inv hm1 hst07
                              (msStep_weaken_add1 (msStep_weaken_add1 hst8))) hm10)
                          fun leq H8 m10 hst8 hm10 => ?_
                        cases leq
                        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hFb H8 m10 hst8 hm10
                        · simp only [↓reduceIte]
                          exact hCl true true 0#32 H8 m10 (msStep_trans_inv hs.inv hm1 hst07
                            (msStep_weaken_add1 (msStep_weaken_add1 hst8))) hm10
            by_cases hchg : tN0Raw ≠ t ∨ sN0Raw ≠ s
            · rw [ite_eq_left hchg]
              refine cCall_fullRec_fn (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M)) hmemQ
                (hpf.quickIsDefEq_ok (Nat.le_refl k1) hm6' htN0_5
                  (rcReachMs_add1 (rcReachMs_self_add1 R_env R H5 tN0Raw))
                  hsN0E (rcReachMs_self_add1 R_env _ H5 sN0Raw)
                  fun okQ qr errQ H6 m7 hst6 hm7 => ?_)
              have hst06 := msStep_trans_inv hs.inv hm1 hst05
                (msStep_weaken_add1 (msStep_weaken_add1 hst6))
              cases okQ
              · simp only [↓reduceIte]
                have hm7c := hs.inv.inv_R_eq (rcAdd1_comm_c R tN0Raw sN0Raw) hm7
                ecallC hs.inv.dec_ok hm7c fun _ H7 m8 hst7 hm8 => by
                  ecallC hs.inv.dec_ok hm8 fun _ H8 m9 hst8 hm9 =>
                    msDec1N hs.inv 2 hm9 fun m10 hm10 =>
                      hExitRet false false errQ H8 m10 (msStep_trans_inv hs.inv hm1
                        (msStep_trans_inv hs.inv hm1 hst06 (msStep_weaken_add1 hst7)) hst8) hm10
              · simp only [Bool.true_eq_false, ↓reduceIte]
                by_cases hqr2 : qr ≠ 2#32
                · rw [ite_eq_left hqr2]
                  have hm7c := hs.inv.inv_R_eq (rcAdd1_comm_c R tN0Raw sN0Raw) hm7
                  ecallC hs.inv.dec_ok hm7c fun _ H7 m8 hst7 hm8 => by
                    ecallC hs.inv.dec_ok hm8 fun _ H8 m9 hst8 hm9 =>
                      msDec1N hs.inv 2 hm9 fun m10 hm10 =>
                        hExitRet true (decide (qr = 1#32)) 0#32 H8 m10 (msStep_trans_inv hs.inv hm1
                          (msStep_trans_inv hs.inv hm1 hst06 (msStep_weaken_add1 hst7)) hst8) hm10
                · rw [ite_eq_right hqr2]; exact hDoDelta H6 m7 hst6 hm7
            · rw [ite_eq_right hchg]; exact hDoDelta H5 m6 (msStep_refl _ _ H5) hm6'
      let chkBoolP (m3 : Mem 64) : Prop :=
        cCall1 (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) "lk_tc_is_bool_true" t1 i32 (s, ())
          (fun bs m4 =>
            if bs = 0#32 then
              leanTcDefEqCoreAfterBool (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) rt tc t s Q m4
            else cCall1 (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) "lk_tc_whnf" t2 i64
              (tc, t, ()) (fun wtRaw =>
                mAdoptTcRes (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) rt tc wtRaw
                  (fun ec => scopedRecDepthExit tc (fun m' => Q (false, false, ec, ()) m'))
                  (fun wt => cCall1 (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
                    "lk_tc_is_bool_true" t1 i32 (wt, ()) (fun bwt m5 =>
                      if bwt ≠ 0#32 then
                        cDec (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) rt wt
                          (scopedRecDepthExit tc (fun m' => Q (true, true, 0#32, ()) m')) m5
                      else cDec (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1)) rt wt
                        (leanTcDefEqCoreAfterBool (lkTcFullStepPrev Γext (kBudget M k 0 0 - 1))
                          rt tc t s Q) m5))) m4) m3
      have hChkBool : ∀ m3, invMs H1 R A F d k1 m3 → chkBoolP m3 := by
        intro m3 hm3
        ecallC hs.expr.isBoolTrue_ok hm3 (liveExprIn_msStep hst1 hRs hsE) fun bs => ?_; dsimp only
        by_cases hbs0 : bs = 0#32
        · rw [ite_eq_left hbs0]; exact hAfterBool H1 m3 hst1 hm3
        · rw [ite_eq_right hbs0]
          have hmemW : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
            lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
          refine cCall_fullRec_fn (kBudget_sub1_fuel hk1Lt (by decide) (Nat.zero_le M)) hmemW
            (hpf.lkWhnf_ok (Nat.le_refl k1) hm3 (liveExprIn_msStep hst1 hRt ht)
              (rcReach_step_inv hs.inv hm1 hst1 hRt) fun wtRaw H2 m4 hst2 hm4 hwt => ?_)
          have hst02 := msStep_trans_inv hs.inv hm1 hst1 hst2
          refine msAdoptTcRes hs.inv hm4
            (fun ec H3 m5 hst3 hm5 =>
              hExitRet false false ec H3 m5 (msStep_trans_inv hs.inv hm1 hst02 hst3) hm5)
            fun hwt0 hm4' => ?_
          obtain ⟨wtE, hwtE⟩ := hwt hwt0
          ecallC hs.expr.isBoolTrue_ok hm4' hwtE fun bwt => ?_; dsimp only
          by_cases hbwt0 : bwt ≠ 0#32
          · rw [ite_eq_left hbwt0]
            ecallC hs.inv.dec_ok hm4' fun _ H3 m5 hst3 hm5 =>
              hExitRet true true 0#32 H3 m5 (msStep_trans_inv hs.inv hm1 hst02 hst3) hm5
          · rw [ite_eq_right hbwt0]
            ecallC hs.inv.dec_ok hm4' fun _ H3 m5 hst3 hm5 =>
              hAfterBool H3 m5 (msStep_trans_inv hs.inv hm1 hst02 hst3) hm5
      ecallC hs.expr.hasFvar_ok hm2 (liveExprIn_msStep hst1 hRt ht) fun hfv m3 hm3 => ?_; dsimp only
      by_cases hfv0 : hfv ≠ 0#32
      · rw [ite_eq_left hfv0]
        obtain ⟨er, Rer, hmer, _⟩ := hs.inv.inv_eager hm3
        refine ⟨er, Rer, hmer, ?_⟩; dsimp only
        by_cases her : er ≠ 0#32
        · rw [ite_eq_left her]; exact hChkBool m3 hm3
        · rw [ite_eq_right her]; exact hAfterBool H1 m3 hst1 hm3
      · rw [ite_eq_right hfv0]; exact hChkBool m3 hm3

/-! ## 5. Master Mutual Induction (`lkTcFullMemSafe_ind`) & Top-6 Closed `Func.wp` Theorems -/

theorem tcMemSafeAt_of_cut {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl') :
    TcMemSafeAt R_env rt tc M invMs Γext fl where
  cut := hcut
  whnfCore_ok := msRank1_whnfCore hcut
  infer_ok := msRank1_infer hcut
  check_ok := msRank1_check hs.inv hcut
  isDefEq_ok := msRank1_isDefEq hs.inv hcut
  isDefEqOffset_ok := msRank1_isDefEqOffset hs hcut
  inferLit_ok := msRank1_inferLit hs
  inferFvar_ok := msRank1_inferFvar hs
  inferConstant_ok := msRank1_inferConstant hs
  lkWhnfCore_ok := msRank2_lkWhnfCore hs.inv hcut
  lkInfer_ok := msRank2_lkInfer hs.inv hcut
  lkCheck_ok := msRank2_lkCheck hs.inv hcut
  lkIsDefEq_ok := msRank2_lkIsDefEq hs.inv hcut
  whnfFvar_ok := msRank2_whnfFvar hs hcut
  whnf_ok := msRank2_whnf hs hcut hprev
  isDefEqBinding_ok := msRank2_isDefEqBinding hs hcut
  isDefEqApp_ok := msRank2_isDefEqApp hs hcut
  isDefEqArgs_ok := msRank2_isDefEqArgs hs hcut
  lkWhnf_ok := msRank3_lkWhnf hs hcut hprev
  ensureSortCore_ok := msRank3_ensureSortCore hs hcut hprev
  ensurePiCore_ok := msRank3_ensurePiCore hs hcut hprev
  quickIsDefEq_ok := msRank3_quickIsDefEq hs hcut
  lkEnsureSortCore_ok := msRank4_lkEnsureSortCore hs hcut hprev
  lkEnsureSort_ok := msRank5_lkEnsureSort hs hcut hprev
  tryStrLitExp_ok := msRank4_tryStrLitExp hs hcut hprev
  reduceProj_ok := msRank4_reduceProj hs hcut hprev
  reduceNat_ok := msRank4_reduceNat hs hcut hprev
  inferProj_ok := msRank4_inferProj hs hcut hprev
  inferLambda_ok := msRank5_inferLambda hs hcut hprev
  inferPi_ok := msRank5_inferPi hs hcut hprev
  inferApp_ok := msRank5_inferApp hs hcut hprev
  inferLet_ok := msRank5_inferLet hs hcut hprev
  tryEtaStruct_ok := msRank5_tryEtaStruct hs hcut
  lkIsProp_ok := msRank6_lkIsProp hs hcut hprev
  lazyDelta_ok := msRank6_lazyDelta hs hcut hprev
  isDefEqProofIrrel_ok := msRank7_isDefEqProofIrrel hs hcut hprev
  isUnitLike_ok := msRank7_isUnitLike hs hcut hprev
  isDefEqUnitLike_ok := msRank8_isDefEqUnitLike hs hcut hprev
  lkReduceRecursor_ok := msRank9_lkReduceRecursor hs hcut hprev
  tryEtaExp_ok := msRank11_tryEtaExp hs hcut hprev

/-- **Master Pure Memory-Safety Mutual-Induction Theorem (`102/102` cyclic `lkTcFullRecMod`)!**
Terminates cleanly with ZERO UB at ALL fuel budgets `fl : Nat` on ARBITRARY live well-formed
expressions — including ill-typed / rejected terms, OOM, `recD ≥ maxRecD`, and `fl = 0`! -/
theorem lkTcFullMemSafe_ind {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext) :
    ∀ fl : Nat, TcMemSafeAt R_env rt tc M invMs Γext fl := fun fl =>
  Nat.strongRecOn fl fun _ ih =>
    tcMemSafeAt_of_cut hs
      { inferTypeCore_ok := msFuelCut_inferTypeCore hs ih
        whnfCoreCached_ok := msFuelCut_whnfCoreCached hs ih
        isDefEqCore_ok := msFuelCut_isDefEqCore hs ih } ih

/-- Closed `Func.wp` total no-UB memory-safety theorem for compiled `lk_tc_whnf`. -/
theorem lkTcFullRec_whnf_totalMemSafe {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {H R A F d k e eE m Q}
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext) lk_tc_whnf.body
      (tc, e, ()) m Q (fun _ _ _ _ => False) :=
  lkTcFullRecMod_sound_rec Γext lk_tc_whnf
    (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)) (tc, e, ()) m Q _
    (lkTcFullRec_ofModuleRec_fn
      (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC))
      ((lkTcFullMemSafe_ind hs k).lkWhnf_ok (Nat.le_refl k) hm he hRe hQ))

/-- Closed `Func.wp` total no-UB memory-safety theorem for compiled `lk_tc_infer`. -/
theorem lkTcFullRec_infer_totalMemSafe {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {H R A F d k e eE m Q}
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext) lk_tc_infer.body
      (tc, e, ()) m Q (fun _ _ _ _ => False) :=
  lkTcFullRecMod_sound_rec Γext lk_tc_infer
    (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)) (tc, e, ()) m Q _
    (lkTcFullRec_ofModuleRec_fn
      (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC))
      ((lkTcFullMemSafe_ind hs k).lkInfer_ok (Nat.le_refl k) hm he hRe
        fun r H' m' hst hm' hres => hQ r H' m' hst hm' fun hr0 =>
          let ⟨_, _, _, rE, hrE⟩ := hres hr0; ⟨rE, hrE⟩))

/-- Closed `Func.wp` total no-UB memory-safety theorem for compiled `lk_tc_is_def_eq`. -/
theorem lkTcFullRec_isDefEq_totalMemSafe {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {H R A F d k t s tE sE m Q}
    (hm : invMs H R A F d k m) (ht : LiveExprIn H t tE) (hRt : RcReachMs R_env R H t)
    (hsE : LiveExprIn H s sE) (hRs : RcReachMs R_env R H s)
    (hQ : ∀ res H' m', MsStep R_env R H H' → invMs H' R A F d k m' → Q (res, ()) m') :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext) lk_tc_is_def_eq.body
      (tc, t, s, ()) m Q (fun _ _ _ _ => False) :=
  lkTcFullRecMod_sound_rec Γext lk_tc_is_def_eq
    (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)) (tc, t, s, ()) m Q _
    (lkTcFullRec_ofModuleRec_fn
      (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC))
      ((lkTcFullMemSafe_ind hs k).lkIsDefEq_ok (Nat.le_refl k) hm ht hRt hsE hRs hQ))

/-- Closed `Func.wp` total no-UB memory-safety theorem for compiled `lk_tc_check`. -/
theorem lkTcFullRec_check_totalMemSafe {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {H R A F d k e lp eE lps m Q}
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hlp : LiveLpsIn H lp lps) (hRlp : HeapReach H (rcSupp R_env) lp)
    (hQ : ∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext) lk_tc_check.body
      (tc, e, lp, ()) m Q (fun _ _ _ _ => False) :=
  lkTcFullRecMod_sound_rec Γext lk_tc_check
    (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)) (tc, e, lp, ()) m Q _
    (lkTcFullRec_ofModuleRec_fn
      (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC))
      ((lkTcFullMemSafe_ind hs k).lkCheck_ok (Nat.le_refl k) hm he hRe hlp hRlp hQ))

/-- Closed `Func.wp` total no-UB memory-safety theorem for compiled `lk_tc_ensure_sort_core`. -/
theorem lkTcFullRec_ensureSortCore_totalMemSafe {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {H R A F d k e s eE m Q}
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hsL : LkLiveObjAtH H s) (hRs : s = 0#64 ∨ RcReachMs R_env R H s)
    (hQ : ∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
      lk_tc_ensure_sort_core.body (tc, e, s, ()) m Q (fun _ _ _ _ => False) :=
  lkTcFullRecMod_sound_rec Γext lk_tc_ensure_sort_core
    (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)) (tc, e, s, ()) m Q _
    (lkTcFullRec_ofModuleRec_fn
      (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC))
      ((lkTcFullMemSafe_ind hs k).lkEnsureSortCore_ok (Nat.le_refl k) hm he hRe hsL hRs hQ))

/-- Closed `Func.wp` total no-UB memory-safety theorem for compiled `lk_tc_ensure_sort`. -/
theorem lkTcFullRec_ensureSort_totalMemSafe {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {H R A F d k e s eE m Q}
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hsL : LkLiveObjAtH H s) (hRs : s = 0#64 ∨ RcReachMs R_env R H s)
    (hQ : ∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
      lk_tc_ensure_sort.body (tc, e, s, ()) m Q (fun _ _ _ _ => False) :=
  lkTcFullRecMod_sound_rec Γext lk_tc_ensure_sort
    (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)) (tc, e, s, ()) m Q _
    (lkTcFullRec_ofModuleRec_fn
      (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC))
      ((lkTcFullMemSafe_ind hs k).lkEnsureSort_ok (Nat.le_refl k) hm he hRe hsL hRs hQ))

/-- Closed `Func.wp` total no-UB memory-safety theorem for compiled `lk_tc_is_prop`. -/
theorem lkTcFullRec_isProp_totalMemSafe {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {H R A F d k e eE m Q}
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ res H' m', MsStep R_env R H H' → invMs H' R A F d k m' → Q (res, ()) m') :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext) lk_tc_is_prop.body
      (tc, e, ()) m Q (fun _ _ _ _ => False) :=
  lkTcFullRecMod_sound_rec Γext lk_tc_is_prop
    (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)) (tc, e, ()) m Q _
    (lkTcFullRec_ofModuleRec_fn
      (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC))
      ((lkTcFullMemSafe_ind hs k).lkIsProp_ok (Nat.le_refl k) hm he hRe
        fun res H' m' hst hm' _ => hQ res H' m' hst hm'))

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 msFuelCut_inferTypeCore
#assert_std3 msFuelCut_whnfCoreCached
#assert_std3 msFuelCut_isDefEqCore
#assert_std3 tcMemSafeAt_of_cut
#assert_std3 lkTcFullMemSafe_ind
#assert_std3 lkTcFullRec_whnf_totalMemSafe
#assert_std3 lkTcFullRec_infer_totalMemSafe
#assert_std3 lkTcFullRec_isDefEq_totalMemSafe
#assert_std3 lkTcFullRec_check_totalMemSafe
#assert_std3 lkTcFullRec_ensureSortCore_totalMemSafe
#assert_std3 lkTcFullRec_ensureSort_totalMemSafe
#assert_std3 lkTcFullRec_isProp_totalMemSafe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermClose
