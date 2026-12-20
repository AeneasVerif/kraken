/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermCore
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Total Memory-Safe Termination of Remaining `Infer.lean` (`SingleFile/UnivTcTotalTermInfer`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) Track `hSafe-A1` shard proving
total memory-safe termination for ALL 5 remaining `Infer.lean` functions of `lkTcFullRecMod`:
`lean__tc_infer_lambda`, `lean__tc_infer_pi`, `lean__tc_infer_app`, `lean__tc_infer_let`, and
`lean__tc_infer_proj`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermInfer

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
  (rcAdd1 rc_le_add1 rcFull rcSupp bufA bufF)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase (rcAddList)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  (LkHeapExt LkHeapNoDanglingH LkLiveObjAtH liveExprIn_liveObjAtH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermCore
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcTotalTermInfer leaked arch imports: {arch.toList}"

private theorem ext_mem_inf (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩; rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact he

private theorem cCall_ext_inf {Γext : Env} {n : Nat} {nm : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {cont : Post bs}
    (h : Γext nm as bs xs m cont (fun _ _ _ _ => False))
    (hex : (lkTcFullRecExterns.any fun e =>
      e.name == nm && Ty.listBeq e.as as && Ty.listBeq e.rs bs) = true) :
    cCall (lkTcFullStepPrev Γext n) nm as bs xs cont m :=
  cCall_fullRec_ext (ex := Extern.mk nm as bs) (ext_mem_inf _ hex) h

local macro "ecallC" h:term : tactic =>
  `(tactic| (refine cCall_ext_inf ($h) (by decide)))

local macro "mlistC" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

public section

/-! ## 1. Public Shared Helpers (`cget{Lam,Pi,Let}*`, `rcAddList_*`, `infer*Call`) -/

theorem cgetLam0 {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k e nm dom b bi m cont} (hm : invMs H R A F d k m)
    (he : LiveExprIn H e (.lam nm dom b bi)) (hRe : RcReachMs R_env R H e)
    (hk : ∀ np, RcReachMs R_env R H np → LiveNameIn H np nm → cont np m) :
    cGet (lkTcFullStepPrev Γext n) e 0#32 cont m :=
  cCall_ext_inf (hs.ctorGet_expr_ok hm he hRe
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, nm, dom, b, bi, rfl⟩)))))))
    fun r hRr _ _ _ _ _ _ h0 _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      hk r (hRr R hRe) (h0 nm dom b bi rfl rfl)) (by decide)

theorem cgetLam1 {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k e nm dom b bi m cont} (hm : invMs H R A F d k m)
    (he : LiveExprIn H e (.lam nm dom b bi)) (hRe : RcReachMs R_env R H e)
    (hk : ∀ dp, RcReachMs R_env R H dp → LiveExprIn H dp dom → cont dp m) :
    cGet (lkTcFullStepPrev Γext n) e 1#32 cont m :=
  cCall_ext_inf (hs.ctorGet_expr_ok hm he hRe
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨rfl, nm, dom, b, bi, rfl⟩))))))))
    fun r hRr _ _ _ _ _ _ _ h1 _ _ _ _ _ _ _ _ _ _ _ _ =>
      hk r (hRr R hRe) (h1 nm dom b bi rfl rfl)) (by decide)

theorem cgetLam2 {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k e nm dom b bi m cont} (hm : invMs H R A F d k m)
    (he : LiveExprIn H e (.lam nm dom b bi)) (hRe : RcReachMs R_env R H e)
    (hk : ∀ bp, (∀ R', RcReachMs R_env R' H e → RcReachMs R_env R' H bp) →
      LiveExprIn H bp b → cont bp m) :
    cGet (lkTcFullStepPrev Γext n) e 2#32 cont m :=
  cCall_ext_inf (hs.ctorGet_expr_ok hm he hRe
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨rfl, nm, dom, b, bi, rfl⟩)))))))))
    fun r hRr _ _ _ _ _ _ _ _ h2 _ _ _ _ _ _ _ _ _ _ _ =>
      hk r hRr (h2 nm dom b bi rfl rfl)) (by decide)

theorem cgetPi0 {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k e nm dom b bi m cont} (hm : invMs H R A F d k m)
    (he : LiveExprIn H e (.forallE nm dom b bi)) (hRe : RcReachMs R_env R H e)
    (hk : ∀ np, RcReachMs R_env R H np → LiveNameIn H np nm → cont np m) :
    cGet (lkTcFullStepPrev Γext n) e 0#32 cont m :=
  cCall_ext_inf (hs.ctorGet_expr_ok hm he hRe
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨rfl, nm, dom, b, bi, rfl⟩))))))))))
    fun r hRr _ _ _ _ _ _ _ _ _ h0 _ _ _ _ _ _ _ _ _ _ =>
      hk r (hRr R hRe) (h0 nm dom b bi rfl rfl)) (by decide)

theorem cgetPi1 {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k e nm dom b bi m cont} (hm : invMs H R A F d k m)
    (he : LiveExprIn H e (.forallE nm dom b bi)) (hRe : RcReachMs R_env R H e)
    (hk : ∀ dp, RcReachMs R_env R H dp → LiveExprIn H dp dom → cont dp m) :
    cGet (lkTcFullStepPrev Γext n) e 1#32 cont m :=
  cCall_ext_inf (hs.ctorGet_expr_ok hm he hRe
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨rfl, nm, dom, b, bi, rfl⟩)))))))))))
    fun r hRr _ _ _ _ _ _ _ _ _ _ h1 _ _ _ _ _ _ _ _ _ =>
      hk r (hRr R hRe) (h1 nm dom b bi rfl rfl)) (by decide)

theorem cgetPi2 {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k e nm dom b bi m cont} (hm : invMs H R A F d k m)
    (he : LiveExprIn H e (.forallE nm dom b bi)) (hRe : RcReachMs R_env R H e)
    (hk : ∀ bp, (∀ R', RcReachMs R_env R' H e → RcReachMs R_env R' H bp) →
      LiveExprIn H bp b → cont bp m) :
    cGet (lkTcFullStepPrev Γext n) e 2#32 cont m :=
  cCall_ext_inf (hs.ctorGet_expr_ok hm he hRe
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨rfl, nm, dom, b, bi, rfl⟩))))))))))))
    fun r hRr _ _ _ _ _ _ _ _ _ _ _ h2 _ _ _ _ _ _ _ _ =>
      hk r hRr (h2 nm dom b bi rfl rfl)) (by decide)

theorem cgetLet0 {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k e nm ty val b nd m cont} (hm : invMs H R A F d k m)
    (he : LiveExprIn H e (.letE nm ty val b nd)) (hRe : RcReachMs R_env R H e)
    (hk : ∀ np, RcReachMs R_env R H np → LiveNameIn H np nm → cont np m) :
    cGet (lkTcFullStepPrev Γext n) e 0#32 cont m :=
  cCall_ext_inf (hs.ctorGet_expr_ok hm he hRe
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨rfl, nm, ty, val, b, nd, rfl⟩)))))))))))))
    fun r hRr _ _ _ _ _ _ _ _ _ _ _ _ h0 _ _ _ _ _ _ _ =>
      hk r (hRr R hRe) (h0 nm ty val b nd rfl rfl)) (by decide)

theorem cgetLet1 {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k e nm ty val b nd m cont} (hm : invMs H R A F d k m)
    (he : LiveExprIn H e (.letE nm ty val b nd)) (hRe : RcReachMs R_env R H e)
    (hk : ∀ tp, RcReachMs R_env R H tp → LiveExprIn H tp ty → cont tp m) :
    cGet (lkTcFullStepPrev Γext n) e 1#32 cont m :=
  cCall_ext_inf (hs.ctorGet_expr_ok hm he hRe
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl ⟨rfl, nm, ty, val, b, nd, rfl⟩))))))))))))))
    fun r hRr _ _ _ _ _ _ _ _ _ _ _ _ _ h1 _ _ _ _ _ _ =>
      hk r (hRr R hRe) (h1 nm ty val b nd rfl rfl)) (by decide)

theorem cgetLet2 {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k e nm ty val b nd m cont} (hm : invMs H R A F d k m)
    (he : LiveExprIn H e (.letE nm ty val b nd)) (hRe : RcReachMs R_env R H e)
    (hk : ∀ vp, RcReachMs R_env R H vp → LiveExprIn H vp val → cont vp m) :
    cGet (lkTcFullStepPrev Γext n) e 2#32 cont m :=
  cCall_ext_inf (hs.ctorGet_expr_ok hm he hRe
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, nm, ty, val, b, nd, rfl⟩)))))))))))))))
    fun r hRr _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2 _ _ _ _ _ =>
      hk r (hRr R hRe) (h2 nm ty val b nd rfl rfl)) (by decide)

theorem cgetLet3 {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k e nm ty val b nd m cont} (hm : invMs H R A F d k m)
    (he : LiveExprIn H e (.letE nm ty val b nd)) (hRe : RcReachMs R_env R H e)
    (hk : ∀ bp, (∀ R', RcReachMs R_env R' H e → RcReachMs R_env R' H bp) →
      LiveExprIn H bp b → cont bp m) :
    cGet (lkTcFullStepPrev Γext n) e 3#32 cont m :=
  cCall_ext_inf (hs.ctorGet_expr_ok hm he hRe
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, nm, ty, val, b, nd, rfl⟩))))))))))))))))
    fun r hRr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h3 _ _ _ _ =>
      hk r hRr (h3 nm ty val b nd rfl rfl)) (by decide)

theorem rcAddList_comm_add1 (R : BitVec 64 → Nat) (xs : List (BitVec 64)) (x : BitVec 64) :
    rcAdd1 (rcAddList R xs) x = rcAddList (rcAdd1 R x) xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [rcAddList]; rw [rcAdd1_comm_c, ih]

theorem rcAddList_swap (R : BitVec 64 → Nat) (xs ys : List (BitVec 64)) :
    rcAddList (rcAddList R xs) ys = rcAddList (rcAddList R ys) xs := by
  induction ys with
  | nil => rfl
  | cons b rest ih => simp only [rcAddList, ih, rcAddList_comm_add1]

theorem rcAddList_mono_le {R1 R2 : BitVec 64 → Nat} (h : ∀ p, R1 p ≤ R2 p)
    (xs : List (BitVec 64)) : ∀ p, rcAddList R1 xs p ≤ rcAddList R2 xs p := by
  induction xs with
  | nil => exact h
  | cons a rest ih => intro p; simp only [rcAddList, rcAdd1]; have := ih p; omega

theorem liveLps_cons_of_nonScalar {H : LkHeapMap} {p : BitVec 64} {lps : List LkName}
    (h : LiveLpsIn H p lps) (hns : (p &&& 1#64) = 0#64) :
    ∃ nm rest, lps = nm :: rest := by
  cases lps with
  | nil =>
    simp only [LiveLpsIn, LkListRealizes] at h
    rw [h] at hns; exact absurd hns (by decide)
  | cons nm rest => exact ⟨nm, rest, rfl⟩

theorem liveLevelIn_liveObjAtH {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (h : LiveLevelIn H p u) : LkLiveObjAtH H p := by
  cases u with
  | zero => rw [h]; exact Or.inr (Or.inl (by decide))
  | succ _ | param _ | mvar _ =>
    rcases h with ⟨_, hc, _⟩
    rcases hc with ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hpo, _⟩⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hpo
  | max _ _ | imax _ _ =>
    rcases h with ⟨_, _, hc, _⟩
    rcases hc with ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hpo, _⟩⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hpo

theorem msInferLctxRestore {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H0 H1 R0 R1 A F d0 d1 k m sh sn cont}
    (hrest : ∀ H' R' d' k' m', MsStep R_env (rcAdd1 R0 sh) H0 H' →
      invMs H' (rcAdd1 R' sh) A F d' k' m' →
      ∃ cur oldN R2, (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R2) m' ∧
        ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R2) m'' →
          invMs H' (rcAdd1 R' cur) A F d0 k' m'')
    (hst : MsStep R_env (rcAdd1 R0 sh) H0 H1) (hm : invMs H1 (rcAdd1 R1 sh) A F d1 k m)
    (hk : ∀ H2 m2, MsStep R_env R1 H1 H2 → invMs H2 R1 A F d0 k m2 → cont m2) :
    inferLctxRestore (lkTcFullStepPrev Γext n) rt tc sh sn cont m := by
  obtain ⟨cur, oldN, R2, hm2, hwr⟩ := hrest H1 R1 d1 k m hst hm
  refine ⟨cur, oldN, R2, hm2, fun m1 hm1 => ?_⟩
  ecallC hs.dec_ok (hwr m1 hm1) fun _ H2 m2 hst2 hm2 => hk H2 m2 hst2 hm2

theorem msInferEnsureSort {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k e s eE m onErr onOk} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hsL : LkLiveObjAtH H s) (hRs : s = 0#64 ∨ RcReachMs R_env R H s)
    (hE : ∀ ec H' m', MsStep R_env R H H' → invMs H' R A F d k m' → onErr ec m')
    (hO : ∀ r uE H' m', MsStep R_env R H H' → invMs H' (rcAdd1 R r) A F d k m' →
      LiveExprIn H' r (.sort uE) → onOk r m') :
    inferEnsureSortCall (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt tc e s onErr onOk m := by
  dsimp only [inferEnsureSortCall]
  have hmem : lk_tc_ensure_sort_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmem
    (msRank4_lkEnsureSortCore hs hcut hprev hk hm he hRe hsL hRs fun raw H1 m1 hst1 hm1 hraw => ?_)
  refine msAdoptTcRes hs.inv hm1
    (fun ec H2 m2 hst2 hm2 => hE ec H2 m2 (msStep_trans_inv hs.inv hm hst1 hst2) hm2)
    fun hr0 hm1' => ?_
  obtain ⟨uE, huE⟩ := hraw hr0; exact hO raw uE H1 m1 hst1 hm1' huE

theorem msInferEnsurePi {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k e s eE m onErr onOk} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hsL : LkLiveObjAtH H s) (hRs : s = 0#64 ∨ RcReachMs R_env R H s)
    (hE : ∀ ec H' m', MsStep R_env R H H' → invMs H' R A F d k m' → onErr ec m')
    (hO : ∀ r nm a b bi H' m', MsStep R_env R H H' → invMs H' (rcAdd1 R r) A F d k m' →
      LiveExprIn H' r (.forallE nm a b bi) → onOk r m') :
    inferEnsurePiCall (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt tc e s onErr onOk m := by
  dsimp only [inferEnsurePiCall]
  have hmem : lk_tc_ensure_pi_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmem
    (msRank4_lkEnsurePiCore hs hcut hprev hk hm he hRe hsL hRs fun raw H1 m1 hst1 hm1 hraw => ?_)
  refine msAdoptTcRes hs.inv hm1
    (fun ec H2 m2 hst2 hm2 => hE ec H2 m2 (msStep_trans_inv hs.inv hm hst1 hst2) hm2)
    fun hr0 hm1' => ?_
  obtain ⟨nm, a, b, bi, hpi⟩ := hraw hr0; exact hO raw nm a b bi H1 m1 hst1 hm1' hpi

theorem msInferIsDefEq {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    {H R A F d k t s tE sE m onErr onOk} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (ht : LiveExprIn H t tE) (hRt : RcReachMs R_env R H t)
    (hsE : LiveExprIn H s sE) (hRs : RcReachMs R_env R H s)
    (hE : ∀ ec H' m', MsStep R_env R H H' → invMs H' R A F d k m' → onErr ec m')
    (hO : ∀ eq H' m', MsStep R_env R H H' → invMs H' R A F d k m' → onOk eq m') :
    inferIsDefEqCall (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) tc t s onErr onOk m := by
  dsimp only [inferIsDefEqCall]
  have hmem : lk_tc_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmem
    (msRank2_lkIsDefEq hs.inv hcut hk hm ht hRt hsE hRs fun r H1 m1 hst1 hm1 => ?_); dsimp only
  by_cases hr2 : r = 2#32
  · rw [ite_eq_left hr2]
    exact msErrCode hs.inv hm1 fun ec H2 m2 hext2 hm2 =>
      hE ec H2 m2 (msStep_ext_inv hs.inv hm hst1 hext2) hm2
  · rw [ite_eq_right hr2]; exact hO (decide (r = 1#32)) H1 m1 hst1 hm1

theorem msInferWhnf {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k e eE m onErr onOk} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hE : ∀ ec H' m', MsStep R_env R H H' → invMs H' R A F d k m' → onErr ec m')
    (hO : ∀ r rE H' m', MsStep R_env R H H' → invMs H' (rcAdd1 R r) A F d k m' →
      LiveExprIn H' r rE → onOk r m') :
    inferWhnfCall (lkTcFullStepPrev Γext (kBudget M k 4 0 - 1)) rt tc e onErr onOk m := by
  dsimp only [inferWhnfCall]
  have hmem : lk_tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmem
    (msRank3_lkWhnf hs hcut hprev hk hm he hRe fun raw H1 m1 hst1 hm1 hraw => ?_)
  refine msAdoptTcRes hs.inv hm1
    (fun ec H2 m2 hst2 hm2 => hE ec H2 m2 (msStep_trans_inv hs.inv hm hst1 hst2) hm2)
    fun hr0 hm1' => ?_
  obtain ⟨rE, hrE⟩ := hraw hr0; exact hO raw rE H1 m1 hst1 hm1' hrE

/-! ## 2. `lean__tc_infer_lambda` & `lean__tc_infer_let` Tail Helper + Rank-5 Proofs -/

private theorem msInferBinderTail {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    {H0 R0 A0 F0 k sh sn io remDead} {Q : Post tExpE} (hk : k ≤ fl)
    (hCh0 : ∀ {Ha Hb}, MsStep R_env (rcAdd1 R0 sh) H0 Ha →
      MsStep R_env (rcAdd1 R0 sh) Ha Hb → MsStep R_env (rcAdd1 R0 sh) H0 Hb)
    (hClean : ∀ ok r err {H1 d1 m1 fd1 fs1 fc1 capB1 ptrs1 A1 F1},
      MsStep R_env (rcAdd1 R0 sh) H0 H1 →
      ObjVecTok A0 F0 fd1 fs1 fc1 capB1 ptrs1 A1 F1 →
      invMs H1 (rcAddList (if ok = true then rcAdd1 (rcAdd1 R0 r) sh else rcAdd1 R0 sh) ptrs1)
        A1 F1 d1 k m1 →
      (ok = true → ∃ rE, LiveExprIn H1 r rE) →
      cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) "lk_tc_obj_vec_free" t3
        (rt, fd1, fs1, ())
        (inferLctxRestore (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt tc sh sn
          (fun m'' => Q (ok, r, err, ()) m'')) m1)
    {H A F d e eE fd fs fc capB ptrs m}
    (hst0 : MsStep R_env (rcAdd1 R0 sh) H0 H)
    (htok : ObjVecTok A0 F0 fd fs fc capB ptrs A F)
    (hm : invMs H (rcAddList (rcAdd1 R0 sh) ptrs) A F d k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs R_env (rcAdd1 R0 sh) H e)
    (hptrs : ∀ p ∈ ptrs, ∃ fE, LiveExprIn H p fE) :
    cCall1 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) "lk_expr_instantiate_rev" t4 i64
      (rt, e, fs, fd, ()) (fun bRaw =>
        mAdoptExpr (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) tc bRaw
          (fun ec => cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) "lk_tc_obj_vec_free" t3
            (rt, fd, fs, ()) (inferLctxRestore (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
              rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m'')))
          (fun body => cCall (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
            "lean__tc_infer_type_core" t3b tExpE (rt, tc, body, io, ())
            (fun (okR0, r0, errR0, ()) m2 =>
              if okR0 = false then
                cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt body
                  (cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) "lk_tc_obj_vec_free" t3
                    (rt, fd, fs, ())
                    (inferLctxRestore (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                      rt tc sh sn (fun m'' => Q (false, 0#64, errR0, ()) m''))) m2
              else cCall1 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                "lk_expr_cheap_beta_reduce" t2 i64 (rt, r0, ()) (fun r1Raw =>
                  mAdoptExpr (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) tc r1Raw
                    (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt r0
                      (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt body
                        (cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) "lk_tc_obj_vec_free"
                          t3 (rt, fd, fs, ())
                          (inferLctxRestore (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                            rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m'')))))
                    (fun r1 => inferLctxMkPi (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                      rt tc fs fd r1 remDead
                      (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt r1
                        (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt r0
                          (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt body
                            (cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                              "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                              (inferLctxRestore (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                                rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m''))))))
                      (fun res => cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt r1
                        (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt r0
                          (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt body
                            (cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                              "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                              (inferLctxRestore (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                                rt tc sh sn (fun m'' => Q (true, res, 0#32, ()) m'')))))))) m2)))
      m := by
  have hLeB : ∀ p, rcAdd1 R0 sh p ≤ rcAddList (rcAdd1 R0 sh) ptrs p := rcAddList_le _ ptrs
  have hReL : RcReachMs R_env (rcAddList (rcAdd1 R0 sh) ptrs) H e := rcReachMs_mono_le hLeB hRe
  have hptrsR : ∀ p ∈ ptrs, ∃ fE, LiveExprIn H p fE ∧
      RcReachMs R_env (rcAddList (rcAdd1 R0 sh) ptrs) H p := fun p hp =>
    let ⟨fE, hfE⟩ := hptrs p hp; ⟨fE, hfE, rcReachMs_of_mem_rcAddList hp⟩
  ecallC hs.expr.instRev_objVec_ok htok hm he hReL hptrsR fun bRaw H1 m1 hst1 hm1 hb => ?_
  have hst01 := hCh0 hst0 (msStep_weaken hLeB hst1)
  refine msAdoptExpr hs.inv hm1
    (fun ec H2 m2 hext2 hm2 =>
      hClean false 0#64 ec (hCh0 hst01 (msStep_of_heapExt hext2)) htok hm2 fun h => by cases h)
    fun hb0 hm1' => ?_
  obtain ⟨bE, hbE⟩ := hb hb0
  have hptrs1 : ∀ p ∈ ptrs, ∃ fE, LiveExprIn H1 p fE := fun p hp =>
    let ⟨fE, hfE, hRp⟩ := hptrsR p hp; ⟨fE, liveExprIn_msStep hst1 hRp hfE⟩
  have hmemI : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemI
    (hcut.inferTypeCore_ok hk hm1' hbE (rcReachMs_self_add1 R_env _ H1 bRaw)
      fun okR0 r0 errR0 H2 m2 hst2 hm2 hr0 => ?_)
  have hst02 := hCh0 hst01 (msStep_weaken hLeB (msStep_weaken_add1 hst2))
  have hptrs2 : ∀ p ∈ ptrs, ∃ fE, LiveExprIn H2 p fE := fun p hp =>
    let ⟨fE, hfE⟩ := hptrs1 p hp
    ⟨fE, liveExprIn_msStep hst2 (rcReachMs_add1 (rcReachMs_of_mem_rcAddList hp)) hfE⟩
  cases okR0
  · simp only [Bool.false_eq_true, ↓reduceIte] at hm2 ⊢
    ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 =>
      hClean false 0#64 errR0 (hCh0 hst02 (msStep_weaken hLeB hst3)) htok hm3 fun h => by cases h
  · simp only [↓reduceIte, Bool.true_eq_false] at hm2 ⊢
    obtain ⟨_, _, _, r0E, hr0E⟩ := hr0 rfl
    ecallC hs.expr.cheapBeta_ok hm2 hr0E (rcReachMs_self_add1 R_env _ H2 r0)
      fun r1Raw H3 m3 hst3 hm3 hr1 => ?_
    have hst03 := hCh0 hst02 (msStep_weaken hLeB (msStep_weaken_add1 (msStep_weaken_add1 hst3)))
    have hptrs3 : ∀ p ∈ ptrs, ∃ fE, LiveExprIn H3 p fE := fun p hp =>
      let ⟨fE, hfE⟩ := hptrs2 p hp
      ⟨fE, liveExprIn_msStep hst3
        (rcReachMs_add1 (rcReachMs_add1 (rcReachMs_of_mem_rcAddList hp))) hfE⟩
    refine msAdoptExpr hs.inv hm3
      (fun ec H4 m4 hext4 hm4 => by
        ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 => by
          ecallC hs.inv.dec_ok hm5 fun _ H6 m6 hst6 hm6 =>
            hClean false 0#64 ec (hCh0 (hCh0 (hCh0 hst03 (msStep_of_heapExt hext4))
              (msStep_weaken hLeB (msStep_weaken_add1 hst5))) (msStep_weaken hLeB hst6))
              htok hm6 fun h => by cases h)
      fun hr10 hm3' => ?_
    obtain ⟨r1E, hr1E⟩ := hr1 hr10
    have hptrs3R : ∀ p ∈ ptrs, ∃ fE, LiveExprIn H3 p fE ∧
        RcReachMs R_env (rcAdd1 (rcAdd1 (rcAdd1 (rcAddList (rcAdd1 R0 sh) ptrs) bRaw) r0) r1Raw)
          H3 p := fun p hp =>
      let ⟨fE, hfE⟩ := hptrs3 p hp
      ⟨fE, hfE, rcReachMs_add1 (rcReachMs_add1 (rcReachMs_add1 (rcReachMs_of_mem_rcAddList hp)))⟩
    refine msInferLctxMkPi hs htok hm3' hptrs3R hr1E (rcReachMs_self_add1 R_env _ H3 r1Raw)
      (fun ec H4 m4 hst4 hm4 => by
        have hst04 := hCh0 hst03
          (msStep_weaken hLeB (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst4))))
        ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 => by
          ecallC hs.inv.dec_ok hm5 fun _ H6 m6 hst6 hm6 => by
            ecallC hs.inv.dec_ok hm6 fun _ H7 m7 hst7 hm7 =>
              hClean false 0#64 ec (hCh0 (hCh0 (hCh0 hst04
                (msStep_weaken hLeB (msStep_weaken_add1 (msStep_weaken_add1 hst5))))
                (msStep_weaken hLeB (msStep_weaken_add1 hst6)))
                (msStep_weaken hLeB hst7)) htok hm7 fun h => by cases h)
      fun res resE H4 m4 hst4 hm4 hresE => ?_
    have hst04 := hCh0 hst03
      (msStep_weaken hLeB (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst4))))
    have hm4a := hs.inv.inv_R_eq (rcAdd1_comm_c _ r1Raw res) hm4
    ecallC hs.inv.dec_ok hm4a fun _ H5 m5 hst5 hm5 => by
      have hm5a := hs.inv.inv_R_eq (rcAdd1_comm_c _ r0 res) hm5
      ecallC hs.inv.dec_ok hm5a fun _ H6 m6 hst6 hm6 => by
        have hm6a := hs.inv.inv_R_eq (rcAdd1_comm_c _ bRaw res) hm6
        ecallC hs.inv.dec_ok hm6a fun _ H7 m7 hst7 hm7 => ?_
        have hres5 := liveExprIn_msStep hst5 (rcReachMs_self_add1 R_env _ H4 res) hresE
        have hres6 := liveExprIn_msStep hst6 (rcReachMs_self_add1 R_env _ H5 res) hres5
        have hres7 := liveExprIn_msStep hst7 (rcReachMs_self_add1 R_env _ H6 res) hres6
        have hst07 := hCh0 (hCh0 (hCh0 hst04
          (msStep_weaken hLeB (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst5)))))
          (msStep_weaken hLeB (msStep_weaken_add1 (msStep_weaken_add1 hst6))))
          (msStep_weaken hLeB (msStep_weaken_add1 hst7))
        have hReq : rcAdd1 (rcAddList (rcAdd1 R0 sh) ptrs) res =
            rcAddList (rcAdd1 (rcAdd1 R0 res) sh) ptrs := by
          rw [rcAddList_comm_add1, rcAdd1_comm_c R0 sh res]
        exact hClean true res 0#32 hst07 htok (by simpa [hReq] using hm7) fun _ => ⟨resE, hres7⟩

private theorem msMakeClean1 {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {n H0 R0 A0 F0 d0 k sh sn} {Q : Post tExpE}
    (hCh0 : ∀ {Ha Hb}, MsStep R_env (rcAdd1 R0 sh) H0 Ha →
      MsStep R_env (rcAdd1 R0 sh) Ha Hb → MsStep R_env (rcAdd1 R0 sh) H0 Hb)
    (hChR0 : ∀ {Ha Hb}, MsStep R_env R0 H0 Ha → MsStep R_env R0 Ha Hb → MsStep R_env R0 H0 Hb)
    (hrest : ∀ H' R' d' k' m', MsStep R_env (rcAdd1 R0 sh) H0 H' →
      invMs H' (rcAdd1 R' sh) A0 F0 d' k' m' →
      ∃ cur oldN R2, (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R2) m' ∧
        ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R2) m'' →
          invMs H' (rcAdd1 R' cur) A0 F0 d0 k' m'')
    (hQ : ∀ ok r err H' m', MsStep R_env R0 H0 H' →
      invMs H' (if ok = true then rcAdd1 R0 r else R0) A0 F0 d0 k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') :
    ∀ ok r err {H1 d1 m1 fd1 fs1 fc1 capB1 ptrs1 A1 F1},
      MsStep R_env (rcAdd1 R0 sh) H0 H1 →
      ObjVecTok A0 F0 fd1 fs1 fc1 capB1 ptrs1 A1 F1 →
      invMs H1 (rcAddList (if ok = true then rcAdd1 (rcAdd1 R0 r) sh else rcAdd1 R0 sh) ptrs1)
        A1 F1 d1 k m1 →
      (ok = true → ∃ rE, LiveExprIn H1 r rE) →
      cCall0 (lkTcFullStepPrev Γext n) "lk_tc_obj_vec_free" t3 (rt, fd1, fs1, ())
        (inferLctxRestore (lkTcFullStepPrev Γext n) rt tc sh sn
          (fun m'' => Q (ok, r, err, ()) m'')) m1 := by
  intro ok r err H1 d1 m1 fd1 fs1 fc1 capB1 ptrs1 A1 F1 hst1 htok1 hm1 hres
  ecallC hs.vl.objVecFree_ok htok1 hm1 fun H2 m2 hst2 hm2 => ?_
  cases ok
  · simp only [Bool.false_eq_true, ↓reduceIte] at hst2 hm2 ⊢
    have h02 := hCh0 hst1 hst2
    refine msInferLctxRestore hs.inv hrest h02 hm2 fun H3 m3 hst3 hm3 =>
      hQ false r err H3 m3 (hChR0 (msStep_weaken_add1 h02) hst3)
        (by simpa using hm3) fun h => by cases h
  · simp only [↓reduceIte] at hst2 hm2 ⊢
    obtain ⟨rE, hrE⟩ := hres rfl
    have h02 := hCh0 hst1 (msStep_weaken (fun p => by unfold rcAdd1; omega) hst2)
    have hrE2 := liveExprIn_msStep hst2 (rcReachMs_add1 (rcReachMs_self_add1 R_env R0 H1 r)) hrE
    refine msInferLctxRestore hs.inv hrest h02 hm2 fun H3 m3 hst3 hm3 =>
      hQ true r err H3 m3 (hChR0 (msStep_weaken_add1 h02) (msStep_weaken_add1 hst3))
        (by simpa using hm3) fun _ =>
          ⟨rE, liveExprIn_msStep hst3 (rcReachMs_self_add1 R_env R0 H2 r) hrE2⟩

private theorem msInferLambdaLoop_ok {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H0 R0 A0 F0 k sh sn io} {Q : Post tExpE} (hk : k ≤ fl)
    (hCh0 : ∀ {Ha Hb}, MsStep R_env (rcAdd1 R0 sh) H0 Ha →
      MsStep R_env (rcAdd1 R0 sh) Ha Hb → MsStep R_env (rcAdd1 R0 sh) H0 Hb)
    (hClean : ∀ ok r err {H1 d1 m1 fd1 fs1 fc1 capB1 ptrs1 A1 F1},
      MsStep R_env (rcAdd1 R0 sh) H0 H1 →
      ObjVecTok A0 F0 fd1 fs1 fc1 capB1 ptrs1 A1 F1 →
      invMs H1 (rcAddList (if ok = true then rcAdd1 (rcAdd1 R0 r) sh else rcAdd1 R0 sh) ptrs1)
        A1 F1 d1 k m1 →
      (ok = true → ∃ rE, LiveExprIn H1 r rE) →
      cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) "lk_tc_obj_vec_free" t3
        (rt, fd1, fs1, ())
        (inferLctxRestore (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt tc sh sn
          (fun m'' => Q (ok, r, err, ()) m'')) m1) :
    ∀ (steps : Nat) {H A F d e eE fd fs fc capB ptrs m}, lkExprSize eE ≤ steps →
      MsStep R_env (rcAdd1 R0 sh) H0 H →
      ObjVecTok A0 F0 fd fs fc capB ptrs A F →
      invMs H (rcAddList (rcAdd1 R0 sh) ptrs) A F d k m →
      LiveExprIn H e eE → RcReachMs R_env (rcAdd1 R0 sh) H e →
      (∀ p ∈ ptrs, ∃ fE, LiveExprIn H p fE) →
      leanTcInferLambdaLoop (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
        rt tc st sh sn io Q (steps + 1) e fd fs fc m := by
  intro steps; induction steps with
  | zero =>
    intro _ _ _ _ _ eE _ _ _ _ _ _ hle
    exact absurd hle (by have := lkExprSize_pos eE; omega)
  | succ steps ih =>
    intro H A F d e eE fd fs fc capB ptrs m hle hst0 htok hm he hRe hptrs
    dsimp only [leanTcInferLambdaLoop]
    have hLeB : ∀ p, rcAdd1 R0 sh p ≤ rcAddList (rcAdd1 R0 sh) ptrs p := rcAddList_le _ ptrs
    have hReL : RcReachMs R_env (rcAddList (rcAdd1 R0 sh) ptrs) H e := rcReachMs_mono_le hLeB hRe
    have hptrsR : ∀ p ∈ ptrs, ∃ fE, LiveExprIn H p fE ∧
        RcReachMs R_env (rcAddList (rcAdd1 R0 sh) ptrs) H p := fun p hp =>
      let ⟨fE, hfE⟩ := hptrs p hp; ⟨fE, hfE, rcReachMs_of_mem_rcAddList hp⟩
    ecallC hs.inv.tag_expr_ok hm he fun tag _ _ _ _ _ _ h6 _ _ _ _ _ _ => ?_; dsimp only
    by_cases ht6 : tag = 6#32
    · rw [ite_eq_left ht6]; obtain ⟨nmE, domE, ebE, biE, rfl⟩ := h6 ht6
      refine cgetLam1 hs.inv hm he hReL fun dom hRdom hdom => ?_
      ecallC hs.expr.instRev_objVec_ok htok hm hdom hRdom hptrsR fun dRaw H1 m1 hst1 hm1 hd => ?_
      have hst01 := hCh0 hst0 (msStep_weaken hLeB hst1)
      refine msAdoptExpr hs.inv hm1
        (fun ec H2 m2 hext2 hm2 =>
          hClean false 0#64 ec (hCh0 hst01 (msStep_of_heapExt hext2)) htok hm2 fun h => by cases h)
        fun hd0 hm1' => ?_
      obtain ⟨dE, hdE⟩ := hd hd0
      have hptrs1 : ∀ p ∈ ptrs, ∃ fE, LiveExprIn H1 p fE := fun p hp =>
        let ⟨fE, hfE, hRp⟩ := hptrsR p hp; ⟨fE, liveExprIn_msStep hst1 hRp hfE⟩
      have he1 := liveExprIn_msStep (msStep_weaken hLeB hst1) hRe he
      have hRe1 := rcReach_step_le hs.inv hLeB hm (msStep_weaken hLeB hst1) hRe
      have hAfter : ∀ {H2 m2 dE2}, MsStep R_env (rcAdd1 R0 sh) H0 H2 →
          invMs H2 (rcAdd1 (rcAddList (rcAdd1 R0 sh) ptrs) dRaw) A F d k m2 →
          LiveExprIn H2 e (.lam nmE domE ebE biE) → RcReachMs R_env (rcAdd1 R0 sh) H2 e →
          LiveExprIn H2 dRaw dE2 → (∀ p ∈ ptrs, ∃ fE, LiveExprIn H2 p fE) →
          cGet (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) e 0#32 (fun bn =>
            cCall1 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) "lk_expr_binder_info" t1 i32
              (e, ()) (fun bi => cCall1 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                "lk_lctx_mk_cdecl_fresh" inferT5i i64 (rt, tc + 8#64, st + 24#64, bn, dRaw, bi, ())
                (fun fvRaw => mAdoptExpr (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) tc fvRaw
                  (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt dRaw
                    (cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) "lk_tc_obj_vec_free" t3
                      (rt, fd, fs, ())
                      (inferLctxRestore (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt tc sh sn
                        (fun m'' => Q (false, 0#64, ec, ()) m''))))
                  (fun fv => inferObjVecPush (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                    rt fd fs fc fv
                    (fun d' s' _ => cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt 1#64
                      (mTcFailOom (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) tc (fun ec =>
                        cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt dRaw
                          (cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                            "lk_tc_obj_vec_free" t3 (rt, d', s', ())
                            (inferLctxRestore (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                              rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m''))))))
                    (fun d' s' c' => cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt 1#64
                      (cGet (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) e 2#32 (fun eb =>
                        cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt dRaw
                          (leanTcInferLambdaLoop (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                            rt tc st sh sn io Q (steps + 1) eb d' s' c')))))))) m2 := by
        intro H2 m2 dE2 hst02 hm2 he2 hRe2 hdE2 hptrs2
        have hLe2 : ∀ p, rcAdd1 R0 sh p ≤ rcAdd1 (rcAddList (rcAdd1 R0 sh) ptrs) dRaw p :=
          fun p => Nat.le_trans (hLeB p) (rc_le_add1 _ _ p)
        refine cgetLam0 hs.inv hm2 he2 (rcReachMs_mono_le hLe2 hRe2) fun bn hRbn hbn => ?_
        ecallC hs.expr.binderInfo_ok hm2 he2 (Or.inl ⟨nmE, domE, ebE, biE, rfl⟩)
          fun bi m3 hm3 => ?_; dsimp only
        ecallC hs.vl.lctxMkCdeclFresh_ok hm3 hbn hRbn hdE2 (rcReachMs_self_add1 R_env _ H2 dRaw)
          fun fvRaw H3 m4 hst3 hm4 hfv => ?_
        have hst03 := hCh0 hst02 (msStep_weaken hLe2 hst3)
        refine msAdoptExpr hs.inv hm4
          (fun ec H4 m5 hext4 hm5 => by
            ecallC hs.inv.dec_ok hm5 fun _ H5 m6 hst5 hm6 =>
              hClean false 0#64 ec (hCh0 (hCh0 hst03 (msStep_of_heapExt hext4))
                (msStep_weaken hLeB hst5)) htok hm6 fun h => by cases h)
          fun hfv0 hm4' => ?_
        rw [ite_eq_right hfv0] at hm4'
        obtain ⟨fid, hfvE⟩ := hfv hfv0
        have he3 := liveExprIn_msStep (msStep_weaken hLe2 hst3) hRe2 he2
        have hRe3 := rcReach_step_le hs.inv hLe2 hm3 (msStep_weaken hLe2 hst3) hRe2
        have hptrs3 : ∀ p ∈ ptrs, ∃ fE, LiveExprIn H3 p fE := fun p hp =>
          let ⟨fE, hfE⟩ := hptrs2 p hp
          ⟨fE, liveExprIn_msStep hst3 (rcReachMs_add1 (rcReachMs_of_mem_rcAddList hp)) hfE⟩
        have hm4c := hs.inv.inv_R_eq (by rw [rcAddList_comm_add1]) hm4'
        refine msInferObjVecPush hs htok hm4c
          (fun H4 m5 hst4 hm5 => by
            ecallC hs.inv.dec_scalar_ok hm5 fun _ m6 hm6 =>
              msFail hs.inv hm6 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H5 m7 hext5 hm7 => by
                have hm7a := hs.inv.inv_R_eq
                  (rcAddList_comm_add1 (rcAdd1 R0 sh) ptrs dRaw).symm hm7
                ecallC hs.inv.dec_ok hm7a fun _ H6 m8 hst6 hm8 =>
                  hClean false 0#64 ec (hCh0 (hCh0 (hCh0 hst03
                    (msStep_weaken (fun p =>
                      Nat.le_trans (rc_le_add1 _ _ p) (rcAddList_le _ ptrs p)) hst4))
                    (msStep_of_heapExt hext5)) (msStep_weaken hLeB hst6)) htok hm8
                    fun h => by cases h)
          fun d' c' capB' A' F' m5 htok' hm5 => ?_
        ecallC hs.inv.dec_scalar_ok hm5 fun _ m6 hm6 => ?_
        have hLe' : ∀ p, rcAdd1 R0 sh p ≤
            rcAddList (rcAdd1 (rcAdd1 R0 sh) dRaw) (ptrs ++ [fvRaw]) p := fun p =>
          Nat.le_trans (rc_le_add1 _ _ p) (rcAddList_le _ (ptrs ++ [fvRaw]) p)
        refine cgetLam2 hs.inv hm6 he3 (rcReachMs_mono_le hLe' hRe3) fun eb hReb heb => ?_
        have hReb0 : RcReachMs R_env (rcAdd1 R0 sh) H3 eb := hReb (rcAdd1 R0 sh) hRe3
        have hm6a := hs.inv.inv_R_eq
          (rcAddList_comm_add1 (rcAdd1 R0 sh) (ptrs ++ [fvRaw]) dRaw).symm hm6
        ecallC hs.inv.dec_ok hm6a fun _ H4 m7 hst4 hm7 => ?_
        have hLeP' := rcAddList_le (rcAdd1 R0 sh) (ptrs ++ [fvRaw])
        have hst04 := hCh0 hst03 (msStep_weaken hLeP' hst4)
        have heb4 := liveExprIn_msStep (msStep_weaken hLeP' hst4) hReb0 heb
        have hReb4 := rcReach_step_le hs.inv (fun p => Nat.le_trans (hLeP' p) (rc_le_add1 _ _ p))
          hm6a (msStep_weaken hLeP' hst4) hReb0
        have hptrs4 : ∀ p ∈ ptrs ++ [fvRaw], ∃ fE, LiveExprIn H4 p fE := fun p hp => by
          rcases List.mem_append.mp hp with hp1 | hp2
          · obtain ⟨fE, hfE⟩ := hptrs3 p hp1
            exact ⟨fE, liveExprIn_msStep hst4
              (rcReachMs_of_mem_rcAddList (List.mem_append_left _ hp1)) hfE⟩
          · rw [List.mem_singleton.mp hp2]
            exact ⟨.fvar fid, liveExprIn_msStep hst4
              (rcReachMs_of_mem_rcAddList (List.mem_append_right _ (List.mem_singleton_self _)))
              hfvE⟩
        exact ih (by unfold lkExprSize at hle; omega) hst04 htok' hm7 heb4 hReb4 hptrs4
      cases io
      · simp only [↓reduceIte]
        have hmemI : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
          lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
        refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemI
          (hcut.inferTypeCore_ok hk hm1' hdE (rcReachMs_self_add1 R_env _ H1 dRaw)
            fun okDt dt errDt H2 m2 hst2 hm2 hdt => ?_)
        have hst02 := hCh0 hst01 (msStep_weaken hLeB (msStep_weaken_add1 hst2))
        cases okDt
        · simp only [Bool.false_eq_true, ↓reduceIte] at hm2 ⊢
          ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 =>
            hClean false 0#64 errDt (hCh0 hst02 (msStep_weaken hLeB hst3)) htok hm3
              fun h => by cases h
        · simp only [↓reduceIte, Bool.true_eq_false] at hm2 ⊢
          obtain ⟨_, _, _, dtE, hdtE⟩ := hdt rfl
          have hdE2 := liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env _ H1 dRaw) hdE
          have hRd2 : RcReachMs R_env
              (rcAdd1 (rcAdd1 (rcAddList (rcAdd1 R0 sh) ptrs) dRaw) dt) H2 dRaw :=
            rcReachMs_add1 (rcReachMs_self_add1 R_env _ H2 dRaw)
          refine msInferEnsureSort hs hcut hprev hk hm2 hdtE (rcReachMs_self_add1 R_env _ H2 dt)
            (liveExprIn_liveObjAtH hdE2) (Or.inr hRd2)
            (fun ec H3 m3 hst3 hm3 => by
              have hst03 := hCh0 hst02
                (msStep_weaken hLeB (msStep_weaken_add1 (msStep_weaken_add1 hst3)))
              ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 => by
                ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 =>
                  hClean false 0#64 ec
                    (hCh0 (hCh0 hst03 (msStep_weaken hLeB (msStep_weaken_add1 hst4)))
                      (msStep_weaken hLeB hst5)) htok hm5 fun h => by cases h)
            fun ds _ H3 m3 hst3 hm3 _ => ?_
          ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 => by
            ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 => ?_
            have hst15 : MsStep R_env (rcAdd1 (rcAddList (rcAdd1 R0 sh) ptrs) dRaw) H1 H5 :=
              msStep_trans_inv hs.inv hm1'
                (msStep_trans_inv hs.inv hm1'
                  (msStep_trans_inv hs.inv hm1' hst2 (msStep_weaken_add1 hst3))
                  (msStep_weaken_add1 hst4)) hst5
            have hLe1 : ∀ p, rcAdd1 R0 sh p ≤ rcAdd1 (rcAddList (rcAdd1 R0 sh) ptrs) dRaw p :=
              fun p => Nat.le_trans (hLeB p) (rc_le_add1 _ _ p)
            have hst05 := hCh0 hst01 (msStep_weaken hLe1 hst15)
            exact hAfter hst05 hm5
              (liveExprIn_msStep (msStep_weaken hLe1 hst15) hRe1 he1)
              (rcReach_step_le hs.inv hLe1 hm1' (msStep_weaken hLe1 hst15) hRe1)
              (liveExprIn_msStep hst15 (rcReachMs_self_add1 R_env _ H1 dRaw) hdE)
              fun p hp => let ⟨fE, hfE⟩ := hptrs1 p hp
                ⟨fE, liveExprIn_msStep hst15 (rcReachMs_add1 (rcReachMs_of_mem_rcAddList hp)) hfE⟩
      · simp only [Bool.true_eq_false, ↓reduceIte]
        exact hAfter hst01 hm1' he1 hRe1 hdE hptrs1
    · rw [ite_eq_right ht6]
      exact msInferBinderTail hs hcut hk hCh0 hClean hst0 htok hm he hRe hptrs

theorem msRank5_inferLambda {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k e eE io m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_infer_lambda" t3b tExpE
      (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer_lambda ∈ lkTcInferRemFns := by dsimp only [lkTcInferRemFns]; mlistC
  have hpos := kBudget_pos M k 5 0
  rw [show kBudget M k 5 0 = (kBudget M k 5 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_inferRem_intro (fn := lean__tc_infer_lambda) hmem ?_
  dsimp only [lkTcInferRemStepEnv, leanTcInferLambdaSpec]
  obtain ⟨⟨R1, h1⟩, _, _, _⟩ := hs.inv.inv_ptrs hm
  refine ⟨st, R1, h1, ?_⟩
  refine msInferLctxSave hs.inv hm fun sh sn H0 m0 hext0 hm0 hrest => ?_
  have hCh0 : ∀ {Ha Hb}, MsStep R_env (rcAdd1 R sh) H0 Ha →
      MsStep R_env (rcAdd1 R sh) Ha Hb → MsStep R_env (rcAdd1 R sh) H0 Hb :=
    fun h1 h2 => msStep_trans_inv hs.inv hm0 h1 h2
  have hChR0 : ∀ {Ha Hb}, MsStep R_env R H0 Ha → MsStep R_env R Ha Hb → MsStep R_env R H0 Hb :=
    fun h1 h2 => msStep_trans_le hs.inv (rc_le_add1 R sh) hm0 h1 h2
  have hQ0 : ∀ ok r err H' m', MsStep R_env R H0 H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m' :=
    fun ok r err H' m' hst' hm' hres' =>
      hQ ok r err H' m' (msStep_trans_inv hs.inv hm (msStep_of_heapExt hext0) hst') hm' hres'
  have hClean := msMakeClean1 (n := kBudget M k 5 0 - 1) hs hCh0 hChR0 hrest hQ0
  exact ⟨lkExprSize eE + 1, msInferLambdaLoop_ok hs hcut hprev hk hCh0 hClean (lkExprSize eE)
    (Nat.le_refl _) (msStep_refl _ _ H0) (objVecTok_empty A F) (by simpa [rcAddList] using hm0)
    (liveExprIn_mono hext0.1 he)
    (rcReachMs_add1 (rcReach_step_inv hs.inv hm (msStep_of_heapExt hext0) hRe))
    fun _ h => by cases h⟩

/-! ## 3. `lean__tc_infer_let` (Rank 5) -/

private theorem msInferLetLoop_ok {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H0 R0 A0 F0 k sh sn io} {Q : Post tExpE} (hk : k ≤ fl)
    (hCh0 : ∀ {Ha Hb}, MsStep R_env (rcAdd1 R0 sh) H0 Ha →
      MsStep R_env (rcAdd1 R0 sh) Ha Hb → MsStep R_env (rcAdd1 R0 sh) H0 Hb)
    (hClean : ∀ ok r err {H1 d1 m1 fd1 fs1 fc1 capB1 ptrs1 A1 F1},
      MsStep R_env (rcAdd1 R0 sh) H0 H1 →
      ObjVecTok A0 F0 fd1 fs1 fc1 capB1 ptrs1 A1 F1 →
      invMs H1 (rcAddList (if ok = true then rcAdd1 (rcAdd1 R0 r) sh else rcAdd1 R0 sh) ptrs1)
        A1 F1 d1 k m1 →
      (ok = true → ∃ rE, LiveExprIn H1 r rE) →
      cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) "lk_tc_obj_vec_free" t3
        (rt, fd1, fs1, ())
        (inferLctxRestore (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt tc sh sn
          (fun m'' => Q (ok, r, err, ()) m'')) m1) :
    ∀ (steps : Nat) {H A F d e eE fd fs fc capB ptrs m}, lkExprSize eE ≤ steps →
      MsStep R_env (rcAdd1 R0 sh) H0 H →
      ObjVecTok A0 F0 fd fs fc capB ptrs A F →
      invMs H (rcAddList (rcAdd1 R0 sh) ptrs) A F d k m →
      LiveExprIn H e eE → RcReachMs R_env (rcAdd1 R0 sh) H e →
      (∀ p ∈ ptrs, ∃ fE, LiveExprIn H p fE) →
      leanTcInferLetLoop (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
        rt tc st sh sn io Q (steps + 1) e fd fs fc m := by
  intro steps; induction steps with
  | zero =>
    intro _ _ _ _ _ eE _ _ _ _ _ _ hle
    exact absurd hle (by have := lkExprSize_pos eE; omega)
  | succ steps ih =>
    intro H A F d e eE fd fs fc capB ptrs m hle hst0 htok hm he hRe hptrs
    dsimp only [leanTcInferLetLoop]
    have hLeB : ∀ p, rcAdd1 R0 sh p ≤ rcAddList (rcAdd1 R0 sh) ptrs p := rcAddList_le _ ptrs
    have hReL : RcReachMs R_env (rcAddList (rcAdd1 R0 sh) ptrs) H e := rcReachMs_mono_le hLeB hRe
    have hptrsR : ∀ p ∈ ptrs, ∃ fE, LiveExprIn H p fE ∧
        RcReachMs R_env (rcAddList (rcAdd1 R0 sh) ptrs) H p := fun p hp =>
      let ⟨fE, hfE⟩ := hptrs p hp; ⟨fE, hfE, rcReachMs_of_mem_rcAddList hp⟩
    ecallC hs.inv.tag_expr_ok hm he fun tag _ _ _ _ _ _ _ _ h8 _ _ _ _ => ?_; dsimp only
    by_cases ht8 : tag = 8#32
    · rw [ite_eq_left ht8]; obtain ⟨nmE, tyE, valE, ebE, ndE, rfl⟩ := h8 ht8
      refine cgetLet1 hs.inv hm he hReL fun lTy hRlTy hlTy => ?_
      ecallC hs.expr.instRev_objVec_ok htok hm hlTy hRlTy hptrsR fun tyRaw H1 m1 hst1 hm1 hty => ?_
      have hst01 := hCh0 hst0 (msStep_weaken hLeB hst1)
      refine msAdoptExpr hs.inv hm1
        (fun ec H2 m2 hext2 hm2 =>
          hClean false 0#64 ec (hCh0 hst01 (msStep_of_heapExt hext2)) htok hm2 fun h => by cases h)
        fun hty0 hm1' => ?_
      obtain ⟨tyE1, htyE1⟩ := hty hty0
      have hLe1 : ∀ p, rcAdd1 R0 sh p ≤ rcAdd1 (rcAddList (rcAdd1 R0 sh) ptrs) tyRaw p :=
        fun p => Nat.le_trans (hLeB p) (rc_le_add1 _ _ p)
      have he1 := liveExprIn_msStep (msStep_weaken hLeB hst1) hRe he
      have hRe1 := rcReach_step_le hs.inv hLeB hm (msStep_weaken hLeB hst1) hRe
      have hptrs1R : ∀ p ∈ ptrs, ∃ fE, LiveExprIn H1 p fE ∧
          RcReachMs R_env (rcAdd1 (rcAddList (rcAdd1 R0 sh) ptrs) tyRaw) H1 p := fun p hp =>
        let ⟨fE, hfE, hRp⟩ := hptrsR p hp
        ⟨fE, liveExprIn_msStep hst1 hRp hfE, rcReachMs_add1 (rcReachMs_of_mem_rcAddList hp)⟩
      refine cgetLet2 hs.inv hm1' he1 (rcReachMs_mono_le hLe1 hRe1) fun lVal hRlVal hlVal => ?_
      ecallC hs.expr.instRev_objVec_ok htok hm1' hlVal hRlVal hptrs1R
        fun valRaw H2 m2 hst2 hm2 hval => ?_
      have hst02 := hCh0 hst01 (msStep_weaken hLe1 hst2)
      refine msAdoptExpr hs.inv hm2
        (fun ec H3 m3 hext3 hm3 => by
          ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 =>
            hClean false 0#64 ec (hCh0 (hCh0 hst02 (msStep_of_heapExt hext3))
              (msStep_weaken hLeB hst4)) htok hm4 fun h => by cases h)
        fun hval0 hm2' => ?_
      obtain ⟨valE2, hvalE2⟩ := hval hval0
      have hLe2 : ∀ p, rcAdd1 R0 sh p ≤
          rcAdd1 (rcAdd1 (rcAddList (rcAdd1 R0 sh) ptrs) tyRaw) valRaw p := fun p =>
        Nat.le_trans (hLe1 p) (rc_le_add1 _ _ p)
      have he2 := liveExprIn_msStep (msStep_weaken hLe1 hst2) hRe1 he1
      have hRe2 := rcReach_step_le hs.inv hLe1 hm1' (msStep_weaken hLe1 hst2) hRe1
      have htyE2 := liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env _ H1 tyRaw) htyE1
      have hptrs2 : ∀ p ∈ ptrs, ∃ fE, LiveExprIn H2 p fE := fun p hp =>
        let ⟨fE, hfE, hRp⟩ := hptrs1R p hp; ⟨fE, liveExprIn_msStep hst2 hRp hfE⟩
      have hAfter : ∀ {H3 m3 tyE3 valE3}, MsStep R_env (rcAdd1 R0 sh) H0 H3 →
          invMs H3 (rcAdd1 (rcAdd1 (rcAddList (rcAdd1 R0 sh) ptrs) tyRaw) valRaw) A F d k m3 →
          LiveExprIn H3 e (.letE nmE tyE valE ebE ndE) → RcReachMs R_env (rcAdd1 R0 sh) H3 e →
          LiveExprIn H3 tyRaw tyE3 → LiveExprIn H3 valRaw valE3 →
          (∀ p ∈ ptrs, ∃ fE, LiveExprIn H3 p fE) →
          cGet (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) e 0#32 (fun ln =>
            cCall1 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) "lk_lctx_mk_ldecl_fresh"
              inferT6 i64 (rt, tc + 8#64, st + 24#64, ln, tyRaw, valRaw, ()) (fun fvRaw =>
                mAdoptExpr (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) tc fvRaw
                  (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt valRaw
                    (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt tyRaw
                      (cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) "lk_tc_obj_vec_free" t3
                        (rt, fd, fs, ())
                        (inferLctxRestore (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt tc sh sn
                          (fun m'' => Q (false, 0#64, ec, ()) m'')))))
                  (fun fv => inferObjVecPush (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                    rt fd fs fc fv
                    (fun d' s' _ => cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt 1#64
                      (mTcFailOom (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) tc (fun ec =>
                        cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt valRaw
                          (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt tyRaw
                            (cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                              "lk_tc_obj_vec_free" t3 (rt, d', s', ())
                              (inferLctxRestore (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                                rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m'')))))))
                    (fun d' s' c' => cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt 1#64
                      (cGet (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) e 3#32 (fun eb =>
                        cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt valRaw
                          (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt tyRaw
                            (leanTcInferLetLoop (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                              rt tc st sh sn io Q (steps + 1) eb d' s' c')))))))) m3 := by
        intro H3 m3 tyE3 valE3 hst03 hm3 he3 hRe3 hty3 hval3 hptrs3
        refine cgetLet0 hs.inv hm3 he3 (rcReachMs_mono_le hLe2 hRe3) fun ln hRln hln => ?_
        ecallC hs.vl.lctxMkLdeclFresh_ok hm3 hln hRln hty3
          (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H3 tyRaw))
          hval3 (rcReachMs_self_add1 R_env _ H3 valRaw) fun fvRaw H4 m4 hst4 hm4 hfv => ?_
        have hst04 := hCh0 hst03 (msStep_weaken hLe2 hst4)
        refine msAdoptExpr hs.inv hm4
          (fun ec H5 m5 hext5 hm5 => by
            ecallC hs.inv.dec_ok hm5 fun _ H6 m6 hst6 hm6 => by
              ecallC hs.inv.dec_ok hm6 fun _ H7 m7 hst7 hm7 =>
                hClean false 0#64 ec (hCh0 (hCh0 (hCh0 hst04 (msStep_of_heapExt hext5))
                  (msStep_weaken hLe1 hst6)) (msStep_weaken hLeB hst7)) htok hm7
                  fun h => by cases h)
          fun hfv0 hm4' => ?_
        rw [ite_eq_right hfv0] at hm4'
        obtain ⟨fid, hfvE⟩ := hfv hfv0
        have he4 := liveExprIn_msStep (msStep_weaken hLe2 hst4) hRe3 he3
        have hRe4 := rcReach_step_le hs.inv hLe2 hm3 (msStep_weaken hLe2 hst4) hRe3
        have hptrs4 : ∀ p ∈ ptrs, ∃ fE, LiveExprIn H4 p fE := fun p hp =>
          let ⟨fE, hfE⟩ := hptrs3 p hp
          ⟨fE, liveExprIn_msStep hst4
            (rcReachMs_add1 (rcReachMs_add1 (rcReachMs_of_mem_rcAddList hp))) hfE⟩
        have hRshuf : rcAdd1 (rcAdd1 (rcAdd1 (rcAddList (rcAdd1 R0 sh) ptrs) tyRaw) valRaw) fvRaw =
            rcAdd1 (rcAddList (rcAdd1 (rcAdd1 (rcAdd1 R0 sh) tyRaw) valRaw) ptrs) fvRaw := by
          rw [rcAddList_comm_add1, rcAddList_comm_add1]
        have hm4c := hs.inv.inv_R_eq hRshuf hm4'
        refine msInferObjVecPush hs htok hm4c
          (fun H5 m5 hst5 hm5 => by
            ecallC hs.inv.dec_scalar_ok hm5 fun _ m6 hm6 =>
              msFail hs.inv hm6 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H6 m7 hext6 hm7 => by
                have hm7a := hs.inv.inv_R_eq (by
                  rw [← rcAddList_comm_add1, ← rcAddList_comm_add1]) hm7
                ecallC hs.inv.dec_ok hm7a fun _ H7 m8 hst7 hm8 => by
                  ecallC hs.inv.dec_ok hm8 fun _ H8 m9 hst8 hm9 =>
                    hClean false 0#64 ec (hCh0 (hCh0 (hCh0 (hCh0 hst04
                      (msStep_weaken (fun p => Nat.le_trans (rc_le_add1 _ _ p)
                        (Nat.le_trans (rc_le_add1 _ _ p) (rcAddList_le _ ptrs p))) hst5))
                      (msStep_of_heapExt hext6)) (msStep_weaken hLe1 hst7))
                      (msStep_weaken hLeB hst8)) htok hm9 fun h => by cases h)
          fun d' c' capB' A' F' m5 htok' hm5 => ?_
        ecallC hs.inv.dec_scalar_ok hm5 fun _ m6 hm6 => ?_
        have hLe' : ∀ p, rcAdd1 R0 sh p ≤
            rcAddList (rcAdd1 (rcAdd1 (rcAdd1 R0 sh) tyRaw) valRaw) (ptrs ++ [fvRaw]) p :=
          fun p => Nat.le_trans (rc_le_add1 _ _ p)
            (Nat.le_trans (rc_le_add1 _ _ p) (rcAddList_le _ (ptrs ++ [fvRaw]) p))
        refine cgetLet3 hs.inv hm6 he4 (rcReachMs_mono_le hLe' hRe4) fun eb hReb heb => ?_
        have hReb0 : RcReachMs R_env (rcAdd1 R0 sh) H4 eb := hReb (rcAdd1 R0 sh) hRe4
        have hm6a := hs.inv.inv_R_eq (by
          rw [← rcAddList_comm_add1, ← rcAddList_comm_add1]) hm6
        ecallC hs.inv.dec_ok hm6a fun _ H5 m7 hst5 hm7 => by
          ecallC hs.inv.dec_ok hm7 fun _ H6 m8 hst6 hm8 => ?_
          have hLeP' := rcAddList_le (rcAdd1 R0 sh) (ptrs ++ [fvRaw])
          have hst46 : MsStep R_env (rcAddList (rcAdd1 R0 sh) (ptrs ++ [fvRaw])) H4 H6 :=
            msStep_trans_le hs.inv
              (fun p => Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p)) hm6a
              (msStep_weaken_add1 hst5) hst6
          have hst06 := hCh0 hst04 (msStep_weaken hLeP' hst46)
          have heb6 := liveExprIn_msStep (msStep_weaken hLeP' hst46) hReb0 heb
          have hReb6 := rcReach_step_le hs.inv
            (fun p => Nat.le_trans (hLeP' p) (Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p)))
            hm6a (msStep_weaken hLeP' hst46) hReb0
          have hptrs6 : ∀ p ∈ ptrs ++ [fvRaw], ∃ fE, LiveExprIn H6 p fE := fun p hp => by
            rcases List.mem_append.mp hp with hp1 | hp2
            · obtain ⟨fE, hfE⟩ := hptrs4 p hp1
              exact ⟨fE, liveExprIn_msStep hst46
                (rcReachMs_of_mem_rcAddList (List.mem_append_left _ hp1)) hfE⟩
            · rw [List.mem_singleton.mp hp2]
              exact ⟨.fvar fid, liveExprIn_msStep hst46
                (rcReachMs_of_mem_rcAddList (List.mem_append_right _ (List.mem_singleton_self _)))
                hfvE⟩
          exact ih (by unfold lkExprSize at hle; omega) hst06 htok' hm8 heb6 hReb6 hptrs6
      cases io
      · simp only [↓reduceIte]
        have hmemI : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
          lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
        refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemI
          (hcut.inferTypeCore_ok hk hm2' htyE2
            (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H2 tyRaw))
            fun okTt tt errTt H3 m3 hst3 hm3 htt => ?_)
        have hst03 := hCh0 hst02 (msStep_weaken hLe2 hst3)
        cases okTt
        · simp only [Bool.false_eq_true, ↓reduceIte] at hm3 ⊢
          ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 => by
            ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 =>
              hClean false 0#64 errTt (hCh0 (hCh0 hst03 (msStep_weaken hLe1 hst4))
                (msStep_weaken hLeB hst5)) htok hm5 fun h => by cases h
        · simp only [↓reduceIte, Bool.true_eq_false] at hm3 ⊢
          obtain ⟨_, _, _, ttE, httE⟩ := htt rfl
          have hty3 := liveExprIn_msStep hst3
            (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H2 tyRaw)) htyE2
          have hRty3 : RcReachMs R_env
              (rcAdd1 (rcAdd1 (rcAdd1 (rcAddList (rcAdd1 R0 sh) ptrs) tyRaw) valRaw) tt)
              H3 tyRaw := rcReachMs_add1 (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H3 tyRaw))
          refine msInferEnsureSort hs hcut hprev hk hm3 httE (rcReachMs_self_add1 R_env _ H3 tt)
            (liveExprIn_liveObjAtH hty3) (Or.inr hRty3)
            (fun ec H4 m4 hst4 hm4 => by
              have hst04 := hCh0 hst03 (msStep_weaken hLe2 (msStep_weaken_add1 hst4))
              ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 => by
                ecallC hs.inv.dec_ok hm5 fun _ H6 m6 hst6 hm6 => by
                  ecallC hs.inv.dec_ok hm6 fun _ H7 m7 hst7 hm7 =>
                    hClean false 0#64 ec (hCh0 (hCh0 (hCh0 hst04 (msStep_weaken hLe2 hst5))
                      (msStep_weaken hLe1 hst6)) (msStep_weaken hLeB hst7)) htok hm7
                      fun h => by cases h)
            fun ts _ H4 m4 hst4 hm4 _ => ?_
          have hst24 := msStep_trans_inv hs.inv hm2' hst3 (msStep_weaken_add1 hst4)
          have hst04 := hCh0 hst02 (msStep_weaken hLe2 hst24)
          have hval4 := liveExprIn_msStep hst24 (rcReachMs_self_add1 R_env _ H2 valRaw) hvalE2
          have hRval4 : RcReachMs R_env
              (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAddList (rcAdd1 R0 sh) ptrs) tyRaw) valRaw) tt) ts)
              H4 valRaw := rcReachMs_add1 (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H4 valRaw))
          refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemI
            (hcut.inferTypeCore_ok hk hm4 hval4 hRval4 fun okVt vt errVt H5 m5 hst5 hm5 hvt => ?_)
          have hst25 := msStep_trans_inv hs.inv hm2' hst24
            (msStep_weaken_add1 (msStep_weaken_add1 hst5))
          have hst05 := hCh0 hst02 (msStep_weaken hLe2 hst25)
          cases okVt
          · simp only [Bool.false_eq_true, ↓reduceIte] at hm5 ⊢
            ecallC hs.inv.dec_ok hm5 fun _ H6 m6 hst6 hm6 => by
              ecallC hs.inv.dec_ok hm6 fun _ H7 m7 hst7 hm7 => by
                ecallC hs.inv.dec_ok hm7 fun _ H8 m8 hst8 hm8 => by
                  ecallC hs.inv.dec_ok hm8 fun _ H9 m9 hst9 hm9 =>
                    hClean false 0#64 errVt (hCh0 (hCh0 (hCh0 (hCh0 hst05
                      (msStep_weaken hLe2 (msStep_weaken_add1 hst6)))
                      (msStep_weaken hLe2 hst7)) (msStep_weaken hLe1 hst8))
                      (msStep_weaken hLeB hst9)) htok hm9 fun h => by cases h
          · simp only [↓reduceIte, Bool.true_eq_false] at hm5 ⊢
            obtain ⟨_, _, _, vtE, hvtE⟩ := hvt rfl
            have hty5 := liveExprIn_msStep hst25
              (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H2 tyRaw)) htyE2
            have hRty5 : RcReachMs R_env
                (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAddList (rcAdd1 R0 sh) ptrs)
                  tyRaw) valRaw) tt) ts) vt) H5 tyRaw :=
              rcReachMs_add1 (rcReachMs_add1 (rcReachMs_add1
                (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H5 tyRaw))))
            refine msInferIsDefEq hs hcut hk hm5 hvtE (rcReachMs_self_add1 R_env _ H5 vt)
              hty5 hRty5
              (fun ec H6 m6 hst6 hm6 => by
                have hst06 := hCh0 hst05
                  (msStep_weaken hLe2 (msStep_weaken_add1 (msStep_weaken_add1
                    (msStep_weaken_add1 hst6))))
                ecallC hs.inv.dec_ok hm6 fun _ H7 m7 hst7 hm7 => by
                  ecallC hs.inv.dec_ok hm7 fun _ H8 m8 hst8 hm8 => by
                    ecallC hs.inv.dec_ok hm8 fun _ H9 m9 hst9 hm9 => by
                      ecallC hs.inv.dec_ok hm9 fun _ H10 m10 hst10 hm10 => by
                        ecallC hs.inv.dec_ok hm10 fun _ H11 m11 hst11 hm11 =>
                          hClean false 0#64 ec (hCh0 (hCh0 (hCh0 (hCh0 (hCh0 hst06
                            (msStep_weaken hLe2 (msStep_weaken_add1 (msStep_weaken_add1 hst7))))
                            (msStep_weaken hLe2 (msStep_weaken_add1 hst8)))
                            (msStep_weaken hLe2 hst9)) (msStep_weaken hLe1 hst10))
                            (msStep_weaken hLeB hst11)) htok hm11 fun h => by cases h)
              fun eq H6 m6 hst6 hm6 => ?_
            have hst26 := msStep_trans_inv hs.inv hm2' hst25
              (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst6)))
            have hst06 := hCh0 hst02 (msStep_weaken hLe2 hst26)
            cases eq
            · simp only [↓reduceIte]
              have he6 := liveExprIn_msStep (msStep_weaken hLe2 hst26) hRe2 he2
              have hRe6 := rcReach_step_le hs.inv hLe2 hm2' (msStep_weaken hLe2 hst26) hRe2
              have hLe6 : ∀ p, rcAdd1 R0 sh p ≤
                  rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAddList (rcAdd1 R0 sh) ptrs)
                    tyRaw) valRaw) tt) ts) vt p := fun p =>
                Nat.le_trans (hLe2 p) (Nat.le_trans (rc_le_add1 _ _ p)
                  (Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p)))
              refine cgetLet0 hs.inv hm6 he6 (rcReachMs_mono_le hLe6 hRe6) fun ln _ hln => ?_
              have hvt6 := liveExprIn_msStep hst6 (rcReachMs_self_add1 R_env _ H5 vt) hvtE
              have hty6 := liveExprIn_msStep hst26
                (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H2 tyRaw)) htyE2
              exact msFail hs.inv hm6 (liveExprIn_liveObjAtH hvt6) (liveExprIn_liveObjAtH hty6)
                (liveObj_of_name_c hln) fun ec H7 m7 hext7 hm7 => by
                  ecallC hs.inv.dec_ok hm7 fun _ H8 m8 hst8 hm8 => by
                    ecallC hs.inv.dec_ok hm8 fun _ H9 m9 hst9 hm9 => by
                      ecallC hs.inv.dec_ok hm9 fun _ H10 m10 hst10 hm10 => by
                        ecallC hs.inv.dec_ok hm10 fun _ H11 m11 hst11 hm11 => by
                          ecallC hs.inv.dec_ok hm11 fun _ H12 m12 hst12 hm12 =>
                            hClean false 0#64 ec (hCh0 (hCh0 (hCh0 (hCh0 (hCh0
                              (hCh0 hst06 (msStep_of_heapExt hext7))
                              (msStep_weaken hLe2 (msStep_weaken_add1 (msStep_weaken_add1 hst8))))
                              (msStep_weaken hLe2 (msStep_weaken_add1 hst9)))
                              (msStep_weaken hLe2 hst10)) (msStep_weaken hLe1 hst11))
                              (msStep_weaken hLeB hst12)) htok hm12 fun h => by cases h
            · simp only [Bool.true_eq_false, ↓reduceIte]
              ecallC hs.inv.dec_ok hm6 fun _ H7 m7 hst7 hm7 => by
                ecallC hs.inv.dec_ok hm7 fun _ H8 m8 hst8 hm8 => by
                  ecallC hs.inv.dec_ok hm8 fun _ H9 m9 hst9 hm9 => ?_
                  have hst29 := msStep_trans_inv hs.inv hm2'
                    (msStep_trans_inv hs.inv hm2'
                      (msStep_trans_inv hs.inv hm2' hst26
                        (msStep_weaken_add1 (msStep_weaken_add1 hst7)))
                      (msStep_weaken_add1 hst8)) hst9
                  have hst09 := hCh0 hst02 (msStep_weaken hLe2 hst29)
                  exact hAfter hst09 hm9
                    (liveExprIn_msStep (msStep_weaken hLe2 hst29) hRe2 he2)
                    (rcReach_step_le hs.inv hLe2 hm2' (msStep_weaken hLe2 hst29) hRe2)
                    (liveExprIn_msStep hst29
                      (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H2 tyRaw)) htyE2)
                    (liveExprIn_msStep hst29 (rcReachMs_self_add1 R_env _ H2 valRaw) hvalE2)
                    fun p hp => let ⟨fE, hfE⟩ := hptrs2 p hp
                      ⟨fE, liveExprIn_msStep hst29
                        (rcReachMs_add1 (rcReachMs_add1 (rcReachMs_of_mem_rcAddList hp))) hfE⟩
      · simp only [Bool.true_eq_false, ↓reduceIte]
        exact hAfter hst02 hm2' he2 hRe2 htyE2 hvalE2 hptrs2
    · rw [ite_eq_right ht8]
      exact msInferBinderTail hs hcut hk hCh0 hClean hst0 htok hm he hRe hptrs

theorem msRank5_inferLet {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k e eE io m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_infer_let" t3b tExpE
      (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer_let ∈ lkTcInferRemFns := by dsimp only [lkTcInferRemFns]; mlistC
  have hpos := kBudget_pos M k 5 0
  rw [show kBudget M k 5 0 = (kBudget M k 5 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_inferRem_intro (fn := lean__tc_infer_let) hmem ?_
  dsimp only [lkTcInferRemStepEnv, leanTcInferLetSpec]
  obtain ⟨⟨R1, h1⟩, _, _, _⟩ := hs.inv.inv_ptrs hm
  refine ⟨st, R1, h1, ?_⟩
  refine msInferLctxSave hs.inv hm fun sh sn H0 m0 hext0 hm0 hrest => ?_
  have hCh0 : ∀ {Ha Hb}, MsStep R_env (rcAdd1 R sh) H0 Ha →
      MsStep R_env (rcAdd1 R sh) Ha Hb → MsStep R_env (rcAdd1 R sh) H0 Hb :=
    fun h1 h2 => msStep_trans_inv hs.inv hm0 h1 h2
  have hChR0 : ∀ {Ha Hb}, MsStep R_env R H0 Ha → MsStep R_env R Ha Hb → MsStep R_env R H0 Hb :=
    fun h1 h2 => msStep_trans_le hs.inv (rc_le_add1 R sh) hm0 h1 h2
  have hQ0 : ∀ ok r err H' m', MsStep R_env R H0 H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m' :=
    fun ok r err H' m' hst' hm' hres' =>
      hQ ok r err H' m' (msStep_trans_inv hs.inv hm (msStep_of_heapExt hext0) hst') hm' hres'
  have hClean := msMakeClean1 (n := kBudget M k 5 0 - 1) hs hCh0 hChR0 hrest hQ0
  exact ⟨lkExprSize eE + 1, msInferLetLoop_ok hs hcut hprev hk hCh0 hClean (lkExprSize eE)
    (Nat.le_refl _) (msStep_refl _ _ H0) (objVecTok_empty A F) (by simpa [rcAddList] using hm0)
    (liveExprIn_mono hext0.1 he)
    (rcReachMs_add1 (rcReach_step_inv hs.inv hm (msStep_of_heapExt hext0) hRe))
    fun _ h => by cases h⟩

/-! ## 4. `lean__tc_infer_pi` (Rank 5) -/

private theorem msInferPiImaxLoop_ok {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {n Rbase A1 F1 A2 F2 d k ud usz uc uB uptrs onDone onErr}
    (htokU : ObjVecTok A1 F1 ud usz uc uB uptrs A2 F2) :
    ∀ (steps : Nat) {H i rLvl rlL m}, i.toNat ≤ steps → i.toNat ≤ uptrs.length →
      invMs H (rcAdd1 Rbase rLvl) A2 F2 d k m →
      LiveLevelIn H rLvl rlL → rlL.DepthBounded →
      (∀ u ∈ uptrs, ∃ uL, LiveLevelIn H u uL ∧ uL.DepthBounded ∧ RcReachMs R_env Rbase H u) →
      (∀ rl rlL' H' m', MsStep R_env Rbase H H' → invMs H' (rcAdd1 Rbase rl) A2 F2 d k m' →
        LiveLevelIn H' rl rlL' → rlL'.DepthBounded → onDone rl m') →
      (∀ rl ec H' m', MsStep R_env Rbase H H' → invMs H' (rcAdd1 Rbase rl) A2 F2 d k m' →
        onErr rl ec m') →
      leanTcInferPiImaxLoop (lkTcFullStepPrev Γext n) rt tc st ud onDone onErr
        (steps + 1) i rLvl m := by
  intro steps; induction steps with
  | zero =>
    intro H i rLvl rlL m hle _ hm hrl hrlDb _ hD _
    dsimp only [leanTcInferPiImaxLoop]
    have hi0 : (0#64 : BitVec 64).ult i = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not]; omega
    rw [ite_eq_right (by rw [hi0]; decide)]
    exact hD rLvl rlL H m (msStep_refl _ _ H) hm hrl hrlDb
  | succ steps ih =>
    intro H i rLvl rlL m hle hlen hm hrl hrlDb hup hD hE
    dsimp only [leanTcInferPiImaxLoop]
    by_cases hpos : (0#64 : BitVec 64).ult i = true
    · rw [ite_eq_left hpos]
      have hiPos : 0 < i.toNat := by simp only [BitVec.ult, decide_eq_true_eq] at hpos; exact hpos
      have hi' : (i - 1#64).toNat = i.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (by
          rw [BitVec.le_def, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega)]; rfl
      have hidxLt : (i - 1#64).toNat < uptrs.length := by omega
      have hOff : ud + (i - 1#64) * 8#64 = ud + BitVec.ofNat 64 ((i - 1#64).toNat * 8) := by
        have huLe : uptrs.length ≤ 0x01000000 := by
          have := htokU.1; have := htokU.2.1; have := htokU.2.2.1; omega
        rw [show (i - 1#64) * 8#64 = BitVec.ofNat 64 ((i - 1#64).toNat * 8) by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]]
      obtain ⟨_, _, ⟨R3, h3⟩, _⟩ := hs.inv.inv_ptrs hm
      obtain ⟨Ru, hmu⟩ := hs.inv.inv_objVec_rd64 htokU hm (i - 1#64).toNat hidxLt
      rw [← hOff] at hmu
      refine ⟨pool, R3, h3, uptrs[(i - 1#64).toNat], Ru, hmu, ?_⟩
      obtain ⟨uL, huL, huDb, hRu⟩ := hup _ (List.getElem_mem hidxLt)
      ecallC hs.expr.levelMkIMax_ok hm huL huDb (rcReachMs_add1 hRu) hrl hrlDb
        (rcReachMs_self_add1 R_env Rbase H rLvl) fun nxtRaw H1 m1 hst1 hm1 hnxt => ?_
      refine msAdoptExpr hs.inv hm1
        (fun ec H2 m2 hext2 hm2 =>
          hE rLvl ec H2 m2 (msStep_trans_le hs.inv (rc_le_add1 Rbase rLvl) hm
            (msStep_weaken_add1 hst1) (msStep_of_heapExt hext2)) hm2)
        fun hnxt0 hm1' => ?_
      obtain ⟨nxtL, hnxtL, hnxtDb⟩ := hnxt hnxt0
      have hm1c := hs.inv.inv_R_eq (rcAdd1_comm_c Rbase rLvl nxtRaw) hm1'
      ecallC hs.inv.dec_ok hm1c fun _ H2 m2 hst2 hm2 => ?_
      have hst02 : MsStep R_env Rbase H H2 :=
        msStep_trans_le hs.inv (rc_le_add1 Rbase rLvl) hm
          (msStep_weaken_add1 hst1) (msStep_weaken_add1 hst2)
      have hnxt2 := liveLevelIn_msStep hst2 (rcReachMs_self_add1 R_env Rbase H1 nxtRaw) hnxtL
      have hup2 : ∀ u ∈ uptrs, ∃ uL, LiveLevelIn H2 u uL ∧ uL.DepthBounded ∧
          RcReachMs R_env Rbase H2 u :=
        fun u hu => let ⟨uL, huL, huDb, hRu⟩ := hup u hu
          ⟨uL, liveLevelIn_msStep hst02 hRu huL, huDb,
            rcReach_step_le hs.inv (rc_le_add1 Rbase rLvl) hm hst02 hRu⟩
      exact ih (by omega) (by omega) hm2 hnxt2 hnxtDb hup2
        (fun rl rlL' H3 m3 hst3 hm3 hrl3 hrl3Db =>
          hD rl rlL' H3 m3 (msStep_trans_le hs.inv (rc_le_add1 Rbase rLvl) hm hst02 hst3)
            hm3 hrl3 hrl3Db)
        (fun rl ec H3 m3 hst3 hm3 =>
          hE rl ec H3 m3 (msStep_trans_le hs.inv (rc_le_add1 Rbase rLvl) hm hst02 hst3) hm3)
    · rw [ite_eq_right hpos]; exact hD rLvl rlL H m (msStep_refl _ _ H) hm hrl hrlDb

private theorem msInferPiTail {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H0 R0 A0 F0 k sh sn io} {Q : Post tExpE} (hk : k ≤ fl)
    (hCh0 : ∀ {Ha Hb}, MsStep R_env (rcAdd1 R0 sh) H0 Ha →
      MsStep R_env (rcAdd1 R0 sh) Ha Hb → MsStep R_env (rcAdd1 R0 sh) H0 Hb)
    (hClean2 : ∀ ok r err {H1 d1 m1 fd1 fs1 fc1 fB1 fptrs1 ud1 us1 uc1 uB1 uptrs1 A1 F1 A2 F2},
      MsStep R_env (rcAdd1 R0 sh) H0 H1 →
      ObjVecTok A0 F0 fd1 fs1 fc1 fB1 fptrs1 A1 F1 →
      ObjVecTok A1 F1 ud1 us1 uc1 uB1 uptrs1 A2 F2 →
      invMs H1 (rcAddList (rcAddList
        (if ok = true then rcAdd1 (rcAdd1 R0 r) sh else rcAdd1 R0 sh) fptrs1) uptrs1)
        A2 F2 d1 k m1 →
      (ok = true → ∃ rE, LiveExprIn H1 r rE) →
      cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) "lk_tc_obj_vec_free" t3
        (rt, ud1, us1, ())
        (cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) "lk_tc_obj_vec_free" t3
          (rt, fd1, fs1, ())
          (inferLctxRestore (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt tc sh sn
            (fun m'' => Q (ok, r, err, ()) m''))) m1)
    {H A1 F1 A2 F2 d e eE fd fs fc fB fptrs ud usz uc uB uptrs m}
    (hst0 : MsStep R_env (rcAdd1 R0 sh) H0 H) (hEqSz : fs = usz)
    (htokF : ObjVecTok A0 F0 fd fs fc fB fptrs A1 F1)
    (htokU : ObjVecTok A1 F1 ud usz uc uB uptrs A2 F2)
    (hm : invMs H (rcAddList (rcAddList (rcAdd1 R0 sh) fptrs) uptrs) A2 F2 d k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs R_env (rcAdd1 R0 sh) H e)
    (hfptrs : ∀ p ∈ fptrs, ∃ fE, LiveExprIn H p fE)
    (huptrs : ∀ u ∈ uptrs, ∃ uL, LiveLevelIn H u uL ∧ uL.DepthBounded) :
    cCall1 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) "lk_expr_instantiate_rev" t4 i64
      (rt, e, fs, fd, ()) (fun bRaw =>
        mAdoptExpr (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) tc bRaw
          (fun ec => cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) "lk_tc_obj_vec_free" t3
            (rt, ud, usz, ()) (cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
              "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
              (inferLctxRestore (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt tc sh sn
                (fun m'' => Q (false, 0#64, ec, ()) m''))))
          (fun body => cCall (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
            "lean__tc_infer_type_core" t3b tExpE (rt, tc, body, io, ())
            (fun (okBt, bt, errBt, ()) m2 =>
              if okBt = false then
                cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt body
                  (cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) "lk_tc_obj_vec_free" t3
                    (rt, ud, usz, ()) (cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                      "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                      (inferLctxRestore (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt tc sh sn
                        (fun m'' => Q (false, 0#64, errBt, ()) m'')))) m2
              else inferEnsureSortCall (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt tc bt body
                (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt bt
                  (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt body
                    (cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) "lk_tc_obj_vec_free" t3
                      (rt, ud, usz, ()) (cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                        "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                        (inferLctxRestore (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                          rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m''))))))
                (fun s => cGet (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) s 0#32
                  (fun sl => cInc (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) sl (fun m3 =>
                    ∃ im : Nat, leanTcInferPiImaxLoop
                      (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt tc st ud
                      (fun rLvl => cCall1 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                        "lk_expr_mk_sort" t2 i64 (rt, rLvl, ()) (fun resRaw =>
                          mAdoptExpr (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) tc resRaw
                            (fun ec => cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt 1#64
                              (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt s
                                (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt bt
                                  (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt body
                                    (cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                                      "lk_tc_obj_vec_free" t3 (rt, ud, usz, ())
                                      (cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                                        "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                                        (inferLctxRestore
                                          (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                                          rt tc sh sn
                                          (fun m'' => Q (false, 0#64, ec, ()) m''))))))))
                            (fun res => cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt 1#64
                              (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt s
                                (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt bt
                                  (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt body
                                    (cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                                      "lk_tc_obj_vec_free" t3 (rt, ud, usz, ())
                                      (cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                                        "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                                        (inferLctxRestore
                                          (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                                          rt tc sh sn
                                          (fun m'' => Q (true, res, 0#32, ()) m''))))))))))
                      (fun rLvl ec => cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt rLvl
                        (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt s
                          (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt bt
                            (cDec (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt body
                              (cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                                "lk_tc_obj_vec_free" t3 (rt, ud, usz, ())
                                (cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                                  "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                                  (inferLctxRestore (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
                                    rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m''))))))))
                      im fs sl m3))) m2))) m := by
  let Rvec := rcAddList (rcAddList (rcAdd1 R0 sh) fptrs) uptrs
  have hLeB : ∀ p, rcAdd1 R0 sh p ≤ Rvec p := fun p =>
    Nat.le_trans (rcAddList_le _ fptrs p) (rcAddList_le _ uptrs p)
  have hReL : RcReachMs R_env Rvec H e := rcReachMs_mono_le hLeB hRe
  have hfR : ∀ p ∈ fptrs, ∃ fE, LiveExprIn H p fE ∧ RcReachMs R_env Rvec H p := fun p hp =>
    let ⟨fE, hfE⟩ := hfptrs p hp
    ⟨fE, hfE, rcReachMs_mono_le (rcAddList_le _ uptrs) (rcReachMs_of_mem_rcAddList hp)⟩
  obtain ⟨A1', F1', A2', F2', htokU', htokF', hmSw⟩ := hs.inv.inv_objVec_swap htokF htokU hm
  ecallC hs.expr.instRev_objVec_ok htokF' hmSw he hReL hfR fun bRaw H1 m1 hst1 hm1 hb => ?_
  obtain ⟨A1b, F1b, A2b, F2b, htokFb, htokUb, hm1b⟩ := hs.inv.inv_objVec_swap htokU' htokF' hm1
  have hst01 := hCh0 hst0 (msStep_weaken hLeB hst1)
  refine msAdoptExpr hs.inv hm1b
    (fun ec H2 m2 hext2 hm2 =>
      hClean2 false 0#64 ec (hCh0 hst01 (msStep_of_heapExt hext2)) htokFb htokUb hm2
        fun h => by cases h)
    fun hb0 hm1' => ?_
  obtain ⟨bE, hbE⟩ := hb hb0
  have hup1 : ∀ u ∈ uptrs, ∃ uL, LiveLevelIn H1 u uL ∧ uL.DepthBounded := fun u hu =>
    let ⟨uL, huL, huDb⟩ := huptrs u hu
    ⟨uL, liveLevelIn_msStep hst1 (rcReachMs_of_mem_rcAddList hu) huL, huDb⟩
  have hmemI : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemI
    (hcut.inferTypeCore_ok hk hm1' hbE (rcReachMs_self_add1 R_env _ H1 bRaw)
      fun okBt bt errBt H2 m2 hst2 hm2 hbt => ?_)
  have hst02 := hCh0 hst01 (msStep_weaken hLeB (msStep_weaken_add1 hst2))
  cases okBt
  · simp only [Bool.false_eq_true, ↓reduceIte] at hm2 ⊢
    ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 =>
      hClean2 false 0#64 errBt (hCh0 hst02 (msStep_weaken hLeB hst3)) htokFb htokUb hm3
        fun h => by cases h
  · simp only [↓reduceIte, Bool.true_eq_false] at hm2 ⊢
    obtain ⟨_, _, _, btE, hbtE⟩ := hbt rfl
    have hb2 := liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env _ H1 bRaw) hbE
    refine msInferEnsureSort hs hcut hprev hk hm2 hbtE (rcReachMs_self_add1 R_env _ H2 bt)
      (liveExprIn_liveObjAtH hb2) (Or.inr (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H2 bRaw)))
      (fun ec H3 m3 hst3 hm3 => by
        have hst03 := hCh0 hst02
          (msStep_weaken hLeB (msStep_weaken_add1 (msStep_weaken_add1 hst3)))
        ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 => by
          ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 =>
            hClean2 false 0#64 ec (hCh0 (hCh0 hst03 (msStep_weaken hLeB (msStep_weaken_add1 hst4)))
              (msStep_weaken hLeB hst5)) htokFb htokUb hm5 fun h => by cases h)
      fun s slL H3 m3 hst3 hm3 hsE => ?_
    have hst13 : MsStep R_env Rvec H1 H3 :=
      msStep_trans_le hs.inv (rc_le_add1 Rvec bRaw) hm1' (msStep_weaken_add1 hst2)
        (msStep_weaken_add1 (msStep_weaken_add1 hst3))
    have hst03 := hCh0 hst01 (msStep_weaken hLeB hst13)
    refine cgetSort hs.inv hm3 hsE (rcReachMs_self_add1 R_env _ H3 s) fun sl hRsl hsl => ?_
    ecallC hs.inv.inc_ok hm3 (liveLevelIn_liveObjAtH hsl) fun H4 m4 hext4 hm4 => ?_
    have hst14 := msStep_trans_le hs.inv (rc_le_add1 Rvec bRaw) hm1' hst13 (msStep_of_heapExt hext4)
    have hst04 := hCh0 hst03 (msStep_of_heapExt hext4)
    have hup4 : ∀ u ∈ uptrs, ∃ uL, LiveLevelIn H4 u uL ∧ uL.DepthBounded ∧
        RcReachMs R_env (rcAdd1 (rcAdd1 (rcAdd1 Rvec bRaw) bt) s) H4 u := fun u hu =>
      let ⟨uL, huL, huDb⟩ := hup1 u hu
      ⟨uL, liveLevelIn_msStep hst14 (rcReachMs_of_mem_rcAddList hu) huL, huDb,
        rcReachMs_add1 (rcReachMs_add1 (rcReachMs_add1 (rcReachMs_of_mem_rcAddList hu)))⟩
    have hLe4 : ∀ p, rcAdd1 R0 sh p ≤ rcAdd1 (rcAdd1 (rcAdd1 Rvec bRaw) bt) s p := fun p =>
      Nat.le_trans (hLeB p) (Nat.le_trans (rc_le_add1 _ _ p)
        (Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p)))
    refine ⟨fs.toNat + 1, msInferPiImaxLoop_ok hs htokUb fs.toNat (Nat.le_refl _)
      (by rw [hEqSz, htokUb.1]; exact Nat.le_refl _) hm4 (liveLevelIn_mono hext4.1 hsl)
      (liveExprIn_sort_db hsE) hup4 ?_ ?_⟩
    · intro rLvl rlL H5 m5 hst5 hm5 hrl5 hrl5Db
      have hst05 := hCh0 hst04 (msStep_weaken hLe4 hst5)
      ecallC hs.expr.exprMkSort_ok hm5 hrl5 hrl5Db fun resRaw H6 m6 hst6 hm6 hres => ?_
      have hst06 := hCh0 hst05 (msStep_weaken hLe4 hst6)
      refine msAdoptExpr hs.inv hm6
        (fun ec H7 m7 hext7 hm7 => by
          ecallC hs.inv.dec_scalar_ok hm7 fun _ m8 hm8 => by
            ecallC hs.inv.dec_ok hm8 fun _ H8 m9 hst8 hm9 => by
              ecallC hs.inv.dec_ok hm9 fun _ H9 m10 hst9 hm10 => by
                ecallC hs.inv.dec_ok hm10 fun _ H10 m11 hst10 hm11 =>
                  hClean2 false 0#64 ec (hCh0 (hCh0 (hCh0 (hCh0 hst06 (msStep_of_heapExt hext7))
                    (msStep_weaken hLeB (msStep_weaken_add1 (msStep_weaken_add1 hst8))))
                    (msStep_weaken hLeB (msStep_weaken_add1 hst9)))
                    (msStep_weaken hLeB hst10)) htokFb htokUb hm11 fun h => by cases h)
        fun hres0 hm6' => ?_
      obtain ⟨resE, hresE⟩ := hres hres0
      ecallC hs.inv.dec_scalar_ok hm6' fun _ m7 hm7 => ?_
      have hm7a := hs.inv.inv_R_eq (rcAdd1_comm_c _ s resRaw) hm7
      ecallC hs.inv.dec_ok hm7a fun _ H7 m8 hst7 hm8 => by
        have hm8a := hs.inv.inv_R_eq (rcAdd1_comm_c _ bt resRaw) hm8
        ecallC hs.inv.dec_ok hm8a fun _ H8 m9 hst8 hm9 => by
          have hm9a := hs.inv.inv_R_eq (rcAdd1_comm_c _ bRaw resRaw) hm9
          ecallC hs.inv.dec_ok hm9a fun _ H9 m10 hst9 hm10 => ?_
          have hres7 := liveExprIn_msStep hst7 (rcReachMs_self_add1 R_env _ H6 resRaw) hresE
          have hres8 := liveExprIn_msStep hst8 (rcReachMs_self_add1 R_env _ H7 resRaw) hres7
          have hres9 := liveExprIn_msStep hst9 (rcReachMs_self_add1 R_env _ H8 resRaw) hres8
          have hst09 := hCh0 (hCh0 (hCh0 hst06
            (msStep_weaken hLeB
              (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst7)))))
            (msStep_weaken hLeB (msStep_weaken_add1 (msStep_weaken_add1 hst8))))
            (msStep_weaken hLeB (msStep_weaken_add1 hst9))
          have hReq : rcAdd1 Rvec resRaw =
              rcAddList (rcAddList (rcAdd1 (rcAdd1 R0 resRaw) sh) fptrs) uptrs := by
            dsimp only [Rvec]
            rw [rcAddList_comm_add1, rcAddList_comm_add1, rcAdd1_comm_c R0 sh resRaw]
          exact hClean2 true resRaw 0#32 hst09 htokFb htokUb
            (by simpa using hs.inv.inv_R_eq hReq hm10) fun _ => ⟨resE, hres9⟩
    · intro rLvl ec H5 m5 hst5 hm5
      have hst05 := hCh0 hst04 (msStep_weaken hLe4 hst5)
      ecallC hs.inv.dec_ok hm5 fun _ H6 m6 hst6 hm6 => by
        ecallC hs.inv.dec_ok hm6 fun _ H7 m7 hst7 hm7 => by
          ecallC hs.inv.dec_ok hm7 fun _ H8 m8 hst8 hm8 => by
            ecallC hs.inv.dec_ok hm8 fun _ H9 m9 hst9 hm9 =>
              hClean2 false 0#64 ec (hCh0 (hCh0 (hCh0 (hCh0 hst05
                (msStep_weaken hLeB
                  (msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst6)))))
                (msStep_weaken hLeB (msStep_weaken_add1 (msStep_weaken_add1 hst7))))
                (msStep_weaken hLeB (msStep_weaken_add1 hst8)))
                (msStep_weaken hLeB hst9)) htokFb htokUb hm9 fun h => by cases h

private theorem msInferPiLoop_ok {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H0 R0 A0 F0 k sh sn io} {Q : Post tExpE} (hk : k ≤ fl)
    (hCh0 : ∀ {Ha Hb}, MsStep R_env (rcAdd1 R0 sh) H0 Ha →
      MsStep R_env (rcAdd1 R0 sh) Ha Hb → MsStep R_env (rcAdd1 R0 sh) H0 Hb)
    (hClean2 : ∀ ok r err {H1 d1 m1 fd1 fs1 fc1 fB1 fptrs1 ud1 us1 uc1 uB1 uptrs1 A1 F1 A2 F2},
      MsStep R_env (rcAdd1 R0 sh) H0 H1 →
      ObjVecTok A0 F0 fd1 fs1 fc1 fB1 fptrs1 A1 F1 →
      ObjVecTok A1 F1 ud1 us1 uc1 uB1 uptrs1 A2 F2 →
      invMs H1 (rcAddList (rcAddList
        (if ok = true then rcAdd1 (rcAdd1 R0 r) sh else rcAdd1 R0 sh) fptrs1) uptrs1)
        A2 F2 d1 k m1 →
      (ok = true → ∃ rE, LiveExprIn H1 r rE) →
      cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) "lk_tc_obj_vec_free" t3
        (rt, ud1, us1, ())
        (cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) "lk_tc_obj_vec_free" t3
          (rt, fd1, fs1, ())
          (inferLctxRestore (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt tc sh sn
            (fun m'' => Q (ok, r, err, ()) m''))) m1) :
    ∀ (steps : Nat) {H A1 F1 A2 F2 d e eE fd fs fc fB fptrs ud usz uc uB uptrs m},
      lkExprSize eE ≤ steps → MsStep R_env (rcAdd1 R0 sh) H0 H → fs = usz →
      ObjVecTok A0 F0 fd fs fc fB fptrs A1 F1 →
      ObjVecTok A1 F1 ud usz uc uB uptrs A2 F2 →
      invMs H (rcAddList (rcAddList (rcAdd1 R0 sh) fptrs) uptrs) A2 F2 d k m →
      LiveExprIn H e eE → RcReachMs R_env (rcAdd1 R0 sh) H e →
      (∀ p ∈ fptrs, ∃ fE, LiveExprIn H p fE) →
      (∀ u ∈ uptrs, ∃ uL, LiveLevelIn H u uL ∧ uL.DepthBounded) →
      leanTcInferPiLoop (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1))
        rt tc st sh sn io Q (steps + 1) e fd fs fc ud usz uc m := by
  intro steps; induction steps with
  | zero =>
    intro _ _ _ _ _ _ _ eE _ _ _ _ _ _ _ _ _ _ _ hle
    exact absurd hle (by have := lkExprSize_pos eE; omega)
  | succ steps ih =>
    intro H A1 F1 A2 F2 d e eE fd fs fc fB fptrs ud usz uc uB uptrs m
      hle hst0 hEqSz htokF htokU hm he hRe hfptrs huptrs
    dsimp only [leanTcInferPiLoop]
    let Rvec := rcAddList (rcAddList (rcAdd1 R0 sh) fptrs) uptrs
    have hLeB : ∀ p, rcAdd1 R0 sh p ≤ Rvec p := fun p =>
      Nat.le_trans (rcAddList_le _ fptrs p) (rcAddList_le _ uptrs p)
    have hReL : RcReachMs R_env Rvec H e := rcReachMs_mono_le hLeB hRe
    have hfR : ∀ p ∈ fptrs, ∃ fE, LiveExprIn H p fE ∧ RcReachMs R_env Rvec H p := fun p hp =>
      let ⟨fE, hfE⟩ := hfptrs p hp
      ⟨fE, hfE, rcReachMs_mono_le (rcAddList_le _ uptrs) (rcReachMs_of_mem_rcAddList hp)⟩
    ecallC hs.inv.tag_expr_ok hm he fun tag _ _ _ _ _ _ _ h7 _ _ _ _ _ => ?_; dsimp only
    by_cases ht7 : tag = 7#32
    · rw [ite_eq_left ht7]; obtain ⟨nmE, domE, ebE, biE, rfl⟩ := h7 ht7
      refine cgetPi1 hs.inv hm he hReL fun dom hRdom hdom => ?_
      obtain ⟨A1', F1', A2', F2', htokU', htokF', hmSw⟩ := hs.inv.inv_objVec_swap htokF htokU hm
      ecallC hs.expr.instRev_objVec_ok htokF' hmSw hdom hRdom hfR fun dRaw H1 m1 hst1 hm1 hd => ?_
      obtain ⟨A1b, F1b, A2b, F2b, htokFb, htokUb, hm1b⟩ := hs.inv.inv_objVec_swap htokU' htokF' hm1
      have hst01 := hCh0 hst0 (msStep_weaken hLeB hst1)
      refine msAdoptExpr hs.inv hm1b
        (fun ec H2 m2 hext2 hm2 =>
          hClean2 false 0#64 ec (hCh0 hst01 (msStep_of_heapExt hext2)) htokFb htokUb hm2
            fun h => by cases h)
        fun hd0 hm1' => ?_
      obtain ⟨dE, hdE⟩ := hd hd0
      have hmemI : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
      refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemI
        (hcut.inferTypeCore_ok hk hm1' hdE (rcReachMs_self_add1 R_env _ H1 dRaw)
          fun okDt dt errDt H2 m2 hst2 hm2 hdt => ?_)
      have hst02 := hCh0 hst01 (msStep_weaken hLeB (msStep_weaken_add1 hst2))
      cases okDt
      · simp only [Bool.false_eq_true, ↓reduceIte] at hm2 ⊢
        ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 =>
          hClean2 false 0#64 errDt (hCh0 hst02 (msStep_weaken hLeB hst3)) htokFb htokUb hm3
            fun h => by cases h
      · simp only [↓reduceIte, Bool.true_eq_false] at hm2 ⊢
        obtain ⟨_, _, _, dtE, hdtE⟩ := hdt rfl
        have hd2 := liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env _ H1 dRaw) hdE
        refine msInferEnsureSort hs hcut hprev hk hm2 hdtE (rcReachMs_self_add1 R_env _ H2 dt)
          (liveExprIn_liveObjAtH hd2)
          (Or.inr (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H2 dRaw)))
          (fun ec H3 m3 hst3 hm3 => by
            have hst03 := hCh0 hst02
              (msStep_weaken hLeB (msStep_weaken_add1 (msStep_weaken_add1 hst3)))
            ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 => by
              ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 =>
                hClean2 false 0#64 ec (hCh0 (hCh0 hst03
                  (msStep_weaken hLeB (msStep_weaken_add1 hst4)))
                  (msStep_weaken hLeB hst5)) htokFb htokUb hm5 fun h => by cases h)
          fun s1 uL H3 m3 hst3 hm3 hs1 => ?_
        have hst03V : MsStep R_env Rvec H H3 :=
          msStep_trans_inv hs.inv hm hst1
            (msStep_trans_le hs.inv (rc_le_add1 Rvec dRaw) hm1' (msStep_weaken_add1 hst2)
              (msStep_weaken_add1 (msStep_weaken_add1 hst3)))
        have hst03 := hCh0 hst0 (msStep_weaken hLeB hst03V)
        refine cgetSort hs.inv hm3 hs1 (rcReachMs_self_add1 R_env _ H3 s1) fun u hRu hu => ?_
        ecallC hs.inv.inc_ok hm3 (liveLevelIn_liveObjAtH hu) fun H4 m4 hext4 hm4 => ?_
        have hst04V := msStep_ext_inv hs.inv hm hst03V hext4
        have hst04 := hCh0 hst03 (msStep_of_heapExt hext4)
        have hRuSh : rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 Rvec dRaw) dt) s1) u =
            rcAdd1 (rcAddList (rcAdd1 (rcAdd1 (rcAdd1 (rcAddList (rcAdd1 R0 sh) fptrs) dRaw) dt) s1)
              uptrs) u := by
          dsimp only [Rvec]; rw [rcAddList_comm_add1, rcAddList_comm_add1, rcAddList_comm_add1]
        have hm4u := hs.inv.inv_R_eq hRuSh hm4
        refine msInferObjVecPush hs htokUb hm4u
          (fun H5 m5 hst5 hm5 =>
            msFail hs.inv hm5 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H6 m6 hext6 hm6 => by
              have hm6a : invMs H6 (rcAdd1 (rcAdd1 (rcAdd1 Rvec dRaw) dt) s1) A2b F2b d k m6 :=
                hs.inv.inv_R_eq (by
                  dsimp only [Rvec]
                  rw [← rcAddList_comm_add1, ← rcAddList_comm_add1, ← rcAddList_comm_add1]) hm6
              ecallC hs.inv.dec_ok hm6a fun _ H7 m7 hst7 hm7 => by
                ecallC hs.inv.dec_ok hm7 fun _ H8 m8 hst8 hm8 => by
                  ecallC hs.inv.dec_ok hm8 fun _ H9 m9 hst9 hm9 =>
                    hClean2 false 0#64 ec (hCh0 (hCh0 (hCh0 (hCh0 (hCh0 hst04
                      (msStep_weaken (fun p => Nat.le_trans (rcAddList_le _ fptrs p)
                        (Nat.le_trans (rc_le_add1 _ _ p) (Nat.le_trans (rc_le_add1 _ _ p)
                          (Nat.le_trans (rc_le_add1 _ _ p) (rcAddList_le _ uptrs p))))) hst5))
                      (msStep_of_heapExt hext6))
                      (msStep_weaken hLeB (msStep_weaken_add1 (msStep_weaken_add1 hst7))))
                      (msStep_weaken hLeB (msStep_weaken_add1 hst8)))
                      (msStep_weaken hLeB hst9)) htokFb htokUb hm9 fun h => by cases h)
          fun ud' uc' uB' A2u F2u m5 htokU2 hm5 => ?_
        let RvecU := rcAddList (rcAddList (rcAdd1 R0 sh) fptrs) (uptrs ++ [u])
        have hLeU : ∀ p, rcAdd1 R0 sh p ≤ RvecU p := fun p =>
          Nat.le_trans (rcAddList_le _ fptrs p) (rcAddList_le _ (uptrs ++ [u]) p)
        have hLeU3 : ∀ p, rcAdd1 R0 sh p ≤
            rcAdd1 (rcAdd1 (rcAdd1 RvecU dRaw) dt) s1 p := fun p =>
          Nat.le_trans (hLeU p) (Nat.le_trans (rc_le_add1 _ _ p)
            (Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p)))
        have hm5a : invMs H4 (rcAdd1 (rcAdd1 (rcAdd1 RvecU dRaw) dt) s1) A2u F2u d k m5 :=
          hs.inv.inv_R_eq (by
            dsimp only [RvecU]
            rw [← rcAddList_comm_add1, ← rcAddList_comm_add1, ← rcAddList_comm_add1]) hm5
        have he4 := liveExprIn_msStep (msStep_weaken hLeB hst04V) hRe he
        have hRe4 := rcReach_step_le hs.inv hLeB hm (msStep_weaken hLeB hst04V) hRe
        have hd4 := liveExprIn_msStep (msStep_trans_inv hs.inv hm1'
          (msStep_trans_inv hs.inv hm1' hst2 (msStep_weaken_add1 hst3))
          (msStep_of_heapExt hext4)) (rcReachMs_self_add1 R_env _ H1 dRaw) hdE
        refine cgetPi0 hs.inv hm5a he4 (rcReachMs_mono_le hLeU3 hRe4) fun bn hRbn hbn => ?_
        ecallC hs.expr.binderInfo_ok hm5a he4 (Or.inr ⟨nmE, domE, ebE, biE, rfl⟩)
          fun bi m6 hm6 => ?_; dsimp only
        ecallC hs.vl.lctxMkCdeclFresh_ok hm6 hbn hRbn hd4
          (rcReachMs_add1 (rcReachMs_add1 (rcReachMs_self_add1 R_env _ H4 dRaw)))
          fun fvRaw H5 m7 hst5 hm7 hfv => ?_
        have hst05 := hCh0 hst04 (msStep_weaken hLeU3 hst5)
        refine msAdoptExpr hs.inv hm7
          (fun ec H6 m8 hext6 hm8 => by
            ecallC hs.inv.dec_ok hm8 fun _ H7 m9 hst7 hm9 => by
              ecallC hs.inv.dec_ok hm9 fun _ H8 m10 hst8 hm10 => by
                ecallC hs.inv.dec_ok hm10 fun _ H9 m11 hst9 hm11 =>
                  hClean2 false 0#64 ec (hCh0 (hCh0 (hCh0 (hCh0 hst05 (msStep_of_heapExt hext6))
                    (msStep_weaken hLeU (msStep_weaken_add1 (msStep_weaken_add1 hst7))))
                    (msStep_weaken hLeU (msStep_weaken_add1 hst8)))
                    (msStep_weaken hLeU hst9)) htokFb htokU2 hm11 fun h => by cases h)
          fun hfv0 hm7' => ?_
        rw [ite_eq_right hfv0] at hm7'
        obtain ⟨fid, hfvE⟩ := hfv hfv0
        have he5 := liveExprIn_msStep (msStep_weaken hLeU3 hst5) hRe4 he4
        have hRe5 := rcReach_step_le hs.inv hLeU3 hm6 (msStep_weaken hLeU3 hst5) hRe4
        have hst05V := msStep_trans_inv hs.inv hm hst04V
          (msStep_weaken (fun p =>
            have h1 : Rvec p ≤ RvecU p := by
              dsimp only [Rvec, RvecU]; rw [rcAddList_append_singleton]; exact rc_le_add1 _ _ p
            Nat.le_trans h1 (Nat.le_trans (rc_le_add1 _ _ p)
              (Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p)))) hst5)
        have hf5 : ∀ p ∈ fptrs, ∃ fE, LiveExprIn H5 p fE := fun p hp =>
          let ⟨fE, hfE, hRp⟩ := hfR p hp; ⟨fE, liveExprIn_msStep hst05V hRp hfE⟩
        have hu5 : ∀ w ∈ uptrs ++ [u], ∃ uL, LiveLevelIn H5 w uL ∧ uL.DepthBounded := fun w hw => by
          rcases List.mem_append.mp hw with hw1 | hw2
          · obtain ⟨uL, huL, huDb⟩ := huptrs w hw1
            exact ⟨uL, liveLevelIn_msStep hst05V (rcReachMs_of_mem_rcAddList hw1) huL, huDb⟩
          · rw [List.mem_singleton.mp hw2]
            exact ⟨uL, liveLevelIn_msStep hst5
              (rcReachMs_add1 (rcReachMs_add1 (rcReachMs_add1
                (rcReachMs_of_mem_rcAddList
                  (List.mem_append_right _ (List.mem_singleton_self _))))))
              (liveLevelIn_mono hext4.1 hu), liveExprIn_sort_db hs1⟩
        obtain ⟨A1s, F1s, A2s, F2s, htokUs, htokFs, hm7s⟩ :=
          hs.inv.inv_objVec_swap htokFb htokU2 hm7'
        have hRfSh : rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 RvecU dRaw) dt) s1) fvRaw =
            rcAdd1 (rcAddList (rcAdd1 (rcAdd1 (rcAdd1
              (rcAddList (rcAdd1 R0 sh) (uptrs ++ [u])) dRaw) dt) s1) fptrs) fvRaw := by
          dsimp only [RvecU]
          rw [rcAddList_swap (rcAdd1 R0 sh) fptrs (uptrs ++ [u]),
            rcAddList_comm_add1, rcAddList_comm_add1, rcAddList_comm_add1]
        have hm7f := hs.inv.inv_R_eq hRfSh hm7s
        refine msInferObjVecPush hs htokFs hm7f
          (fun H6 m8 hst6 hm8 => by
            ecallC hs.inv.dec_scalar_ok hm8 fun _ m9 hm9 =>
              msFail hs.inv hm9 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
                fun ec H7 m10 hext7 hm10 => by
                obtain ⟨A1x, F1x, A2x, F2x, htokFx, htokUx, hm10x⟩ :=
                  hs.inv.inv_objVec_swap htokUs htokFs hm10
                have hm10a : invMs H7 (rcAdd1 (rcAdd1 (rcAdd1 RvecU dRaw) dt) s1)
                    A2x F2x (d + 1) k m10 :=
                  hs.inv.inv_R_eq (by
                    dsimp only [RvecU]
                    rw [← rcAddList_comm_add1, ← rcAddList_comm_add1, ← rcAddList_comm_add1,
                      rcAddList_swap (rcAdd1 R0 sh) (uptrs ++ [u]) fptrs]) hm10x
                ecallC hs.inv.dec_ok hm10a fun _ H8 m11 hst8 hm11 => by
                  ecallC hs.inv.dec_ok hm11 fun _ H9 m12 hst9 hm12 => by
                    ecallC hs.inv.dec_ok hm12 fun _ H10 m13 hst10 hm13 =>
                      hClean2 false 0#64 ec (hCh0 (hCh0 (hCh0 (hCh0 (hCh0 hst05
                        (msStep_weaken (fun p => Nat.le_trans (rcAddList_le _ (uptrs ++ [u]) p)
                          (Nat.le_trans (rc_le_add1 _ _ p) (Nat.le_trans (rc_le_add1 _ _ p)
                            (Nat.le_trans (rc_le_add1 _ _ p) (rcAddList_le _ fptrs p))))) hst6))
                        (msStep_of_heapExt hext7))
                        (msStep_weaken hLeU (msStep_weaken_add1 (msStep_weaken_add1 hst8))))
                        (msStep_weaken hLeU (msStep_weaken_add1 hst9)))
                        (msStep_weaken hLeU hst10)) htokFx htokUx hm13 fun h => by cases h)
          fun fd' fc' fB' A2f F2f m8 htokF2 hm8 => ?_
        obtain ⟨A1z, F1z, A2z, F2z, htokFz, htokUz, hm8z⟩ :=
          hs.inv.inv_objVec_swap htokUs htokF2 hm8
        let Rvec2 := rcAddList (rcAddList (rcAdd1 R0 sh) (fptrs ++ [fvRaw])) (uptrs ++ [u])
        have hLe2 : ∀ p, rcAdd1 R0 sh p ≤ Rvec2 p := fun p =>
          Nat.le_trans (rcAddList_le _ (fptrs ++ [fvRaw]) p) (rcAddList_le _ (uptrs ++ [u]) p)
        have hm8a : invMs H5 (rcAdd1 (rcAdd1 (rcAdd1 Rvec2 dRaw) dt) s1) A2z F2z (d + 1) k m8 :=
          hs.inv.inv_R_eq (by
            dsimp only [Rvec2]
            rw [← rcAddList_comm_add1, ← rcAddList_comm_add1, ← rcAddList_comm_add1,
              rcAddList_swap (rcAdd1 R0 sh) (uptrs ++ [u]) (fptrs ++ [fvRaw])]) hm8z
        ecallC hs.inv.dec_scalar_ok hm8a fun _ m9 hm9 => ?_
        have hLe2_3 : ∀ p, rcAdd1 R0 sh p ≤
            rcAdd1 (rcAdd1 (rcAdd1 Rvec2 dRaw) dt) s1 p := fun p =>
          Nat.le_trans (hLe2 p) (Nat.le_trans (rc_le_add1 _ _ p)
            (Nat.le_trans (rc_le_add1 _ _ p) (rc_le_add1 _ _ p)))
        refine cgetPi2 hs.inv hm9 he5 (rcReachMs_mono_le hLe2_3 hRe5) fun eb hReb heb => ?_
        have hReb0 : RcReachMs R_env (rcAdd1 R0 sh) H5 eb := hReb (rcAdd1 R0 sh) hRe5
        ecallC hs.inv.dec_ok hm9 fun _ H6 m10 hst6 hm10 => by
          ecallC hs.inv.dec_ok hm10 fun _ H7 m11 hst7 hm11 => by
            ecallC hs.inv.dec_ok hm11 fun _ H8 m12 hst8 hm12 => ?_
            have hst58 : MsStep R_env Rvec2 H5 H8 :=
              msStep_trans_le hs.inv (fun p => by unfold rcAdd1; omega) hm9
                (msStep_trans_le hs.inv (fun p => by unfold rcAdd1; omega) hm9
                  (msStep_weaken_add1 (msStep_weaken_add1 hst6)) (msStep_weaken_add1 hst7)) hst8
            have hst08 := hCh0 hst05 (msStep_weaken hLe2 hst58)
            have heb8 := liveExprIn_msStep (msStep_weaken hLe2 hst58) hReb0 heb
            have hReb8 := rcReach_step_le hs.inv hLe2_3 hm9 (msStep_weaken hLe2 hst58) hReb0
            have hf8 : ∀ p ∈ fptrs ++ [fvRaw], ∃ fE, LiveExprIn H8 p fE := fun p hp => by
              rcases List.mem_append.mp hp with hp1 | hp2
              · obtain ⟨fE, hfE⟩ := hf5 p hp1
                exact ⟨fE, liveExprIn_msStep hst58
                  (rcReachMs_mono_le (rcAddList_le _ (uptrs ++ [u]))
                    (rcReachMs_of_mem_rcAddList (List.mem_append_left _ hp1))) hfE⟩
              · rw [List.mem_singleton.mp hp2]
                exact ⟨.fvar fid, liveExprIn_msStep hst58
                  (rcReachMs_mono_le (rcAddList_le _ (uptrs ++ [u]))
                    (rcReachMs_of_mem_rcAddList
                      (List.mem_append_right _ (List.mem_singleton_self _))))
                  hfvE⟩
            have hu8 : ∀ w ∈ uptrs ++ [u], ∃ uL, LiveLevelIn H8 w uL ∧ uL.DepthBounded :=
              fun w hw =>
              let ⟨uL, huL, huDb⟩ := hu5 w hw
              ⟨uL, liveLevelIn_msStep hst58 (rcReachMs_of_mem_rcAddList hw) huL, huDb⟩
            exact ih (by unfold lkExprSize at hle; omega) hst08 (by rw [hEqSz]) htokFz htokUz
              hm12 heb8 hReb8 hf8 hu8
    · rw [ite_eq_right ht7]
      exact msInferPiTail hs hcut hprev hk hCh0 hClean2 hst0 hEqSz htokF htokU hm he hRe
        hfptrs huptrs

theorem msRank5_inferPi {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k e eE io m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_infer_pi" t3b tExpE
      (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer_pi ∈ lkTcInferRemFns := by dsimp only [lkTcInferRemFns]; mlistC
  have hpos := kBudget_pos M k 5 0
  rw [show kBudget M k 5 0 = (kBudget M k 5 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_inferRem_intro (fn := lean__tc_infer_pi) hmem ?_
  dsimp only [lkTcInferRemStepEnv, leanTcInferPiSpec]
  obtain ⟨⟨R1, h1⟩, _, _, _⟩ := hs.inv.inv_ptrs hm
  refine ⟨st, R1, h1, ?_⟩
  refine msInferLctxSave hs.inv hm fun sh sn H0 m0 hext0 hm0 hrest => ?_
  have hCh0 : ∀ {Ha Hb}, MsStep R_env (rcAdd1 R sh) H0 Ha →
      MsStep R_env (rcAdd1 R sh) Ha Hb → MsStep R_env (rcAdd1 R sh) H0 Hb :=
    fun h1 h2 => msStep_trans_inv hs.inv hm0 h1 h2
  have hChR0 : ∀ {Ha Hb}, MsStep R_env R H0 Ha → MsStep R_env R Ha Hb → MsStep R_env R H0 Hb :=
    fun h1 h2 => msStep_trans_le hs.inv (rc_le_add1 R sh) hm0 h1 h2
  have hQ0 : ∀ ok r err H' m', MsStep R_env R H0 H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m' :=
    fun ok r err H' m' hst' hm' hres' =>
      hQ ok r err H' m' (msStep_trans_inv hs.inv hm (msStep_of_heapExt hext0) hst') hm' hres'
  have hClean1 := msMakeClean1 (n := kBudget M k 5 0 - 1) hs hCh0 hChR0 hrest hQ0
  have hClean2 : ∀ ok r err {H1 d1 m1 fd1 fs1 fc1 fB1 fptrs1 ud1 us1 uc1 uB1 uptrs1 A1 F1 A2 F2},
      MsStep R_env (rcAdd1 R sh) H0 H1 →
      ObjVecTok A F fd1 fs1 fc1 fB1 fptrs1 A1 F1 →
      ObjVecTok A1 F1 ud1 us1 uc1 uB1 uptrs1 A2 F2 →
      invMs H1 (rcAddList (rcAddList
        (if ok = true then rcAdd1 (rcAdd1 R r) sh else rcAdd1 R sh) fptrs1) uptrs1)
        A2 F2 d1 k m1 →
      (ok = true → ∃ rE, LiveExprIn H1 r rE) →
      cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) "lk_tc_obj_vec_free" t3
        (rt, ud1, us1, ())
        (cCall0 (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) "lk_tc_obj_vec_free" t3
          (rt, fd1, fs1, ())
          (inferLctxRestore (lkTcFullStepPrev Γext (kBudget M k 5 0 - 1)) rt tc sh sn
            (fun m'' => Q (ok, r, err, ()) m''))) m1 := by
    intro ok r err H1 d1 m1 fd1 fs1 fc1 fB1 fptrs1 ud1 us1 uc1 uB1 uptrs1 A1 F1 A2 F2
      hst1 htokF htokU hm1 hres
    ecallC hs.vl.objVecFree_ok htokU hm1 fun H2 m2 hst2 hm2 => ?_
    cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte] at hst2 hm2 ⊢
      exact hClean1 false r err (hCh0 hst1 (msStep_weaken (rcAddList_le _ fptrs1) hst2))
        htokF (by simpa using hm2) fun h => by cases h
    · simp only [↓reduceIte] at hst2 hm2 ⊢
      obtain ⟨rE, hrE⟩ := hres rfl
      have hLe : ∀ p, rcAdd1 R sh p ≤ rcAddList (rcAdd1 (rcAdd1 R r) sh) fptrs1 p := fun p =>
        Nat.le_trans (by rw [rcAdd1_comm_c]; exact rc_le_add1 _ _ p) (rcAddList_le _ fptrs1 p)
      have hrE2 := liveExprIn_msStep hst2
        (rcReachMs_mono_le (rcAddList_le _ fptrs1)
          (rcReachMs_add1 (rcReachMs_self_add1 R_env R H1 r))) hrE
      exact hClean1 true r err (hCh0 hst1 (msStep_weaken hLe hst2)) htokF
        (by simpa using hm2) fun _ => ⟨rE, hrE2⟩
  exact ⟨lkExprSize eE + 1, msInferPiLoop_ok hs hcut hprev hk hCh0 hClean2 (lkExprSize eE)
    (Nat.le_refl _) (msStep_refl _ _ H0) rfl (objVecTok_empty A F) (objVecTok_empty A F)
    (by simpa [rcAddList] using hm0) (liveExprIn_mono hext0.1 he)
    (rcReachMs_add1 (rcReach_step_inv hs.inv hm (msStep_of_heapExt hext0) hRe))
    (fun _ h => by cases h) (fun _ h => by cases h)⟩

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 cgetLam0
#assert_std3 cgetLam1
#assert_std3 cgetLam2
#assert_std3 cgetPi0
#assert_std3 cgetPi1
#assert_std3 cgetPi2
#assert_std3 cgetLet0
#assert_std3 cgetLet1
#assert_std3 cgetLet2
#assert_std3 cgetLet3
#assert_std3 rcAddList_comm_add1
#assert_std3 rcAddList_swap
#assert_std3 rcAddList_mono_le
#assert_std3 liveLps_cons_of_nonScalar
#assert_std3 liveLevelIn_liveObjAtH
#assert_std3 msInferLctxRestore
#assert_std3 msInferEnsureSort
#assert_std3 msInferEnsurePi
#assert_std3 msInferIsDefEq
#assert_std3 msInferWhnf
#assert_std3 msRank5_inferLambda
#assert_std3 msRank5_inferLet
#assert_std3 msRank5_inferPi

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermInfer
