/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Total Memory-Safe Termination of Core & Whnf Ranks (`SingleFile/UnivTcTotalTermCore`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) Track `hSafe-A1` core/whnf
mutual-induction shard for `102`-fn cyclic `lkTcFullRecMod`:

1. **Mutual-Induction Interfaces (`TcMemSafeCutAt`, `TcMemSafeAt`):**
   - `TcMemSafeCutAt`: the `3` Rank-0 fuel-cut entry points (`lean__tc_infer_type_core`,
     `lean__tc_whnf_core_cached`, `lean__tc_is_def_eq_core`) with strict fuel decrease `k' < k`
     and ZERO CIC typing!
   - `TcMemSafeAt`: complete pure-memory-safety mutual-induction bundle across Ranks `0..11`,
     preserving `LocalCtx` depth `d ≤ 2 ^ 64` (giving unconditional termination of `is_unit_like`
     even on ill-typed self-reducing `whnf_cache` terms like `ω ω`!).
2. **All Core, Leaf-Infer, & Whnf/Nat/Proj Rank `1..6` Total-Termination Proofs:**
   - Rank 1: `whnf_core`, `infer`, `check`, `is_def_eq`, `infer_lit`, `infer_fvar`,
     `infer_constant` (`leanTcCheckLevelsLoop`).
   - Rank 2: `lk_tc_{whnf_core,infer,check,is_def_eq}`, `whnf_fvar`, `whnf` (`leanTcWhnfLoop`
     unconditionally bounded by `k + 1` via explicit `tc->fuel` decrement!).
   - Rank 3: `lk_tc_whnf`, `ensure_{sort,pi}_core`, `reduce_proj_core`,
     `reduce_{bin_nat_op,pow,shiftLeft,bin_nat_pred}`.
   - Rank 4–6: `lk_tc_{ensure_sort_core,ensure_pi_core,reduce_proj_core,ensure_sort,ensure_type,
     reduce_nat,is_prop}`, `ensure_{sort,type}`, `reduce_proj`, `reduce_nat`, `is_prop`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermCore

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Recursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
  (kBudget kBudget_pos kBudget_fuel_lt kBudget_rank_lt kBudget_md_lt
   kBudget_sub1_fuel kBudget_sub1_rank lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (rcAdd1 rcFull rcSupp rc_le_add1 bufA bufF BufTok)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  (LkHeapExt LkHeapNoDanglingH LkLiveObjAtH LiveLevelsIn liveExprIn_liveObjAtH lkLiveObjAtH_mono_on)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcTotalTermCore leaked arch imports: {arch.toList}"

private theorem ext_mem_c (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩; rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact he

private theorem cCall_ext_c {Γext : Env} {n : Nat} {nm : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {cont : Post bs}
    (h : Γext nm as bs xs m cont (fun _ _ _ _ => False))
    (hex : (lkTcFullRecExterns.any fun e =>
      e.name == nm && Ty.listBeq e.as as && Ty.listBeq e.rs bs) = true) :
    cCall (lkTcFullStepPrev Γext n) nm as bs xs cont m :=
  cCall_fullRec_ext (ex := Extern.mk nm as bs) (ext_mem_c _ hex) h

local macro "ecallC" h:term : tactic =>
  `(tactic| (refine cCall_ext_c ($h) (by decide)))

local macro "mlistC" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

public section

theorem liveObj_of_name_c {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous => rw [h]; exact Or.inr (Or.inl (by decide))
  | str _ _ | num _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

theorem msStep_trans_le {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {H1 H2 H3 R R' A F d k m1} (hle : ∀ p, R p ≤ R' p) (hm1 : invMs H1 R' A F d k m1)
    (h12 : MsStep R_env R H1 H2) (h23 : MsStep R_env R H2 H3) : MsStep R_env R H1 H3 :=
  msStep_trans (hs.inv_noDangling hm1)
    (fun q hq => hs.inv_live_R hm1 (by unfold rcSupp rcFull at hq ⊢; have := hle q; omega)) h12 h23

theorem msStep_trans_inv {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {H1 H2 H3 R A F d k m1} (hm1 : invMs H1 R A F d k m1)
    (h12 : MsStep R_env R H1 H2) (h23 : MsStep R_env R H2 H3) : MsStep R_env R H1 H3 :=
  msStep_trans_le hs (fun _ => Nat.le_refl _) hm1 h12 h23

theorem msStep_ext_inv {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {H1 H2 H3 R A F d k m1} (hm1 : invMs H1 R A F d k m1)
    (h12 : MsStep R_env R H1 H2) (h23 : LkHeapExt H2 H3) : MsStep R_env R H1 H3 :=
  msStep_trans_inv hs hm1 h12 (msStep_of_heapExt h23)

theorem rcReach_step_le {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {H1 H2 R R' A F d k m1 p} (hle : ∀ q, R q ≤ R' q) (hm1 : invMs H1 R' A F d k m1)
    (h12 : MsStep R_env R H1 H2) (hp : RcReachMs R_env R H1 p) : RcReachMs R_env R H2 p :=
  rcReachMs_step (hs.inv_noDangling hm1)
    (fun q hq => hs.inv_live_R hm1 (by unfold rcSupp rcFull at hq ⊢; have := hle q; omega)) h12 hp

theorem rcReach_step_inv {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {H1 H2 R A F d k m1 p} (hm1 : invMs H1 R A F d k m1)
    (h12 : MsStep R_env R H1 H2) (hp : RcReachMs R_env R H1 p) : RcReachMs R_env R H2 p :=
  rcReach_step_le hs (fun _ => Nat.le_refl _) hm1 h12 hp

theorem cgetSort {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k e uE m cont} (hm : invMs H R A F d k m)
    (he : LiveExprIn H e (.sort uE)) (hRe : RcReachMs R_env R H e)
    (hk : ∀ u, RcReachMs R_env R H u → LiveLevelIn H u uE → cont u m) :
    cGet (lkTcFullStepPrev Γext n) e 0#32 cont m :=
  cCall_ext_c (hs.ctorGet_expr_ok hm he hRe (Or.inl ⟨rfl, uE, rfl⟩)
    fun r hRr hu _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      hk r (hRr R hRe) (hu uE rfl rfl)) (by decide)

theorem cgetLit {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k e l m cont} (hm : invMs H R A F d k m)
    (he : LiveExprIn H e (.lit l)) (hRe : RcReachMs R_env R H e)
    (hk : ∀ lp, RcReachMs R_env R H lp → LiveLitIn H lp l → cont lp m) :
    cGet (lkTcFullStepPrev Γext n) e 0#32 cont m :=
  cCall_ext_c (hs.ctorGet_expr_ok hm he hRe (Or.inr (Or.inl ⟨rfl, l, rfl⟩))
    fun r hRr _ hl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      hk r (hRr R hRe) (hl l rfl rfl)) (by decide)

theorem cgetApp0 {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k e f a m cont} (hm : invMs H R A F d k m)
    (he : LiveExprIn H e (.app f a)) (hRe : RcReachMs R_env R H e)
    (hk : ∀ fp, RcReachMs R_env R H fp → LiveExprIn H fp f → cont fp m) :
    cGet (lkTcFullStepPrev Γext n) e 0#32 cont m :=
  cCall_ext_c (hs.ctorGet_expr_ok hm he hRe (Or.inr (Or.inr (Or.inl ⟨rfl, f, a, rfl⟩)))
    fun r hRr _ _ hf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      hk r (hRr R hRe) (hf f a rfl rfl)) (by decide)

theorem cgetApp1 {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k e f a m cont} (hm : invMs H R A F d k m)
    (he : LiveExprIn H e (.app f a)) (hRe : RcReachMs R_env R H e)
    (hk : ∀ ap, RcReachMs R_env R H ap → LiveExprIn H ap a → cont ap m) :
    cGet (lkTcFullStepPrev Γext n) e 1#32 cont m :=
  cCall_ext_c (hs.ctorGet_expr_ok hm he hRe (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f, a, rfl⟩))))
    fun r hRr _ _ _ ha _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      hk r (hRr R hRe) (ha f a rfl rfl)) (by decide)

theorem cgetConst0 {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k e nm us m cont} (hm : invMs H R A F d k m)
    (he : LiveExprIn H e (.const nm us)) (hRe : RcReachMs R_env R H e)
    (hk : ∀ np, RcReachMs R_env R H np → LiveNameIn H np nm → cont np m) :
    cGet (lkTcFullStepPrev Γext n) e 0#32 cont m :=
  cCall_ext_c (hs.ctorGet_expr_ok hm he hRe
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, nm, us, rfl⟩)))))
    fun r hRr _ _ _ _ hn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      hk r (hRr R hRe) (hn nm us rfl rfl)) (by decide)

theorem cgetConst1 {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k e nm us m cont} (hm : invMs H R A F d k m)
    (he : LiveExprIn H e (.const nm us)) (hRe : RcReachMs R_env R H e)
    (hk : ∀ lp, RcReachMs R_env R H lp → LiveLevelsIn H lp us → cont lp m) :
    cGet (lkTcFullStepPrev Γext n) e 1#32 cont m :=
  cCall_ext_c (hs.ctorGet_expr_ok hm he hRe
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, nm, us, rfl⟩))))))
    fun r hRr _ _ _ _ _ hl _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      hk r (hRr R hRe) (hl nm us rfl rfl)) (by decide)

theorem cgetMData1 {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k e md ch m cont} (hm : invMs H R A F d k m)
    (he : LiveExprIn H e (.mdata md ch)) (hRe : RcReachMs R_env R H e)
    (hk : ∀ cp, RcReachMs R_env R H cp → LiveExprIn H cp ch → cont cp m) :
    cGet (lkTcFullStepPrev Γext n) e 1#32 cont m :=
  cCall_ext_c (hs.ctorGet_expr_ok hm he hRe
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, md, ch, rfl⟩)))))))))))))))))
    fun r hRr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc _ _ _ =>
      hk r (hRr R hRe) (hc md ch rfl rfl)) (by decide)

theorem cgetProj0 {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k e sn idx pe m cont} (hm : invMs H R A F d k m)
    (he : LiveExprIn H e (.proj sn idx pe)) (hRe : RcReachMs R_env R H e)
    (hk : ∀ sp, RcReachMs R_env R H sp → LiveNameIn H sp sn → cont sp m) :
    cGet (lkTcFullStepPrev Γext n) e 0#32 cont m :=
  cCall_ext_c (hs.ctorGet_expr_ok hm he hRe
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨rfl, sn, idx, pe, rfl⟩))))))))))))))))))
    fun r hRr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 _ _ =>
      hk r (hRr R hRe) (h0 sn idx pe rfl rfl)) (by decide)

theorem cgetProj1 {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k e sn idx pe m cont} (hm : invMs H R A F d k m)
    (he : LiveExprIn H e (.proj sn idx pe)) (hRe : RcReachMs R_env R H e)
    (hk : ∀ ip, RcReachMs R_env R H ip → LiveNatIn H ip idx → cont ip m) :
    cGet (lkTcFullStepPrev Γext n) e 1#32 cont m :=
  cCall_ext_c (hs.ctorGet_expr_ok hm he hRe
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨rfl, sn, idx, pe, rfl⟩)))))))))))))))))))
    fun r hRr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 _ =>
      hk r (hRr R hRe) (h1 sn idx pe rfl rfl)) (by decide)

theorem cgetProj2 {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k e sn idx pe m cont} (hm : invMs H R A F d k m)
    (he : LiveExprIn H e (.proj sn idx pe)) (hRe : RcReachMs R_env R H e)
    (hk : ∀ pp, RcReachMs R_env R H pp → LiveExprIn H pp pe → cont pp m) :
    cGet (lkTcFullStepPrev Γext n) e 2#32 cont m :=
  cCall_ext_c (hs.ctorGet_expr_ok hm he hRe
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨rfl, sn, idx, pe, rfl⟩)))))))))))))))))))
    fun r hRr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2 =>
      hk r (hRr R hRe) (h2 sn idx pe rfl rfl)) (by decide)

theorem rcAdd1_comm_c (R : BitVec 64 → Nat) (a b : BitVec 64) :
    rcAdd1 (rcAdd1 R a) b = rcAdd1 (rcAdd1 R b) a := by
  funext p; unfold rcAdd1; omega

theorem rcAdd1_rot3_c (R : BitVec 64 → Nat) (a b c : BitVec 64) :
    rcAdd1 (rcAdd1 (rcAdd1 R a) b) c = rcAdd1 (rcAdd1 (rcAdd1 R c) b) a := by
  funext p; unfold rcAdd1; omega

theorem msNatDepthEnter {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k m onFail onOk} (hm : invMs H R A F d k m)
    (hF : ∀ H' m', LkHeapExt H H' → invMs H' R A F d k m' → onFail m')
    (hO : ∀ m', invMs H R A F d k m' → onOk m') :
    scopedNatDepthEnter (lkTcFullStepPrev Γext n) tc onFail onOk m := by
  dsimp only [scopedNatDepthEnter]
  obtain ⟨err, Re, hme⟩ := hs.inv_err hm
  refine ⟨err, Re, hme, ?_⟩; dsimp only
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he]; exact hF H m (LkHeapExt.refl H) hm
  · rw [ite_eq_right he]
    obtain ⟨nd, Rnd, hmnd, hupd⟩ := hs.inv_natDepth hm
    refine ⟨nd, Rnd, hmnd, ?_⟩
    by_cases hlim : (nd &&& 0xFFFFF#32).ult (scopedNatDepthLim nd) = false
    · rw [ite_eq_left hlim]
      ecallC hs.setErr_ok hm (by decide) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun H' m' hext hm' =>
        hF H' m' hext hm'
    · rw [ite_eq_right hlim]; exact fun m1 hm1 => hO m1 (hupd _ m1 hm1)

theorem msNatDepthExit {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {H R A F d k m cont} (hm : invMs H R A F d k m)
    (hk : ∀ m', invMs H R A F d k m' → cont m') :
    scopedNatDepthExit tc cont m := by
  obtain ⟨nd, Rnd, hmnd, hupd⟩ := hs.inv_natDepth hm
  exact ⟨nd, Rnd, hmnd, fun m' hm' => hk m' (hupd _ m' hm')⟩


/-! ## 1. Pure Memory-Safety Mutual-Induction Interfaces (`TcMemSafeCutAt`, `TcMemSafeAt`) -/

/-- Rank-0 `ScopedRecDepth` fuel-cut memory-safety interface (`3` fuel-cut entries, ZERO CIC!). -/
structure TcMemSafeCutAt (R_env : BitVec 64 → Nat) (rt tc : BitVec 64) (M : Nat)
    (invMs : LkHeapMap → (BitVec 64 → Nat) → AllocMap → (Mem 64 → Prop) → Nat → Nat →
      Mem 64 → Prop)
    (Γext : Env) (fl : Nat) : Prop where
  inferTypeCore_ok : ∀ {H R A F d k e io eE m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
    (∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧
        ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 0 0) "lean__tc_infer_type_core" t3b tExpE
      (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)
  whnfCoreCached_ok : ∀ {H R A F d k e cr cp cache eE m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
    (∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧
        ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 0 0) "lean__tc_whnf_core_cached" t3bbb tExpE
      (rt, tc, e, cr, cp, cache, ()) m Q (fun _ _ _ _ => False)
  isDefEqCore_ok : ∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H t tE → RcReachMs R_env R H t →
    LiveExprIn H s sE → RcReachMs R_env R H s →
    (∀ ok eq err H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      Q (ok, eq, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 0 0) "lean__tc_is_def_eq_core" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)

/-- Complete pure-memory-safety mutual-induction bundle across ALL Ranks `0..11` of the `102`-fn
cyclic `lkTcFullRecMod` at fuel bound `≤ fl` (ZERO semantic CIC typing!). -/
structure TcMemSafeAt (R_env : BitVec 64 → Nat) (rt tc : BitVec 64) (M : Nat)
    (invMs : LkHeapMap → (BitVec 64 → Nat) → AllocMap → (Mem 64 → Prop) → Nat → Nat →
      Mem 64 → Prop)
    (Γext : Env) (fl : Nat) : Prop where
  cut : TcMemSafeCutAt R_env rt tc M invMs Γext fl
  -- Rank 1
  whnfCore_ok : ∀ {H R A F d k e cr cp eE m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
    (∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧
        ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_whnf_core" t3bb tExpE
      (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False)
  infer_ok : ∀ {H R A F d k e eE m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
    (∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧
        ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_infer" t3 tExpE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  check_ok : ∀ {H R A F d k e lp eE lps m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
    LiveLpsIn H lp lps → HeapReach H (rcSupp R_env) lp →
    (∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_check" t4 tExpE
      (rt, tc, e, lp, ()) m Q (fun _ _ _ _ => False)
  isDefEq_ok : ∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H t tE → RcReachMs R_env R H t →
    LiveExprIn H s sE → RcReachMs R_env R H s →
    (∀ ok eq err H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      Q (ok, eq, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_is_def_eq" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  isDefEqOffset_ok : ∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H t tE → RcReachMs R_env R H t →
    LiveExprIn H s sE → RcReachMs R_env R H s →
    (∀ ok r err H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_is_def_eq_offset" t4 tExpU
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  inferLit_ok : ∀ {H R A F d k e l m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H e (.lit l) → RcReachMs R_env R H e →
    (∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_infer_lit" t3 tExpE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  inferFvar_ok : ∀ {H R A F d k e fid m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H e (.fvar fid) → RcReachMs R_env R H e →
    (∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_infer_fvar" t3 tExpE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  inferConstant_ok : ∀ {H R A F d k e nm us io m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H e (.const nm us) → RcReachMs R_env R H e →
    (∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_infer_constant" t3b tExpE
      (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)
  -- Rank 2
  lkWhnfCore_ok : ∀ {H R A F d k e cr cp eE m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧
        ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_whnf_core" t2ii t1
      (tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False)
  lkInfer_ok : ∀ {H R A F d k e eE m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧
        ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_infer" t2 t1
      (tc, e, ()) m Q (fun _ _ _ _ => False)
  lkCheck_ok : ∀ {H R A F d k e lp eE lps m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
    LiveLpsIn H lp lps → HeapReach H (rcSupp R_env) lp →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_check" t3 t1
      (tc, e, lp, ()) m Q (fun _ _ _ _ => False)
  lkIsDefEq_ok : ∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H t tE → RcReachMs R_env R H t →
    LiveExprIn H s sE → RcReachMs R_env R H s →
    (∀ res H' m', MsStep R_env R H H' → invMs H' R A F d k m' → Q (res, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_is_def_eq" t3 [i32]
      (tc, t, s, ()) m Q (fun _ _ _ _ => False)
  whnfFvar_ok : ∀ {H R A F d k e cr cp eE m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
    (∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lean__tc_whnf_fvar" t3bb tExpE
      (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False)
  whnf_ok : ∀ {H R A F d k e eE m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
    (∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 2 (lkMDataDepth eE)) "lean__tc_whnf" t3 tExpE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  isDefEqBinding_ok : ∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H t tE → RcReachMs R_env R H t →
    LiveExprIn H s sE → RcReachMs R_env R H s →
    (((∃ nm a b bi, tE = .lam nm a b bi) ∧ (∃ nm a b bi, sE = .lam nm a b bi)) ∨
     ((∃ nm a b bi, tE = .forallE nm a b bi) ∧ (∃ nm a b bi, sE = .forallE nm a b bi))) →
    (∀ ok eq err H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      Q (ok, eq, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lean__tc_is_def_eq_binding" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  isDefEqApp_ok : ∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H t tE → RcReachMs R_env R H t →
    LiveExprIn H s sE → RcReachMs R_env R H s →
    (∀ ok eq err H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      Q (ok, eq, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lean__tc_is_def_eq_app" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  isDefEqArgs_ok : ∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H t tE → RcReachMs R_env R H t →
    LiveExprIn H s sE → RcReachMs R_env R H s →
    (∀ ok eq err H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      Q (ok, eq, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lean__tc_is_def_eq_args" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  -- Rank 3
  lkWhnf_ok : ∀ {H R A F d k e eE m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lk_tc_whnf" t2 t1
      (tc, e, ()) m Q (fun _ _ _ _ => False)
  ensureSortCore_ok : ∀ {H R A F d k e s eE m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
    LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs R_env R H s) →
    (∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_ensure_sort_core" t4 tExpE
      (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False)
  ensurePiCore_ok : ∀ {H R A F d k e s eE m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
    LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs R_env R H s) →
    (∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ nm a b bi, LiveExprIn H' r (.forallE nm a b bi)) → Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_ensure_pi_core" t4 tExpE
      (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False)
  quickIsDefEq_ok : ∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H t tE → RcReachMs R_env R H t →
    LiveExprIn H s sE → RcReachMs R_env R H s →
    (∀ ok r err H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_quick_is_def_eq" t4 tExpU
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  -- Rank 4–5
  lkEnsureSortCore_ok : ∀ {H R A F d k e s eE m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
    LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs R_env R H s) →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lk_tc_ensure_sort_core" t3 t1
      (tc, e, s, ()) m Q (fun _ _ _ _ => False)
  lkEnsureSort_ok : ∀ {H R A F d k e s eE m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
    LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs R_env R H s) →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lk_tc_ensure_sort" t3 t1
      (tc, e, s, ()) m Q (fun _ _ _ _ => False)
  tryStrLitExp_ok : ∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H t tE → RcReachMs R_env R H t →
    LiveExprIn H s sE → RcReachMs R_env R H s →
    (∀ ok r err H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_try_string_lit_expansion_core" t4 tExpU
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  reduceProj_ok : ∀ {H R A F d k e sn idx pe cr cp m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H e (.proj sn idx pe) → RcReachMs R_env R H e →
    (∀ ok hv r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true ∧ hv = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → hv = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, hv, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_reduce_proj" t3bb tExpOE
      (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False)
  reduceNat_ok : ∀ {H R A F d k e eE m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
    (∀ ok hv r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true ∧ hv = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → hv = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, hv, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_reduce_nat" t3 tExpOE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False)
  inferProj_ok : ∀ {H R A F d k e sn idx pe io m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H e (.proj sn idx pe) → RcReachMs R_env R H e →
    (∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_infer_proj" t3b tExpE
      (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)
  inferLambda_ok : ∀ {H R A F d k e eE io m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
    (∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_infer_lambda" t3b tExpE
      (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)
  inferPi_ok : ∀ {H R A F d k e eE io m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
    (∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_infer_pi" t3b tExpE
      (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)
  inferApp_ok : ∀ {H R A F d k e f a io m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H e (.app f a) → RcReachMs R_env R H e →
    (∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_infer_app" t3b tExpE
      (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)
  inferLet_ok : ∀ {H R A F d k e eE io m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
    (∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_infer_let" t3b tExpE
      (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)
  tryEtaStruct_ok : ∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H t tE → RcReachMs R_env R H t →
    LiveExprIn H s sE → RcReachMs R_env R H s →
    (∀ ok eq err H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      Q (ok, eq, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_try_eta_struct_core" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  -- Rank 6–11
  lkIsProp_ok : ∀ {H R A F d k e eE m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
    (∀ res H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      (res ≠ 2#32 → ∃ k' < k, invMs H' R A F d k' m') → Q (res, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 6 0) "lk_tc_is_prop" t2 [i32]
      (tc, e, ()) m Q (fun _ _ _ _ => False)
  lazyDelta_ok : ∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
    invMs H (rcAdd1 (rcAdd1 R t) s) A F d k m → LiveExprIn H t tE → LiveExprIn H s sE →
    (∀ a' b' st err H' m', MsStep R_env R H H' →
      invMs H' (rcAdd1 (rcAdd1 R a') b') A F d k m' →
      (∃ aE bE, LiveExprIn H' a' aE ∧ LiveExprIn H' b' bE) → Q (a', b', st, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 6 0) "lean__tc_lazy_delta_reduction" t4 tDeltaRes
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  isDefEqProofIrrel_ok : ∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H t tE → RcReachMs R_env R H t →
    LiveExprIn H s sE → RcReachMs R_env R H s →
    (∀ ok r err H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 7 0) "lean__tc_is_def_eq_proof_irrel" t4 tExpU
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  isUnitLike_ok : ∀ {H R A F d k t tE m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H t tE → RcReachMs R_env R H t →
    (∀ ok eq err H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      Q (ok, eq, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 7 0) "lean__tc_is_unit_like" t3 tExpB
      (rt, tc, t, ()) m Q (fun _ _ _ _ => False)
  isDefEqUnitLike_ok : ∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H t tE → RcReachMs R_env R H t →
    LiveExprIn H s sE → RcReachMs R_env R H s →
    (∀ ok r err H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      Q (ok, r, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 8 0) "lean__tc_is_def_eq_unit_like" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)
  lkReduceRecursor_ok : ∀ {H R A F d k e cr cp eE m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 9 0) "lk_tc_reduce_recursor" t2ii t1
      (tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False)
  tryEtaExp_ok : ∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
    invMs H R A F d k m → LiveExprIn H t tE → RcReachMs R_env R H t →
    LiveExprIn H s sE → RcReachMs R_env R H s →
    (∀ ok eq err H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      Q (ok, eq, err, ()) m') →
    lkTcFullRecEnv Γext (kBudget M k 11 0) "lean__tc_try_eta_expansion_core" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)

/-! ## 2. Rank 1 Proofs (`whnf_core`, `infer`, `check`, `is_def_eq`, `infer_{lit,fvar,constant}`) -/

theorem msRank1_whnfCore {R_env rt tc M invMs Γext fl}
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    {H R A F d k e cr cp eE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧
        ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_whnf_core" t3bb tExpE
      (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_whnf_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcWhnfCoreSpec]
  have hmemC : lean__tc_whnf_core_cached ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlistC)
  exact cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemC
    (hcut.whnfCoreCached_ok hk hm he hRe hQ)

theorem msRank1_infer {R_env rt tc M invMs Γext fl}
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    {H R A F d k e eE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧
        ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_infer" t3 tExpE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_infer) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcInferSpec]
  have hmemC : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  exact cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemC
    (hcut.inferTypeCore_ok hk hm he hRe hQ)

theorem msRank1_check {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    {H R A F d k e lp eE lps m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hlp : LiveLpsIn H lp lps) (hRlp : HeapReach H (rcSupp R_env) lp)
    (hQ : ∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_check" t4 tExpE
      (rt, tc, e, lp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_check ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_check) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcCheckSpec, mUpd64, mWr64]
  obtain ⟨prevLp, R1, hm1, hset, hrest⟩ := hs.inv_lparams hm hlp hRlp
  refine ⟨prevLp, R1, hm1, fun m1 hm1' => ?_⟩
  have hmemC : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemC
    (hcut.inferTypeCore_ok hk (hset m1 hm1') he hRe fun ok r err H' m2 hst hm2 hres => ?_)
  obtain ⟨curLp, R2, hm2', hback⟩ := hrest H' _ k m2 hst hm2
  exact ⟨curLp, R2, hm2', fun m3 hm3 =>
    hQ ok r err H' m3 hst (hback m3 hm3) fun hok => let ⟨_, _, _, rE, hrE⟩ := hres hok; ⟨rE, hrE⟩⟩

theorem msRank1_isDefEq {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    {H R A F d k t s tE sE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (ht : LiveExprIn H t tE) (hRt : RcReachMs R_env R H t)
    (hs' : LiveExprIn H s sE) (hRs : RcReachMs R_env R H s)
    (hQ : ∀ ok eq err H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_is_def_eq" t4 tExpB
      (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_is_def_eq) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcIsDefEqSpec]
  have hmemC : lean__tc_is_def_eq_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_defEqExt (by dsimp only [lkTcDefEqExtFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemC
    (hcut.isDefEqCore_ok hk hm ht hRt hs' hRs fun ok r err H1 m1 hst1 hm1 => ?_)
  cases ok
  · simp only [↓reduceIte]; exact hQ false false err H1 m1 hst1 hm1
  · simp only [Bool.true_eq_false, ↓reduceIte]
    cases r
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hQ true false 0#32 H1 m1 hst1 hm1
    · simp only [↓reduceIte]
      obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv_ptrs hm1
      refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
      have ht1 := liveExprIn_msStep hst1 hRt ht
      have hRt1 := rcReach_step_inv hs hm hst1 hRt
      have hs1 := liveExprIn_msStep hst1 hRs hs'
      have hRs1 := rcReach_step_inv hs hm hst1 hRs
      ecallC hs.psetInsert_ok hm1 (Or.inl rfl) ht1 hRt1 hs1 hRs1
        fun ins H2 m2 hst2 hm2 => ?_; dsimp only
      have hst02 := msStep_trans_inv hs hm hst1 hst2
      by_cases hi2 : ins = 2#32
      · rw [ite_eq_left hi2]
        exact msFail hs hm2 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H3 m3 hext3 hm3 =>
          hQ false false ec H3 m3 (msStep_ext_inv hs hm hst02 hext3) hm3
      · rw [ite_eq_right hi2]; exact hQ true true 0#32 H2 m2 hst02 hm2

theorem msRank1_inferLit {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {H R A F d k e l m Q} (_hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e (.lit l)) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_infer_lit" t3 tExpE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer_lit ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_infer_lit) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcInferLitSpec]
  refine cgetLit hs.inv hm he hRe fun lit hRlit hlit0 => ?_
  have hmk : ∀ m2, invMs H R A F d k m2 →
      cCall1 (lkTcFullStepPrev Γext (kBudget M k 1 0 - 1)) "lk_lit_type" t2 i64 (rt, lit, ())
        (fun ty => mAdoptExpr (lkTcFullStepPrev Γext (kBudget M k 1 0 - 1)) tc ty
          (fun ec m' => Q (false, 0#64, ec, ()) m')
          (fun v m' => Q (true, v, 0#32, ()) m')) m2 := fun m2 hm2 => by
    ecallC hs.expr.litType_ok hm2 hlit0 hRlit fun ty H1 m3 hst1 hm3 hty => ?_; dsimp only
    exact msAdoptExpr hs.inv hm3
      (fun ec H2 m4 hext hm4 =>
        hQ false 0#64 ec H2 m4 (msStep_ext_inv hs.inv hm hst1 hext) (by simpa using hm4)
          fun h => by cases h)
      fun hty0 hm3' =>
        hQ true ty 0#32 H1 m3 hst1 (by simpa using hm3') fun _ => hty hty0
  ecallC hs.inv.tag_lit_ok hm hlit0 fun t h0 _ => ?_; dsimp only
  by_cases ht0 : t = 0#32
  · rw [ite_eq_left ht0]
    obtain ⟨n, rfl⟩ := h0 ht0
    ecallC hs.inv.ctorGet_litNat_ok hm hlit0 hRlit fun nv _ hnv => ?_
    ecallC hs.expr.natSizeInBytes_ok hm hnv fun _ => ?_
    ecallC hs.expr.checkNatSize_ok hm fun ok m2 hm2 => ?_; dsimp only
    by_cases hok0 : ok = 0#32
    · rw [ite_eq_left hok0]
      exact msErrCode hs.inv hm2 fun ec H1 m3 hext hm3 =>
        hQ false 0#64 ec H1 m3 (msStep_of_heapExt hext) (by simpa using hm3) fun h => by cases h
    · rw [ite_eq_right hok0]; exact hmk m2 hm2
  · rw [ite_eq_right ht0]; exact hmk m hm

theorem msRank1_inferFvar {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {H R A F d k e fid m Q} (_hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e (.fvar fid)) (_hRe : RcReachMs R_env R H e)
    (hQ : ∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_infer_fvar" t3 tExpE
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer_fvar ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_infer_fvar) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcInferFvarSpec]
  ecallC hs.vl.lctxFindDeclFvar_ok hm he fun dP m1 hm1 hd => ?_; dsimp only
  by_cases hd0 : dP = 0#64
  · rw [ite_eq_left hd0]
    exact msFail hs.inv hm1 (liveExprIn_liveObjAtH he) (Or.inl rfl) (Or.inl rfl)
      fun ec H' m' hext hm' =>
        hQ false 0#64 ec H' m' (msStep_of_heapExt hext) (by simpa using hm') fun h => by cases h
  · rw [ite_eq_right hd0]
    obtain ⟨fid', hdecl⟩ := hd hd0
    ecallC hs.inv.ctorGet_lctxType_ok hm1 hdecl fun ty tyE hty => ?_
    ecallC hs.inv.inc_ok hm1 (liveExprIn_liveObjAtH hty) fun H' m' hext hm' =>
      hQ true ty 0#32 H' m' (msStep_of_heapExt hext) (by simpa using hm')
        fun _ => ⟨tyE, liveExprIn_mono hext.1 hty⟩

theorem msRank1_inferConstant {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {H R A F d k e nm us io m Q} (_hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e (.const nm us)) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 1 0) "lean__tc_infer_constant" t3b tExpE
      (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_infer_constant ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 1 0
  rw [show kBudget M k 1 0 = (kBudget M k 1 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_infer_constant) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcInferConstantSpec]
  obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩, ⟨R3, h3⟩, ⟨envP, R4, h4, henv0⟩⟩ := hs.inv.inv_ptrs hm
  refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
  refine cgetConst0 hs.inv hm he hRe fun nmP _ hnm => ?_
  refine cgetConst1 hs.inv hm he hRe fun lsP hRls hls => ?_
  refine ⟨st, R1, h1, envP, R4, h4, ?_⟩; dsimp only
  rw [ite_eq_left henv0]
  refine ⟨rt, R2, h2, pool, R3, h3, ?_⟩
  ecallC hs.env.envFind_ok hm ⟨R4, h4⟩ hnm fun ci hci => ?_
  dsimp only [leanTcInferConstAfterCi]
  by_cases hci0 : ci = 0#64
  · rw [ite_eq_left hci0]
    exact msFail hs.inv hm (liveExprIn_liveObjAtH he) (Or.inl rfl) (liveObj_of_name_c hnm)
      fun ec H' m' hext hm' =>
        hQ false 0#64 ec H' m' (msStep_of_heapExt hext) (by simpa using hm') fun h => by cases h
  · rw [ite_eq_right hci0]
    obtain ⟨cinfo, hciL, hRci, _⟩ := hci hci0
    ecallC hs.env.cinfoLparams_ok hm hciL hRci fun ps hps hRps => ?_
    ecallC hs.env.listLength_lps_ok hm hps fun np => ?_
    ecallC hs.env.listLength_lvls_ok hm hls fun nl => ?_; dsimp only
    by_cases hne : np ≠ nl
    · rw [ite_eq_left hne]
      exact msFail hs.inv hm (liveExprIn_liveObjAtH he) (Or.inl rfl) (liveObj_of_name_c hnm)
        fun ec H' m' hext hm' =>
          hQ false 0#64 ec H' m' (msStep_of_heapExt hext) (by simpa using hm') fun h => by cases h
    · rw [ite_eq_right hne]
      let instTy : Mem 64 → Prop :=
        cCall1 (lkTcFullStepPrev Γext (kBudget M k 1 0 - 1)) "lk_cinfo_type" t1 i64 (ci, ())
          (fun cty => cCall1 (lkTcFullStepPrev Γext (kBudget M k 1 0 - 1))
            "lk_expr_instantiate_lparams" t5 i64 (rt, pool, cty, ps, lsP, ()) (fun res =>
              mAdoptExpr (lkTcFullStepPrev Γext (kBudget M k 1 0 - 1)) tc res
                (fun ec m' => Q (false, 0#64, ec, ()) m')
                (fun v m' => Q (true, v, 0#32, ()) m')))
      have hInst : ∀ H1 m1, LkHeapExt H H1 → invMs H1 R A F d k m1 → instTy m1 :=
        fun H1 m1 hext1 hm1 => by
        dsimp only [instTy]
        have hst1 := msStep_of_heapExt (R_env := R_env) (R := R) hext1
        have hci1 := liveCInfoIn_msStep hst1 hRci hciL
        have hRci1 := rcReach_step_inv hs.inv hm hst1 hRci
        have hps1 := liveLpsIn_msStep hst1 hRps hps
        have hRps1 := rcReach_step_inv hs.inv hm hst1 hRps
        have hls1 := liveLevelsIn_msStep hst1 hRls hls
        have hRls1 := rcReach_step_inv hs.inv hm hst1 hRls
        ecallC hs.env.cinfoType_ok hm1 hci1 hRci1 fun cty hcty hRcty => ?_
        ecallC hs.expr.instLParams_ok hm1 hcty hRcty hps1 hRps1 hls1 (liveExprIn_const_db he) hRls1
          fun res H2 m2 hst2 hm2 hres => ?_; dsimp only
        exact msAdoptExpr hs.inv hm2
          (fun ec H3 m3 hext3 hm3 =>
            hQ false 0#64 ec H3 m3
              (msStep_trans_inv hs.inv hm hst1 (msStep_ext_inv hs.inv hm1 hst2 hext3))
              (by simpa using hm3) fun h => by cases h)
          fun hr0 hm2' =>
            hQ true res 0#32 H2 m2 (msStep_trans_inv hs.inv hm hst1 hst2)
              (by simpa using hm2') fun _ => hres hr0
      cases io
      · simp only [↓reduceIte]
        have hLoop : ∀ (us' : List LkLevel) (cur : BitVec 64) (H1 : LkHeapMap) (m1 : Mem 64),
            LkHeapExt H H1 → invMs H1 R A F d k m1 →
            LiveLevelsIn H1 cur us' → RcReachMs R_env R H1 cur →
            leanTcCheckLevelsLoop (lkTcFullStepPrev Γext (kBudget M k 1 0 - 1)) tc
              instTy Q (us'.length + 1) cur m1 := by
          intro us'; induction us' with
          | nil =>
            intro cur H1 m1 hext1 hm1 hcur _
            dsimp only [leanTcCheckLevelsLoop]
            have h1 : cur = 1#64 := hcur
            rw [ite_eq_right (by rw [h1]; decide)]
            exact hInst H1 m1 hext1 hm1
          | cons u rest ih =>
            intro cur H1 m1 hext1 hm1 hcur hRcur
            dsimp only [leanTcCheckLevelsLoop]
            by_cases hcond : cur ≠ 0#64 ∧ (cur &&& 1#64) = 0#64
            · rw [ite_eq_left hcond]
              ecallC hs.env.listHead_lvls_ok hm1 hcur hRcur fun hd hhd hRhd => ?_
              ecallC hs.expr.checkLevel_ok hm1 hhd hRhd fun ok H2 m2 hext2 hm2 => ?_; dsimp only
              by_cases hok0 : ok = 0#32
              · rw [ite_eq_left hok0]
                exact msErrCode hs.inv hm2 fun ec H3 m3 hext3 hm3 =>
                  hQ false 0#64 ec H3 m3
                    (msStep_of_heapExt (hext1.trans (hext2.trans hext3)))
                    (by simpa using hm3) fun h => by cases h
              · rw [ite_eq_right hok0]
                have hst2 := msStep_of_heapExt (R_env := R_env) (R := R) hext2
                have hcur2 := liveLevelsIn_msStep hst2 hRcur hcur
                have hRcur2 := rcReach_step_inv hs.inv hm1 hst2 hRcur
                ecallC hs.env.listTail_lvls_ok hm2 hcur2 hRcur2 fun tl htl hRtl =>
                  ih tl H2 m2 (hext1.trans hext2) hm2 htl hRtl
            · rw [ite_eq_right hcond]; exact hInst H1 m1 hext1 hm1
        have hCheckP : ∀ m3, invMs H R A F d k m3 →
            cCall1 (lkTcFullStepPrev Γext (kBudget M k 1 0 - 1)) "lk_cinfo_is_defn" t1 i32 (ci, ())
              (fun isd m4 =>
                if isd ≠ 0#32 then
                  cCall1 (lkTcFullStepPrev Γext (kBudget M k 1 0 - 1)) "lk_cinfo_val" t1 i64
                    (ci, ()) (fun dv =>
                  cCall1 (lkTcFullStepPrev Γext (kBudget M k 1 0 - 1)) "lk_defn_val_safety" t1 i32
                    (dv, ()) (fun dsf m5 =>
                    if dsf = 2#32 then
                      mRd32 (tc + 32#64) (fun ds m6 =>
                        if ds = 1#32 then
                          mTcFail (lkTcFullStepPrev Γext (kBudget M k 1 0 - 1)) tc 13#32 e 0#64 nmP
                            (fun ec m' => Q (false, 0#64, ec, ()) m') m6
                        else ∃ n, leanTcCheckLevelsLoop
                          (lkTcFullStepPrev Γext (kBudget M k 1 0 - 1)) tc instTy Q n lsP m6) m5
                    else ∃ n, leanTcCheckLevelsLoop
                      (lkTcFullStepPrev Γext (kBudget M k 1 0 - 1)) tc instTy Q n lsP m5)) m4
                else ∃ n, leanTcCheckLevelsLoop
                  (lkTcFullStepPrev Γext (kBudget M k 1 0 - 1)) tc instTy Q n lsP m4) m3 := by
          intro m3 hm3
          ecallC hs.env.cinfoIsDefn_ok hm3 hciL fun isd hisd => ?_; dsimp only
          by_cases hd0 : isd ≠ 0#32
          · rw [ite_eq_left hd0]
            obtain ⟨dv, rfl⟩ := hisd hd0
            ecallC hs.env.cinfoVal_ok hm3 hciL hRci fun dvP _ hdv _ _ _ => ?_
            ecallC hs.env.defnValSafety_ok hm3 (hdv dv rfl) fun dsf => ?_; dsimp only
            by_cases h2 : dsf = 2#32
            · rw [ite_eq_left h2]
              obtain ⟨ds, Rds, hds⟩ := hs.inv.inv_defSafety hm3
              refine ⟨ds, Rds, hds, ?_⟩; dsimp only
              by_cases hds1 : ds = 1#32
              · rw [ite_eq_left hds1]
                exact msFail hs.inv hm3 (liveExprIn_liveObjAtH he) (Or.inl rfl)
                  (liveObj_of_name_c hnm) fun ec H' m' hext hm' =>
                    hQ false 0#64 ec H' m' (msStep_of_heapExt hext) (by simpa using hm')
                      fun h => by cases h
              · rw [ite_eq_right hds1]; exact ⟨_, hLoop us lsP H m3 (LkHeapExt.refl H) hm3 hls hRls⟩
            · rw [ite_eq_right h2]; exact ⟨_, hLoop us lsP H m3 (LkHeapExt.refl H) hm3 hls hRls⟩
          · rw [ite_eq_right hd0]; exact ⟨_, hLoop us lsP H m3 (LkHeapExt.refl H) hm3 hls hRls⟩
        ecallC hs.env.cinfoIsUnsafe_ok hm hciL fun isu => ?_; dsimp only
        by_cases hu0 : isu ≠ 0#32
        · rw [ite_eq_left hu0]
          obtain ⟨ds, Rds, hds⟩ := hs.inv.inv_defSafety hm
          refine ⟨ds, Rds, hds, ?_⟩; dsimp only
          by_cases hds0 : ds ≠ 0#32
          · rw [ite_eq_left hds0]
            exact msFail hs.inv hm (liveExprIn_liveObjAtH he) (Or.inl rfl)
              (liveObj_of_name_c hnm) fun ec H' m' hext hm' =>
                hQ false 0#64 ec H' m' (msStep_of_heapExt hext) (by simpa using hm')
                  fun h => by cases h
          · rw [ite_eq_right hds0]; exact hCheckP m hm
        · rw [ite_eq_right hu0]; exact hCheckP m hm
      · simp only [Bool.true_eq_false, ↓reduceIte]; exact hInst H m (LkHeapExt.refl H) hm

/-! ## 3. Rank 2 Proofs (`lk_tc_{whnf_core,infer,check,is_def_eq}`, `whnf_fvar`, `whnf`) -/

theorem msRank2_lkWhnfCore {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    {H R A F d k e cr cp eE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧
        ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_whnf_core" t2ii t1
      (tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 2 0
  rw [show kBudget M k 2 0 = (kBudget M k 2 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_whnf_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcWhnfCoreSpec]
  obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩, _, _⟩ := hs.inv_ptrs hm
  refine ⟨st, R1, h1, rt, R2, h2, ?_⟩
  have hmemW : lean__tc_whnf_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemW
    (msRank1_whnfCore hcut hk hm he hRe fun ok r err H' m' hst hm' hres => ?_)
  cases ok
  · simp only [↓reduceIte, Bool.false_eq_true] at hm' ⊢
    exact msEnsureErr hs hm' fun H'' m'' hext hm'' =>
      hQ 0#64 H'' m'' (msStep_ext_inv hs hm hst hext) (by simpa using hm'') fun h => absurd rfl h
  · simp only [↓reduceIte, Bool.true_eq_false] at hm' ⊢
    obtain ⟨k', hk', hm'k, rE, hrE⟩ := hres rfl
    have hr0 : r ≠ 0#64 := liveExprIn_ne_zero hrE
    ecallC hs.dec_scalar_ok hm'k fun _ m'' hm'' =>
      hQ r H' m'' hst (by rw [ite_eq_right hr0]; exact hs.inv_mono (Nat.le_of_lt hk') hm'')
        fun _ => ⟨k', hk', hm'', rE, hrE⟩

theorem msRank2_lkInfer {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    {H R A F d k e eE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧
        ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_infer" t2 t1
      (tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 2 0
  rw [show kBudget M k 2 0 = (kBudget M k 2 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_infer) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcInferSpec]
  obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩, _, _⟩ := hs.inv_ptrs hm
  refine ⟨st, R1, h1, rt, R2, h2, ?_⟩
  have hmemI : lean__tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemI
    (msRank1_infer hcut hk hm he hRe fun ok r err H' m' hst hm' hres => ?_)
  cases ok
  · simp only [↓reduceIte, Bool.false_eq_true] at hm' ⊢
    exact msEnsureErr hs hm' fun H'' m'' hext hm'' =>
      hQ 0#64 H'' m'' (msStep_ext_inv hs hm hst hext) (by simpa using hm'') fun h => absurd rfl h
  · simp only [↓reduceIte, Bool.true_eq_false] at hm' ⊢
    obtain ⟨k', hk', hm'k, rE, hrE⟩ := hres rfl
    have hr0 : r ≠ 0#64 := liveExprIn_ne_zero hrE
    ecallC hs.dec_scalar_ok hm'k fun _ m'' hm'' =>
      hQ r H' m'' hst (by rw [ite_eq_right hr0]; exact hs.inv_mono (Nat.le_of_lt hk') hm'')
        fun _ => ⟨k', hk', hm'', rE, hrE⟩

theorem msRank2_lkCheck {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    {H R A F d k e lp eE lps m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hlp : LiveLpsIn H lp lps) (hRlp : HeapReach H (rcSupp R_env) lp)
    (hQ : ∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_check" t3 t1
      (tc, e, lp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_check ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 2 0
  rw [show kBudget M k 2 0 = (kBudget M k 2 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_check) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcCheckSpec]
  exact msWrapExpE (fn := lean__tc_check) hs
    (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC))
    rfl rfl (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hm
    (fun _ h => msRank1_check hs hcut hk hm he hRe hlp hRlp h) hQ

theorem msRank2_lkIsDefEq {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    {H R A F d k t s tE sE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (ht : LiveExprIn H t tE) (hRt : RcReachMs R_env R H t)
    (hs' : LiveExprIn H s sE) (hRs : RcReachMs R_env R H s)
    (hQ : ∀ res H' m', MsStep R_env R H H' → invMs H' R A F d k m' → Q (res, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lk_tc_is_def_eq" t3 [i32]
      (tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 2 0
  rw [show kBudget M k 2 0 = (kBudget M k 2 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_is_def_eq) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcIsDefEqSpec]
  exact msWrapExpB (fn := lean__tc_is_def_eq) hs
    (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC))
    rfl rfl (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hm
    (fun _ h => msRank1_isDefEq hs hcut hk hm ht hRt hs' hRs h) hQ

theorem msRank2_whnfFvar {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    {H R A F d k e cr cp eE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 2 0) "lean__tc_whnf_fvar" t3bb tExpE
      (rt, tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_whnf_fvar ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 2 0
  rw [show kBudget M k 2 0 = (kBudget M k 2 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_whnf_fvar) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcWhnfFvarSpec]
  ecallC hs.vl.lctxWhnfFvar_ok hm he hRe fun v H1 m1 hext1 hm1 hv => ?_; dsimp only
  by_cases hv0 : v ≠ 0#64
  · rw [ite_eq_left hv0]; rw [ite_eq_right hv0] at hm1
    obtain ⟨vE, hvE⟩ := hv hv0
    have hmemW : lean__tc_whnf_core ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
    refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemW
      (msRank1_whnfCore hcut hk hm1 hvE (rcReachMs_self_add1 R_env R H1 v)
        fun ok r err H2 m2 hst2 hm2 hres => ?_)
    cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte] at hm2 ⊢
      ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 =>
        hQ false r err H3 m3
          (msStep_trans_inv hs.inv hm
            (msStep_trans_inv hs.inv hm (msStep_of_heapExt hext1) (msStep_weaken_add1 hst2)) hst3)
          (by simpa using hm3) fun h => by cases h
    · simp only [↓reduceIte] at hm2 ⊢
      obtain ⟨_, _, _, rE, hrE⟩ := hres rfl
      have hm2' := hs.inv.inv_R_eq (rcAdd1_comm_c R v r) hm2
      ecallC hs.inv.dec_ok hm2' fun _ H3 m3 hst3 hm3 =>
        hQ true r err H3 m3
          (msStep_trans_inv hs.inv hm
            (msStep_trans_inv hs.inv hm (msStep_of_heapExt hext1) (msStep_weaken_add1 hst2))
            (msStep_weaken_add1 hst3))
          (by simpa using hm3) fun _ =>
            ⟨rE, liveExprIn_msStep hst3 (rcReachMs_self_add1 R_env R H2 r) hrE⟩
  · rw [ite_eq_right hv0]; have hvz : v = 0#64 := Decidable.of_not_not hv0
    rw [ite_eq_left hvz] at hm1
    have he1 := liveExprIn_mono hext1.1 he
    ecallC hs.inv.inc_ok hm1 (liveExprIn_liveObjAtH he1) fun H2 m2 hext2 hm2 =>
      hQ true e 0#32 H2 m2 (msStep_of_heapExt (hext1.trans hext2)) (by simpa using hm2)
        fun _ => ⟨eE, liveExprIn_mono hext2.1 he1⟩

private theorem msWhnfLoop_ok {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {kOut mdOut : Nat} :
    ∀ (steps : Nat) {k H R A F d e t eE tE m Q}, k ≤ steps → k ≤ kOut → k ≤ fl →
      invMs H (rcAdd1 R t) A F d k m →
      LiveExprIn H e eE → RcReachMs R_env R H e → LiveExprIn H t tE →
      (∀ ok r err H' m', MsStep R_env R H H' →
        invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
        (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') →
      leanTcWhnfLoop (lkTcFullStepPrev Γext (kBudget M kOut 2 mdOut - 1)) rt tc st pool e Q
        (steps + 1) t m := by
  intro steps; induction steps with
  | zero =>
    intro k H R A F d e t eE tE m Q hk0 hkOut hkfl hm _ _ ht hQ
    have hkZ : k = 0 := Nat.eq_zero_of_le_zero hk0; subst hkZ
    dsimp only [leanTcWhnfLoop]
    have hmemWC : lean__tc_whnf_core ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
    have hltWC : kBudget M 0 1 0 ≤ kBudget M kOut 2 mdOut - 1 := by
      rcases Nat.lt_or_eq_of_le hkOut with hlt | rfl
      · exact kBudget_sub1_fuel hlt (by decide) (Nat.zero_le M)
      · exact kBudget_sub1_rank (by decide) (Nat.zero_le M)
    refine cCall_fullRec_fn hltWC hmemWC
      (msRank1_whnfCore hcut hkfl hm ht (rcReachMs_self_add1 R_env R H t)
        fun ok1 t1 err1 H1 m1 hst1 hm1 hres1 => ?_)
    have hst1R : MsStep R_env R H H1 := msStep_weaken_add1 hst1
    cases ok1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hm1 ⊢
      ecallC hs.inv.dec_ok hm1 fun _ H2 m2 hst2 hm2 =>
        hQ false 0#64 err1 H2 m2
          (msStep_trans_le hs.inv (rc_le_add1 R t) hm hst1R hst2) (by simpa using hm2)
          fun h => by cases h
    · obtain ⟨k1, hk1, _⟩ := hres1 rfl; exact absurd hk1 (Nat.not_lt_zero _)
  | succ steps ih =>
    intro k H R A F d e t eE tE m Q hkS hkOut hkfl hm he hRe ht hQ
    dsimp only [leanTcWhnfLoop]
    have hmemWC : lean__tc_whnf_core ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
    have hltWC : kBudget M k 1 0 ≤ kBudget M kOut 2 mdOut - 1 := by
      rcases Nat.lt_or_eq_of_le hkOut with hlt | rfl
      · exact kBudget_sub1_fuel hlt (by decide) (Nat.zero_le M)
      · exact kBudget_sub1_rank (by decide) (Nat.zero_le M)
    refine cCall_fullRec_fn hltWC hmemWC
      (msRank1_whnfCore hcut hkfl hm ht (rcReachMs_self_add1 R_env R H t)
        fun ok1 t1 err1 H1 m1 hst1 hm1 hres1 => ?_)
    have hst1R : MsStep R_env R H H1 := msStep_weaken_add1 hst1
    have hCh : ∀ {Ha Hb}, MsStep R_env R H Ha → MsStep R_env R Ha Hb → MsStep R_env R H Hb :=
      fun h1 h2 => msStep_trans_le hs.inv (rc_le_add1 R t) hm h1 h2
    have he1 : LiveExprIn H1 e eE := liveExprIn_msStep hst1R hRe he
    have hRe1 : RcReachMs R_env R H1 e := rcReach_step_le hs.inv (rc_le_add1 R t) hm hst1R hRe
    cases ok1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hm1 ⊢
      ecallC hs.inv.dec_ok hm1 fun _ H2 m2 hst2 hm2 =>
        hQ false 0#64 err1 H2 m2 (hCh hst1R hst2) (by simpa using hm2)
          fun h => by cases h
    · simp only [↓reduceIte] at hm1 ⊢
      obtain ⟨k1, hk1, hm1k, t1E, ht1E⟩ := hres1 rfl
      have hpf1 := hprev k1 (Nat.lt_of_lt_of_le hk1 hkfl)
      have hmemRN : lean__tc_reduce_nat ∈ lkTcFullRecMod.fns :=
        lkTcFullRecMod_mem_whnfRem (by dsimp only [lkTcWhnfRemFns]; mlistC)
      have hltRN : kBudget M k1 4 0 ≤ kBudget M kOut 2 mdOut - 1 :=
        kBudget_sub1_fuel (Nat.lt_of_lt_of_le hk1 hkOut) (by decide) (Nat.zero_le M)
      refine cCall_fullRec_fn hltRN hmemRN
        (hpf1.reduceNat_ok (Nat.le_refl k1) hm1k ht1E (rcReachMs_self_add1 R_env _ H1 t1)
          fun okN hasV v errN H2 m2 hst2 hm2 hresN => ?_)
      have hst2R : MsStep R_env R H1 H2 := msStep_weaken_add1 (msStep_weaken_add1 hst2)
      have hst02R : MsStep R_env R H H2 := hCh hst1R hst2R
      have he2 : LiveExprIn H2 e eE := liveExprIn_msStep hst02R hRe he
      have hRe2 : RcReachMs R_env R H2 e := rcReach_step_le hs.inv (rc_le_add1 R t) hm hst02R hRe
      have ht1_2 : LiveExprIn H2 t1 t1E :=
        liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env _ H1 t1) ht1E
      cases okN
      · simp only [Bool.false_eq_true, ↓reduceIte, false_and] at hm2 ⊢
        ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 => by
          ecallC hs.inv.dec_ok hm3 fun _ H4 m4 hst4 hm4 =>
            hQ false 0#64 errN H4 m4 (hCh (hCh hst02R (msStep_weaken_add1 hst3)) hst4)
              (by simpa using hs.inv.inv_mono (Nat.le_of_lt hk1) hm4) fun h => by cases h
      · simp only [true_and] at hm2 ⊢
        cases hasV
        · simp only [Bool.false_eq_true, ↓reduceIte] at hm2 ⊢
          ecallC hs.expr.unfoldDef_ok hm2 ht1_2 (rcReachMs_self_add1 R_env _ H2 t1)
            fun rawU H3 m3 hst3 hm3 hrawU => ?_
          have hst3R : MsStep R_env R H2 H3 := msStep_weaken_add1 (msStep_weaken_add1 hst3)
          have hst03R : MsStep R_env R H H3 := hCh hst02R hst3R
          have he3 : LiveExprIn H3 e eE := liveExprIn_msStep hst03R hRe he
          have hRe3 : RcReachMs R_env R H3 e :=
            rcReach_step_le hs.inv (rc_le_add1 R t) hm hst03R hRe
          have ht1_3 : LiveExprIn H3 t1 t1E :=
            liveExprIn_msStep hst3 (rcReachMs_self_add1 R_env _ H2 t1) ht1_2
          refine msAdoptTcOptRes hs.inv hm3
            (fun ec H4 m4 hst4 hm4 => by
              have hst4R := msStep_weaken_add1 (msStep_weaken_add1 hst4)
              ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 => by
                ecallC hs.inv.dec_ok hm5 fun _ H6 m6 hst6 hm6 =>
                  hQ false 0#64 ec H6 m6
                    (hCh (hCh (hCh hst03R hst4R) (msStep_weaken_add1 hst5)) hst6)
                    (by simpa using hs.inv.inv_mono (Nat.le_of_lt hk1) hm6) fun h => by cases h)
            (fun m4 hm4 => by
              ecallC hs.inv.mapInsert_ok hm4 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                he3 (rcReachMs_add1 (rcReachMs_add1 hRe3))
                ht1_3 (rcReachMs_self_add1 R_env _ H3 t1) fun ins H4 m5 hst4 hm5 => ?_; dsimp only
              have hst4R := msStep_weaken_add1 (msStep_weaken_add1 hst4)
              by_cases hi2 : ins = 2#32
              · rw [ite_eq_left hi2]
                exact msFail hs.inv hm5 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
                  fun ec H5 m6 hext5 hm6 => by
                    ecallC hs.inv.dec_ok hm6 fun _ H6 m7 hst6 hm7 => by
                      ecallC hs.inv.dec_ok hm7 fun _ H7 m8 hst7 hm8 =>
                        hQ false 0#64 ec H7 m8
                          (hCh (hCh (hCh (hCh hst03R hst4R) (msStep_of_heapExt hext5))
                            (msStep_weaken_add1 hst6)) hst7)
                          (by simpa using hs.inv.inv_mono (Nat.le_of_lt hk1) hm8)
                          fun h => by cases h
              · rw [ite_eq_right hi2]
                have ht1_4 : LiveExprIn H4 t1 t1E :=
                  liveExprIn_msStep hst4 (rcReachMs_self_add1 R_env _ H3 t1) ht1_3
                have hm5' := hs.inv.inv_R_eq (rcAdd1_comm_c R t t1) hm5
                ecallC hs.inv.dec_ok hm5' fun _ H5 m6 hst5 hm6 =>
                  hQ true t1 0#32 H5 m6 (hCh (hCh hst03R hst4R) (msStep_weaken_add1 hst5))
                    (by simpa using hs.inv.inv_mono (Nat.le_of_lt hk1) hm6) fun _ =>
                      ⟨t1E, liveExprIn_msStep hst5 (rcReachMs_self_add1 R_env R H4 t1) ht1_4⟩)
            fun hr0 hm3' => ?_
          obtain ⟨nxtE, hnxtE⟩ := hrawU hr0
          obtain ⟨flV, Rfl, hmfl, hfle, hdec⟩ := hs.inv.inv_fuel hm3'
          refine ⟨flV, Rfl, hmfl, ?_⟩
          by_cases hfl0 : flV = 0#64
          · rw [ite_eq_left hfl0]
            exact msFail hs.inv hm3' (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
              fun ec H4 m4 hext4 hm4 => by
                ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 => by
                  ecallC hs.inv.dec_ok hm5 fun _ H6 m6 hst6 hm6 => by
                    ecallC hs.inv.dec_ok hm6 fun _ H7 m7 hst7 hm7 =>
                      hQ false 0#64 ec H7 m7
                        (hCh (hCh (hCh (hCh hst03R (msStep_of_heapExt hext4))
                          (msStep_weaken_add1 (msStep_weaken_add1 hst5)))
                          (msStep_weaken_add1 hst6)) hst7)
                        (by simpa using hs.inv.inv_mono (Nat.le_of_lt hk1) hm7) fun h => by cases h
          · rw [ite_eq_right hfl0]; intro m4 hm4
            have hm4k := hdec hfl0 m4 hm4
            have hflPos : 0 < flV.toNat := by
              have : flV.toNat ≠ 0 := fun hz => hfl0 (BitVec.eq_of_toNat_eq hz); omega
            have hm4r := hs.inv.inv_R_eq (rcAdd1_rot3_c R t t1 rawU) hm4k
            ecallC hs.inv.dec_ok hm4r fun _ H5 m5 hst5 hm5 => by
              ecallC hs.inv.dec_scalar_ok hm5 fun _ m6 hm6 => by
                ecallC hs.inv.dec_ok hm6 fun _ H7 m7 hst7 hm7 => ?_
                have hst07R : MsStep R_env R H H7 :=
                  hCh (hCh hst03R (msStep_weaken_add1 (msStep_weaken_add1 hst5)))
                    (msStep_weaken_add1 hst7)
                have hst37U : MsStep R_env (rcAdd1 R rawU) H3 H7 :=
                  msStep_trans_le hs.inv (fun p => by unfold rcAdd1; omega) hm4r
                    (msStep_weaken (fun p => by unfold rcAdd1; omega) hst5) hst7
                have he7 := liveExprIn_msStep hst07R hRe he
                have hRe7 := rcReach_step_le hs.inv (rc_le_add1 R t) hm hst07R hRe
                have hnxt7 := liveExprIn_msStep hst37U (rcReachMs_self_add1 R_env R H3 rawU) hnxtE
                have hk2Lt : flV.toNat - 1 < k := by omega
                exact ih (k := flV.toNat - 1) (by omega) (by omega) (by omega) hm7 he7 hRe7 hnxt7
                  fun ok r err H8 m8 hst8 hm8 hres8 =>
                    hQ ok r err H8 m8 (hCh hst07R hst8)
                      (hs.inv.inv_mono (Nat.le_of_lt hk2Lt) hm8) hres8
        · simp only [↓reduceIte] at hm2 ⊢
          obtain ⟨vE, hvE⟩ := hresN rfl rfl
          ecallC hs.inv.mapInsert_ok hm2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            he2 (rcReachMs_add1 (rcReachMs_add1 (rcReachMs_add1 hRe2)))
            hvE (rcReachMs_self_add1 R_env _ H2 v) fun ins H3 m3 hst3 hm3 => ?_; dsimp only
          have hst3R := msStep_weaken_add1 (msStep_weaken_add1 (msStep_weaken_add1 hst3))
          have hst03R := hCh hst02R hst3R
          by_cases hi2 : ins = 2#32
          · rw [ite_eq_left hi2]
            exact msFail hs.inv hm3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
              fun ec H4 m4 hext4 hm4 => by
                ecallC hs.inv.dec_ok hm4 fun _ H5 m5 hst5 hm5 => by
                  ecallC hs.inv.dec_ok hm5 fun _ H6 m6 hst6 hm6 => by
                    ecallC hs.inv.dec_ok hm6 fun _ H7 m7 hst7 hm7 =>
                      hQ false 0#64 ec H7 m7
                        (hCh (hCh (hCh (hCh hst03R (msStep_of_heapExt hext4))
                          (msStep_weaken_add1 (msStep_weaken_add1 hst5)))
                          (msStep_weaken_add1 hst6)) hst7)
                        (by simpa using hs.inv.inv_mono (Nat.le_of_lt hk1) hm7) fun h => by cases h
          · rw [ite_eq_right hi2]
            have hv3 := liveExprIn_msStep hst3 (rcReachMs_self_add1 R_env _ H2 v) hvE
            have hm3r := hs.inv.inv_R_eq (rcAdd1_comm_c (rcAdd1 R t) t1 v) hm3
            ecallC hs.inv.dec_ok hm3r fun _ H4 m4 hst4 hm4 => by
              have hm4r := hs.inv.inv_R_eq (rcAdd1_comm_c R t v) hm4
              ecallC hs.inv.dec_ok hm4r fun _ H5 m5 hst5 hm5 =>
                have hst35V : MsStep R_env (rcAdd1 R v) H3 H5 :=
                  msStep_trans_le hs.inv (fun p => by unfold rcAdd1; omega) hm3r
                    (msStep_weaken (fun p => by unfold rcAdd1; omega) hst4) hst5
                hQ true v 0#32 H5 m5
                  (hCh (hCh hst03R (msStep_weaken_add1 (msStep_weaken_add1 hst4)))
                    (msStep_weaken_add1 hst5))
                  (by simpa using hs.inv.inv_mono (Nat.le_of_lt hk1) hm5) fun _ =>
                    ⟨vE, liveExprIn_msStep hst35V (rcReachMs_self_add1 R_env R H3 v) hv3⟩

theorem msRank2_whnf {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl') :
    ∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs R_env R H e →
      (∀ ok r err H' m', MsStep R_env R H H' →
        invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
        (ok = true → ∃ rE, LiveExprIn H' r rE) → Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 (lkMDataDepth eE)) "lean__tc_whnf" t3 tExpE
        (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  intro H R A F d k e eE
  induction hmd : lkMDataDepth eE using Nat.strongRecOn generalizing H R A F d k e eE with
  | ind md ih =>
    intro m Q hk hm he hRe hQ
    have hmem : lean__tc_whnf ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
    have hpos := kBudget_pos M k 2 md
    rw [show kBudget M k 2 md = (kBudget M k 2 md - 1) + 1 by omega]
    refine lkTcFullRecEnv_core_intro (fn := lean__tc_whnf) hmem ?_
    dsimp only [lkTcCoreStepEnv, leanTcWhnfSpec]
    obtain ⟨err0, Re0, hme0⟩ := hs.inv.inv_err hm
    refine ⟨err0, Re0, hme0, ?_⟩; dsimp only
    by_cases herr0 : err0 ≠ 0#32
    · rw [ite_eq_left herr0]
      exact hQ false 0#64 err0 H m (msStep_refl R_env R H) (by simpa using hm) fun h => by cases h
    · rw [ite_eq_right herr0]
      have hafter : ∀ tag m2, invMs H R A F d k m2 →
          leanTcWhnfAfterFvar (lkTcFullStepPrev Γext (kBudget M k 2 md - 1)) rt tc e tag Q m2 := by
        intro tag m2 hm2
        dsimp only [leanTcWhnfAfterFvar]
        ecallC hs.inv.syncEnv_ok hm2 fun m3 hm3 => ?_
        obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv.inv_ptrs hm3
        refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
        ecallC hs.inv.mapFind_ok hm3 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) he hRe
          fun hit m4 hm4 hhit => ?_; dsimp only
        by_cases h2 : hit = 2#64
        · rw [ite_eq_left h2]
          exact msFail hs.inv hm4 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H' m' hext hm' =>
            hQ false 0#64 ec H' m' (msStep_of_heapExt hext) (by simpa using hm') fun h => by cases h
        · rw [ite_eq_right h2]
          by_cases hhit0 : hit ≠ 0#64
          · rw [ite_eq_left hhit0]
            obtain ⟨hitE, hhitE⟩ := hhit hhit0 h2
            ecallC hs.inv.inc_ok hm4 (liveExprIn_liveObjAtH hhitE) fun H' m' hext hm' =>
              hQ true hit 0#32 H' m' (msStep_of_heapExt hext) (by simpa using hm')
                fun _ => ⟨hitE, liveExprIn_mono hext.1 hhitE⟩
          · rw [ite_eq_right hhit0]
            have hrun : ∀ m5, invMs H R A F d k m5 →
                cInc (lkTcFullStepPrev Γext (kBudget M k 2 md - 1)) e
                  (fun m6 => ∃ n, leanTcWhnfLoop (lkTcFullStepPrev Γext (kBudget M k 2 md - 1))
                    rt tc st pool e Q n e m6) m5 := fun m5 hm5 => by
              ecallC hs.inv.inc_ok hm5 (liveExprIn_liveObjAtH he) fun H1 m6 hext1 hm6 =>
                have hst1 := msStep_of_heapExt (R_env := R_env) (R := R) hext1
                ⟨k + 1, msWhnfLoop_ok hs hcut hprev k (Nat.le_refl k) (Nat.le_refl k) hk hm6
                  (liveExprIn_msStep hst1 hRe he) (rcReach_step_inv hs.inv hm5 hst1 hRe)
                  (liveExprIn_mono hext1.1 he)
                  fun ok r err H' m' hst' hm' hres' =>
                    hQ ok r err H' m' (msStep_trans_inv hs.inv hm5 hst1 hst') hm' hres'⟩
            obtain ⟨hooks, Rh, hmh⟩ := hs.inv.inv_hooks hm4
            refine ⟨hooks, Rh, hmh, ?_⟩; dsimp only
            by_cases hhk : hooks ≠ 0#64 ∧ tag = 5#32
            · rw [ite_eq_left hhk]
              ecallC hs.expr.accelDispatch_ok hm4 he hRe fun rawA H1 m5 hst1 hm5 hrawA => ?_
              have he1 := liveExprIn_msStep hst1 hRe he
              have hRe1 := rcReach_step_inv hs.inv hm4 hst1 hRe
              refine msAdoptTcOptRes hs.inv hm5
                (fun ec H2 m6 hst2 hm6 =>
                  hQ false 0#64 ec H2 m6
                    (msStep_trans_inv hs.inv hm4 hst1 hst2) (by simpa using hm6)
                    fun h => by cases h)
                (fun m6 hm6 => by
                  ecallC hs.inv.inc_ok hm6 (liveExprIn_liveObjAtH he1) fun H2 m7 hext2 hm7 =>
                    have hst2 := msStep_of_heapExt (R_env := R_env) (R := R) hext2
                    ⟨k + 1, msWhnfLoop_ok hs hcut hprev k (Nat.le_refl k) (Nat.le_refl k) hk hm7
                      (liveExprIn_msStep hst2 hRe1 he1) (rcReach_step_inv hs.inv hm6 hst2 hRe1)
                      (liveExprIn_mono hext2.1 he1)
                      fun ok r err H' m' hst' hm' hres' =>
                        hQ ok r err H' m'
                          (msStep_trans_inv hs.inv hm4 hst1
                            (msStep_trans_inv hs.inv hm6 hst2 hst')) hm' hres'⟩)
                fun hr0 hm5' => ?_
              obtain ⟨arE, harE⟩ := hrawA hr0
              ecallC hs.inv.mapInsert_ok hm5' (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                he1 (rcReachMs_add1 hRe1) harE (rcReachMs_self_add1 R_env R H1 rawA)
                fun ins H2 m6 hst2 hm6 => ?_; dsimp only
              by_cases hi2 : ins = 2#32
              · rw [ite_eq_left hi2]
                exact msFail hs.inv hm6 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
                  fun ec H3 m7 hext3 hm7 => by
                    ecallC hs.inv.dec_ok hm7 fun _ H4 m8 hst4 hm8 =>
                      hQ false 0#64 ec H4 m8
                        (msStep_trans_inv hs.inv hm4
                          (msStep_trans_inv hs.inv hm4
                            (msStep_trans_inv hs.inv hm4 hst1 (msStep_weaken_add1 hst2))
                            (msStep_of_heapExt hext3)) hst4)
                        (by simpa using hm8) fun h => by cases h
              · rw [ite_eq_right hi2]
                exact hQ true rawA 0#32 H2 m6
                  (msStep_trans_inv hs.inv hm4 hst1 (msStep_weaken_add1 hst2))
                  (by simpa using hm6) fun _ =>
                    ⟨arE, liveExprIn_msStep hst2 (rcReachMs_self_add1 R_env R H1 rawA) harE⟩
            · rw [ite_eq_right hhk]; exact hrun m4 hm4
      ecallC hs.inv.tag_expr_ok hm he fun tag _ _ _ _ _ _ _ _ _ _ h10 _ _ => ?_; dsimp only
      by_cases heasy : tag = 0#32 ∨ tag = 3#32 ∨ tag = 2#32 ∨ tag = 7#32 ∨ tag = 9#32
      · rw [ite_eq_left heasy]
        ecallC hs.inv.inc_ok hm (liveExprIn_liveObjAtH he) fun H1 m1 hext1 hm1 =>
          hQ true e 0#32 H1 m1 (msStep_of_heapExt hext1) (by simpa using hm1)
            fun _ => ⟨eE, liveExprIn_mono hext1.1 he⟩
      · rw [ite_eq_right heasy]
        by_cases hmd10 : tag = 10#32
        · rw [ite_eq_left hmd10]
          obtain ⟨mdV, ch, rfl⟩ := h10 hmd10
          refine cgetMData1 hs.inv hm he hRe fun inner hRch hch => ?_
          have hdLt : lkMDataDepth ch < md := by rw [← hmd]; simp [lkMDataDepth]
          have hmemW : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
            lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
          exact cCall_fullRec_fn (Nat.le_sub_one_of_lt (kBudget_md_lt hdLt)) hmemW
            (ih (lkMDataDepth ch) hdLt rfl hk hm hch hRch hQ)
        · rw [ite_eq_right hmd10]
          by_cases ht1 : tag = 1#32
          · rw [ite_eq_left ht1]
            ecallC hs.vl.lctxIsLetFvar_ok hm he fun il m2 hm2 => ?_; dsimp only
            by_cases hil0 : il = 0#32
            · rw [ite_eq_left hil0]
              ecallC hs.inv.inc_ok hm2 (liveExprIn_liveObjAtH he) fun H1 m3 hext1 hm3 =>
                hQ true e 0#32 H1 m3 (msStep_of_heapExt hext1) (by simpa using hm3)
                  fun _ => ⟨eE, liveExprIn_mono hext1.1 he⟩
            · rw [ite_eq_right hil0]; exact hafter tag m2 hm2
          · rw [ite_eq_right ht1]; exact hafter tag m hm

/-! ## 4. Rank 3–6 Core, Ensure, IsProp, Proj, & Nat Reduction Proofs -/

theorem msRank3_lkWhnf {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k e eE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lk_tc_whnf" t2 t1
      (tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_whnf ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_whnf) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcWhnfSpec]
  exact msWrapExpE (fn := lean__tc_whnf) hs.inv
    (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC))
    rfl rfl (kBudget_sub1_rank (by decide) (hs.inv.inv_mdata_le hm he)) hm
    (fun _ h => msRank2_whnf hs hcut hprev hk hm he hRe h) hQ

theorem msRank3_ensureSortCore {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k e s eE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hsL : LkLiveObjAtH H s) (hRs : s = 0#64 ∨ RcReachMs R_env R H s)
    (hQ : ∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_ensure_sort_core" t4 tExpE
      (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_ensure_sort_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_ensure_sort_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcEnsureSortCoreSpec]
  ecallC hs.inv.tag_expr_ok hm he fun t _ _ _ h3 _ _ _ _ _ _ _ _ _ => ?_; dsimp only
  by_cases ht3 : t = 3#32
  · rw [ite_eq_left ht3]
    obtain ⟨uE, rfl⟩ := h3 ht3
    ecallC hs.inv.inc_ok hm (liveExprIn_liveObjAtH he) fun H1 m1 hext1 hm1 =>
      hQ true e 0#32 H1 m1 (msStep_of_heapExt hext1) (by simpa using hm1)
        fun _ => ⟨uE, liveExprIn_mono hext1.1 he⟩
  · rw [ite_eq_right ht3]
    have hmemW : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
    refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (hs.inv.inv_mdata_le hm he)) hmemW
      (msRank2_whnf hs hcut hprev hk hm he hRe fun ok nw err H1 m1 hst1 hm1 hnw => ?_)
    cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte] at hm1 ⊢
      exact hQ false 0#64 err H1 m1 hst1 hm1 fun h => by cases h
    · simp only [↓reduceIte] at hm1 ⊢
      obtain ⟨nwE, hnwE⟩ := hnw rfl
      ecallC hs.inv.tag_expr_ok hm1 hnwE fun t2 _ _ _ h3' _ _ _ _ _ _ _ _ _ => ?_; dsimp only
      by_cases ht2 : t2 = 3#32
      · rw [ite_eq_left ht2]; obtain ⟨uE, rfl⟩ := h3' ht2
        exact hQ true nw 0#32 H1 m1 hst1 (by simpa using hm1) fun _ => ⟨uE, hnwE⟩
      · rw [ite_eq_right ht2]
        have hs1 : LkLiveObjAtH H1 s := hRs.elim (fun h => h ▸ Or.inl rfl)
          (fun h => lkLiveObjAtH_mono_on hst1 h hsL)
        exact msFail hs.inv hm1 hs1 (Or.inl rfl) (Or.inl rfl) fun ec H2 m2 hext2 hm2 => by
          ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 =>
            hQ false 0#64 ec H3 m3
              (msStep_trans_inv hs.inv hm
                (msStep_trans_inv hs.inv hm hst1 (msStep_of_heapExt hext2)) hst3)
              (by simpa using hm3) fun h => by cases h

theorem msRank3_ensurePiCore {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k e s eE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hsL : LkLiveObjAtH H s) (hRs : s = 0#64 ∨ RcReachMs R_env R H s)
    (hQ : ∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ nm a b bi, LiveExprIn H' r (.forallE nm a b bi)) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_ensure_pi_core" t4 tExpE
      (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_ensure_pi_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_ensure_pi_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcEnsurePiCoreSpec]
  ecallC hs.inv.tag_expr_ok hm he fun t _ _ _ _ _ _ _ h7 _ _ _ _ _ => ?_; dsimp only
  by_cases ht7 : t = 7#32
  · rw [ite_eq_left ht7]
    obtain ⟨nm, a, b, bi, rfl⟩ := h7 ht7
    ecallC hs.inv.inc_ok hm (liveExprIn_liveObjAtH he) fun H1 m1 hext1 hm1 =>
      hQ true e 0#32 H1 m1 (msStep_of_heapExt hext1) (by simpa using hm1)
        fun _ => ⟨nm, a, b, bi, liveExprIn_mono hext1.1 he⟩
  · rw [ite_eq_right ht7]
    have hmemW : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
    refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (hs.inv.inv_mdata_le hm he)) hmemW
      (msRank2_whnf hs hcut hprev hk hm he hRe fun ok nw err H1 m1 hst1 hm1 hnw => ?_)
    cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte] at hm1 ⊢
      exact hQ false 0#64 err H1 m1 hst1 hm1 fun h => by cases h
    · simp only [↓reduceIte] at hm1 ⊢
      obtain ⟨nwE, hnwE⟩ := hnw rfl
      ecallC hs.inv.tag_expr_ok hm1 hnwE fun t2 _ _ _ _ _ _ _ h7' _ _ _ _ _ => ?_; dsimp only
      by_cases ht2 : t2 = 7#32
      · rw [ite_eq_left ht2]; obtain ⟨nm, a, b, bi, rfl⟩ := h7' ht2
        exact hQ true nw 0#32 H1 m1 hst1 (by simpa using hm1) fun _ => ⟨nm, a, b, bi, hnwE⟩
      · rw [ite_eq_right ht2]
        have hs1 : LkLiveObjAtH H1 s := hRs.elim (fun h => h ▸ Or.inl rfl)
          (fun h => lkLiveObjAtH_mono_on hst1 h hsL)
        exact msFail hs.inv hm1 hs1 (Or.inl rfl) (Or.inl rfl) fun ec H2 m2 hext2 hm2 => by
          ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 =>
            hQ false 0#64 ec H3 m3
              (msStep_trans_inv hs.inv hm
                (msStep_trans_inv hs.inv hm hst1 (msStep_of_heapExt hext2)) hst3)
              (by simpa using hm3) fun h => by cases h

theorem msRank4_lkEnsureSortCore {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k e s eE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hsL : LkLiveObjAtH H s) (hRs : s = 0#64 ∨ RcReachMs R_env R H s)
    (hQ : ∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lk_tc_ensure_sort_core" t3 t1
      (tc, e, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_ensure_sort_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_ensure_sort_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcEnsureSortCoreSpec]
  obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩, _, _⟩ := hs.inv.inv_ptrs hm
  refine ⟨st, R1, h1, rt, R2, h2, ?_⟩
  have hmemS : lean__tc_ensure_sort_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemS
    (msRank3_ensureSortCore hs hcut hprev hk hm he hRe hsL hRs
      fun ok r err H' m' hst hm' hres => ?_)
  cases ok
  · simp only [↓reduceIte, Bool.false_eq_true] at hm' ⊢
    exact msEnsureErr hs.inv hm' fun H'' m'' hext hm'' =>
      hQ 0#64 H'' m'' (msStep_ext_inv hs.inv hm hst hext) (by simpa using hm'')
        fun h => absurd rfl h
  · simp only [↓reduceIte, Bool.true_eq_false] at hm' ⊢
    obtain ⟨uE, huE⟩ := hres rfl
    have hr0 : r ≠ 0#64 := liveExprIn_ne_zero huE
    ecallC hs.inv.dec_scalar_ok hm' fun _ m'' hm'' =>
      hQ r H' m'' hst (by rw [ite_eq_right hr0]; exact hm'') fun _ => ⟨uE, huE⟩

theorem msRank4_lkEnsurePiCore {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k e s eE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hsL : LkLiveObjAtH H s) (hRs : s = 0#64 ∨ RcReachMs R_env R H s)
    (hQ : ∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ nm a b bi, LiveExprIn H' r (.forallE nm a b bi)) → Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lk_tc_ensure_pi_core" t3 t1
      (tc, e, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_ensure_pi_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_ensure_pi_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcEnsurePiCoreSpec]
  obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩, _, _⟩ := hs.inv.inv_ptrs hm
  refine ⟨st, R1, h1, rt, R2, h2, ?_⟩
  have hmemP : lean__tc_ensure_pi_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemP
    (msRank3_ensurePiCore hs hcut hprev hk hm he hRe hsL hRs fun ok r err H' m' hst hm' hres => ?_)
  cases ok
  · simp only [↓reduceIte, Bool.false_eq_true] at hm' ⊢
    exact msEnsureErr hs.inv hm' fun H'' m'' hext hm'' =>
      hQ 0#64 H'' m'' (msStep_ext_inv hs.inv hm hst hext) (by simpa using hm'')
        fun h => absurd rfl h
  · simp only [↓reduceIte, Bool.true_eq_false] at hm' ⊢
    obtain ⟨nm, a, b, bi, hpi⟩ := hres rfl
    have hr0 : r ≠ 0#64 := liveExprIn_ne_zero hpi
    ecallC hs.inv.dec_scalar_ok hm' fun _ m'' hm'' =>
      hQ r H' m'' hst (by rw [ite_eq_right hr0]; exact hm'') fun _ => ⟨nm, a, b, bi, hpi⟩

theorem msRank4_ensureSort {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k e s eE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hsL : LkLiveObjAtH H s) (hRs : s = 0#64 ∨ RcReachMs R_env R H s)
    (hQ : ∀ ok r err H' m', MsStep R_env R H H' →
      invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
      (ok = true → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 4 0) "lean__tc_ensure_sort" t4 tExpE
      (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_ensure_sort ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 4 0
  rw [show kBudget M k 4 0 = (kBudget M k 4 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_ensure_sort) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcEnsureSortSpec]
  have hmemS : lean__tc_ensure_sort_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  exact cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemS
    (msRank3_ensureSortCore hs hcut hprev hk hm he hRe hsL hRs hQ)

theorem msRank5_lkEnsureSort {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k e s eE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hsL : LkLiveObjAtH H s) (hRs : s = 0#64 ∨ RcReachMs R_env R H s)
    (hQ : ∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lk_tc_ensure_sort" t3 t1
      (tc, e, s, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_ensure_sort ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 5 0
  rw [show kBudget M k 5 0 = (kBudget M k 5 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_ensure_sort) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcEnsureSortSpec]
  obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩, _, _⟩ := hs.inv.inv_ptrs hm
  refine ⟨st, R1, h1, rt, R2, h2, ?_⟩
  have hmemS : lean__tc_ensure_sort ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemS
    (msRank4_ensureSort hs hcut hprev hk hm he hRe hsL hRs fun ok r err H' m' hst hm' hres => ?_)
  cases ok
  · simp only [↓reduceIte, Bool.false_eq_true] at hm' ⊢
    exact msEnsureErr hs.inv hm' fun H'' m'' hext hm'' =>
      hQ 0#64 H'' m'' (msStep_ext_inv hs.inv hm hst hext) (by simpa using hm'')
        fun h => absurd rfl h
  · simp only [↓reduceIte, Bool.true_eq_false] at hm' ⊢
    obtain ⟨uE, huE⟩ := hres rfl
    have hr0 : r ≠ 0#64 := liveExprIn_ne_zero huE
    ecallC hs.inv.dec_scalar_ok hm' fun _ m'' hm'' =>
      hQ r H' m'' hst (by rw [ite_eq_right hr0]; exact hm'') fun _ => ⟨uE, huE⟩

theorem msRank5_isProp {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k e eE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ ok eq err H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      (ok = true → ∃ k' < k, invMs H' R A F d k' m') → Q (ok, eq, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 5 0) "lean__tc_is_prop" t3 tExpB
      (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lean__tc_is_prop ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 5 0
  rw [show kBudget M k 5 0 = (kBudget M k 5 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_is_prop) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcIsPropSpec]
  have hmemI : lk_tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hmemI
    (msRank2_lkInfer hs.inv hcut hk hm he hRe fun raw H1 m1 hst1 hm1 hraw => ?_)
  refine msAdoptTcRes hs.inv hm1
    (fun ec H2 m2 hst2 hm2 =>
      hQ false false ec H2 m2 (msStep_trans_inv hs.inv hm hst1 hst2) hm2 fun h => by cases h)
    fun hr0 _ => ?_
  obtain ⟨k1, hk1, hm1k, tyE, htyE⟩ := hraw hr0
  have hmemS : lean__tc_ensure_sort ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC)
  refine cCall_fullRec_fn (kBudget_sub1_fuel hk1 (by decide) (Nat.zero_le M)) hmemS
    (msRank4_ensureSort hs hcut hprev (Nat.le_trans (Nat.le_of_lt hk1) hk) hm1k htyE
      (rcReachMs_self_add1 R_env R H1 raw) (liveExprIn_liveObjAtH htyE)
      (Or.inr (rcReachMs_self_add1 R_env R H1 raw)) fun okS s errS H2 m2 hst2 hm2 hsRes => ?_)
  cases okS
  · simp only [Bool.false_eq_true, ↓reduceIte] at hm2 ⊢
    ecallC hs.inv.dec_ok hm2 fun _ H3 m3 hst3 hm3 =>
      hQ false false errS H3 m3
        (msStep_trans_inv hs.inv hm hst1
          (msStep_trans_le hs.inv (rc_le_add1 R raw) hm1k (msStep_weaken_add1 hst2) hst3))
        (hs.inv.inv_mono (Nat.le_of_lt hk1) hm3) fun h => by cases h
  · simp only [↓reduceIte] at hm2
    simp only [Bool.true_eq_false, ↓reduceIte]
    obtain ⟨uE, hsE⟩ := hsRes rfl
    refine cgetSort hs.inv hm2 hsE (rcReachMs_self_add1 R_env _ H2 s) fun u _ hu => ?_
    ecallC hs.expr.normZero_ok hm2 hu fun z m3 hm3 => ?_; dsimp only
    by_cases hz2 : z = 2#32
    · rw [ite_eq_left hz2]
      exact msFail hs.inv hm3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H3 m4 hext3 hm4 => by
        ecallC hs.inv.dec_ok hm4 fun _ H4 m5 hst4 hm5 => by
          ecallC hs.inv.dec_ok hm5 fun _ H5 m6 hst5 hm6 =>
            hQ false false ec H5 m6
              (msStep_trans_inv hs.inv hm hst1
                (msStep_trans_le hs.inv (rc_le_add1 R raw) hm1k (msStep_weaken_add1 hst2)
                  (msStep_trans_le hs.inv (fun p => by unfold rcAdd1; omega) hm3
                    (msStep_of_heapExt hext3)
                    (msStep_trans_le hs.inv (fun p => by unfold rcAdd1; omega) hm4
                      (msStep_weaken_add1 hst4) hst5))))
              (hs.inv.inv_mono (Nat.le_of_lt hk1) hm6) fun h => by cases h
    · rw [ite_eq_right hz2]
      ecallC hs.inv.dec_ok hm3 fun _ H3 m4 hst3 hm4 => by
        ecallC hs.inv.dec_ok hm4 fun _ H4 m5 hst4 hm5 =>
          hQ true (decide (z ≠ 0#32)) 0#32 H4 m5
            (msStep_trans_inv hs.inv hm hst1
              (msStep_trans_le hs.inv (rc_le_add1 R raw) hm1k (msStep_weaken_add1 hst2)
                (msStep_trans_le hs.inv (fun p => by unfold rcAdd1; omega) hm3
                  (msStep_weaken_add1 hst3) hst4)))
            (hs.inv.inv_mono (Nat.le_of_lt hk1) hm5) fun _ => ⟨k1, hk1, hm5⟩

theorem msRank6_lkIsProp {R_env rt pool st tc M invMs Γext fl}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    (hcut : TcMemSafeCutAt R_env rt tc M invMs Γext fl)
    (hprev : ∀ fl' < fl, TcMemSafeAt R_env rt tc M invMs Γext fl')
    {H R A F d k e eE m Q} (hk : k ≤ fl)
    (hm : invMs H R A F d k m) (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ res H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      (res ≠ 2#32 → ∃ k' < k, invMs H' R A F d k' m') → Q (res, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 6 0) "lk_tc_is_prop" t2 [i32]
      (tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : lk_tc_is_prop ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistC
  have hpos := kBudget_pos M k 6 0
  rw [show kBudget M k 6 0 = (kBudget M k 6 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_is_prop) hmem ?_
  dsimp only [lkTcCoreStepEnv, lkTcIsPropSpec]
  exact msWrapExpB_fuel (fn := lean__tc_is_prop) hs.inv
    (lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistC))
    rfl rfl (kBudget_sub1_rank (by decide) (Nat.zero_le M)) hm
    (fun _ h => msRank5_isProp hs hcut hprev hk hm he hRe h) hQ

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 liveObj_of_name_c
#assert_std3 msStep_trans_le
#assert_std3 msStep_trans_inv
#assert_std3 msStep_ext_inv
#assert_std3 rcReach_step_le
#assert_std3 rcReach_step_inv
#assert_std3 cgetSort
#assert_std3 cgetLit
#assert_std3 cgetApp0
#assert_std3 cgetApp1
#assert_std3 cgetConst0
#assert_std3 cgetConst1
#assert_std3 cgetMData1
#assert_std3 cgetProj0
#assert_std3 cgetProj1
#assert_std3 cgetProj2
#assert_std3 rcAdd1_comm_c
#assert_std3 rcAdd1_rot3_c
#assert_std3 msNatDepthEnter
#assert_std3 msNatDepthExit
#assert_std3 TcMemSafeCutAt
#assert_std3 TcMemSafeAt
#assert_std3 msRank1_whnfCore
#assert_std3 msRank1_infer
#assert_std3 msRank1_check
#assert_std3 msRank1_isDefEq
#assert_std3 msRank1_inferLit
#assert_std3 msRank1_inferFvar
#assert_std3 msRank1_inferConstant
#assert_std3 msRank2_lkWhnfCore
#assert_std3 msRank2_lkInfer
#assert_std3 msRank2_lkCheck
#assert_std3 msRank2_lkIsDefEq
#assert_std3 msRank2_whnfFvar
#assert_std3 msRank2_whnf
#assert_std3 msRank3_lkWhnf
#assert_std3 msRank3_ensureSortCore
#assert_std3 msRank3_ensurePiCore
#assert_std3 msRank4_lkEnsureSortCore
#assert_std3 msRank4_lkEnsurePiCore
#assert_std3 msRank4_ensureSort
#assert_std3 msRank5_lkEnsureSort
#assert_std3 msRank5_isProp
#assert_std3 msRank6_lkIsProp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermCore
