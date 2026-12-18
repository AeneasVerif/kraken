/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Heap-Indexed `Proj`/`Nat`/`Whnf`/`Quot` Deep-WP Proofs (`UnivTcWhnfDeepWpRec`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) heap-indexed deep-WP proofs for Fields
1–8 (complementing Fields 9–13 in `UnivTcWhnfDeepWp` and compiled-spec instantiation in
`UnivTcWhnfDeepWpInst`):
1. Recursor CPS helpers (`wRecIsInductConstH`, `wRecIsDefEqExtH`, `wRecIsPropExtH`,
   `wRecInferExtH`, `wRecWhnfMajorH`) and callee contracts (`MkNullaryOkH`, `ExpandEtaOkH`,
   `ToCnstrWhenKOkH`, `ToCnstrWhenStructOkH`).
2. `reduce_proj_core_deep_wp` (`leanTcReduceProjCoreSpec`).
3. `reduce_bin_nat_op_deep_wp`, `reduce_pow_deep_wp`, `reduce_shiftLeft_deep_wp`,
   `reduce_bin_nat_pred_deep_wp` (Fields 2–5, threading `LiveLitIn`/`LiveNatIn` & `rcAdd1`).
4. `reduce_nat_deep_wp` (`leanTcReduceNatSpec`).
5. `whnf_core_app_deep_wp` (`leanTcWhnfCoreApp` + `leanTcWhnfBetaLoop`).
6. `quot_rec_deep_wp` (`leanTcQuotReduceRecSpec`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpRec

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcWhnfDeepWpRec leaked arch imports: {arch.toList}"

local macro "wcall" hext:ident h:term : tactic =>
  `(tactic| (refine cCall_of_extSub $hext ($h) (by decide)))

private theorem reach_trans_sub {H : LkHeapMap} {R : BitVec 64 → Nat} {a b : BitVec 64}
    (ha : HeapReach H (rcSupp R) a) (hab : HeapReach H (fun p => p = a) b) :
    HeapReach H (rcSupp R) b :=
  heapReach_sub_of_closed (heapClosed_reach H (rcSupp R)) (fun p (h : p = a) => h ▸ ha) b hab

private theorem reach_of_add1 {H : LkHeapMap} {R : BitVec 64 → Nat} {x p : BitVec 64}
    (h : HeapReach H (rcSupp R) p) : HeapReach H (rcSupp (rcAdd1 R x)) p :=
  heapReach_mono_root (rcSupp_sub_add1 R x) p h

private theorem reach_add1_self {H : LkHeapMap} {R : BitVec 64 → Nat} (x : BitVec 64) :
    HeapReach H (rcSupp (rcAdd1 R x)) x :=
  TwoZoneReach.root (rcAdd1_self_pos R x)

private theorem reach_mono_leOn {H H' : LkHeapMap} {R : BitVec 64 → Nat} {p : BitVec 64}
    (hnd : LkHeapNoDanglingH H) (hR : ∀ q, rcSupp R q → LkLiveObjAtH H q)
    (hle : LkHeapLeOn (HeapReach H (rcSupp R)) H H') (hp : HeapReach H (rcSupp R) p) :
    HeapReach H' (rcSupp R) p :=
  heapReach_of_heapLeOn (liveFootprint_reach hnd hR) hle (fun _ h => TwoZoneReach.root h) p hp

private theorem liveExpr_step {H H' : LkHeapMap} {R : BitVec 64 → Nat} {p : BitVec 64} {e : LkExpr}
    (hle : LkHeapLeOn (HeapReach H (rcSupp R)) H H') (hp : HeapReach H (rcSupp R) p)
    (he : LiveExprIn H p e) : LiveExprIn H' p e :=
  liveExprIn_mono_on hle (heapClosed_reach H (rcSupp R)) hp he

private theorem liveName_step {H H' : LkHeapMap} {R : BitVec 64 → Nat} {p : BitVec 64} {nm : LkName}
    (hle : LkHeapLeOn (HeapReach H (rcSupp R)) H H') (hp : HeapReach H (rcSupp R) p)
    (hnm : LiveNameIn H p nm) : LiveNameIn H' p nm :=
  liveNameIn_mono_on hle (heapClosed_reach H (rcSupp R)) hp hnm

private theorem liveNat_step {H H' : LkHeapMap} {R : BitVec 64 → Nat} {p : BitVec 64} {n : Nat}
    (hwf : LkHeapWf H) (hle : LkHeapLeOn (HeapReach H (rcSupp R)) H H')
    (hp : isTaggedScalar p = true ∨ HeapReach H (rcSupp R) p)
    (hn : LiveNatIn H p n) : LiveNatIn H' p n := by
  rcases hp with hsc | hr
  · rcases hn with (⟨hl, heq⟩ | ⟨_, o, _, _, _, _, _, ho, _⟩) | ⟨_, _, _, _, hpe, _⟩
    · exact Or.inl (Or.inl ⟨hl, heq⟩)
    · exfalso; rw [(hwf p o ho).2] at hsc; exact Bool.noConfusion hsc
    · cases hpe
  · exact liveNatIn_mono_on hle hr hn

public section

/-! ## 0. Recursor CPS Helpers & Callee Contracts -/

theorem wRecIsInductConstH {cfg invH Γext Γc} (hext : ExtSub Γext Γc)
    (hl : WhnfRecLowerExtH cfg invH Γext) {H R A Δ lps k iv ivV fn fnE F m onNo onYes}
    (hm : (invH H R A Δ lps k ⋆ F) m) (hiv : LiveInductValIn H iv ivV) (hfn : LiveExprIn H fn fnE)
    (hno : onNo m)
    (hyes : ∀ us, fnE = .const ivV.toConstantVal.name us → onYes m) :
    recIsInductConst Γc cfg.tc iv fn onNo onYes m := by
  dsimp only [recIsInductConst]
  refine wTagExprH hext hl hm hfn fun ft h4 _ _ => ?_
  by_cases hft : ft ≠ 4#32
  · rw [ite_eq_left hft]; exact hno
  · rw [ite_eq_right hft]
    obtain ⟨fnNmN, us, rfl⟩ := h4 (Decidable.of_not_not hft)
    refine wGetConstNmH hext hl hm hfn fun fnNm hfnNm _ => ?_
    obtain ⟨R1, _, R3, _, h1, _, h3, _⟩ := hl.inv_ptrs H R A Δ lps k F m hm
    refine ⟨cfg.st, R1, h1, cfg.pool, R3, h3, ?_⟩
    refine wGetInductCValH hext hl hm hiv fun cval hcval _ => ?_
    refine cCall_of_extSub hext (hl.cvalName_ok H R A Δ lps k cval ivV.toConstantVal F m _ hm hcval
      fun indNm hindNm _ => ?_) (by decide)
    refine wRecNameEqH hext hl hm hfnNm hindNm fun eq heq => ?_
    cases eq
    · simp only [↓reduceIte]; exact hno
    · simp only [Bool.true_eq_false, ↓reduceIte]; exact hyes us (by rw [heq rfl])

theorem wRecIsDefEqExtH {cfg invH Γext Γc} (hext : ExtSub Γext Γc)
    (hl : WhnfRecLowerExtH cfg invH Γext) {H R A Δ lps k t s t' s' T F m onErr onOk}
    (hm : (invH H R A Δ lps k ⋆ F) m)
    (hDefEq : ∀ {Q'}, (invH H R A Δ lps k ⋆ F) m →
      (∀ res H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        (invH H' R A Δ lps k ⋆ F) m' →
        (res ≠ 2#32 → res ≠ 0#32 → cfg.env.IsDefEq lps.length Δ.toVCtx t' s' T) →
        Q' (res, ()) m') →
      Γc "lk_tc_is_def_eq" t3 [i32] (cfg.tc, t, s, ()) m Q' (fun _ _ _ _ => False))
    (herr : ∀ ec H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (invH H' R A Δ lps k ⋆ F) m' → onErr ec m')
    (hok : ∀ b H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (invH H' R A Δ lps k ⋆ F) m' →
      (b = true → cfg.env.IsDefEq lps.length Δ.toVCtx t' s' T) → onOk b m') :
    recIsDefEqExt Γc cfg.tc t s onErr onOk m := by
  dsimp only [recIsDefEqExt]
  have ⟨_, _, hnd, _, _, hR⟩ := hl.inv_wf H R A Δ lps k F m hm
  refine cCall_intro (hDefEq hm fun r H1 m1 hle1 hm1 hr => ?_); dsimp only
  by_cases hr2 : r = 2#32
  · rw [ite_eq_left hr2]
    exact wErrCodeH hext hl hm1 fun ec H2 m2 hle2 hm2 =>
      herr ec H2 m2 (lkHeapLeOn_reach_trans hnd hR hle1 hle2.to_on) hm2
  · rw [ite_eq_right hr2]
    exact hok (decide (r ≠ 0#32)) H1 m1 hle1 hm1 fun hne => hr hr2 (of_decide_eq_true hne)

theorem wRecIsPropExtH {cfg invH Γext Γc} (hext : ExtSub Γext Γc)
    (hl : WhnfRecLowerExtH cfg invH Γext) {H R A Δ lps k e F m onErr onOk}
    (hm : (invH H R A Δ lps k ⋆ F) m)
    (hIsProp : ∀ {Q'}, (invH H R A Δ lps k ⋆ F) m →
      (∀ res H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        (invH H' R A Δ lps k ⋆ F) m' → Q' (res, ()) m') →
      Γc "lk_tc_is_prop" t2 [i32] (cfg.tc, e, ()) m Q' (fun _ _ _ _ => False))
    (herr : ∀ ec H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (invH H' R A Δ lps k ⋆ F) m' → onErr ec m')
    (hok : ∀ b H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (invH H' R A Δ lps k ⋆ F) m' → onOk b m') :
    recIsPropExt Γc cfg.tc e onErr onOk m := by
  dsimp only [recIsPropExt]
  have ⟨_, _, hnd, _, _, hR⟩ := hl.inv_wf H R A Δ lps k F m hm
  refine cCall_intro (hIsProp hm fun r H1 m1 hle1 hm1 => ?_); dsimp only
  by_cases hr2 : r = 2#32
  · rw [ite_eq_left hr2]
    exact wErrCodeH hext hl hm1 fun ec H2 m2 hle2 hm2 =>
      herr ec H2 m2 (lkHeapLeOn_reach_trans hnd hR hle1 hle2.to_on) hm2
  · rw [ite_eq_right hr2]; exact hok (decide (r ≠ 0#32)) H1 m1 hle1 hm1

theorem wRecInferExtH {cfg invH Γext Γc} (hext : ExtSub Γext Γc)
    (hl : WhnfRecLowerExtH cfg invH Γext) {H R A Δ lps k e eE F m onErr onOk}
    (hFr : LkExtFramed A F) (hm : (invH H R A Δ lps k ⋆ F) m)
    (hInf : ∀ {Q'}, (invH H R A Δ lps k ⋆ F) m →
      (∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        (r = 0#64 → (invH H' R A Δ lps k ⋆ F) m') →
        (r ≠ 0#64 → (invH H' (rcAdd1 R r) A Δ lps k ⋆ F) m' ∧
          TcInferPostH cfg.env cfg.lkenv lps H' Δ eE r) → Q' (r, ()) m') →
      Γc "lk_tc_infer" t2 t1 (cfg.tc, e, ()) m Q' (fun _ _ _ _ => False))
    (herr : ∀ ec H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (invH H' R A Δ lps k ⋆ F) m' → onErr ec m')
    (hok : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (invH H' (rcAdd1 R r) A Δ lps k ⋆ F) m' →
      TcInferPostH cfg.env cfg.lkenv lps H' Δ eE r → onOk r m') :
    recInferExt Γc cfg.rt cfg.tc e onErr onOk m := by
  dsimp only [recInferExt]
  have ⟨_, _, hnd, _, _, hR⟩ := hl.inv_wf H R A Δ lps k F m hm
  refine cCall_intro (hInf hm fun raw H1 m1 hle1 h0 h1 => ?_)
  exact wAdoptTcResH hext hl hFr h0
    (fun hr0 => let ⟨hm1, _, _, _, _, hlive, _⟩ := h1 hr0
      ⟨hm1, liveExprIn_liveObjAtH hlive⟩)
    (fun ec H2 m2 hle2 hm2 => herr ec H2 m2 (lkHeapLeOn_reach_trans hnd hR hle1 hle2) hm2)
    (fun hr0 => let ⟨hm1, hpost⟩ := h1 hr0; hok raw H1 m1 hle1 hm1 hpost)

theorem wRecWhnfMajorH {cfg invH Γext Γc} (hext : ExtSub Γext Γc)
    (hl : WhnfRecLowerExtH cfg invH Γext) {H R A Δ lps k e flags e' T F m onErr onOk}
    (hFr : LkExtFramed A F) (hm : (invH H R A Δ lps k ⋆ F) m)
    (hWhnf : ∀ {Q'}, (invH H R A Δ lps k ⋆ F) m →
      (∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        (r = 0#64 → (invH H' R A Δ lps k ⋆ F) m') →
        (r ≠ 0#64 → (invH H' (rcAdd1 R r) A Δ lps k ⋆ F) m' ∧
          ∃ r', denVOfH cfg.env cfg.lkenv lps H' Δ r r' ∧
            cfg.env.IsDefEq lps.length Δ.toVCtx e' r' T) → Q' (r, ()) m') →
      Γc "lk_tc_whnf" t2 t1 (cfg.tc, e, ()) m Q' (fun _ _ _ _ => False))
    (hWhnfC : ∀ {cr' cp' Q'}, (invH H R A Δ lps k ⋆ F) m →
      (∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        (r = 0#64 → (invH H' R A Δ lps k ⋆ F) m') →
        (r ≠ 0#64 → (invH H' (rcAdd1 R r) A Δ lps k ⋆ F) m' ∧
          ∃ r', denVOfH cfg.env cfg.lkenv lps H' Δ r r' ∧
            cfg.env.IsDefEq lps.length Δ.toVCtx e' r' T) → Q' (r, ()) m') →
      Γc "lk_tc_whnf_core" t2ii t1 (cfg.tc, e, cr', cp', ()) m Q' (fun _ _ _ _ => False))
    (herr : ∀ ec H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (invH H' R A Δ lps k ⋆ F) m' → onErr ec m')
    (hok : ∀ r r' H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      (invH H' (rcAdd1 R r) A Δ lps k ⋆ F) m' →
      denVOfH cfg.env cfg.lkenv lps H' Δ r r' →
      cfg.env.IsDefEq lps.length Δ.toVCtx e' r' T → onOk r m') :
    recWhnfMajor Γc cfg.rt cfg.tc e flags onErr onOk m := by
  dsimp only [recWhnfMajor]
  have ⟨_, _, hnd, _, _, hR⟩ := hl.inv_wf H R A Δ lps k F m hm
  by_cases hfl : (flags &&& 1#32) ≠ 0#32
  · rw [ite_eq_left hfl]
    refine cCall_intro (hWhnfC hm fun raw H1 m1 hle1 h0 h1 => ?_)
    exact wAdoptTcResH hext hl hFr h0
      (fun hr0 => let ⟨hm1, _, hden, _⟩ := h1 hr0; ⟨hm1, liveExprIn_liveObjAtH hden.choose_spec.1⟩)
      (fun ec H2 m2 hle2 hm2 => herr ec H2 m2 (lkHeapLeOn_reach_trans hnd hR hle1 hle2) hm2)
      (fun hr0 => let ⟨hm1, r', hden, hdeq⟩ := h1 hr0; hok raw r' H1 m1 hle1 hm1 hden hdeq)
  · rw [ite_eq_right hfl]
    refine cCall_intro (hWhnf hm fun raw H1 m1 hle1 h0 h1 => ?_)
    exact wAdoptTcResH hext hl hFr h0
      (fun hr0 => let ⟨hm1, _, hden, _⟩ := h1 hr0; ⟨hm1, liveExprIn_liveObjAtH hden.choose_spec.1⟩)
      (fun ec H2 m2 hle2 hm2 => herr ec H2 m2 (lkHeapLeOn_reach_trans hnd hR hle1 hle2) hm2)
      (fun hr0 => let ⟨hm1, r', hden, hdeq⟩ := h1 hr0; hok raw r' H1 m1 hle1 hm1 hden hdeq)

abbrev MkNullaryOkH (cfg : WhnfRecCfg)
    (invH : LkHeapMap → (BitVec 64 → Nat) → AllocMap → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) : Prop :=
  ∀ {H R A iv' ty np' indV' ty' w F m' Q'}, LkExtFramed A F → (invH H R A Δ lps k ⋆ F) m' →
    LiveInductValIn H iv' indV' → HeapReach H (rcSupp R) iv' →
    IsKTargetInEnv cfg.env cfg.lkenv indV' → np'.toNat = indV'.numParams →
    HeadIsConstH H ty indV'.toConstantVal.name →
    denVOfH cfg.env cfg.lkenv lps H Δ ty ty' → HeapReach H (rcSupp R) ty →
    cfg.env.HasType lps.length Δ.toVCtx ty' (.sort w) →
    (∀ ok hv nc err H' m'', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      ((ok = false ∨ hv = false) → (invH H' R A Δ lps k ⋆ F) m'') →
      (ok = true → hv = true → (invH H' (rcAdd1 R nc) A Δ lps k ⋆ F) m'' ∧
        ∃ ncE nc' T, LiveExprIn H' nc ncE ∧ TrExprS cfg.env cfg.lkenv lps Δ ncE nc' ∧
          cfg.env.HasType lps.length Δ.toVCtx nc' T ∧
          (∀ x' w', cfg.env.HasType lps.length Δ.toVCtx x' ty' →
            cfg.env.IsDefEq lps.length Δ.toVCtx ty' T (.sort w') →
            cfg.env.IsDefEq lps.length Δ.toVCtx x' nc' ty')) →
      Q' (ok, hv, nc, err, ()) m'') →
    Γc "lean__tc_mk_nullary_cnstr" t5 tExpOE (cfg.rt, cfg.tc, iv', ty, np', ()) m' Q'
      (fun _ _ _ _ => False)

abbrev ExpandEtaOkH (cfg : WhnfRecCfg)
    (invH : LkHeapMap → (BitVec 64 → Nat) → AllocMap → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) : Prop :=
  ∀ {H R A iv' eTy x indV' eTy' x' T F m' Q'}, LkExtFramed A F → (invH H R A Δ lps k ⋆ F) m' →
    LiveInductValIn H iv' indV' → HeapReach H (rcSupp R) iv' →
    IsEtaStructInEnv cfg.env cfg.lkenv indV' →
    HeadIsConstH H eTy indV'.toConstantVal.name →
    denVOfH cfg.env cfg.lkenv lps H Δ eTy eTy' → HeapReach H (rcSupp R) eTy →
    denVOfH cfg.env cfg.lkenv lps H Δ x x' → HeapReach H (rcSupp R) x →
    cfg.env.HasType lps.length Δ.toVCtx x' eTy' → cfg.env.HasType lps.length Δ.toVCtx x' T →
    ExpDefEqQH cfg invH H R A k Δ lps x' T F Q' →
    Γc "lean__tc_expand_eta_struct" t5 tExpE (cfg.rt, cfg.tc, iv', eTy, x, ()) m' Q'
      (fun _ _ _ _ => False)

abbrev ToCnstrWhenKOkH (cfg : WhnfRecCfg)
    (invH : LkHeapMap → (BitVec 64 → Nat) → AllocMap → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) : Prop :=
  ∀ {H R A iv np x flags indV x' T F m' Q'}, LkExtFramed A F → (invH H R A Δ lps k ⋆ F) m' →
    LiveInductValIn H iv indV → HeapReach H (rcSupp R) iv →
    IsKTargetInEnv cfg.env cfg.lkenv indV → np.toNat = indV.numParams →
    denVOfH cfg.env cfg.lkenv lps H Δ x x' → HeapReach H (rcSupp R) x →
    cfg.env.HasType lps.length Δ.toVCtx x' T →
    ExpDefEqQH cfg invH H R A k Δ lps x' T F Q' →
    Γc "lean__tc_to_cnstr_when_K" recT5i tExpE (cfg.rt, cfg.tc, iv, np, x, flags, ()) m' Q'
      (fun _ _ _ _ => False)

abbrev ToCnstrWhenStructOkH (cfg : WhnfRecCfg)
    (invH : LkHeapMap → (BitVec 64 → Nat) → AllocMap → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) : Prop :=
  ∀ {H R A iv x flags indV x' T F m' Q'}, LkExtFramed A F → (invH H R A Δ lps k ⋆ F) m' →
    LiveInductValIn H iv indV → HeapReach H (rcSupp R) iv →
    cfg.lkenv.find? indV.toConstantVal.name = some (.inductInfo indV) →
    denVOfH cfg.env cfg.lkenv lps H Δ x x' → HeapReach H (rcSupp R) x →
    cfg.env.HasType lps.length Δ.toVCtx x' T →
    ExpDefEqQH cfg invH H R A k Δ lps x' T F Q' →
    Γc "lean__tc_to_cnstr_when_structure" recT4i tExpE (cfg.rt, cfg.tc, iv, x, flags, ()) m' Q'
      (fun _ _ _ _ => False)

/-! ## 1. Field 1: `reduce_proj_core_deep_wp` (`leanTcReduceProjCoreSpec`) -/

/-- Deep WP soundness proof for `lean__tc_reduce_proj_core` over heap-indexed `invH H R A Δ lps k`,
walking EVERY branch of compiled `leanTcReduceProjCoreSpec` with exact `rcAdd1` RC accounting and
slab-slack `u64VecMem` framing. -/
theorem reduce_proj_core_deep_wp {cfg invH Γext Γc}
    (hmE : TcEnvMetaPure cfg.env cfg.lkenv)
    (hr : WhnfRecCicRules cfg.env cfg.lkenv)
    (hl : WhnfRecLowerExtH cfg invH Γext)
    (hext : ExtSub Γext Γc)
    {H R A k Δ lps c sn idx snN idxN inner' innerTy c' proj' projTy Aty F m Q}
    (hFr : LkExtFramed A F) (hm : (invH H R A Δ lps k ⋆ F) m)
    (hd : denVOfH cfg.env cfg.lkenv lps H Δ c c') (hrc : HeapReach H (rcSupp R) c)
    (hsn : LiveNameIn H sn snN) (hrsn : HeapReach H (rcSupp R) sn) (hidx : idx.toNat = idxN)
    (hdeqC : cfg.env.IsDefEq lps.length Δ.toVCtx inner' c' innerTy)
    (htrP : TrProj cfg.env cfg.lkenv lps.length Δ.toVCtx snN idxN inner' innerTy proj' projTy)
    (hprojT : cfg.env.HasType lps.length Δ.toVCtx proj' Aty)
    (hWhnf : WhnfFnOkH cfg invH Γc k Δ lps)
    (hQ : OptDefEqQH cfg invH H R A k Δ lps proj' Aty F Q) :
    leanTcReduceProjCoreSpec Γc (cfg.rt, cfg.tc, c, sn, idx, ()) m Q (fun _ _ _ _ => False) := by
  have ⟨hwf, _, hnd, _, _, hR⟩ := hl.inv_wf H R A Δ lps k F m hm
  have hBody : ∀ (ownC cur : BitVec 64) (cur' : VExpr) (H0 : LkHeapMap) (R0 : BitVec 64 → Nat)
      (m0 : Mem 64),
      (R0 = R ∧ ownC = 1#64 ∨ R0 = rcAdd1 R ownC) →
      LkHeapLeOn (HeapReach H (rcSupp R)) H H0 →
      (invH H0 R0 A Δ lps k ⋆ F) m0 →
      LkLiveObjAtH H0 ownC →
      denVOfH cfg.env cfg.lkenv lps H0 Δ cur cur' →
      HeapReach H0 (rcSupp R0) cur →
      cfg.env.IsDefEq lps.length Δ.toVCtx inner' cur' innerTy →
      leanTcReduceProjCoreBody Γc cfg.rt cfg.tc sn idx ownC cur Q m0 := by
    intro ownC cur cur' H0 R0 m0 hR0eq hle0 hm0 hownLive ⟨curE, hdCur, htrCur⟩ hrCur hdeqCur
    have hRleR0 : ∀ p, R p ≤ R0 p := by
      rcases hR0eq with ⟨rfl, _⟩ | rfl
      · exact fun _ => Nat.le_refl _
      · exact rc_le_add1 R ownC
    have hDecOwn : ∀ {H1 : LkHeapMap} {Rbase : BitVec 64 → Nat} {m1 : Mem 64}
        {cont : Mem 64 → Prop},
        (R0 = R ∧ ownC = 1#64 → (invH H1 Rbase A Δ lps k ⋆ F) m1) →
        (R0 = rcAdd1 R ownC → (invH H1 (rcAdd1 Rbase ownC) A Δ lps k ⋆ F) m1 ∧
          LkLiveObjAtH H1 ownC) →
        (∀ H2 m2, LkHeapLeOn (HeapReach H1 (rcSupp Rbase)) H1 H2 →
          (invH H2 Rbase A Δ lps k ⋆ F) m2 → cont m2) →
        cDec Γc cfg.rt ownC cont m1 := by
      intro H1 Rbase m1 cont hcase1 hcase2 hcont
      rcases hR0eq with ⟨hEq, rfl⟩ | hEq
      · exact cCall_of_extSub hext (hl.dec_one_ok H1 Rbase A Δ lps k F m1 _ (hcase1 ⟨hEq, rfl⟩)
          fun _ m2 hm2 => hcont H1 m2 (LkHeapLeOn.refl _ H1) hm2) (by decide)
      · obtain ⟨hm1, hlo⟩ := hcase2 hEq
        exact cCall_of_extSub hext (hl.dec_ok H1 Rbase A Δ lps k ownC F m1 _ hFr hm1 hlo
          fun _ H2 m2 hle2 hm2 => hcont H2 m2 hle2 hm2) (by decide)
    have ⟨_, _, hnd0, _, _, hR0⟩ := hl.inv_wf H0 R0 A Δ lps k F m0 hm0
    have hsn0 : LiveNameIn H0 sn snN := liveName_step hle0 hrsn hsn
    dsimp only [leanTcReduceProjCoreBody]
    refine wCollectArgsH hext hl hm0 hdCur
      (fun m1 hm1 => by
        rw [ite_eq_left rfl]
        refine wFailH hext hl hm1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H1 m2 hle1 hm2 => ?_
        wcall hext (hl.u64VecFree_ok H1 R0 A Δ lps k 0#64 0 [] F m2 _
          (fun h => absurd rfl h) (by simpa [bufA, bufF] using hm2) fun m3 hm3 => ?_)
        refine hDecOwn (Rbase := R) (fun h => h.1 ▸ hm3) (fun h => ⟨h ▸ hm3, ?_⟩)
          fun H2 m4 hle2 hm4 =>
            hQ false false 0#64 ec H2 m4
              (lkHeapLeOn_reach_trans hnd hR hle0 (lkHeapLeOn_reach_trans hnd0
                (fun p hp => hR0 p (Nat.lt_of_lt_of_le hp (hRleR0 p))) hle1.to_on hle2))
              (fun _ => hm4) (fun hc => by cases hc)
        exact (liveFootprint_mono_on (liveFootprint_reach hnd0 hR0) hle1.to_on).1 ownC
          (by rw [h]; exact reach_add1_self ownC))
      (fun data capB sz mk mkE argEs argPtrs m1 hmk0 hdz hszLt htok hsp _ hlenE hlenP hdMk hrMk
        hdenArgs hm1 => ?_)
    rw [ite_eq_right hmk0]
    let A1 := bufA A data capB
    let F1 := bufF data capB argPtrs F
    have hCleanFail : ∀ ok ec H1 m2, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
        (invH H1 R0 A1 Δ lps k ⋆ F1) m2 →
        cCall0 Γc "lk_tc_u64_vec_free" t2 (cfg.rt, data, ())
          (cDec Γc cfg.rt ownC (fun m' => Q (ok, false, 0#64, ec, ()) m')) m2 :=
      fun ok ec H1 m2 hle1 hm2 => by
      refine wVecFreeH hext hl htok hm2 fun m3 hm3 => ?_
      refine hDecOwn (Rbase := R) (fun h => h.1 ▸ hm3) (fun h => ⟨h ▸ hm3, ?_⟩)
        fun H2 m4 hle2 hm4 =>
          hQ ok false 0#64 ec H2 m4
            (lkHeapLeOn_reach_trans hnd hR hle0 (lkHeapLeOn_reach_trans hnd0
              (fun p hp => hR0 p (Nat.lt_of_lt_of_le hp (hRleR0 p)))
              (lkHeapLeOn_reach_weaken hRleR0 hle1) hle2))
            (fun _ => hm4) (fun _ hc => by cases hc)
      exact (liveFootprint_mono_on (liveFootprint_reach hnd0 hR0) hle1).1 ownC
        (by rw [h]; exact reach_add1_self ownC)
    refine wTagExprH hext hl hm1 hdMk fun mt h4 _ _ => ?_
    by_cases hmt : mt ≠ 4#32
    · rw [ite_eq_left hmt]; exact hCleanFail true 0#32 H0 m1 (LkHeapLeOn.refl _ H0) hm1
    · rw [ite_eq_right hmt]
      obtain ⟨mkNmN, mkUs, rfl⟩ := h4 (Decidable.of_not_not hmt)
      refine wGetConstNmH hext hl hm1 hdMk fun mkNm hmkNm _ => ?_
      refine wTcGetCinfoH hext hl hm1 hmkNm
        (fun ec H1 m2 hle1 hm2 => hCleanFail false ec H1 m2 hle1.to_on hm2)
        (fun ci ciV H1 m2 hle1 hm2 hci hfind _ => ?_)
      wcall hext (hl.cinfoIsCtor_ok H1 R0 A1 Δ lps k ci ciV F1 m2 _ hm2 hci
        fun isc hisc => ?_); dsimp only
      by_cases hisc0 : isc = 0#32
      · rw [ite_eq_left hisc0]; exact hCleanFail true 0#32 H1 m2 hle1.to_on hm2
      · rw [ite_eq_right hisc0]
        obtain ⟨cv, rfl⟩ := hisc hisc0
        wcall hext (hl.cinfoVal_ok H1 R0 A1 Δ lps k ci (.ctorInfo cv) F1 m2 _ hm2 hci
          fun cval _ hcv _ _ => ?_)
        have hcval := hcv cv rfl
        wcall hext (hl.ctorValInduct_ok H1 R0 A1 Δ lps k cval cv F1 m2 _ hm2 hcval
          fun indNm hindNm _ => ?_)
        obtain ⟨R1, _, R3, _, h1, _, h3, _⟩ := hl.inv_ptrs H1 R0 A1 Δ lps k F1 m2 hm2
        refine ⟨cfg.st, R1, h1, cfg.pool, R3, h3, ?_⟩
        refine wNameEqH hext hl hm2 hindNm (liveNameIn_mono hle1 hsn0) fun eqN heqN => ?_
        dsimp only
        by_cases heqF : eqN = false
        · rw [ite_eq_left heqF]; exact hCleanFail true 0#32 H1 m2 hle1.to_on hm2
        · rw [ite_eq_right heqF]
          have hcvInd : cv.induct = snN := heqN (by cases eqN <;> simp_all)
          wcall hext (hl.ctorValNparams_ok H1 R0 A1 Δ lps k cval cv F1 m2 _ hm2 hcval
            fun npObj hnpObj => ?_)
          wcall hext (hl.natToU64Sat_ok H1 R0 A1 Δ lps k npObj cv.numParams F1 m2 _ hm2
            hnpObj fun np hnpSat => ?_); dsimp only
          by_cases hcond : idx.ult sz = true ∧ np.ult (sz - idx) = true
          · rw [ite_eq_left hcond]
            have hidxLt : idx.toNat < sz.toNat := (bv64_ult_iff idx sz).mp hcond.1
            have hnpLt : np.toNat < sz.toNat - idx.toNat := by
              have := (bv64_ult_iff np (sz - idx)).mp hcond.2
              rwa [bv64_sub_toNat sz idx (Nat.le_of_lt hidxLt)] at this
            have hnpNe : np ≠ 0xFFFFFFFFFFFFFFFF#64 := fun h => by
              have : np.toNat = 2 ^ 64 - 1 := by rw [h]; rfl
              omega
            have hnpEq : np.toNat = cv.numParams := hnpSat.1 hnpNe
            have hposLt : cv.numParams + idxN < sz.toNat := by omega
            have hposEq : (np + idx).toNat = cv.numParams + idxN := by
              rw [bv64_add_toNat np idx (by omega), hnpEq, hidx]
            have hdataNe : data ≠ 0#64 := fun hd0 => by
              have hz := hdz hd0; rw [hz] at hidxLt; exact absurd hidxLt (Nat.not_lt_zero _)
            have hidxP : cv.numParams + idxN < argPtrs.length := hlenP.symm ▸ hposLt
            obtain ⟨Ra, hRa⟩ := bufF_rd64 hm2 hdataNe hidxP
            have hmul : (np + idx) * 8#64 = BitVec.ofNat 64 ((cv.numParams + idxN) * 8) := by
              rw [bv64_mul8_eq (np + idx) (by omega), hposEq]
            rw [← hmul] at hRa
            let argP := argPtrs[cv.numParams + idxN]'hidxP
            refine ⟨argP, Ra, hRa, ?_⟩
            have hargLive : LiveExprIn H1 argP (argEs[cv.numParams + idxN]'(hlenE.symm ▸ hposLt)) :=
              liveExprIn_mono hle1 (hdenArgs _ hposLt).1
            wcall hext (hl.inc_ok H1 R0 A1 Δ lps k argP F1 m2 _ hm2
              (liveExprIn_liveObjAtH hargLive) fun m3 hm3 => ?_)
            refine wVecFreeH hext hl htok hm3 fun m4 hm4 => ?_
            have hleInc : H0 ⊆_heap (H1.incAtN argP 1) :=
              LkHeapLe.trans hle1 (lkHeapLe_of_incAtN H1 argP 1)
            refine hDecOwn (Rbase := rcAdd1 R argP) (fun h => h.1 ▸ hm4)
              (fun h => ⟨by rw [h, rcAdd1_comm] at hm4; exact hm4, ?_⟩)
              fun H2 m5 hleDec hm5 => ?_
            · exact (liveFootprint_mono_on (liveFootprint_reach hnd0 hR0) hleInc.to_on).1 ownC
                (by rw [h]; exact reach_add1_self ownC)
            · have hleTotal : LkHeapLeOn (HeapReach H (rcSupp R)) H H2 :=
                lkHeapLeOn_reach_trans hnd hR hle0 (lkHeapLeOn_reach_trans hnd0
                  (fun p hp => hR0 p (Nat.lt_of_lt_of_le hp (hRleR0 p))) hleInc.to_on
                  (lkHeapLeOn_reach_weaken (rc_le_add1 R argP) hleDec))
              refine hQ true true argP 0#32 H2 m5 hleTotal (fun hc => by cases hc <;> cases ‹_›)
                fun _ _ => ⟨hm5, ?_⟩
              obtain ⟨hd', argVs, hlenV, htrHd, htrArgs, hcurEq⟩ :=
                trExprS_mkAppSpine_inv (hsp ▸ htrCur)
              cases htrHd with
              | const hls =>
                have hidxE : cv.numParams + idxN < argEs.length := hlenE.symm ▸ hposLt
                have hidxV : cv.numParams + idxN < argVs.length := hlenV.symm ▸ hidxE
                have hpr := hr.proj_red_sound hwf htrP hdeqCur hls hcurEq hfind hcvInd hidxV
                have hargH2 : LiveExprIn H2 argP (argEs[cv.numParams + idxN]'hidxE) :=
                  liveExpr_step hleDec (reach_add1_self argP)
                    (liveExprIn_mono (lkHeapLe_of_incAtN H1 argP 1) hargLive)
                exact ⟨argVs[cv.numParams + idxN]'hidxV, ⟨_, hargH2, htrArgs _ hidxE⟩,
                  hmE.cast_defeq hwf hpr hprojT⟩
          · rw [ite_eq_right hcond]; exact hCleanFail true 0#32 H1 m2 hle1.to_on hm2
  -- Entry: optional string-literal normalization before `hBody`
  obtain ⟨cE, hdC, htrC⟩ := hd
  dsimp only [leanTcReduceProjCoreSpec]
  refine wTagExprH hext hl hm hdC fun ct _ _ h9 => ?_
  by_cases hct : ct = 9#32
  · rw [ite_eq_left hct]
    obtain ⟨l, rfl⟩ := h9 hct
    refine wGetLitH hext hl hm hdC fun lit hlit _ => ?_
    refine wTagLitH hext hl hm hlit fun lt _ _ => ?_
    by_cases hlt : lt = 1#32
    · rw [ite_eq_left hlt]
      wcall hext (hl.strLitToCtor_ok H R A Δ lps k c (.lit l) F m _ hm hdC
        fun scRaw H1 m1 hle1 hsc0 hsc1 => ?_)
      refine wAdoptExprH hext hl hsc0
        (fun ec H2 m2 hle2 hm2 => by
          wcall hext (hl.dec_one_ok H2 R A Δ lps k F m2 _ hm2 fun _ m3 hm3 =>
            hQ false false 0#64 ec H2 m3 (lkHeapLeOn_reach_trans hnd hR hle1 hle2.to_on)
              (fun _ => hm3) (fun hc => by cases hc)))
        (fun hscNe => ?_)
      obtain ⟨hm1, hscRes⟩ := hsc1 hscNe
      obtain ⟨sc', ⟨scE, hdSc, htrSc⟩, hdeqSc⟩ := hscRes c' innerTy htrC hdeqC.refl_r
      have ⟨_, _, hnd1, _, _, hR1⟩ := hl.inv_wf H1 (rcAdd1 R scRaw) A Δ lps k F m1 hm1
      refine cCall_intro (hWhnf hFr hm1 hdSc (reach_add1_self scRaw) htrSc hdeqSc.refl_r
        fun okW wc errW H2 m2 hle2 hfailW hokW => ?_); dsimp only
      cases okW
      · simp only [↓reduceIte]
        have hm2 := hfailW rfl
        have hscLive2 : LkLiveObjAtH H2 scRaw :=
          (liveFootprint_mono_on (liveFootprint_reach hnd1 hR1) hle2).1 scRaw
            (reach_add1_self scRaw)
        wcall hext (hl.dec_ok H2 R A Δ lps k scRaw F m2 _ hFr hm2 hscLive2
          fun _ H3 m3 hle3 hm3 => ?_)
        wcall hext (hl.dec_one_ok H3 R A Δ lps k F m3 _ hm3 fun _ m4 hm4 =>
          hQ false false 0#64 errW H3 m4
            (lkHeapLeOn_reach_trans hnd hR hle1 (lkHeapLeOn_reach_trans hnd1
              (fun p hp => hR1 p (rcSupp_sub_add1 R scRaw p hp))
              (lkHeapLeOn_reach_weaken (rc_le_add1 R scRaw) hle2) hle3))
            (fun _ => hm4) (fun hc => by cases hc))
      · simp only [Bool.true_eq_false, ↓reduceIte]
        obtain ⟨hm2, wc', hdWc, hdeqWc⟩ := hokW rfl
        wcall hext (hl.dec_one_ok H2 (rcAdd1 (rcAdd1 R scRaw) wc) A Δ lps k F m2 _ hm2
          fun _ m3 hm3 => ?_)
        wcall hext (hl.dec_one_ok H2 (rcAdd1 (rcAdd1 R scRaw) wc) A Δ lps k F m3 _ hm3
          fun _ m4 hm4 => ?_)
        rw [rcAdd1_comm R scRaw wc] at hm4
        have hscLive2 : LkLiveObjAtH H2 scRaw :=
          (liveFootprint_mono_on (liveFootprint_reach hnd1 hR1) hle2).1 scRaw
            (reach_add1_self scRaw)
        wcall hext (hl.dec_ok H2 (rcAdd1 R wc) A Δ lps k scRaw F m4 _ hFr hm4 hscLive2
          fun _ H3 m5 hle3 hm5 => ?_)
        have hle03 : LkHeapLeOn (HeapReach H (rcSupp R)) H H3 :=
          lkHeapLeOn_reach_trans hnd hR hle1 (lkHeapLeOn_reach_trans hnd1
            (fun p hp => hR1 p (rcSupp_sub_add1 R scRaw p hp))
            (lkHeapLeOn_reach_weaken (rc_le_add1 R scRaw) hle2)
            (lkHeapLeOn_reach_weaken (rc_le_add1 R wc) hle3))
        have hdWc3 : denVOfH cfg.env cfg.lkenv lps H3 Δ wc wc' :=
          denVOfH_mono_on hle3 (heapClosed_reach H2 (rcSupp (rcAdd1 R wc)))
            (reach_add1_self wc) hdWc
        exact hBody wc wc wc' H3 (rcAdd1 R wc) m5 (Or.inr rfl) hle03 hm5
          (liveExprIn_liveObjAtH hdWc3.choose_spec.1) hdWc3 (reach_add1_self wc)
          (.trans hdeqC (.trans hdeqSc hdeqWc))
    · rw [ite_eq_right hlt]
      exact hBody 1#64 c c' H R m (Or.inl ⟨rfl, rfl⟩) (LkHeapLeOn.refl _ H) hm
        (Or.inr (Or.inl (by decide))) ⟨.lit l, hdC, htrC⟩ hrc hdeqC
  · rw [ite_eq_right hct]
    exact hBody 1#64 c c' H R m (Or.inl ⟨rfl, rfl⟩) (LkHeapLeOn.refl _ H) hm
      (Or.inr (Or.inl (by decide))) ⟨cE, hdC, htrC⟩ hrc hdeqC

/-! ## 2. Fields 2–5: Binary `Nat` Deep-WP Proofs (`bin_nat_op`, `pow`, `shiftLeft`, `pred`) -/

private theorem binNat_args_prefix {cfg invH Γext Γc}
    (hmE : TcEnvMetaPure cfg.env cfg.lkenv)
    (hl : WhnfRecLowerExtH cfg invH Γext)
    (hext : ExtSub Γext Γc)
    {H R A k Δ lps e fnm a1E a2E e' Aty F m} {Q : Post tExpOE}
    (hFr : LkExtFramed A F) (hm : (invH H R A Δ lps k ⋆ F) m)
    (hd : LiveExprIn H e (.app (.app (.const fnm []) a1E) a2E))
    (hre : HeapReach H (rcSupp R) e)
    (htr : TrExprS cfg.env cfg.lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e')
    (heT : cfg.env.HasType lps.length Δ.toVCtx e' Aty)
    (hWhnf : WhnfFnOkH cfg invH Γc k Δ lps)
    (hQ : OptDefEqQH cfg invH H R A k Δ lps e' Aty F Q)
    {cont : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hcont : ∀ arg1 arg2 v1 v2 n1 n2 H2 m2,
      LkHeapLeOn (HeapReach H (rcSupp R)) H H2 →
      (invH H2 (rcAdd1 (rcAdd1 R arg1) arg2) A Δ lps k ⋆ F) m2 →
      LkLiveObjAtH H2 arg1 → LkLiveObjAtH H2 arg2 →
      LiveNatIn H2 v1 n1 → LiveNatIn H2 v2 n2 →
      cfg.env.IsDefEq lps.length Δ.toVCtx e'
        (.app (.app (.const (lkNameToVName fnm) []) (trNatLit n1)) (trNatLit n2)) Aty →
      cont arg1 arg2 v1 v2 m2) :
    cGet Γc e 0#32 (fun ef => cGet Γc ef 1#32 (fun a1 =>
    cCall Γc "lean__tc_whnf" t3 tExpE (cfg.rt, cfg.tc, a1, ()) (fun (ok1, arg1, err1, ()) m1 =>
      if ok1 = false then Q (false, false, 0#64, err1, ()) m1
      else cCall1 Γc "lk_expr_to_nat_val" t1 i64 (arg1, ()) (fun v1 m2 =>
        if v1 = 0#64 then cDec Γc cfg.rt arg1 (fun m' => Q (true, false, 0#64, 0#32, ()) m') m2
        else cGet Γc e 1#32 (fun a2 =>
          cCall Γc "lean__tc_whnf" t3 tExpE (cfg.rt, cfg.tc, a2, ())
            (fun (ok2, arg2, err2, ()) m3 =>
            if ok2 = false then
              cDec Γc cfg.rt arg1 (fun m' => Q (false, false, 0#64, err2, ()) m') m3
            else cCall1 Γc "lk_expr_to_nat_val" t1 i64 (arg2, ()) (fun v2 m4 =>
              if v2 = 0#64 then
                cDec Γc cfg.rt arg2 (cDec Γc cfg.rt arg1
                  (fun m' => Q (true, false, 0#64, 0#32, ()) m')) m4
              else cont arg1 arg2 v1 v2 m4) m3)) m2) m1))) m := by
  have ⟨hwf, _, hnd, _, _, hR⟩ := hl.inv_wf H R A Δ lps k F m hm
  cases htr with
  | app htr1 htrA2 =>
    cases htr1 with
    | app htrC htrA1 =>
      cases htrC with
      | const hls =>
        cases hls
        obtain ⟨B2, C2, hf1T, ha2T, _⟩ := hmE.app_inv hwf heT
        obtain ⟨B1, _, _, ha1T, _⟩ := hmE.app_inv hwf hf1T
        refine wGetAppFnH hext hl hm hd fun ef hdEf href => ?_
        refine wGetAppArgH hext hl hm hdEf fun a1 hdA1 hra1 => ?_
        have hra1R : HeapReach H (rcSupp R) a1 := reach_trans_sub (reach_trans_sub hre href) hra1
        refine cCall_intro (hWhnf hFr hm hdA1 hra1R htrA1 ha1T
          fun ok1 arg1 err1 H1 m1 hle1 hfail1 hok1 => ?_)
        dsimp only; cases ok1
        · simp only [↓reduceIte]
          exact hQ false false 0#64 err1 H1 m1 hle1 (fun _ => hfail1 rfl) fun hc => by cases hc
        · simp only [Bool.true_eq_false, ↓reduceIte]
          obtain ⟨hm1, a1', ⟨a1E', hdA1', htrA1'⟩, hdeq1⟩ := hok1 rfl
          have ⟨_, hwf1, hnd1, _, _, hR1⟩ := hl.inv_wf H1 (rcAdd1 R arg1) A Δ lps k F m1 hm1
          wcall hext (hl.exprToNatVal_ok H1 (rcAdd1 R arg1) A Δ lps k arg1 a1E' F m1 _ hm1 hdA1'
            fun v1 hv1 => ?_)
          dsimp only; by_cases hv10 : v1 = 0#64
          · rw [ite_eq_left hv10]
            wcall hext (hl.dec_ok H1 R A Δ lps k arg1 F m1 _ hFr hm1 (liveExprIn_liveObjAtH hdA1')
              fun _ H2 m2 hle2 hm2 =>
                hQ true false 0#64 0#32 H2 m2 (lkHeapLeOn_reach_trans hnd hR hle1 hle2)
                  (fun _ => hm2) fun _ hc => by cases hc)
          · rw [ite_eq_right hv10]
            obtain ⟨n1, hdn1, hv1Reach, heq1⟩ := hv1 hv10
            have ha1Eq : a1' = trNatLit n1 := heq1 a1' htrA1'
            have hdE1 : LiveExprIn H1 e (.app (.app (.const fnm []) a1E) a2E) :=
              liveExpr_step hle1 hre hd
            have hre1 : HeapReach H1 (rcSupp (rcAdd1 R arg1)) e :=
              reach_of_add1 (reach_mono_leOn hnd hR hle1 hre)
            refine wGetAppArgH hext hl hm1 hdE1 fun a2 hdA2 hra2 => ?_
            have hra2R : HeapReach H1 (rcSupp (rcAdd1 R arg1)) a2 := reach_trans_sub hre1 hra2
            refine cCall_intro (hWhnf hFr hm1 hdA2 hra2R htrA2 ha2T
              fun ok2 arg2 err2 H2 m2 hle2 hfail2 hok2 => ?_)
            dsimp only; cases ok2
            · simp only [↓reduceIte]
              have hm2 := hfail2 rfl
              have harg1L2 : LkLiveObjAtH H2 arg1 :=
                (liveFootprint_mono_on (liveFootprint_reach hnd1 hR1) hle2).1 arg1
                  (reach_add1_self arg1)
              wcall hext (hl.dec_ok H2 R A Δ lps k arg1 F m2 _ hFr hm2 harg1L2
                fun _ H3 m3 hle3 hm3 =>
                  hQ false false 0#64 err2 H3 m3
                    (lkHeapLeOn_reach_trans hnd hR hle1 (lkHeapLeOn_reach_trans hnd1
                      (fun p hp => hR1 p (rcSupp_sub_add1 R arg1 p hp))
                      (lkHeapLeOn_reach_weaken (rc_le_add1 R arg1) hle2) hle3))
                    (fun _ => hm3) fun hc => by cases hc)
            · simp only [Bool.true_eq_false, ↓reduceIte]
              obtain ⟨hm2, a2', ⟨a2E', hdA2', htrA2'⟩, hdeq2⟩ := hok2 rfl
              have ⟨_, _, hnd2, _, _, hR2⟩ :=
                hl.inv_wf H2 (rcAdd1 (rcAdd1 R arg1) arg2) A Δ lps k F m2 hm2
              wcall hext (hl.exprToNatVal_ok H2 (rcAdd1 (rcAdd1 R arg1) arg2) A Δ lps k arg2 a2E'
                F m2 _ hm2 hdA2' fun v2 hv2 => ?_)
              have harg1L2 : LkLiveObjAtH H2 arg1 :=
                (liveFootprint_mono_on (liveFootprint_reach hnd1 hR1) hle2).1 arg1
                  (reach_add1_self arg1)
              have hle02 : LkHeapLeOn (HeapReach H (rcSupp R)) H H2 :=
                lkHeapLeOn_reach_trans hnd hR hle1
                  (lkHeapLeOn_reach_weaken (rc_le_add1 R arg1) hle2)
              dsimp only; by_cases hv20 : v2 = 0#64
              · rw [ite_eq_left hv20]
                wcall hext (hl.dec_ok H2 (rcAdd1 R arg1) A Δ lps k arg2 F m2 _ hFr hm2
                  (liveExprIn_liveObjAtH hdA2') fun _ H3 m3 hle3 hm3 => ?_)
                have harg1L3 : LkLiveObjAtH H3 arg1 :=
                  (liveFootprint_mono_on (liveFootprint_reach hnd2
                    (fun p hp => hR2 p (rcSupp_sub_add1 (rcAdd1 R arg1) arg2 p hp))) hle3).1 arg1
                    (reach_add1_self arg1)
                wcall hext (hl.dec_ok H3 R A Δ lps k arg1 F m3 _ hFr hm3 harg1L3
                  fun _ H4 m4 hle4 hm4 =>
                    hQ true false 0#64 0#32 H4 m4
                      (lkHeapLeOn_reach_trans hnd hR hle02
                        (lkHeapLeOn_reach_trans hnd2
                          (fun p hp => hR2 p (rcSupp_sub_add1 (rcAdd1 R arg1) arg2 p
                            (rcSupp_sub_add1 R arg1 p hp)))
                          (lkHeapLeOn_reach_weaken (rc_le_add1 R arg1) hle3) hle4))
                      (fun _ => hm4) fun _ hc => by cases hc)
              · rw [ite_eq_right hv20]
                obtain ⟨n2, hdn2, _, heq2⟩ := hv2 hv20
                have ha2Eq : a2' = trNatLit n2 := heq2 a2' htrA2'
                have hdn1_2 : LiveNatIn H2 v1 n1 :=
                  liveNat_step hwf1 hle2 (hv1Reach.elim Or.inl fun hr =>
                    Or.inr (reach_trans_sub (reach_add1_self arg1) hr)) hdn1
                exact hcont arg1 arg2 v1 v2 n1 n2 H2 m2 hle02 hm2 harg1L2
                  (liveExprIn_liveObjAtH hdA2') hdn1_2 hdn2
                  (isDefEq_binNat_congr hmE hwf heT (ha1Eq ▸ hdeq1) (ha2Eq ▸ hdeq2))

private theorem binNat_drop2_fail {cfg invH Γext Γc}
    (hl : WhnfRecLowerExtH cfg invH Γext) (hext : ExtSub Γext Γc)
    {H H2 : LkHeapMap} {R : BitVec 64 → Nat} {A k Δ lps arg1 arg2 ec e' Aty F m2 Q}
    (hFr : LkExtFramed A F) (hnd : LkHeapNoDanglingH H) (hR : ∀ p, rcSupp R p → LkLiveObjAtH H p)
    (hle02 : LkHeapLeOn (HeapReach H (rcSupp R)) H H2)
    (hm2 : (invH H2 (rcAdd1 (rcAdd1 R arg1) arg2) A Δ lps k ⋆ F) m2)
    (_h1L : LkLiveObjAtH H2 arg1) (h2L : LkLiveObjAtH H2 arg2)
    (hQ : OptDefEqQH cfg invH H R A k Δ lps e' Aty F Q) :
    cDec Γc cfg.rt arg2 (cDec Γc cfg.rt arg1 (fun m' => Q (false, false, 0#64, ec, ()) m')) m2 := by
  have ⟨_, _, hnd2, _, _, hR2⟩ := hl.inv_wf H2 (rcAdd1 (rcAdd1 R arg1) arg2) A Δ lps k F m2 hm2
  wcall hext (hl.dec_ok H2 (rcAdd1 R arg1) A Δ lps k arg2 F m2 _ hFr hm2 h2L
    fun _ H3 m3 hle3 hm3 => ?_)
  have h1L3 : LkLiveObjAtH H3 arg1 :=
    (liveFootprint_mono_on (liveFootprint_reach hnd2
      (fun p hp => hR2 p (rcSupp_sub_add1 (rcAdd1 R arg1) arg2 p hp))) hle3).1 arg1
      (reach_add1_self arg1)
  wcall hext (hl.dec_ok H3 R A Δ lps k arg1 F m3 _ hFr hm3 h1L3 fun _ H4 m4 hle4 hm4 =>
    hQ false false 0#64 ec H4 m4
      (lkHeapLeOn_reach_trans hnd hR hle02 (lkHeapLeOn_reach_trans hnd2
        (fun p hp => hR2 p (rcSupp_sub_add1 (rcAdd1 R arg1) arg2 p (rcSupp_sub_add1 R arg1 p hp)))
        (lkHeapLeOn_reach_weaken (rc_le_add1 R arg1) hle3) hle4))
      (fun _ => hm4) fun hc => by cases hc)

private theorem binNat_drop2_ret {cfg invH Γext Γc}
    (hl : WhnfRecLowerExtH cfg invH Γext) (hext : ExtSub Γext Γc)
    {H H2 : LkHeapMap} {R : BitVec 64 → Nat} {A k Δ lps arg1 arg2 res rE r' e' Aty F m2 Q}
    (hFr : LkExtFramed A F) (hnd : LkHeapNoDanglingH H) (hR : ∀ p, rcSupp R p → LkLiveObjAtH H p)
    (hle02 : LkHeapLeOn (HeapReach H (rcSupp R)) H H2)
    (hm2 : (invH H2 (rcAdd1 (rcAdd1 (rcAdd1 R arg1) arg2) res) A Δ lps k ⋆ F) m2)
    (_h1L : LkLiveObjAtH H2 arg1) (h2L : LkLiveObjAtH H2 arg2)
    (hdRes : LiveExprIn H2 res rE) (htrR : TrExprS cfg.env cfg.lkenv lps Δ rE r')
    (hdeq : cfg.env.IsDefEq lps.length Δ.toVCtx e' r' Aty)
    (hQ : OptDefEqQH cfg invH H R A k Δ lps e' Aty F Q) :
    cDec Γc cfg.rt arg2 (cDec Γc cfg.rt arg1 (fun m' => Q (true, true, res, 0#32, ()) m')) m2 := by
  have hcomm1 : rcAdd1 (rcAdd1 (rcAdd1 R arg1) arg2) res =
      rcAdd1 (rcAdd1 (rcAdd1 R res) arg1) arg2 := by
    rw [rcAdd1_comm (rcAdd1 R arg1) arg2 res, rcAdd1_comm R arg1 res]
  rw [hcomm1] at hm2
  have ⟨_, _, hnd2, _, _, hR2⟩ :=
    hl.inv_wf H2 (rcAdd1 (rcAdd1 (rcAdd1 R res) arg1) arg2) A Δ lps k F m2 hm2
  wcall hext (hl.dec_ok H2 (rcAdd1 (rcAdd1 R res) arg1) A Δ lps k arg2 F m2 _ hFr hm2 h2L
    fun _ H3 m3 hle3 hm3 => ?_)
  have h1L3 : LkLiveObjAtH H3 arg1 :=
    (liveFootprint_mono_on (liveFootprint_reach hnd2
      (fun p hp => hR2 p (rcSupp_sub_add1 (rcAdd1 (rcAdd1 R res) arg1) arg2 p hp))) hle3).1 arg1
      (reach_add1_self arg1)
  have hdRes3 : LiveExprIn H3 res rE :=
    liveExpr_step hle3 (reach_of_add1 (reach_add1_self res)) hdRes
  have ⟨_, _, hnd3, _, _, hR3⟩ := hl.inv_wf H3 (rcAdd1 (rcAdd1 R res) arg1) A Δ lps k F m3 hm3
  wcall hext (hl.dec_ok H3 (rcAdd1 R res) A Δ lps k arg1 F m3 _ hFr hm3 h1L3
    fun _ H4 m4 hle4 hm4 => ?_)
  have hdRes4 : LiveExprIn H4 res rE := liveExpr_step hle4 (reach_add1_self res) hdRes3
  have hle04 : LkHeapLeOn (HeapReach H (rcSupp R)) H H4 :=
    lkHeapLeOn_reach_trans hnd hR hle02 (lkHeapLeOn_reach_trans hnd2
      (fun p hp => hR2 p (rcSupp_sub_add1 _ arg2 p (rcSupp_sub_add1 _ arg1 p
        (rcSupp_sub_add1 R res p hp))))
      (lkHeapLeOn_reach_weaken (fun p => by unfold rcAdd1; omega) hle3)
      (lkHeapLeOn_reach_weaken (rc_le_add1 R res) hle4))
  exact hQ true true res 0#32 H4 m4 hle04 (fun hc => by cases hc <;> cases ‹_›)
    fun _ _ => ⟨hm4, r', ⟨rE, hdRes4, htrR⟩, hdeq⟩

private theorem binNat_do_arith {cfg invH Γext Γc}
    (hmE : TcEnvMetaPure cfg.env cfg.lkenv)
    (hl : WhnfRecLowerExtH cfg invH Γext) (hext : ExtSub Γext Γc)
    {H H2 : LkHeapMap} {R : BitVec 64 → Nat} {A k Δ lps op arg1 arg2 v1 v2 n1 n2 fnm e' Aty F m2 Q}
    (hFr : LkExtFramed A F) (hnd : LkHeapNoDanglingH H) (hR : ∀ p, rcSupp R p → LkLiveObjAtH H p)
    (hle02 : LkHeapLeOn (HeapReach H (rcSupp R)) H H2)
    (hm2 : (invH H2 (rcAdd1 (rcAdd1 R arg1) arg2) A Δ lps k ⋆ F) m2)
    (hdn1 : LiveNatIn H2 v1 n1) (hdn2 : LiveNatIn H2 v2 n2)
    (hop : op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
      op = 8#32 ∨ op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 14#32 ∨ op = 15#32)
    (hcongr : cfg.env.IsDefEq lps.length Δ.toVCtx e'
      (.app (.app (.const (lkNameToVName fnm) []) (trNatLit n1)) (trNatLit n2)) Aty)
    (hred : cfg.env.IsDefEq lps.length Δ.toVCtx
      (.app (.app (.const (lkNameToVName fnm) []) (trNatLit n1)) (trNatLit n2))
      (trNatLit (lkNatBinOpEval op n1 n2)) (.const vNameNat []))
    (hQ : OptDefEqQH cfg invH H R A k Δ lps e' Aty F Q) :
    mTcStPool cfg.tc (fun _ pool =>
      cCall1 Γc "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
        (cfg.rt, pool, op, v1, v2, ()) (fun rRaw =>
          mAdoptExpr Γc cfg.tc rRaw
            (fun ec => cDec Γc cfg.rt arg2 (cDec Γc cfg.rt arg1
              (fun m' => Q (false, false, 0#64, ec, ()) m')))
            (fun res => cDec Γc cfg.rt arg2 (cDec Γc cfg.rt arg1
              (fun m' => Q (true, true, res, 0#32, ()) m'))))) m2 := by
  have ⟨hwf, _, hnd2, _, _, hR2⟩ := hl.inv_wf H2 (rcAdd1 (rcAdd1 R arg1) arg2) A Δ lps k F m2 hm2
  obtain ⟨R1, _, R3, _, h1, _, h3, _⟩ :=
    hl.inv_ptrs H2 (rcAdd1 (rcAdd1 R arg1) arg2) A Δ lps k F m2 hm2
  refine ⟨cfg.st, R1, h1, cfg.pool, R3, h3, ?_⟩
  wcall hext (hl.reduceNatBinop_ok H2 (rcAdd1 (rcAdd1 R arg1) arg2) A Δ lps k op v1 v2 n1 n2 F m2 _
    hm2 hdn1 hdn2 fun rRaw H3 m3 hle3 h0 h1 => ?_)
  have h1L3 : LkLiveObjAtH H3 arg1 :=
    (liveFootprint_mono_on (liveFootprint_reach hnd2 hR2) hle3).1 arg1
      (reach_of_add1 (reach_add1_self arg1))
  have h2L3 : LkLiveObjAtH H3 arg2 :=
    (liveFootprint_mono_on (liveFootprint_reach hnd2 hR2) hle3).1 arg2 (reach_add1_self arg2)
  have hle03 : LkHeapLeOn (HeapReach H (rcSupp R)) H H3 :=
    lkHeapLeOn_reach_trans hnd hR hle02
      (lkHeapLeOn_reach_weaken (fun p => by unfold rcAdd1; omega) hle3)
  refine wAdoptExprH hext hl h0
    (fun ec H4 m4 hle4 hm4 =>
      binNat_drop2_fail hl hext hFr hnd hR
        (lkHeapLeOn_reach_trans hnd hR hle03 hle4.to_on) hm4
        ((liveFootprint_mono_on (liveFootprint_reach hnd2 hR2)
          (LkHeapLeOn.trans hle3 hle4.to_on)).1 arg1 (reach_of_add1 (reach_add1_self arg1)))
        ((liveFootprint_mono_on (liveFootprint_reach hnd2 hR2)
          (LkHeapLeOn.trans hle3 hle4.to_on)).1 arg2 (reach_add1_self arg2)) hQ)
    (fun hr0 => ?_)
  obtain ⟨hm3, hdArith, _⟩ := h1 hr0
  exact binNat_drop2_ret hl hext hFr hnd hR hle03 hm3 h1L3 h2L3 (hdArith hop) .lit
    (.trans hcongr (hmE.cast_defeq hwf hred hcongr.refl_r)) hQ

/-- Field 2: `lean__tc_reduce_bin_nat_op` (`leanTcReduceBinNatOpSpec`), threading `LiveLitIn` and
`LiveNatIn` through `wGetLitH` + `wGetLitNatH` directly into guarded `natSizeInBytes_ok`! -/
theorem reduce_bin_nat_op_deep_wp {cfg invH Γext Γc}
    (hmE : TcEnvMetaPure cfg.env cfg.lkenv)
    (hr : WhnfRecCicRules cfg.env cfg.lkenv)
    (hl : WhnfRecLowerExtH cfg invH Γext)
    (hext : ExtSub Γext Γc)
    {H R A k Δ lps op e cs fnm a1E a2E e' Aty F m Q}
    (hFr : LkExtFramed A F) (hm : (invH H R A Δ lps k ⋆ F) m)
    (hd : LiveExprIn H e (.app (.app (.const fnm []) a1E) a2E))
    (hre : HeapReach H (rcSupp R) e)
    (hop : LkNatBinOpMatch fnm op)
    (htr : TrExprS cfg.env cfg.lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e')
    (heT : cfg.env.HasType lps.length Δ.toVCtx e' Aty)
    (hWhnf : WhnfFnOkH cfg invH Γc k Δ lps)
    (hQ : OptDefEqQH cfg invH H R A k Δ lps e' Aty F Q) :
    leanTcReduceBinNatOpSpec Γc (cfg.rt, cfg.tc, op, e, cs, ()) m Q (fun _ _ _ _ => False) := by
  have ⟨hwf, _, hnd, _, _, hR⟩ := hl.inv_wf H R A Δ lps k F m hm
  have hopDisj : op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
      op = 8#32 ∨ op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 14#32 ∨ op = 15#32 := by
    rcases hop with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  dsimp only [leanTcReduceBinNatOpSpec]
  refine binNat_args_prefix hmE hl hext hFr hm hd hre htr heT hWhnf hQ
    (cont := fun arg1 arg2 v1 v2 =>
    mTcStPool cfg.tc (fun _ pool =>
      cCall1 Γc "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
        (cfg.rt, pool, op, v1, v2, ()) (fun rRaw =>
          mAdoptExpr Γc cfg.tc rRaw
            (fun ec => cDec Γc cfg.rt arg2 (cDec Γc cfg.rt arg1
              (fun m' => Q (false, false, 0#64, ec, ()) m')))
            (fun res m5 =>
              let retOk (m6 : Mem 64) : Prop :=
                cDec Γc cfg.rt arg2 (cDec Γc cfg.rt arg1
                  (fun m' => Q (true, true, res, 0#32, ()) m')) m6
              if cs = true then
                cGet Γc res 0#32 (fun lit => cGet Γc lit 0#32 (fun rnat =>
                  cCall1 Γc "lk_nat_size_in_bytes" t1 i64 (rnat, ()) (fun nb =>
                    cCall1 Γc "lk_tc_check_nat_size" t2 i32 (cfg.tc, nb, ()) (fun ok m6 =>
                      if ok = 0#32 then
                        mRd32 (cfg.tc + 72#64) (fun ec =>
                          cDec Γc cfg.rt res (cDec Γc cfg.rt arg2 (cDec Γc cfg.rt arg1
                            (fun m' => Q (false, false, 0#64, ec, ()) m')))) m6
                      else retOk m6)))) m5
              else retOk m5))))
    fun arg1 arg2 v1 v2 n1 n2 H2 m2 hle02 hm2 _ _ hdn1 hdn2 hcongr => ?_
  have ⟨_, _, hnd2, _, _, hR2⟩ := hl.inv_wf H2 (rcAdd1 (rcAdd1 R arg1) arg2) A Δ lps k F m2 hm2
  obtain ⟨R1, _, R3, _, h1, _, h3, _⟩ :=
    hl.inv_ptrs H2 (rcAdd1 (rcAdd1 R arg1) arg2) A Δ lps k F m2 hm2
  refine ⟨cfg.st, R1, h1, cfg.pool, R3, h3, ?_⟩
  wcall hext (hl.reduceNatBinop_ok H2 (rcAdd1 (rcAdd1 R arg1) arg2) A Δ lps k op v1 v2 n1 n2 F m2 _
    hm2 hdn1 hdn2 fun rRaw H3 m3 hle3 h0 h1 => ?_)
  have h1L3 : LkLiveObjAtH H3 arg1 :=
    (liveFootprint_mono_on (liveFootprint_reach hnd2 hR2) hle3).1 arg1
      (reach_of_add1 (reach_add1_self arg1))
  have h2L3 : LkLiveObjAtH H3 arg2 :=
    (liveFootprint_mono_on (liveFootprint_reach hnd2 hR2) hle3).1 arg2 (reach_add1_self arg2)
  have hle03 : LkHeapLeOn (HeapReach H (rcSupp R)) H H3 :=
    lkHeapLeOn_reach_trans hnd hR hle02
      (lkHeapLeOn_reach_weaken (fun p => by unfold rcAdd1; omega) hle3)
  refine wAdoptExprH hext hl h0
    (fun ec H4 m4 hle4 hm4 =>
      binNat_drop2_fail hl hext hFr hnd hR (lkHeapLeOn_reach_trans hnd hR hle03 hle4.to_on) hm4
        ((liveFootprint_mono_on (liveFootprint_reach hnd2 hR2)
          (LkHeapLeOn.trans hle3 hle4.to_on)).1 arg1 (reach_of_add1 (reach_add1_self arg1)))
        ((liveFootprint_mono_on (liveFootprint_reach hnd2 hR2)
          (LkHeapLeOn.trans hle3 hle4.to_on)).1 arg2 (reach_add1_self arg2)) hQ)
    (fun hr0 => ?_)
  obtain ⟨hm3, hdArith, _⟩ := h1 hr0
  have hdRes := hdArith hopDisj
  have hred := isDefEq_natBinOp_of_sound (U := lps.length) (Γ := Δ.toVCtx) (a := n1) (b := n2)
    hmE.closed hr.natOps hop
  have hRetOk : ∀ m6, (invH H3 (rcAdd1 (rcAdd1 (rcAdd1 R arg1) arg2) rRaw) A Δ lps k ⋆ F) m6 →
      cDec Γc cfg.rt arg2 (cDec Γc cfg.rt arg1 (fun m' => Q (true, true, rRaw, 0#32, ()) m')) m6 :=
    fun m6 hm6 => binNat_drop2_ret hl hext hFr hnd hR hle03 hm6 h1L3 h2L3 hdRes .lit
      (.trans hcongr (hmE.cast_defeq hwf hred hcongr.refl_r)) hQ
  cases cs
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hRetOk m3 hm3
  · simp only [↓reduceIte]
    refine wGetLitH hext hl hm3 hdRes fun lit hlit _ => ?_
    refine wGetLitNatH hext hl hm3 hlit fun rnat hrnat => ?_
    wcall hext (hl.natSizeInBytes_ok H3 (rcAdd1 (rcAdd1 (rcAdd1 R arg1) arg2) rRaw) A Δ lps k rnat
      (lkNatBinOpEval op n1 n2) F m3 _ hm3 hrnat fun nb => ?_)
    wcall hext (hl.checkNatSize_ok H3 (rcAdd1 (rcAdd1 (rcAdd1 R arg1) arg2) rRaw) A Δ lps k nb F
      m3 _ hm3 fun (okS, ()) m4 hm4 => ?_); dsimp only
    by_cases hok0 : okS = 0#32
    · rw [ite_eq_left hok0]
      obtain ⟨ec, Rec, hmec⟩ :=
        hl.inv_err H3 (rcAdd1 (rcAdd1 (rcAdd1 R arg1) arg2) rRaw) A Δ lps k F m4 hm4
      refine ⟨ec, Rec, hmec, ?_⟩
      have ⟨_, _, hnd3, _, _, hR3⟩ :=
        hl.inv_wf H3 (rcAdd1 (rcAdd1 (rcAdd1 R arg1) arg2) rRaw) A Δ lps k F m4 hm4
      wcall hext (hl.dec_ok H3 (rcAdd1 (rcAdd1 R arg1) arg2) A Δ lps k rRaw F m4 _ hFr hm4
        (liveExprIn_liveObjAtH hdRes) fun _ H4 m5 hle4 hm5 => ?_)
      exact binNat_drop2_fail hl hext hFr hnd hR
        (lkHeapLeOn_reach_trans hnd hR hle03
          (lkHeapLeOn_reach_weaken (fun p => by unfold rcAdd1; omega) hle4)) hm5
        ((liveFootprint_mono_on (liveFootprint_reach hnd3
          (fun p hp => hR3 p (rcSupp_sub_add1 _ rRaw p hp))) hle4).1 arg1
          (reach_of_add1 (reach_add1_self arg1)))
        ((liveFootprint_mono_on (liveFootprint_reach hnd3
          (fun p hp => hR3 p (rcSupp_sub_add1 _ rRaw p hp))) hle4).1 arg2
          (reach_add1_self arg2)) hQ
    · rw [ite_eq_right hok0]; exact hRetOk m4 hm4

/-- Field 3: `lean__tc_reduce_pow` (`leanTcReducePowSpec`, guarded by `fnm = Nat.pow`). -/
theorem reduce_pow_deep_wp {cfg invH Γext Γc}
    (hmE : TcEnvMetaPure cfg.env cfg.lkenv)
    (hr : WhnfRecCicRules cfg.env cfg.lkenv)
    (hl : WhnfRecLowerExtH cfg invH Γext)
    (hext : ExtSub Γext Γc)
    {H R A k Δ lps e fnm a1E a2E e' Aty F m Q}
    (hFr : LkExtFramed A F) (hm : (invH H R A Δ lps k ⋆ F) m)
    (hd : LiveExprIn H e (.app (.app (.const fnm []) a1E) a2E))
    (hre : HeapReach H (rcSupp R) e)
    (hfnm : fnm = lkStrName2 "Nat" "pow")
    (htr : TrExprS cfg.env cfg.lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e')
    (heT : cfg.env.HasType lps.length Δ.toVCtx e' Aty)
    (hWhnf : WhnfFnOkH cfg invH Γc k Δ lps)
    (hQ : OptDefEqQH cfg invH H R A k Δ lps e' Aty F Q) :
    leanTcReducePowSpec Γc (cfg.rt, cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  subst hfnm
  have ⟨_, _, hnd, _, _, hR⟩ := hl.inv_wf H R A Δ lps k F m hm
  dsimp only [leanTcReducePowSpec]
  refine binNat_args_prefix hmE hl hext hFr hm hd hre htr heT hWhnf hQ
    (cont := fun arg1 arg2 base exp =>
    cCall1 Γc "lk_tc_get_count_arg" t2 i64 (cfg.tc, exp, ()) (fun cnt m5 =>
      let doPow (m6 : Mem 64) : Prop :=
        mTcStPool cfg.tc (fun _ pool =>
          cCall1 Γc "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
            (cfg.rt, pool, 8#32, base, exp, ()) (fun rRaw =>
              mAdoptExpr Γc cfg.tc rRaw
                (fun ec => cDec Γc cfg.rt arg2 (cDec Γc cfg.rt arg1
                  (fun m' => Q (false, false, 0#64, ec, ()) m')))
                (fun res => cDec Γc cfg.rt arg2 (cDec Γc cfg.rt arg1
                  (fun m' => Q (true, true, res, 0#32, ()) m'))))) m6
      if cnt = 0xFFFFFFFFFFFFFFFF#64 then
        mRd32 (cfg.tc + 72#64) (fun ec => cDec Γc cfg.rt arg2
          (cDec Γc cfg.rt arg1 (fun m' => Q (false, false, 0#64, ec, ()) m'))) m5
      else if base ≠ 1#64 ∧ base ≠ 3#64 ∧ cnt ≠ 0#64 then
        cCall1 Γc "lk_nat_size_in_bytes" t1 i64 (base, ()) (fun bsz =>
          mRd64 (cfg.tc + 112#64) (fun maxSz m6 =>
            if (maxSz / cnt).ult bsz = true then
              mTcFail Γc cfg.tc 16#32 0#64 0#64 0#64 (fun ec =>
                cDec Γc cfg.rt arg2 (cDec Γc cfg.rt arg1
                  (fun m' => Q (false, false, 0#64, ec, ()) m'))) m6
            else doPow m6)) m5
      else doPow m5))
    fun arg1 arg2 base exp n1 n2 H2 m2 hle02 hm2 h1L h2L hdn1 hdn2 hcongr => ?_
  have hred := tc_reduce_nat_sound (U := lps.length) (Γ := Δ.toVCtx) hmE.closed
    (hr.natOps.nat_pow n1 n2) trivial
  have hdoPow : ∀ m6, (invH H2 (rcAdd1 (rcAdd1 R arg1) arg2) A Δ lps k ⋆ F) m6 →
      mTcStPool cfg.tc (fun _ pool =>
        cCall1 Γc "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
          (cfg.rt, pool, 8#32, base, exp, ()) (fun rRaw =>
            mAdoptExpr Γc cfg.tc rRaw
              (fun ec => cDec Γc cfg.rt arg2 (cDec Γc cfg.rt arg1
                (fun m' => Q (false, false, 0#64, ec, ()) m')))
              (fun res => cDec Γc cfg.rt arg2 (cDec Γc cfg.rt arg1
                (fun m' => Q (true, true, res, 0#32, ()) m'))))) m6 := fun m6 hm6 =>
    binNat_do_arith hmE hl hext hFr hnd hR hle02 hm6 hdn1 hdn2 (by simp) hcongr hred hQ
  wcall hext (hl.getCountArg_ok H2 (rcAdd1 (rcAdd1 R arg1) arg2) A Δ lps k exp n2 F m2 _ hm2 hdn2
    fun (cnt, ()) m5 hm5 => ?_); dsimp only
  by_cases hcnt : cnt = 0xFFFFFFFFFFFFFFFF#64
  · rw [ite_eq_left hcnt]
    obtain ⟨ec, Rec, hmec⟩ := hl.inv_err H2 (rcAdd1 (rcAdd1 R arg1) arg2) A Δ lps k F m5 hm5
    exact ⟨ec, Rec, hmec, binNat_drop2_fail hl hext hFr hnd hR hle02 hm5 h1L h2L hQ⟩
  · rw [ite_eq_right hcnt]
    by_cases hbig : base ≠ 1#64 ∧ base ≠ 3#64 ∧ cnt ≠ 0#64
    · rw [ite_eq_left hbig]
      wcall hext (hl.natSizeInBytes_ok H2 (rcAdd1 (rcAdd1 R arg1) arg2) A Δ lps k base n1 F m5 _
        hm5 hdn1 fun bsz => ?_)
      obtain ⟨maxSz, Rm, hmM⟩ := hl.inv_nat_max H2 (rcAdd1 (rcAdd1 R arg1) arg2) A Δ lps k F m5 hm5
      refine ⟨maxSz, Rm, hmM, ?_⟩; dsimp only
      by_cases hov : (maxSz / cnt).ult bsz = true
      · rw [ite_eq_left hov]
        have ⟨_, _, hnd2, _, _, hR2⟩ :=
          hl.inv_wf H2 (rcAdd1 (rcAdd1 R arg1) arg2) A Δ lps k F m5 hm5
        refine wFailH hext hl hm5 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H3 m7 hle3 hm7 =>
          binNat_drop2_fail hl hext hFr hnd hR (lkHeapLeOn_reach_trans hnd hR hle02 hle3.to_on) hm7
            ((liveFootprint_mono_on (liveFootprint_reach hnd2 hR2) hle3.to_on).1 arg1
              (reach_of_add1 (reach_add1_self arg1)))
            ((liveFootprint_mono_on (liveFootprint_reach hnd2 hR2) hle3.to_on).1 arg2
              (reach_add1_self arg2)) hQ
      · rw [ite_eq_right hov]; exact hdoPow m5 hm5
    · rw [ite_eq_right hbig]; exact hdoPow m5 hm5

/-- Field 4: `lean__tc_reduce_shiftLeft` (`leanTcReduceShiftLeftSpec`, guarded by
`fnm = Nat.shiftLeft`). -/
theorem reduce_shiftLeft_deep_wp {cfg invH Γext Γc}
    (hmE : TcEnvMetaPure cfg.env cfg.lkenv)
    (hr : WhnfRecCicRules cfg.env cfg.lkenv)
    (hl : WhnfRecLowerExtH cfg invH Γext)
    (hext : ExtSub Γext Γc)
    {H R A k Δ lps e fnm a1E a2E e' Aty F m Q}
    (hFr : LkExtFramed A F) (hm : (invH H R A Δ lps k ⋆ F) m)
    (hd : LiveExprIn H e (.app (.app (.const fnm []) a1E) a2E))
    (hre : HeapReach H (rcSupp R) e)
    (hfnm : fnm = lkStrName2 "Nat" "shiftLeft")
    (htr : TrExprS cfg.env cfg.lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e')
    (heT : cfg.env.HasType lps.length Δ.toVCtx e' Aty)
    (hWhnf : WhnfFnOkH cfg invH Γc k Δ lps)
    (hQ : OptDefEqQH cfg invH H R A k Δ lps e' Aty F Q) :
    leanTcReduceShiftLeftSpec Γc (cfg.rt, cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  subst hfnm
  have ⟨_, _, hnd, _, _, hR⟩ := hl.inv_wf H R A Δ lps k F m hm
  dsimp only [leanTcReduceShiftLeftSpec]
  refine binNat_args_prefix hmE hl hext hFr hm hd hre htr heT hWhnf hQ
    (cont := fun arg1 arg2 v sh m4 =>
    let doShl (m5 : Mem 64) : Prop :=
      mTcStPool cfg.tc (fun _ pool =>
        cCall1 Γc "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
          (cfg.rt, pool, 14#32, v, sh, ()) (fun rRaw =>
            mAdoptExpr Γc cfg.tc rRaw
              (fun ec => cDec Γc cfg.rt arg2 (cDec Γc cfg.rt arg1
                (fun m' => Q (false, false, 0#64, ec, ()) m')))
              (fun res => cDec Γc cfg.rt arg2 (cDec Γc cfg.rt arg1
                (fun m' => Q (true, true, res, 0#32, ()) m'))))) m5
    if v ≠ 1#64 then
      cCall1 Γc "lk_tc_get_count_arg" t2 i64 (cfg.tc, sh, ()) (fun cnt m5 =>
        if cnt = 0xFFFFFFFFFFFFFFFF#64 then
          mRd32 (cfg.tc + 72#64) (fun ec => cDec Γc cfg.rt arg2
            (cDec Γc cfg.rt arg1 (fun m' => Q (false, false, 0#64, ec, ()) m'))) m5
        else cCall1 Γc "lk_nat_size_in_bytes" t1 i64 (v, ()) (fun bsz =>
          mRd64 (cfg.tc + 112#64) (fun maxSz m6 =>
            if maxSz.ult bsz = true ∨ (maxSz - bsz).ult ((cnt >>> 3#64) + 1#64) = true then
              mTcFail Γc cfg.tc 16#32 0#64 0#64 0#64 (fun ec =>
                cDec Γc cfg.rt arg2 (cDec Γc cfg.rt arg1
                  (fun m' => Q (false, false, 0#64, ec, ()) m'))) m6
            else doShl m6)) m5) m4
    else doShl m4)
    fun arg1 arg2 v sh n1 n2 H2 m2 hle02 hm2 h1L h2L hdn1 hdn2 hcongr => ?_
  have hred := tc_reduce_nat_sound (U := lps.length) (Γ := Δ.toVCtx) hmE.closed
    (hr.natOps.nat_shiftLeft n1 n2) trivial
  have hdoShl : ∀ m5, (invH H2 (rcAdd1 (rcAdd1 R arg1) arg2) A Δ lps k ⋆ F) m5 →
      mTcStPool cfg.tc (fun _ pool =>
        cCall1 Γc "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
          (cfg.rt, pool, 14#32, v, sh, ()) (fun rRaw =>
            mAdoptExpr Γc cfg.tc rRaw
              (fun ec => cDec Γc cfg.rt arg2 (cDec Γc cfg.rt arg1
                (fun m' => Q (false, false, 0#64, ec, ()) m')))
              (fun res => cDec Γc cfg.rt arg2 (cDec Γc cfg.rt arg1
                (fun m' => Q (true, true, res, 0#32, ()) m'))))) m5 := fun m5 hm5 =>
    binNat_do_arith hmE hl hext hFr hnd hR hle02 hm5 hdn1 hdn2 (by simp) hcongr hred hQ
  by_cases hv1 : v ≠ 1#64
  · rw [ite_eq_left hv1]
    wcall hext (hl.getCountArg_ok H2 (rcAdd1 (rcAdd1 R arg1) arg2) A Δ lps k sh n2 F m2 _ hm2 hdn2
      fun (cnt, ()) m5 hm5 => ?_); dsimp only
    by_cases hcnt : cnt = 0xFFFFFFFFFFFFFFFF#64
    · rw [ite_eq_left hcnt]
      obtain ⟨ec, Rec, hmec⟩ := hl.inv_err H2 (rcAdd1 (rcAdd1 R arg1) arg2) A Δ lps k F m5 hm5
      exact ⟨ec, Rec, hmec, binNat_drop2_fail hl hext hFr hnd hR hle02 hm5 h1L h2L hQ⟩
    · rw [ite_eq_right hcnt]
      wcall hext (hl.natSizeInBytes_ok H2 (rcAdd1 (rcAdd1 R arg1) arg2) A Δ lps k v n1 F m5 _
        hm5 hdn1 fun bsz => ?_)
      obtain ⟨maxSz, Rm, hmM⟩ := hl.inv_nat_max H2 (rcAdd1 (rcAdd1 R arg1) arg2) A Δ lps k F m5 hm5
      refine ⟨maxSz, Rm, hmM, ?_⟩; dsimp only
      by_cases hov : maxSz.ult bsz = true ∨ (maxSz - bsz).ult ((cnt >>> 3#64) + 1#64) = true
      · rw [ite_eq_left hov]
        have ⟨_, _, hnd2, _, _, hR2⟩ :=
          hl.inv_wf H2 (rcAdd1 (rcAdd1 R arg1) arg2) A Δ lps k F m5 hm5
        refine wFailH hext hl hm5 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H3 m7 hle3 hm7 =>
          binNat_drop2_fail hl hext hFr hnd hR (lkHeapLeOn_reach_trans hnd hR hle02 hle3.to_on) hm7
            ((liveFootprint_mono_on (liveFootprint_reach hnd2 hR2) hle3.to_on).1 arg1
              (reach_of_add1 (reach_add1_self arg1)))
            ((liveFootprint_mono_on (liveFootprint_reach hnd2 hR2) hle3.to_on).1 arg2
              (reach_add1_self arg2)) hQ
      · rw [ite_eq_right hov]; exact hdoShl m5 hm5
  · rw [ite_eq_right hv1]; exact hdoShl m2 hm2

/-- Field 5: `lean__tc_reduce_bin_nat_pred` (`leanTcReduceBinNatPredSpec`, guarded by
`LkNatPredMatch fnm op`). -/
theorem reduce_bin_nat_pred_deep_wp {cfg invH Γext Γc}
    (hmE : TcEnvMetaPure cfg.env cfg.lkenv)
    (hr : WhnfRecCicRules cfg.env cfg.lkenv)
    (hl : WhnfRecLowerExtH cfg invH Γext)
    (hext : ExtSub Γext Γc)
    {H R A k Δ lps op e fnm a1E a2E e' Aty F m Q}
    (hFr : LkExtFramed A F) (hm : (invH H R A Δ lps k ⋆ F) m)
    (hd : LiveExprIn H e (.app (.app (.const fnm []) a1E) a2E))
    (hre : HeapReach H (rcSupp R) e)
    (hop : LkNatPredMatch fnm op)
    (htr : TrExprS cfg.env cfg.lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e')
    (heT : cfg.env.HasType lps.length Δ.toVCtx e' Aty)
    (hWhnf : WhnfFnOkH cfg invH Γc k Δ lps)
    (hQ : OptDefEqQH cfg invH H R A k Δ lps e' Aty F Q) :
    leanTcReduceBinNatPredSpec Γc (cfg.rt, cfg.tc, op, e, ()) m Q (fun _ _ _ _ => False) := by
  have ⟨hwf, _, hnd, _, _, hR⟩ := hl.inv_wf H R A Δ lps k F m hm
  have hopDisj : op = 9#32 ∨ op = 10#32 := by rcases hop with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  dsimp only [leanTcReduceBinNatPredSpec]
  refine binNat_args_prefix hmE hl hext hFr hm hd hre htr heT hWhnf hQ
    (cont := fun arg1 arg2 v1 v2 =>
    mTcStPool cfg.tc (fun _ pool =>
      cCall1 Γc "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
        (cfg.rt, pool, op, v1, v2, ()) (fun rRaw =>
          mAdoptExpr Γc cfg.tc rRaw
            (fun ec => cDec Γc cfg.rt arg2 (cDec Γc cfg.rt arg1
              (fun m' => Q (false, false, 0#64, ec, ()) m')))
            (fun res => cDec Γc cfg.rt arg2 (cDec Γc cfg.rt arg1
              (fun m' => Q (true, true, res, 0#32, ()) m'))))))
    fun arg1 arg2 v1 v2 n1 n2 H2 m2 hle02 hm2 _ _ hdn1 hdn2 hcongr => ?_
  have ⟨_, _, hnd2, _, _, hR2⟩ := hl.inv_wf H2 (rcAdd1 (rcAdd1 R arg1) arg2) A Δ lps k F m2 hm2
  obtain ⟨R1, _, R3, _, h1, _, h3, _⟩ :=
    hl.inv_ptrs H2 (rcAdd1 (rcAdd1 R arg1) arg2) A Δ lps k F m2 hm2
  refine ⟨cfg.st, R1, h1, cfg.pool, R3, h3, ?_⟩
  wcall hext (hl.reduceNatBinop_ok H2 (rcAdd1 (rcAdd1 R arg1) arg2) A Δ lps k op v1 v2 n1 n2 F m2 _
    hm2 hdn1 hdn2 fun rRaw H3 m3 hle3 h0 h1 => ?_)
  have h1L3 : LkLiveObjAtH H3 arg1 :=
    (liveFootprint_mono_on (liveFootprint_reach hnd2 hR2) hle3).1 arg1
      (reach_of_add1 (reach_add1_self arg1))
  have h2L3 : LkLiveObjAtH H3 arg2 :=
    (liveFootprint_mono_on (liveFootprint_reach hnd2 hR2) hle3).1 arg2 (reach_add1_self arg2)
  have hle03 : LkHeapLeOn (HeapReach H (rcSupp R)) H H3 :=
    lkHeapLeOn_reach_trans hnd hR hle02
      (lkHeapLeOn_reach_weaken (fun p => by unfold rcAdd1; omega) hle3)
  refine wAdoptExprH hext hl h0
    (fun ec H4 m4 hle4 hm4 =>
      binNat_drop2_fail hl hext hFr hnd hR (lkHeapLeOn_reach_trans hnd hR hle03 hle4.to_on) hm4
        ((liveFootprint_mono_on (liveFootprint_reach hnd2 hR2)
          (LkHeapLeOn.trans hle3 hle4.to_on)).1 arg1 (reach_of_add1 (reach_add1_self arg1)))
        ((liveFootprint_mono_on (liveFootprint_reach hnd2 hR2)
          (LkHeapLeOn.trans hle3 hle4.to_on)).1 arg2 (reach_add1_self arg2)) hQ)
    (fun hr0 => ?_)
  obtain ⟨hm3, _, hdPred⟩ := h1 hr0
  have hred := isDefEq_natPred_of_sound (U := lps.length) (Γ := Δ.toVCtx) (a := n1) (b := n2)
    hmE.closed hr.natOps hop
  have htrBool : TrExprS cfg.env cfg.lkenv lps Δ
      (.const (if lkNatPredEval op n1 n2 then lkStrName2 "Bool" "true"
        else lkStrName2 "Bool" "false") [])
      (vBoolCtor (lkNatPredEval op n1 n2)) := by
    cases lkNatPredEval op n1 n2 <;> exact .const rfl
  exact binNat_drop2_ret hl hext hFr hnd hR hle03 hm3 h1L3 h2L3 (hdPred hopDisj) htrBool
    (.trans hcongr (hmE.cast_defeq hwf hred hcongr.refl_r)) hQ

/-! ## 3. Field 6: `reduce_nat_deep_wp` (`leanTcReduceNatSpec`, ZERO Extra Preconditions!) -/

/-- Field 6: `lean__tc_reduce_nat` (`leanTcReduceNatSpec`), stepping through unary `Nat.succ` +
`ScopedNatDepth` and dispatching all `4` binary `Nat.*` helpers with discharged operator guards! -/
theorem reduce_nat_deep_wp {cfg invH Γext Γc}
    (hmE : TcEnvMetaPure cfg.env cfg.lkenv)
    (hr : WhnfRecCicRules cfg.env cfg.lkenv)
    (hl : WhnfRecLowerExtH cfg invH Γext)
    (hext : ExtSub Γext Γc)
    {H R A k Δ lps e e' Aty F m Q}
    (hFr : LkExtFramed A F) (hm : (invH H R A Δ lps k ⋆ F) m)
    (hd : denVOfH cfg.env cfg.lkenv lps H Δ e e') (hre : HeapReach H (rcSupp R) e)
    (heT : cfg.env.HasType lps.length Δ.toVCtx e' Aty)
    (hWhnf : WhnfFnOkH cfg invH Γc k Δ lps)
    (hBinNat : ∀ {H0 R0 A0 op x cs fnm a1E a2E x' T F0 m' Q'}, LkExtFramed A0 F0 →
      (invH H0 R0 A0 Δ lps k ⋆ F0) m' → LiveExprIn H0 x (.app (.app (.const fnm []) a1E) a2E) →
      HeapReach H0 (rcSupp R0) x → LkNatBinOpMatch fnm op →
      TrExprS cfg.env cfg.lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      cfg.env.HasType lps.length Δ.toVCtx x' T →
      OptDefEqQH cfg invH H0 R0 A0 k Δ lps x' T F0 Q' →
      Γc "lean__tc_reduce_bin_nat_op" tBinNat tExpOE (cfg.rt, cfg.tc, op, x, cs, ()) m' Q'
        (fun _ _ _ _ => False))
    (hPow : ∀ {H0 R0 A0 x fnm a1E a2E x' T F0 m' Q'}, LkExtFramed A0 F0 →
      (invH H0 R0 A0 Δ lps k ⋆ F0) m' → LiveExprIn H0 x (.app (.app (.const fnm []) a1E) a2E) →
      HeapReach H0 (rcSupp R0) x → fnm = lkStrName2 "Nat" "pow" →
      TrExprS cfg.env cfg.lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      cfg.env.HasType lps.length Δ.toVCtx x' T →
      OptDefEqQH cfg invH H0 R0 A0 k Δ lps x' T F0 Q' →
      Γc "lean__tc_reduce_pow" t3 tExpOE (cfg.rt, cfg.tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hShl : ∀ {H0 R0 A0 x fnm a1E a2E x' T F0 m' Q'}, LkExtFramed A0 F0 →
      (invH H0 R0 A0 Δ lps k ⋆ F0) m' → LiveExprIn H0 x (.app (.app (.const fnm []) a1E) a2E) →
      HeapReach H0 (rcSupp R0) x → fnm = lkStrName2 "Nat" "shiftLeft" →
      TrExprS cfg.env cfg.lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      cfg.env.HasType lps.length Δ.toVCtx x' T →
      OptDefEqQH cfg invH H0 R0 A0 k Δ lps x' T F0 Q' →
      Γc "lean__tc_reduce_shiftLeft" t3 tExpOE (cfg.rt, cfg.tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hPred : ∀ {H0 R0 A0 op x fnm a1E a2E x' T F0 m' Q'}, LkExtFramed A0 F0 →
      (invH H0 R0 A0 Δ lps k ⋆ F0) m' → LiveExprIn H0 x (.app (.app (.const fnm []) a1E) a2E) →
      HeapReach H0 (rcSupp R0) x → LkNatPredMatch fnm op →
      TrExprS cfg.env cfg.lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      cfg.env.HasType lps.length Δ.toVCtx x' T →
      OptDefEqQH cfg invH H0 R0 A0 k Δ lps x' T F0 Q' →
      Γc "lean__tc_reduce_bin_nat_pred" tBinPred tExpOE (cfg.rt, cfg.tc, op, x, ()) m' Q'
        (fun _ _ _ _ => False))
    (hQ : OptDefEqQH cfg invH H R A k Δ lps e' Aty F Q) :
    leanTcReduceNatSpec Γc (cfg.rt, cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have ⟨hwf, _, hnd, _, _, hR⟩ := hl.inv_wf H R A Δ lps k F m hm
  obtain ⟨eE, hdE, htrE⟩ := hd
  dsimp only [leanTcReduceNatSpec]
  wcall hext (hl.getAppNumArgs_ok H R A Δ lps k e eE F m _ hm hdE fun nargs hnargs => ?_)
  dsimp only
  rcases hnargs with ⟨hdE0, argEs, hsp, hlen, _⟩
  by_cases hn1 : nargs = 1#64
  · rw [ite_eq_left hn1]
    have h1 : argEs.length = 1 := by rw [hlen, hn1]; rfl
    rcases argEs with _ | ⟨aE, _ | _⟩ <;> try cases h1
    dsimp only [lkMkAppSpine, List.foldl] at hsp; subst hsp
    refine wGetAppFnH hext hl hm hdE fun f hdF _ => ?_
    refine wTagExprH hext hl hm hdF fun ft h4 _ _ => ?_
    by_cases hft : ft ≠ 4#32
    · rw [ite_eq_left hft]
      exact hQ true false 0#64 0#32 H m (LkHeapLeOn.refl _ H) (fun _ => hm) fun _ hc => by cases hc
    · rw [ite_eq_right hft]
      obtain ⟨fnm, us, rfl⟩ := h4 (Decidable.of_not_not hft)
      refine wGetConstLvlsH hext hl hm hdF fun lvls _ _ hlv => ?_
      by_cases hlv0 : (lvls &&& 1#64) = 0#64
      · rw [ite_eq_left hlv0]
        exact hQ true false 0#64 0#32 H m (LkHeapLeOn.refl _ H) (fun _ => hm)
          fun _ hc => by cases hc
      · rw [ite_eq_right hlv0]
        have husNil : us = [] := hlv hlv0; subst husNil
        refine wGetConstNmH hext hl hm hdF fun fnmP hfn _ => ?_
        wcall hext (hl.nameIsNatOp_ok H R A Δ lps k fnmP fnm F m _ hm hfn
          fun op h1op _ _ _ _ => ?_); dsimp only
        by_cases hop1 : op ≠ 1#32
        · rw [ite_eq_left hop1]
          exact hQ true false 0#64 0#32 H m (LkHeapLeOn.refl _ H) (fun _ => hm)
            fun _ hc => by cases hc
        · rw [ite_eq_right hop1]
          have hsuccNm : fnm = lkStrName2 "Nat" "succ" := h1op (Decidable.of_not_not hop1)
          subst hsuccNm
          refine wNatDepthEnterH hext hl hm
            (fun H1 m1 hle1 hm1 => wErrCodeH hext hl hm1 fun ec H2 m2 hle2 hm2 =>
              hQ false false 0#64 ec H2 m2 (LkHeapLe.trans hle1 hle2).to_on (fun _ => hm2)
                fun hc => by cases hc)
            (fun m7 hm7 => ?_)
          dsimp only [leanTcReduceNatSuccBody]
          have hqExitFail : ∀ ok ec H1 m', LkHeapLeOn (HeapReach H (rcSupp R)) H H1 →
              (invH H1 R A Δ lps k ⋆ F) m' →
              scopedNatDepthExit cfg.tc (fun m'' => Q (ok, false, 0#64, ec, ()) m'') m' :=
            fun ok ec H1 m' hle1 hm' => wNatDepthExitH hl hm' fun m'' hm'' =>
              hQ ok false 0#64 ec H1 m'' hle1 (fun _ => hm'') fun _ hc => by cases hc
          cases htrE with
          | app htrS htrA =>
            cases htrS with
            | const hls =>
              cases hls
              obtain ⟨B, C, hsuccT, haT, hA⟩ := hmE.app_inv hwf heT
              refine wGetAppArgH hext hl hm7 hdE fun a hdA hra => ?_
              refine cCall_intro (hWhnf hFr hm7 hdA (reach_trans_sub hre hra) htrA haT
                fun okA arg errA H1 m9 hle1 hfailA hokA => ?_); dsimp only
              cases okA
              · simp only [↓reduceIte]; exact hqExitFail false errA H1 m9 hle1 (hfailA rfl)
              · simp only [Bool.true_eq_false, ↓reduceIte]
                obtain ⟨hm9, a', ⟨aE', hdA', htrA'⟩, hdeqA⟩ := hokA rfl
                have ⟨_, _, hnd1, _, _, hR1⟩ := hl.inv_wf H1 (rcAdd1 R arg) A Δ lps k F m9 hm9
                wcall hext (hl.exprToNatVal_ok H1 (rcAdd1 R arg) A Δ lps k arg aE' F m9 _ hm9 hdA'
                  fun v0 hv0 => ?_)
                dsimp only; by_cases hv00 : v0 = 0#64
                · rw [ite_eq_left hv00]
                  wcall hext (hl.dec_ok H1 R A Δ lps k arg F m9 _ hFr hm9
                    (liveExprIn_liveObjAtH hdA') fun _ H2 m11 hle2 hm11 =>
                    hqExitFail true 0#32 H2 m11 (lkHeapLeOn_reach_trans hnd hR hle1 hle2) hm11)
                · rw [ite_eq_right hv00]
                  obtain ⟨n, hdn, _, haEq⟩ := hv0 hv00
                  have haLit : a' = trNatLit n := haEq a' htrA'
                  obtain ⟨R1, _, R3, _, h1, _, h3, _⟩ :=
                    hl.inv_ptrs H1 (rcAdd1 R arg) A Δ lps k F m9 hm9
                  refine ⟨cfg.st, R1, h1, cfg.pool, R3, h3, ?_⟩
                  wcall hext (hl.natSucc_ok H1 (rcAdd1 R arg) A Δ lps k v0 n F m9 _ hm9 hdn
                    fun v1Raw H2 m11 hle2 hv0' hv1' => ?_)
                  have hargL2 : LkLiveObjAtH H2 arg :=
                    (liveFootprint_mono_on (liveFootprint_reach hnd1 hR1) hle2).1 arg
                      (reach_add1_self arg)
                  have hle02 : LkHeapLeOn (HeapReach H (rcSupp R)) H H2 :=
                    lkHeapLeOn_reach_trans hnd hR hle1
                      (lkHeapLeOn_reach_weaken (rc_le_add1 R arg) hle2)
                  refine wAdoptExprH hext hl hv0'
                    (fun ec H3 m12 hle3 hm12 => by
                      have hargL3 : LkLiveObjAtH H3 arg :=
                        (liveFootprint_mono_on (liveFootprint_reach hnd1 hR1)
                          (LkHeapLeOn.trans hle2 hle3.to_on)).1 arg (reach_add1_self arg)
                      wcall hext (hl.dec_ok H3 R A Δ lps k arg F m12 _ hFr hm12 hargL3
                        fun _ H4 m13 hle4 hm13 =>
                          hqExitFail false ec H4 m13 (lkHeapLeOn_reach_trans hnd hR
                            (lkHeapLeOn_reach_trans hnd hR hle02 hle3.to_on) hle4) hm13))
                    (fun hv10 => ?_)
                  obtain ⟨hm11, hdn1⟩ := hv1' hv10
                  wcall hext (hl.natSizeInBytes_ok H2 (rcAdd1 (rcAdd1 R arg) v1Raw) A Δ lps k
                    v1Raw (n + 1) F m11 _ hm11 hdn1 fun nb => ?_)
                  wcall hext (hl.checkNatSize_ok H2 (rcAdd1 (rcAdd1 R arg) v1Raw) A Δ lps k nb F
                    m11 _ hm11 fun (okS, ()) m13 hm13 => ?_); dsimp only
                  have ⟨_, _, hnd2, _, _, hR2⟩ :=
                    hl.inv_wf H2 (rcAdd1 (rcAdd1 R arg) v1Raw) A Δ lps k F m13 hm13
                  by_cases hokS : okS = 0#32
                  · rw [ite_eq_left hokS]
                    obtain ⟨ec, Rec, hmec⟩ :=
                      hl.inv_err H2 (rcAdd1 (rcAdd1 R arg) v1Raw) A Δ lps k F m13 hm13
                    refine ⟨ec, Rec, hmec, ?_⟩
                    wcall hext (hl.dec_ok H2 (rcAdd1 R arg) A Δ lps k v1Raw F m13 _ hFr hm13
                      (liveNatIn_liveObjAtH hdn1) fun _ H3 m14 hle3 hm14 => ?_)
                    have hargL3 : LkLiveObjAtH H3 arg :=
                      (liveFootprint_mono_on (liveFootprint_reach hnd2
                        (fun p hp => hR2 p (rcSupp_sub_add1 _ v1Raw p hp))) hle3).1 arg
                        (reach_add1_self arg)
                    wcall hext (hl.dec_ok H3 R A Δ lps k arg F m14 _ hFr hm14 hargL3
                      fun _ H4 m15 hle4 hm15 =>
                        hqExitFail false ec H4 m15
                          (lkHeapLeOn_reach_trans hnd hR hle02 (lkHeapLeOn_reach_trans hnd2
                            (fun p hp => hR2 p (rcSupp_sub_add1 _ v1Raw p
                              (rcSupp_sub_add1 R arg p hp)))
                            (lkHeapLeOn_reach_weaken (rc_le_add1 R arg) hle3) hle4)) hm15)
                  · rw [ite_eq_right hokS]
                    wcall hext (hl.litMkNat_ok H2 (rcAdd1 R arg) A Δ lps k v1Raw (n + 1) F m13 _
                      hFr hm13 hdn1 fun litRaw H3 m14 hle3 hlit0 hlit1 => ?_)
                    have hargL3 : LkLiveObjAtH H3 arg :=
                      (liveFootprint_mono_on (liveFootprint_reach hnd2
                        (fun p hp => hR2 p (rcSupp_sub_add1 _ v1Raw p hp))) hle3).1 arg
                        (reach_add1_self arg)
                    have hle03 : LkHeapLeOn (HeapReach H (rcSupp R)) H H3 :=
                      lkHeapLeOn_reach_trans hnd hR hle02
                        (lkHeapLeOn_reach_weaken (rc_le_add1 R arg) hle3)
                    refine wAdoptExprH hext hl hlit0
                      (fun ec H4 m15 hle4 hm15 => by
                        wcall hext (hl.dec_one_ok H4 (rcAdd1 R arg) A Δ lps k F m15 _ hm15
                          fun _ m16 hm16 => ?_)
                        have hargL4 : LkLiveObjAtH H4 arg :=
                          (liveFootprint_mono_on (liveFootprint_reach hnd2
                            (fun p hp => hR2 p (rcSupp_sub_add1 _ v1Raw p hp)))
                            (LkHeapLeOn.trans hle3 hle4.to_on)).1 arg (reach_add1_self arg)
                        wcall hext (hl.dec_ok H4 R A Δ lps k arg F m16 _ hFr hm16 hargL4
                          fun _ H5 m17 hle5 hm17 =>
                            hqExitFail false ec H5 m17
                              (lkHeapLeOn_reach_trans hnd hR
                                (lkHeapLeOn_reach_trans hnd hR hle03 hle4.to_on) hle5) hm17))
                      (fun hlitNe => ?_)
                    obtain ⟨hm14, hlitIn⟩ := hlit1 hlitNe
                    have ⟨_, _, hnd3, _, _, hR3⟩ :=
                      hl.inv_wf H3 (rcAdd1 (rcAdd1 R arg) litRaw) A Δ lps k F m14 hm14
                    wcall hext (hl.exprMkLit_ok H3 (rcAdd1 R arg) A Δ lps k litRaw (.natVal (n + 1))
                      F m14 _ hFr hm14 hlitIn fun reRaw H4 m15 hle4 hre0 hre1 => ?_)
                    have hargL4 : LkLiveObjAtH H4 arg :=
                      (liveFootprint_mono_on (liveFootprint_reach hnd3
                        (fun p hp => hR3 p (rcSupp_sub_add1 _ litRaw p hp))) hle4).1 arg
                        (reach_add1_self arg)
                    have hle04 : LkHeapLeOn (HeapReach H (rcSupp R)) H H4 :=
                      lkHeapLeOn_reach_trans hnd hR hle03
                        (lkHeapLeOn_reach_weaken (rc_le_add1 R arg) hle4)
                    refine wAdoptExprH hext hl hre0
                      (fun ec H5 m16 hle5 hm16 => by
                        wcall hext (hl.dec_one_ok H5 (rcAdd1 R arg) A Δ lps k F m16 _ hm16
                          fun _ m17 hm17 => ?_)
                        wcall hext (hl.dec_one_ok H5 (rcAdd1 R arg) A Δ lps k F m17 _ hm17
                          fun _ m18 hm18 => ?_)
                        have hargL5 : LkLiveObjAtH H5 arg :=
                          (liveFootprint_mono_on (liveFootprint_reach hnd3
                            (fun p hp => hR3 p (rcSupp_sub_add1 _ litRaw p hp)))
                            (LkHeapLeOn.trans hle4 hle5.to_on)).1 arg (reach_add1_self arg)
                        wcall hext (hl.dec_ok H5 R A Δ lps k arg F m18 _ hFr hm18 hargL5
                          fun _ H6 m19 hle6 hm19 =>
                            hqExitFail false ec H6 m19
                              (lkHeapLeOn_reach_trans hnd hR
                                (lkHeapLeOn_reach_trans hnd hR hle04 hle5.to_on) hle6) hm19))
                      (fun hreNe => ?_)
                    obtain ⟨hm15, hdRe⟩ := hre1 hreNe
                    wcall hext (hl.dec_one_ok H4 (rcAdd1 (rcAdd1 R arg) reRaw) A Δ lps k F m15 _
                      hm15 fun _ m16 hm16 => ?_)
                    wcall hext (hl.dec_one_ok H4 (rcAdd1 (rcAdd1 R arg) reRaw) A Δ lps k F m16 _
                      hm16 fun _ m17 hm17 => ?_)
                    rw [rcAdd1_comm R arg reRaw] at hm17
                    wcall hext (hl.dec_ok H4 (rcAdd1 R reRaw) A Δ lps k arg F m17 _ hFr hm17 hargL4
                      fun _ H5 m18 hle5 hm18 => ?_)
                    refine wNatDepthExitH hl hm18 fun m19 hm19 => ?_
                    refine hQ true true reRaw 0#32 H5 m19
                      (lkHeapLeOn_reach_trans hnd hR hle04
                        (lkHeapLeOn_reach_weaken (rc_le_add1 R reRaw) hle5))
                      (fun hc => by cases hc <;> cases ‹_›) fun _ _ => ⟨hm19, ?_⟩
                    have hcongr : cfg.env.IsDefEq lps.length Δ.toVCtx
                        (.app (.const vNameNatSucc []) _)
                        (.app (.const vNameNatSucc []) (trNatLit n)) Aty :=
                      let ⟨_, hEqA⟩ := hA
                      .defeq hEqA (.appDF hsuccT (haLit ▸ hdeqA))
                    have hred := tc_reduce_nat_sound (U := lps.length) (Γ := Δ.toVCtx) hmE.closed
                      (hr.natOps.nat_succ n) trivial
                    exact ⟨trNatLit (n + 1), ⟨.lit (.natVal (n + 1)),
                      liveExpr_step hle5 (reach_add1_self reRaw) hdRe, .lit⟩,
                      .trans hcongr (hmE.cast_defeq hwf hred hcongr.refl_r)⟩
  · rw [ite_eq_right hn1]
    by_cases hn2 : nargs = 2#64
    · rw [ite_eq_left hn2]
      have h2 : argEs.length = 2 := by rw [hlen, hn2]; rfl
      rcases argEs with _ | ⟨a1E, _ | ⟨a2E, _ | _⟩⟩ <;> try cases h2
      dsimp only [lkMkAppSpine, List.foldl] at hsp; subst hsp
      refine wGetAppFnH hext hl hm hdE fun ef hdEf _ => ?_
      refine wGetAppFnH hext hl hm hdEf fun f hdF _ => ?_
      refine wTagExprH hext hl hm hdF fun ft h4 _ _ => ?_
      by_cases hft : ft ≠ 4#32
      · rw [ite_eq_left hft]
        exact hQ true false 0#64 0#32 H m (LkHeapLeOn.refl _ H) (fun _ => hm)
          fun _ hc => by cases hc
      · rw [ite_eq_right hft]
        obtain ⟨fnm, us, rfl⟩ := h4 (Decidable.of_not_not hft)
        refine wGetConstLvlsH hext hl hm hdF fun lvls _ _ hlv => ?_
        by_cases hlv0 : (lvls &&& 1#64) = 0#64
        · rw [ite_eq_left hlv0]
          exact hQ true false 0#64 0#32 H m (LkHeapLeOn.refl _ H) (fun _ => hm)
            fun _ hc => by cases hc
        · rw [ite_eq_right hlv0]
          have husNil : us = [] := hlv hlv0; subst husNil
          refine wGetConstNmH hext hl hm hdF fun fnmP hfn _ => ?_
          wcall hext (hl.nameIsNatOp_ok H R A Δ lps k fnmP fnm F m _ hm hfn
            fun op _ hbin hpow hprd hshl => ?_); dsimp only
          by_cases hop01 : op = 0#32 ∨ op = 1#32
          · rw [ite_eq_left hop01]
            exact hQ true false 0#64 0#32 H m (LkHeapLeOn.refl _ H) (fun _ => hm)
              fun _ hc => by cases hc
          · rw [ite_eq_right hop01]
            refine wNatDepthEnterH hext hl hm
              (fun H1 m1 hle1 hm1 => wErrCodeH hext hl hm1 fun ec H2 m2 hle2 hm2 =>
                hQ false false 0#64 ec H2 m2 (LkHeapLe.trans hle1 hle2).to_on (fun _ => hm2)
                  fun hc => by cases hc)
              (fun m8 hm8 => ?_)
            dsimp only [leanTcReduceNatBinBody]
            have hqExit : OptDefEqQH cfg invH H R A k Δ lps e' Aty F
                (fun res m' => scopedNatDepthExit cfg.tc (fun m'' => Q res m'') m') :=
              fun ok hv r err H' m' hle' hfail hok => by
                by_cases hres : ok = true ∧ hv = true
                · obtain ⟨rfl, rfl⟩ := hres
                  obtain ⟨hm', hden⟩ := hok rfl rfl
                  exact wNatDepthExitH hl hm' fun m'' hm'' =>
                    hQ true true r err H' m'' hle' (fun hc => by cases hc <;> cases ‹_›)
                      fun _ _ => ⟨hm'', hden⟩
                · have hne : ok = false ∨ hv = false := by
                    cases ok
                    · exact Or.inl rfl
                    · cases hv
                      · exact Or.inr rfl
                      · exact False.elim (hres ⟨rfl, rfl⟩)
                  exact wNatDepthExitH hl (hfail hne) fun m'' hm'' =>
                    hQ ok hv r err H' m'' hle' (fun _ => hm'')
                      fun h1 h2 => False.elim (hres ⟨h1, h2⟩)
            by_cases hc1 : op = 2#32 ∨ op = 3#32 ∨ op = 4#32
            · rw [ite_eq_left hc1]
              have hmB : LkNatBinOpMatch fnm op := hbin (by rcases hc1 with h | h | h <;> simp [h])
              exact cCall_intro (hBinNat hFr hm8 hdE hre hmB htrE heT hqExit)
            · rw [ite_eq_right hc1]; by_cases hc8 : op = 8#32
              · rw [ite_eq_left hc8]
                exact cCall_intro (hPow hFr hm8 hdE hre (hpow hc8) htrE heT hqExit)
              · rw [ite_eq_right hc8]
                by_cases hc2 : op = 7#32 ∨ op = 6#32 ∨ op = 5#32 ∨ op = 11#32 ∨
                    op = 12#32 ∨ op = 13#32 ∨ op = 15#32
                · rw [ite_eq_left hc2]
                  have hmB : LkNatBinOpMatch fnm op :=
                    hbin (by rcases hc2 with h | h | h | h | h | h | h <;> simp [h])
                  exact cCall_intro (hBinNat hFr hm8 hdE hre hmB htrE heT hqExit)
                · rw [ite_eq_right hc2]; by_cases hcP : op = 9#32 ∨ op = 10#32
                  · rw [ite_eq_left hcP]
                    exact cCall_intro (hPred hFr hm8 hdE hre (hprd hcP) htrE heT hqExit)
                  · rw [ite_eq_right hcP]; by_cases hc14 : op = 14#32
                    · rw [ite_eq_left hc14]
                      exact cCall_intro (hShl hFr hm8 hdE hre (hshl hc14) htrE heT hqExit)
                    · rw [ite_eq_right hc14]
                      exact hqExit true false 0#64 0#32 H m8 (LkHeapLeOn.refl _ H) (fun _ => hm8)
                        fun _ hc => by cases hc
    · rw [ite_eq_right hn2]
      exact hQ true false 0#64 0#32 H m (LkHeapLeOn.refl _ H) (fun _ => hm)
        fun _ hc => by cases hc

/-! ## 4. Field 7: `whnf_core_app_deep_wp` (`leanTcWhnfCoreApp` + `leanTcWhnfBetaLoop`) -/

private theorem whnf_beta_loop_deep {cfg invH Γext Γc}
    (hl : WhnfRecLowerExtH cfg invH Γext) (hext : ExtSub Γext Γc)
    {H R A k Δ lps sz f' F cont} :
    ∀ (rem : Nat) {curF mCnt : BitVec 64} {nm : LkName} {domE bodyE : LkExpr} {bi : LkBinderInfo}
      {doms : List VExpr} {dom' body' : VExpr} {m : Mem 64},
      mCnt.toNat + rem = sz.toNat → sz.toNat < 2 ^ 61 →
      doms.length + 1 = mCnt.toNat →
      f' = VExpr.lams (doms ++ [dom']) body' →
      LiveExprIn H curF (.lam nm domE bodyE bi) →
      TrExprS cfg.env cfg.lkenv lps
        ((doms ++ [dom']).foldl (fun acc d => acc.pushLam none d) Δ) bodyE body' →
      (invH H R A Δ lps k ⋆ F) m →
      (∀ curF1 mCnt1 nm1 domE1 bodyE1 bi1 (doms1 : List VExpr) body1',
        1 ≤ mCnt1.toNat → mCnt1.toNat ≤ sz.toNat → doms1.length = mCnt1.toNat →
        f' = VExpr.lams doms1 body1' →
        LiveExprIn H curF1 (.lam nm1 domE1 bodyE1 bi1) →
        TrExprS cfg.env cfg.lkenv lps (doms1.foldl (fun acc d => acc.pushLam none d) Δ)
          bodyE1 body1' → cont curF1 mCnt1 m) →
      leanTcWhnfBetaLoop Γc sz cont (rem + 1) curF mCnt m
  | rem, curF, mCnt, nm, domE, bodyE, bi, doms, dom', body', m,
      hsum, hszLt, hdlen, hfEq, hdCur, htrBody, hm, hExit => by
    dsimp only [leanTcWhnfBetaLoop]
    refine wGetLamBodyH hext hl hm hdCur fun bodyP hdBody _ => ?_
    refine wTagExprH hext hl hm hdBody fun bt _ h6 _ => ?_
    by_cases hcond : bt = 6#32 ∧ mCnt.ult sz = true
    · rw [ite_eq_left hcond]
      obtain ⟨nm2, domE2, bodyE2, bi2, rfl⟩ := h6 hcond.1
      have hlt : mCnt.toNat < sz.toNat := (bv64_ult_iff mCnt sz).mp hcond.2
      cases rem with
      | zero => omega
      | succ rem' =>
        cases htrBody with
        | lam _hdom2 htrBody2 =>
          rename_i dom2' body2'
          refine wGetLamBodyH hext hl hm hdCur fun bodyP2 hdBody2 _ => ?_
          have hm1Eq : (mCnt + 1#64).toNat = mCnt.toNat + 1 :=
            bv64_add_toNat mCnt 1#64 (by simp; omega)
          have hfEq2 : f' = VExpr.lams ((doms ++ [dom']) ++ [dom2']) body2' :=
            hfEq.trans (VExpr.lams_append (doms ++ [dom']) [dom2'] body2').symm
          have htr2 : TrExprS cfg.env cfg.lkenv lps
              (((doms ++ [dom']) ++ [dom2']).foldl (fun acc d => acc.pushLam none d) Δ)
              bodyE2 body2' := by
            simpa only [List.foldl_append, List.foldl_cons, List.foldl_nil] using htrBody2
          exact whnf_beta_loop_deep hl hext rem' (by omega) hszLt
            (by simp [hdlen, hm1Eq]) hfEq2 hdBody2 htr2 hm hExit
    · rw [ite_eq_right hcond]
      exact hExit curF mCnt nm domE bodyE bi (doms ++ [dom']) body' (by omega) (by omega)
        (by simp [hdlen]) hfEq hdCur htrBody

/-- Field 7: `leanTcWhnfCoreApp` (`APP` branch of `lean__tc_whnf_core_cached`), stepping through
`whnfCollectAppRevArgs`, `lean__tc_whnf_core`, `leanTcWhnfBetaLoop` (multi-λ β-reduction),
`lk_tc_reduce_recursor`, head rebuild (`lk_apply_rev_args`), and `whnf_cache` store (`st + 88`)! -/
theorem whnf_core_app_deep_wp {cfg invH Γext Γc}
    (hmE : TcEnvMetaPure cfg.env cfg.lkenv)
    (hl : WhnfRecLowerExtH cfg invH Γext)
    (hext : ExtSub Γext Γc)
    {H R A k Δ lps e cr cp cache fE aE e' Aty F m Q}
    (hFr : LkExtFramed A F) (hm : (invH H R A Δ lps k ⋆ F) m)
    (hd : LiveExprIn H e (.app fE aE)) (hre : HeapReach H (rcSupp R) e)
    (htr : TrExprS cfg.env cfg.lkenv lps Δ (.app fE aE) e')
    (heT : cfg.env.HasType lps.length Δ.toVCtx e' Aty)
    (hWhnfCore : ∀ {H0 R0 A0 x x' T cr' cp' F0 m' Q'}, LkExtFramed A0 F0 →
      (invH H0 R0 A0 Δ lps k ⋆ F0) m' → denVOfH cfg.env cfg.lkenv lps H0 Δ x x' →
      HeapReach H0 (rcSupp R0) x → cfg.env.HasType lps.length Δ.toVCtx x' T →
      ExpDefEqQH cfg invH H0 R0 A0 k Δ lps x' T F0 Q' →
      Γc "lean__tc_whnf_core" t3bb tExpE (cfg.rt, cfg.tc, x, cr', cp', ()) m' Q'
        (fun _ _ _ _ => False))
    (hWhnfCoreC : ∀ {H0 R0 A0 x x' T cr' cp' ca' F0 m' Q'}, LkExtFramed A0 F0 →
      (invH H0 R0 A0 Δ lps k ⋆ F0) m' → denVOfH cfg.env cfg.lkenv lps H0 Δ x x' →
      HeapReach H0 (rcSupp R0) x → cfg.env.HasType lps.length Δ.toVCtx x' T →
      ExpDefEqQH cfg invH H0 R0 A0 k Δ lps x' T F0 Q' →
      Γc "lean__tc_whnf_core_cached" t3bbb tExpE (cfg.rt, cfg.tc, x, cr', cp', ca', ()) m' Q'
        (fun _ _ _ _ => False))
    (hRedRec : ∀ {H0 R0 A0 x x' T cr' cp' F0 m' Q'}, LkExtFramed A0 F0 →
      (invH H0 R0 A0 Δ lps k ⋆ F0) m' → denVOfH cfg.env cfg.lkenv lps H0 Δ x x' →
      HeapReach H0 (rcSupp R0) x → cfg.env.HasType lps.length Δ.toVCtx x' T →
      (∀ r H' m'', LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H' →
        (r = 0#64 → (invH H' R0 A0 Δ lps k ⋆ F0) m'') →
        (r ≠ 0#64 → (invH H' (rcAdd1 R0 r) A0 Δ lps k ⋆ F0) m'' ∧
          ∃ r', denVOfH cfg.env cfg.lkenv lps H' Δ r r' ∧
            cfg.env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_reduce_recursor" t2ii t1 (cfg.tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ExpDefEqQH cfg invH H R A k Δ lps e' Aty F Q) :
    leanTcWhnfCoreApp Γc cfg.rt cfg.tc cfg.st cfg.pool e cr cp cache Q m := by
  have ⟨hwf, _, hnd, _, _, hR⟩ := hl.inv_wf H R A Δ lps k F m hm
  dsimp only [leanTcWhnfCoreApp]
  refine wCollectRevArgsH hext hl hm hd
    (fun m1 hm1 => by
      dsimp only [leanTcWhnfAppAfterVec]; rw [ite_eq_left rfl]
      refine wFailH hext hl hm1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H1 m2 hle1 hm2 => ?_
      wcall hext (hl.u64VecFree_ok H1 R A Δ lps k 0#64 0 [] F m2 _ (fun h => absurd rfl h)
        (by simpa [bufA, bufF] using hm2) fun m3 hm3 => ?_)
      wcall hext (hl.dec_one_ok H1 R A Δ lps k F m3 _ hm3 fun _ m4 hm4 =>
        wRecDepthExitH hl hm4 fun m5 hm5 =>
          hQ false 0#64 ec H1 m5 hle1.to_on (fun _ => hm5) fun hc => by cases hc))
    (fun data capB sz f0 f0E argEs revPtrs m1 hdata0 hf00 hszPos hszLt htok hsp hlenE hlenP hdF0
      hrF0 hdenRev hm1 => ?_)
  dsimp only [leanTcWhnfAppAfterVec]; rw [ite_eq_right hf00]
  let A1 := A.insert data capB
  let F1 := u64VecMem data capB revPtrs ⋆ F
  have hFr1 : LkExtFramed A1 F1 := by
    have h := lkExtFramed_bufF hFr htok; simpa [bufA, bufF, hdata0] using h
  have hFreeVec : ∀ {H0 R0 m'}, (invH H0 R0 A1 Δ lps k ⋆ F1) m' →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (cfg.rt, data, ())
        (fun m'' => (invH H0 R0 A Δ lps k ⋆ F) m'') m' := fun {H0 R0 m'} hm' =>
    wVecFreeH hext hl htok (by simpa [bufA, bufF, hdata0] using hm') fun _ h => h
  have hFreeErr : ∀ {H0} ec m', LkHeapLeOn (HeapReach H (rcSupp R)) H H0 →
      (invH H0 R A1 Δ lps k ⋆ F1) m' →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (cfg.rt, data, ()) (cDec Γc cfg.rt 1#64
        (scopedRecDepthExit cfg.tc (fun m'' => Q (false, 0#64, ec, ()) m''))) m' :=
    fun {H0} ec m' hle0 hm' => cCall_mono (hFreeVec hm') fun _ m2 hm2 => by
      wcall hext (hl.dec_one_ok H0 R A Δ lps k F m2 _ hm2 fun _ m3 hm3 =>
        wRecDepthExitH hl hm3 fun m4 hm4 =>
          hQ false 0#64 ec H0 m4 hle0 (fun _ => hm4) fun hc => by cases hc)
  have hStore : ∀ {H0} r r' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H0 →
      (invH H0 (rcAdd1 R r) A Δ lps k ⋆ F) m' →
      denVOfH cfg.env cfg.lkenv lps H0 Δ r r' → cfg.env.IsDefEq lps.length Δ.toVCtx e' r' Aty →
      leanTcWhnfCoreCacheStore Γc cfg.rt cfg.tc cfg.st cfg.pool e cr cp cache r Q m' :=
    fun {H0} r r' m' hle0 hm' ⟨rE, hdR, htrR⟩ hdeq => by
    dsimp only [leanTcWhnfCoreCacheStore]
    by_cases hcs : cache = true ∧ cr = false ∧ cp = false
    · rw [ite_eq_left hcs]
      have ⟨_, _, hnd0, _, _, hR0⟩ := hl.inv_wf H0 (rcAdd1 R r) A Δ lps k F m' hm'
      wcall hext (hl.mapInsert_ok H0 (rcAdd1 R r) A Δ lps k e (.app fE aE) r rE F m' _ hFr hm'
        (liveExpr_step hle0 hre hd) hdR fun (ins, ()) H1 m2 hle1 hm2 => ?_); dsimp only
      have hle01 : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
        lkHeapLeOn_reach_trans hnd hR hle0 (lkHeapLeOn_reach_weaken (rc_le_add1 R r) hle1)
      have hdR1 : LiveExprIn H1 r rE := liveExpr_step hle1 (reach_add1_self r) hdR
      by_cases hi2 : ins = 2#32
      · rw [ite_eq_left hi2]
        refine wFailH hext hl hm2 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H2 m3 hle2 hm3 => ?_
        wcall hext (hl.dec_ok H2 R A Δ lps k r F m3 _ hFr hm3
          (liveExprIn_liveObjAtH (liveExprIn_mono hle2 hdR1)) fun _ H3 m4 hle3 hm4 =>
          wRecDepthExitH hl hm4 fun m5 hm5 =>
            hQ false 0#64 ec H3 m5
              (lkHeapLeOn_reach_trans hnd hR (lkHeapLeOn_reach_trans hnd hR hle01 hle2.to_on) hle3)
              (fun _ => hm5) fun hc => by cases hc)
      · rw [ite_eq_right hi2]
        exact wRecDepthExitH hl hm2 fun m3 hm3 =>
          hQ true r 0#32 H1 m3 hle01 (fun hc => by cases hc)
            fun _ => ⟨hm3, r', ⟨rE, hdR1, htrR⟩, hdeq⟩
    · rw [ite_eq_right hcs]
      exact wRecDepthExitH hl hm' fun m2 hm2 =>
        hQ true r 0#32 H0 m2 hle0 (fun hc => by cases hc) fun _ => ⟨hm2, r', ⟨rE, hdR, htrR⟩, hdeq⟩
  obtain ⟨f0', argVs, hlenV, htrF0, htrArgs, heEq⟩ := trExprS_mkAppSpine_inv (hsp ▸ htr)
  obtain ⟨T0, hf0T⟩ := hasType_apps_head hmE hwf (heEq ▸ heT)
  refine cCall_intro (hWhnfCore hFr1 hm1 ⟨f0E, hdF0, htrF0⟩ (reach_trans_sub hre hrF0) hf0T
    fun okF f errF H2 m2 hle2 hfailF hokF => ?_); dsimp only
  cases okF
  · simp only [↓reduceIte]; exact hFreeErr errF m2 hle2 (hfailF rfl)
  · simp only [Bool.true_eq_false, ↓reduceIte]
    obtain ⟨hm2, f', ⟨fE1, hdF1, htrF1⟩, hdeqF⟩ := hokF rfl
    have ⟨_, _, hnd2, _, _, hR2⟩ := hl.inv_wf H2 (rcAdd1 R f) A1 Δ lps k F1 m2 hm2
    have happsEq : cfg.env.IsDefEq lps.length Δ.toVCtx e' (VExpr.apps f' argVs) Aty := by
      rw [heEq]; exact isDefEq_apps_head hmE hwf (heEq ▸ heT) hdeqF
    have hargDen2 : ∀ (i : Nat) (hi : i < argEs.length),
        LiveExprIn H2 (revPtrs[argEs.length - 1 - i]'(by omega)) argEs[i] := fun i hi => by
      have hiSz : i < sz.toNat := hlenE ▸ hi
      have hpair := hdenRev i hiSz
      simpa only [hlenE] using liveExpr_step hle2 (reach_trans_sub hre hpair.2) hpair.1
    refine wTagExprH hext hl hm2 hdF1 fun ft _ h6 _ => ?_
    by_cases hft : ft = 6#32
    · rw [ite_eq_left hft]
      obtain ⟨nm0, domE0, bE0, bi0, rfl⟩ := h6 hft
      cases htrF1 with
      | lam _hdom0 htrB0 =>
        rename_i dom0' body0'
        refine ⟨sz.toNat, ?_⟩
        rw [show sz.toNat = (sz.toNat - 1) + 1 by omega]
        refine whnf_beta_loop_deep hl hext (sz.toNat - 1) (mCnt := 1#64) (doms := [])
          (by simp; omega) hszLt rfl rfl hdF1 (by simpa using htrB0) hm2
          fun curF1 mCnt1 nm1 domE1 bodyE1 bi1 doms1 body1' hm1Ge hm1Le hdl1 hf1Eq hdCur1
            htrBody1 => ?_
        dsimp only [leanTcWhnfBetaCont]
        refine wGetLamBodyH hext hl hm2 hdCur1 fun bodyP hbod _ => ?_
        have hsub : (sz - mCnt1) * 8#64 = BitVec.ofNat 64 ((argEs.length - mCnt1.toNat) * 8) := by
          rw [bv64_mul8_eq (sz - mCnt1) (by rw [bv64_sub_toNat sz mCnt1 hm1Le]; omega),
            bv64_sub_toNat sz mCnt1 hm1Le, hlenE]
        rw [hsub]
        wcall hext (hl.exprInstantiate_ok H2 (rcAdd1 R f) A1 Δ lps k bodyP bodyE1 doms1 body1'
          mCnt1 data capB revPtrs argEs argVs F m2 _ hm2 hbod (hlenP.trans hlenE.symm) hlenV hdl1
          (hlenE.symm ▸ hm1Le) (fun i hi => ⟨hargDen2 i hi, htrArgs i hi⟩) htrBody1
          fun instRaw H3 m3 hle3 hi0 hi1 => ?_)
        have hfL3 : LkLiveObjAtH H3 f :=
          (liveFootprint_mono_on (liveFootprint_reach hnd2 hR2) hle3).1 f (reach_add1_self f)
        have hle03 : LkHeapLeOn (HeapReach H (rcSupp R)) H H3 :=
          lkHeapLeOn_reach_trans hnd hR hle2 (lkHeapLeOn_reach_weaken (rc_le_add1 R f) hle3)
        refine wAdoptExprH hext hl hi0
          (fun ec H4 m4 hle4 hm4 => by
            have hfL4 : LkLiveObjAtH H4 f :=
              (liveFootprint_mono_on (liveFootprint_reach hnd2 hR2)
                (LkHeapLeOn.trans hle3 hle4.to_on)).1 f (reach_add1_self f)
            wcall hext (hl.dec_ok H4 R A1 Δ lps k f F1 m4 _ hFr1 hm4 hfL4 fun _ H5 m5 hle5 hm5 =>
              hFreeErr ec m5 (lkHeapLeOn_reach_trans hnd hR
                (lkHeapLeOn_reach_trans hnd hR hle03 hle4.to_on) hle5) hm5))
          (fun hiNe => ?_)
        obtain ⟨hm3, instE, hdInst, htrInst⟩ := hi1 hiNe
        have ⟨_, _, hnd3, _, _, hR3⟩ :=
          hl.inv_wf H3 (rcAdd1 (rcAdd1 R f) instRaw) A1 Δ lps k F1 m3 hm3
        have hcntEq : (sz - mCnt1).toNat = argEs.length - mCnt1.toNat := by
          rw [bv64_sub_toNat sz mCnt1 hm1Le, hlenE]
        have hargDen3 : ∀ (i : Nat) (hi : i < argEs.length),
            LiveExprIn H3 (revPtrs[argEs.length - 1 - i]'(by omega)) argEs[i] := fun i hi => by
          have hiSz : i < sz.toNat := hlenE ▸ hi
          have hpair := hdenRev i hiSz
          simpa only [hlenE] using liveExpr_step hle03 (reach_trans_sub hre hpair.2) hpair.1
        wcall hext (hl.applyRevArgs_ok H3 (rcAdd1 R f) A1 Δ lps k instRaw instE data capB revPtrs
          argEs (sz - mCnt1) F m3 _ hFr1 hm3 hdInst (hlenP.trans hlenE.symm) hargDen3 (by omega)
          fun appRaw H4 m4 hle4 ha0 ha1 => ?_)
        have hfL4 : LkLiveObjAtH H4 f :=
          (liveFootprint_mono_on (liveFootprint_reach hnd3
            (fun p hp => hR3 p (rcSupp_sub_add1 _ instRaw p hp))) hle4).1 f (reach_add1_self f)
        have hle04 : LkHeapLeOn (HeapReach H (rcSupp R)) H H4 :=
          lkHeapLeOn_reach_trans hnd hR hle03 (lkHeapLeOn_reach_weaken (rc_le_add1 R f) hle4)
        refine wAdoptExprH hext hl ha0
          (fun ec H5 m5 hle5 hm5 => by
            wcall hext (hl.dec_one_ok H5 (rcAdd1 R f) A1 Δ lps k F1 m5 _ hm5 fun _ m6 hm6 => ?_)
            have hfL5 : LkLiveObjAtH H5 f :=
              (liveFootprint_mono_on (liveFootprint_reach hnd3
                (fun p hp => hR3 p (rcSupp_sub_add1 _ instRaw p hp)))
                (LkHeapLeOn.trans hle4 hle5.to_on)).1 f (reach_add1_self f)
            wcall hext (hl.dec_ok H5 R A1 Δ lps k f F1 m6 _ hFr1 hm6 hfL5 fun _ H6 m7 hle6 hm7 =>
              hFreeErr ec m7 (lkHeapLeOn_reach_trans hnd hR
                (lkHeapLeOn_reach_trans hnd hR hle04 hle5.to_on) hle6) hm7))
          (fun haNe => ?_)
        obtain ⟨hm4, hdApp0⟩ := ha1 haNe
        have hdropEq : argEs.length - (sz - mCnt1).toNat = mCnt1.toNat := by omega
        rw [hdropEq] at hdApp0
        have htrApp : TrExprS cfg.env cfg.lkenv lps Δ (lkMkAppSpine instE (argEs.drop mCnt1.toNat))
            (VExpr.apps (body1'.instList (argVs.take mCnt1.toNat)) (argVs.drop mCnt1.toNat)) :=
          trExprS_mkAppSpine_drop hlenV mCnt1.toNat htrInst htrArgs
        have hbeta : cfg.env.IsDefEq lps.length Δ.toVCtx
            (VExpr.apps (VExpr.lam dom0' body0') argVs)
            (VExpr.apps (body1'.instList (argVs.take mCnt1.toNat))
              (argVs.drop mCnt1.toNat)) Aty := by
          have hsplit : argVs = argVs.take mCnt1.toNat ++ argVs.drop mCnt1.toNat :=
            (List.take_append_drop mCnt1.toNat argVs).symm
          have hlenTake : doms1.length = (argVs.take mCnt1.toNat).length := by
            simp [hdl1, List.length_take, hlenV, hlenE, hm1Le]
          have hf1' : VExpr.lam dom0' body0' = VExpr.lams doms1 body1' := hf1Eq
          have hT' : cfg.env.HasType lps.length Δ.toVCtx
              (VExpr.apps (VExpr.lams doms1 body1')
                (argVs.take mCnt1.toNat ++ argVs.drop mCnt1.toNat)) Aty := by
            rw [← hf1', ← hsplit]; exact happsEq.refl_r
          have hres := isDefEq_beta_many_extra hmE hwf hlenTake hT'
          rwa [← hf1', ← hsplit] at hres
        have heAppEq : cfg.env.IsDefEq lps.length Δ.toVCtx e' _ Aty := .trans happsEq hbeta
        have ⟨_, _, hnd4, _, _, hR4⟩ :=
          hl.inv_wf H4 (rcAdd1 (rcAdd1 R f) appRaw) A1 Δ lps k F1 m4 hm4
        refine cCall_intro (hWhnfCoreC hFr1 hm4 ⟨_, hdApp0, htrApp⟩ (reach_add1_self appRaw)
          heAppEq.refl_r fun okB rB errB H5 m5 hle5 hfailB hokB => ?_); dsimp only
        have hle05 : LkHeapLeOn (HeapReach H (rcSupp R)) H H5 :=
          lkHeapLeOn_reach_trans hnd hR hle04
            (lkHeapLeOn_reach_weaken (fun p => by unfold rcAdd1; omega) hle5)
        have happL5 : LkLiveObjAtH H5 appRaw :=
          (liveFootprint_mono_on (liveFootprint_reach hnd4 hR4) hle5).1 appRaw
            (reach_add1_self appRaw)
        have hfL5 : LkLiveObjAtH H5 f :=
          (liveFootprint_mono_on (liveFootprint_reach hnd4 hR4) hle5).1 f
            (reach_of_add1 (reach_add1_self f))
        cases okB
        · simp only [↓reduceIte]
          have hm5 := hfailB rfl
          have ⟨_, _, hnd5, _, _, hR5⟩ :=
            hl.inv_wf H5 (rcAdd1 (rcAdd1 R f) appRaw) A1 Δ lps k F1 m5 hm5
          wcall hext (hl.dec_ok H5 (rcAdd1 R f) A1 Δ lps k appRaw F1 m5 _ hFr1 hm5 happL5
            fun _ H6 m6 hle6 hm6 => ?_)
          wcall hext (hl.dec_one_ok H6 (rcAdd1 R f) A1 Δ lps k F1 m6 _ hm6 fun _ m7 hm7 => ?_)
          have hfL6 : LkLiveObjAtH H6 f :=
            (liveFootprint_mono_on (liveFootprint_reach hnd5
              (fun p hp => hR5 p (rcSupp_sub_add1 _ appRaw p hp))) hle6).1 f (reach_add1_self f)
          wcall hext (hl.dec_ok H6 R A1 Δ lps k f F1 m7 _ hFr1 hm7 hfL6 fun _ H7 m8 hle7 hm8 =>
            hFreeErr errB m8 (lkHeapLeOn_reach_trans hnd hR
              (lkHeapLeOn_reach_trans hnd hR hle05 (lkHeapLeOn_reach_weaken (rc_le_add1 R f) hle6))
              hle7) hm8)
        · simp only [Bool.true_eq_false, ↓reduceIte]
          obtain ⟨hm5, rB', hdrB', hdeqB⟩ := hokB rfl
          wcall hext (hl.dec_one_ok H5 _ A1 Δ lps k F1 m5 _ hm5 fun _ m6 hm6 => ?_)
          wcall hext (hl.dec_one_ok H5 _ A1 Δ lps k F1 m6 _ hm6 fun _ m7 hm7 => ?_)
          have hcommB : rcAdd1 (rcAdd1 (rcAdd1 R f) appRaw) rB =
              rcAdd1 (rcAdd1 (rcAdd1 R rB) f) appRaw := by
            rw [rcAdd1_comm (rcAdd1 R f) appRaw rB, rcAdd1_comm R f rB]
          rw [hcommB] at hm7
          have ⟨_, _, hnd5, _, _, hR5⟩ :=
            hl.inv_wf H5 (rcAdd1 (rcAdd1 (rcAdd1 R rB) f) appRaw) A1 Δ lps k F1 m7 hm7
          wcall hext (hl.dec_ok H5 (rcAdd1 (rcAdd1 R rB) f) A1 Δ lps k appRaw F1 m7 _ hFr1 hm7
            happL5 fun _ H6 m8 hle6 hm8 => ?_)
          wcall hext (hl.dec_one_ok H6 (rcAdd1 (rcAdd1 R rB) f) A1 Δ lps k F1 m8 _ hm8
            fun _ m9 hm9 => ?_)
          have hfL6 : LkLiveObjAtH H6 f :=
            (liveFootprint_mono_on (liveFootprint_reach hnd5
              (fun p hp => hR5 p (rcSupp_sub_add1 _ appRaw p hp))) hle6).1 f (reach_add1_self f)
          have hdrB6 : denVOfH cfg.env cfg.lkenv lps H6 Δ rB rB' :=
            denVOfH_mono_on hle6 (heapClosed_reach H5 _) (reach_of_add1 (reach_add1_self rB)) hdrB'
          wcall hext (hl.dec_ok H6 (rcAdd1 R rB) A1 Δ lps k f F1 m9 _ hFr1 hm9 hfL6
            fun _ H7 m10 hle7 hm10 => ?_)
          have hdrB7 : denVOfH cfg.env cfg.lkenv lps H7 Δ rB rB' :=
            denVOfH_mono_on hle7 (heapClosed_reach H6 _) (reach_add1_self rB) hdrB6
          have hle07 : LkHeapLeOn (HeapReach H (rcSupp R)) H H7 :=
            lkHeapLeOn_reach_trans hnd hR hle05 (lkHeapLeOn_reach_trans hnd5
              (fun p hp => hR5 p (rcSupp_sub_add1 _ appRaw p (rcSupp_sub_add1 _ f p
                (rcSupp_sub_add1 R rB p hp))))
              (lkHeapLeOn_reach_weaken (fun p => by unfold rcAdd1; omega) hle6)
              (lkHeapLeOn_reach_weaken (rc_le_add1 R rB) hle7))
          exact cCall_mono (hFreeVec hm10) fun _ m11 hm11 =>
            hStore rB rB' m11 hle07 hm11 hdrB7 (.trans heAppEq hdeqB)
    · rw [ite_eq_right hft]
      have hSame : ∀ same m4, (invH H2 (rcAdd1 R f) A1 Δ lps k ⋆ F1) m4 →
          leanTcWhnfSameCont Γc cfg.rt cfg.tc cfg.st cfg.pool e data sz f cr cp cache Q same m4 :=
        fun same m4 hm4 => by
        dsimp only [leanTcWhnfSameCont]
        by_cases hs2 : same = 2#32
        · rw [ite_eq_left hs2]
          refine wFailH hext hl hm4 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
            fun ec H3 m5 hle3 hm5 => ?_
          wcall hext (hl.dec_ok H3 R A1 Δ lps k f F1 m5 _ hFr1 hm5
            (liveExprIn_liveObjAtH (liveExprIn_mono hle3 hdF1)) fun _ H4 m6 hle4 hm6 =>
            hFreeErr ec m6 (lkHeapLeOn_reach_trans hnd hR
              (lkHeapLeOn_reach_trans hnd hR hle2 hle3.to_on) hle4) hm6)
        · rw [ite_eq_right hs2]; by_cases hs0 : same ≠ 0#32
          · rw [ite_eq_left hs0]
            have hdE2 : LiveExprIn H2 e (.app fE aE) := liveExpr_step hle2 hre hd
            have hre2 : HeapReach H2 (rcSupp (rcAdd1 R f)) e :=
              reach_of_add1 (reach_mono_leOn hnd hR hle2 hre)
            refine cCall_intro (hRedRec hFr1 hm4 ⟨.app fE aE, hdE2, htr⟩ hre2 heT
              fun rawRr H3 m5 hle3 hrr0 hrr1 => ?_)
            have hfL3 : LkLiveObjAtH H3 f :=
              (liveFootprint_mono_on (liveFootprint_reach hnd2 hR2) hle3).1 f (reach_add1_self f)
            have hle03 : LkHeapLeOn (HeapReach H (rcSupp R)) H H3 :=
              lkHeapLeOn_reach_trans hnd hR hle2 (lkHeapLeOn_reach_weaken (rc_le_add1 R f) hle3)
            refine wAdoptTcOptResH hext hl hFr1 hrr0
              (fun hne => let ⟨hm5, _, hden, _⟩ := hrr1 hne
                ⟨hm5, liveExprIn_liveObjAtH hden.choose_spec.1⟩)
              (fun ec H4 m6 hle4 hm6 => by
                have hfL4 : LkLiveObjAtH H4 f :=
                  (liveFootprint_mono_on (liveFootprint_reach hnd2 hR2)
                    (LkHeapLeOn.trans hle3 (LkHeapLeOn.anti
                      (heapReach_of_heapLeOn (liveFootprint_reach hnd2 hR2) hle3
                        (fun _ h => TwoZoneReach.root h)) hle4))).1 f (reach_add1_self f)
                wcall hext (hl.dec_ok H4 R A1 Δ lps k f F1 m6 _ hFr1 hm6 hfL4
                  fun _ H5 m7 hle5 hm7 =>
                    hFreeErr ec m7 (lkHeapLeOn_reach_trans hnd hR
                      (lkHeapLeOn_reach_trans hnd hR hle03
                        (lkHeapLeOn_reach_weaken (rc_le_add1 R f) hle4)) hle5) hm7))
              (fun h0 => by
                have hm5 := hrr0 h0
                have hdE3 : LiveExprIn H3 e (.app fE aE) := liveExpr_step hle03 hre hd
                wcall hext (hl.inc_ok H3 (rcAdd1 R f) A1 Δ lps k e F1 m5 _ hm5
                  (liveExprIn_liveObjAtH hdE3) fun m6 hm6 => ?_)
                rw [rcAdd1_comm R f e] at hm6
                have hfInc : LkLiveObjAtH (H3.incAtN e 1) f := by
                  rcases hfL3 with rfl | hsc | ⟨of0, hof0⟩
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl hsc)
                  · obtain ⟨of1, hof1, _⟩ := lkHeapLe_of_incAtN H3 e 1 f of0 trivial hof0
                    exact Or.inr (Or.inr ⟨of1, hof1⟩)
                wcall hext (hl.dec_ok (H3.incAtN e 1) (rcAdd1 R e) A1 Δ lps k f F1 m6 _ hFr1 hm6
                  hfInc fun _ H4 m7 hle4 hm7 => ?_)
                have hle04 : LkHeapLeOn (HeapReach H (rcSupp R)) H H4 :=
                  lkHeapLeOn_reach_trans hnd hR hle03 (lkHeapLeOn_reach_trans
                    (hl.inv_wf H3 (rcAdd1 R f) A1 Δ lps k F1 m5 hm5).2.2.1
                    (fun p hp => (hl.inv_wf H3 (rcAdd1 R f) A1 Δ lps k F1 m5 hm5).2.2.2.2.2 p
                      (rcSupp_sub_add1 R f p hp))
                    (lkHeapLe_of_incAtN H3 e 1).to_on
                    (lkHeapLeOn_reach_weaken (rc_le_add1 R e) hle4))
                refine cCall_mono (hFreeVec hm7) fun _ m8 hm8 => ?_
                wcall hext (hl.dec_one_ok H4 (rcAdd1 R e) A Δ lps k F m8 _ hm8 fun _ m9 hm9 =>
                  wRecDepthExitH hl hm9 fun m10 hm10 =>
                    hQ true e 0#32 H4 m10 hle04 (fun hc => by cases hc) fun _ =>
                      ⟨hm10, e', ⟨.app fE aE, liveExpr_step hle04 hre hd, htr⟩, heT⟩))
              (fun hrrNe => ?_)
            obtain ⟨hm5, rr', hdRr', hdeqRr⟩ := hrr1 hrrNe
            have ⟨_, _, hnd3, _, _, hR3⟩ :=
              hl.inv_wf H3 (rcAdd1 (rcAdd1 R f) rawRr) A1 Δ lps k F1 m5 hm5
            refine cCall_intro (hWhnfCoreC hFr1 hm5 hdRr' (reach_add1_self rawRr) hdeqRr.refl_r
              fun okR rR errR H4 m6 hle4 hfailR hokR => ?_)
            have hle04 : LkHeapLeOn (HeapReach H (rcSupp R)) H H4 :=
              lkHeapLeOn_reach_trans hnd hR hle03
                (lkHeapLeOn_reach_weaken (fun p => by unfold rcAdd1; omega) hle4)
            have hrrL4 : LkLiveObjAtH H4 rawRr :=
              (liveFootprint_mono_on (liveFootprint_reach hnd3 hR3) hle4).1 rawRr
                (reach_add1_self rawRr)
            have hfL4 : LkLiveObjAtH H4 f :=
              (liveFootprint_mono_on (liveFootprint_reach hnd3 hR3) hle4).1 f
                (reach_of_add1 (reach_add1_self f))
            cases okR
            · have hm6 := hfailR rfl
              have ⟨_, _, hnd4, _, _, hR4⟩ :=
                hl.inv_wf H4 (rcAdd1 (rcAdd1 R f) rawRr) A1 Δ lps k F1 m6 hm6
              wcall hext (hl.dec_ok H4 (rcAdd1 R f) A1 Δ lps k rawRr F1 m6 _ hFr1 hm6 hrrL4
                fun _ H5 m7 hle5 hm7 => ?_)
              have hfL5 : LkLiveObjAtH H5 f :=
                (liveFootprint_mono_on (liveFootprint_reach hnd4
                  (fun p hp => hR4 p (rcSupp_sub_add1 _ rawRr p hp))) hle5).1 f (reach_add1_self f)
              wcall hext (hl.dec_ok H5 R A1 Δ lps k f F1 m7 _ hFr1 hm7 hfL5
                fun _ H6 m8 hle6 hm8 => ?_)
              refine cCall_mono (hFreeVec hm8) fun _ m9 hm9 => ?_
              wcall hext (hl.dec_one_ok H6 R A Δ lps k F m9 _ hm9 fun _ m10 hm10 =>
                wRecDepthExitH hl hm10 fun m11 hm11 =>
                  hQ false rR errR H6 m11 (lkHeapLeOn_reach_trans hnd hR
                    (lkHeapLeOn_reach_trans hnd hR hle04
                      (lkHeapLeOn_reach_weaken (rc_le_add1 R f) hle5)) hle6)
                    (fun _ => hm11) fun hc => by cases hc)
            · obtain ⟨hm6, rR', hdrR', hdeqR⟩ := hokR rfl
              have hcommR : rcAdd1 (rcAdd1 (rcAdd1 R f) rawRr) rR =
                  rcAdd1 (rcAdd1 (rcAdd1 R rR) f) rawRr := by
                rw [rcAdd1_comm (rcAdd1 R f) rawRr rR, rcAdd1_comm R f rR]
              rw [hcommR] at hm6
              have ⟨_, _, hnd4, _, _, hR4⟩ :=
                hl.inv_wf H4 (rcAdd1 (rcAdd1 (rcAdd1 R rR) f) rawRr) A1 Δ lps k F1 m6 hm6
              wcall hext (hl.dec_ok H4 (rcAdd1 (rcAdd1 R rR) f) A1 Δ lps k rawRr F1 m6 _ hFr1 hm6
                hrrL4 fun _ H5 m7 hle5 hm7 => ?_)
              have hfL5 : LkLiveObjAtH H5 f :=
                (liveFootprint_mono_on (liveFootprint_reach hnd4
                  (fun p hp => hR4 p (rcSupp_sub_add1 _ rawRr p hp))) hle5).1 f (reach_add1_self f)
              have hdrR5 : denVOfH cfg.env cfg.lkenv lps H5 Δ rR rR' :=
                denVOfH_mono_on hle5 (heapClosed_reach H4 _)
                  (reach_of_add1 (reach_add1_self rR)) hdrR'
              wcall hext (hl.dec_ok H5 (rcAdd1 R rR) A1 Δ lps k f F1 m7 _ hFr1 hm7 hfL5
                fun _ H6 m8 hle6 hm8 => ?_)
              have hdrR6 : denVOfH cfg.env cfg.lkenv lps H6 Δ rR rR' :=
                denVOfH_mono_on hle6 (heapClosed_reach H5 _) (reach_add1_self rR) hdrR5
              have hle06 : LkHeapLeOn (HeapReach H (rcSupp R)) H H6 :=
                lkHeapLeOn_reach_trans hnd hR hle04 (lkHeapLeOn_reach_trans hnd4
                  (fun p hp => hR4 p (rcSupp_sub_add1 _ rawRr p (rcSupp_sub_add1 _ f p
                    (rcSupp_sub_add1 R rR p hp))))
                  (lkHeapLeOn_reach_weaken (fun p => by unfold rcAdd1; omega) hle5)
                  (lkHeapLeOn_reach_weaken (rc_le_add1 R rR) hle6))
              refine cCall_mono (hFreeVec hm8) fun _ m9 hm9 => ?_
              wcall hext (hl.dec_one_ok H6 (rcAdd1 R rR) A Δ lps k F m9 _ hm9 fun _ m10 hm10 =>
                wRecDepthExitH hl hm10 fun m11 hm11 =>
                  hQ true rR errR H6 m11 hle06 (fun hc => by cases hc) fun _ =>
                    ⟨hm11, rR', hdrR6, .trans hdeqRr hdeqR⟩)
          · rw [ite_eq_right hs0]
            wcall hext (hl.applyRevArgs_ok H2 R A1 Δ lps k f fE1 data capB revPtrs argEs sz F m4 _
              hFr1 hm4 hdF1 (hlenP.trans hlenE.symm) hargDen2 (by omega)
              fun appRaw H3 m5 hle3 ha0 ha1 => ?_)
            have hle03 : LkHeapLeOn (HeapReach H (rcSupp R)) H H3 :=
              lkHeapLeOn_reach_trans hnd hR hle2 hle3
            refine wAdoptExprH hext hl ha0
              (fun ec H4 m6 hle4 hm6 => by
                wcall hext (hl.dec_one_ok H4 R A1 Δ lps k F1 m6 _ hm6 fun _ m7 hm7 =>
                  hFreeErr ec m7 (lkHeapLeOn_reach_trans hnd hR hle03 hle4.to_on) hm7))
              (fun haNe => ?_)
            obtain ⟨hm5, hdApp0⟩ := ha1 haNe
            have hdApp : LiveExprIn H3 appRaw (lkMkAppSpine fE1 argEs) := by
              rw [hlenE, Nat.sub_self, List.drop_zero] at hdApp0; exact hdApp0
            have htrApp : TrExprS cfg.env cfg.lkenv lps Δ (lkMkAppSpine fE1 argEs)
                (VExpr.apps f' argVs) := trExprS_mkAppSpine hlenV htrF1 htrArgs
            have ⟨_, _, hnd3, _, _, hR3⟩ := hl.inv_wf H3 (rcAdd1 R appRaw) A1 Δ lps k F1 m5 hm5
            refine cCall_intro (hWhnfCoreC hFr1 hm5 ⟨_, hdApp, htrApp⟩ (reach_add1_self appRaw)
              happsEq.refl_r fun okA rA errA H4 m6 hle4 hfailA hokA => ?_); dsimp only
            have hle04 : LkHeapLeOn (HeapReach H (rcSupp R)) H H4 :=
              lkHeapLeOn_reach_trans hnd hR hle03
                (lkHeapLeOn_reach_weaken (rc_le_add1 R appRaw) hle4)
            have happL4 : LkLiveObjAtH H4 appRaw :=
              (liveFootprint_mono_on (liveFootprint_reach hnd3 hR3) hle4).1 appRaw
                (reach_add1_self appRaw)
            cases okA
            · simp only [↓reduceIte]
              wcall hext (hl.dec_ok H4 R A1 Δ lps k appRaw F1 m6 _ hFr1 (hfailA rfl) happL4
                fun _ H5 m7 hle5 hm7 => ?_)
              wcall hext (hl.dec_one_ok H5 R A1 Δ lps k F1 m7 _ hm7 fun _ m8 hm8 =>
                hFreeErr errA m8 (lkHeapLeOn_reach_trans hnd hR hle04 hle5) hm8)
            · simp only [Bool.true_eq_false, ↓reduceIte]
              obtain ⟨hm6, rA', hdrA', hdeqA⟩ := hokA rfl
              wcall hext (hl.dec_one_ok H4 _ A1 Δ lps k F1 m6 _ hm6 fun _ m7 hm7 => ?_)
              wcall hext (hl.dec_one_ok H4 _ A1 Δ lps k F1 m7 _ hm7 fun _ m8 hm8 => ?_)
              rw [rcAdd1_comm R appRaw rA] at hm8
              wcall hext (hl.dec_ok H4 (rcAdd1 R rA) A1 Δ lps k appRaw F1 m8 _ hFr1 hm8 happL4
                fun _ H5 m9 hle5 hm9 => ?_)
              wcall hext (hl.dec_one_ok H5 (rcAdd1 R rA) A1 Δ lps k F1 m9 _ hm9
                fun _ m10 hm10 => ?_)
              have hdrA5 : denVOfH cfg.env cfg.lkenv lps H5 Δ rA rA' :=
                denVOfH_mono_on hle5 (heapClosed_reach H4 _) (reach_add1_self rA) hdrA'
              have hle05 : LkHeapLeOn (HeapReach H (rcSupp R)) H H5 :=
                lkHeapLeOn_reach_trans hnd hR hle04 (lkHeapLeOn_reach_weaken (rc_le_add1 R rA) hle5)
              exact cCall_mono (hFreeVec hm10) fun _ m11 hm11 =>
                hStore rA rA' m11 hle05 hm11 hdrA5 (.trans happsEq hdeqA)
      by_cases hfeq : f = f0
      · rw [ite_eq_left hfeq]; exact hSame 1#32 m2 hm2
      · rw [ite_eq_right hfeq]
        have hdF0_2 : LiveExprIn H2 f0 f0E := liveExpr_step hle2 (reach_trans_sub hre hrF0) hdF0
        wcall hext (hl.exprEqv_ok H2 (rcAdd1 R f) A1 Δ lps k f fE1 f0 f0E F1 m2 _ hm2 hdF1 hdF0_2
          fun (same, ()) m4 hm4 => hSame same m4 hm4)

/-! ## 5. Field 8: `quot_rec_deep_wp` (`leanTcQuotReduceRecSpec`) -/

/-- Field 8: `lean__tc_quot_reduce_rec` (`leanTcQuotReduceRecSpec`), walking both `Quot.lift`
(`mkPos = 5`) and `Quot.ind` (`mkPos = 4`) branches with extra trailing args via
`lk_tc_mk_app_slice` over heap-indexed `invH H R A Δ lps k`! -/
theorem quot_rec_deep_wp {cfg invH Γext Γc}
    (hmE : TcEnvMetaPure cfg.env cfg.lkenv)
    (hr : WhnfRecCicRules cfg.env cfg.lkenv)
    (hl : WhnfRecLowerExtH cfg invH Γext)
    (hext : ExtSub Γext Γc)
    {H R A k Δ lps e e' Aty F m Q}
    (hFr : LkExtFramed A F) (hm : (invH H R A Δ lps k ⋆ F) m)
    (hd : denVOfH cfg.env cfg.lkenv lps H Δ e e') (hre : HeapReach H (rcSupp R) e)
    (heT : cfg.env.HasType lps.length Δ.toVCtx e' Aty) (hq : cfg.lkenv.quotInit = true)
    (hWhnf : LkWhnfOkH cfg invH Γc k Δ lps)
    (hQ : OptDefEqQH cfg invH H R A k Δ lps e' Aty F Q) :
    leanTcQuotReduceRecSpec Γc (cfg.rt, cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have ⟨hwf, _, hnd, _, _, hR⟩ := hl.inv_wf H R A Δ lps k F m hm
  obtain ⟨eE, hdE, htrE⟩ := hd
  dsimp only [leanTcQuotReduceRecSpec]
  wcall hext (hl.getAppFn_ok H R A Δ lps k e eE F m _ hm hdE fun fn hfn => ?_)
  rcases hfn with ⟨hdE0, args0, hsp0, hdFn, _, hna0⟩
  refine wTagExprH hext hl hm hdFn fun ft h4 _ _ => ?_
  by_cases hft : ft ≠ 4#32
  · rw [ite_eq_left hft]
    exact hQ true false 0#64 0#32 H m (LkHeapLeOn.refl _ H) (fun _ => hm) fun _ hc => by cases hc
  · rw [ite_eq_right hft]
    obtain ⟨fnNmN, us0, rfl⟩ := h4 (Decidable.of_not_not hft)
    refine wGetConstNmH hext hl hm hdFn fun fnNm hfnNm _ => ?_
    wcall hext (hl.isQuotName_ok H R A Δ lps k fnNm fnNmN F m _ hm hfnNm fun qk _ hq2 hq3 => ?_)
    dsimp only
    by_cases hqk : qk ≠ 2#32 ∧ qk ≠ 3#32
    · rw [ite_eq_left hqk]
      exact hQ true false 0#64 0#32 H m (LkHeapLeOn.refl _ H) (fun _ => hm) fun _ hc => by cases hc
    · rw [ite_eq_right hqk]
      have hqk23 : qk = 2#32 ∨ qk = 3#32 := by
        by_cases h2 : qk = 2#32
        · exact Or.inl h2
        · exact Or.inr (Decidable.of_not_not fun h3 => hqk ⟨h2, h3⟩)
      dsimp only [leanTcQuotReduceBody]
      let mkPos : BitVec 64 := if qk = 2#32 then 5#64 else 4#64
      refine wCollectArgsH hext hl hm hdE
        (fun m5 hm5 => by
          rw [ite_eq_left rfl]
          refine wFailH hext hl hm5 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
            fun ec H1 m6 hle1 hm6 => ?_
          wcall hext (hl.u64VecFree_ok H1 R A Δ lps k 0#64 0 [] F m6 _ (fun h => absurd rfl h)
            (by simpa [bufA, bufF] using hm6) fun m7 hm7 =>
            hQ false false 0#64 ec H1 m7 hle1.to_on (fun _ => hm7) fun hc => by cases hc))
        (fun data capB sz hdP hdE1 argEs argPtrs m5 hhd0 hdz hszLt htok hsp1 hna1 hlenE hlenP
          hdHd _ hdenArgs hm5 => ?_)
      rw [ite_eq_right hhd0]
      let A1 := bufA A data capB
      let F1 := bufF data capB argPtrs F
      have hFr1 : LkExtFramed A1 F1 := lkExtFramed_bufF hFr htok
      have hFreeFail : ∀ ok ec H1 m', LkHeapLeOn (HeapReach H (rcSupp R)) H H1 →
          (invH H1 R A1 Δ lps k ⋆ F1) m' →
          cCall0 Γc "lk_tc_u64_vec_free" t2 (cfg.rt, data, ())
            (fun m'' => Q (ok, false, 0#64, ec, ()) m'') m' := fun ok ec H1 m' hle1 hm' =>
        wVecFreeH hext hl htok hm' fun m'' hm'' =>
          hQ ok false 0#64 ec H1 m'' hle1 (fun _ => hm'') fun _ hc => by cases hc
      by_cases hsz : mkPos.ult sz = false
      · rw [ite_eq_left hsz]; exact hFreeFail true 0#32 H m5 (LkHeapLeOn.refl _ H) hm5
      · rw [ite_eq_right hsz]
        have hmpLt : mkPos.toNat < sz.toNat := by
          have : mkPos.ult sz = true := by cases h : mkPos.ult sz <;> simp_all
          exact (bv64_ult_iff mkPos sz).mp this
        have hmpPos : 4 ≤ mkPos.toNat ∧ mkPos.toNat ≤ 5 := by
          rcases hqk23 with h2 | h3
          · simp [mkPos, h2]
          · simp [mkPos, h3]
        have hdataNe : data ≠ 0#64 := fun hd0 => by
          have hz := hdz hd0; rw [hz] at hmpLt; exact absurd hmpLt (Nat.not_lt_zero _)
        have ⟨hhdEq, _⟩ := lkMkAppSpine_inj (fun _ _ h => by cases h) hna1 (hsp0.symm.trans hsp1)
        subst hhdEq
        obtain ⟨hd', argVs, hlenV, htrHd, htrArgs, heEq⟩ := trExprS_mkAppSpine_inv (hsp1 ▸ htrE)
        cases htrHd with
        | const hls =>
          rename_i fnUs'
          have hmpP : mkPos.toNat < argPtrs.length := hlenP.symm ▸ hmpLt
          have hmpE : mkPos.toNat < argEs.length := hlenE.symm ▸ hmpLt
          have hmpV : mkPos.toNat < argVs.length := hlenV.symm ▸ hmpE
          obtain ⟨Tmaj, hmajT⟩ := hasType_apps_arg hmE hwf (heEq ▸ heT) mkPos.toNat hmpV
          obtain ⟨Rmaj, hRmaj⟩ := bufF_rd64 hm5 hdataNe hmpP
          have hmulMp : mkPos * 8#64 = BitVec.ofNat 64 (mkPos.toNat * 8) :=
            bv64_mul8_eq mkPos (by omega)
          rw [← hmulMp] at hRmaj
          refine ⟨argPtrs[mkPos.toNat]'hmpP, Rmaj, hRmaj, ?_⟩
          refine cCall_intro (hWhnf hFr1 hm5 ⟨argEs[mkPos.toNat]'hmpE, (hdenArgs _ hmpLt).1,
            htrArgs _ hmpE⟩ (reach_trans_sub hre (hdenArgs _ hmpLt).2) hmajT
            fun rawMk H1 m6 hle1 hmk0 hmk1 => ?_)
          refine wAdoptTcResH hext hl hFr1 hmk0
            (fun hne => let ⟨hm6, _, hden, _⟩ := hmk1 hne
              ⟨hm6, liveExprIn_liveObjAtH hden.choose_spec.1⟩)
            (fun ec H2 m7 hle2 hm7 =>
              hFreeFail false ec H2 m7 (lkHeapLeOn_reach_trans hnd hR hle1 hle2) hm7)
            (fun hmkNe => ?_)
          obtain ⟨hm6, mk', ⟨mkE, hdMkE, htrMkE⟩, hdeqMk⟩ := hmk1 hmkNe
          have ⟨_, _, hnd1, _, _, hR1⟩ := hl.inv_wf H1 (rcAdd1 R rawMk) A1 Δ lps k F1 m6 hm6
          have hDecFreeFail : ∀ ok ec H2 m',
              LkHeapLeOn (HeapReach H1 (rcSupp (rcAdd1 R rawMk))) H1 H2 →
              (invH H2 (rcAdd1 R rawMk) A1 Δ lps k ⋆ F1) m' →
              cDec Γc cfg.rt rawMk (cCall0 Γc "lk_tc_u64_vec_free" t2 (cfg.rt, data, ())
                (fun m'' => Q (ok, false, 0#64, ec, ()) m'')) m' := fun ok ec H2 m' hle2 hm' => by
            have hmkL2 : LkLiveObjAtH H2 rawMk :=
              (liveFootprint_mono_on (liveFootprint_reach hnd1 hR1) hle2).1 rawMk
                (reach_add1_self rawMk)
            wcall hext (hl.dec_ok H2 R A1 Δ lps k rawMk F1 m' _ hFr1 hm' hmkL2
              fun _ H3 m'' hle3 hm'' =>
                hFreeFail ok ec H3 m'' (lkHeapLeOn_reach_trans hnd hR
                  (lkHeapLeOn_reach_trans hnd hR hle1
                    (lkHeapLeOn_reach_weaken (rc_le_add1 R rawMk) hle2)) hle3) hm'')
          wcall hext (hl.getAppFn_ok H1 (rcAdd1 R rawMk) A1 Δ lps k rawMk mkE F1 m6 _ hm6 hdMkE
            fun mkFn hmkFn => ?_)
          rcases hmkFn with ⟨mkHdE, mkArgs0, hmkSp0, hdMkFn, _, hmkNa0⟩
          refine wTagExprH hext hl hm6 hdMkFn fun mt h4m _ _ => ?_
          by_cases hmt : mt ≠ 4#32
          · rw [ite_eq_left hmt]; exact hDecFreeFail true 0#32 H1 m6 (LkHeapLeOn.refl _ H1) hm6
          · rw [ite_eq_right hmt]
            obtain ⟨mkNmN, mkUs, rfl⟩ := h4m (Decidable.of_not_not hmt)
            refine wGetConstNmH hext hl hm6 hdMkFn fun mkNm hmkNm _ => ?_
            wcall hext (hl.isQuotName_ok H1 (rcAdd1 R rawMk) A1 Δ lps k mkNm mkNmN F1 m6 _ hm6
              hmkNm fun mq hq1 _ _ => ?_); dsimp only
            by_cases hmq : mq ≠ 1#32
            · rw [ite_eq_left hmq]; exact hDecFreeFail true 0#32 H1 m6 (LkHeapLeOn.refl _ H1) hm6
            · rw [ite_eq_right hmq]
              have hmkNmEq : mkNmN = lkStrName2 "Quot" "mk" := hq1 (Decidable.of_not_not hmq)
              subst hmkNmEq
              wcall hext (hl.getAppNumArgs_ok H1 (rcAdd1 R rawMk) A1 Δ lps k rawMk mkE F1 m6 _ hm6
                hdMkE fun ma hma => ?_); dsimp only
              by_cases hma3 : ma ≠ 3#64
              · rw [ite_eq_left hma3]
                exact hDecFreeFail true 0#32 H1 m6 (LkHeapLeOn.refl _ H1) hm6
              · rw [ite_eq_right hma3]
                rcases hma with ⟨mkHd1, mkArgs1, hmkSp1, hmkLen1, hmkNa1⟩
                have ⟨hmkH, _⟩ := lkMkAppSpine_inj (fun _ _ h => by cases h) hmkNa1
                  (hmkSp0.symm.trans hmkSp1)
                subst hmkH
                have hlen3 : mkArgs1.length = 3 := by rw [hmkLen1, Decidable.of_not_not hma3]; rfl
                rcases mkArgs1 with _ | ⟨αME, _ | ⟨rME, _ | ⟨aME, _ | _⟩⟩⟩ <;> try cases hlen3
                dsimp only [lkMkAppSpine, List.foldl] at hmkSp1
                have h3P : 3 < argPtrs.length := by omega
                have h3E : 3 < argEs.length := by omega
                obtain ⟨Rf, hRf⟩ := bufF_rd64 hm6 hdataNe h3P
                refine ⟨argPtrs[3]'h3P, Rf, hRf, ?_⟩
                refine wGetAppArgH hext hl hm6 (hmkSp1 ▸ hdMkE) fun aP hdA _ => ?_
                have hdF3_1 : LiveExprIn H1 (argPtrs[3]'h3P) (argEs[3]'h3E) :=
                  liveExpr_step hle1 (reach_trans_sub hre (hdenArgs 3 (by omega)).2)
                    (hdenArgs 3 (by omega)).1
                wcall hext (hl.inc_ok H1 (rcAdd1 R rawMk) A1 Δ lps k (argPtrs[3]'h3P) F1 m6 _ hm6
                  (liveExprIn_liveObjAtH hdF3_1) fun m13 hm13 => ?_)
                let H1a := H1.incAtN (argPtrs[3]'h3P) 1
                have hle1a : H1 ⊆_heap H1a := lkHeapLe_of_incAtN H1 _ 1
                have hdA_1a : LiveExprIn H1a aP aME := liveExprIn_mono hle1a hdA
                wcall hext (hl.inc_ok H1a (rcAdd1 (rcAdd1 R rawMk) (argPtrs[3]'h3P)) A1 Δ lps k aP
                  F1 m13 _ hm13 (liveExprIn_liveObjAtH hdA_1a) fun m14 hm14 => ?_)
                let H1b := H1a.incAtN aP 1
                have hle1b : H1 ⊆_heap H1b := LkHeapLe.trans hle1a (lkHeapLe_of_incAtN H1a aP 1)
                have ⟨_, _, hnd1b, _, _, hR1b⟩ := hl.inv_wf H1b _ A1 Δ lps k F1 m14 hm14
                wcall hext (hl.exprMkApp_ok H1b (rcAdd1 R rawMk) A1 Δ lps k (argPtrs[3]'h3P) aP
                  (argEs[3]'h3E) aME F1 m14 _ hFr1 hm14 (liveExprIn_mono hle1b hdF3_1)
                  (liveExprIn_mono (lkHeapLe_of_incAtN H1a aP 1) hdA_1a)
                  fun rRaw H2 m15 hle2 hr0 hr1 => ?_)
                have hle1_2 : LkHeapLeOn (HeapReach H1 (rcSupp (rcAdd1 R rawMk))) H1 H2 :=
                  lkHeapLeOn_reach_trans hnd1 hR1 hle1b.to_on hle2
                have hle02 : LkHeapLeOn (HeapReach H (rcSupp R)) H H2 :=
                  lkHeapLeOn_reach_trans hnd hR hle1
                    (lkHeapLeOn_reach_weaken (rc_le_add1 R rawMk) hle1_2)
                refine wAdoptExprH hext hl hr0
                  (fun ec H3 m16 hle3 hm16 =>
                    hDecFreeFail false ec H3 m16 (LkHeapLeOn.trans hle1_2 hle3.to_on) hm16)
                  (fun hrNe => ?_)
                obtain ⟨hm15, hdFA⟩ := hr1 hrNe
                obtain ⟨mkHd', mkVs, hmkLenV, htrMkHd, htrMkArgs, hmkEq⟩ :=
                  trExprS_mkAppSpine_inv (argEs := [αME, rME, aME]) (hmkSp1 ▸ htrMkE)
                cases htrMkHd with
                | const hmkLs =>
                  rcases mkVs with _ | ⟨αM', _ | ⟨rM', _ | ⟨aM', _ | _⟩⟩⟩ <;> try cases hmkLenV
                  have htrAM : TrExprS cfg.env cfg.lkenv lps Δ aME aM' := htrMkArgs 2 (by simp)
                  have h3V : 3 < argVs.length := by omega
                  have htrFA : TrExprS cfg.env cfg.lkenv lps Δ (.app (argEs[3]'h3E) aME)
                      (.app (argVs[3]'h3V) aM') := .app (htrArgs 3 h3E) htrAM
                  have hCoreRed : cfg.env.IsDefEq lps.length Δ.toVCtx e'
                      (VExpr.apps (.app (argVs[3]'h3V) aM')
                        (argVs.drop (mkPos.toNat + 1))) Aty := by
                    have hsplit : argVs = argVs.take (mkPos.toNat + 1) ++
                        argVs.drop (mkPos.toNat + 1) :=
                      (List.take_append_drop (mkPos.toNat + 1) argVs).symm
                    have hT0 : cfg.env.HasType lps.length Δ.toVCtx
                        (VExpr.apps (VExpr.apps (.const (lkNameToVName fnNmN) fnUs')
                          (argVs.take (mkPos.toNat + 1))) (argVs.drop (mkPos.toNat + 1))) Aty := by
                      rw [← VExpr.apps_append, ← hsplit, ← heEq]; exact heT
                    obtain ⟨Tpre, hTpre⟩ := hasType_apps_head hmE hwf hT0
                    have hPreRed : cfg.env.IsDefEq lps.length Δ.toVCtx
                        (VExpr.apps (.const (lkNameToVName fnNmN) fnUs')
                          (argVs.take (mkPos.toNat + 1)))
                        (.app (argVs[3]'h3V) aM') Tpre := by
                      rcases hqk23 with h2 | h3
                      · have hfnLift : fnNmN = lkStrName2 "Quot" "lift" := hq2 h2
                        have hmp5 : mkPos.toNat = 5 := by simp [mkPos, h2]
                        have hlen6 : (argVs.take (mkPos.toNat + 1)).length = 6 := by
                          simp [List.length_take]; omega
                        rcases htk : argVs.take (mkPos.toNat + 1) with
                          _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | _⟩⟩⟩⟩⟩⟩ <;>
                          try (rw [htk] at hlen6; cases hlen6)
                        have hv3 : v3 = argVs[3]'h3V := by
                          have := congrArg (fun l => l[3]?) htk
                          simp [List.getElem?_eq_getElem h3V, hmp5] at this; exact this.symm
                        have hv5 : v5 = argVs[mkPos.toNat]'hmpV := by
                          have := congrArg (fun l => l[5]?) htk
                          simp [hmp5, List.getElem?_eq_getElem (hmp5 ▸ hmpV)] at this
                          simpa [hmp5] using this.symm
                        subst hfnLift; rw [htk] at hTpre; rw [hv3] at hTpre ⊢
                        exact hr.quot_lift_red_sound hwf hq hTpre (hv5 ▸ hmkEq ▸ hdeqMk)
                      · have hne2 : qk ≠ 2#32 := by rw [h3]; decide
                        have hfnInd : fnNmN = lkStrName2 "Quot" "ind" := hq3 h3
                        have hmp4 : mkPos.toNat = 4 := by simp [mkPos, hne2]
                        have hlen5 : (argVs.take (mkPos.toNat + 1)).length = 5 := by
                          simp [List.length_take]; omega
                        rcases htk : argVs.take (mkPos.toNat + 1) with
                          _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | _⟩⟩⟩⟩⟩ <;>
                          try (rw [htk] at hlen5; cases hlen5)
                        have hv3 : v3 = argVs[3]'h3V := by
                          have := congrArg (fun l => l[3]?) htk
                          simp [List.getElem?_eq_getElem h3V, hmp4] at this; exact this.symm
                        have hv4 : v4 = argVs[mkPos.toNat]'hmpV := by
                          have := congrArg (fun l => l[4]?) htk
                          simp [hmp4, List.getElem?_eq_getElem (hmp4 ▸ hmpV)] at this
                          simpa [hmp4] using this.symm
                        subst hfnInd; rw [htk] at hTpre; rw [hv3] at hTpre ⊢
                        exact hr.quot_ind_red_sound hwf hq hTpre (hv4 ▸ hmkEq ▸ hdeqMk)
                    have hApp := isDefEq_apps_head hmE hwf hT0 hPreRed
                    rwa [← VExpr.apps_append, ← hsplit, ← heEq] at hApp
                  let ea : BitVec 64 := mkPos + 1#64
                  have heaEq : ea.toNat = mkPos.toNat + 1 :=
                    bv64_add_toNat mkPos 1#64 (by simp; omega)
                  have hDecFreeRet : ∀ {H3} res resE res' m',
                      LkHeapLeOn (HeapReach H1 (rcSupp (rcAdd1 R rawMk))) H1 H3 →
                      (invH H3 (rcAdd1 (rcAdd1 R rawMk) res) A1 Δ lps k ⋆ F1) m' →
                      LiveExprIn H3 res resE → TrExprS cfg.env cfg.lkenv lps Δ resE res' →
                      cfg.env.IsDefEq lps.length Δ.toVCtx e' res' Aty →
                      cDec Γc cfg.rt rawMk (cCall0 Γc "lk_tc_u64_vec_free" t2 (cfg.rt, data, ())
                        (fun m'' => Q (true, true, res, 0#32, ()) m'')) m' :=
                    fun {H3} res resE res' m' hle3 hm' hdRes htrRes hdeqRes => by
                    rw [rcAdd1_comm R rawMk res] at hm'
                    have hmkL3 : LkLiveObjAtH H3 rawMk :=
                      (liveFootprint_mono_on (liveFootprint_reach hnd1 hR1) hle3).1 rawMk
                        (reach_add1_self rawMk)
                    wcall hext (hl.dec_ok H3 (rcAdd1 R res) A1 Δ lps k rawMk F1 m' _ hFr1 hm' hmkL3
                      fun _ H4 m'' hle4 hm'' => ?_)
                    refine wVecFreeH hext hl htok hm'' fun m''' hm''' => ?_
                    have hle04 : LkHeapLeOn (HeapReach H (rcSupp R)) H H4 :=
                      lkHeapLeOn_reach_trans hnd hR hle1 (lkHeapLeOn_reach_trans hnd1
                        (fun p hp => hR1 p (rcSupp_sub_add1 R rawMk p hp))
                        (lkHeapLeOn_reach_weaken (rc_le_add1 R rawMk) hle3)
                        (lkHeapLeOn_reach_weaken (rc_le_add1 R res) hle4))
                    exact hQ true true res 0#32 H4 m''' hle04 (fun hc => by cases hc <;> cases ‹_›)
                      fun _ _ => ⟨hm''', res',
                        ⟨resE, liveExpr_step hle4 (reach_add1_self res) hdRes, htrRes⟩, hdeqRes⟩
                  by_cases hea : ea.ult sz = true
                  · rw [ite_eq_left hea]
                    have heaLt : ea.toNat < sz.toNat := (bv64_ult_iff ea sz).mp hea
                    have hcntEq : (sz - ea).toNat = sz.toNat - ea.toNat :=
                      bv64_sub_toNat sz ea (Nat.le_of_lt heaLt)
                    wcall hext (hl.mkAppSlice_ok H2 (rcAdd1 R rawMk) A1 Δ lps k rRaw
                      (.app (argEs[3]'h3E) aME) data capB argPtrs argEs ea (sz - ea) F m15 _
                      hFr1 hm15 (fun hd0 => absurd hd0 hdataNe) hdFA (hlenP.trans hlenE.symm)
                      (fun i hi => liveExpr_step hle02
                        (reach_trans_sub hre (hdenArgs i (hlenE ▸ hi)).2)
                        (hdenArgs i (hlenE ▸ hi)).1) (by omega)
                      fun r2 H3 m16 hle3 hr20 hr21 => ?_)
                    have hle1_3 : LkHeapLeOn (HeapReach H1 (rcSupp (rcAdd1 R rawMk))) H1 H3 :=
                      lkHeapLeOn_reach_trans hnd1 hR1 hle1_2 hle3
                    dsimp only; by_cases hr2Eq : r2 = 0#64
                    · rw [ite_eq_left hr2Eq]
                      refine wFailH hext hl (hr20 hr2Eq) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
                        fun ec H4 m17 hle4 hm17 => ?_
                      wcall hext (hl.dec_one_ok H4 (rcAdd1 R rawMk) A1 Δ lps k F1 m17 _ hm17
                        fun _ m18 hm18 =>
                          hDecFreeFail false ec H4 m18 (LkHeapLeOn.trans hle1_3 hle4.to_on) hm18)
                    · rw [ite_eq_right hr2Eq]
                      obtain ⟨hm16, hdR2⟩ := hr21 hr2Eq
                      wcall hext (hl.dec_one_ok H3 (rcAdd1 (rcAdd1 R rawMk) r2) A1 Δ lps k F1 m16 _
                        hm16 fun _ m17 hm17 => ?_)
                      have htakeAll : (argEs.drop ea.toNat).take (sz - ea).toNat =
                          argEs.drop (mkPos.toNat + 1) := by
                        rw [heaEq, List.take_of_length_le (by simp [hlenE, hcntEq, heaEq])]
                      exact hDecFreeRet r2 _ _ m17 hle1_3 hm17 (htakeAll ▸ hdR2)
                        (trExprS_mkAppSpine_drop hlenV (mkPos.toNat + 1) htrFA htrArgs) hCoreRed
                  · rw [ite_eq_right hea]
                    have heaGe : sz.toNat ≤ ea.toNat :=
                      (bv64_ult_false_iff ea sz).mp (by cases h : ea.ult sz <;> simp_all)
                    have hdropNil : argVs.drop (mkPos.toNat + 1) = [] :=
                      List.drop_eq_nil_of_le (by omega)
                    rw [hdropNil] at hCoreRed
                    exact hDecFreeRet rRaw _ (.app (argVs[3]'h3V) aM') m15 hle1_2 hm15 hdFA htrFA
                      hCoreRed

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 wRecIsInductConstH
#assert_std3 wRecIsDefEqExtH
#assert_std3 wRecIsPropExtH
#assert_std3 wRecInferExtH
#assert_std3 wRecWhnfMajorH
#assert_std3 MkNullaryOkH
#assert_std3 ExpandEtaOkH
#assert_std3 ToCnstrWhenKOkH
#assert_std3 ToCnstrWhenStructOkH
#assert_std3 reduce_proj_core_deep_wp
#assert_std3 reduce_bin_nat_op_deep_wp
#assert_std3 reduce_pow_deep_wp
#assert_std3 reduce_shiftLeft_deep_wp
#assert_std3 reduce_bin_nat_pred_deep_wp
#assert_std3 reduce_nat_deep_wp
#assert_std3 whnf_core_app_deep_wp
#assert_std3 quot_rec_deep_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpRec
