/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpInst
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Heap-Indexed `UnivHeapDen` `DefEq` WPs & Live-`LkExpr` Non-Vacuity (`UnivTcDefEqStructWpH`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) Wave-B Worker `SF-2c` heap-indexed module:
- `mkTcDefEqStructLowerH_of_concreteHeapCore`: direct `LkLiveHeapInvCoreFramed` + 8 compiled C0
  spec instantiation of `TcDefEqStructLowerH` (ZERO static `toTcDenUnion Reach` union!).
- `isDefEqArgs_liveHeap_realizes` & `isDefEqApp_liveHeap_realizes`: end-to-end heap-indexed
  `leanTcIsDefEqArgsSpec` / `leanTcIsDefEqAppSpec` realizations advancing footprint-scoped
  `LkHeapLeOn S H H'` across recursive `lean__tc_is_def_eq` calls.
- `nonvacuity_tcDefEqStructLowerH`: concrete finite-`Mem 64` inhabitant of `TcDefEqStructLowerH`
  with 3 real live `LkExpr` objects, real compiled `lkObjTagSpec` + `lkCtorGetSpec` +
  `lkTcVecNextCapSpec`, concrete fresh `rc = 1#32` allocation (`H0.insert rFresh oFresh`), and
  concrete freeing (`(H0.insert rFresh oFresh).erase rFresh`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpH

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpInst
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcDefEqStructWpH leaked arch imports: {arch.toList}"

local macro "ecallS" hext:ident h:term : tactic =>
  `(tactic| (refine cExt $hext ($h) (by decide)))

public section
/-- **Heap-Indexed `LkConcreteHeapDen` / `LkLiveHeapInvCoreFramed` Bridge
(`mkTcDefEqStructLowerH_of_concreteHeapCore`):**
Directly constructs `TcDefEqStructLowerH` over heap-indexed `invH H fr Δ lps k m` backed by
`LkLiveHeapInvCoreFramed rt H fr.allocs` and 8 compiled C0 specs (`lkObjTagSpec`, `lkCtorGetSpec`,
`lkTcVecNextCapSpec`, `lkTcU64VecAllocSpec` fresh + grow, `lkTcU64VecFillFwdSpec`,
`lkTcU64VecFreeSpec`, `lkTcObjVecFreeSpec`, `lkTcMkAppSliceSpec`) with ZERO static
`toTcDenUnion Reach` union — fresh `rc = 1` allocations (`H.insert r eo`) and frees (`H.erase r`)
compose without contradiction! -/
theorem mkTcDefEqStructLowerH_of_concreteHeapCore {env lkenv tc rt st pool envP}
    {invH : LkHeapMap → TcFrame → VLCtx → List LkName → Nat → Mem 64 → Prop} {Γext : Env}
    (hInvHeap : ∀ {H fr Δ lps k m}, invH H fr Δ lps k m →
      LkHeapWf H ∧ ∃ Core,
        (LkLiveHeapInvCoreFramed rt H fr.allocs ⋆ (fr.mem ⋆ Core)) m ∧
        ∀ fr' H' m', LkHeapWf H' →
          (LkLiveHeapInvCoreFramed rt H' fr'.allocs ⋆ (fr'.mem ⋆ Core)) m' →
          invH H' fr' Δ lps k m')
    (hTagC0 : ∀ xs m Q X, lkObjTagSpec xs m Q X → Γext "lk_obj_tag" t1 [i32] xs m Q X)
    (hGetC0 : ∀ xs m Q X, lkCtorGetSpec xs m Q X → Γext "lk_ctor_get" [i64, i32] t1 xs m Q X)
    (hNextCapC0 : ∀ xs m Q X, lkTcVecNextCapSpec xs m Q X →
      Γext "lk_tc_vec_next_cap" t2 t1 xs m Q X)
    (hAllocC0 : ∀ xs m Q X, lkTcU64VecAllocSpec xs m Q X →
      Γext "lk_tc_u64_vec_alloc" t3 t1 xs m Q X)
    (hFillC0 : ∀ xs m Q X, lkTcU64VecFillFwdSpec xs m Q X →
      Γext "lk_tc_u64_vec_fill_fwd" t3 t1 xs m Q X)
    (hFreeU64C0 : ∀ xs m Q X, lkTcU64VecFreeSpec xs m Q X →
      Γext "lk_tc_u64_vec_free" t2 [] xs m Q X)
    (hFreeObjC0 : ∀ xs m Q X, lkTcObjVecFreeSpec xs m Q X →
      Γext "lk_tc_obj_vec_free" t3 [] xs m Q X)
    (hMkAppSliceC0 : ∀ xs m Q X, lkTcMkAppSliceSpec xs m Q X →
      Γext "lk_tc_mk_app_slice" t5 t1 xs m Q X)
    (hDecC0 : ∀ {fr : TcFrame} {S : BitVec 64 → Prop} {xs : List (BitVec 64)} {i : Nat}
      (hi : i < xs.length) {H Core m k},
      LkHeapWf H → LiveFootprintH H S → LkLiveObjAtH H xs[i] →
      (∀ (j : Nat) (hj : j < xs.length), i < j → LkLiveObjAtH H xs[j]) →
      (LkLiveHeapInvCoreFramed rt H fr.allocs ⋆ (fr.mem ⋆ Core)) m →
      (∀ r H' m', LkHeapWf H' → LkHeapLeOn S H H' →
        (∀ (j : Nat) (hj : j < xs.length), i < j → LkLiveObjAtH H' xs[j]) →
        (LkLiveHeapInvCoreFramed rt H' fr.allocs ⋆ (fr.mem ⋆ Core)) m' → k r m') →
      lkDecCoreSpec (rt, xs[i], ()) m k (fun _ _ _ _ => False))
    (hIncC0 : ∀ {fr : TcFrame} {H Core m a aE k}, LkHeapWf H → LiveExprIn H a aE →
      (LkLiveHeapInvCoreFramed rt H fr.allocs ⋆ (fr.mem ⋆ Core)) m →
      (∀ H' m', LkHeapWf H' → LkHeapLe H H' →
        (LkLiveHeapInvCoreFramed rt H' fr.allocs ⋆ (fr.mem ⋆ Core)) m' → k () m') →
      lkIncSpec (a, ()) m k (fun _ _ _ _ => False))
    (hMkAppC0 : ∀ {fr : TcFrame} {H Core m f a fE aE k}, LkHeapWf H → LiveExprIn H f fE →
      LiveExprIn H a aE → (LkLiveHeapInvCoreFramed rt H fr.allocs ⋆ (fr.mem ⋆ Core)) m →
      (∀ r H' m', LkHeapWf H' → LkHeapLe H H' → (r ≠ 0#64 → LiveExprIn H' r (.app fE aE)) →
        (LkLiveHeapInvCoreFramed rt H' fr.allocs ⋆ (fr.mem ⋆ Core)) m' → k (r, ()) m') →
      lkExprMkAppSpec (rt, f, a, ()) m k (fun _ _ _ _ => False))
    (hex : UnivHeapTcExtraExternsH env lkenv tc rt st pool envP invH Γext) :
    TcDefEqStructLowerH env lkenv tc rt st pool envP invH Γext :=
  mkTcDefEqStructLowerH_of_univHeap hInvHeap hTagC0 hGetC0 hNextCapC0 hAllocC0 hFillC0 hFreeU64C0
    hFreeObjC0 hMkAppSliceC0 hDecC0 hIncC0 hMkAppC0 hex

private theorem fFailH {env lkenv tc rt st pool envP invH Γext Γc} (hext : ExtSub Γext Γc)
    (hl : TcDefEqStructLowerH env lkenv tc rt st pool envP invH Γext)
    {H fr Δ lps k c e1 e2 nm m cont} (hm : invH H fr Δ lps k m)
    (hcont : ∀ ec m', invH H fr Δ lps k m' → cont ec m') :
    mTcFail Γc tc c e1 e2 nm cont m := by
  dsimp only [mTcFail]
  ecallS hext hl.setErr_ok H fr Δ lps k c e1 e2 nm m _ hm fun m1 hm1 =>
    let ⟨err, R, hme⟩ := hl.inv_err H fr Δ lps k m1 hm1
    ⟨err, R, hme, hcont _ m1 hm1⟩

private theorem fCollectAppArgsH {env lkenv tc rt st pool envP invH Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : TcDefEqStructLowerH env lkenv tc rt st pool envP invH Γext)
    {H frBase Δ lps k e eE m cont} (hm : invH H frBase Δ lps k m) (he : LiveExprIn H e eE)
    (hOom : ∀ m', invH H frBase Δ lps k m' → cont 0#64 0#64 0#64 m')
    (hOk : ∀ data sz hd fnE (argEs : List LkExpr) (argPtrs : List (BitVec 64)) fr' m',
      hd ≠ 0#64 → eE = argEs.foldl .app fnE → (∀ f a, fnE ≠ .app f a) →
      LiveExprIn H hd fnE → sz.toNat = argEs.length → ∀ (hptrs : argPtrs.length = argEs.length),
      8 * argEs.length < 2 ^ 64 →
      (∀ (i : Nat) (hi : i < argEs.length), LiveExprIn H (argPtrs[i]'(by omega)) argEs[i]) →
      (∀ (S : BitVec 64 → Prop), HeapClosed H S → S e →
        S hd ∧ ∀ (i : Nat) (hi : i < argEs.length), S (argPtrs[i]'(by omega))) →
      u64VecFrame frBase data argPtrs fr' → invH H fr' Δ lps k m' →
      cont data sz hd m') :
    collectAppArgsSpec Γc rt e cont m := by
  dsimp only [collectAppArgsSpec]
  ecallS hext hl.getAppNumArgs_ok H frBase Δ lps k e eE m _ hm he fun n m1 hm1 hn => ?_; dsimp only
  obtain ⟨fnE, argEs, heEq, hnoApp, hnLen, hnFit⟩ := hn
  by_cases hn0 : n = 0#64
  · rw [ite_eq_left hn0]
    have hnil : argEs = [] := List.eq_nil_of_length_eq_zero (by rw [← hnLen, hn0]; rfl)
    subst hnil; simp only [List.foldl_nil] at heEq
    have hne : e ≠ 0#64 := hl.denE_ne_zero (hl.inv_heap_wf hm1) he
    exact hOk 0#64 0#64 e fnE [] [] frBase m1 hne heEq hnoApp (heEq ▸ he) rfl rfl (by decide)
      (fun _ hi => absurd hi (Nat.not_lt_zero _))
      (fun _ _ hSe => ⟨hSe, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩)
      (by dsimp [u64VecFrame]; exact ⟨rfl, rfl⟩) hm1
  · rw [ite_eq_right hn0]
    ecallS hext hl.u64VecAlloc_fresh_ok H frBase Δ lps k n m1 _ hm1 (by omega) fun raw m2 h2 => ?_
    dsimp only
    rcases h2 with ⟨rfl, hm2⟩ | ⟨hraw0, hfreshR, capB, old, hcapLe, hcapLt, holdLen, hm2⟩
    · rw [ite_eq_left rfl]; exact hOom m2 hm2
    · rw [ite_eq_right hraw0]
      ecallS hext hl.u64VecFillFwd_ok H frBase Δ lps k e eE fnE argEs raw capB old n m2 _ hfreshR
        hm2 he heEq hnoApp hnLen holdLen hcapLe hcapLt hraw0
        fun hd argPtrs m3 hhd hfnE hptrsLen hptrsDen hcl hm3 => ?_
      have huf : u64VecFrame frBase raw argPtrs
          (frBase.pushAlloc raw capB (u64VecMem raw capB argPtrs)) := by
        dsimp only [u64VecFrame]; rw [ite_eq_right hraw0]
        exact ⟨hfreshR, capB, by omega, hcapLt, rfl⟩
      exact hOk raw n hd fnE argEs argPtrs _ m3 hhd heEq hnoApp hfnE hnLen hptrsLen hnFit
        hptrsDen hcl huf hm3

private theorem fRd64FromU64VecH {env lkenv tc rt st pool envP invH Γext}
    (hl : TcDefEqStructLowerH env lkenv tc rt st pool envP invH Γext)
    {H frBase fr Δ lps k data xs i m cont}
    (huf : u64VecFrame frBase data xs fr) (hm : invH H fr Δ lps k m)
    (hi : i.toNat < xs.length) (hfit : 8 * xs.length < 2 ^ 64)
    (hcont : cont xs[i.toNat] m) :
    mRd64 (data + i * 8#64) cont m := by
  dsimp only [u64VecFrame] at huf
  by_cases hd0 : data = 0#64
  · rw [ite_eq_left hd0] at huf; rcases huf with ⟨rfl, _⟩; cases hi
  · rw [ite_eq_right hd0] at huf
    rcases huf with ⟨_, capB, _, _, rfl⟩
    obtain ⟨Core, hCore, _⟩ := hl.inv_frame_sep hm
    have hsep : (u64VecMem data capB xs ⋆ (frBase.mem ⋆ Core)) m := by
      dsimp only [TcFrame.pushAlloc] at hCore; fperm hCore
    exact u64VecMem_mRd64 hi hfit hsep hcont

private theorem fRd64FromU64VecH_inner {env lkenv tc rt st pool envP invH Γext}
    (hl : TcDefEqStructLowerH env lkenv tc rt st pool envP invH Γext)
    {H frBase fr1 fr2 Δ lps k d1 xs1 d2 xs2 i m cont}
    (h1 : u64VecFrame frBase d1 xs1 fr1) (h2 : u64VecFrame fr1 d2 xs2 fr2)
    (hm : invH H fr2 Δ lps k m) (hi : i.toNat < xs1.length) (hfit : 8 * xs1.length < 2 ^ 64)
    (hcont : cont xs1[i.toNat] m) :
    mRd64 (d1 + i * 8#64) cont m := by
  dsimp only [u64VecFrame] at h1
  by_cases hd1 : d1 = 0#64
  · rw [ite_eq_left hd1] at h1; rcases h1 with ⟨rfl, _⟩; cases hi
  · rw [ite_eq_right hd1] at h1; rcases h1 with ⟨_, cap1, _, _, rfl⟩
    obtain ⟨Core, hCore, _⟩ := hl.inv_frame_sep hm
    dsimp only [u64VecFrame] at h2
    by_cases hd2 : d2 = 0#64
    · rw [ite_eq_left hd2] at h2; rcases h2 with ⟨_, rfl⟩
      have hsep : (u64VecMem d1 cap1 xs1 ⋆ (frBase.mem ⋆ Core)) m := by
        dsimp only [TcFrame.pushAlloc] at hCore; fperm hCore
      exact u64VecMem_mRd64 hi hfit hsep hcont
    · rw [ite_eq_right hd2] at h2; rcases h2 with ⟨_, cap2, _, _, rfl⟩
      have hsep : (u64VecMem d1 cap1 xs1 ⋆ (u64VecMem d2 cap2 xs2 ⋆ frBase.mem ⋆ Core)) m := by
        dsimp only [TcFrame.pushAlloc] at hCore; fperm hCore
      exact u64VecMem_mRd64 hi hfit hsep hcont

/-- **Heap-Indexed Field 5 (`isDefEqArgs_liveHeap_realizes`):**
Direct heap-indexed realization of `leanTcIsDefEqArgsSpec` driven by `TcDefEqStructLowerH`
(`invH H fr Δ lps k m`), advancing footprint-scoped `LkHeapLeOn S H H'` across recursive
`lean__tc_is_def_eq` calls (supporting arbitrary fresh `rc = 1` allocs and freeing `lk_dec`)! -/
theorem isDefEqArgs_liveHeap_realizes {env lkenv tc rt st pool envP invH Γext Γc}
    {H : LkHeapMap} (hm : TcDefEqMeta env lkenv (LiveExprIn H))
    (hl : TcDefEqStructLowerH env lkenv tc rt st pool envP invH Γext)
    (hext : ExtSub Γext Γc)
    {S : BitVec 64 → Prop} {fr k Δ lps t s t' s' A m Q}
    (hinv : invH H fr Δ lps k m) (hS : LiveFootprintH H S) (hSt : S t) (hSs : S s)
    (hsame : SameAppHeadH lps H t s)
    (hdt : denVOfLcH env lkenv lps H Δ t t') (hds : denVOfLcH env lkenv lps H Δ s s')
    (htT : env.HasType lps.length Δ.toVCtx t' A)
    (hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts)
    (hDefEq : ∀ {H0 S0 fr' a b a' b' T m' Q'}, invH H0 fr' Δ lps k m' → LiveFootprintH H0 S0 →
      denVOfLcH env lkenv lps H0 Δ a a' → denVOfLcH env lkenv lps H0 Δ b b' →
      env.HasType lps.length Δ.toVCtx a' T → (∃ Ts, env.HasType lps.length Δ.toVCtx b' Ts) →
      (∀ ok eq err H1 m'', LkHeapLeOn S0 H0 H1 → invH H1 fr' Δ lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ ok eq err H' m', LkHeapLeOn S H H' → invH H' fr Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    leanTcIsDefEqArgsSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  rcases hsame with ⟨nm, ls1, ls2, args1, args2, hd1, hd2, us1, us2, hl1, hl2, heqv⟩
  rcases hdt with ⟨tE, hdT, hlcT, htrT⟩
  rcases hds with ⟨sE, hdS, hlcS, htrS⟩
  have hwf0 := hl.inv_heap_wf hinv
  have htEq : tE = args1.foldl .app (.const nm ls1) := hl.denE_func hwf0 hdT hd1
  have hsEq : sE = args2.foldl .app (.const nm ls2) := hl.denE_func hwf0 hdS hd2
  subst htEq; subst hsEq
  have hloop : ∀ (len : Nat) (a1 a2 : List LkExpr) (Hc : LkHeapMap) (tp sp : BitVec 64)
      (tv sv T : VExpr) (m0 : Mem 64), a1.length = len →
      invH Hc fr Δ lps k m0 → LiveFootprintH Hc S → S tp → S sp →
      LiveExprIn Hc tp (a1.foldl .app (.const nm ls1)) →
      LiveExprIn Hc sp (a2.foldl .app (.const nm ls2)) →
      lkExprLC (a1.foldl .app (.const nm ls1)) → lkExprLC (a2.foldl .app (.const nm ls2)) →
      TrExprS env lkenv lps Δ (a1.foldl .app (.const nm ls1)) tv →
      TrExprS env lkenv lps Δ (a2.foldl .app (.const nm ls2)) sv →
      env.HasType lps.length Δ.toVCtx tv T → (∃ Ts, env.HasType lps.length Δ.toVCtx sv Ts) →
      (∀ ok eq err H' m', LkHeapLeOn S Hc H' → invH H' fr Δ lps k m' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx tv sv T) →
        Q (ok, eq, err, ()) m') →
      leanTcDefEqArgsLoop Γc rt tc Q (len + 1) tp sp m0 := by
    intro len; induction len with
    | zero =>
      intro a1 a2 Hc tp sp tv sv T m0 hlen hm0 _ _ _ hdt0 hds0 _ _ htr1 htr2 hT1 _ hQ0
      cases a1 with
      | cons _ _ => cases hlen
      | nil =>
        simp only [List.foldl_nil] at hdt0 htr1
        dsimp only [leanTcDefEqArgsLoop]
        ecallS hext hl.tag_expr_ok Hc fr Δ lps k tp (.const nm ls1) m0 _ hm0 hdt0 fun m1 hm1 => ?_
        dsimp only [lkExprCtorTag]; rw [ite_eq_right (by decide : ¬ (4#32 : BitVec 32) = 5#32)]
        ecallS hext hl.tag_expr_ok Hc fr Δ lps k tp (.const nm ls1) m1 _ hm1 hdt0 fun m2 hm2 => ?_
        dsimp only [lkExprCtorTag]; rw [ite_eq_left (by decide : (4#32 : BitVec 32) ≠ 5#32)]
        ecallS hext hl.tag_expr_ok Hc fr Δ lps k sp _ m2 _ hm2 hds0 fun m3 hm3 => ?_
        rcases list_snoc_cases a2 with rfl | ⟨init2, x2, rfl, _⟩
        · simp only [List.foldl_nil] at htr2 ⊢
          dsimp only [lkExprCtorTag]
          refine hQ0 true true 0#32 Hc m3 (LkHeapLeOn.refl S Hc) hm3 fun _ _ => ?_
          cases htr1 with
          | const hl1' =>
            cases htr2 with
            | const hl2' =>
              rw [hl1] at hl1'; injection hl1' with hu1; subst hu1
              rw [hl2] at hl2'; injection hl2' with hu2; subst hu2
              have hwf := hl.inv_ctx_wf Hc fr Δ lps k m0 hm0
              obtain ⟨ci, hci, hlu1, hwf1⟩ := hm.const_inv hwf hT1
              have hlu2 : us2.length = ci.uvars := (VLevel.listEquiv_length heqv).symm.trans hlu1
              have hwf2 := (lkLevelsToVLevels_wf hl2).2
              exact hm.defeq_cast_v hwf (.constDF hci hlu1 hlu2 hwf1 hwf2 heqv) hT1
        · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, lkExprCtorTag]
          exact hQ0 true false 0#32 Hc m3 (LkHeapLeOn.refl S Hc) hm3 fun _ hc => by cases hc
    | succ len' ih =>
      intro a1 a2 Hc tp sp tv sv T m0 hlen hm0 hSc hStp hSsp hdt0 hds0 hlc1 hlc2 htr1 htr2
        hT1 hS1 hQ0
      rcases list_snoc_cases a1 with rfl | ⟨init1, x1, rfl, hlen1⟩
      · cases hlen
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at hdt0 hlc1 htr1
      rcases list_snoc_cases a2 with rfl | ⟨init2, x2, rfl, _⟩
      · simp only [List.foldl_nil] at hds0
        dsimp only [leanTcDefEqArgsLoop]
        ecallS hext hl.tag_expr_ok Hc fr Δ lps k tp _ m0 _ hm0 hdt0 fun m1 hm1 => ?_
        dsimp only [lkExprCtorTag]; rw [ite_eq_left rfl]
        ecallS hext hl.tag_expr_ok Hc fr Δ lps k sp _ m1 _ hm1 hds0 fun m2 hm2 => ?_
        dsimp only [lkExprCtorTag]; rw [ite_eq_right (by decide : ¬ (4#32 : BitVec 32) = 5#32)]
        ecallS hext hl.tag_expr_ok Hc fr Δ lps k tp _ m2 _ hm2 hdt0 fun m3 hm3 => ?_
        dsimp only [lkExprCtorTag]; rw [ite_eq_right (by decide : ¬ (5#32 : BitVec 32) ≠ 5#32)]
        exact hQ0 true false 0#32 Hc m3 (LkHeapLeOn.refl S Hc) hm3 fun _ hc => by cases hc
      · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at hds0 hlc2 htr2
        cases htr1 with | @app _ _ _ f1' x1' htrF1 htrX1 =>
        cases htr2 with | @app _ _ _ f2' x2' htrF2 htrX2 =>
        have hwf := hl.inv_ctx_wf Hc fr Δ lps k m0 hm0
        obtain ⟨A1, B1, hf1T, hx1T⟩ := hm.app_inv hwf hT1
        obtain ⟨Ts, hsTs⟩ := hS1
        obtain ⟨A2, B2, hf2T, hx2T⟩ := hm.app_inv hwf hsTs
        obtain ⟨hlcF1, hlcX1⟩ := nat_max_eq_zero (by
          dsimp [lkExprLC, LkExpr.structLooseBVarRange] at hlc1; exact hlc1)
        obtain ⟨hlcF2, hlcX2⟩ := nat_max_eq_zero (by
          dsimp [lkExprLC, LkExpr.structLooseBVarRange] at hlc2; exact hlc2)
        dsimp only [leanTcDefEqArgsLoop]
        ecallS hext hl.tag_expr_ok Hc fr Δ lps k tp _ m0 _ hm0 hdt0 fun m1 hm1 => ?_
        dsimp only [lkExprCtorTag]; rw [ite_eq_left rfl]
        ecallS hext hl.tag_expr_ok Hc fr Δ lps k sp _ m1 _ hm1 hds0 fun m2 hm2 => ?_
        dsimp only [lkExprCtorTag]; rw [ite_eq_left rfl]
        ecallS hext hl.ctorGet_ok Hc fr Δ lps k tp _ 1#32 m2 _ hm2 hdt0 (Or.inr rfl)
          fun ta m3 hm3 _ _ hta _ _ _ _ _ _ _ _ => ?_
        ecallS hext hl.ctorGet_ok Hc fr Δ lps k sp _ 1#32 m3 _ hm3 hds0 (Or.inr rfl)
          fun sa m4 hm4 _ _ hsa _ _ _ _ _ _ _ _ => ?_
        refine cCall_intro (hDefEq hm4 hSc ⟨x1, hta rfl _ _ rfl, hlcX1, htrX1⟩
          ⟨x2, hsa rfl _ _ rfl, hlcX2, htrX2⟩ hx1T ⟨_, hx2T⟩
          fun ok eq err H1 m5 hle1 hm5 heqX => ?_)
        dsimp only; cases ok
        · simp only [↓reduceIte]; exact hQ0 false false err H1 m5 hle1 hm5 fun hc => by cases hc
        · simp only [Bool.true_eq_false, ↓reduceIte]; cases eq
          · simp only [↓reduceIte]; exact hQ0 true false 0#32 H1 m5 hle1 hm5 fun _ hc => by cases hc
          · simp only [Bool.true_eq_false, ↓reduceIte]
            have hxEq : env.IsDefEq lps.length Δ.toVCtx x1' x2' A1 := heqX rfl rfl
            have hS1' := liveFootprintH_mono_on hSc hle1
            have hdt1 := liveExprIn_mono_on hle1 hSc.1 hStp hdt0
            have hds1 := liveExprIn_mono_on hle1 hSc.1 hSsp hds0
            ecallS hext hl.ctorGet_ok H1 fr Δ lps k tp _ 0#32 m5 _ hm5 hdt1 (Or.inl rfl)
              fun tf m6 hm6 hclTf htf _ _ _ _ _ _ _ _ _ => ?_
            ecallS hext hl.ctorGet_ok H1 fr Δ lps k sp _ 0#32 m6 _ hm6 hds1 (Or.inl rfl)
              fun sf m7 hm7 hclSf hsf _ _ _ _ _ _ _ _ _ => ?_
            exact ih init1 init2 H1 tf sf f1' f2' (.forallE A1 B1) m7 (by omega) hm7 hS1'
              (hclTf S hS1'.1 hStp) (hclSf S hS1'.1 hSsp) (htf rfl _ _ rfl) (hsf rfl _ _ rfl)
              hlcF1 hlcF2 htrF1 htrF2 hf1T ⟨_, hf2T⟩
              fun ok2 eq2 err2 H2 m8 hle2 hm8 hfEq =>
                hQ0 ok2 eq2 err2 H2 m8 (LkHeapLeOn.trans hle1 hle2) hm8 fun hok2 heq2 =>
                  hm.defeq_cast_v hwf (.appDF (hfEq hok2 heq2) hxEq) hT1
  exact ⟨args1.length + 1,
    hloop args1.length args1 args2 H t s t' s' A m rfl hinv hS hSt hSs hd1 hd2 hlcT hlcS
      htrT htrS htT hsT hQ⟩

/-- **Heap-Indexed Field 4 (`isDefEqApp_liveHeap_realizes`):**
Direct heap-indexed realization of `leanTcIsDefEqAppSpec` driven by `TcDefEqStructLowerH`
(`invH H fr Δ lps k m`), collecting both app spines into `TcFrame` scratch `u64VecMem`s and
advancing footprint-scoped `LkHeapLeOn S H H'` across every recursive `lean__tc_is_def_eq` call! -/
theorem isDefEqApp_liveHeap_realizes {env lkenv tc rt st pool envP invH Γext Γc}
    {H : LkHeapMap} (hm : TcDefEqMeta env lkenv (LiveExprIn H))
    (hl : TcDefEqStructLowerH env lkenv tc rt st pool envP invH Γext)
    (hext : ExtSub Γext Γc)
    {S : BitVec 64 → Prop} {fr k Δ lps t s t' s' A m Q}
    (hinv : invH H fr Δ lps k m) (hS : LiveFootprintH H S) (hSt : S t) (hSs : S s)
    (hdt : denVOfLcH env lkenv lps H Δ t t') (hds : denVOfLcH env lkenv lps H Δ s s')
    (htT : env.HasType lps.length Δ.toVCtx t' A)
    (hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts)
    (hDefEq : ∀ {H0 S0 fr' a b a' b' T m' Q'}, invH H0 fr' Δ lps k m' → LiveFootprintH H0 S0 →
      denVOfLcH env lkenv lps H0 Δ a a' → denVOfLcH env lkenv lps H0 Δ b b' →
      env.HasType lps.length Δ.toVCtx a' T → (∃ Ts, env.HasType lps.length Δ.toVCtx b' Ts) →
      (∀ ok eq err H1 m'', LkHeapLeOn S0 H0 H1 → invH H1 fr' Δ lps k m'' →
        (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx a' b' T) →
        Q' (ok, eq, err, ()) m'') →
      Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, a, b, ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ ok eq err H' m', LkHeapLeOn S H H' → invH H' fr Δ lps k m' →
      (ok = true → eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    leanTcIsDefEqAppSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  rcases hdt with ⟨tE, hdT, hlcT, htrT⟩
  rcases hds with ⟨sE, hdS, hlcS, htrS⟩
  dsimp only [leanTcIsDefEqAppSpec]
  ecallS hext hl.tag_expr_ok H fr Δ lps k t tE m _ hinv hdT fun m1 hm1 => ?_; dsimp only
  by_cases htt : lkExprCtorTag tE ≠ 5#32
  · rw [ite_eq_left htt]
    exact hQ true false 0#32 H m1 (LkHeapLeOn.refl S H) hm1 fun _ hc => by cases hc
  rw [ite_eq_right htt]
  ecallS hext hl.tag_expr_ok H fr Δ lps k s sE m1 _ hm1 hdS fun m2 hm2 => ?_; dsimp only
  by_cases hts : lkExprCtorTag sE ≠ 5#32
  · rw [ite_eq_left hts]
    exact hQ true false 0#32 H m2 (LkHeapLeOn.refl S H) hm2 fun _ hc => by cases hc
  rw [ite_eq_right hts]
  refine fCollectAppArgsH hext hl hm2 hdT
    (fun m3 hm3 => by
      rw [ite_eq_left rfl]
      refine fFailH hext hl hm3 fun ec m4 hm4 => ?_
      ecallS hext hl.u64VecFree_ok H fr fr Δ lps k 0#64 [] m4 _
        (by dsimp [u64VecFrame]; exact ⟨rfl, rfl⟩) hm4 fun m5 hm5 => ?_
      ecallS hext hl.u64VecFree_ok H fr fr Δ lps k 0#64 [] m5 _
        (by dsimp [u64VecFrame]; exact ⟨rfl, rfl⟩) hm5 fun m6 hm6 =>
          hQ false false ec H m6 (LkHeapLeOn.refl S H) hm6 fun hc => by cases hc)
    fun tData tSz tFn tFnE tArgEs tPtrs fr1 m3 htFn0 htEq _ hdTFn htSzLen htPtrsLen htFit
      htPtrsDen hclT hufT hm3 => ?_
  rw [ite_eq_right htFn0]
  have hfreeBoth : ∀ Hc sData sPtrs fr2 res m',
      LkHeapLeOn S H Hc → u64VecFrame fr1 sData sPtrs fr2 → invH Hc fr2 Δ lps k m' →
      (res.1 = true → res.2.1 = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, sData, ())
        (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, tData, ()) (fun m'' => Q res m'')) m' := by
    intro Hc sData sPtrs fr2 ⟨ok, eq, err, ⟨⟩⟩ m' hle hufS hm' hres
    ecallS hext hl.u64VecFree_ok Hc fr1 fr2 Δ lps k sData sPtrs m' _ hufS hm' fun m1' hm1' => ?_
    ecallS hext hl.u64VecFree_ok Hc fr fr1 Δ lps k tData tPtrs m1' _ hufT hm1' fun m2' hm2' =>
      hQ ok eq err Hc m2' hle hm2' hres
  refine fCollectAppArgsH hext hl hm3 hdS
    (fun m4 hm4 => by
      rw [ite_eq_left rfl]
      refine fFailH hext hl hm4 fun ec m5 hm5 =>
        hfreeBoth H 0#64 [] fr1 (false, false, ec, ()) m5 (LkHeapLeOn.refl S H)
          (by dsimp [u64VecFrame]; exact ⟨rfl, rfl⟩) hm5 fun hc => by cases hc)
    fun sData sSz sFn sFnE sArgEs sPtrs fr2 m4 hsFn0 hsEq _ hdSFn hsSzLen hsPtrsLen hsFit
      hsPtrsDen hclS hufS hm4 => ?_
  rw [ite_eq_right hsFn0]
  subst htEq; subst hsEq
  obtain ⟨hlcTFn, hlcTArgs⟩ := lkExprLC_foldl_app hlcT
  obtain ⟨hlcSFn, hlcSArgs⟩ := lkExprLC_foldl_app hlcS
  obtain ⟨tFn', tArgVs, htVLen, htApps, htrTFn, htrTArgs⟩ := trExprS_foldl_app_inv htrT
  obtain ⟨sFn', sArgVs, hsVLen, hsApps, htrSFn, htrSArgs⟩ := trExprS_foldl_app_inv htrS
  have hwf := hl.inv_ctx_wf H fr2 Δ lps k m4 hm4
  obtain ⟨⟨Tfn, hTFnT⟩, hTArgsInv⟩ := apps_hasType_inv hm hwf (htApps ▸ htT)
  obtain ⟨Ts, hsTs⟩ := hsT
  obtain ⟨⟨Sfn, hSFnT⟩, hSArgsInv⟩ := apps_hasType_inv hm hwf (hsApps ▸ hsTs)
  obtain ⟨_, hStPtrs⟩ := hclT S hS.1 hSt
  obtain ⟨_, hSsPtrs⟩ := hclS S hS.1 hSs
  refine cCall_intro (hDefEq hm4 hS ⟨tFnE, hdTFn, hlcTFn, htrTFn⟩ ⟨sFnE, hdSFn, hlcSFn, htrSFn⟩
    hTFnT ⟨Sfn, hSFnT⟩ fun okF feq errF H1 m5 hle1 hm5 hFnEq => ?_)
  dsimp only; cases okF
  · simp only [↓reduceIte]
    exact hfreeBoth H1 sData sPtrs fr2 _ m5 hle1 hufS hm5 fun hc => by cases hc
  simp only [Bool.true_eq_false, ↓reduceIte]; cases feq
  · simp only [↓reduceIte]
    exact hfreeBoth H1 sData sPtrs fr2 _ m5 hle1 hufS hm5 fun _ hc => by cases hc
  simp only [Bool.true_eq_false, ↓reduceIte]
  by_cases hszNe : tSz ≠ sSz
  · rw [ite_eq_left hszNe]
    exact hfreeBoth H1 sData sPtrs fr2 _ m5 hle1 hufS hm5 fun _ hc => by cases hc
  rw [ite_eq_right hszNe]
  have hszEq : tSz = sSz := Decidable.of_not_not hszNe
  have hlenEq : tArgEs.length = sArgEs.length := by rw [← htSzLen, ← hsSzLen, hszEq]
  have hloop : ∀ (rem : Nat) (i : BitVec 64) (Hc : LkHeapMap) (mCur : Mem 64) (Ti : VExpr),
      i.toNat + rem = tArgEs.length → LkHeapLeOn S H Hc → invH Hc fr2 Δ lps k mCur →
      env.IsDefEq lps.length Δ.toVCtx (VExpr.apps tFn' (tArgVs.take i.toNat))
        (VExpr.apps sFn' (sArgVs.take i.toNat)) Ti →
      leanTcDefEqAppLoop Γc rt tc tData tSz sData
        (fun res m' => cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, sData, ())
          (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, tData, ()) (fun m'' => Q res m'')) m')
        (rem + 1) i mCur := by
    intro rem; induction rem with
    | zero =>
      intro i Hc mCur Ti hi hleC hmC hPref
      dsimp only [leanTcDefEqAppLoop]
      have hge : i.ult tSz = false := by simp only [BitVec.ult, decide_eq_false_iff_not]; omega
      rw [ite_eq_right (by rw [hge]; decide)]
      refine hfreeBoth Hc sData sPtrs fr2 (true, true, 0#32, ()) mCur hleC hufS hmC fun _ _ => ?_
      have hiT : tArgVs.take i.toNat = tArgVs := List.take_of_length_le (by omega)
      have hiS : sArgVs.take i.toNat = sArgVs := List.take_of_length_le (by omega)
      rw [hiT, hiS, ← htApps, ← hsApps] at hPref
      exact hm.defeq_cast_v hwf hPref htT
    | succ rem' ih =>
      intro i Hc mCur Ti hi hleC hmC hPref
      dsimp only [leanTcDefEqAppLoop]
      have hlt : i.toNat < tArgEs.length := by omega
      have hult : i.ult tSz = true := by simp only [BitVec.ult, decide_eq_true_eq]; omega
      rw [ite_eq_left hult]
      refine fRd64FromU64VecH_inner hl hufT hufS hmC (by omega) (by omega) ?_
      refine fRd64FromU64VecH hl hufS hmC (by omega) (by omega) ?_
      obtain ⟨Ai, Bi, hPrefT, hArgT⟩ := hTArgsInv i.toNat (by omega)
      obtain ⟨_, _, _, hArgS⟩ := hSArgsInv i.toNat (by omega)
      obtain ⟨tvi, htvi, htrTAi⟩ := htrTArgs i.toNat hlt
      obtain ⟨svi, hsvi, htrSAi⟩ := htrSArgs i.toNat (by omega)
      have htviEq : tvi = tArgVs[i.toNat]'(by omega) := by
        rw [List.getElem?_eq_getElem (by omega)] at htvi; exact (Option.some.inj htvi).symm
      have hsviEq : svi = sArgVs[i.toNat]'(by omega) := by
        rw [List.getElem?_eq_getElem (by omega)] at hsvi; exact (Option.some.inj hsvi).symm
      subst htviEq; subst hsviEq
      have hPrefCast : env.IsDefEq lps.length Δ.toVCtx (VExpr.apps tFn' (tArgVs.take i.toNat))
          (VExpr.apps sFn' (sArgVs.take i.toNat)) (.forallE Ai Bi) :=
        hm.defeq_cast_v hwf hPref hPrefT
      have htdC : LiveExprIn Hc (tPtrs[i.toNat]'(by omega)) tArgEs[i.toNat] :=
        liveExprIn_mono_on hleC hS.1 (hStPtrs i.toNat hlt) (htPtrsDen i.toNat hlt)
      have hsdC : LiveExprIn Hc (sPtrs[i.toNat]'(by omega)) (sArgEs[i.toNat]'(by omega)) :=
        liveExprIn_mono_on hleC hS.1 (hSsPtrs i.toNat (by omega)) (hsPtrsDen i.toNat (by omega))
      refine cCall_intro (hDefEq hmC (liveFootprintH_mono_on hS hleC)
        ⟨tArgEs[i.toNat], htdC, hlcTArgs _ (List.getElem_mem hlt), htrTAi⟩
        ⟨sArgEs[i.toNat]'(by omega), hsdC, hlcSArgs _ (List.getElem_mem (by omega)), htrSAi⟩
        hArgT ⟨_, hArgS⟩ fun okA aeq errA Hnext mNext hleN hmNext hArgEq => ?_)
      have hleTot : LkHeapLeOn S H Hnext := LkHeapLeOn.trans hleC hleN
      dsimp only; cases okA
      · simp only [↓reduceIte]
        exact hfreeBoth Hnext sData sPtrs fr2 _ mNext hleTot hufS hmNext fun hc => by cases hc
      simp only [Bool.true_eq_false, ↓reduceIte]; cases aeq
      · simp only [↓reduceIte]
        exact hfreeBoth Hnext sData sPtrs fr2 _ mNext hleTot hufS hmNext fun _ hc => by cases hc
      simp only [Bool.true_eq_false, ↓reduceIte]
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hNextEq : env.IsDefEq lps.length Δ.toVCtx
          (VExpr.apps tFn' (tArgVs.take (i + 1#64).toNat))
          (VExpr.apps sFn' (sArgVs.take (i + 1#64).toNat))
          (Bi.inst (tArgVs[i.toNat]'(by omega))) := by
        rw [hi1, List.take_succ_eq_append_getElem (by omega),
          List.take_succ_eq_append_getElem (by omega), VExpr.apps_append, VExpr.apps_append]
        exact .appDF hPrefCast (hArgEq rfl rfl)
      exact ih (i + 1#64) Hnext mNext _ (by omega) hleTot hmNext hNextEq
  exact ⟨tArgEs.length + 1, hloop tArgEs.length 0#64 H1 m5 Tfn (by simp) hle1 hm5
    (by simpa [VExpr.apps] using hFnEq rfl rfl)⟩

private theorem bytes_split_append_wp (p : BitVec 64) (bs1 bs2 : List UInt8)
    (hfit : bs1.length + bs2.length ≤ 2 ^ 64) (m : Mem 64) :
    bytes p (bs1 ++ bs2) m ↔ (bytes p bs1 ⋆ bytes (p + BitVec.ofNat 64 bs1.length) bs2) m := by
  rw [bytes, List.At_append bs1 bs2 p hfit]
  constructor
  · intro heq
    exact sep_iff.mpr ⟨bs1.At p, bs2.At (p + BitVec.ofNat 64 bs1.length), heq,
      List.disjoint_At_append bs1 bs2 p hfit, rfl, rfl⟩
  · intro hsep; obtain ⟨m1, m2, rfl, _, h1, h2⟩ := sep_iff.mp hsep
    have h1' : m1 = bs1.At p := h1.symm
    have h2' : m2 = bs2.At (p + BitVec.ofNat 64 bs1.length) := h2.symm
    subst h1'; subst h2'; rfl

private theorem array64_iff_bytes64_wp (p : BitVec 64) (xs : List (BitVec 64))
    (hfit : 8 * xs.length ≤ 2 ^ 64) (m : Mem 64) :
    array64 p xs m ↔ bytes p (bytes64 xs) m := by
  induction xs generalizing p m with
  | nil =>
    simp only [array64_nil, bytes64, List.flatMap_nil, bytes, emp_iff, list_At_nil_eq_empty]
    exact ⟨Eq.symm, Eq.symm⟩
  | cons x rest ih =>
    have hfitR : 8 * rest.length ≤ 2 ^ 64 := by simp at hfit; omega
    have hlen : (Int.toBytes 8 x.toInt).length + (bytes64 rest).length ≤ 2 ^ 64 := by
      rw [Int.toBytes_length, bytes64_length]; simp at hfit; omega
    have hb : bytes64 (x :: rest) = Int.toBytes 8 x.toInt ++ bytes64 rest := rfl
    rw [array64_cons, hb, bytes, List.At_append _ _ p hlen, Int.toBytes_length]
    constructor
    · intro hsep; obtain ⟨m1, m2, rfl, _, h1, h2⟩ := sep_iff.mp hsep
      have h1' : m1 = (Int.toBytes 8 x.toInt).At p := by simpa [cell64, cell, bytes] using h1.symm
      have h2' : m2 = (bytes64 rest).At (p + 8#64) := ((ih (p + 8#64) hfitR m2).mp h2).symm
      subst h1'; subst h2'; rfl
    · intro heq
      have hd := List.disjoint_At_append (Int.toBytes 8 x.toInt) (bytes64 rest) p hlen
      rw [Int.toBytes_length] at hd
      refine sep_iff.mpr ⟨(Int.toBytes 8 x.toInt).At p, (bytes64 rest).At (p + 8#64), heq, hd,
        ?_, (ih (p + 8#64) hfitR _).mpr rfl⟩
      show (Int.toBytes 8 x.toInt).At p = (Int.toBytes 8 x.toInt).At p; rfl

private theorem ctorObj_atPtr_wp {p : BitVec 64} {hdr : LeanObjHdr}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (hfit : 8 + objs.length * 8 + sc.length ≤ 2 ^ 64) :
    let o : LkHeapObj :=
      { hdr := hdr, cap := 8 + objs.length * 8 + sc.length, pay := .ctor objs sc }
    let bs : List UInt8 := LeanObjHdr.bytesRep.toBytes hdr ++ (bytes64 objs ++ sc)
    o.atPtr p (bs.At p) := by
  intro o bs
  have h1 : (LeanObjHdr.bytesRep.toBytes hdr).length = 8 := LeanObjHdr.bytesRep.toBytes_length hdr
  have h2 : (bytes64 objs).length = 8 * objs.length := bytes64_length objs
  have hfit1 : (LeanObjHdr.bytesRep.toBytes hdr).length + (bytes64 objs ++ sc).length ≤ 2 ^ 64 := by
    simp only [List.length_append, h1, h2]; omega
  have hsp1 := (bytes_split_append_wp p (LeanObjHdr.bytesRep.toBytes hdr) (bytes64 objs ++ sc) hfit1
    (bs.At p)).mp rfl
  rw [h1] at hsp1
  have hsp2 : (bytes p (LeanObjHdr.bytesRep.toBytes hdr) ⋆
      (bytes (p + 8#64) (bytes64 objs) ⋆ bytes (p + 8#64 + BitVec.ofNat 64 (8 * objs.length)) sc))
      (bs.At p) :=
    sep_mono_r (fun m' hm' => by
      have h := (bytes_split_append_wp (p + 8#64) (bytes64 objs) sc (by rw [h2]; omega) m').mp hm'
      rwa [h2] at h) hsp1
  have haddr : p + 8#64 + BitVec.ofNat 64 (8 * objs.length) =
      p + BitVec.ofNat 64 (8 + objs.length * 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (8#64 : BitVec 64).toNat = 8 from rfl]
    omega
  have hstep : (LeanObjHdr.bytesRep.atPtr p hdr ⋆
      (array64 (p + 8#64) objs ⋆ bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc))
      (bs.At p) := by
    refine sep_mono (fun _ h => by rwa [LeanObjHdr.bytesRep.atPtr_eq_bytes]) (sep_mono_r ?_ hsp2)
    intro m' hm'
    refine sep_mono (fun _ h => (array64_iff_bytes64_wp (p + 8#64) objs (by omega) _).mpr h) ?_
    rwa [haddr] at hm'
  dsimp only [o, LkHeapObj.atPtr, LkObjPayload.atPtr]
  rw [Nat.sub_self, region_zero, sep_emp]; fperm hstep

private theorem lkHeapObjsMem_focus_wp {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
    (hp : H p = some o) :
    ∀ (addrs : List (BitVec 64)) (F : Mem 64 → Prop) (m : Mem 64),
      p ∈ addrs → (lkHeapObjsMem H addrs ⋆ F) m → ∃ R, (o.atPtr p ⋆ R) m := by
  intro addrs; induction addrs with
  | nil => intro _ _ h; cases h
  | cons q qs ih =>
    intro F m hmem hm; dsimp only [lkHeapObjsMem] at hm
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [hp] at hm; exact ⟨lkHeapObjsMem H qs ⋆ F, by fperm hm⟩
    · refine ih _ m hmem' (by fperm hm)

private theorem liveExprIn_heap_some_wp {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) : ∃ o, H p = some o := by
  have hc : ∀ {t os sc}, LkTwoZoneCtor H LkPersistMap.empty p t os sc → ∃ o, H p = some o :=
    fun ⟨_, _, h⟩ => h.elim (fun ⟨o, ho, _⟩ => ⟨o, ho⟩) (fun ⟨_, hp, _⟩ => by cases hp)
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases he with ⟨_, h, _⟩; exact hc h
  | const _ _ | app _ _ | mdata _ _ => rcases he with ⟨_, _, h, _⟩; exact hc h
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases he with ⟨_, _, _, h, _⟩; exact hc h
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, h, _⟩; exact hc h

private theorem nonvacuity_tcDefEqStructLowerH_mem :
    let tc : BitVec 64 := 0x1000#64
    let st : BitVec 64 := 0x1050#64
    let rt : BitVec 64 := 0x3000#64
    let pool : BitVec 64 := 0x4000#64
    let envP : BitVec 64 := 0x5000#64
    let p0 : BitVec 64 := 0x2000#64
    let p1 : BitVec 64 := 0x2020#64
    let pApp : BitVec 64 := 0x2040#64
    let rFresh : BitVec 64 := 0x2080#64
    let o0 : LkHeapObj :=
      { hdr := lkMkCtorHdr 0 1 8, cap := 24,
        pay := .ctor [lkBox 0#64] (scalarToBytes i64 (LkExpr.bvar 0).data) }
    let o1 : LkHeapObj :=
      { hdr := lkMkCtorHdr 0 1 8, cap := 24,
        pay := .ctor [lkBox 1#64] (scalarToBytes i64 (LkExpr.bvar 1).data) }
    let oApp : LkHeapObj :=
      { hdr := lkMkCtorHdr 5 2 8, cap := 32,
        pay := .ctor [p0, p1] (scalarToBytes i64 (LkExpr.app (.bvar 0) (.bvar 1)).data) }
    let oFresh : LkHeapObj :=
      { hdr := lkMkCtorHdr 0 1 8, cap := 24,
        pay := .ctor [lkBox 2#64] (scalarToBytes i64 (LkExpr.bvar 2).data) }
    let H0 : LkHeapMap := ((LkHeapMap.empty.insert p0 o0).insert p1 o1).insert pApp oApp
    let H1 : LkHeapMap := H0.insert rFresh oFresh
    let Core0 : Mem 64 → Prop :=
      cell64 tc st ⋆ cell64 (tc + 8#64) 1#64 ⋆ cell64 (tc + 16#64) 0#64 ⋆
      bytes (tc + 24#64) (List.replicate 48 0) ⋆ cell (t := i32) (tc + 72#64) 0#32 ⋆
      bytes (tc + 76#64) (List.replicate 4 0) ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
      cell64 (st + 16#64) envP
    ∃ m0 m1 : Mem 64,
      (Core0 ⋆ lkHeapObjsMem H0 [p0, p1, pApp]) m0 ∧
      (Core0 ⋆ lkHeapObjsMem H1 [p0, p1, pApp, rFresh]) m1 := by
  intro tc st rt pool envP p0 p1 pApp rFresh o0 o1 oApp oFresh H0 H1 Core0
  have h0e : H0 p0 = some o0 := by simp [H0, LkHeapMap.insert, p0, p1, pApp]
  have h1e : H0 p1 = some o1 := by simp [H0, LkHeapMap.insert, p0, p1, pApp]
  have hAe : H0 pApp = some oApp := by simp [H0, LkHeapMap.insert, p0, p1, pApp]
  have h1_p0 : H1 p0 = some o0 := by simp [H1, LkHeapMap.insert, rFresh, p0, h0e]
  have h1_p1 : H1 p1 = some o1 := by simp [H1, LkHeapMap.insert, rFresh, p1, h1e]
  have h1_pA : H1 pApp = some oApp := by simp [H1, LkHeapMap.insert, rFresh, pApp, hAe]
  have h1_rF : H1 rFresh = some oFresh := by simp [H1, LkHeapMap.insert]
  let bC : List UInt8 :=
    Int.toBytes 8 st.toInt ++ (Int.toBytes 8 (1#64 : BitVec 64).toInt ++
    (Int.toBytes 8 (0#64 : BitVec 64).toInt ++ (List.replicate 48 0 ++
    (Int.toBytes 4 (0#32 : BitVec 32).toInt ++ (List.replicate 4 0 ++
    (Int.toBytes 8 rt.toInt ++ (Int.toBytes 8 pool.toInt ++ Int.toBytes 8 envP.toInt)))))))
  let bs0 : List UInt8 := LeanObjHdr.bytesRep.toBytes o0.hdr ++
    (bytes64 [lkBox 0#64] ++ scalarToBytes i64 (LkExpr.bvar 0).data)
  let bs1 : List UInt8 := LeanObjHdr.bytesRep.toBytes o1.hdr ++
    (bytes64 [lkBox 1#64] ++ scalarToBytes i64 (LkExpr.bvar 1).data)
  let bsA : List UInt8 := LeanObjHdr.bytesRep.toBytes oApp.hdr ++
    (bytes64 [p0, p1] ++ scalarToBytes i64 (LkExpr.app (.bvar 0) (.bvar 1)).data)
  let bsF : List UInt8 := LeanObjHdr.bytesRep.toBytes oFresh.hdr ++
    (bytes64 [lkBox 2#64] ++ scalarToBytes i64 (LkExpr.bvar 2).data)
  let gap : List UInt8 := List.replicate (0x2000 - 0x1068) 0
  let pad8 : List UInt8 := List.replicate 8 0
  let pad32 : List UInt8 := List.replicate 32 0
  let bsFull : List UInt8 := bC ++ (gap ++ (bs0 ++ (pad8 ++ (bs1 ++ (pad8 ++
    (bsA ++ (pad32 ++ bsF)))))))
  have hstep : ∀ {p : BitVec 64} {a b : List UInt8} {P : Mem 64 → Prop} {m : Mem 64},
      a.length + b.length ≤ 2 ^ 64 → bytes p (a ++ b) m →
      (∀ m', bytes (p + BitVec.ofNat 64 a.length) b m' → P m') → (bytes p a ⋆ P) m :=
    fun hfit h1 h2 => sep_mono_r h2 ((bytes_split_append_wp _ _ _ hfit _).mp h1)
  have hCoreC : Core0 (bC.At tc) := by
    have h0 : bytes tc bC (bC.At tc) := rfl
    have hR : (cell64 tc st ⋆ (cell64 (tc + 8#64) 1#64 ⋆ (cell64 (tc + 16#64) 0#64 ⋆
        (bytes (tc + 24#64) (List.replicate 48 0) ⋆ (cell (t := i32) (tc + 72#64) 0#32 ⋆
        (bytes (tc + 76#64) (List.replicate 4 0) ⋆ (cell64 st rt ⋆ (cell64 (st + 8#64) pool ⋆
        cell64 (st + 16#64) envP)))))))) (bC.At tc) := by
      refine sep_mono (fun _ h => h) (hstep (by decide) h0 fun m1 hm1 => ?_)
      rw [show tc + BitVec.ofNat 64 (Int.toBytes 8 st.toInt).length = tc + 8#64 by decide] at hm1
      refine sep_mono (fun _ h => h) (hstep (by decide) hm1 fun m2 hm2 => ?_)
      rw [show tc + 8#64 + BitVec.ofNat 64 (Int.toBytes 8 (1#64 : BitVec 64).toInt).length =
        tc + 16#64 by decide] at hm2
      refine sep_mono (fun _ h => h) (hstep (by decide) hm2 fun m3 hm3 => ?_)
      rw [show tc + 16#64 + BitVec.ofNat 64 (Int.toBytes 8 (0#64 : BitVec 64).toInt).length =
        tc + 24#64 by decide] at hm3
      refine hstep (by decide) hm3 fun m4 hm4 => ?_
      rw [show tc + 24#64 + BitVec.ofNat 64 (List.replicate 48 (0 : UInt8)).length =
        tc + 72#64 by decide] at hm4
      have hcell32 : ∀ m, bytes (tc + 72#64) (Int.toBytes 4 (0#32 : BitVec 32).toInt) m →
          cell (t := i32) (tc + 72#64) 0#32 m := fun _ h => h
      refine sep_mono hcell32 (hstep (by decide) hm4 fun m5 hm5 => ?_)
      rw [show tc + 72#64 + BitVec.ofNat 64 (Int.toBytes 4 (0#32 : BitVec 32).toInt).length =
        tc + 76#64 by decide] at hm5
      refine hstep (by decide) hm5 fun m6 hm6 => ?_
      rw [show tc + 76#64 + BitVec.ofNat 64 (List.replicate 4 (0 : UInt8)).length =
        st by decide] at hm6
      refine sep_mono (fun _ h => h) (hstep (by decide) hm6 fun m7 hm7 => ?_)
      rw [show st + BitVec.ofNat 64 (Int.toBytes 8 rt.toInt).length = st + 8#64 by decide] at hm7
      refine sep_mono (fun _ h => h) (hstep (by decide) hm7 fun m8 hm8 => ?_)
      rw [show st + 8#64 + BitVec.ofNat 64 (Int.toBytes 8 pool.toInt).length =
        st + 16#64 by decide] at hm8; exact hm8
    dsimp only [Core0]; fperm hR
  have hbC : bC.length = 104 := by decide
  have hb0 : bs0.length = 24 := by
    simp [bs0, LeanObjHdr.bytesRep.toBytes_length, bytes64_length, scalarToBytes,
      Int.toBytes_length]; rfl
  have hb1 : bs1.length = 24 := by
    simp [bs1, LeanObjHdr.bytesRep.toBytes_length, bytes64_length, scalarToBytes,
      Int.toBytes_length]; rfl
  have hbA : bsA.length = 32 := by
    simp [bsA, LeanObjHdr.bytesRep.toBytes_length, bytes64_length, scalarToBytes,
      Int.toBytes_length]; rfl
  have hbF : bsF.length = 24 := by
    simp [bsF, LeanObjHdr.bytesRep.toBytes_length, bytes64_length, scalarToBytes,
      Int.toBytes_length]; rfl
  have hgap : gap.length = 0x2000 - 0x1068 := List.length_replicate
  have hpad8 : pad8.length = 8 := List.length_replicate
  have hpad32 : pad32.length = 32 := List.length_replicate
  have ho0 : o0.atPtr p0 (bs0.At p0) := ctorObj_atPtr_wp (by decide)
  have ho1 : o1.atPtr p1 (bs1.At p1) := ctorObj_atPtr_wp (by decide)
  have hoA : oApp.atPtr pApp (bsA.At pApp) := ctorObj_atPtr_wp (by decide)
  have hoF : oFresh.atPtr rFresh (bsF.At rFresh) := ctorObj_atPtr_wp (by decide)
  have hAll : (Core0 ⋆ (bytes (tc + 104#64) gap ⋆ (o0.atPtr p0 ⋆ (bytes (p0 + 24#64) pad8 ⋆
      (o1.atPtr p1 ⋆ (bytes (p1 + 24#64) pad8 ⋆ (oApp.atPtr pApp ⋆
      (bytes (pApp + 32#64) pad32 ⋆ oFresh.atPtr rFresh)))))))) (bsFull.At tc) := by
    refine sep_mono (fun _ h => by simpa [bytes] using h.symm ▸ hCoreC)
      (hstep (by
        simp only [List.length_append, hbC, hb0, hb1, hbA, hbF, hgap, hpad8, hpad32]; omega)
        rfl fun m1 hm1 => ?_)
    rw [show tc + BitVec.ofNat 64 bC.length = tc + 104#64 by rw [hbC]] at hm1
    refine hstep (by simp only [List.length_append, hb0, hb1, hbA, hbF, hgap, hpad8, hpad32]; omega)
      hm1 fun m2 hm2 => ?_
    rw [show tc + 104#64 + BitVec.ofNat 64 gap.length = p0 by rw [hgap]; decide] at hm2
    refine sep_mono (fun _ h => by simpa [bytes] using h.symm ▸ ho0)
      (hstep (by simp only [List.length_append, hb0, hb1, hbA, hbF, hpad8, hpad32]; omega)
        hm2 fun m3 hm3 => ?_)
    rw [show p0 + BitVec.ofNat 64 bs0.length = p0 + 24#64 by rw [hb0]] at hm3
    refine hstep (by simp only [List.length_append, hb1, hbA, hbF, hpad8, hpad32]; omega)
      hm3 fun m4 hm4 => ?_
    rw [show p0 + 24#64 + BitVec.ofNat 64 pad8.length = p1 by rw [hpad8]; decide] at hm4
    refine sep_mono (fun _ h => by simpa [bytes] using h.symm ▸ ho1)
      (hstep (by simp only [List.length_append, hb1, hbA, hbF, hpad8, hpad32]; omega)
        hm4 fun m5 hm5 => ?_)
    rw [show p1 + BitVec.ofNat 64 bs1.length = p1 + 24#64 by rw [hb1]] at hm5
    refine hstep (by simp only [List.length_append, hbA, hbF, hpad8, hpad32]; omega)
      hm5 fun m6 hm6 => ?_
    rw [show p1 + 24#64 + BitVec.ofNat 64 pad8.length = pApp by rw [hpad8]; decide] at hm6
    refine sep_mono (fun _ h => by simpa [bytes] using h.symm ▸ hoA)
      (hstep (by simp only [List.length_append, hbA, hbF, hpad32]; omega) hm6 fun m7 hm7 => ?_)
    rw [show pApp + BitVec.ofNat 64 bsA.length = pApp + 32#64 by rw [hbA]] at hm7
    refine hstep (by simp only [hbF, hpad32]; omega) hm7 fun m8 hm8 => ?_
    rw [show pApp + 32#64 + BitVec.ofNat 64 pad32.length = rFresh by rw [hpad32]; decide] at hm8
    simpa [bytes] using hm8.symm ▸ hoF
  obtain ⟨m0, _, _, _, hm0, _⟩ := sep_iff.mp (show
    ((Core0 ⋆ lkHeapObjsMem H0 [p0, p1, pApp]) ⋆
      (bytes (tc + 104#64) gap ⋆ bytes (p0 + 24#64) pad8 ⋆ bytes (p1 + 24#64) pad8 ⋆
       bytes (pApp + 32#64) pad32 ⋆ oFresh.atPtr rFresh)) (bsFull.At tc) by
    dsimp only [lkHeapObjsMem]; rw [h0e, h1e, hAe, sep_emp]; fperm hAll)
  obtain ⟨m1, _, _, _, hm1, _⟩ := sep_iff.mp (show
    ((Core0 ⋆ lkHeapObjsMem H1 [p0, p1, pApp, rFresh]) ⋆
      (bytes (tc + 104#64) gap ⋆ bytes (p0 + 24#64) pad8 ⋆ bytes (p1 + 24#64) pad8 ⋆
       bytes (pApp + 32#64) pad32)) (bsFull.At tc) by
    dsimp only [lkHeapObjsMem]; rw [h1_p0, h1_p1, h1_pA, h1_rF, sep_emp]; fperm hAll)
  exact ⟨m0, m1, hm0, hm1⟩

/-- **Concrete `P2-1` Non-Empty Live-`LkExpr` Inhabitant of `TcDefEqStructLowerH`
(`nonvacuity_tcDefEqStructLowerH`):**
Exhibits an ACTUAL concrete finite-`Mem 64` inhabitant of `TcDefEqStructLowerH` (for ANY
`env lkenv`, ZERO hypotheses!) over a 3-object live `LkExpr` heap `H0` (`p0 = .bvar 0`,
`p1 = .bvar 1`, `pApp = .app (.bvar 0) (.bvar 1)`) using REAL `lkObjTagSpec`, `lkCtorGetSpec`,
and `lkTcVecNextCapSpec` in `Γext`, AND proving that fresh `rc = 1#32` allocation
`H1 := H0.insert rFresh oFresh` (`H0 rFresh = none`, `LkHeapLe H0 H1`) AND freeing
`H2 := H1.erase rFresh` (`LkHeapLeOn S H1 H2`) BOTH inhabit `invH` cleanly! -/
theorem nonvacuity_tcDefEqStructLowerH (env : SpecVEnv) (lkenv : LkEnv) :
    ∃ (tc rt st pool envP p0 p1 pApp rFresh : BitVec 64) (oFresh : LkHeapObj)
      (invH : LkHeapMap → TcFrame → VLCtx → List LkName → Nat → Mem 64 → Prop)
      (Γext : Env) (H0 H1 : LkHeapMap) (m0 m1 : Mem 64),
      TcDefEqStructLowerH env lkenv tc rt st pool envP invH Γext ∧
      invH H0 TcFrame.empty ⟨[]⟩ [] 0 m0 ∧
      LiveExprIn H0 p0 (.bvar 0) ∧ LiveExprIn H0 p1 (.bvar 1) ∧
      LiveExprIn H0 pApp (.app (.bvar 0) (.bvar 1)) ∧
      H0 rFresh = none ∧ H1 = H0.insert rFresh oFresh ∧ LkHeapLe H0 H1 ∧
      invH H1 TcFrame.empty ⟨[]⟩ [] 0 m1 ∧
      LiveExprIn H1 rFresh (.bvar 2) ∧ LiveExprIn H1 pApp (.app (.bvar 0) (.bvar 1)) ∧
      LkHeapLeOn (HeapReach H0 (fun p => p = pApp)) H1 (H1.erase rFresh) ∧
      invH (H1.erase rFresh) TcFrame.empty ⟨[]⟩ [] 0 m0 := by
  let tc : BitVec 64 := 0x1000#64
  let st : BitVec 64 := 0x1050#64
  let rt : BitVec 64 := 0x3000#64
  let pool : BitVec 64 := 0x4000#64
  let envP : BitVec 64 := 0x5000#64
  let p0 : BitVec 64 := 0x2000#64
  let p1 : BitVec 64 := 0x2020#64
  let pApp : BitVec 64 := 0x2040#64
  let rFresh : BitVec 64 := 0x2080#64
  let o0 : LkHeapObj :=
    { hdr := lkMkCtorHdr 0 1 8, cap := 24,
      pay := .ctor [lkBox 0#64] (scalarToBytes i64 (LkExpr.bvar 0).data) }
  let o1 : LkHeapObj :=
    { hdr := lkMkCtorHdr 0 1 8, cap := 24,
      pay := .ctor [lkBox 1#64] (scalarToBytes i64 (LkExpr.bvar 1).data) }
  let oApp : LkHeapObj :=
    { hdr := lkMkCtorHdr 5 2 8, cap := 32,
      pay := .ctor [p0, p1] (scalarToBytes i64 (LkExpr.app (.bvar 0) (.bvar 1)).data) }
  let oFresh : LkHeapObj :=
    { hdr := lkMkCtorHdr 0 1 8, cap := 24,
      pay := .ctor [lkBox 2#64] (scalarToBytes i64 (LkExpr.bvar 2).data) }
  let H0 : LkHeapMap := ((LkHeapMap.empty.insert p0 o0).insert p1 o1).insert pApp oApp
  let H1 : LkHeapMap := H0.insert rFresh oFresh
  have h0e : H0 p0 = some o0 := by simp [H0, LkHeapMap.insert, p0, p1, pApp]
  have h1e : H0 p1 = some o1 := by simp [H0, LkHeapMap.insert, p0, p1, pApp]
  have hAe : H0 pApp = some oApp := by simp [H0, LkHeapMap.insert, p0, p1, pApp]
  have hnone : H0 rFresh = none := by
    simp [H0, LkHeapMap.insert, LkHeapMap.empty, p0, p1, pApp, rFresh]
  have h1_p0 : H1 p0 = some o0 := by simp [H1, LkHeapMap.insert, rFresh, p0, h0e]
  have h1_p1 : H1 p1 = some o1 := by simp [H1, LkHeapMap.insert, rFresh, p1, h1e]
  have h1_pA : H1 pApp = some oApp := by simp [H1, LkHeapMap.insert, rFresh, pApp, hAe]
  have h1_rF : H1 rFresh = some oFresh := by simp [H1, LkHeapMap.insert]
  have hwf0 : LkHeapWf H0 := by
    intro p o hp; dsimp only [H0, LkHeapMap.insert, LkHeapMap.empty] at hp
    split at hp; · subst_vars; exact ⟨by decide, by decide⟩
    split at hp; · subst_vars; exact ⟨by decide, by decide⟩
    split at hp; · subst_vars; exact ⟨by decide, by decide⟩
    cases hp
  have hwf1 : LkHeapWf H1 := by
    intro p o hp; dsimp only [H1, LkHeapMap.insert] at hp
    split at hp; · subst_vars; exact ⟨by decide, by decide⟩
    exact hwf0 p o hp
  have hle01 : LkHeapLe H0 H1 := lkHeapLe_of_alloc hnone
  have hH1Er : H1.erase rFresh = H0 := by
    funext q; dsimp only [H1, LkHeapMap.erase, LkHeapMap.insert]
    by_cases hq : q = rFresh
    · subst hq; simp [hnone]
    · simp [hq]
  obtain ⟨_, hp0, hp1, hpApp, _, _, ⟨_, _, _, hrLive, hpApp1⟩, ⟨_, _, _, hle12, _⟩⟩ :=
    nonvacuity_liveExpr_tag_ctorGet
  let Core0 : Mem 64 → Prop :=
    cell64 tc st ⋆ cell64 (tc + 8#64) 1#64 ⋆ cell64 (tc + 16#64) 0#64 ⋆
    bytes (tc + 24#64) (List.replicate 48 0) ⋆ cell (t := i32) (tc + 72#64) 0#32 ⋆
    bytes (tc + 76#64) (List.replicate 4 0) ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
    cell64 (st + 16#64) envP
  obtain ⟨m0, m1, hm0, hm1⟩ := nonvacuity_tcDefEqStructLowerH_mem
  let invH : LkHeapMap → TcFrame → VLCtx → List LkName → Nat → Mem 64 → Prop :=
    fun H fr Δ lps _ m =>
      Δ = ⟨[]⟩ ∧ lps = [] ∧ fr.allocs = AllocMap.empty ∧
      ((H = H0 ∧ (Core0 ⋆ lkHeapObjsMem H0 [p0, p1, pApp] ⋆ fr.mem) m) ∨
       (H = H1 ∧ (Core0 ⋆ lkHeapObjsMem H1 [p0, p1, pApp, rFresh] ⋆ fr.mem) m))
  have hH01_cases : ∀ {H p o}, (H = H0 ∨ H = H1) → H p = some o →
      (p = p0 ∧ o = o0) ∨ (p = p1 ∧ o = o1) ∨
      (p = pApp ∧ o = oApp) ∨ (p = rFresh ∧ o = oFresh) := by
    intro H p o hH hp; rcases hH with rfl | rfl
    · dsimp only [H0, LkHeapMap.insert, LkHeapMap.empty] at hp
      split at hp; · cases hp; exact Or.inr (Or.inr (Or.inl ⟨‹_›, rfl⟩))
      split at hp; · cases hp; exact Or.inr (Or.inl ⟨‹_›, rfl⟩)
      split at hp; · cases hp; exact Or.inl ⟨‹_›, rfl⟩
      cases hp
    · dsimp only [H1, H0, LkHeapMap.insert, LkHeapMap.empty] at hp
      split at hp; · cases hp; exact Or.inr (Or.inr (Or.inr ⟨‹_›, rfl⟩))
      split at hp; · cases hp; exact Or.inr (Or.inr (Or.inl ⟨‹_›, rfl⟩))
      split at hp; · cases hp; exact Or.inr (Or.inl ⟨‹_›, rfl⟩)
      split at hp; · cases hp; exact Or.inl ⟨‹_›, rfl⟩
      cases hp
  have hH01_expr : ∀ {H e eE}, (H = H0 ∨ H = H1) → LiveExprIn H e eE →
      (e = p0 ∧ eE = .bvar 0) ∨ (e = p1 ∧ eE = .bvar 1) ∨
      (e = pApp ∧ eE = .app (.bvar 0) (.bvar 1)) ∨ (e = rFresh ∧ eE = .bvar 2) := by
    intro H e eE hH he
    have hwfH : LkHeapWf H := hH.elim (fun h => h ▸ hwf0) (fun h => h ▸ hwf1)
    obtain ⟨o, ho⟩ := liveExprIn_heap_some_wp he
    rcases hH01_cases hH ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h0' : LiveExprIn H p0 (.bvar 0) :=
        hH.elim (fun h => h ▸ hp0) (fun h => h ▸ liveExprIn_mono hle01 hp0)
      exact Or.inl ⟨rfl, liveExprIn_func hwfH he h0'⟩
    · have h1' : LiveExprIn H p1 (.bvar 1) :=
        hH.elim (fun h => h ▸ hp1) (fun h => h ▸ liveExprIn_mono hle01 hp1)
      exact Or.inr (Or.inl ⟨rfl, liveExprIn_func hwfH he h1'⟩)
    · have hA' : LiveExprIn H pApp (.app (.bvar 0) (.bvar 1)) :=
        hH.elim (fun h => h ▸ hpApp) (fun h => h ▸ hpApp1)
      exact Or.inr (Or.inr (Or.inl ⟨rfl, liveExprIn_func hwfH he hA'⟩))
    · have hR' : LiveExprIn H rFresh (.bvar 2) := by
        rcases hH with rfl | rfl
        · rw [hnone] at ho; cases ho
        · exact hrLive
      exact Or.inr (Or.inr (Or.inr ⟨rfl, liveExprIn_func hwfH he hR'⟩))
  have hH01_ctor_shape : ∀ {H p tag objs sc}, (H = H0 ∨ H = H1) →
      LkTwoZoneCtor H LkPersistMap.empty p tag objs sc → objs.length ≤ 2 ∧ sc.length = 8 := by
    intro H p tag objs sc hH hc
    rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
    · rcases hH01_cases hH ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · cases hpay; exact ⟨by decide, by simp [scalarToBytes, Int.toBytes_length]; rfl⟩
      · cases hpay; exact ⟨by decide, by simp [scalarToBytes, Int.toBytes_length]; rfl⟩
      · cases hpay; exact ⟨by decide, by simp [scalarToBytes, Int.toBytes_length]; rfl⟩
      · cases hpay; exact ⟨by decide, by simp [scalarToBytes, Int.toBytes_length]; rfl⟩
    · cases hp
  let Γext : Env := fun f as bs xs m Q X =>
    match f, as, bs, xs with
    | "lk_obj_tag", [Ty.bits 64], [Ty.bits 32], p => lkObjTagSpec p m Q X
    | "lk_ctor_get", [Ty.bits 64, Ty.bits 32], [Ty.bits 64], p => lkCtorGetSpec p m Q X
    | "lk_tc_vec_next_cap", [Ty.bits 64, Ty.bits 64], [Ty.bits 64], p => lkTcVecNextCapSpec p m Q X
    | "lk_expr_get_app_fn", [Ty.bits 64], [Ty.bits 64], (e, ()) =>
        Q (if e = pApp then p0 else e, ()) m
    | "lk_expr_get_app_num_args", [Ty.bits 64], [Ty.bits 64], (e, ()) =>
        Q (if e = pApp then 1#64 else 0#64, ()) m
    | "lk_expr_has_loose_bvars", [Ty.bits 64], [Ty.bits 32], _ => Q (1#32, ()) m
    | "lk_box", [Ty.bits 64], [Ty.bits 64], (n, ()) => Q (lkBox n, ()) m
    | "lk_nat_to_u64_sat", [Ty.bits 64], [Ty.bits 64], (bx, ()) => Q (bx >>> (1 : Nat), ()) m
    | "lk_inc", [Ty.bits 64], [], _
    | "lk_tc_set_err", [Ty.bits 64, Ty.bits 32, Ty.bits 64, Ty.bits 64, Ty.bits 64], [], _
    | "lk_tc_u64_vec_free", [Ty.bits 64, Ty.bits 64], [], _
    | "lk_tc_obj_vec_free", [Ty.bits 64, Ty.bits 64, Ty.bits 64], [], _ => Q () m
    | "lk_dec", [Ty.bits 64, Ty.bits 64], [Ty.bits 32], _
    | "lk_expr_eqv", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 32], _
    | "lk_lctx_validate_fvars", [Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 32], _ =>
        Q (0#32, ()) m
    | "lk_tc_mk_dont_care", [Ty.bits 64], [Ty.bits 64], _
    | "lk_expr_mk_bvar", [Ty.bits 64, Ty.bits 64], [Ty.bits 64], _
    | "lk_expr_mk_app", [Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64], _
    | "lk_tc_u64_vec_alloc", [Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64], _
    | "lk_expr_instantiate1", [Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64], _
    | "lk_expr_mk_proj", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64], _
    | "lk_expr_instantiate_rev", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64], _
    | "lk_env_find_rt", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64], _
    | "lk_expr_mk_lam", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 32],
        [Ty.bits 64], _
    | "lk_tc_mk_app_slice", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64],
        [Ty.bits 64], _
    | "lk_expr_instantiate_lparams", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64,
        Ty.bits 64], [Ty.bits 64], _
    | "lk_lctx_mk_cdecl_fresh", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64,
        Ty.bits 32], [Ty.bits 64], _
    | "lk_lctx_mk_lambda", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64,
        Ty.bits 32], [Ty.bits 64], _ => Q (0#64, ()) m
    | _, _, _, _ => False
  have hm0' : (Core0 ⋆ lkHeapObjsMem H0 [p0, p1, pApp] ⋆ emp) m0 := by
    have h0 : (Core0 ⋆ lkHeapObjsMem H0 [p0, p1, pApp]) m0 := hm0
    rw [sep_emp]; exact h0
  have hm1' : (Core0 ⋆ lkHeapObjsMem H1 [p0, p1, pApp, rFresh] ⋆ emp) m1 := by
    have h1 : (Core0 ⋆ lkHeapObjsMem H1 [p0, p1, pApp, rFresh]) m1 := hm1
    rw [sep_emp]; exact h1
  refine ⟨tc, rt, st, pool, envP, p0, p1, pApp, rFresh, oFresh, invH, Γext, H0, H1, m0, m1,
    ?_, ⟨rfl, rfl, rfl, Or.inl ⟨rfl, hm0'⟩⟩, hp0, hp1, hpApp,
    hnone, rfl, hle01, ⟨rfl, rfl, rfl, Or.inr ⟨rfl, hm1'⟩⟩,
    hrLive, hpApp1, hle12,
    by rw [hH1Er]; exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, hm0'⟩⟩⟩
  have hInvH : ∀ {H : LkHeapMap} {P1 P2 : Prop},
      ((H = H0 ∧ P1) ∨ (H = H1 ∧ P2)) → H = H0 ∨ H = H1 :=
    fun h => h.elim (fun x => Or.inl x.1) (fun x => Or.inr x.1)
  have hFocusTag : ∀ {H fr Δ lps k e eE m}, invH H fr Δ lps k m → LiveExprIn H e eE →
      ∃ o : LkHeapObj, H e = some o ∧ (∃ R, (o.atPtr e ⋆ R) m) ∧
      o.hdr.tag.setWidth 32 = lkExprCtorTag eE := by
    intro H fr Δ lps k e eE m hm he
    rcases hm with ⟨_, _, _, ⟨rfl, hmem⟩ | ⟨rfl, hmem⟩⟩
    · rcases hH01_expr (Or.inl rfl) he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨R, hR⟩ := lkHeapObjsMem_focus_wp h0e [p0, p1, pApp] (Core0 ⋆ fr.mem) m (by simp)
          (by fperm hmem)
        exact ⟨o0, h0e, ⟨R, hR⟩, by decide⟩
      · obtain ⟨R, hR⟩ := lkHeapObjsMem_focus_wp h1e [p0, p1, pApp] (Core0 ⋆ fr.mem) m (by simp)
          (by fperm hmem)
        exact ⟨o1, h1e, ⟨R, hR⟩, by decide⟩
      · obtain ⟨R, hR⟩ := lkHeapObjsMem_focus_wp hAe [p0, p1, pApp] (Core0 ⋆ fr.mem) m (by simp)
          (by fperm hmem)
        exact ⟨oApp, hAe, ⟨R, hR⟩, by decide⟩
      · obtain ⟨o, ho⟩ := liveExprIn_heap_some_wp he; rw [hnone] at ho; cases ho
    · rcases hH01_expr (Or.inr rfl) he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨R, hR⟩ := lkHeapObjsMem_focus_wp h1_p0 [p0, p1, pApp, rFresh] (Core0 ⋆ fr.mem) m
          (by simp) (by fperm hmem)
        exact ⟨o0, h1_p0, ⟨R, hR⟩, by decide⟩
      · obtain ⟨R, hR⟩ := lkHeapObjsMem_focus_wp h1_p1 [p0, p1, pApp, rFresh] (Core0 ⋆ fr.mem) m
          (by simp) (by fperm hmem)
        exact ⟨o1, h1_p1, ⟨R, hR⟩, by decide⟩
      · obtain ⟨R, hR⟩ := lkHeapObjsMem_focus_wp h1_pA [p0, p1, pApp, rFresh] (Core0 ⋆ fr.mem) m
          (by simp) (by fperm hmem)
        exact ⟨oApp, h1_pA, ⟨R, hR⟩, by decide⟩
      · obtain ⟨R, hR⟩ := lkHeapObjsMem_focus_wp h1_rF [p0, p1, pApp, rFresh] (Core0 ⋆ fr.mem) m
          (by simp) (by fperm hmem)
        exact ⟨oFresh, h1_rF, ⟨R, hR⟩, by decide⟩
  have hNoCInfo : ∀ {H : LkHeapMap} {P1 P2 : Prop} {ci cval},
      ((H = H0 ∧ P1) ∨ (H = H1 ∧ P2)) → LiveCInfoIn H ci cval → False := by
    intro H P1 P2 ci cval hH hci
    cases cval <;>
      · rcases hci with ⟨_, hc, _⟩
        exact Nat.succ_ne_zero 7 (hH01_ctor_shape (hInvH hH) hc).2.symm
  have hNoInd : ∀ {H : LkHeapMap} {P1 P2 : Prop} {iv ivV},
      ((H = H0 ∧ P1) ∨ (H = H1 ∧ P2)) → LiveInductValIn H iv ivV → False := by
    intro H P1 P2 iv ivV hH hiv; cases ivV; rcases hiv with ⟨_, _, _, _, _, _, _, hc, _⟩
    have := (hH01_ctor_shape (hInvH hH) hc).1; simp at this
  have hNoCtor : ∀ {H : LkHeapMap} {P1 P2 : Prop} {cv cvV},
      ((H = H0 ∧ P1) ∨ (H = H1 ∧ P2)) → LiveCtorValIn H cv cvV → False := by
    intro H P1 P2 cv cvV hH hcv; cases cvV; rcases hcv with ⟨_, _, _, _, _, hc, _⟩
    have := (hH01_ctor_shape (hInvH hH) hc).1; simp at this
  have hNoRec : ∀ {H : LkHeapMap} {P1 P2 : Prop} {rv rvV},
      ((H = H0 ∧ P1) ∨ (H = H1 ∧ P2)) → LiveRecValIn H rv rvV → False := by
    intro H P1 P2 rv rvV hH hrv; cases rvV; rcases hrv with ⟨_, _, _, _, _, _, _, hc, _⟩
    have := (hH01_ctor_shape (hInvH hH) hc).1; simp at this
  exact
    { denE_func := fun hwf h1 h2 => liveExprIn_func hwf h1 h2
    , denE_ne_zero := fun hwf he => by
        obtain ⟨o, ho⟩ := liveExprIn_heap_some_wp he; exact (hwf _ o ho).1
    , denE_app_inv := fun ⟨fp, ap, _, hfp, hap⟩ => ⟨⟨fp, hfp⟩, ⟨ap, hap⟩⟩
    , inv_heap_wf := fun hm => (hInvH hm.2.2.2).elim (fun h => h ▸ hwf0) (fun h => h ▸ hwf1)
    , inv_mono := fun _ hm => hm
    , inv_ctx_wf := fun _ _ Δ lps _ _ ⟨hΔ, hlps, _, _⟩ => by subst hΔ; subst hlps; exact .nil
    , inv_frame_sep := fun {H fr Δ lps _ _} ⟨hΔ, hlps, ha, hmem⟩ => (by
        rcases hmem with ⟨rfl, hmem⟩ | ⟨rfl, hmem⟩
        · exact ⟨Core0 ⋆ lkHeapObjsMem H0 [p0, p1, pApp], by fperm hmem,
            fun _ _ hm' => ⟨hΔ, hlps, ha, Or.inl ⟨rfl, by fperm hm'⟩⟩⟩
        · exact ⟨Core0 ⋆ lkHeapObjsMem H1 [p0, p1, pApp, rFresh], by fperm hmem,
            fun _ _ hm' => ⟨hΔ, hlps, ha, Or.inr ⟨rfl, by fperm hm'⟩⟩⟩)
    , inv_ptrs := fun _ _ _ _ _ m ⟨_, _, _, hmem⟩ => (by
        have hC : ∃ R, (Core0 ⋆ R) m := hmem.elim
          (fun ⟨_, h⟩ => ⟨lkHeapObjsMem H0 [p0, p1, pApp] ⋆ _, by fperm h⟩)
          (fun ⟨_, h⟩ => ⟨lkHeapObjsMem H1 [p0, p1, pApp, rFresh] ⋆ _, by fperm h⟩)
        obtain ⟨R, hR⟩ := hC; dsimp only [Core0] at hR
        exact ⟨⟨_, by fperm hR⟩, ⟨_, by fperm hR⟩, ⟨_, by fperm hR⟩, ⟨_, by fperm hR⟩⟩)
    , inv_err := fun _ _ _ _ _ m ⟨_, _, _, hmem⟩ => (by
        have hC : ∃ R, (Core0 ⋆ R) m := hmem.elim
          (fun ⟨_, h⟩ => ⟨lkHeapObjsMem H0 [p0, p1, pApp] ⋆ _, by fperm h⟩)
          (fun ⟨_, h⟩ => ⟨lkHeapObjsMem H1 [p0, p1, pApp, rFresh] ⋆ _, by fperm h⟩)
        obtain ⟨R, hR⟩ := hC; dsimp only [Core0] at hR; exact ⟨0#32, _, by fperm hR⟩)
    , inv_lctx_save := fun H _ Δ lps _ m ⟨hΔ, hlps, ha, hmem⟩ => (by
        have hC : ∃ R, (Core0 ⋆ R) m := hmem.elim
          (fun ⟨_, h⟩ => ⟨lkHeapObjsMem H0 [p0, p1, pApp] ⋆ _, by fperm h⟩)
          (fun ⟨_, h⟩ => ⟨lkHeapObjsMem H1 [p0, p1, pApp, rFresh] ⋆ _, by fperm h⟩)
        obtain ⟨R, hR⟩ := hC; dsimp only [Core0] at hR
        refine ⟨1#64, 0#64, _, lkLiveObjAtH_one H, by fperm hR,
          fun H' fr' Δ' _ m' _ ⟨hΔ', hlps', ha', hmem'⟩ => ?_⟩
        rcases hmem' with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
        · dsimp only [Core0] at h1
          exact ⟨1#64, 0#64, _, lkLiveObjAtH_one H0, by fperm h1,
            fun m'' hm'' => ⟨hΔ, hlps', ha', Or.inl ⟨rfl, by dsimp only [Core0]; fperm hm''⟩⟩⟩
        · dsimp only [Core0] at h1
          exact ⟨1#64, 0#64, _, lkLiveObjAtH_one H1, by fperm h1,
            fun m'' hm'' => ⟨hΔ, hlps', ha', Or.inr ⟨rfl, by dsimp only [Core0]; fperm hm''⟩⟩⟩)
    , inc_ok := fun H _ _ _ _ _ _ _ hm _ hQ => hQ H _ (LkHeapLe.refl H) hm
    , dec_ok := fun H S _ _ _ _ _ _ _ hm _ _ hQ => hQ (0#32, ()) H _ (LkHeapLeOn.refl S H) hm
    , setErr_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm hQ => hQ _ hm
    , tag_expr_ok := fun H _ _ _ k e eE m Q hm he hQ => (by
        obtain ⟨o, ho, ⟨R, hR⟩, htag⟩ := hFocusTag (k := k) hm he
        have hwfH : LkHeapWf H := (hInvH hm.2.2.2).elim (fun h => h ▸ hwf0) (fun h => h ▸ hwf1)
        show lkObjTagSpec (e, ()) m Q (fun _ _ _ _ => False)
        dsimp only [lkObjTagSpec]; rw [(hwfH e o ho).2]; simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [LkHeapObj.atPtr] at hR
        exact ⟨o.hdr, o.pay.atPtr e o.cap ⋆ R, by fperm hR, htag ▸ hQ m hm⟩)
    , ctorGet_ok := fun H fr _ _ _ o eE idx m Q hm ho hval hQ => (by
        have hH := hInvH hm.2.2.2
        rcases hH01_expr hH ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · cases hval
        · cases hval
        · have hmA : ∃ R, (oApp.atPtr pApp ⋆ R) m := by
            rcases hm with ⟨_, _, _, ⟨rfl, hmem⟩ | ⟨rfl, hmem⟩⟩
            · exact lkHeapObjsMem_focus_wp hAe [p0, p1, pApp] (Core0 ⋆ fr.mem) m (by simp)
                (by fperm hmem)
            · exact lkHeapObjsMem_focus_wp h1_pA [p0, p1, pApp, rFresh] (Core0 ⋆ fr.mem) m (by simp)
                (by fperm hmem)
          obtain ⟨R, hR⟩ := hmA
          dsimp only [LkHeapObj.atPtr, oApp, LkObjPayload.atPtr] at hR
          have ha : (array64 (pApp + 8#64) [p0, p1] ⋆
              (LeanObjHdr.bytesRep.atPtr pApp oApp.hdr ⋆
               bytes (pApp + BitVec.ofNat 64 (8 + [p0, p1].length * 8))
                 (scalarToBytes i64 (LkExpr.app (.bvar 0) (.bvar 1)).data) ⋆
               region (pApp + BitVec.ofNat 64 (8 + [p0, p1].length * 8 +
                 (scalarToBytes i64 (LkExpr.app (.bvar 0) (.bvar 1)).data).length))
                 (32 - (8 + [p0, p1].length * 8 +
                   (scalarToBytes i64 (LkExpr.app (.bvar 0) (.bvar 1)).data).length)) ⋆ R)) m := by
            fperm hR
          have hcApp : LkTwoZoneCtor H LkPersistMap.empty pApp 5 [p0, p1]
              (scalarToBytes i64 (LkExpr.app (.bvar 0) (.bvar 1)).data) :=
            ⟨by decide, by decide, Or.inl ⟨oApp, hH.elim (fun h => h ▸ hAe) (fun h => h ▸ h1_pA),
              by decide, by decide, rfl⟩⟩
          show lkCtorGetSpec (pApp, idx, ()) m Q (fun _ _ _ _ => False)
          rcases hval with rfl | rfl
          · rw [array64_focus (pApp + 8#64) [p0, p1] (i := 0) (by decide), sep_assoc] at ha
            have h0s : (0#32 : BitVec 32).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 0) := by decide
            dsimp only [lkCtorGetSpec]; rw [h0s]
            refine ⟨p0, _, ha, hQ p0 m hm
              (fun S hcl hSo => hcl pApp p0 hSo (Or.inl ⟨5, [p0, p1], _, hcApp, by simp⟩))
              (fun _ _ _ h => by
                injection h with h1 _; subst h1
                exact hH.elim (fun hh => hh.symm ▸ hp0)
                  (fun hh => hh.symm ▸ liveExprIn_mono hle01 hp0))
              (fun hc => by cases hc) (fun _ _ _ _ _ h => by cases h) (fun hc => by cases hc)
              (fun hc => by cases hc) (fun _ _ _ _ _ h => by cases h) (fun hc => by cases hc)
              (fun hc => by cases hc) (fun _ _ _ h => by cases h) (fun hc => by cases hc)⟩
          · rw [array64_focus (pApp + 8#64) [p0, p1] (i := 1) (by decide), sep_assoc] at ha
            have h1s : (1#32 : BitVec 32).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 1) := by decide
            dsimp only [lkCtorGetSpec]; rw [h1s]
            refine ⟨p1, _, ha, hQ p1 m hm
              (fun S hcl hSo => hcl pApp p1 hSo (Or.inl ⟨5, [p0, p1], _, hcApp, by simp⟩))
              (fun hc => by cases hc)
              (fun _ _ _ h => by
                injection h with _ h2; subst h2
                exact hH.elim (fun hh => hh.symm ▸ hp1)
                  (fun hh => hh.symm ▸ liveExprIn_mono hle01 hp1))
              (fun hc => by cases hc) (fun _ _ _ _ _ h => by cases h) (fun hc => by cases hc)
              (fun hc => by cases hc) (fun _ _ _ _ _ h => by cases h) (fun hc => by cases hc)
              (fun hc => by cases hc) (fun _ _ _ h => by cases h)⟩
        · cases hval)
    , binderInfo_ok := fun _ _ _ _ _ _ _ _ _ hm he hbi => (by
        rcases hH01_expr (hInvH hm.2.2.2) he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          cases hbi)
    , hasLooseBvars_ok := fun _ _ _ _ _ _ _ _ _ hm _ hQ => hQ 1#32 _ hm (fun hc => by cases hc)
    , exprEqv_ok := fun H _ _ _ _ _ _ _ _ _ _ hm _ _ hQ =>
        hQ 0#32 H _ (LkHeapLe.refl H) hm (fun _ hc => absurd rfl hc)
    , box_ok := fun _ _ _ _ _ n _ _ hm hlt hQ =>
        hQ (lkBox n) _ hm (Or.inl (Or.inl ⟨by dsimp [lkMaxSmallNat]; omega, by simp⟩))
    , mkBvar_ok := fun H _ _ _ _ _ _ _ _ hm _ hQ =>
        hQ 0#64 H _ (LkHeapLe.refl H) hm (fun hc => absurd rfl hc)
    , mkApp_ok := fun H _ _ _ _ _ _ _ _ _ _ hm _ _ hQ =>
        hQ 0#64 H _ (LkHeapLe.refl H) hm (fun hc => absurd rfl hc)
    , mkLam_ok := fun H _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm _ _ _ _ hQ =>
        hQ 0#64 H _ (LkHeapLe.refl H) hm (fun hc => absurd rfl hc)
    , mkProj_ok := fun H _ _ _ _ _ _ _ _ _ _ _ _ hm _ _ _ hQ =>
        hQ 0#64 H _ (LkHeapLe.refl H) hm (fun hc => absurd rfl hc)
    , mkDontCare_ok := fun H _ _ _ _ _ _ hm hQ =>
        hQ 0#64 H _ (LkHeapLe.refl H) hm (fun hc => absurd rfl hc)
    , getAppFn_ok := fun H _ _ _ _ e eE m Q hm he hQ => (by
        show Q (if e = pApp then p0 else e, ()) m
        rcases hH01_expr (hInvH hm.2.2.2) he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [ite_eq_right (by decide)]
          exact hQ p0 m hm ⟨.bvar 0, [], rfl, (fun _ _ h => by cases h), he⟩
        · rw [ite_eq_right (by decide)]
          exact hQ p1 m hm ⟨.bvar 1, [], rfl, (fun _ _ h => by cases h), he⟩
        · rw [ite_eq_left rfl]
          exact hQ p0 m hm ⟨.bvar 0, [.bvar 1], rfl, (fun _ _ h => by cases h),
            (hInvH hm.2.2.2).elim (fun h => h ▸ hp0) (fun h => h ▸ liveExprIn_mono hle01 hp0)⟩
        · rw [ite_eq_right (by decide)]
          exact hQ rFresh m hm ⟨.bvar 2, [], rfl, (fun _ _ h => by cases h), he⟩)
    , getAppNumArgs_ok := fun _ _ _ _ _ e eE m Q hm he hQ => (by
        change Q (if e = pApp then 1#64 else 0#64, ()) m
        rcases hH01_expr (hInvH hm.2.2.2) he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [ite_eq_right (by decide)]
          exact hQ 0#64 m hm ⟨.bvar 0, [], rfl, (fun _ _ h => by cases h), rfl, by decide⟩
        · rw [ite_eq_right (by decide)]
          exact hQ 0#64 m hm ⟨.bvar 1, [], rfl, (fun _ _ h => by cases h), rfl, by decide⟩
        · rw [ite_eq_left rfl]
          exact hQ 1#64 m hm ⟨.bvar 0, [.bvar 1], rfl, (fun _ _ h => by cases h), rfl, by decide⟩
        · rw [ite_eq_right (by decide)]
          exact hQ 0#64 m hm ⟨.bvar 2, [], rfl, (fun _ _ h => by cases h), rfl, by decide⟩)
    , vecNextCap_ok := fun _ _ _ _ _ _ _ _ _ hm hQ =>
        framed_lkTcVecNextCapSpec fun ncap hn => hQ ncap _ hm hn
    , u64VecAlloc_fresh_ok := fun _ _ _ _ _ _ _ _ hm _ hQ => hQ 0#64 _ (Or.inl ⟨rfl, hm⟩)
    , u64VecAlloc_grow_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hm _ _ _ hQ =>
        hQ 0#64 _ (Or.inl ⟨rfl, hm⟩)
    , u64VecFillFwd_ok := fun _ frBase _ _ _ _ _ _ _ raw capB _ _ _ _ _ ⟨_, _, ha, _⟩ => (by
        dsimp only [TcFrame.pushAlloc] at ha
        have h1 : (frBase.allocs.insert raw capB) raw = some capB := by simp [AllocMap.insert]
        rw [ha] at h1; cases h1)
    , u64VecFree_ok := fun _ frBase _ _ _ _ data _ _ _ huf ⟨hΔ, hlps, ha, hm⟩ hQ => (by
        dsimp only [u64VecFrame] at huf; by_cases hd0 : data = 0#64
        · rw [ite_eq_left hd0] at huf; rcases huf with ⟨_, rfl⟩; exact hQ _ ⟨hΔ, hlps, ha, hm⟩
        · rw [ite_eq_right hd0] at huf; rcases huf with ⟨_, capB, _, _, rfl⟩
          dsimp only [TcFrame.pushAlloc] at ha
          have h1 : (frBase.allocs.insert data capB) data = some capB := by simp [AllocMap.insert]
          rw [ha] at h1; cases h1)
    , objVecFree_ok := fun H S frBase _ _ _ _ data _ _ _ _ _ hof _ _ _ ⟨hΔ, hlps, ha, hm⟩ hQ => (by
        dsimp only [objVecFrame] at hof; by_cases hd0 : data = 0#64
        · rw [ite_eq_left hd0] at hof; rcases hof with ⟨_, _, rfl⟩
          exact hQ H _ (LkHeapLeOn.refl S H) ⟨hΔ, hlps, ha, hm⟩
        · rw [ite_eq_right hd0] at hof; rcases hof with ⟨_, capB, _, _, _, rfl⟩
          dsimp only [TcFrame.pushAlloc] at ha
          have h1 : (frBase.allocs.insert data capB) data = some capB := by simp [AllocMap.insert]
          rw [ha] at h1; cases h1)
    , mkCdeclFresh_ok := fun H _ _ _ _ _ _ _ _ _ _ _ _ _ hm _ _ _ _ _ hQ =>
        hQ 0#64 H _ (LkHeapLe.refl H) (Or.inl ⟨rfl, hm⟩)
    , inst1_ok := fun H _ _ _ _ _ _ _ _ _ _ hm _ _ hQ =>
        hQ 0#64 H _ (LkHeapLe.refl H) hm (fun hc => absurd rfl hc)
    , instRev_objVec_ok := fun H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm _ _ _ _ hQ =>
        hQ 0#64 H _ (LkHeapLe.refl H) hm (fun hc => absurd rfl hc)
    , instRev_u64Vec_ok := fun H _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm _ _ _ _ hQ =>
        hQ 0#64 H _ (LkHeapLe.refl H) hm (fun hc => absurd rfl hc)
    , mkAppSlice_ok := fun H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm _ _ _ _ hQ =>
        hQ 0#64 H _ (LkHeapLe.refl H) hm (fun hc => absurd rfl hc)
    , lctxMkLambda_ok := fun H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm _ _ _ _ _ _ _ hQ =>
        hQ 0#64 H _ (LkHeapLe.refl H) hm (fun hc => absurd rfl hc)
    , lctxValidateFvars_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm hQ => hQ 0#32 _ hm
    , envFind_ok := fun H _ _ _ _ _ _ _ _ hm _ hQ =>
        hQ 0#64 H _ (LkHeapLe.refl H) hm (fun hc => absurd rfl hc)
    , cinfoIsInduct_ok := fun _ _ _ _ _ _ _ _ _ hm hci _ => False.elim (hNoCInfo hm.2.2.2 hci)
    , cinfoIsCtor_ok := fun _ _ _ _ _ _ _ _ _ hm hci _ => False.elim (hNoCInfo hm.2.2.2 hci)
    , cinfoIsRec_ok := fun _ _ _ _ _ _ _ _ _ hm hci _ => False.elim (hNoCInfo hm.2.2.2 hci)
    , cinfoVal_ok := fun _ _ _ _ _ _ _ _ _ hm hci _ => False.elim (hNoCInfo hm.2.2.2 hci)
    , cinfoType_ok := fun _ _ _ _ _ _ _ _ _ hm hci _ => False.elim (hNoCInfo hm.2.2.2 hci)
    , cinfoLparams_ok := fun _ _ _ _ _ _ _ _ _ hm hci _ => False.elim (hNoCInfo hm.2.2.2 hci)
    , inductHasEta_ok := fun _ _ _ _ _ _ _ _ _ hm hiv _ => False.elim (hNoInd hm.2.2.2 hiv)
    , inductCtors_ok := fun _ _ _ _ _ _ _ _ _ hm hiv _ => False.elim (hNoInd hm.2.2.2 hiv)
    , listHead_ctor_ok := fun _ _ _ _ _ _ nms _ _ hm hlps hne _ => (by
        cases nms with
        | nil => exact absurd rfl hne
        | cons _ _ =>
          rcases hlps with ⟨_, _, hc, _⟩
          have := (hH01_ctor_shape (hInvH hm.2.2.2) hc).2; simp at this)
    , ctorInduct_ok := fun _ _ _ _ _ _ _ _ _ hm hcv _ => False.elim (hNoCtor hm.2.2.2 hcv)
    , ctorNparams_ok := fun _ _ _ _ _ _ _ _ _ hm hcv _ => False.elim (hNoCtor hm.2.2.2 hcv)
    , ctorNfields_ok := fun _ _ _ _ _ _ _ _ _ hm hcv _ => False.elim (hNoCtor hm.2.2.2 hcv)
    , natToU64Sat_ok := fun _ _ _ _ _ nRaw n _ _ hm hnat hQ => (by
        rcases hnat with (⟨hlt, rfl⟩ | ⟨_, e, _, _, _, _, _, he, htag, _⟩) | ⟨_, _, _, _, hp, _⟩
        · refine hQ _ _ hm ?_
          dsimp only [lkBox, lkMaxSmallNat] at hlt ⊢
          have h1 : ((BitVec.ofNat 64 n <<< (1 : Nat)) ||| 1#64) >>> (1 : Nat) =
              BitVec.ofNat 64 n := by
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
              BitVec.getLsbD_ofNat]
            by_cases h63 : i < 63
            · have hp2 : 2 ^ 1 ≤ 2 ^ (1 + i) := Nat.pow_le_pow_right (by decide) (by omega)
              have h1b : (1 : Nat).testBit (1 + i) = false := Nat.testBit_lt_two_pow (by omega)
              simp [show 1 + i < 64 by omega, hi, h1b]
            · have hi63 : i = 63 := by omega
              subst hi63
              simp [Nat.testBit_lt_two_pow (by omega : n < 2 ^ 63)]
          rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        · rcases hH01_cases (hInvH hm.2.2.2) he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            exact absurd htag (by decide)
        · cases hp)
    , recMajIdx_ok := fun _ _ _ _ _ _ _ _ _ hm hrv _ => False.elim (hNoRec hm.2.2.2 hrv)
    , recIsK_ok := fun _ _ _ _ _ _ _ _ _ hm hrv _ => False.elim (hNoRec hm.2.2.2 hrv)
    , recMajInd_ok := fun _ _ _ _ _ _ _ _ _ hm hrv _ => False.elim (hNoRec hm.2.2.2 hrv)
    , instLparams_ok := fun H _ _ _ _ _ _ _ _ _ _ _ _ hm _ _ _ hQ =>
        hQ 0#64 H _ (LkHeapLe.refl H) hm (fun hc => absurd rfl hc) }

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 mkTcDefEqStructLowerH_of_concreteHeapCore
#assert_std3 isDefEqArgs_liveHeap_realizes
#assert_std3 isDefEqApp_liveHeap_realizes
#assert_std3 nonvacuity_tcDefEqStructLowerH

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpH
