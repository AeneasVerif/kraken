/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpLower
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-D 19-Rule `IsDefEqCastB` Structural `DefEq` WPs — Part 1 (`UnivTcDefEqStructCastBWpCore`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) Wave-D Worker `SF-D5a` direct 19-rule
`IsDefEqCastB` realizations for the first `5` completely unobstructed verbatim fields of `SF-C2`'s
`UnivTcFullCicCic3.TcLowerDefEqInvH` (polymorphic `Frame : Type`, heap-indexed `BorrowStepH` /
`FreshOwnedH` / `FreshOwnedBagH` / `LkLctxScopeExtH`, symmetric `TcDefEqPairCastB`, `TcCastMeta`,
ZERO static `den_2c` freeze!) plus shared bag-drop & scoped-`lctx` exit CPS combinators:

1. **`getAppNumArgs_sort_castB_ok`** (Field 0 — verbatim `TcLowerDefEqInvH.getAppNumArgs_sort_ok`),
2. **`isUnitLikeSortLoop_castB_realizes`** (Field 2 — verbatim bare-`.sort`
   `TcLowerDefEqInvH.is_unit_like_sort_loop_realizes`),
3. **`isDefEqArgs_castB_realizes`** (Field 5 — verbatim `TcLowerDefEqInvH.is_def_eq_args_realizes`),
4. **`isDefEqApp_castB_realizes`** (Field 4 — verbatim `TcLowerDefEqInvH.is_def_eq_app_realizes`),
5. **`isDefEqBinding_castB_realizes`** (Field 3 — verbatim exact `tk = sk`
   `TcLowerDefEqInvH.is_def_eq_binding_realizes`, both `.lam` and `.forallE`, both `sameD` and
   `dont_care` paths!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpCore

open Std.ExtHashMap LeanQbe.T.Rep LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
  hiding lkExprLC
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpInst
  hiding LkLiveObjAtH lkLiveObjAtH_one lkLiveObjAtH_of_expr lkLiveObjAtH_of_name
    lkLiveObjAtH_mono_on lkLiveObjAtH_mono SameAppHeadH
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpLower
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcDefEqStructCastBWpCore leaked arch imports: {arch.toList}"

local macro "ecallC" hext:ident h:term : tactic =>
  `(tactic| (refine cExt $hext ($h) (by decide)))

public section

theorem pair_both_typed_ne_sort_c {InBound bud env oc lkenv lps v Δ aE bE a' b' A}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ aE bE a' b' A)
    (hna : ∀ uE, aE ≠ .sort uE) (hnb : ∀ uE, bE ≠ .sort uE) :
    ∃ Ta Tb, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' Ta ∧
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx b' Tb ∧
      (IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' b' Ta →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' b' A) := by
  rcases tcDefEqPairCastB_cases hmE hpair with ⟨Ta, haTa, hbT, hcast⟩ | ⟨uE, _, hEq, _⟩
  · rcases hbT with ⟨Tb, hbTb⟩ | ⟨uE, _, hEq, _⟩
    · exact ⟨Ta, Tb, haTa, hbTb, hcast⟩
    · exact False.elim (hnb uE hEq)
  · exact False.elim (hna uE hEq)

private theorem lkExpr_instRev_lam_c (nm : LkName) (d b : LkExpr) (bi : LkBinderInfo)
    (subst : List LkExpr) :
    (LkExpr.lam nm d b bi).instantiatePure 0 subst true =
      .lam nm (d.instantiatePure 0 subst true) (b.instantiatePure 1 subst true) bi := by
  cases subst with
  | nil =>
    rw [LkExpr.instantiatePure]; simp only [List.isEmpty_nil, ↓reduceIte]
    congr 1 <;> (unfold LkExpr.instantiatePure; rfl)
  | cons _ _ =>
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]

private theorem lkExpr_instRev_forallE_c (nm : LkName) (d b : LkExpr) (bi : LkBinderInfo)
    (subst : List LkExpr) :
    (LkExpr.forallE nm d b bi).instantiatePure 0 subst true =
      .forallE nm (d.instantiatePure 0 subst true) (b.instantiatePure 1 subst true) bi := by
  cases subst with
  | nil =>
    rw [LkExpr.instantiatePure]; simp only [List.isEmpty_nil, ↓reduceIte]
    congr 1 <;> (unfold LkExpr.instantiatePure; rfl)
  | cons _ _ =>
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]

theorem lkExprLC_foldl_fvars_c {e : LkExpr} (hlc : lkExprLC e) :
    ∀ (fids : List LkName), lkExprLC ((fids.map LkExpr.fvar).foldl .app e) := by
  intro fids; induction fids generalizing e with
  | nil => exact hlc
  | cons fid rest ih =>
    simp only [List.map_cons, List.foldl_cons]
    exact ih (by dsimp only [lkExprLC, LkExpr.structLooseBVarRange] at hlc ⊢; rw [hlc]; rfl)

theorem liveNameIn_liveObjAtH_c {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous =>
    dsimp only [LiveNameIn, LkName.Realizes] at h; subst h; exact Or.inr (Or.inl (by decide))
  | str _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | num _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

theorem foldl_app_const_ne_sort {nm : LkName} {ls : List LkLevel} {args : List LkExpr}
    {uE : LkLevel} : args.foldl LkExpr.app (LkExpr.const nm ls) ≠ LkExpr.sort uE := by
  rcases list_snoc_cases args with rfl | ⟨init, x, rfl, _⟩
  · intro h; cases h
  · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]; intro h; cases h

theorem ptrs_live_of_den {H : LkHeapMap} {ptrs : List (BitVec 64)} {es : List LkExpr}
    (hlen : ptrs.length = es.length)
    (hden : ∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (es[i]'(by omega))) :
    ∀ x ∈ ptrs, LkLiveObjAtH H x := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact liveExprIn_liveObjAtH (hden i hi)

theorem ptrs_den_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    {ptrs : List (BitVec 64)} {es : List LkExpr} (hle : LkHeapLeOn S H H') (hcl : HeapClosed H S)
    (hS : ∀ x ∈ ptrs, S x) (hlen : ptrs.length = es.length)
    (hden : ∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (es[i]'(by omega))) :
    ∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H' ptrs[i] (es[i]'(by omega)) := fun i hi =>
  liveExprIn_mono_on hle hcl (hS _ (List.getElem_mem hi)) (hden i hi)

theorem den_snoc_H {H : LkHeapMap} {ptrs : List (BitVec 64)} {es es' : List LkExpr}
    {p : BitVec 64} {e : LkExpr} (hlen : ptrs.length = es.length) (heq : es' = es ++ [e])
    (hden : ∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (es[i]'(by omega)))
    (hp : LiveExprIn H p e) :
    ∃ (hl' : (ptrs ++ [p]).length = es'.length),
      ∀ (i : Nat) (hi : i < (ptrs ++ [p]).length),
        LiveExprIn H (ptrs ++ [p])[i] (es'[i]'(by omega)) := by
  subst heq; refine ⟨by simp [hlen], fun i hi => ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < ptrs.length
  · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega)]
    exact hden i hlt
  · have hiEq : i = ptrs.length := by omega
    subst hiEq
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
    have h2 : (es ++ [e])[ptrs.length]'(by simp [hlen]) = e := by
      simp only [hlen, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero]
    rw [h2]; exact hp

theorem heapReach_mono_root {H : LkHeapMap} {P Q : BitVec 64 → Prop}
    (hPQ : ∀ p, P p → Q p) {x : BitVec 64} (hx : HeapReach H P x) : HeapReach H Q x := by
  induction hx with
  | root hp => exact TwoZoneReach.root (hPQ _ hp)
  | step _ hch ih => exact TwoZoneReach.step ih hch

private theorem heapReach_or_exprs_split {H : LkHeapMap} {S0 : BitVec 64 → Prop}
    {rest : List (BitVec 64)} (hcl0 : HeapClosed H S0)
    (hrestE : ∀ y ∈ rest, ∃ eE, LiveExprIn H y eE) {p : BitVec 64}
    (hp : HeapReach H (fun q => S0 q ∨ ∃ y ∈ rest, q = y) p) :
    S0 p ∨ ∃ r eE, LiveExprIn H r eE ∧ HeapReach H (fun q => q = r) p := by
  induction hp with
  | root h0 =>
    rcases h0 with hS | ⟨y, hy, hpy⟩
    · exact Or.inl hS
    · subst hpy; obtain ⟨eE, hden⟩ := hrestE _ hy
      exact Or.inr ⟨_, eE, hden, TwoZoneReach.root rfl⟩
  | step _ hch ih =>
    rcases ih with hS | ⟨r, eE, hden, hr⟩
    · exact Or.inl (hcl0 _ _ hS hch)
    · exact Or.inr ⟨r, eE, hden, TwoZoneReach.step hr hch⟩

theorem liveObj_of_reach_mem {H H' : LkHeapMap} {S : BitVec 64 → Prop}
    {rest : List (BitVec 64)} (hfpS : LiveFootprint H S) (hnd : LkHeapNoDanglingH H)
    (hrestLive : ∀ y ∈ rest, LkLiveObjAtH H y)
    (hle : LkHeapLeOn (HeapReach H (fun p => S p ∨ ∃ y ∈ rest, p = y)) H H')
    {y : BitVec 64} (hy : y ∈ rest) : LkLiveObjAtH H' y :=
  (liveFootprint_mono_on (liveFootprint_reach hnd fun p hp =>
    hp.elim (hfpS.2 p) fun ⟨z, hz, hpz⟩ => hpz ▸ hrestLive z hz) hle).2 y
    (TwoZoneReach.root (Or.inr ⟨y, hy, rfl⟩))

theorem liveExprIn_of_reach_mem {H H' : LkHeapMap} {S : BitVec 64 → Prop}
    {rest : List (BitVec 64)}
    (hle : LkHeapLeOn (HeapReach H (fun p => S p ∨ ∃ y ∈ rest, p = y)) H H')
    {y : BitVec 64} {eE : LkExpr} (hy : y ∈ rest) (hd : LiveExprIn H y eE) :
    LiveExprIn H' y eE :=
  liveExprIn_mono_on hle (heapClosed_reach H _) (TwoZoneReach.root (Or.inr ⟨y, hy, rfl⟩)) hd

theorem liveExprIn_of_reach_S {H H' : LkHeapMap} {S : BitVec 64 → Prop}
    {rest : List (BitVec 64)}
    (hle : LkHeapLeOn (HeapReach H (fun p => S p ∨ ∃ y ∈ rest, p = y)) H H')
    {y : BitVec 64} {eE : LkExpr} (hy : S y) (hd : LiveExprIn H y eE) :
    LiveExprIn H' y eE :=
  liveExprIn_mono_on hle (heapClosed_reach H _) (TwoZoneReach.root (Or.inl hy)) hd

theorem twoZoneEdge_mono_on_c {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hle : LkHeapLeOn S H H') {p q : BitVec 64} (hp : S p)
    (he : TwoZoneEdge H LkPersistMap.empty p q) :
    TwoZoneEdge H' LkPersistMap.empty p q := by
  rcases he with ⟨tag, objs, sc, ⟨h0, hns, ⟨o, ho, ht, hot, hpay⟩ | ⟨_, hp0, _⟩⟩, hmem⟩ |
    ⟨elems, ⟨h0, hns, ⟨o, cap, ho, htag, hpay⟩ | ⟨_, _, _, hp0, _⟩⟩, hmem⟩
  · obtain ⟨o', ho'', hpay', ht', hot', _⟩ := hle p o hp ho
    exact Or.inl ⟨tag, objs, sc, ⟨h0, hns, Or.inl ⟨o', ho'', by rw [ht']; exact ht,
      by rw [hot']; exact hot, hpay'.trans hpay⟩⟩, hmem⟩
  · cases hp0
  · obtain ⟨o', ho'', hpay', ht', _, _⟩ := hle p o hp ho
    exact Or.inr ⟨elems, ⟨h0, hns, Or.inl ⟨o', cap, ho'', by rw [ht']; exact htag,
      hpay'.trans hpay⟩⟩, hmem⟩
  · cases hp0

theorem heapLeOn_reach_or_step {H0 H1 H2 : LkHeapMap} {S : BitVec 64 → Prop}
    {sh : BitVec 64} {rest : List (BitVec 64)}
    (hle01 : LkHeapLeOn (HeapReach H0 (fun p => S p ∨ p = sh)) H0 H1)
    (hsh : sh ∈ rest)
    (hle12 : LkHeapLeOn (HeapReach H1 (fun p => S p ∨ ∃ y ∈ rest, p = y)) H1 H2) :
    LkHeapLeOn (HeapReach H0 (fun p => S p ∨ p = sh)) H0 H2 :=
  LkHeapLeOn.trans hle01 (LkHeapLeOn.anti (fun q hq => by
    have hq1 : HeapReach H1 (fun p => S p ∨ p = sh) q := by
      induction hq with
      | root hr => exact TwoZoneReach.root hr
      | step hq' hch ih => exact TwoZoneReach.step ih (twoZoneEdge_mono_on_c hle01 hq' hch)
    exact heapReach_mono_root (fun p hp => hp.elim Or.inl fun rfl => Or.inr ⟨sh, hsh, rfl⟩) hq1)
    hle12)

/-! ## 0. Reusable Bag-Drop & Scoped-`lctx` Exit CPS Combinators -/

theorem lkLctxScopeExtH_anti {H : LkHeapMap} {S1 S2 : BitVec 64 → Prop} {sh cur : BitVec 64}
    (hsub : ∀ p, S1 p → S2 p) (h : LkLctxScopeExtH H S2 sh cur) :
    LkLctxScopeExtH H S1 sh cur :=
  ⟨h.1.imp_right fun hn h1 => hn (hsub _ h1),
   fun S0 hs hS0 hhs => h.2 S0 hs (fun p hp => hsub p (hS0 p hp)) (fun x hx => hsub x (hhs x hx))⟩

/-- Rewrite `HeapReach Hcur (Ssave ∪ ys)` (where `Ssave = HeapReach Hsave (S ∪ {sh})`) into
`HeapReach Hcur (S ∪ (sh :: ys))` across `LkHeapLeOn Ssave Hsave Hcur`. -/
theorem heapReach_save_cons_eq {Hsave Hcur : LkHeapMap} {S : BitVec 64 → Prop} {sh : BitVec 64}
    {ys : List (BitVec 64)}
    (hfpSave : LiveFootprint Hsave (HeapReach Hsave (fun p => S p ∨ p = sh)))
    (hleSave : LkHeapLeOn (HeapReach Hsave (fun p => S p ∨ p = sh)) Hsave Hcur) :
    ∀ p, HeapReach Hcur (fun q => HeapReach Hsave (fun r => S r ∨ r = sh) q ∨ ∃ y ∈ ys, q = y) p ↔
      HeapReach Hcur (fun q => S q ∨ ∃ y ∈ sh :: ys, q = y) p := by
  have h1 := heapReach_eq_of_leOn hfpSave hleSave (fun _ => Iff.rfl)
  intro p
  refine (heapReach_union_eq (H := Hcur) (B := fun q => ∃ y ∈ ys, q = y) h1 p).trans ?_
  have hRoot : (fun q => (S q ∨ q = sh) ∨ ∃ y ∈ ys, q = y) =
      (fun q => S q ∨ ∃ y ∈ sh :: ys, q = y) := funext fun q => propext
    ⟨fun h => h.elim (fun h1 => h1.elim Or.inl fun hq => Or.inr ⟨sh, List.mem_cons_self, hq⟩)
       fun ⟨y, hy, hq⟩ => Or.inr ⟨y, List.mem_cons_of_mem _ hy, hq⟩,
     fun h => h.elim (fun hS => Or.inl (Or.inl hS)) fun ⟨y, hy, hq⟩ =>
       (List.mem_cons.mp hy).elim (fun h1 => Or.inl (Or.inr (hq.trans h1)))
         fun h2 => Or.inr ⟨y, h2, hq⟩⟩
  rw [hRoot]

/-- Drop the head handle `x` from `FreshOwnedBagH H0 H S (x :: rest)` via `dec_drop_ok`,
returning both `FreshOwnedBagH H0 H' S rest` and footprint preservation `LkHeapLeOn S' H H'`
covering `S` and every handle in `rest`! -/
theorem fDecBagHeadCastB {Frame InBound bud env oc lkenv v tc rt st pool envP invH fops Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    {H0 H S Fr Δ lps k x rest m cont}
    (hfp0 : LiveFootprint H0 S) (hbag : FreshOwnedBagH H0 H S (x :: rest))
    (hrestLive : ∀ y ∈ rest, LkLiveObjAtH H y) (hm : invH H Fr Δ lps k m)
    (hcont : ∀ H' m',
      LkHeapLeOn (HeapReach H (fun p => S p ∨ ∃ y ∈ rest, p = y)) H H' →
      FreshOwnedBagH H0 H' S rest → invH H' Fr Δ lps k m' → cont m') :
    cDec Γc rt x cont m := by
  let S' := HeapReach H (fun p => S p ∨ ∃ y ∈ rest, p = y)
  have hfpS := liveFootprint_mono_on hfp0 hbag.1
  have hfp' : LiveFootprint H S' :=
    liveFootprint_reach (hl.inv_noDangling hm) fun p hp =>
      hp.elim (hfpS.2 p) fun ⟨y, hy, hpy⟩ => hpy ▸ hrestLive y hy
  have hdrop : LkDecDropSafe H S' x :=
    freshOwnedBagH_drop_safe_head hfp0 (hl.inv_wf hm) (hl.inv_noDangling hm) hbag
  ecallC hext hl.dec_drop_ok H S' Fr Δ lps k x m _ hm hfp' hdrop fun _ H1 m1 hst1 hm1 =>
    hcont H1 m1 hst1.1
      (freshOwnedBagH_drop_head (hl.inv_wf hm) (hl.inv_noDangling hm)
        (hl.inv_wf hm1) (hl.inv_noDangling hm1) hfp'.1 (fun _ hp => TwoZoneReach.root (Or.inl hp))
        (fun y hy => TwoZoneReach.root (Or.inr ⟨y, hy, rfl⟩)) hbag hst1) hm1

/-- Witness that `cur` is the tracked live local-context head for `ΔC` at heap `Hcur`, recorded
from an earlier invariant snapshot `(H0, Fr0, k0, m0)` whose `cur`-reachable subgraph is preserved
into `Hcur`. Together with `inv_lctx_head_det`, this discharges `mScopedLctxExit` cleanly without
the obsolete `inv_lctx_ext_of_push` axiom! -/
@[expose] def LctxHeadTrack {Frame : Type}
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (tc : BitVec 64) (Hcur : LkHeapMap) (ΔC : VLCtx) (lps : List LkName)
    (cur : BitVec 64) : Prop :=
  ∃ (H0 : LkHeapMap) (Fr0 : Frame) (k0 : Nat) (m0 : Mem 64) (R0 : Mem 64 → Prop),
    invH H0 Fr0 ΔC lps k0 m0 ∧ (cell64 (tc + 8#64) cur ⋆ R0) m0 ∧
    LkLiveObjAtH H0 cur ∧ LkHeapLeOn (HeapReach H0 (fun p => p = cur)) H0 Hcur

theorem lctxHeadTrack_init {Frame : Type}
    {invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {tc : BitVec 64} {H : LkHeapMap} {Fr : Frame} {Δ : VLCtx} {lps : List LkName} {k : Nat}
    {cur : BitVec 64} {m : Mem 64} {R : Mem 64 → Prop}
    (hm : invH H Fr Δ lps k m) (hc : (cell64 (tc + 8#64) cur ⋆ R) m) (hlive : LkLiveObjAtH H cur) :
    LctxHeadTrack invH tc H Δ lps cur :=
  ⟨H, Fr, k, m, R, hm, hc, hlive, LkHeapLeOn.refl _ _⟩

theorem lctxHeadTrack_mono_on {Frame : Type}
    {invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {tc : BitVec 64} {H1 H2 : LkHeapMap} {S : BitVec 64 → Prop} {Δ : VLCtx} {lps : List LkName}
    {cur : BitVec 64}
    (htr : LctxHeadTrack invH tc H1 Δ lps cur) (hclS : HeapClosed H1 S) (hScur : S cur)
    (hle12 : LkHeapLeOn S H1 H2) :
    LctxHeadTrack invH tc H2 Δ lps cur := by
  obtain ⟨H0, Fr0, k0, m0, R0, hm0, hc0, hlive0, hle01⟩ := htr
  have hsub : ∀ p, HeapReach H0 (fun q => q = cur) p → S p := by
    intro p hp
    have hp1 : HeapReach H1 (fun q => q = cur) p := by
      induction hp with
      | root h => exact TwoZoneReach.root h
      | step hr hch ih => exact TwoZoneReach.step ih (twoZoneEdge_mono_on_c hle01 hr hch)
    clear hle01 hp
    induction hp1 with
    | root h => rw [h]; exact hScur
    | step _ hch ih => exact hclS _ _ ih hch
  exact ⟨H0, Fr0, k0, m0, R0, hm0, hc0, hlive0,
    LkHeapLeOn.trans hle01 (LkHeapLeOn.anti hsub hle12)⟩

theorem lctxHeadTrack_live {Frame : Type}
    {invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {tc : BitVec 64} {H : LkHeapMap} {Δ : VLCtx} {lps : List LkName} {cur : BitVec 64}
    (htr : LctxHeadTrack invH tc H Δ lps cur) : LkLiveObjAtH H cur := by
  obtain ⟨H0, _, _, _, _, _, _, hlive0, hle0⟩ := htr
  rcases hlive0 with rfl | hsc | ⟨o, ho⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hsc)
  · obtain ⟨o', ho', _⟩ := hle0 cur o (TwoZoneReach.root rfl) ho
    exact Or.inr (Or.inr ⟨o', ho'⟩)

theorem lctxHeadTrack_eq {Frame InBound bud env oc lkenv v tc rt st pool envP invH fops Γext}
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    {H Fr Δ lps k cur0 cur m R0}
    (hm : invH H Fr Δ lps k m) (hc0 : (cell64 (tc + 8#64) cur0 ⋆ R0) m)
    (htr : LctxHeadTrack invH tc H Δ lps cur) : cur0 = cur := by
  obtain ⟨H0, Fr0, k0, m0, R1, hm0, hc1, hlive0, hle0⟩ := htr
  have hfp0 : LiveFootprint H0 (HeapReach H0 (fun p => p = cur)) :=
    liveFootprint_reach (hl.inv_noDangling hm0) fun _ hp => hp ▸ hlive0
  exact hl.inv_lctx_head_det hm0 hm hfp0 (TwoZoneReach.root rfl) hle0 hc1 hc0

theorem lctxHeadTrack_cell {Frame InBound bud env oc lkenv v tc rt st pool envP invH fops Γext}
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    {H Fr Δ lps k cur m}
    (hm : invH H Fr Δ lps k m) (htr : LctxHeadTrack invH tc H Δ lps cur) :
    ∃ R, (cell64 (tc + 8#64) cur ⋆ R) m := by
  obtain ⟨cur0, oldN, R0, hcells0, _, _, _⟩ := hl.inv_lctx_save H Fr Δ lps k m hm
  have hc0 : (cell64 (tc + 8#64) cur0 ⋆ (cell64 (tc + 16#64) oldN ⋆ R0)) m := by fperm hcells0
  have hEq := lctxHeadTrack_eq hl hm hc0 htr
  exact ⟨_, hEq ▸ hc0⟩

theorem lctxHeadTrack_of_restore {Frame : Type}
    {invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    {tc : BitVec 64} {H : LkHeapMap} {Fr : Frame} {Δ : VLCtx} {lps : List LkName} {k : Nat}
    {sh sn cur oldN : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hlive : LkLiveObjAtH H sh)
    (hcells : (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R) m)
    (hrest : ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R) m'' →
      invH H Fr Δ lps k m'') :
    LctxHeadTrack invH tc H Δ lps sh := by
  have hc1 : (cell64 (tc + 8#64) cur ⋆ (cell64 (tc + 16#64) oldN ⋆ R)) m := by fperm hcells
  let m1 := storeMem m i64 (tc + 8#64) sh
  have hm1 : (cell64 (tc + 8#64) sh ⋆ (cell64 (tc + 16#64) oldN ⋆ R)) m1 := (store_cell64 sh hc1).2
  have hc2 : (cell64 (tc + 16#64) oldN ⋆ (cell64 (tc + 8#64) sh ⋆ R)) m1 := by fperm hm1
  let m2 := storeMem m1 i64 (tc + 16#64) sn
  have hm2 : (cell64 (tc + 16#64) sn ⋆ (cell64 (tc + 8#64) sh ⋆ R)) m2 := (store_cell64 sn hc2).2
  have hcells2 : (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R) m2 := by fperm hm2
  exact lctxHeadTrack_init (hrest m2 hcells2) (fperm% hcells2 : (cell64 (tc + 8#64) sh ⋆ _) m2)
    hlive

theorem heapReach_root_trans {H : LkHeapMap} {a b c : BitVec 64}
    (hab : HeapReach H (fun p => p = a) b) (hbc : HeapReach H (fun p => p = b) c) :
    HeapReach H (fun p => p = a) c := by
  induction hbc with
  | root h => rw [h]; exact hab
  | step _ hch ih => exact TwoZoneReach.step ih hch

theorem heapReach_root_mono {H H' : LkHeapMap} {S : BitVec 64 → Prop} {r q : BitVec 64}
    (hclS : HeapClosed H S) (hSr : S r) (hle : LkHeapLeOn S H H')
    (hrq : HeapReach H (fun p => p = r) q) : HeapReach H' (fun p => p = r) q := by
  induction hrq with
  | root h => exact TwoZoneReach.root h
  | @step p0 _ hr hch ih =>
    have hSp : S p0 := by
      clear ih hch
      induction hr with
      | root h => rw [h]; exact hSr
      | step _ hch' ih' => exact hclS _ _ ih' hch'
    exact TwoZoneReach.step ih (twoZoneEdge_mono_on_c hle hSp hch)

theorem heapLeOn_save_of_cur {Hsave H H' : LkHeapMap} {S1 S2 : BitVec 64 → Prop}
    {sh cur : BitVec 64}
    (hfpSave : LiveFootprint Hsave (HeapReach Hsave (fun p => S1 p ∨ p = sh)))
    (hleSave : LkHeapLeOn (HeapReach Hsave (fun p => S1 p ∨ p = sh)) Hsave H)
    (hcurSh : HeapReach H (fun p => p = cur) sh)
    (hS1 : ∀ p, S1 p → S2 p) (hCur : S2 cur) (hcl2 : HeapClosed H S2)
    (hle2 : LkHeapLeOn S2 H H') :
    LkHeapLeOn (HeapReach Hsave (fun p => S1 p ∨ p = sh)) Hsave H' := by
  have hEq := heapReach_eq_of_leOn hfpSave hleSave (fun _ => Iff.rfl)
  have hSub : ∀ q, HeapReach Hsave (fun p => S1 p ∨ p = sh) q → S2 q := fun q hq => by
    have hqH := (hEq q).mp hq
    clear hEq hq hfpSave hleSave hle2
    induction hqH with
    | root hr =>
      rcases hr with h1 | rfl
      · exact hS1 _ h1
      · induction hcurSh with
        | root hr' => rw [hr']; exact hCur
        | step _ hch ih => exact hcl2 _ _ ih hch
    | step _ hch ih => exact hcl2 _ _ ih hch
  exact LkHeapLeOn.trans hleSave (LkHeapLeOn.anti hSub hle2)

/-- Exit a `ScopedLctxCtx` scope (`mScopedLctxExit`), restoring `invH H' Fr Δ lps k m'`, dropping
tracked live head `cur` while preserving `S_outer` and every live handle in `rest`, and returning
`FreshOwnedBagH H_outer H' S_outer rest` + `LkHeapLeOn` on `HeapReach H (S_outer ∪ rest)`! -/
theorem fScopedLctxExitBagCastB {Frame InBound bud env oc lkenv v tc rt st pool envP invH fops
    Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    {H_outer H_save H S_outer S_save Fr Δ Δ' lps k sh sn cur rest m cont}
    (hfpOuter : LiveFootprint H_outer S_outer)
    (hfpSave : LiveFootprint H_save S_save) (hSsh : S_save sh)
    (hleSave : LkHeapLeOn S_save H_save H)
    (htrCur : LctxHeadTrack invH tc H Δ' lps cur)
    (hbag : FreshOwnedBagH H_outer H S_outer (cur :: rest))
    (hrestLive : ∀ y ∈ rest, LkLiveObjAtH H y)
    (hm : invH H Fr Δ' lps k m)
    (hrest2 : ∀ H' S' Δ1 k' m', LiveFootprint H_save S' → S' sh → LkHeapLeOn S' H_save H' →
      invH H' Fr Δ1 lps k' m' →
      ∃ cur0 oldN R', (cell64 (tc + 8#64) cur0 ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
        ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
          invH H' Fr Δ lps k' m'')
    (hcont : ∀ H' m',
      LkHeapLeOn (HeapReach H (fun p => S_outer p ∨ ∃ y ∈ rest, p = y)) H H' →
      FreshOwnedBagH H_outer H' S_outer rest → invH H' Fr Δ lps k m' → cont m') :
    mScopedLctxExit Γc rt tc sh sn cont m := by
  dsimp only [mScopedLctxExit]
  obtain ⟨cur0, oldN, R', hcells, hrestore⟩ := hrest2 H S_save Δ' k m hfpSave hSsh hleSave hm
  have hcurEq : cur0 = cur :=
    lctxHeadTrack_eq hl hm (fperm% hcells : (cell64 (tc + 8#64) cur0 ⋆ _) m) htrCur
  refine ⟨cur0, oldN, R', hcells, fun m1 hm1 => ?_⟩
  rw [hcurEq]
  exact fDecBagHeadCastB hext hl hfpOuter hbag hrestLive (hrestore m1 hm1) hcont

/-! ## 1. Field 0 (`getAppNumArgs_sort_castB_ok`) & Field 2 (`isUnitLikeSortLoop_castB_realizes`) -/

/-- **Field 0 (`getAppNumArgs_sort_castB_ok`):** verbatim discharge of
`UnivTcFullCicCic3.TcLowerDefEqInvH.getAppNumArgs_sort_ok` directly from `getAppNumArgs_ok`! -/
theorem getAppNumArgs_sort_castB_ok {Frame InBound bud env oc lkenv v tc rt st pool envP invH fops
    Γext}
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (H : LkHeapMap) (Fr : Frame) (Δ : VLCtx) (lps : List LkName) (k : Nat) (e : BitVec 64)
    (uE : LkLevel) (m : Mem 64) (Q : Post t1)
    (hm : invH H Fr Δ lps k m) (hd : LiveExprIn H e (.sort uE))
    (hQ : ∀ m', invH H Fr Δ lps k m' → Q (0#64, ()) m') :
    Γext "lk_expr_get_app_num_args" t1 t1 (e, ()) m Q (fun _ _ _ _ => False) :=
  hl.getAppNumArgs_ok H Fr Δ lps k e (.sort uE) m Q hm hd fun n m' hm'
      ⟨fnE, args, heEq, hnoApp, hnLen, _⟩ => by
    have hnoS : ∀ x y, LkExpr.sort uE ≠ .app x y := fun _ _ hc => by cases hc
    have hargNil : [] = args :=
      (foldl_app_unique hnoS hnoApp
        (show [].foldl .app (.sort uE) = args.foldl .app fnE from heEq)).2
    have hn0 : n = 0#64 := BitVec.eq_of_toNat_eq (by rw [hnLen, ← hargNil]; rfl)
    rw [hn0]; exact hQ m' hm'

/-- **Field 2 (`isUnitLikeSortLoop_castB_realizes`):** verbatim discharge of
`UnivTcFullCicCic3.TcLowerDefEqInvH.is_unit_like_sort_loop_realizes` (bare-`.sort` fast path,
ZERO cyclic calls, ZERO `InBound`!). -/
theorem isUnitLikeSortLoop_castB_realizes {Frame InBound bud env oc lkenv v tc rt st pool envP
    invH fops Γext Γc}
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (hext : ExtSub Γext Γc)
    {H0 H1 H2 S Fr k Δ lps t sh sn ind0 uE m} {Q : Post tExpB}
    (hfp0 : LiveFootprint H0 S) (hSsh : S sh)
    (hfrSh : FreshOwnedH H0 H1 S sh) (hfrInd : FreshOwnedH H1 H2 S ind0)
    (hm : invH H2 Fr Δ lps k m) (hd : LiveExprIn H2 ind0 (.sort uE))
    (hrestL :
      (∀ H' S' k' m', LiveFootprint H0 S' → S' sh → LkHeapLeOn S' H0 H' →
        invH H' Fr Δ lps k' m' →
        ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          LkLctxScopeExtH H' S' sh cur ∧
          ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
            invH H' Fr Δ lps k' m'') ∧
      (∀ H' S' Δ' k' m', LiveFootprint H0 S' → S' sh → LkHeapLeOn S' H0 H' →
        invH H' Fr Δ' lps k' m' →
        ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
            invH H' Fr Δ lps k' m''))
    (hQ : ∀ ok res err H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps k m' →
      (ok = true → res = true → False) → Q (ok, res, err, ()) m') :
    ∃ n1 : Nat, leanTcUnitPiLoop Γc rt tc st pool t sh sn Q n1 ind0 m := by
  refine ⟨1, ?_⟩
  dsimp only [leanTcUnitPiLoop]
  ecallC hext hl.tag_expr_ok H2 Fr Δ lps k ind0 (.sort uE) m _ hm hd fun m1 hm1 => ?_
  dsimp only [lkExprCtorTag]; rw [ite_eq_right (by decide : ¬ (3#32 : BitVec 32) = 7#32)]
  dsimp only [leanTcUnitAfterPi]
  refine fCollectAppArgsCastB hext hl hm1 hd
    (fun mE hmE => by
      rw [ite_eq_left rfl]
      have hfp1 := liveFootprint_mono_on hfp0 hfrSh.1.1
      have hfp2 := liveFootprint_mono_on hfp1 hfrInd.1.1
      let S2 := HeapReach H2 (fun p => S p ∨ p = ind0)
      have hfpS2 : LiveFootprint H2 S2 :=
        liveFootprint_reach (hl.inv_noDangling hmE) fun p hp =>
          hp.elim (hfp2.2 p) (· ▸ liveExprIn_liveObjAtH hd)
      refine fFailCastB hext hl hmE hfpS2 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun ec H3 m3 hbr3 hm3 => ?_
      dsimp only [leanTcUnitClean]
      ecallC hext hl.u64VecFree_ok H3 Fr Fr Δ lps k 0#64 [] m3 _ (u64VecFrameF_nil fops Fr) hm3
        fun m4 hm4 => ?_
      have hfrInd3 := freshOwnedH_comp_borrow hfp1 (fun _ hp => TwoZoneReach.root (Or.inl hp))
        (TwoZoneReach.root (Or.inr rfl)) (hl.inv_wf hm4) (hl.inv_noDangling hm4) hfrInd hbr3
      have hfp3 := liveFootprint_mono_on hfp1 hfrInd3.1.1
      ecallC hext hl.dec_drop_ok H3 S Fr Δ lps k ind0 m4 _ hm4 hfp3 hfrInd3.2.1
        fun _ H4 m5 hst5 hm5 => ?_
      have hbr14 := freshOwnedH_drop_to_borrow hfp1 (hl.inv_wf hm4) (hl.inv_noDangling hm4)
        (hl.inv_wf hm5) (hl.inv_noDangling hm5) hfrInd3 hst5
      have hfrSh4 := freshOwnedH_comp_borrow hfp0 (fun _ h => h) hSsh
        (hl.inv_wf hm5) (hl.inv_noDangling hm5) hfrSh hbr14
      have hbagSh4 := freshOwnedBagH_of_fresh hfrSh4
      dsimp only [mScopedLctxExit]
      obtain ⟨cur, oldN, R', hcells', hExt, hrest'⟩ := hrestL.1 H4 S k m5 hfp0 hSsh hfrSh4.1.1 hm5
      refine ⟨cur, oldN, R', hcells', fun m6 hm6 => ?_⟩
      have hm6' := hrest' m6 hm6
      have hfp4 := liveFootprint_mono_on hfp0 hfrSh4.1.1
      have hdropCur : LkDecDropSafe H4 S cur :=
        lkDecDropSafe_anti (fun _ hp => TwoZoneReach.root (Or.inl hp))
          (freshOwnedBagH_lctx_drop_safe hfp0 (hl.inv_wf hm6') (hl.inv_noDangling hm6')
            (fun _ h => h) (fun _ h => by cases h) hbagSh4 hExt)
      ecallC hext hl.dec_drop_ok H4 S Fr Δ lps k cur m6 _ hm6' hfp4 hdropCur
        fun _ H5 m7 hst7 hm7 =>
          have hbag5 := freshOwnedBagH_lctx_exit (hl.inv_wf hm6') (hl.inv_noDangling hm6')
            (hl.inv_wf hm7) (hl.inv_noDangling hm7) hfp4.1 (fun _ h => h) (fun _ h => by cases h)
            hbagSh4 hExt hst7
          hQ false false ec H5 m7 (freshOwnedBagH_to_borrow hbag5) hm7 fun hc => by cases hc)
    fun aData aSz hdP hdE args aPtrs Fr1 m2 hhd0 heEq hnoApp hdHd _ _ _ _ _ huf hm2 => ?_
  rw [ite_eq_right hhd0]
  have hnoS : ∀ x y, LkExpr.sort uE ≠ .app x y := fun _ _ hc => by cases hc
  obtain ⟨hfnEq, _⟩ :=
    foldl_app_unique hnoS hnoApp (show [].foldl .app (.sort uE) = args.foldl .app hdE from heEq)
  subst hfnEq
  ecallC hext hl.tag_expr_ok H2 Fr1 Δ lps k hdP (.sort uE) m2 _ hm2 hdHd fun m3 hm3 => ?_
  dsimp only [lkExprCtorTag]; rw [ite_eq_left (by decide : (3#32 : BitVec 32) ≠ 4#32)]
  dsimp only [leanTcUnitClean]
  ecallC hext hl.u64VecFree_ok H2 Fr Fr1 Δ lps k aData aPtrs m3 _ huf hm3 fun m4 hm4 => ?_
  have hfp1 := liveFootprint_mono_on hfp0 hfrSh.1.1
  have hfp2 := liveFootprint_mono_on hfp1 hfrInd.1.1
  ecallC hext hl.dec_drop_ok H2 S Fr Δ lps k ind0 m4 _ hm4 hfp2 hfrInd.2.1
    fun _ H3 m5 hst5 hm5 => ?_
  have hbr13 := freshOwnedH_drop_to_borrow hfp1 (hl.inv_wf hm4) (hl.inv_noDangling hm4)
    (hl.inv_wf hm5) (hl.inv_noDangling hm5) hfrInd hst5
  have hfrSh3 := freshOwnedH_comp_borrow hfp0 (fun _ h => h) hSsh
    (hl.inv_wf hm5) (hl.inv_noDangling hm5) hfrSh hbr13
  have hbagSh3 := freshOwnedBagH_of_fresh hfrSh3
  dsimp only [mScopedLctxExit]
  obtain ⟨cur, oldN, R', hcells', hExt, hrest'⟩ := hrestL.1 H3 S k m5 hfp0 hSsh hfrSh3.1.1 hm5
  refine ⟨cur, oldN, R', hcells', fun m6 hm6 => ?_⟩
  have hm6' := hrest' m6 hm6
  have hfp3 := liveFootprint_mono_on hfp0 hfrSh3.1.1
  have hdropCur : LkDecDropSafe H3 S cur :=
    lkDecDropSafe_anti (fun _ hp => TwoZoneReach.root (Or.inl hp))
      (freshOwnedBagH_lctx_drop_safe hfp0 (hl.inv_wf hm6') (hl.inv_noDangling hm6')
        (fun _ h => h) (fun _ h => by cases h) hbagSh3 hExt)
  ecallC hext hl.dec_drop_ok H3 S Fr Δ lps k cur m6 _ hm6' hfp3 hdropCur
    fun _ H4 m7 hst7 hm7 =>
      have hbag4 := freshOwnedBagH_lctx_exit (hl.inv_wf hm6') (hl.inv_noDangling hm6')
        (hl.inv_wf hm7) (hl.inv_noDangling hm7) hfp3.1 (fun _ h => h) (fun _ h => by cases h)
        hbagSh3 hExt hst7
      hQ true false 0#32 H4 m7 (freshOwnedBagH_to_borrow hbag4) hm7 fun _ hc => by cases hc

/-! ## 2. Field 5 (`isDefEqArgs_castB_realizes`) & Field 4 (`isDefEqApp_castB_realizes`) -/

/-- **Field 5 (`isDefEqArgs_castB_realizes`):** verbatim 19-rule `IsDefEqCastB` discharge of
`UnivTcFullCicCic3.TcLowerDefEqInvH.is_def_eq_args_realizes` (polymorphic `Frame`, `BorrowStepH`,
symmetric `TcDefEqPairCastB`, `const_inv` + `app_inv`)! -/
theorem isDefEqArgs_castB_realizes {Frame InBound bud env oc lkenv v tc rt st pool envP invH fops
    Γext Γc}
    (hm : TcDefEqStructCastBMetaCore InBound bud env oc lkenv v)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps t s tE sE t' s' A m Q} (hinv : invH H Fr Δ lps k m)
    (hS : LiveFootprint H S) (hSt : S t) (hSs : S s) (hsame : SameAppHeadH lps H t s)
    (hdT : LiveExprIn H t tE) (hdS : LiveExprIn H s sE) (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hcohT : TrExprCohSub InBound bud env oc lkenv lps v Δ tE)
    (hcohS : TrExprCohSub InBound bud env oc lkenv lps v Δ sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A)
    (hDefEq : TcCalleeDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k lps v)
    (hQ : ∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    leanTcIsDefEqArgsSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  rcases hsame with ⟨nm, ls1, ls2, args1, args2, hd1, hd2, us1, us2, hl1, hl2, heqv⟩
  have hwf0 := hl.inv_wf hinv
  have htEq : tE = args1.foldl .app (.const nm ls1) := liveExprIn_func hwf0 hdT hd1
  have hsEq : sE = args2.foldl .app (.const nm ls2) := liveExprIn_func hwf0 hdS hd2
  subst htEq; subst hsEq
  obtain ⟨Tt, Ts, htT, hsT, hcastA⟩ := pair_both_typed_ne_sort_c hm.toTcCastMeta hpair
    (fun _ => foldl_app_const_ne_sort) (fun _ => foldl_app_const_ne_sort)
  have hloop : ∀ (len : Nat) (a1 a2 : List LkExpr) (Hc : LkHeapMap) (tp sp : BitVec 64)
      (tv sv T : VExpr) (m0 : Mem 64), a1.length = len →
      invH Hc Fr Δ lps k m0 → LiveFootprint Hc S → S tp → S sp →
      LiveExprIn Hc tp (a1.foldl .app (.const nm ls1)) →
      LiveExprIn Hc sp (a2.foldl .app (.const nm ls2)) →
      lkExprLC (a1.foldl .app (.const nm ls1)) → lkExprLC (a2.foldl .app (.const nm ls2)) →
      TrExprCohSub InBound bud env oc lkenv lps v Δ (a1.foldl .app (.const nm ls1)) →
      TrExprCohSub InBound bud env oc lkenv lps v Δ (a2.foldl .app (.const nm ls2)) →
      TrExprS env lkenv lps Δ (a1.foldl .app (.const nm ls1)) tv →
      TrExprS env lkenv lps Δ (a2.foldl .app (.const nm ls2)) sv →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx tv T →
      (∃ Ts0, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx sv Ts0) →
      (∀ ok eq err H' m', BorrowStepH S Hc H' → invH H' Fr Δ lps k m' →
        (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx tv sv T) →
        Q (ok, eq, err, ()) m') →
      leanTcDefEqArgsLoop Γc rt tc Q (len + 1) tp sp m0 := by
    intro len; induction len with
    | zero =>
      intro a1 a2 Hc tp sp tv sv T m0 hlen hm0 _ _ _ hdt0 hds0 _ _ _ _ htr1 htr2 hT1 _ hQ0
      cases a1 with
      | cons _ _ => cases hlen
      | nil =>
        simp only [List.foldl_nil] at hdt0 htr1
        dsimp only [leanTcDefEqArgsLoop]
        ecallC hext hl.tag_expr_ok Hc Fr Δ lps k tp (.const nm ls1) m0 _ hm0 hdt0 fun m1 hm1 => ?_
        dsimp only [lkExprCtorTag]; rw [ite_eq_right (by decide : ¬ (4#32 : BitVec 32) = 5#32)]
        ecallC hext hl.tag_expr_ok Hc Fr Δ lps k tp (.const nm ls1) m1 _ hm1 hdt0 fun m2 hm2 => ?_
        dsimp only [lkExprCtorTag]; rw [ite_eq_left (by decide : (4#32 : BitVec 32) ≠ 5#32)]
        ecallC hext hl.tag_expr_ok Hc Fr Δ lps k sp _ m2 _ hm2 hds0 fun m3 hm3 => ?_
        rcases list_snoc_cases a2 with rfl | ⟨init2, x2, rfl, _⟩
        · simp only [List.foldl_nil] at htr2 ⊢; dsimp only [lkExprCtorTag]
          refine hQ0 true true 0#32 Hc m3 (borrowStepH_refl S Hc) hm3 fun _ _ => ?_
          cases htr1 with | const hl1' => cases htr2 with | const hl2' =>
          rw [hl1] at hl1'; injection hl1' with hu1; subst hu1
          rw [hl2] at hl2'; injection hl2' with hu2; subst hu2
          obtain ⟨ci, hci, hlu1, hok1⟩ := hm.const_inv hT1
          have hlu2 : us2.length = ci.uvars := (VLevel.listEquiv_length heqv).symm.trans hlu1
          exact hm.metaCast.defeq_cast
            (.constDF hci hlu1 hlu2 (lkLevelsToVLevels_wf hl1).2 (lkLevelsToVLevels_wf hl2).2
              heqv hok1) hT1
        · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, lkExprCtorTag]
          exact hQ0 true false 0#32 Hc m3 (borrowStepH_refl S Hc) hm3 fun _ hc => by cases hc
    | succ len' ih =>
      intro a1 a2 Hc tp sp tv sv T m0 hlen hm0 hSc hStp hSsp hdt0 hds0 hlc1 hlc2 hcoh1 hcoh2
        htr1 htr2 hT1 hS1 hQ0
      rcases list_snoc_cases a1 with rfl | ⟨init1, x1, rfl, hlen1⟩
      · cases hlen
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at hdt0 hlc1 hcoh1 htr1
      rcases list_snoc_cases a2 with rfl | ⟨init2, x2, rfl, _⟩
      · simp only [List.foldl_nil] at hds0
        dsimp only [leanTcDefEqArgsLoop]
        ecallC hext hl.tag_expr_ok Hc Fr Δ lps k tp _ m0 _ hm0 hdt0 fun m1 hm1 => ?_
        dsimp only [lkExprCtorTag]; rw [ite_eq_left rfl]
        ecallC hext hl.tag_expr_ok Hc Fr Δ lps k sp _ m1 _ hm1 hds0 fun m2 hm2 => ?_
        dsimp only [lkExprCtorTag]; rw [ite_eq_right (by decide : ¬ (4#32 : BitVec 32) = 5#32)]
        ecallC hext hl.tag_expr_ok Hc Fr Δ lps k tp _ m2 _ hm2 hdt0 fun m3 hm3 => ?_
        dsimp only [lkExprCtorTag]; rw [ite_eq_right (by decide : ¬ (5#32 : BitVec 32) ≠ 5#32)]
        exact hQ0 true false 0#32 Hc m3 (borrowStepH_refl S Hc) hm3 fun _ hc => by cases hc
      · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at hds0 hlc2 hcoh2 htr2
        cases htr1 with | @app _ _ _ f1' x1' htrF1 htrX1 =>
        cases htr2 with | @app _ _ _ f2' x2' htrF2 htrX2 =>
        obtain ⟨A1, B1, hf1T, hx1T⟩ := hm.metaCast.app_inv hT1
        obtain ⟨Ts0, hsTs⟩ := hS1
        obtain ⟨A2, B2, hf2T, hx2T⟩ := hm.metaCast.app_inv hsTs
        obtain ⟨hlcF1, hlcX1⟩ := (lkExprLC_app_iff _ _).mp hlc1
        obtain ⟨hlcF2, hlcX2⟩ := (lkExprLC_app_iff _ _).mp hlc2
        dsimp only [leanTcDefEqArgsLoop]
        ecallC hext hl.tag_expr_ok Hc Fr Δ lps k tp _ m0 _ hm0 hdt0 fun m1 hm1 => ?_
        dsimp only [lkExprCtorTag]; rw [ite_eq_left rfl]
        ecallC hext hl.tag_expr_ok Hc Fr Δ lps k sp _ m1 _ hm1 hds0 fun m2 hm2 => ?_
        dsimp only [lkExprCtorTag]; rw [ite_eq_left rfl]
        ecallC hext hl.ctorGet_ok Hc Fr Δ lps k tp _ 1#32 m2 _ hm2 hdt0 (Or.inr rfl)
          fun ta m3 hm3 hclTa _ hta _ _ _ _ _ _ _ _ => ?_
        ecallC hext hl.ctorGet_ok Hc Fr Δ lps k sp _ 1#32 m3 _ hm3 hds0 (Or.inr rfl)
          fun sa m4 hm4 hclSa _ hsa _ _ _ _ _ _ _ _ => ?_
        refine cCall_intro (hDefEq hm4 hSc (hclTa S hSc.1 hStp) (hclSa S hSc.1 hSsp)
          (hta rfl _ _ rfl) (hsa rfl _ _ rfl) hlcX1 hlcX2 hcoh1.2.2 hcoh2.2.2 htrX1 htrX2
          (tcDefEqPairCastB_of_typed hx1T hx2T) fun ok eq err H1 m5 hbr1 hm5 heqX => ?_)
        dsimp only; cases ok
        · simp only [↓reduceIte]; exact hQ0 false false err H1 m5 hbr1 hm5 fun hc => by cases hc
        · simp only [Bool.true_eq_false, ↓reduceIte]; cases eq
          · simp only [↓reduceIte]
            exact hQ0 true false 0#32 H1 m5 hbr1 hm5 fun _ hc => by cases hc
          · simp only [Bool.true_eq_false, ↓reduceIte]
            have hxEq : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x1' x2' A1 :=
              heqX rfl rfl
            have hS1' := liveFootprint_mono_on hSc hbr1.1
            have hdt1 := liveExprIn_mono_on hbr1.1 hSc.1 hStp hdt0
            have hds1 := liveExprIn_mono_on hbr1.1 hSc.1 hSsp hds0
            ecallC hext hl.ctorGet_ok H1 Fr Δ lps k tp _ 0#32 m5 _ hm5 hdt1 (Or.inl rfl)
              fun tf m6 hm6 hclTf htf _ _ _ _ _ _ _ _ _ => ?_
            ecallC hext hl.ctorGet_ok H1 Fr Δ lps k sp _ 0#32 m6 _ hm6 hds1 (Or.inl rfl)
              fun sf m7 hm7 hclSf hsf _ _ _ _ _ _ _ _ _ => ?_
            exact ih init1 init2 H1 tf sf f1' f2' (.forallE A1 B1) m7 (by omega) hm7 hS1'
              (hclTf S hS1'.1 hStp) (hclSf S hS1'.1 hSsp) (htf rfl _ _ rfl) (hsf rfl _ _ rfl)
              hlcF1 hlcF2 hcoh1.2.1 hcoh2.2.1 htrF1 htrF2 hf1T ⟨_, hf2T⟩
              fun ok2 eq2 err2 H2 m8 hbr2 hm8 hfEq =>
                hQ0 ok2 eq2 err2 H2 m8 (borrowStepH_trans hbr1 hbr2) hm8 fun hok2 heq2 =>
                  hm.metaCast.defeq_cast (.appDF (hfEq hok2 heq2) hxEq) hT1
  exact ⟨args1.length + 1,
    hloop args1.length args1 args2 H t s t' s' Tt m rfl hinv hS hSt hSs hd1 hd2 hlcT hlcS
      hcohT hcohS htrT htrS htT ⟨Ts, hsT⟩ fun ok eq err H' m' hbr' hm' hr =>
        hQ ok eq err H' m' hbr' hm' fun hok heq => hcastA (hr hok heq)⟩

/-- **Field 4 (`isDefEqApp_castB_realizes`):** verbatim 19-rule `IsDefEqCastB` discharge of
`UnivTcFullCicCic3.TcLowerDefEqInvH.is_def_eq_app_realizes` (polymorphic `Frame` via `TcFrameOps`,
real `u64VecFrameF` scratch vectors, `BorrowStepH`, symmetric `TcDefEqPairCastB`)! -/
theorem isDefEqApp_castB_realizes {Frame InBound bud env oc lkenv v tc rt st pool envP invH fops
    Γext Γc}
    (hm : TcDefEqStructCastBMetaCore InBound bud env oc lkenv v)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps t s tE sE t' s' A m Q} (hinv : invH H Fr Δ lps k m)
    (hS : LiveFootprint H S) (hSt : S t) (hSs : S s)
    (hdT : LiveExprIn H t tE) (hdS : LiveExprIn H s sE) (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hcohT : TrExprCohSub InBound bud env oc lkenv lps v Δ tE)
    (hcohS : TrExprCohSub InBound bud env oc lkenv lps v Δ sE)
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A)
    (hDefEq : TcCalleeDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k lps v)
    (hQ : ∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    leanTcIsDefEqAppSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [leanTcIsDefEqAppSpec]
  ecallC hext hl.tag_expr_ok H Fr Δ lps k t tE m _ hinv hdT fun m1 hm1 => ?_; dsimp only
  by_cases htt : lkExprCtorTag tE ≠ 5#32
  · rw [ite_eq_left htt]
    exact hQ true false 0#32 H m1 (borrowStepH_refl S H) hm1 fun _ hc => by cases hc
  rw [ite_eq_right htt]
  ecallC hext hl.tag_expr_ok H Fr Δ lps k s sE m1 _ hm1 hdS fun m2 hm2 => ?_; dsimp only
  by_cases hts : lkExprCtorTag sE ≠ 5#32
  · rw [ite_eq_left hts]
    exact hQ true false 0#32 H m2 (borrowStepH_refl S H) hm2 fun _ hc => by cases hc
  rw [ite_eq_right hts]
  have hntS : ∀ uE, tE ≠ .sort uE := fun uE h => htt (by rw [h]; dsimp [lkExprCtorTag]; decide)
  have hnsS : ∀ uE, sE ≠ .sort uE := fun uE h => hts (by rw [h]; dsimp [lkExprCtorTag]; decide)
  obtain ⟨Tt, Ts, htT, hsT, hcastA⟩ := pair_both_typed_ne_sort_c hm.toTcCastMeta hpair hntS hnsS
  refine fCollectAppArgsCastB hext hl hm2 hdT
    (fun m3 hm3 => by
      rw [ite_eq_left rfl]
      refine fFailCastB hext hl hm3 hS (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun ec H1 m4 hbr1 hm4 => ?_
      ecallC hext hl.u64VecFree_ok H1 Fr Fr Δ lps k 0#64 [] m4 _ (u64VecFrameF_nil fops Fr) hm4
        fun m5 hm5 => ?_
      ecallC hext hl.u64VecFree_ok H1 Fr Fr Δ lps k 0#64 [] m5 _ (u64VecFrameF_nil fops Fr) hm5
        fun m6 hm6 => hQ false false ec H1 m6 hbr1 hm6 fun hc => by cases hc)
    fun tData tSz tFn tFnE tArgEs tPtrs Fr1 m3 htFn0 htEq _ hdTFn htSzLen htPtrsLen htFit
      htPtrsDen hclT hufT hm3 => ?_
  rw [ite_eq_right htFn0]
  have hfreeBoth : ∀ Hc sData sPtrs Fr2 res m',
      BorrowStepH S H Hc → u64VecFrameF fops Fr1 sData sPtrs Fr2 → invH Hc Fr2 Δ lps k m' →
      (res.1 = true → res.2.1 = true →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, sData, ())
        (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, tData, ()) (fun m'' => Q res m'')) m' := by
    intro Hc sData sPtrs Fr2 ⟨ok, eq, err, ⟨⟩⟩ m' hbr hufS hm' hres
    ecallC hext hl.u64VecFree_ok Hc Fr1 Fr2 Δ lps k sData sPtrs m' _ hufS hm' fun m1' hm1' => ?_
    ecallC hext hl.u64VecFree_ok Hc Fr Fr1 Δ lps k tData tPtrs m1' _ hufT hm1' fun m2' hm2' =>
      hQ ok eq err Hc m2' hbr hm2' hres
  refine fCollectAppArgsCastB hext hl hm3 hdS
    (fun m4 hm4 => by
      rw [ite_eq_left rfl]
      refine fFailCastB hext hl hm4 hS (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun ec H1 m5 hbr1 hm5 => hfreeBoth H1 0#64 [] Fr1 (false, false, ec, ()) m5 hbr1
          (u64VecFrameF_nil fops Fr1) hm5 fun hc => by cases hc)
    fun sData sSz sFn sFnE sArgEs sPtrs Fr2 m4 hsFn0 hsEq _ hdSFn hsSzLen hsPtrsLen hsFit
      hsPtrsDen hclS hufS hm4 => ?_
  rw [ite_eq_right hsFn0]
  subst htEq; subst hsEq
  obtain ⟨hlcTFn, hlcTArgs⟩ := lkExprLC_foldl_app hlcT
  obtain ⟨hlcSFn, hlcSArgs⟩ := lkExprLC_foldl_app hlcS
  obtain ⟨hcohTFn, hcohTArgs⟩ := trExprCohSub_foldl_app hcohT
  obtain ⟨hcohSFn, hcohSArgs⟩ := trExprCohSub_foldl_app hcohS
  obtain ⟨tFn', tArgVs, htVLen, htApps, htrTFn, htrTArgs⟩ := trExprS_foldl_app_inv htrT
  obtain ⟨sFn', sArgVs, hsVLen, hsApps, htrSFn, htrSArgs⟩ := trExprS_foldl_app_inv htrS
  obtain ⟨⟨Tfn, hTFnT⟩, hTArgsInv⟩ := apps_hasTypeCastB_inv hm.toTcCastMeta (htApps ▸ htT)
  obtain ⟨⟨Sfn, hSFnT⟩, hSArgsInv⟩ := apps_hasTypeCastB_inv hm.toTcCastMeta (hsApps ▸ hsT)
  obtain ⟨hStFn, hStPtrs⟩ := hclT S hS.1 hSt
  obtain ⟨hSsFn, hSsPtrs⟩ := hclS S hS.1 hSs
  refine cCall_intro (hDefEq hm4 hS hStFn hSsFn hdTFn hdSFn hlcTFn hlcSFn hcohTFn hcohSFn
    htrTFn htrSFn (tcDefEqPairCastB_of_typed hTFnT hSFnT)
      fun okF feq errF H1 m5 hbr1 hm5 hFnEq => ?_)
  dsimp only; cases okF
  · simp only [↓reduceIte]
    exact hfreeBoth H1 sData sPtrs Fr2 _ m5 hbr1 hufS hm5 fun hc => by cases hc
  simp only [Bool.true_eq_false, ↓reduceIte]; cases feq
  · simp only [↓reduceIte]
    exact hfreeBoth H1 sData sPtrs Fr2 _ m5 hbr1 hufS hm5 fun _ hc => by cases hc
  simp only [Bool.true_eq_false, ↓reduceIte]
  by_cases hszNe : tSz ≠ sSz
  · rw [ite_eq_left hszNe]
    exact hfreeBoth H1 sData sPtrs Fr2 _ m5 hbr1 hufS hm5 fun _ hc => by cases hc
  rw [ite_eq_right hszNe]
  have hszEq : tSz = sSz := Decidable.of_not_not hszNe
  have hlenEq : tArgEs.length = sArgEs.length := by rw [← htSzLen, ← hsSzLen, hszEq]
  have hloop : ∀ (rem : Nat) (i : BitVec 64) (Hc : LkHeapMap) (mCur : Mem 64) (Ti : VExpr),
      i.toNat + rem = tArgEs.length → BorrowStepH S H Hc → invH Hc Fr2 Δ lps k mCur →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps tFn' (tArgVs.take i.toNat)) (VExpr.apps sFn' (sArgVs.take i.toNat)) Ti →
      leanTcDefEqAppLoop Γc rt tc tData tSz sData
        (fun res m' => cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, sData, ())
          (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, tData, ()) (fun m'' => Q res m'')) m')
        (rem + 1) i mCur := by
    intro rem; induction rem with
    | zero =>
      intro i Hc mCur Ti hi hbrC hmC hPref
      dsimp only [leanTcDefEqAppLoop]
      have hge : i.ult tSz = false := by simp only [BitVec.ult, decide_eq_false_iff_not]; omega
      rw [ite_eq_right (by rw [hge]; decide)]
      refine hfreeBoth Hc sData sPtrs Fr2 (true, true, 0#32, ()) mCur hbrC hufS hmC fun _ _ => ?_
      have hiT : tArgVs.take i.toNat = tArgVs := List.take_of_length_le (by omega)
      have hiS : sArgVs.take i.toNat = sArgVs := List.take_of_length_le (by omega)
      rw [hiT, hiS, ← htApps, ← hsApps] at hPref
      exact hcastA (hm.metaCast.defeq_cast hPref htT)
    | succ rem' ih =>
      intro i Hc mCur Ti hi hbrC hmC hPref
      dsimp only [leanTcDefEqAppLoop]
      have hlt : i.toNat < tArgEs.length := by omega
      have hult : i.ult tSz = true := by simp only [BitVec.ult, decide_eq_true_eq]; omega
      rw [ite_eq_left hult]
      refine fRd64FromU64VecCastB_inner hl hufT hufS hmC (by omega) (by omega) ?_
      refine fRd64FromU64VecCastB hl hufS hmC (by omega) (by omega) ?_
      obtain ⟨Ai, Bi, hPrefT, hArgT⟩ := hTArgsInv i.toNat (by omega)
      obtain ⟨_, _, _, hArgS⟩ := hSArgsInv i.toNat (by omega)
      obtain ⟨tvi, htvi, htrTAi⟩ := htrTArgs i.toNat hlt
      obtain ⟨svi, hsvi, htrSAi⟩ := htrSArgs i.toNat (by omega)
      have htviEq : tvi = tArgVs[i.toNat]'(by omega) := by
        rw [List.getElem?_eq_getElem (by omega)] at htvi; exact (Option.some.inj htvi).symm
      have hsviEq : svi = sArgVs[i.toNat]'(by omega) := by
        rw [List.getElem?_eq_getElem (by omega)] at hsvi; exact (Option.some.inj hsvi).symm
      subst htviEq; subst hsviEq
      have hPrefCast := hm.metaCast.defeq_cast hPref hPrefT
      have htdC := liveExprIn_mono_on hbrC.1 hS.1 (hStPtrs i.toNat hlt) (htPtrsDen i.toNat hlt)
      have hsdC := liveExprIn_mono_on hbrC.1 hS.1 (hSsPtrs i.toNat (by omega))
        (hsPtrsDen i.toNat (by omega))
      refine cCall_intro (hDefEq hmC (liveFootprint_mono_on hS hbrC.1)
        (hStPtrs i.toNat hlt) (hSsPtrs i.toNat (by omega)) htdC hsdC
        (hlcTArgs _ (List.getElem_mem hlt)) (hlcSArgs _ (List.getElem_mem (by omega)))
        (hcohTArgs _ (List.getElem_mem hlt)) (hcohSArgs _ (List.getElem_mem (by omega)))
        htrTAi htrSAi (tcDefEqPairCastB_of_typed hArgT hArgS)
        fun okA aeq errA Hnext mNext hbrN hmNext hArgEq => ?_)
      have hbrTot := borrowStepH_trans hbrC hbrN
      dsimp only; cases okA
      · simp only [↓reduceIte]
        exact hfreeBoth Hnext sData sPtrs Fr2 _ mNext hbrTot hufS hmNext fun hc => by cases hc
      simp only [Bool.true_eq_false, ↓reduceIte]; cases aeq
      · simp only [↓reduceIte]
        exact hfreeBoth Hnext sData sPtrs Fr2 _ mNext hbrTot hufS hmNext fun _ hc => by cases hc
      simp only [Bool.true_eq_false, ↓reduceIte]
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hNextEq : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
          (VExpr.apps tFn' (tArgVs.take (i + 1#64).toNat))
          (VExpr.apps sFn' (sArgVs.take (i + 1#64).toNat))
          (Bi.inst (tArgVs[i.toNat]'(by omega))) := by
        rw [hi1, List.take_succ_eq_append_getElem (by omega),
          List.take_succ_eq_append_getElem (by omega), VExpr.apps_append, VExpr.apps_append]
        exact .appDF hPrefCast (hArgEq rfl rfl)
      exact ih (i + 1#64) Hnext mNext _ (by omega) hbrTot hmNext hNextEq
  exact ⟨tArgEs.length + 1, hloop tArgEs.length 0#64 H1 m5 Tfn (by simp) hbr1 hm5
    (by simpa [VExpr.apps] using hFnEq rfl rfl)⟩

/-! ## 3. Field 3 (`isDefEqBinding_castB_realizes`, Exact `tk = sk`!) -/

private theorem bindStep_mkFresh_castB {Frame InBound bud env oc lkenv v tc rt st pool envP invH
    fops
    Γext Γc}
    (hm : TcDefEqStructCastBMeta InBound bud env oc lkenv v)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (hext : ExtSub Γext Γc)
    {H0 Hc H1 HF : LkHeapMap} {S0' Sc : BitVec 64 → Prop} {Fr FrC : Frame} {k : Nat}
    {Δ ΔC : VLCtx} {lps : List LkName} {sh sn cur data sz cap sC tb sb vstF : BitVec 64}
    {ptrs : List (BitVec 64)} {pref : List LkExpr} {fids : List LkName}
    {tCE sCE tdE tbE sdE sbE : LkExpr} {tnm snm : LkName} {tbi sbi : LkBinderInfo}
    {t' s' A tC' sC' TC At As bt bs Bt Bs : VExpr} {uAt uAs : VLevel}
    {mF : Mem 64} {Q : Post tExpB}
    {kNext : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hfp0 : LiveFootprint H0 S0') (hfpSc : LiveFootprint Hc Sc)
    (hS0subC : ∀ p, S0' p → Sc p) (hPtrsSc : ∀ x ∈ ptrs, Sc x)
    (hOwnSc : ∀ x ∈ ptrs ++ [cur], Sc x)
    (hle1 : LkHeapLeOn Sc Hc H1) (hle1F : LkHeapLeOn Sc H1 HF)
    (hof : objVecFrameF fops Fr data cap ptrs FrC) (hsz : sz.toNat = ptrs.length)
    (hpush : ∃ lf ld, VLCtxPushFVars Δ lf ld ΔC)
    (htrCur : LctxHeadTrack invH tc HF ΔC lps cur)
    (hbagF : FreshOwnedBagH H0 HF S0' (vstF :: (ptrs ++ [cur])))
    (hmF : invH HF FrC ΔC lps k mF)
    (hSsC : S0' sC) (hdsC : LiveExprIn Hc sC sCE)
    (hStb : S0' tb) (hSsb : S0' sb) (htbE : LiveExprIn H1 tb tbE) (hsbE : LiveExprIn H1 sb sbE)
    (hvstF : LiveExprIn HF vstF (sdE.instantiatePure 0 (pref ++ fids.map LkExpr.fvar) true))
    (hlen : ptrs.length = (pref ++ fids.map LkExpr.fvar).length)
    (hdenS : ∀ (i : Nat) (hi : i < ptrs.length),
      LiveExprIn Hc ptrs[i] ((pref ++ fids.map LkExpr.fvar)[i]'(by omega)))
    (hlcS : ∀ x ∈ pref ++ fids.map LkExpr.fvar, lkExprLC x)
    (hK : (tCE = .lam tnm tdE tbE tbi ∧ sCE = .lam snm sdE sbE sbi) ∨
      (tCE = .forallE tnm tdE tbE tbi ∧ sCE = .forallE snm sdE sbE sbi))
    (hbvTb : tbE.structLooseBVarRange ≤ fids.length + 1)
    (hbvSb : sbE.structLooseBVarRange ≤ fids.length + 1)
    (hszTb : lkExprSize tbE < lkExprSize tCE)
    (hlcSdI : lkExprLC (sdE.instantiatePure 0 (pref ++ fids.map LkExpr.fvar) true))
    (htrAs :
      TrExprS env lkenv lps ΔC (sdE.instantiatePure 0 (pref ++ fids.map LkExpr.fvar) true) As)
    (htrBt : TrExprS env lkenv lps (ΔC.pushLam none At)
      (tbE.instantiatePure 1 (pref ++ fids.map LkExpr.fvar) true) bt)
    (htrBs : TrExprS env lkenv lps (ΔC.pushLam none As)
      (sbE.instantiatePure 1 (pref ++ fids.map LkExpr.fvar) true) bs)
    (hBuAt : InBound (uAt.eval v)) (hBuAs : InBound (uAs.eval v))
    (hbtT : HasTypeCastB InBound bud env oc lps.length v (At :: ΔC.toVCtx) bt Bt)
    (hAsT : HasTypeCastB InBound bud env oc lps.length v ΔC.toVCtx As (.sort uAs))
    (hbsT : HasTypeCastB InBound bud env oc lps.length v (As :: ΔC.toVCtx) bs Bs)
    (hdomEq : IsDefEqCastB InBound bud env oc lps.length v ΔC.toVCtx At As (.sort uAt))
    (hComb : IsDefEqCastB InBound bud env oc lps.length v ΔC.toVCtx At As (.sort uAt) →
      IsDefEqCastB InBound bud env oc lps.length v (At :: ΔC.toVCtx) bt bs Bt →
      IsDefEqCastB InBound bud env oc lps.length v ΔC.toVCtx tC' sC' TC)
    (kBack : IsDefEqCastB InBound bud env oc lps.length v ΔC.toVCtx tC' sC' TC →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A)
    (hClean : ∀ Hx curX data sz cap (ptrs : List (BitVec 64)) FrX ΔX (res : Tup Val tExpB) m',
      objVecFrameF fops Fr data cap ptrs FrX → sz.toNat = ptrs.length →
      (∃ lf ld, VLCtxPushFVars Δ lf ld ΔX) →
      LctxHeadTrack invH tc Hx ΔX lps curX →
      FreshOwnedBagH H0 Hx S0' (ptrs ++ [curX]) → (∀ p ∈ ptrs, LkLiveObjAtH Hx p) →
      invH Hx FrX ΔX lps k m' →
      (res.1 = true → res.2.1 = true →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      leanTcBindClean Γc rt tc sh sn data sz Q res m')
    (hNext : ∀ (Hn : LkHeapMap) (curN d' sz' c' tb sb : BitVec 64) (ptrs' : List (BitVec 64))
      (pref' : List LkExpr) (fids' : List LkName) (Fr' : Frame) (Δ' : VLCtx)
      (tbE sbE : LkExpr) (tb' sb' TB' : VExpr) (m' : Mem 64),
      let sub' := pref' ++ fids'.map LkExpr.fvar
      lkExprSize tbE < lkExprSize tCE →
      objVecFrameF fops Fr d' c' ptrs' Fr' → sz'.toNat = ptrs'.length →
      (∃ lf ld, VLCtxPushFVars Δ lf ld Δ') →
      LctxHeadTrack invH tc Hn Δ' lps curN → FreshOwnedBagH H0 Hn S0' (ptrs' ++ [curN]) →
      invH Hn Fr' Δ' lps k m' → S0' tb → S0' sb →
      LiveExprIn Hn tb tbE → LiveExprIn Hn sb sbE → ∀ (hl' : ptrs'.length = sub'.length),
      (∀ (i : Nat) (hi : i < ptrs'.length), LiveExprIn Hn ptrs'[i] (sub'[i]'(by omega))) →
      (∀ x ∈ sub', lkExprLC x) →
      tbE.structLooseBVarRange ≤ fids'.length → sbE.structLooseBVarRange ≤ fids'.length →
      TrExprS env lkenv lps Δ' (tbE.instantiatePure 0 sub' true) tb' →
      TrExprS env lkenv lps Δ' (sbE.instantiatePure 0 sub' true) sb' →
      HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx tb' TB' →
      (∃ Ts, HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx sb' Ts) →
      (IsDefEqCastB InBound bud env oc lps.length v Δ'.toVCtx tb' sb' TB' →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      kNext d' sz' c' tb sb m') :
    cGet Γc sC 0#32 (fun sNm =>
    cCall1 Γc "lk_expr_binder_info" t1 i32 (sC, ()) (fun sBi =>
    cCall1 Γc "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] i64
      (rt, tc + 8#64, st + 24#64, sNm, vstF, sBi, ()) (fun fvRaw =>
        mAdoptExpr Γc tc fvRaw
          (fun ec => cDec Γc rt vstF (leanTcBindClean Γc rt tc sh sn data sz Q
            (false, false, ec, ())))
          (fun fv =>
            mObjVecPushExpr Γc rt data sz cap fv (fun d' s' c' okP m5' =>
              if okP = 0#32 then
                mTcFailOom Γc tc (fun ec =>
                  cDec Γc rt vstF (leanTcBindClean Γc rt tc sh sn d' s' Q
                    (false, false, ec, ()))) m5'
              else cDec Γc rt vstF (kNext d' s' c' tb sb) m5'))))) mF := by
  let substEs := pref ++ fids.map LkExpr.fvar
  have hvs0 : CtorGetValid sCE 0#32 := by rcases hK with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Or.inl rfl
  have hbiS : IsBinderExpr sCE := by rcases hK with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial
  have hfpSc1 := liveFootprint_mono_on hfpSc hle1
  have hleCF := LkHeapLeOn.trans hle1 hle1F
  have hfpScF := liveFootprint_mono_on hfpSc hleCF
  have hdsF := liveExprIn_mono_on hleCF hfpSc.1 (hS0subC sC hSsC) hdsC
  ecallC hext hl.ctorGet_ok HF FrC ΔC lps k sC sCE 0#32 mF _ hmF hdsF hvs0
    fun sNm mF1 hmF1 _ _ _ hsNmL _ _ hsNmP _ _ _ _ => ?_
  have hsNmE : LiveNameIn HF sNm snm := by
    rcases hK with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hsNmL rfl _ _ _ _ rfl
    · exact hsNmP rfl _ _ _ _ rfl
  ecallC hext hl.binderInfo_ok HF FrC ΔC lps k sC sCE mF1 _ hmF1 hdsF hbiS
    fun sBi mF2 hmF2 _ _ => ?_
  let SF := HeapReach HF (fun p => Sc p ∨ p = vstF)
  have hfpSF : LiveFootprint HF SF :=
    liveFootprint_reach (hl.inv_noDangling hmF2) fun p hp =>
      hp.elim (hfpScF.2 p) (· ▸ liveExprIn_liveObjAtH hvstF)
  have hScSF : ∀ p, Sc p → SF p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hS0SF : ∀ p, S0' p → SF p := fun p hp => hScSF p (hS0subC p hp)
  have hOwnSF : ∀ x ∈ vstF :: (ptrs ++ [cur]), SF x := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact TwoZoneReach.root (Or.inr rfl)
    · exact hScSF x (hOwnSc x hx')
  have hSFcur : SF cur := hScSF cur (hOwnSc cur (List.mem_append_right _ List.mem_cons_self))
  ecallC hext hl.mkCdeclFresh_ok HF SF FrC ΔC lps k cur sNm snm vstF sBi
    (sdE.instantiatePure 0 substEs true) As uAs mF2 _ hmF2 (lctxHeadTrack_cell hl hmF2 htrCur)
    hfpSF hSFcur hsNmE hvstF hlcSdI htrAs hBuAs hAsT fun fvRaw H3 mF3 hbrF3 hfv => ?_
  have hfpSF3 := liveFootprint_mono_on hfpSF hbrF3.1
  rcases hfv with ⟨rfl, hmF3⟩ | ⟨hfv0, hfrFv, cur', Rcur', fid, hcellCur', hliveCur', _,
      hfreshCur', hExtCur', hfresh, hdenFv, hmF3⟩
  · refine fAdoptExprCastB hext hl hmF3 hfpSF3
      (fun ec H4 mE hbr34 hmE => by
        have hbrF4 := borrowStepH_trans hbrF3 hbr34
        have hbag4 := freshOwnedBagH_comp_borrow hS0SF hOwnSF hbagF hbrF4
        have hfp4 := liveFootprint_mono_on hfpSF hbrF4.1
        have hlive4 : ∀ y ∈ ptrs ++ [cur], LkLiveObjAtH H4 y :=
          fun y hy => hfp4.2 y (hScSF y (hOwnSc y hy))
        have htr4 := lctxHeadTrack_mono_on htrCur hfpSF.1 hSFcur hbrF4.1
        refine fDecBagHeadCastB hext hl hfp0 hbag4 hlive4 hmE fun H5 mE1 hle45 hbag5 hmE1 =>
          hClean H5 cur data sz cap ptrs FrC ΔC _ mE1 hof hsz hpush
            (lctxHeadTrack_mono_on htr4 (heapClosed_reach H4 _)
              (TwoZoneReach.root (Or.inr ⟨cur, List.mem_append_right _ List.mem_cons_self, rfl⟩))
              hle45)
            hbag5
            (fun p hp => liveObj_of_reach_mem (liveFootprint_mono_on hfp0 hbag4.1)
              (hl.inv_noDangling hmE) hlive4 hle45 (List.mem_append_left _ hp))
            hmE1 fun hc => by cases hc)
      fun hc => absurd rfl hc
  · let ΔNext := ΔC.pushLam (some fid) As
    have hpushN : ∃ lf ld, VLCtxPushFVars Δ lf ld ΔNext :=
      let ⟨lf, ld, hp⟩ := hpush; ⟨lf ++ [fid], ld ++ [As], .snoc hp hfresh⟩
    have hbag3 : FreshOwnedBagH H0 H3 S0' (fvRaw :: vstF :: (ptrs ++ [cur'])) := by
      simpa [List.cons_append] using
        freshOwnedBagH_push_lctx_mid (l1 := vstF :: ptrs) (l2 := []) hS0SF
          (fun x hx => hOwnSF x (by simpa [List.cons_append] using hx))
          (by simpa [List.cons_append] using hbagF) hfrFv hfreshCur' hExtCur'
    have htrCur3 : LctxHeadTrack invH tc H3 ΔNext lps cur' :=
      lctxHeadTrack_init hmF3 hcellCur' hliveCur'
    dsimp only [mAdoptExpr]; rw [ite_eq_right hfv0]
    have hliveRest3 : ∀ x ∈ vstF :: (ptrs ++ [cur']), LkLiveObjAtH H3 x := fun x hx => by
      rcases List.mem_cons.mp hx with h | hx1
      · rw [h]; exact hfpSF3.2 vstF (TwoZoneReach.root (Or.inr rfl))
      · rcases List.mem_append.mp hx1 with h1 | h2
        · exact hfpSF3.2 x (hScSF x (hPtrsSc x h1))
        · rw [List.mem_singleton.mp h2]; exact hliveCur'
    refine fObjVecPushCastB hext hl hfp0 hof hsz hbag3 hliveRest3 hmF3
      (fun d' s' c' Fr' H4 mP hof' hs' hle34 hbag4 hmP => by
        rw [ite_eq_left rfl]
        have hfp03 := liveFootprint_mono_on hfp0 hbag3.1
        have hfp04 := liveFootprint_mono_on hfp0 hbag4.1
        have hliveR4 : ∀ y ∈ vstF :: (ptrs ++ [cur']), LkLiveObjAtH H4 y :=
          fun y hy => liveObj_of_reach_mem hfp03 (hl.inv_noDangling hmF3) hliveRest3 hle34 hy
        have htr4 := lctxHeadTrack_mono_on htrCur3 (heapClosed_reach H3 _)
          (TwoZoneReach.root (Or.inr ⟨cur',
            List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), rfl⟩)) hle34
        let S4 := HeapReach H4 (fun p => S0' p ∨ ∃ y ∈ vstF :: (ptrs ++ [cur']), p = y)
        have hfpS4 : LiveFootprint H4 S4 :=
          liveFootprint_reach (hl.inv_noDangling hmP) fun p hp =>
            hp.elim (hfp04.2 p) fun ⟨y, hy, hpy⟩ => hpy ▸ hliveR4 y hy
        refine fFailCastB hext hl hmP hfpS4 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
          fun ec H5 mP1 hbr45 hmP1 => ?_
        have hbag5 := freshOwnedBagH_comp_borrow (fun _ h => TwoZoneReach.root (Or.inl h))
          (fun y hy => TwoZoneReach.root (Or.inr ⟨y, hy, rfl⟩)) hbag4 hbr45
        have hfpS5 := liveFootprint_mono_on hfpS4 hbr45.1
        have hlive5 : ∀ y ∈ ptrs ++ [cur'], LkLiveObjAtH H5 y := fun y hy =>
          hfpS5.2 y (TwoZoneReach.root (Or.inr ⟨y, List.mem_cons_of_mem _ hy, rfl⟩))
        have htr5 := lctxHeadTrack_mono_on htr4 hfpS4.1
          (TwoZoneReach.root (Or.inr ⟨cur',
            List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), rfl⟩)) hbr45.1
        refine fDecBagHeadCastB hext hl hfp0 hbag5 hlive5 hmP1 fun H6 mP2 hle56 hbag6 hmP2 =>
          hClean H6 cur' d' s' c' ptrs Fr' ΔNext _ mP2 hof' hs' hpushN
            (lctxHeadTrack_mono_on htr5 (heapClosed_reach H5 _)
              (TwoZoneReach.root (Or.inr ⟨cur', List.mem_append_right _ List.mem_cons_self, rfl⟩))
              hle56)
            hbag6
            (fun p hp => liveObj_of_reach_mem (liveFootprint_mono_on hfp0 hbag5.1)
              (hl.inv_noDangling hmP1) hlive5 hle56 (List.mem_append_left _ hp))
            hmP2 fun hc => by cases hc)
      fun d' s' c' Fr' mP hof' hs' hmP => ?_
    rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
    have hbag3' : FreshOwnedBagH H0 H3 S0' (vstF :: ((ptrs ++ [fvRaw]) ++ [cur'])) :=
      freshOwnedBagH_perm (by
        have h1 : (fvRaw :: vstF :: (ptrs ++ [cur'])).Perm (vstF :: fvRaw :: (ptrs ++ [cur'])) :=
          .swap _ _ _
        have h2 : (fvRaw :: (ptrs ++ [cur'])).Perm ((ptrs ++ [fvRaw]) ++ [cur']) := by
          simpa [List.append_assoc] using
            (List.perm_middle (l₁ := ptrs) (a := fvRaw) (l₂ := [cur'])).symm
        exact h1.trans (.cons vstF h2)) hbag3
    have hle13 : LkHeapLeOn Sc H1 H3 := LkHeapLeOn.trans hle1F (LkHeapLeOn.anti hScSF hbrF3.1)
    have hdenS3 := ptrs_den_mono_on (LkHeapLeOn.trans hle1 hle13) hfpSc.1 hPtrsSc hlen hdenS
    have hlive3' : ∀ y ∈ (ptrs ++ [fvRaw]) ++ [cur'], LkLiveObjAtH H3 y := fun y hy => by
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with (h1 | hyEq) | hyEq
      · exact hfpSF3.2 y (hScSF y (hPtrsSc y h1))
      · rw [hyEq]; exact liveExprIn_liveObjAtH hdenFv
      · rw [hyEq]; exact hliveCur'
    refine fDecBagHeadCastB hext hl hfp0 hbag3' hlive3' hmP fun H4 mP1 hle34 hbag4 hmP1 => ?_
    have htr4 := lctxHeadTrack_mono_on htrCur3 (heapClosed_reach H3 _)
      (TwoZoneReach.root (Or.inr ⟨cur', List.mem_append_right _ List.mem_cons_self, rfl⟩)) hle34
    have htb3 := liveExprIn_mono_on hle13 hfpSc1.1 (hS0subC tb hStb) htbE
    have hsb3 := liveExprIn_mono_on hle13 hfpSc1.1 (hS0subC sb hSsb) hsbE
    have htb4 := liveExprIn_of_reach_S hle34 hStb htb3
    have hsb4 := liveExprIn_of_reach_S hle34 hSsb hsb3
    have hdenFv4 := liveExprIn_of_reach_mem hle34
      (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)) hdenFv
    have hdenS4 : ∀ (i : Nat) (hi : i < ptrs.length),
        LiveExprIn H4 ptrs[i] (substEs[i]'(by rw [← hlen]; exact hi)) := fun i hi =>
      liveExprIn_of_reach_mem hle34
        (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem hi))) (hdenS3 i hi)
    let subst' := pref ++ (fids ++ [fid]).map LkExpr.fvar
    have hSubEq : subst' = substEs ++ [.fvar fid] := by
      simp only [subst', substEs, List.map_append, List.map_singleton, List.append_assoc]
    obtain ⟨hlen', hdenS'⟩ := den_snoc_H hlen hSubEq hdenS4 hdenFv4
    have hlcS' : ∀ x ∈ subst', lkExprLC x := fun x hx => by
      rw [hSubEq] at hx; rcases List.mem_append.mp hx with h1 | h2
      · exact hlcS x h1
      · simp only [List.mem_singleton] at h2; subst h2; rfl
    have htbInst : tbE.instantiatePure 0 subst' true =
        (tbE.instantiatePure 1 substEs true).instantiatePure 0 [.fvar fid] false := by
      rw [hSubEq]; exact lkExpr_instRev_snoc_fvar_under (off := 0) (by simpa using hbvTb)
    have hsbInst : sbE.instantiatePure 0 subst' true =
        (sbE.instantiatePure 1 substEs true).instantiatePure 0 [.fvar fid] false := by
      rw [hSubEq]; exact lkExpr_instRev_snoc_fvar_under (off := 0) (by simpa using hbvSb)
    have hbvTbI : (tbE.instantiatePure 1 substEs true).structLooseBVarRange ≤ 1 :=
      lkExpr_instRev_range_le hlcS tbE 1
        (by simp only [List.length_append, List.length_map]; omega)
    have hbvSbI : (sbE.instantiatePure 1 substEs true).structLooseBVarRange ≤ 1 :=
      lkExpr_instRev_range_le hlcS sbE 1
        (by simp only [List.length_append, List.length_map]; omega)
    obtain ⟨bt2, htrBt2, hbtEq2⟩ :=
      hm.tr_ctxConv_head hBuAt hdomEq (trExprS_open_fvar hfresh hbvTbI htrBt) hbtT
    exact hNext H4 cur' d' s' c' tb sb (ptrs ++ [fvRaw]) pref (fids ++ [fid]) Fr' ΔNext tbE sbE
      bt2 bs Bt mP1 hszTb hof' (by simp [hs']) hpushN htr4 hbag4 hmP1 hStb hSsb htb4 hsb4 hlen'
      hdenS' hlcS' (by simp; omega) (by simp; omega)
      (by rw [htbInst]; exact htrBt2)
      (by rw [hsbInst]; exact trExprS_open_fvar hfresh hbvSbI htrBs)
      (IsDefEqCastB.refl_r hbtEq2) ⟨Bs, hbsT⟩ fun hbodyAs =>
        kBack (hComb hdomEq
          (IsDefEqCastB.ctx_conv (pre := []) hBuAt (.symm hdomEq) (.trans hbtEq2 hbodyAs)))

private theorem bindStep_dontCare_castB {Frame InBound bud env oc lkenv v tc rt st pool envP invH
    fops Γext Γc}
    (hm : TcDefEqStructCastBMeta InBound bud env oc lkenv v)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (hext : ExtSub Γext Γc)
    {H0 Hc H1 : LkHeapMap} {S0' Sc : BitVec 64 → Prop} {Fr FrC : Frame} {k : Nat}
    {Δ ΔC : VLCtx} {lps : List LkName} {sh sn cur data sz cap tb sb vst : BitVec 64}
    {hasVst : Bool} {ptrs : List (BitVec 64)} {pref : List LkExpr} {fids : List LkName}
    {tCE tbE sdE sbE : LkExpr} {t' s' A tC' sC' TC At As bt bs Bt Bs : VExpr} {uAt : VLevel}
    {m8 : Mem 64} {Q : Post tExpB}
    {kNext : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hfp0 : LiveFootprint H0 S0') (hfpSc : LiveFootprint Hc Sc)
    (hS0subC : ∀ p, S0' p → Sc p) (hPtrsSc : ∀ x ∈ ptrs, Sc x)
    (hOwnSc : ∀ x ∈ ptrs ++ [cur], Sc x)
    (hbag0 : FreshOwnedBagH H0 Hc S0' (ptrs ++ [cur])) (hle1 : LkHeapLeOn Sc Hc H1)
    (hvstF : hasVst = false → vst = 1#64 ∧ FreshOwnedBagH H0 H1 S0' (ptrs ++ [cur]))
    (hvstT : hasVst = true → FreshOwnedBagH H0 H1 S0' (vst :: (ptrs ++ [cur])) ∧
      LiveExprIn H1 vst (sdE.instantiatePure 0 (pref ++ fids.map LkExpr.fvar) true))
    (hof : objVecFrameF fops Fr data cap ptrs FrC) (hsz : sz.toNat = ptrs.length)
    (hpush : ∃ lf ld, VLCtxPushFVars Δ lf ld ΔC)
    (htrCur : LctxHeadTrack invH tc H1 ΔC lps cur) (hm8 : invH H1 FrC ΔC lps k m8)
    (hStb : S0' tb) (hSsb : S0' sb) (htbE : LiveExprIn H1 tb tbE) (hsbE : LiveExprIn H1 sb sbE)
    (hlcTb : lkExprLC tbE) (hlcSb : lkExprLC sbE)
    (hlen : ptrs.length = (pref ++ fids.map LkExpr.fvar).length)
    (hdenS : ∀ (i : Nat) (hi : i < ptrs.length),
      LiveExprIn Hc ptrs[i] ((pref ++ fids.map LkExpr.fvar)[i]'(by omega)))
    (hlcS : ∀ x ∈ pref ++ fids.map LkExpr.fvar, lkExprLC x)
    (hszTb : lkExprSize tbE < lkExprSize tCE)
    (htrBt : TrExprS env lkenv lps (ΔC.pushLam none At)
      (tbE.instantiatePure 1 (pref ++ fids.map LkExpr.fvar) true) bt)
    (htrBs : TrExprS env lkenv lps (ΔC.pushLam none As)
      (sbE.instantiatePure 1 (pref ++ fids.map LkExpr.fvar) true) bs)
    (hBuAt : InBound (uAt.eval v))
    (hbtT : HasTypeCastB InBound bud env oc lps.length v (At :: ΔC.toVCtx) bt Bt)
    (hbsT : HasTypeCastB InBound bud env oc lps.length v (As :: ΔC.toVCtx) bs Bs)
    (hdomEq : IsDefEqCastB InBound bud env oc lps.length v ΔC.toVCtx At As (.sort uAt))
    (hComb : IsDefEqCastB InBound bud env oc lps.length v ΔC.toVCtx At As (.sort uAt) →
      IsDefEqCastB InBound bud env oc lps.length v (At :: ΔC.toVCtx) bt bs Bt →
      IsDefEqCastB InBound bud env oc lps.length v ΔC.toVCtx tC' sC' TC)
    (kBack : IsDefEqCastB InBound bud env oc lps.length v ΔC.toVCtx tC' sC' TC →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A)
    (hClean : ∀ Hx curX data sz cap (ptrs : List (BitVec 64)) FrX ΔX (res : Tup Val tExpB) m',
      objVecFrameF fops Fr data cap ptrs FrX → sz.toNat = ptrs.length →
      (∃ lf ld, VLCtxPushFVars Δ lf ld ΔX) →
      LctxHeadTrack invH tc Hx ΔX lps curX →
      FreshOwnedBagH H0 Hx S0' (ptrs ++ [curX]) → (∀ p ∈ ptrs, LkLiveObjAtH Hx p) →
      invH Hx FrX ΔX lps k m' →
      (res.1 = true → res.2.1 = true →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      leanTcBindClean Γc rt tc sh sn data sz Q res m')
    (hNext : ∀ (Hn : LkHeapMap) (curN d' sz' c' tb sb : BitVec 64) (ptrs' : List (BitVec 64))
      (pref' : List LkExpr) (fids' : List LkName) (Fr' : Frame) (Δ' : VLCtx)
      (tbE sbE : LkExpr) (tb' sb' TB' : VExpr) (m' : Mem 64),
      let sub' := pref' ++ fids'.map LkExpr.fvar
      lkExprSize tbE < lkExprSize tCE →
      objVecFrameF fops Fr d' c' ptrs' Fr' → sz'.toNat = ptrs'.length →
      (∃ lf ld, VLCtxPushFVars Δ lf ld Δ') →
      LctxHeadTrack invH tc Hn Δ' lps curN → FreshOwnedBagH H0 Hn S0' (ptrs' ++ [curN]) →
      invH Hn Fr' Δ' lps k m' → S0' tb → S0' sb →
      LiveExprIn Hn tb tbE → LiveExprIn Hn sb sbE → ∀ (hl' : ptrs'.length = sub'.length),
      (∀ (i : Nat) (hi : i < ptrs'.length), LiveExprIn Hn ptrs'[i] (sub'[i]'(by omega))) →
      (∀ x ∈ sub', lkExprLC x) →
      tbE.structLooseBVarRange ≤ fids'.length → sbE.structLooseBVarRange ≤ fids'.length →
      TrExprS env lkenv lps Δ' (tbE.instantiatePure 0 sub' true) tb' →
      TrExprS env lkenv lps Δ' (sbE.instantiatePure 0 sub' true) sb' →
      HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx tb' TB' →
      (∃ Ts, HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx sb' Ts) →
      (IsDefEqCastB InBound bud env oc lps.length v Δ'.toVCtx tb' sb' TB' →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      kNext d' sz' c' tb sb m') :
    cCall1 Γc "lk_tc_mk_dont_care" t1 i64 (rt, ()) (fun dcRaw =>
      mAdoptExpr Γc tc dcRaw
        (fun ec => cDec Γc rt vst (leanTcBindClean Γc rt tc sh sn data sz Q (false, false, ec, ())))
        (fun dc =>
          mObjVecPushExpr Γc rt data sz cap dc (fun d' s' c' okP m5' =>
            if okP = 0#32 then
              mTcFailOom Γc tc (fun ec =>
                cDec Γc rt vst (leanTcBindClean Γc rt tc sh sn d' s' Q (false, false, ec, ()))) m5'
            else cDec Γc rt vst (kNext d' s' c' tb sb) m5'))) m8 := by
  let substEs := pref ++ fids.map LkExpr.fvar
  have hfpSc1 := liveFootprint_mono_on hfpSc hle1
  have hDecVst : ∀ {Hx FrX ΔX mX cont} (xs : List (BitVec 64)),
      (hasVst = false → FreshOwnedBagH H0 Hx S0' (xs ++ [cur])) →
      (hasVst = true → FreshOwnedBagH H0 Hx S0' (vst :: (xs ++ [cur]))) →
      (∀ y ∈ xs ++ [cur], LkLiveObjAtH Hx y) → invH Hx FrX ΔX lps k mX →
      (∀ H' m',
        LkHeapLeOn (HeapReach Hx (fun p => S0' p ∨ ∃ y ∈ xs ++ [cur], p = y)) Hx H' →
        FreshOwnedBagH H0 H' S0' (xs ++ [cur]) → invH H' FrX ΔX lps k m' → cont m') →
      cDec Γc rt vst cont mX := by
    intro Hx FrX ΔX mX cont xs hF hT hxsLive hmX hcont
    cases hasVst
    · rw [(hvstF rfl).1]
      ecallC hext hl.dec_scalar_ok Hx FrX ΔX lps k mX _ hmX fun _ m' hm' =>
        hcont Hx m' (LkHeapLeOn.refl _ _) (hF rfl) hm'
    · exact fDecBagHeadCastB hext hl hfp0 (hT rfl) hxsLive hmX hcont
  let S1v := HeapReach H1 (fun p => Sc p ∨ (hasVst = true ∧ p = vst))
  have hfpS1v : LiveFootprint H1 S1v :=
    liveFootprint_reach (hl.inv_noDangling hm8) fun p hp =>
      hp.elim (hfpSc1.2 p) fun ⟨ht, hpeq⟩ => hpeq ▸ liveExprIn_liveObjAtH (hvstT ht).2
  have hScS1v : ∀ p, Sc p → S1v p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hS0S1v : ∀ p, S0' p → S1v p := fun p hp => hScS1v p (hS0subC p hp)
  have hS1vCur : S1v cur := hScS1v cur (hOwnSc cur (List.mem_append_right _ List.mem_cons_self))
  ecallC hext hl.mkDontCare_ok H1 S1v FrC ΔC lps k m8 _ hm8 hfpS1v
    fun dcRaw H2 m9 hbr12 hm9 hdc => ?_
  have hfpS2v := liveFootprint_mono_on hfpS1v hbr12.1
  refine fAdoptExprCastB hext hl hm9 hfpS2v
    (fun ec H3 m10 hbr23 hm10 => by
      have hbr13 := borrowStepH_trans hbr12 hbr23
      have hfpS3v := liveFootprint_mono_on hfpS1v hbr13.1
      have hlive3 : ∀ y ∈ ptrs ++ [cur], LkLiveObjAtH H3 y :=
        fun y hy => hfpS3v.2 y (hScS1v y (hOwnSc y hy))
      have htr3 := lctxHeadTrack_mono_on htrCur hfpS1v.1 hS1vCur hbr13.1
      refine hDecVst ptrs
        (fun hf => freshOwnedBagH_comp_borrow hS0S1v (fun y hy => hScS1v y (hOwnSc y hy))
          (hvstF hf).2 hbr13)
        (fun ht => freshOwnedBagH_comp_borrow hS0S1v (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact TwoZoneReach.root (Or.inr ⟨ht, rfl⟩)
          · exact hScS1v y (hOwnSc y hy')) (hvstT ht).1 hbr13)
        hlive3 hm10 fun H4 m11 hle34 hbag4 hm11 =>
        hClean H4 cur data sz cap ptrs FrC ΔC _ m11 hof hsz hpush
          (lctxHeadTrack_mono_on htr3 (heapClosed_reach H3 _)
            (TwoZoneReach.root (Or.inr ⟨cur, List.mem_append_right _ List.mem_cons_self, rfl⟩))
            hle34)
          hbag4
          (fun p hp => liveObj_of_reach_mem (liveFootprint_mono_on hfp0
            (LkHeapLeOn.trans hbag0.1 (LkHeapLeOn.anti hS0subC
              (LkHeapLeOn.trans hle1 (LkHeapLeOn.anti hScS1v hbr13.1)))))
            (hl.inv_noDangling hm10) hlive3 hle34 (List.mem_append_left _ hp))
          hm11 fun hc => by cases hc)
    fun hdc0 => ?_
  obtain ⟨hfrDc, dcE, hdenDc, hlcDc⟩ := hdc hdc0
  have htr2 := lctxHeadTrack_mono_on htrCur hfpS1v.1 hS1vCur hbr12.1
  have hlivePtrs2 : ∀ y ∈ ptrs ++ [cur], LkLiveObjAtH H2 y :=
    fun y hy => hfpS2v.2 y (hScS1v y (hOwnSc y hy))
  have hdoDcPush : ∀ (restDc : List (BitVec 64)),
      (hasVst = false → restDc = ptrs ++ [cur]) →
      (hasVst = true → restDc = vst :: (ptrs ++ [cur])) →
      FreshOwnedBagH H0 H2 S0' (dcRaw :: restDc) →
      (∀ y ∈ restDc, LkLiveObjAtH H2 y) →
      mObjVecPushExpr Γc rt data sz cap dcRaw (fun d' s' c' okP m5' =>
        if okP = 0#32 then
          mTcFailOom Γc tc (fun ec =>
            cDec Γc rt vst (leanTcBindClean Γc rt tc sh sn d' s' Q
              (false, false, ec, ()))) m5'
        else cDec Γc rt vst (kNext d' s' c' tb sb) m5') m9 := by
    intro restDc hrF hrT hbagDc hliveDc
    have hCurInRestDc : cur ∈ restDc := by
      cases hbv : hasVst
      · rw [hrF hbv]; exact List.mem_append_right _ List.mem_cons_self
      · rw [hrT hbv]; exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
    refine fObjVecPushCastB hext hl hfp0 hof hsz hbagDc hliveDc hm9
      (fun d' s' c' Fr' H3 mP hof' hs' hle23 hbag3 hmP => by
        rw [ite_eq_left rfl]
        have hfp02 := liveFootprint_mono_on hfp0 hbagDc.1
        have hfp03 := liveFootprint_mono_on hfp0 hbag3.1
        have hliveR3 : ∀ y ∈ restDc, LkLiveObjAtH H3 y :=
          fun y hy => liveObj_of_reach_mem hfp02 (hl.inv_noDangling hm9) hliveDc hle23 hy
        have htr3 := lctxHeadTrack_mono_on htr2 (heapClosed_reach H2 _)
          (TwoZoneReach.root (Or.inr ⟨cur, hCurInRestDc, rfl⟩)) hle23
        let S3 := HeapReach H3 (fun p => S0' p ∨ ∃ y ∈ restDc, p = y)
        have hfpS3 : LiveFootprint H3 S3 :=
          liveFootprint_reach (hl.inv_noDangling hmP) fun p hp =>
            hp.elim (hfp03.2 p) fun ⟨y, hy, hpy⟩ => hpy ▸ hliveR3 y hy
        refine fFailCastB hext hl hmP hfpS3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
          fun ec H4 mP1 hbr34 hmP1 => ?_
        have hbag4 := freshOwnedBagH_comp_borrow (fun _ h => TwoZoneReach.root (Or.inl h))
          (fun y hy => TwoZoneReach.root (Or.inr ⟨y, hy, rfl⟩)) hbag3 hbr34
        have hfpS4 := liveFootprint_mono_on hfpS3 hbr34.1
        have htr4 := lctxHeadTrack_mono_on htr3 hfpS3.1
          (TwoZoneReach.root (Or.inr ⟨cur, hCurInRestDc, rfl⟩)) hbr34.1
        have hlive4 : ∀ y ∈ ptrs ++ [cur], LkLiveObjAtH H4 y := fun y hy =>
          hfpS4.2 y (TwoZoneReach.root (Or.inr ⟨y, by
            cases hbv : hasVst
            · rw [hrF hbv]; exact hy
            · rw [hrT hbv]; exact List.mem_cons_of_mem _ hy, rfl⟩))
        refine hDecVst ptrs
          (fun hf => by rw [← hrF hf]; exact hbag4)
          (fun ht => by rw [← hrT ht]; exact hbag4)
          hlive4 hmP1 fun H5 mP2 hle45 hbag5 hmP2 =>
          hClean H5 cur d' s' c' ptrs Fr' ΔC _ mP2 hof' hs' hpush
            (lctxHeadTrack_mono_on htr4 (heapClosed_reach H4 _)
              (TwoZoneReach.root (Or.inr ⟨cur, List.mem_append_right _ List.mem_cons_self, rfl⟩))
              hle45)
            hbag5
            (fun p hp => liveObj_of_reach_mem (liveFootprint_mono_on hfp0 hbag4.1)
              (hl.inv_noDangling hmP1) hlive4 hle45 (List.mem_append_left _ hp))
            hmP2 fun hc => by cases hc)
      fun d' s' c' Fr' mP hof' hs' hmP => ?_
    rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
    have hlive2' : ∀ y ∈ (ptrs ++ [dcRaw]) ++ [cur], LkLiveObjAtH H2 y := fun y hy => by
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with (h1 | hyEq) | hyEq
      · exact hlivePtrs2 y (List.mem_append_left _ h1)
      · rw [hyEq]; exact liveExprIn_liveObjAtH hdenDc
      · rw [hyEq]; exact hlivePtrs2 cur (List.mem_append_right _ List.mem_cons_self)
    have hperm1 : (dcRaw :: (ptrs ++ [cur])).Perm ((ptrs ++ [dcRaw]) ++ [cur]) := by
      simpa [List.append_assoc] using
        (List.perm_middle (l₁ := ptrs) (a := dcRaw) (l₂ := [cur])).symm
    refine hDecVst (ptrs ++ [dcRaw])
      (fun hf => freshOwnedBagH_perm hperm1 (by rw [← hrF hf]; exact hbagDc))
      (fun ht => freshOwnedBagH_perm ((List.Perm.swap _ _ _).trans (.cons vst hperm1))
        (by rw [← hrT ht]; exact hbagDc))
      hlive2' hmP fun H3 mP1 hle23 hbag3 hmP1 => ?_
    have htr3 := lctxHeadTrack_mono_on htr2 (heapClosed_reach H2 _)
      (TwoZoneReach.root (Or.inr ⟨cur, List.mem_append_right _ List.mem_cons_self, rfl⟩)) hle23
    have hle12Sc := LkHeapLeOn.anti hScS1v hbr12.1
    have htb2 := liveExprIn_mono_on hle12Sc hfpSc1.1 (hS0subC tb hStb) htbE
    have hsb2 := liveExprIn_mono_on hle12Sc hfpSc1.1 (hS0subC sb hSsb) hsbE
    have htb3 := liveExprIn_of_reach_S hle23 hStb htb2
    have hsb3 := liveExprIn_of_reach_S hle23 hSsb hsb2
    have hdenS2 := ptrs_den_mono_on (LkHeapLeOn.trans hle1 hle12Sc) hfpSc.1 hPtrsSc hlen hdenS
    have hdenS3 : ∀ (i : Nat) (hi : i < ptrs.length),
        LiveExprIn H3 ptrs[i] (substEs[i]'(by rw [← hlen]; exact hi)) := fun i hi =>
      liveExprIn_of_reach_mem hle23
        (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem hi))) (hdenS2 i hi)
    have hdenDc3 := liveExprIn_of_reach_mem hle23
      (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)) hdenDc
    let pref' := substEs ++ [dcE]
    have hSubEq : pref' ++ ([] : List LkName).map LkExpr.fvar = substEs ++ [dcE] := by simp [pref']
    obtain ⟨hlen', hdenS'⟩ := den_snoc_H hlen hSubEq hdenS3 hdenDc3
    have hlcS' : ∀ x ∈ pref' ++ ([] : List LkName).map LkExpr.fvar, lkExprLC x := fun x hx => by
      rw [hSubEq] at hx; rcases List.mem_append.mp hx with h1' | h2'
      · exact hlcS x h1'
      · simp only [List.mem_singleton] at h2'; subst h2'; exact hlcDc
    have htb1 : tbE.instantiatePure 1 substEs true = tbE :=
      lkExpr_instPure_of_lc (by dsimp [lkExprLC] at hlcTb; omega)
    have hsb1 : sbE.instantiatePure 1 substEs true = sbE :=
      lkExpr_instPure_of_lc (by dsimp [lkExprLC] at hlcSb; omega)
    rw [htb1] at htrBt; rw [hsb1] at htrBs
    obtain ⟨bt0, Bt0, htrBt0, hbt0T, hbtEq⟩ := hm.strengthen_lc hlcTb htrBt hbtT
    obtain ⟨bs0, Bs0, htrBs0, hbs0T, hbsEq⟩ := hm.strengthen_lc hlcSb htrBs hbsT
    exact hNext H3 cur d' s' c' tb sb (ptrs ++ [dcRaw]) pref' [] Fr' ΔC tbE sbE bt0 bs0 Bt0 mP1
      hszTb hof' (by simp [hs']) hpush htr3 hbag3 hmP1 hStb hSsb htb3 hsb3 hlen' hdenS' hlcS'
      (by dsimp [lkExprLC] at hlcTb; omega) (by dsimp [lkExprLC] at hlcSb; omega)
      (by rw [lkExpr_instPure_of_lc (by dsimp [lkExprLC] at hlcTb; omega)]; exact htrBt0)
      (by rw [lkExpr_instPure_of_lc (by dsimp [lkExprLC] at hlcSb; omega)]; exact htrBs0)
      hbt0T ⟨Bs0, hbs0T⟩ fun hbody0 => by
        have hw := IsDefEqCastB.liftN hm.metaCast.closed hm.curIdx_lt
          (CtxLift.zero (Δ := [At]) rfl) hbody0
        have hwCast := hm.metaCast.defeq_cast (Δ := ΔC.pushLam none At) hw
          (IsDefEqCastB.refl_r hbtEq)
        have h1' : IsDefEqCastB InBound bud env oc lps.length v (At :: ΔC.toVCtx)
            bt (bs0.liftN 1 0) Bt := .trans hbtEq hwCast
        have hbsAt := IsDefEqCastB.ctx_conv (pre := []) hBuAt (.symm hdomEq) hbsEq
        have h2' := hm.metaCast.defeq_cast (Δ := ΔC.pushLam none At) (.symm hbsAt)
          (IsDefEqCastB.refl_r h1')
        exact kBack (hComb hdomEq (.trans h1' h2'))
  by_cases hbv : hasVst = true
  · exact hdoDcPush (vst :: (ptrs ++ [cur])) (fun hf => absurd (hf.symm.trans hbv) (by decide))
      (fun _ => rfl)
      (freshOwnedBagH_push_fresh hS0S1v (fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact TwoZoneReach.root (Or.inr ⟨hbv, rfl⟩)
        · exact hScS1v y (hOwnSc y hy')) (hvstT hbv).1 hfrDc)
      (fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hfpS2v.2 y (TwoZoneReach.root (Or.inr ⟨hbv, rfl⟩))
        · exact hlivePtrs2 y hy')
  · have hbf : hasVst = false := Bool.eq_false_iff.mpr hbv
    exact hdoDcPush (ptrs ++ [cur]) (fun _ => rfl) (fun ht => absurd ht hbv)
      (freshOwnedBagH_push_fresh hS0S1v (fun y hy => hScS1v y (hOwnSc y hy))
        (hvstF hbf).2 hfrDc) hlivePtrs2

private theorem bindStep_castB {Frame InBound bud env oc lkenv v tc rt st pool envP invH fops
    Γext Γc}
    (hm : TcDefEqStructCastBMeta InBound bud env oc lkenv v)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (hext : ExtSub Γext Γc)
    {H0 : LkHeapMap} {S0' : BitVec 64 → Prop} {Fr : Frame} {k : Nat} {Δ : VLCtx}
    {lps : List LkName} {sh sn : BitVec 64} {t' s' A : VExpr} {Q : Post tExpB}
    (hfp0 : LiveFootprint H0 S0')
    (hClean : ∀ Hc curC data sz cap (ptrs : List (BitVec 64)) FrC ΔC (res : Tup Val tExpB) m',
      objVecFrameF fops Fr data cap ptrs FrC → sz.toNat = ptrs.length →
      (∃ lf ld, VLCtxPushFVars Δ lf ld ΔC) →
      LctxHeadTrack invH tc Hc ΔC lps curC →
      FreshOwnedBagH H0 Hc S0' (ptrs ++ [curC]) → (∀ p ∈ ptrs, LkLiveObjAtH Hc p) →
      invH Hc FrC ΔC lps k m' →
      (res.1 = true → res.2.1 = true →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      leanTcBindClean Γc rt tc sh sn data sz Q res m')
    (hDefEq : TcCalleeDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k lps v)
    {Hc : LkHeapMap} {cur data sz cap tC sC : BitVec 64} {ptrs : List (BitVec 64)}
    {pref : List LkExpr} {fids : List LkName} {FrC : Frame} {ΔC : VLCtx}
    {tCE sCE : LkExpr} {tC' sC' TC : VExpr} {mB : Mem 64}
    {kNext : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hof : objVecFrameF fops Fr data cap ptrs FrC) (hsz : sz.toNat = ptrs.length)
    (hpush : ∃ lf ld, VLCtxPushFVars Δ lf ld ΔC)
    (htrCur : LctxHeadTrack invH tc Hc ΔC lps cur)
    (hbag : FreshOwnedBagH H0 Hc S0' (ptrs ++ [cur]))
    (hmB : invH Hc FrC ΔC lps k mB) (hStC : S0' tC) (hSsC : S0' sC)
    (hdtC : LiveExprIn Hc tC tCE) (hdsC : LiveExprIn Hc sC sCE)
    (hlen : ptrs.length = (pref ++ fids.map LkExpr.fvar).length)
    (hdenS : ∀ (i : Nat) (hi : i < ptrs.length),
      LiveExprIn Hc ptrs[i] ((pref ++ fids.map LkExpr.fvar)[i]'(by omega)))
    (hlcS : ∀ x ∈ pref ++ fids.map LkExpr.fvar, lkExprLC x)
    (hbvT : tCE.structLooseBVarRange ≤ fids.length)
    (hbvS : sCE.structLooseBVarRange ≤ fids.length)
    (hKindC : ((∃ tnm td tb tbi, tCE = .lam tnm td tb tbi) ∧
        (∃ snm sd sb sbi, sCE = .lam snm sd sb sbi)) ∨
      ((∃ tnm td tb tbi, tCE = .forallE tnm td tb tbi) ∧
        (∃ snm sd sb sbi, sCE = .forallE snm sd sb sbi)))
    (htrTC : TrExprS env lkenv lps ΔC
      (tCE.instantiatePure 0 (pref ++ fids.map LkExpr.fvar) true) tC')
    (htrSC : TrExprS env lkenv lps ΔC
      (sCE.instantiatePure 0 (pref ++ fids.map LkExpr.fvar) true) sC')
    (hTTC : HasTypeCastB InBound bud env oc lps.length v ΔC.toVCtx tC' TC)
    (hSTC : ∃ Ts, HasTypeCastB InBound bud env oc lps.length v ΔC.toVCtx sC' Ts)
    (kBack : IsDefEqCastB InBound bud env oc lps.length v ΔC.toVCtx tC' sC' TC →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A)
    (hNext : ∀ (Hn : LkHeapMap) (curN d' sz' c' tb sb : BitVec 64) (ptrs' : List (BitVec 64))
      (pref' : List LkExpr) (fids' : List LkName) (Fr' : Frame) (Δ' : VLCtx)
      (tbE sbE : LkExpr) (tb' sb' TB' : VExpr) (m' : Mem 64),
      let sub' := pref' ++ fids'.map LkExpr.fvar
      lkExprSize tbE < lkExprSize tCE →
      objVecFrameF fops Fr d' c' ptrs' Fr' → sz'.toNat = ptrs'.length →
      (∃ lf ld, VLCtxPushFVars Δ lf ld Δ') →
      LctxHeadTrack invH tc Hn Δ' lps curN → FreshOwnedBagH H0 Hn S0' (ptrs' ++ [curN]) →
      invH Hn Fr' Δ' lps k m' → S0' tb → S0' sb →
      LiveExprIn Hn tb tbE → LiveExprIn Hn sb sbE → ∀ (hl' : ptrs'.length = sub'.length),
      (∀ (i : Nat) (hi : i < ptrs'.length), LiveExprIn Hn ptrs'[i] (sub'[i]'(by omega))) →
      (∀ x ∈ sub', lkExprLC x) →
      tbE.structLooseBVarRange ≤ fids'.length → sbE.structLooseBVarRange ≤ fids'.length →
      TrExprS env lkenv lps Δ' (tbE.instantiatePure 0 sub' true) tb' →
      TrExprS env lkenv lps Δ' (sbE.instantiatePure 0 sub' true) sb' →
      HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx tb' TB' →
      (∃ Ts, HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx sb' Ts) →
      (IsDefEqCastB InBound bud env oc lps.length v Δ'.toVCtx tb' sb' TB' →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      kNext d' sz' c' tb sb m') :
    leanTcBindBody Γc rt tc st sh sn data sz cap tC sC kNext Q mB := by
  let substEs := pref ++ fids.map LkExpr.fvar
  obtain ⟨TsC, hSC⟩ := hSTC
  have hDecomp : ∃ (tnm snm : LkName) (tdE tbE sdE sbE : LkExpr) (tbi sbi : LkBinderInfo)
      (At As bt bs Bt Bs : VExpr) (uAt uAs : VLevel),
      ((tCE = .lam tnm tdE tbE tbi ∧ sCE = .lam snm sdE sbE sbi) ∨
       (tCE = .forallE tnm tdE tbE tbi ∧ sCE = .forallE snm sdE sbE sbi)) ∧
      TrExprS env lkenv lps ΔC (tdE.instantiatePure 0 substEs true) At ∧
      TrExprS env lkenv lps (ΔC.pushLam none At) (tbE.instantiatePure 1 substEs true) bt ∧
      TrExprS env lkenv lps ΔC (sdE.instantiatePure 0 substEs true) As ∧
      TrExprS env lkenv lps (ΔC.pushLam none As) (sbE.instantiatePure 1 substEs true) bs ∧
      InBound (uAt.eval v) ∧ InBound (uAs.eval v) ∧
      HasTypeCastB InBound bud env oc lps.length v ΔC.toVCtx At (.sort uAt) ∧
      HasTypeCastB InBound bud env oc lps.length v (At :: ΔC.toVCtx) bt Bt ∧
      HasTypeCastB InBound bud env oc lps.length v ΔC.toVCtx As (.sort uAs) ∧
      HasTypeCastB InBound bud env oc lps.length v (As :: ΔC.toVCtx) bs Bs ∧
      (IsDefEqCastB InBound bud env oc lps.length v ΔC.toVCtx At As (.sort uAt) →
       IsDefEqCastB InBound bud env oc lps.length v (At :: ΔC.toVCtx) bt bs Bt →
       IsDefEqCastB InBound bud env oc lps.length v ΔC.toVCtx tC' sC' TC) := by
    rcases hKindC with ⟨⟨tnm, tdE, tbE, tbi, rfl⟩, ⟨snm, sdE, sbE, sbi, rfl⟩⟩ |
      ⟨⟨tnm, tdE, tbE, tbi, rfl⟩, ⟨snm, sdE, sbE, sbi, rfl⟩⟩
    · rw [lkExpr_instRev_lam_c] at htrTC htrSC
      cases htrTC with | @lam _ _ _ _ _ At bt htrAt htrBt =>
      cases htrSC with | @lam _ _ _ _ _ As bs htrAs htrBs =>
      obtain ⟨uAt, Bt, hBuAt, hAtT, hbtT⟩ := hm.lam_inv hTTC
      obtain ⟨uAs, Bs, hBuAs, hAsT, hbsT⟩ := hm.lam_inv hSC
      exact ⟨tnm, snm, tdE, tbE, sdE, sbE, tbi, sbi, At, As, bt, bs, Bt, Bs, uAt, uAs,
        Or.inl ⟨rfl, rfl⟩, htrAt, htrBt, htrAs, htrBs, hBuAt, hBuAs, hAtT, hbtT, hAsT, hbsT,
        fun hdom hb => hm.metaCast.defeq_cast (.lamDF hBuAt hdom hb) hTTC⟩
    · rw [lkExpr_instRev_forallE_c] at htrTC htrSC
      cases htrTC with | @forallE _ _ _ _ _ At bt htrAt htrBt =>
      cases htrSC with | @forallE _ _ _ _ _ As bs htrAs htrBs =>
      obtain ⟨uAt, hBuAt, hAtT⟩ := hm.metaCast.pi_inv hTTC
      obtain ⟨vAt, hBvAt, hbtT⟩ := hm.metaCast.pi_inv_cod hTTC
      obtain ⟨uAs, hBuAs, hAsT⟩ := hm.metaCast.pi_inv hSC
      obtain ⟨vAs, _, hbsT⟩ := hm.metaCast.pi_inv_cod hSC
      exact ⟨tnm, snm, tdE, tbE, sdE, sbE, tbi, sbi, At, As, bt, bs, .sort vAt, .sort vAs,
        uAt, uAs, Or.inr ⟨rfl, rfl⟩, htrAt, htrBt, htrAs, htrBs, hBuAt, hBuAs, hAtT, hbtT,
        hAsT, hbsT, fun hdom hb => hm.metaCast.defeq_cast (.forallEDF hBuAt hBvAt hdom hb) hTTC⟩
  obtain ⟨tnm, snm, tdE, tbE, sdE, sbE, tbi, sbi, At, As, bt, bs, Bt, Bs, uAt, uAs,
    hK, htrAt, htrBt, htrAs, htrBs, hBuAt, hBuAs, hAtT, hbtT, hAsT, hbsT, hComb⟩ := hDecomp
  have hbvTd : tdE.structLooseBVarRange ≤ fids.length := by
    rcases hK with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      (dsimp only [LkExpr.structLooseBVarRange] at hbvT
       have : max tdE.structLooseBVarRange (tbE.structLooseBVarRange - 1) ≤ fids.length := hbvT
       omega)
  have hbvTb : tbE.structLooseBVarRange ≤ fids.length + 1 := by
    rcases hK with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      (dsimp only [LkExpr.structLooseBVarRange] at hbvT
       have : max tdE.structLooseBVarRange (tbE.structLooseBVarRange - 1) ≤ fids.length := hbvT
       omega)
  have hbvSd : sdE.structLooseBVarRange ≤ fids.length := by
    rcases hK with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      (dsimp only [LkExpr.structLooseBVarRange] at hbvS
       have : max sdE.structLooseBVarRange (sbE.structLooseBVarRange - 1) ≤ fids.length := hbvS
       omega)
  have hbvSb : sbE.structLooseBVarRange ≤ fids.length + 1 := by
    rcases hK with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      (dsimp only [LkExpr.structLooseBVarRange] at hbvS
       have : max sdE.structLooseBVarRange (sbE.structLooseBVarRange - 1) ≤ fids.length := hbvS
       omega)
  have hszTb : lkExprSize tbE < lkExprSize tCE := by
    rcases hK with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (dsimp only [lkExprSize]; omega)
  have hlenS : fids.length ≤ substEs.length := by
    simp only [substEs, List.length_append, List.length_map]; omega
  have hlcTdI : lkExprLC (tdE.instantiatePure 0 substEs true) := lkExpr_instRev_lc hlcS (by omega)
  have hlcSdI : lkExprLC (sdE.instantiatePure 0 substEs true) := lkExpr_instRev_lc hlcS (by omega)
  have hvt1 : CtorGetValid tCE 1#32 := by
    rcases hK with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact Or.inr (Or.inl rfl)
  have hvs1 : CtorGetValid sCE 1#32 := by
    rcases hK with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Or.inr (Or.inl rfl)
  have hvt2 : CtorGetValid tCE 2#32 := by
    rcases hK with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact Or.inr (Or.inr rfl)
  have hvs2 : CtorGetValid sCE 2#32 := by
    rcases hK with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Or.inr (Or.inr rfl)
  have hvs0 : CtorGetValid sCE 0#32 := by
    rcases hK with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Or.inl rfl
  have hbiS : IsBinderExpr sCE := by rcases hK with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial
  have hfpC := liveFootprint_mono_on hfp0 hbag.1
  let Sc := HeapReach Hc (fun p => S0' p ∨ p = cur ∨ ∃ x ∈ ptrs, p = x)
  have hfpSc : LiveFootprint Hc Sc :=
    liveFootprint_reach (hl.inv_noDangling hmB) fun p hp =>
      hp.elim (hfpC.2 p) fun h =>
        h.elim (· ▸ lctxHeadTrack_live htrCur) fun ⟨x, hx, hpx⟩ =>
          hpx ▸ ptrs_live_of_den hlen hdenS x hx
  have hS0subC : ∀ p, S0' p → Sc p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hScCur : Sc cur := TwoZoneReach.root (Or.inr (Or.inl rfl))
  have hPtrsSc : ∀ x ∈ ptrs, Sc x := fun x hx => TwoZoneReach.root (Or.inr (Or.inr ⟨x, hx, rfl⟩))
  dsimp only [leanTcBindBody]
  ecallC hext hl.ctorGet_ok Hc FrC ΔC lps k tC tCE 1#32 mB _ hmB hdtC hvt1
    fun td m2 hm2 hclTd _ _ _ htdL _ _ htdP _ _ _ => ?_
  have htdE : LiveExprIn Hc td tdE := by
    rcases hK with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact htdL rfl _ _ _ _ rfl
    · exact htdP rfl _ _ _ _ rfl
  have hStd : S0' td := hclTd S0' hfpC.1 hStC
  ecallC hext hl.ctorGet_ok Hc FrC ΔC lps k sC sCE 1#32 m2 _ hm2 hdsC hvs1
    fun sd m3 hm3 hclSd _ _ _ hsdL _ _ hsdP _ _ _ => ?_
  have hsdE : LiveExprIn Hc sd sdE := by
    rcases hK with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hsdL rfl _ _ _ _ rfl
    · exact hsdP rfl _ _ _ _ rfl
  have hSsd : S0' sd := hclSd S0' hfpC.1 hSsC
  let mkFresh (tb sb vstF : BitVec 64) (m4' : Mem 64) : Prop :=
    cGet Γc sC 0#32 (fun sNm =>
    cCall1 Γc "lk_expr_binder_info" t1 i32 (sC, ()) (fun sBi =>
    cCall1 Γc "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] i64
      (rt, tc + 8#64, st + 24#64, sNm, vstF, sBi, ()) (fun fvRaw =>
        mAdoptExpr Γc tc fvRaw
          (fun ec => cDec Γc rt vstF (leanTcBindClean Γc rt tc sh sn data sz Q
            (false, false, ec, ())))
          (fun fv =>
            mObjVecPushExpr Γc rt data sz cap fv (fun d' s' c' okP m5' =>
              if okP = 0#32 then
                mTcFailOom Γc tc (fun ec =>
                  cDec Γc rt vstF (leanTcBindClean Γc rt tc sh sn d' s' Q
                    (false, false, ec, ()))) m5'
              else cDec Γc rt vstF (kNext d' s' c' tb sb) m5'))))) m4'
  let doLoose (vst : BitVec 64) (hasVst : Bool) (tb sb : BitVec 64) (m3' : Mem 64) : Prop :=
    if hasVst = true then mkFresh tb sb vst m3'
    else cCall1 Γc "lk_expr_instantiate_rev" t4 i64 (rt, sd, sz, data, ()) (fun rawV =>
      mAdoptExpr Γc tc rawV
        (fun ec => cDec Γc rt vst (leanTcBindClean Γc rt tc sh sn data sz Q (false, false, ec, ())))
        (fun vNew => cDec Γc rt vst (mkFresh tb sb vNew))) m3'
  let afterDom (vst : BitVec 64) (hasVst : Bool) (m4 : Mem 64) : Prop :=
    cGet Γc tC 2#32 (fun tb => cGet Γc sC 2#32 (fun sb =>
    cCall1 Γc "lk_expr_has_loose_bvars" t1 i32 (tb, ()) (fun htb m3' =>
      if htb ≠ 0#32 then doLoose vst hasVst tb sb m3'
      else cCall1 Γc "lk_expr_has_loose_bvars" t1 i32 (sb, ()) (fun hsb m4' =>
        if hsb ≠ 0#32 then doLoose vst hasVst tb sb m4'
        else cCall1 Γc "lk_tc_mk_dont_care" t1 i64 (rt, ()) (fun dcRaw =>
          mAdoptExpr Γc tc dcRaw
            (fun ec => cDec Γc rt vst (leanTcBindClean Γc rt tc sh sn data sz Q
              (false, false, ec, ())))
            (fun dc =>
              mObjVecPushExpr Γc rt data sz cap dc (fun d' s' c' okP m5' =>
                if okP = 0#32 then
                  mTcFailOom Γc tc (fun ec =>
                    cDec Γc rt vst (leanTcBindClean Γc rt tc sh sn d' s' Q
                      (false, false, ec, ()))) m5'
                else cDec Γc rt vst (kNext d' s' c' tb sb) m5'))) m4') m3'))) m4
  have hOwnSc : ∀ x ∈ ptrs ++ [cur], Sc x := fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · exact hPtrsSc x h1
    · rw [List.mem_singleton.mp h2]; exact hScCur
  have hAfterDom : ∀ H1 vst hasVst m4,
      LkHeapLeOn Sc Hc H1 →
      (hasVst = false → vst = 1#64 ∧ FreshOwnedBagH H0 H1 S0' (ptrs ++ [cur])) →
      (hasVst = true → FreshOwnedBagH H0 H1 S0' (vst :: (ptrs ++ [cur])) ∧
        LiveExprIn H1 vst (sdE.instantiatePure 0 substEs true)) →
      invH H1 FrC ΔC lps k m4 →
      IsDefEqCastB InBound bud env oc lps.length v ΔC.toVCtx At As (.sort uAt) →
      afterDom vst hasVst m4 := by
    intro H1 vst hasVst m4 hle1 hvstF hvstT hm4 hdomEq
    have hfpSc1 := liveFootprint_mono_on hfpSc hle1
    have htrCur1 := lctxHeadTrack_mono_on htrCur hfpSc.1 hScCur hle1
    have hfp01 :=
      liveFootprint_mono_on hfp0 (LkHeapLeOn.trans hbag.1 (LkHeapLeOn.anti hS0subC hle1))
    have hdt1 := liveExprIn_mono_on hle1 hfpSc.1 (hS0subC tC hStC) hdtC
    have hds1 := liveExprIn_mono_on hle1 hfpSc.1 (hS0subC sC hSsC) hdsC
    have hsd1 := liveExprIn_mono_on hle1 hfpSc.1 (hS0subC sd hSsd) hsdE
    have hdenS1 := ptrs_den_mono_on hle1 hfpSc.1 hPtrsSc hlen hdenS
    dsimp only [afterDom]
    ecallC hext hl.ctorGet_ok H1 FrC ΔC lps k tC tCE 2#32 m4 _ hm4 hdt1 hvt2
      fun tb m5 hm5 hclTb _ _ _ _ htbL _ _ htbP _ _ => ?_
    have htbE : LiveExprIn H1 tb tbE := by
      rcases hK with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact htbL rfl _ _ _ _ rfl
      · exact htbP rfl _ _ _ _ rfl
    have hStb : S0' tb := hclTb S0' hfp01.1 hStC
    ecallC hext hl.ctorGet_ok H1 FrC ΔC lps k sC sCE 2#32 m5 _ hm5 hds1 hvs2
      fun sb m6 hm6 hclSb _ _ _ _ hsbL _ _ hsbP _ _ => ?_
    have hsbE : LiveExprIn H1 sb sbE := by
      rcases hK with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hsbL rfl _ _ _ _ rfl
      · exact hsbP rfl _ _ _ _ rfl
    have hSsb : S0' sb := hclSb S0' hfp01.1 hSsC
    have hDoLoose : ∀ mL, invH H1 FrC ΔC lps k mL → doLoose vst hasVst tb sb mL := by
      intro mL hmL; dsimp only [doLoose]
      cases hasVst
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have ⟨hv1, hbag1⟩ := hvstF rfl
        ecallC hext hl.instRev_objVec_ok H1 Sc Fr FrC ΔC lps k sd sdE sz data cap ptrs substEs
          mL _ hof hmL hfpSc1 hsd1 hsz hlen hdenS1 fun rawV H2 mL1 hbr12 hmL1 hv => ?_
        have hfpSc2 := liveFootprint_mono_on hfpSc1 hbr12.1
        refine fAdoptExprCastB hext hl hmL1 hfpSc2
          (fun ec H3 mL2 hbr23 hmL2 => by
            have hbr13 := borrowStepH_trans hbr12 hbr23
            have hbag3 := freshOwnedBagH_comp_borrow hS0subC hOwnSc hbag1 hbr13
            have hfpSc3 := liveFootprint_mono_on hfpSc1 hbr13.1
            have htrCur3 := lctxHeadTrack_mono_on htrCur1 hfpSc1.1 hScCur hbr13.1
            rw [hv1]
            ecallC hext hl.dec_scalar_ok H3 FrC ΔC lps k mL2 _ hmL2 fun _ mL3 hmL3 =>
              hClean H3 cur data sz cap ptrs FrC ΔC _ mL3 hof hsz hpush htrCur3 hbag3
                (fun p hp => hfpSc3.2 p (hPtrsSc p hp)) hmL3 fun hc => by cases hc)
          fun hv0 => ?_
        obtain ⟨hfrRawV, hdenRawV⟩ := hv hv0
        have hbag2 := freshOwnedBagH_push_fresh hS0subC hOwnSc hbag1 hfrRawV
        have htrCur2 := lctxHeadTrack_mono_on htrCur1 hfpSc1.1 hScCur hbr12.1
        rw [hv1]
        ecallC hext hl.dec_scalar_ok H2 FrC ΔC lps k mL1 _ hmL1 fun _ mL2 hmL2 =>
          bindStep_mkFresh_castB hm hl hext hfp0 hfpSc hS0subC hPtrsSc hOwnSc hle1 hbr12.1
            hof hsz hpush htrCur2 hbag2 hmL2 hSsC hdsC hStb hSsb htbE hsbE hdenRawV hlen hdenS hlcS
            hK hbvTb hbvSb hszTb hlcSdI htrAs htrBt htrBs hBuAt hBuAs hbtT hAsT hbsT hdomEq hComb
            kBack hClean hNext
      · simp only [↓reduceIte]
        exact bindStep_mkFresh_castB hm hl hext hfp0 hfpSc hS0subC hPtrsSc hOwnSc hle1
          (LkHeapLeOn.refl _ _) hof hsz hpush htrCur1 (hvstT rfl).1 hmL hSsC hdsC hStb hSsb htbE
          hsbE
          (hvstT rfl).2 hlen hdenS hlcS hK hbvTb hbvSb hszTb hlcSdI htrAs htrBt htrBs hBuAt hBuAs
          hbtT hAsT hbsT hdomEq hComb kBack hClean hNext
    ecallC hext hl.hasLooseBvars_ok H1 FrC ΔC lps k tb tbE m6 _ hm6 htbE
      fun htb m7 hm7 htbLc => ?_; dsimp only
    by_cases h1 : htb ≠ 0#32
    · rw [ite_eq_left h1]; exact hDoLoose m7 hm7
    rw [ite_eq_right h1]
    ecallC hext hl.hasLooseBvars_ok H1 FrC ΔC lps k sb sbE m7 _ hm7 hsbE
      fun hsb m8 hm8 hsbLc => ?_; dsimp only
    by_cases h2 : hsb ≠ 0#32
    · rw [ite_eq_left h2]; exact hDoLoose m8 hm8
    rw [ite_eq_right h2]
    exact bindStep_dontCare_castB hm hl hext hfp0 hfpSc hS0subC hPtrsSc hOwnSc hbag hle1 hvstF
      hvstT hof hsz hpush htrCur1 hm8 hStb hSsb htbE hsbE (htbLc (Decidable.of_not_not h1))
      (hsbLc (Decidable.of_not_not h2)) hlen hdenS hlcS hszTb htrBt htrBs hBuAt hbtT hbsT hdomEq
      hComb kBack hClean hNext
  have hSameD : tdE.eqv sdE = true →
      IsDefEqCastB InBound bud env oc lps.length v ΔC.toVCtx At As (.sort uAt) :=
    fun heqvD => hm.tr_defeq_same (trExprS_of_eqv (lkExpr_eqv_instPure heqvD) htrAt) htrAs hAtT
  dsimp only [mTcExprEqv]
  by_cases hptr : td = sd
  · rw [ite_eq_left hptr]; simp only [↓reduceIte]
    have heqD : tdE = sdE := liveExprIn_func (hl.inv_wf hm3) htdE (hptr ▸ hsdE)
    exact hAfterDom Hc 1#64 false m3 (LkHeapLeOn.refl _ _) (fun _ => ⟨rfl, hbag⟩)
      (fun hc => by cases hc) hm3 (hSameD (heqD ▸ lkExpr_eqWith_refl false sdE))
  · rw [ite_eq_right hptr]
    obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hl.inv_ptrs Hc FrC ΔC lps k m3 hm3
    refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
    ecallC hext hl.exprEqv_ok Hc Sc FrC ΔC lps k td sd tdE sdE m3 _ hm3 hfpSc htdE hsdE
      fun eqv H1 m4 hbr1 hm4 heqv => ?_; dsimp only
    have hfpSc1 := liveFootprint_mono_on hfpSc hbr1.1
    have hbag1 := freshOwnedBagH_comp_borrow hS0subC hOwnSc hbag hbr1
    have htrCur1 := lctxHeadTrack_mono_on htrCur hfpSc.1 hScCur hbr1.1
    by_cases heqv2 : eqv = 2#32
    · rw [ite_eq_left heqv2]
      refine fFailCastB hext hl hm4 hfpSc1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun ec H2 m5 hbr12 hm5 => ?_
      have hbag2 := freshOwnedBagH_comp_borrow hS0subC hOwnSc hbag1 hbr12
      have hfpSc2 := liveFootprint_mono_on hfpSc1 hbr12.1
      have htrCur2 := lctxHeadTrack_mono_on htrCur1 hfpSc1.1 hScCur hbr12.1
      ecallC hext hl.dec_scalar_ok H2 FrC ΔC lps k m5 _ hm5 fun _ m6 hm6 =>
        hClean H2 cur data sz cap ptrs FrC ΔC _ m6 hof hsz hpush htrCur2 hbag2
          (fun p hp => hfpSc2.2 p (hPtrsSc p hp)) hm6 fun hc => by cases hc
    · rw [ite_eq_right heqv2]
      by_cases heqv0 : eqv ≠ 0#32
      · rw [decide_eq_true heqv0]; simp only [↓reduceIte]
        exact hAfterDom H1 1#64 false m4 hbr1.1 (fun _ => ⟨rfl, hbag1⟩) (fun hc => by cases hc)
          hm4 (hSameD (heqv heqv2 heqv0))
      · rw [decide_eq_false heqv0]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hsd1 := liveExprIn_mono_on hbr1.1 hfpSc.1 (hS0subC sd hSsd) hsdE
        have htd1 := liveExprIn_mono_on hbr1.1 hfpSc.1 (hS0subC td hStd) htdE
        have hdenS1 := ptrs_den_mono_on hbr1.1 hfpSc.1 hPtrsSc hlen hdenS
        ecallC hext hl.instRev_objVec_ok H1 Sc Fr FrC ΔC lps k sd sdE sz data cap ptrs substEs
          m4 _ hof hm4 hfpSc1 hsd1 hsz hlen hdenS1 fun rawV H2 m5 hbr12 hm5 hvst => ?_
        have hfpSc2 := liveFootprint_mono_on hfpSc1 hbr12.1
        refine fAdoptExprCastB hext hl hm5 hfpSc2
          (fun ec H3 m6 hbr23 hm6 => by
            have hbr13 := borrowStepH_trans hbr12 hbr23
            have hbag3 := freshOwnedBagH_comp_borrow hS0subC hOwnSc hbag1 hbr13
            have hfpSc3 := liveFootprint_mono_on hfpSc2 hbr23.1
            have htrCur3 := lctxHeadTrack_mono_on htrCur1 hfpSc1.1 hScCur hbr13.1
            ecallC hext hl.dec_scalar_ok H3 FrC ΔC lps k m6 _ hm6 fun _ m7 hm7 =>
              hClean H3 cur data sz cap ptrs FrC ΔC _ m7 hof hsz hpush htrCur3 hbag3
                (fun p hp => hfpSc3.2 p (hPtrsSc p hp)) hm7 fun hc => by cases hc)
          fun hvst0 => ?_
        obtain ⟨hfrV, hdenV⟩ := hvst hvst0
        have hbag2 := freshOwnedBagH_push_fresh hS0subC hOwnSc hbag1 hfrV
        have htrCur2 := lctxHeadTrack_mono_on htrCur1 hfpSc1.1 hScCur hbr12.1
        ecallC hext hl.dec_scalar_ok H2 FrC ΔC lps k m5 _ hm5 fun _ m6 hm6 => ?_
        let S2 := HeapReach H2 (fun p => Sc p ∨ p = rawV)
        have hfpS2 : LiveFootprint H2 S2 :=
          liveFootprint_reach (hl.inv_noDangling hm6) fun p hp =>
            hp.elim (hfpSc2.2 p) (· ▸ liveExprIn_liveObjAtH hdenV)
        have hScS2 : ∀ p, Sc p → S2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
        have hS0S2 : ∀ p, S0' p → S2 p := fun p hp => hScS2 p (hS0subC p hp)
        have hOwnS2 : ∀ x ∈ rawV :: (ptrs ++ [cur]), S2 x := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact TwoZoneReach.root (Or.inr rfl)
          · exact hScS2 x (hOwnSc x hx')
        have htd2 := liveExprIn_mono_on hbr12.1 hfpSc1.1 (hS0subC td hStd) htd1
        have hdenS2 := ptrs_den_mono_on hbr12.1 hfpSc1.1 hPtrsSc hlen hdenS1
        ecallC hext hl.instRev_objVec_ok H2 S2 Fr FrC ΔC lps k td tdE sz data cap ptrs substEs
          m6 _ hof hm6 hfpS2 htd2 hsz hlen hdenS2 fun rawT H3 m7 hbr23 hm7 hvtt => ?_
        have hfpS3 := liveFootprint_mono_on hfpS2 hbr23.1
        refine fAdoptExprCastB hext hl hm7 hfpS3
          (fun ec H4 m8 hbr34 hm8 => by
            have hbr24 := borrowStepH_trans hbr23 hbr34
            have hbag4 := freshOwnedBagH_comp_borrow hS0S2 hOwnS2 hbag2 hbr24
            have hfpS4 := liveFootprint_mono_on hfpS2 hbr24.1
            have hlive4 : ∀ y ∈ ptrs ++ [cur], LkLiveObjAtH H4 y :=
              fun y hy => hfpS4.2 y (hScS2 y (hOwnSc y hy))
            have htrCur4 := lctxHeadTrack_mono_on htrCur2 hfpS2.1 (hScS2 cur hScCur) hbr24.1
            refine fDecBagHeadCastB hext hl hfp0 hbag4 hlive4 hm8 fun H5 m9 hle45 hbag5 hm9 =>
              hClean H5 cur data sz cap ptrs FrC ΔC _ m9 hof hsz hpush
                (lctxHeadTrack_mono_on htrCur4 (heapClosed_reach H4 _)
                  (TwoZoneReach.root (Or.inr ⟨cur,
                    List.mem_append_right _ List.mem_cons_self, rfl⟩))
                  hle45)
                hbag5
                (fun p hp => liveObj_of_reach_mem (liveFootprint_mono_on hfp0 hbag4.1)
                  (hl.inv_noDangling hm8) hlive4 hle45 (List.mem_append_left _ hp))
                hm9 fun hc => by cases hc)
          fun hvtt0 => ?_
        obtain ⟨hfrT, hdenT⟩ := hvtt hvtt0
        have hbag3 := freshOwnedBagH_push_fresh hS0S2 hOwnS2 hbag2 hfrT
        have htrCur3 := lctxHeadTrack_mono_on htrCur2 hfpS2.1 (hScS2 cur hScCur) hbr23.1
        have hdenV3 := liveExprIn_mono_on hbr23.1 hfpS2.1 (TwoZoneReach.root (Or.inr rfl)) hdenV
        let S3 := HeapReach H3 (fun p => S2 p ∨ p = rawT)
        have hfpS3' : LiveFootprint H3 S3 :=
          liveFootprint_reach (hl.inv_noDangling hm7) fun p hp =>
            hp.elim (hfpS3.2 p) (· ▸ liveExprIn_liveObjAtH hdenT)
        have hS2S3 : ∀ p, S2 p → S3 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
        have hS0S3 : ∀ p, S0' p → S3 p := fun p hp => hS2S3 p (hS0S2 p hp)
        have hOwnS3 : ∀ x ∈ rawT :: rawV :: (ptrs ++ [cur]), S3 x := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact TwoZoneReach.root (Or.inr rfl)
          · exact hS2S3 x (hOwnS2 x hx')
        refine cCall_intro (hDefEq hm7 hfpS3' (TwoZoneReach.root (Or.inr rfl))
          (hS2S3 rawV (TwoZoneReach.root (Or.inr rfl))) hdenT hdenV3 hlcTdI hlcSdI
          (hm.cohSub _) (hm.cohSub _) htrAt htrAs (tcDefEqPairCastB_of_typed hAtT hAsT)
          fun ok eq err H4 m8 hbr34 hm8 hdom => ?_)
        have hbag4 := freshOwnedBagH_comp_borrow hS0S3 hOwnS3 hbag3 hbr34
        have hfpS4 := liveFootprint_mono_on hfpS3' hbr34.1
        have htrCur4 := lctxHeadTrack_mono_on htrCur3 hfpS3'.1
          (hS2S3 cur (hScS2 cur hScCur)) hbr34.1
        have hlive4V : ∀ y ∈ rawV :: (ptrs ++ [cur]), LkLiveObjAtH H4 y :=
          fun y hy => hfpS4.2 y (hS2S3 y (hOwnS2 y hy))
        have hdenV4 := liveExprIn_mono_on hbr34.1 hfpS3'.1
          (hS2S3 rawV (TwoZoneReach.root (Or.inr rfl))) hdenV3
        have hcleanTV : ∀ (res : Tup Val tExpB),
            (res.1 = true → res.2.1 = true →
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
            cDec Γc rt rawT (cDec Γc rt rawV (leanTcBindClean Γc rt tc sh sn data sz Q res)) m8 :=
          fun res hres =>
            fDecBagHeadCastB hext hl hfp0 hbag4 hlive4V hm8 fun H5 m9 hle45 hbag5 hm9 =>
              have hlive5 : ∀ y ∈ ptrs ++ [cur], LkLiveObjAtH H5 y := fun y hy =>
                liveObj_of_reach_mem (liveFootprint_mono_on hfp0 hbag4.1)
                  (hl.inv_noDangling hm8) hlive4V hle45 (List.mem_cons_of_mem _ hy)
              have htrCur5 := lctxHeadTrack_mono_on htrCur4 (heapClosed_reach H4 _)
                (TwoZoneReach.root (Or.inr ⟨cur,
                  List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), rfl⟩)) hle45
              fDecBagHeadCastB hext hl hfp0 hbag5 hlive5 hm9 fun H6 m10 hle56 hbag6 hm10 =>
                hClean H6 cur data sz cap ptrs FrC ΔC res m10 hof hsz hpush
                  (lctxHeadTrack_mono_on htrCur5 (heapClosed_reach H5 _)
                    (TwoZoneReach.root (Or.inr ⟨cur,
                      List.mem_append_right _ List.mem_cons_self, rfl⟩)) hle56)
                  hbag6
                  (fun p hp => liveObj_of_reach_mem (liveFootprint_mono_on hfp0 hbag5.1)
                    (hl.inv_noDangling hm9) hlive5 hle56 (List.mem_append_left _ hp))
                  hm10 hres
        dsimp only; cases ok
        · simp only [↓reduceIte]; exact hcleanTV (false, false, err, ()) fun hc => by cases hc
        simp only [Bool.true_eq_false, ↓reduceIte]; cases eq
        · simp only [↓reduceIte]; exact hcleanTV (true, false, 0#32, ()) fun _ hc => by cases hc
        simp only [Bool.true_eq_false, ↓reduceIte]
        refine fDecBagHeadCastB hext hl hfp0 hbag4 hlive4V hm8 fun H5 m9 hle45 hbag5 hm9 => ?_
        have hleC4 : LkHeapLeOn Sc Hc H4 :=
          LkHeapLeOn.trans hbr1.1 (LkHeapLeOn.trans hbr12.1
            (LkHeapLeOn.trans (LkHeapLeOn.anti hScS2 hbr23.1)
              (LkHeapLeOn.anti (fun p hp => hS2S3 p (hScS2 p hp)) hbr34.1)))
        have hle45Sc : LkHeapLeOn Sc H4 H5 := LkHeapLeOn.anti (fun q hq => by
          have hq4 : HeapReach H4 (fun p => S0' p ∨ p = cur ∨ ∃ x ∈ ptrs, p = x) q := by
            induction hq with
            | root hr => exact TwoZoneReach.root hr
            | step hq1 hch ih =>
              exact TwoZoneReach.step ih (twoZoneEdge_mono_on_c hleC4 hq1 hch)
          exact heapReach_mono_root (fun p hp => hp.elim Or.inl fun h =>
            h.elim (fun hc => Or.inr ⟨cur,
              List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), hc⟩)
              fun ⟨x, hx, hpx⟩ =>
                Or.inr ⟨x, List.mem_cons_of_mem _ (List.mem_append_left _ hx), hpx⟩) hq4) hle45
        have hdenV5 := liveExprIn_of_reach_mem hle45 List.mem_cons_self hdenV4
        exact hAfterDom H5 rawV true m9 (LkHeapLeOn.trans hleC4 hle45Sc)
          (fun hc => by cases hc) (fun _ => ⟨hbag5, hdenV5⟩) hm9 (hdom rfl rfl)

/-- **Field 3 (`isDefEqBinding_castB_realizes`):** verbatim 19-rule `IsDefEqCastB` discharge of
`UnivTcFullCicCic3.TcLowerDefEqInvH.is_def_eq_binding_realizes` (exact `tk = sk`, both `.lam` and
`.forallE`, polymorphic `Frame`, `FreshOwnedBagH`, `LkLctxScopeExtH`)! -/
theorem isDefEqBinding_castB_realizes {Frame InBound bud env oc lkenv v tc rt st pool envP invH
    fops Γext Γc}
    (hm : TcDefEqStructCastBMeta InBound bud env oc lkenv v)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps t s tE sE t' s' A m Q} (hinv : invH H Fr Δ lps k m)
    (hS : LiveFootprint H S) (hSt : S t) (hSs : S s)
    (hdT : LiveExprIn H t tE) (hdS : LiveExprIn H s sE) (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hcohT : TrExprCohSub InBound bud env oc lkenv lps v Δ tE)
    (hcohS : TrExprCohSub InBound bud env oc lkenv lps v Δ sE)
    (hsameKind : ((∃ nm d b bi, tE = .lam nm d b bi) ∧ (∃ nm d b bi, sE = .lam nm d b bi)) ∨
      ((∃ nm d b bi, tE = .forallE nm d b bi) ∧ (∃ nm d b bi, sE = .forallE nm d b bi)))
    (htrT : TrExprS env lkenv lps Δ tE t') (htrS : TrExprS env lkenv lps Δ sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A)
    (hDefEq : TcCalleeDefEqH Frame InBound bud env oc lkenv rt tc invH Γc k lps v)
    (hQ : ∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → eq = true → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      Q (ok, eq, err, ()) m') :
    leanTcIsDefEqBindingSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hntS : ∀ uE, tE ≠ .sort uE := fun uE h => by
    rcases hsameKind with ⟨⟨_, _, _, _, ht⟩, _⟩ | ⟨⟨_, _, _, _, ht⟩, _⟩ <;>
      rw [h] at ht <;> cases ht
  have hnsS : ∀ uE, sE ≠ .sort uE := fun uE h => by
    rcases hsameKind with ⟨_, ⟨_, _, _, _, hs⟩⟩ | ⟨_, ⟨_, _, _, _, hs⟩⟩ <;>
      rw [h] at hs <;> cases hs
  obtain ⟨Tt, Ts, htT, hsT, hcastA⟩ := pair_both_typed_ne_sort_c hm.toTcCastMeta hpair hntS hnsS
  dsimp only [leanTcIsDefEqBindingSpec]
  obtain ⟨⟨Rst, hst⟩, _⟩ := hl.inv_ptrs H Fr Δ lps k m hinv
  obtain ⟨sh, sn, Rl, hml, hshLive, hrest1, hrest2⟩ := hl.inv_lctx_save H Fr Δ lps k m hinv
  refine ⟨st, Rst, hst, sh, sn, Rl, hml, ?_⟩
  let S0' := HeapReach H (fun p => S p ∨ p = sh)
  have hfp0 : LiveFootprint H S0' :=
    liveFootprint_reach (hl.inv_noDangling hinv) fun p hp => hp.elim (hS.2 p) (· ▸ hshLive)
  have hSS0 : ∀ p, S p → S0' p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hSsh : S0' sh := TwoZoneReach.root (Or.inr rfl)
  ecallC hext hl.inc_ok H S0' Fr Δ lps k sh m _ hinv hfp0 hshLive
    fun H1 m0 hbr01 hfrSh hm0 => ?_
  have hdT1 := liveExprIn_mono_on hbr01.1 hfp0.1 (hSS0 t hSt) hdT
  have hdS1 := liveExprIn_mono_on hbr01.1 hfp0.1 (hSS0 s hSs) hdS
  ecallC hext hl.tag_expr_ok H1 Fr Δ lps k t tE m0 _ hm0 hdT1 fun m1 hm1 => ?_
  let tagK : BitVec 32 := lkExprCtorTag tE
  have hClean : ∀ Hc curC data sz cap (ptrs : List (BitVec 64)) FrC ΔC (res : Tup Val tExpB) m',
      objVecFrameF fops Fr data cap ptrs FrC → sz.toNat = ptrs.length →
      (∃ lf ld, VLCtxPushFVars Δ lf ld ΔC) →
      LctxHeadTrack invH tc Hc ΔC lps curC →
      FreshOwnedBagH H Hc S0' (ptrs ++ [curC]) → (∀ p ∈ ptrs, LkLiveObjAtH Hc p) →
      invH Hc FrC ΔC lps k m' →
      (res.1 = true → res.2.1 = true →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      leanTcBindClean Γc rt tc sh sn data sz Q res m' := by
    intro Hc curC data sz cap ptrs FrC ΔC ⟨ok, eq, err, ⟨⟩⟩ m' hof hsz _ htrCur hbag hlp hm' hres
    dsimp only [leanTcBindClean]
    have hfpC := liveFootprint_mono_on hfp0 hbag.1
    let ScFree := HeapReach Hc (fun p => S0' p ∨ p = curC)
    have hfpFree : LiveFootprint Hc ScFree :=
      liveFootprint_reach (hl.inv_noDangling hm') fun p hp =>
        hp.elim (hfpC.2 p) (· ▸ lctxHeadTrack_live htrCur)
    have hSafePtrs : LkHandlesSafe Hc ScFree ptrs :=
      freshOwnedBagH_to_handlesSafe hfp0 (hl.inv_noDangling hm') (listBagSub_refl [curC])
        (fun y hy => by rw [List.mem_singleton.mp hy]; exact lctxHeadTrack_live htrCur)
        (fun _ => by
          have hR : (fun q => S0' q ∨ q = curC) = (fun q => S0' q ∨ ∃ y ∈ [curC], q = y) :=
            funext fun q => propext (by simp)
          dsimp only [ScFree]; rw [hR]) hbag
    ecallC hext hl.objVecFree_ok Hc ScFree Fr FrC ΔC lps k data cap sz ptrs m' _ hof hsz hfpFree
      (fun j hj => hlp _ (List.getElem_mem hj)) hSafePtrs hm' fun H2 m1' hcons hm1' => ?_
    have hbag2 := (freshOwnedBagH_consuming (fun _ h => TwoZoneReach.root (Or.inl h))
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact TwoZoneReach.root (Or.inr rfl))
      hbag hcons).1
    have htrCur2 := lctxHeadTrack_mono_on htrCur hfpFree.1 (TwoZoneReach.root (Or.inr rfl)) hcons.1
    exact fScopedLctxExitBagCastB hext hl hfp0 hfp0 hSsh hbag2.1 htrCur2 hbag2
      (fun _ h => by cases h) hm1' hrest2 fun H3 m2' _ hbag3 hm2' =>
      hQ ok eq err H3 m2' (borrowStepH_anti hSS0 (freshOwnedBagH_to_borrow hbag3)) hm2' hres
  have hFinish : ∀ Hc curC data sz cap (ptrs : List (BitVec 64)) (pref : List LkExpr)
      (fids : List LkName) FrC ΔC tC sC tCE sCE tC' sC' TC m',
      let substEs := pref ++ fids.map LkExpr.fvar
      objVecFrameF fops Fr data cap ptrs FrC → sz.toNat = ptrs.length →
      (∃ lf ld, VLCtxPushFVars Δ lf ld ΔC) →
      LctxHeadTrack invH tc Hc ΔC lps curC → FreshOwnedBagH H Hc S0' (ptrs ++ [curC]) →
      invH Hc FrC ΔC lps k m' → S0' tC → S0' sC →
      LiveExprIn Hc tC tCE → LiveExprIn Hc sC sCE → ∀ (hlen : ptrs.length = substEs.length),
      (∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn Hc ptrs[i] (substEs[i]'(by omega))) →
      (∀ x ∈ substEs, lkExprLC x) →
      tCE.structLooseBVarRange ≤ fids.length → sCE.structLooseBVarRange ≤ fids.length →
      TrExprS env lkenv lps ΔC (tCE.instantiatePure 0 substEs true) tC' →
      TrExprS env lkenv lps ΔC (sCE.instantiatePure 0 substEs true) sC' →
      HasTypeCastB InBound bud env oc lps.length v ΔC.toVCtx tC' TC →
      (∃ Ts, HasTypeCastB InBound bud env oc lps.length v ΔC.toVCtx sC' Ts) →
      (IsDefEqCastB InBound bud env oc lps.length v ΔC.toVCtx tC' sC' TC →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      leanTcBindFinish Γc rt tc sh sn data sz tC sC Q m' := by
    intro Hc curC data sz cap ptrs pref fids FrC ΔC tC sC tCE sCE tC' sC' TC m' substEs hof hsz
      hpush htrCur hbag hm' hStC hSsC hdtC hdsC hlen hdenS hlcS hbvT hbvS htrTC htrSC hTTC
      ⟨TsC, hSTC⟩ kBack
    dsimp only [leanTcBindFinish]
    have hfpC := liveFootprint_mono_on hfp0 hbag.1
    let Sc := HeapReach Hc (fun p => S0' p ∨ p = curC ∨ ∃ x ∈ ptrs, p = x)
    have hfpSc : LiveFootprint Hc Sc :=
      liveFootprint_reach (hl.inv_noDangling hm') fun p hp =>
        hp.elim (hfpC.2 p) fun h =>
          h.elim (· ▸ lctxHeadTrack_live htrCur) fun ⟨x, hx, hpx⟩ =>
            hpx ▸ ptrs_live_of_den hlen hdenS x hx
    have hS0Sc : ∀ p, S0' p → Sc p := fun _ hp => TwoZoneReach.root (Or.inl hp)
    have hScCur : Sc curC := TwoZoneReach.root (Or.inr (Or.inl rfl))
    have hOwnSc : ∀ x ∈ ptrs ++ [curC], Sc x := fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2
      · exact TwoZoneReach.root (Or.inr (Or.inr ⟨x, h1, rfl⟩))
      · rw [List.mem_singleton.mp h2]; exact hScCur
    have hlenS : fids.length ≤ substEs.length := by
      simp only [substEs, List.length_append, List.length_map]; omega
    ecallC hext hl.instRev_objVec_ok Hc Sc Fr FrC ΔC lps k tC tCE sz data cap ptrs substEs m' _
      hof hm' hfpSc hdtC hsz hlen hdenS fun tiRaw H2 m2 hbr12 hm2 hti => ?_
    have hfpSc2 := liveFootprint_mono_on hfpSc hbr12.1
    refine fAdoptExprCastB hext hl hm2 hfpSc2
      (fun ec H3 m3 hbr23 hm3 => by
        have hbr13 := borrowStepH_trans hbr12 hbr23
        have hbag3 := freshOwnedBagH_comp_borrow hS0Sc hOwnSc hbag hbr13
        have hfpSc3 := liveFootprint_mono_on hfpSc2 hbr23.1
        have htrCur3 := lctxHeadTrack_mono_on htrCur hfpSc.1 hScCur hbr13.1
        exact hClean H3 curC data sz cap ptrs FrC ΔC _ m3 hof hsz hpush htrCur3 hbag3
          (fun p hp => hfpSc3.2 p (TwoZoneReach.root (Or.inr (Or.inr ⟨p, hp, rfl⟩)))) hm3
          fun hc => by cases hc)
      fun hti0 => ?_
    obtain ⟨hfrTi, hdenTi⟩ := hti hti0
    have hbag2 := freshOwnedBagH_push_fresh hS0Sc hOwnSc hbag hfrTi
    have htrCur2 := lctxHeadTrack_mono_on htrCur hfpSc.1 hScCur hbr12.1
    let S2 := HeapReach H2 (fun p => Sc p ∨ p = tiRaw)
    have hfpS2 : LiveFootprint H2 S2 :=
      liveFootprint_reach (hl.inv_noDangling hm2) fun p hp =>
        hp.elim (hfpSc2.2 p) (· ▸ liveExprIn_liveObjAtH hdenTi)
    have hScS2 : ∀ p, Sc p → S2 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
    have hS0S2 : ∀ p, S0' p → S2 p := fun p hp => hScS2 p (hS0Sc p hp)
    have hOwnS2 : ∀ x ∈ tiRaw :: (ptrs ++ [curC]), S2 x := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact TwoZoneReach.root (Or.inr rfl)
      · exact hScS2 x (hOwnSc x hx')
    have hds2 := liveExprIn_mono_on hbr12.1 hfpSc.1 (hS0Sc sC hSsC) hdsC
    have hdenS2 := ptrs_den_mono_on hbr12.1 hfpSc.1
      (fun x hx => TwoZoneReach.root (Or.inr (Or.inr ⟨x, hx, rfl⟩))) hlen hdenS
    ecallC hext hl.instRev_objVec_ok H2 S2 Fr FrC ΔC lps k sC sCE sz data cap ptrs substEs m2 _
      hof hm2 hfpS2 hds2 hsz hlen hdenS2 fun siRaw H3 m3 hbr23 hm3 hsi => ?_
    have hfpS3 := liveFootprint_mono_on hfpS2 hbr23.1
    refine fAdoptExprCastB hext hl hm3 hfpS3
      (fun ec H4 m4 hbr34 hm4 => by
        have hbr24 := borrowStepH_trans hbr23 hbr34
        have hbag4 := freshOwnedBagH_comp_borrow hS0S2 hOwnS2 hbag2 hbr24
        have hfpS4 := liveFootprint_mono_on hfpS2 hbr24.1
        have hlive4 : ∀ y ∈ ptrs ++ [curC], LkLiveObjAtH H4 y :=
          fun y hy => hfpS4.2 y (hScS2 y (hOwnSc y hy))
        have htrCur4 := lctxHeadTrack_mono_on htrCur2 hfpS2.1 (hScS2 curC hScCur) hbr24.1
        refine fDecBagHeadCastB hext hl hfp0 hbag4 hlive4 hm4 fun H5 m5 hle45 hbag5 hm5 =>
          hClean H5 curC data sz cap ptrs FrC ΔC _ m5 hof hsz hpush
            (lctxHeadTrack_mono_on htrCur4 (heapClosed_reach H4 _)
              (TwoZoneReach.root (Or.inr ⟨curC, List.mem_append_right _ List.mem_cons_self, rfl⟩))
              hle45)
            hbag5
            (fun p hp => liveObj_of_reach_mem (liveFootprint_mono_on hfp0 hbag4.1)
              (hl.inv_noDangling hm4) hlive4 hle45 (List.mem_append_left _ hp))
            hm5 fun hc => by cases hc)
      fun hsi0 => ?_
    obtain ⟨hfrSi, hdenSi⟩ := hsi hsi0
    have hbag3 := freshOwnedBagH_push_fresh hS0S2 hOwnS2 hbag2 hfrSi
    have htrCur3 := lctxHeadTrack_mono_on htrCur2 hfpS2.1 (hScS2 curC hScCur) hbr23.1
    have hdenTi3 := liveExprIn_mono_on hbr23.1 hfpS2.1 (TwoZoneReach.root (Or.inr rfl)) hdenTi
    let S3 := HeapReach H3 (fun p => S2 p ∨ p = siRaw)
    have hfpS3' : LiveFootprint H3 S3 :=
      liveFootprint_reach (hl.inv_noDangling hm3) fun p hp =>
        hp.elim (hfpS3.2 p) (· ▸ liveExprIn_liveObjAtH hdenSi)
    have hS2S3 : ∀ p, S2 p → S3 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
    have hS0S3 : ∀ p, S0' p → S3 p := fun p hp => hS2S3 p (hS0S2 p hp)
    have hOwnS3 : ∀ x ∈ siRaw :: tiRaw :: (ptrs ++ [curC]), S3 x := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact TwoZoneReach.root (Or.inr rfl)
      · exact hS2S3 x (hOwnS2 x hx')
    refine cCall_intro (hDefEq hm3 hfpS3' (hS2S3 tiRaw (TwoZoneReach.root (Or.inr rfl)))
      (TwoZoneReach.root (Or.inr rfl)) hdenTi3 hdenSi
      (lkExpr_instRev_lc hlcS (by omega)) (lkExpr_instRev_lc hlcS (by omega))
      (hm.cohSub _) (hm.cohSub _) htrTC htrSC (tcDefEqPairCastB_of_typed hTTC hSTC)
      fun ok eq err H4 m4 hbr34 hm4 heq => ?_)
    have hbag4 := freshOwnedBagH_comp_borrow hS0S3 hOwnS3 hbag3 hbr34
    have hfpS4 := liveFootprint_mono_on hfpS3' hbr34.1
    have htrCur4 := lctxHeadTrack_mono_on htrCur3 hfpS3'.1 (hS2S3 curC (hScS2 curC hScCur)) hbr34.1
    have hlive4Ti : ∀ y ∈ tiRaw :: (ptrs ++ [curC]), LkLiveObjAtH H4 y :=
      fun y hy => hfpS4.2 y (hS2S3 y (hOwnS2 y hy))
    refine fDecBagHeadCastB hext hl hfp0 hbag4 hlive4Ti hm4 fun H5 m5 hle45 hbag5 hm5 => ?_
    have hlive5 : ∀ y ∈ ptrs ++ [curC], LkLiveObjAtH H5 y := fun y hy =>
      liveObj_of_reach_mem (liveFootprint_mono_on hfp0 hbag4.1) (hl.inv_noDangling hm4)
        hlive4Ti hle45 (List.mem_cons_of_mem _ hy)
    have htrCur5 := lctxHeadTrack_mono_on htrCur4 (heapClosed_reach H4 _)
      (TwoZoneReach.root (Or.inr ⟨curC,
        List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), rfl⟩)) hle45
    exact fDecBagHeadCastB hext hl hfp0 hbag5 hlive5 hm5 fun H6 m6 hle56 hbag6 hm6 =>
      hClean H6 curC data sz cap ptrs FrC ΔC (ok, eq, err, ()) m6 hof hsz hpush
        (lctxHeadTrack_mono_on htrCur5 (heapClosed_reach H5 _)
          (TwoZoneReach.root (Or.inr ⟨curC, List.mem_append_right _ List.mem_cons_self, rfl⟩))
          hle56)
        hbag6
        (fun p hp => liveObj_of_reach_mem (liveFootprint_mono_on hfp0 hbag5.1)
          (hl.inv_noDangling hm5) hlive5 hle56 (List.mem_append_left _ hp))
        hm6 fun hok heq' => kBack (heq hok heq')
  have hKkind : tagK = 6#32 ∨ tagK = 7#32 := by
    rcases hsameKind with ⟨⟨_, _, _, _, rfl⟩, _⟩ | ⟨⟨_, _, _, _, rfl⟩, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hKindOfTags : ∀ {a b : LkExpr}, lkExprCtorTag a = tagK → lkExprCtorTag b = tagK →
      ((∃ nm d bd bi, a = .lam nm d bd bi) ∧ (∃ nm d bd bi, b = .lam nm d bd bi)) ∨
      ((∃ nm d bd bi, a = .forallE nm d bd bi) ∧ (∃ nm d bd bi, b = .forallE nm d bd bi)) := by
    intro a b ha hb; rcases hKkind with h6 | h7
    · rw [h6] at ha hb; left
      exact ⟨by cases a <;> simp [lkExprCtorTag] at ha; exact ⟨_, _, _, _, rfl⟩,
             by cases b <;> simp [lkExprCtorTag] at hb; exact ⟨_, _, _, _, rfl⟩⟩
    · rw [h7] at ha hb; right
      exact ⟨by cases a <;> simp [lkExprCtorTag] at ha; exact ⟨_, _, _, _, rfl⟩,
             by cases b <;> simp [lkExprCtorTag] at hb; exact ⟨_, _, _, _, rfl⟩⟩
  have hloop : ∀ (fuel : Nat) (Hc : LkHeapMap) (curC data sz cap tC sC : BitVec 64) (first : Bool)
      (ptrs : List (BitVec 64)) (pref : List LkExpr) (fids : List LkName)
      (FrC : Frame) (ΔC : VLCtx) (tCE sCE : LkExpr) (tC' sC' TC : VExpr) (mC : Mem 64),
      let substEs := pref ++ fids.map LkExpr.fvar
      lkExprSize tCE ≤ fuel →
      objVecFrameF fops Fr data cap ptrs FrC → sz.toNat = ptrs.length →
      (∃ lf ld, VLCtxPushFVars Δ lf ld ΔC) →
      LctxHeadTrack invH tc Hc ΔC lps curC → FreshOwnedBagH H Hc S0' (ptrs ++ [curC]) →
      invH Hc FrC ΔC lps k mC → S0' tC → S0' sC →
      LiveExprIn Hc tC tCE → LiveExprIn Hc sC sCE → ∀ (hlen : ptrs.length = substEs.length),
      (∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn Hc ptrs[i] (substEs[i]'(by omega))) →
      (∀ x ∈ substEs, lkExprLC x) →
      tCE.structLooseBVarRange ≤ fids.length → sCE.structLooseBVarRange ≤ fids.length →
      (first = true → lkExprCtorTag tCE = tagK ∧ lkExprCtorTag sCE = tagK) →
      TrExprS env lkenv lps ΔC (tCE.instantiatePure 0 substEs true) tC' →
      TrExprS env lkenv lps ΔC (sCE.instantiatePure 0 substEs true) sC' →
      HasTypeCastB InBound bud env oc lps.length v ΔC.toVCtx tC' TC →
      (∃ Ts, HasTypeCastB InBound bud env oc lps.length v ΔC.toVCtx sC' Ts) →
      (IsDefEqCastB InBound bud env oc lps.length v ΔC.toVCtx tC' sC' TC →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
      leanTcDefEqBindLoop Γc rt tc st sh sn tagK Q (fuel + 1) data sz cap tC sC first mC := by
    intro fuel; induction fuel with
    | zero =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ tCE _ _ _ _ _ _ hsz0
      cases tCE <;> exact absurd hsz0 (by dsimp [lkExprSize]; omega)
    | succ fuel' ih =>
      intro Hc curC data sz cap tC sC first ptrs pref fids FrC ΔC tCE sCE tC' sC' TC mC substEs
        hszLe hof hsz hpush htrCur hbag hmC hStC hSsC hdtC hdsC hlen hdenS hlcS hbvT hbvS hfirst
        htrTC htrSC hTTC hSTC kBack
      have hStep : ∀ (mB : Mem 64), invH Hc FrC ΔC lps k mB →
          lkExprCtorTag tCE = tagK → lkExprCtorTag sCE = tagK →
          leanTcBindBody Γc rt tc st sh sn data sz cap tC sC
            (fun d' s' c' tb sb =>
              leanTcDefEqBindLoop Γc rt tc st sh sn tagK Q (fuel' + 1) d' s' c' tb sb false)
            Q mB := fun mB hmB htK hsK =>
        bindStep_castB hm hl hext hfp0 hClean hDefEq hof hsz hpush htrCur hbag hmB hStC hSsC
          hdtC hdsC hlen hdenS hlcS hbvT hbvS (hKindOfTags htK hsK) htrTC htrSC hTTC hSTC kBack
          fun Hn curN d' s' c' tb sb ptrs' pref' fids' Fr' Δ' tbE sbE tb' sb' TB' m' hlt hof' hs'
              hpush' htrN hbag' hm' hStb hSsb htbE hsbE hl' hden' hlc' hbvT' hbvS' htrT' htrS'
              hTT' hST' kB' =>
            ih Hn curN d' s' c' tb sb false ptrs' pref' fids' Fr' Δ' tbE sbE tb' sb' TB' m'
              (by omega) hof' hs' hpush' htrN hbag' hm' hStb hSsb htbE hsbE hl' hden' hlc' hbvT'
              hbvS' (fun hc => by cases hc) htrT' htrS' hTT' hST' kB'
      dsimp only [leanTcDefEqBindLoop]
      cases first
      · simp only [Bool.false_eq_true, ↓reduceIte]
        ecallC hext hl.tag_expr_ok Hc FrC ΔC lps k tC tCE mC _ hmC hdtC fun m2 hm2 => ?_; dsimp only
        by_cases htK : lkExprCtorTag tCE = tagK
        · rw [ite_eq_left htK]
          ecallC hext hl.tag_expr_ok Hc FrC ΔC lps k sC sCE m2 _ hm2 hdsC fun m3 hm3 => ?_
          dsimp only
          by_cases hsK : lkExprCtorTag sCE = tagK
          · rw [ite_eq_left hsK]; exact hStep m3 hm3 htK hsK
          · rw [ite_eq_right hsK]
            exact hFinish Hc curC data sz cap ptrs pref fids FrC ΔC tC sC tCE sCE tC' sC' TC m3 hof
              hsz hpush htrCur hbag hm3 hStC hSsC hdtC hdsC hlen hdenS hlcS hbvT hbvS htrTC htrSC
              hTTC hSTC kBack
        · rw [ite_eq_right htK]
          exact hFinish Hc curC data sz cap ptrs pref fids FrC ΔC tC sC tCE sCE tC' sC' TC m2 hof
            hsz
            hpush htrCur hbag hm2 hStC hSsC hdtC hdsC hlen hdenS hlcS hbvT hbvS htrTC htrSC hTTC
            hSTC kBack
      · simp only [↓reduceIte]
        obtain ⟨htK, hsK⟩ := hfirst rfl
        exact hStep mC hmC htK hsK
  have hsTag0 : lkExprCtorTag sE = tagK := by
    rcases hsameKind with ⟨⟨_, _, _, _, rfl⟩, ⟨_, _, _, _, rfl⟩⟩ |
      ⟨⟨_, _, _, _, rfl⟩, ⟨_, _, _, _, rfl⟩⟩ <;> rfl
  have htrSh1 : LctxHeadTrack invH tc H1 Δ lps sh :=
    lctxHeadTrack_mono_on
      (lctxHeadTrack_init hinv (fperm% hml : (cell64 (tc + 8#64) sh ⋆ _) m) hshLive)
      hfp0.1 hSsh hbr01.1
  exact ⟨lkExprSize tE + 1,
    hloop (lkExprSize tE) H1 sh 0#64 0#64 0#64 t s true [] [] [] Fr Δ tE sE t' s' Tt m1
      (Nat.le_refl _) (objVecFrameF_nil fops Fr) rfl ⟨[], [], .nil⟩ htrSh1
      (freshOwnedBagH_of_fresh hfrSh) hm1 (hSS0 t hSt) (hSS0 s hSs) hdT1 hdS1 rfl
      (fun _ hi => absurd hi (Nat.not_lt_zero _)) (fun _ hm' => nomatch hm')
      (by dsimp [lkExprLC] at hlcT; omega) (by dsimp [lkExprLC] at hlcS; omega)
      (fun _ => ⟨rfl, hsTag0⟩)
      (by rw [lkExpr_instPure_of_lc (by dsimp [lkExprLC] at hlcT; omega)]; exact htrT)
      (by rw [lkExpr_instPure_of_lc (by dsimp [lkExprLC] at hlcS; omega)]; exact htrS)
      htT ⟨Ts, hsT⟩ hcastA⟩


end

/-! ## 4. Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 pair_both_typed_ne_sort_c
#assert_std3 lkExprLC_foldl_fvars_c
#assert_std3 liveNameIn_liveObjAtH_c
#assert_std3 foldl_app_const_ne_sort
#assert_std3 ptrs_live_of_den
#assert_std3 ptrs_den_mono_on
#assert_std3 den_snoc_H
#assert_std3 heapReach_mono_root
#assert_std3 liveObj_of_reach_mem
#assert_std3 liveExprIn_of_reach_mem
#assert_std3 liveExprIn_of_reach_S
#assert_std3 twoZoneEdge_mono_on_c
#assert_std3 heapLeOn_reach_or_step
#assert_std3 lkLctxScopeExtH_anti
#assert_std3 heapReach_save_cons_eq
#assert_std3 fDecBagHeadCastB
#assert_std3 LctxHeadTrack
#assert_std3 lctxHeadTrack_init
#assert_std3 lctxHeadTrack_mono_on
#assert_std3 lctxHeadTrack_live
#assert_std3 lctxHeadTrack_eq
#assert_std3 lctxHeadTrack_cell
#assert_std3 lctxHeadTrack_of_restore
#assert_std3 heapReach_root_trans
#assert_std3 heapReach_root_mono
#assert_std3 heapLeOn_save_of_cur
#assert_std3 fScopedLctxExitBagCastB
#assert_std3 getAppNumArgs_sort_castB_ok
#assert_std3 isUnitLikeSortLoop_castB_realizes
#assert_std3 isDefEqArgs_castB_realizes
#assert_std3 isDefEqApp_castB_realizes
#assert_std3 isDefEqBinding_castB_realizes

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpCore
