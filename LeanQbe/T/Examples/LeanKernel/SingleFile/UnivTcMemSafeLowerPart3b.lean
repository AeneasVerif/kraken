/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermCache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt3b
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
import LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBeta
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Total Memory-Safety Part 3b (`SingleFile/UnivTcMemSafeLowerPart3b`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) discharge of the `10`
instantiation / application / unfolding fields of Part 3/4 (`TcMsExprOps`) inside closed zero-mock
`sfTcTotalTermCompiledEnv Ψ`:
- Reusable exact-RC `envFindLocal` (`msMem_envFindLocal_spec`) and `isDelta` (`msMem_isDelta_spec`)
- `instLParams`, `inst1`, `inst_buf`, `instRev_buf`, `instRev_objVec`, `cheapBeta`,
  `applyRevArgs`, `mkAppSlice_buf`, `mkAppSlice_objVec`, `unfoldDef`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart3b

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers (lkExprCheapBetaReduce)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
  (lkExprAppNumArgs lkExprGetAppFnSpec lkExprGetAppNumArgsSpec)
open LeanQbe.T.Examples.LeanKernel.Env.Spec hiding lkWhnfCtxMem
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv (LkEnvSlotsMeta lkEnvFindSlot)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
  (LkHeapMpzBounded liveExprIn_heap_some)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore (LkHeapTcWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  hiding LkHeapNoDanglingH LkLiveObjAtH LiveFootprint liveExprIn_heap_some
    liveExprIn_ne_zero liveExprIn_liveObjAtH liveFootprint_reach
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  hiding LkHeapMpzWf liveExprIn_lkObjTagSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt3b
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart2
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

/-! ## 0. Architecture-Free Guard -/

meta section
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for bad in [`Kraken.X64, `LeanQbe.T.Amd64, `Kraken.AArch64, `LeanQbe.T.Arm64] do
    if env.header.moduleNames.contains bad then
      throwError "UnivTcMemSafeLowerPart3b must remain arch-free; found {bad}"
end

/-! ## 1. Finite-Heap `2 ^ 60` Cardinality Bounds (`lkMDataDepth` & `lkExprAppNumArgs`) -/

private theorem nodup_lt_length_le : ∀ {N : Nat} {l : List Nat},
    l.Nodup → (∀ x ∈ l, x < N) → l.length ≤ N
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, h => absurd (h x List.mem_cons_self) (Nat.not_lt_zero _)
  | N + 1, l, hnd, hlt => by
    have h1 : (l.erase N).Nodup := hnd.erase N
    have h2 : ∀ x ∈ l.erase N, x < N := fun x hx => by
      have hxNe : x ≠ N := fun hEq => by subst hEq; exact hnd.not_mem_erase hx
      have := hlt x (List.mem_of_mem_erase hx); omega
    have ih := nodup_lt_length_le h1 h2
    by_cases hmem : N ∈ l
    · have hlen := List.length_erase_of_mem hmem; omega
    · rw [List.erase_of_not_mem hmem] at ih; omega

private theorem nodup_subset_length_le {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l2, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ t, x ∈ l2.erase a := fun x hx => by
      have hxa : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have ih := nodup_subset_length_le hnd.2 hsub'
    have hlen := List.length_erase_of_mem ha
    have hpos : 0 < l2.length := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

private theorem nodup_map_on_3b {α β : Type} {f : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: t, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, nodup_map_on_3b hnd.2 (fun x hx y hy hxy =>
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy)⟩
    rcases List.mem_map.mp hmem with ⟨b, hb, hba⟩
    have hEq := hinj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hba
    exact hnd.1 (hEq ▸ hb)

private theorem lkTwoZoneExt_addrs_le {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∃ addrs : List (BitVec 64), (∀ p, (∃ o, H p = some o) → p ∈ addrs) ∧ addrs.length ≤ 2 ^ 60 := by
  obtain ⟨m1, _, _, _, ⟨_, hcore⟩, _⟩ := sep_iff.mp hm
  obtain ⟨m2, _, _, _, hc, _⟩ := sep_iff.mp hcore
  rcases hc with ⟨_, _, _, addrs, _, _, hnd, _, _, hdom, _, _, _, _, _, _, _, _, hobj, _⟩
  refine ⟨addrs, fun p hp => (hdom p).mp hp, ?_⟩
  have hmapNd : (addrs.map (fun p : BitVec 64 => p.toNat / 16)).Nodup := by
    refine nodup_map_on_3b hnd (fun a ha b hb hEq => ?_)
    obtain ⟨oa, hoa⟩ := (hdom a).mpr ha
    obtain ⟨ob, hob⟩ := (hdom b).mpr hb
    have ha16 := (hobj a oa (Or.inl hoa)).2.2.1
    have hb16 := (hobj b ob (Or.inl hob)).2.2.1
    exact BitVec.eq_of_toNat_eq (by omega)
  have hmapLt : ∀ x ∈ addrs.map (fun p : BitVec 64 => p.toNat / 16), x < 2 ^ 60 := by
    intro x hx; rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
    have := p.isLt; omega
  have hlen := nodup_lt_length_le hmapNd hmapLt
  simpa using hlen

private theorem liveExprIn_heap_exists {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) : ∃ o, H p = some o :=
  (UnivTcCicRuntimeWpBase.liveExprIn_heap_some he).2.2

private theorem liveExprIn_mdata_chain {H : LkHeapMap} (hwf : LkHeapWf H) :
    ∀ {p : BitVec 64} {e : LkExpr}, LiveExprIn H p e →
      ∃ L : List (BitVec 64), L.Nodup ∧ L.length = lkMDataDepth e ∧
        ∀ q ∈ L, ∃ e', LiveExprIn H q e' ∧ lkExprSize e' ≤ lkExprSize e
  | p, .mdata md e', he => by
    rcases he with ⟨mdp, ep, hc, hmd, he'⟩
    have heFull : LiveExprIn H p (.mdata md e') := ⟨mdp, ep, hc, hmd, he'⟩
    obtain ⟨L', hnd', hlen', hall'⟩ := liveExprIn_mdata_chain hwf he'
    have hpNot : p ∉ L' := fun hmem => by
      obtain ⟨e0, he0, hsz0⟩ := hall' p hmem
      have hEq := liveExprIn_func hwf he0 heFull
      subst hEq; simp only [lkExprSize] at hsz0; omega
    refine ⟨p :: L', List.nodup_cons.mpr ⟨hpNot, hnd'⟩, by simp [lkMDataDepth, hlen'],
      fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | htl
    · exact ⟨.mdata md e', heFull, Nat.le_refl _⟩
    · obtain ⟨e0, he0, hsz0⟩ := hall' q htl
      exact ⟨e0, he0, by simp only [lkExprSize]; omega⟩
  | _, .bvar _, _ | _, .fvar _, _ | _, .mvar _, _ | _, .sort _, _ | _, .const _ _, _
  | _, .app _ _, _ | _, .lam _ _ _ _, _ | _, .forallE _ _ _ _, _ | _, .letE _ _ _ _ _, _
  | _, .lit _, _ | _, .proj _ _ _, _ =>
    ⟨[], List.nodup_nil, rfl, fun _ h => nomatch h⟩

private theorem liveExprIn_mdata_le_2p60 {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {p : BitVec 64} {e : LkExpr}
    (hwf : LkHeapWf H) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (he : LiveExprIn H p e) : lkMDataDepth e ≤ 2 ^ 60 := by
  obtain ⟨addrs, hdom, hlen⟩ := lkTwoZoneExt_addrs_le hm
  obtain ⟨L, hnd, hLlen, hall⟩ := liveExprIn_mdata_chain hwf he
  have hsub : ∀ q ∈ L, q ∈ addrs := fun q hq =>
    let ⟨_, he'⟩ := hall q hq; hdom q (liveExprIn_heap_exists he'.1)
  have hle := nodup_subset_length_le hnd hsub
  omega

private theorem liveExprIn_maxSubMData_le_2p60 {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hwf : LkHeapWf H) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∀ {p : BitVec 64} {e : LkExpr}, LiveExprIn H p e → lkExprMaxSubMDataDepth e ≤ 2 ^ 60
  | _, .app _ _, ⟨_, _, _, hf, ha⟩ =>
    Nat.max_le.mpr ⟨liveExprIn_maxSubMData_le_2p60 hwf hm hf,
      liveExprIn_maxSubMData_le_2p60 hwf hm ha⟩
  | _, .lam _ _ _ _, ⟨_, _, _, _, _, ht, hb⟩
  | _, .forallE _ _ _ _, ⟨_, _, _, _, _, ht, hb⟩ =>
    Nat.max_le.mpr ⟨liveExprIn_maxSubMData_le_2p60 hwf hm ht,
      liveExprIn_maxSubMData_le_2p60 hwf hm hb⟩
  | _, .letE _ _ _ _ _, ⟨_, _, _, _, _, _, ht, hv, hb⟩ =>
    Nat.max_le.mpr ⟨liveExprIn_maxSubMData_le_2p60 hwf hm ht,
      Nat.max_le.mpr ⟨liveExprIn_maxSubMData_le_2p60 hwf hm hv,
        liveExprIn_maxSubMData_le_2p60 hwf hm hb⟩⟩
  | p, .mdata md e', he => by
    have h1 := liveExprIn_mdata_le_2p60 hwf hm he
    rcases he with ⟨_, _, _, _, he'⟩
    exact Nat.max_le.mpr ⟨h1, liveExprIn_maxSubMData_le_2p60 hwf hm he'⟩
  | _, .proj _ _ e', ⟨_, _, _, _, _, _, he'⟩ =>
    liveExprIn_maxSubMData_le_2p60 (e := e') hwf hm he'
  | _, .bvar _, _ | _, .fvar _, _ | _, .mvar _, _
  | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => Nat.zero_le _

private theorem liveExprList_maxMData_le_2p60 {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hwf : LkHeapWf H) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∀ {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr H es ps → lkListMaxMDataDepth es ≤ 2 ^ 60
  | [], [], _ => Nat.zero_le _
  | _ :: _, _ :: _, ⟨he, htl⟩ =>
    Nat.max_le.mpr ⟨liveExprIn_mdata_le_2p60 hwf hm he, liveExprList_maxMData_le_2p60 hwf hm htl⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h

private theorem liveExprList_maxMData_le_M {M : Nat} {H : LkHeapMap}
    (hmd : ∀ p e, LiveExprIn H p e → lkMDataDepth e ≤ M) :
    ∀ {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr H es ps → lkListMaxMDataDepth es ≤ M
  | [], [], _ => Nat.zero_le _
  | _ :: _, _ :: _, ⟨he, htl⟩ =>
    Nat.max_le.mpr ⟨hmd _ _ he, liveExprList_maxMData_le_M hmd htl⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h

private theorem liveExprIn_app_chain {H : LkHeapMap} (hwf : LkHeapWf H) :
    ∀ {p : BitVec 64} {e : LkExpr}, LiveExprIn H p e →
      ∃ L : List (BitVec 64), L.Nodup ∧ L.length = lkExprAppNumArgs e ∧
        ∀ q ∈ L, ∃ e', LiveExprIn H q e' ∧ lkExprSize e' ≤ lkExprSize e
  | p, .app f a, he => by
    rcases he with ⟨fp, ap, hc, hf, ha⟩
    have heFull : LiveExprIn H p (.app f a) := ⟨fp, ap, hc, hf, ha⟩
    obtain ⟨L', hnd', hlen', hall'⟩ := liveExprIn_app_chain hwf hf
    have hpNot : p ∉ L' := fun hmem => by
      obtain ⟨e0, he0, hsz0⟩ := hall' p hmem
      have hEq := liveExprIn_func hwf he0 heFull
      subst hEq; simp only [lkExprSize] at hsz0; omega
    refine ⟨p :: L', List.nodup_cons.mpr ⟨hpNot, hnd'⟩, by simp [lkExprAppNumArgs, hlen'],
      fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | htl
    · exact ⟨.app f a, heFull, Nat.le_refl _⟩
    · obtain ⟨e0, he0, hsz0⟩ := hall' q htl
      exact ⟨e0, he0, by simp only [lkExprSize]; omega⟩
  | _, .bvar _, _ | _, .fvar _, _ | _, .mvar _, _ | _, .sort _, _ | _, .const _ _, _
  | _, .lam _ _ _ _, _ | _, .forallE _ _ _ _, _ | _, .letE _ _ _ _ _, _
  | _, .lit _, _ | _, .mdata _ _, _ | _, .proj _ _ _, _ =>
    ⟨[], List.nodup_nil, rfl, fun _ h => nomatch h⟩

private theorem liveExprIn_appNumArgs_lt_2p61 {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {p : BitVec 64} {e : LkExpr}
    (hwf : LkHeapWf H) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (he : LiveExprIn H p e) : lkExprAppNumArgs e < 2 ^ 61 := by
  obtain ⟨addrs, hdom, hlen⟩ := lkTwoZoneExt_addrs_le hm
  obtain ⟨L, hnd, hLlen, hall⟩ := liveExprIn_app_chain hwf he
  have hsub : ∀ q ∈ L, q ∈ addrs := fun q hq =>
    let ⟨_, he'⟩ := hall q hq; hdom q (liveExprIn_heap_exists he'.1)
  have hle := nodup_subset_length_le hnd hsub
  omega

/-! ## 2. `array64` Determinism & Slice Splitting -/

private theorem array64_det_3b : ∀ {p : BitVec 64} {xs : List (BitVec 64)} {m1 m2 : Mem 64},
    array64 p xs m1 → array64 p xs m2 → m1 = m2
  | _, [], _, _, h1, h2 => by
    rw [array64_nil] at h1 h2; exact (emp_iff.mp h1).trans (emp_iff.mp h2).symm
  | p, x :: xs, m1, m2, h1, h2 => by
    rw [array64_cons] at h1 h2
    obtain ⟨a1, b1, rfl, _, ha1, hb1⟩ := sep_iff.mp h1
    obtain ⟨a2, b2, rfl, _, ha2, hb2⟩ := sep_iff.mp h2
    rw [ha1.symm.trans ha2, array64_det_3b hb1 hb2]

private theorem array64_extract_cell_3b {p : BitVec 64} {xs : List (BitVec 64)}
    {F : Mem 64 → Prop} {m : Mem 64} {i : Nat} (hi : i < xs.length) (hfit : 8 * xs.length < 2 ^ 64)
    (hm : (array64 p xs ⋆ F) m) :
    ∃ R, (cell64 (p + BitVec.ofNat 64 (8 * i)) xs[i] ⋆ R) m := by
  induction xs generalizing p i F with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons x xs ih =>
    rw [array64_cons] at hm
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero]
      exact ⟨_, by fperm hm⟩
    | succ j =>
      have hj : j < xs.length := Nat.lt_of_succ_lt_succ hi
      obtain ⟨R, hR⟩ := ih (p := p + 8#64) (F := cell64 p x ⋆ F) hj (by simp at hfit; omega)
        (by fperm hm)
      have haddr : p + 8#64 + BitVec.ofNat 64 (8 * j) = p + BitVec.ofNat 64 (8 * (j + 1)) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [haddr] at hR; exact ⟨R, hR⟩

private theorem array64_split_at_3b : ∀ (p : BitVec 64) (xs ys : List (BitVec 64)) (m : Mem 64),
    array64 p (xs ++ ys) m ↔
      (array64 p xs ⋆ array64 (p + BitVec.ofNat 64 (8 * xs.length)) ys) m
  | p, [], ys, m => by
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero, array64_nil,
      emp_sep]
  | p, x :: xs, ys, m => by
    simp only [List.cons_append, array64_cons, List.length_cons]
    have haddr : p + 8#64 + BitVec.ofNat 64 (8 * xs.length) =
        p + BitVec.ofNat 64 (8 * (xs.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    constructor
    · intro h
      obtain ⟨ma, mb, hu, hd, hma, hmb⟩ := sep_iff.mp h
      have hmb' := (array64_split_at_3b (p + 8#64) xs ys mb).mp hmb
      rw [haddr] at hmb'
      have h0 : (cell64 p x ⋆ (array64 (p + 8#64) xs ⋆
          array64 (p + BitVec.ofNat 64 (8 * (xs.length + 1))) ys)) m :=
        sep_iff.mpr ⟨ma, mb, hu, hd, hma, hmb'⟩
      fperm h0
    · intro h
      have h0 : (cell64 p x ⋆ (array64 (p + 8#64) xs ⋆
          array64 (p + BitVec.ofNat 64 (8 * (xs.length + 1))) ys)) m := by fperm h
      obtain ⟨ma, mb, hu, hd, hma, hmb⟩ := sep_iff.mp h0
      rw [← haddr] at hmb
      exact sep_iff.mpr ⟨ma, mb, hu, hd, hma, (array64_split_at_3b (p + 8#64) xs ys mb).mpr hmb⟩

private theorem array64_extract_slice_3b {data start cnt : BitVec 64} {ptrs : List (BitVec 64)}
    {m : Mem 64} (_hplen : ptrs.length ≤ 0x01000000)
    (hbound : start.toNat + cnt.toNat ≤ ptrs.length) (hm : array64 data ptrs m) :
    let slice := (ptrs.drop start.toNat).take cnt.toNat
    ∃ mSlice mOut, m = mSlice ∪ mOut ∧ mSlice ∩ mOut = ∅ ∧
      array64 (data + start * 8#64) slice mSlice ∧
      ∀ mSlice', array64 (data + start * 8#64) slice mSlice' →
        mSlice' ∩ mOut = ∅ → array64 data ptrs (mSlice' ∪ mOut) := by
  intro slice
  have hdecomp : ptrs = ptrs.take start.toNat ++
      (slice ++ ptrs.drop (start.toNat + cnt.toNat)) := by
    rw [← List.append_assoc]
    have h1 : ptrs.take start.toNat ++ slice = ptrs.take (start.toNat + cnt.toNat) := by
      dsimp only [slice]
      rw [List.take_add]
    rw [h1, List.take_append_drop]
  have hm1 : array64 data (ptrs.take start.toNat ++
      (slice ++ ptrs.drop (start.toNat + cnt.toNat))) m := hdecomp ▸ hm
  have hm2 := (array64_split_at_3b data _ _ m).mp hm1
  have hlenPref : (ptrs.take start.toNat).length = start.toNat :=
    List.length_take_of_le (by omega)
  have hmul : BitVec.ofNat 64 (8 * (ptrs.take start.toNat).length) = start * 8#64 := by
    rw [hlenPref]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  rw [hmul] at hm2
  obtain ⟨mP, mRest, hu1, hd1, hmP, hmRest⟩ := sep_iff.mp hm2
  have hmRest2 := (array64_split_at_3b (data + start * 8#64) slice _ mRest).mp hmRest
  obtain ⟨mS, mSuf, hu2, hd2, hmS, hmSuf⟩ := sep_iff.mp hmRest2
  have h3 : (array64 (data + start * 8#64) slice ⋆ Eq (mP ∪ mSuf)) m := by
    have h0 : (Eq mP ⋆ (array64 (data + start * 8#64) slice ⋆ Eq mSuf)) m :=
      sep_iff.mpr ⟨mP, mRest, hu1, hd1, rfl, sep_iff.mpr ⟨mS, mSuf, hu2, hd2, hmS, rfl⟩⟩
    have h1 : (array64 (data + start * 8#64) slice ⋆ (Eq mP ⋆ Eq mSuf)) m := by fperm h0
    obtain ⟨ma, mb, hu, hd, hma, hmb⟩ := sep_iff.mp h1
    obtain ⟨_, _, hup, _, rfl, rfl⟩ := sep_iff.mp hmb
    subst hup
    exact sep_iff.mpr ⟨ma, mP ∪ mSuf, hu, hd, hma, rfl⟩
  obtain ⟨mSlice, mOut, huOut, hdOut, hmSlice, _⟩ := sep_iff.mp h3
  refine ⟨mSlice, mOut, huOut.symm, hdOut, hmSlice, fun mSlice' hmSlice' _ => ?_⟩
  have hEq' : mSlice' = mSlice := array64_det_3b hmSlice' hmSlice
  have huEq : mSlice ∪ mOut = m := huOut
  rw [hEq', huEq]; exact hm

private theorem liveExprList_of_all {H : LkHeapMap} {ptrs : List (BitVec 64)}
    (hall : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE) :
    ∃ es : List LkExpr, LkExprListLiveBvr H es ptrs ∧ es.length = ptrs.length := by
  induction ptrs with
  | nil => exact ⟨[], trivial, rfl⟩
  | cons p ps ih =>
    obtain ⟨e, he⟩ := hall p List.mem_cons_self
    obtain ⟨es, hes, hlen⟩ := ih (fun q hq => hall q (List.mem_cons_of_mem _ hq))
    exact ⟨e :: es, ⟨he, hes⟩, congrArg Nat.succ hlen⟩

/-! ## 3. Reusable Exact-RC `envFindLocal`, `isDelta`, `syncEnv`, & `setErr` Helpers -/

private theorem lkEnvLiveMemCov_to_sfEnvFindLocal {rt : BitVec 64} {H : LkHeapMap}
    {R_env : BitVec 64 → Nat} {pool envP nameP : BitVec 64} {lkenv : LkEnv} {qnm : LkName}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hlimb : LkHeapMpzBounded H) (hnm : LiveNameIn H nameP qnm)
    (hEnv : (lkEnvLiveMemCov H R_env envP lkenv ⋆ F) m)
    (hPow : ∀ (cap : BitVec 64) (Rc : Mem 64 → Prop),
      (cell64 (envP + 8#64) cap ⋆ Rc) m → cap ≠ 0#64 →
      (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59)
    (hQ : ∀ ciP, (ciP ≠ 0#64 → ∃ ci, LiveCInfoIn H ciP ci ∧
      HeapReach H (rcSupp R_env) ciP ∧ ci.name = qnm ∧ lkenv.find? qnm = some ci) →
      Q (ciP, ()) m) :
    lkSfEnvFindLocalSpec (pool, envP, nameP, ()) m Q X := by
  dsimp only [lkSfEnvFindLocalSpec]
  obtain ⟨m1, m2, hu, hd, ⟨hEnvNe, entries, cap, len, tomb, ver, upGen, qi, tl, slots,
    _, _, hsl, _, hsnd, _, hm1⟩, hF⟩ := sep_iff.mp hEnv
  have hUpQ := liveNameIn_to_upNameAt hinv hlimb hnm
  have hNmNe : nameP ≠ 0#64 := hUpQ.ne_zero
  rw [ite_eq_right (fun h => h.elim hEnvNe hNmNe)]
  have hm : ((lkEnvStructMem envP entries cap len tomb qi tl ⋆
      cell64 (envP + 40#64) ver ⋆ cell64 (envP + 48#64) 0#64 ⋆
      cell64 (envP + 56#64) upGen ⋆
      (if cap = 0#64 then emp else lkEnvEntriesMem entries slots)) ⋆ F) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hF⟩
  unfold lkEnvStructMem at hm
  refine ⟨entries, cap, _, by fperm hm, ?_⟩
  by_cases hloc : cap ≠ 0#64 ∧ entries ≠ 0#64
  · rw [ite_eq_left hloc]
    obtain ⟨hpow, hclt⟩ := hPow cap _ (by fperm hm) hloc.1
    rw [ite_eq_right hloc.1, lkEnvEntriesMem_eq_slots] at hm
    let mslots := slots.map lkEnvEntryToSlot
    let kns : Nat → Option LkName := fun i =>
      if h : i < slots.length then
        if hst : (slots[i].state &&& 3#64) = 1#64 then
          some (hsnd slots[i] (List.getElem_mem h) hst).2.2.choose
        else none
      else none
    have hMeta : LkEnvSlotsMeta m mslots kns := by
      intro i hi hst
      have hi' : i < slots.length := by simpa [mslots] using hi
      have hst' : (slots[i].state &&& 3#64) = 1#64 := by
        simpa [mslots, lkEnvEntryToSlot] using hst
      have hspec := (hsnd slots[i] (List.getElem_mem hi') hst').2.2.choose_spec
      obtain ⟨ci, hnmI, _, _, _, _⟩ := hspec
      have hUpI := liveNameIn_to_upNameAt hinv hlimb hnmI
      refine ⟨(hsnd slots[i] (List.getElem_mem hi') hst').2.2.choose, ?_,
        by simpa [mslots, lkEnvEntryToSlot] using hUpI.ne_zero,
        by simpa [mslots, lkEnvEntryToSlot] using hUpI⟩
      simp [kns, hi', hst']
    refine ⟨mslots, kns, qnm, _, hpow, hclt, by simp [mslots, hsl], by fperm hm, hUpQ, hMeta, ?_⟩
    cases hfs : lkEnvFindSlot mslots kns qnm.hash qnm (cap - 1#64)
        (qnm.hash &&& (cap - 1#64)) cap.toNat with
    | none => exact hQ 0#64 fun hc => (hc rfl).elim
    | some j =>
      obtain ⟨hj, hstJ, _, hkJ⟩ := lkEnvFindSlot_some_props mslots kns qnm.hash qnm _ _ _ j hfs
      have hj' : j < slots.length := by simpa [mslots] using hj
      have hstJ' : (slots[j].state &&& 3#64) = 1#64 := by
        simpa [mslots, lkEnvEntryToSlot] using hstJ
      have hkEq : (hsnd slots[j] (List.getElem_mem hj') hstJ').2.2.choose = qnm := by
        simp only [kns, hj', hstJ', ↓reduceDIte, Option.some.injEq] at hkJ; exact hkJ
      have hRci : HeapReach H (rcSupp R_env) slots[j].cinfo :=
        (hsnd slots[j] (List.getElem_mem hj') hstJ').2.1
      obtain ⟨ci, _, _, hci, hciNm, hfind⟩ :=
        (hsnd slots[j] (List.getElem_mem hj') hstJ').2.2.choose_spec
      rw [hkEq] at hciNm hfind
      have hciEq : (mslots[j]!).cinfo = slots[j].cinfo := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        simp [mslots, lkEnvEntryToSlot]
      dsimp only; rw [hciEq]
      exact hQ slots[j].cinfo fun _ => ⟨ci, hci, hRci, hciNm, hfind⟩
  · rw [ite_eq_right hloc]
    exact hQ 0#64 fun hc => (hc rfl).elim

private theorem ms_setErr0_spec {cfg Ψ H R A F d k m} {Q : Post []}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (hQ : ∀ H' m', LkHeapExt H H' → SfTcMemSafeInvAtMem cfg Ψ H' R A F d k m' → Q () m') :
    lkTcSetErrSpec (cfg.tc, 15#32, 0#64, 0#64, 0#64, ()) m Q (fun _ _ _ _ => False) :=
  let ⟨mF, hmF, hAF, hmAt⟩ := hm
  ms_setErr_spec hmAt (by decide) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    fun H' m' hext hm' => hQ H' m' hext ⟨mF, hmF, hAF, hm'⟩

private theorem lkExprGetAppFn_foldl_app (hd : LkExpr) :
    ∀ (args : List LkExpr), lkExprGetAppFn (args.foldl .app hd) = lkExprGetAppFn hd
  | [] => rfl
  | _ :: as => by rw [List.foldl_cons, lkExprGetAppFn_foldl_app]; rfl

private theorem msMem_cinfo_defn_val_lps {cfg Ψ H R A F d k ci dv m}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (hci : LiveCInfoIn H ci (.defnInfo dv)) (hRci : RcReachMs cfg.R_env R H ci) :
    ∃ (valp lpsp : BitVec 64),
      LiveExprIn H valp dv.value ∧ RcReachMs cfg.R_env R H valp ∧
      LiveLpsIn H lpsp dv.toConstantVal.levelParams ∧ RcReachMs cfg.R_env R H lpsp ∧
      (∀ {Q : Post [i64]}, Q (valp, ()) m →
        lkCinfoValueOrNullSpec (ci, 0#32, ()) m Q (fun _ _ _ _ => False)) ∧
      (∀ {Q : Post [i64]}, Q (lpsp, ()) m →
        lkCinfoCValFieldSpec 1 (ci, ()) m Q (fun _ _ _ _ => False)) := by
  have hinv := msMem_to_liveHeapInv hm
  rcases hci with ⟨vp, hcCi, hdv⟩
  rcases hdv with ⟨cvp, valp, hp, ap, hcDv, hcv, hval, _, _⟩
  rcases hcv with ⟨np, lpsp, tp, hcCv, _, hlps, _⟩
  have hRvp : RcReachMs cfg.R_env R H vp :=
    rcReachMs_child_ctor hRci hcCi (by simp)
  have hRcvp : RcReachMs cfg.R_env R H cvp :=
    rcReachMs_child_ctor hRvp hcDv (by simp)
  have hRval : RcReachMs cfg.R_env R H valp :=
    rcReachMs_child_ctor hRvp hcDv (by simp)
  have hRlps : RcReachMs cfg.R_env R H lpsp :=
    rcReachMs_child_ctor hRcvp hcCv (by simp)
  obtain ⟨hdr, _, htag, _, _, hmCi⟩ := liveCtor_sep hinv hcCi
  have htag1 : hdr.tag = 1#8 := BitVec.eq_of_toNat_eq htag
  obtain ⟨_, _, _, _, _, hmDv⟩ := liveCtor_sep hinv hcDv
  obtain ⟨_, _, _, _, _, hmCv⟩ := liveCtor_sep hinv hcCv
  rw [array64_cons, array64_nil] at hmCi
  rw [array64_cons, array64_cons, show vp + 8#64 + 8 = vp + 16#64 by rw [BitVec.add_assoc]; rfl]
    at hmDv
  rw [array64_cons, array64_cons, show cvp + 8#64 + 8 = cvp + 16#64 by rw [BitVec.add_assoc]; rfl]
    at hmCv
  refine ⟨valp, lpsp, hval, hRval, hlps, hRlps, fun hQ => ?_, fun hQ => ?_⟩
  · dsimp only [lkCinfoValueOrNullSpec]
    refine ⟨hcCi.2.1, hdr, _, by fperm hmCi, ?_⟩
    rw [ite_eq_left (Or.inl htag1)]
    exact ⟨vp, valp, _, _, by fperm hmCi, by fperm hmDv, hQ⟩
  · dsimp only [lkCinfoCValFieldSpec]
    exact ⟨vp, cvp, lpsp, _, _, _, by fperm hmCi, by fperm hmDv, by fperm hmCv, hQ⟩

private theorem ms_applyRevArgs_loop {cfg Ψ H R A F d k fn fnE data capB ptrs m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H (rcAdd1 R fn)
      (bufA A data capB) (bufF data capB ptrs F) d k m)
    (hd0 : data = 0#64 → ptrs = []) (hplen : ptrs.length ≤ 0x01000000)
    (hfn : LiveExprIn H fn fnE)
    (hptrs : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R H p) :
    ∀ (cnt : Nat), cnt ≤ ptrs.length →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r)
          (bufA A data capB) (bufF data capB ptrs F) d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      lkApplyRevArgsLiveLoop lkExprMkAppExtSpec cfg.rt data cnt fn Q m := by
  intro cnt; induction cnt generalizing H fn fnE m with
  | zero =>
    intro _ hQ
    unfold lkApplyRevArgsLiveLoop
    have hfnNe : fn ≠ 0#64 := liveExprIn_ne_zero hfn
    exact hQ fn H m (msStep_refl cfg.R_env R H) (by rw [ite_eq_right hfnNe]; exact hm)
      fun _ => ⟨fnE, hfn⟩
  | succ rem ih =>
    intro hle hQ
    have hdNe : data ≠ 0#64 := fun h => by
      have hp := hd0 h; subst hp; simp at hle
    obtain ⟨Rarr, hmArr⟩ := msMem_buf_array64 hm hdNe
    have hremLt : rem < ptrs.length := by omega
    have hfit : 8 * ptrs.length < 2 ^ 64 := by omega
    obtain ⟨Rcell, hcell⟩ := array64_extract_cell_3b hremLt hfit hmArr
    have hmul : BitVec.ofNat 64 (rem * 8) = BitVec.ofNat 64 (8 * rem) := by
      rw [Nat.mul_comm]
    unfold lkApplyRevArgsLiveLoop
    refine ⟨ptrs[rem]'hremLt, Rcell, by rw [hmul]; exact hcell, ?_⟩
    obtain ⟨aE, haLive, _⟩ := hptrs (ptrs[rem]'hremLt) (List.getElem_mem hremLt)
    -- `lk_inc` on `arg = ptrs[rem]` followed by `lk_expr_mk_app` consuming `(fn, arg)`!
    refine msMem_algRc_consume (R := R) (fun q => by unfold rcAdd1; omega) hm
      fun ext R_loc F_rest hFr hSt _ hmTZ hRep => ?_
    have hIncEq : rcAdd1 (fun p => R_loc p + rcFull cfg.R_env (rcAdd1 R fn) p)
        (ptrs[rem]'hremLt) =
        rcAdd1 (rcAdd1 (fun p => R_loc p + rcFull cfg.R_env R p) fn) (ptrs[rem]'hremLt) := by
      funext p; simp only [rcAdd1, rcFull]; omega
    refine lkAlgRc_inc hSt (liveExprIn_liveObjAtH haLive) hmTZ fun m1 hle1 hSt1 hm1 => ?_
    refine lkAlgRc_expr_mk_app (X := fun _ _ _ _ => False) hFr lkPinBase_empty
      (lkHeapPin_empty (H.incAtN (ptrs[rem]'hremLt) 1)) (fun _ => Nat.zero_le _)
      (hIncEq ▸ hSt1) (liveExprIn_mono hle1 hfn) (liveExprIn_mono hle1 haLive) hm1
      fun nxt H2 m2 _ hle2 hSt2 hm2 hres => ?_
    have hle12 : LkHeapLeOn
        (HeapReach H (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q))) H H2 := by
      have hLiveR : ∀ q, rcSupp (fun p => R_loc p + rcFull cfg.R_env R p) q → LkLiveObjAtH H q :=
        fun q hq => hSt.2.2.2.2.2.2.2 q (by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)
      have hfp := liveFootprint_reach hSt.2.1 hLiveR
      have hsub := heapReach_of_heapLeOn ⟨hfp.2, hfp.1⟩ hle1.to_on
        (fun _ hq => TwoZoneReach.root hq)
      exact hle1.to_on.trans (hle2.anti hsub)
    dsimp only
    by_cases h0 : nxt = 0#64
    · rw [ite_eq_left h0]
      obtain ⟨hst, hm'⟩ := hRep 0#64 H2 m2 hle12
        (by rw [ite_eq_left rfl]; rw [ite_eq_left h0] at hSt2; exact hSt2) hm2
      exact hQ 0#64 H2 m2 hst hm' fun h => absurd rfl h
    · rw [ite_eq_right h0]
      obtain ⟨hst, hm'⟩ := hRep nxt H2 m2 hle12 hSt2 hm2
      rw [ite_eq_right h0] at hm'
      obtain ⟨_, hnxtLive⟩ := hres h0
      have hptrs2 : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H2 p aE ∧ RcReachMs cfg.R_env R H2 p := by
        intro p hp
        obtain ⟨eP, heP, hRp⟩ := hptrs p hp
        exact ⟨eP, liveExprIn_msStep hst hRp heP,
          rcReachMs_step hSt.2.1 (fun q hq => hSt.2.2.2.2.2.2.2 q (by
            simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)) hst hRp⟩
      exact ih (hm := hm') (hfn := hnxtLive) (hptrs := hptrs2) (by omega)
        fun r H' m' hst' hm'' hr =>
          hQ r H' m' (msStep_trans hSt.2.1 (fun q hq => hSt.2.2.2.2.2.2.2 q (by
            simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)) hst hst') hm'' hr

public section

/-! ## 4. Public Reusable `envFindLocal` & `isDelta` Specs -/

theorem msMem_envFindLocal_spec {cfg Ψ H R A F d k envP nm nmN m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (henvP : ∃ R4, (cell64 (cfg.st + 16#64) envP ⋆ R4) m)
    (hnm : LiveNameIn H nm nmN)
    (hQ : ∀ ci, (ci ≠ 0#64 → ∃ cinfo, LiveCInfoIn H ci cinfo ∧ RcReachMs cfg.R_env R H ci ∧
      cinfo.name = nmN ∧ cfg.lkenv.find? nmN = some cinfo) → Q (ci, ()) m) :
    lkSfEnvFindLocalSpec (cfg.pool, envP, nm, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := msMem_to_liveHeapInv hm
  have htc := msMem_to_heapTcWf hm
  rcases hm with ⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd,
    hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
    hngIdx, hmem⟩
  obtain ⟨R4, hR4⟩ := henvP
  have henvEq : envP = cfg.envP :=
    Option.some.inj ((loadVal_cell64 hR4).symm.trans (loadVal_cell64 (by fperm hmem)))
  subst henvEq
  let Fe : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
    lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.hooks cfg.natMax ⋆
    cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
    cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
    cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
    SfMemSafeHooksMem cfg Ψ ⋆ Eq mF
  have hCovM : (lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆ Fe) m := by
    dsimp only [Fe]; fperm hmem
  have hEnvM : (lkEnvLiveMemCov H cfg.R_env cfg.envP cfg.lkenv ⋆ Fe) m :=
    sep_mono (fun _ h => h.1) hCovM
  have hPow : ∀ cap Rc, (cell64 (cfg.envP + 8#64) cap ⋆ Rc) m → cap ≠ 0#64 →
      (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 := by
    intro cap Rc hcap hc0
    obtain ⟨mE, mR, huE, hdE, hCov, _⟩ := sep_iff.mp hCovM
    rcases lkEnvLiveMemCov_to_liveMem hCov.1 with ⟨_, es, cE, len, tomb, ver, up, qi, tl, sl,
      _, _, _, _, _, _, hmE⟩
    unfold lkEnvStructMem at hmE
    obtain ⟨Re, hcapE⟩ : ∃ Re, (cell64 (cfg.envP + 8#64) cE ⋆ Re) mE := ⟨_, by fperm hmE⟩
    have hcapM : (cell64 (cfg.envP + 8#64) cE ⋆ (Re ⋆ Eq mR)) m := by
      have h0 := sep_iff.mpr ⟨mE, mR, huE, hdE, hcapE, rfl⟩; fperm h0
    have heq : cap = cE :=
      Option.some.inj ((loadVal_cell64 hcap).symm.trans (loadVal_cell64 hcapM))
    subst heq; exact hCov.2.2 cap Re hcapE hc0
  refine lkEnvLiveMemCov_to_sfEnvFindLocal hinv htc.1 hnm hEnvM hPow fun ci hci =>
    hQ ci fun hci0 => ?_
  obtain ⟨cinfo, hlive, hRenv, hciNm, hfind⟩ := hci hci0
  exact ⟨cinfo, hlive,
    heapReach_mono_root (fun p hp => by simp only [rcSupp, rcFull] at hp ⊢; omega) _ hRenv,
    hciNm, hfind⟩

theorem msMem_isDelta_spec {cfg Ψ H R A F d k e eE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) (he : LiveExprIn H e eE)
    (hQ : ∀ ci, (ci ≠ 0#64 → ∃ (dv : LkDefinitionVal) (nm : LkName) (us : List LkLevel),
      LiveCInfoIn H ci (.defnInfo dv) ∧ RcReachMs cfg.R_env R H ci ∧
      lkExprGetAppFn eE = .const nm us) → Q (ci, ()) m) :
    lkTcIsDeltaSpec lkSfEnvFindRtLocalSpec (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := msMem_to_liveHeapInv hm
  rcases hm with ⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd,
    hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
    hngIdx, hmem⟩
  have hmBack : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m :=
    ⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd,
      hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
      hngIdx, hmem⟩
  have hptrs : ∃ R0, (cell64 cfg.tc cfg.st ⋆ cell64 cfg.st cfg.rt ⋆
      cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆ R0) m := by
    unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨R0, hptrs⟩ := hptrs
  dsimp only [lkTcIsDeltaSpec]
  refine liveExprIn_lkExprGetAppFnSpec hinv he fun hdP hhd => ?_
  refine UnivTcDefEqDeltaWpBase.liveExprIn_lkObjTagSpec hinv hhd ?_
  dsimp only
  cases hdec : (lkExprAppDecomp eE).1 with
  | const nm ls =>
    rw [hdec] at hhd
    have h4 : (BitVec.ofNat 32 (lkExprTag (LkExpr.const nm ls))) = 4#32 := rfl
    rw [h4, ite_eq_right (by decide : ¬ (4#32 : BitVec 32) ≠ 4#32)]
    refine ⟨cfg.st, cfg.envP, _, by fperm hptrs, ?_⟩
    rw [ite_eq_right cfg.envPNe]
    refine ⟨cfg.rt, cfg.pool, _, hptrs, ?_⟩
    refine liveExprIn_const_ctorGet0 hinv hhd fun nmP hnm => ?_
    dsimp only [lkCps, lkSfEnvFindRtLocalSpec]
    refine msMem_envFindLocal_spec hmBack ⟨_, by fperm hptrs⟩ hnm fun ci hci => ?_
    dsimp only
    by_cases hci0 : ci = 0#64
    · rw [ite_eq_left hci0]; exact hQ 0#64 fun h => absurd rfl h
    · rw [ite_eq_right hci0]
      obtain ⟨ciV, hciLive, hRci, _, _⟩ := hci hci0
      dsimp only [lkCinfoHasValueSpec, lkObjTagSpec]
      cases ciV with
      | defnInfo dv =>
        rcases hciLive with ⟨vp, hcCi, hdv⟩
        obtain ⟨hdr, _, htag, _, _, hmHdr⟩ := liveCtor_sep hinv hcCi
        rw [ite_eq_right (by simp [hcCi.2.1])]
        refine ⟨hdr, _, by fperm hmHdr, ?_⟩
        have ht1 : hdr.tag.setWidth 32 = 1#32 := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.tag.isLt; omega)]; exact htag
        rw [ite_eq_left ht1, ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
        refine liveExprIn_const_ctorGet1 hinv hhd fun usP hus => ?_
        refine ⟨ls.length, liveList_lkListChainAt hinv hus, ?_⟩
        refine liveCInfoIn_lkCinfoNumLParamsSpec hinv (ci := .defnInfo dv) ⟨vp, hcCi, hdv⟩ ?_
        by_cases hlen : BitVec.ofNat 64 ls.length ≠
            BitVec.ofNat 64 (LkConstInfo.defnInfo dv).toConstantVal.levelParams.length
        · rw [ite_eq_left hlen]; exact hQ 0#64 fun h => absurd rfl h
        · rw [ite_eq_right hlen]
          have hfnEq : lkExprGetAppFn eE = .const nm ls := by
            have heEq : eE = (lkExprAppDecomp eE).2.foldl .app (.const nm ls) := by
              rw [← hdec, lkExprAppDecomp_eq]
            rw [heEq, lkExprGetAppFn_foldl_app]; rfl
          exact hQ ci fun _ => ⟨dv, nm, ls, ⟨vp, hcCi, hdv⟩, hRci, hfnEq⟩
      | axInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ | recInfo _ =>
        rcases hciLive with ⟨vp, hcCi, _⟩
        obtain ⟨hdr, _, htag, _, _, hmHdr⟩ := liveCtor_sep hinv hcCi
        rw [ite_eq_right (by simp [hcCi.2.1])]
        refine ⟨hdr, _, by fperm hmHdr, ?_⟩
        have htNe : hdr.tag.setWidth 32 ≠ 1#32 := by
          intro h; have htn := congrArg BitVec.toNat h
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.tag.isLt; omega), htag] at htn
          cases htn
        simp only [htNe, ↓reduceIte, ne_eq, not_true_eq_false]
        split <;> exact hQ 0#64 fun h => absurd rfl h
  | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    split
    · exact hQ 0#64 fun h => absurd rfl h
    · rename_i hEq
      dsimp only [lkExprTag] at hEq
      exact absurd hEq (by decide)

/-! ## 5. Part 3b Discharge (`10` Instantiation / App / Unfold Ops) -/

theorem msMem_instLParams_ok {cfg Ψ H R A F d k e eE ps psL vs vsL m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hps : LiveLpsIn H ps psL) (hRps : RcReachMs cfg.R_env R H ps)
    (hvs : LiveLevelsIn H vs vsL) (hvDb : ∀ v ∈ vsL, v.DepthBounded)
    (hRvs : RcReachMs cfg.R_env R H vs)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_expr_instantiate_lparams" [i64, i64, i64, i64, i64] [i64]
      (cfg.rt, cfg.pool, e, ps, vs, ()) m Q (fun _ _ _ _ => False) := by
  apply (sfMs_has_algExt Ψ).2.1
  refine msMem_algRc_add1 hm fun ext R_loc F_rest hFr hSt hReach hmTZ hRep => ?_
  exact ⟨cfg.M, H, _, ext, F_rest, eE, psL, vsL, hFr, hSt, he, hReach _ hRe,
    hps, hReach _ hRps, hvs, hvDb, hReach _ hRvs, hmTZ,
    fun r H' m' hle hSt' hm' hr =>
      let ⟨hst, hm'⟩ := hRep r H' m' hle hSt' hm'
      hQ r H' m' hst hm' hr⟩

theorem msMem_inst1_ok {cfg Ψ H R A F d k e eE s sE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (he : LiveExprIn H e eE) (_hRe : RcReachMs cfg.R_env R H e)
    (hs : LiveExprIn H s sE) (_hRs : RcReachMs cfg.R_env R H s)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧
        (∀ fid, sE = .fvar fid → lkExprSize rE = lkExprSize eE)) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_expr_instantiate1" [i64, i64, i64] [i64]
      (cfg.rt, e, s, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMs_lift_full (sfFullCompiledTcEnv_algExpr Ψ).hInst1
  refine msMem_algRc_add1 hm fun ext R_loc F_rest hFr hSt _ hmTZ hRep => ?_
  have hMdE := liveExprIn_maxSubMData_le_2p60 hSt.1 hmTZ he
  have hMdS := liveExprIn_mdata_le_2p60 hSt.1 hmTZ hs
  have hMle : lkExprMaxSubMDataDepth eE + lkMDataDepth sE ≤ cfg.M := by
    rcases cfg.mGe with hM0 | hM64
    · have h1 := liveExprIn_maxSubMDataDepth_le hSt.2.2.1 he
      have h2 := (hSt.2.2.1.2.2 _ _ hs).1; omega
    · omega
  exact ⟨cfg.M, cfg.M, H, _, ext, eE, sE, F_rest, Nat.le_refl _, hMle, hFr, hSt, he, hs, hmTZ,
    fun r H' m' hle hSt' hm' hres =>
      let ⟨hst, hm'⟩ := hRep r H' m' hle.to_on hSt' hm'
      hQ r H' m' hst hm' fun hr0 => ⟨eE.instantiatePure 0 [sE] false, hres hr0,
        fun fid hfv => by subst hfv; exact lkExprSize_instPure_fvar fid false eE 0⟩⟩

private theorem msMem_instArr_buf_common {cfg Ψ H R A F d k e eE data capB ptrs start cnt m}
    {g : LkExpr → List LkExpr → LkExpr} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R (bufA A data capB) (bufF data capB ptrs F) d k m)
    (hd0 : data = 0#64 → ptrs = []) (hplen : ptrs.length ≤ 0x01000000)
    (he : LiveExprIn H e eE)
    (hptrs : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R H p)
    (hbound : start.toNat + cnt.toNat ≤ ptrs.length)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r)
        (bufA A data capB) (bufF data capB ptrs F) d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    LkInstArrRcSpec g cfg.rt e cnt (data + start * 8#64) m Q := by
  by_cases hcnt0 : cnt = 0#64
  · refine msMem_algRc_add1 hm fun ext R_loc F_rest hFr hSt _ hmTZ hRep => ?_
    have hMdE := liveExprIn_maxSubMData_le_2p60 hSt.1 hmTZ he
    have hMle : lkExprMaxSubMDataDepth eE + lkListMaxMDataDepth [] ≤ cfg.M := by
      simp only [lkListMaxMDataDepth]
      rcases cfg.mGe with hM0 | hM64
      · have h1 := liveExprIn_maxSubMDataDepth_le hSt.2.2.1 he; omega
      · omega
    have hFr' : LkExtFramed ext (array64 (data + start * 8#64) [] ⋆ F_rest) := by
      rw [array64_nil]; exact fun p c hpc m0 hm0 => hFr p c hpc m0 (by fperm hm0)
    refine ⟨cfg.M, cfg.M, H, _, ext, eE, [], [], F_rest, Nat.le_refl _, hMle, hFr', hSt,
      he, trivial, by subst hcnt0; rfl, by decide, by rw [array64_nil]; fperm hmTZ,
      fun r H' m' hle hSt' hm' hres => ?_⟩
    rw [array64_nil] at hm'
    let ⟨hst, hm'⟩ := hRep r H' m' hle.to_on hSt' (by fperm hm')
    exact hQ r H' m' hst hm' fun hr0 => ⟨g eE [], hres hr0⟩
  · have hcntPos : 0 < cnt.toNat := by
      rcases Nat.eq_zero_or_pos cnt.toNat with h0 | hp
      · exact absurd (BitVec.eq_of_toNat_eq h0) hcnt0
      · exact hp
    have hdNe : data ≠ 0#64 := fun h => by
      have hp := hd0 h; subst hp; simp at hbound; omega
    let slice := (ptrs.drop start.toNat).take cnt.toNat
    have hsliceLen : slice.length = cnt.toNat := by
      dsimp only [slice]; rw [List.length_take, List.length_drop]; omega
    have hsliceSub : ∀ p ∈ slice, p ∈ ptrs := fun p hp =>
      List.mem_of_mem_drop (List.mem_of_mem_take hp)
    obtain ⟨es, hesLive, hesLen⟩ :=
      liveExprList_of_all (fun p hp => let ⟨aE, ha, _⟩ := hptrs p (hsliceSub p hp); ⟨aE, ha⟩)
    rcases hm with ⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd,
      hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
      hngIdx, hmem⟩
    have hSt := ms_to_algRc (cfg := cfg) hwf hnd hmd hmpz hmpzB hcsSz hrc hLive
    have hExtFr := ms_extFramed (cfg := cfg) (Ψ := Ψ) (H := H) (dyn := dyn) (ngPfx := ngPfx)
      (ngIdx := ngIdx) hFr hcsWf
    rw [bufF, ite_eq_right hdNe] at hmF
    obtain ⟨mV, mB0, huF, hdF, hmV, hmB0⟩ := sep_iff.mp hmF
    unfold u64VecMem at hmV
    obtain ⟨mArr, mTail, huV, hdV, hmArr, hmTail⟩ := sep_iff.mp hmV
    obtain ⟨mSlice, mOut, huArr, hdArr, hmSlice, _⟩ :=
      array64_extract_slice_3b hplen hbound hmArr
    have hmF_decomp : (array64 (data + start * 8#64) slice ⋆ Eq (mOut ∪ mTail ∪ mB0)) mF := by
      have h1 : (array64 (data + start * 8#64) slice ⋆ Eq mOut) mArr :=
        sep_iff.mpr ⟨mSlice, mOut, huArr.symm, hdArr, hmSlice, rfl⟩
      have h2 : ((array64 (data + start * 8#64) slice ⋆ Eq mOut) ⋆ Eq mTail) mV :=
        sep_iff.mpr ⟨mArr, mTail, huV, hdV, h1, rfl⟩
      have h3 : (((array64 (data + start * 8#64) slice ⋆ Eq mOut) ⋆ Eq mTail) ⋆ Eq mB0) mF :=
        sep_iff.mpr ⟨mV, mB0, huF, hdF, h2, rfl⟩
      have h4 : (array64 (data + start * 8#64) slice ⋆ ((Eq mOut ⋆ Eq mTail) ⋆ Eq mB0)) mF := by
        fperm h3
      obtain ⟨ma, mb, hu, hd, hma, hmb⟩ := sep_iff.mp h4
      obtain ⟨m12, _, hu12, _, hm12, rfl⟩ := sep_iff.mp hmb
      obtain ⟨_, _, hu1, _, rfl, rfl⟩ := sep_iff.mp hm12
      subst hu1; subst hu12
      exact sep_iff.mpr ⟨ma, mOut ∪ mTail ∪ mB0, hu, hd, hma, rfl⟩
    let Rest0 : Mem 64 → Prop :=
      lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.hooks cfg.natMax ⋆
      cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
      cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
      cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆ SfMemSafeHooksMem cfg Ψ
    let Core := msRestMem cfg Ψ H dyn cs ngPfx ngIdx (Eq (mOut ∪ mTail ∪ mB0))
    have hmU : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive
        (bufA A data capB)) ⋆ array64 (data + start * 8#64) slice ⋆ Core) m := by
      have h0 : (Eq mF ⋆ (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
          (allocMapUnion cs.bufLive (bufA A data capB)) ⋆ Rest0)) m := by
        dsimp only [Rest0]; fperm hmem
      have h1 := sep_mono (P := Eq mF) (fun _ h => h ▸ hmF_decomp) h0
      dsimp only [Core, Rest0, msRestMem] at h1 ⊢; fperm h1
    have hBackRest : ∀ m0, (array64 (data + start * 8#64) slice ⋆ Core) m0 →
        msRestMem cfg Ψ H dyn cs ngPfx ngIdx (Eq mF) m0 := by
      intro m0 hm0
      have h1 : ((array64 (data + start * 8#64) slice ⋆ Eq (mOut ∪ mTail ∪ mB0)) ⋆ Rest0) m0 := by
        dsimp only [Core, Rest0, msRestMem] at hm0 ⊢; fperm hm0
      have h2 := sep_mono (P' := Eq mF) (fun m' hm' => by
        obtain ⟨ma, mb, hu, _, hma, hmb⟩ := sep_iff.mp hm'
        have hmaEq : ma = mSlice := array64_det_3b hma hmSlice
        subst hmb; rw [hmaEq] at hu
        obtain ⟨ma0, mb0, hu0, _, hma0, hmb0⟩ := sep_iff.mp hmF_decomp
        have hma0Eq : ma0 = mSlice := array64_det_3b hma0 hmSlice
        subst hmb0; rw [hma0Eq] at hu0
        exact hu0.symm.trans hu) h1
      dsimp only [Rest0, msRestMem] at h2 ⊢; fperm h2
    have hFr' : LkExtFramed (allocMapUnion cs.bufLive (bufA A data capB))
        (array64 (data + start * 8#64) slice ⋆ Core) :=
      fun q c hqc m0 hm0 => hExtFr q c hqc m0 (hBackRest m0 hm0)
    have hMdE := liveExprIn_maxSubMData_le_2p60 hSt.1 (by fperm hmU) he
    have hMdS := liveExprList_maxMData_le_2p60 hSt.1 (by fperm hmU) hesLive
    have hMle : lkExprMaxSubMDataDepth eE + lkListMaxMDataDepth es ≤ cfg.M := by
      rcases cfg.mGe with hM0 | hM64
      · have h1 := liveExprIn_maxSubMDataDepth_le hSt.2.2.1 he
        have h2 := liveExprList_maxMData_le_M (fun _ _ h => (hSt.2.2.1.2.2 _ _ h).1) hesLive
        omega
      · omega
    refine ⟨cfg.M, cfg.M, H, _, allocMapUnion cs.bufLive (bufA A data capB), eE, es, slice, Core,
      Nat.le_refl _, hMle, hFr', hSt, he, hesLive, hesLen.trans hsliceLen, by omega, hmU,
      fun r H' m' hle hSt' hm' hres => ?_⟩
    have hm'Back : (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty
        (allocMapUnion cs.bufLive (bufA A data capB)) ⋆
        msRestMem cfg Ψ H dyn cs ngPfx ngIdx (Eq mF)) m' :=
      sep_mono_r hBackRest (by fperm hm')
    have hst : MsStep cfg.R_env R H H' := msStep_of_heapLe hle
    have hmRep := ms_repack_algRc (R' := if r = 0#64 then R else rcAdd1 R r)
      hFr hdisj hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx hle.to_on
      (ms_rcAdd1_ite_eq (msLocRc dyn cs R_pin ngPfx) cfg.R_env R r ▸ hSt') hm'Back
    have hmF' : bufF data capB ptrs F mF := by
      rw [bufF, ite_eq_right hdNe]
      exact sep_iff.mpr ⟨mV, mB0, huF, hdF, sep_iff.mpr ⟨mArr, mTail, huV, hdV, hmArr, hmTail⟩,
        hmB0⟩
    exact hQ r H' m' hst ⟨mF, hmF', hAF, hmRep⟩ fun hr0 => ⟨g eE es, hres hr0⟩

theorem msMem_inst_buf_ok {cfg Ψ H R A F d k e eE data capB ptrs start cnt m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R (bufA A data capB) (bufF data capB ptrs F) d k m)
    (hd0 : data = 0#64 → ptrs = []) (hplen : ptrs.length ≤ 0x01000000)
    (he : LiveExprIn H e eE) (_hRe : RcReachMs cfg.R_env R H e)
    (hptrs : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R H p)
    (hbound : start.toNat + cnt.toNat ≤ ptrs.length)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r)
        (bufA A data capB) (bufF data capB ptrs F) d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_expr_instantiate" [i64, i64, i64, i64] [i64]
      (cfg.rt, e, cnt, data + start * 8#64, ()) m Q (fun _ _ _ _ => False) :=
  sfMs_lift_full (sfFullCompiledTcEnv_algExpr Ψ).hInst _ _ _ _
    (msMem_instArr_buf_common hm hd0 hplen he hptrs hbound hQ)

theorem msMem_instRev_buf_ok {cfg Ψ H R A F d k e eE data capB ptrs start cnt m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R (bufA A data capB) (bufF data capB ptrs F) d k m)
    (hd0 : data = 0#64 → ptrs = []) (hplen : ptrs.length ≤ 0x01000000)
    (he : LiveExprIn H e eE) (_hRe : RcReachMs cfg.R_env R H e)
    (hptrs : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R H p)
    (hbound : start.toNat + cnt.toNat ≤ ptrs.length)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r)
        (bufA A data capB) (bufF data capB ptrs F) d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_expr_instantiate_rev" [i64, i64, i64, i64] [i64]
      (cfg.rt, e, cnt, data + start * 8#64, ()) m Q (fun _ _ _ _ => False) :=
  sfMs_lift_full (sfFullCompiledTcEnv_algExpr Ψ).hInstRev _ _ _ _
    (msMem_instArr_buf_common hm hd0 hplen he hptrs hbound hQ)

theorem msMem_instRev_objVec_ok {cfg Ψ H R A_base F_base A F d k e eE data sz cap capB ptrs m}
    {Q : Post [i64]}
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F)
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hptrs : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R H p)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_expr_instantiate_rev" [i64, i64, i64, i64] [i64]
      (cfg.rt, e, sz, data, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨hA, hF, hd0, hplen⟩ := objVecTok_to_buf htok
  subst hA; subst hF
  have haddr : data + 0#64 * 8#64 = data := by simp
  rw [← haddr]
  exact msMem_instRev_buf_ok hm hd0 hplen he hRe hptrs
    (by have := htok.1; simp [this]) hQ

theorem msMem_cheapBeta_ok {cfg Ψ H R A F d k e eE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (he : LiveExprIn H e eE) (_hRe : RcReachMs cfg.R_env R H e)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_expr_cheap_beta_reduce" [i64, i64] [i64]
      (cfg.rt, e, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMs_lift_full (sfFullCompiledTcEnv_algExpr Ψ).hCheapBeta
  refine msMem_algRc_add1 hm fun ext R_loc F_rest hFr hSt _ hmTZ hRep => ?_
  have hAppLt := liveExprIn_appNumArgs_lt_2p61 hSt.1 hmTZ he
  exact ⟨cfg.M, H, _, ext, eE, F_rest, hFr, hSt, he, hAppLt, hmTZ,
    fun r H' m' hle hSt' hm' hres =>
      let ⟨hst, hm'⟩ := hRep r H' m' hle.to_on hSt' hm'
      hQ r H' m' hst hm' fun hr0 => ⟨lkExprCheapBetaReduce eE, hres hr0⟩⟩

theorem msMem_applyRevArgs_ok {cfg Ψ H R A F d k fn fnE data capB ptrs cnt m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H (rcAdd1 R fn)
      (bufA A data capB) (bufF data capB ptrs F) d k m)
    (hd0 : data = 0#64 → ptrs = []) (hplen : ptrs.length ≤ 0x01000000)
    (hfn : LiveExprIn H fn fnE)
    (hptrs : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R H p)
    (hcnt : cnt.toNat ≤ ptrs.length)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r)
        (bufA A data capB) (bufF data capB ptrs F) d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_apply_rev_args" [i64, i64, i64, i64] [i64]
      (cfg.rt, fn, data, cnt, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMs_has_applyRevArgs Ψ
  exact ⟨by omega, ms_applyRevArgs_loop hm hd0 hplen hfn hptrs cnt.toNat hcnt hQ⟩

theorem msMem_mkAppSlice_buf_ok {cfg Ψ H R A F d k fn fnE data capB ptrs start cnt m}
    {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H (rcAdd1 R fn)
      (bufA A data capB) (bufF data capB ptrs F) d k m)
    (hd0 : data = 0#64 → ptrs = []) (hplen : ptrs.length ≤ 0x01000000)
    (hfn : LiveExprIn H fn fnE)
    (hptrs : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R H p)
    (hbound : start.toNat + cnt.toNat ≤ ptrs.length)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r)
        (bufA A data capB) (bufF data capB ptrs F) d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_tc_mk_app_slice" [i64, i64, i64, i64, i64] [i64]
      (cfg.rt, fn, data, start, cnt, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMs_lift_full (sfFullCompiledTcEnv_algExpr Ψ).hMkAppSlice
  by_cases hcnt0 : cnt = 0#64
  · subst hcnt0
    dsimp only [lkTcMkAppSliceExtSpec, lkTcMkAppSliceExtLoop]
    refine ⟨by omega, ?_⟩
    exact hQ fn H m (msStep_refl cfg.R_env R H)
      (by rw [ite_eq_right (liveExprIn_ne_zero hfn)]; exact hm) fun _ => ⟨fnE, hfn⟩
  · have hcntPos : 0 < cnt.toNat := by
      rcases Nat.eq_zero_or_pos cnt.toNat with h0 | hp
      · exact absurd (BitVec.eq_of_toNat_eq h0) hcnt0
      · exact hp
    have hdNe : data ≠ 0#64 := fun h => by
      have hp := hd0 h; subst hp; simp at hbound; omega
    obtain ⟨argEs, hargLive, hargLen⟩ :=
      liveExprList_of_all (fun p hp => let ⟨aE, ha, _⟩ := hptrs p hp; ⟨aE, ha⟩)
    rcases hm with ⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd,
      hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
      hngIdx, hmem⟩
    have hSt := ms_to_algRc (cfg := cfg) hwf hnd hmd hmpz hmpzB hcsSz hrc hLive
    have hExtFr := ms_extFramed (cfg := cfg) (Ψ := Ψ) (H := H) (dyn := dyn) (ngPfx := ngPfx)
      (ngIdx := ngIdx) hFr hcsWf
    have hLiveSub : ∀ p,
        rcSupp (fun q => msLocRc dyn cs R_pin ngPfx q + rcFull cfg.R_env R q) p →
        LkLiveObjAtH H p := fun p hp =>
      hLive p (by
        unfold rcSupp msLocRc rcFull at hp
        unfold rcSupp rcFull rcAdd1
        dsimp only at hp ⊢; omega)
    rw [bufF, ite_eq_right hdNe] at hmF
    obtain ⟨mV, mB0, huF, hdF, hmV, hmB0⟩ := sep_iff.mp hmF
    unfold u64VecMem at hmV
    obtain ⟨mArr, mTail, huV, hdV, hmArr, hmTail⟩ := sep_iff.mp hmV
    have hmF_eq : (array64 data ptrs ⋆ Eq (mTail ∪ mB0)) mF := by
      have h1 : ((array64 data ptrs ⋆ Eq mTail) ⋆ Eq mB0) mF :=
        sep_iff.mpr ⟨mV, mB0, huF, hdF, sep_iff.mpr ⟨mArr, mTail, huV, hdV, hmArr, rfl⟩, rfl⟩
      have h2 : (array64 data ptrs ⋆ (Eq mTail ⋆ Eq mB0)) mF := by fperm h1
      obtain ⟨ma, mb, hu, hd, hma, hmb⟩ := sep_iff.mp h2
      obtain ⟨_, _, hut, _, rfl, rfl⟩ := sep_iff.mp hmb
      subst hut
      exact sep_iff.mpr ⟨ma, mTail ∪ mB0, hu, hd, hma, rfl⟩
    let Rest0 : Mem 64 → Prop :=
      lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.hooks cfg.natMax ⋆
      cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
      cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
      cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆ SfMemSafeHooksMem cfg Ψ
    let Core := msRestMem cfg Ψ H dyn cs ngPfx ngIdx (Eq (mTail ∪ mB0))
    have hmU : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive
        (bufA A data capB)) ⋆ array64 data ptrs ⋆ Core) m := by
      have h0 : (Eq mF ⋆ (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
          (allocMapUnion cs.bufLive (bufA A data capB)) ⋆ Rest0)) m := by
        dsimp only [Rest0]; fperm hmem
      have h1 := sep_mono (P := Eq mF) (fun _ h => h ▸ hmF_eq) h0
      dsimp only [Core, Rest0, msRestMem] at h1 ⊢; fperm h1
    have hBackRest : ∀ m0, (array64 data ptrs ⋆ Core) m0 →
        msRestMem cfg Ψ H dyn cs ngPfx ngIdx (Eq mF) m0 := by
      intro m0 hm0
      have h1 : ((array64 data ptrs ⋆ Eq (mTail ∪ mB0)) ⋆ Rest0) m0 := by
        dsimp only [Core, Rest0, msRestMem] at hm0 ⊢; fperm hm0
      have h2 := sep_mono (P' := Eq mF) (fun m' hm' => by
        obtain ⟨ma, mb, hu, _, hma, hmb⟩ := sep_iff.mp hm'
        have hmaEq : ma = mArr := array64_det_3b hma hmArr
        subst hmb; rw [hmaEq] at hu
        obtain ⟨ma0, mb0, hu0, _, hma0, hmb0⟩ := sep_iff.mp hmF_eq
        have hma0Eq : ma0 = mArr := array64_det_3b hma0 hmArr
        subst hmb0; rw [hma0Eq] at hu0
        exact hu0.symm.trans hu) h1
      dsimp only [Rest0, msRestMem] at h2 ⊢; fperm h2
    have hFr' : LkExtFramed (allocMapUnion cs.bufLive (bufA A data capB))
        (array64 data ptrs ⋆ Core) :=
      fun q c hqc m0 hm0 => hExtFr q c hqc m0 (hBackRest m0 hm0)
    have hEq : (fun p => msLocRc dyn cs R_pin ngPfx p + rcFull cfg.R_env (rcAdd1 R fn) p) =
        rcAdd1 (fun p => msLocRc dyn cs R_pin ngPfx p + rcFull cfg.R_env R p) fn := by
      funext p; simp only [rcAdd1, rcFull]; omega
    have hargs : ∀ (i : Nat) (hi : i < ptrs.length),
        LiveExprIn H ptrs[i] (argEs[i]'(hargLen.symm ▸ hi)) := by
      suffices ∀ (ps : List (BitVec 64)) (es : List LkExpr),
          LkExprListLiveBvr H es ps → (hl : es.length = ps.length) →
          ∀ (i : Nat) (hi : i < ps.length), LiveExprIn H ps[i] (es[i]'(hl.symm ▸ hi)) from
        this ptrs argEs hargLive hargLen
      intro ps; induction ps with
      | nil => intro _ _ _ i hi; exact absurd hi (Nat.not_lt_zero _)
      | cons p ps ih =>
        intro es hlive hl i hi
        cases es with
        | nil => simp at hl
        | cons e es =>
          cases i with
          | zero => exact hlive.1
          | succ j => exact ih es hlive.2 (Nat.succ.inj hl) j (Nat.lt_of_succ_lt_succ hi)
    refine lkAlgRc_tc_mk_app_slice (X := fun _ _ _ _ => False) hFr' (hEq ▸ hSt) hfn
      hargLen.symm hargs hbound (by omega) hmU fun r H' m' hle hSt' hm' hres => ?_
    have hm'Back : (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty
        (allocMapUnion cs.bufLive (bufA A data capB)) ⋆
        msRestMem cfg Ψ H dyn cs ngPfx ngIdx (Eq mF)) m' :=
      sep_mono_r hBackRest (by fperm hm')
    have hst : MsStep cfg.R_env R H H' := ms_msStep_of_totLeOn hle
    have hmRep := ms_repack_algRc (R' := if r = 0#64 then R else rcAdd1 R r)
      hFr hdisj hnd hLiveSub hcsWf hfl herr0 hlen hch hlp hng hngIdx hle
      (ms_rcAdd1_ite_eq (msLocRc dyn cs R_pin ngPfx) cfg.R_env R r ▸ hSt') hm'Back
    have hmF' : bufF data capB ptrs F mF := by
      rw [bufF, ite_eq_right hdNe]
      exact sep_iff.mpr ⟨mV, mB0, huF, hdF, sep_iff.mpr ⟨mArr, mTail, huV, hdV, hmArr, hmTail⟩,
        hmB0⟩
    exact hQ r H' m' hst ⟨mF, hmF', hAF, hmRep⟩ fun hr0 => ⟨_, (hres hr0).2⟩

theorem msMem_mkAppSlice_objVec_ok {cfg Ψ H R A_base F_base A F d k fn fnE data sz cap capB ptrs m}
    {Q : Post [i64]}
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F)
    (hm : SfTcMemSafeInvAtMem cfg Ψ H (rcAdd1 R fn) A F d k m)
    (hfn : LiveExprIn H fn fnE)
    (hptrs : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R H p)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_tc_mk_app_slice" [i64, i64, i64, i64, i64] [i64]
      (cfg.rt, fn, data, 0#64, sz, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨hA, hF, hd0, hplen⟩ := objVecTok_to_buf htok
  subst hA; subst hF
  exact msMem_mkAppSlice_buf_ok hm hd0 hplen hfn hptrs (by have := htok.1; simp [this]) hQ

private theorem msMem_unfoldCore_spec {cfg Ψ H R A F d k e eE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfMsUnfoldCoreSpec (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := msMem_to_liveHeapInv hm
  dsimp only [sfMsUnfoldCoreSpec, lkTcUnfoldCoreLiveSpec, lkCps]
  refine UnivTcDefEqDeltaWpBase.liveExprIn_lkObjTagSpec hinv he ?_
  dsimp only
  cases eE with
  | const nm us =>
    have h4 : BitVec.ofNat 32 (lkExprTag (LkExpr.const nm us)) = 4#32 := rfl
    rw [h4, ite_eq_right (by decide : ¬ (4#32 : BitVec 32) ≠ 4#32)]
    refine msMem_isDelta_spec hm he fun ci hci => ?_
    dsimp only
    by_cases hci0 : ci = 0#64
    · rw [ite_eq_left hci0]
      exact hQ 0#64 H m (msStep_refl cfg.R_env R H) (by rw [ite_eq_left rfl]; exact hm)
        fun h => absurd rfl h
    · rw [ite_eq_right hci0]
      obtain ⟨dv, _, _, hciLive, hRci, _⟩ := hci hci0
      have hptrs : ∃ Rp, (cell64 cfg.tc cfg.st ⋆ cell64 cfg.st cfg.rt ⋆
          cell64 (cfg.st + 8#64) cfg.pool ⋆ Rp) m := by
        rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, hmem⟩
        unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
      obtain ⟨Rp, hptrs⟩ := hptrs
      refine ⟨cfg.st, cfg.rt, cfg.pool, Rp, hptrs, ?_⟩
      rcases he with ⟨nmp, usp, hcE, hnmE, husE, husDb⟩
      have heBack : LiveExprIn H e (.const nm us) := ⟨nmp, usp, hcE, hnmE, husE, husDb⟩
      have hRus : RcReachMs cfg.R_env R H usp := rcReachMs_child_ctor hRe hcE (by simp)
      refine liveCtor_ctorGetSpec hinv hcE (i := 1) (by simp) (by decide) ?_
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      obtain ⟨valp, lpsp, hval, hRval, hlps, hRlps, hValSpec, hLpsSpec⟩ :=
        msMem_cinfo_defn_val_lps hm hciLive hRci
      by_cases husSc : (usp &&& 1#64) = 0#64
      · rw [ite_eq_left husSc]
        obtain ⟨mF, hmF, hAF, hmAt⟩ := hm
        have hmMem : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m := ⟨mF, hmF, hAF, hmAt⟩
        refine ms_syncEnv_spec hmAt ?_
        have hslot : SfCacheSlot.unfold.addr cfg.st = cfg.st + 136#64 := rfl
        rw [← hslot]
        refine ms_mapFind_spec hmAt heBack fun hit m4 hm4 hhit => ?_
        dsimp only
        have hm4Mem : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m4 := ⟨mF, hmF, hAF, hm4⟩
        by_cases hh2 : hit = 2#64
        · rw [ite_eq_left hh2]
          exact ms_setErr0_spec hm4Mem fun H5 m5 hext5 hm5 =>
            hQ 0#64 H5 m5 (msStep_of_heapExt hext5) (by rw [ite_eq_left rfl]; exact hm5)
              fun h => absurd rfl h
        · rw [ite_eq_right hh2]
          by_cases hh0 : hit ≠ 0#64
          · rw [ite_eq_left hh0]
            obtain ⟨rE, hrLive⟩ := hhit hh0 hh2
            refine ms_lk_inc_spec hm4 (liveExprIn_liveObjAtH hrLive) fun m5 hext hm5 =>
              hQ hit (H.incAtN hit 1) m5 (msStep_of_heapExt hext)
                (by rw [ite_eq_right hh0]; exact ⟨mF, hmF, hAF, hm5⟩)
                fun _ => ⟨rE, liveExprIn_mono hext.1 hrLive⟩
          · rw [ite_eq_right hh0]
            obtain ⟨valp4, lpsp4, hval4, hRval4, hlps4, hRlps4, hValSpec4, hLpsSpec4⟩ :=
              msMem_cinfo_defn_val_lps hm4Mem hciLive hRci
            refine hValSpec4 (hLpsSpec4 ?_)
            refine msMem_algRc_add1 hm4Mem fun ext R_loc F_rest hFr hSt hReach hmTZ hRep => ?_
            have hLiveR : ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H q := fun q hq =>
              hSt.2.2.2.2.2.2.2 q (by simp only [rcSupp, rcFull] at hq ⊢; omega)
            refine ⟨cfg.M, H, _, ext, F_rest, dv.value, dv.toConstantVal.levelParams, us,
              hFr, hSt, hval4, hReach _ hRval4, hlps4, hReach _ hRlps4, husE, husDb,
              hReach _ hRus, hmTZ, fun res H7 m7 hle7 hSt7 hm7 hres7 => ?_⟩
            obtain ⟨hst7, hm7Mem⟩ := hRep res H7 m7 hle7 hSt7 hm7
            dsimp only
            by_cases hres0 : res = 0#64
            · rw [ite_eq_left hres0]
              rw [ite_eq_left hres0] at hm7Mem
              exact ms_setErr0_spec hm7Mem fun H8 m8 hext8 hm8 =>
                hQ 0#64 H8 m8 (msStep_trans hSt.2.1 hLiveR hst7 (msStep_of_heapExt hext8))
                  (by rw [ite_eq_left rfl]; exact hm8) fun h => absurd rfl h
            · rw [ite_eq_right hres0]
              rw [ite_eq_right hres0] at hm7Mem
              obtain ⟨resE, hresLive⟩ := hres7 hres0
              have he7 : LiveExprIn H7 e (.const nm us) :=
                liveExprIn_msStep hst7 hRe heBack
              obtain ⟨mF7, hmF7, hAF7, hm7At⟩ := hm7Mem
              refine ms_mapInsert_spec hm7At he7 hresLive fun ins H8 m8 hst8 hm8At => ?_
              have hm8Mem : SfTcMemSafeInvAtMem cfg Ψ H8 (rcAdd1 R res) A F d k m8 :=
                ⟨mF7, hmF7, hAF7, hm8At⟩
              have hst78 : MsStep cfg.R_env R H H8 :=
                msStep_trans hSt.2.1 hLiveR hst7 (msStep_weaken_add1 hst8)
              dsimp only
              by_cases hins2 : ins = 2#32
              · rw [ite_eq_left hins2]
                refine msMem_algRc_consume (R := R) (fun p => by unfold rcAdd1; omega) hm8Mem
                  fun ext8 R_loc8 F_rest8 hFr8 hSt8 _ hmTZ8 hRep8 => ?_
                have hEq8 : (fun p => R_loc8 p + rcFull cfg.R_env (rcAdd1 R res) p) =
                    rcAdd1 (fun p => R_loc8 p + rcFull cfg.R_env R p) res := by
                  funext p; simp only [rcAdd1, rcFull]; omega
                refine lkAlgRc_dec (X := fun _ _ _ _ => False) hFr8 (hEq8 ▸ hSt8) hmTZ8
                  fun _ H9 m9 hle9 hSt9 hm9 => ?_
                obtain ⟨hst9, hm9Mem⟩ := hRep8 0#64 H9 m9 hle9 (by rw [ite_eq_left rfl]; exact hSt9)
                  hm9
                rw [ite_eq_left rfl] at hm9Mem
                exact ms_setErr0_spec hm9Mem fun H10 m10 hext10 hm10 =>
                  hQ 0#64 H10 m10
                    (msStep_trans hSt.2.1 hLiveR (msStep_trans hSt.2.1 hLiveR hst78 hst9)
                      (msStep_of_heapExt hext10))
                    (by rw [ite_eq_left rfl]; exact hm10) fun h => absurd rfl h
              · rw [ite_eq_right hins2]
                have hresLive8 : LiveExprIn H8 res resE :=
                  liveExprIn_msStep hst8 (rcReachMs_self_add1 cfg.R_env R H7 res) hresLive
                exact hQ res H8 m8 hst78 (by rw [ite_eq_right hres0]; exact hm8Mem)
                  fun _ => ⟨resE, hresLive8⟩
      · rw [ite_eq_right husSc]
        refine hValSpec ?_
        obtain ⟨mF, hmF, hAF, hmAt⟩ := hm
        have hvalNe : valp ≠ 0#64 := liveExprIn_ne_zero hval
        refine ms_lk_inc_spec hmAt (liveExprIn_liveObjAtH hval) fun m5 hext hm5 =>
          hQ valp (H.incAtN valp 1) m5 (msStep_of_heapExt hext)
            (by rw [ite_eq_right hvalNe]; exact ⟨mF, hmF, hAF, hm5⟩)
            fun _ => ⟨dv.value, liveExprIn_mono hext.1 hval⟩
  | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    split
    · exact hQ 0#64 H m (msStep_refl cfg.R_env R H) (by rw [ite_eq_left rfl]; exact hm)
        fun h => absurd rfl h
    · rename_i hEq
      dsimp only [lkExprTag] at hEq
      exact absurd hEq (by decide)

private theorem liveExpr_appSpine_revArgs_3b {rt : BitVec 64} {R_env R : BitVec 64 → Nat}
    {H : LkHeapMap} {mSp : Mem 64} (hinv : LkLiveHeapInv rt H mSp) :
    ∀ {e : BitVec 64} {eE : LkExpr},
      LiveExprIn H e eE → RcReachMs R_env R H e →
      ∃ (hd : BitVec 64) (hdE : LkExpr) (revArgs : List (BitVec 64)),
        revArgs.length = lkExprAppNumArgs eE ∧
        lkAppRevArgsMem mSp e hd revArgs ∧
        LiveExprIn H hd hdE ∧ RcReachMs R_env R H hd ∧
        (∀ p ∈ revArgs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env R H p)
  | e, .app fE aE, ⟨fp, ap, hc, hf, ha⟩, hRe => by
    have hRf : RcReachMs R_env R H fp := rcReachMs_child_ctor hRe hc (by simp)
    have hRa : RcReachMs R_env R H ap := rcReachMs_child_ctor hRe hc (by simp)
    obtain ⟨hd, hdE, rest, hlen, hsp, hhd, hRhd, hall⟩ :=
      liveExpr_appSpine_revArgs_3b hinv hf hRf
    obtain ⟨_, _, _, _, _, hmC⟩ := liveCtor_sep hinv hc
    rw [array64_cons, array64_cons, array64_nil,
      show e + 8#64 + 8 = e + 16#64 by rw [BitVec.add_assoc]; rfl] at hmC
    refine ⟨hd, hdE, ap :: rest, by simp [lkExprAppNumArgs, hlen],
      ⟨fp, _, _, by fperm hmC, by fperm hmC, hsp⟩, hhd, hRhd, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | htl
    · exact ⟨aE, ha, hRa⟩
    · exact hall p htl
  | e, .bvar i, he, hRe => ⟨e, .bvar i, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .fvar id, he, hRe => ⟨e, .fvar id, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .mvar id, he, hRe => ⟨e, .mvar id, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .sort u, he, hRe => ⟨e, .sort u, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .const nm us, he, hRe => ⟨e, .const nm us, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .lam nm d b bi, he, hRe => ⟨e, .lam nm d b bi, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .forallE nm d b bi, he, hRe =>
    ⟨e, .forallE nm d b bi, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .letE nm t v b nd, he, hRe =>
    ⟨e, .letE nm t v b nd, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .lit l, he, hRe => ⟨e, .lit l, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .mdata md c, he, hRe => ⟨e, .mdata md c, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .proj sn idx c, he, hRe => ⟨e, .proj sn idx c, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩

private theorem mem_union_3b {m1 m2 : Mem 64} {q : BitVec 64} :
    q ∈ m1 ∪ m2 ↔ q ∈ m1 ∨ q ∈ m2 := by
  simp only [Std.ExtHashMap.mem_iff_contains, Std.ExtHashMap.contains_union, Bool.or_eq_true]

private theorem array64_dom_eq_3b : ∀ {p : BitVec 64} {xs ys : List (BitVec 64)} {m1 m2 : Mem 64},
    xs.length = ys.length → array64 p xs m1 → array64 p ys m2 → ∀ q, q ∈ m1 ↔ q ∈ m2
  | _, [], [], _, _, _, h1, h2, _ => by
    simp only [array64_nil] at h1 h2; rw [emp_iff.mp h1, emp_iff.mp h2]
  | p, _ :: xs, _ :: ys, _, _, hlen, h1, h2, q => by
    simp only [array64_cons] at h1 h2
    obtain ⟨a1, b1, rfl, _, ha1, hb1⟩ := sep_iff.mp h1
    obtain ⟨a2, b2, rfl, _, ha2, hb2⟩ := sep_iff.mp h2
    have hcell : ∀ r, r ∈ a1 ↔ r ∈ a2 := fun r => by
      have e1 : a1 = (scalarToBytes i64 _).At p := ha1.symm
      have e2 : a2 = (scalarToBytes i64 _).At p := ha2.symm
      rw [e1, e2, mem_At_iff, mem_At_iff, scalarToBytes_length, scalarToBytes_length]
    have htl := array64_dom_eq_3b (Nat.succ.inj hlen) hb1 hb2
    change q ∈ a1 ∪ b1 ↔ q ∈ a2 ∪ b2
    rw [mem_union_3b, mem_union_3b, hcell q, htl q]
  | _, [], _ :: _, _, _, hlen, _, _, _ | _, _ :: _, [], _, _, hlen, _, _, _ => by simp at hlen

private theorem ms_u64VecFillRev_reach_3b {cfg Ψ H R R_src A F d k e eE data capB old n m}
    {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R (bufA A data capB) (bufF data capB old F) d k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R_src H e)
    (hd0 : data ≠ 0#64) (hold : old.length = n.toNat)
    (hnApp : n.toNat = lkExprAppNumArgs eE) (hnLe : n.toNat ≤ 0x01000000)
    (hQ : ∀ hd hdE ptrs m', ptrs.length = n.toNat →
      LiveExprIn H hd hdE → RcReachMs cfg.R_env R_src H hd →
      (∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R_src H p) →
      SfTcMemSafeInvAtMem cfg Ψ H R (bufA A data capB) (bufF data capB ptrs F) d k m' →
      Q (hd, ()) m') :
    lkTcU64VecFillRevSpec (e, data, n, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd,
    hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
    hngIdx, hmem⟩
  rw [bufF, ite_eq_right hd0] at hmF
  obtain ⟨mV, mB0, huF, hdF, hmV, hmB0⟩ := sep_iff.mp hmF
  unfold u64VecMem at hmV
  obtain ⟨mArr, mTail, huV, hdV, hmArr, hmTail⟩ := sep_iff.mp hmV
  let Core : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive (bufA A data capB)) ⋆
    lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.hooks cfg.natMax ⋆
    cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
    cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
    cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆ SfMemSafeHooksMem cfg Ψ
  have hmCoreF : (Eq mF ⋆ Core) m := by dsimp only [Core]; fperm hmem
  have hmF3 : ((Eq mArr ⋆ Eq mTail) ⋆ Eq mB0) mF :=
    sep_iff.mpr ⟨mV, mB0, huF, hdF, sep_iff.mpr ⟨mArr, mTail, huV, hdV, rfl, rfl⟩, rfl⟩
  have hmAll3 : (Eq mArr ⋆ (Eq mTail ⋆ Eq mB0 ⋆ Core)) m := by
    have h0 := sep_mono (P := Eq mF) (fun _ h => h ▸ hmF3) hmCoreF; fperm h0
  obtain ⟨mArr0, mSp, huSp, hdSp, hmArr0, hmSp⟩ := sep_iff.mp hmAll3
  have hmArr0Eq : mArr0 = mArr := hmArr0.symm; subst hmArr0Eq
  have hinvSp : LkLiveHeapInv cfg.rt H mSp :=
    lkTwoZoneExt_to_liveHeapInv (by dsimp only [Core] at hmSp; fperm hmSp) hcsSz
  obtain ⟨hd, hdE, revArgs, hrevLen, hsp, hhd, hRhd, hall⟩ :=
    liveExpr_appSpine_revArgs_3b hinvSp he hRe
  have hmSplit : (array64 data old ⋆ Eq mSp) m :=
    sep_iff.mpr ⟨mArr0, mSp, huSp, hdSp, hmArr, rfl⟩
  dsimp only [lkTcU64VecFillRevSpec]
  refine ⟨hd, revArgs, old, mSp, fun _ => True, hrevLen.trans hnApp.symm, hold, by omega, hsp,
    trivial, hmSplit, fun m' hm' => ?_⟩
  obtain ⟨mArr', mSp', hu', hd', hmArr', hmSp'⟩ := sep_iff.mp hm'
  have hmSpEq : mSp' = mSp := hmSp'.symm; subst hmSpEq
  have hdomArr := array64_dom_eq_3b (hold.trans (hrevLen.trans hnApp.symm).symm) hmArr hmArr'
  have hm'3 : (((Eq mArr' ⋆ Eq mTail) ⋆ Eq mB0) ⋆ Core) m' := by
    have h0 : (Eq mArr' ⋆ (Eq mTail ⋆ Eq mB0 ⋆ Core)) m' :=
      sep_iff.mpr ⟨mArr', mSp', hu', hd', rfl, hmSp⟩
    fperm h0
  obtain ⟨mFNew, mCore', huNew, hdNew, hmFNew, hmCore'⟩ := sep_iff.mp hm'3
  obtain ⟨mVNew, mB0', huF', hdF', hmVNew, hmB0'⟩ := sep_iff.mp hmFNew
  have hmB0Eq : mB0' = mB0 := hmB0'.symm; subst hmB0Eq
  obtain ⟨mArr'', mTail', huV', hdV', hmArr'', hmTail'⟩ := sep_iff.mp hmVNew
  have hmArr''Eq : mArr'' = mArr' := hmArr''.symm; subst hmArr''Eq
  have hmTail'Eq : mTail' = mTail := hmTail'.symm; subst hmTail'Eq
  have hdomF : ∀ q, q ∈ mF ↔ q ∈ mFNew := fun q => by
    have h1 : mV ∪ mB0' = mF := huF; have h2 : mArr0 ∪ mTail' = mV := huV
    have h3 : mVNew ∪ mB0' = mFNew := huF'; have h4 : mArr'' ∪ mTail' = mVNew := huV'
    rw [← h1, ← h2, ← h3, ← h4]; simp only [mem_union_3b, hdomArr q]
  have hAF' : AllocFramedIn (bufA A data capB) mFNew := fun p c hpc =>
    let ⟨h1, h2, h3, h4⟩ := hAF p c hpc
    ⟨h1, h2, fun j hj => (hdomF _).mp (h3 j hj), h4⟩
  have hlenEq : revArgs.length = old.length := (hrevLen.trans hnApp.symm).trans hold.symm
  have hmFNewV : bufF data capB revArgs F mFNew := by
    rw [bufF, ite_eq_right hd0]
    exact sep_iff.mpr ⟨mVNew, mB0', huF', hdF',
      sep_iff.mpr ⟨mArr'', mTail', huV', hdV', hmArr', by rw [hlenEq]; exact hmTail⟩, hmB0⟩
  have hmNew : (Eq mFNew ⋆ Core) m' := sep_iff.mpr ⟨mFNew, mCore', huNew, hdNew, rfl, hmCore'⟩
  exact hQ hd hdE revArgs m' (hrevLen.trans hnApp.symm) hhd hRhd hall
    ⟨mFNew, hmFNewV, hAF', allocFramedIn_to_extFramed hAF', dyn, cs, R_pin, ngPfx, ngIdx, pfxNm,
      nodes, hdisj, hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2,
      hd3, hlen, hch, hlp, hng, hngIdx, by dsimp only [Core] at hmNew; fperm hmNew⟩

private theorem liveExprIn_getAppFn_reach {rt : BitVec 64} {R_env R : BitVec 64 → Nat}
    {H : LkHeapMap} {m : Mem 64} (hinv : LkLiveHeapInv rt H m) :
    ∀ {e : BitVec 64} {eE : LkExpr} {Q : Post [i64]},
      LiveExprIn H e eE → RcReachMs R_env R H e →
      (∀ f0 f0E, LiveExprIn H f0 f0E → RcReachMs R_env R H f0 → Q (f0, ()) m) →
      lkExprGetAppFnSpec (e, ()) m Q (fun _ _ _ _ => False)
  | e, .app _ _, _, ⟨fp, _, hc, hf, _⟩, hRe, hQ => by
    have hRf : RcReachMs R_env R H fp := rcReachMs_child_ctor hRe hc (by simp)
    obtain ⟨hdr, _, htag5, _, _, hmC⟩ := liveCtor_sep hinv hc
    rw [array64_cons] at hmC
    have htagEq : hdr.tag = 5#8 := BitVec.eq_of_toNat_eq htag5
    obtain ⟨hd, k, hsp, hQhd⟩ := liveExprIn_getAppFn_reach hinv hf hRf hQ
    exact ⟨hd, k + 1, ⟨hc.2.1, hdr, fp, _, htagEq, by fperm hmC, hsp⟩, hQhd⟩
  | e, .bvar _, _, he, hRe, hQ | e, .fvar _, _, he, hRe, hQ | e, .mvar _, _, he, hRe, hQ
  | e, .sort _, _, he, hRe, hQ | e, .const _ _, _, he, hRe, hQ | e, .lam _ _ _ _, _, he, hRe, hQ
  | e, .forallE _ _ _ _, _, he, hRe, hQ | e, .letE _ _ _ _ _, _, he, hRe, hQ
  | e, .lit _, _, he, hRe, hQ | e, .mdata _ _, _, he, hRe, hQ | e, .proj _ _ _, _, he, hRe, hQ => by
    obtain ⟨hd, hsp, _⟩ := liveExprIn_appSpine hinv he
    dsimp only [lkExprAppDecomp, List.length_nil] at hsp
    have hEq : e = hd := hsp.1
    subst hEq
    exact ⟨e, 0, hsp, hQ e _ he hRe⟩

private theorem lkExprAppDecomp_len_eq : ∀ e : LkExpr,
    (lkExprAppDecomp e).2.length = lkExprAppNumArgs e
  | .app f _ => by
    simp only [lkExprAppDecomp, List.length_append, List.length_singleton, lkExprAppNumArgs,
      lkExprAppDecomp_len_eq f]
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lam _ _ _ _ | .forallE _ _ _ _
  | .letE _ _ _ _ _ | .lit _ | .mdata _ _ | .proj _ _ _ => rfl

private theorem msMem_unfoldDef_afterCore {cfg Ψ H R A F d k e fnE argE f H2 m2} {Q : Post [i64]}
    (hndH : LkHeapNoDanglingH H)
    (hLiveH : ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H q)
    (he : LiveExprIn H e (.app fnE argE)) (hRe : RcReachMs cfg.R_env R H e)
    (hst2 : MsStep cfg.R_env R H H2)
    (hm2 : SfTcMemSafeInvAtMem cfg Ψ H2 (if f = 0#64 then R else rcAdd1 R f) A F d k m2)
    (hf2 : f ≠ 0#64 → ∃ fE, LiveExprIn H2 f fE)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    if f = 0#64 then Q (0#64, ()) m2
    else ∃ st rt R0, (cell64 cfg.tc st ⋆ cell64 st rt ⋆ R0) m2 ∧
      lkCps lkExprGetAppNumArgsSpec (e, ()) (fun (n, ()) m3 =>
        let cont (data sz ret : BitVec 64) (m4 : Mem 64) : Prop :=
          if ret = 0#64 then
            lkCps lkTcSetErrSpec (cfg.tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
            lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
            lkCps lkDecExtCoreSpec (rt, f, ()) (fun _ m7 => Q (0#64, ()) m7))) m4
          else
            lkCps (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) (rt, f, data, sz, ())
              (fun (out, ()) m5 =>
                if out = 0#64 then
                  lkCps lkTcSetErrSpec (cfg.tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
                  lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
                  lkCps lkDecExtCoreSpec (rt, 1#64, ()) (fun _ m8 => Q (0#64, ()) m8))) m5
                else
                  lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
                  lkCps lkDecExtCoreSpec (rt, 1#64, ()) (fun _ m7 => Q (out, ()) m7)) m5) m4
        if n = 0#64 then cont 0#64 0#64 e m3
        else lkCps lkTcU64VecAllocSpec (rt, 0#64, n, ()) (fun (raw, ()) m4 =>
          if raw = 0#64 then cont 0#64 0#64 0#64 m4
          else lkCps lkTcU64VecFillRevSpec (e, raw, n, ()) (fun (hd, ()) m5 =>
            cont raw n hd m5) m4) m3) m2 := by
  by_cases hf0' : f = 0#64
  · subst hf0'
    rw [ite_eq_left rfl]
    exact hQ 0#64 H2 m2 hst2 hm2 fun h => absurd rfl h
  · rw [ite_eq_right hf0']
    rw [ite_eq_right hf0'] at hm2
    obtain ⟨fE, hfLive⟩ := hf2 hf0'
    have hptrs2 : ∃ Rp2, (cell64 cfg.tc cfg.st ⋆ cell64 cfg.st cfg.rt ⋆ Rp2) m2 := by
      rcases hm2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, hmem2⟩
      unfold lkTypeCheckerMem at hmem2; exact ⟨_, by fperm hmem2⟩
    obtain ⟨Rp2, hptrs2⟩ := hptrs2
    refine ⟨cfg.st, cfg.rt, Rp2, hptrs2, ?_⟩
    have he2 : LiveExprIn H2 e (.app fnE argE) := liveExprIn_msStep hst2 hRe he
    have hReR2 : RcReachMs cfg.R_env R H2 e := rcReachMs_step hndH hLiveH hst2 hRe
    have hinv2 := msMem_to_liveHeapInv hm2
    have hAppLt2 : lkExprAppNumArgs (.app fnE argE) < 2 ^ 61 :=
      msMem_algRc_sameR hm2 fun _ _ _ _ hSt2 _ hmTZ2 _ =>
        liveExprIn_appNumArgs_lt_2p61 hSt2.1 hmTZ2 he2
    obtain ⟨hdP, hspMem, _⟩ := liveExprIn_appSpine hinv2 he2
    have hspLen : (lkExprAppDecomp (.app fnE argE)).2.length = lkExprAppNumArgs (.app fnE argE) :=
      lkExprAppDecomp_len_eq (.app fnE argE)
    let kSp := (lkExprAppDecomp (.app fnE argE)).2.length
    dsimp only [lkCps]
    refine ⟨hdP, kSp, hspMem, ?_⟩
    dsimp only
    have hnPos : BitVec.ofNat 64 kSp ≠ 0#64 := by
      intro h0; have ht := congrArg BitVec.toNat h0
      dsimp only [kSp] at ht
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hspLen]; omega), hspLen] at ht
      simp [lkExprAppNumArgs] at ht
    rw [ite_eq_right hnPos]
    refine msMem_u64VecAlloc_fresh_spec_pub hm2 hnPos fun raw m4 hres4 => ?_
    dsimp only
    rcases hres4 with ⟨rfl, hm4⟩ | ⟨capB, oldPtrs, hraw0, holdLen, hnLe, htok, hm4⟩
    · rw [ite_eq_left rfl, ite_eq_left rfl]
      refine ms_setErr0_spec hm4 fun H5 m5 hext5 hm5 => ?_
      refine msMem_u64VecFree_spec_pub (A := A) (F := F) (data := 0#64) (capB := 0) (ptrs := [])
        (fun h => absurd rfl h) (by rw [bufA, ite_eq_left rfl, bufF, ite_eq_left rfl]; exact hm5)
        fun m6 hm6 => ?_
      refine msMem_algRc_consume (R := R) (fun p => by unfold rcAdd1; omega) hm6
        fun ext6 R_loc6 F_rest6 hFr6 hSt6 _ hmTZ6 hRep6 => ?_
      have hEq6 : (fun p => R_loc6 p + rcFull cfg.R_env (rcAdd1 R f) p) =
          rcAdd1 (fun p => R_loc6 p + rcFull cfg.R_env R p) f := by
        funext p; simp only [rcAdd1, rcFull]; omega
      refine lkAlgRc_dec (X := fun _ _ _ _ => False) hFr6 (hEq6 ▸ hSt6) hmTZ6
        fun _ H7 m7 hle7 hSt7 hm7 => ?_
      obtain ⟨hst7, hm7⟩ := hRep6 0#64 H7 m7 hle7 (by rw [ite_eq_left rfl]; exact hSt7) hm7
      exact hQ 0#64 H7 m7 (msStep_trans hndH hLiveH hst2
        (msStep_trans (msMem_to_noDangling hm2)
          (msMem_algRc_sameR hm2 fun _ _ _ _ hSt2 _ _ _ => fun q hq =>
            hSt2.2.2.2.2.2.2.2 q (by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega))
          (msStep_of_heapExt hext5) hst7)) hm7 fun h => absurd rfl h
    · rw [ite_eq_right hraw0]
      have hnApp : (BitVec.ofNat 64 kSp).toNat = lkExprAppNumArgs (.app fnE argE) := by
        dsimp only [kSp]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hspLen]; omega), hspLen]
      refine ms_u64VecFillRev_reach_3b (R_src := R) hm4 he2 hReR2 hraw0 holdLen hnApp hnLe
        fun hd hdE ptrs m5 hptrsLen hhd _ hptrsR hm5 => ?_
      have hhdNe : hd ≠ 0#64 := liveExprIn_ne_zero hhd
      have htokPtrs : BufTok A raw capB ptrs := fun h =>
        let ⟨h1, h2, h3, h4⟩ := htok h; ⟨h1, h2, by rw [hptrsLen, ← holdLen]; exact h3, h4⟩
      dsimp only; rw [ite_eq_right hhdNe]
      refine ⟨by rw [hnApp]; omega,
        ms_applyRevArgs_loop hm5 (fun h => absurd h hraw0) (by omega) hfLive hptrsR
          (BitVec.ofNat 64 kSp).toNat (by omega) fun out H6 m6 hst6 hm6 hout => ?_⟩
      dsimp only
      by_cases hout0 : out = 0#64
      · rw [ite_eq_left hout0]
        rw [ite_eq_left hout0] at hm6
        refine ms_setErr0_spec hm6 fun H7 m7 hext7 hm7 => ?_
        refine msMem_u64VecFree_spec_pub htokPtrs hm7 fun m8 hm8 => ?_
        left; right; dsimp only [lkDecNonFreeSpec]
        rw [ite_eq_left (Or.inr (by decide : isTaggedScalar 1#64 = true))]
        exact hQ 0#64 H7 m8
          (msStep_trans hndH hLiveH (msStep_trans hndH hLiveH hst2 hst6)
            (msStep_of_heapExt hext7))
          (by rw [ite_eq_left rfl]; exact hm8) fun h => absurd rfl h
      · rw [ite_eq_right hout0]
        refine msMem_u64VecFree_spec_pub htokPtrs hm6 fun m7 hm7 => ?_
        left; right; dsimp only [lkDecNonFreeSpec]
        rw [ite_eq_left (Or.inr (by decide : isTaggedScalar 1#64 = true))]
        exact hQ out H6 m7 (msStep_trans hndH hLiveH hst2 hst6) hm7 hout

theorem msMem_unfoldDef_ok {cfg Ψ H R A F d k e eE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_tc_unfold_definition" [i64, i64] [i64]
      (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  apply (sfMs_has_algExt Ψ).2.2.2.2
  have hinv := msMem_to_liveHeapInv hm
  change lkTcUnfoldDefinitionLiveSpec sfMsUnfoldCoreSpec lkDecExtCoreSpec
    (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)
  unfold lkTcUnfoldDefinitionLiveSpec
  refine UnivTcDefEqDeltaWpBase.liveExprIn_lkObjTagSpec hinv he ?_
  dsimp only
  by_cases htag5 : BitVec.ofNat 32 (lkExprTag eE) = 5#32
  · rw [ite_eq_left htag5]
    obtain ⟨fnE, argE, rfl⟩ : ∃ f a, eE = .app f a := by
      cases eE <;> simp [lkExprTag] at htag5; exact ⟨_, _, rfl⟩
    have hndH := msMem_to_noDangling hm
    have hLiveH : ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H q :=
      msMem_algRc_sameR hm fun _ _ _ _ hSt _ _ _ =>
        fun q hq => hSt.2.2.2.2.2.2.2 q (by simp only [rcSupp, rcFull] at hq ⊢; omega)
    refine liveExprIn_getAppFn_reach hinv he hRe fun f0 _ hf0 hRf0 => ?_
    exact msMem_unfoldCore_spec (Q := fun (f, ()) m2 =>
      if f = 0#64 then Q (0#64, ()) m2
      else ∃ st rt R0, (cell64 cfg.tc st ⋆ cell64 st rt ⋆ R0) m2 ∧
        lkCps lkExprGetAppNumArgsSpec (e, ()) (fun (n, ()) m3 =>
          let cont (data sz ret : BitVec 64) (m4 : Mem 64) : Prop :=
            if ret = 0#64 then
              lkCps lkTcSetErrSpec (cfg.tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
              lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
              lkCps lkDecExtCoreSpec (rt, f, ()) (fun _ m7 => Q (0#64, ()) m7))) m4
            else
              lkCps (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) (rt, f, data, sz, ())
                (fun (out, ()) m5 =>
                  if out = 0#64 then
                    lkCps lkTcSetErrSpec (cfg.tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
                    lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
                    lkCps lkDecExtCoreSpec (rt, 1#64, ()) (fun _ m8 => Q (0#64, ()) m8))) m5
                  else
                    lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
                    lkCps lkDecExtCoreSpec (rt, 1#64, ()) (fun _ m7 => Q (out, ()) m7)) m5) m4
          if n = 0#64 then cont 0#64 0#64 e m3
          else lkCps lkTcU64VecAllocSpec (rt, 0#64, n, ()) (fun (raw, ()) m4 =>
            if raw = 0#64 then cont 0#64 0#64 0#64 m4
            else lkCps lkTcU64VecFillRevSpec (e, raw, n, ()) (fun (hd, ()) m5 =>
              cont raw n hd m5) m4) m3) m2)
      hm hf0 hRf0 fun f H2 m2 hst2 hm2 hf2 =>
      msMem_unfoldDef_afterCore hndH hLiveH he hRe hst2 hm2 hf2 hQ
  · rw [ite_eq_right htag5]
    exact msMem_unfoldCore_spec hm he hRe hQ

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 msMem_envFindLocal_spec
#assert_std3 msMem_isDelta_spec
#assert_std3 msMem_instLParams_ok
#assert_std3 msMem_inst1_ok
#assert_std3 msMem_inst_buf_ok
#assert_std3 msMem_instRev_buf_ok
#assert_std3 msMem_instRev_objVec_ok
#assert_std3 msMem_cheapBeta_ok
#assert_std3 msMem_applyRevArgs_ok
#assert_std3 msMem_mkAppSlice_buf_ok
#assert_std3 msMem_mkAppSlice_objVec_ok
#assert_std3 msMem_unfoldDef_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart3b
